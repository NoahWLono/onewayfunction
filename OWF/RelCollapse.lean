import OWF.RelPlant
import OWF.RelPerfect
import OWF.RelRequest

namespace OWF.Rel
open Oracle

private def solve (T : Table) (z : Bits) :=
  brute (eval (code (fstB z).length) T) (fstB (sndB z)).length
    (fstB (sndB (sndB z)))

/-- Each inversion request is answered with the previous table. -/
def stage (F : Table) (m c : Nat) : Nat → Table
  | 0 => F
  | t+1 => fun w =>
    if w.length = t ∧ c ≤ w.length ∧ reserved m w then padded w (solve (stage F m c t) (sndB w))
    else stage F m c t w

def collapse (F : Table) (m c : Nat) : Table :=
  fun w => stage F m c (w.length+1) w

theorem collapse_doubles {F : Table} (hF : Doubles F) (m c : Nat) : Doubles (collapse F m c) := by
  have hs (t : Nat) : Doubles (stage F m c t) := by
    induction t with
    | zero => exact hF
    | succ t ih =>
      intro w
      simp only [stage]
      split
      · exact padded_length _ _
      · exact ih _
  exact fun w => hs _ w

theorem collapse_sparse (F : Table) (m c : Nat) : Sparse m F (collapse F m c) := by
  intro w hw
  suffices h : ∀ t, F w = stage F m c t w from h _
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stage,hw,and_false,if_false,ih]

theorem collapse_prefix (F : Table) (m c : Nat) : Agrees c F (collapse F m c) := by
  intro w hw
  suffices h : ∀ t, F w = stage F m c t w from h _
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stage,Nat.not_le.mpr hw,false_and,and_false,if_false,ih]

theorem stage_agrees (F : Table) (m c n : Nat) :
    Agrees n (stage F m c n) (collapse F m c) := by
  intro x hx
  change x.length + 1 ≤ n at hx
  induction hx with
  | refl => rfl
  | @step n hn ih => simp only [stage,show x.length ≠ n from Nat.ne_of_lt hn,false_and,if_false,ih]

def readBack (m i : Nat) (G : Table) : Attack :=
  fun p => (G (address m (challenge i p.1 p.2.1))).take p.1.length

theorem attacks_readBack (m i : Nat) (G : Table) : Attacks G (readBack m i G) := by
  have h := query_once G ((address_poly m).comp (query_poly i)) extract_poly
    (show ∃ k, ∀ x : Bits, (extract (x,G (address m (query i x)))).length ≤ coins k x.length
      from extract_fits (fun w => G (address m w)) i)
  exact ⟨_,h,fun u y r => by simp [Univ.request,query,extract,readBack]⟩

private theorem table_value (F : Table) (m c : Nat) (z : Bits) (hc : c ≤ (address m z).length) :
    collapse F m c (address m z) =
      padded (address m z) (solve (stage F m c (address m z).length) z) := by
  have h : reserved m (address m z) := by simp [reserved]
  simp only [collapse,stage,h,hc,true_and,if_true,address_raw]

/-- The padded address lies strictly beyond the query horizon of the
    evaluation. The oracle construction therefore sees the same function
    on every n-bit input as the final table does. -/
theorem invert (F : Table) (m c i n : Nat) (hn : c ≤ n) (x r : Bits) (hx : x.length = n) :
    let G := collapse F m c
    let f := eval (code i) G
    let z := readBack m i G (unary n, f x, r)
    z.length = n ∧ f z = f x := by
  let f := eval (code i) (collapse F m c)
  let z := challenge i (unary n) (f x)
  let w := address m z
  let T := stage F m c w.length
  have hw : w.length = 2*m+3*z.length+1 := address_length _ _
  have hl : coins (code i).clock n < w.length ∧ n ≤ w.length := by
    have h := challenge_long i (unary n) (f x)
    rw [unary_length] at h
    unfold z at hw
    omega
  have same (u : Bits) (hu : u.length = n) : eval (code i) T u = f u :=
    horizon _ _ (by rw [hu]; exact hl.1) (stage_agrees F m c w.length)
  have good : (solve T z).length = n ∧ eval (code i) T (solve T z) = f x := by
    have h := brute_correct (eval (code i) T) x n hx
    rw [same x hx] at h
    simpa only [solve,z,challenge,fstB_joinB,sndB_joinB,unary_length] using h
  have response : (collapse F m c w).take n = solve T z := by
    rw [show collapse F m c w = padded w (solve T z) from table_value F m c z (Nat.le_trans hn hl.2)]
    have he := padded_take (w := w) (z := solve T z) (by omega)
    rw [good.1] at he
    exact he
  change ((collapse F m c w).take (unary n).length).length = n ∧
    f ((collapse F m c w).take (unary n).length) = f x
  rw [unary_length,response]
  exact ⟨good.1,(same _ good.1).symm.trans good.2⟩

theorem negative (F : Table) (m c : Nat) : ¬ExistsOWF (collapse F m c) := by
  rintro ⟨f,⟨P,hP,rfl⟩,hs⟩
  obtain ⟨i,rfl⟩ := complete hP
  exact excludes (attacks_readBack m i _) (fun M =>
    ⟨max M c,Nat.le_max_left _ _,fun x r hx => (invert F m c i _ (Nat.le_max_right M c) x r hx).2⟩) hs

end OWF.Rel
