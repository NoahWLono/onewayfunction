import OWF.RelCollapse
import OWF.RelBaire

namespace OWF.Rel
open Oracle

/-- Exact same-length inversion on every image at this length.
The inverter reads only the answer at a single padded address. -/
def Perfect (i n : Nat) (F : Table) : Prop :=
  ∀ x : Bits, x.length = n →
    let f := eval (code i) F
    let z := readBack 0 i F (unary n, f x, [])
    z.length = n ∧ f z = f x

theorem perfect_open (i n : Nat) : IsOpen (Perfect i n) := by
  intro F _ h
  let t := coins (code i).clock n
  let m := 3*(2*i+1+(2*n+1+(2*t+1+t))) + 2
  refine ⟨m,fun G _ ha x hx => ?_⟩
  have hs (v : Bits) (hv : v.length = n) :
      eval (code i) F v = eval (code i) G v := by
    apply horizon _ _ _ ha
    rw [hv]
    change t < m
    unfold m
    omega
  let y := eval (code i) F x
  let w := address 0 (challenge i (unary n) y)
  have hw : w.length < m := by
    have hl : y.length ≤ t := by simpa only [hx] using eval_length (code i) F x
    simp only [w,m,address_length,challenge,joinB_length,unary_length]
    unfold t at *
    omega
  have hf := h x hx
  change ((F w).take (unary n).length).length = n ∧
    eval (code i) F ((F w).take (unary n).length) = y at hf
  dsimp only
  rw [← hs x hx]
  change ((G w).take (unary n).length).length = n ∧
    eval (code i) G ((G w).take (unary n).length) = y
  rw [← ha w hw,← hs _ hf.1]
  exact hf

private theorem finite_open {P : Nat → Table → Prop} (h : ∀ i, IsOpen (P i)) (b : Nat) :
    IsOpen (fun F => ∀ i, i ≤ b → P i F) := by
  induction b with
  | zero =>
    intro F hf hp
    obtain ⟨m,hm⟩ := h 0 F hf (hp 0 (by decide))
    exact ⟨m,fun G hg ha i hi => by rw [show i=0 by omega]; exact hm G hg ha⟩
  | succ b ih =>
    intro F hf hp
    obtain ⟨l,hl⟩ := ih F hf (fun i hi => hp i (by omega))
    obtain ⟨m,hm⟩ := h (b+1) F hf (hp _ (Nat.le_refl _))
    refine ⟨max l m,fun G hg ha i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with ht|rfl
    · exact hl G hg (fun x hx => ha x (by omega)) i (by omega)
    · exact hm G hg (fun x hx => ha x (by omega))

/-- The band start is common to all the programs tested. -/
def Band (q M : Nat) (F : Table) : Prop :=
  ∃ n : Nat, M ≤ n ∧ ∀ t : Nat, t ≤ n^q → n ≤ t → ∀ i, i ≤ t → Perfect i t F

theorem band_open (q M : Nat) : IsOpen (Band q M) := by
  intro F hf
  rintro ⟨n,hn,h⟩
  have ho (t : Nat) : IsOpen (fun G => n ≤ t → ∀ i, i ≤ t → Perfect i t G) := by
    intro G hg hp
    by_cases ht : n ≤ t
    · obtain ⟨m,hm⟩ := finite_open (fun i => perfect_open i t) t G hg (hp ht)
      exact ⟨m,fun H hH ha _ => hm H hH ha⟩
    · exact ⟨0,fun _ _ _ hnt => False.elim (ht hnt)⟩
  obtain ⟨m,hm⟩ := finite_open ho (n^q) F hf h
  exact ⟨m,fun G hg ha => ⟨n,hn,hm G hg ha⟩⟩

theorem band_dense (q M : Nat) : Dense (Band q M) := by
  intro F hf c
  exact ⟨collapse F 0 c,collapse_doubles hf 0 c,collapse_prefix F 0 c,
    max M c,Nat.le_max_left _ _,fun t _ ht i _ x hx => invert F 0 c i t (by omega) x [] hx⟩

def RegularInversion (F : Table) := ∀ q M, Band q M F

theorem regular_dense : Dense RegularInversion := by
  intro F hf m
  obtain ⟨G,hG,ha,h⟩ := baire (fun j => Band (unpack j).1 (unpack j).2)
    (fun _ => band_open _ _) (fun _ => band_dense _ _) F hf m
  exact ⟨G,hG,ha,fun q M => by simpa only [unpack_pack] using h (pack q M)⟩

theorem regular_excludes {F : Table} (h : RegularInversion F) : ¬ExistsOWF F := by
  rintro ⟨f,⟨P,hP,rfl⟩,hs⟩
  obtain ⟨i,rfl⟩ := complete hP
  apply excludes (attacks_readBack 0 i F) _ hs
  intro M
  obtain ⟨n,hn,ht⟩ := h 1 (max i M)
  exact ⟨n,by omega,fun x _ hx => (ht n (by simp) (Nat.le_refl _) i (by omega) x hx).2⟩

end OWF.Rel
