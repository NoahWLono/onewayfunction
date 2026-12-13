import OWF.KeyRows
import OWF.KeySolver
import OWF.TapeSecurity

/-!
A finite test allowing a different short public key for each length
and search cutoff. The test imposes no method for choosing that key.
-/

namespace OWF.Keys

def passes (a : Bits) (c n : Nat) : Prop :=
  2 * successes (row family a) (applyKey (solver family c) a) c n ≤ trials c n

def hasHardRow (b n : Nat) : Bool :=
  (List.range (n+1)).any fun i =>
    (List.range (n+1)).any fun m =>
      let a := key i m
      decide (2^a.length ≤ n^2) &&
        (List.range (b+1)).all fun c =>
          decide (2 * successes (row family a) (applyKey (solver family c) a) c n ≤ trials c n)

theorem hasHardRow_iff (b n : Nat) : hasHardRow b n = true ↔
    ∃ i : Nat, i ≤ n ∧ ∃ m : Nat, m ≤ n ∧ 2^(key i m).length ≤ n^2 ∧
      ∀ c, c ≤ b → passes (key i m) c n := by
  simp only [hasHardRow,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,passes]

theorem simultaneous {i p : Nat} (hs : HardSchedule i p) (b : Nat) :
    ∃ M, ∀ m n : Nat, M ≤ m → (m+2)^p ≤ n → n ≤ (m+3)^p →
      ∀ c, c ≤ b → passes (key i m) c n := by
  induction b with
  | zero =>
    obtain ⟨M,hM⟩ := hs _ (poly_solver poly_family 0) 0
    exact ⟨M, fun m n hm hlo hhi c hc => by
      rw [show c = 0 by omega]; exact hM m n hm hlo hhi⟩
  | succ b ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨K,hK⟩ := hs _ (poly_solver poly_family (b+1)) (b+1)
    refine ⟨max K M,fun m n hm hlo hhi c hc => ?_⟩
    rcases Nat.eq_or_lt_of_le hc with he|he
    · rw [he]; exact hK m n (by omega) hlo hhi
    · exact hM m n (by omega) hlo hhi c (by omega)

theorem rows_of_schedule {i p : Nat} (hp : 1 ≤ p) (hs : HardSchedule i p) (b : Nat) :
    ∃ N, ∀ n : Nat, N ≤ n → hasHardRow b n = true := by
  obtain ⟨M,hM⟩ := simultaneous hs b
  obtain ⟨K,hK⟩ := key_short i
  let j := max i (max M K)
  refine ⟨(j+2)^p,fun n hn => ?_⟩
  obtain ⟨m,hm,hlo,hhi⟩ := Univ.cover p j n hp hn
  unfold j at hm
  have hmn : m ≤ n := Nat.le_trans (by omega) (Nat.le_trans (Nat.le_pow hp) hlo)
  exact (hasHardRow_iff _ _).mpr ⟨i,by omega,m,hmn,hK m n (by omega) hmn,
    hM m n (by omega) hlo (Nat.le_of_lt hhi)⟩

theorem hard_keys_of_rows (h : ∀ b, ∃ N, ∀ n : Nat, N ≤ n → hasHardRow b n = true) :
    HardKeys family 2 1 := by
  intro B hb l
  obtain ⟨c,hc,M,hM⟩ := dominates poly_family hb l
  obtain ⟨K,hK⟩ := h c
  refine ⟨max 2 (max M K), fun n hn => ?_⟩
  obtain ⟨i,_,m,_,ha,hh⟩ := (hasHardRow_iff _ _).mp (hK n (by omega))
  let a := key i m
  have hh' := half_transfer (row family a) (applyKey B a) (applyKey (solver family c) a)
    l c n hc (fun x r s hx hr _ => hM n (by omega) a x r s ha hx hr) (hh c (Nat.le_refl _))
  refine ⟨a,ha,?_⟩
  have hv := Amp.failure_sum (row family a) (applyKey B a) l n
  rw [Nat.pow_one]
  exact Nat.le_trans (by omega : trials l n ≤ 2 * W n (Amp.failures (row family a)
    (applyKey B a) l n)) (Nat.mul_le_mul_right _ (by omega))

/-- A finite, decidable predicate. An affirmative proof must hold for each
    fixed cutoff and all sufficiently large lengths. -/
theorem rows_iff :
    (∀ b, ∃ N, ∀ n : Nat, N ≤ n → hasHardRow b n = true) ↔ TM.ExistsOWF := by
  rw [TM.existence_iff]
  constructor
  · exact fun h => hard_keys_iff.mp ⟨family,poly_family,2,1,hard_keys_of_rows h⟩
  · rintro ⟨f,hf⟩
    obtain ⟨i,p,hp,hs⟩ := schedule_of_oneWay hf
    exact rows_of_schedule hp hs

end OWF.Keys
