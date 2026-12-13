import OWF.IPControl
import OWF.IPEmbed
import OWF.IPScale
import OWF.IPMasked
import OWF.IPStream
import OWF.DecisionBlock
import OWF.DecisionOptimal

namespace OWF.IP
open DecisionGame BitGame

theorem trim_block {m k : Nat} (hl : 4*k+1 ≤ m) (hh : m < 4*k+5) :
    Block trimMask mask m 0 (4*k+1) := by
  refine ⟨by omega,⟨fun y => bit (trimMask (fstB y)) 0,fun z _ => ?_⟩,?_⟩
  · simp [view]
  intro u v w hu hv
  rw [List.length_eq_zero_iff.mp hu]
  refine ⟨unary (2*m+2) ++ [false] ++ [false] ++ unary m ++ [false],v++w,fun x hx => ?_⟩
  rw [List.nil_append]
  have ht : (trimMask (x++v)).length = m := by simp [hx]; omega
  have hlen : 4*k+1+v.length = m := by omega
  simp only [view,codeAt,joinB,List.length_append,List.length_nil,List.length_cons,
    List.take_zero,ht,trimMask_eq x v hx (by omega),mask_length,hx,hlen,List.append_assoc]
  simp [List.append_assoc]
  rw [show 1+(m+(1+(4*k+1+v.length))) = 2*m+2 by omega]
  rfl

def Gap (f : Bits → Bits) (N q : Nat) : Prop :=
  ∀ (b : Nat) (A : Bits → Bits → Bool),
    (∀ r : Bits, r.length = b → Cuts q (fun y => A y r)) →
      ¬competitive (exampleView f) exampleLabel N b A (N^6)

private theorem of_block {m n N i k q : Nat} {f : Bits → Bits} (hm : 8 ≤ m)
    (hmn : m^2 ≤ n) (hnm : n < (m+1)^2) (hn : 4 ≤ n)
    (hl : n^2 ≤ N) (hh : N < (n+1)^2) (hs : 8*n^5 ≤ 2^n)
    (hw : Block f mask m i (4*k+1)) (hk : q+2 ≤ k) : Gap f N q :=
  fun _ _ h => block_gap hm hmn hnm hn hl hh hs hw (by omega)
    (fun r hr => masked_bound (h r hr) hk)

/-- A polynomial communication lower bound even when each party has
    unlimited local computation. One easy source satisfies the same bound. -/
theorem communication :
    ∃ p M : Nat, 1 ≤ p ∧ ∀ N q : Nat, M ≤ N → q^p ≤ N →
      Gap Univ.universal N q ∧ Gap trimMask N q := by
  obtain ⟨p,M,hp,h⟩ := scales
  refine ⟨p,M,hp,fun N q hN hq => ?_⟩
  obtain ⟨m,n,i,k,hm,hmn,hnm,hn,hl,hh,hs,hi,ht,hk,hfit,he⟩ := h N q hN hq
  have hw : Block Univ.universal mask m (Univ.offset i (4*k+1)) (4*k+1) :=
    ⟨hfit,determined_bit hi ht he (by omega) hfit,embed_bit hi ht he⟩
  exact ⟨of_block hm hmn hnm hn hl hh hs hw hk,of_block hm hmn hnm hn hl hh hs
    (trim_block (k := (m-1)/4) (by omega) (by omega)) (by omega)⟩

def ScanGap (f : Bits → Bits) (N s t : Nat) : Prop :=
  ∀ (b : Nat) (A : Bits → Bits → Bool),
    (∀ r : Bits, r.length = b → Passes s t (fun y => A y r)) →
      ¬competitive (exampleView f) exampleLabel N b A (N^6)

/-- A pass/space tradeoff for randomized full scans. The state may
    persist across passes, and update rules may vary between passes. -/
theorem streaming :
    ∃ p M : Nat, 1 ≤ p ∧ ∀ N s t : Nat, M ≤ N → ((2*t+1)*s+1)^p ≤ N →
      ScanGap Univ.universal N s (t+1) ∧ ScanGap trimMask N s (t+1) := by
  obtain ⟨p,M,hp,h⟩ := communication
  refine ⟨p,M,hp,fun N s t hN hq => ?_⟩
  obtain ⟨hu,hd⟩ := h N _ hN hq
  exact ⟨fun b A ha => hu b A (fun r hr => passes_cuts (ha r hr)),
    fun b A ha => hd b A (fun r hr => passes_cuts (ha r hr))⟩

theorem optimal :
    ∃ C : Bits → Bool, Poly C ∧ ∀ N : Nat, 16 ≤ N → ∀ L : Bits → Bool,
      score (exampleView trimMask) exampleLabel N L ≤
        score (exampleView trimMask) exampleLabel N C := by
  refine ⟨fun z => decodeBy trimMask (fstB z),
    (poly_decodeBy poly_trimMask).comp poly_fstB,fun N hN L => ?_⟩
  obtain ⟨n,hn,hlo,hhi⟩ := Amp.cover 0 4 N hN
  exact deterministic_optimal (decodeBy_correct trimMask_inv) n N hn hlo hhi L

theorem control (d : Nat) : ¬DecisionGame.Hard (exampleView trimMask) exampleLabel d := by
  obtain ⟨_,hp,ho⟩ := optimal
  exact excludes_hard hp ho d

end OWF.IP
