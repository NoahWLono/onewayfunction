import OWF.UCompiler
import OWF.UEval
import OWF.USlice
import OWF.USearch
import OWF.UCount
import OWF.UTransport

/-! A single public candidate. The program includes every interpreter row,
irrespective of which rows have efficiency certificates. The reduction
uses just one row and never needs to identify the other valid programs. -/

namespace OWF.Univ

def universal := product VM.eval

theorem universal_poly : Poly universal := poly_product VM.poly_eval VM.eval_length

private abbrev Input := (Bits × Bits × Bits) × Bits


private theorem take_poly {X : Type} [Represent X] {a : X → Nat} {b : X → Bits}
    (ha : UPoly a) (hb : Poly b) : Poly (fun x => (b x).take (a x)) := by
  simpa only [unary_length] using Poly.take.comp (Poly.pair ha hb)

private theorem drop_poly {X : Type} [Represent X] {a : X → Nat} {b : X → Bits}
    (ha : UPoly a) (hb : Poly b) : Poly (fun x => (b x).drop (a x)) := by
  simpa only [unary_length] using Poly.drop.comp (Poly.pair ha hb)

/-- Fill the target field with a dummy string. Only the output of this
    field will be replaced with the supplied challenge. -/
def attemptAt (A : Attack) (k i : Nat) : Trial := fun p =>
  let m := p.1.1.length
  let n := p.2.length
  let a := offset i m
  let b := n - (a+m)
  let tape := p.1.2.2
  let dummy := tape.take a ++ unary m ++ (tape.drop a).take b
  let r := ((tape.drop a).drop b).take (coins k n)
  let y := replace VM.eval i m p.1.2.1 dummy
  slice i m (A (unary n,y,r))

theorem poly_attempt {A : Attack} (ha : Poly A) (k i : Nat) : Poly (attemptAt A k i) := by
  have hm : UPoly (fun p : Input => p.1.1.length) := UPoly.len (Poly.fst.comp Poly.fst)
  have hn : UPoly (fun p : Input => p.2.length) := UPoly.len Poly.snd
  have ht : Poly (fun p : Input => p.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have hoff := poly_offset (UPoly.const i) hm
  have hb := hn.sub (hoff.add hm)
  have hd := Poly.append.comp ((Poly.append.comp (Poly.pair (take_poly hoff ht) hm)).pair
    (take_poly hb (drop_poly hoff ht)))
  have hr := take_poly ((hn.add (UPoly.const 2)).pow k) (drop_poly hb (drop_poly hoff ht))
  have hy := (poly_replace VM.poly_eval VM.eval_length).comp
    (Poly.pair (Poly.const (unary i)) (Poly.pair hm
      ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair hd)))
  simp only [unary_length] at hy
  exact poly_slice (UPoly.const i) hm (ha.comp (Poly.pair hn (hy.pair hr)))

theorem trial_correct (f : Bits → Bits) (A : Attack) (k i m n : Nat)
    (hi : i < n) (hm : m < n)
    (he : ∀ x : Bits, x.length = m → VM.eval (unary n,unary i,x) = f x)
    (x u v r s : Bits) (hx : x.length = m) (hu : u.length = offset i m)
    (hv : v.length = n - (offset i m + m)) (hr : r.length = coins k n)
    (hroom : offset i m + m ≤ n)
    (hw : wins universal A n r (universal (u ++ x ++ v)) = true) :
    let z := attemptAt A k i ((unary m,f x,u ++ v ++ r ++ s),unary n)
    z.length = m ∧ f z = f x := by
  let src := u ++ x ++ v
  have hs : src.length = n := by unfold src; simp only [List.length_append]; omega
  have hm' : slice i m src = x := slice_middle hu hx
  have hy : replace VM.eval i m (f x) (u ++ unary m ++ v) = universal src := by
    apply replace_eq (x := src)
    · simp only [src,List.length_append,unary_length,hx]
    · rw [hm', hs, he x hx]
    · intro a b _ _ hne
      exact slice_other hu (unary_length m) hx hne
  let ans := A (unary n,universal src,r)
  have hw' : ans.length = n ∧ universal ans = universal src := of_decide_eq_true hw
  have hsuc : attemptAt A k i ((unary m,f x,u ++ v ++ r ++ s),unary n) = slice i m ans := by
    have hu' : (u ++ v ++ r ++ s).take (offset i m) = u := by
      rw [← hu, List.append_assoc, List.append_assoc, List.take_left]
    have hd : (u ++ v ++ r ++ s).drop (offset i m) = v ++ (r ++ s) := by
      rw [← hu, List.append_assoc, List.append_assoc, List.drop_left]
    simp only [attemptAt, unary_length, hu', hd, ← hv, ← hr, List.take_left, List.drop_left, hy]
    rfl
  simp only [hsuc]
  have ha : (slice i m ans).length = m := by
    simp only [slice, List.length_take, List.length_drop, hw'.1]
    omega
  have hg := product_eq (E := VM.eval) (x := ans) (z := src) (i := i) (j := m)
    (hw'.1.trans hs.symm) hw'.2 (by omega) (by omega)
  rw [hw'.1, hs, hm', he _ ha, he x hx] at hg
  exact ⟨ha,hg⟩

/-- A single reduction covers every target length in a polynomial interval.
    Trying all lengths uses the same tape, and the final verification prevents
    unsuccessful trials from destroying a good preimage. -/
theorem reduce {f : Bits → Bits} (hf : Poly f) (A : Attack) (ha : Poly A) (k : Nat) :
    ∃ B : Attack, Poly B ∧ ∃ l e i : Nat, 1 ≤ e ∧
      ∀ m n : Nat, i ≤ m → (m+2)^e ≤ n → n ≤ (m+3)^e →
        successes universal A k n * trials l m ≤ successes f B l m * trials k n := by
  obtain ⟨row,t,he⟩ := VM.eval_complete (VM.compile hf)
  obtain ⟨M,hM⟩ := offset_bound row
  let e := t+8
  have ht : UPoly (fun x : Bits => (x.length+3)^e) :=
    ((UPoly.len Poly.ident).add (UPoly.const 3)).pow e
  obtain ⟨B,hB,hsearch⟩ := search (M := fun m => (m+3)^e) hf (poly_attempt ha k row) ht
  obtain ⟨l,hl⟩ := tape_room (2*e) k
  refine ⟨B,hB,l,e,max row M,by unfold e; omega,fun m n hm hn hmax => ?_⟩
  have room := Nat.le_trans (hM m (by omega))
    (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold e; omega : 8 ≤ e)) hn)
  have hlarge : m+2 ≤ n := by
    have := Nat.pow_le_pow_right (by omega : 0 < m+2) (by unfold e; omega : 1 ≤ e)
    rw [Nat.pow_one] at this
    exact Nat.le_trans this hn
  have htape := hl m n (by
    rw [Nat.pow_mul]
    apply Nat.le_trans hmax
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two, Nat.mul_succ, Nat.succ_mul]; omega)
  let a := offset row m
  let b := n - (a + m)
  let c := coins l m - (a+b+coins k n)
  have hbox : a + m + b = n := Nat.add_sub_of_le room
  apply slice_transfer_scaled f universal A B k l n m a b c hbox.symm (by unfold c; omega)
  intro x u v r s hx hu hv hr _ hw
  have fits (z : Bits) (hz : z.length = m) : VM.eval (unary n,unary row,z) = f z :=
    he z n (by rw [hz]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
      (by unfold e; omega : t ≤ e)) hn)
  have hgood := trial_correct f A k row m n (by omega) (by omega) fits
    x u v r s hx hu hv hr room hw
  exact hsearch m n (f x) _ hmax hgood.1 hgood.2

theorem secure_of_oneWay {f : Bits → Bits} (h : OneWay f) : Secure universal :=
  transport h.2 (reduce h.1)

/-- A fixed concrete public function is one-way iff any function in this
    model is. Its inversion hardness remains an open proposition. -/
theorem universal_iff : OneWay universal ↔ ExistsOWF := by
  constructor
  · exact fun h => ⟨universal,h⟩
  · rintro ⟨f,h⟩
    exact ⟨universal_poly,secure_of_oneWay h⟩

theorem security_iff : Secure universal ↔ ExistsOWF := by
  exact ⟨fun h => ⟨universal,universal_poly,h⟩,fun h => (universal_iff.mpr h).2⟩

end OWF.Univ
