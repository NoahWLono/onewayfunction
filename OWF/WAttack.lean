import OWF.WProduct
import OWF.USearch

namespace OWF.Amp

private abbrev Input := (Bits × Bits × Bits) × Bits

private theorem ptake {X : Type} [Represent X] {a : X → Nat} {b : X → Bits}
    (ha : UPoly a) (hb : Poly b) : Poly (fun x => (b x).take (a x)) := by
  simpa only [unary_length] using Poly.take.comp (Poly.pair ha hb)

private theorem pdrop {X : Type} [Represent X] {a : X → Nat} {b : X → Bits}
    (ha : UPoly a) (hb : Poly b) : Poly (fun x => (b x).drop (a x)) := by
  simpa only [unary_length] using Poly.drop.comp (Poly.pair ha hb)

/-- The outer loop places its trial length at the start of the tape.
    The inner loop varies the position in the direct product. -/
def inner (f : Bits → Bits) (w : Nat) (A : Attack) (k : Nat) : Univ.Trial := fun p =>
  let m := p.1.1.length
  let n := (fstB p.1.2.2).length
  let i := p.2.length
  let tape := sndB p.1.2.2
  let a := m*i
  let b := n-(a+m)
  let dummy := tape.take a ++ unary m ++ (tape.drop a).take b
  let coinsA := ((tape.drop a).drop b).take (coins k n)
  let challenge := inject f w i p.1.2.1 dummy
  block m i (A (unary n,challenge,coinsA))

theorem poly_inner {f : Bits → Bits} (hf : Poly f) (w : Nat) {A : Attack}
    (ha : Poly A) (k : Nat) : Poly (inner f w A k) := by
  have hm : UPoly (fun p : Input => p.1.1.length) := UPoly.len (Poly.fst.comp Poly.fst)
  have hi : UPoly (fun p : Input => p.2.length) := UPoly.len Poly.snd
  have ht : Poly (fun p : Input => p.1.2.2) := Poly.snd.comp (Poly.snd.comp Poly.fst)
  have hn := UPoly.len (poly_fstB.comp ht)
  have hr := poly_sndB.comp ht
  have hu := hm.mul hi
  have hv := hn.sub (hu.add hm)
  have hd := Poly.append.comp ((Poly.append.comp (Poly.pair (ptake hu hr) hm)).pair
    (ptake hv (pdrop hu hr)))
  have hc := ptake ((hn.add (UPoly.const 2)).pow k) (pdrop hv (pdrop hu hr))
  have hy := (poly_inject hf w).comp
    (Poly.snd.pair ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair hd))
  exact poly_block hm hi (ha.comp (Poly.pair hn (hy.pair hc)))

theorem block_room {m n w i : Nat} (hlo : m^(w+2) ≤ n) (hi : i < m^(w+1)) :
    m*i + m ≤ n := by
  rw [← Nat.mul_succ]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
  rwa [Nat.mul_comm, ← Nat.pow_succ]

theorem inner_correct {f : Bits → Bits} {A : Attack} {w k m n i : Nat}
    (hlo : m^(w+2) ≤ n) (hhi : n < (m+1)^(w+2)) (hi : i < m^(w+1))
    (x u v r s : Bits) (hx : x.length = m) (hu : u.length = m*i)
    (hv : v.length = n-(m*i+m)) (hr : r.length = coins k n)
    (hw : wins (batch f w) A n r (batch f w (u ++ x ++ v)) = true) :
    let z := inner f w A k ((unary m,f x,joinB (unary n) (u ++ v ++ r ++ s)),unary i)
    z.length = m ∧ f z = f x := by
  have hroom := block_room hlo hi
  let src := u ++ x ++ v
  have hs : src.length = n := by unfold src; simp only [List.length_append]; omega
  have hm' : block m i src = x := block_middle hu hx
  have hbase := base_eq w m n hlo hhi
  have hy : inject f w i (f x) (u ++ unary m ++ v) = batch f w src := by
    apply inject_eq (x := src)
    · simp only [src,List.length_append,unary_length,hx]
    · rw [hs,hbase,hm']
    · intro j _ hne
      rw [hs,hbase]
      exact block_other hu (unary_length m) hx hne
  let ans := A (unary n,batch f w src,r)
  have hw' : ans.length = n ∧ batch f w ans = batch f w src := of_decide_eq_true hw
  have hsuc : inner f w A k ((unary m,f x,joinB (unary n) (u ++ v ++ r ++ s)),unary i)
      = block m i ans := by
    have hu' : (u ++ v ++ r ++ s).take (m*i) = u := by
      rw [← hu, List.append_assoc, List.append_assoc, List.take_left]
    have hd : (u ++ v ++ r ++ s).drop (m*i) = v ++ (r ++ s) := by
      rw [← hu, List.append_assoc, List.append_assoc, List.drop_left]
    simp only [inner, fstB_joinB, sndB_joinB, unary_length, hu', hd, ← hv, ← hr,
      List.take_left, List.drop_left, hy]
    rfl
  simp only [hsuc]
  have ha : (block m i ans).length = m := by
    simp only [block, List.length_take, List.length_drop, hw'.1]
    omega
  have hg := batch_eq (f := f) (x := ans) (z := src) (w := w) (i := i)
    (hw'.1.trans hs.symm) hw'.2 (by rwa [hw'.1,hbase])
  rw [hw'.1,hbase,hm'] at hg
  exact ⟨ha,hg⟩

/-- A single adversary can use every position and every compatible length.
    We only need a pointwise implication for one successful trial at a time. -/
theorem attack {f : Bits → Bits} (hf : Poly f) (w : Nat) {A : Attack} (ha : Poly A) (k : Nat) :
    ∃ B : Attack, Poly B ∧ ∃ l, ∀ m n, m^(w+2) ≤ n → n < (m+1)^(w+2) →
      n + coins k n ≤ coins l m ∧ ∀ i, i < m^(w+1) → ∀ x u v r s : Bits,
      x.length=m → u.length=m*i → v.length=n-(m*i+m) → r.length=coins k n →
      wins (batch f w) A n r (batch f w (u ++ x ++ v)) = true →
      wins f B m (u ++ v ++ r ++ s) (f x) = true := by
  obtain ⟨C,hC,htrial⟩ := Univ.search (M := fun m => m^(w+1)) hf
    (poly_inner hf w ha k) ((UPoly.len Poly.ident).pow _)
  let outer : Univ.Trial := fun p => C (p.1.1, p.1.2.1, joinB p.2 p.1.2.2)
  have hp : Poly outer := hC.comp ((Poly.fst.comp Poly.fst).pair
    ((Poly.fst.comp (Poly.snd.comp Poly.fst)).pair
      (Poly.snd.joinB (Poly.snd.comp (Poly.snd.comp Poly.fst)))))
  obtain ⟨B,hB,hsearch⟩ := Univ.search (M := fun m => (m+1)^(w+2)) hf hp
    (((UPoly.len Poly.ident).add (UPoly.const 1)).pow _)
  obtain ⟨l,hl⟩ := Univ.tape_room (w+2) k
  refine ⟨B,hB,l,fun m n hlo hhi => ⟨hl m n
    (Nat.le_trans (Nat.le_of_lt hhi) (Nat.pow_le_pow_left (by omega) _)), ?_⟩⟩
  intro i hi x u v r s hx hu hv hr hw
  have hc := inner_correct hlo hhi hi x u v r s hx hu hv hr hw
  have hh := of_decide_eq_true (htrial m i (f x) (joinB (unary n) (u++v++r++s))
    (Nat.le_of_lt hi) hc.1 hc.2)
  exact hsearch m n (f x) _ (Nat.le_of_lt hhi) hh.1 hh.2

end OWF.Amp
