import OWF.Tape
import OWF.TapeBounds
import OWF.TapeCodec
import OWF.UArith

/-!
## Simulating a fixed tape machine in the function algebra

A finite control table mentions only finitely many tape indices. Store
their enclosing prefix in reverse order in a right-associated sequence
of pairs. The encoded suffix is never doubled by the pairing convention.
-/

namespace OWF.TM

private def store : Nat → Bank → Bits
  | 0, _ => []
  | r+1, s => joinB (encTape (s r)) (store r s)

private def save (r : Nat) (p : Config) : Bits :=
  joinB (unary p.1) (store r p.2)

private theorem store_bound (r n : Nat) (s : Bank)
    (h : ∀ i, (s i).left.length + (s i).right.length ≤ n) :
    (store r s).length ≤ r * (16*(n+1)+1) := by
  induction r with
  | zero => simp [store]
  | succ r ih =>
    have h₁ := h r
    have h₂ := encTape_bound (s r)
    rw [store, joinB_length, Nat.succ_mul r]
    omega

private def lookup : Nat → Nat → Bits → Bits
  | 0, _, _ => []
  | r+1, i, b => if r = i then fstB b else lookup r i (sndB b)

private theorem lookup_poly (r i : Nat) : Poly (lookup r i) := by
  induction r with
  | zero => exact Poly.const []
  | succ r ih =>
    change Poly (fun b => lookup (r+1) i b)
    simp only [lookup]
    by_cases h : r = i
    · simp only [h, ↓reduceIte]
      exact poly_fstB
    · simp only [h, ↓reduceIte]
      exact ih.comp poly_sndB

private theorem lookup_store (r i : Nat) (s : Bank) (hi : i < r) :
    lookup r i (store r s) = encTape (s i) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [lookup, store]
    split
    · next h => rw [fstB_joinB, h]
    · rw [sndB_joinB]
      exact ih (by omega)

private def modifySlot (d : Bits → Bits) : Nat → Nat → Bits → Bits
  | 0, _, _ => []
  | r+1, i, b =>
    if r = i then joinB (d (fstB b)) (sndB b)
    else joinB (fstB b) (modifySlot d r i (sndB b))

private theorem modify_poly {d : Bits → Bits} (hd : Poly d) (r i : Nat) :
    Poly (modifySlot d r i) := by
  induction r with
  | zero => exact Poly.const []
  | succ r ih =>
    change Poly (fun b => modifySlot d (r+1) i b)
    simp only [modifySlot]
    by_cases h : r = i
    · simp only [h, ↓reduceIte]
      exact (hd.comp poly_fstB).joinB poly_sndB
    · simp only [h, ↓reduceIte]
      exact poly_fstB.joinB (ih.comp poly_sndB)

private theorem store_put_high (r i : Nat) (s : Bank) (v : Tape) (hi : r ≤ i) :
    store r (put s i v) = store r s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : put s i v r = s r := if_neg (by omega)
    rw [store, h, ih (by omega), store]

private theorem modify_store {d : Bits → Bits} {move : Tape → Tape}
    (hd : ∀ t, d (encTape t) = encTape (move t))
    (r i : Nat) (s : Bank) (hi : i < r) :
    modifySlot d r i (store r s) = store r (put s i (move (s i))) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [modifySlot, store, store]
    split
    · next h =>
      subst r
      rw [fstB_joinB, sndB_joinB, hd, store_put_high i i s _ (Nat.le_refl _)]
      simp [put]
    · next h =>
      have he : put s i (move (s i)) r = s r := if_neg h
      rw [fstB_joinB, sndB_joinB, ih (by omega), he]

/-- Every physical move or write changes just one statically selected tape. -/
private theorem move_sim (move : Tape → Tape)
    (h : ∃ d : Bits → Bits, Poly d ∧ ∀ t, d (encTape t) = encTape (move t))
    (r i k : Nat) (hi : i < r) :
    ∃ a : Bits → Bits, Poly a ∧ ∀ p : Config,
      a (save r p) = save r (k, put p.2 i (move (p.2 i))) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨_,(Poly.const (unary k)).joinB ((modify_poly hd r i).comp poly_sndB), ?_⟩
  intro p
  simp only [save, sndB_joinB, modify_store he r i _ hi]

private def need : Op → Nat
  | .left i _ | .right i _ | .write i _ _ | .test i _ _ _ => i+1
  | .jump _ | .halt => 0

private theorem act_sim (o : Op) (r : Nat) (hr : need o ≤ r) :
    ∃ a : Bits → Bits, Poly a ∧ ∀ p : Config, a (save r p) = save r (act o p) := by
  cases o with
  | left i k => exact move_sim Tape.goLeft poly_left r i k hr
  | right i k => exact move_sim Tape.goRight poly_right r i k hr
  | write i c k => exact move_sim (fun t => t.write c) (poly_write c) r i k hr
  | test i c y n =>
    obtain ⟨d,hd,he⟩ := poly_read c
    have hp := hd.comp ((lookup_poly r i).comp poly_sndB)
    refine ⟨_,(Poly.branch hp (Poly.const (unary y)) (Poly.const (unary n))).joinB
      poly_sndB, ?_⟩
    intro p
    simp only [save, sndB_joinB, lookup_store r i _ hr, he, act, decide_eq_true_eq]
    split <;> rfl
  | jump k =>
    refine ⟨_, (Poly.const (unary k)).joinB poly_sndB, ?_⟩
    intro p
    simp only [save, sndB_joinB, act]
  | halt => exact ⟨_,Poly.ident,fun _ => rfl⟩

private theorem enough (M : Machine) : ∃ r : Nat, 0 < r ∧ ∀ o ∈ M, need o ≤ r := by
  induction M with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons o M ih =>
    obtain ⟨r,hr,h⟩ := ih
    refine ⟨max r (need o),by omega,?_⟩
    intro op hop
    rcases List.mem_cons.mp hop with rfl | hm
    · omega
    · have := h op hm
      omega

/-- The entry at pc is found by comparing it with the address of each
instruction in the finite control table. Off-table addresses halt. -/
private def dispatch : Machine → Nat → Nat → Op
  | [], _, _ => .halt
  | o :: M, base, pc => if base = pc then o else dispatch M (base+1) pc

private theorem dispatch_fetch (M : Machine) (base pc : Nat) :
    dispatch M base (base + pc) = fetch M pc := by
  induction M generalizing base pc with
  | nil => simp [dispatch, fetch]
  | cons o M ih =>
    cases pc with
    | zero => simp [dispatch, fetch]
    | succ pc =>
      rw [dispatch, if_neg (by omega), show base + (pc+1) = base+1+pc by omega, ih]
      simp [fetch]

private theorem table_sim (M : Machine) (r : Nat) (hr : ∀ o ∈ M, need o ≤ r)
    (base : Nat) : ∃ a : Bits → Bits, Poly a ∧ ∀ p : Config,
      a (save r p) = save r (act (dispatch M base p.1) p) := by
  induction M generalizing base with
  | nil => exact ⟨_,Poly.ident,fun _ => rfl⟩
  | cons o M ih =>
    obtain ⟨a,ha,hea⟩ := act_sim o r (hr o List.mem_cons_self)
    obtain ⟨b,hb,heb⟩ := ih (fun i hi => hr i (List.mem_cons_of_mem _ hi)) (base+1)
    have hp := Poly.eqB.comp ((Poly.const (unary base)).pair poly_fstB)
    refine ⟨_, Poly.branch hp ha hb, ?_⟩
    intro p
    have he : (unary base = fstB (save r p)) ↔ base = p.1 := by
      simp only [save, fstB_joinB]
      exact ⟨fun h => by simpa using congrArg List.length h, congrArg unary⟩
    simp only [he, decide_eq_true_eq, dispatch, hea, heb]
    split <;> rfl

private theorem step_sim (M : Machine) :
    ∃ r : Nat, 0 < r ∧ ∃ d : Bits → Bits, Poly d ∧ ∀ p : Config,
      d (save r p) = save r (step M p) := by
  obtain ⟨r,hr,ho⟩ := enough M
  obtain ⟨d,hd,he⟩ := table_sim M r ho 0
  refine ⟨r,hr,d,hd,fun p => ?_⟩
  have hh := dispatch_fetch M 0 p.1
  rw [Nat.zero_add] at hh
  rw [he, hh, step]

private theorem start_poly (r : Nat) : Poly (fun x => save r (start x)) := by
  have h : Poly (fun x => store r (start x).2) := by
    induction r with
    | zero => exact Poly.const []
    | succ r ih =>
      have hs : Poly (fun x => encTape ((start x).2 r)) := by
        by_cases h : r = 0
        · simpa only [start, h, ↓reduceIte] using poly_word
        · simp only [start, h, ↓reduceIte]
          exact Poly.const _
      exact hs.joinB ih
  exact (Poly.const (unary 0)).joinB h

/-- Run exactly the guaranteed time budget. A halted state is stationary.
The head positions and the amount of stored tape data grow at most
linearly in the number of transitions. -/
theorem to_poly {f : Bits → Bits} (h : Computes f) : Poly f := by
  obtain ⟨M,k,hm⟩ := h
  obtain ⟨r,hr,d,hd,he⟩ := step_sim M
  obtain ⟨C,hC⟩ := run_bound M
  let budget := fun x : Bits => (x.length+2)^k
  let cap := fun x : Bits => 2*C+1 + r*(16*(x.length + budget x + 1)+1)
  let init := fun x : Bits => save r (start x)
  let body := fun z : Bits × Bits => d z.2
  have ht : UPoly budget := ((UPoly.len Poly.ident).add (UPoly.const 2)).pow k
  have hc : UPoly cap :=
    (UPoly.const (2*C+1)).add ((UPoly.const r).mul
      (((UPoly.const 16).mul (((UPoly.len Poly.ident).add ht).add
        (UPoly.const 1))).add (UPoly.const 1)))
  have hi (x : Bits) (i : Nat) :
      iterateBits body x (init x) i = save r (run M (start x) i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterateBits, ih, run]; exact he _
  have hb (x : Bits) (i : Nat) (hle : i ≤ (unary (budget x)).length) :
      (iterateBits body x (init x) i).length ≤ (unary (cap x)).length := by
    rw [unary_length] at hle
    obtain ⟨hpc,htapes⟩ := hC x i
    rw [hi, save, joinB_length, unary_length, unary_length]
    apply Nat.add_le_add
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hpc) _
    · exact store_bound r (x.length + budget x) _
        (fun j => Nat.le_trans (htapes j) (Nat.add_le_add_left hle _))
  have hp : Poly (fun x => save r (run M (start x) (budget x))) := by
    have hp' := Poly.loop (init := init) (step := body) ht (start_poly r) hc (hd.comp Poly.snd) hb
    simpa only [unary_length, hi] using hp'
  obtain ⟨out,ho,hout⟩ := poly_decode
  have hfinal : (fun x =>
      out (lookup r 0 (sndB (save r (run M (start x) (budget x)))))) = f := by
    funext x
    obtain ⟨t,ht',hh,hf⟩ := hm x
    have he' := halted_run hh (show t ≤ budget x from ht')
    simp only [he', save, sndB_joinB, lookup_store r 0 _ hr, hout]
    exact hf
  rw [← hfinal]
  exact ho.comp ((lookup_poly r 0).comp (poly_sndB.comp hp))

end OWF.TM
