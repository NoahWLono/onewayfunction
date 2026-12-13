import OWF.StackProduct

namespace OWF.Stacks
open VM

variable {X : Type} [Represent X]

/-- With the counter stored in front, the body can work on an independent
    suffix. The first stack in that suffix preserves the original input. -/
private def body (a : Cmd) : Cmd :=
  .pop 0 ;;ₛ lift (copy 0 2 3 ;;ₛ lift (swap01 ;;ₛ glue ;;ₛ a))

private theorem duplicateBehind (x z : Bits) :
    Within (copy 0 2 3) (x ::: z ::: empty) (x ::: z ::: x ::: empty) (12*x.length+2) := by
  have h := copy_spec (x ::: z ::: [] ::: empty) 0 2 3
    (by decide) (by decide) (by decide) rfl
  simp only [cons_zero,cons_succ,put_zero,put_succ,List.append_nil] at h
  rwa [← empty_cons] at h

private theorem body_spec (b : Bool) (r x z y : Bits) {a : Cmd} {t : Nat}
    (h : Within a (joinB x z ::: empty) (y ::: empty) t) :
    Within (body a) ((b::r) ::: x ::: z ::: empty) (r ::: x ::: y ::: empty)
      (160*(x.length+z.length+1)+t) := by
  have hpop := Within.pop (s := (b::r) ::: x ::: z ::: empty) 0
  simp only [cons_zero,put_zero,List.tail_cons] at hpop
  have h1 := (swap01_spec z x).seq ((glue_spec x z).seq h)
  have h2 := (duplicateBehind x z).seq (h1.lift x)
  exact (hpop.seq (h2.lift _)).weaken (by omega)

private theorem repeat_spec (a : Cmd) (x : Bits) (state : Nat → Bits) (m t : Nat)
    (h : ∀ i : Nat, i < m → ∀ (b : Bool) (r : Bits),
      Within (body a) ((b::r) ::: x ::: state i ::: empty)
        (r ::: x ::: state (i+1) ::: empty) t)
    (r : Bits) (i : Nat) (hi : i + r.length = m) :
    Within (.loop 0 (body a)) (r ::: x ::: state i ::: empty)
      ([] ::: x ::: state m ::: empty) (r.length*(t+1)+1) := by
  induction r generalizing i with
  | nil =>
    rw [show i = m by simpa using hi]
    exact (Within.done rfl).weaken (by simp)
  | cons b r ih =>
    rw [List.length_cons] at hi ⊢
    have g := h i (by omega) b r
    have f := ih (i+1) (by omega)
    exact (Within.more (by simp) g f).weaken (by rw [Nat.succ_mul]; omega)

private def setup (a b : Cmd) : Cmd :=
  copy 0 1 2 ;;ₛ lift a ;;ₛ swap01 ;;ₛ lift (copy 0 1 2 ;;ₛ lift b)

private theorem setup_spec {a b : Cmd} {x r z : Bits} {t u : Nat}
    (ha : Within a (x ::: empty) (r ::: empty) t)
    (hb : Within b (x ::: empty) (z ::: empty) u) :
    Within (setup a b) (x ::: empty) (r ::: x ::: z ::: empty)
      (70*(x.length+1+t+r.length+u)) := by
  have h := ((dup_spec x).seq (hb.lift x)).lift r
  exact ((dup_spec x).seq ((ha.lift _).seq ((swap01_spec _ _).seq h))).weaken (by omega)

private theorem finish_spec (x z : Bits) :
    Within (swap02 ;;ₛ clear 1) ([] ::: x ::: z ::: empty) (z ::: empty)
      (50*(x.length+z.length+1)) := by
  have h := swap02_spec [] x z
  rw [← empty_cons] at h
  exact (h.seq (clear_second _ _)).weaken (by simp only [List.length_nil]; omega)

theorem Builds.loop {ticks init cap : X → Bits} {step : X × Bits → Bits}
    (ht : Builds ticks) (hi : Builds init) (hc : Builds cap) (hs : Builds step)
    (hcap : ∀ x i, i ≤ (ticks x).length →
      (iterateBits step x (init x) i).length ≤ (cap x).length) :
    Builds (fun x => iterateBits step x (init x) (ticks x).length) := by
  obtain ⟨a,p,hp,ha⟩ := ht
  obtain ⟨b,q,hq,hb⟩ := hi
  obtain ⟨_,s,hsize,hc⟩ := hc
  obtain ⟨d,u,hu,hd⟩ := hs
  let cost := fun n => 160*(n+s n+1) + u (2*n+1+s n)
  have hcost : Rate cost :=
    ((Rate.const 160).mul ((Rate.base.add hsize).add (Rate.const 1))).add
      (hu.comp ((((Rate.const 2).mul Rate.base).add (Rate.const 1)).add hsize))
  let r := fun n => 200*(n+1+p n+q n+s n) + (p n*(cost n+1)+1)
  have hr : Rate r :=
    ((Rate.const 200).mul ((((Rate.base.add (Rate.const 1)).add hp).add hq).add hsize)).add
      ((hp.mul (hcost.add (Rate.const 1))).add (Rate.const 1))
  refine ⟨setup a b ;;ₛ .loop 0 (body d) ;;ₛ (swap02 ;;ₛ clear 1), r,hr,fun n x hx => ?_⟩
  obtain ⟨lh,wh⟩ := ha n x hx
  obtain ⟨_,wi⟩ := hb n x hx
  have lc := (hc n x hx).1
  simp only [enc_bits] at lh wh wi lc ⊢
  let m := (ticks x).length
  let v := iterateBits step x (init x)
  have lv (i : Nat) (hi : i ≤ m) : (v i).length ≤ s n := Nat.le_trans (hcap x i hi) lc
  have hm := lv m (Nat.le_refl _)
  have hstep (i : Nat) (hi : i < m) (b : Bool) (z : Bits) :
      Within (body d) ((b::z) ::: enc x ::: v i ::: empty)
        (z ::: enc x ::: v (i+1) ::: empty) (cost n) := by
    have l := lv i (Nat.le_of_lt hi)
    have henc : (enc (x,v i)).length ≤ 2*n+1+s n := by
      simp only [enc_pair,enc_bits,joinB_length]; omega
    have hw := (hd _ (x,v i) henc).2
    simp only [enc_pair,enc_bits] at hw
    exact (body_spec b z (enc x) (v i) (step (x,v i)) hw).weaken (by unfold cost; omega)
  have hw := repeat_spec d (enc x) v m (cost n) hstep (ticks x) 0 (by simp [m])
  have htotal := (setup_spec wh wi).seq (hw.seq (finish_spec (enc x) (v m)))
  have big := Nat.mul_le_mul_right (cost n+1) lh
  change (v m).length ≤ r n ∧ _
  exact ⟨by unfold r; omega,htotal.weaken (by unfold r; omega)⟩

end OWF.Stacks
