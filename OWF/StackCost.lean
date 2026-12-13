import OWF.StackMoves
import OWF.UTrace

namespace OWF.Stacks
open VM

variable {X Y Z : Type} [Represent X] [Represent Y] [Represent Z]

/-- A clean computation on encoded inputs, with a common polynomial bound
    on running time and output length for all inputs up to a given size. -/
def Builds (f : X → Y) : Prop :=
  ∃ c : Cmd, ∃ p : Nat → Nat, Rate p ∧
    ∀ n (x : X), (enc x).length ≤ n → (enc (f x)).length ≤ p n ∧
      Within c (enc x ::: empty) (enc (f x) ::: empty) (p n)

theorem Builds.ident : Builds (fun x : X => x) := by
  refine ⟨.skip,_,Rate.base.add (Rate.const 1),fun n x hx => ⟨by dsimp only; omega,?_⟩⟩
  exact Within.skip.weaken (by omega)

def pushWord : Bits → Cmd
  | [] => .skip
  | b :: x => pushWord x ;;ₛ .push 0 b

theorem pushWord_spec (x : Bits) :
    Within (pushWord x) ([] ::: empty) (x ::: empty) (x.length+1) := by
  induction x with
  | nil => exact .skip
  | cons b x ih =>
    simpa only [pushWord,put_zero,cons_zero,List.length_cons] using
      ih.seq (Within.push 0 b)

theorem Builds.constant (z : Y) : Builds (fun _ : X => z) := by
  refine ⟨clear 0 ;;ₛ pushWord (enc z),_,
    ((Rate.const 2).mul Rate.base).add (Rate.const ((enc z).length+2)),fun n x hx =>
    ⟨by dsimp only; omega,?_⟩⟩
  have h := clear_spec (enc x ::: empty) 0
  simp only [put_zero,cons_zero] at h
  exact (h.seq (pushWord_spec (enc z))).weaken (by omega)

theorem Builds.comp {f : Y → Z} {g : X → Y} (hf : Builds f) (hg : Builds g) :
    Builds (fun x => f (g x)) := by
  obtain ⟨a,p,hp,ha⟩ := hf
  obtain ⟨b,q,hq,hb⟩ := hg
  refine ⟨b ;;ₛ a,_,hq.add (hp.comp hq),fun n x hx => ?_⟩
  obtain ⟨h,hw⟩ := hb n x hx
  obtain ⟨h',hw'⟩ := ha _ (g x) h
  exact ⟨by dsimp only; omega,hw.seq hw'⟩

theorem dup_spec (x : Bits) :
    Within (copy 0 1 2) (x ::: empty) (x ::: x ::: empty) (12*x.length+2) := by
  have h := copy_spec (x ::: [] ::: empty) 0 1 2 (by decide) (by decide) (by decide) rfl
  simp only [cons_zero,cons_succ,List.append_nil,put_zero,put_succ] at h
  rwa [← empty_cons] at h

theorem clear_second (x y : Bits) :
    Within (clear 1) (x ::: y ::: empty) (x ::: empty) (2*y.length+1) := by
  simpa only [cons_zero,cons_succ,put_zero,put_succ,← empty_cons] using
    clear_spec (x ::: y ::: empty) 1

theorem Builds.branch {p : X → Bool} {f g : X → Y}
    (hp : Builds p) (hf : Builds f) (hg : Builds g) :
    Builds (fun x => if p x then f x else g x) := by
  obtain ⟨a,r,hr,ha⟩ := hp
  obtain ⟨b,s,hs,hb⟩ := hf
  obtain ⟨c,t,ht,hc⟩ := hg
  let yes := clear 1 ;;ₛ b
  let no := clear 1 ;;ₛ c
  refine ⟨copy 0 1 2 ;;ₛ lift a ;;ₛ .test 1 (some true) yes no, _,
    (((((Rate.const 12).mul Rate.base).add (Rate.const 6)).add hr).add hs).add ht,
    fun n x hx => ?_⟩
  obtain ⟨_,hw⟩ := ha n x hx
  have hd := dup_spec (enc x)
  cases he : p x with
  | false =>
    simp only [he,enc_flag,Bool.false_eq_true,↓reduceIte] at hw ⊢
    obtain ⟨h,hc'⟩ := hc n x hx
    have hno : Within (.test 1 (some true) yes no) (enc x ::: [] ::: empty)
        (enc (g x) ::: empty) (1+t n+1) :=
      .no (by simp) ((clear_second _ []).seq hc')
    exact ⟨by omega,(hd.seq ((hw.lift _).seq hno)).weaken (by omega)⟩
  | true =>
    simp only [he,enc_flag,↓reduceIte] at hw ⊢
    obtain ⟨h,hb'⟩ := hb n x hx
    have hyes : Within (.test 1 (some true) yes no) (enc x ::: [true] ::: empty)
        (enc (f x) ::: empty) (3+s n+1) :=
      .yes rfl ((clear_second _ [true]).seq hb')
    exact ⟨by omega,(hd.seq ((hw.lift _).seq hyes)).weaken (by omega)⟩

end OWF.Stacks
