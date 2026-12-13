import OWF.UTrace
import OWF.ULoop

namespace OWF.VM
variable {X Y Z : Type} [Represent X] [Represent Y] [Represent Z]

theorem Compiles.comp {f : Y → Z} {g : X → Y} (hf : Compiles f) (hg : Compiles g) :
    Compiles (fun x => f (g x)) := by
  intro k
  obtain ⟨a,p,hp,ha⟩ := hf k
  obtain ⟨b,q,hq,hb⟩ := hg a
  refine ⟨b,_,hq.add (hp.comp hq),fun n x s hx => ?_⟩
  have h := hb n x s hx
  exact (h.concat (ha (q n) (g x) s (out_le h))).widen (by omega) (by omega)

theorem Compiles.pair {f : X → Y} {g : X → Z} (hf : Compiles f) (hg : Compiles g) :
    Compiles (fun x => (f x,g x)) := by
  intro k
  obtain ⟨a,p,hp,ha⟩ := hg (instr mkPair [] k)
  obtain ⟨b,q,hq,hb⟩ := hf (instr swap [] a)
  let c := instr dup [] b
  refine ⟨c,_,(Rate.const 8).mul (((Rate.base.add hp).add hq).add
    (Rate.const (a.length+b.length+c.length+k.length+swap+mkPair+3))),fun n x s hx => ?_⟩
  have h1 := Runs.one (vmStep_dup b (enc x) s)
  have h2 := hb n x (joinB (enc x) s) hx
  have h3 := Runs.one (vmStep_swap a (enc (f x)) (enc x) s)
  have h4 := ha n x (joinB (enc (f x)) s) hx
  have h5 := Runs.one (vmStep_mkPair k (enc (g x)) (enc (f x)) s)
  have of' := out_le h2
  have og := out_le h4
  apply ((((h1.concat h2).concat h3).concat h4).concat h5).widen
  · omega
  · simp only [Nat.max_le,c,state_length,instr_length,joinB_length,List.length_nil]
    omega

theorem Compiles.choice {b : X → Bool} {f g : X → Y}
    (hb : Compiles b) (hf : Compiles f) (hg : Compiles g) :
    Compiles (fun x => if b x then f x else g x) := by
  intro k
  obtain ⟨a,p,hp,ha⟩ := hf k
  obtain ⟨d,u,hu,hd⟩ := hg k
  obtain ⟨c,q,hq,hc⟩ := hb (instr branch a d)
  refine ⟨instr dup [] c,_,(Rate.const 12).mul ((((Rate.base.add hp).add hu).add hq).add
    (Rate.const (a.length+d.length+c.length+dup+branch+2))),fun n x s hx => ?_⟩
  have h1 := Runs.one (vmStep_dup c (enc x) s)
  have h2 := hc n x (joinB (enc x) s) hx
  have h3 := Runs.one (vmStep_branch a d (enc (b x)) (enc x) s)
  have h4 := (h1.concat h2).concat h3
  cases he : b x
  · simp only [enc_flag, he, Bool.false_eq_true, ↓reduceIte, show ([] : Bits) ≠ [true] by decide] at h4 ⊢
    apply (h4.concat (hd n x s hx)).widen
    · omega
    · simp only [Nat.max_le,state_length,instr_length,joinB_length,List.length_nil]
      omega
  · simp only [enc_flag, he, ↓reduceIte] at h4 ⊢
    apply (h4.concat (ha n x s hx)).widen
    · omega
    · simp only [Nat.max_le,state_length,instr_length,joinB_length,List.length_cons,List.length_nil]
      omega

theorem Compiles.id : Compiles (fun x : X => x) := by
  intro k
  refine ⟨k,_,((Rate.const 2).mul Rate.base).add (Rate.const (2*k.length+2)),
    fun n x s hx => Runs.stop ?_⟩
  rw [state_length]; omega

theorem Compiles.fst : Compiles (fun x : X × Y => x.1) := by
  refine primitive fstOp [] ?_ _ Rate.base ?_
  · rintro k ⟨x,y⟩ s; simp
  rintro n ⟨x,y⟩ h
  simp only [enc_pair,joinB_length] at h ⊢
  omega

theorem Compiles.snd : Compiles (fun x : X × Y => x.2) := by
  refine primitive sndOp [] ?_ _ Rate.base ?_
  · rintro k ⟨x,y⟩ s; simp
  rintro n ⟨x,y⟩ h
  simp only [enc_pair,joinB_length] at h ⊢
  omega

theorem Compiles.const (y : Y) : Compiles (fun _ : X => y) :=
  primitive constOp (enc y) (fun k x s => vmStep_constOp (enc y) k (enc x) s) _
    (Rate.const (enc y).length) (fun _ _ _ => Nat.le_refl _)

theorem Compiles.eqB : Compiles (fun x : Bits × Bits => decide (x.1 = x.2)) := by
  apply primitive eqOp [] _ _ (Rate.const 1)
  · intro n x _; simp [enc_flag]; split <;> simp
  · rintro k ⟨x,y⟩ s
    simp

theorem Compiles.size : Compiles (fun x : Bits => unary x.length) :=
  primitive sizeOp [] (fun k x s => vmStep_sizeOp k x s) _ Rate.base
    (fun n x h => by simpa using h)

theorem Compiles.append : Compiles (fun x : Bits × Bits => x.1 ++ x.2) := by
  refine primitive appendOp [] ?_ _ Rate.base ?_
  · rintro k ⟨x,y⟩ s; simp
  rintro n ⟨x,y⟩ h
  simp at h ⊢
  omega

theorem Compiles.take : Compiles (fun x : Bits × Bits => x.2.take x.1.length) := by
  refine primitive takeOp [] ?_ _ Rate.base ?_
  · rintro k ⟨x,y⟩ s; simp
  rintro n ⟨x,y⟩ h
  simp at h ⊢
  omega

theorem Compiles.drop : Compiles (fun x : Bits × Bits => x.2.drop x.1.length) := by
  refine primitive dropOp [] ?_ _ Rate.base ?_
  · rintro k ⟨x,y⟩ s; simp
  rintro n ⟨x,y⟩ h
  simp at h ⊢
  omega

theorem Compiles.smash : Compiles (fun x : Bits × Bits => unary (x.1.length * x.2.length)) := by
  refine primitive smashOp [] ?_ _
    (Rate.base.mul Rate.base) ?_
  · rintro k ⟨x,y⟩ s; simp
  rintro n ⟨x,y⟩ h
  simp at h ⊢
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Compile each program of the algebra for arbitrary continuations.
    No bound on the code size uniform in the program is required. -/
theorem compile {f : X → Y} (hf : Poly f) : Compiles f := by
  induction hf with
  | ident => exact .id
  | fst => exact .fst
  | snd => exact .snd
  | pair _ _ h g => exact h.pair g
  | comp _ _ h g => exact h.comp g
  | const s => exact .const s
  | flag b => exact .const b
  | branch _ _ _ p h g => exact p.choice h g
  | eqB => exact .eqB
  | size => exact .size
  | append => exact .append
  | take => exact .take
  | drop => exact .drop
  | smash => exact .smash
  | loop _ _ _ _ hb t i c s => exact Compiles.iter t i c s hb

end OWF.VM
