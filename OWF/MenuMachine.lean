import OWF.DecisionMachine

namespace OWF.Menu
open DecisionGame

/-- The first input chooses a program. The second gives the source length in unary. -/
def classifier (c : Nat) (p : Bits × Bits × Bits × Bits) : Bool :=
  decide (VM.eval (unary (coins c p.2.1.length), p.1,
    Univ.request p.2.1 p.2.2.1 p.2.2.2) = [true])

theorem classifier_poly (c : Nat) : Poly (classifier c) := by
  have hp : Poly (fun p : Bits × Bits × Bits × Bits => Univ.simulate c (p.2,p.1)) :=
    (Univ.poly_simulate c).comp (Poly.snd.pair Poly.fst)
  exact Poly.eqB.comp (hp.pair (Poly.const [true]))

/-- A single program and clock agree with a given efficient classifier on
    every example and every tape of the prescribed length. -/
theorem complete {A : Test} (ha : Poly A) (l : Nat) :
    ∃ i c : Nat, ∀ N : Nat, ∀ x r : Bits, x.length = N → r.length = coins l N →
      classifier c (unary i,unary N,exampleView Univ.universal x,r) =
        A (unary N,exampleView Univ.universal x,r) := by
  obtain ⟨a,hc,rfl⟩ := TM.classify_complete ha
  obtain ⟨i,e,he⟩ := VM.eval_complete (VM.compile (TM.computes_iff.mp hc))
  have hp := Poly.size.joinB ((poly_exampleView Univ.universal_poly).joinB (Univ.poly_coins l))
  obtain ⟨d,hd⟩ := hp.growth
  refine ⟨i,d*e,fun N x r hx hr => ?_⟩
  have hl : (Univ.request (unary N) (exampleView Univ.universal x) r).length + 2 ≤ (N+2)^d := by
    simpa only [Univ.request,weight_bits,joinB_length,unary_length,hx,hr] using hd x
  have fit : ((Univ.request (unary N) (exampleView Univ.universal x) r).length + 2)^e
      ≤ coins (d*e) N := by
    rw [coins,Nat.pow_mul]
    exact Nat.pow_le_pow_left hl _
  simp only [classifier,unary_length,he _ _ fit,TM.classify]

private theorem W_ext (n : Nat) {f g : Bits → Nat}
    (h : ∀ x : Bits, x.length = n → f x = g x) : W n f = W n g :=
  congrArg List.sum (List.map_congr_left (fun x hx => h x (mem_words.mp hx)))

theorem transfer {A : Test} (ha : Poly A) (l : Nat) :
    ∃ i c : Nat, ∀ N : Nat,
      played (exampleView Univ.universal) exampleLabel N (coins l N)
        (fun y r => classifier c (unary i,unary N,y,r)) =
      played (exampleView Univ.universal) exampleLabel N (coins l N)
        (fun y r => A (unary N,y,r)) := by
  obtain ⟨i,c,h⟩ := complete ha l
  refine ⟨i,c,fun N => ?_⟩
  unfold played
  apply W_ext
  intro x hx
  apply W_ext
  intro r hr
  simp only [h N x r hx hr]

end OWF.Menu
