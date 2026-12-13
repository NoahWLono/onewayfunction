import OWF.IPCut

namespace OWF.IP

/-- One deterministic left-to-right scan with a fixed s-bit state.
    The transition and output rules may use arbitrary computation. -/
def Streams (s : Nat) (G : Bits → Bool) : Prop :=
  ∃ (init : Bits) (step : Bits → Bool → Bits) (out : Bits → Bool),
    init.length = s ∧ (∀ x b, x.length = s → (step x b).length = s) ∧
    ∀ w : Bits, G w = out (w.foldl step init)

/-- The state persists when the input is rewound. Each pass is allowed
    its own transition rule, indexed starting at zero. -/
def scans (step : Nat → Bits → Bool → Bits) (init w : Bits) : Nat → Bits
  | 0 => init
  | p+1 => scans (fun i => step (i+1)) (w.foldl (step 0) init) w p

def Passes (s p : Nat) (G : Bits → Bool) : Prop :=
  ∃ (init : Bits) (step : Nat → Bits → Bool → Bits) (out : Bits → Bool),
    init.length = s ∧ (∀ i x b, x.length = s → (step i x b).length = s) ∧
    ∀ w : Bits, G w = out (scans step init w p)

private theorem sendA {q s : Nat} (f : Bits → Bits) (hf : ∀ x, (f x).length = s)
    (H : Bits → Bits → Bits → Bool) (h : ∀ z : Bits, z.length = s → Talks q (H z)) :
    Talks (q+s) (fun x y => H (f x) x y) := by
  induction s generalizing f H with
  | zero =>
    have he (x : Bits) : f x = [] := List.length_eq_zero_iff.mp (hf x)
    simp only [he, Nat.add_zero]
    exact h [] rfl
  | succ s ih =>
    let g := fun x => (f x).head?.getD false
    have ht (x : Bits) : (f x).tail.length = s := by rw [List.length_tail,hf]; omega
    have branch (b : Bool) : Talks (q+s) (fun x y => H (b :: (f x).tail) x y) :=
      ih (fun x => (f x).tail) ht (fun z => H (b :: z))
        (fun z hz => h _ (by simp [hz]))
    have he : (fun x y => H (f x) x y) =
        (fun x y => if g x then H (true :: (f x).tail) x y else H (false :: (f x).tail) x y) := by
      funext x y
      have hx := hf x
      unfold g
      cases e : f x with
      | nil => rw [e] at hx; contradiction
      | cons b z => cases b <;> rfl
    rw [he, Nat.add_succ]
    exact .alice g (branch true) (branch false)

private theorem exchange {q : Nat} {F : Bits → Bits → Bool} (h : Talks q F) :
    Talks q (fun x y => F y x) := by
  induction h with
  | done b => exact .done b
  | alice g _ _ ha hb => exact .bob g ha hb
  | bob g _ _ ha hb => exact .alice g ha hb

private theorem sendB {q s : Nat} (f : Bits → Bits) (hf : ∀ x, (f x).length = s)
    (H : Bits → Bits → Bits → Bool) (h : ∀ z : Bits, z.length = s → Talks q (H z)) :
    Talks (q+s) (fun x y => H (f y) x y) :=
  exchange (sendA f hf (fun z x y => H z y x) (fun z hz => exchange (h z hz)))

private theorem announce (f : Bits → Bool) : Talks 1 (fun _ y => f y) := by
  have he : (fun _ : Bits => fun y => f y) =
      (fun _ : Bits => fun y => if f y then true else false) := by
    funext x y
    cases f y <;> rfl
  rw [he]
  exact .bob f (.done true) (.done false)

private theorem state_length {s : Nat} (step : Bits → Bool → Bits)
    (h : ∀ x b, x.length = s → (step x b).length = s)
    (w init : Bits) (hi : init.length = s) : (w.foldl step init).length = s := by
  induction w generalizing init with
  | nil => exact hi
  | cons b w ih => exact ih _ (h _ _ hi)

private theorem scans_protocol {s : Nat} (u v : Bits) (out : Bits → Bool) (p : Nat)
    (init : Bits) (step : Nat → Bits → Bool → Bits)
    (hi : init.length = s) (hs : ∀ i x b, x.length = s → (step i x b).length = s) :
    Talks ((2*p+1)*s+1) (fun x y => out (scans step init (u ++ (x++y) ++ v) (p+1))) := by
  induction p generalizing init step with
  | zero =>
    let a := fun x => (u ++ x).foldl (step 0) init
    have ha : ∀ x, (a x).length = s :=
      fun x => state_length _ (hs 0) _ _ hi
    have h := sendA a ha (fun z _ y => out ((y ++ v).foldl (step 0) z))
      (fun z _ => announce (fun y => out ((y ++ v).foldl (step 0) z)))
    simpa [scans,a,List.foldl_append,Nat.add_comm] using h
  | succ p ih =>
    let a := fun x => (u ++ x).foldl (step 0) init
    let b := fun z y => (y ++ v).foldl (step 0) z
    let rest := fun z x y => out (scans (fun j => step (j+1)) z (u ++ (x++y) ++ v) (p+1))
    have ha : ∀ x, (a x).length = s :=
      fun x => state_length _ (hs 0) _ _ hi
    have hb : ∀ z : Bits, z.length = s → ∀ y, (b z y).length = s :=
      fun z hz y => state_length _ (hs 0) _ _ hz
    have hr : ∀ z : Bits, z.length = s → Talks ((2*p+1)*s+1) (rest z) :=
      fun z hz => ih z (fun j => step (j+1)) hz (fun j => hs (j+1))
    have h := sendA a ha (fun z x y => rest (b z y) x y)
      (fun z hz => sendB (b z) (hb z hz) rest hr)
    rw [show (2*(p+1)+1)*s+1 = (2*p+1)*s+1+s+s by
      rw [show 2*(p+1)+1 = 2*p+1+1+1 by omega,Nat.succ_mul,Nat.succ_mul]
      omega]
    simpa only [rest,a,b,scans,List.foldl_append] using h

/-- The two parties transmit one complete state at each boundary crossing.
    Bob uses one final bit to announce the answer. -/
theorem passes_cuts {s p : Nat} {G : Bits → Bool} (h : Passes s (p+1) G) :
    Cuts ((2*p+1)*s+1) G := by
  obtain ⟨init,step,out,hi,hs,ho⟩ := h
  intro u v _
  exact ⟨_,scans_protocol u v out p init step hi hs, fun _ _ _ _ => (ho _).symm⟩

theorem stream_cuts {s : Nat} {G : Bits → Bool} (h : Streams s G) : Cuts (s+1) G := by
  obtain ⟨init,step,out,hi,hs,ho⟩ := h
  have hp : Passes s (0+1) G := ⟨init,fun _ => step,out,hi,fun _ => hs,ho⟩
  simpa using passes_cuts hp

end OWF.IP
