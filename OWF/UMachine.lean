import OWF.Codec
import OWF.Poly

/-!
## A stack interpreter with a polynomial one-step transition

Code and stack are self-delimiting pairs. A branch carries one complete
continuation and falls through to the other. The loop saves its own code
on the stack while executing the body. An empty program is stationary.
-/

namespace OWF.VM

def dup := 1
def swap := 2
def mkPair := 3
def fstOp := 4
def sndOp := 5
def constOp := 6
def eqOp := 7
def sizeOp := 8
def appendOp := 9
def takeOp := 10
def dropOp := 11
def smashOp := 12
def branch := 13
def loop := 14
def ret := 15

def instr (op : Nat) (arg rest : Bits) := joinB (joinB (unary op) arg) rest
def state (code top rest : Bits) := joinB code (joinB top rest)

private def exec (op arg k top rest : Bits) : Bits :=
  if decide (op = unary dup) then state k top (joinB top rest)
  else if decide (op = unary swap) then state k (fstB rest) (joinB top (sndB rest))
  else if decide (op = unary mkPair) then state k (joinB (fstB rest) top) (sndB rest)
  else if decide (op = unary fstOp) then state k (fstB top) rest
  else if decide (op = unary sndOp) then state k (sndB top) rest
  else if decide (op = unary constOp) then state k arg rest
  else if decide (op = unary eqOp) then
    state k (if decide (fstB top = sndB top) then [true] else []) rest
  else if decide (op = unary sizeOp) then state k (unary top.length) rest
  else if decide (op = unary appendOp) then state k (fstB top ++ sndB top) rest
  else if decide (op = unary takeOp) then state k ((sndB top).take (fstB top).length) rest
  else if decide (op = unary dropOp) then state k ((sndB top).drop (fstB top).length) rest
  else if decide (op = unary smashOp) then
    state k (unary ((fstB top).length * (sndB top).length)) rest
  else if decide (op = unary branch) then
    state (if decide (top = [true]) then arg else k) (fstB rest) (sndB rest)
  else if decide (op = unary loop) then
    if decide (top = []) then state k (fstB rest) (sndB (sndB rest))
    else state arg (joinB (fstB (sndB rest)) (fstB rest))
      (joinB (top.drop 1) (joinB (fstB (sndB rest))
        (joinB (instr loop arg k) (sndB (sndB rest)))))
  else if decide (op = unary ret) then
    state (fstB (sndB (sndB rest))) (fstB rest)
      (joinB top (joinB (fstB (sndB rest)) (sndB (sndB (sndB rest)))))
  else state [] top rest

def vmStep (s : Bits) : Bits :=
  let code := fstB s
  let stack := sndB s
  if decide (code = []) then s
  else exec (fstB (fstB code)) (sndB (fstB code)) (sndB code) (fstB stack) (sndB stack)

private theorem exec_instr (op : Nat) (a k x r : Bits) :
    vmStep (state (instr op a k) x r) = exec (unary op) a k x r := by
  have hn : joinB (joinB (unary op) a) k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
  simp [vmStep, state, instr, hn]

private theorem unary_eq (a b : Nat) : unary a = unary b ↔ a = b :=
  ⟨fun h => by simpa using congrArg List.length h, congrArg unary⟩

section

attribute [local simp] exec_instr exec unary_eq dup swap mkPair fstOp sndOp constOp eqOp
  sizeOp appendOp takeOp dropOp smashOp branch loop ret

@[simp] theorem vmStep_empty (x r : Bits) :
    vmStep (state [] x r) = state [] x r := by simp [vmStep, state]

@[simp] theorem vmStep_dup (k x r : Bits) :
    vmStep (state (instr dup [] k) x r) =
      state k x (joinB x r) := by
  simp

@[simp] theorem vmStep_swap (k x y r : Bits) :
    vmStep (state (instr swap [] k) x (joinB y r)) =
      state k y (joinB x r) := by
  simp

@[simp] theorem vmStep_mkPair (k x y r : Bits) :
    vmStep (state (instr mkPair [] k) x (joinB y r)) =
      state k (joinB y x) r := by
  simp

@[simp] theorem vmStep_fstOp (k x y r : Bits) :
    vmStep (state (instr fstOp [] k) (joinB x y) r) =
      state k x r := by
  simp

@[simp] theorem vmStep_sndOp (k x y r : Bits) :
    vmStep (state (instr sndOp [] k) (joinB x y) r) =
      state k y r := by
  simp

@[simp] theorem vmStep_constOp (a k x r : Bits) :
    vmStep (state (instr constOp a k) x r) =
      state k a r := by
  simp

@[simp] theorem vmStep_eqOp (k x y r : Bits) :
    vmStep (state (instr eqOp [] k) (joinB x y) r) =
      state k (if x = y then [true] else []) r := by
  simp

@[simp] theorem vmStep_sizeOp (k x r : Bits) :
    vmStep (state (instr sizeOp [] k) x r) =
      state k (unary x.length) r := by
  simp

@[simp] theorem vmStep_appendOp (k x y r : Bits) :
    vmStep (state (instr appendOp [] k) (joinB x y) r) =
      state k (x ++ y) r := by
  simp

@[simp] theorem vmStep_takeOp (k x y r : Bits) :
    vmStep (state (instr takeOp [] k) (joinB x y) r) =
      state k (y.take x.length) r := by
  simp

@[simp] theorem vmStep_dropOp (k x y r : Bits) :
    vmStep (state (instr dropOp [] k) (joinB x y) r) =
      state k (y.drop x.length) r := by
  simp

@[simp] theorem vmStep_smashOp (k x y r : Bits) :
    vmStep (state (instr smashOp [] k) (joinB x y) r) =
      state k (unary (x.length * y.length)) r := by
  simp

@[simp] theorem vmStep_branch (a k flag x r : Bits) :
    vmStep (state (instr branch a k) flag (joinB x r)) =
      state (if flag = [true] then a else k) x r := by
  simp

@[simp] theorem vmStep_loop_nil (body k acc x r : Bits) :
    vmStep (state (instr loop body k) [] (joinB acc (joinB x r))) =
      state k acc r := by
  simp

@[simp] theorem vmStep_loop_cons (body k ts acc x r : Bits) (b : Bool) :
    vmStep (state (instr loop body k) (b :: ts) (joinB acc (joinB x r))) =
      state body (joinB x acc) (joinB ts (joinB x (joinB (instr loop body k) r))) := by
  simp

@[simp] theorem vmStep_ret (ts acc x code r : Bits) :
    vmStep (state (instr ret [] []) acc (joinB ts (joinB x (joinB code r)))) =
      state code ts (joinB acc (joinB x r)) := by
  simp

end

section

variable {X : Type} [Represent X]

private theorem poly_state {k t r : X → Bits} (hk : Poly k) (ht : Poly t) (hr : Poly r) :
    Poly (fun x => state (k x) (t x) (r x)) := hk.joinB (ht.joinB hr)

private theorem poly_exec {op arg k t r : X → Bits}
    (ho : Poly op) (ha : Poly arg) (hk : Poly k) (ht : Poly t) (hr : Poly r) :
    Poly (fun x => exec (op x) (arg x) (k x) (t x) (r x)) := by
  have tag (n : Nat) : Poly (fun x => decide (op x = unary n)) :=
    Poly.eqB.comp (ho.pair (Poly.const _))
  have ty := poly_fstB.comp ht
  have tz := poly_sndB.comp ht
  have h₁ := poly_fstB.comp hr
  have h₂ := poly_sndB.comp hr
  have hx := poly_fstB.comp h₂
  have hs := poly_sndB.comp h₂
  have hcode : Poly (fun x => instr loop (arg x) (k x)) :=
    ((Poly.const (unary loop)).joinB ha).joinB hk
  have htail : Poly (fun x => (t x).drop 1) :=
    Poly.drop.comp ((Poly.const [false]).pair ht)
  unfold exec
  refine Poly.branch (tag dup) (poly_state hk ht (ht.joinB hr)) ?_
  refine Poly.branch (tag swap) (poly_state hk h₁ (ht.joinB h₂)) ?_
  refine Poly.branch (tag mkPair) (poly_state hk (h₁.joinB ht) h₂) ?_
  refine Poly.branch (tag fstOp) (poly_state hk ty hr) ?_
  refine Poly.branch (tag sndOp) (poly_state hk tz hr) ?_
  refine Poly.branch (tag constOp) (poly_state hk ha hr) ?_
  refine Poly.branch (tag eqOp) (poly_state hk (Poly.branch (Poly.eqB.comp (ty.pair tz))
    (Poly.const [true]) (Poly.const [])) hr) ?_
  refine Poly.branch (tag sizeOp) (poly_state hk (Poly.size.comp ht) hr) ?_
  refine Poly.branch (tag appendOp) (poly_state hk (Poly.append.comp (ty.pair tz)) hr) ?_
  refine Poly.branch (tag takeOp) (poly_state hk (Poly.take.comp (ty.pair tz)) hr) ?_
  refine Poly.branch (tag dropOp) (poly_state hk (Poly.drop.comp (ty.pair tz)) hr) ?_
  refine Poly.branch (tag smashOp) (poly_state hk (Poly.smash.comp (ty.pair tz)) hr) ?_
  refine Poly.branch (tag branch) (poly_state (Poly.branch
    (Poly.eqB.comp (ht.pair (Poly.const [true]))) ha hk) h₁ h₂) ?_
  refine Poly.branch (tag loop) (Poly.branch (Poly.eqB.comp (ht.pair (Poly.const [])))
    (poly_state hk h₁ hs) (poly_state ha (hx.joinB h₁)
      (htail.joinB (hx.joinB (hcode.joinB hs))))) ?_
  exact Poly.branch (tag ret) (poly_state (poly_fstB.comp hs) h₁
    (ht.joinB (hx.joinB (poly_sndB.comp hs)))) (poly_state (Poly.const []) ht hr)

end

/-- Every individual interpreter transition has polynomial cost in the
current configuration size, including on invalid code and malformed data. -/
theorem poly_vmStep : Poly vmStep := by
  have ci := poly_fstB.comp poly_fstB
  exact Poly.branch (Poly.eqB.comp (poly_fstB.pair (Poly.const []))) Poly.ident
    (poly_exec (poly_fstB.comp ci) (poly_sndB.comp ci) (poly_sndB.comp poly_fstB)
      (poly_fstB.comp poly_sndB) (poly_sndB.comp poly_sndB))

end OWF.VM
