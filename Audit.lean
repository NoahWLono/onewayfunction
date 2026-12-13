import Lean
import OWF
open OWF

#print OWF.Secure
#print OWF.OneWay
#print OWF.ExistsOWF
#print OWF.Windows.BoundedWindows
#print axioms OWF.Poly.work_bound
#print axioms OWF.existsAnyOWF_iff
#print axioms OWF.Local.optimum
#print axioms OWF.Local.exact_threshold
#print axioms OWF.Local.randomized_upper
#print axioms OWF.Local.negligible
#print axioms OWF.attackPairAt_complete
#print axioms OWF.hardMap
#print axioms OWF.hardMap_secure
#print axioms OWF.hardMap_not_poly
#print axioms OWF.hardMap_unpredictable
#print axioms OWF.two_boundaries
#print axioms OWF.Windows.finite_involutions
#print axioms OWF.Windows.involutions_escape
#print axioms OWF.Windows.bounded_iff
#print axioms OWF.Oracle.invert_mask
#print axioms OWF.Oracle.table_bound
#print axioms OWF.Oracle.common_oracle
#print axioms OWF.Oracle.oracle_and_secure
#print axioms OWF.Oracle.oracle_boundary
#print axioms OWF.generator_implies_owf
#print axioms OWF.Secure.negligible_collisions
#print axioms OWF.Secure.negligible_fibers
#print axioms OWF.Secure.superpolynomial_range
#print axioms OWF.OneWay.prefix_separation
#print axioms OWF.existsOWF_ne

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots := env.constants.fold (fun acc name info =>
    match env.getModuleIdxFor? name with
    | some i => if info.isTheorem && (`OWF).isPrefixOf env.header.moduleNames[i.toNat]! then
        acc.push name else acc
    | none => acc) (#[] : Array Name)
  if roots.isEmpty then throwError "OWF library missing"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {roots.size} library theorem declarations (including generated names). Axioms: {s.axioms}"
