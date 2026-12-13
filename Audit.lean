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

#print OWF.Univ.threshold
#check OWF.Univ.divergence_iff
#print axioms OWF.VM.compile
#print axioms OWF.VM.poly_eval
#print axioms OWF.VM.eval_complete
#print axioms OWF.Univ.universal
#print axioms OWF.Univ.universal_poly
#print axioms OWF.Univ.reduce
#print axioms OWF.Univ.security_iff
#print axioms OWF.Univ.universal_iff
#print axioms OWF.Univ.universal_local
#print axioms OWF.Univ.local_menu
#print axioms OWF.Amp.batch
#print axioms OWF.Amp.attack
#print axioms OWF.Amp.repeat_attack
#print axioms OWF.Amp.hard_set
#print axioms OWF.Amp.amplify
#print axioms OWF.Amp.weak_iff
#print axioms OWF.Amp.universal_half_iff
#print axioms OWF.Amp.any_iff_half
#print axioms OWF.Univ.poly_solver
#print axioms OWF.Univ.dominates
#print axioms OWF.Univ.threshold
#print axioms OWF.Univ.fixed_clocks
#print axioms OWF.Univ.divergence_iff
#print axioms OWF.Univ.eventually_above_two
#print axioms OWF.Univ.finite_clock_control

#print OWF.TM.Computes
#print OWF.TM.EfficientAttack
#print OWF.TM.Secure
#print OWF.TM.OneWay
#print OWF.TM.ExistsOWF
#check OWF.TM.computes_iff
#check OWF.TM.divergence_iff
#check OWF.TM.separation
#check OWF.Univ.prefix_peaks_iff
#check OWF.Univ.regularity
#check OWF.Keys.rows_iff
#print axioms OWF.Stacks.compile_two
#print axioms OWF.Stacks.builds_of_poly
#print axioms OWF.TM.to_poly
#print axioms OWF.TM.of_poly
#print axioms OWF.TM.computes_iff
#print axioms OWF.TM.attack_iff
#print axioms OWF.variableSecure_iff
#print axioms OWF.TM.existence_iff
#print axioms OWF.TM.universal_computes
#print axioms OWF.TM.universal_iff
#print axioms OWF.TM.machine_strict
#print axioms OWF.TM.separation
#print axioms OWF.TM.divergence_iff
#print axioms OWF.TM.common_bands_iff
#print axioms OWF.TM.band_peaks_iff
#print axioms OWF.Univ.prefix_peaks_iff
#print axioms OWF.Univ.regularity
#print axioms OWF.Univ.Control.counterexample
#print axioms OWF.Keys.hard_keys_iff
#print axioms OWF.Keys.family
#print axioms OWF.Keys.hasHardRow
#print axioms OWF.Keys.dominates
#print axioms OWF.Keys.schedule_of_oneWay
#print axioms OWF.Keys.rows_iff

#print axioms OWF.Keys.small_prefix_perfect
#print axioms OWF.Keys.window_iff
#check OWF.Keys.window_iff

#print OWF.IL.Far
#print OWF.BitGame.Hard
#print OWF.DecisionGame.Hard
#check OWF.IL.sampling_bands
#check OWF.IL.far_iff
#check OWF.BitGame.universal_iff
#check OWF.DecisionGame.hard_iff
#check OWF.DecisionGame.control
#check OWF.TM.classification_iff
#print axioms OWF.Keys.good_keys
#print axioms OWF.IL.hash_collision_exact
#print axioms OWF.IL.loss_bound
#print axioms OWF.IL.trial_bias
#print axioms OWF.IL.trial_rate
#print axioms OWF.IL.sweep_bound
#print axioms OWF.IL.global_bound
#print axioms OWF.IL.recovery_bands
#print axioms OWF.IL.sampling_bands
#print axioms OWF.IL.close_iff_gap
#print axioms OWF.IL.far_iff
#print axioms OWF.BitGame.close_iff_bias
#print axioms OWF.BitGame.close_bands
#print axioms OWF.BitGame.hybrid
#print axioms OWF.BitGame.transfer_bits
#print axioms OWF.BitGame.universal_iff
#print axioms OWF.DecisionGame.bayes
#print axioms OWF.DecisionGame.bayes_max
#print axioms OWF.DecisionGame.majority_bound
#print axioms OWF.DecisionGame.competitive_bands
#print axioms OWF.DecisionGame.regret_sharp
#print axioms OWF.DecisionGame.margin
#print axioms OWF.DecisionGame.calibrate
#print axioms OWF.DecisionGame.hard_iff
#print axioms OWF.DecisionGame.exampleView
#print axioms OWF.DecisionGame.exampleLabel
#print axioms OWF.DecisionGame.universal_iff
#print axioms OWF.DecisionGame.local_both
#print axioms OWF.DecisionGame.diff_optimal
#print axioms OWF.DecisionGame.control
#print axioms OWF.TM.classify_complete
#print axioms OWF.TM.optimum
#print axioms OWF.TM.correct
#print axioms OWF.TM.classification_iff

#print axioms OWF.DecisionGame.menu_search
#print axioms OWF.DecisionGame.defeats_menu
#print axioms OWF.Menu.complete
#print axioms OWF.Menu.transfer
#print axioms OWF.Menu.gap
#print axioms OWF.Menu.criterion
#print axioms OWF.DecisionGame.block_gap
#print axioms OWF.IP.mask
#print axioms OWF.IP.orthogonal
#print axioms OWF.IP.rectangle
#print axioms OWF.IP.corr_bound
#print axioms OWF.IP.agreement_five_eighths
#print axioms OWF.IP.masked_bound
#print axioms OWF.IP.passes_cuts
#print axioms OWF.IP.communication
#print axioms OWF.IP.streaming
#print axioms OWF.IP.optimal
#print axioms OWF.IP.control
#print axioms OWF.Rel.plain_iff
#print axioms OWF.Rel.existence_iff
#print axioms OWF.Rel.code
#print axioms OWF.Rel.horizon
#print axioms OWF.Rel.strategy_run
#print axioms OWF.Rel.strategy_count
#print axioms OWF.Rel.positive_prefix
#print axioms OWF.Rel.Sparse.bound
#print axioms OWF.Rel.collapse
#print axioms OWF.Rel.invert
#print axioms OWF.Rel.negative
#print axioms OWF.Rel.baire
#print axioms OWF.Rel.regular_dense
#print axioms OWF.Rel.regular_excludes
#print axioms OWF.Rel.no_dense_requirements
#print axioms OWF.Effective.depth
#print axioms OWF.Effective.stable
#print axioms OWF.Effective.cost_bound
#print axioms OWF.Effective.new_cost
#print axioms OWF.Effective.project
#print axioms OWF.Effective.slice_mean
#print axioms OWF.Effective.chosen
#print axioms OWF.Effective.hard
#print axioms OWF.Effective.finish
#print axioms OWF.Effective.defeats
#print axioms OWF.Rel.hidden
#print axioms OWF.Rel.hidden_secure
#print axioms OWF.Rel.hidden_not_poly
#print axioms OWF.Rel.positive
#print axioms OWF.Rel.positive_not_poly
#print axioms OWF.Rel.positive_exists
#print axioms OWF.Rel.sparse_boundary
#print axioms OWF.Oracle.pick_weight
#print axioms OWF.Oracle.weighted_bound
#print axioms OWF.Oracle.prediction_bound
#print axioms OWF.Oracle.advice_bound
#print axioms OWF.Rel.hidden_agreement
#print axioms OWF.Rel.advice_gap
#print axioms OWF.Rel.plain_advice_gap
#print axioms OWF.IL.close_agreement
#print axioms OWF.IL.agreement_bands
#print axioms OWF.IL.of_agreement
#print axioms OWF.IL.mixed_not_poly
#print axioms OWF.IL.fixed_poly
#print axioms OWF.IL.mixed_overlap
#print axioms OWF.IL.inefficient_iff
#print axioms OWF.IL.mixed_secure_iff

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
