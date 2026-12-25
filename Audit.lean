import ForestBCR
import Lean.Util.CollectAxioms

/- Check the axiom closure of declarations in every project module. A
conditional result can pass this audit. Its hypotheses must still be read. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`ForestBCR).isPrefixOf env.header.moduleNames[idx]! do continue
    if ci.isUnsafe || ci.isPartial then
      continue -- compiler-generated implementations are outside the kernel proof
    if let .axiomInfo _ := ci then throwError "Axiom declared in this project {n}"
    count := count + 1
    if let .thmInfo _ := ci then thms := thms + 1
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
      found := found.insert ax
  if thms == 0 then throwError "No theorem declarations found"
  logInfo m!"Checked {count} declarations including {thms} theorem declarations. Axioms {found.toArray}"

-- Theorem 1 and the gap corollary.
#check ForestBCR.forest_bcr
#check ForestBCR.Poly.forest_bcr_polynomial
#check ForestBCR.Network.Valid.sharp
#check ForestBCR.Poly.roundForest_time
#check ForestBCR.Poly.roundForest_sharp
#check ForestBCR.Network.integrality_gap
#print ForestBCR.Optima
#print ForestBCR.forestRatios
#check ForestBCR.one_mem_forestRatios
#check ForestBCR.forest_bcr_gap

-- Theorem 5, with a separate statement for the real-valued search.
#check ForestBCR.Poly.trial_stability
#check ForestBCR.Poly.two_candidates_time
#check ForestBCR.Network.History.stability

-- Model and interpretations.
#print ForestBCR.Network.Valid
#print ForestBCR.Network.forest
#print ForestBCR.Network.outgoing
#print ForestBCR.Achieves
#check ForestBCR.Network.feasible_iff
#check ForestBCR.Network.forest_iff
#check ForestBCR.Network.feasible.integral
#check ForestBCR.Network.tests_iff
#check ForestBCR.Network.Valid.project
#check ForestBCR.Network.Valid.capped
#check ForestBCR.Network.Valid.attains

-- Sections 1.1 and 1.2.
#print ForestBCR.Network.Undirected
#check ForestBCR.Network.compare_optima
#check ForestBCR.Network.Valid.star_bound
#check ForestBCR.Network.star_example
#print ForestBCR.Network.Representatives
#check ForestBCR.Network.Representatives.toForestBCR
#check ForestBCR.Network.Valid.share_identities
#check ForestBCR.Network.Valid.shared_cut
#check ForestBCR.Network.Valid.third_part

-- Selected structural estimates and the machine implementation.
#check ForestBCR.Pruning.Run.root_estimate
#check ForestBCR.Pruning.Run.width_of_purchases
#check ForestBCR.Ext.exterior
#check ForestBCR.Pruning.Run.Previous.pair_exists
#check ForestBCR.Subdivision.Mesh.total
#check ForestBCR.Pruning.Run.Register.restore_all
#check ForestBCR.Pruning.Run.duration_bound
#check ForestBCR.Pruning.Run.isolated
#print ForestBCR.Poly.BitTime
#print ForestBCR.Poly.roundForest
#check ForestBCR.Flow.builder_time
#check ForestBCR.Flow.paths
#check ForestBCR.Poly.RayChoice.physical_trials
#check ForestBCR.Poly.RangeTrial.covered

-- Readable axiom lists in addition to the exhaustive check above.
#print axioms ForestBCR.forest_bcr
#print axioms ForestBCR.Poly.forest_bcr_polynomial
#print axioms ForestBCR.Network.Valid.sharp
#print axioms ForestBCR.Poly.roundForest_time
#print axioms ForestBCR.Poly.roundForest_sharp
#print axioms ForestBCR.Network.integrality_gap
#print axioms ForestBCR.one_mem_forestRatios
#print axioms ForestBCR.forest_bcr_gap
#print axioms ForestBCR.Poly.trial_stability
#print axioms ForestBCR.Poly.two_candidates_time
#print axioms ForestBCR.Network.History.stability
#print axioms ForestBCR.Network.tests_iff
#print axioms ForestBCR.Network.compare_optima
#print axioms ForestBCR.Network.star_example
#print axioms ForestBCR.Network.Representatives.toForestBCR
#print axioms ForestBCR.Network.Valid.third_part
#print axioms ForestBCR.Pruning.Run.Register.restore_all
#print axioms ForestBCR.Pruning.Run.duration_bound
