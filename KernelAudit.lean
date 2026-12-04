import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- 使用 Lean 自带的常量依赖遍历；互归纳类型还须纳入整个定义块。 -/
private partial def closure (env : Environment) (todo : List Name)
    (acc : Std.HashMap Name ConstantInfo := {}) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return acc
  | n :: tail =>
    if acc.contains n then return ← closure env tail acc
    let some ci := env.find? n | throw <| IO.userError s!"找不到依赖 {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"证明依赖非安全常量 {n}"
    if ci.isAxiom && !([ `propext, `Classical.choice, `Quot.sound ] : List Name).contains n then
      throw <| IO.userError s!"出现额外公理 {n}"
    let extra := match ci with
      | .inductInfo i => i.all
      | .ctorInfo i => [i.induct]
      | .recInfo i => i.all
      | _ => []
    let deps := ci.getUsedConstantsAsSet.toList
    closure env (extra ++ deps ++ tail) (acc.insert n ci)


/-- 从空环境重放所有候选引理及传递依赖，逐一检查所得结论的声明类型。 -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let originalRoots := ["core_bound","hall_of_loss_lt","assign_two","expected_budget",
    "small_obstruction","thirds_hall","halves_hall","odd_cut_budget",
    "four_grid_exact","three_loss_bound","one_extra_slot","distinct_across","overlaps_force_small_union"].map (fun n => ("SantaTwo." ++ n).toName)
  let formalRoots := [
    `TwoValueSanta.normalize, `TwoValueSanta.realize,
    `TwoValueSanta.allocateFromWeightedPairing, `TwoValueSanta.scoreDelete,
    `TwoValueSanta.scoreOfInjectiveRename, `TwoValueSanta.pairingFillsRetract,
    `TwoValueSanta.restrictGoods_fill, `TwoValueSanta.restrictGoods_charge,
    `TwoValueSanta.fillZeroOfPositiveScore,
    `TwoValueSanta.pairingAttachPair, `TwoValueSanta.pairingAttachTriple,
    `TwoValueSanta.pairingAttachTwoTriples, `TwoValueSanta.tripleLinkGround,
    `TwoValueSanta.restoreMenu, `TwoValueSanta.regular_of_all_high,
    `TwoValueSanta.regular_optimal, `TwoValueSanta.regular_trim_score,
    `SantaClausChains.colorfulHall, `SantaClausChains.fillEdgeAttachment,
    `SantaPacking.existsOptimalExtreme, `SantaPacking.extremeSupportBound,
    `TwoValueSanta.combined_score, `TwoValueSanta.combined_load, `TwoValueSanta.optimize_types,
    `TwoValueSanta.projectedChargeOfPairs, `TwoValueSanta.twoLayerCharge,
    `TwoValueSanta.restoreTripleCharge, `TwoValueSanta.weightedPairingInduction,
    `TwoValueSanta.weightedPairingBound, `TwoValueSanta.santaClaus_twoThirds]
  let sixthRoots := [
    `SixthSanta.normalize, `SixthSanta.restore, `SixthSanta.terminalCharge,
    `SixthSanta.chargeToHall,
    `SixthSanta.remainingWeight_legal, `SixthSanta.remainingWeight_total,
    `SixthSanta.remainingWeight_capacity, `SixthSanta.fourItems, `SixthSanta.twoExplosionCover,
    `SixthSanta.conflictQuadratic, `RealFaceChains.boundary_cone, `RealFaceChains.boundary_squared,
    `RealFaceChains.boundary_rescale, `RealFaceChains.rescale_inverse,
    `RealFaceChains.boundary_adjoint, `RealFaceChains.full_energy,
    `RealFaceChains.coboundary_coefficient, `RealFaceChains.fillEdgeAttachment,
    `RealFaceChains.edgeCoefficient, `RealFaceChains.slice_norm,
    `SixthSanta.orderedConflictQuadratic,
    `RealFaceChains.meshulam_succ, `RealFaceChains.meshulam_zero,
    `RealFaceChains.isolated_fills, `RealFaceChains.energyOutside,
    `RealFaceChains.fillsFromWeightedRows, `RealFaceChains.fillsFromPacking,
    `RealFaceChains.fillsZeroFromPositiveMass, `RealFaceChains.colorfulHall,
    `RealFaceChains.ConflictState.clearBuckets, `SixthSanta.thinFills,
    `SixthSanta.allocationFromMenus, `SixthSanta.santaClaus_half_aboveTwo,
    `SixthSanta.santaClaus_half_atMostTwo, `SixthSanta.santaClaus_half]
  let projectionRoots := [
    `RealFaceChains.item_projection, `RealFaceChains.projection_mass_bound,
    `RealFaceChains.fills_from_item_carrier, `QuotaHall.rank_mix,
    `QuotaHall.basis_mono_slots, `QuotaHall.face_itemCarrier,
    `QuotaHall.distribute_color_quotas, `SixthSanta.quota_from_configurations,
    `SixthSanta.five_take_three, `SixthSanta.half_at_most_two, `SixthSanta.additive_rounding,
    `SixthSanta.two_value_half, `SixthSanta.TightTwoValue.feasible_one,
    `SixthSanta.TightTwoValue.attains_half, `SixthSanta.TightTwoValue.no_fractional_above_one,
    `SixthSanta.TightTwoValue.no_more_than_half, `SixthSanta.two_value_exact_gap]
  let (modules, roots) ← match args with
    | [] => pure (#[{module := `TwoLargeCore}], originalRoots)
    | ["--two-value"] => pure (#[{module := `SantaClausChecks}], formalRoots)
    | ["--five-multivalue"] => pure (#[{module := `SantaExtensionsChecks}], [
        `SixthSanta.five_value_three_fifths,
        `SixthSanta.TightFive.feasible_one, `SixthSanta.TightFive.no_fractional_above_one,
        `SixthSanta.TightFive.attains_three_fifths, `SixthSanta.TightFive.no_more_than_three_fifths,
        `SixthSanta.five_exact_gap, `RestrictedSanta.half_of_small_interval])
    | ["--projection-gap"] => pure (#[{module := `SantaTwoValueGapChecks}], projectionRoots)
    | ["--sixth"] | ["--sixth-stage"] => pure (#[{module := `SixthLeanChecks}], sixthRoots)
    | _ => throw <| IO.userError "用法为 KernelAudit，可加 --two-value、--sixth、--projection-gap 或 --five-multivalue"
  withImportModules modules {} fun env => do
    let decls ← closure env roots
    IO.println s!"内核重放传递依赖常量数 {decls.size}"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay decls
    for n in roots do
      let some original := env.find? n | throw <| IO.userError s!"原环境缺失声明 {n}"
      let some replayed := checked.find? n | throw <| IO.userError s!"重放环境缺失声明 {n}"
      unless original.type == replayed.type do
        throw <| IO.userError s!"重放后的声明类型不同 {n}"
      IO.println s!"内核接受 {n}"
    let aks := decls.toList.filterMap fun (n,c) => if c.isAxiom then some n else none
    IO.println s!"实际依赖的公理 {aks}"
