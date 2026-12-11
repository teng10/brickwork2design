import BrickworkDesign.Parity.OpenConvergence

/-! Axiom guards for cumulative-parity convergence with only its defining module imported. -/

/-- info: 'SchurWeyl.BrickworkDesign.layers_eq_sum_graphKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.layers_eq_sum_graphKernel

/-- info: 'SchurWeyl.BrickworkDesign.openCumulativeParityLayers_chiSquared_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.openCumulativeParityLayers_chiSquared_nonneg

/-- info: 'SchurWeyl.BrickworkDesign.chiSquared_layers_le_sum_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.chiSquared_layers_le_sum_ancestors

/-- info: 'SchurWeyl.BrickworkDesign.openCumulativeParityLayers_chiSquared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.openCumulativeParityLayers_chiSquared_le

open SchurWeyl.BrickworkDesign

/-- With no free coordinates, every layer product has zero divergence. -/
example {q : ℝ} (hq : 1 < q) (p lastPhase : Bool) (h : ℕ)
    (x : Fin (2 * 0 - 1) → Bool) :
    chiSquared (fun y =>
      (List.ofFn fun t : Fin (h + 1) =>
        openCumulativeParityLayer (2 * q / (q ^ 2 + 1)) 0 p (lastPhase ^^ t.val.bodd)).prod y x)
      (fun z => openCumulativeParityWeight q 0 p z / ∑ a, openCumulativeParityWeight q 0 p a) = 0 := by
  apply le_antisymm
  · simpa using openCumulativeParityLayers_chiSquared_le hq 0 p lastPhase h x
  · exact openCumulativeParityLayers_chiSquared_nonneg hq 0 p lastPhase h x

/-- For two sites of odd total parity, copying either fixed endpoint or taking a
fresh fair bit gives a fair output, independently of the copy probability. -/
example (ρ : ℝ) (y x : Fin 1 → Bool) :
    openCumulativeParityLayer ρ 1 true false y x = 1 / 2 := by
  simp only [openCumulativeParityLayer, Matrix.of_apply]
  simp [extendCumulativeParities, neighborTransition]
  cases y 0 <;> simp <;> ring

/-- With equal endpoints, pure copying fixes the unique free cumulative parity to zero. -/
example (y x : Fin 1 → Bool) :
    openCumulativeParityLayer 1 1 false false y x = if y 0 = false then 1 else 0 := by
  simp [openCumulativeParityLayer, extendCumulativeParities, neighborTransition]
  split_ifs <;> norm_num

/-- The other matching of a two-site open chain is empty and acts as the identity. -/
example (ρ : ℝ) (p : Bool) (y x : Fin 1 → Bool) :
    openCumulativeParityLayer ρ 1 p true y x = if y = x then 1 else 0 := by
  simp [openCumulativeParityLayer, funext_iff]

/-- With no copying, the updated bit is fair for either boundary parity. -/
example (p : Bool) (y x : Fin 1 → Bool) :
    openCumulativeParityLayer 0 1 p false y x = 1 / 2 := by
  simp [openCumulativeParityLayer, neighborTransition]
