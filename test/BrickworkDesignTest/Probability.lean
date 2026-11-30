import BrickworkDesign.Probability.Checkerboard
import BrickworkDesign.Probability.RandomMap
import BrickworkDesign.Spin.SpinStationary
import BrickworkDesign.Spin.SpinMixing

/-! Regression checks for graph order, coalescence, singular references and the ordinary
single-cell model. All checks use the Lean kernel; no native evaluation is used. -/

open scoped BigOperators
open SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.Probability

-- A retained pair of lineages with the same parent coalesces to one ancestor.
theorem retained_pair_coalesces : ancestorStep (ι := Fin 2) (Ω := fun _ => Unit)
    (fun _ _ => true) (fun _ _ => 0) (fun _ => ()) Finset.univ = {0} := by decide

-- Reverse graph order: the last ancestor round acts first on forward spins.
theorem copyProcess_reverse_order (x : Fin 3 → Bool) :
    copyProcess (Ω := fun _ : Fin 3 => Unit) (fun _ _ => true)
      (fun t _ i => if t = 0 then i + 1 else 2)
      2 (fun _ _ => ()) (fun _ _ => false) x 0 = x 2 := by
  simp [copyProcess, copyStep]

-- An empty sampled sequence gives the identity kernel, not the all-ones function.
theorem empty_kernel_product (w : ℕ → Unit → ℝ) (F : ℕ → Unit → Bool → Bool) (y x : Bool) :
    (List.ofFn fun t : Fin 0 => Matrix.of (fun y x =>
      ∑ a, w t a * (if F t a x = y then 1 else 0))).prod y x =
        if x = y then 1 else 0 := by
  simpa using (finite_random_maps_kernel w F 0 y x).symm

-- These constant maps do not commute: the first list entry is the last applied map.
theorem noncommuting_kernel_order :
    (List.ofFn fun t : Fin 2 => Matrix.of (fun y (_x : Bool) =>
      if (if t.val = 0 then false else true) = y then (1 : ℝ) else 0)).prod false true = 1 := by
  norm_num [List.ofFn_succ, Matrix.mul_apply]

-- The public spinLayer codomain selects matrix multiplication rather than pointwise products.
theorem spinLayer_mul_apply {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : ℝ) (σ : J ≃ J) (y x : Bool × J → Bool) :
    (spinLayer ρ σ false * spinLayer ρ σ true) y x =
      ∑ z, spinLayer ρ σ false y z * spinLayer ρ σ true z x := by
  rw [Matrix.mul_apply]

-- A reference with zero mass off its support is allowed.
theorem chiSquared_supported_pointMass : chiSquared (fun b : Bool => if b then 0 else 1)
    (fun b : Bool => if b then 0 else 1) = 0 := by
  norm_num [chiSquared]

-- With one cell, both copy choices read the same neighbor.
theorem single_cell (x y : Bool × Unit → Bool) (hfixed : y (false, ()) = x (false, ())) :
    spinLayer (2 * (2 : ℝ) / (2 ^ 2 + 1)) (Equiv.refl Unit) true y x =
      if y (true, ()) = x (false, ()) then 9 / 10 else 1 / 10 := by
  simp only [spinLayer, Matrix.of_apply, Fintype.prod_prod_type, Bool.not_true, Fintype.prod_bool,
    Fintype.prod_unique, Bool.false_eq_true, ↓reduceIte,
    hfixed, mul_one]
  change copyRefresh (2 * (2 : ℝ) / (2 ^ 2 + 1)) (x (false, ()))
    (x (false, ())) (y (true, ())) =
      if y (true, ()) = x (false, ()) then 9 / 10 else 1 / 10
  cases x (false, ()) <;> cases y (true, ()) <;> norm_num [copyRefresh]

end BrickworkDesignTest.Probability

/-- info: 'SchurWeyl.BrickworkDesign.ancestors_pgf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.ancestors_pgf_le

/-- info: 'SchurWeyl.BrickworkDesign.chiSquared_dataProcessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.chiSquared_dataProcessing

/-- info: 'SchurWeyl.BrickworkDesign.inv_boolean_marginal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.inv_boolean_marginal_le

/-- info: 'SchurWeyl.BrickworkDesign.chiSquared_copyProcess_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.chiSquared_copyProcess_le

/-- info: 'SchurWeyl.BrickworkDesign.spinLayer_mem_colStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.spinLayer_mem_colStochastic

/-- info: 'SchurWeyl.BrickworkDesign.spinLayer_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.spinLayer_stationary

/-- info: 'SchurWeyl.BrickworkDesign.checkerboard_ancestors_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.checkerboard_ancestors_eq

/-- info: 'SchurWeyl.BrickworkDesign.checkerboard_ancestors_pgf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.checkerboard_ancestors_pgf_le

/-- info: 'SchurWeyl.BrickworkDesign.finite_graph_noise_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.finite_graph_noise_kernel

/-- info: 'SchurWeyl.BrickworkDesign.spinLayers_chiSquared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.spinLayers_chiSquared_le
