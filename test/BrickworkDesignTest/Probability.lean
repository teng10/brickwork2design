import BrickworkDesign.Probability.Checkerboard
import BrickworkDesign.Probability.BooleanMarginal
import BrickworkDesign.Probability.ChiSquared
import BrickworkDesign.Probability.FiniteProcess

/-! Regression checks for graph order, coalescence, and singular references.
All checks use the Lean kernel; no native evaluation is used. -/

open scoped BigOperators
open SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.Probability

-- A retained pair of lineages with the same parent coalesces to one ancestor.
theorem retained_pair_coalesces : layerAncestors (I := Fin 2) (Ω := fun _ => Unit)
    Finset.univ (fun _ _ => true) (fun _ _ => 0) (fun _ => ()) Finset.univ = {0} := by
  decide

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

-- A reference with zero mass off its support is allowed.
theorem chiSquared_supported_pointMass : chiSquared (fun b : Bool => if b then 0 else 1)
    (fun b : Bool => if b then 0 else 1) = 0 := by
  norm_num [chiSquared]

end BrickworkDesignTest.Probability

/-- info: 'SchurWeyl.BrickworkDesign.chiSquared_dataProcessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.chiSquared_dataProcessing

/-- info: 'SchurWeyl.BrickworkDesign.inv_boolean_marginal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.BrickworkDesign.inv_boolean_marginal_le
