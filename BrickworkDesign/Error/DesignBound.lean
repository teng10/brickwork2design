/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.SectorCP

/-!
# From physical half-word mixing to the manuscript's design bound

The remaining probabilistic input is a uniform χ² estimate for the actual
physical half-word, in both parity sectors. Given that input with exponent
`m = n / 2`, this module proves the paper's relative CP bound with exponent
`n = 2 * m` and literal matching depth `2 * L + 1`.

This is a conditional assembly theorem for the periodic chain. It does not
identify the periodic spin process with the physical circuit, or supply the
missing mixing estimate. `OpenDesignBound` proves the estimate, and the
unconditional bound, for the open chain.
-/

noncomputable section
open MeasureTheory
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The physical half-word χ² estimate implies the manuscript's main CP bound.
The half-word is chronological: `(brickworkMoment q 2 m (L + 1)).adjoint` is the
Heisenberg moment of the last `L + 1` layers, whose sector columns evolve an
input sector forward in physical time.
The rate and constant are exactly `r = 2*q/(q^2+1)` and
`c = (q+1)^2/(q-1)^2`. The sole remaining application premise is the displayed
mixing estimate; the weaker exponent `n = 2*m` follows from the natural `m`
bound. All depths count individual matching layers. -/
theorem brickworkMoment_cp_bound_of_halfWord_mixing {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ)
    (hχ : ∀ a : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (L + 1)).adjoint x a).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) ≤
          (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
            (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1) :
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ (2 * m) - 1
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  apply brickworkMoment_cp_of_chiSquared hq hm L
  intro a
  apply (hχ a).trans
  apply sub_le_sub_right
  apply pow_le_pow_right₀
  · exact le_add_of_nonneg_right (by positivity)
  · omega

end SchurWeyl.BrickworkDesign
