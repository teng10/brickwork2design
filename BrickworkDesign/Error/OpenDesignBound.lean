/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.OpenSectors
import BrickworkDesign.Parity.OpenCoordinates

/-!
# The 2-design bound for the open chain

The manuscript's main theorem for the open chain, without hypotheses: `2L+1`
layers of independent two-site Haar gates on `n = 2m` qudits are a relative
2-design with error at most `(1 + c r^L)^n - 1`, `r = 2q/(q^2+1)`,
`c = (q+1)^2/(q-1)^2`. The half-word mixing estimate comes from the pinned spin
chain through the cumulative-parity coordinates, in both parity sectors.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-- The physical half-word mixing estimate for the open chain, in both parities,
with the natural exponent `m = n/2`. -/
theorem openHalfWord_chiSquared_le {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ)
    (a : Fin (2 * m) → Bool) :
    chiSquared
      (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (L + 1)).adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) ≤
        (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
          (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ m - 1 := by
  obtain ⟨p, x, rfl⟩ := exists_pinnedBits hm a
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [chiSquared_openHalfWord_eq hq hm L p x, ← div_pow]
  exact openSpinLayers_chiSquared_le hq' m p L.bodd L x

/-- The manuscript's theorem for the open chain: `2L+1` layers give relative error
at most `(1 + c r^L)^n - 1` with `n = 2m`. -/
theorem openBrickworkMoment_cp_bound {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let ε := (1 + ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 *
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ L) ^ (2 * m) - 1
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  apply openBrickworkMoment_cp_of_chiSquared hq hm L
  intro a
  apply (openHalfWord_chiSquared_le hq hm L a).trans
  apply sub_le_sub_right
  apply pow_le_pow_right₀
  · exact le_add_of_nonneg_right (by positivity)
  · omega

end SchurWeyl.BrickworkDesign
