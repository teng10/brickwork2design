import BrickworkDesign.Error.OptimalError
import BrickworkDesignTest.SectorCP

open MeasureTheory

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open SchurWeyl SchurWeyl.Circuits SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.OptimalError

-- The minimum is attained at zero, so negative errors are excluded without
-- putting nonnegativity into the set of admissible errors.
set_option maxRecDepth 2048 in
theorem twoSiteOptimalErrorZero :
    let C := (toEndMatrix (2 ^ 2) 2).conj (endVec.symm.conj (brickworkMoment 2 2 1 1).toLinearMap)
    let G : EuclideanSpace ℂ ((Fin 2 → Fin (2 ^ 2)) × (Fin 2 → Fin (2 ^ 2))) →L[ℂ]
        EuclideanSpace ℂ ((Fin 2 → Fin (2 ^ 2)) × (Fin 2 → Fin (2 ^ 2))) :=
      ∫ U, vecActOn (d := 2 ^ 2) (k := 2) U ∂haarProb (2 ^ 2)
    let H := (toEndMatrix (2 ^ 2) 2).conj (endVec.symm.conj G.toLinearMap)
    IsLeast {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} 0 := by
  obtain ⟨hmax, hmin⟩ := brickworkMoment_optimal_error_isLeast
    (q := 2) (m := 1) (by decide) (by decide) 0
  rcases hmax.1 with ⟨a, b, _, hmaxeq⟩
  have hz := le_antisymm
    (BrickworkDesignTest.SectorHalfWord.twoSiteExactEntrywise a b) (abs_nonneg _)
  rw [hz, zero_div] at hmaxeq
  rwa [hmaxeq] at hmin

-- Both neighboring pairs are odd. Their independent local Haar outputs give
-- 1/4, while the global even-parity Haar probability of this sector is 9/136.
private theorem fourSiteFirstLayerCoefficients :
    (twoCopySectorKernel 2 (brickworkMoment 2 2 2 1)
      ![false, true, false, true] ![false, true, false, true]).re = 1 / 4 ∧
    (twoCopySectorKernel 2 (∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 4))
      ![false, true, false, true] ![false, true, false, true]).re = 9 / 136 := by
  simp_rw [brickworkMoment_sectorKernel_succ (q := 2) (by decide) 2 0,
    brickworkMoment_zero, twoCopySectorKernel_one (q := 2) (by decide), one_mul,
    twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide),
    twoCopySectorKernel_haarMoment (q := 2) (n := 4) (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ, trace_twoCopySector,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- This exercises the necessity direction: a finite coefficient witness rules
-- out every claimed CP error below 25/9 for the first four-site layer.
set_option maxRecDepth 2048 in
theorem fourSiteFirstLayerErrorLowerBound {ε : ℝ}
    (hCP :
      let C := (toEndMatrix (2 ^ 4) 2).conj (endVec.symm.conj (brickworkMoment 2 2 2 1).toLinearMap)
      let G : EuclideanSpace ℂ ((Fin 2 → Fin (2 ^ 4)) × (Fin 2 → Fin (2 ^ 4))) →L[ℂ]
          EuclideanSpace ℂ ((Fin 2 → Fin (2 ^ 4)) × (Fin 2 → Fin (2 ^ 4))) :=
        ∫ U, vecActOn (d := 2 ^ 4) (k := 2) U ∂haarProb (2 ^ 4)
      let H := (toEndMatrix (2 ^ 4) 2).conj (endVec.symm.conj G.toLinearMap)
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) :
    25 / 9 ≤ ε := by
  have h := brickworkMoment_entrywise_of_cp (q := 2) (m := 2) (by decide) 0 hCP
    ![false, true, false, true] ![false, true, false, true]
  rw [fourSiteFirstLayerCoefficients.1, fourSiteFirstLayerCoefficients.2] at h
  norm_num at h
  linarith

end BrickworkDesignTest.OptimalError

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_entrywise_of_cp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_entrywise_of_cp

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_cp_iff_entrywise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_cp_iff_entrywise

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_optimal_error_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_optimal_error_isLeast

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_optimal_error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_optimal_error_eq

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_relative_error_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_relative_error_eq_trace

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_mul_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_mul_trace
