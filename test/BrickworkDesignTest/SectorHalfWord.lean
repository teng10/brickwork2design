import BrickworkDesign.Error.SectorHalfWord
import Mathlib.Tactic.FinCases
import BrickworkDesign.Circuit.MatchingSectors
import Mathlib.Tactic.NormNum

open MeasureTheory

open scoped BigOperators Matrix
open SchurWeyl SchurWeyl.Circuits SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.SectorHalfWord

private theorem sum_bool_vectors {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → α) :
    (∑ b, f b) = (∑ b : Fin n → Bool, f (Matrix.vecCons false b)) +
      ∑ b : Fin n → Bool, f (Matrix.vecCons true b) := by
  have h := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f).symm
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv, Matrix.vecCons, add_comm] using h

-- The chronological two-layer half-word is not self-adjoint. Reversing its order gives 64/225.
set_option maxHeartbeats 2000000 in
theorem fourSiteHalfWordChiSquared :
    chiSquared
      (fun x => (twoCopySectorKernel 2 (brickworkMoment 2 2 2 2).adjoint
        x ![true, true, false, false]).re)
      (fun x => (twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 4)))
        x ![true, true, false, false]).re) = 576 / 15625 := by
  simp_rw [brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 2 1,
    brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 2 0,
    brickworkMoment_zero, ContinuousLinearMap.adjoint_one,
    twoCopySectorKernel_one (q := 2) (by decide), mul_one]
  simp only [chiSquared, Matrix.mul_apply]
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide),
    twoCopySectorKernel_haarMoment (q := 2) (n := 4) (by decide) (by decide)]
  norm_num [sum_bool_vectors, Fin.prod_univ_succ, trace_twoCopySector,
    ringPairs, finProdFinEquiv, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- The odd parity reference is normalized separately; this column has already mixed.
set_option maxHeartbeats 2000000 in
theorem fourSiteOddHalfWordChiSquared :
    chiSquared
      (fun x => (twoCopySectorKernel 2 (brickworkMoment 2 2 2 2).adjoint
        x ![true, false, false, false]).re)
      (fun x => (twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 4)))
        x ![true, false, false, false]).re) = 0 := by
  simp_rw [brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 2 1,
    brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 2 0,
    brickworkMoment_zero, ContinuousLinearMap.adjoint_one,
    twoCopySectorKernel_one (q := 2) (by decide), mul_one]
  simp only [chiSquared, Matrix.mul_apply]
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide),
    twoCopySectorKernel_haarMoment (q := 2) (n := 4) (by decide) (by decide)]
  norm_num [sum_bool_vectors, Fin.prod_univ_succ, trace_twoCopySector,
    ringPairs, finProdFinEquiv, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]


-- The public diagonal bridge uses literal depths 2 and 3.
theorem fourSiteDiagonalRelativeError :
    (twoCopySectorKernel 2 (brickworkMoment 2 2 2 3)
      ![true, true, false, false] ![true, true, false, false]).re /
      (twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 4)))
        ![true, true, false, false] ![true, true, false, false]).re - 1 = 576 / 15625 := by
  rw [brickworkMoment_diagonal_eq_chiSquared (q := 2) (m := 2) (by decide) (by decide) 1]
  exact fourSiteHalfWordChiSquared

-- The all-entry endpoint covers both parity blocks and zero entries between them.
theorem twoSiteExactEntrywise (a b : Fin 2 → Bool) :
    |(twoCopySectorKernel 2 (brickworkMoment 2 2 1 1) a b).re -
      (twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 2))) a b).re| ≤ 0 := by
  have hbnd := brickworkMoment_entrywise_le_of_chiSquared (q := 2) (m := 1)
    (by decide) (by decide) 0 (ε := 0) ?_ a b
  · simpa using hbnd
  intro c
  have hc : c = ![c 0, c 1] := by ext i; fin_cases i <;> rfl
  rw [hc]
  cases c 0 <;> cases c 1 <;>
    simp_rw [brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 1 0,
      brickworkMoment_zero, ContinuousLinearMap.adjoint_one,
      twoCopySectorKernel_one (q := 2) (by decide), mul_one,
      twoCopySectorKernel_ringPairs (q := 2) (by decide),
      twoCopySectorKernel_haar_two_sites (q := 2) (by decide)] <;>
    norm_num [chiSquared, sum_bool_vectors, Fin.prod_univ_succ,
      ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def]

end BrickworkDesignTest.SectorHalfWord

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_diagonal_eq_chiSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_diagonal_eq_chiSquared

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_entrywise_le_of_chiSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_entrywise_le_of_chiSquared
