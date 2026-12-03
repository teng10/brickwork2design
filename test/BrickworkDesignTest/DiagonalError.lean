import BrickworkDesign.Error.DesignBound
import BrickworkDesign.Error.OptimalError
import BrickworkDesignTest.OptimalError
import BrickworkDesign.Circuit.MatchingSectors
import Mathlib.Tactic.NormNum

open MeasureTheory

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open SchurWeyl SchurWeyl.Circuits SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.DiagonalError

private theorem sum_bool_vectors {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → α) :
    (∑ b, f b) = (∑ b : Fin n → Bool, f (Matrix.vecCons false b)) +
      ∑ b : Fin n → Bool, f (Matrix.vecCons true b) := by
  have h := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f).symm
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv, Matrix.vecCons, add_comm] using h

-- A nonzero witness after two actual matching layers, in physical order. Unlike
-- the three-layer circuit, this chronological half-word is not its own trace dual.
theorem fourSiteHalfWordChiSquaredWitness :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    chiSquared
      (fun x => (twoCopySectorKernel 2 (circuit 2).dual
        x ![false, true, false, true]).re)
      (fun x => (twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 4)))
        x ![false, true, false, true]).re) = 64 / 225 := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  simp_rw [brickworkMoment_dual_sectorKernel_succ (q := 2) (by decide) 2 1,
    brickworkMoment_dual_sectorKernel_succ (q := 2) (by decide) 2 0,
    brickworkMoment_zero, MatrixMap.dual_one,
    twoCopySectorKernel_one (q := 2) (by decide), mul_one]
  simp only [chiSquared, Matrix.mul_apply]
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide),
    twoCopySectorKernel_haarMoment (q := 2) (n := 4) (by decide) (by decide)]
  norm_num [sum_bool_vectors, Fin.prod_univ_succ, trace_twoCopySector,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- Eq. (5) rules out every CP-admissible error below this half-word witness.
theorem fourSiteThreeLayerErrorLowerBound {ε : ℝ}
    (hCP :
      let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
        momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
      let circuit := fun depth : ℕ =>
        (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
          Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs 2 t.val).toEmbedding)).prod).prod
      let C := circuit 3
      let H := momentOp 2 (haarProb (2 ^ 4))
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) :
    64 / 225 ≤ ε := by
  have h := (brickworkMoment_cp_iff_chiSquared_le
    (q := 2) (m := 2) (by decide) (by decide) 1 ε).mp hCP
    ![false, true, false, true]
  rwa [fourSiteHalfWordChiSquaredWitness] at h

-- The new attained diagonal maximum agrees with the existing exact two-site CP result.
theorem twoSiteDiagonalErrorMaximumZero :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 1) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 1 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 1 t.val).toEmbedding)).prod).prod
    IsGreatest (Set.range (fun a : Fin 2 → Bool =>
      |(twoCopySectorKernel 2 (circuit 1) a a).re /
        (twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 2))) a a).re - 1|)) 0 := by
  intro Φ circuit
  have h := (brickworkMoment_optimal_error_eq_diagonal
    (q := 2) (m := 1) (by decide) (by decide) 0).2.2
  rw [BrickworkDesignTest.OptimalError.twoSiteOptimalErrorZero.csInf_eq] at h
  exact h

-- At q=2, L=0 the exponent n/2 = 1 gives ε = (1 + 9)^1 - 1 = 9; the exponent n
-- of the appendix would give 99. The actual two-site half-word is Haar, so its
-- χ² premise is discharged at zero.
theorem twoSiteConditionalBound :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 1) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 1 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 1 t.val).toEmbedding)).prod).prod
    let C := circuit 1
    let H := momentOp 2 (haarProb (2 ^ 2))
    MatrixMap.IsCompletelyPositive (C - ((1 - (9 : ℝ)) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + (9 : ℝ)) : ℂ) • H - C) := by
  intro Φ circuit
  have hχ := (brickworkMoment_cp_iff_chiSquared_le
    (q := 2) (m := 1) (by decide) (by decide) 0 0).mp
      BrickworkDesignTest.OptimalError.twoSiteOptimalErrorZero.1
  have h := brickworkMoment_cp_bound_of_halfWord_mixing
    (q := 2) (m := 1) (by decide) (by decide) 0 (fun a =>
      (hχ a).trans (by norm_num))
  norm_num at h ⊢
  exact h

end BrickworkDesignTest.DiagonalError

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_cp_iff_chiSquared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_cp_iff_chiSquared_le

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_chiSquared_max_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_chiSquared_max_isLeast

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_optimal_error_eq_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_optimal_error_eq_diagonal

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_cp_bound_of_halfWord_mixing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_cp_bound_of_halfWord_mixing

/-- info: 'SchurWeyl.BrickworkDesign.brickworkMoment_diagonal_error_eq_normalized_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.BrickworkDesign.brickworkMoment_diagonal_error_eq_normalized_trace
