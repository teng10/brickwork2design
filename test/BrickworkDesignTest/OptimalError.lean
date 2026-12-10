import BrickworkDesign.Error.OptimalError
import BrickworkDesignTest.CompletePositivity

open MeasureTheory

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open SchurWeyl SchurWeyl.Circuits SchurWeyl.BrickworkDesign

namespace BrickworkDesignTest.OptimalError

-- The minimum is attained at zero, so negative errors are excluded without
-- putting nonnegativity into the set of admissible errors.
theorem twoSiteOptimalErrorZero :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 1) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 1 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 1 t.val).toEmbedding)).prod).prod
    let C := circuit 1
    let H := momentOp 2 (haarProb (2 ^ 2))
    IsLeast {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} 0 := by
  intro Φ circuit
  obtain ⟨hmax, hmin⟩ := brickworkMoment_optimal_error_isLeast
    (q := 2) (m := 1) (by decide) (by decide) 0
  rcases hmax.1 with ⟨a, b, _, hmaxeq⟩
  have hz := le_antisymm
    (BrickworkDesignTest.TransitionFactorization.twoSiteExactEntrywise a b) (abs_nonneg _)
  rw [hz, zero_div] at hmaxeq
  rwa [hmaxeq] at hmin

-- Both neighboring pairs are odd. Their independent local Haar outputs give
-- 1/4, while the global even-parity Haar probability of this sector is 9/136.
private theorem fourSiteFirstLayerCoefficients :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    (transitionMatrix 2 (circuit 1)
      ![false, true, false, true] ![false, true, false, true]).re = 1 / 4 ∧
    (transitionMatrix 2 (momentOp 2 (haarProb (2 ^ 4)))
      ![false, true, false, true] ![false, true, false, true]).re = 9 / 136 := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  simp_rw [brickworkMoment_transitionMatrix_succ (q := 2) (by decide) 2 0,
    brickworkMoment_zero, transitionMatrix_one (q := 2) (by decide), one_mul,
    transitionMatrix_ringPairs (q := 2) (by decide),
    transitionMatrix_haar_two_sites (q := 2) (by decide),
    transitionMatrix_haarMoment (q := 2) (n := 4) (by decide) (by decide)]
  norm_num [Fin.prod_univ_succ, trace_bitstringProjector,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- This exercises the necessity direction: a finite coefficient witness rules
-- out every claimed CP error below 25/9 for the first four-site layer.
theorem fourSiteFirstLayerErrorLowerBound {ε : ℝ}
    (hCP :
      let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
        momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
      let circuit := fun depth : ℕ =>
        (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
          Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs 2 t.val).toEmbedding)).prod).prod
      let C := circuit 1
      let H := momentOp 2 (haarProb (2 ^ 4))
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

/-- info: 'SchurWeyl.Circuits.transitionMatrix_mul_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_mul_trace
