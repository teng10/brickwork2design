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

-- The chronological two-layer half-word is not its own trace dual. Reversing its order
-- gives 64/225.
theorem fourSiteHalfWordChiSquared :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    chiSquared
      (fun x => (twoCopySectorKernel 2 (circuit 2).dual
        x ![true, true, false, false]).re)
      (fun x => (twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 4)))
        x ![true, true, false, false]).re) = 576 / 15625 := by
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
    ringPairs, finProdFinEquiv, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- The odd parity reference is normalized separately; this column has already mixed.
theorem fourSiteOddHalfWordChiSquared :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    chiSquared
      (fun x => (twoCopySectorKernel 2 (circuit 2).dual
        x ![true, false, false, false]).re)
      (fun x => (twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 4)))
        x ![true, false, false, false]).re) = 0 := by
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
    ringPairs, finProdFinEquiv, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]


-- The public diagonal bridge uses literal depths 2 and 3.
theorem fourSiteDiagonalRelativeError :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    (twoCopySectorKernel 2 (circuit 3)
      ![true, true, false, false] ![true, true, false, false]).re /
      (twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 4)))
        ![true, true, false, false] ![true, true, false, false]).re - 1 = 576 / 15625 := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  rw [brickworkMoment_diagonal_eq_chiSquared (q := 2) (m := 2) (by decide) (by decide) 1]
  exact fourSiteHalfWordChiSquared

-- The all-entry endpoint covers both parity blocks and zero entries between them.
theorem twoSiteExactEntrywise (a b : Fin 2 → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 1) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 1 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 1 t.val).toEmbedding)).prod).prod
    |(twoCopySectorKernel 2 (circuit 1) a b).re -
      (twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 2))) a b).re| ≤ 0 := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hbnd := brickworkMoment_entrywise_le_of_chiSquared (q := 2) (m := 1)
    (by decide) (by decide) 0 (ε := 0) ?_ a b
  · simpa using hbnd
  intro c
  have hc : c = ![c 0, c 1] := by ext i; fin_cases i <;> rfl
  rw [hc]
  cases c 0 <;> cases c 1 <;>
    simp_rw [brickworkMoment_dual_sectorKernel_succ (q := 2) (by decide) 1 0,
      brickworkMoment_zero, MatrixMap.dual_one,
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
