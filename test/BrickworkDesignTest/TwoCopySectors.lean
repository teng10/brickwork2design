import BrickworkDesign.Circuit.SectorReduction
import BrickworkDesign.Circuit.HaarSectors
import BrickworkDesign.Circuit.CircuitStochastic
import BrickworkDesign.Circuit.MatchingSectors
import BrickworkDesign.Circuit.SectorDynamics

/-!
# Concrete two-copy sector regressions

The one-qubit sector dimensions are unequal (3 and 1). An imaginary rank-one
map therefore checks that the trace dual does not conjugate, and the direction of
its weight.
-/

noncomputable section
open MeasureTheory
open SchurWeyl SchurWeyl.Circuits
open scoped BigOperators Matrix

namespace BrickworkDesignTest.TwoCopySectors

local notation "a₀" => (fun _ : Fin 1 => false)
local notation "a₁" => (fun _ : Fin 1 => true)
-- The rank-one map `X ↦ i Tr(E₀ X) E₁`.
local notation "T₁₀" => Complex.I • LinearMap.smulRight
  (LinearMap.comp (Matrix.traceLinearMap (Fin 2 → Fin (2 ^ 1)) ℂ ℂ)
    (LinearMap.mulLeft ℂ (twoCopySector 2 a₀))) (twoCopySector 2 a₁)

-- Actual symmetric and antisymmetric sector dimensions, with E = P / 2.
theorem qubitSectorDimensions :
    (twoCopySector 2 a₀).trace = 3 ∧ (twoCopySector 2 a₁).trace = 1 := by
  norm_num [trace_twoCopySector]

-- This map is deliberately complex and is not a quantum channel.
theorem imaginarySectorCoefficient :
    twoCopySectorKernel 2 (T₁₀) a₁ a₀ = Complex.I := by
  norm_num [twoCopySectorKernel_eq_trace, twoCopySector_mul, Matrix.trace_smul,
    trace_twoCopySector]
  ring

-- The trace pairing does not conjugate, so the reversed coefficient is 3i:
-- neither -3i nor i/3 is correct.
theorem imaginarySectorDualCoefficient :
    twoCopySectorKernel 2 (MatrixMap.dual (T₁₀)) a₀ a₁ = 3 * Complex.I := by
  rw [twoCopySectorKernel_dual (by decide), imaginarySectorCoefficient]
  norm_num [trace_twoCopySector]

-- The public reduction accepts arbitrary matrices, with no sector-span premise.
theorem qubitBrickworkFullInput
    (X : Matrix (Fin 2 → Fin (2 ^ (2 * 2))) (Fin 2 → Fin (2 ^ (2 * 2))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    circuit 3 X =
      ∑ a : Fin (2 * 2) → Bool, ∑ b : Fin (2 * 2) → Bool,
        (twoCopySectorKernel 2 (circuit 3) a b *
          (twoCopySector 2 b * X).trace) •
          ((twoCopySector 2 a).trace⁻¹ • twoCopySector 2 a) :=
  brickworkMoment_sector_reduction (by decide) 2 2 X

-- Consecutive half-word lengths exercise both possible endpoint matchings.
theorem qubitBrickworkSectorHalfWords :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    twoCopySectorKernel 2 (circuit 3) =
        twoCopySectorKernel 2 (circuit 2) *
          twoCopySectorKernel 2 (circuit 2).dual ∧
      twoCopySectorKernel 2 (circuit 5) =
        twoCopySectorKernel 2 (circuit 3) *
          twoCopySectorKernel 2 (circuit 3).dual :=
  ⟨brickworkMoment_sectorKernel_halfWord (by decide) 2 1,
    brickworkMoment_sectorKernel_halfWord (by decide) 2 2⟩


-- The paper's ordering is 00, 01, 10, 11; output sectors index rows.
theorem qubitLocalSectorMatrix :
    let labels : Fin 4 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, false], ![true, true]]
    (Matrix.of fun a b : Fin 4 =>
      twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 2))) (labels a) (labels b)) =
      !![(9 / 10 : ℂ), 0, 0, 9 / 10;
         0, 1 / 2, 1 / 2, 0;
         0, 1 / 2, 1 / 2, 0;
         1 / 10, 0, 0, 1 / 10] := by
  dsimp only
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]

-- Different global parity sectors have different normalization constants.
theorem threeQubitHaarParityWeights :
    twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 3)))
        ![false, false, false] ![false, false, false] = (3 / 4 : ℂ) ∧
      twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 3)))
        ![false, false, true] ![false, false, true] = (9 / 28 : ℂ) ∧
      twoCopySectorKernel 2 (momentOp 2 (haarProb (2 ^ 3)))
        ![false, false, false] ![false, false, true] = 0 := by
  norm_num [twoCopySectorKernel_haarMoment (q := 2) (n := 3) (by decide) (by decide),
    trace_twoCopySector, Fin.prod_univ_three, Matrix.cons_val_two]

-- Repeated gates on the same pair leave two sites uncovered; stochasticity still holds.
theorem repeatedPartialSectorStochastic :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let sites := fun _ : Fin 2 =>
      (Function.Embedding.sectR (0 : Fin 2) (Fin 2)).trans (ringPairs 2 0).toEmbedding
    (Matrix.of fun a b => (twoCopySectorKernel 2 (List.ofFn fun i => Φ (sites i)).prod a b).re) ∈
      Matrix.colStochastic ℝ (Fin 4 → Bool) :=
  twoCopySectorKernel_prod_momentOp_mem_colStochastic (by decide) _

-- No nonempty-register hypothesis is hidden in the stochastic interface.
theorem emptyRegisterSectorStochastic :
    let Φ := fun block : Fin 2 ↪ Fin 0 =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    (Matrix.of fun a b => (twoCopySectorKernel 2
      (List.ofFn fun i : Fin 0 => Φ (Fin.elim0 i)).prod a b).re) ∈
      Matrix.colStochastic ℝ (Fin 0 → Bool) :=
  twoCopySectorKernel_prod_momentOp_mem_colStochastic (by decide) _



-- Only the even matching can create 1001 from 0000 in one layer: its wrap pair is (3,0).
theorem qubitMatchingPhaseCoefficients :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let Ψ := fun block : Fin 2 ↪ Fin (2 * 1) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    twoCopySectorKernel 2 (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 1).toEmbedding)).prod
        ![true, false, false, true] (fun _ => false) = (9 / 100 : ℂ) ∧
      twoCopySectorKernel 2 (List.ofFn fun g : Fin 2 =>
          Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 0).toEmbedding)).prod
        ![true, false, false, true] (fun _ => false) = 0 ∧
      twoCopySectorKernel 2 (List.ofFn fun g : Fin 1 =>
          Ψ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 1 1).toEmbedding)).prod
        (fun _ => true) (fun _ => false) = (1 / 10 : ℂ) := by
  dsimp only
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- Empty products give the unique coefficient 1, for either phase.
theorem emptyMatchingSectorCoefficient (t : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 0) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    twoCopySectorKernel 2 (List.ofFn fun g : Fin 0 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 0 t).toEmbedding)).prod
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) = 1 := by
  dsimp only
  rw [twoCopySectorKernel_ringPairs (by decide)]
  simp

private theorem sum_bool_vectors {n : ℕ} (f : (Fin (n + 1) → Bool) → ℂ) :
    (∑ b, f b) = (∑ b : Fin n → Bool, f (Matrix.vecCons false b)) +
      ∑ b : Fin n → Bool, f (Matrix.vecCons true b) := by
  have h := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f).symm
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv, Matrix.vecCons, add_comm] using h

-- In physical time the odd layer acts first: the chronological half-word, the
-- trace dual of the Heisenberg moment, gives 369/5000. The Heisenberg moment itself
-- composes the layers in the other order and gives 9/200.
theorem qubitTwoLayerSectorCoefficient :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    twoCopySectorKernel 2 (circuit 2).dual
      ![true, false, false, true] (fun _ => false) = (369 / 5000 : ℂ) := by
  intro Φ circuit
  rw [brickworkMoment_dual_sectorKernel_succ (q := 2) (by decide) 2 1]
  rw [brickworkMoment_dual_sectorKernel_succ (q := 2) (by decide) 2 0, brickworkMoment_zero,
    MatrixMap.dual_one, twoCopySectorKernel_one (by decide), mul_one,
    Matrix.mul_apply]
  simp_rw [sum_bool_vectors]
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

theorem qubitTwoLayerHeisenbergCoefficient :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    twoCopySectorKernel 2 (circuit 2)
      ![true, false, false, true] (fun _ => false) = (9 / 200 : ℂ) := by
  intro Φ circuit
  rw [brickworkMoment_sectorKernel_succ (q := 2) (by decide) 2 1]
  rw [brickworkMoment_sectorKernel_succ (q := 2) (by decide) 2 0, brickworkMoment_zero,
    twoCopySectorKernel_one (by decide), one_mul, Matrix.mul_apply]
  simp_rw [sum_bool_vectors]
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- Repetition and uncovered sites do not permit a change of global parity.
theorem repeatedPartialCircuitParity :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let sites := fun _ : Fin 2 =>
      (Function.Embedding.sectR (0 : Fin 2) (Fin 2)).trans (ringPairs 2 0).toEmbedding
    twoCopySectorKernel 2 (List.ofFn fun i => Φ (sites i)).prod
      ![true, false, false, false] (fun _ => false) = 0 := by
  dsimp only
  apply twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne
  norm_num [Fin.prod_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]


end BrickworkDesignTest.TwoCopySectors

/-- info: 'SchurWeyl.Circuits.twoCopySector_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.twoCopySector_mul

/-- info: 'SchurWeyl.Circuits.twoCopySector_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.twoCopySector_isHermitian

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sector_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkMoment_sector_reduction

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_dual

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sectorKernel_halfWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkMoment_sectorKernel_halfWord

/-- info: 'SchurWeyl.Circuits.twoCopySector_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySector_posSemidef

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_mem_colStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_mem_colStochastic

/-- info: 'SchurWeyl.Circuits.sum_trace_twoCopySector_same_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.sum_trace_twoCopySector_same_parity

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_haarMoment_eq_parityWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_haarMoment_eq_parityWeight

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_haar_two_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_haar_two_sites

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_matching

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_ringPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_ringPairs

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sectorKernel_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_sectorKernel_succ

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_stationary_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_stationary_parity

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_mul_haarMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_prod_momentOp_mul_haarMoment

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_detailedBalance_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_detailedBalance_of_disjoint

/-- info: 'SchurWeyl.Circuits.brickworkMoment_dual_sectorKernel_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_dual_sectorKernel_succ
