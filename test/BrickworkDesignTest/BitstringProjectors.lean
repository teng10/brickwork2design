import BrickworkDesign.Circuit.TransitionMatrix
import BrickworkDesign.Circuit.HaarTransition
import BrickworkDesign.Circuit.CircuitStochastic
import BrickworkDesign.Circuit.MatchingTransitions
import BrickworkDesign.Circuit.TransitionDynamics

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

namespace BrickworkDesignTest.BitstringProjectors

local notation "a₀" => (fun _ : Fin 1 => false)
local notation "a₁" => (fun _ : Fin 1 => true)
-- The rank-one map `X ↦ i Tr(E₀ X) E₁`.
local notation "T₁₀" => Complex.I • LinearMap.smulRight
  (LinearMap.comp (Matrix.traceLinearMap (Fin 2 → Fin (2 ^ 1)) ℂ ℂ)
    (LinearMap.mulLeft ℂ (bitstringProjector 2 a₀))) (bitstringProjector 2 a₁)

-- Actual symmetric and antisymmetric sector dimensions, with E = P / 2.
theorem qubitProjectorDimensions :
    (bitstringProjector 2 a₀).trace = 3 ∧ (bitstringProjector 2 a₁).trace = 1 := by
  norm_num [trace_bitstringProjector]

-- This map is deliberately complex and is not a quantum channel.
theorem imaginaryTransitionCoefficient :
    transitionMatrix 2 (T₁₀) a₁ a₀ = Complex.I := by
  norm_num [transitionMatrix_eq_trace, bitstringProjector_mul, Matrix.trace_smul,
    trace_bitstringProjector]
  ring

-- The trace pairing does not conjugate, so the reversed coefficient is 3i:
-- neither -3i nor i/3 is correct.
theorem imaginaryDualTransitionCoefficient :
    transitionMatrix 2 (MatrixMap.dual (T₁₀)) a₀ a₁ = 3 * Complex.I := by
  rw [transitionMatrix_dual (by decide), imaginaryTransitionCoefficient]
  norm_num [trace_bitstringProjector]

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
        (transitionMatrix 2 (circuit 3) a b *
          (bitstringProjector 2 b * X).trace) •
          ((bitstringProjector 2 a).trace⁻¹ • bitstringProjector 2 a) :=
  brickworkMoment_operator_expansion (by decide) 2 2 X

-- Consecutive factorization lengths exercise both possible endpoint matchings.
theorem qubitBrickworkTransitionFactorizations :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    transitionMatrix 2 (circuit 3) =
        transitionMatrix 2 (circuit 2) *
          transitionMatrix 2 (circuit 2).dual ∧
      transitionMatrix 2 (circuit 5) =
        transitionMatrix 2 (circuit 3) *
          transitionMatrix 2 (circuit 3).dual :=
  ⟨brickworkMoment_transitionMatrix_mul_dual_self (by decide) 2 1,
    brickworkMoment_transitionMatrix_mul_dual_self (by decide) 2 2⟩


-- The paper's ordering is 00, 01, 10, 11; output sectors index rows.
theorem qubitLocalTransitionMatrix :
    let labels : Fin 4 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, false], ![true, true]]
    (Matrix.of fun a b : Fin 4 =>
      transitionMatrix 2 (momentOp 2 (haarProb (2 ^ 2))) (labels a) (labels b)) =
      !![(9 / 10 : ℂ), 0, 0, 9 / 10;
         0, 1 / 2, 1 / 2, 0;
         0, 1 / 2, 1 / 2, 0;
         1 / 10, 0, 0, 1 / 10] := by
  dsimp only
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [transitionMatrix_haar_two_sites (q := 2) (by decide)]

-- Different global parity sectors have different normalization constants.
theorem threeQubitHaarParityWeights :
    transitionMatrix 2 (momentOp 2 (haarProb (2 ^ 3)))
        ![false, false, false] ![false, false, false] = (3 / 4 : ℂ) ∧
      transitionMatrix 2 (momentOp 2 (haarProb (2 ^ 3)))
        ![false, false, true] ![false, false, true] = (9 / 28 : ℂ) ∧
      transitionMatrix 2 (momentOp 2 (haarProb (2 ^ 3)))
        ![false, false, false] ![false, false, true] = 0 := by
  norm_num [transitionMatrix_haarMoment (q := 2) (n := 3) (by decide) (by decide),
    trace_bitstringProjector, Fin.prod_univ_three, Matrix.cons_val_two]

-- Repeated gates on the same pair leave two sites uncovered; stochasticity still holds.
theorem repeatedPartialCircuitStochastic :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let sites := fun _ : Fin 2 =>
      (Function.Embedding.sectR (0 : Fin 2) (Fin 2)).trans (ringPairs 2 0).toEmbedding
    (Matrix.of fun a b => (transitionMatrix 2 (List.ofFn fun i => Φ (sites i)).prod a b).re) ∈
      Matrix.colStochastic ℝ (Fin 4 → Bool) :=
  transitionMatrix_prod_momentOp_mem_colStochastic (by decide) _

-- No nonempty-register hypothesis is hidden in the stochastic interface.
theorem emptyRegisterCircuitStochastic :
    let Φ := fun block : Fin 2 ↪ Fin 0 =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    (Matrix.of fun a b => (transitionMatrix 2
      (List.ofFn fun i : Fin 0 => Φ (Fin.elim0 i)).prod a b).re) ∈
      Matrix.colStochastic ℝ (Fin 0 → Bool) :=
  transitionMatrix_prod_momentOp_mem_colStochastic (by decide) _



-- Only the even matching can create 1001 from 0000 in one layer: its wrap pair is (3,0).
theorem qubitMatchingPhaseCoefficients :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let Ψ := fun block : Fin 2 ↪ Fin (2 * 1) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    transitionMatrix 2 (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 1).toEmbedding)).prod
        ![true, false, false, true] (fun _ => false) = (9 / 100 : ℂ) ∧
      transitionMatrix 2 (List.ofFn fun g : Fin 2 =>
          Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 0).toEmbedding)).prod
        ![true, false, false, true] (fun _ => false) = 0 ∧
      transitionMatrix 2 (List.ofFn fun g : Fin 1 =>
          Ψ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 1 1).toEmbedding)).prod
        (fun _ => true) (fun _ => false) = (1 / 10 : ℂ) := by
  dsimp only
  simp_rw [transitionMatrix_ringPairs (q := 2) (by decide),
    transitionMatrix_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- Empty products give the unique coefficient 1, for either phase.
theorem emptyMatchingTransitionCoefficient (t : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 0) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    transitionMatrix 2 (List.ofFn fun g : Fin 0 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs 0 t).toEmbedding)).prod
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) = 1 := by
  dsimp only
  rw [transitionMatrix_ringPairs (by decide)]
  simp

private theorem sum_bool_vectors {n : ℕ} (f : (Fin (n + 1) → Bool) → ℂ) :
    (∑ b, f b) = (∑ b : Fin n → Bool, f (Matrix.vecCons false b)) +
      ∑ b : Fin n → Bool, f (Matrix.vecCons true b) := by
  have h := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f).symm
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv, Matrix.vecCons, add_comm] using h

-- In physical time the odd layer acts first: the chronological factorization, the
-- trace dual of the Heisenberg moment, gives 369/5000. The Heisenberg moment itself
-- composes the layers in the other order and gives 9/200.
theorem qubitTwoLayerTransitionCoefficient :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin 2 =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs 2 t.val).toEmbedding)).prod).prod
    transitionMatrix 2 (circuit 2).dual
      ![true, false, false, true] (fun _ => false) = (369 / 5000 : ℂ) := by
  intro Φ circuit
  rw [brickworkMoment_dual_transitionMatrix_succ (q := 2) (by decide) 2 1]
  rw [brickworkMoment_dual_transitionMatrix_succ (q := 2) (by decide) 2 0, brickworkMoment_zero,
    MatrixMap.dual_one, transitionMatrix_one (by decide), mul_one,
    Matrix.mul_apply]
  simp_rw [sum_bool_vectors]
  simp_rw [transitionMatrix_ringPairs (q := 2) (by decide),
    transitionMatrix_haar_two_sites (q := 2) (by decide)]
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
    transitionMatrix 2 (circuit 2)
      ![true, false, false, true] (fun _ => false) = (9 / 200 : ℂ) := by
  intro Φ circuit
  rw [brickworkMoment_transitionMatrix_succ (q := 2) (by decide) 2 1]
  rw [brickworkMoment_transitionMatrix_succ (q := 2) (by decide) 2 0, brickworkMoment_zero,
    transitionMatrix_one (by decide), one_mul, Matrix.mul_apply]
  simp_rw [sum_bool_vectors]
  simp_rw [transitionMatrix_ringPairs (q := 2) (by decide),
    transitionMatrix_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- Repetition and uncovered sites do not permit a change of global parity.
theorem repeatedPartialCircuitParity :
    let Φ := fun block : Fin 2 ↪ Fin (2 * 2) =>
      momentOp 2 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let sites := fun _ : Fin 2 =>
      (Function.Embedding.sectR (0 : Fin 2) (Fin 2)).trans (ringPairs 2 0).toEmbedding
    transitionMatrix 2 (List.ofFn fun i => Φ (sites i)).prod
      ![true, false, false, false] (fun _ => false) = 0 := by
  dsimp only
  apply transitionMatrix_prod_momentOp_eq_zero_of_parity_ne
  norm_num [Fin.prod_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]


end BrickworkDesignTest.BitstringProjectors

/-- info: 'SchurWeyl.Circuits.bitstringProjector_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.bitstringProjector_mul

/-- info: 'SchurWeyl.Circuits.bitstringProjector_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.bitstringProjector_isHermitian

/-- info: 'SchurWeyl.Circuits.brickworkMoment_operator_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkMoment_operator_expansion

/-- info: 'SchurWeyl.Circuits.transitionMatrix_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.transitionMatrix_dual

/--
info: 'SchurWeyl.Circuits.brickworkMoment_transitionMatrix_mul_dual_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkMoment_transitionMatrix_mul_dual_self

/-- info: 'SchurWeyl.Circuits.bitstringProjector_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.bitstringProjector_posSemidef

/-- info: 'SchurWeyl.Circuits.transitionMatrix_prod_momentOp_mem_colStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_prod_momentOp_mem_colStochastic

/-- info: 'SchurWeyl.Circuits.sum_trace_bitstringProjector_same_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.sum_trace_bitstringProjector_same_parity

/-- info: 'SchurWeyl.Circuits.transitionMatrix_haarMoment_eq_parityWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_haarMoment_eq_parityWeight

/-- info: 'SchurWeyl.Circuits.transitionMatrix_haar_two_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_haar_two_sites

/-- info: 'SchurWeyl.Circuits.transitionMatrix_prod_momentOp_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_prod_momentOp_matching

/-- info: 'SchurWeyl.Circuits.transitionMatrix_ringPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_ringPairs

/-- info: 'SchurWeyl.Circuits.brickworkMoment_transitionMatrix_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_transitionMatrix_succ

/-- info: 'SchurWeyl.Circuits.transitionMatrix_prod_momentOp_eq_zero_of_parity_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_prod_momentOp_eq_zero_of_parity_ne

/-- info: 'SchurWeyl.Circuits.transitionMatrix_prod_momentOp_stationary_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_prod_momentOp_stationary_parity

/-- info: 'SchurWeyl.Circuits.transitionMatrix_prod_momentOp_mul_haarMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_prod_momentOp_mul_haarMoment

/-- info: 'SchurWeyl.Circuits.transitionMatrix_detailedBalance_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.transitionMatrix_detailedBalance_of_disjoint

/-- info: 'SchurWeyl.Circuits.brickworkMoment_dual_transitionMatrix_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_dual_transitionMatrix_succ
