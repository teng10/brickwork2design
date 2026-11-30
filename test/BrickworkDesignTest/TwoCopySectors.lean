import BrickworkDesign.Circuit.SectorReduction
import BrickworkDesign.Circuit.HaarSectors
import BrickworkDesign.Circuit.CircuitStochastic
import BrickworkDesign.Circuit.MatchingSectors
import BrickworkDesign.Circuit.SectorDynamics

/-!
# Concrete two-copy sector regressions

The one-qubit sector dimensions are unequal (3 and 1). An imaginary rank-one
map therefore checks both conjugation and the direction of the adjoint weight.
-/

noncomputable section
open MeasureTheory
open SchurWeyl SchurWeyl.Circuits InnerProductSpace
open scoped BigOperators Matrix

namespace BrickworkDesignTest.TwoCopySectors

local notation "a₀" => (fun _ : Fin 1 => false)
local notation "a₁" => (fun _ : Fin 1 => true)
local notation "v₀" => endVec (twoCopySector 2 a₀)
local notation "v₁" => endVec (twoCopySector 2 a₁)

-- Actual symmetric and antisymmetric sector dimensions, with E = P / 2.
theorem qubitSectorDimensions :
    LinearMap.trace ℂ (TensV (2 ^ 1) 2) (twoCopySector 2 a₀) = 3 ∧
      LinearMap.trace ℂ (TensV (2 ^ 1) 2) (twoCopySector 2 a₁) = 1 := by
  norm_num [trace_twoCopySector]

-- This map is deliberately complex and is not a quantum channel.
theorem imaginarySectorCoefficient :
    twoCopySectorKernel 2 (Complex.I • rankOne ℂ v₁ v₀) a₁ a₀ = Complex.I := by
  simp only [twoCopySectorKernel, Matrix.of_apply, _root_.smul_apply,
    rankOne_apply, inner_smul_right, inner_endVec_twoCopySector]
  norm_num [trace_twoCopySector]

-- The reversed coefficient is -3i: neither +3i nor -i/3 is correct.
theorem imaginarySectorAdjointCoefficient :
    twoCopySectorKernel 2 (Complex.I • rankOne ℂ v₁ v₀).adjoint a₀ a₁ =
      -3 * Complex.I := by
  rw [twoCopySectorKernel_adjoint (by decide), imaginarySectorCoefficient]
  norm_num [trace_twoCopySector]

-- The public reduction accepts arbitrary operators, with no sector-span premise.
theorem qubitBrickworkFullInput (X : Module.End ℂ (TensV (2 ^ (2 * 2)) 2)) :
    (endVec.symm.conj ((brickworkMoment 2 2 2 3)).toLinearMap) X =
      ∑ a : Fin (2 * 2) → Bool, ∑ b : Fin (2 * 2) → Bool,
        (twoCopySectorKernel 2 (brickworkMoment 2 2 2 3) a b *
          LinearMap.trace ℂ (TensV (2 ^ (2 * 2)) 2) (twoCopySector 2 b * X)) •
          ((LinearMap.trace ℂ (TensV (2 ^ (2 * 2)) 2) (twoCopySector 2 a))⁻¹ •
            twoCopySector 2 a) :=
  brickworkMoment_sector_reduction (by decide) 2 2 X

-- Consecutive half-word lengths exercise both possible endpoint matchings.
theorem qubitBrickworkSectorHalfWords :
    twoCopySectorKernel 2 (brickworkMoment 2 2 2 3) =
        twoCopySectorKernel 2 (brickworkMoment 2 2 2 2) *
          twoCopySectorKernel 2 (brickworkMoment 2 2 2 2).adjoint ∧
      twoCopySectorKernel 2 (brickworkMoment 2 2 2 5) =
        twoCopySectorKernel 2 (brickworkMoment 2 2 2 3) *
          twoCopySectorKernel 2 (brickworkMoment 2 2 2 3).adjoint :=
  ⟨brickworkMoment_sectorKernel_halfWord (by decide) 2 1,
    brickworkMoment_sectorKernel_halfWord (by decide) 2 2⟩


-- The paper's ordering is 00, 01, 10, 11; output sectors index rows.
theorem qubitLocalSectorMatrix :
    let labels : Fin 4 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, false], ![true, true]]
    (Matrix.of fun a b : Fin 4 =>
      twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 2))) (labels a) (labels b)) =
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
    twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 3)))
        ![false, false, false] ![false, false, false] = (3 / 4 : ℂ) ∧
      twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 3)))
        ![false, false, true] ![false, false, true] = (9 / 28 : ℂ) ∧
      twoCopySectorKernel 2 ((∫ U, vecActOn (k := 2) U ∂haarProb (2 ^ 3)))
        ![false, false, false] ![false, false, true] = 0 := by
  norm_num [twoCopySectorKernel_haarMoment (q := 2) (n := 3) (by decide) (by decide),
    trace_twoCopySector, Fin.prod_univ_three, Matrix.cons_val_two]

-- Repeated gates on the same pair leave two sites uncovered; stochasticity still holds.
theorem repeatedPartialSectorStochastic :
    (Matrix.of fun a b => (twoCopySectorKernel 2
      (circuitMoment 2 2 (fun _ : Fin 2 => (fun g : Fin 2 => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 0).toEmbedding) 0)) a b).re) ∈
      Matrix.colStochastic ℝ (Fin 4 → Bool) :=
  twoCopySectorKernel_circuitMoment_mem_colStochastic (by decide) _

-- No nonempty-register hypothesis is hidden in the stochastic interface.
theorem emptyRegisterSectorStochastic :
    (Matrix.of fun a b => (twoCopySectorKernel 2
      (circuitMoment 2 2 (fun i : Fin 0 => (Fin.elim0 i : Fin 2 ↪ Fin 0))) a b).re) ∈
      Matrix.colStochastic ℝ (Fin 0 → Bool) :=
  twoCopySectorKernel_circuitMoment_mem_colStochastic (by decide) _



-- Only the even matching can create 1001 from 0000 in one layer: its wrap pair is (3,0).
theorem qubitMatchingPhaseCoefficients :
    twoCopySectorKernel 2 (circuitMoment 2 2 ((fun g : Fin 2 => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 1).toEmbedding)))
        ![true, false, false, true] (fun _ => false) = (9 / 100 : ℂ) ∧
      twoCopySectorKernel 2 (circuitMoment 2 2 ((fun g : Fin 2 => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 0).toEmbedding)))
        ![true, false, false, true] (fun _ => false) = 0 ∧
      twoCopySectorKernel 2 (circuitMoment 2 2 ((fun g : Fin 1 => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 1 1).toEmbedding)))
        (fun _ => true) (fun _ => false) = (1 / 10 : ℂ) := by
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

-- Empty products give the unique coefficient 1, for either phase.
theorem emptyMatchingSectorCoefficient (t : ℕ) :
    twoCopySectorKernel 2 (circuitMoment 2 2 ((fun g : Fin 0 => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 0 t).toEmbedding)))
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) = 1 := by
  rw [twoCopySectorKernel_ringPairs (by decide)]
  simp

private theorem sum_bool_vectors {n : ℕ} (f : (Fin (n + 1) → Bool) → ℂ) :
    (∑ b, f b) = (∑ b : Fin n → Bool, f (Matrix.vecCons false b)) +
      ∑ b : Fin n → Bool, f (Matrix.vecCons true b) := by
  have h := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f).symm
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv, Matrix.vecCons, add_comm] using h

-- In physical time the odd layer acts first: the chronological half-word, the
-- adjoint of the Heisenberg moment, gives 369/5000. The Heisenberg moment itself
-- composes the layers in the other order and gives 9/200.
theorem qubitTwoLayerSectorCoefficient :
    twoCopySectorKernel 2 (brickworkMoment 2 2 2 2).adjoint
      ![true, false, false, true] (fun _ => false) = (369 / 5000 : ℂ) := by
  rw [brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 2 1]
  rw [brickworkMoment_adjoint_sectorKernel_succ (q := 2) (by decide) 2 0, brickworkMoment_zero,
    ContinuousLinearMap.adjoint_one, twoCopySectorKernel_one (by decide), mul_one,
    Matrix.mul_apply]
  simp_rw [sum_bool_vectors]
  simp_rw [twoCopySectorKernel_ringPairs (q := 2) (by decide),
    twoCopySectorKernel_haar_two_sites (q := 2) (by decide)]
  norm_num [Fin.prod_univ_two,
    ringPairs, finProdFinEquiv, finRotate_apply, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

theorem qubitTwoLayerHeisenbergCoefficient :
    twoCopySectorKernel 2 (brickworkMoment 2 2 2 2)
      ![true, false, false, true] (fun _ => false) = (9 / 200 : ℂ) := by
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
    twoCopySectorKernel 2 (circuitMoment 2 2 (fun _ : Fin 2 => (fun g : Fin 2 => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 0).toEmbedding) 0))
      ![true, false, false, false] (fun _ => false) = 0 := by
  apply twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne
  norm_num [Fin.prod_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]


end BrickworkDesignTest.TwoCopySectors

/-- info: 'SchurWeyl.Circuits.twoCopySector_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.twoCopySector_mul

/-- info: 'SchurWeyl.Circuits.twoCopySector_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.twoCopySector_isHermitian

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sector_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkMoment_sector_reduction

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_adjoint

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sectorKernel_halfWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.brickworkMoment_sectorKernel_halfWord

/-- info: 'SchurWeyl.Circuits.twoCopySector_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySector_posSemidef

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_mem_colStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_mem_colStochastic

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_adjoint

/-- info: 'SchurWeyl.Circuits.sum_trace_twoCopySector_same_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.sum_trace_twoCopySector_same_parity

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_haarMoment_eq_parityWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_haarMoment_eq_parityWeight

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_haar_two_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_haar_two_sites

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_matching

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_ringPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_ringPairs

/-- info: 'SchurWeyl.Circuits.brickworkMoment_sectorKernel_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_sectorKernel_succ

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_stationary_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_stationary_parity

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_mul_integral_vecActOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_circuitMoment_mul_integral_vecActOn

/-- info: 'SchurWeyl.Circuits.twoCopySectorKernel_detailedBalance_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.twoCopySectorKernel_detailedBalance_of_disjoint

/-- info: 'SchurWeyl.Circuits.brickworkMoment_adjoint_sectorKernel_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.brickworkMoment_adjoint_sectorKernel_succ
