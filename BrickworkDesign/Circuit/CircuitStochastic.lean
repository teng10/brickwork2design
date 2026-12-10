/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.TransitionMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Stochastic transition matrices of physical circuits

The complex `transitionMatrix` of an independent local-Haar circuit has real,
nonnegative entries and unit column sums. Its real-entry matrix belongs to
Mathlib's `Matrix.colStochastic`; taking real parts discards no information.

These facts need only `q ≥ 2`, which makes every normalized operator `Π_a`
well-defined. Empty, incomplete and overlapping schedules are allowed.
Composition of transition matrices additionally requires preservation of the
span of the `P_a`, proved separately for schedules of two-site Haar gates.
The proofs here use complete positivity and trace preservation of the physical
moment channels and introduce no new definitions.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open MeasureTheory

namespace SchurWeyl.Circuits

private theorem projector_trace_inv_nonneg {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    0 ≤ (bitstringProjector q a).trace⁻¹ := by
  have hr := trace_bitstringProjector_eq_ofReal q a
  rw [hr, ← Complex.ofReal_inv, Complex.zero_le_real]
  exact inv_nonneg.mpr (by simpa only [hr, Complex.ofReal_re] using
    (trace_bitstringProjector_re_pos hq a).le)

/-- A positive map has nonnegative coefficients between the normalized operators Π_a. -/
private theorem transitionMatrix_nonneg_of_isPositive {n q : ℕ} (hq : 2 ≤ q)
    {T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ} (hT : T.IsPositive)
    (a b : Fin n → Bool) :
    0 ≤ transitionMatrix q T a b := by
  rw [transitionMatrix_eq_trace]
  exact (bitstringProjector_posSemidef q a).trace_mul_nonneg
    (hT ((bitstringProjector_posSemidef q b).smul (projector_trace_inv_nonneg hq b)))

/-- A trace-preserving map has unit column sums between the normalized operators Π_a. -/
private theorem sum_transitionMatrix_of_isTracePreserving {n q : ℕ} (hq : 2 ≤ q)
    {T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    (hT : T.IsTracePreserving) (b : Fin n → Bool) :
    ∑ a, transitionMatrix q T a b = 1 := by
  have hb : (bitstringProjector q b).trace ≠ 0 := by
    intro h
    have := trace_bitstringProjector_re_pos hq b
    simp only [h, Complex.zero_re, lt_self_iff_false] at this
  simp only [transitionMatrix_eq_trace]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_bitstringProjector, Matrix.one_mul, hT,
    Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hb]

/-- Every physical unitary gives nonnegative real coefficients between the normalized operators Π_a. -/
theorem transitionMatrix_momentOp_dirac_nonneg {n q : ℕ} (hq : 2 ≤ q)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    0 ≤ transitionMatrix q (momentOp 2 (Measure.dirac U)) a b :=
  transitionMatrix_nonneg_of_isPositive hq (momentOp_isCompletelyPositive 2 _).IsPositive a b

/-- Normalized operators Π_a have unit total output coefficient under every physical unitary. -/
theorem sum_transitionMatrix_momentOp_dirac {n q : ℕ} (hq : 2 ≤ q)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (b : Fin n → Bool) :
    ∑ a, transitionMatrix q (momentOp 2 (Measure.dirac U)) a b = 1 :=
  sum_transitionMatrix_of_isTracePreserving hq (momentOp_isTracePreserving 2 _) b

/-- Transition coefficients of a finite unitary ensemble are the averages of the
coefficients of its individual unitaries. -/
theorem transitionMatrix_integral {n : ℕ} (q : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin (q ^ n)) ℂ)) [IsFiniteMeasure μ]
    (a b : Fin n → Bool) :
    transitionMatrix q (momentOp 2 μ) a b =
      ∫ U, transitionMatrix q (momentOp 2 (Measure.dirac U)) a b ∂μ := by
  rw [transitionMatrix_eq_trace, trace_mul_momentOp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [transitionMatrix_eq_trace, momentOp_dirac, MatrixMap.conj_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_piProd]
  simp only [Matrix.star_eq_conjTranspose]

/-- Actual independent local-Haar circuits have nonnegative real transition coefficients,
without any covering or disjointness assumption on their schedule. -/
theorem transitionMatrix_prod_momentOp_nonneg {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    0 ≤ transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b := by
  intro Φ
  rw [← momentOp_circuit q 2 sites]
  exact transitionMatrix_nonneg_of_isPositive hq
    (momentOp_isCompletelyPositive 2 _).IsPositive a b

/-- The actual circuit coefficients equal their real parts; no imaginary component is discarded. -/
theorem transitionMatrix_prod_momentOp_eq_re {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b =
      ((transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b).re : ℂ) :=
  Complex.eq_re_of_ofReal_le (transitionMatrix_prod_momentOp_nonneg hq sites a b)

/-- The transition coefficients of an arbitrary local-Haar circuit have unit column sums. -/
theorem sum_transitionMatrix_prod_momentOp {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    ∑ a, transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b = 1 := by
  intro Φ
  rw [← momentOp_circuit q 2 sites]
  exact sum_transitionMatrix_of_isTracePreserving hq (momentOp_isTracePreserving 2 _) b

/-- Taking the real entries of the actual circuit transition matrix gives a Mathlib column-stochastic
matrix; `transitionMatrix_prod_momentOp_eq_re` ensures this loses no information. -/
theorem transitionMatrix_prod_momentOp_mem_colStochastic {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (Matrix.of fun a b => (transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b).re) ∈
      Matrix.colStochastic ℝ (Fin n → Bool) := by
  intro Φ
  rw [Matrix.mem_colStochastic_iff_sum]
  constructor
  · intro a b
    exact (Complex.nonneg_iff.mp (transitionMatrix_prod_momentOp_nonneg hq sites a b)).1
  · intro b
    have h := congrArg Complex.re (sum_transitionMatrix_prod_momentOp hq sites b)
    simpa only [Complex.re_sum, Complex.one_re, Matrix.of_apply] using h

/-- Global Haar averaging also gives nonnegative real transition coefficients. -/
theorem transitionMatrix_haarMoment_nonneg {n q : ℕ} (hq : 2 ≤ q)
    (a b : Fin n → Bool) :
    0 ≤ transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b :=
  transitionMatrix_nonneg_of_isPositive hq (momentOp_isCompletelyPositive 2 _).IsPositive a b

/-- Global Haar transition coefficients have unit column sums, including the empty register. -/
theorem sum_transitionMatrix_haarMoment {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    ∑ a, transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b = 1 :=
  sum_transitionMatrix_of_isTracePreserving hq (momentOp_isTracePreserving 2 _) b

end SchurWeyl.Circuits
