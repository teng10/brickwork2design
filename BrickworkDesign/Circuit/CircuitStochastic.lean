/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.SectorReduction
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Physical sector coefficients are stochastic

The existing complex `twoCopySectorKernel` of any actual independent local-Haar
circuit has real nonnegative entries and unit column sums. The real-entry matrix
belongs to Mathlib's `Matrix.colStochastic`; a separate equality to the complex
coefficient matrix ensures that taking real parts discards no information.

These facts need only `q ≥ 2`, which makes the normalized input sectors defined.
There is no covering, disjointness, or positive-depth assumption. They do not by
themselves identify the local four-state update or assert that kernels compose
for schedules that fail to preserve the sector span.

A circuit is read as the moment of its product-Haar ensemble (`momentOp_circuit`).
The proofs use only that moments of unitary ensembles are completely positive and
trace preserving, and introduce no new definitions.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open MeasureTheory

namespace SchurWeyl.Circuits

private theorem sector_trace_inv_nonneg {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    0 ≤ (twoCopySector q a).trace⁻¹ := by
  have hr := trace_twoCopySector_eq_ofReal q a
  rw [hr, ← Complex.ofReal_inv, Complex.zero_le_real]
  exact inv_nonneg.mpr (by simpa only [hr, Complex.ofReal_re] using
    (trace_twoCopySector_re_pos hq a).le)

/-- A positive map has nonnegative coefficients between normalized sectors. -/
private theorem twoCopySectorKernel_nonneg_of_isPositive {n q : ℕ} (hq : 2 ≤ q)
    {T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ} (hT : T.IsPositive)
    (a b : Fin n → Bool) :
    0 ≤ twoCopySectorKernel q T a b := by
  rw [twoCopySectorKernel_eq_trace]
  exact (twoCopySector_posSemidef q a).trace_mul_nonneg
    (hT ((twoCopySector_posSemidef q b).smul (sector_trace_inv_nonneg hq b)))

/-- A trace-preserving map has unit column sums between normalized sectors. -/
private theorem sum_twoCopySectorKernel_of_isTracePreserving {n q : ℕ} (hq : 2 ≤ q)
    {T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    (hT : T.IsTracePreserving) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q T a b = 1 := by
  have hb : (twoCopySector q b).trace ≠ 0 := by
    intro h
    have := trace_twoCopySector_re_pos hq b
    simp only [h, Complex.zero_re, lt_self_iff_false] at this
  simp only [twoCopySectorKernel_eq_trace]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_twoCopySector, Matrix.one_mul, hT,
    Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hb]

/-- Every physical unitary gives nonnegative real coefficients between normalized sectors. -/
theorem twoCopySectorKernel_momentOp_dirac_nonneg {n q : ℕ} (hq : 2 ≤ q)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    0 ≤ twoCopySectorKernel q (momentOp 2 (Measure.dirac U)) a b :=
  twoCopySectorKernel_nonneg_of_isPositive hq (momentOp_isCompletelyPositive 2 _).IsPositive a b

/-- Normalized input sectors have unit total output coefficient under every physical unitary. -/
theorem sum_twoCopySectorKernel_momentOp_dirac {n q : ℕ} (hq : 2 ≤ q)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q (momentOp 2 (Measure.dirac U)) a b = 1 :=
  sum_twoCopySectorKernel_of_isTracePreserving hq (momentOp_isTracePreserving 2 _) b

/-- Sector coefficients of a finite unitary ensemble are the averages of the
coefficients of its individual unitaries. -/
theorem twoCopySectorKernel_integral {n : ℕ} (q : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin (q ^ n)) ℂ)) [IsFiniteMeasure μ]
    (a b : Fin n → Bool) :
    twoCopySectorKernel q (momentOp 2 μ) a b =
      ∫ U, twoCopySectorKernel q (momentOp 2 (Measure.dirac U)) a b ∂μ := by
  rw [twoCopySectorKernel_eq_trace, trace_mul_momentOp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [twoCopySectorKernel_eq_trace, momentOp_dirac, MatrixMap.conj_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_piProd]
  simp only [Matrix.star_eq_conjTranspose]

/-- Actual independent local-Haar circuits have nonnegative real sector coefficients,
without any covering or disjointness assumption on their schedule. -/
theorem twoCopySectorKernel_prod_momentOp_nonneg {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    0 ≤ twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b := by
  intro Φ
  rw [← momentOp_circuit q 2 sites]
  exact twoCopySectorKernel_nonneg_of_isPositive hq
    (momentOp_isCompletelyPositive 2 _).IsPositive a b

/-- The actual circuit coefficients equal their real parts; no imaginary component is discarded. -/
theorem twoCopySectorKernel_prod_momentOp_eq_re {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b =
      ((twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b).re : ℂ) :=
  Complex.eq_re_of_ofReal_le (twoCopySectorKernel_prod_momentOp_nonneg hq sites a b)

/-- The trace dual of a physical circuit has the trace-weighted transpose of its sector
kernel. This is `twoCopySectorKernel_dual` for circuit moments. -/
theorem twoCopySectorKernel_prod_momentOp_dual {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    twoCopySectorKernel q (MatrixMap.dual (List.ofFn fun i => Φ (sites i)).prod) a b =
      ((twoCopySector q a).trace / (twoCopySector q b).trace) *
        twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod b a :=
  twoCopySectorKernel_dual hq _ a b

/-- The sector coefficients of an arbitrary local-Haar circuit have unit column sums. -/
theorem sum_twoCopySectorKernel_prod_momentOp {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    ∑ a, twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b = 1 := by
  intro Φ
  rw [← momentOp_circuit q 2 sites]
  exact sum_twoCopySectorKernel_of_isTracePreserving hq (momentOp_isTracePreserving 2 _) b

/-- Taking the real entries of the actual circuit kernel gives a Mathlib column-stochastic
matrix; `twoCopySectorKernel_prod_momentOp_eq_re` ensures this loses no information. -/
theorem twoCopySectorKernel_prod_momentOp_mem_colStochastic {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (Matrix.of fun a b => (twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b).re) ∈
      Matrix.colStochastic ℝ (Fin n → Bool) := by
  intro Φ
  rw [Matrix.mem_colStochastic_iff_sum]
  constructor
  · intro a b
    exact (Complex.nonneg_iff.mp (twoCopySectorKernel_prod_momentOp_nonneg hq sites a b)).1
  · intro b
    have h := congrArg Complex.re (sum_twoCopySectorKernel_prod_momentOp hq sites b)
    simpa only [Complex.re_sum, Complex.one_re, Matrix.of_apply] using h

/-- Global Haar averaging also gives nonnegative real sector coefficients. -/
theorem twoCopySectorKernel_haarMoment_nonneg {n q : ℕ} (hq : 2 ≤ q)
    (a b : Fin n → Bool) :
    0 ≤ twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b :=
  twoCopySectorKernel_nonneg_of_isPositive hq (momentOp_isCompletelyPositive 2 _).IsPositive a b

/-- Global Haar sector coefficients have unit column sums, including the empty register. -/
theorem sum_twoCopySectorKernel_haarMoment {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b = 1 :=
  sum_twoCopySectorKernel_of_isTracePreserving hq (momentOp_isTracePreserving 2 _) b

end SchurWeyl.Circuits
