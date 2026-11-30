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

The proofs use the same physical unitary conjugations and product-Haar ensemble
as `Circuit.lean`, and introduce no new definitions.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open MeasureTheory InnerProductSpace

namespace SchurWeyl.Circuits

private theorem matrix_actOn_posSemidef {d k : ℕ}
    (X : Module.End ℂ (TensV d k)) (hX : (toEndMatrix d k X).PosSemidef)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : (toEndMatrix d k (actOn X U)).PosSemidef := by
  let A : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
    toEndMatrix d k (diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))))
  have hstar : toEndMatrix d k (diagAction d k
      (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ))) = Aᴴ := by
    ext I J
    simp only [A, Matrix.conjTranspose_apply, toEndMatrix_diagAction,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', Matrix.star_apply,
      star_prod, star_star]
  rw [actOn, toEndMatrix_comp, toEndMatrix_comp, hstar]
  simpa only [Matrix.mul_assoc] using hX.mul_mul_conjTranspose_same A

private theorem trace_sector_mul_nonneg {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (X : Module.End ℂ (TensV (q ^ n) 2))
    (hX : (toEndMatrix (q ^ n) 2 X).PosSemidef) :
    0 ≤ LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a * X) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (tensorBasis (q ^ n) 2)]
  change 0 ≤ (toEndMatrix (q ^ n) 2 (twoCopySector q a * X)).trace
  rw [toEndMatrix_mul]
  have hp := (hX.mul_mul_conjTranspose_same
    (toEndMatrix (q ^ n) 2 (twoCopySector q a))).trace_nonneg
  rwa [(twoCopySector_isHermitian q a).eq, Matrix.trace_mul_cycle,
    ← toEndMatrix_mul, twoCopySector_mul, ite_eq_left rfl] at hp

private theorem sector_trace_nonneg {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    0 ≤ (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ := by
  have hr := trace_twoCopySector_eq_ofReal q a
  rw [hr, ← Complex.ofReal_inv, Complex.zero_le_real]
  exact inv_nonneg.mpr (by simpa only [hr, Complex.ofReal_re] using
    (trace_twoCopySector_re_pos hq a).le)

/-- Every physical unitary gives nonnegative real coefficients between normalized sectors. -/
theorem twoCopySectorKernel_vecActOn_nonneg {n q : ℕ} (hq : 2 ≤ q)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    0 ≤ twoCopySectorKernel q (vecActOn (k := 2) U) a b := by
  simp only [twoCopySectorKernel, Matrix.of_apply, map_smul, vecActOn_endVec,
    inner_smul_right, inner_endVec_twoCopySector_eq_trace]
  exact mul_nonneg (sector_trace_nonneg hq b)
    (trace_sector_mul_nonneg q a _ (matrix_actOn_posSemidef _ (twoCopySector_posSemidef q b) U))

private theorem trace_actOn {d k : ℕ} (X : Module.End ℂ (TensV d k))
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    LinearMap.trace ℂ (TensV d k) (actOn X U) = LinearMap.trace ℂ (TensV d k) X := by
  simpa only [inv_one, permOp_one, LinearMap.id_comp] using trace_permOp_inv_actOn (1 : Equiv.Perm (Fin k)) X U

/-- Normalized input sectors have unit total output coefficient under every physical unitary. -/
theorem sum_twoCopySectorKernel_vecActOn {n q : ℕ} (hq : 2 ≤ q)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q (vecActOn (k := 2) U) a b = 1 := by
  have hb : LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b) ≠ 0 := by
    intro h
    have := trace_twoCopySector_re_pos hq b
    simp only [h, Complex.zero_re, lt_self_iff_false] at this
  simp only [twoCopySectorKernel, Matrix.of_apply, map_smul, vecActOn_endVec,
    inner_smul_right, inner_endVec_twoCopySector_eq_trace]
  rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_twoCopySector,
    one_mul, trace_actOn, inv_mul_cancel₀ hb]

/-- Sector coefficients commute with an integrable average of superoperators. -/
theorem twoCopySectorKernel_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (q : ℕ) (T : α → (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))))
    (hT : Integrable T μ) (a b : Fin n → Bool) :
    twoCopySectorKernel q (∫ x, T x ∂μ) a b =
      ∫ x, twoCopySectorKernel q (T x) a b ∂μ := by
  simp only [twoCopySectorKernel, Matrix.of_apply]
  rw [ContinuousLinearMap.integral_apply hT]
  exact ((innerSL ℂ _).integral_comp_comm (hT.apply_continuousLinearMap _)).symm

/-- Actual independent local-Haar circuits have nonnegative real sector coefficients,
without any covering or disjointness assumption on their schedule. -/
theorem twoCopySectorKernel_circuitMoment_nonneg {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    0 ≤ twoCopySectorKernel q (circuitMoment q 2 sites) a b := by
  rw [← integral_vecActOn_circuit, twoCopySectorKernel_integral q _ (integrable_vecActOn_circuit q 2 sites)]
  exact integral_nonneg fun samples => twoCopySectorKernel_vecActOn_nonneg hq _ a b

/-- The actual circuit coefficients equal their real parts; no imaginary component is discarded. -/
theorem twoCopySectorKernel_circuitMoment_eq_re {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 sites) a b =
      ((twoCopySectorKernel q (circuitMoment q 2 sites) a b).re : ℂ) :=
  Complex.eq_re_of_ofReal_le (twoCopySectorKernel_circuitMoment_nonneg hq sites a b)

/-- The adjoint of a physical circuit is the trace-weighted transpose of its sector
kernel. Unlike the formula for arbitrary complex superoperators, no conjugation remains. -/
theorem twoCopySectorKernel_circuitMoment_adjoint {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 sites).adjoint a b =
      (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) /
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) *
          twoCopySectorKernel q (circuitMoment q 2 sites) b a := by
  rw [twoCopySectorKernel_adjoint hq]
  rw [twoCopySectorKernel_circuitMoment_eq_re hq sites b a]
  congr 1
  exact Complex.conj_ofReal _

private theorem integrable_sectorKernel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (q : ℕ) (T : α → (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))))
    (hT : Integrable T μ) (a b : Fin n → Bool) :
    Integrable (fun x => twoCopySectorKernel q (T x) a b) μ :=
  (innerSL ℂ (endVec (twoCopySector q a))).integrable_comp
    (hT.apply_continuousLinearMap _)

private theorem sum_twoCopySectorKernel_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {n q : ℕ} (hq : 2 ≤ q)
    (U : α → Matrix.unitaryGroup (Fin (q ^ n)) ℂ)
    (hU : Integrable (fun x => vecActOn (k := 2) (U x)) μ) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q (∫ x, vecActOn (k := 2) (U x) ∂μ) a b = 1 := by
  simp_rw [twoCopySectorKernel_integral q _ hU]
  rw [← integral_finsetSum _ (fun a _ => integrable_sectorKernel q _ hU a b)]
  simp only [sum_twoCopySectorKernel_vecActOn hq]
  simp

/-- The sector coefficients of an arbitrary local-Haar circuit have unit column sums. -/
theorem sum_twoCopySectorKernel_circuitMoment {s n length q : ℕ} (hq : 2 ≤ q)
    (sites : Fin length → (Fin s ↪ Fin n)) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q (circuitMoment q 2 sites) a b = 1 := by
  rw [← integral_vecActOn_circuit]
  exact sum_twoCopySectorKernel_integral hq _ (integrable_vecActOn_circuit q 2 sites) b

/-- Taking the real entries of the actual circuit kernel gives a Mathlib column-stochastic
matrix; `twoCopySectorKernel_circuitMoment_eq_re` ensures this loses no information. -/
theorem twoCopySectorKernel_circuitMoment_mem_colStochastic {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) :
    (Matrix.of fun a b => (twoCopySectorKernel q (circuitMoment q 2 sites) a b).re) ∈
      Matrix.colStochastic ℝ (Fin n → Bool) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  constructor
  · intro a b
    exact (Complex.nonneg_iff.mp (twoCopySectorKernel_circuitMoment_nonneg hq sites a b)).1
  · intro b
    have h := congrArg Complex.re (sum_twoCopySectorKernel_circuitMoment hq sites b)
    simpa only [Complex.re_sum, Complex.one_re, Matrix.of_apply] using h

/-- Global Haar averaging also gives nonnegative real sector coefficients. -/
theorem twoCopySectorKernel_haarMoment_nonneg {n q : ℕ} (hq : 2 ≤ q)
    (a b : Fin n → Bool) :
    0 ≤ twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b := by
  rw [twoCopySectorKernel_integral q _ integrable_vecActOn]
  exact integral_nonneg fun U => twoCopySectorKernel_vecActOn_nonneg hq U a b

/-- Global Haar sector coefficients have unit column sums, including the empty register. -/
theorem sum_twoCopySectorKernel_haarMoment {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    ∑ a, twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b = 1 :=
  sum_twoCopySectorKernel_integral hq id integrable_vecActOn b

end SchurWeyl.Circuits
