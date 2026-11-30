/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.TwoCopySectors
import BrickworkDesign.Circuit.SectorKernel
import BrickworkDesign.Circuit.Brickwork

/-!
# Exact two-copy sector reduction

`twoCopySectorKernel` is the coefficient matrix in the manuscript's normalized
sector states `Π_a = E_a / Tr(E_a)`, where `E_a = P_a / 2^n` is `twoCopySector`.
The existing covering-layer formula supplies both input and output compression,
so the brickwork expansion below holds for arbitrary input operators.

The adjoint identity includes complex conjugation and makes no reversibility
assumption. These are exact complex coefficient identities. `CircuitStochastic`
proves realness and stochasticity for physical circuits; `HaarSectors` identifies
the local four-state formula. The CP comparison remains a separate step.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open InnerProductSpace

namespace SchurWeyl.Circuits

/-- Coefficients of a two-copy superoperator in the paper's normalized sector states.
Rows label output sectors and columns label input sectors. -/
def twoCopySectorKernel {n : ℕ} (q : ℕ) (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b => inner ℂ (endVec (twoCopySector q a))
    (T ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b))⁻¹ •
      endVec (twoCopySector q b)))

private theorem sector_trace_real {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) =
      ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re : ℂ) := by
  rw [trace_twoCopySector_eq_ofReal, Complex.ofReal_re]

private abbrev sectorProjection {n : ℕ} (q : ℕ) : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))) :=
  ∑ a : Fin n → Bool,
    (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
      rankOne ℂ (endVec (twoCopySector q a)) (endVec (twoCopySector q a))

private theorem sitePerm_mem_sector_span {n : ℕ} (q : ℕ)
    (g : Fin n → Equiv.Perm (Fin 2)) :
    endVec (sitePerm q g) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => endVec (twoCopySector q a)) := by
  rw [sitePerm_eq_sum_twoCopySector]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem sectorProjection_rankOne {n q : ℕ} (hq : 2 ≤ q)
    (g h : Fin n → Equiv.Perm (Fin 2)) :
    sectorProjection q * rankOne ℂ (endVec (sitePerm q g)) (endVec (sitePerm q h)) =
        rankOne ℂ (endVec (sitePerm q g)) (endVec (sitePerm q h)) ∧
      rankOne ℂ (endVec (sitePerm q g)) (endVec (sitePerm q h)) * sectorProjection q =
        rankOne ℂ (endVec (sitePerm q g)) (endVec (sitePerm q h)) := by
  let v := fun a : Fin n → Bool => endVec (twoCopySector q a)
  let w := fun a : Fin n → Bool =>
    (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re
  have hw (a) : w a ≠ 0 := (trace_twoCopySector_re_pos hq a).ne'
  have hi (a b) : inner ℂ (v a) (v b) = if a = b then (w a : ℂ) else 0 := by
    simp only [v, w, inner_endVec_twoCopySector, ← sector_trace_real]
  constructor
  · simpa only [v, w, ← sector_trace_real] using
      weighted_rankOne_sum_mul_rankOne v w hw hi _ _ (sitePerm_mem_sector_span q g)
  · simpa only [v, w, ← sector_trace_real] using
      rankOne_mul_weighted_rankOne_sum v w hw hi _ _ (sitePerm_mem_sector_span q h)

private theorem sectorProjection_covering {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) :
    sectorProjection q * circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) = circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) ∧
      circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) * sectorProjection q = circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) := by
  rw [circuitMoment_eq_weingarten_sum q hs e]
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change (sectorProjection q).comp (_ • _) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg (fun A => (∏ g, (weingartenGram (q ^ s) 2)⁻¹ (σ g) (τ g)) • A)
      (sectorProjection_rankOne hq (fun i => σ (e.symm i).1) (fun i => τ (e.symm i).1)).1
  · simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change ContinuousLinearMap.comp (_ • _) (sectorProjection q) = _
    rw [ContinuousLinearMap.smul_comp]
    exact congrArg (fun A => (∏ g, (weingartenGram (q ^ s) 2)⁻¹ (σ g) (τ g)) • A)
      (sectorProjection_rankOne hq (fun i => σ (e.symm i).1) (fun i => τ (e.symm i).1)).2

private theorem sectorProjection_matching {q : ℕ} (hq : 2 ≤ q) (m t : ℕ) :
    sectorProjection q * circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding) =
        circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding) ∧
      circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding) * sectorProjection q =
        circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding) :=
  sectorProjection_covering hq (by nlinarith) (ringPairs m t)

private theorem sectorProjection_brickwork {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    sectorProjection q * brickworkMoment q 2 m (depth + 1) =
        brickworkMoment q 2 m (depth + 1) ∧
      brickworkMoment q 2 m (depth + 1) * sectorProjection q =
        brickworkMoment q 2 m (depth + 1) := by
  constructor
  · induction depth with
    | zero =>
      simpa only [brickworkMoment_succ, brickworkMoment_zero, one_mul] using
        (sectorProjection_matching hq m 0).1
    | succ depth ih => rw [brickworkMoment_succ (depth := depth + 1), ← mul_assoc, ih]
  · rw [brickworkMoment_succ, mul_assoc, (sectorProjection_matching hq m depth).2]

private theorem sectorProjection_brickwork_adjoint {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    sectorProjection q * (brickworkMoment q 2 m (depth + 1)).adjoint =
      (brickworkMoment q 2 m (depth + 1)).adjoint := by
  have hadj : (brickworkMoment q 2 m (depth + 1)).adjoint =
      circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding) *
        (brickworkMoment q 2 m depth).adjoint := by
    rw [brickworkMoment_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m depth))]
    rfl
  rw [hadj, ← mul_assoc, (sectorProjection_matching hq m depth).1]

private theorem sectorProjection_haar {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    sectorProjection q * (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) = (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) ∧
      (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) * sectorProjection q = (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) := by
  have hd : 2 ≤ q ^ n := hq.trans (le_self_pow (by omega) (by omega))
  rw [integral_vecActOn_eq_weingarten_sum hd]
  simp_rw [← sitePerm_const (n := n) (q := q)]
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change (sectorProjection q).comp (_ • _) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg (fun A => (weingartenGram (q ^ n) 2)⁻¹ σ τ • A)
      (sectorProjection_rankOne hq (fun _ => σ) (fun _ => τ)).1
  · simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change ContinuousLinearMap.comp (_ • _) (sectorProjection q) = _
    rw [ContinuousLinearMap.smul_comp]
    exact congrArg (fun A => (weingartenGram (q ^ n) 2)⁻¹ σ τ • A)
      (sectorProjection_rankOne hq (fun _ => σ) (fun _ => τ)).2

/-- Pairing a sector projector with an operator is its sector trace. -/
theorem inner_endVec_twoCopySector_eq_trace {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (X : Module.End ℂ (TensV (q ^ n) 2)) :
    inner ℂ (endVec (twoCopySector q a)) (endVec X) =
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a * X) := by
  rw [inner_endVec_endVec, (twoCopySector_isHermitian q a).eq, ← toEndMatrix_mul]
  exact (LinearMap.trace_eq_matrix_trace ℂ (tensorBasis (q ^ n) 2) _).symm

/-- The existing sector coefficient is the trace of the output in that sector.
This uses the paper's normalized input state `Π_b = E_b / Tr(E_b)`. -/
theorem twoCopySectorKernel_eq_trace {n : ℕ} (q : ℕ)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) (a b : Fin n → Bool) :
    twoCopySectorKernel q T a b =
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a *
        (endVec.symm.conj T.toLinearMap) ((LinearMap.trace ℂ (TensV (q ^ n) 2)
          (twoCopySector q b))⁻¹ • twoCopySector q b)) := by
  rw [← inner_endVec_twoCopySector_eq_trace]
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  simp only [map_smul, twoCopySectorKernel, Matrix.of_apply]

/-- Undo the normalized input sector in the coefficient matrix. This trace
identity makes the paper's projector-normalization factors cancel explicitly. -/
theorem twoCopySectorKernel_mul_trace {n q : ℕ} (hq : 2 ≤ q)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) (a b : Fin n → Bool) :
    twoCopySectorKernel q T a b *
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b) =
      LinearMap.trace ℂ (TensV (q ^ n) 2)
        (twoCopySector q a * (endVec.symm.conj T.toLinearMap) (twoCopySector q b)) := by
  have hw : LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b) ≠ 0 := by
    intro h
    have hp := trace_twoCopySector_re_pos hq b
    simp only [h, Complex.zero_re, lt_self_iff_false] at hp
  rw [twoCopySectorKernel_eq_trace]
  simp only [map_smul, mul_smul_comm, smul_eq_mul]
  field_simp

private theorem sector_expansion {n : ℕ} (q : ℕ)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))))
    (hc : sectorProjection q * T = T ∧ T * sectorProjection q = T)
    (X : Module.End ℂ (TensV (q ^ n) 2)) :
    (endVec.symm.conj T.toLinearMap) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (twoCopySectorKernel q T a b *
          LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
          ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
            twoCopySector q a) := by
  let v := fun a : Fin n → Bool => endVec (twoCopySector q a)
  let w := fun a : Fin n → Bool =>
    (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re
  have hleft : (∑ a, (w a : ℂ)⁻¹ • rankOne ℂ (v a) (v a)) *
      T = T := by
    simpa only [v, w, ← sector_trace_real] using hc.1
  have hright : T *
      (∑ a, (w a : ℂ)⁻¹ • rankOne ℂ (v a) (v a)) =
        T := by
    simpa only [v, w, ← sector_trace_real] using hc.2
  have he := sector_expansion_of_compressed v w _ hleft hright (endVec X)
  simp only [v, w, ← sector_trace_real, inner_endVec_twoCopySector_eq_trace] at he
  apply endVec.injective
  simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  rw [he]
  simp only [map_sum, map_smul, twoCopySectorKernel, Matrix.of_apply]

/-- Exact full-input reduction of every nonempty brickwork schedule to the paper's
normalized two-copy sectors. Input coefficients are `Tr(E_b * X)`; no assumption
that `X` already lies in the sector span is made. -/
theorem brickworkMoment_sector_reduction {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ)
    (X : Module.End ℂ (TensV (q ^ (2 * m)) 2)) :
    (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap) X =
      ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
        (twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b *
          LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q b * X)) •
          ((LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q a))⁻¹ •
            twoCopySector q a) :=
  sector_expansion q _ (sectorProjection_brickwork hq m depth) X

/-- Global Haar averaging has the same full-input sector expansion as a covering
circuit. This holds for any positive number of sites, including odd registers. -/
theorem haarMoment_sector_reduction {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (X : Module.End ℂ (TensV (q ^ n) 2)) :
    (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b *
          LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
          ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
            twoCopySector q a) :=
  sector_expansion q _ (sectorProjection_haar hq hn) X

/-- The physical Hilbert--Schmidt adjoint has the weighted conjugate-transpose
sector coefficient matrix. The input superoperator need not be self-adjoint. -/
theorem twoCopySectorKernel_adjoint {n q : ℕ} (hq : 2 ≤ q)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) (a b : Fin n → Bool) :
    twoCopySectorKernel q T.adjoint a b =
      (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) /
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) *
          star (twoCopySectorKernel q T b a) := by
  simpa only [twoCopySectorKernel, Matrix.of_apply, ← sector_trace_real] using
    weighted_sector_inner_adjoint (fun a => endVec (twoCopySector q a))
      (fun a => (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re)
      T a b (trace_twoCopySector_re_pos hq a).ne'


/-- The identity superoperator has the identity sector coefficient matrix. -/
@[simp] theorem twoCopySectorKernel_one {n q : ℕ} (hq : 2 ≤ q) :
    twoCopySectorKernel (n := n) q 1 = 1 := by
  ext a b
  rw [Matrix.one_apply]
  change inner ℂ (endVec (twoCopySector q a))
    ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b))⁻¹ •
      endVec (twoCopySector q b)) = _
  rw [inner_smul_right, inner_endVec_twoCopySector]
  by_cases hab : a = b
  · subst b
    have hw : LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) ≠ 0 := by
      intro h
      have hp := trace_twoCopySector_re_pos hq a
      simp only [h, Complex.zero_re, lt_self_iff_false] at hp
    simp [hw]
  · simp [hab]

private theorem sectorKernel_mul_of_compressed {n : ℕ} (q : ℕ)
    (S T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) (hc : sectorProjection q * T = T) :
    twoCopySectorKernel q (S * T) = twoCopySectorKernel q S * twoCopySectorKernel q T := by
  ext a b
  rw [Matrix.mul_apply]
  have hleft : (∑ a : Fin n → Bool,
      ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re : ℂ)⁻¹ •
        rankOne ℂ (endVec (twoCopySector q a)) (endVec (twoCopySector q a))) * T = T := by
    simpa only [← sector_trace_real] using hc
  simpa only [twoCopySectorKernel, Matrix.of_apply, ← sector_trace_real] using
    weighted_sector_inner_mul (fun a => endVec (twoCopySector q a))
      (fun a => (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re)
      S T hleft a b

/-- Appending one later matching multiplies its sector matrix on the right,
consistently with the Heisenberg circuit order. -/
theorem brickworkMoment_sectorKernel_succ {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) =
      twoCopySectorKernel q (brickworkMoment q 2 m depth) *
        twoCopySectorKernel q (circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding)) := by
  rw [brickworkMoment_succ]
  exact sectorKernel_mul_of_compressed q _ _ (sectorProjection_matching hq m depth).1

/-- The chronological sector evolution: the adjoint of the Heisenberg moment
applies a newly appended matching last, so its sector matrix is the left factor. -/
theorem brickworkMoment_adjoint_sectorKernel_succ {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)).adjoint =
      twoCopySectorKernel q (circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding)) *
        twoCopySectorKernel q (brickworkMoment q 2 m depth).adjoint := by
  have hadj : (brickworkMoment q 2 m (depth + 1)).adjoint =
      circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding) *
        (brickworkMoment q 2 m depth).adjoint := by
    rw [brickworkMoment_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m depth))]
    rfl
  rw [hadj]
  cases depth with
  | zero => simp only [brickworkMoment_zero, ContinuousLinearMap.adjoint_one,
      twoCopySectorKernel_one hq, mul_one]
  | succ depth =>
    exact sectorKernel_mul_of_compressed q _ _ (sectorProjection_brickwork_adjoint hq m depth)

/-- The exact quantum half-word factorization becomes an ordinary product of
sector coefficient matrices. The right factor is the chronological half-word
`(brickworkMoment q 2 m (h+1)).adjoint`, the Heisenberg moment of the last `h+1`
layers. Combined with `twoCopySectorKernel_adjoint`, this identifies the complex
weighted-conjugate product. `CircuitStochastic` proves that physical circuit
coefficients are real and removes the conjugation. -/
theorem brickworkMoment_sectorKernel_halfWord {q : ℕ} (hq : 2 ≤ q) (m h : ℕ) :
    twoCopySectorKernel q (brickworkMoment q 2 m (2 * h + 1)) =
      twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)) *
        twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)).adjoint := by
  rw [← brickworkMoment_mul_adjoint_self]
  exact sectorKernel_mul_of_compressed q _ _ (sectorProjection_brickwork_adjoint hq m h)

end SchurWeyl.Circuits
