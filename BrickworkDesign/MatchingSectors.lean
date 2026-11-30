/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.HaarSectors

/-!
# Full matching kernels in two-copy sectors

The physical moment of a full matching factors into the product of its local
two-site Haar coefficients, which `HaarSectors` identifies with the manuscript's
four-state `Γ`. This is proved from the existing covering-layer Weingarten sum,
not assumed from stochasticity. Sector traces and permutation overlaps factor
through the same partition of the existing register.

The brickwork theorem handles both ordered matchings, including the periodic
wrap and the empty register. No new operator, kernel or geometry definitions
are introduced.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open InnerProductSpace
namespace SchurWeyl.Circuits

private theorem prod_partition {s n m : ℕ} (e : Fin m × Fin s ≃ Fin n)
    (f : Fin n → ℂ) : (∏ i, f i) = ∏ g, ∏ j, f (e (g, j)) := by
  simpa only [Fintype.prod_prod_type] using (Equiv.prod_comp e f).symm

private theorem sector_trace_ne_zero {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b) ≠ 0 := by
  intro h
  have hp := trace_twoCopySector_re_pos hq b
  simp only [h, Complex.zero_re, lt_self_iff_false] at hp

private theorem trace_partition {s n m : ℕ} (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (a : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) =
      ∏ g, LinearMap.trace ℂ (TensV (q ^ s) 2)
        (twoCopySector q (fun i => a (e (g, i)))) := by
  simp only [trace_twoCopySector]
  exact prod_partition e _

private theorem local_kernel_weingarten {s q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (a b : Fin s → Bool) :
    twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ s)) a b =
      LinearMap.trace ℂ (TensV (q ^ s) 2) (twoCopySector q a) *
        ∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2),
          (weingartenGram (q ^ s) 2)⁻¹ σ τ *
            (∏ i, if a i && decide (σ = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
            (∏ i, if b i && decide (τ = Equiv.swap 0 1) then (-1 : ℂ) else 1) := by
  rw [integral_vecActOn_eq_weingarten_sum hs]
  simp only [twoCopySectorKernel, Matrix.of_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right, rankOne_apply]
  simp_rw [← sitePerm_const (n := s) (q := q), inner_endVec_sitePerm_twoCopySector, inner_endVec_twoCopySector_sitePerm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp [sector_trace_ne_zero hq b]


private theorem layer_kernel_weingarten {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)) a b =
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) *
        ∑ σ : Fin m → Equiv.Perm (Fin 2), ∑ τ : Fin m → Equiv.Perm (Fin 2),
          (∏ g, (weingartenGram (q ^ s) 2)⁻¹ (σ g) (τ g)) *
            (∏ i, if a i && decide (σ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
            (∏ i, if b i && decide (τ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) := by
  rw [circuitMoment_eq_weingarten_sum q hs e]
  simp only [twoCopySectorKernel, Matrix.of_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right, rankOne_apply]
  simp_rw [inner_endVec_sitePerm_twoCopySector, inner_endVec_twoCopySector_sitePerm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp [sector_trace_ne_zero hq b]

private theorem kernel_cover_product {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)) a b =
      ∏ g, twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ s))
        (fun i => a (e (g, i))) (fun i => b (e (g, i))) := by
  rw [layer_kernel_weingarten hq hs e]
  simp_rw [prod_partition e, Equiv.symm_apply_apply]
  rw [trace_partition q e]
  simp_rw [local_kernel_weingarten hq hs, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- A full matching's physical sector coefficient is the product of the local
Haar coefficients on its ordered pairs. Rows are outputs and columns are inputs. -/
theorem twoCopySectorKernel_circuitMoment_matching {n m q : ℕ} (hq : 2 ≤ q)
    (e : Fin m × Fin 2 ≃ Fin n) (a b : Fin n → Bool) :
    twoCopySectorKernel q (circuitMoment q 2 (fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans e.toEmbedding)) a b =
      ∏ g, twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2))
        (fun i => a (e (g, i))) (fun i => b (e (g, i))) :=
  kernel_cover_product hq (by nlinarith) e a b

/-- Both periodic brickwork matchings factor into the manuscript's local `Γ`.
The even matching includes the ordered wrap pair; the empty register is allowed. -/
theorem twoCopySectorKernel_ringPairs {q : ℕ} (hq : 2 ≤ q)
    (m t : ℕ) (a b : Fin (2 * m) → Bool) :
    twoCopySectorKernel q
      (circuitMoment q 2 (fun g : Fin m =>
        (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding)) a b =
      ∏ g, twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ 2))
        (fun i => a (ringPairs m t (g, i))) (fun i => b (ringPairs m t (g, i))) :=
  twoCopySectorKernel_circuitMoment_matching hq (ringPairs m t) a b

end SchurWeyl.Circuits
