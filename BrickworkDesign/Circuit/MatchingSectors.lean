/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.HaarSectors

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
namespace SchurWeyl.Circuits

private theorem prod_partition {s n m : ℕ} (e : Fin m × Fin s ≃ Fin n)
    (f : Fin n → ℂ) : (∏ i, f i) = ∏ g, ∏ j, f (e (g, j)) := by
  simpa only [Fintype.prod_prod_type] using (Equiv.prod_comp e f).symm

private theorem sector_trace_ne_zero {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    (twoCopySector q b).trace ≠ 0 := by
  intro h
  have hp := trace_twoCopySector_re_pos hq b
  simp only [h, Complex.zero_re, lt_self_iff_false] at hp

private theorem trace_partition {s n m : ℕ} (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (a : Fin n → Bool) :
    (twoCopySector q a).trace = ∏ g, (twoCopySector q (fun i => a (e (g, i)))).trace := by
  simp only [trace_twoCopySector]
  exact prod_partition e _

/-- A sector sees a site permutation through the signs of its swapped sites. -/
private theorem trace_twoCopySector_mul_sitePerm {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (g : Fin n → Equiv.Perm (Fin 2)) :
    (twoCopySector q a * sitePerm q g).trace =
      (∏ i, if a i && decide (g i = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
        (twoCopySector q a).trace := by
  rw [← inner_matrixVec_twoCopySector_eq_trace, inner_matrixVec_twoCopySector_sitePerm]

private theorem trace_sitePerm_conjTranspose_mul_twoCopySector {n : ℕ} (q : ℕ)
    (g : Fin n → Equiv.Perm (Fin 2)) (a : Fin n → Bool) :
    ((sitePerm q g)ᴴ * twoCopySector q a).trace =
      (∏ i, if a i && decide (g i = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
        (twoCopySector q a).trace := by
  rw [← inner_matrixVec_matrixVec, inner_matrixVec_sitePerm_twoCopySector]

private theorem local_kernel_weingarten {s q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (a b : Fin s → Bool) :
    let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 2) =>
      matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ s))))))
    twoCopySectorKernel q (momentOp 2 (haarProb (q ^ s))) a b =
      (twoCopySector q a).trace *
        ∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2),
          G⁻¹ σ τ *
            (∏ i, if a i && decide (σ = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
            (∏ i, if b i && decide (τ = Equiv.swap 0 1) then (-1 : ℂ) else 1) := by
  intro G
  rw [twoCopySectorKernel_eq_trace, momentOp_haar_eq_sum hs]
  simp only [G, ← sitePerm_const (n := s) (q := q), ← sitePerm_conjTranspose, Matrix.mulVec,
    dotProduct, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Finset.sum_mul, trace_twoCopySector_mul_sitePerm,
    trace_sitePerm_conjTranspose_mul_twoCopySector]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp [sector_trace_ne_zero hq b]

private theorem layer_kernel_weingarten {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) (a b : Fin n → Bool) :
    let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 2) =>
      matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ s))))))
    twoCopySectorKernel q (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ s)).map
      (localGate q ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)))).prod a b =
      (twoCopySector q a).trace *
        ∑ σ : Fin m → Equiv.Perm (Fin 2), ∑ τ : Fin m → Equiv.Perm (Fin 2),
          (∏ g, G⁻¹ (σ g) (τ g)) *
            (∏ i, if a i && decide (σ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
            (∏ i, if b i && decide (τ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) := by
  intro G
  rw [twoCopySectorKernel_eq_trace, prod_momentOp_eq_weingarten_sum q hs e]
  simp only [G, ← sitePerm_piProd q e, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, trace_twoCopySector_mul_sitePerm,
    trace_sitePerm_conjTranspose_mul_twoCopySector]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  field_simp [sector_trace_ne_zero hq b]

private theorem kernel_cover_product {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) (a b : Fin n → Bool) :
    twoCopySectorKernel q (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ s)).map
      (localGate q ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)))).prod a b =
      ∏ g, twoCopySectorKernel q (momentOp 2 (haarProb (q ^ s)))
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
theorem twoCopySectorKernel_prod_momentOp_matching {n m q : ℕ} (hq : 2 ≤ q)
    (e : Fin m × Fin 2 ≃ Fin n) (a b : Fin n → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin n => momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let sites := fun g : Fin m => (Function.Embedding.sectR g (Fin 2)).trans e.toEmbedding
    twoCopySectorKernel q (List.ofFn fun g => Φ (sites g)).prod a b =
      ∏ g, twoCopySectorKernel q (momentOp 2 (haarProb (q ^ 2)))
        (fun i => a (e (g, i))) (fun i => b (e (g, i))) :=
  kernel_cover_product hq (by nlinarith) e a b

/-- Both periodic brickwork matchings factor into the manuscript's local `Γ`.
The even matching includes the ordered wrap pair; the empty register is allowed. -/
theorem twoCopySectorKernel_ringPairs {q : ℕ} (hq : 2 ≤ q)
    (m t : ℕ) (a b : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let sites := fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding
    twoCopySectorKernel q (List.ofFn fun g => Φ (sites g)).prod a b =
      ∏ g, twoCopySectorKernel q (momentOp 2 (haarProb (q ^ 2)))
        (fun i => a (ringPairs m t (g, i))) (fun i => b (ringPairs m t (g, i))) :=
  twoCopySectorKernel_prod_momentOp_matching hq (ringPairs m t) a b

end SchurWeyl.Circuits
