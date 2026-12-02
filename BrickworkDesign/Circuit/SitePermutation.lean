/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Fin
import LeanHaar.WeingartenInverse
import LeanHaar.ForPhyslib.PiProd

/-!
# Site-wise copy permutations

`sitePerm q g` permutes the copies of each register site independently, with local
permutation `g j` at site `j`. Its matrix entries and Hilbert–Schmidt trace pairings
factor over sites. These facts hold for arbitrary local dimension, register size
and copy number, without a stable-range assumption. The brickwork sector projectors
use these application-owned permutations; LeanHaar's covering-layer formula instead
binds the tensor product of gate permutation matrices locally.
-/

noncomputable section

open scoped Matrix
open SchurWeyl

namespace SchurWeyl.Circuits

variable {q n k : ℕ}

/-- The operator on `k` copies of an `n`-site register that permutes the copies of site `j`
by `g j`. -/
def sitePerm (q : ℕ) (g : Fin n → Equiv.Perm (Fin k)) :
    Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ :=
  let e : (Fin k → Fin (q ^ n)) ≃ (Fin n → Fin k → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  (Matrix.permMatrixHom (R := ℂ)
    (Equiv.piCongrRight (fun j => (g j).arrowCongr (Equiv.refl (Fin q))))).submatrix e e

/-- Entries of a site permutation in the register's own coordinates. -/
theorem sitePerm_apply (g : Fin n → Equiv.Perm (Fin k))
    (I J : Fin k → Fin (q ^ n)) :
    sitePerm q g I J =
      if ∀ j c,
        (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)) (I c) j =
        (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)) (J ((g j).symm c)) j
      then 1 else 0 := by
  classical
  simp only [sitePerm, Matrix.submatrix_apply, Matrix.permMatrixHom_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_eq, Matrix.one_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  congr 1
  simp only [funext_iff]
  rfl

/-- Applying one copy permutation at every site is the global copy permutation matrix. -/
theorem sitePerm_const (σ : Equiv.Perm (Fin k)) :
    sitePerm q (fun _ : Fin n => σ) =
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ n)))) := by
  ext I J
  rw [sitePerm_apply]
  have hperm : (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ n)))) :
      Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ) I J =
      if I = J ∘ σ.symm then 1 else 0 := by
    simp only [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_eq]
    rfl
  rw [hperm]
  refine if_congr ⟨fun h => funext fun c =>
    (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)).injective
      (funext fun j => h j c),
    fun h j c => by rw [h]; rfl⟩ rfl rfl

/-- The identity permutation at every site acts as the identity matrix. -/
theorem sitePerm_one : sitePerm q (fun _ : Fin n => (1 : Equiv.Perm (Fin k))) = 1 := by
  rw [sitePerm_const]
  change Matrix.permMatrixHom (1 : Equiv.Perm (Fin k → Fin (q ^ n))) = 1
  exact map_one _

/-- Composing site-wise copy permutations multiplies their local permutations. -/
theorem sitePerm_mul (g h : Fin n → Equiv.Perm (Fin k)) :
    sitePerm q g * sitePerm q h = sitePerm q (fun j => g j * h j) := by
  simp only [sitePerm]
  rw [Matrix.submatrix_mul_equiv, ← map_mul]
  congr 2

/-- Taking the adjoint inverts every local copy permutation. -/
theorem sitePerm_conjTranspose (g : Fin n → Equiv.Perm (Fin k)) :
    (sitePerm q g)ᴴ = sitePerm q (fun j => (g j)⁻¹) := by
  simp only [sitePerm, Matrix.conjTranspose_submatrix, Matrix.permMatrixHom_apply,
    Matrix.conjTranspose_permMatrix, inv_inv]
  rfl

/-- The trace factors over physical sites after regrouping the copy coordinates. -/
private theorem trace_sitePerm (g : Fin n → Equiv.Perm (Fin k)) :
    (sitePerm q g).trace =
      ∏ j, (Matrix.permMatrixHom ((g j).arrowCongr (Equiv.refl (Fin q))) :
        Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ).trace := by
  classical
  let e : (Fin k → Fin (q ^ n)) ≃ (Fin n → Fin k → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  have hentry (I : Fin k → Fin (q ^ n)) :
      sitePerm q g I I =
        if ∀ j c, e I j c =
          e I j ((g j).symm c) then 1 else 0 := by
    exact sitePerm_apply g I I
  calc
    _ = ∑ I : Fin k → Fin (q ^ n),
        if ∀ j c, e I j c =
          e I j ((g j).symm c) then (1 : ℂ) else 0 := by
      exact Finset.sum_congr rfl fun I _ => hentry I
    _ = ∑ I : Fin n → Fin k → Fin q,
        ∏ j, if I j = I j ∘ (g j).symm then (1 : ℂ) else 0 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Fintype.prod_boole]
      congr 1
      simp only [funext_iff]
      rfl
    _ = ∏ j, ∑ I : Fin k → Fin q,
        if I = I ∘ (g j).symm then (1 : ℂ) else 0 := by
      symm
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin k → Fin q)))
          (fun j I => if I = I ∘ (g j).symm then (1 : ℂ) else 0))
    _ = _ := by
      refine Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
      simp only [Matrix.diag_apply, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_eq]
      rfl

/-- **Gram factorization.** The Hilbert–Schmidt trace pairing of two site permutations
is a product of single-site Weingarten Gram entries, at the local dimension `q`. -/
theorem trace_sitePerm_conjTranspose_mul (a b : Fin n → Equiv.Perm (Fin k)) :
    let P (σ : Equiv.Perm (Fin k)) : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ :=
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin q)))
    let G := Matrix.gram ℂ (fun σ => matrixVec (P σ))
    ((sitePerm q a)ᴴ * sitePerm q b).trace = ∏ j : Fin n, G (a j) (b j) := by
  intro P G
  rw [sitePerm_conjTranspose, sitePerm_mul, trace_sitePerm]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [G, P]
  rw [weingartenGram_eq_trace_permMatrix, ← map_mul]
  rfl


/-- The site permutation constant on each gate of a covering layer is the tensor
product of the gate copy-permutation matrices, read in register coordinates. -/
theorem sitePerm_piProd {m s n k : ℕ} (q : ℕ) (e : Fin m × Fin s ≃ Fin n)
    (σ : Fin m → Equiv.Perm (Fin k)) :
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    sitePerm q (fun i => σ (e.symm i).1) =
      (Matrix.piProd fun g => (Matrix.permMatrixHom
        ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
          Matrix (Fin k → Fin (q ^ s)) (Fin k → Fin (q ^ s)) ℂ)).submatrix restrict restrict := by
  classical
  intro restrict
  ext I J
  simp only [Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply]
  dsimp only [restrict]
  simp only [sitePerm_apply, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h g
    funext c
    apply congrArg finFunctionFinEquiv
    funext a
    simpa only [Equiv.symm_apply_apply] using h (e (g, a)) c
  · intro h i c
    have hread := congrFun (h (e.symm i).1) c
    have := congrFun (finFunctionFinEquiv.injective hread) (e.symm i).2
    simpa only [e.apply_symm_apply, Function.comp_apply] using this

end SchurWeyl.Circuits

end
