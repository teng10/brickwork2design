/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.ForPhyslib.PiProd
import LeanHaar.TensorPower.Swap
import LeanHaar.TensorPower.Vectorization
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# The paper's two-copy sectors

`twoCopySector q a` is the orthogonal projector
`E_a = ⊗ᵢ ((I + (-1)^(aᵢ) F) / 2)`, read in the register's coordinates.
Thus `E_a = P_a / 2^n` for the unnormalized operators in the manuscript.
-/

noncomputable section
namespace SchurWeyl.Circuits
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-- The tensor product of the local symmetric/antisymmetric projectors,
with rows and columns indexed by two copies of the register. -/
def twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ :=
  let e : (Fin 2 → Fin (q ^ n)) ≃ (Fin n → Fin 2 → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  (Matrix.piProd fun i => (2 : ℂ)⁻¹ •
    (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)).submatrix e e

/-- In the register's own coordinates, the sector is the product of the local
projector entries. -/
theorem matrixVec_twoCopySector_apply {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    matrixVec (twoCopySector q a) p =
      ∏ i, (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (p.1 c) i)
        (fun c => finFunctionFinEquiv.symm (p.2 c) i) / 2 := by
  simp only [matrixVec_apply, twoCopySector, Matrix.submatrix_apply, Matrix.piProd,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

/-- The exact dimension of the symmetric/antisymmetric tensor sector. -/
theorem trace_twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).trace =
      ∏ i, ((q : ℂ) * (q + if a i then -1 else 1) / 2) := by
  rw [twoCopySector, Matrix.trace_submatrix, Matrix.trace_piProd]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_k2_swap,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, Nat.cast_pow]
  split_ifs <;> ring

/-- The sector trace is the complex cast of its real product formula. -/
theorem trace_twoCopySector_eq_ofReal {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).trace =
      ((∏ i, ((q : ℝ) * (q + if a i then -1 else 1) / 2) : ℝ) : ℂ) := by
  rw [trace_twoCopySector]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> simp

/-- Every sector is nonzero in the paper's regime `q ≥ 2`. -/
theorem trace_twoCopySector_re_pos {n : ℕ} {q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    0 < (twoCopySector q a).trace.re := by
  rw [trace_twoCopySector_eq_ofReal, Complex.ofReal_re]
  apply Finset.prod_pos
  intro i _
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  apply div_pos _ (by norm_num)
  apply mul_pos (by linarith)
  split_ifs <;> linarith

private theorem swap_conjTranspose (q : ℕ) : (𝔽 q)ᴴ = 𝔽 q := by
  simp only [𝔽, Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix, inv_inv]
  congr 1

/-- Each two-copy sector is Hermitian. -/
theorem twoCopySector_isHermitian {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [twoCopySector, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_piProd]
  congr 2
  funext i
  cases a i <;> simp [Matrix.conjTranspose_smul, swap_conjTranspose]

private theorem local_projector_mul (q : ℕ) (a b : Bool) :
    ((2 : ℂ)⁻¹ • (1 + (if a then (-1 : ℂ) else 1) • 𝔽 q)) *
      ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)) =
      if a = b then (2 : ℂ)⁻¹ • (1 + (if a then (-1 : ℂ) else 1) • 𝔽 q) else 0 := by
  cases a <;> cases b <;>
    simp [mul_add, add_mul, swap_swap] <;> module

/-- The sectors are mutually orthogonal idempotents, with no dimension restriction. -/
theorem twoCopySector_mul {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    twoCopySector q a * twoCopySector q b = if a = b then twoCopySector q a else 0 := by
  classical
  let e : (Fin 2 → Fin (q ^ n)) ≃ (Fin n → Fin 2 → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  let P := fun a : Fin n → Bool => Matrix.piProd fun i => (2 : ℂ)⁻¹ •
    (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
  change (P a).submatrix e e * (P b).submatrix e e =
    if a = b then (P a).submatrix e e else 0
  rw [Matrix.submatrix_mul_equiv, ← Matrix.piProd_mul]
  simp only [local_projector_mul]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    rfl
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    ext I J
    simp only [Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [ite_eq_right hi, Matrix.zero_apply])

/-- Distinct sector kets are orthogonal; a sector's squared norm is its trace. -/
theorem inner_matrixVec_twoCopySector {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    inner ℂ (matrixVec (twoCopySector q a)) (matrixVec (twoCopySector q b)) =
      if a = b then (twoCopySector q a).trace else 0 := by
  rw [inner_matrixVec_matrixVec, (twoCopySector_isHermitian q a).eq, twoCopySector_mul]
  split_ifs <;> simp

/-- The two-copy sectors form a complete decomposition of the identity. -/
theorem sum_twoCopySector {n : ℕ} (q : ℕ) :
    (∑ a : Fin n → Bool, twoCopySector q a) = 1 := by
  classical
  let e : (Fin 2 → Fin (q ^ n)) ≃ (Fin n → Fin 2 → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  have hlocal (u v : Fin 2 → Fin q) :
      (∑ b : Bool, ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)) u v) =
        (1 : Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ) u v := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  change (∑ a : Fin n → Bool, (Matrix.piProd fun i => (2 : ℂ)⁻¹ •
    (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)).submatrix e e) = 1
  rw [← Matrix.submatrix_one_equiv e]
  ext I J
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)) (e I i) (e J i))]
  simp only [hlocal]
  exact congrFun (congrFun (Matrix.piProd_one (n := fun _ : Fin n => Fin 2 → Fin q)) (e I)) (e J)

private theorem swap_eq_piProd {n : ℕ} (q : ℕ) :
    let e : (Fin 2 → Fin (q ^ n)) ≃ (Fin n → Fin 2 → Fin q) :=
      (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
    𝔽 (q ^ n) = (Matrix.piProd fun _ : Fin n => 𝔽 q).submatrix e e := by
  classical
  intro e
  ext I J
  simp only [Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply, swap_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h j
    subst I
    rfl
  · intro h
    funext c
    apply finFunctionFinEquiv.symm.injective
    funext j
    exact congrFun (h j) c

/-- The global two-copy swap acts on a sector by its parity sign. -/
theorem twoCopySector_mul_swap {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    twoCopySector q a * 𝔽 (q ^ n) =
      (∏ i, if a i then (-1 : ℂ) else 1) • twoCopySector q a := by
  classical
  let e : (Fin 2 → Fin (q ^ n)) ≃ (Fin n → Fin 2 → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  have hlocal (b : Bool) :
      ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)) * 𝔽 q =
        (if b then (-1 : ℂ) else 1) •
          ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)) := by
    cases b <;> simp [add_mul, swap_swap] <;> module
  rw [swap_eq_piProd q]
  change (Matrix.piProd fun i => (2 : ℂ)⁻¹ •
    (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)).submatrix e e *
    (Matrix.piProd fun _ : Fin n => 𝔽 q).submatrix e e = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.piProd_mul]
  simp only [hlocal]
  ext I J
  simp only [twoCopySector, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.piProd,
    Matrix.of_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rfl

/-- The same parity action holds when the global swap is applied on the left. -/
theorem swap_mul_twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    𝔽 (q ^ n) * twoCopySector q a =
      (∏ i, if a i then (-1 : ℂ) else 1) • twoCopySector q a := by
  have h := congrArg Matrix.conjTranspose (twoCopySector_mul_swap q a)
  simpa only [Matrix.conjTranspose_mul, swap_conjTranspose,
    (twoCopySector_isHermitian q a).eq, Matrix.conjTranspose_smul,
    star_prod, apply_ite, star_neg, star_one] using h

/-- The genuine two-copy sectors are positive semidefinite matrices. -/
theorem twoCopySector_posSemidef {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).PosSemidef := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose (twoCopySector q a)
  simpa only [(twoCopySector_isHermitian q a).eq, twoCopySector_mul, ite_true] using hp

end SchurWeyl.Circuits
