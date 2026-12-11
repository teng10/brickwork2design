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
# The operators P_a and their orthogonal projectors

The manuscript uses `P_a = ⊗ᵢ (I + (-1)^(aᵢ) F)` and `Π_a = P_a / Tr(P_a)`.
`bitstringProjector q a` stores `P_a / 2^n`, the tensor product of the local
symmetric/antisymmetric projectors. Dividing this stored projector by its trace
gives exactly `Π_a`. The projectors are mutually orthogonal, sum to the identity,
and have the trace dimensions computed below.
-/

noncomputable section
namespace SchurWeyl.Circuits
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-- The orthogonal projector `P_a / 2^n`, with rows and columns indexed by two
copies of the register. Dividing by its trace gives the paper's `Π_a`. -/
def bitstringProjector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ :=
  let e : (Fin 2 → Fin (q ^ n)) ≃ (Fin n → Fin 2 → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  (Matrix.piProd fun i => (2 : ℂ)⁻¹ •
    (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)).submatrix e e

/-- Entries of `P_a / 2^n` factor into local projector entries. -/
theorem matrixVec_bitstringProjector_apply {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :
    matrixVec (bitstringProjector q a) p =
      ∏ i, (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (p.1 c) i)
        (fun c => finFunctionFinEquiv.symm (p.2 c) i) / 2 := by
  simp only [matrixVec_apply, bitstringProjector, Matrix.submatrix_apply, Matrix.piProd,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

/-- The trace of `P_a / 2^n`, the product of local symmetric/antisymmetric dimensions. -/
theorem trace_bitstringProjector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (bitstringProjector q a).trace =
      ∏ i, ((q : ℂ) * (q + if a i then -1 else 1) / 2) := by
  rw [bitstringProjector, Matrix.trace_submatrix, Matrix.trace_piProd]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_k2_swap,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, Nat.cast_pow]
  split_ifs <;> ring

/-- The projector trace is the complex cast of its real product formula. -/
theorem trace_bitstringProjector_eq_ofReal {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (bitstringProjector q a).trace =
      ((∏ i, ((q : ℝ) * (q + if a i then -1 else 1) / 2) : ℝ) : ℂ) := by
  rw [trace_bitstringProjector]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> simp

/-- Every projector has positive trace when `q ≥ 2`. -/
theorem trace_bitstringProjector_re_pos {n : ℕ} {q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    0 < (bitstringProjector q a).trace.re := by
  rw [trace_bitstringProjector_eq_ofReal, Complex.ofReal_re]
  apply Finset.prod_pos
  intro i _
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  apply div_pos _ (by norm_num)
  apply mul_pos (by linarith)
  split_ifs <;> linarith

/-- Every projector has nonzero trace when `q ≥ 2`. -/
theorem trace_bitstringProjector_ne_zero {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    (bitstringProjector q a).trace ≠ 0 := fun h => by
  simpa [h] using trace_bitstringProjector_re_pos hq a

private theorem swap_conjTranspose (q : ℕ) : (𝔽 q)ᴴ = 𝔽 q := by
  simp only [𝔽, Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix, inv_inv]
  congr 1

/-- Each projector `P_a / 2^n` is Hermitian. -/
theorem bitstringProjector_isHermitian {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (bitstringProjector q a).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [bitstringProjector, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_piProd]
  congr 2
  funext i
  cases a i <;> simp [Matrix.conjTranspose_smul, swap_conjTranspose]

private theorem local_projector_mul (q : ℕ) (a b : Bool) :
    ((2 : ℂ)⁻¹ • (1 + (if a then (-1 : ℂ) else 1) • 𝔽 q)) *
      ((2 : ℂ)⁻¹ • (1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)) =
      if a = b then (2 : ℂ)⁻¹ • (1 + (if a then (-1 : ℂ) else 1) • 𝔽 q) else 0 := by
  cases a <;> cases b <;>
    simp [mul_add, add_mul, swap_swap] <;> module

/-- The projectors `P_a / 2^n` are mutually orthogonal idempotents. -/
theorem bitstringProjector_mul {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    bitstringProjector q a * bitstringProjector q b = if a = b then bitstringProjector q a else 0 := by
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

/-- Vectorized projectors are orthogonal, with squared norm equal to their trace. -/
theorem inner_matrixVec_bitstringProjector {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    inner ℂ (matrixVec (bitstringProjector q a)) (matrixVec (bitstringProjector q b)) =
      if a = b then (bitstringProjector q a).trace else 0 := by
  rw [inner_matrixVec_matrixVec, (bitstringProjector_isHermitian q a).eq, bitstringProjector_mul]
  split_ifs <;> simp

/-- The projectors `P_a / 2^n` sum to the identity. -/
theorem sum_bitstringProjector {n : ℕ} (q : ℕ) :
    (∑ a : Fin n → Bool, bitstringProjector q a) = 1 := by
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

/-- The global copy swap acts on `P_a / 2^n` by its parity sign. -/
theorem bitstringProjector_mul_swap {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    bitstringProjector q a * 𝔽 (q ^ n) =
      (∏ i, if a i then (-1 : ℂ) else 1) • bitstringProjector q a := by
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
  simp only [bitstringProjector, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.piProd,
    Matrix.of_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rfl

/-- The same parity action holds when the global swap is applied on the left. -/
theorem swap_mul_bitstringProjector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    𝔽 (q ^ n) * bitstringProjector q a =
      (∏ i, if a i then (-1 : ℂ) else 1) • bitstringProjector q a := by
  have h := congrArg Matrix.conjTranspose (bitstringProjector_mul_swap q a)
  simpa only [Matrix.conjTranspose_mul, swap_conjTranspose,
    (bitstringProjector_isHermitian q a).eq, Matrix.conjTranspose_smul,
    star_prod, apply_ite, star_neg, star_one] using h

/-- Each projector `P_a / 2^n` is positive semidefinite. -/
theorem bitstringProjector_posSemidef {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (bitstringProjector q a).PosSemidef := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose (bitstringProjector q a)
  simpa only [(bitstringProjector_isHermitian q a).eq, bitstringProjector_mul, ite_true] using hp

/-- An operator in the span of the `P_a` is the sum of its coefficients in the
trace-normalized basis `Π_a`. -/
theorem eq_sum_bitstringProjector_of_mem_span {n q : ℕ} (hq : 2 ≤ q)
    {X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    (hX : X ∈ Submodule.span ℂ (Set.range fun a : Fin n → Bool => bitstringProjector q a)) :
    X = ∑ c : Fin n → Bool, (bitstringProjector q c * X).trace •
      ((bitstringProjector q c).trace⁻¹ • bitstringProjector q c) := by
  have htrace (a b : Fin n → Bool) :
      (bitstringProjector q a * bitstringProjector q b).trace =
        if a = b then (bitstringProjector q a).trace else 0 := by
    rw [bitstringProjector_mul]
    split_ifs <;> simp
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    htrace, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ (trace_bitstringProjector_ne_zero hq c), mul_one]

end SchurWeyl.Circuits
