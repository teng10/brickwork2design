/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.SitePermutation
import LeanHaar.TensorPower.Swap
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# The paper's two-copy sectors

`twoCopySector q a` is the genuine orthogonal sector projector `E_a = P_a / 2^n`,
where the manuscript writes `P_a = tensor_i (I + (-1)^(a_i) F)`.
It is a matrix on two copies of the register, expanded over the site-wise copy permutations.
-/

noncomputable section
namespace SchurWeyl.Circuits
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

private def bitPerm (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else 1

private def bitSign (a g : Bool) : ℂ := if a && g then -1 else 1

private def character {n : ℕ} (a g : Fin n → Bool) : ℂ := ∏ i, bitSign (a i) (g i)

private theorem bitSign_star (a g : Bool) : star (bitSign a g) = bitSign a g := by
  cases a <;> cases g <;> simp [bitSign]

private theorem character_star {n : ℕ} (a g : Fin n → Bool) :
    star (character a g) = character a g := by simp [character, star_prod, bitSign_star]

private theorem bitSign_sum (a b : Bool) :
    (∑ g : Bool, bitSign a g * bitSign b g) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [bitSign, Fintype.sum_bool]

private theorem character_orthogonal {n : ℕ} (a b : Fin n → Bool) :
    (∑ g, character a g * character b g) = if a = b then (2 : ℂ) ^ n else 0 := by
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (g : Bool) => bitSign (a i) g * bitSign (b i) g)]
  simp_rw [bitSign_sum]
  by_cases hab : a = b
  · simp [hab]
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem gram_bitPerm (q : ℕ) (a b : Bool) :
    let P (σ : Equiv.Perm (Fin 2)) : Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ :=
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin q)))
    Matrix.gram ℂ (fun σ => matrixVec (P σ)) (bitPerm a) (bitPerm b) =
      if a = b then (q : ℂ)^2 else q := by
  intro P
  have hone : (Matrix.permMatrixHom ((1 : Equiv.Perm (Fin 2)).arrowCongr (Equiv.refl (Fin q))) :
      Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ) = 1 := map_one Matrix.permMatrixHom
  by_cases hab : a = b
  · subst hab
    rw [weingartenGram_apply_self, ite_eq_left rfl]
  · rw [ite_eq_right hab, weingartenGram_eq_trace_permMatrix]
    dsimp only
    cases a <;> cases b
    · exact absurd rfl hab
    · rw [show bitPerm false = 1 from rfl, inv_one, hone, Matrix.one_mul]
      exact trace_k2_swap
    · rw [show bitPerm false = 1 from rfl, show bitPerm true = Equiv.swap 0 1 from rfl,
        Equiv.swap_inv, hone, Matrix.mul_one]
      exact trace_k2_swap
    · exact absurd rfl hab

private theorem local_overlap (q : ℕ) (g a : Bool) :
    let P (σ : Equiv.Perm (Fin 2)) : Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ :=
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin q)))
    let G := Matrix.gram ℂ (fun σ => matrixVec (P σ))
    (∑ h : Bool, bitSign a h * G (bitPerm g) (bitPerm h)) =
      bitSign a g * ((q : ℂ) * (q + if a then -1 else 1)) := by
  intro P G
  dsimp only [G, P]
  simp only [gram_bitPerm]
  cases g <;> cases a <;> simp [bitSign] <;> ring

/-- The genuine sector projector `E_a = P_a / 2^n` in the manuscript's notation.
Its finite expansion is the tensor product of the local symmetric/antisymmetric projectors. -/
def twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ g : Fin n → Bool,
    character a g • sitePerm q (fun i => bitPerm (g i))

private theorem matrixVec_twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    matrixVec (twoCopySector q a) = ((2 : ℂ) ^ n)⁻¹ • ∑ g : Fin n → Bool,
      character a g • matrixVec (sitePerm q (fun i => bitPerm (g i))) := by
  simp only [twoCopySector, map_smul, map_sum]

private theorem inner_sitePerm_twoCopySector {n : ℕ} (q : ℕ)
    (g a : Fin n → Bool) :
    inner ℂ (matrixVec (sitePerm q (fun i => bitPerm (g i)))) (matrixVec (twoCopySector q a)) =
      ((2 : ℂ)^n)⁻¹ * character a g * ∏ i, (q : ℂ) * (q + if a i then -1 else 1) := by
  rw [matrixVec_twoCopySector, inner_smul_right, inner_sum]
  simp_rw [inner_smul_right, inner_matrixVec_matrixVec, trace_sitePerm_conjTranspose_mul]
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (h : Bool) =>
    bitSign (a i) h * Matrix.gram ℂ
      (fun σ : Equiv.Perm (Fin 2) => matrixVec (Matrix.permMatrixHom
        (σ.arrowCongr (Equiv.refl (Fin q))))) (bitPerm (g i)) (bitPerm h))]
  simp_rw [local_overlap]
  rw [Finset.prod_mul_distrib]
  ring

private theorem trace_twoCopySector_aux {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).trace =
      ((2 : ℂ)^n)⁻¹ * ∏ i, (q : ℂ) * (q + if a i then -1 else 1) := by
  have h := inner_sitePerm_twoCopySector q (fun _ => false) a
  rw [inner_matrixVec_matrixVec, show (fun _ : Fin n => bitPerm false) = fun _ => 1 from rfl,
    sitePerm_one, Matrix.conjTranspose_one, Matrix.one_mul] at h
  rw [h]
  simp [character, bitSign]

/-- The exact dimension of the symmetric/antisymmetric tensor sector. -/
theorem trace_twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).trace =
      ∏ i, ((q : ℂ) * (q + if a i then -1 else 1) / 2) := by
  rw [trace_twoCopySector_aux, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Distinct sector kets are orthogonal; a sector's squared norm is its trace. -/
theorem inner_matrixVec_twoCopySector {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    inner ℂ (matrixVec (twoCopySector q a)) (matrixVec (twoCopySector q b)) =
      if a = b then (twoCopySector q a).trace else 0 := by
  rw [matrixVec_twoCopySector, inner_smul_left, sum_inner]
  simp only [inner_smul_left, starRingEnd_apply, character_star, inner_sitePerm_twoCopySector]
  have hterm (g : Fin n → Bool) :
      character a g * (((2 : ℂ)^n)⁻¹ * character b g *
        ∏ i, (q : ℂ) * (q + if b i then -1 else 1)) =
      (((2 : ℂ)^n)⁻¹ * ∏ i, (q : ℂ) * (q + if b i then -1 else 1)) *
        (character a g * character b g) := by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, character_orthogonal]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl, trace_twoCopySector_aux]
    field_simp
    simp
  · simp [hab]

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

private theorem bitSign_comm (a b : Bool) : bitSign a b = bitSign b a := by
  cases a <;> cases b <;> rfl

private theorem character_comm {n : ℕ} (a b : Fin n → Bool) :
    character a b = character b a := by
  simp only [character, bitSign_comm]

private theorem sum_character_sector {n : ℕ} (q : ℕ) (g : Fin n → Bool) :
    (∑ a, character a g • twoCopySector q a) = sitePerm q (fun i => bitPerm (g i)) := by
  classical
  simp only [twoCopySector, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm (h : Fin n → Bool) :
      (∑ a, (character a g * (((2 : ℂ)^n)⁻¹ * character a h)) •
        sitePerm q (fun i => bitPerm (h i))) =
      (((2 : ℂ)^n)⁻¹ * ∑ a, character g a * character h a) •
        sitePerm q (fun i => bitPerm (h i)) := by
    rw [Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    rw [character_comm a g, character_comm a h]
    ring
  simp only [hterm, character_orthogonal]
  simp

private theorem perm_two_eq_bitPerm (g : Equiv.Perm (Fin 2)) :
    g = bitPerm (decide (g = Equiv.swap 0 1)) := by
  have h := Finset.mem_univ g
  rw [sum_perm_k2_eq_set_id_swap] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · subst g
    norm_num [bitPerm]
    rfl
  · subst g
    simp [bitPerm]

/-- Every two-copy site permutation is a signed sum of the actual sector projectors.
This is the inverse Boolean transform, with no new operator representation. -/
theorem sitePerm_eq_sum_twoCopySector {n : ℕ} (q : ℕ) (g : Fin n → Equiv.Perm (Fin 2)) :
    sitePerm q g = ∑ a : Fin n → Bool,
      (∏ i, if a i && decide (g i = Equiv.swap 0 1) then (-1 : ℂ) else 1) •
        twoCopySector q a := by
  let b : Fin n → Bool := fun i => decide (g i = Equiv.swap 0 1)
  have hg : g = fun i => bitPerm (b i) := funext fun i => perm_two_eq_bitPerm (g i)
  calc
    sitePerm q g = sitePerm q (fun i => bitPerm (b i)) := congrArg (sitePerm q) hg
    _ = ∑ a, character a b • twoCopySector q a := (sum_character_sector q b).symm
    _ = _ := rfl

private theorem bitPerm_mul (g h : Bool) : bitPerm g * bitPerm h = bitPerm (g ^^ h) := by
  cases g <;> cases h <;> simp [bitPerm]

private theorem character_xor {n : ℕ} (a g h : Fin n → Bool) :
    character a (fun i => g i ^^ h i) = character a g * character a h := by
  rw [character, character, character, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases g i <;> cases h i <;> norm_num [bitSign]

private def bitXorEquiv {n : ℕ} (g : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun h i := h i ^^ g i
  invFun h i := h i ^^ g i
  left_inv h := by
    funext i
    change ((h i ^^ g i) ^^ g i) = h i
    cases h i <;> cases g i <;> rfl
  right_inv h := by
    funext i
    change ((h i ^^ g i) ^^ g i) = h i
    cases h i <;> cases g i <;> rfl

private theorem sector_mul_sitePerm {n : ℕ} (q : ℕ) (a g : Fin n → Bool) :
    twoCopySector q a * sitePerm q (fun i => bitPerm (g i)) =
      character a g • twoCopySector q a := by
  rw [twoCopySector, smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, sitePerm_mul, bitPerm_mul]
  have hsum := Equiv.sum_comp (bitXorEquiv g)
    (fun h : Fin n → Bool => character a h • sitePerm q (fun i => bitPerm (h i ^^ g i)))
  have hxor (h : Fin n → Bool) :
      (fun i => (h i ^^ g i) ^^ g i) = h := by
    funext i; cases h i <;> cases g i <;> rfl
  simp only [bitXorEquiv, Equiv.coe_fn_mk, character_xor] at hsum
  simp_rw [show ∀ h : Fin n → Bool,
    (fun i => bitPerm ((h i ^^ g i) ^^ g i)) = (fun i => bitPerm (h i)) from
    fun h => congrArg (fun f i => bitPerm (f i)) (hxor h)] at hsum
  rw [← hsum]
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  ring

/-- The sectors are mutually orthogonal idempotents, with no dimension restriction. -/
theorem twoCopySector_mul {n : ℕ} (q : ℕ) (a b : Fin n → Bool) :
    twoCopySector q a * twoCopySector q b = if a = b then twoCopySector q a else 0 := by
  conv_lhs => rhs; unfold twoCopySector
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_smul_comm, sector_mul_sitePerm, smul_smul]
  rw [← Finset.sum_smul, character_orthogonal]
  by_cases hab : a = b
  · subst b
    simp
  · simp [hab, Ne.symm hab]

/-- The two-copy sectors form a complete decomposition of the identity. -/
theorem sum_twoCopySector {n : ℕ} (q : ℕ) :
    (∑ a : Fin n → Bool, twoCopySector q a) = 1 := by
  have h := sum_character_sector q (fun _ : Fin n => false)
  simpa [character, bitSign, bitPerm, sitePerm_one] using h

private theorem signed_perm_entry (q : ℕ) (a : Bool) (u v : Fin 2 → Fin q) :
    (∑ b : Bool, bitSign a b * (if ∀ c, u c = v ((bitPerm b).symm c) then 1 else 0)) =
      (1 + (if a then (-1 : ℂ) else 1) • 𝔽 q) u v := by
  rw [Fintype.sum_bool]
  cases a <;>
    simp [bitSign, bitPerm, Matrix.add_apply, swap_apply, Matrix.one_apply, funext_iff,
      Function.comp_apply, ← Equiv.Perm.inv_def] <;>
    split_ifs <;> ring

/-- In the register's own coordinates, the sector is exactly the tensor product
of `(I + (-1)^a_i F) / 2`, matching the manuscript's projector normalization. -/
theorem matrixVec_twoCopySector_apply {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (p : (Fin 2 → Fin (q^n)) × (Fin 2 → Fin (q^n))) :
    matrixVec (twoCopySector q a) p =
      ∏ i, (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (p.1 c) i)
        (fun c => finFunctionFinEquiv.symm (p.2 c) i) / 2 := by
  classical
  rw [matrixVec_apply, twoCopySector]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, sitePerm_apply]
  have hind (g : Fin n → Bool) :
      (if ∀ j c, finFunctionFinEquiv.symm (p.1 c) j =
        finFunctionFinEquiv.symm (p.2 ((bitPerm (g j)).symm c)) j then (1 : ℂ) else 0) =
      ∏ j, if ∀ c, finFunctionFinEquiv.symm (p.1 c) j =
        finFunctionFinEquiv.symm (p.2 ((bitPerm (g j)).symm c)) j then (1 : ℂ) else 0 := by
    rw [Fintype.prod_boole]
    split_ifs <;> rfl
  simp_rw [hind, character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => bitSign (a i) b *
    (if ∀ c, finFunctionFinEquiv.symm (p.1 c) i =
      finFunctionFinEquiv.symm (p.2 ((bitPerm b).symm c)) i then (1 : ℂ) else 0))]
  have hlocal (i : Fin n) :
      (∑ b : Bool, bitSign (a i) b *
        (if ∀ c, finFunctionFinEquiv.symm (p.1 c) i =
          finFunctionFinEquiv.symm (p.2 ((bitPerm b).symm c)) i then (1 : ℂ) else 0)) =
      (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (p.1 c) i)
        (fun c => finFunctionFinEquiv.symm (p.2 c) i) :=
    signed_perm_entry q (a i) (fun c => finFunctionFinEquiv.symm (p.1 c) i)
      (fun c => finFunctionFinEquiv.symm (p.2 c) i)
  simp_rw [hlocal]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring


/-- Each two-copy sector is a Hermitian matrix. -/
theorem twoCopySector_isHermitian {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).IsHermitian := by
  classical
  unfold Matrix.IsHermitian
  simp only [twoCopySector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    character_star, sitePerm_conjTranspose]
  have hbit (b : Bool) : (bitPerm b)⁻¹ = bitPerm b := by cases b <;> simp [bitPerm]
  simp only [hbit]
  simp


/-- Swapping the copies at every site is the global two-copy swap. -/
private theorem sitePerm_swap {n : ℕ} (q : ℕ) :
    sitePerm q (fun _ : Fin n => Equiv.swap (0 : Fin 2) 1) = 𝔽 (q ^ n) :=
  sitePerm_const _

/-- The global two-copy swap acts on a sector by its parity sign. -/
theorem twoCopySector_mul_swap {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    twoCopySector q a * 𝔽 (q ^ n) =
      (∏ i, if a i then (-1 : ℂ) else 1) • twoCopySector q a := by
  have h := sector_mul_sitePerm q a (fun _ => true)
  simpa only [bitPerm, ite_true, sitePerm_swap, character, bitSign, Bool.and_true] using h

/-- The same parity action holds when the global swap is applied on the left. -/
theorem swap_mul_twoCopySector {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    𝔽 (q ^ n) * twoCopySector q a =
      (∏ i, if a i then (-1 : ℂ) else 1) • twoCopySector q a := by
  classical
  rw [← sitePerm_swap, sitePerm_eq_sum_twoCopySector]
  simp only [Finset.sum_mul, smul_mul_assoc, twoCopySector_mul]
  simp

/-- The genuine two-copy sectors are positive semidefinite matrices. -/
theorem twoCopySector_posSemidef {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).PosSemidef := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose (twoCopySector q a)
  simpa only [(twoCopySector_isHermitian q a).eq, twoCopySector_mul, ite_true] using hp


/-- A site permutation pairs with a two-copy sector through its character and trace. -/
theorem inner_matrixVec_sitePerm_twoCopySector {n : ℕ} (q : ℕ)
    (g : Fin n → Equiv.Perm (Fin 2)) (a : Fin n → Bool) :
    inner ℂ (matrixVec (sitePerm q g)) (matrixVec (twoCopySector q a)) =
      (∏ i, if a i && decide (g i = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
        (twoCopySector q a).trace := by
  rw [sitePerm_eq_sum_twoCopySector]
  simp only [map_sum, map_smul, sum_inner, inner_smul_left,
    inner_matrixVec_twoCopySector]
  simp [starRingEnd_apply, apply_ite]

/-- Reversing the sector/site-permutation pairing leaves its real value unchanged. -/
theorem inner_matrixVec_twoCopySector_sitePerm {n : ℕ} (q : ℕ)
    (a : Fin n → Bool) (g : Fin n → Equiv.Perm (Fin 2)) :
    inner ℂ (matrixVec (twoCopySector q a)) (matrixVec (sitePerm q g)) =
      (∏ i, if a i && decide (g i = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
        (twoCopySector q a).trace := by
  rw [← inner_conj_symm, inner_matrixVec_sitePerm_twoCopySector]
  simp [trace_twoCopySector_eq_ofReal, starRingEnd_apply, apply_ite]

end SchurWeyl.Circuits
