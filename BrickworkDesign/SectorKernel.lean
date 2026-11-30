/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthogonal sector coordinates

For the application's genuine sector projectors `E_a`, take `v a = endVec E_a`
and `w a = Tr(E_a)`. The normalized sector vector is `(w a)⁻¹ • v a`.
These lemmas use existing rank-one maps and inner products directly: no new
projection, kernel, or channel carrier is introduced. Compression on both sides
gives the full-input formula; output compression suffices for composition.
The adjoint formula retains complex conjugation and needs no reversibility.
-/

noncomputable section

namespace SchurWeyl.Circuits

open scoped BigOperators
open InnerProductSpace

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The weighted rank-one sum fixes every vector of an orthogonal sector family. -/
theorem weighted_rankOne_sum_apply [DecidableEq I] (v : I → E) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = if i = j then (w i : ℂ) else 0)
    (i : I) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) (v i) = v i := by
  classical
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    rankOne_apply, hinner, smul_smul]
  simp [hw]

/-- The weighted rank-one sum fixes the span of the sector vectors. -/
theorem weighted_rankOne_sum_apply_of_mem_span [DecidableEq I] (v : I → E) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = if i = j then (w i : ℂ) else 0)
    {x : E} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact weighted_rankOne_sum_apply v w hw hinner i
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

variable [CompleteSpace E]

/-- Real weights make the sector rank-one sum self-adjoint. -/
theorem weighted_rankOne_sum_adjoint (v : I → E) (w : I → ℝ) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)).adjoint =
      ∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j) := by
  simp only [map_sum, map_smulₛₗ, adjoint_rankOne]
  simp

omit [CompleteSpace E] in
/-- Left absorption of a rank-one map whose output vector lies in the sector span. -/
theorem weighted_rankOne_sum_mul_rankOne [DecidableEq I] (v : I → E) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = if i = j then (w i : ℂ) else 0)
    (x y : E) (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) * rankOne ℂ x y =
      rankOne ℂ x y := by
  change (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)).comp (rankOne ℂ x y) = _
  rw [comp_rankOne, weighted_rankOne_sum_apply_of_mem_span v w hw hinner hx]

/-- Right absorption of a rank-one map whose input vector lies in the sector span. -/
theorem rankOne_mul_weighted_rankOne_sum [DecidableEq I] (v : I → E) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = if i = j then (w i : ℂ) else 0)
    (x y : E) (hy : y ∈ Submodule.span ℂ (Set.range v)) :
    rankOne ℂ x y * (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) =
      rankOne ℂ x y := by
  ext z
  change inner ℂ y ((∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) z) • x =
    inner ℂ y z • x
  rw [← ContinuousLinearMap.adjoint_inner_left, weighted_rankOne_sum_adjoint,
    weighted_rankOne_sum_apply_of_mem_span v w hw hinner hy]

omit [CompleteSpace E] in
/-- Both-sided sector compression yields the full-input coefficient formula. -/
theorem sector_expansion_of_compressed (v : I → E) (w : I → ℝ) (T : E →L[ℂ] E)
    (hleft : (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) * T = T)
    (hright : T * (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) = T)
    (x : E) :
    T x = ∑ a, ∑ b,
      (inner ℂ (v a) (T ((w b : ℂ)⁻¹ • v b)) * inner ℂ (v b) x) •
        ((w a : ℂ)⁻¹ • v a) := by
  let Q := ∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)
  have hleft' (z : E) : Q (T z) = T z := congrArg (fun S : E →L[ℂ] E => S z) hleft
  have hright' (z : E) : T (Q z) = T z := congrArg (fun S : E →L[ℂ] E => S z) hright
  calc
    T x = Q (T (Q x)) := by rw [hleft', hright']
    _ = _ := by
      simp only [Q, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        rankOne_apply, map_sum, map_smul, inner_smul_right,
        smul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      ring

omit [CompleteSpace E] in
/-- Sector coefficients multiply whenever the right-hand map has sector-valued output. -/
theorem weighted_sector_inner_mul (v : I → E) (w : I → ℝ) (S T : E →L[ℂ] E)
    (hleft : (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) * T = T)
    (a b : I) :
    inner ℂ (v a) ((S * T) ((w b : ℂ)⁻¹ • v b)) =
      ∑ c, inner ℂ (v a) (S ((w c : ℂ)⁻¹ • v c)) *
        inner ℂ (v c) (T ((w b : ℂ)⁻¹ • v b)) := by
  have hleft' (z : E) :
      (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) (T z) = T z :=
    congrArg (fun A : E →L[ℂ] E => A z) hleft
  change inner ℂ (v a) (S (T ((w b : ℂ)⁻¹ • v b))) = _
  conv_lhs => rw [← hleft' ((w b : ℂ)⁻¹ • v b)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    rankOne_apply, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Fintype I] in
/-- The sector coefficient of an adjoint is the weighted conjugate transpose.
This identity does not require a compression or self-adjointness assumption on `T`. -/
theorem weighted_sector_inner_adjoint (v : I → E) (w : I → ℝ)
    (T : E →L[ℂ] E) (a b : I) (hwa : w a ≠ 0) :
    inner ℂ (v a) (T.adjoint ((w b : ℂ)⁻¹ • v b)) =
      ((w a : ℂ) / (w b : ℂ)) *
        star (inner ℂ (v b) (T ((w a : ℂ)⁻¹ • v a))) := by
  simp only [map_smul, inner_smul_right, star_mul, Complex.star_def,
    map_inv₀, Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]
  have hwa' : (w a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwa
  field_simp [hwa']

end SchurWeyl.Circuits
