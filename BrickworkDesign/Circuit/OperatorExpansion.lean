/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Operator expansions from orthogonal vectors

These generic inner-product lemmas use a finite orthogonal family `v` and real
weights `w`. In the application, `v a = matrixVec (P_a / 2^n)` and
`w a = Tr(P_a) / 2^n`, so `(w a)⁻¹ • v a` is the vectorization of `Π_a`.
Absorption on both sides by the weighted rank-one sum gives an expansion valid
for every input. Absorption on the output side suffices for composition.
No new projection, matrix, or channel type is introduced.
-/

noncomputable section

namespace SchurWeyl.Circuits

open scoped BigOperators
open InnerProductSpace

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The weighted rank-one sum fixes every vector of the orthogonal family. -/
theorem weighted_rankOne_sum_apply [DecidableEq I] (v : I → E) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = if i = j then (w i : ℂ) else 0)
    (i : I) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) (v i) = v i := by
  classical
  simp only [_root_.sum_apply, _root_.smul_apply,
    rankOne_apply, hinner, smul_smul]
  simp [hw]

/-- The weighted rank-one sum fixes the span of the orthogonal family. -/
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

/-- Real weights make the weighted rank-one sum self-adjoint. -/
theorem weighted_rankOne_sum_adjoint (v : I → E) (w : I → ℝ) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)).adjoint =
      ∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j) := by
  simp only [map_sum, map_smulₛₗ, adjoint_rankOne]
  simp

omit [CompleteSpace E] in
/-- Left absorption when the output vector lies in the span of the orthogonal family. -/
theorem weighted_rankOne_sum_mul_rankOne [DecidableEq I] (v : I → E) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = if i = j then (w i : ℂ) else 0)
    (x y : E) (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)) * rankOne ℂ x y =
      rankOne ℂ x y := by
  change (∑ j, (w j : ℂ)⁻¹ • rankOne ℂ (v j) (v j)).comp (rankOne ℂ x y) = _
  rw [comp_rankOne, weighted_rankOne_sum_apply_of_mem_span v w hw hinner hx]

/-- Right absorption when the input vector lies in the span of the orthogonal family. -/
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
/-- Absorption on both sides gives the coefficient expansion for every input. -/
theorem operator_expansion_of_compressed (v : I → E) (w : I → ℝ) (T : E →L[ℂ] E)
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
      simp only [Q, _root_.sum_apply, _root_.smul_apply,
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
/-- Coefficient matrices multiply when the right map has output in the given span. -/
theorem weighted_inner_mul_of_compressed (v : I → E) (w : I → ℝ) (S T : E →L[ℂ] E)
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
  simp only [_root_.sum_apply, _root_.smul_apply,
    rankOne_apply, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end SchurWeyl.Circuits
