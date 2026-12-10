/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite chi-square estimates

The finite formula below is used for normalized nonnegative weights with the first
weight supported on the second. Its inequalities explicitly retain the support
hypothesis, including when a stochastic map produces zero reference weights.
No convention for infinite divergence is encoded by real division by zero.
-/

open scoped BigOperators

namespace SchurWeyl.BrickworkDesign

/-- The finite chi-square formula. For probability weights `μ`, `ν`, use this only
when `ν x = 0` implies `μ x = 0`; it then agrees with the usual chi-square divergence. -/
noncomputable def chiSquared {X : Type*} [Fintype X] (μ ν : X → ℝ) : ℝ :=
  ∑ x, μ x ^ 2 / ν x - 1

/-- With both arguments normalized and a positive reference, χ² is the weighted sum of
squares `∑ (μ - ν)^2 / ν`. -/
theorem chiSquared_eq_sum_sq {X : Type*} [Fintype X] (μ ν : X → ℝ) (hν : ∀ x, 0 < ν x)
    (hμsum : ∑ x, μ x = 1) (hνsum : ∑ x, ν x = 1) :
    chiSquared μ ν = ∑ x, (μ x - ν x) ^ 2 / ν x := by
  have hx (x : X) : (μ x - ν x) ^ 2 / ν x = μ x ^ 2 / ν x - 2 * μ x + ν x := by
    have := (hν x).ne'
    field_simp
    ring
  simp only [chiSquared, hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hμsum, hνsum]
  ring

private lemma sum_sq_div_le {I : Type*} [Fintype I] (a b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsupport : ∀ i, b i = 0 → a i = 0) :
    (∑ i, a i) ^ 2 / (∑ i, b i) ≤ ∑ i, a i ^ 2 / b i := by
  apply div_le_of_le_mul₀ (Finset.sum_nonneg fun i _ ↦ hb i)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hb i))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hb i)) (fun i _ ↦ hb i)
  intro i _
  by_cases hbi : b i = 0
  · simp [hbi, hsupport i hbi]
  · rw [div_mul_cancel₀ _ hbi]

private lemma weighted_sq_div (w a b : ℝ) :
    (w * a) ^ 2 / (w * b) = w * (a ^ 2 / b) := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hb : b = 0
  · simp [hb]
  field_simp

/-- Rectangular stochastic maps contract finite chi-square divergence.
The reference need only be nonnegative; the support assumption handles zero entries.
Normalization is unnecessary for this algebraic inequality. -/
theorem chiSquared_dataProcessing {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Y → X → ℝ) (μ ν : X → ℝ)
    (hK : ∀ y x, 0 ≤ K y x) (hKsum : ∀ x, ∑ y, K y x = 1)
    (hν : ∀ x, 0 ≤ ν x) (hsupport : ∀ x, ν x = 0 → μ x = 0) :
    chiSquared (fun y ↦ ∑ x, K y x * μ x) (fun y ↦ ∑ x, K y x * ν x) ≤
      chiSquared μ ν := by
  unfold chiSquared
  apply sub_le_sub_right
  calc
    ∑ y, (∑ x, K y x * μ x) ^ 2 / (∑ x, K y x * ν x)
        ≤ ∑ y, ∑ x, K y x * (μ x ^ 2 / ν x) := by
      apply Finset.sum_le_sum
      intro y _
      have h := sum_sq_div_le (fun x ↦ K y x * μ x) (fun x ↦ K y x * ν x)
        (fun x ↦ mul_nonneg (hK y x) (hν x)) (by
          intro x hx
          rcases mul_eq_zero.mp hx with hx | hx
          · simp [hx]
          · simp [hsupport x hx])
      simpa only [weighted_sq_div] using h
    _ = ∑ x, μ x ^ 2 / ν x := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hKsum, one_mul]

/-- Joint convexity for finite mixtures, allowing each component reference to vanish.
The first component must vanish wherever its reference does. -/
theorem chiSquared_mixture {G X : Type*} [Fintype G] [Fintype X]
    (w : G → ℝ) (μ ν : G → X → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hwsum : ∑ g, w g = 1)
    (hν : ∀ g x, 0 ≤ ν g x)
    (hsupport : ∀ g x, ν g x = 0 → μ g x = 0) :
    chiSquared (fun x ↦ ∑ g, w g * μ g x) (fun x ↦ ∑ g, w g * ν g x) ≤
      ∑ g, w g * chiSquared (μ g) (ν g) := by
  unfold chiSquared
  calc
    (∑ x, (∑ g, w g * μ g x) ^ 2 / (∑ g, w g * ν g x)) - 1
        ≤ (∑ x, ∑ g, w g * (μ g x ^ 2 / ν g x)) - 1 := by
      apply sub_le_sub_right
      apply Finset.sum_le_sum
      intro x _
      have h := sum_sq_div_le (fun g ↦ w g * μ g x) (fun g ↦ w g * ν g x)
        (fun g ↦ mul_nonneg (hw g) (hν g x)) (by
          intro g hg
          rcases mul_eq_zero.mp hg with hg | hg
          · simp [hg]
          · simp [hsupport g x hg])
      simpa only [weighted_sq_div] using h
    _ = ∑ g, w g * ((∑ x, μ g x ^ 2 / ν g x) - 1) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib, hwsum]

/-- The chi-square formula for a point mass. Positivity of `ν a` is the support
condition when interpreting this identity as a divergence. -/
theorem chiSquared_pointMass {X : Type*} [Fintype X] [DecidableEq X]
    (a : X) (ν : X → ℝ) :
    chiSquared (fun x ↦ if x = a then 1 else 0) ν = 1 / ν a - 1 := by
  simp [chiSquared, ite_div]

/-- A nonnegative map preserves domination of finite weights. -/
theorem support_sum_mul {X Y : Type*} [Fintype X]
    (K : Y → X → ℝ) (μ ν : X → ℝ)
    (hK : ∀ y x, 0 ≤ K y x) (hν : ∀ x, 0 ≤ ν x)
    (hsupport : ∀ x, ν x = 0 → μ x = 0) :
    ∀ y, (∑ x, K y x * ν x) = 0 → (∑ x, K y x * μ x) = 0 := by
  intro y hy
  apply Finset.sum_eq_zero
  intro x hx
  have hterm : K y x * ν x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_nonneg (hK y x) (hν x))).mp hy x hx
  rcases mul_eq_zero.mp hterm with hk | hv
  · simp [hk]
  · simp [hsupport x hv]

end SchurWeyl.BrickworkDesign
