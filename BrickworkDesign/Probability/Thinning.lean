/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Independent thinning followed by coalescence

Finite product weights model independent local samples. Only the survival
indicator of each sample needs a prescribed marginal; parent choices may depend
on the entire sample. Taking an image can only decrease the surviving count.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

private theorem pow_card_filter_eq_prod {ι : Type*} [Fintype ι]
    (b : ι → Bool) (a : ℝ) :
    a ^ (Finset.univ.filter fun i => b i).card = ∏ i, if b i then a else 1 := by
  classical
  simp [Finset.prod_ite]

/-- Independent local samples with site-dependent retention probabilities have
a factored generating function for their number of retained indices. -/
theorem independent_retention_pgf_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool) (r : ι → ℝ) (u : ℝ)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) = r i) :
    (∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
      (1 + u) ^ (Finset.univ.filter fun i => retain i (x i)).card) =
        ∏ i, (1 + r i * u) := by
  classical
  have hlocal (i : ι) :
      (∑ x, w i x * (if retain i x then 1 + u else 1)) = 1 + r i * u := by
    calc
      _ = ∑ x, (w i x + (w i x * (if retain i x then 1 else 0)) * u) := by
        apply Finset.sum_congr rfl
        intro x _
        cases retain i x <;> simp [mul_add]
      _ = 1 + r i * u := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, hretain]
  simp_rw [pow_card_filter_eq_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => w i x * (if retain i x then 1 + u else 1))]
  simp_rw [hlocal]

/-- The common-retention specialization of the finite product identity. -/
theorem independent_retention_pgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool) (r u : ℝ)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) = r) :
    (∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
      (1 + u) ^ (Finset.univ.filter fun i => retain i (x i)).card) =
        (1 + r * u) ^ Fintype.card ι := by
  simpa using independent_retention_pgf_prod w retain (fun _ => r) u hw_sum hretain

/-- Any output count bounded by the surviving count satisfies the thinning
generating-function bound. No independence of the output count is required. -/
theorem independent_thinning_pgf_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (count : (∀ i, Ω i) → ℕ) (r u : ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) = r)
    (hu : 0 ≤ u)
    (hcount : ∀ x, count x ≤ (Finset.univ.filter fun i => retain i (x i)).card) :
    (∑ x : ∀ i, Ω i, (∏ i, w i (x i)) * (1 + u) ^ count x) ≤
      (1 + r * u) ^ Fintype.card ι := by
  classical
  rw [← independent_retention_pgf w retain r u hw_sum hretain]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_right₀ (by linarith) (hcount x)
  · exact Finset.prod_nonneg fun i _ => hw_nonneg i (x i)

/-- Coalescence by an arbitrary, sample-dependent parent map can only improve
the independent-thinning generating-function bound. -/
theorem independent_parent_pgf_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → ι → β) (r u : ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) = r)
    (hu : 0 ≤ u) :
    (∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
      (1 + u) ^ ((Finset.univ.filter fun i => retain i (x i)).image (parent x)).card) ≤
        (1 + r * u) ^ Fintype.card ι := by
  classical
  apply independent_thinning_pgf_le w retain _ r u hw_nonneg hw_sum hretain hu
  exact fun x => Finset.card_image_le

/-- Explicit Bernoulli retention of any finite active set, followed by any
parent map. Empty active sets and the endpoints `r = 0`, `r = 1` are included. -/
theorem bernoulli_parent_pgf_le {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset ι) (parent : (S → Bool) → S → β) (r u : ℝ)
    (hr_nonneg : 0 ≤ r) (hr_le_one : r ≤ 1) (hu : 0 ≤ u) :
    (∑ x : S → Bool, (∏ i, if x i then r else 1 - r) *
      (1 + u) ^ ((Finset.univ.filter fun i => x i).image (parent x)).card) ≤
        (1 + r * u) ^ S.card := by
  classical
  simpa using independent_parent_pgf_le (fun (_ : S) (b : Bool) => if b then r else 1 - r)
    (fun (_ : S) (b : Bool) => b) parent r u
    (by intro i b; cases b <;> simp <;> linarith)
    (by intro i; simp)
    (by intro i; simp) hu

/-- Iterate a generating-function recurrence simultaneously for all nonnegative
arguments. The initial bound gives exponent `m`, without enlarging it. -/
theorem pgf_iterate_le (F : ℕ → ℝ → ℝ) (r : ℝ) (m : ℕ)
    (hr : 0 ≤ r)
    (hzero : ∀ u, 0 ≤ u → F 0 u ≤ (1 + u) ^ m)
    (hstep : ∀ t u, 0 ≤ u → F (t + 1) u ≤ F t (r * u))
    (h : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    F h c ≤ (1 + c * r ^ h) ^ m := by
  induction h generalizing c with
  | zero => simpa using hzero c hc
  | succ h ih =>
    calc
      F (h + 1) c ≤ F h (r * c) := hstep h c hc
      _ ≤ (1 + (r * c) * r ^ h) ^ m := ih (r * c) (mul_nonneg hr hc)
      _ = (1 + c * r ^ (h + 1)) ^ m := by congr 2; rw [pow_succ]; ring

end SchurWeyl.BrickworkDesign
