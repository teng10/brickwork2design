/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Spin.SpinUpdate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

/-!
# Bipartite spin weights

Two perfect matchings give a degree-two spin interaction. A permutation specifies the second
matching; taking a cyclic permutation gives the ordinary periodic model.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

variable {J : Type*} [Fintype J]

/-- The positive Gibbs weight on two copies of a finite set.
Taking a cyclic permutation gives the ordinary periodic spin model. -/
def bipartiteSpinWeight (q : ℝ) (σ : J ≃ J)
    (x : Bool × J → Bool) : ℝ :=
  (∏ j, (if x (false, j) ^^ x (true, j) then q - 1 else q + 1)) *
    ∏ j, (if x (true, j) ^^ x (false, σ j) then q - 1 else q + 1)

/-- Every spin configuration has positive weight when `q > 1`. -/
theorem bipartiteSpinWeight_pos {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (x : Bool × J → Bool) :
    0 < bipartiteSpinWeight q σ x := by
  unfold bipartiteSpinWeight
  apply mul_pos <;> apply Finset.prod_pos <;> intro j _ <;>
    exact edge_weight_pos hq _

private theorem edge_weight_ratio {q : ℝ} (hq : 1 < q) (a b : Bool) :
    (if a then q - 1 else q + 1) ≤ ((q + 1) / (q - 1)) * (if b then q - 1 else q + 1) := by
  have hqm : 0 < q - 1 := sub_pos.mpr hq
  have hrat : 1 ≤ (q + 1) / (q - 1) := (le_div_iff₀ hqm).2 (by linarith)
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact le_mul_of_one_le_left (by linarith) hrat
  · rw [div_mul_cancel₀ _ (ne_of_gt hqm)]
  · have hpos : 0 ≤ q + 1 := by linarith
    exact le_trans (by linarith : q - 1 ≤ q + 1) (le_mul_of_one_le_left hpos hrat)
  · exact le_mul_of_one_le_left (le_of_lt hqm) hrat

private theorem prod_le_mul_prod_of_eq_off [DecidableEq J]
    (f g : J → ℝ) (hf : ∀ j, 0 ≤ f j)
    (k : ℝ) (i : J)
    (hi : f i ≤ k * g i) (heq : ∀ j, j ≠ i → f j = g j) :
    (∏ j, f j) ≤ k * ∏ j, g j := by
  calc
    (∏ j, f j) ≤ ∏ j, (if j = i then k else 1) * g j := by
      apply Finset.prod_le_prod₀
      · intro j _; exact hf j
      · intro j _
        by_cases hji : j = i
        · subst j; simpa using hi
        · simp [hji, heq j hji]
    _ = k * ∏ j, g j := by rw [Finset.prod_mul_distrib]; simp

/-- A single spin flip changes one factor in each matching, hence its odds ratio is bounded
by the square of the largest one-edge ratio. -/
theorem bipartiteSpinWeight_flip_le [DecidableEq J] {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (x : Bool × J → Bool) (i : Bool × J) :
    bipartiteSpinWeight q σ (Function.update x i (!(x i))) ≤
      ((q + 1) / (q - 1)) ^ 2 * bipartiteSpinWeight q σ x := by
  classical
  let y := Function.update x i (!(x i))
  let k : ℝ := (q + 1) / (q - 1)
  have hk : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hfirst :
      (∏ j, (if y (false, j) ^^ y (true, j) then q - 1 else q + 1)) ≤
        k * ∏ j, (if x (false, j) ^^ x (true, j) then q - 1 else q + 1) := by
    apply prod_le_mul_prod_of_eq_off _ _ (fun j => (edge_weight_pos hq _).le) k i.2
    · exact edge_weight_ratio hq _ _
    · intro j hji
      have hf : (false, j) ≠ i := fun h => hji (congrArg Prod.snd h)
      have ht : (true, j) ≠ i := fun h => hji (congrArg Prod.snd h)
      simp [y, hf, ht]
  have hsecond :
      (∏ j, (if y (true, j) ^^ y (false, σ j) then q - 1 else q + 1)) ≤
        k * ∏ j, (if x (true, j) ^^ x (false, σ j) then q - 1 else q + 1) := by
    rcases i with ⟨b, i⟩
    cases b
    · apply prod_le_mul_prod_of_eq_off _ _ (fun j => (edge_weight_pos hq _).le) k (σ.symm i)
      · exact edge_weight_ratio hq _ _
      · intro j hji
        have hjσ : σ j ≠ i := fun h => hji (by simpa using congrArg σ.symm h)
        simp [y, hjσ]
    · apply prod_le_mul_prod_of_eq_off _ _ (fun j => (edge_weight_pos hq _).le) k i
      · exact edge_weight_ratio hq _ _
      · intro j hji
        simp [y, hji]
  calc
    bipartiteSpinWeight q σ y ≤
        (k * ∏ j, (if x (false, j) ^^ x (true, j) then q - 1 else q + 1)) *
          (k * ∏ j, (if x (true, j) ^^ x (false, σ j) then q - 1 else q + 1)) := by
      exact mul_le_mul hfirst hsecond
        (Finset.prod_nonneg (fun j _ => (edge_weight_pos hq _).le))
        (mul_nonneg hk (Finset.prod_nonneg (fun j _ => (edge_weight_pos hq _).le)))
    _ = k ^ 2 * bipartiteSpinWeight q σ x := by unfold bipartiteSpinWeight; ring

/-- The normalized spin weight is strictly positive on every configuration. -/
theorem bipartiteSpinWeight_normalized_pos [DecidableEq J] {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (x : Bool × J → Bool) :
    0 < bipartiteSpinWeight q σ x / ∑ y, bipartiteSpinWeight q σ y := by
  apply div_pos (bipartiteSpinWeight_pos hq σ x)
  exact Finset.sum_pos (fun y _ => bipartiteSpinWeight_pos hq σ y) Finset.univ_nonempty

/-- Normalization of the finite Gibbs weight. -/
theorem sum_bipartiteSpinWeight_normalized [DecidableEq J] {q : ℝ} (hq : 1 < q) (σ : J ≃ J) :
    (∑ x, bipartiteSpinWeight q σ x / ∑ y, bipartiteSpinWeight q σ y) = 1 := by
  rw [← Finset.sum_div]
  apply div_self
  exact ne_of_gt <| Finset.sum_pos (fun y _ => bipartiteSpinWeight_pos hq σ y)
    Finset.univ_nonempty

/-- Normalization preserves the single-spin odds bound. -/
theorem bipartiteSpinWeight_normalized_flip_le [DecidableEq J]
    {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (x : Bool × J → Bool) (i : Bool × J) :
    bipartiteSpinWeight q σ (Function.update x i (!(x i))) /
        (∑ y, bipartiteSpinWeight q σ y) ≤
      ((q + 1) / (q - 1)) ^ 2 *
        (bipartiteSpinWeight q σ x / ∑ y, bipartiteSpinWeight q σ y) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right (bipartiteSpinWeight_flip_le hq σ x i)
  exact Finset.sum_nonneg (fun y _ => (bipartiteSpinWeight_pos hq σ y).le)

end SchurWeyl.BrickworkDesign
