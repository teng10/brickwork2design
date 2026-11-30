/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Spin.SpinWeight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Checkerboard spin stationarity

The permutation describes a union of two perfect matchings, including an
ordinary periodic cycle with one or more sites per checkerboard.
The kernel updates one side independently while retaining the other side.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

variable {J : Type*} [Fintype J]

private def rightNeighbor (σ : J ≃ J) (phase : Bool)
    (x : Bool × J → Bool) (j : J) : Bool :=
  if phase then x (false, σ j)
  else x (true, σ.symm j)

/-- The checkerboard update, in output-row/input-column order. Sites in `phase`
copy one of their two neighbors or refresh; the opposite side is fixed.
The second matching uses `σ`. -/
noncomputable def spinLayer (ρ : ℝ) (σ : J ≃ J)
    (phase : Bool) : Matrix (Bool × J → Bool) (Bool × J → Bool) ℝ :=
  Matrix.of fun y x => ∏ i : Bool × J, if i.1 = phase then
    copyRefresh ρ (x (!phase, i.2)) (rightNeighbor σ phase x i.2) (y i)
    else if y i = x i then 1 else 0

/-- Each checkerboard spin layer has unit column sums. -/
theorem sum_spinLayer [DecidableEq J] (ρ : ℝ) (σ : J ≃ J)
    (phase : Bool) (x : Bool × J → Bool) :
    ∑ y, spinLayer ρ σ phase y x = 1 := by
  classical
  unfold spinLayer
  simp only [Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (i : Bool × J) (b : Bool) => if i.1 = phase then
    copyRefresh ρ (x (!phase, i.2)) (rightNeighbor σ phase x i.2) b
    else if b = x i then 1 else 0)]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i.1 = phase
  · simp only [hi, ite_true]
    exact sum_copyRefresh _ _ _
  · simp [hi]

/-- A checkerboard layer has nonnegative entries when the retention probability
belongs to `[0,1]`. -/
theorem spinLayer_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (σ : J ≃ J) (phase : Bool) (y x : Bool × J → Bool) :
    0 ≤ spinLayer ρ σ phase y x := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact copyRefresh_nonneg hρ hρ1 _ _ _
  · exact zero_le_one
  · exact le_rfl

private theorem spinLayer_factor (ρ : ℝ) (σ : J ≃ J)
    (phase : Bool) (y x : Bool × J → Bool) :
    spinLayer ρ σ phase y x =
      (∏ j, copyRefresh ρ (x (!phase, j)) (rightNeighbor σ phase x j)
        (y (phase, j))) * (∏ j, if y (!phase, j) = x (!phase, j) then 1 else 0) := by
  cases phase <;> simp [spinLayer, Fintype.prod_prod_type, mul_comm]

private theorem spinWeight_factor (q : ℝ) (σ : J ≃ J)
    (phase : Bool) (x : Bool × J → Bool) :
    bipartiteSpinWeight q σ x =
      ∏ j, (if x (!phase, j) ^^ x (phase, j) then q - 1 else q + 1) *
        (if x (phase, j) ^^ rightNeighbor σ phase x j then q - 1 else q + 1) := by
  cases phase
  · simp only [Bool.not_false, rightNeighbor, Bool.false_eq_true, ↓reduceIte]
    rw [bipartiteSpinWeight, Finset.prod_mul_distrib]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      rw [Bool.xor_comm]
    · rw [← Equiv.prod_comp σ (fun j =>
        (if x (false, j) ^^ (x (true, σ.symm j)) then q - 1 else q + 1))]
      apply Finset.prod_congr rfl
      intro j _
      simp only [Equiv.symm_apply_apply]
      rw [Bool.xor_comm (x (false, σ j))]
  · simp only [Bool.not_true, rightNeighbor, ↓reduceIte]
    rw [bipartiteSpinWeight, Finset.prod_mul_distrib]

/-- Each checkerboard layer satisfies detailed balance for the spin law.
Both checkerboards and coincident neighbors are included. -/
theorem spinLayer_detailedBalance {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (phase : Bool) (y x : Bool × J → Bool) :
    bipartiteSpinWeight q σ x * spinLayer (2 * q / (q ^ 2 + 1)) σ phase y x =
      bipartiteSpinWeight q σ y * spinLayer (2 * q / (q ^ 2 + 1)) σ phase x y := by
  classical
  rw [spinLayer_factor, spinLayer_factor]
  by_cases hfixed : ∀ j, y (!phase, j) = x (!phase, j)
  · have hright (j : J) : rightNeighbor σ phase y j = rightNeighbor σ phase x j := by
      cases phase <;> simp_all [rightNeighbor]
    simp only [hfixed, ↓reduceIte, Finset.prod_const_one, mul_one]
    rw [spinWeight_factor q σ phase x, spinWeight_factor q σ phase y,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [hfixed, hright]
    exact copyRefresh_detailedBalance hq _ _ _ _
  · obtain ⟨j, hj⟩ := not_forall.mp hfixed
    have hprod : (∏ j, if y (!phase, j) = x (!phase, j) then (1 : ℝ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
    have hprod' : (∏ j, if x (!phase, j) = y (!phase, j) then (1 : ℝ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [Ne.symm hj]
    simp [hprod, hprod']

/-- The unnormalized Gibbs weight is stationary under either checkerboard layer. -/
theorem sum_spinLayer_mul_weight [DecidableEq J] {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (phase : Bool) (y : Bool × J → Bool) :
    (∑ x, spinLayer (2 * q / (q ^ 2 + 1)) σ phase y x *
      bipartiteSpinWeight q σ x) = bipartiteSpinWeight q σ y := by
  calc
    _ = ∑ x, bipartiteSpinWeight q σ y *
        spinLayer (2 * q / (q ^ 2 + 1)) σ phase x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_comm, spinLayer_detailedBalance hq]
    _ = _ := by rw [← Finset.mul_sum, sum_spinLayer, mul_one]

/-- The application parameter gives a stochastic matrix in Mathlib's existing API. -/
theorem spinLayer_mem_colStochastic [DecidableEq J] {q : ℝ} (hq : 1 < q)
    (σ : J ≃ J) (phase : Bool) :
    spinLayer (2 * q / (q ^ 2 + 1)) σ phase ∈
      Matrix.colStochastic ℝ (Bool × J → Bool) := by
  have hden : 0 < q ^ 2 + 1 := by positivity
  have hr : 0 ≤ 2 * q / (q ^ 2 + 1) := div_nonneg (by linarith) hden.le
  have hr1 : 2 * q / (q ^ 2 + 1) ≤ 1 := by
    apply (div_le_one hden).2
    nlinarith [sq_nonneg (q - 1)]
  exact Matrix.mem_colStochastic_iff_sum.mpr
    ⟨spinLayer_nonneg hr hr1 σ phase, sum_spinLayer _ σ phase⟩

/-- Normalizing the positive spin weight gives a stationary probability law. -/
theorem spinLayer_stationary [DecidableEq J] {q : ℝ} (hq : 1 < q) (σ : J ≃ J)
    (phase : Bool) (y : Bool × J → Bool) :
    (∑ x, spinLayer (2 * q / (q ^ 2 + 1)) σ phase y x *
      (bipartiteSpinWeight q σ x / ∑ z, bipartiteSpinWeight q σ z)) =
      bipartiteSpinWeight q σ y / ∑ z, bipartiteSpinWeight q σ z := by
  simp_rw [← mul_div_assoc, ← Finset.sum_div, sum_spinLayer_mul_weight hq]

end SchurWeyl.BrickworkDesign
