/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Bounds for Boolean marginals

A uniform bound on single-coordinate odds bounds every point mass and every restriction
marginal. The statements use finite real weights directly.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem replace_weight_le
    (w : (ι → Bool) → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, w (Function.update x i (!(x i))) ≤ c * w x)
    (x z : ι → Bool) (s : Finset ι) :
    w (fun i => if i ∈ s then x i else z i) ≤
      w z * ∏ i ∈ s, (if x i = z i then 1 else c) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let y : ι → Bool := fun j => if j ∈ s then x j else z j
    have hyi : y i = z i := by simp [y, hi]
    have heq : (fun j => if j ∈ insert i s then x j else z j) =
        Function.update y i (x i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [y, hj]
    rw [heq, Finset.prod_insert hi]
    by_cases hx : x i = z i
    · simp only [hx, ↓reduceIte, one_mul]
      rw [← hyi, Function.update_eq_self]
      exact ih
    · have hnot : x i = !(y i) := by
        rw [hyi]
        cases hxi : x i <;> cases hzi : z i <;> simp_all
      rw [ite_eq_right hx, hnot]
      calc
        w (Function.update y i (!(y i))) ≤ c * w y := hflip y i
        _ ≤ c * (w z * ∏ j ∈ s, if x j = z j then 1 else c) :=
          mul_le_mul_of_nonneg_left ih hc
        _ = w z * (c * ∏ j ∈ s, if x j = z j then 1 else c) := by ring

/-- Single-coordinate flip odds control the total weight relative to any Boolean pattern. -/
theorem sum_le_mul_pow_of_boolean_flip
    (w : (ι → Bool) → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, w (Function.update x i (!(x i))) ≤ c * w x)
    (z : ι → Bool) :
    (∑ x, w x) ≤ w z * (1 + c) ^ Fintype.card ι := by
  calc
    (∑ x, w x) ≤ ∑ x : ι → Bool, w z * ∏ i, (if x i = z i then 1 else c) := by
      apply Finset.sum_le_sum
      intro x _
      simpa using replace_weight_le w c hc hflip x z Finset.univ
    _ = w z * ∏ i, (∑ b : Bool, if b = z i then 1 else c) := by
      rw [← Finset.mul_sum, Fintype.prod_sum]
    _ = w z * (1 + c) ^ Fintype.card ι := by
      congr 1
      have hsum (i : ι) : (∑ b : Bool, if b = z i then (1 : ℝ) else c) = 1 + c := by
        cases z i <;> simp [add_comm]
      simp_rw [hsum]
      simp

/-- A normalized Boolean weight with bounded flip odds has a uniformly bounded inverse
point mass. Positivity is a conclusion, not an additional assumption. -/
theorem inv_le_pow_of_boolean_flip
    (w : (ι → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, w (Function.update x i (!(x i))) ≤ c * w x)
    (z : ι → Bool) :
    1 / w z ≤ (1 + c) ^ Fintype.card ι := by
  have h := sum_le_mul_pow_of_boolean_flip w c hc hflip z
  rw [hsum] at h
  have hp : 0 < w z := by
    by_contra hn
    have hz : w z = 0 := le_antisymm (le_of_not_gt hn) (hw z)
    norm_num [hz] at h
  exact (div_le_iff₀ hp).2 (by simpa [mul_comm] using h)

omit [Fintype ι] in
private theorem boolean_flip_involutive (i : ι) :
    Function.Involutive (fun x : ι → Bool => Function.update x i (!(x i))) := by
  intro x
  funext j
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

omit [Fintype ι] in
private theorem restrict_flip (s : Finset ι) (x : ι → Bool) (i : s) :
    (fun j : s => (Function.update x i.val (!(x i.val))) j.val) =
      Function.update (fun j : s => x j.val) i (!(x i.val)) := by
  funext j
  by_cases hji : j = i
  · subst j; simp
  · have hval : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    simp [hji, hval]

/-- Every restriction marginal of a strictly positive Boolean weight is positive. -/
theorem boolean_marginal_pos
    (w : (ι → Bool) → ℝ) (hw : ∀ x, 0 < w x)
    (s : Finset ι) (z : s → Bool) :
    0 < ∑ x, if (fun i : s => x i.val) = z then w x else 0 := by
  classical
  apply Finset.sum_pos'
  · intro x _
    split_ifs
    · exact (hw x).le
    · exact le_rfl
  · let x : ι → Bool := fun i => if h : i ∈ s then z ⟨i, h⟩ else false
    refine ⟨x, Finset.mem_univ _, ?_⟩
    have hx : (fun i : s => x i.val) = z := by funext i; simp [x]
    simpa [hx] using hw x

/-- Restricting a Boolean probability weight to any finite set of coordinates preserves the
inverse-mass bound. Only the odds of flips in the retained coordinates are needed. -/
theorem inv_boolean_marginal_le
    (w : (ι → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (s : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (hflip : ∀ x i, i ∈ s → w (Function.update x i (!(x i))) ≤ c * w x)
    (z : s → Bool) :
    1 / (∑ x, if (fun i : s => x i.val) = z then w x else 0) ≤
      (1 + c) ^ s.card := by
  classical
  let v : (s → Bool) → ℝ := fun a =>
    ∑ x, if (fun i : s => x i.val) = a then w x else 0
  have hv (a : s → Bool) : 0 ≤ v a := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs <;> simp_all
  have hvsum : ∑ a, v a = 1 := by
    dsimp [v]
    rw [Finset.sum_comm]
    simpa using hsum
  have hvflip (a : s → Bool) (i : s) :
      v (Function.update a i (!(a i))) ≤ c * v a := by
    let flip : (ι → Bool) → (ι → Bool) := fun x => Function.update x i.val (!(x i.val))
    have hbij : Function.Bijective flip := (boolean_flip_involutive i.val).bijective
    have hres (x : ι → Bool) :
        (fun j : s => (flip x) j.val) = Function.update a i (!(a i)) ↔
          (fun j : s => x j.val) = a := by
      dsimp [flip]
      rw [restrict_flip]
      exact (boolean_flip_involutive i).injective.eq_iff
    change (∑ x, if (fun j : s => x j.val) = Function.update a i (!(a i)) then w x else 0) ≤ _
    rw [← hbij.sum_comp (fun x => if (fun j : s => x j.val) =
      Function.update a i (!(a i)) then w x else 0)]
    dsimp [v]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    simp only [hres]
    by_cases hx : (fun j : s => x j.val) = a
    · simp only [hx, ↓reduceIte]
      exact hflip x i.val i.property
    · simp [hx]
  simpa [v] using inv_le_pow_of_boolean_flip v hv hvsum c hc hvflip z

end SchurWeyl.BrickworkDesign
