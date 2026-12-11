/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.CopyChoice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transition of one cumulative parity

A cumulative parity is replaced by a copy of either neighbor or a fresh fair bit.
For `0 ≤ ρ ≤ 1`, `neighborTransition` gives the resulting probabilities. Its formula
and normalization are defined for every real `ρ`.

At `ρ = 2q/(q^2+1)`, the transition is proportional to the product of the two
adjacent weights `q + 1` for equal bits and `q - 1` for different bits. This is the
conditional distribution used to prove stationarity of `π̂`. The neighbor values
may coincide, and no independence of those values is assumed.
-/

open scoped BigOperators

namespace SchurWeyl.BrickworkDesign

/-- For `0 ≤ ρ ≤ 1`, generate a fresh fair bit with probability `1 - ρ`, or copy
either neighbor with probability `ρ / 2` each. The formula is defined for every real `ρ`. -/
noncomputable def neighborTransition (ρ : ℝ) (left right b : Bool) : ℝ :=
  (1 - ρ) / 2 + (if b = left then ρ / 2 else 0) +
    (if b = right then ρ / 2 else 0)

/-- The paper's random update: choose a neighbor or a fresh branch, and independently
sample a fair bit `ξ`. On a copy branch the bit is ignored, including at a fixed boundary.
This algebraic identity holds for every real `ρ`; it is a probability law for `0 ≤ ρ ≤ 1`. -/
theorem neighborTransition_eq_sum_copyChoice (ρ : ℝ) (left right b : Bool) :
    neighborTransition ρ left right b =
      ∑ c : Option Bool, ∑ ξ : Bool,
        (copyChoiceWeight ρ c / 2) *
          (if (match c with | none => ξ | some false => left | some true => right) = b
            then 1 else 0) := by
  cases left <;> cases right <;> cases b <;>
    simp [neighborTransition, copyChoiceWeight] <;> ring

/-- Every choice of neighbor values gives total update weight one. -/
theorem sum_neighborTransition (ρ : ℝ) (left right : Bool) :
    ∑ b, neighborTransition ρ left right b = 1 := by
  cases left <;> cases right <;> simp [neighborTransition] <;> ring

/-- The transition weights are nonnegative when `ρ ∈ [0,1]`. -/
theorem neighborTransition_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (left right b : Bool) : 0 ≤ neighborTransition ρ left right b := by
  unfold neighborTransition
  exact add_nonneg
    (add_nonneg (div_nonneg (sub_nonneg.mpr hρ1) (by norm_num))
      (by split_ifs <;> positivity)) (by split_ifs <;> positivity)

/-- Positive edge weights for the regime relevant to the application. -/
theorem edge_weight_pos {q : ℝ} (hq : 1 < q) (b : Bool) :
    0 < (if b then q - 1 else q + 1) := by
  cases b <;> simp <;> linarith

/-- The transition equals the normalized product of the two adjacent weights. -/
theorem neighborTransition_eq_conditionalWeight {q : ℝ} (hq : 1 < q)
    (left right b : Bool) :
    neighborTransition (2 * q / (q ^ 2 + 1)) left right b =
      ((if left ^^ b then q - 1 else q + 1) * (if b ^^ right then q - 1 else q + 1)) /
        (∑ a : Bool,
          (if left ^^ a then q - 1 else q + 1) * (if a ^^ right then q - 1 else q + 1)) := by
  have hq2 : q ^ 2 + 1 ≠ 0 := ne_of_gt (by positivity)
  have hm : q - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hp : q + 1 ≠ 0 := ne_of_gt (by linarith)
  cases left <;> cases right <;> cases b <;>
    simp [neighborTransition] <;> field_simp <;> ring

/-- The local update satisfies detailed balance for the incident edge weight. -/
theorem neighborTransition_detailedBalance {q : ℝ} (hq : 1 < q)
    (left right b b' : Bool) :
    ((if left ^^ b then q - 1 else q + 1) * (if b ^^ right then q - 1 else q + 1)) *
        neighborTransition (2 * q / (q ^ 2 + 1)) left right b' =
      ((if left ^^ b' then q - 1 else q + 1) * (if b' ^^ right then q - 1 else q + 1)) *
        neighborTransition (2 * q / (q ^ 2 + 1)) left right b := by
  rw [neighborTransition_eq_conditionalWeight hq, neighborTransition_eq_conditionalWeight hq]
  ring

/-- Summing over the previous bit preserves the product of the adjacent weights. -/
theorem sum_localWeight_mul_neighborTransition {q : ℝ} (hq : 1 < q)
    (left right b' : Bool) :
    (∑ b : Bool, ((if left ^^ b then q - 1 else q + 1) * (if b ^^ right then q - 1 else q + 1)) *
      neighborTransition (2 * q / (q ^ 2 + 1)) left right b') =
      (if left ^^ b' then q - 1 else q + 1) * (if b' ^^ right then q - 1 else q + 1) := by
  simp_rw [neighborTransition_detailedBalance hq left right _ b', ← Finset.mul_sum,
    sum_neighborTransition, mul_one]

end SchurWeyl.BrickworkDesign
