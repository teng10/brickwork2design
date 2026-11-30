/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Spin.SpinStationary
import BrickworkDesign.Probability.PartialCopy
import Mathlib.Data.Fintype.Option

/-!
# Exact finite sampling of a spin layer

`none` refreshes a fair bit. The two `some` choices copy the two incident
neighbors. Choices at inactive sites are sampled and then integrated out.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- Refresh with probability `1 - ρ`, or select either neighbor with probability `ρ / 2`. -/
noncomputable def copyChoiceWeight (ρ : ℝ) : Option Bool → ℝ
  | none => 1 - ρ
  | some _ => ρ / 2

/-- The three copy/refresh choices have total weight one. -/
theorem sum_copyChoiceWeight (ρ : ℝ) : ∑ c, copyChoiceWeight ρ c = 1 := by
  simp [copyChoiceWeight]
  ring

/-- Copy choices have nonnegative weights for `ρ ∈ [0,1]`. -/
theorem copyChoiceWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (c : Option Bool) : 0 ≤ copyChoiceWeight ρ c := by
  cases c <;> simp only [copyChoiceWeight]
  · exact sub_nonneg.mpr hρ1
  · exact div_nonneg hρ (by norm_num)

/-- The total retention probability of the copy choices is exactly `ρ`. -/
theorem sum_copyChoiceWeight_retained (ρ : ℝ) :
    (∑ c, copyChoiceWeight ρ c * (if c.isSome then 1 else 0)) = ρ := by
  simp [copyChoiceWeight]
  ring

/-- Independent fair bits have normalized product weights on any finite coordinate set. -/
theorem sum_fairBitWeights {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ _fresh : I → Bool, ∏ _i : I, (1 / 2 : ℝ)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : I) (_ : Bool) => (1 / 2 : ℝ))]
  norm_num

private def sampleCopyBit (left right : Bool) (choice : Option Bool) (fresh : Bool) : Bool :=
  match choice with
  | none => fresh
  | some b => if b then right else left

/-- Sample one checkerboard layer from independent copy choices and fair fresh bits.
The two copy choices may name the same site. -/
def sampleSpinLayer {J : Type*} (σ : J ≃ J) (phase : Bool)
    (g : Bool × J → Option Bool) (fresh x : Bool × J → Bool) : Bool × J → Bool :=
  fun i => if i.1 = phase then
    sampleCopyBit (x (!phase, i.2))
      (if phase then x (false, σ i.2)
        else x (true, σ.symm i.2)) (g i) (fresh i)
    else x i

private theorem sampleCopyBit_law (ρ : ℝ) (left right b : Bool) :
    (∑ c, copyChoiceWeight ρ c * ∑ f : Bool,
      (1 / 2 : ℝ) * (if sampleCopyBit left right c f = b then 1 else 0)) =
      copyRefresh ρ left right b := by
  cases left <;> cases right <;> cases b <;>
    simp [copyChoiceWeight, sampleCopyBit, copyRefresh] <;> ring

private theorem function_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Bool) :
    (if x = y then (1 : ℝ) else 0) = ∏ i, if x i = y i then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun h' => h (funext h'))
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private theorem sum_product_sample {I A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] (w : I → A → ℝ) (v : I → B → ℝ)
    (F : I → A → B → Bool) (y : I → Bool) :
    (∑ g : I → A, (∏ i, w i (g i)) *
      ∑ f : I → B, (∏ i, v i (f i)) *
        (if (fun i => F i (g i) (f i)) = y then 1 else 0)) =
      ∏ i, ∑ a, w i a * ∑ b, v i b * (if F i a b = y i then 1 else 0) := by
  classical
  simp_rw [function_indicator]
  have hinner (g : I → A) :
      (∑ f : I → B, (∏ i, v i (f i)) * ∏ i, if F i (g i) (f i) = y i then 1 else 0) =
        ∏ i, ∑ b, v i b * (if F i (g i) b = y i then 1 else 0) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i b => v i b * (if F i (g i) b = y i then 1 else 0))).symm
  simp_rw [hinner, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a =>
    w i a * ∑ b, v i b * (if F i a b = y i then 1 else 0))).symm

/-- The finite copy/refresh sampler is exactly the stochastic spin layer.
This is an identity of full transition kernels, including inactive sites. -/
theorem sampleSpinLayer_law {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : ℝ) (σ : J ≃ J) (phase : Bool)
    (x y : Bool × J → Bool) :
    (∑ g : Bool × J → Option Bool, (∏ i, copyChoiceWeight ρ (g i)) *
      ∑ fresh : Bool × J → Bool, (∏ _i : Bool × J, (1 / 2 : ℝ)) *
        (if sampleSpinLayer σ phase g fresh x = y then 1 else 0)) =
      spinLayer ρ σ phase y x := by
  classical
  unfold sampleSpinLayer
  rw [sum_product_sample (fun _ => copyChoiceWeight ρ) (fun _ _ => (1 / 2 : ℝ))
    (fun (i : Bool × J) c f => if i.1 = phase then
      sampleCopyBit (x (!phase, i.2))
        (if phase then x (false, σ i.2)
          else x (true, σ.symm i.2)) c f else x i) y]
  apply Finset.prod_congr rfl
  intro i _
  change (∑ c, copyChoiceWeight ρ c * ∑ f : Bool, (1 / 2 : ℝ) *
      (if (if i.1 = phase then sampleCopyBit (x (!phase, i.2))
        (if phase then x (false, σ i.2)
          else x (true, σ.symm i.2)) c f else x i) = y i
        then 1 else 0)) = _
  by_cases hi : i.1 = phase
  · simp only [hi, ite_true]
    exact sampleCopyBit_law ρ _ _ _
  · by_cases hxy : x i = y i
    · simp [hi, hxy, eq_comm, copyChoiceWeight]
      ring
    · simp [hi, hxy, eq_comm, copyChoiceWeight]

/-- The concrete sampler is a partial copy map with the displayed parent.
Every selected parent is in the opposite checkerboard. -/
theorem sampleSpinLayer_eq_partialCopyStep {J : Type*} [Fintype J] [DecidableEq J]
    (σ : J ≃ J) (phase : Bool)
    (g : Bool × J → Option Bool) (fresh x : Bool × J → Bool) :
    sampleSpinLayer σ phase g fresh x =
      partialCopyStep (Finset.univ.filter fun i : Bool × J => i.1 = phase)
        (fun _ (c : Option Bool) => c.isSome)
        (fun g i => if g i = some true then
          (!phase, if phase then σ i.2 else σ.symm i.2) else (!phase, i.2))
        g fresh x := by
  funext i
  unfold sampleSpinLayer partialCopyStep copyStep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.1 = phase
  · simp only [hi, ite_true]
    cases hg : g i with
    | none => simp [sampleCopyBit]
    | some b => cases b <;> cases phase <;> simp [sampleCopyBit]
  · simp [hi]

end SchurWeyl.BrickworkDesign
