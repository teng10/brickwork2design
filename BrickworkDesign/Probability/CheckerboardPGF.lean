/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.Checkerboard
import BrickworkDesign.Probability.Thinning
import Mathlib.Algebra.BigOperators.Fin

/-!
# Generating function for a complete checkerboard ancestor graph

The graph contains `h+1` independently sampled partial layers. Its first reverse
layer leaves the untouched half exactly. Each remaining layer acts on active
coordinates only, so it thins them independently before they choose parents.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- One reverse layer acting on active coordinates only. Each site retains its
ancestry with probability at most `r`; parents may depend on the whole sample and
may collide. Samples at inactive coordinates are integrated out. -/
theorem layerAncestors_pgf_le {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (S : Finset I) (r u : ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_sum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) ≤ r)
    (hu : 0 ≤ u) (hS : S ⊆ A) :
    (∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
      (1 + u) ^ (layerAncestors A retain parent x S).card) ≤ (1 + r * u) ^ S.card := by
  classical
  let active : ∀ i, Ω i → Bool := fun i x => if i ∈ S then retain i x else false
  let ρ : I → ℝ := fun i => ∑ x, w i x * (if active i x then 1 else 0)
  have hρ (i : I) : 0 ≤ ρ i :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw_nonneg i x) (by split_ifs <;> norm_num)
  have hcard (x : ∀ i, Ω i) : (layerAncestors A retain parent x S).card ≤
      (Finset.univ.filter fun i => active i (x i)).card := by
    have hfilter :
        (Finset.univ.filter fun i => active i (x i)) = S.filter fun i => retain i (x i) := by
      ext i
      simp [active]
    rw [hfilter, layerAncestors, Finset.sdiff_eq_empty_iff_subset.mpr hS,
      Finset.inter_eq_left.mpr hS, Finset.empty_union]
    exact Finset.card_image_le
  calc
    _ ≤ ∑ x : ∀ i, Ω i, (∏ i, w i (x i)) *
        (1 + u) ^ (Finset.univ.filter fun i => active i (x i)).card := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_right₀ (by linarith) (hcard x)
      · exact Finset.prod_nonneg fun i _ => hw_nonneg i (x i)
    _ = ∏ i, (1 + ρ i * u) :=
      independent_retention_pgf_prod w active ρ u hw_sum fun _ => rfl
    _ ≤ ∏ i, if i ∈ S then 1 + r * u else 1 := by
      apply Finset.prod_le_prod₀
      · intro i _
        have := mul_nonneg (hρ i) hu
        linarith
      · intro i _
        by_cases hi : i ∈ S
        · have hρr : ρ i ≤ r := by simpa only [ρ, active, hi, ↓reduceIte] using hretain i
          simpa only [hi, ↓reduceIte, add_le_add_iff_left] using
            mul_le_mul_of_nonneg_right hρr hu
        · simp [ρ, active, hi]
    _ = (1 + r * u) ^ S.card := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Split off the first of `h + 1` independent samples. -/
private theorem sum_cons {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (h : ℕ) (F : (Fin (h + 1) → ∀ i, Ω i) → ℝ) :
    (∑ g : Fin (h + 1) → ∀ i, Ω i, (∏ t, ∏ i, w i (g t i)) * F g) =
      ∑ a : ∀ i, Ω i, (∏ i, w i (a i)) *
        ∑ g : Fin h → ∀ i, Ω i, (∏ t, ∏ i, w i (g t i)) * F (Fin.cons a g) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (h + 1) => ∀ i, Ω i),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.mul_sum, mul_assoc]
  rfl

/-- After the first reverse layer, every layer acts on active coordinates only, so
each surviving coordinate contributes a factor `1 + c r` per layer. -/
private theorem layerAncestors_foldl_pgf_le {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool) (r c : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hwsum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) ≤ r)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (h : ℕ)
    (A : ℕ → Finset I) (parent : ℕ → (∀ i, Ω i) → I → I)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hparent : ∀ t x i, i ∈ A t → parent t x i ∈ (A t)ᶜ)
    (S : Finset I) (hS : S ⊆ A 0) :
    (∑ g : Fin h → ∀ i, Ω i, (∏ t, ∏ i, w i (g t i)) *
      (1 + c) ^ ((List.ofFn fun t : Fin h =>
        layerAncestors (A t) retain (parent t) (g t)).foldl
          (fun S f => f S) S).card) ≤ (1 + c * r ^ h) ^ S.card := by
  induction h generalizing A parent S with
  | zero => simp
  | succ h ih =>
    rw [sum_cons]
    simp only [List.ofFn_succ, List.foldl_cons, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      Fin.val_succ]
    calc
      _ ≤ ∑ a : ∀ i, Ω i, (∏ i, w i (a i)) *
          (1 + c * r ^ h) ^ (layerAncestors (A 0) retain (parent 0) a S).card := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun i _ => hw i (a i))
        refine ih (fun t => A (t + 1)) (fun t => parent (t + 1)) (fun t => halt (t + 1))
          (fun t => hparent (t + 1)) _ ?_
        rw [halt 0]
        exact layerAncestors_subset_compl (A 0) retain (parent 0) a S hS (hparent 0 a)
      _ ≤ (1 + r * (c * r ^ h)) ^ S.card :=
        layerAncestors_pgf_le w (A 0) retain (parent 0) S r _ hw hwsum hretain
          (mul_nonneg hc (pow_nonneg hr h)) hS
      _ = (1 + c * r ^ (h + 1)) ^ S.card := by ring

/-- The actual partial-layer ancestor graph has the stronger exponent `m`, the
size of the untouched half after its first reverse layer. -/
theorem checkerboard_ancestors_pgf_le
    {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (A : ℕ → Finset I) (parent : ℕ → (∀ i, Ω i) → I → I)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hparent : ∀ t x i, i ∈ A t → parent t x i ∈ (A t)ᶜ)
    (m : ℕ) (hcard : (A 0)ᶜ.card = m) (r : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hwsum : ∀ i, ∑ x, w i x = 1)
    (hretain : ∀ i, ∑ x, w i x * (if retain i x then 1 else 0) ≤ r)
    (hr : 0 ≤ r) (h : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ g : Fin (h + 1) → ∀ i, Ω i, (∏ t, ∏ i, w i (g t i)) *
      (1 + c) ^ ((List.ofFn fun t : Fin (h + 1) =>
        layerAncestors (A t) retain (parent t) (g t)).foldl
          (fun S f => f S) Finset.univ).card) ≤ (1 + c * r ^ h) ^ m := by
  have hfirst : (∑ a : ∀ i, Ω i, ∏ i, w i (a i)) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hwsum]
  rw [sum_cons]
  simp only [List.ofFn_succ, List.foldl_cons, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ]
  calc
    _ ≤ ∑ a : ∀ i, Ω i, (∏ i, w i (a i)) * (1 + c * r ^ h) ^ m := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun i _ => hw i (a i))
      rw [layerAncestors_univ (A 0) retain (parent 0) a (hparent 0 a), ← hcard]
      exact layerAncestors_foldl_pgf_le w retain r c hw hwsum hretain hr hc h
        (fun t => A (t + 1)) (fun t => parent (t + 1)) (fun t => halt (t + 1))
        (fun t => hparent (t + 1)) _ (halt 0).ge
    _ = (1 + c * r ^ h) ^ m := by rw [← Finset.sum_mul, hfirst, one_mul]

end SchurWeyl.BrickworkDesign
