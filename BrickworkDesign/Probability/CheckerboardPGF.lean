/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.Checkerboard

/-!
# Generating function for a complete checkerboard ancestor graph

The graph contains `h+1` independently sampled partial layers. Its first reverse
layer leaves the untouched half exactly; the remaining `h` layers thin that half.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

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
  classical
  have hfirst : (∑ a : ∀ i, Ω i, ∏ i, w i (a i)) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hwsum]
  have hbound := ancestors_pgf_le w retain (fun t => parent (t + 1)) (A 0)ᶜ r
    hw hwsum hretain hr h c hc
  rw [hcard] at hbound
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (h + 1) => ∀ i, Ω i)),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_succ, List.foldl_cons, Fin.val_zero, Fin.val_succ]
  simp_rw [checkerboard_ancestors_eq A retain parent halt hparent]
  calc
    _ = ∑ a : ∀ i, Ω i, (∏ i, w i (a i)) *
        (∑ g : Fin h → ∀ i, Ω i, (∏ t, ∏ i, w i (g t i)) *
          (1 + c) ^ (ancestors retain (fun t => parent (t + 1)) (A 0)ᶜ h g).card) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ ≤ ∑ a : ∀ i, Ω i, (∏ i, w i (a i)) * (1 + c * r ^ h) ^ m := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left hbound (Finset.prod_nonneg fun i _ => hw i (a i))
    _ = (1 + c * r ^ h) ^ m := by rw [← Finset.sum_mul, hfirst, one_mul]

end SchurWeyl.BrickworkDesign
