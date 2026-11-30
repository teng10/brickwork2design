/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.Ancestors
import Mathlib.Data.List.OfFn

/-!
# Checkerboard ancestor counting

Untouched coordinates persist through a partial layer. When every active
coordinate points across a bipartition, the first reverse layer leaves exactly
the untouched half. Alternation makes every subsequent ancestor fully active.
-/

namespace SchurWeyl.BrickworkDesign

/-- Reverse ancestry through a partial update: untouched coordinates persist,
while active coordinates survive, choose parents, and coalesce. -/
def layerAncestors {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S : Finset I) : Finset I :=
  (S \ A) ∪ ancestorStep retain parent x (S ∩ A)

private theorem ancestorStep_subset_of_parent {I : Type*} [DecidableEq I]
    {Ω : I → Type*} (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S B : Finset I)
    (hparent : ∀ i ∈ S, parent x i ∈ B) :
    ancestorStep retain parent x S ⊆ B := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact hparent i (Finset.mem_filter.mp hi).1

/-- A fully active ancestor set undergoes precisely one thinning step. -/
theorem layerAncestors_of_subset {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S : Finset I)
    (hS : S ⊆ A) :
    layerAncestors A retain parent x S = ancestorStep retain parent x S := by
  simp [layerAncestors, Finset.sdiff_eq_empty_iff_subset.mpr hS,
    Finset.inter_eq_left.mpr hS]

/-- The first reverse layer leaves exactly its untouched coordinates. -/
theorem layerAncestors_univ {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i)
    (hparent : ∀ i ∈ A, parent x i ∈ Aᶜ) :
    layerAncestors A retain parent x Finset.univ = Aᶜ := by
  simp only [layerAncestors, Finset.univ_inter]
  exact Finset.union_eq_left.mpr (ancestorStep_subset_of_parent retain parent x A Aᶜ hparent)

/-- A fully active set moves into the opposite half. -/
theorem layerAncestors_subset_compl {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S : Finset I)
    (hS : S ⊆ A) (hparent : ∀ i ∈ A, parent x i ∈ Aᶜ) :
    layerAncestors A retain parent x S ⊆ Aᶜ := by
  rw [layerAncestors_of_subset A retain parent x S hS]
  exact ancestorStep_subset_of_parent retain parent x S Aᶜ fun i hi => hparent i (hS hi)

/-- In a register of size `2*m`, a matching half of size `m` leaves exactly `m`
ancestors after the first reverse layer, for every sample. -/
theorem layerAncestors_univ_card {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (m : ℕ)
    (hI : Fintype.card I = 2 * m) (hA : A.card = m)
    (hparent : ∀ i ∈ A, parent x i ∈ Aᶜ) :
    (layerAncestors A retain parent x Finset.univ).card = m := by
  rw [layerAncestors_univ A retain parent x hparent, Finset.card_compl, hI, hA]
  omega

/-- The active-set invariant for successive fully active rounds. -/
theorem ancestors_subset_active {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : ℕ → Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : ℕ → (∀ i, Ω i) → I → I) (S : Finset I)
    (hS : S ⊆ A 0)
    (hparent : ∀ t x i, i ∈ A t → parent t x i ∈ A (t + 1))
    (h : ℕ) (x : Fin h → ∀ i, Ω i) :
    ancestors retain parent S h x ⊆ A h := by
  induction h with
  | zero => exact hS
  | succ h ih =>
    apply ancestorStep_subset_of_parent
    intro i hi
    exact hparent h _ i (ih (fun t => x t.castSucc) hi)

/-- The actual fold of partial-layer ancestry steps equals the fully active
ancestor recursion whenever the active-set invariant is respected. -/
theorem layerAncestors_fold_eq {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : ℕ → Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : ℕ → (∀ i, Ω i) → I → I) (S : Finset I)
    (hS : S ⊆ A 0)
    (hparent : ∀ t x i, i ∈ A t → parent t x i ∈ A (t + 1))
    (h : ℕ) (x : Fin h → ∀ i, Ω i) :
    (List.ofFn fun t : Fin h => layerAncestors (A t) retain (parent t) (x t)).foldl
      (fun T f => f T) S = ancestors retain parent S h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    change layerAncestors (A h) retain (parent h) (x (Fin.last h))
      ((List.ofFn fun t : Fin h => layerAncestors (A t) retain (parent t)
        (x t.castSucc)).foldl (fun T f => f T) S) = _
    rw [ih]
    exact layerAncestors_of_subset _ _ _ _ _
      (ancestors_subset_active A retain parent S hS hparent h (fun t => x t.castSucc))

/-- After the first reverse layer, an alternating schedule has exactly `h`
fully active thinning rounds. The first sample has no effect on the ancestor set. -/
theorem checkerboard_ancestors_eq {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} (A : ℕ → Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : ℕ → (∀ i, Ω i) → I → I)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hparent : ∀ t x i, i ∈ A t → parent t x i ∈ (A t)ᶜ)
    (x₀ : ∀ i, Ω i) (h : ℕ) (x : Fin h → ∀ i, Ω i) :
    (List.ofFn fun t : Fin h =>
      layerAncestors (A (t + 1)) retain (parent (t + 1)) (x t)).foldl
        (fun T f => f T) (layerAncestors (A 0) retain (parent 0) x₀ Finset.univ) =
      ancestors retain (fun t => parent (t + 1)) (A 0)ᶜ h x := by
  rw [layerAncestors_univ (A 0) retain (parent 0) x₀ (hparent 0 x₀)]
  apply layerAncestors_fold_eq (fun t => A (t + 1)) retain (fun t => parent (t + 1))
  · rw [halt 0]
  · intro t z i hi
    rw [halt (t + 1)]
    exact hparent (t + 1) z i hi

end SchurWeyl.BrickworkDesign
