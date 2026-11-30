/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Card

/-!
# Checkerboard ancestor counting

Untouched coordinates persist through a partial layer. When every active
coordinate points across a bipartition, the first reverse layer leaves exactly
the untouched half, and a layer applied to active coordinates only moves them
into the opposite half.
-/

namespace SchurWeyl.BrickworkDesign

/-- Reverse ancestry through a partial update: untouched coordinates persist,
while active coordinates survive, choose parents, and coalesce. -/
def layerAncestors {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S : Finset I) : Finset I :=
  (S \ A) ∪ ((S ∩ A).filter fun i => retain i (x i)).image (parent x)

private theorem layerAncestors_subset {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S B : Finset I)
    (hS : S \ A ⊆ B) (hparent : ∀ i ∈ A, parent x i ∈ B) :
    layerAncestors A retain parent x S ⊆ B := by
  refine Finset.union_subset hS fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact hparent i (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).2

/-- The first reverse layer leaves exactly its untouched coordinates. -/
theorem layerAncestors_univ {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i)
    (hparent : ∀ i ∈ A, parent x i ∈ Aᶜ) :
    layerAncestors A retain parent x Finset.univ = Aᶜ :=
  Finset.Subset.antisymm
    (layerAncestors_subset A retain parent x _ _ (Finset.Subset.refl _) hparent)
    Finset.subset_union_left

/-- A fully active set moves into the opposite half. -/
theorem layerAncestors_subset_compl {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S : Finset I)
    (hS : S ⊆ A) (hparent : ∀ i ∈ A, parent x i ∈ Aᶜ) :
    layerAncestors A retain parent x S ⊆ Aᶜ := by
  refine layerAncestors_subset A retain parent x S Aᶜ ?_ hparent
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hS]
  exact Finset.empty_subset _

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

end SchurWeyl.BrickworkDesign
