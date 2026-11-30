/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.Checkerboard

/-!
# Partial copy/refresh maps

A checkerboard layer retains the untouched coordinates exactly. Dependency through
an arbitrary list of partial updates is governed by the corresponding ancestry fold.
-/

namespace SchurWeyl.BrickworkDesign

/-- Apply a copy/refresh graph only to the active coordinates. An active
coordinate copies its parent when its sample is retained and takes its fresh bit
otherwise; inactive coordinates keep their input. -/
def partialCopyStep {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I)
    (g : ∀ i, Ω i) (fresh input : I → Bool) : I → Bool :=
  fun i => if i ∈ A then (if retain i (g i) then input (parent g i) else fresh i)
    else input i

/-- Partial updates depend on active parents and the untouched coordinates. -/
theorem partialCopyStep_eqOn {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A S : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I)
    (g : ∀ i, Ω i) (fresh input input' : I → Bool)
    (hinput : ∀ i ∈ layerAncestors A retain parent g S, input i = input' i) :
    ∀ i ∈ S, partialCopyStep A retain parent g fresh input i =
      partialCopyStep A retain parent g fresh input' i := by
  intro i hi
  dsimp [partialCopyStep]
  by_cases hA : i ∈ A
  · simp only [hA, ↓reduceIte]
    split_ifs with hr
    · rw [hinput (parent g i)]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hi, hA⟩, hr⟩, rfl⟩)
    · rfl
  · simp only [hA, ↓reduceIte]
    exact hinput i (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hA⟩))

/-- A chronological evaluation of partial maps depends exactly on the coordinates
retained by the reverse ancestry fold. The list is indexed from output to input. -/
theorem partialCopy_fold_eqOn {I T : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : T → Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : T → (∀ i, Ω i) → I → I)
    (g : T → ∀ i, Ω i) (fresh : T → I → Bool) (l : List T)
    (S : Finset I) (input input' : I → Bool)
    (hinput : ∀ i ∈ l.foldl (fun S t => layerAncestors (A t) retain (parent t) (g t) S) S,
      input i = input' i) :
    ∀ i ∈ S,
      l.foldr (fun t z => partialCopyStep (A t) retain (parent t) (g t) (fresh t) z)
        input i =
      l.foldr (fun t z => partialCopyStep (A t) retain (parent t) (g t) (fresh t) z)
        input' i := by
  induction l generalizing S with
  | nil => exact hinput
  | cons t l ih =>
    exact partialCopyStep_eqOn (A t) S retain (parent t) (g t) (fresh t)
      _ _ (ih _ hinput)

end SchurWeyl.BrickworkDesign
