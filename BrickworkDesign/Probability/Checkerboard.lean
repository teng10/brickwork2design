/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Card

/-!
# Ancestors through one layer

Reverse ancestry keeps untouched coordinates and follows the chosen parents
of copied coordinates. Fresh bits contribute no input ancestors.
-/

namespace SchurWeyl.BrickworkDesign

/-- Reverse ancestry through a partial update: untouched coordinates persist,
while active coordinates survive, choose parents, and coalesce. -/
def layerAncestors {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (A : Finset I) (retain : ∀ i, Ω i → Bool)
    (parent : (∀ i, Ω i) → I → I) (x : ∀ i, Ω i) (S : Finset I) : Finset I :=
  (S \ A) ∪ ((S ∩ A).filter fun i => retain i (x i)).image (parent x)

end SchurWeyl.BrickworkDesign
