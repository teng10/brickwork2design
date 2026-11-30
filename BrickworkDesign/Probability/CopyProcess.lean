/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.Ancestors

/-!
# Copy/refresh maps and their surviving ancestors

Graphs are indexed backwards from the output: round zero is the last update.
A retained site copies its parent; all other sites use fresh bits. No assumption on the fresh bits is needed for the dependency proof.
-/

namespace SchurWeyl.BrickworkDesign

/-- Evaluate one fixed copy/refresh graph and one choice of fresh bits. -/
def copyStep {I : Type*} {Ω : I → Type*}
    (retain : ∀ i, Ω i → Bool) (parent : (∀ i, Ω i) → I → I)
    (g : ∀ i, Ω i) (fresh input : I → Bool) : I → Bool :=
  fun i => if retain i (g i) then input (parent g i) else fresh i

/-- Evaluate a finite graph in chronological order. The graph's index is reverse
chronological, as in `ancestors`; this is why the newest ancestor round acts first. -/
def copyProcess {I : Type*} {Ω : I → Type*}
    (retain : ∀ i, Ω i → Bool) (parent : ℕ → (∀ i, Ω i) → I → I) :
    (h : ℕ) → (Fin h → ∀ i, Ω i) → (Fin h → I → Bool) → (I → Bool) → I → Bool
  | 0, _, _, input => input
  | h + 1, g, fresh, input =>
      copyProcess retain parent h (fun t => g t.castSucc) (fun t => fresh t.castSucc)
        (copyStep retain (parent h) (g (Fin.last h)) (fresh (Fin.last h)) input)

/-- The output on `S` depends on the initial spins only through its distinct
surviving ancestors. Collisions and arbitrary fresh bits are included. -/
theorem copyProcess_eqOn_ancestors {I : Type*} [DecidableEq I] {Ω : I → Type*}
    (retain : ∀ i, Ω i → Bool) (parent : ℕ → (∀ i, Ω i) → I → I)
    (S : Finset I) (h : ℕ) (g : Fin h → ∀ i, Ω i) (fresh : Fin h → I → Bool)
    (input input' : I → Bool)
    (hinput : ∀ i ∈ ancestors retain parent S h g, input i = input' i) :
    ∀ i ∈ S, copyProcess retain parent h g fresh input i =
      copyProcess retain parent h g fresh input' i := by
  induction h generalizing input input' with
  | zero => exact hinput
  | succ h ih =>
    apply ih
    intro i hi
    dsimp [copyStep]
    split_ifs with hr
    · rw [hinput (parent h (g (Fin.last h)) i)]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hr⟩, rfl⟩
    · rfl

/-- Extending the ancestor restriction by arbitrary default spins reconstructs the
same full output. Thus a graph-conditioned channel really factors through this restriction. -/
theorem copyProcess_restrict {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    (retain : ∀ i, Ω i → Bool) (parent : ℕ → (∀ i, Ω i) → I → I)
    (h : ℕ) (g : Fin h → ∀ i, Ω i) (fresh : Fin h → I → Bool)
    (input default : I → Bool) :
    copyProcess retain parent h g fresh input =
      copyProcess retain parent h g fresh
        (fun i => if i ∈ ancestors retain parent Finset.univ h g then input i else default i) := by
  funext i
  apply copyProcess_eqOn_ancestors retain parent Finset.univ h g fresh
    input _ _ i (Finset.mem_univ i)
  intro j hj
  simp [hj]

end SchurWeyl.BrickworkDesign
