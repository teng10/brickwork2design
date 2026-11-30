/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.InformationRetention

/-!
# Finite random maps with restricted dependence

The reconstruction kernels required by the information-retention bound are
constructed here from a finite random map. They are not additional assumptions.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- A finite random Boolean map that depends only on `S g` satisfies the
information-retention estimate. The noise distribution may depend on the graph. -/
theorem chiSquared_random_map_le
    {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    {N : G → Type*} [∀ g, Fintype (N g)]
    (w : G → ℝ) (v : ∀ g, N g → ℝ)
    (F : ∀ g, N g → (I → Bool) → I → Bool)
    (π : (I → Bool) → ℝ) (S : G → Finset I) (x : I → Bool)
    (c B : ℝ) (hc : 0 ≤ c)
    (hw : ∀ g, 0 ≤ w g) (hwsum : ∑ g, w g = 1)
    (hv : ∀ g n, 0 ≤ v g n) (hvsum : ∀ g, ∑ n, v g n = 1)
    (hπ : ∀ z, 0 ≤ π z) (hπsum : ∑ z, π z = 1)
    (hflip : ∀ z i, π (Function.update z i (!(z i))) ≤ c * π z)
    (hdep : ∀ g n z z', (∀ i ∈ S g, z i = z' i) → F g n z = F g n z')
    (hstationary : ∀ y,
      (∑ g, w g * ∑ z, π z * ∑ n, if F g n z = y then v g n else 0) = π y)
    (hpgf : (∑ g, w g * (1 + c) ^ (S g).card) ≤ B) :
    chiSquared (fun y => ∑ g, w g * ∑ n, if F g n x = y then v g n else 0) π ≤
      B - 1 := by
  classical
  let complete (g : G) (a : S g → Bool) : I → Bool :=
    fun i => if hi : i ∈ S g then a ⟨i, hi⟩ else false
  let K (g : G) (y : I → Bool) (a : S g → Bool) : ℝ :=
    ∑ n, if F g n (complete g a) = y then v g n else 0
  have hcomplete (g : G) (n : N g) (z : I → Bool) :
      F g n (complete g (fun i => z i.val)) = F g n z := by
    apply hdep
    intro i hi
    simp [complete, hi]
  have hK (g : G) (y : I → Bool) (a : S g → Bool) : 0 ≤ K g y a := by
    apply Finset.sum_nonneg
    intro n _
    split_ifs
    · exact hv g n
    · exact le_rfl
  have hKsum (g : G) (a : S g → Bool) : ∑ y, K g y a = 1 := by
    dsimp [K]
    rw [Finset.sum_comm]
    simpa using hvsum g
  have hstat (y : I → Bool) :
      (∑ g, w g * ∑ z, π z * K g y (fun i => z i.val)) = π y := by
    simpa only [K, hcomplete] using hstationary y
  have h := chiSquared_boolean_reconstruction_le w π S K x c B hc hw hwsum
    hπ hπsum hflip hK hKsum hstat hpgf
  simpa only [K, hcomplete] using h

end SchurWeyl.BrickworkDesign
