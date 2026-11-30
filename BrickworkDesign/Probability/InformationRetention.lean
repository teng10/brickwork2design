/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.ChiSquared
import BrickworkDesign.Probability.BooleanMarginal

/-!
# Information retained by a finite random reconstruction

For each sampled graph, compare its output on a point mass with its output on
that graph's reference marginal. The reference need only be stationary after
averaging graphs. Observations may have a different finite type for each graph.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

private theorem observation_mass_nonneg {X A : Type*} [Fintype X] [DecidableEq A]
    (π : X → ℝ) (obs : X → A) (hπ : ∀ x, 0 ≤ π x) (a : A) :
    0 ≤ ∑ x, if obs x = a then π x else 0 := by
  exact Finset.sum_nonneg fun x _ => by split_ifs; exact hπ x; exact le_rfl

private theorem observation_mass_pos {X A : Type*} [Fintype X] [DecidableEq A]
    (π : X → ℝ) (obs : X → A) (hπ : ∀ x, 0 ≤ π x) (x : X) (hx : 0 < π x) :
    0 < ∑ z, if obs z = obs x then π z else 0 := by
  have h : π x ≤ ∑ z, if obs z = obs x then π z else 0 := by
    simpa using Finset.single_le_sum
      (f := fun z => if obs z = obs x then π z else 0)
      (fun z _ => by split_ifs; exact hπ z; exact le_rfl) (Finset.mem_univ x)
  exact hx.trans_le h

private theorem observation_reconstruct {X A Y : Type*} [Fintype X] [Fintype A]
    [DecidableEq A] (π : X → ℝ) (obs : X → A) (K : Y → A → ℝ) (y : Y) :
    (∑ a, K y a * (∑ x, if obs x = a then π x else 0)) =
      ∑ x, π x * K y (obs x) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite, mul_comm]

/-- A graph may expose a different finite observation for each sample. Its
reconstruction channel contracts the point-mass divergence before averaging.
The reference is the mixture of the reconstructed references, not a stationary
reference for each individual graph. -/
theorem chiSquared_random_reconstruction_le
    {G Y : Type*} [Fintype G] [Fintype Y]
    {A : G → Type*} [∀ g, Fintype (A g)] [∀ g, DecidableEq (A g)]
    (w : G → ℝ) (K : ∀ g, Y → A g → ℝ) (ν : ∀ g, A g → ℝ)
    (a : ∀ g, A g)
    (hw : ∀ g, 0 ≤ w g) (hwsum : ∑ g, w g = 1)
    (hK : ∀ g y z, 0 ≤ K g y z) (hKsum : ∀ g z, ∑ y, K g y z = 1)
    (hν : ∀ g z, 0 ≤ ν g z) (ha : ∀ g, 0 < ν g (a g)) :
    chiSquared (fun y => ∑ g, w g * K g y (a g))
      (fun y => ∑ g, w g * ∑ z, K g y z * ν g z) ≤
      ∑ g, w g * (1 / ν g (a g) - 1) := by
  let μ : ∀ g, A g → ℝ := fun g z => if z = a g then 1 else 0
  have hsupport (g : G) (z : A g) (hz : ν g z = 0) : μ g z = 0 := by
    dsimp [μ]
    split_ifs with h
    · subst z
      exact False.elim (ne_of_gt (ha g) hz)
    · rfl
  have hmixture := chiSquared_mixture w
    (fun g y => ∑ z, K g y z * μ g z)
    (fun g y => ∑ z, K g y z * ν g z) hw hwsum
    (fun g y => Finset.sum_nonneg fun z _ => mul_nonneg (hK g y z) (hν g z))
    (fun g => support_sum_mul (K g) (μ g) (ν g) (hK g) (hν g) (hsupport g))
  have hpoint (g : G) :
      chiSquared (fun y => ∑ z, K g y z * μ g z)
        (fun y => ∑ z, K g y z * ν g z) ≤ 1 / ν g (a g) - 1 := by
    exact (chiSquared_dataProcessing (K g) (μ g) (ν g) (hK g) (hKsum g)
      (hν g) (hsupport g)).trans_eq (chiSquared_pointMass (a g) (ν g))
  have h := hmixture.trans (Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (hpoint g) (hw g))
  simpa [μ] using h

/-- Information retained by arbitrary finite observations of the starting state.
Only the mass of the observed input pattern appears in the bound. -/
theorem chiSquared_observation_bound
    {G X Y : Type*} [Fintype G] [Fintype X] [Fintype Y]
    {A : G → Type*} [∀ g, Fintype (A g)] [∀ g, DecidableEq (A g)]
    (w : G → ℝ) (π : X → ℝ) (obs : ∀ g, X → A g)
    (K : ∀ g, Y → A g → ℝ) (x : X)
    (hw : ∀ g, 0 ≤ w g) (hwsum : ∑ g, w g = 1)
    (hπ : ∀ z, 0 ≤ π z) (hx : 0 < π x)
    (hK : ∀ g y z, 0 ≤ K g y z) (hKsum : ∀ g z, ∑ y, K g y z = 1) :
    chiSquared (fun y => ∑ g, w g * K g y (obs g x))
      (fun y => ∑ g, w g * ∑ z, π z * K g y (obs g z)) ≤
      ∑ g, w g * ((1 / ∑ z, if obs g z = obs g x then π z else 0) - 1) := by
  have h := chiSquared_random_reconstruction_le w K
    (fun g a => ∑ z, if obs g z = a then π z else 0) (fun g => obs g x)
    hw hwsum hK hKsum
    (fun g a => observation_mass_nonneg π (obs g) hπ a)
    (fun g => observation_mass_pos π (obs g) hπ x hx)
  simpa only [observation_reconstruct] using h

/-- A stationary mixture of reconstructions from Boolean coordinate sets is
controlled by the generating function of the number of retained coordinates.
This theorem does not assume independence under the stationary law. -/
theorem chiSquared_boolean_reconstruction_le
    {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (w : G → ℝ) (π : (I → Bool) → ℝ) (S : G → Finset I)
    (K : ∀ g, (I → Bool) → (S g → Bool) → ℝ) (x : I → Bool)
    (c B : ℝ) (hc : 0 ≤ c)
    (hw : ∀ g, 0 ≤ w g) (hwsum : ∑ g, w g = 1)
    (hπ : ∀ z, 0 ≤ π z) (hπsum : ∑ z, π z = 1)
    (hflip : ∀ z i, π (Function.update z i (!(z i))) ≤ c * π z)
    (hK : ∀ g y z, 0 ≤ K g y z) (hKsum : ∀ g z, ∑ y, K g y z = 1)
    (hstationary : ∀ y, (∑ g, w g * ∑ z, π z * K g y (fun i => z i.val)) = π y)
    (hpgf : (∑ g, w g * (1 + c) ^ (S g).card) ≤ B) :
    chiSquared (fun y => ∑ g, w g * K g y (fun i => x i.val)) π ≤ B - 1 := by
  have hx : 0 < π x := by
    have hmass := sum_le_mul_pow_of_boolean_flip π c hc hflip x
    rw [hπsum] at hmass
    by_contra h
    have hz : π x = 0 := le_antisymm (le_of_not_gt h) (hπ x)
    norm_num [hz] at hmass
  have h := chiSquared_observation_bound w π (fun g z (i : S g) => z i.val)
    K x hw hwsum hπ hx hK hKsum
  simp_rw [hstationary] at h
  calc
    _ ≤ ∑ g, w g * ((1 / ∑ z,
        if (fun i : S g => z i.val) = (fun i => x i.val) then π z else 0) - 1) := h
    _ ≤ ∑ g, w g * ((1 + c) ^ (S g).card - 1) := by
      apply Finset.sum_le_sum
      intro g _
      apply mul_le_mul_of_nonneg_left _ (hw g)
      apply sub_le_sub_right
      exact inv_boolean_marginal_le π hπ hπsum (S g) c hc
        (fun z i _ => hflip z i) (fun i => x i.val)
    _ = (∑ g, w g * (1 + c) ^ (S g).card) - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwsum]
    _ ≤ B - 1 := sub_le_sub_right hpgf 1

end SchurWeyl.BrickworkDesign
