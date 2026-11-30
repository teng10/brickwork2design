/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.InformationRetention
import BrickworkDesign.Probability.CopyProcess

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

/-- A finite copy/refresh process has chi-square error at most
`(1+c*r^h)^card I - 1` whenever its averaged law preserves a Boolean reference
with flip odds bounded by `c`. The graph and fresh-noise laws are explicit;
ancestral factorization and the generating-function estimate are proved internally. -/
theorem chiSquared_copyProcess_le
    {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (parent : ℕ → (∀ i, Ω i) → I → I)
    (h : ℕ) (v : (Fin h → ∀ i, Ω i) → (Fin h → I → Bool) → ℝ)
    (π : (I → Bool) → ℝ) (x : I → Bool) (r c : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1)
    (hretain : ∀ i, ∑ a, w i a * (if retain i a then 1 else 0) = r)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hv : ∀ g n, 0 ≤ v g n) (hvsum : ∀ g, ∑ n, v g n = 1)
    (hπ : ∀ z, 0 ≤ π z) (hπsum : ∑ z, π z = 1)
    (hflip : ∀ z i, π (Function.update z i (!(z i))) ≤ c * π z)
    (hstationary : ∀ y,
      (∑ g, (∏ t, ∏ i, w i (g t i)) * ∑ z, π z * ∑ n,
        if copyProcess retain parent h g n z = y then v g n else 0) = π y) :
    chiSquared (fun y => ∑ g, (∏ t, ∏ i, w i (g t i)) * ∑ n,
      if copyProcess retain parent h g n x = y then v g n else 0) π ≤
        (1 + c * r ^ h) ^ Fintype.card I - 1 := by
  classical
  refine chiSquared_random_map_le
    (fun g => ∏ t, ∏ i, w i (g t i)) v (copyProcess retain parent h)
    π (ancestors retain parent Finset.univ h) x c ((1 + c * r ^ h) ^ Fintype.card I)
    hc (fun g => Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => hw i _)
    (ancestor_sample_weights_sum w hwsum h) hv hvsum hπ hπsum hflip
    ?_ hstationary ?_
  · intro g n z z' hz
    funext i
    exact copyProcess_eqOn_ancestors retain parent Finset.univ h g n z z'
      hz i (Finset.mem_univ i)
  · simpa using ancestors_pgf_le w retain parent Finset.univ r hw hwsum
      (fun i => (hretain i).le) hr h c hc

end SchurWeyl.BrickworkDesign
