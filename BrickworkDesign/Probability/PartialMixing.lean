/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.CheckerboardPGF
import BrickworkDesign.Probability.PartialCopy
import BrickworkDesign.Probability.RandomMap

/-!
# Information loss in a sampled checkerboard copy process

The actual chronological partial-copy composition factors through its reverse
ancestor graph. The first reverse layer reduces the ancestor count to one half;
the remaining layers independently thin that half.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

/-- Independent local sampling gives normalized weights on complete graphs. -/
theorem ancestor_sample_weights_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hw_sum : ∀ i, ∑ x, w i x = 1) (h : ℕ) :
    (∑ x : Fin h → ∀ i, Ω i, ∏ t, ∏ i, w i (x t i)) = 1 := by
  classical
  have hlocal : (∑ z : ∀ i, Ω i, ∏ i, w i (z i)) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hw_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin h) (z : ∀ i, Ω i) => ∏ i, w i (z i))]
  simp [hlocal]

/-- A stationary checkerboard copy/refresh process with `h+1` layers has
chi-square error at most `(1+c*r^h)^m-1`. Graph dependence, probability
normalization, and the ancestry generating-function bound are proved internally. -/
theorem chiSquared_partialCopyProcess_le
    {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (retain : ∀ i, Ω i → Bool)
    (A : ℕ → Finset I) (parent : ℕ → (∀ i, Ω i) → I → I)
    (halt : ∀ t, A (t + 1) = (A t)ᶜ)
    (hparent : ∀ t g i, i ∈ A t → parent t g i ∈ (A t)ᶜ)
    (m : ℕ) (hcard : (A 0)ᶜ.card = m) (h : ℕ)
    (v : (Fin (h + 1) → ∀ i, Ω i) → (Fin (h + 1) → I → Bool) → ℝ)
    (π : (I → Bool) → ℝ) (x : I → Bool) (r c : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hwsum : ∀ i, ∑ a, w i a = 1)
    (hretain : ∀ i, ∑ a, w i a * (if retain i a then 1 else 0) ≤ r)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hv : ∀ g n, 0 ≤ v g n) (hvsum : ∀ g, ∑ n, v g n = 1)
    (hπ : ∀ z, 0 ≤ π z) (hπsum : ∑ z, π z = 1)
    (hflip : ∀ z i, π (Function.update z i (!(z i))) ≤ c * π z)
    (hstationary : ∀ y,
      (∑ g, (∏ t, ∏ i, w i (g t i)) * ∑ z, π z * ∑ n,
        if (List.ofFn fun t : Fin (h + 1) =>
          partialCopyStep (A t) retain (parent t) (g t) (n t)).foldr
            (fun f z => f z) z = y then v g n else 0) = π y) :
    chiSquared (fun y => ∑ g, (∏ t, ∏ i, w i (g t i)) * ∑ n,
      if (List.ofFn fun t : Fin (h + 1) =>
        partialCopyStep (A t) retain (parent t) (g t) (n t)).foldr
          (fun f z => f z) x = y then v g n else 0) π ≤
        (1 + c * r ^ h) ^ m - 1 := by
  classical
  refine chiSquared_random_map_le
    (fun g => ∏ t, ∏ i, w i (g t i)) v
    (fun g n z => (List.ofFn fun t : Fin (h + 1) =>
      partialCopyStep (A t) retain (parent t) (g t) (n t)).foldr
        (fun f z => f z) z)
    π (fun g => (List.ofFn fun t : Fin (h + 1) =>
      layerAncestors (A t) retain (parent t) (g t)).foldl
        (fun S f => f S) Finset.univ) x c ((1 + c * r ^ h) ^ m) hc
    (fun g => Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun i _ => hw i _)
    (ancestor_sample_weights_sum w hwsum (h + 1)) hv hvsum hπ hπsum hflip
    ?_ hstationary ?_
  · intro g n z z' hz
    have hleft :
        (List.ofFn (fun t : Fin (h + 1) => t)).foldl
          (fun S (t : Fin (h + 1)) => layerAncestors (A t) retain (parent t) (g t) S) Finset.univ =
        (List.ofFn fun t : Fin (h + 1) => layerAncestors (A t) retain (parent t) (g t)).foldl
          (fun S f => f S) Finset.univ := by
      simpa only [List.map_ofFn, Function.comp_def] using
        (List.foldl_map (f := fun t : Fin (h + 1) =>
          layerAncestors (A t) retain (parent t) (g t)) (g := fun S f => f S)
          (l := List.ofFn fun t : Fin (h + 1) => t) (init := Finset.univ)).symm
    have hright (z : I → Bool) :
        (List.ofFn (fun t : Fin (h + 1) => t)).foldr
          (fun (t : Fin (h + 1)) z =>
            partialCopyStep (A t) retain (parent t) (g t) (n t) z) z =
        (List.ofFn fun t : Fin (h + 1) =>
          partialCopyStep (A t) retain (parent t) (g t) (n t)).foldr
            (fun f z => f z) z := by
      simpa only [List.map_ofFn, Function.comp_def] using
        (List.foldr_map (f := fun t : Fin (h + 1) =>
          partialCopyStep (A t) retain (parent t) (g t) (n t))
          (g := fun f z => f z) (l := List.ofFn fun t : Fin (h + 1) => t) (init := z)).symm
    have hdep := partialCopy_fold_eqOn (fun t : Fin (h + 1) => A t) retain
      (fun t => parent t) g n (List.ofFn fun t : Fin (h + 1) => t)
      Finset.univ z z' (by simpa only [hleft] using hz)
    funext i
    simpa only [hright] using hdep i (Finset.mem_univ i)
  · exact checkerboard_ancestors_pgf_le w retain A parent halt hparent m hcard r
      hw hwsum hretain hr h c hc

end SchurWeyl.BrickworkDesign
