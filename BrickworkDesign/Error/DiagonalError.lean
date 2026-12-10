/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.WeightedReversal
import BrickworkDesign.Circuit.TransitionDynamics

/-!
# Diagonal relative error and χ² divergence

Let `W` be the Heisenberg moment of the first `h+1` layers and let
`Λ̃ = transitionMatrix q W.dual`. The odd-depth circuit is `W * W.dual`;
columns of `Λ̃` follow the first `h+1` layers chronologically. The weighted
transpose identity identifies diagonal relative error with `χ²(Λ̃ e_a ‖ π)`
and bounds all relative entries by the column divergences.

The reference is the actual global-Haar column: normalized within the input
parity sector and zero outside it. No reversibility of `Λ̃` is assumed.
The generic results require the matrix equality
`transitionMatrix q B = transitionMatrix q W * transitionMatrix q W.dual`
and a physical realization of `W.dual`; they do not require `B = W * W.dual`.
They specialize to the periodic chain here and the open chain in `OpenChainError`.
Quantitative mixing and complete positivity are separate steps.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

private theorem trace_eq_re {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (bitstringProjector q a).trace = ((bitstringProjector q a).trace.re : ℂ) := by
  rw [trace_bitstringProjector_eq_ofReal]
  rfl

private theorem haar_re_eq_weight {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) then
        (bitstringProjector q a).trace.re /
          (∑ c : Fin n → Bool with
            (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
              (bitstringProjector q c).trace.re)
      else 0 := by
  classical
  rw [transitionMatrix_haarMoment_eq_parityWeight hq hn]
  split_ifs
  · simp only [trace_bitstringProjector_eq_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_div,
      Complex.ofReal_re]
  · rfl

private theorem parity_weight_sum_pos {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    0 < ∑ c : Fin n → Bool with
      (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
        (bitstringProjector q c).trace.re := by
  classical
  exact Finset.sum_pos (fun c _ => trace_bitstringProjector_re_pos hq c) ⟨b, by simp⟩

/-- A Haar transition coefficient is supported exactly on the input parity. -/
theorem transitionMatrix_haarMoment_re_ne_zero_iff {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re ≠ 0 ↔
      (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) := by
  classical
  rw [haar_re_eq_weight hq hn]
  split_ifs with hab
  · simp only [hab, iff_true]
    exact (div_pos (trace_bitstringProjector_re_pos hq a) (parity_weight_sum_pos hq b)).ne'
  · simp only [ne_eq, not_true_eq_false, hab]

private theorem haar_re_column_eq {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1)) :
    (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x a).re) =
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x b).re) := by
  funext x
  simp only [haar_re_eq_weight hq hn, hab]

private theorem haar_re_ratio {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b c : Fin n → Bool)
    (ha : (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a c).re ≠ 0)
    (hb : (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) b c).re ≠ 0) :
    (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a c).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) b c).re =
      (bitstringProjector q a).trace.re / (bitstringProjector q b).trace.re := by
  rw [haar_re_eq_weight hq hn, haar_re_eq_weight hq hn,
    ite_eq_left ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn a c).mp ha),
    ite_eq_left ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn b c).mp hb)]
  field_simp [(parity_weight_sum_pos hq c).ne']

/-- Real parts of the transition matrices of a map and its trace dual obey the
same trace-weighted transpose identity, without a reversibility assumption. -/
private theorem transitionMatrix_dual_re {n q : ℕ} (hq : 2 ≤ q)
    (W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    (transitionMatrix q W a b).re =
      ((bitstringProjector q a).trace.re / (bitstringProjector q b).trace.re) *
        (transitionMatrix q W.dual b a).re := by
  have h := transitionMatrix_dual hq W.dual a b
  rw [MatrixMap.dual_dual] at h
  rw [h, trace_eq_re q a, trace_eq_re q b, ← Complex.ofReal_div]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A complex transition-matrix factorization with a real right factor gives
the corresponding product of real parts. -/
private theorem transitionMatrix_mul_re {n q : ℕ}
    {B W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    (hreal : ∀ x y, transitionMatrix q W.dual x y =
      ((transitionMatrix q W.dual x y).re : ℂ))
    (hK : transitionMatrix q B =
      transitionMatrix q W * transitionMatrix q W.dual) :
    (Matrix.of fun a b => (transitionMatrix q B a b).re) =
      (Matrix.of fun a b => (transitionMatrix q W a b).re) *
      (Matrix.of fun a b => (transitionMatrix q W.dual a b).re) := by
  ext a b
  simp only [Matrix.of_apply, hK, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hreal x b]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem circuit_re_support {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {s length : ℕ} (sites : Fin length → (Fin s ↪ Fin n)) (c x a : Fin n → Bool)
    (ha : (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a c).re ≠ 0)
    (hx : (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x c).re = 0) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod x a).re = 0 := by
  intro Φ
  have hab := (transitionMatrix_haarMoment_re_ne_zero_iff hq hn a c).mp ha
  have hxc : (∏ i, if x i then (-1 : ℂ) else 1) ≠ (∏ i, if c i then (-1 : ℂ) else 1) := by
    intro h
    exact ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn x c).mpr h) hx
  rw [transitionMatrix_prod_momentOp_eq_zero_of_parity_ne q sites x a
    (fun h => hxc (h.trans hab))]
  rfl

/-- If `Λ_B = Λ_W * Λ_{W.dual}` and `W.dual` is a physical circuit, the diagonal
relative error of `B` is the χ² divergence of the corresponding column of
`Λ_{W.dual}` from the Haar column. Only the transition matrices must factor;
the hypothesis does not require equality of the underlying maps. -/
theorem transitionMatrix_diagonal_eq_chiSquared_of_factorization {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n)
    {B W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sites : Fin length → (Fin s ↪ Fin n)} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    W.dual = (List.ofFn fun i => Φ (sites i)).prod →
    transitionMatrix q B = transitionMatrix q W * transitionMatrix q W.dual →
    ∀ a : Fin n → Bool,
      (transitionMatrix q B a a).re /
          (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a a).re - 1 =
        chiSquared (fun x => (transitionMatrix q W.dual x a).re)
          (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x a).re) := by
  intro Φ hW hK a
  let K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
    fun x y => (transitionMatrix q W.dual x y).re
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
    fun x y => (transitionMatrix q W x y).re
  let π := fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x a).re
  have hreal (x y : Fin n → Bool) : transitionMatrix q W.dual x y =
      ((transitionMatrix q W.dual x y).re : ℂ) := by
    rw [hW]
    exact transitionMatrix_prod_momentOp_eq_re hq sites x y
  have hsupport : ∀ x y, π y ≠ 0 → π x = 0 → K x y = 0 := by
    intro x y hy hx
    dsimp only [K]
    rw [hW]
    exact circuit_re_support hq hn _ a x y hy hx
  have hreverse : ∀ x y, π x ≠ 0 → π y ≠ 0 → R x y = π x / π y * K y x := by
    intro x y hx hy
    dsimp only [R, π, K]
    rw [transitionMatrix_dual_re hq, haar_re_ratio hq hn x y a hx hy]
  have hπa : π a ≠ 0 := (transitionMatrix_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl
  have hp := congrFun (congrFun (transitionMatrix_mul_re hreal hK) a) a
  change (transitionMatrix q B a a).re = (R * K) a a at hp
  rw [hp]
  exact weighted_reverse_mul_diagonal_of_support K R π hsupport hreverse a hπa

/-- If `Λ_B = Λ_W * Λ_{W.dual}` and `W.dual` is a physical circuit, uniform column
χ² bounds imply entrywise relative bounds. Both parity sectors are included;
cross-parity entries vanish. No reversibility of `W.dual` is required. -/
theorem transitionMatrix_entrywise_le_of_factorization {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n)
    {B W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sites : Fin length → (Fin s ↪ Fin n)} {ε : ℝ} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    W.dual = (List.ofFn fun i => Φ (sites i)).prod →
    transitionMatrix q B = transitionMatrix q W * transitionMatrix q W.dual →
    (∀ b : Fin n → Bool,
      chiSquared (fun x => (transitionMatrix q W.dual x b).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x b).re) ≤ ε) →
    ∀ a b : Fin n → Bool,
      |(transitionMatrix q B a b).re -
          (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re| ≤
        ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) a b).re := by
  classical
  intro Φ hW hK hχ a b
  have hreal (x y : Fin n → Bool) : transitionMatrix q W.dual x y =
      ((transitionMatrix q W.dual x y).re : ℂ) := by
    rw [hW]
    exact transitionMatrix_prod_momentOp_eq_re hq sites x y
  have hp := congrFun (congrFun (transitionMatrix_mul_re hreal hK) a) b
  by_cases hab : (∏ i, if a i then (-1 : ℂ) else 1) =
      (∏ i, if b i then (-1 : ℂ) else 1)
  · let K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      fun x y => (transitionMatrix q W.dual x y).re
    let R : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      fun x y => (transitionMatrix q W x y).re
    let π := fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ n))) x b).re
    have hπ : ∀ x, 0 ≤ π x := fun x =>
      (Complex.nonneg_iff.mp (transitionMatrix_haarMoment_nonneg hq x b)).1
    have hπsum : ∑ x, π x = 1 := by
      simpa only [π, Complex.re_sum, Complex.one_re] using
        congrArg Complex.re (sum_transitionMatrix_haarMoment hq b)
    have hKsum : ∀ y, π y ≠ 0 → ∑ x, K x y = 1 := by
      intro y _
      simpa only [K, hW, Complex.re_sum, Complex.one_re] using
        congrArg Complex.re (sum_transitionMatrix_prod_momentOp hq sites y)
    have hsupport : ∀ x y, π y ≠ 0 → π x = 0 → K x y = 0 := by
      intro x y hy hx
      dsimp only [K]
      rw [hW]
      exact circuit_re_support hq hn _ b x y hy hx
    have hreverse : ∀ x y, π x ≠ 0 → π y ≠ 0 → R x y = π x / π y * K y x := by
      intro x y hx hy
      dsimp only [R, π, K]
      rw [transitionMatrix_dual_re hq, haar_re_ratio hq hn x y b hx hy]
    have hχ' : ∀ x, π x ≠ 0 → chiSquared (fun y => K y x) π ≤ ε := by
      intro x hx
      dsimp only [K, π]
      rw [← haar_re_column_eq hq hn x b
        ((transitionMatrix_haarMoment_re_ne_zero_iff hq hn x b).mp hx)]
      exact hχ x
    have hπa : π a ≠ 0 := (transitionMatrix_haarMoment_re_ne_zero_iff hq hn a b).mpr hab
    have hπb : π b ≠ 0 := (transitionMatrix_haarMoment_re_ne_zero_iff hq hn b b).mpr rfl
    have hbnd := abs_weighted_reverse_mul_div_sub_one_le_of_support K R π
      hπ hπsum hKsum hsupport hreverse hχ' a b hπa hπb
    change (transitionMatrix q B a b).re = (R * K) a b at hp
    change |_ - π a| ≤ ε * π a
    rw [hp]
    have heq : (R * K) a b - π a = ((R * K) a b / π a - 1) * π a := by
      field_simp [hπa]
    rw [heq, abs_mul, abs_of_nonneg (hπ a)]
    exact mul_le_mul_of_nonneg_right hbnd (hπ a)
  · have hzero : (transitionMatrix q B a b).re = 0 := by
      simp only [Matrix.of_apply, Matrix.mul_apply] at hp
      rw [hp]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [transitionMatrix_dual_re hq, hW]
      by_cases hxa : (∏ i, if x i then (-1 : ℂ) else 1) =
          (∏ i, if a i then (-1 : ℂ) else 1)
      · rw [transitionMatrix_prod_momentOp_eq_zero_of_parity_ne q sites x b
          (fun h => hab (hxa.symm.trans h)), Complex.zero_re, mul_zero]
      · rw [transitionMatrix_prod_momentOp_eq_zero_of_parity_ne q sites x a hxa,
          Complex.zero_re, mul_zero, zero_mul]
    rw [hzero, haar_re_eq_weight hq hn a b, ite_eq_right hab]
    simp

/-- The diagonal relative error at depth `2*h+1` equals `χ²(Λ̃ e_a ‖ π)`.
Here `Λ̃` is the transition matrix of the trace dual of the first `h+1` layers,
and `π` is the Haar column for `a`, normalized in its parity sector and zero outside it. -/
theorem brickworkMoment_diagonal_eq_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    (transitionMatrix q (circuit (2 * h + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1 =
      chiSquared
        (fun x => (transitionMatrix q (circuit (h + 1)).dual x a).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) := by
  intro Φ circuit
  exact
    transitionMatrix_diagonal_eq_chiSquared_of_factorization hq (by omega)
      (brickworkMoment_dual q 2 m (h + 1)) (brickworkMoment_transitionMatrix_mul_dual_self hq m h) a

/-- Uniform bounds on `χ²(Λ̃ e_a ‖ π)` imply all entrywise relative bounds.
Both input parities are included; opposite-parity entries vanish. No reversibility
of `Λ̃` is assumed. -/
theorem brickworkMoment_entrywise_le_of_chiSquared {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    ∀ (_hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (transitionMatrix q (circuit (h + 1)).dual x b).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x b).re) ≤ ε)
    (a b : Fin (2 * m) → Bool),
    |(transitionMatrix q (circuit (2 * h + 1)) a b).re -
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
      ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re := by
  intro Φ circuit hχ a b
  exact
    transitionMatrix_entrywise_le_of_factorization hq (by omega)
      (brickworkMoment_dual q 2 m (h + 1)) (brickworkMoment_transitionMatrix_mul_dual_self hq m h) hχ a b

end SchurWeyl.BrickworkDesign
