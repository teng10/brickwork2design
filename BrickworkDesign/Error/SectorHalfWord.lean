/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.HalfWord
import BrickworkDesign.Circuit.SectorDynamics

/-!
# Physical brickwork half-words and parity-conditioned χ²

In LeanHaar's Heisenberg convention the physical `2*h+1` matching circuit is
the moment of its first `h+1` layers times that moment's trace dual. The dual
`(circuit (h+1)).dual` is the chronological half-word: the
Heisenberg moment of the last `h+1` layers, whose sector columns evolve an input
sector forward in physical time. Its sector coefficients are real and preserve
parity. Restricting the existing finite weighted-reverse identities to the
support of a Haar column therefore identifies the diagonal relative error
with χ², and turns uniform half-word χ² bounds into all-entry relative bounds.

Each reference is the actual global-Haar column for the input bitstring. It is
normalized in that parity sector and zero in the other one. The public results
use full bitstrings; no new parity carrier, stochastic kernel or equilibrium
law is defined. The half-word need not be reversible. These are the manuscript's
finite-matrix reduction, not yet a quantitative mixing or complete-positivity
comparison theorem.

Both reductions are proved once, for any matrix map whose sector matrix is
`K(W) K(W*)`, where the trace dual `W*` is a physical circuit, and then
specialized to the periodic chain here and to the open chain in `OpenSectors`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

private theorem trace_eq_re {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).trace = ((twoCopySector q a).trace.re : ℂ) := by
  rw [trace_twoCopySector_eq_ofReal]
  rfl

private theorem haar_re_eq_weight {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b).re =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) then
        (twoCopySector q a).trace.re /
          (∑ c : Fin n → Bool with
            (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
              (twoCopySector q c).trace.re)
      else 0 := by
  classical
  rw [twoCopySectorKernel_haarMoment_eq_parityWeight hq hn]
  split_ifs
  · simp only [trace_twoCopySector_eq_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_div,
      Complex.ofReal_re]
  · rfl

private theorem parity_weight_sum_pos {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    0 < ∑ c : Fin n → Bool with
      (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
        (twoCopySector q c).trace.re := by
  classical
  exact Finset.sum_pos (fun c _ => trace_twoCopySector_re_pos hq c) ⟨b, by simp⟩

/-- A Haar sector coefficient is supported exactly on the input parity. -/
theorem twoCopySectorKernel_haarMoment_re_ne_zero_iff {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b).re ≠ 0 ↔
      (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) := by
  classical
  rw [haar_re_eq_weight hq hn]
  split_ifs with hab
  · simp only [hab, iff_true]
    exact (div_pos (trace_twoCopySector_re_pos hq a) (parity_weight_sum_pos hq b)).ne'
  · simp only [ne_eq, not_true_eq_false, hab]

private theorem haar_re_column_eq {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1)) :
    (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x a).re) =
      (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x b).re) := by
  funext x
  simp only [haar_re_eq_weight hq hn, hab]

private theorem haar_re_ratio {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b c : Fin n → Bool)
    (ha : (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a c).re ≠ 0)
    (hb : (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) b c).re ≠ 0) :
    (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a c).re /
        (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) b c).re =
      (twoCopySector q a).trace.re / (twoCopySector q b).trace.re := by
  rw [haar_re_eq_weight hq hn, haar_re_eq_weight hq hn,
    ite_eq_left ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a c).mp ha),
    ite_eq_left ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn b c).mp hb)]
  field_simp [(parity_weight_sum_pos hq c).ne']

/-- Every matrix map is the trace-weighted transpose of its trace dual's sector
matrix; this needs no realness or reversibility. -/
private theorem halfWord_re_eq_dual {n q : ℕ} (hq : 2 ≤ q)
    (W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    (twoCopySectorKernel q W a b).re =
      ((twoCopySector q a).trace.re / (twoCopySector q b).trace.re) *
        (twoCopySectorKernel q W.dual b a).re := by
  have h := twoCopySectorKernel_dual hq W.dual a b
  rw [MatrixMap.dual_dual] at h
  rw [h, trace_eq_re q a, trace_eq_re q b, ← Complex.ofReal_div]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A complex half-word factorization with a real right factor is a product of
real sector matrices. -/
private theorem halfWord_re_mul {n q : ℕ}
    {B W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    (hreal : ∀ x y, twoCopySectorKernel q W.dual x y =
      ((twoCopySectorKernel q W.dual x y).re : ℂ))
    (hK : twoCopySectorKernel q B =
      twoCopySectorKernel q W * twoCopySectorKernel q W.dual) :
    (Matrix.of fun a b => (twoCopySectorKernel q B a b).re) =
      (Matrix.of fun a b => (twoCopySectorKernel q W a b).re) *
      (Matrix.of fun a b => (twoCopySectorKernel q W.dual a b).re) := by
  ext a b
  simp only [Matrix.of_apply, hK, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hreal x b]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem circuit_re_support {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {s length : ℕ} (sites : Fin length → (Fin s ↪ Fin n)) (c x a : Fin n → Bool)
    (ha : (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a c).re ≠ 0)
    (hx : (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x c).re = 0) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod x a).re = 0 := by
  intro Φ
  have hab := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a c).mp ha
  have hxc : (∏ i, if x i then (-1 : ℂ) else 1) ≠ (∏ i, if c i then (-1 : ℂ) else 1) := by
    intro h
    exact ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn x c).mpr h) hx
  rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q sites x a
    (fun h => hxc (h.trans hab))]
  rfl

/-- The diagonal relative error of any matrix map `B` whose sector matrix
factors as `K(W) K(W*)`, where the trace dual `W*` is a physical circuit, is the
χ² divergence of the column of `W*` from the Haar column in that input's parity
sector. Both the periodic and the open odd-depth brickwork circuits have this
form. -/
theorem twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n)
    {B W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sites : Fin length → (Fin s ↪ Fin n)} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    W.dual = (List.ofFn fun i => Φ (sites i)).prod →
    twoCopySectorKernel q B = twoCopySectorKernel q W * twoCopySectorKernel q W.dual →
    ∀ a : Fin n → Bool,
      (twoCopySectorKernel q B a a).re /
          (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a a).re - 1 =
        chiSquared (fun x => (twoCopySectorKernel q W.dual x a).re)
          (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x a).re) := by
  intro Φ hW hK a
  let K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
    fun x y => (twoCopySectorKernel q W.dual x y).re
  let R : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
    fun x y => (twoCopySectorKernel q W x y).re
  let π := fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x a).re
  have hreal (x y : Fin n → Bool) : twoCopySectorKernel q W.dual x y =
      ((twoCopySectorKernel q W.dual x y).re : ℂ) := by
    rw [hW]
    exact twoCopySectorKernel_prod_momentOp_eq_re hq sites x y
  have hsupport : ∀ x y, π y ≠ 0 → π x = 0 → K x y = 0 := by
    intro x y hy hx
    dsimp only [K]
    rw [hW]
    exact circuit_re_support hq hn _ a x y hy hx
  have hreverse : ∀ x y, π x ≠ 0 → π y ≠ 0 → R x y = π x / π y * K y x := by
    intro x y hx hy
    dsimp only [R, π, K]
    rw [halfWord_re_eq_dual hq, haar_re_ratio hq hn x y a hx hy]
  have hπa : π a ≠ 0 := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl
  have hp := congrFun (congrFun (halfWord_re_mul hreal hK) a) a
  change (twoCopySectorKernel q B a a).re = (R * K) a a at hp
  rw [hp]
  exact weighted_reverse_mul_diagonal_of_support K R π hsupport hreverse a hπa

/-- Uniform χ² bounds on the columns of `W*` imply entrywise relative bounds for
any matrix map whose sector matrix factors as `K(W) K(W*)`, where the trace dual
`W*` is a physical circuit. Both parity sectors are included; cross-parity
entries vanish exactly. No reversibility of `W*` is assumed. -/
theorem twoCopySectorKernel_entrywise_le_of_halfWord {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n)
    {B W : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ}
    {sites : Fin length → (Fin s ↪ Fin n)} {ε : ℝ} :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    W.dual = (List.ofFn fun i => Φ (sites i)).prod →
    twoCopySectorKernel q B = twoCopySectorKernel q W * twoCopySectorKernel q W.dual →
    (∀ b : Fin n → Bool,
      chiSquared (fun x => (twoCopySectorKernel q W.dual x b).re)
        (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x b).re) ≤ ε) →
    ∀ a b : Fin n → Bool,
      |(twoCopySectorKernel q B a b).re -
          (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b).re| ≤
        ε * (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b).re := by
  classical
  intro Φ hW hK hχ a b
  have hreal (x y : Fin n → Bool) : twoCopySectorKernel q W.dual x y =
      ((twoCopySectorKernel q W.dual x y).re : ℂ) := by
    rw [hW]
    exact twoCopySectorKernel_prod_momentOp_eq_re hq sites x y
  have hp := congrFun (congrFun (halfWord_re_mul hreal hK) a) b
  by_cases hab : (∏ i, if a i then (-1 : ℂ) else 1) =
      (∏ i, if b i then (-1 : ℂ) else 1)
  · let K : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      fun x y => (twoCopySectorKernel q W.dual x y).re
    let R : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      fun x y => (twoCopySectorKernel q W x y).re
    let π := fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) x b).re
    have hπ : ∀ x, 0 ≤ π x := fun x =>
      (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq x b)).1
    have hπsum : ∑ x, π x = 1 := by
      simpa only [π, Complex.re_sum, Complex.one_re] using
        congrArg Complex.re (sum_twoCopySectorKernel_haarMoment hq b)
    have hKsum : ∀ y, π y ≠ 0 → ∑ x, K x y = 1 := by
      intro y _
      simpa only [K, hW, Complex.re_sum, Complex.one_re] using
        congrArg Complex.re (sum_twoCopySectorKernel_prod_momentOp hq sites y)
    have hsupport : ∀ x y, π y ≠ 0 → π x = 0 → K x y = 0 := by
      intro x y hy hx
      dsimp only [K]
      rw [hW]
      exact circuit_re_support hq hn _ b x y hy hx
    have hreverse : ∀ x y, π x ≠ 0 → π y ≠ 0 → R x y = π x / π y * K y x := by
      intro x y hx hy
      dsimp only [R, π, K]
      rw [halfWord_re_eq_dual hq, haar_re_ratio hq hn x y b hx hy]
    have hχ' : ∀ x, π x ≠ 0 → chiSquared (fun y => K y x) π ≤ ε := by
      intro x hx
      dsimp only [K, π]
      rw [← haar_re_column_eq hq hn x b
        ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn x b).mp hx)]
      exact hχ x
    have hπa : π a ≠ 0 := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a b).mpr hab
    have hπb : π b ≠ 0 := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn b b).mpr rfl
    have hbnd := abs_weighted_reverse_mul_div_sub_one_le_of_support K R π
      hπ hπsum hKsum hsupport hreverse hχ' a b hπa hπb
    change (twoCopySectorKernel q B a b).re = (R * K) a b at hp
    change |_ - π a| ≤ ε * π a
    rw [hp]
    have heq : (R * K) a b - π a = ((R * K) a b / π a - 1) * π a := by
      field_simp [hπa]
    rw [heq, abs_mul, abs_of_nonneg (hπ a)]
    exact mul_le_mul_of_nonneg_right hbnd (hπ a)
  · have hzero : (twoCopySectorKernel q B a b).re = 0 := by
      simp only [Matrix.of_apply, Matrix.mul_apply] at hp
      rw [hp]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [halfWord_re_eq_dual hq, hW]
      by_cases hxa : (∏ i, if x i then (-1 : ℂ) else 1) =
          (∏ i, if a i then (-1 : ℂ) else 1)
      · rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q sites x b
          (fun h => hab (hxa.symm.trans h)), Complex.zero_re, mul_zero]
      · rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q sites x a hxa,
          Complex.zero_re, mul_zero, zero_mul]
    rw [hzero, haar_re_eq_weight hq hn a b, ite_eq_right hab]
    simp

/-- The diagonal relative error of the physical `2*h+1` matching circuit is the
χ² divergence of its chronological `h+1` matching half-word from the Haar law in
that input's parity sector. The half-word is the trace dual of the Heisenberg
moment of the first `h+1` layers. The reference is a Haar column, hence zero in
the other parity. -/
theorem brickworkMoment_diagonal_eq_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    (twoCopySectorKernel q (circuit (2 * h + 1)) a a).re /
        (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1 =
      chiSquared
        (fun x => (twoCopySectorKernel q (circuit (h + 1)).dual x a).re)
        (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) := by
  intro Φ circuit
  exact
    twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord hq (by omega)
      (brickworkMoment_dual q 2 m (h + 1)) (brickworkMoment_sectorKernel_halfWord hq m h) a

/-- Uniform chronological half-word χ² bounds imply entrywise relative bounds for
the actual odd-depth brickwork circuit. Both parity sectors are included;
cross-parity entries vanish exactly. No reversibility of the half-word is assumed. -/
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
        (fun x => (twoCopySectorKernel q (circuit (h + 1)).dual x b).re)
        (fun x => (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) x b).re) ≤ ε)
    (a b : Fin (2 * m) → Bool),
    |(twoCopySectorKernel q (circuit (2 * h + 1)) a b).re -
        (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
      ε * (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re := by
  intro Φ circuit hχ a b
  exact
    twoCopySectorKernel_entrywise_le_of_halfWord hq (by omega)
      (brickworkMoment_dual q 2 m (h + 1)) (brickworkMoment_sectorKernel_halfWord hq m h) hχ a b

end SchurWeyl.BrickworkDesign
