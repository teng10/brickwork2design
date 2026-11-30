/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.HalfWord
import BrickworkDesign.SectorDynamics

/-!
# Physical brickwork half-words and parity-conditioned χ²

The physical `2*h+1` matching circuit is the adjoint of its `h+1` matching
half-word times that half-word. Its sector coefficients are real and preserve
parity. Restricting the existing finite weighted-reverse identities to the
support of a Haar column therefore identifies the diagonal relative error
with χ², and turns uniform half-word χ² bounds into all-entry relative bounds.

Each reference is the actual global-Haar column for the input bitstring. It is
normalized in that parity sector and zero in the other one. The public results
use full bitstrings; no new parity carrier, stochastic kernel or equilibrium
law is defined. The half-word need not be reversible. These are the manuscript's
finite-matrix reduction, not yet a quantitative mixing or complete-positivity
comparison theorem.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

private theorem trace_eq_re {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) =
      ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re : ℂ) := by
  rw [trace_twoCopySector_eq_ofReal]
  rfl

private theorem haar_re_eq_weight {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) then
        (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re /
          (∑ c : Fin n → Bool with (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
            (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q c)).re)
      else 0 := by
  classical
  rw [twoCopySectorKernel_haarMoment_eq_parityWeight hq hn]
  split_ifs
  · simp only [trace_twoCopySector_eq_ofReal, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]
  · rfl

private theorem parity_weight_sum_pos {n q : ℕ} (hq : 2 ≤ q) (b : Fin n → Bool) :
    0 < ∑ c : Fin n → Bool with (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
      (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q c)).re := by
  classical
  exact Finset.sum_pos (fun c _ => trace_twoCopySector_re_pos hq c) ⟨b, by simp⟩

/-- A Haar sector coefficient is supported exactly on the input parity. -/
theorem twoCopySectorKernel_haarMoment_re_ne_zero_iff {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re ≠ 0 ↔
      (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) := by
  classical
  rw [haar_re_eq_weight hq hn]
  split_ifs with hab
  · simp only [hab, iff_true]
    exact (div_pos (trace_twoCopySector_re_pos hq a) (parity_weight_sum_pos hq b)).ne'
  · simp only [ne_eq, not_true_eq_false, hab]

private theorem haar_re_column_eq {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) (hab : (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1)) :
    (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) x a).re) =
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) x b).re) := by
  funext x
  simp only [haar_re_eq_weight hq hn, hab]

private theorem haar_re_ratio {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b c : Fin n → Bool)
    (ha : (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a c).re ≠ 0)
    (hb : (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) b c).re ≠ 0) :
    (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a c).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) b c).re =
      (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a)).re /
        (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)).re := by
  rw [haar_re_eq_weight hq hn, haar_re_eq_weight hq hn,
    ite_eq_left ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a c).mp ha),
    ite_eq_left ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn b c).mp hb)]
  field_simp [(parity_weight_sum_pos hq c).ne']

private theorem brickwork_adjoint_re {q : ℕ} (hq : 2 ≤ q) (m d : ℕ)
    (a b : Fin (2 * m) → Bool) :
    (twoCopySectorKernel q (brickworkMoment q 2 m d).adjoint a b).re =
      ((LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q a)).re /
        (LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q b)).re) *
          (twoCopySectorKernel q (brickworkMoment q 2 m d) b a).re := by
  rw [brickworkMoment, twoCopySectorKernel_circuitMoment_adjoint hq,
    trace_eq_re q a, trace_eq_re q b, ← Complex.ofReal_div]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem brickwork_halfWord_re {q : ℕ} (hq : 2 ≤ q) (m h : ℕ) :
    (Matrix.of fun a b => (twoCopySectorKernel q (brickworkMoment q 2 m (2 * h + 1)) a b).re) =
      (Matrix.of fun a b =>
        (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)).adjoint a b).re) *
      (Matrix.of fun a b =>
        (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)) a b).re) := by
  ext a b
  simp only [Matrix.of_apply, brickworkMoment_sectorKernel_halfWord hq, Matrix.mul_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [brickworkMoment, twoCopySectorKernel_circuitMoment_eq_re hq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem brickwork_re_support {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {s length : ℕ} (sites : Fin length → (Fin s ↪ Fin n)) (c x a : Fin n → Bool)
    (ha : (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a c).re ≠ 0)
    (hx : (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) x c).re = 0) :
    (twoCopySectorKernel q (circuitMoment q 2 sites) x a).re = 0 := by
  have hab := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a c).mp ha
  have hxc : (∏ i, if x i then (-1 : ℂ) else 1) ≠ (∏ i, if c i then (-1 : ℂ) else 1) := by
    intro h
    exact ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn x c).mpr h) hx
  rw [twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne q sites x a
    (fun h => hxc (h.trans hab))]
  rfl

/-- The diagonal relative error of the physical `2*h+1` matching circuit is the
χ² divergence of its `h+1` matching half-word from the Haar law in that input's
parity sector. The reference is a Haar column, hence zero in the other parity. -/
theorem brickworkMoment_diagonal_eq_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (a : Fin (2 * m) → Bool) :
    (twoCopySectorKernel q (brickworkMoment q 2 m (2 * h + 1)) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a a).re - 1 =
      chiSquared
        (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)) x a).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) := by
  have hn : 0 < 2 * m := by omega
  let K : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℝ :=
    fun x y => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)) x y).re
  let R : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℝ :=
    fun x y => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)).adjoint x y).re
  let π := fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re
  have hsupport : ∀ x y, π y ≠ 0 → π x = 0 → K x y = 0 := by
    intro x y hy hx
    exact brickwork_re_support hq hn (brickworkSchedule m (h + 1)) a x y hy hx
  have hreverse : ∀ x y, π x ≠ 0 → π y ≠ 0 → R x y = π x / π y * K y x := by
    intro x y hx hy
    dsimp only [R, π, K]
    rw [brickwork_adjoint_re hq, haar_re_ratio hq hn x y a hx hy]
  have hπa : π a ≠ 0 := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl
  have hp := congrFun (congrFun (brickwork_halfWord_re hq m h) a) a
  change (twoCopySectorKernel q (brickworkMoment q 2 m (2 * h + 1)) a a).re =
    (R * K) a a at hp
  rw [hp]
  exact weighted_reverse_mul_diagonal_of_support K R π hsupport hreverse a hπa

/-- Uniform half-word χ² bounds imply entrywise relative bounds for the actual
odd-depth brickwork circuit. Both parity sectors are included; cross-parity
entries vanish exactly. No reversibility of the half-word is assumed. -/
theorem brickworkMoment_entrywise_le_of_chiSquared {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) {ε : ℝ}
    (hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)) x b).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x b).re) ≤ ε)
    (a b : Fin (2 * m) → Bool) :
    |(twoCopySectorKernel q (brickworkMoment q 2 m (2 * h + 1)) a b).re -
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
      ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re := by
  classical
  have hn : 0 < 2 * m := by omega
  by_cases hab : (∏ i, if a i then (-1 : ℂ) else 1) =
      (∏ i, if b i then (-1 : ℂ) else 1)
  · let K : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℝ :=
      fun x y => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)) x y).re
    let R : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℝ :=
      fun x y => (twoCopySectorKernel q (brickworkMoment q 2 m (h + 1)).adjoint x y).re
    let π := fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x b).re
    have hπ : ∀ x, 0 ≤ π x := fun x =>
      (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq x b)).1
    have hπsum : ∑ x, π x = 1 := by
      simpa only [π, Complex.re_sum, Complex.one_re] using
        congrArg Complex.re (sum_twoCopySectorKernel_haarMoment hq b)
    have hKsum : ∀ y, π y ≠ 0 → ∑ x, K x y = 1 := by
      intro y _
      simpa only [K, brickworkMoment, Complex.re_sum, Complex.one_re] using
        congrArg Complex.re (sum_twoCopySectorKernel_circuitMoment hq
          (brickworkSchedule m (h + 1)) y)
    have hsupport : ∀ x y, π y ≠ 0 → π x = 0 → K x y = 0 := by
      intro x y hy hx
      exact brickwork_re_support hq hn (brickworkSchedule m (h + 1)) b x y hy hx
    have hreverse : ∀ x y, π x ≠ 0 → π y ≠ 0 → R x y = π x / π y * K y x := by
      intro x y hx hy
      dsimp only [R, π, K]
      rw [brickwork_adjoint_re hq, haar_re_ratio hq hn x y b hx hy]
    have hχ' : ∀ x, π x ≠ 0 → chiSquared (fun y => K y x) π ≤ ε := by
      intro x hx
      dsimp only [K, π]
      rw [← haar_re_column_eq hq hn x b ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn x b).mp hx)]
      exact hχ x
    have hπa : π a ≠ 0 := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a b).mpr hab
    have hπb : π b ≠ 0 := (twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn b b).mpr rfl
    have hbnd := abs_weighted_reverse_mul_div_sub_one_le_of_support K R π
      hπ hπsum hKsum hsupport hreverse hχ' a b hπa hπb
    have hp := congrFun (congrFun (brickwork_halfWord_re hq m h) a) b
    change (twoCopySectorKernel q (brickworkMoment q 2 m (2 * h + 1)) a b).re =
      (R * K) a b at hp
    change |_ - π a| ≤ ε * π a
    rw [hp]
    have heq : (R * K) a b - π a = ((R * K) a b / π a - 1) * π a := by
      field_simp [hπa]
    rw [heq, abs_mul, abs_of_nonneg (hπ a)]
    exact mul_le_mul_of_nonneg_right hbnd (hπ a)
  · rw [brickworkMoment,
      twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne q _ a b hab,
      haar_re_eq_weight hq hn a b, ite_eq_right hab]
    simp

end SchurWeyl.BrickworkDesign
