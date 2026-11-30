/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.SectorCP
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Optimal relative design error

For every positive-depth periodic brickwork circuit, the smallest error in the
relative complete-positivity inequalities equals the attained finite maximum of
its relative sector errors. The maximum runs over the positive Haar support;
both kernels vanish on the complementary pairs.

At odd depth `2*L+1`, this optimum also equals the attained maximum diagonal
relative error and the maximum χ² of the `L+1`-layer half-word. These are the
manuscript's equations (5) and (6) and its following half-word reduction. The
diagonal reduction uses the half-word factorization, not self-adjointness alone.
The trace identities use exactly the paper's `P_a` and trace-one `Π_a`.
All results use the physical circuit and Haar kernels, with no new definitions.
They are proved for any physical circuit with a full-input sector expansion
(and, for the χ² statements, a half-word factorization), then specialized to
the periodic chain here and to the open chain in `OpenSectors`, through
`brickworkMoment_eq_circuitMoment` and `openBrickworkMoment_eq_circuitMoment`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

private theorem finite_relative_error_maximum {I : Type*} [Finite I]
    (K H : I → ℝ) (hH : ∀ i, 0 ≤ H i)
    (hsupport : ∀ i, H i = 0 → K i = 0) (hpos : ∃ i, 0 < H i) :
    let S : Set ℝ := {r | ∃ i, 0 < H i ∧ r = |K i - H i| / H i}
    IsGreatest S (sSup S) ∧
      ∀ ε : ℝ, sSup S ≤ ε ↔ ∀ i, |K i - H i| ≤ ε * H i := by
  classical
  intro S
  have hfinite : S.Finite := (Set.finite_range (fun i => |K i - H i| / H i)).subset (by
    rintro r ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩)
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨_, i, hi, rfl⟩
  refine ⟨⟨hne.csSup_mem hfinite, fun r hr => le_csSup hfinite.bddAbove hr⟩, ?_⟩
  intro ε
  constructor
  · intro hε i
    by_cases hi : H i = 0
    · simp [hi, hsupport i hi]
    · have hposi : 0 < H i := lt_of_le_of_ne (hH i) (Ne.symm hi)
      exact (div_le_iff₀ hposi).mp
        ((le_csSup hfinite.bddAbove (show |K i - H i| / H i ∈ S from
          ⟨i, hposi, rfl⟩)).trans hε)
  · intro hε
    apply csSup_le hne
    rintro r ⟨i, hi, rfl⟩
    exact (div_le_iff₀ hi).mpr (hε i)


/-! ### Generic circuits -/

/-- For any physical circuit with a full-input sector expansion, the maximum
relative sector error is attained and is the least error satisfying both relative
complete-positivity inequalities. Only positive Haar entries are included: these
are precisely the equal-parity pairs. All omitted entries vanish for both
channels, so they impose no constraint and no `0 / 0` convention is used. -/
theorem circuitMoment_optimal_error_isLeast {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    (hexp : ∀ X : Module.End ℂ (TensV (q ^ n) 2),
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap) X =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (twoCopySectorKernel q (circuitMoment q 2 sites) a b *
            LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
            ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
              twoCopySector q a)) :
    let C := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    let K := fun a b : Fin n → Bool =>
      (twoCopySectorKernel q (circuitMoment q 2 sites) a b).re
    let J := fun a b : Fin n → Bool =>
      (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    IsGreatest errors (sSup errors) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} (sSup errors) := by
  classical
  intro C H K J errors
  have hJ : ∀ a b, 0 ≤ J a b := fun a b =>
    (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq a b)).1
  have hsupp : ∀ a b, J a b = 0 → K a b = 0 := by
    intro a b hab
    have hparity : (∏ i, if a i then (-1 : ℂ) else 1) ≠
        (∏ i, if b i then (-1 : ℂ) else 1) := by
      intro heq
      exact ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a b).mpr heq) hab
    dsimp only [K]
    rw [twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne q _ a b hparity,
      Complex.zero_re]
  have hpos : ∃ p : (Fin n → Bool) × (Fin n → Bool), 0 < J p.1 p.2 := by
    let a : Fin n → Bool := fun _ => false
    refine ⟨(a, a), lt_of_le_of_ne (hJ a a) ?_⟩
    exact Ne.symm ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
  obtain ⟨hmax, hbound⟩ := finite_relative_error_maximum
    (I := (Fin n → Bool) × (Fin n → Bool))
    (fun p => K p.1 p.2) (fun p => J p.1 p.2)
    (fun p => hJ p.1 p.2) (fun p => hsupp p.1 p.2) hpos
  have herr : {r | ∃ p : (Fin n → Bool) × (Fin n → Bool),
      0 < J p.1 p.2 ∧ r = |K p.1 p.2 - J p.1 p.2| / J p.1 p.2} = errors := by
    ext r
    simp only [errors, Set.mem_ofPred_eq, Prod.exists]
  rw [herr] at hmax hbound
  refine ⟨hmax, ?_, ?_⟩
  · apply circuitMoment_cp_of_entrywise hq hn sites hexp
    intro a b
    exact (hbound (sSup errors)).mp le_rfl (a, b)
  · intro ε hε
    apply (hbound ε).mpr
    intro p
    exact twoCopySectorKernel_entrywise_of_cp hq _ hε p.1 p.2

private theorem scaled_sector_trace {n q : ℕ} (hq : 2 ≤ q)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))) (a b : Fin n → Bool) :
    LinearMap.trace ℂ (TensV (q ^ n) 2)
      (((2 ^ n : ℂ) • twoCopySector q a) *
        (endVec.symm.conj T.toLinearMap) ((2 ^ n : ℂ) • twoCopySector q b)) =
      ((2 ^ n : ℂ) ^ 2 *
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) *
          twoCopySectorKernel q T a b := by
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul]
  rw [← twoCopySectorKernel_mul_trace hq]
  ring

/-- For any physical circuit, the paper's unnormalized `P_a = 2^n E_a` gives
exactly the same relative error as the normalized sector kernel. The
positive-support hypothesis also proves that the denominator in the paper's
trace quotient is positive. -/
theorem circuitMoment_relative_error_eq_trace {n q s length : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool)
    (hab : 0 < (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re) :
    let P := fun c : Fin n → Bool => (2 ^ n : ℂ) • twoCopySector q c
    let C := (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    let tr := LinearMap.trace ℂ (TensV (q ^ n) 2)
    0 < (tr (P a * H (P b))).re ∧
      |(twoCopySectorKernel q (circuitMoment q 2 sites) a b).re -
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re| /
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re =
        ‖tr (P a * (C (P b) - H (P b)))‖ / (tr (P a * H (P b))).re := by
  intro P C H tr
  let u := (twoCopySectorKernel q (circuitMoment q 2 sites) a b).re
  let v := (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a b).re
  let c : ℝ := (2 ^ n : ℝ) ^ 2 *
    (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)).re
  have hc : 0 < c := mul_pos (sq_pos_of_pos (pow_pos (by norm_num) _))
    (trace_twoCopySector_re_pos hq b)
  have hscale : ((2 ^ n : ℂ) ^ 2 *
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) = (c : ℂ) := by
    dsimp only [c]
    simp only [trace_twoCopySector_eq_ofReal, Complex.ofReal_re,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hC : tr (P a * C (P b)) = ((c * u : ℝ) : ℂ) := by
    dsimp only [P, C, tr]
    rw [scaled_sector_trace hq, hscale, twoCopySectorKernel_circuitMoment_eq_re hq]
    exact (Complex.ofReal_mul _ _).symm
  have hH : tr (P a * H (P b)) = ((c * v : ℝ) : ℂ) := by
    dsimp only [P, H, tr]
    rw [scaled_sector_trace hq, hscale,
      Complex.eq_re_of_ofReal_le (twoCopySectorKernel_haarMoment_nonneg hq a b)]
    exact (Complex.ofReal_mul _ _).symm
  have hdiff : tr (P a * (C (P b) - H (P b))) = ((c * (u - v) : ℝ) : ℂ) := by
    calc
      _ = tr (P a * C (P b)) - tr (P a * H (P b)) := by
        rw [mul_sub (P a), map_sub]
      _ = _ := by rw [hC, hH, ← Complex.ofReal_sub, ← mul_sub]
  rw [hH, hdiff, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos hc]
  refine ⟨mul_pos hc hab, ?_⟩
  change |u - v| / v = c * |u - v| / (c * v)
  field_simp [hc.ne', show v ≠ 0 from ne_of_gt hab]

/-- For any physical circuit, the diagonal ratio of equation (6) in the trace-one
`Π_a = P_a / Tr(P_a)`. The denominator is positive and the complex trace norm
agrees with the absolute relative diagonal coefficient. -/
theorem circuitMoment_diagonal_error_eq_normalized_trace {n q s length : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n)) (a : Fin n → Bool) :
    let tr := LinearMap.trace ℂ (TensV (q ^ n) 2)
    let Pi_a := (tr (twoCopySector q a))⁻¹ • twoCopySector q a
    let C := (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    0 < (tr (Pi_a * H Pi_a)).re ∧
      |(twoCopySectorKernel q (circuitMoment q 2 sites) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a).re - 1| =
        ‖tr (Pi_a * C Pi_a) / tr (Pi_a * H Pi_a) - 1‖ := by
  intro tr Pi_a C H
  let w := tr (twoCopySector q a)
  have hwpos : 0 < w.re := trace_twoCopySector_re_pos hq a
  have hwreal : w = (w.re : ℂ) := by
    dsimp only [w, tr]
    simp only [trace_twoCopySector_eq_ofReal, Complex.ofReal_re]
  have hw : w ≠ 0 := by
    intro hw
    simp only [hw, Complex.zero_re, lt_self_iff_false] at hwpos
  have htrace (T : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))) :
      tr (Pi_a * (endVec.symm.conj T.toLinearMap) Pi_a) =
        w⁻¹ * twoCopySectorKernel q T a a := by
    change tr ((w⁻¹ • twoCopySector q a) * (endVec.symm.conj T.toLinearMap) Pi_a) = _
    rw [smul_mul_assoc, map_smul]
    exact congrArg (fun z => w⁻¹ * z) (twoCopySectorKernel_eq_trace q T a a).symm
  have hJreal : twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a =
      ((twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (twoCopySectorKernel_haarMoment_nonneg hq a a)
  have hJpos :
      0 < (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a).re := by
    refine lt_of_le_of_ne
      (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq a a)).1 ?_
    exact Ne.symm ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
  constructor
  · change 0 < (tr (Pi_a *
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap) Pi_a)).re
    rw [htrace, hwreal, hJreal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr hwpos) hJpos
  · change _ = ‖tr (Pi_a * (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap) Pi_a) /
      tr (Pi_a *
        (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap) Pi_a) - 1‖
    rw [htrace, htrace, mul_div_mul_left _ _ (inv_ne_zero hw), hJreal,
      twoCopySectorKernel_circuitMoment_eq_re hq,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.ofReal_re]

/-- For a physical circuit with a full-input sector expansion whose sector
matrix factors as `K(W) K(W†)`, with `W†` a physical circuit, relative CP
approximation is exactly a uniform bound on the column χ² divergences of `W†`.
The half-word need not be reversible. -/
theorem circuitMoment_cp_iff_chiSquared_le_of_halfWord {n q s s' length length' : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    (hexp : ∀ X : Module.End ℂ (TensV (q ^ n) 2),
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap) X =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (twoCopySectorKernel q (circuitMoment q 2 sites) a b *
            LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
            ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
              twoCopySector q a))
    {W : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))}
    {sitesW : Fin length' → (Fin s' ↪ Fin n)} (hW : W.adjoint = circuitMoment q 2 sitesW)
    (hK : twoCopySectorKernel q (circuitMoment q 2 sites) =
      twoCopySectorKernel q W * twoCopySectorKernel q W.adjoint) (ε : ℝ) :
    (let C := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a : Fin n → Bool,
        chiSquared (fun x => (twoCopySectorKernel q W.adjoint x a).re)
          (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) x a).re) ≤
            ε := by
  constructor
  · intro hCP a
    have hentry := twoCopySectorKernel_entrywise_of_cp hq _ hCP a a
    have hpos :
        0 < (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a).re := by
      refine lt_of_le_of_ne
        (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq a a)).1 ?_
      exact Ne.symm ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
    have hbound := (div_le_iff₀ hpos).mpr ((le_abs_self _).trans hentry)
    rw [sub_div, div_self hpos.ne',
      twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord hq hn hW hK] at hbound
    exact hbound
  · intro hχ
    exact circuitMoment_cp_of_entrywise hq hn sites hexp
      (twoCopySectorKernel_entrywise_le_of_halfWord hq hn hW hK hχ)

/-- For a half-word circuit as in `circuitMoment_cp_iff_chiSquared_le_of_halfWord`,
the largest column χ² divergence of `W†` is attained and is the least error
satisfying both relative CP inequalities. -/
theorem circuitMoment_chiSquared_max_isLeast_of_halfWord {n q s s' length length' : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    (hexp : ∀ X : Module.End ℂ (TensV (q ^ n) 2),
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap) X =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (twoCopySectorKernel q (circuitMoment q 2 sites) a b *
            LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
            ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
              twoCopySector q a))
    {W : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))}
    {sitesW : Fin length' → (Fin s' ↪ Fin n)} (hW : W.adjoint = circuitMoment q 2 sitesW)
    (hK : twoCopySectorKernel q (circuitMoment q 2 sites) =
      twoCopySectorKernel q W * twoCopySectorKernel q W.adjoint) :
    let C := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    let χ := fun a : Fin n → Bool => chiSquared
      (fun x => (twoCopySectorKernel q W.adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) x a).re)
    IsGreatest (Set.range χ) (sSup (Set.range χ)) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
        (sSup (Set.range χ)) := by
  intro C H χ
  have hfinite := Set.finite_range χ
  have hne := Set.range_nonempty χ
  have hmax : IsGreatest (Set.range χ) (sSup (Set.range χ)) :=
    ⟨hne.csSup_mem hfinite, fun _ h => le_csSup hfinite.bddAbove h⟩
  refine ⟨hmax, ?_, ?_⟩
  · exact (circuitMoment_cp_iff_chiSquared_le_of_halfWord hq hn sites hexp hW hK _).mpr
      (fun a => hmax.2 (Set.mem_range_self a))
  · intro ε hε
    apply csSup_le hne
    rintro _ ⟨a, rfl⟩
    exact (circuitMoment_cp_iff_chiSquared_le_of_halfWord hq hn sites hexp hW hK ε).mp hε a

/-- Equation (6) and the half-word reduction for a half-word circuit as in
`circuitMoment_cp_iff_chiSquared_le_of_halfWord`: the optimal error is both the
attained maximum absolute diagonal relative error and the maximum column χ² of
`W†`. The proof uses the half-word factorization, not self-adjointness alone. -/
theorem circuitMoment_optimal_error_eq_diagonal_of_halfWord {n q s s' length length' : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (sites : Fin length → (Fin s ↪ Fin n))
    (hexp : ∀ X : Module.End ℂ (TensV (q ^ n) 2),
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap) X =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (twoCopySectorKernel q (circuitMoment q 2 sites) a b *
            LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b * X)) •
            ((LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a))⁻¹ •
              twoCopySector q a))
    {W : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))}
    {sitesW : Fin length' → (Fin s' ↪ Fin n)} (hW : W.adjoint = circuitMoment q 2 sitesW)
    (hK : twoCopySectorKernel q (circuitMoment q 2 sites) =
      twoCopySectorKernel q W * twoCopySectorKernel q W.adjoint) :
    let C := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (circuitMoment q 2 sites).toLinearMap)
    let H := (toEndMatrix (q ^ n) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)).toLinearMap)
    let χ := fun a : Fin n → Bool => chiSquared
      (fun x => (twoCopySectorKernel q W.adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) x a).re)
    let D := fun a : Fin n → Bool =>
      |(twoCopySectorKernel q (circuitMoment q 2 sites) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt := by
  intro C H χ D εopt
  obtain ⟨_, hχmin⟩ := circuitMoment_chiSquared_max_isLeast_of_halfWord hq hn sites hexp hW hK
  have hopt : εopt = sSup (Set.range χ) := hχmin.csInf_eq
  have hdiag : ∀ a, D a ≤ sSup (Set.range χ) := by
    intro a
    have he := twoCopySectorKernel_entrywise_of_cp hq _ hχmin.1 a a
    have hpos :
        0 < (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) a a).re := by
      refine lt_of_le_of_ne
        (Complex.nonneg_iff.mp (twoCopySectorKernel_haarMoment_nonneg hq a a)).1 ?_
      exact Ne.symm ((twoCopySectorKernel_haarMoment_re_ne_zero_iff hq hn a a).mpr rfl)
    have hdiv := (div_le_iff₀ hpos).mpr he
    rw [← abs_of_pos hpos, ← abs_div, abs_of_pos hpos, sub_div, div_self hpos.ne'] at hdiv
    exact hdiv
  have hχdiag (a : Fin n → Bool) : χ a ≤ D a := by
    dsimp only [χ, D]
    rw [twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord hq hn hW hK]
    exact le_abs_self _
  have hfinite := Set.finite_range D
  have hne := Set.range_nonempty D
  have heq : sSup (Set.range D) = sSup (Set.range χ) := by
    apply le_antisymm
    · apply csSup_le hne
      rintro _ ⟨a, rfl⟩
      exact hdiag a
    · apply csSup_le (Set.range_nonempty χ)
      rintro _ ⟨a, rfl⟩
      exact (hχdiag a).trans (le_csSup hfinite.bddAbove (Set.mem_range_self a))
  refine ⟨hopt.trans heq.symm, hopt, ?_⟩
  rw [hopt, ← heq]
  exact ⟨hne.csSup_mem hfinite, fun _ h => le_csSup hfinite.bddAbove h⟩

/-! ### Periodic brickwork -/

/-- The maximum relative sector error is attained and is the least error satisfying
both relative complete-positivity inequalities. Only positive Haar entries are
included: these are precisely the equal-parity pairs. All omitted entries vanish
for both channels, so they impose no constraint and no `0 / 0` convention is used.
The depth is positive, as required by the first-layer sector reduction. -/
theorem brickworkMoment_optimal_error_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (depth : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let K := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    IsGreatest errors (sSup errors) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} (sSup errors) := by
  have hexp := brickworkMoment_sector_reduction hq m depth
  rw [brickworkMoment_eq_circuitMoment] at hexp ⊢
  exact circuitMoment_optimal_error_isLeast hq (by omega) _ hexp

/-- Equation (5): the infimum of admissible CP errors equals the attained finite
maximum of the relative sector errors on the Haar support. -/
theorem brickworkMoment_optimal_error_eq {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (depth : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let K := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} = sSup errors := by
  exact (brickworkMoment_optimal_error_isLeast hq hm depth).2.csInf_eq

/-- The paper's unnormalized `P_a = 2^n E_a` gives exactly the same relative
error as the normalized sector kernel. The positive-support hypothesis also
proves that the denominator in the paper's trace quotient is positive. -/
theorem brickworkMoment_relative_error_eq_trace {q m : ℕ}
    (hq : 2 ≤ q) (depth : ℕ) (a b : Fin (2 * m) → Bool)
    (hab : 0 < (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re) :
    let P := fun c : Fin (2 * m) → Bool =>
      (2 ^ (2 * m) : ℂ) • twoCopySector q c
    let C := (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
    let H := (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let tr := LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2)
    0 < (tr (P a * H (P b))).re ∧
      |(twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a b).re -
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| /
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re =
        ‖tr (P a * (C (P b) - H (P b)))‖ / (tr (P a * H (P b))).re := by
  rw [brickworkMoment_eq_circuitMoment]
  exact circuitMoment_relative_error_eq_trace hq _ a b hab

/-- For the manuscript's odd-depth circuit, relative CP approximation is
exactly a uniform bound on the physical half-word column χ² divergences.
The `L+1`-layer half-word need not be reversible. -/
theorem brickworkMoment_cp_iff_chiSquared_le {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) (ε : ℝ) :
    (let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a : Fin (2 * m) → Bool,
        chiSquared
          (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (L + 1)).adjoint x a).re)
          (fun x =>
            (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) ≤
            ε := by
  have hexp := brickworkMoment_sector_reduction hq m (2 * L)
  have hK := brickworkMoment_sectorKernel_halfWord hq m L
  rw [brickworkMoment_eq_circuitMoment q 2 m (2 * L + 1)] at hexp hK ⊢
  exact circuitMoment_cp_iff_chiSquared_le_of_halfWord hq (by omega) _ hexp
    (brickworkMoment_adjoint q 2 m (L + 1)) hK ε

/-- The largest half-word χ² divergence is attained and is the least error
satisfying the manuscript's two CP inequalities at `2*L+1` matching layers. -/
theorem brickworkMoment_chiSquared_max_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (L + 1)).adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re)
    IsGreatest (Set.range χ) (sSup (Set.range χ)) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
        (sSup (Set.range χ)) := by
  have hexp := brickworkMoment_sector_reduction hq m (2 * L)
  have hK := brickworkMoment_sectorKernel_halfWord hq m L
  rw [brickworkMoment_eq_circuitMoment q 2 m (2 * L + 1)] at hexp hK ⊢
  exact circuitMoment_chiSquared_max_isLeast_of_halfWord hq (by omega) _ hexp
    (brickworkMoment_adjoint q 2 m (L + 1)) hK

/-- Equation (6) and the half-word reduction: the optimal error is both the
attained maximum absolute diagonal relative error and the maximum half-word χ².
The proof uses the circuit's half-word factorization, not self-adjointness alone. -/
theorem brickworkMoment_optimal_error_eq_diagonal {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (brickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (twoCopySectorKernel q (brickworkMoment q 2 m (L + 1)).adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re)
    let D := fun a : Fin (2 * m) → Bool =>
      |(twoCopySectorKernel q (brickworkMoment q 2 m (2 * L + 1)) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt := by
  have hexp := brickworkMoment_sector_reduction hq m (2 * L)
  have hK := brickworkMoment_sectorKernel_halfWord hq m L
  rw [brickworkMoment_eq_circuitMoment q 2 m (2 * L + 1)] at hexp hK ⊢
  exact circuitMoment_optimal_error_eq_diagonal_of_halfWord hq (by omega) _ hexp
    (brickworkMoment_adjoint q 2 m (L + 1)) hK

/-- The diagonal ratio in equation (6), using the manuscript's trace-one
`Π_a = P_a / Tr(P_a)`. The denominator is positive and the complex trace norm
agrees with the absolute relative diagonal coefficient. -/
theorem brickworkMoment_diagonal_error_eq_normalized_trace {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (depth : ℕ) (a : Fin (2 * m) → Bool) :
    let tr := LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2)
    let Pi_a := (tr (twoCopySector q a))⁻¹ • twoCopySector q a
    let C := (endVec.symm.conj (brickworkMoment q 2 m (depth + 1)).toLinearMap)
    let H := (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    0 < (tr (Pi_a * H Pi_a)).re ∧
      |(twoCopySectorKernel q (brickworkMoment q 2 m (depth + 1)) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a a).re - 1| =
        ‖tr (Pi_a * C Pi_a) / tr (Pi_a * H Pi_a) - 1‖ := by
  rw [brickworkMoment_eq_circuitMoment]
  exact circuitMoment_diagonal_error_eq_normalized_trace hq (by omega) _ a

end SchurWeyl.BrickworkDesign
