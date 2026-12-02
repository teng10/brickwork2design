/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.SectorReduction
import LeanHaar.Moments.k2Moment

/-!
# Haar equilibrium in two-copy sectors

The existing two-copy Haar formula identifies the sector coefficient with the
paper's trace weight normalized within the input parity sector. Parity is the
product of the existing sector signs; no separate carrier or distribution is
defined. Opposite parity entries vanish exactly.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
namespace SchurWeyl.Circuits

private theorem sector_sign_eq {n : ℕ} (a : Fin n → Bool) :
    (∏ i, if a i then (-1 : ℂ) else 1) = 1 ∨
      (∏ i, if a i then (-1 : ℂ) else 1) = -1 := by
  apply sq_eq_one_iff.mp
  rw [← Finset.prod_pow]
  simp

private theorem haar_sector_formula {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (b : Fin n → Bool) :
    momentOp 2 (haarProb (q ^ n)) ((twoCopySector q b).trace⁻¹ • twoCopySector q b) =
      (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) + ∏ i, if b i then (-1 : ℂ) else 1))⁻¹ •
        (1 + (∏ i, if b i then (-1 : ℂ) else 1) • 𝔽 (q ^ n)) := by
  have hD : 2 ≤ q ^ n := by
    calc 2 ≤ q := hq
         _ ≤ q ^ n := Nat.le_self_pow (by omega) q
  have hD0 : q ^ n ≠ 0 := by omega
  let : Fact (2 ≤ q ^ n) := ⟨hD⟩
  have hw : (twoCopySector q b).trace ≠ 0 := by
    intro h
    have hp := trace_twoCopySector_re_pos hq b
    rw [h] at hp
    norm_num at hp
  rw [k2_moment]
  have hs : 𝔽 (q ^ n) * ((twoCopySector q b).trace⁻¹ • twoCopySector q b) =
      (twoCopySector q b).trace⁻¹ •
        ((∏ i, if b i then (-1 : ℂ) else 1) • twoCopySector q b) := by
    rw [Matrix.mul_smul, swap_mul_twoCopySector]
  rw [hs]
  simp only [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have hD2 : ((q ^ n : ℕ) : ℂ)^2 - 1 ≠ 0 := by
    have hz : (2 : ℤ) ≤ ((q ^ n : ℕ) : ℤ) := by exact_mod_cast hD
    have hz' : ((q ^ n : ℕ) : ℤ)^2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast hz'
  have hD' : ((q ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hD0
  have hDminus : ((q ^ n : ℕ) : ℂ) - 1 ≠ 0 := by
    have hz : (2 : ℤ) ≤ ((q ^ n : ℕ) : ℤ) := by exact_mod_cast hD
    have hz' : ((q ^ n : ℕ) : ℤ) - 1 ≠ 0 := by omega
    exact_mod_cast hz'
  have hDplus : ((q ^ n : ℕ) : ℂ) + 1 ≠ 0 := by
    have hz' : ((q ^ n : ℕ) : ℤ) + 1 ≠ 0 := by omega
    exact_mod_cast hz'
  have hDminus' : -1 + ((q ^ n : ℕ) : ℂ) ≠ 0 := by
    simpa only [sub_eq_add_neg, add_comm] using hDminus
  have hc₁ : (1 - ((q ^ n : ℕ) : ℂ)⁻¹ * (∏ i, if b i then (-1 : ℂ) else 1)) /
      (((q ^ n : ℕ) : ℂ)^2 - 1) =
        (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) + ∏ i, if b i then (-1 : ℂ) else 1))⁻¹ := by
    rcases sector_sign_eq b with hb | hb <;> rw [hb]
    all_goals
      field_simp [hD2, hD', hDminus, hDplus]
      ring_nf
    all_goals
      field_simp [hDminus']
      ring
  have hc₂ : ((∏ i, if b i then (-1 : ℂ) else 1) - ((q ^ n : ℕ) : ℂ)⁻¹) /
      (((q ^ n : ℕ) : ℂ)^2 - 1) =
        (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) + ∏ i, if b i then (-1 : ℂ) else 1))⁻¹ *
          (∏ i, if b i then (-1 : ℂ) else 1) := by
    rcases sector_sign_eq b with hb | hb <;> rw [hb]
    all_goals
      field_simp [hD2, hD', hDminus, hDplus]
      ring_nf
    all_goals
      field_simp [hDminus']
      ring
  have hc : (twoCopySector q b).trace⁻¹ *
      ((∏ i, if b i then (-1 : ℂ) else 1) * (twoCopySector q b).trace) =
      (∏ i, if b i then (-1 : ℂ) else 1) := by
    rw [mul_left_comm, inv_mul_cancel₀ hw, mul_one]
  rw [hc]
  simp only [mul_one]
  rw [hc₁, hc₂]
  simp only [smul_add, smul_smul]


/-- The sector traces in one fixed parity sum to the dimension of that global
symmetric or antisymmetric sector. Each parity is normalized separately. -/
theorem sum_trace_twoCopySector_same_parity {n : ℕ} (q : ℕ) (b : Fin n → Bool) :
    (∑ a : Fin n → Bool with
      (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
        (twoCopySector q a).trace) =
      (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) + ∏ i, if b i then (-1 : ℂ) else 1)) / 2 := by
  classical
  have hall : (∑ a : Fin n → Bool, (twoCopySector q a).trace) = ((q ^ n : ℕ) : ℂ)^2 := by
    rw [← Matrix.trace_sum, sum_twoCopySector, Matrix.trace_one]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hswap : sitePerm q (fun _ : Fin n => Equiv.swap (0 : Fin 2) 1) = 𝔽 (q ^ n) :=
    sitePerm_const _
  have hsign := sitePerm_eq_sum_twoCopySector (n := n) q (fun _ => Equiv.swap 0 1)
  simp only [hswap, decide_true, Bool.and_true] at hsign
  have hweight : (∑ a : Fin n → Bool,
      (∏ i, if a i then (-1 : ℂ) else 1) * (twoCopySector q a).trace) =
        ((q ^ n : ℕ) : ℂ) := by
    have ht := congrArg Matrix.trace hsign
    simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_k2_swap] using ht.symm
  calc
    _ = (∑ a : Fin n → Bool,
        ((twoCopySector q a).trace +
          (∏ i, if b i then (-1 : ℂ) else 1) *
            ((∏ i, if a i then (-1 : ℂ) else 1) * (twoCopySector q a).trace)) / 2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      rcases sector_sign_eq a with ha | ha <;> rcases sector_sign_eq b with hb | hb <;>
        rw [ha, hb] <;> norm_num
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hall, hweight]
      ring

/-- Global two-copy Haar averaging gives the parity-conditioned sector weight.
Rows are output sectors; opposite parity coefficients vanish exactly. -/
theorem twoCopySectorKernel_haarMoment {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (a b : Fin n → Bool) :
    twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) then
        2 * (twoCopySector q a).trace /
          (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) + ∏ i, if b i then (-1 : ℂ) else 1))
      else 0 := by
  rw [twoCopySectorKernel_eq_trace, haar_sector_formula hq hn]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, twoCopySector_mul_swap,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rcases sector_sign_eq a with ha | ha <;> rcases sector_sign_eq b with hb | hb <;>
    rw [ha, hb] <;> split_ifs with h <;> first | ring1 | norm_num at h

/-- In the manuscript's notation, the Haar coefficient is `π(a)` within the
input parity sector and zero otherwise. The common factor `2^n` cancels from
`Tr(P_a) / sum Tr(P)`, so the genuine projectors give exactly the same law. -/
theorem twoCopySectorKernel_haarMoment_eq_parityWeight {n q : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (a b : Fin n → Bool) :
    twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1) then
        (twoCopySector q a).trace /
          (∑ c : Fin n → Bool with
            (∏ i, if c i then (-1 : ℂ) else 1) = (∏ i, if b i then (-1 : ℂ) else 1),
              (twoCopySector q c).trace)
      else 0 := by
  rw [twoCopySectorKernel_haarMoment hq hn, sum_trace_twoCopySector_same_parity]
  simp only [div_div_eq_mul_div, mul_comm (2 : ℂ)]


/-- The paper's exact local four-state `Γ`, indexed by the existing bitstrings.
For equal parity, output `00` has weight α, output `11` has weight β,
and outputs `01` and `10` have weight `1/2`; opposite parity has weight zero. -/
theorem twoCopySectorKernel_haar_two_sites {q : ℕ} (hq : 2 ≤ q)
    (a b : Fin 2 → Bool) :
    twoCopySectorKernel q (momentOp 2 (haarProb (q ^ 2))) a b =
      if (a 0 ^^ a 1) = (b 0 ^^ b 1) then
        if a 0 = a 1 then
          ((q : ℂ) + if a 0 then -1 else 1)^2 / (2 * ((q : ℂ)^2 + 1))
        else 1 / 2
      else 0 := by
  rw [twoCopySectorKernel_haarMoment hq (by decide)]
  simp only [Nat.cast_pow]
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hplus : (q : ℂ)^2 + 1 ≠ 0 := by
    exact_mod_cast (show (q : ℝ)^2 + 1 ≠ 0 by positivity)
  have hminus : (q : ℂ)^2 - 1 ≠ 0 := by
    exact_mod_cast (show (q : ℝ)^2 - 1 ≠ 0 by nlinarith)
  have hminus' : (-1 : ℂ) + (q : ℂ)^2 ≠ 0 := by simpa only [add_comm, sub_eq_add_neg] using hminus
  simp only [trace_twoCopySector, Fin.prod_univ_two]
  cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;>
    norm_num <;>
    field_simp [hq0, hplus, hminus, hminus'] <;> ring_nf <;>
    field_simp [hminus'] <;> ring

end SchurWeyl.Circuits
