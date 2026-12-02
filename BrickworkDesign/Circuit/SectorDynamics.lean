/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.CircuitStochastic
import BrickworkDesign.Circuit.HaarSectors

/-!
# Parity and equilibrium of physical sector dynamics

The global copy swap commutes with every tensor-square unitary. Its eigenvalue
on `twoCopySector q a` is the product of the bit signs, so actual local-Haar
circuits preserve the manuscript's sector parity. Completeness and unitality
then give invariant trace weights, normalized separately within each parity.

The statements use the existing sector coefficient matrix and explicit weights;
no parity carrier or probability-law definition is introduced. They hold for
empty, partial and overlapping schedules. Only the detailed-balance theorem
requires disjoint supports, because a general circuit need not be reversible.
-/

noncomputable section
open scoped BigOperators Matrix
open MeasureTheory
namespace SchurWeyl.Circuits

/-- The copy swap commutes with conjugation by a tensor-square unitary. -/
private theorem swap_conj {d : ℕ} (X : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    let V := Matrix.piProd fun _ : Fin 2 => (U : Matrix (Fin d) (Fin d) ℂ)
    𝔽 d * (Vᴴ * X * V) = Vᴴ * (𝔽 d * X) * V := by
  intro V
  have hc : Commute (𝔽 d) Vᴴ := by
    simp only [V, Matrix.conjTranspose_piProd]
    exact permMatrix_commute_piProd _ _
  rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc (Vᴴ) (𝔽 d) X]

/-- Tensor-square unitary conjugation cannot change the sector parity. -/
theorem twoCopySectorKernel_momentOp_dirac_eq_zero_of_parity_ne {n : ℕ} (q : ℕ)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
      (∏ i, if b i then (-1 : ℂ) else 1)) :
    twoCopySectorKernel q (momentOp 2 (Measure.dirac U)) a b = 0 := by
  let V := Matrix.piProd fun _ : Fin 2 => (U : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ)
  have htrace : (twoCopySector q a * (Vᴴ * twoCopySector q b * V)).trace = 0 := by
    have hs := congrArg (fun X => (twoCopySector q a * X).trace)
      (swap_conj (twoCopySector q b) U)
    rw [← mul_assoc, twoCopySector_mul_swap, swap_mul_twoCopySector, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at hs
    exact (mul_eq_mul_right_iff.mp hs).resolve_left hab
  rw [twoCopySectorKernel_eq_trace, momentOp_dirac, map_smul, MatrixMap.conj_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.trace_smul, htrace, smul_zero]

/-- A unital map has the sector traces as invariant weights. -/
private theorem weighted_sector_sum {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (hT : T 1 = 1)
    (a : Fin n → Bool) :
    (∑ b, twoCopySectorKernel q T a b * (twoCopySector q b).trace) =
      (twoCopySector q a).trace := by
  simp_rw [twoCopySectorKernel_mul_trace hq]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← map_sum, sum_twoCopySector, hT, Matrix.mul_one]

/-- Independent local-Haar circuits preserve the global two-copy sector parity,
including schedules with overlapping gates or uncovered sites. -/
theorem twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne {s n length : ℕ}
    (q : ℕ) (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
      (∏ i, if b i then (-1 : ℂ) else 1)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b = 0 := by
  intro Φ
  rw [← momentOp_circuit q 2 sites, twoCopySectorKernel_integral q]
  simp only [twoCopySectorKernel_momentOp_dirac_eq_zero_of_parity_ne q _ a b hab,
    integral_zero]

/-- The sector dimensions are invariant weights for every physical circuit.
This is unitality expressed in the existing normalized sector coordinates. -/
theorem sum_twoCopySectorKernel_prod_momentOp_mul_trace {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (∑ b, twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b *
      (twoCopySector q b).trace) = (twoCopySector q a).trace := by
  intro Φ
  refine weighted_sector_sum hq _ ?_ a
  rw [← momentOp_circuit q 2 sites]
  exact momentOp_one 2 _

private theorem same_parity_weighted_sum {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a c : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (∑ b : Fin n → Bool with
        (∏ i, if b i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
      twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b *
        (twoCopySector q b).trace) =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
      then (twoCopySector q a).trace else 0 := by
  intro Φ
  classical
  rw [Finset.sum_filter]
  by_cases hac : (∏ i, if a i then (-1 : ℂ) else 1) =
      (∏ i, if c i then (-1 : ℂ) else 1)
  · rw [ite_eq_left hac]
    rw [← sum_twoCopySectorKernel_prod_momentOp_mul_trace hq sites a]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hbc
    · rfl
    · have hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
          (∏ i, if b i then (-1 : ℂ) else 1) := fun h => hbc (h.symm.trans hac)
      rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q sites a b hab, zero_mul]
  · rw [ite_eq_right hac]
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hbc
    · have hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
          (∏ i, if b i then (-1 : ℂ) else 1) := fun h => hac (h.trans hbc)
      rw [twoCopySectorKernel_prod_momentOp_eq_zero_of_parity_ne q sites a b hab, zero_mul]
    · rfl

/-- Each parity-conditioned trace law is stationary for every local-Haar circuit.
The law is written explicitly so no second probability or parity carrier is introduced. -/
theorem twoCopySectorKernel_prod_momentOp_stationary_parity {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a c : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (∑ b : Fin n → Bool,
      twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b *
        (if (∏ i, if b i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
        then (twoCopySector q b).trace /
          (∑ d : Fin n → Bool with
            (∏ i, if d i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
            (twoCopySector q d).trace) else 0)) =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
      then (twoCopySector q a).trace /
        (∑ d : Fin n → Bool with
          (∏ i, if d i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
          (twoCopySector q d).trace) else 0 := by
  intro Φ
  classical
  simp_rw [mul_ite, ← mul_div_assoc, mul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_div, same_parity_weighted_sum hq sites a c]
  split_ifs <;> simp

/-- Haar equilibrium columns are fixed by the actual circuit sector matrix.
This is matrix multiplication of the existing coefficient matrices, not an
assumption that arbitrary reduced circuit kernels compose. -/
theorem twoCopySectorKernel_prod_momentOp_mul_haarMoment {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod *
      twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) =
        twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) := by
  intro Φ
  by_cases hn : 0 < n
  · ext a c
    rw [Matrix.mul_apply]
    simp_rw [twoCopySectorKernel_haarMoment_eq_parityWeight hq hn]
    exact twoCopySectorKernel_prod_momentOp_stationary_parity hq sites a c
  · have hn0 : n = 0 := by omega
    subst n
    ext a c
    have h (b c : Fin 0 → Bool) :
        twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod b c = 1 := by
      have hs := sum_twoCopySectorKernel_prod_momentOp hq sites c
      dsimp only at hs
      rw [Fintype.sum_unique] at hs
      rwa [Subsingleton.elim b default]
    simp only [Matrix.mul_apply, Fintype.sum_unique, h, one_mul]
    congr 1
    exact Subsingleton.elim _ _

/-- A disjoint matching satisfies the paper's detailed balance in trace weights.
The statement includes partial matchings; overlapping schedules need not be reversible. -/
theorem twoCopySectorKernel_detailedBalance_of_disjoint {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod a b =
      ((twoCopySector q a).trace / (twoCopySector q b).trace) *
        twoCopySectorKernel q (List.ofFn fun i => Φ (sites i)).prod b a := by
  intro Φ
  have h := twoCopySectorKernel_dual hq (List.ofFn fun i => Φ (sites i)).prod a b
  rwa [dual_prod_momentOp_of_disjoint q 2 sites hdisj] at h

end SchurWeyl.Circuits
