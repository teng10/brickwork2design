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
open MeasureTheory InnerProductSpace
namespace SchurWeyl.Circuits

private theorem swap_actOn {d : ℕ} (X : Module.End ℂ (TensV d 2))
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    𝔽 d * actOn X U = actOn (𝔽 d * X) U := by
  have hc := permAction_diagAction_comm (d := d) (Equiv.swap (0 : Fin 2) 1)
    (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ)))
  change 𝔽 d * diagAction d 2 _ = diagAction d 2 _ * 𝔽 d at hc
  change 𝔽 d * (_ * (X * _)) = _ * ((𝔽 d * X) * _)
  rw [← mul_assoc, hc, mul_assoc, mul_assoc]

private theorem actOn_smul {d k : ℕ} (c : ℂ) (X : Module.End ℂ (TensV d k))
    (U : Matrix.unitaryGroup (Fin d) ℂ) : actOn (c • X) U = c • actOn X U := by
  change _ * ((c • X) * _) = c • (_ * (X * _))
  rw [smul_mul_assoc, mul_smul_comm]

/-- Tensor-square unitary conjugation cannot change the sector parity. -/
theorem twoCopySectorKernel_vecActOn_eq_zero_of_parity_ne {n : ℕ} (q : ℕ)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
      (∏ i, if b i then (-1 : ℂ) else 1)) :
    twoCopySectorKernel q (vecActOn (k := 2) U) a b = 0 := by
  have htrace : LinearMap.trace ℂ (TensV (q ^ n) 2)
      (twoCopySector q a * actOn (twoCopySector q b) U) = 0 := by
    have hs := congrArg (fun X => LinearMap.trace ℂ (TensV (q ^ n) 2)
      (twoCopySector q a * X)) (swap_actOn (twoCopySector q b) U)
    rw [← mul_assoc, twoCopySector_mul_swap, swap_mul_twoCopySector,
      actOn_smul, smul_mul_assoc, mul_smul_comm] at hs
    simp only [map_smul, smul_eq_mul] at hs
    exact (mul_eq_mul_right_iff.mp hs).resolve_left hab
  simp only [twoCopySectorKernel, Matrix.of_apply, map_smul, vecActOn_endVec,
    inner_smul_right, inner_endVec_twoCopySector_eq_trace, htrace, mul_zero]

private theorem circuitMoment_one {s n length : ℕ} (q : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    circuitMoment q 2 sites (endVec (1 : Module.End ℂ (TensV (q ^ n) 2))) = endVec 1 := by
  rw [← integral_vecActOn_circuit, ContinuousLinearMap.integral_apply
    (integrable_vecActOn_circuit q 2 sites)]
  have hu (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) :
      vecActOn (k := 2) U (endVec (1 : Module.End ℂ (TensV (q ^ n) 2))) = endVec 1 := by
    rw [vecActOn_endVec]
    congr 1
    change _ ∘ₗ LinearMap.id ∘ₗ _ = _
    rw [LinearMap.id_comp, diagAction_unitary_left]
    rfl
  simp only [hu]
  simp

private theorem weighted_sector_sum {n q : ℕ} (hq : 2 ≤ q)
    (T : (EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ] EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n)))))
    (hT : T (endVec (1 : Module.End ℂ (TensV (q ^ n) 2))) = endVec 1)
    (a : Fin n → Bool) :
    (∑ b, twoCopySectorKernel q T a b *
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) =
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) := by
  have hw (b : Fin n → Bool) : LinearMap.trace ℂ (TensV (q ^ n) 2)
      (twoCopySector q b) ≠ 0 := by
    intro h
    have hp := trace_twoCopySector_re_pos hq b
    simp only [h, Complex.zero_re, lt_self_iff_false] at hp
  have he : (∑ b : Fin n → Bool, endVec (twoCopySector q b)) = endVec 1 := by
    rw [← map_sum endVec, sum_twoCopySector]
  simp only [twoCopySectorKernel, Matrix.of_apply, map_smul, inner_smul_right]
  simp_rw [mul_right_comm _ _ (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q _)),
    inv_mul_cancel₀ (hw _), one_mul]
  rw [← inner_sum, ← map_sum, he, hT, inner_endVec_twoCopySector_eq_trace, mul_one]


/-- Independent local-Haar circuits preserve the global two-copy sector parity,
including schedules with overlapping gates or uncovered sites. -/
theorem twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne {s n length : ℕ}
    (q : ℕ) (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
      (∏ i, if b i then (-1 : ℂ) else 1)) :
    twoCopySectorKernel q (circuitMoment q 2 sites) a b = 0 := by
  rw [← integral_vecActOn_circuit, twoCopySectorKernel_integral q _
    (integrable_vecActOn_circuit q 2 sites)]
  simp only [twoCopySectorKernel_vecActOn_eq_zero_of_parity_ne q _ a b hab,
    integral_zero]

/-- The sector dimensions are invariant weights for every physical circuit.
This is unitality expressed in the existing normalized sector coordinates. -/
theorem sum_twoCopySectorKernel_circuitMoment_mul_trace {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a : Fin n → Bool) :
    (∑ b, twoCopySectorKernel q (circuitMoment q 2 sites) a b *
      LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) =
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) :=
  weighted_sector_sum hq _ (circuitMoment_one q sites) a

private theorem same_parity_weighted_sum {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a c : Fin n → Bool) :
    (∑ b : Fin n → Bool with
        (∏ i, if b i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
      twoCopySectorKernel q (circuitMoment q 2 sites) a b *
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
      then LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) else 0 := by
  classical
  rw [Finset.sum_filter]
  by_cases hac : (∏ i, if a i then (-1 : ℂ) else 1) =
      (∏ i, if c i then (-1 : ℂ) else 1)
  · rw [ite_eq_left hac]
    rw [← sum_twoCopySectorKernel_circuitMoment_mul_trace hq sites a]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hbc
    · rfl
    · have hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
          (∏ i, if b i then (-1 : ℂ) else 1) := fun h => hbc (h.symm.trans hac)
      rw [twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne q sites a b hab, zero_mul]
  · rw [ite_eq_right hac]
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hbc
    · have hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
          (∏ i, if b i then (-1 : ℂ) else 1) := fun h => hac (h.trans hbc)
      rw [twoCopySectorKernel_circuitMoment_eq_zero_of_parity_ne q sites a b hab, zero_mul]
    · rfl

/-- Each parity-conditioned trace law is stationary for every local-Haar circuit.
The law is written explicitly so no second probability or parity carrier is introduced. -/
theorem twoCopySectorKernel_circuitMoment_stationary_parity {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a c : Fin n → Bool) :
    (∑ b : Fin n → Bool,
      twoCopySectorKernel q (circuitMoment q 2 sites) a b *
        (if (∏ i, if b i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
        then LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b) /
          (∑ d : Fin n → Bool with
            (∏ i, if d i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
            LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q d)) else 0)) =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
      then LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) /
        (∑ d : Fin n → Bool with
          (∏ i, if d i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
          LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q d)) else 0 := by
  classical
  simp_rw [mul_ite, ← mul_div_assoc, mul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_div, same_parity_weighted_sum hq sites a c]
  split_ifs <;> simp

/-- Haar equilibrium columns are fixed by the actual circuit sector matrix.
This is matrix multiplication of the existing coefficient matrices, not an
assumption that arbitrary reduced circuit kernels compose. -/
theorem twoCopySectorKernel_circuitMoment_mul_integral_vecActOn {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) :
    twoCopySectorKernel q (circuitMoment q 2 sites) *
      twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) =
        twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ n)) := by
  by_cases hn : 0 < n
  · ext a c
    rw [Matrix.mul_apply]
    simp_rw [twoCopySectorKernel_haarMoment_eq_parityWeight hq hn]
    exact twoCopySectorKernel_circuitMoment_stationary_parity hq sites a c
  · have hn0 : n = 0 := by omega
    subst n
    ext a c
    have h (b c : Fin 0 → Bool) :
        twoCopySectorKernel q (circuitMoment q 2 sites) b c = 1 := by
      have hs := sum_twoCopySectorKernel_circuitMoment hq sites c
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
    twoCopySectorKernel q (circuitMoment q 2 sites) a b =
      (LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q a) /
        LinearMap.trace ℂ (TensV (q ^ n) 2) (twoCopySector q b)) *
          twoCopySectorKernel q (circuitMoment q 2 sites) b a := by
  have h := twoCopySectorKernel_circuitMoment_adjoint hq sites a b
  rwa [circuitMoment_adjoint_of_disjoint q sites hdisj] at h

end SchurWeyl.Circuits
