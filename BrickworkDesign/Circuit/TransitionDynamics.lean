/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.CircuitStochastic
import BrickworkDesign.Circuit.HaarTransition

/-!
# Parity preservation and the stationary distribution

The global copy swap commutes with every tensor-square unitary and acts on
`P_a` by `(-1)^|a|`. Local-Haar circuits therefore preserve bitstring parity.
Unitality makes `Tr(P_a / 2^n)` invariant weights; normalizing them within each
parity sector gives the paper's stationary distribution `π`.

Empty, incomplete and overlapping schedules are allowed. Detailed balance is
proved for disjoint supports; a general circuit need not be reversible.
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

/-- Tensor-square unitary conjugation cannot change the bitstring parity. -/
theorem transitionMatrix_momentOp_dirac_eq_zero_of_parity_ne {n : ℕ} (q : ℕ)
    (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
      (∏ i, if b i then (-1 : ℂ) else 1)) :
    transitionMatrix q (momentOp 2 (Measure.dirac U)) a b = 0 := by
  let V := Matrix.piProd fun _ : Fin 2 => (U : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ)
  have htrace : (bitstringProjector q a * (Vᴴ * bitstringProjector q b * V)).trace = 0 := by
    have hs := congrArg (fun X => (bitstringProjector q a * X).trace)
      (swap_conj (bitstringProjector q b) U)
    rw [← mul_assoc, bitstringProjector_mul_swap, swap_mul_bitstringProjector, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at hs
    exact (mul_eq_mul_right_iff.mp hs).resolve_left hab
  rw [transitionMatrix_eq_trace, momentOp_dirac, map_smul, MatrixMap.conj_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.trace_smul, htrace, smul_zero]

/-- A unital map has the projector traces as invariant weights. -/
private theorem weighted_projector_sum {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (hT : T 1 = 1)
    (a : Fin n → Bool) :
    (∑ b, transitionMatrix q T a b * (bitstringProjector q b).trace) =
      (bitstringProjector q a).trace := by
  simp_rw [transitionMatrix_mul_trace hq]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← map_sum, sum_bitstringProjector, hT, Matrix.mul_one]

/-- Independent local-Haar circuits preserve the global bitstring parity,
including schedules with overlapping gates or uncovered sites. -/
theorem transitionMatrix_prod_momentOp_eq_zero_of_parity_ne {s n length : ℕ}
    (q : ℕ) (sites : Fin length → (Fin s ↪ Fin n)) (a b : Fin n → Bool)
    (hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
      (∏ i, if b i then (-1 : ℂ) else 1)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b = 0 := by
  intro Φ
  rw [← momentOp_circuit q 2 sites, transitionMatrix_integral q]
  simp only [transitionMatrix_momentOp_dirac_eq_zero_of_parity_ne q _ a b hab,
    integral_zero]

/-- The projector traces are invariant weights for every physical circuit.
This is unitality expressed in the existing coefficients in the Π_a basis. -/
theorem sum_transitionMatrix_prod_momentOp_mul_trace {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (∑ b, transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b *
      (bitstringProjector q b).trace) = (bitstringProjector q a).trace := by
  intro Φ
  refine weighted_projector_sum hq _ ?_ a
  rw [← momentOp_circuit q 2 sites]
  exact momentOp_one 2 _

private theorem same_parity_weighted_sum {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a c : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (∑ b : Fin n → Bool with
        (∏ i, if b i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
      transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b *
        (bitstringProjector q b).trace) =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
      then (bitstringProjector q a).trace else 0 := by
  intro Φ
  classical
  rw [Finset.sum_filter]
  by_cases hac : (∏ i, if a i then (-1 : ℂ) else 1) =
      (∏ i, if c i then (-1 : ℂ) else 1)
  · rw [ite_eq_left hac]
    rw [← sum_transitionMatrix_prod_momentOp_mul_trace hq sites a]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hbc
    · rfl
    · have hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
          (∏ i, if b i then (-1 : ℂ) else 1) := fun h => hbc (h.symm.trans hac)
      rw [transitionMatrix_prod_momentOp_eq_zero_of_parity_ne q sites a b hab, zero_mul]
  · rw [ite_eq_right hac]
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hbc
    · have hab : (∏ i, if a i then (-1 : ℂ) else 1) ≠
          (∏ i, if b i then (-1 : ℂ) else 1) := fun h => hac (h.trans hbc)
      rw [transitionMatrix_prod_momentOp_eq_zero_of_parity_ne q sites a b hab, zero_mul]
    · rfl

/-- Each parity-conditioned trace law is stationary for every local-Haar circuit.
The law is written explicitly so no second probability or parity carrier is introduced. -/
theorem transitionMatrix_prod_momentOp_stationary_parity {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) (a c : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    (∑ b : Fin n → Bool,
      transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b *
        (if (∏ i, if b i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
        then (bitstringProjector q b).trace /
          (∑ d : Fin n → Bool with
            (∏ i, if d i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
            (bitstringProjector q d).trace) else 0)) =
      if (∏ i, if a i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1)
      then (bitstringProjector q a).trace /
        (∑ d : Fin n → Bool with
          (∏ i, if d i then (-1 : ℂ) else 1) = (∏ i, if c i then (-1 : ℂ) else 1),
          (bitstringProjector q d).trace) else 0 := by
  intro Φ
  classical
  simp_rw [mul_ite, ← mul_div_assoc, mul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_div, same_parity_weighted_sum hq sites a c]
  split_ifs <;> simp

/-- Haar equilibrium columns are fixed by the actual circuit transition matrix.
This is matrix multiplication of the existing coefficient matrices, not an
assumption that arbitrary coefficient matrices compose. -/
theorem transitionMatrix_prod_momentOp_mul_haarMoment {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod *
      transitionMatrix q (momentOp 2 (haarProb (q ^ n))) =
        transitionMatrix q (momentOp 2 (haarProb (q ^ n))) := by
  intro Φ
  by_cases hn : 0 < n
  · ext a c
    rw [Matrix.mul_apply]
    simp_rw [transitionMatrix_haarMoment_eq_parityWeight hq hn]
    exact transitionMatrix_prod_momentOp_stationary_parity hq sites a c
  · have hn0 : n = 0 := by omega
    subst n
    ext a c
    have h (b c : Fin 0 → Bool) :
        transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod b c = 1 := by
      have hs := sum_transitionMatrix_prod_momentOp hq sites c
      dsimp only at hs
      rw [Fintype.sum_unique] at hs
      rwa [Subsingleton.elim b default]
    simp only [Matrix.mul_apply, Fintype.sum_unique, h, one_mul]
    congr 1
    exact Subsingleton.elim _ _

/-- A disjoint matching satisfies the paper's detailed balance in trace weights.
The statement includes partial matchings; overlapping schedules need not be reversible. -/
theorem transitionMatrix_detailedBalance_of_disjoint {s n length q : ℕ}
    (hq : 2 ≤ q) (sites : Fin length → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (a b : Fin n → Bool) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 2 ((haarProb (q ^ s)).map (localGate q block))
    transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod a b =
      ((bitstringProjector q a).trace / (bitstringProjector q b).trace) *
        transitionMatrix q (List.ofFn fun i => Φ (sites i)).prod b a := by
  intro Φ
  have h := transitionMatrix_dual hq (List.ofFn fun i => Φ (sites i)).prod a b
  rwa [dual_prod_momentOp_of_disjoint q 2 sites hdisj] at h

end SchurWeyl.Circuits
