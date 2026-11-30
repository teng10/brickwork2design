/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.OptimalError
import BrickworkDesign.Circuit.OpenBrickwork
import BrickworkDesign.Circuit.GateSectors

/-!
# Sector reduction, CP comparison and optimal error for the open chain

The open-chain analogues of `SectorReduction`, `SectorHalfWord`, `SectorCP` and
`OptimalError` at odd depth `2*h+1`, including Eqs. (5) and (6). The odd-depth
open circuit starts and ends with the full unshifted matching, which gives the
two-sided sector compression; its interior even layers leave the end sites idle.
The half-word is chronological: `(openBrickworkMoment q 2 m (h+1)).adjoint`.
Apart from the sector expansion, every statement specializes a generic circuit
result of `SectorHalfWord`, `SectorCP` or `OptimalError`, so the periodic and open
chains share one proof.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-! ### Sector expansion of the open odd-depth word -/

/-- A two-sided sector expansion: if `ΦL` and `ΦT` expand in the sector frame `v`
with coefficient functionals `e`, then so does `ΦL ∘ ΦR ∘ ΦT`, and its coefficient
matrix is the product of the three coefficient matrices. -/
private theorem sandwich_expansion {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (ΦL ΦR ΦT : V →ₗ[ℂ] V) (e : ι → V →ₗ[ℂ] ℂ) (v : ι → V) (kL kR kT : Matrix ι ι ℂ)
    (hL : ∀ X, ΦL X = ∑ a, ∑ b, (kL a b * e b X) • v a)
    (hT : ∀ X, ΦT X = ∑ a, ∑ b, (kT a b * e b X) • v a)
    (hR : ∀ d a, e d (ΦR (v a)) = kR d a) (X : V) :
    ΦL (ΦR (ΦT X)) = ∑ c, ∑ b, ((kL * kR * kT) c b * e b X) • v c := by
  have hsum (k : Matrix ι ι ℂ) (Y : V) :
      ∑ a, ∑ b, (k a b * e b Y) • v a = ∑ a, (k *ᵥ fun b => e b Y) a • v a :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_smul]; rfl
  have hRT : (fun d => e d (ΦR (ΦT X))) = kR *ᵥ (kT *ᵥ fun b => e b X) := by
    funext d
    rw [hT, hsum, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, hR]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hL, hsum, hsum, hRT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem conj_mul {n q : ℕ}
    (S T : EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))))
    (X : Module.End ℂ (TensV (q ^ n) 2)) :
    (endVec.symm.conj (S * T).toLinearMap) X =
      (endVec.symm.conj S.toLinearMap) ((endVec.symm.conj T.toLinearMap) X) := by
  simp [LinearEquiv.conj_apply_apply]

/-- The first open layer is the full unshifted matching, the one-layer periodic
circuit. -/
private theorem first_layer_eq (q m : ℕ) :
    brickworkMoment q 2 m 1 = circuitMoment q 2 (fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m 0).toEmbedding) := by
  rw [brickworkMoment_succ, brickworkMoment_zero, one_mul]

private theorem first_layer_adjoint (q m : ℕ) :
    (brickworkMoment q 2 m 1).adjoint = brickworkMoment q 2 m 1 := by
  rw [first_layer_eq]
  exact circuitMoment_adjoint_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m 0))

private theorem first_layer_mul_self (q m : ℕ) :
    brickworkMoment q 2 m 1 * brickworkMoment q 2 m 1 = brickworkMoment q 2 m 1 := by
  rw [first_layer_eq]
  exact circuitMoment_mul_self_of_disjoint q _ (pairwise_disjoint_sites (ringPairs m 0))

/-- Every nonempty open circuit starts with the full matching, which is idempotent. -/
private theorem first_layer_mul_open (q m h : ℕ) :
    brickworkMoment q 2 m 1 * openBrickworkMoment q 2 m (h + 1) =
      openBrickworkMoment q 2 m (h + 1) := by
  have h0 : circuitMoment q 2 (openLayer m ((0 : Fin (h + 1)) : ℕ)) =
      brickworkMoment q 2 m 1 := by
    rw [first_layer_eq]
    rfl
  simp only [openBrickworkMoment_layers, List.ofFn_succ, List.prod_cons]
  rw [h0, ← mul_assoc, first_layer_mul_self]

/-- The odd-depth open word is compressed on both sides by the full matching. -/
private theorem first_layer_sandwich (q m h : ℕ) :
    brickworkMoment q 2 m 1 * openBrickworkMoment q 2 m (2 * h + 1) *
        brickworkMoment q 2 m 1 = openBrickworkMoment q 2 m (2 * h + 1) := by
  have hW := first_layer_mul_open q m h
  have hadj : (openBrickworkMoment q 2 m (h + 1)).adjoint * brickworkMoment q 2 m 1 =
      (openBrickworkMoment q 2 m (h + 1)).adjoint := by
    calc
      _ = (openBrickworkMoment q 2 m (h + 1)).adjoint * (brickworkMoment q 2 m 1).adjoint := by
        rw [first_layer_adjoint]
      _ = (brickworkMoment q 2 m 1 * openBrickworkMoment q 2 m (h + 1)).adjoint :=
        (ContinuousLinearMap.adjoint_comp _ _).symm
      _ = _ := by rw [hW]
  rw [← openBrickworkMoment_mul_adjoint_self, ← mul_assoc (brickworkMoment q 2 m 1), hW,
    mul_assoc, hadj]

/-- The open half-word factorization of sector matrices. The adjoint half-word is a
circuit, so it maps sector vectors into the sector span. -/
private theorem openBrickworkMoment_sectorKernel_halfWord {q : ℕ} (hq : 2 ≤ q) (m h : ℕ) :
    twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) =
      twoCopySectorKernel q (openBrickworkMoment q 2 m (h + 1)) *
        twoCopySectorKernel q (openBrickworkMoment q 2 m (h + 1)).adjoint := by
  rw [← openBrickworkMoment_mul_adjoint_self]
  apply twoCopySectorKernel_mul_of_mem_span hq
  rw [openBrickworkMoment_adjoint]
  exact circuitMoment_twoCopySector_mem_span hq _

/-! ### Open-chain theorems -/

/-- Exact full-input reduction of the odd-depth open-chain circuit to the paper's
normalized two-copy sectors. Input coefficients are `Tr(E_b * X)`; no assumption
that `X` already lies in the sector span is made. The circuit starts and ends with
the full unshifted matching, whose own expansion compresses both sides. -/
theorem openBrickworkMoment_sector_reduction {q : ℕ} (hq : 2 ≤ q) (m h : ℕ)
    (X : Module.End ℂ (TensV (q ^ (2 * m)) 2)) :
    (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap) X =
      ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
        (twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b *
          LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q b * X)) •
          ((LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q a))⁻¹ •
            twoCopySector q a) := by
  have hK : twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) =
      twoCopySectorKernel q (brickworkMoment q 2 m 1) *
        twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) *
          twoCopySectorKernel q (brickworkMoment q 2 m 1) := by
    conv_lhs => rw [← first_layer_sandwich q m h]
    rw [twoCopySectorKernel_mul_of_mem_span hq _ (brickworkMoment q 2 m 1)
        (first_layer_eq q m ▸ circuitMoment_twoCopySector_mem_span hq _),
      twoCopySectorKernel_mul_of_mem_span hq (brickworkMoment q 2 m 1)
        (openBrickworkMoment q 2 m (2 * h + 1))
        (openBrickworkMoment_eq_circuitMoment q 2 m (2 * h + 1) ▸
          circuitMoment_twoCopySector_mem_span hq _)]
  have hs := sandwich_expansion (endVec.symm.conj (brickworkMoment q 2 m 1).toLinearMap)
    (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    (endVec.symm.conj (brickworkMoment q 2 m 1).toLinearMap)
    (fun b => LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) ∘ₗ
      LinearMap.mulLeft ℂ (twoCopySector q b))
    (fun a => (LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2) (twoCopySector q a))⁻¹ •
      twoCopySector q a)
    (twoCopySectorKernel q (brickworkMoment q 2 m 1))
    (twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)))
    (twoCopySectorKernel q (brickworkMoment q 2 m 1))
    (brickworkMoment_sector_reduction hq m 0) (brickworkMoment_sector_reduction hq m 0)
    (fun d a => (twoCopySectorKernel_eq_trace q _ d a).symm) X
  rw [← conj_mul, ← conj_mul, first_layer_sandwich, ← hK] at hs
  exact hs

/-- The diagonal relative error of the open-chain `2*h+1` matching circuit is the
χ² divergence of its chronological `h+1` matching half-word from the Haar law in
that input's parity sector. The half-word is the adjoint of the Heisenberg
moment of the first `h+1` layers. The reference is a Haar column, hence zero in
the other parity. -/
theorem openBrickworkMoment_diagonal_eq_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (a : Fin (2 * m) → Bool) :
    (twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a a).re - 1 =
      chiSquared
        (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (h + 1)).adjoint x a).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) :=
  twoCopySectorKernel_diagonal_eq_chiSquared_of_halfWord hq (by omega)
    (openBrickworkMoment_adjoint q 2 m (h + 1)) (openBrickworkMoment_sectorKernel_halfWord hq m h)
    a

/-- Uniform chronological half-word χ² bounds imply entrywise relative bounds for
the actual odd-depth open-chain circuit. Both parity sectors are included;
cross-parity entries vanish exactly. No reversibility of the half-word is assumed. -/
theorem openBrickworkMoment_entrywise_le_of_chiSquared {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) {ε : ℝ}
    (hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (h + 1)).adjoint x b).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x b).re) ≤ ε)
    (a b : Fin (2 * m) → Bool) :
    |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re -
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
      ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re :=
  twoCopySectorKernel_entrywise_le_of_halfWord hq (by omega)
    (openBrickworkMoment_adjoint q 2 m (h + 1)) (openBrickworkMoment_sectorKernel_halfWord hq m h)
    hχ a b

/-- Entrywise relative bounds on the actual sector matrix imply both CP-order
inequalities for the odd-depth open-chain circuit and arbitrary ancillas. -/
theorem openBrickworkMoment_cp_of_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) {ε : ℝ}
    (hK : ∀ a b : Fin (2 * m) → Bool,
      |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re -
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
        ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  have hexp := openBrickworkMoment_sector_reduction hq m h
  rw [openBrickworkMoment_eq_circuitMoment] at hexp hK ⊢
  exact circuitMoment_cp_of_entrywise hq (by omega) _ hexp hK

/-- The relative CP inequalities force every physical sector coefficient bound.
Testing each CP difference on a normalized sector and taking its overlap with a
positive sector projector proves the converse, without any mixing hypothesis. -/
theorem openBrickworkMoment_entrywise_of_cp {q m : ℕ} (hq : 2 ≤ q)
    (h : ℕ) {ε : ℝ}
    (hCP :
      let C := (toEndMatrix (q ^ (2 * m)) 2).conj
        (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
      let H := (toEndMatrix (q ^ (2 * m)) 2).conj
        (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) :
    ∀ a b : Fin (2 * m) → Bool,
      |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re -
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
        ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re :=
  twoCopySectorKernel_entrywise_of_cp hq _ hCP

/-- For the odd-depth open chain, the manuscript's relative CP inequalities are
exactly the division-free bounds on all sector coefficients. Entries across
parity vanish; no division by a zero Haar coefficient is used. -/
theorem openBrickworkMoment_cp_iff_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (ε : ℝ) :
    (let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a b : Fin (2 * m) → Bool,
        |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re -
            (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| ≤
          ε * (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re :=
  ⟨openBrickworkMoment_entrywise_of_cp hq h, openBrickworkMoment_cp_of_entrywise hq hm h⟩

/-- A uniform physical half-word χ² estimate implies the manuscript's two
relative CP bounds at literal depth `2*h+1`. The mixing estimate remains the
only probabilistic premise; the sector and CP bridges are discharged here. -/
theorem openBrickworkMoment_cp_of_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) {ε : ℝ}
    (hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (h + 1)).adjoint x b).re)
        (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x b).re) ≤ ε) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) :=
  openBrickworkMoment_cp_of_entrywise hq hm h
    (openBrickworkMoment_entrywise_le_of_chiSquared hq hm h hχ)

/-- The maximum relative sector error is attained and is the least error satisfying
both relative complete-positivity inequalities. Only positive Haar entries are
included: these are precisely the equal-parity pairs. All omitted entries vanish
for both channels, so they impose no constraint and no `0 / 0` convention is used.
The depth is odd, so the circuit starts and ends with the full matching. -/
theorem openBrickworkMoment_optimal_error_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let K := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    IsGreatest errors (sSup errors) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} (sSup errors) := by
  have hexp := openBrickworkMoment_sector_reduction hq m h
  rw [openBrickworkMoment_eq_circuitMoment] at hexp ⊢
  exact circuitMoment_optimal_error_isLeast hq (by omega) _ hexp

/-- Equation (5): the infimum of admissible CP errors equals the attained finite
maximum of the relative sector errors on the Haar support. -/
theorem openBrickworkMoment_optimal_error_eq {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let K := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} = sSup errors :=
  (openBrickworkMoment_optimal_error_isLeast hq hm h).2.csInf_eq

/-- The paper's unnormalized `P_a = 2^n E_a` gives exactly the same relative
error as the normalized sector kernel. The positive-support hypothesis also
proves that the denominator in the paper's trace quotient is positive. -/
theorem openBrickworkMoment_relative_error_eq_trace {q m : ℕ}
    (hq : 2 ≤ q) (h : ℕ) (a b : Fin (2 * m) → Bool)
    (hab : 0 < (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re) :
    let P := fun c : Fin (2 * m) → Bool =>
      (2 ^ (2 * m) : ℂ) • twoCopySector q c
    let C := (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let tr := LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2)
    0 < (tr (P a * H (P b))).re ∧
      |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a b).re -
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re| /
          (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a b).re =
        ‖tr (P a * (C (P b) - H (P b)))‖ / (tr (P a * H (P b))).re := by
  rw [openBrickworkMoment_eq_circuitMoment]
  exact circuitMoment_relative_error_eq_trace hq _ a b hab

/-- For the odd-depth open-chain circuit, relative CP approximation is
exactly a uniform bound on the physical half-word column χ² divergences.
The `L+1`-layer half-word need not be reversible. -/
theorem openBrickworkMoment_cp_iff_chiSquared_le {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) (ε : ℝ) :
    (let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a : Fin (2 * m) → Bool,
        chiSquared
          (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (L + 1)).adjoint x a).re)
          (fun x =>
            (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re) ≤
            ε := by
  have hexp := openBrickworkMoment_sector_reduction hq m L
  have hK := openBrickworkMoment_sectorKernel_halfWord hq m L
  rw [openBrickworkMoment_eq_circuitMoment q 2 m (2 * L + 1)] at hexp hK ⊢
  exact circuitMoment_cp_iff_chiSquared_le_of_halfWord hq (by omega) _ hexp
    (openBrickworkMoment_adjoint q 2 m (L + 1)) hK ε

/-- The largest half-word χ² divergence is attained and is the least error
satisfying the manuscript's two CP inequalities at `2*L+1` matching layers. -/
theorem openBrickworkMoment_chiSquared_max_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (L + 1)).adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re)
    IsGreatest (Set.range χ) (sSup (Set.range χ)) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
        (sSup (Set.range χ)) := by
  have hexp := openBrickworkMoment_sector_reduction hq m L
  have hK := openBrickworkMoment_sectorKernel_halfWord hq m L
  rw [openBrickworkMoment_eq_circuitMoment q 2 m (2 * L + 1)] at hexp hK ⊢
  exact circuitMoment_chiSquared_max_isLeast_of_halfWord hq (by omega) _ hexp
    (openBrickworkMoment_adjoint q 2 m (L + 1)) hK

/-- Equation (6) and the half-word reduction: the optimal error is both the
attained maximum absolute diagonal relative error and the maximum half-word χ².
The proof uses the circuit's half-word factorization, not self-adjointness alone. -/
theorem openBrickworkMoment_optimal_error_eq_diagonal {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let C := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (openBrickworkMoment q 2 m (2 * L + 1)).toLinearMap)
    let H := (toEndMatrix (q ^ (2 * m)) 2).conj
      (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (twoCopySectorKernel q (openBrickworkMoment q 2 m (L + 1)).adjoint x a).re)
      (fun x => (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) x a).re)
    let D := fun a : Fin (2 * m) → Bool =>
      |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * L + 1)) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt := by
  have hexp := openBrickworkMoment_sector_reduction hq m L
  have hK := openBrickworkMoment_sectorKernel_halfWord hq m L
  rw [openBrickworkMoment_eq_circuitMoment q 2 m (2 * L + 1)] at hexp hK ⊢
  exact circuitMoment_optimal_error_eq_diagonal_of_halfWord hq (by omega) _ hexp
    (openBrickworkMoment_adjoint q 2 m (L + 1)) hK

/-- The diagonal ratio in equation (6), using the manuscript's trace-one
`Π_a = P_a / Tr(P_a)`. The denominator is positive and the complex trace norm
agrees with the absolute relative diagonal coefficient. -/
theorem openBrickworkMoment_diagonal_error_eq_normalized_trace {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) (a : Fin (2 * m) → Bool) :
    let tr := LinearMap.trace ℂ (TensV (q ^ (2 * m)) 2)
    let Pi_a := (tr (twoCopySector q a))⁻¹ • twoCopySector q a
    let C := (endVec.symm.conj (openBrickworkMoment q 2 m (2 * h + 1)).toLinearMap)
    let H := (endVec.symm.conj (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))).toLinearMap)
    0 < (tr (Pi_a * H Pi_a)).re ∧
      |(twoCopySectorKernel q (openBrickworkMoment q 2 m (2 * h + 1)) a a).re /
        (twoCopySectorKernel q (∫ U, vecActOn (k := 2) U ∂haarProb (q ^ (2 * m))) a a).re - 1| =
        ‖tr (Pi_a * C Pi_a) / tr (Pi_a * H Pi_a) - 1‖ := by
  rw [openBrickworkMoment_eq_circuitMoment]
  exact circuitMoment_diagonal_error_eq_normalized_trace hq (by omega) _ a

end SchurWeyl.BrickworkDesign
