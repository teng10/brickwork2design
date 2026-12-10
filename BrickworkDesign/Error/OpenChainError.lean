/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Error.OptimalError
import BrickworkDesign.Circuit.OpenBrickwork
import BrickworkDesign.Circuit.LocalTransitions

/-!
# Operator expansion and optimal error for the open chain

The odd-depth open circuit starts and ends with a complete matching, giving
an expansion in `P_a` and `Π_a` valid for every input. Interior even layers leave
the end sites idle. The matrix `Λ̃` is the transition matrix of
`(circuit (h+1)).dual`, the trace dual of the first `h+1` layers.

The remaining statements specialize the generic results in `DiagonalError`,
`CompletePositivity` and `OptimalError`. The optimal relative CP error is both
the maximum absolute diagonal relative error and the maximum column χ² divergence.
Both input parities are included.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open SchurWeyl.Circuits
namespace SchurWeyl.BrickworkDesign

/-! ### Operator expansion of the open odd-depth circuit -/

/-- If `ΦL` and `ΦT` expand in the family `v` with coefficient functionals `e`,
then `ΦL ∘ ΦR ∘ ΦT` has the same expansion, with coefficient matrix equal to the
product of the three coefficient matrices. -/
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

/-- The first open layer is the full unshifted matching, the one-layer periodic
circuit. -/
private theorem first_layer_eq (q m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    circuit 1 = (List.ofFn fun g : Fin m =>
      Φ ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs m 0).toEmbedding)).prod := by
  intro Φ circuit
  simp only [circuit, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.val_zero]

private theorem first_layer_dual (q m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    (circuit 1).dual = circuit 1 := by
  intro Φ circuit
  have hl := first_layer_eq q m
  change circuit 1 = _ at hl
  rw [hl]
  exact dual_prod_momentOp_of_disjoint q 2 _ (pairwise_disjoint_sites (ringPairs m 0))

private theorem first_layer_mul_self (q m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    circuit 1 * circuit 1 = circuit 1 := by
  intro Φ circuit
  have hl := first_layer_eq q m
  change circuit 1 = _ at hl
  rw [hl]
  exact prod_momentOp_mul_self_of_disjoint q 2 _ (pairwise_disjoint_sites (ringPairs m 0))

private theorem first_layer_mem_span {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (b : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    circuit 1 (bitstringProjector q b) ∈
      Submodule.span ℂ (Set.range fun a : Fin (2 * m) → Bool => bitstringProjector q a) := by
  intro Φ circuit
  have hl := first_layer_eq q m
  change circuit 1 = _ at hl
  rw [hl]
  exact prod_momentOp_bitstringProjector_mem_span hq _ b

/-- Every nonempty open circuit starts with the full matching, which is idempotent. -/
private theorem first_layer_mul_open (q m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let periodicCircuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let openCircuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    periodicCircuit 1 * openCircuit (h + 1) =
      openCircuit (h + 1) := by
  intro Φ periodicCircuit openCircuit
  have h0 : (List.ofFn fun g => momentOp 2 ((haarProb (q ^ 2)).map
      (localGate q (openLayer m ((0 : Fin (h + 1)) : ℕ) g)))).prod =
      periodicCircuit 1 := by
    have hl := first_layer_eq q m
    change periodicCircuit 1 = _ at hl
    rw [hl]
    rfl
  have hself : periodicCircuit 1 * periodicCircuit 1 = periodicCircuit 1 :=
    first_layer_mul_self q m
  dsimp only [openCircuit, Φ]
  simp only [List.ofFn_succ, List.prod_cons]
  rw [h0, ← mul_assoc, hself]

/-- The odd-depth open channel is compressed on both sides by the full matching. -/
private theorem first_layer_sandwich (q m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let periodicCircuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
        Φ ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m t).toEmbedding)).prod).prod
    let openCircuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    periodicCircuit 1 * openCircuit (2 * h + 1) *
        periodicCircuit 1 = openCircuit (2 * h + 1) := by
  intro Φ periodicCircuit openCircuit
  have hW : periodicCircuit 1 * openCircuit (h + 1) = openCircuit (h + 1) :=
    first_layer_mul_open q m h
  have hdual : (openCircuit (h + 1)).dual * periodicCircuit 1 =
      (openCircuit (h + 1)).dual := by
    have hfirst : (periodicCircuit 1).dual = periodicCircuit 1 := first_layer_dual q m
    rw [← hfirst, ← MatrixMap.dual_mul, hW]
  have hhalf : openCircuit (h + 1) * (openCircuit (h + 1)).dual =
      openCircuit (2 * h + 1) := openBrickworkMoment_mul_dual_self q 2 m h
  rw [← hhalf, ← mul_assoc (periodicCircuit 1), hW, mul_assoc, hdual]

/-- The odd-depth channel identity gives the matrix factorization
`Λ = Λ_W * Λ_{W.dual}`, where `W` is the moment of the first `h+1` layers.
Thus the right factor is the paper's `Λ̃`, with chronological column evolution. -/
private theorem openBrickworkMoment_transitionMatrix_mul_dual_self {q : ℕ} (hq : 2 ≤ q) (m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    transitionMatrix q (circuit (2 * h + 1)) =
      transitionMatrix q (circuit (h + 1)) *
        transitionMatrix q (circuit (h + 1)).dual := by
  intro Φ circuit
  have hhalf : circuit (h + 1) * (circuit (h + 1)).dual = circuit (2 * h + 1) :=
    openBrickworkMoment_mul_dual_self q 2 m h
  rw [← hhalf]
  apply transitionMatrix_mul_of_mem_span hq
  intro b
  dsimp only [circuit, Φ]
  rw [openBrickworkMoment_dual q 2 m (h + 1)]
  exact prod_momentOp_bitstringProjector_mem_span hq _ b

/-! ### Open-chain theorems -/

/-- The exact expansion `Φ(X) = 2⁻ⁿ ∑_{a,b} Λ(a,b) Tr(P_b X) Π_a`
for every input matrix `X`. The odd-depth open circuit starts and ends with a
complete matching, which supplies absorption on both sides. -/
theorem openBrickworkMoment_operator_expansion {q : ℕ} (hq : 2 ≤ q) (m h : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let openCircuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    openCircuit (2 * h + 1) X =
      ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
        (transitionMatrix q (openCircuit (2 * h + 1)) a b *
          (bitstringProjector q b * X).trace) •
          ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) := by
  intro Φ openCircuit
  let periodicCircuit := fun depth : ℕ =>
    (List.ofFn fun t : Fin depth => (List.ofFn fun g : Fin m =>
      Φ ((Function.Embedding.sectR g (Fin 2)).trans
        (ringPairs m t).toEmbedding)).prod).prod
  have hsandwich : periodicCircuit 1 * openCircuit (2 * h + 1) * periodicCircuit 1 =
      openCircuit (2 * h + 1) := first_layer_sandwich q m h
  have hK : transitionMatrix q (openCircuit (2 * h + 1)) =
      transitionMatrix q (periodicCircuit 1) *
        transitionMatrix q (openCircuit (2 * h + 1)) *
          transitionMatrix q (periodicCircuit 1) := by
    conv_lhs => rw [← hsandwich]
    rw [transitionMatrix_mul_of_mem_span hq _ (periodicCircuit 1)
        (first_layer_mem_span hq m),
      transitionMatrix_mul_of_mem_span hq (periodicCircuit 1)
        (openCircuit (2 * h + 1)) fun b => by
          have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * h + 1)
          change openCircuit (2 * h + 1) = _ at hflat
          rw [hflat]
          exact prod_momentOp_bitstringProjector_mem_span hq _ b]
  have hs := sandwich_expansion (periodicCircuit 1)
    (openCircuit (2 * h + 1)) (periodicCircuit 1)
    (fun b => Matrix.traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (bitstringProjector q b))
    (fun a => (bitstringProjector q a).trace⁻¹ • bitstringProjector q a)
    (transitionMatrix q (periodicCircuit 1))
    (transitionMatrix q (openCircuit (2 * h + 1)))
    (transitionMatrix q (periodicCircuit 1))
    (brickworkMoment_operator_expansion hq m 0) (brickworkMoment_operator_expansion hq m 0)
    (fun d a => (transitionMatrix_eq_trace q _ d a).symm) X
  rw [← hK] at hs
  conv_lhs => rw [← hsandwich]
  exact hs

/-- The diagonal relative error at depth `2*h+1` equals `χ²(Λ̃ e_a ‖ π)`.
Here `Λ̃` is the transition matrix of the trace dual of the first `h+1` layers,
and `π` is the Haar column for `a`, normalized in its parity sector and zero outside it. -/
theorem openBrickworkMoment_diagonal_eq_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    (transitionMatrix q (circuit (2 * h + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1 =
      chiSquared
        (fun x => (transitionMatrix q (circuit (h + 1)).dual x a).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) := by
  intro Φ circuit
  exact
    transitionMatrix_diagonal_eq_chiSquared_of_factorization hq (by omega)
      (openBrickworkMoment_dual q 2 m (h + 1)) (openBrickworkMoment_transitionMatrix_mul_dual_self hq m h)
      a

/-- Uniform bounds on `χ²(Λ̃ e_a ‖ π)` imply all entrywise relative bounds.
Both input parities are included; opposite-parity entries vanish. No reversibility
of `Λ̃` is assumed. -/
theorem openBrickworkMoment_entrywise_le_of_chiSquared {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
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
      (openBrickworkMoment_dual q 2 m (h + 1)) (openBrickworkMoment_transitionMatrix_mul_dual_self hq m h)
      hχ a b

/-- Entrywise relative bounds on the actual transition matrix imply both CP-order
inequalities for the odd-depth open-chain circuit and arbitrary ancillas. -/
theorem openBrickworkMoment_cp_of_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    ∀ (_hK : ∀ a b : Fin (2 * m) → Bool,
      |(transitionMatrix q (circuit (2 * h + 1)) a b).re -
          (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
        ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re),
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  intro Φ circuit hK
  have hexp := openBrickworkMoment_operator_expansion hq m h
  let sites := (List.ofFn fun t : Fin (2 * h + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * h + 1)
  change circuit (2 * h + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * h + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * h + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_cp_of_entrywise hq (by omega) sites hexp hK

/-- The relative CP inequalities force every physical transition coefficient bound.
Testing each CP difference on a normalized operator Π_b and taking its overlap with a
positive projector P_a / 2^n proves the converse, without any mixing hypothesis. -/
theorem openBrickworkMoment_entrywise_of_cp {q m : ℕ} (hq : 2 ≤ q)
    (h : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    ∀ (_hCP :
      let C := circuit (2 * h + 1)
      let H := momentOp 2 (haarProb (q ^ (2 * m)))
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)),
    ∀ a b : Fin (2 * m) → Bool,
      |(transitionMatrix q (circuit (2 * h + 1)) a b).re -
          (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
        ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re := by
  intro Φ circuit hCP
  exact
    transitionMatrix_entrywise_of_cp hq _ hCP

/-- For the odd-depth open chain, the manuscript's relative CP inequalities are
exactly the division-free bounds on all transition coefficients. Entries across
parity vanish; no division by a zero Haar coefficient is used. -/
theorem openBrickworkMoment_cp_iff_entrywise {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) (ε : ℝ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    (let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a b : Fin (2 * m) → Bool,
        |(transitionMatrix q (circuit (2 * h + 1)) a b).re -
            (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| ≤
          ε * (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re := by
  intro Φ circuit
  exact
    ⟨openBrickworkMoment_entrywise_of_cp hq h, openBrickworkMoment_cp_of_entrywise hq hm h⟩

/-- A uniform bound on χ²(Λ̃ e_a ‖ π) implies the manuscript's two
relative CP bounds at literal depth `2*h+1`. The mixing estimate remains the
only probabilistic premise; the operator expansion and CP comparison are discharged here. -/
theorem openBrickworkMoment_cp_of_chiSquared {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : ℕ) {ε : ℝ} :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    ∀ (_hχ : ∀ b : Fin (2 * m) → Bool,
      chiSquared
        (fun x => (transitionMatrix q (circuit (h + 1)).dual x b).re)
        (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x b).re) ≤ ε),
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C) := by
  intro Φ circuit hχ
  exact
    openBrickworkMoment_cp_of_entrywise hq hm h
      (openBrickworkMoment_entrywise_le_of_chiSquared hq hm h hχ)

/-- The maximum relative entrywise error is attained and is the least error satisfying
both relative complete-positivity inequalities. Only positive Haar entries are
included: these are precisely the equal-parity pairs. All omitted entries vanish
for both channels, so they impose no constraint and no `0 / 0` convention is used.
The depth is odd, so the circuit starts and ends with the full matching. -/
theorem openBrickworkMoment_optimal_error_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let K := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (circuit (2 * h + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    IsGreatest errors (sSup errors) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} (sSup errors) := by
  intro Φ circuit
  have hexp := openBrickworkMoment_operator_expansion hq m h
  let sites := (List.ofFn fun t : Fin (2 * h + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * h + 1)
  change circuit (2 * h + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * h + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * h + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  rw [hflat] at hexp ⊢
  exact prod_momentOp_optimal_error_isLeast hq (by omega) sites hexp

/-- Entrywise optimality: the infimum of admissible CP errors equals the attained finite
maximum of the relative entrywise errors on the Haar support. -/
theorem openBrickworkMoment_optimal_error_eq {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let K := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (circuit (2 * h + 1)) a b).re
    let J := fun a b : Fin (2 * m) → Bool =>
      (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re
    let errors : Set ℝ := {r | ∃ a b, 0 < J a b ∧ r = |K a b - J a b| / J a b}
    sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)} = sSup errors := by
  intro Φ circuit
  exact
    (openBrickworkMoment_optimal_error_isLeast hq hm h).2.csInf_eq

/-- The paper's operators `P_a = 2^n • bitstringProjector q a` give the same
relative error as the transition entries. The positive-support hypothesis also
proves positivity of the denominator in the paper's trace quotient. -/
theorem openBrickworkMoment_relative_error_eq_trace {q m : ℕ}
    (hq : 2 ≤ q) (h : ℕ) (a b : Fin (2 * m) → Bool)
    (hab : 0 < (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let P := fun c : Fin (2 * m) → Bool =>
      (2 ^ (2 * m) : ℂ) • bitstringProjector q c
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    0 < (P a * H (P b)).trace.re ∧
      |(transitionMatrix q (circuit (2 * h + 1)) a b).re -
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re| /
          (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a b).re =
        ‖(P a * (C (P b) - H (P b))).trace‖ / (P a * H (P b)).trace.re := by
  intro Φ circuit
  let sites := (List.ofFn fun t : Fin (2 * h + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * h + 1)
  change circuit (2 * h + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  rw [hflat]
  exact prod_momentOp_relative_error_eq_trace hq sites a b hab

/-- Relative CP approximation at odd depth is equivalent to a uniform bound on
`χ²(Λ̃ e_a ‖ π)`, where `Λ̃` comes from the trace dual of the first `L+1` layers. -/
theorem openBrickworkMoment_cp_iff_chiSquared_le {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) (ε : ℝ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    (let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)) ↔
      ∀ a : Fin (2 * m) → Bool,
        chiSquared
          (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
          (fun x =>
            (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re) ≤
            ε := by
  intro Φ circuit
  have hexp := openBrickworkMoment_operator_expansion hq m L
  have hK := openBrickworkMoment_transitionMatrix_mul_dual_self hq m L
  let sites := (List.ofFn fun t : Fin (2 * L + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * L + 1)
  change circuit (2 * L + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * L + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * L + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  change transitionMatrix q (circuit (2 * L + 1)) = _ at hK
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_cp_iff_chiSquared_le_of_factorization hq (by omega) sites hexp
    (openBrickworkMoment_dual q 2 m (L + 1)) hK ε

/-- The maximum column divergence `χ²(Λ̃ e_a ‖ π)` is attained and is the least
error satisfying both relative CP inequalities at `2*L+1` matching layers. -/
theorem openBrickworkMoment_chiSquared_max_isLeast {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re)
    IsGreatest (Set.range χ) (sSup (Set.range χ)) ∧
      IsLeast {ε : ℝ |
        MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
        MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
        (sSup (Set.range χ)) := by
  intro Φ circuit
  have hexp := openBrickworkMoment_operator_expansion hq m L
  have hK := openBrickworkMoment_transitionMatrix_mul_dual_self hq m L
  let sites := (List.ofFn fun t : Fin (2 * L + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * L + 1)
  change circuit (2 * L + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * L + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * L + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  change transitionMatrix q (circuit (2 * L + 1)) = _ at hK
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_chiSquared_max_isLeast_of_factorization hq (by omega) sites hexp
    (openBrickworkMoment_dual q 2 m (L + 1)) hK

/-- The optimal relative CP error equals both the attained maximum absolute
diagonal relative error and the maximum `χ²(Λ̃ e_a ‖ π)`. The proof uses the
circuit factorization `Φ = Ψ.dual * Ψ`, not self-duality alone. -/
theorem openBrickworkMoment_optimal_error_eq_diagonal {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (L : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let C := circuit (2 * L + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    let χ := fun a : Fin (2 * m) → Bool => chiSquared
      (fun x => (transitionMatrix q (circuit (L + 1)).dual x a).re)
      (fun x => (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) x a).re)
    let D := fun a : Fin (2 * m) → Bool =>
      |(transitionMatrix q (circuit (2 * L + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1|
    let εopt := sInf {ε : ℝ |
      MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H) ∧
      MatrixMap.IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • H - C)}
    εopt = sSup (Set.range D) ∧ εopt = sSup (Set.range χ) ∧
      IsGreatest (Set.range D) εopt := by
  intro Φ circuit
  have hexp := openBrickworkMoment_operator_expansion hq m L
  have hK := openBrickworkMoment_transitionMatrix_mul_dual_self hq m L
  let sites := (List.ofFn fun t : Fin (2 * L + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * L + 1)
  change circuit (2 * L + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  change ∀ X, circuit (2 * L + 1) X =
    ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
      (transitionMatrix q (circuit (2 * L + 1)) a b * (bitstringProjector q b * X).trace) •
        ((bitstringProjector q a).trace⁻¹ • bitstringProjector q a) at hexp
  change transitionMatrix q (circuit (2 * L + 1)) = _ at hK
  rw [hflat] at hexp hK ⊢
  exact prod_momentOp_optimal_error_eq_diagonal_of_factorization hq (by omega) sites hexp
    (openBrickworkMoment_dual q 2 m (L + 1)) hK

/-- The diagonal relative error, using the manuscript's trace-one
`Π_a = P_a / Tr(P_a)`. The denominator is positive and the complex trace norm
agrees with the absolute relative diagonal coefficient. -/
theorem openBrickworkMoment_diagonal_error_eq_normalized_trace {q m : ℕ}
    (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) (a : Fin (2 * m) → Bool) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let Pi_a := (bitstringProjector q a).trace⁻¹ • bitstringProjector q a
    let C := circuit (2 * h + 1)
    let H := momentOp 2 (haarProb (q ^ (2 * m)))
    0 < (Pi_a * H Pi_a).trace.re ∧
      |(transitionMatrix q (circuit (2 * h + 1)) a a).re /
        (transitionMatrix q (momentOp 2 (haarProb (q ^ (2 * m)))) a a).re - 1| =
        ‖(Pi_a * C Pi_a).trace / (Pi_a * H Pi_a).trace - 1‖ := by
  intro Φ circuit
  let sites := (List.ofFn fun t : Fin (2 * h + 1) => List.ofFn (openLayer m t)).flatten.get
  have hflat := openBrickworkMoment_eq_prod_momentOp q 2 m (2 * h + 1)
  change circuit (2 * h + 1) = (List.ofFn fun i => Φ (sites i)).prod at hflat
  rw [hflat]
  exact prod_momentOp_diagonal_error_eq_normalized_trace hq (by omega) sites a

end SchurWeyl.BrickworkDesign
