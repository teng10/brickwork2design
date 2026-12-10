/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.Brickwork

/-!
# Open-chain brickwork geometry and moments

The manuscript's open chain: the odd layer is the full matching
`(0,1), (2,3), ..., (2m-2, 2m-1)`, and the even layer is
`(1,2), (3,4), ..., (2m-3, 2m-2)`, which leaves the end sites `0` and `2m-1`
idle. Lean sites are numbered from `0`, so the manuscript's pair `(i, i+1)` is
the Lean pair `(i-1, i)`. Both open layers are prefixes of the periodic
matchings `ringPairs m t`; the open even layer omits the wrap pair `(2m-1, 0)`.

As for the periodic chain, each layer moment is the product of the per-gate Haar
moments `Φ`. Moments follow LeanHaar's Heisenberg convention: the first physical
layer is the leftmost factor. The Schrödinger direction is the trace dual
`MatrixMap.dual`.
-/

namespace SchurWeyl.Circuits

noncomputable section
open MeasureTheory

/-- Flattening the actual layer gates gives the same product of local moments. -/
theorem openBrickworkMoment_eq_prod_momentOp (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get
    circuit depth = (List.ofFn fun i => Φ (sites i)).prod := by
  intro Φ circuit sites
  change _ = (List.ofFn (Φ ∘ (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn,
    Function.comp_def, circuit]

/-- The independently sampled gates have the product channel. -/
theorem momentOp_openBrickwork (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get
    momentOp k ((Measure.pi (fun _ => haarProb (q ^ 2))).map
      (fun samples => (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod)) =
      circuit depth := by
  intro Φ circuit sites
  have h := openBrickworkMoment_eq_prod_momentOp q k m depth
  change circuit depth = (List.ofFn fun i => Φ (sites i)).prod at h
  rw [h]
  exact momentOp_circuit q k sites

@[simp] theorem openBrickworkMoment_zero (q k m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    circuit 0 = 1 := by
  intro Φ circuit
  simp [circuit]

/-- Adding a later layer composes its Heisenberg moment on the right. -/
theorem openBrickworkMoment_succ (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    circuit (depth + 1) = circuit depth *
      (List.ofFn fun g => Φ (openLayer m depth g)).prod := by
  intro Φ circuit
  dsimp only [circuit]
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, List.prod_append, List.prod_singleton,
    Fin.val_last, Fin.val_castSucc]

/-- The trace dual is the product for the reversed gate list. -/
theorem openBrickworkMoment_dual (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get
    (circuit depth).dual = (List.ofFn fun i => Φ (sites i.rev)).prod := by
  intro Φ circuit sites
  have h := openBrickworkMoment_eq_prod_momentOp q k m depth
  change circuit depth = (List.ofFn fun i => Φ (sites i)).prod at h
  rw [h]
  exact dual_prod_momentOp q k sites

/-- An open layer moment depends only on the parity of the layer index. -/
private theorem prod_momentOp_openLayer_congr (q k m : ℕ) {t t' : ℕ} (h : t % 2 = t' % 2) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    (List.ofFn fun g => Φ (openLayer m t g)).prod =
      (List.ofFn fun g => Φ (openLayer m t' g)).prod := by
  intro Φ
  have hlen : (if t % 2 = 0 then m else m - 1) = if t' % 2 = 0 then m else m - 1 := by rw [h]
  have hpairs : ringPairs m t = ringPairs m t' := by
    unfold ringPairs
    rw [h]
  rw [List.ofFn_congr hlen]
  simp only [openLayer, hpairs]
  rfl

/-- The moment of the first `h+1` layers times its trace dual equals the moment
of all `2*h+1` layers, namely the paper's `Ψ.dual * Ψ`. -/
theorem openBrickworkMoment_mul_dual_self (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    circuit (h + 1) * (circuit (h + 1)).dual = circuit (2 * h + 1) := by
  intro Φ circuit
  exact prod_ofFn_mul_dual_self (fun t => (List.ofFn fun g => Φ (openLayer m t g)).prod)
    (fun t => dual_prod_momentOp_of_disjoint q k _ (openLayer_pairwise_disjoint m t))
    (fun t => prod_momentOp_mul_self_of_disjoint q k _ (openLayer_pairwise_disjoint m t))
    (fun _ _ ht => prod_momentOp_openLayer_congr q k m ht) h

/-- Subtracting Haar gives `(Ψ - Φ_Haar).dual * (Ψ - Φ_Haar)`.
The trace dual here agrees with the Hilbert–Schmidt adjoint, so this is positive
as a Hilbert–Schmidt operator. The identity does not assert complete positivity. -/
theorem openBrickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod
    let H := momentOp k (haarProb (q ^ (2 * m)))
    circuit (2 * h + 1) - H =
      (circuit (h + 1) - H) * (circuit (h + 1) - H).dual := by
  intro Φ circuit H
  have hmoment := momentOp_openBrickwork q k m (h + 1)
  change _ = circuit (h + 1) at hmoment
  have hword : circuit (h + 1) * (circuit (h + 1)).dual = circuit (2 * h + 1) :=
    openBrickworkMoment_mul_dual_self q k m h
  have hright : circuit (h + 1) * H = H := by
    rw [← hmoment]
    exact momentOp_mul_haar k _
  have hleft : H * (circuit (h + 1)).dual = H := by
    rw [← hmoment, dual_momentOp]
    exact momentOp_haar_mul k _
  symm
  rw [MatrixMap.dual_sub, dual_momentOp_haar, sub_mul, mul_sub, mul_sub,
    hword, hright, hleft, momentOp_haar_idempotent, sub_self, sub_zero]

end

end SchurWeyl.Circuits
