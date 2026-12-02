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

/-- The gates of matching layer `t` in the open chain, as a prefix of the
periodic matching: all `m` pairs when `t` is even, and the first `m - 1` pairs,
without the wrap pair, when `t` is odd. -/
def openLayer (m t : ℕ) : Fin (if t % 2 = 0 then m else m - 1) → (Fin 2 ↪ Fin (2 * m)) :=
  fun g => (Function.Embedding.sectR (Fin.castLE (by split_ifs <;> omega) g) (Fin 2)).trans
    (ringPairs m t).toEmbedding

noncomputable section
open MeasureTheory

/-- The `k`-copy Heisenberg moment of the open-chain brickwork with `depth` matching
layers: the product of the layer moments, first physical layer leftmost. Each layer
moment is the product of the per-gate Haar moments `Φ` over its pairs. -/
def openBrickworkMoment (q k m depth : ℕ) :
    MatrixMap (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ :=
  let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
    momentOp k ((haarProb (q ^ 2)).map (localGate q block))
  (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod

/-- The gates of one open layer have pairwise disjoint supports. -/
theorem openLayer_pairwise_disjoint (m t : ℕ) :
    Pairwise fun g h => Disjoint (Set.range (openLayer m t g)) (Set.range (openLayer m t h)) :=
  fun _ _ hgh => pairwise_disjoint_sites (ringPairs m t) ((Fin.castLE_injective _).ne hgh)

/-- The open-chain moment is the moment of the single circuit that lists every gate
occurrence, layer by layer in physical order. -/
theorem openBrickworkMoment_eq_prod_momentOp (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get
    openBrickworkMoment q k m depth = (List.ofFn fun i => Φ (sites i)).prod := by
  intro Φ sites
  have hget (L : List (Fin 2 ↪ Fin (2 * m))) :
      (List.ofFn fun i => Φ (L.get i)).prod = (L.map Φ).prod := by
    conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [hget, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  simp only [openBrickworkMoment, List.map_ofFn, Function.comp_def, Φ]

/-- The physical ensemble: independent Haar gates at every gate occurrence of the
open circuit give the open-chain moment. -/
theorem momentOp_openBrickwork (q k m depth : ℕ) :
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get
    momentOp k ((Measure.pi (fun _ => haarProb (q ^ 2))).map
      (fun samples => (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod)) =
      openBrickworkMoment q k m depth := by
  intro sites
  rw [openBrickworkMoment_eq_prod_momentOp]
  exact momentOp_circuit q k sites

@[simp] theorem openBrickworkMoment_zero (q k m : ℕ) : openBrickworkMoment q k m 0 = 1 := by
  simp [openBrickworkMoment]

/-- The open-chain moment is the product of its layer moments, first layer leftmost. -/
theorem openBrickworkMoment_layers (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    openBrickworkMoment q k m depth =
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (openLayer m t g)).prod).prod :=
  rfl

/-- Adding one later layer composes its Heisenberg moment on the right. -/
theorem openBrickworkMoment_succ (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    openBrickworkMoment q k m (depth + 1) =
      openBrickworkMoment q k m depth * (List.ofFn fun g => Φ (openLayer m depth g)).prod := by
  dsimp only
  rw [openBrickworkMoment_layers, List.ofFn_succ', openBrickworkMoment_layers,
    List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

/-- The trace dual of the open-chain moment is the circuit with the reversed gate list. -/
theorem openBrickworkMoment_dual (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get
    (openBrickworkMoment q k m depth).dual = (List.ofFn fun i => Φ (sites i.rev)).prod := by
  intro Φ sites
  rw [openBrickworkMoment_eq_prod_momentOp]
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

/-- The trace dual of a product of matrix maps is the reversed product of the duals. -/
private theorem dual_prod_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : Fin d → MatrixMap ι ι ℂ) :
    MatrixMap.dual (List.ofFn g).prod = (List.ofFn fun i => MatrixMap.dual (g i.rev)).prod := by
  induction d with
  | zero => exact MatrixMap.dual_one
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, MatrixMap.dual_mul, ih, List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]

/-- A word in trace self-dual idempotent letters that depend only on parity: the
first `h+1` letters followed by their trace dual give the word of length `2*h+1`. -/
private theorem prod_ofFn_mul_dual_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ → MatrixMap ι ι ℂ) (hdual : ∀ t, MatrixMap.dual (f t) = f t)
    (hmul : ∀ t, f t * f t = f t) (hpar : ∀ t t', t % 2 = t' % 2 → f t = f t') (h : ℕ) :
    (List.ofFn fun t : Fin (h + 1) => f t).prod *
        MatrixMap.dual (List.ofFn fun t : Fin (h + 1) => f t).prod =
      (List.ofFn fun t : Fin (2 * h + 1) => f t).prod := by
  have hsucc : (List.ofFn fun t : Fin (h + 1) => f t).prod =
      (List.ofFn fun t : Fin h => f t).prod * f h := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rfl
  have hrev : MatrixMap.dual (List.ofFn fun t : Fin h => f t).prod =
      (List.ofFn fun i : Fin h => f (h + 1 + i)).prod := by
    rw [dual_prod_ofFn]
    refine congrArg (fun g : Fin h → MatrixMap ι ι ℂ => (List.ofFn g).prod)
      (funext fun i => ?_)
    rw [hdual]
    apply hpar
    have := i.isLt
    simp only [Fin.val_rev]
    omega
  have hlong : (List.ofFn fun t : Fin (2 * h + 1) => f t).prod =
      (List.ofFn fun t : Fin (h + 1) => f t).prod *
        (List.ofFn fun i : Fin h => f (h + 1 + i)).prod := by
    rw [show 2 * h + 1 = (h + 1) + h by omega, List.ofFn_add, List.prod_append]
    rfl
  rw [hlong, ← hrev, hsucc, MatrixMap.dual_mul, hdual, mul_assoc, ← mul_assoc (f h), hmul,
    ← mul_assoc]

/-- The first `h+1` layers form an exact half-word for depth `2*h+1`: the
palindrome is the half-word's Heisenberg moment followed by its trace dual. -/
theorem openBrickworkMoment_mul_dual_self (q k m h : ℕ) :
    openBrickworkMoment q k m (h + 1) * (openBrickworkMoment q k m (h + 1)).dual =
      openBrickworkMoment q k m (2 * h + 1) := by
  let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
    momentOp k ((haarProb (q ^ 2)).map (localGate q block))
  exact prod_ofFn_mul_dual_self (fun t => (List.ofFn fun g => Φ (openLayer m t g)).prod)
    (fun t => dual_prod_momentOp_of_disjoint q k _ (openLayer_pairwise_disjoint m t))
    (fun t => prod_momentOp_mul_self_of_disjoint q k _ (openLayer_pairwise_disjoint m t))
    (fun _ _ ht => prod_momentOp_openLayer_congr q k m ht) h

/-- The centered half-word square, as for the periodic chain. -/
theorem openBrickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let H := momentOp k (haarProb (q ^ (2 * m)))
    openBrickworkMoment q k m (2 * h + 1) - H =
      (openBrickworkMoment q k m (h + 1) - H) *
        (openBrickworkMoment q k m (h + 1) - H).dual := by
  intro H
  have hright : openBrickworkMoment q k m (h + 1) * H = H := by
    rw [← momentOp_openBrickwork]
    exact momentOp_mul_haar k _
  have hleft : H * (openBrickworkMoment q k m (h + 1)).dual = H := by
    rw [← momentOp_openBrickwork, dual_momentOp]
    exact momentOp_haar_mul k _
  symm
  rw [MatrixMap.dual_sub, dual_momentOp_haar, sub_mul, mul_sub, mul_sub,
    openBrickworkMoment_mul_dual_self, hright, hleft, momentOp_haar_idempotent, sub_self,
    sub_zero]

end

end SchurWeyl.Circuits
