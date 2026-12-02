/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.Layer
import BrickworkDesign.Circuit.SitePermutation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Periodic brickwork geometry and moments

`ringPairs m t` describes the ordered pairs in matching layer `t` of a ring with
`2 * m` sites. Even-numbered layers use `(0,1), (2,3), ...`; odd-numbered layers
shift these pairs by one site, including the ordered boundary pair `(2*m-1,0)`.
The index `t` starts at zero: the manuscript calls the unshifted matching "odd"
and the shifted matching "even". The inverse equivalence supplies the gate
containing a site.

As in the manuscript, `brickworkMoment` composes the moments of `depth` matching
layers. Each layer is the product of the per-gate Haar moments `Φ`, LeanHaar's
binding for a placed gate. Moments follow LeanHaar's Heisenberg convention
`O ↦ U† O U`, so the first physical layer is the leftmost factor.
`brickworkMoment_eq_prod_momentOp` identifies it with the moment of the single
circuit that lists every gate occurrence layer by layer, with an independent Haar
sample at each occurrence, including repeated supports. The empty register and
zero-depth circuit are allowed.

The Schrödinger direction is Physlib's trace dual `MatrixMap.dual`. Moments commute
with `ᴴ`, so on them it agrees with the Hilbert–Schmidt adjoint.
-/

namespace MatrixMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace dual reverses products. -/
theorem dual_mul (Φ Ψ : MatrixMap ι ι ℂ) : (Φ * Ψ).dual = Ψ.dual * Φ.dual := by
  apply dual_unique
  intro A B
  rw [Module.End.mul_apply, Dual.trace_eq Φ (Ψ A) B, Dual.trace_eq Ψ A (Φ.dual B),
    Module.End.mul_apply]

/-- The trace dual of the identity map is the identity. -/
theorem dual_one : (1 : MatrixMap ι ι ℂ).dual = 1 :=
  dual_unique _ _ fun _ _ => rfl

/-- The trace dual commutes with subtraction. -/
theorem dual_sub (Φ Ψ : MatrixMap ι ι ℂ) : (Φ - Ψ).dual = Φ.dual - Ψ.dual := by
  apply dual_unique
  intro A B
  simp only [LinearMap.sub_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Dual.trace_eq]

end MatrixMap

namespace SchurWeyl.Circuits

/-- The ordered pairs in matching layer `t`, starting with the unshifted matching. -/
def ringPairs (m t : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  ((finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m * 2)).trans
    (finCongr (Nat.mul_comm m 2))).trans ((finRotate (2 * m)) ^ (t % 2))

@[simp] theorem ringPairs_two_mul (m t : ℕ) : ringPairs m (2 * t) = ringPairs m 0 := by
  simp [ringPairs]

@[simp] theorem ringPairs_two_mul_add_one (m t : ℕ) :
    ringPairs m (2 * t + 1) = ringPairs m 1 := by simp [ringPairs]

-- The embedding of one pair is an ordinary restriction of the covering equivalence.
local notation "matching(" m ", " t ")" => (fun g : Fin m =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2))
    (Equiv.toEmbedding (ringPairs m t)))

noncomputable section
open MeasureTheory
open scoped Matrix

/-- The full `k`-copy moment of a periodic circuit with `depth` matching layers: the
product of the layer moments, first physical layer leftmost. Each layer moment is the
product of the per-gate Haar moments `Φ` over its pairs. -/
def brickworkMoment (q k m depth : ℕ) :
    MatrixMap (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ :=
  let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
    momentOp k ((haarProb (q ^ 2)).map (localGate q block))
  (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod

/-- The brickwork moment is the moment of the single circuit that lists every gate
occurrence, layer by layer in physical order. -/
theorem brickworkMoment_eq_prod_momentOp (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    brickworkMoment q k m depth = (List.ofFn fun i => Φ (sites i)).prod := by
  intro Φ sites
  have hget (L : List (Fin 2 ↪ Fin (2 * m))) :
      (List.ofFn fun i => Φ (L.get i)).prod = (L.map Φ).prod := by
    conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [hget, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  simp only [brickworkMoment, List.map_ofFn, Function.comp_def, Φ]

/-- Scalar matrix entries of the physical product-Haar ensemble, for every input matrix. -/
theorem brickworkChannel_entry (q k m depth : ℕ)
    (X : Matrix (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ)
    (i j : Fin k → Fin (q ^ (2 * m))) :
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    brickworkMoment q k m depth X i j =
      ∫ samples,
        let U := (List.ofFn fun a => localGate q (sites a) (samples a)).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => U.val)
        (Vᴴ * X * V) i j
        ∂Measure.pi (fun _ => haarProb (q ^ 2)) := by
  intro sites
  rw [brickworkMoment_eq_prod_momentOp]
  exact prod_momentOp_apply_entry q k sites X i j

/-- Independent sampled gates give the compositional brickwork moment. -/
theorem momentOp_brickwork (q k m depth : ℕ) :
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    momentOp k ((Measure.pi (fun _ => haarProb (q ^ 2))).map
      (fun samples => (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod)) =
      brickworkMoment q k m depth := by
  intro sites
  rw [brickworkMoment_eq_prod_momentOp]
  exact momentOp_circuit q k sites

@[simp] theorem brickworkMoment_zero (q k m : ℕ) : brickworkMoment q k m 0 = 1 := by
  simp [brickworkMoment]

/-- Evaluate the circuit by composing its successive matching-layer moments. In the
Heisenberg picture the first physical layer is the leftmost factor. -/
theorem brickworkMoment_layers (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m depth =
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod :=
  rfl

/-- The trace dual of the brickwork moment is the circuit with the reversed gate list. -/
theorem brickworkMoment_dual (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    (brickworkMoment q k m depth).dual = (List.ofFn fun i => Φ (sites i.rev)).prod := by
  intro Φ sites
  rw [brickworkMoment_eq_prod_momentOp]
  exact dual_prod_momentOp q k sites

/-- The moment of any matching layer is the covering-layer Weingarten expansion. -/
theorem prod_momentOp_ringPairs {k : ℕ} (q m t : ℕ) (hk : k ≤ q ^ 2)
    (X : Matrix (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ) :
    let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin k) =>
      matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ 2))))))
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    (List.ofFn fun g => Φ (matching(m, t) g)).prod X =
      ∑ σ : Fin m → Equiv.Perm (Fin k), ∑ π : Fin m → Equiv.Perm (Fin k),
        ((∏ g, G⁻¹ (σ g) (π g)) *
          ((sitePerm q (fun i => π ((ringPairs m t).symm i).1))ᴴ * X).trace) •
            sitePerm q (fun i => σ ((ringPairs m t).symm i).1) := by
  intro G Φ
  simpa only [← sitePerm_piProd q (ringPairs m t)] using
    prod_momentOp_eq_weingarten_sum q hk (ringPairs m t) X

/-- A depth-two circuit: the unshifted matching acts first, so its Heisenberg
moment is the left factor. -/
theorem brickworkMoment_two (q k m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m 2 =
      (List.ofFn fun g => Φ (matching(m, 0) g)).prod *
        (List.ofFn fun g => Φ (matching(m, 1) g)).prod := by
  dsimp only
  rw [brickworkMoment_layers]
  simp [List.ofFn_succ]

/-- Adding one later matching layer composes its Heisenberg moment on the right. -/
theorem brickworkMoment_succ (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m (depth + 1) =
      brickworkMoment q k m depth * (List.ofFn fun g => Φ (matching(m, depth) g)).prod := by
  dsimp only
  rw [brickworkMoment_layers, List.ofFn_succ', brickworkMoment_layers]
  simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.val_last,
    Fin.val_castSucc]

/-- The odd-depth word is the manuscript's `(odd * even)^h * odd`. -/
theorem brickworkMoment_odd (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m (2 * h + 1) =
      ((List.ofFn fun g => Φ (matching(m, 0) g)).prod *
        (List.ofFn fun g => Φ (matching(m, 1) g)).prod) ^ h *
          (List.ofFn fun g => Φ (matching(m, 0) g)).prod := by
  dsimp only
  induction h with
  | zero => simp [brickworkMoment_succ]
  | succ h ih =>
    have hdepth : 2 * (h + 1) + 1 = (2 * h + 1) + 1 + 1 := by omega
    have hodd : ringPairs m (2 * h + 1 + 1) = ringPairs m 0 := by
      simp [ringPairs, Nat.add_mod]
    have e2 := brickworkMoment_succ q k m (2 * h + 1 + 1)
    have e1 := brickworkMoment_succ q k m (2 * h + 1)
    simp only [hodd, ringPairs_two_mul_add_one] at e1 e2
    rw [hdepth, e2, e1, ih, pow_succ _ h]
    simp only [mul_assoc]

private theorem prod_ofFn_add {M : Type*} [Monoid M]
    (f : ℕ → M) (a b : ℕ) :
    (List.ofFn (fun i : Fin (a + b) => f i.val)).prod =
      (List.ofFn (fun i : Fin a => f i.val)).prod *
        (List.ofFn (fun i : Fin b => f (a + i.val))).prod := by
  simp only [List.ofFn_add, List.prod_append]
  rfl

private theorem matching_prod_dual (q k m : ℕ) {length : ℕ}
    (layers : Fin length → ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    ((List.ofFn (fun i => (List.ofFn fun g => Φ (matching(m, layers i) g)).prod)).prod).dual =
      (List.ofFn (fun i => (List.ofFn fun g => Φ (matching(m, layers i.rev) g)).prod)).prod := by
  intro Φ
  induction length with
  | zero => exact MatrixMap.dual_one
  | succ length ih =>
    rw [List.ofFn_succ, List.prod_cons, MatrixMap.dual_mul, List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih, dual_prod_momentOp_of_disjoint q k _
      (pairwise_disjoint_sites (ringPairs m (layers 0)))]

/-- The first `h+1` layers form an exact half-word for depth `2*h+1`: the
palindrome is the half-word's Heisenberg moment followed by its trace dual. The
dual is the Heisenberg moment of the last `h+1` layers. -/
theorem brickworkMoment_mul_dual_self (q k m h : ℕ) :
    brickworkMoment q k m (h + 1) * (brickworkMoment q k m (h + 1)).dual =
      brickworkMoment q k m (2 * h + 1) := by
  let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
    momentOp k ((haarProb (q ^ 2)).map (localGate q block))
  have hreverse :
      (List.ofFn (fun i : Fin h =>
        (List.ofFn fun g => Φ (matching(m, h + 1 + i.val) g)).prod)).prod =
          (brickworkMoment q k m h).dual := by
    rw [brickworkMoment_layers, matching_prod_dual]
    apply congrArg (fun f : Fin h → _ => (List.ofFn f).prod)
    funext i
    have hpar : (h + 1 + i.val) % 2 = i.rev.val % 2 := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    have he : ringPairs m (h + 1 + i.val) = ringPairs m i.rev.val := by
      simp only [ringPairs, hpar]
    simp only [he, Φ]
  have hlong : brickworkMoment q k m (2 * h + 1) =
      brickworkMoment q k m (h + 1) * (brickworkMoment q k m h).dual := by
    rw [brickworkMoment_layers]
    rw [show 2 * h + 1 = (h + 1) + h by omega,
      prod_ofFn_add (fun t => (List.ofFn fun g => Φ (matching(m, t) g)).prod) (h + 1) h,
      hreverse, ← brickworkMoment_layers]
  rw [hlong]
  have hdual : (brickworkMoment q k m (h + 1)).dual =
      (List.ofFn fun g => Φ (matching(m, h) g)).prod * (brickworkMoment q k m h).dual := by
    rw [brickworkMoment_succ, MatrixMap.dual_mul,
      dual_prod_momentOp_of_disjoint q k _ (pairwise_disjoint_sites (ringPairs m h))]
  rw [hdual, brickworkMoment_succ, mul_assoc,
    ← mul_assoc (List.ofFn fun g => Φ (matching(m, h) g)).prod,
    prod_momentOp_mul_self_of_disjoint q k _ (pairwise_disjoint_sites (ringPairs m h)), mul_assoc]

/-- The centered half-word square. Moments commute with `ᴴ`, so here the trace dual is
the Hilbert–Schmidt adjoint and the right side is Hilbert–Schmidt positive; this is not
a CP assertion. -/
theorem brickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let H := momentOp k (haarProb (q ^ (2 * m)))
    brickworkMoment q k m (2 * h + 1) - H =
      (brickworkMoment q k m (h + 1) - H) * (brickworkMoment q k m (h + 1) - H).dual := by
  intro H
  have hright : brickworkMoment q k m (h + 1) * H = H := by
    rw [← momentOp_brickwork]
    exact momentOp_mul_haar k _
  have hleft : H * (brickworkMoment q k m (h + 1)).dual = H := by
    rw [← momentOp_brickwork, dual_momentOp]
    exact momentOp_haar_mul k _
  symm
  rw [MatrixMap.dual_sub, dual_momentOp_haar, sub_mul, mul_sub, mul_sub,
    brickworkMoment_mul_dual_self, hright, hleft, momentOp_haar_idempotent, sub_self, sub_zero]

end

end SchurWeyl.Circuits
