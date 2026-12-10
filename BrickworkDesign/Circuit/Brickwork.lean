/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.Layer
import Mathlib.Tactic

/-!
# Periodic brickwork channel identities

The geometry `ringPairs` comes from `LeanHaar.Circuits.Layer`. Channels are
local products of the existing gate moments. The alternating matching moments
are self-dual idempotents, giving the odd-depth identity `Φ = Ψ.dual * Ψ`
and its version after subtracting the global Haar moment. These identities
hold at every moment order.

The index `t` starts at zero: the manuscript calls the unshifted matching odd
and the shifted matching even. Moments use `O ↦ U† O U`, with the first physical
layer as the leftmost factor. The map `Ψ` is the trace dual of the moment of
the first `h+1` layers. On these moments the trace dual `MatrixMap.dual`
agrees with the Hilbert–Schmidt adjoint.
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

noncomputable section
open MeasureTheory
open scoped Matrix

-- The embedding of one pair is a restriction of the covering equivalence.
local notation "matching(" m ", " t ")" => (fun g : Fin m =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2))
    (Equiv.toEmbedding (ringPairs m t)))

/-- Flattening the actual layer gates gives the same product of local moments. -/
theorem brickworkMoment_eq_prod_momentOp (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (matching(m, t.val))).flatten.get
    circuit depth = (List.ofFn fun i => Φ (sites i)).prod := by
  intro Φ circuit sites
  change _ = (List.ofFn (Φ ∘ (List.ofFn fun t : Fin depth => List.ofFn (matching(m, t.val))).flatten.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]
  simp only [List.map_flatten, List.prod_flatten, List.map_ofFn,
    Function.comp_def, circuit]

/-- The independently sampled gates have the product channel. -/
theorem momentOp_brickwork (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (matching(m, t.val))).flatten.get
    momentOp k ((Measure.pi (fun _ => haarProb (q ^ 2))).map
      (fun samples => (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod)) =
      circuit depth := by
  intro Φ circuit sites
  have h := brickworkMoment_eq_prod_momentOp q k m depth
  change circuit depth = (List.ofFn fun i => Φ (sites i)).prod at h
  rw [h]
  exact momentOp_circuit q k sites

@[simp] theorem brickworkMoment_zero (q k m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    circuit 0 = 1 := by
  intro Φ circuit
  simp [circuit]

/-- Adding a later layer composes its Heisenberg moment on the right. -/
theorem brickworkMoment_succ (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    circuit (depth + 1) = circuit depth *
      (List.ofFn fun g => Φ (matching(m, depth) g)).prod := by
  intro Φ circuit
  dsimp only [circuit]
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, List.prod_append, List.prod_singleton,
    Fin.val_last, Fin.val_castSucc]

/-- The trace dual is the product for the reversed gate list. -/
theorem brickworkMoment_dual (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn (matching(m, t.val))).flatten.get
    (circuit depth).dual = (List.ofFn fun i => Φ (sites i.rev)).prod := by
  intro Φ circuit sites
  have h := brickworkMoment_eq_prod_momentOp q k m depth
  change circuit depth = (List.ofFn fun i => Φ (sites i)).prod at h
  rw [h]
  exact dual_prod_momentOp q k sites

/-- Scalar entries of the physical product-Haar ensemble, on arbitrary inputs. -/
theorem brickworkChannel_entry (q k m depth : ℕ)
    (X : Matrix (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ)
    (i j : Fin k → Fin (q ^ (2 * m))) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    circuit depth X i j =
      ∫ samples,
        let U := (List.ofFn fun a => localGate q (sites a) (samples a)).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => U.val)
        (Vᴴ * X * V) i j
        ∂Measure.pi (fun _ => haarProb (q ^ 2)) := by
  intro Φ circuit sites
  have h := brickworkMoment_eq_prod_momentOp q k m depth
  change circuit depth = (List.ofFn fun i => Φ (sites i)).prod at h
  rw [h]
  exact prod_momentOp_apply_entry q k sites X i j

/-- The odd-depth product is the manuscript's `(odd * even)^h * odd`. -/
theorem brickworkMoment_odd (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    circuit (2 * h + 1) =
      ((List.ofFn fun g => Φ (matching(m, 0) g)).prod *
        (List.ofFn fun g => Φ (matching(m, 1) g)).prod) ^ h *
          (List.ofFn fun g => Φ (matching(m, 0) g)).prod := by
  intro Φ circuit
  dsimp only
  induction h with
  | zero => simp [circuit, List.ofFn_succ]
  | succ h ih =>
    have hdepth : 2 * (h + 1) + 1 = (2 * h + 1) + 1 + 1 := by omega
    have hodd : ringPairs m (2 * h + 1 + 1) = ringPairs m 0 := by
      simp [ringPairs, Nat.add_mod]
    have e2 : circuit (2 * h + 1 + 1 + 1) = circuit (2 * h + 1 + 1) *
        (List.ofFn fun g => Φ (matching(m, 2 * h + 1 + 1) g)).prod :=
      brickworkMoment_succ q k m (2 * h + 1 + 1)
    have e1 : circuit (2 * h + 1 + 1) = circuit (2 * h + 1) *
        (List.ofFn fun g => Φ (matching(m, 2 * h + 1) g)).prod :=
      brickworkMoment_succ q k m (2 * h + 1)
    simp only [hodd, ringPairs_two_mul_add_one] at e1 e2
    rw [hdepth, e2, e1, ih, pow_succ _ h]
    simp only [mul_assoc]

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

/-- For alternating self-dual idempotent maps, the product of the first `h+1`
maps times its trace dual equals the product of the first `2*h+1` maps. -/
theorem prod_ofFn_mul_dual_self {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-- The moment of the first `h+1` layers times its trace dual equals the moment
of all `2*h+1` layers, namely the paper's `Ψ.dual * Ψ`. -/
theorem brickworkMoment_mul_dual_self (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    circuit (h + 1) * (circuit (h + 1)).dual = circuit (2 * h + 1) := by
  intro Φ circuit
  exact prod_ofFn_mul_dual_self
    (fun t => (List.ofFn fun g => Φ (matching(m, t) g)).prod)
    (fun t => dual_prod_momentOp_of_disjoint q k _ (pairwise_disjoint_sites (ringPairs m t)))
    (fun t => prod_momentOp_mul_self_of_disjoint q k _ (pairwise_disjoint_sites (ringPairs m t)))
    (fun _ _ ht => by simp only [ringPairs, ht]) h

/-- Subtracting Haar gives `(Ψ - Φ_Haar).dual * (Ψ - Φ_Haar)`.
The trace dual here agrees with the Hilbert–Schmidt adjoint, so this is positive
as a Hilbert–Schmidt operator. The identity does not assert complete positivity. -/
theorem brickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod
    let H := momentOp k (haarProb (q ^ (2 * m)))
    circuit (2 * h + 1) - H =
      (circuit (h + 1) - H) * (circuit (h + 1) - H).dual := by
  intro Φ circuit H
  have hmoment := momentOp_brickwork q k m (h + 1)
  change _ = circuit (h + 1) at hmoment
  have hword : circuit (h + 1) * (circuit (h + 1)).dual = circuit (2 * h + 1) :=
    brickworkMoment_mul_dual_self q k m h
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
