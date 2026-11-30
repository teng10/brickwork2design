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

Moments follow LeanHaar's Heisenberg convention: the first physical layer is the
leftmost factor.
-/

namespace SchurWeyl.Circuits

/-- The gates of matching layer `t` in the open chain, as a prefix of the
periodic matching: all `m` pairs when `t` is even, and the first `m - 1` pairs,
without the wrap pair, when `t` is odd. -/
def openLayer (m t : ℕ) : Fin (if t % 2 = 0 then m else m - 1) → (Fin 2 ↪ Fin (2 * m)) :=
  fun g => (Function.Embedding.sectR (Fin.castLE (by split_ifs <;> omega) g) (Fin 2)).trans
    (ringPairs m t).toEmbedding

noncomputable section
open MeasureTheory InnerProductSpace

/-- The `k`-copy Heisenberg moment of the open-chain brickwork with `depth` matching
layers: the product of the layer moments, first physical layer leftmost. -/
def openBrickworkMoment (q k m depth : ℕ) :
    EuclideanSpace ℂ ((Fin k → Fin (q ^ (2 * m))) × (Fin k → Fin (q ^ (2 * m)))) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin (q ^ (2 * m))) × (Fin k → Fin (q ^ (2 * m)))) :=
  (List.ofFn fun t : Fin depth => circuitMoment q k (openLayer m t)).prod

/-- The gates of one open layer have pairwise disjoint supports. -/
theorem openLayer_pairwise_disjoint (m t : ℕ) :
    Pairwise fun g h => Disjoint (Set.range (openLayer m t g)) (Set.range (openLayer m t h)) :=
  fun _ _ hgh => pairwise_disjoint_sites (ringPairs m t) ((Fin.castLE_injective _).ne hgh)

/-- The open-chain moment is the moment of the single circuit that lists every gate
occurrence, layer by layer in physical order. -/
theorem openBrickworkMoment_eq_circuitMoment (q k m depth : ℕ) :
    openBrickworkMoment q k m depth = circuitMoment q k
      (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get := by
  have hget (L : List (Fin 2 ↪ Fin (2 * m))) : circuitMoment q k L.get =
      (L.map fun sites => ∫ U, vecActOn (k := k) (localGate q sites U) ∂haarProb (q ^ 2)).prod := by
    conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [hget, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  simp only [openBrickworkMoment, circuitMoment, List.map_ofFn, Function.comp_def]

/-- The physical ensemble: independent Haar gates at every gate occurrence of the
open circuit average to the open-chain moment. -/
theorem integral_vecActOn_openBrickwork (q k m depth : ℕ) :
    (∫ samples, vecActOn (k := k)
      (List.ofFn (fun i => localGate q
        ((List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get i)
        (samples i))).reverse.prod
      ∂Measure.pi (fun _ => haarProb (q ^ 2))) = openBrickworkMoment q k m depth := by
  rw [openBrickworkMoment_eq_circuitMoment]
  exact integral_vecActOn_circuit q k _

@[simp] theorem openBrickworkMoment_zero (q k m : ℕ) : openBrickworkMoment q k m 0 = 1 := by
  simp [openBrickworkMoment]

/-- The open-chain moment is the product of its layer moments, first layer leftmost. -/
theorem openBrickworkMoment_layers (q k m depth : ℕ) :
    openBrickworkMoment q k m depth =
      (List.ofFn fun t : Fin depth => circuitMoment q k (openLayer m t)).prod := rfl

/-- Adding one later layer composes its Heisenberg moment on the right. -/
theorem openBrickworkMoment_succ (q k m depth : ℕ) :
    openBrickworkMoment q k m (depth + 1) =
      openBrickworkMoment q k m depth * circuitMoment q k (openLayer m depth) := by
  rw [openBrickworkMoment_layers, List.ofFn_succ', openBrickworkMoment_layers,
    List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

/-- The adjoint of the open-chain moment is the circuit with the reversed gate list. -/
theorem openBrickworkMoment_adjoint (q k m depth : ℕ) :
    (openBrickworkMoment q k m depth).adjoint = circuitMoment q k (fun i =>
      (List.ofFn fun t : Fin depth => List.ofFn (openLayer m t)).flatten.get i.rev) := by
  rw [openBrickworkMoment_eq_circuitMoment, circuitMoment_adjoint]

/-- An open layer moment depends only on the parity of the layer index. -/
private theorem circuitMoment_openLayer_congr (q k m : ℕ) {t t' : ℕ} (h : t % 2 = t' % 2) :
    circuitMoment q k (openLayer m t) = circuitMoment q k (openLayer m t') := by
  have hlen : (if t % 2 = 0 then m else m - 1) = if t' % 2 = 0 then m else m - 1 := by rw [h]
  have hpairs : ringPairs m t = ringPairs m t' := by
    unfold ringPairs
    rw [h]
  unfold circuitMoment
  rw [List.ofFn_congr hlen]
  simp only [openLayer, hpairs]
  rfl

private theorem star_prod_ofFn {M : Type*} [Monoid M] [StarMul M] {d : ℕ} (g : Fin d → M) :
    star (List.ofFn g).prod = (List.ofFn fun i => star (g i.rev)).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, star_mul, ih, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]

/-- A word in self-adjoint idempotent letters that depend only on parity: the
first `h+1` letters followed by their adjoint give the word of length `2*h+1`. -/
private theorem prod_ofFn_mul_star_self {M : Type*} [Monoid M] [StarMul M] (f : ℕ → M)
    (hstar : ∀ t, star (f t) = f t) (hmul : ∀ t, f t * f t = f t)
    (hpar : ∀ t t', t % 2 = t' % 2 → f t = f t') (h : ℕ) :
    (List.ofFn fun t : Fin (h + 1) => f t).prod *
        star (List.ofFn fun t : Fin (h + 1) => f t).prod =
      (List.ofFn fun t : Fin (2 * h + 1) => f t).prod := by
  have hsucc : (List.ofFn fun t : Fin (h + 1) => f t).prod =
      (List.ofFn fun t : Fin h => f t).prod * f h := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rfl
  have hrev : star (List.ofFn fun t : Fin h => f t).prod =
      (List.ofFn fun i : Fin h => f (h + 1 + i)).prod := by
    rw [star_prod_ofFn]
    refine congrArg (fun g : Fin h → M => (List.ofFn g).prod) (funext fun i => ?_)
    rw [hstar]
    apply hpar
    have := i.isLt
    simp only [Fin.val_rev]
    omega
  have hlong : (List.ofFn fun t : Fin (2 * h + 1) => f t).prod =
      (List.ofFn fun t : Fin (h + 1) => f t).prod *
        (List.ofFn fun i : Fin h => f (h + 1 + i)).prod := by
    rw [show 2 * h + 1 = (h + 1) + h by omega, List.ofFn_add, List.prod_append]
    rfl
  rw [hlong, ← hrev, hsucc, star_mul, hstar, mul_assoc, ← mul_assoc (f h), hmul, ← mul_assoc]

/-- The first `h+1` layers form an exact half-word for depth `2*h+1`: the
palindrome is the half-word's moment followed by its adjoint. -/
theorem openBrickworkMoment_mul_adjoint_self (q k m h : ℕ) :
    openBrickworkMoment q k m (h + 1) * (openBrickworkMoment q k m (h + 1)).adjoint =
      openBrickworkMoment q k m (2 * h + 1) := by
  simp only [openBrickworkMoment_layers, ← ContinuousLinearMap.star_eq_adjoint]
  exact prod_ofFn_mul_star_self (fun t => circuitMoment q k (openLayer m t))
    (fun t => by
      rw [ContinuousLinearMap.star_eq_adjoint,
        circuitMoment_adjoint_of_disjoint q _ (openLayer_pairwise_disjoint m t)])
    (fun t => circuitMoment_mul_self_of_disjoint q _ (openLayer_pairwise_disjoint m t))
    (fun _ _ ht => circuitMoment_openLayer_congr q k m ht) h

/-- The centered half-word square, as for the periodic chain. -/
theorem openBrickworkMoment_sub_haarMoment (q k m h : ℕ) :
    let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ (2 * m))
    openBrickworkMoment q k m (2 * h + 1) - H =
      (openBrickworkMoment q k m (h + 1) - H) *
        (openBrickworkMoment q k m (h + 1) - H).adjoint := by
  let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ (2 * m))
  have hadj : H.adjoint = H :=
    integral_vecActOn_comp_adjoint (ContinuousMonoidHom.id _)
  have hid : H * H = H := integral_vecActOn_comp_mul_self (ContinuousMonoidHom.id _)
  have hright : openBrickworkMoment q k m (h + 1) * H = H := by
    rw [openBrickworkMoment_eq_circuitMoment]
    exact circuitMoment_mul_integral_vecActOn q k _
  have hleft : H * (openBrickworkMoment q k m (h + 1)).adjoint = H := by
    rw [openBrickworkMoment_adjoint]
    exact integral_vecActOn_mul_circuitMoment q k _
  change openBrickworkMoment q k m (2 * h + 1) - H = _
  symm
  rw [map_sub, hadj, sub_mul, mul_sub, mul_sub,
    openBrickworkMoment_mul_adjoint_self, hright, hleft, hid, sub_self, sub_zero]

end

end SchurWeyl.Circuits
