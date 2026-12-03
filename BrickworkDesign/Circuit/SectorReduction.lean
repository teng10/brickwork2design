/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Circuit.TwoCopySectors
import BrickworkDesign.Circuit.SectorKernel
import BrickworkDesign.Circuit.Brickwork

/-!
# Exact two-copy sector reduction

`twoCopySectorKernel` is the coefficient matrix in the manuscript's normalized
sector states `Π_a = E_a / Tr(E_a)`, where `E_a = P_a / 2^n` is `twoCopySector`:
its `(a, b)` entry is `Tr(E_a T(Π_b))`. The covering-layer formula supplies both
input and output compression, so the brickwork expansion below holds for arbitrary
input matrices.

The trace-dual identity has no complex conjugation, since the trace pairing is
bilinear, and it makes no reversibility assumption. These are exact complex
coefficient identities. `CircuitStochastic` proves realness and stochasticity for
physical circuits; `HaarSectors` identifies the local four-state formula. The CP
comparison remains a separate step. The proofs vectorize matrix maps with
`transfer_matrixVec` and use the inner-product algebra of `SectorKernel`. Only
`inner_matrixVec_twoCopySector_eq_trace` states the link to the vectorization.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
open InnerProductSpace

namespace SchurWeyl.Circuits

/-- Coefficients `Tr(E_a T(Π_b))` of a two-copy matrix map in the paper's normalized
sector states `Π_b = E_b / Tr(E_b)`. Rows label output sectors and columns label input
sectors. -/
def twoCopySectorKernel {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b =>
    (twoCopySector q a * T ((twoCopySector q b).trace⁻¹ • twoCopySector q b)).trace

private theorem sector_trace_real {n : ℕ} (q : ℕ) (a : Fin n → Bool) :
    (twoCopySector q a).trace = ((twoCopySector q a).trace.re : ℂ) := by
  rw [trace_twoCopySector_eq_ofReal, Complex.ofReal_re]

private theorem trace_twoCopySector_ne_zero {n q : ℕ} (hq : 2 ≤ q) (a : Fin n → Bool) :
    (twoCopySector q a).trace ≠ 0 := fun h => by
  simpa [h] using trace_twoCopySector_re_pos hq a

/-! ### Vectorization bridge -/

/-- Row–column vectorization of a matrix map, used only inside proofs. -/
private abbrev vec {ι : Type*} [Fintype ι] [DecidableEq ι] (T : MatrixMap ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι) (MatrixMap.toMatrix T)

private theorem vec_matrixVec {ι : Type*} [Fintype ι] [DecidableEq ι] (T : MatrixMap ι ι ℂ)
    (X : Matrix ι ι ℂ) : vec T (matrixVec X) = matrixVec (T X) :=
  transfer_matrixVec T X

private theorem vec_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : MatrixMap ι ι ℂ) :
    vec (S * T) = vec S * vec T := by
  ext1 x
  obtain ⟨X, rfl⟩ := matrixVec.surjective x
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, vec_matrixVec, vec_matrixVec,
    vec_matrixVec, Module.End.mul_apply]

/-- Pairing a sector projector with a matrix is its sector trace. -/
theorem inner_matrixVec_twoCopySector_eq_trace {n : ℕ} (q : ℕ) (a : Fin n → Bool)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    inner ℂ (matrixVec (twoCopySector q a)) (matrixVec X) = (twoCopySector q a * X).trace := by
  rw [inner_matrixVec_matrixVec, (twoCopySector_isHermitian q a).eq]

/-- The trace-form coefficient is the vectorized inner-product coefficient. -/
private theorem twoCopySectorKernel_eq_inner {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    twoCopySectorKernel q T a b = inner ℂ (matrixVec (twoCopySector q a))
      (vec T ((twoCopySector q b).trace⁻¹ • matrixVec (twoCopySector q b))) := by
  rw [← map_smul, vec_matrixVec, inner_matrixVec_twoCopySector_eq_trace]
  rfl

private abbrev sectorProjection {n : ℕ} (q : ℕ) :
    EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → Fin (q ^ n)) × (Fin 2 → Fin (q ^ n))) :=
  ∑ a : Fin n → Bool, (twoCopySector q a).trace⁻¹ •
    rankOne ℂ (matrixVec (twoCopySector q a)) (matrixVec (twoCopySector q a))

private theorem perm_two_spectral_entry (q : ℕ) (σ : Equiv.Perm (Fin 2))
    (u v : Fin 2 → Fin q) :
    (∑ b : Bool, (if b && decide (σ = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
      ((1 + (if b then (-1 : ℂ) else 1) • 𝔽 q) u v / 2)) =
      (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin q))) :
        Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ) u v := by
  have h := Finset.mem_univ σ
  rw [sum_perm_k2_eq_set_id_swap] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · have hne : (Equiv.refl (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    simp only [hne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, neg_mul, one_mul]
    have hP : (Matrix.permMatrixHom
        ((Equiv.refl (Fin 2)).arrowCongr (Equiv.refl (Fin q))) :
        Matrix (Fin 2 → Fin q) (Fin 2 → Fin q) ℂ) = 1 := map_one _
    rw [hP]
    ring
  · simp only [decide_true, Bool.and_true, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, neg_mul, one_mul]
    change _ = 𝔽 q u v
    ring

/-- A covering-layer permutation at two copies is a signed sum of tensor sectors. -/
private theorem coveringPerm_eq_sum_twoCopySector {m s n : ℕ} (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (σ : Fin m → Equiv.Perm (Fin 2)) :
    let restrict := fun (z : Fin 2 → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
        Matrix (Fin 2 → Fin (q ^ s)) (Fin 2 → Fin (q ^ s)) ℂ)).submatrix restrict restrict =
      ∑ a : Fin n → Bool,
        (∏ i, if a i && decide (σ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) •
          twoCopySector q a := by
  classical
  intro restrict
  rw [layerPerm_eq_sitePiProd q e σ]
  ext I J
  have hE (a : Fin n → Bool) : twoCopySector q a I J =
      ∏ i, (1 + (if a i then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (I c) i)
        (fun c => finFunctionFinEquiv.symm (J c) i) / 2 :=
    matrixVec_twoCopySector_apply q a (I, J)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (if b && decide (σ (e.symm i).1 = Equiv.swap 0 1) then (-1 : ℂ) else 1) *
      ((1 + (if b then (-1 : ℂ) else 1) • 𝔽 q)
        (fun c => finFunctionFinEquiv.symm (I c) i)
        (fun c => finFunctionFinEquiv.symm (J c) i) / 2))]
  simp only [perm_two_spectral_entry, Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply]
  rfl


private theorem matrixVec_mem_sector_span_of_eq_sum {n : ℕ} (q : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (c : (Fin n → Bool) → ℂ) (h : X = ∑ a, c a • twoCopySector q a) :
    matrixVec X ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => matrixVec (twoCopySector q a)) := by
  rw [h]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem sectorProjection_rankOne {n q : ℕ} (hq : 2 ≤ q)
    (X Y : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hX : matrixVec X ∈ Submodule.span ℂ
      (Set.range fun a : Fin n → Bool => matrixVec (twoCopySector q a)))
    (hY : matrixVec Y ∈ Submodule.span ℂ
      (Set.range fun a : Fin n → Bool => matrixVec (twoCopySector q a))) :
    sectorProjection q * rankOne ℂ (matrixVec X) (matrixVec Y) =
        rankOne ℂ (matrixVec X) (matrixVec Y) ∧
      rankOne ℂ (matrixVec X) (matrixVec Y) * sectorProjection q =
        rankOne ℂ (matrixVec X) (matrixVec Y) := by
  let v := fun a : Fin n → Bool => matrixVec (twoCopySector q a)
  let w := fun a : Fin n → Bool => (twoCopySector q a).trace.re
  have hw (a) : w a ≠ 0 := (trace_twoCopySector_re_pos hq a).ne'
  have hi (a b) : inner ℂ (v a) (v b) = if a = b then (w a : ℂ) else 0 := by
    simp only [v, w, inner_matrixVec_twoCopySector, ← sector_trace_real]
  constructor
  · simpa only [v, w, ← sector_trace_real] using
      weighted_rankOne_sum_mul_rankOne v w hw hi _ _ hX
  · simpa only [v, w, ← sector_trace_real] using
      rankOne_mul_weighted_rankOne_sum v w hw hi _ _ hY

private theorem sectorProjection_covering {s n m q : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) :
    let L := vec (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ s)).map
      (localGate q ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)))).prod
    sectorProjection q * L = L ∧ L * sectorProjection q = L := by
  intro L
  let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 2) =>
    matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ s))))))
  let restrict := fun (z : Fin 2 → Fin (q ^ n)) (g : Fin m) =>
    fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
  let P := fun σ : Fin m → Equiv.Perm (Fin 2) =>
    (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
        Matrix (Fin 2 → Fin (q ^ s)) (Fin 2 → Fin (q ^ s)) ℂ)).submatrix restrict restrict
  have hP (σ) : matrixVec (P σ) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => matrixVec (twoCopySector q a)) :=
    matrixVec_mem_sector_span_of_eq_sum q (P σ) _
      (coveringPerm_eq_sum_twoCopySector q e σ)
  have hL : L = ∑ σ : Fin m → Equiv.Perm (Fin 2), ∑ π : Fin m → Equiv.Perm (Fin 2),
      (∏ g, G⁻¹ (σ g) (π g)) • rankOne ℂ (matrixVec (P σ)) (matrixVec (P π)) := by
    dsimp only [L]
    ext1 x
    obtain ⟨X, rfl⟩ := matrixVec.surjective x
    rw [vec_matrixVec, prod_momentOp_eq_weingarten_sum q hs e X]
    simp only [G, P, restrict, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      rankOne_apply, inner_matrixVec_matrixVec, smul_smul]
  rw [hL]
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change (sectorProjection q).comp (_ • _) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg (fun A => _ • A)
      (sectorProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).1
  · simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change ContinuousLinearMap.comp (_ • _) (sectorProjection q) = _
    rw [ContinuousLinearMap.smul_comp]
    exact congrArg (fun A => _ • A)
      (sectorProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).2

private theorem sectorProjection_matching {q : ℕ} (hq : 2 ≤ q) (m t : ℕ) :
    let L := vec (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ 2)).map
      (localGate q ((Function.Embedding.sectR g (Fin 2)).trans (ringPairs m t).toEmbedding)))).prod
    sectorProjection q * L = L ∧ L * sectorProjection q = L :=
  sectorProjection_covering hq (by nlinarith) (ringPairs m t)

private theorem sectorProjection_brickwork {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    sectorProjection q * vec (circuit (depth + 1)) =
        vec (circuit (depth + 1)) ∧
      vec (circuit (depth + 1)) * sectorProjection q =
        vec (circuit (depth + 1)) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  constructor
  · induction depth with
    | zero =>
      simpa only [brickworkMoment_succ, brickworkMoment_zero, one_mul] using
        (sectorProjection_matching hq m 0).1
    | succ depth ih =>
      have hs := brickworkMoment_succ q 2 m (depth + 1)
      dsimp only at hs
      rw [hs, vec_mul, ← mul_assoc, ih]
  · have hs := brickworkMoment_succ q 2 m depth
    dsimp only at hs
    rw [hs, vec_mul, mul_assoc, (sectorProjection_matching hq m depth).2]

/-- The trace dual of a brickwork moment has its last, self-dual, layer as the left factor. -/
private theorem brickworkMoment_succ_dual (q m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    (circuit (depth + 1)).dual =
      (List.ofFn fun g : Fin m => momentOp 2 ((haarProb (q ^ 2)).map
        (localGate q ((Function.Embedding.sectR g (Fin 2)).trans
          (ringPairs m depth).toEmbedding)))).prod *
        (circuit depth).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hs := brickworkMoment_succ q 2 m depth
  dsimp only at hs
  rw [hs, MatrixMap.dual_mul,
    dual_prod_momentOp_of_disjoint q 2 _ (pairwise_disjoint_sites (ringPairs m depth))]

private theorem sectorProjection_brickwork_dual {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    sectorProjection q * vec (circuit (depth + 1)).dual =
      vec (circuit (depth + 1)).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  rw [brickworkMoment_succ_dual, vec_mul, ← mul_assoc, (sectorProjection_matching hq m depth).1]

private theorem permMatrix_eq_sum_twoCopySector {n : ℕ} (q : ℕ)
    (σ : Equiv.Perm (Fin 2)) :
    (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (q ^ n)))) :
      Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) =
      ∑ a : Fin n → Bool,
        (∏ i, if a i && decide (σ = Equiv.swap 0 1) then (-1 : ℂ) else 1) •
          twoCopySector q a := by
  have hσ := Finset.mem_univ σ
  rw [sum_perm_k2_eq_set_id_swap] at hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · have hP : (Matrix.permMatrixHom ((Equiv.refl (Fin 2)).arrowCongr
        (Equiv.refl (Fin (q ^ n)))) :
        Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) = 1 :=
      map_one Matrix.permMatrixHom
    rw [hP]
    simpa [show Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 by decide] using
      (sum_twoCopySector (n := n) q).symm
  · change 𝔽 (q ^ n) = _
    rw [show 𝔽 (q ^ n) = 𝔽 (q ^ n) * (∑ a : Fin n → Bool, twoCopySector q a) by
      rw [sum_twoCopySector, Matrix.mul_one], Finset.mul_sum]
    simp only [swap_mul_twoCopySector, decide_true, Bool.and_true]

private theorem sectorProjection_haar {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n) :
    sectorProjection q * vec (momentOp 2 (haarProb (q ^ n))) =
        vec (momentOp 2 (haarProb (q ^ n))) ∧
      vec (momentOp 2 (haarProb (q ^ n))) * sectorProjection q =
        vec (momentOp 2 (haarProb (q ^ n))) := by
  have hd : 2 ≤ q ^ n := hq.trans (le_self_pow (by omega) (by omega))
  let P := fun σ : Equiv.Perm (Fin 2) => (Matrix.permMatrixHom
    (σ.arrowCongr (Equiv.refl (Fin (q ^ n)))) :
      Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
  let G := Matrix.gram ℂ (fun σ => matrixVec (P σ))
  have hP (σ) : matrixVec (P σ) ∈
      Submodule.span ℂ (Set.range fun a : Fin n → Bool => matrixVec (twoCopySector q a)) :=
    matrixVec_mem_sector_span_of_eq_sum q (P σ) _ (permMatrix_eq_sum_twoCopySector q σ)
  have hL : vec (momentOp 2 (haarProb (q ^ n))) =
      ∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2),
        G⁻¹ σ τ • rankOne ℂ (matrixVec (P σ)) (matrixVec (P τ)) := by
    ext1 x
    obtain ⟨X, rfl⟩ := matrixVec.surjective x
    rw [vec_matrixVec, momentOp_haar_eq_sum hd]
    simp only [G, P, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      rankOne_apply, inner_matrixVec_matrixVec, Matrix.permMatrixHom_apply,
      Matrix.conjTranspose_permMatrix, inv_inv, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
    rfl
  rw [hL]
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change (sectorProjection q).comp (_ • _) = _
    rw [ContinuousLinearMap.comp_smul]
    exact congrArg (fun A => _ • A)
      (sectorProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).1
  · simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    change ContinuousLinearMap.comp (_ • _) (sectorProjection q) = _
    rw [ContinuousLinearMap.smul_comp]
    exact congrArg (fun A => _ • A)
      (sectorProjection_rankOne hq (P σ) (P τ) (hP σ) (hP τ)).2

/-! ### Sector coefficients -/

/-- A sector coefficient is the trace of the output in that sector.
This uses the paper's normalized input state `Π_b = E_b / Tr(E_b)`. -/
theorem twoCopySectorKernel_eq_trace {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    twoCopySectorKernel q T a b =
      (twoCopySector q a * T ((twoCopySector q b).trace⁻¹ • twoCopySector q b)).trace :=
  rfl

/-- Undo the normalized input sector in the coefficient matrix. This trace
identity makes the paper's projector-normalization factors cancel explicitly. -/
theorem twoCopySectorKernel_mul_trace {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    twoCopySectorKernel q T a b * (twoCopySector q b).trace =
      (twoCopySector q a * T (twoCopySector q b)).trace := by
  rw [twoCopySectorKernel_eq_trace, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_right_comm, inv_mul_cancel₀ (trace_twoCopySector_ne_zero hq b), one_mul]

private theorem sector_expansion {n : ℕ} (q : ℕ)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hc : sectorProjection q * vec T = vec T ∧ vec T * sectorProjection q = vec T)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    T X = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (twoCopySectorKernel q T a b * (twoCopySector q b * X).trace) •
        ((twoCopySector q a).trace⁻¹ • twoCopySector q a) := by
  let v := fun a : Fin n → Bool => matrixVec (twoCopySector q a)
  let w := fun a : Fin n → Bool => (twoCopySector q a).trace.re
  have hleft : (∑ a, (w a : ℂ)⁻¹ • rankOne ℂ (v a) (v a)) * vec T = vec T := by
    simpa only [v, w, ← sector_trace_real] using hc.1
  have hright : vec T * (∑ a, (w a : ℂ)⁻¹ • rankOne ℂ (v a) (v a)) = vec T := by
    simpa only [v, w, ← sector_trace_real] using hc.2
  have he := sector_expansion_of_compressed v w _ hleft hright (matrixVec X)
  simp only [v, w, ← sector_trace_real, inner_matrixVec_twoCopySector_eq_trace] at he
  apply matrixVec.injective
  rw [← vec_matrixVec, he]
  simp only [map_sum, map_smul, twoCopySectorKernel_eq_inner]

/-- Exact full-input reduction of every nonempty brickwork circuit to the paper's
normalized two-copy sectors. Input coefficients are `Tr(E_b * X)`; no assumption
that `X` already lies in the sector span is made. -/
theorem brickworkMoment_sector_reduction {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ)
    (X : Matrix (Fin 2 → Fin (q ^ (2 * m))) (Fin 2 → Fin (q ^ (2 * m))) ℂ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    circuit (depth + 1) X =
      ∑ a : Fin (2 * m) → Bool, ∑ b : Fin (2 * m) → Bool,
        (twoCopySectorKernel q (circuit (depth + 1)) a b *
          (twoCopySector q b * X).trace) •
          ((twoCopySector q a).trace⁻¹ • twoCopySector q a) := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  exact sector_expansion q _ (sectorProjection_brickwork hq m depth) X

/-- Global Haar averaging has the same full-input sector expansion as a covering
circuit. This holds for any positive number of sites, including odd registers. -/
theorem haarMoment_sector_reduction {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (X : Matrix (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) :
    momentOp 2 (haarProb (q ^ n)) X =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (twoCopySectorKernel q (momentOp 2 (haarProb (q ^ n))) a b *
          (twoCopySector q b * X).trace) •
          ((twoCopySector q a).trace⁻¹ • twoCopySector q a) :=
  sector_expansion q _ (sectorProjection_haar hq hn) X

/-- The trace dual has the weighted transposed sector coefficient matrix. The trace
pairing is bilinear, so no complex conjugation appears, and the map need not be
self-dual. -/
theorem twoCopySectorKernel_dual {n q : ℕ} (hq : 2 ≤ q)
    (T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ) (a b : Fin n → Bool) :
    twoCopySectorKernel q T.dual a b =
      ((twoCopySector q a).trace / (twoCopySector q b).trace) *
        twoCopySectorKernel q T b a := by
  have ha := trace_twoCopySector_ne_zero hq a
  have hb := trace_twoCopySector_ne_zero hq b
  simp only [twoCopySectorKernel_eq_trace, map_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  rw [← MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm]
  field_simp

/-- The identity map has the identity sector coefficient matrix. -/
@[simp] theorem twoCopySectorKernel_one {n q : ℕ} (hq : 2 ≤ q) :
    twoCopySectorKernel (n := n) q 1 = 1 := by
  ext a b
  rw [twoCopySectorKernel_eq_trace, Module.End.one_apply, Matrix.mul_smul, twoCopySector_mul,
    Matrix.trace_smul, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp [trace_twoCopySector_ne_zero hq a]
  · simp [hab]

private theorem sectorKernel_mul_of_compressed {n : ℕ} (q : ℕ)
    (S T : MatrixMap (Fin 2 → Fin (q ^ n)) (Fin 2 → Fin (q ^ n)) ℂ)
    (hc : sectorProjection q * vec T = vec T) :
    twoCopySectorKernel q (S * T) = twoCopySectorKernel q S * twoCopySectorKernel q T := by
  ext a b
  rw [Matrix.mul_apply]
  have hleft : (∑ a : Fin n → Bool, ((twoCopySector q a).trace.re : ℂ)⁻¹ •
      rankOne ℂ (matrixVec (twoCopySector q a)) (matrixVec (twoCopySector q a))) * vec T =
        vec T := by
    simpa only [← sector_trace_real] using hc
  have h := weighted_sector_inner_mul (fun a => matrixVec (twoCopySector q a))
    (fun a => (twoCopySector q a).trace.re) (vec S) (vec T) hleft a b
  simp only [← sector_trace_real] at h
  simp only [twoCopySectorKernel_eq_inner, vec_mul]
  exact h

/-- Appending one later matching multiplies its sector matrix on the right,
consistently with the Heisenberg circuit order. -/
theorem brickworkMoment_sectorKernel_succ {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    let sites := fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding
    twoCopySectorKernel q (circuit (depth + 1)) =
      twoCopySectorKernel q (circuit depth) *
        twoCopySectorKernel q (List.ofFn fun g => Φ (sites g)).prod := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hs := brickworkMoment_succ q 2 m depth
  dsimp only at hs
  rw [hs]
  exact sectorKernel_mul_of_compressed q _ _ (sectorProjection_matching hq m depth).1

/-- The chronological sector evolution: the trace dual of the Heisenberg moment
applies a newly appended matching last, so its sector matrix is the left factor. -/
theorem brickworkMoment_dual_sectorKernel_succ {q : ℕ} (hq : 2 ≤ q) (m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    let sites := fun g : Fin m =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs m depth).toEmbedding
    twoCopySectorKernel q (circuit (depth + 1)).dual =
      twoCopySectorKernel q (List.ofFn fun g => Φ (sites g)).prod *
        twoCopySectorKernel q (circuit depth).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  rw [brickworkMoment_succ_dual]
  cases depth with
  | zero => simp only [brickworkMoment_zero, MatrixMap.dual_one, twoCopySectorKernel_one hq,
      mul_one]
  | succ depth =>
    exact sectorKernel_mul_of_compressed q _ _ (sectorProjection_brickwork_dual hq m depth)

/-- The exact quantum half-word factorization becomes an ordinary product of
sector coefficient matrices. The right factor is the trace dual of the local
`(h+1)`-layer product, the Heisenberg moment of the last `h+1` layers.
Combined with `twoCopySectorKernel_dual`, this identifies the weighted
transposed product. -/
theorem brickworkMoment_sectorKernel_halfWord {q : ℕ} (hq : 2 ≤ q) (m h : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp 2 ((haarProb (q ^ 2)).map (localGate q block))
    let circuit := fun depth : ℕ =>
      (List.ofFn fun t : Fin depth =>
        (List.ofFn fun g : Fin m => Φ ((Function.Embedding.sectR g (Fin 2)).trans
            (ringPairs m t.val).toEmbedding)).prod).prod
    twoCopySectorKernel q (circuit (2 * h + 1)) =
      twoCopySectorKernel q (circuit (h + 1)) *
        twoCopySectorKernel q (circuit (h + 1)).dual := by
  intro Φ circuit
  dsimp only [circuit, Φ]
  have hw := brickworkMoment_mul_dual_self q 2 m h
  dsimp only at hw
  rw [← hw]
  exact sectorKernel_mul_of_compressed q _ _ (sectorProjection_brickwork_dual hq m h)

end SchurWeyl.Circuits
