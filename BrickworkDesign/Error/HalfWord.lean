/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrickworkDesign.Probability.ChiSquared
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# From half-word chi-square to relative entries

For a positive reference law, the weighted reverse of a real matrix has entries
`R a b = π a / π b * K b a`. A diagonal entry of `R * K` is exactly the
chi-square expression for a column of `K`; weighted Cauchy--Schwarz controls the
other relative entries by the column divergences. The half-word `K` need not be
reversible. These finite algebraic results do not assume stationarity or introduce
a new kernel or adjoint structure. The support-aware variants restrict internally
to the nonzero reference weights, as needed for one parity sector. The physical
reversed-circuit identification is supplied separately by `SectorHalfWord`.
-/

namespace SchurWeyl.BrickworkDesign

open scoped BigOperators

private theorem centered_overlap_eq {I : Type*} [Fintype I]
    (μ ν π : I → ℝ) (hπ : ∀ i, π i ≠ 0)
    (hπsum : ∑ i, π i = 1) (hμsum : ∑ i, μ i = 1) (hνsum : ∑ i, ν i = 1) :
    (∑ i, (μ i - π i) * (ν i - π i) / π i) =
      (∑ i, μ i * ν i / π i) - 1 := by
  have hterm (i : I) :
      (μ i - π i) * (ν i - π i) / π i = μ i * ν i / π i - μ i - ν i + π i := by
    field_simp [hπ i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hπsum, hμsum, hνsum]
  ring

private theorem chiSquared_eq_centered {I : Type*} [Fintype I]
    (μ π : I → ℝ) (hπ : ∀ i, π i ≠ 0)
    (hπsum : ∑ i, π i = 1) (hμsum : ∑ i, μ i = 1) :
    chiSquared μ π = ∑ i, (μ i - π i) ^ 2 / π i := by
  simpa only [chiSquared, pow_two] using
    (centered_overlap_eq μ μ π hπ hπsum hμsum hμsum).symm

/-- Weighted Cauchy--Schwarz bounds the centered overlap of normalized real
weights by their chi-square expressions. Only the reference must be positive. -/
theorem sq_weighted_overlap_sub_one_le {I : Type*} [Fintype I]
    (μ ν π : I → ℝ) (hπ : ∀ i, 0 < π i)
    (hπsum : ∑ i, π i = 1) (hμsum : ∑ i, μ i = 1) (hνsum : ∑ i, ν i = 1) :
    ((∑ i, μ i * ν i / π i) - 1) ^ 2 ≤ chiSquared μ π * chiSquared ν π := by
  rw [← centered_overlap_eq μ ν π (fun i => (hπ i).ne') hπsum hμsum hνsum,
    chiSquared_eq_centered μ π (fun i => (hπ i).ne') hπsum hμsum,
    chiSquared_eq_centered ν π (fun i => (hπ i).ne') hπsum hνsum]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    Finset.univ (fun i _ => div_nonneg (sq_nonneg _) (hπ i).le)
    (fun i _ => div_nonneg (sq_nonneg _) (hπ i).le)
  intro i _
  apply le_of_eq
  ring

private theorem weighted_reverse_mul_div {I : Type*} [Fintype I]
    (K R : Matrix I I ℝ) (π : I → ℝ)
    (hreverse : ∀ a b, R a b = π a / π b * K b a)
    (a b : I) (hπa : π a ≠ 0) :
    (R * K) a b / π a = ∑ x, K x a * K x b / π x := by
  rw [Matrix.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [hreverse]
  calc
    (π a / π x * K x a * K x b) / π a =
        (π a / π a) * (K x a * K x b) / π x := by ring
    _ = K x a * K x b / π x := by rw [div_self hπa, one_mul]

/-- A weighted-reverse half-word product has diagonal relative error equal to
the chi-square expression of the corresponding column. Normalization and
stationarity are unnecessary for this identity. -/
theorem weighted_reverse_mul_diagonal {I : Type*} [Fintype I]
    (K R : Matrix I I ℝ) (π : I → ℝ)
    (hreverse : ∀ a b, R a b = π a / π b * K b a)
    (a : I) (hπa : π a ≠ 0) :
    (R * K) a a / π a - 1 = chiSquared (fun x => K x a) π := by
  rw [weighted_reverse_mul_div K R π hreverse a a hπa]
  simp only [chiSquared, pow_two]

/-- Uniform column chi-square bounds control every relative entry of a
weighted-reverse half-word product. The columns and reference are normalized;
no reversibility, stationarity, or sign assumption on the matrix is needed. -/
theorem abs_weighted_reverse_mul_div_sub_one_le {I : Type*} [Fintype I]
    (K R : Matrix I I ℝ) (π : I → ℝ) (hπ : ∀ i, 0 < π i)
    (hπsum : ∑ i, π i = 1) (hKsum : ∀ a, ∑ x, K x a = 1)
    (hreverse : ∀ a b, R a b = π a / π b * K b a)
    {ε : ℝ} (hχ : ∀ a, chiSquared (fun x => K x a) π ≤ ε) (a b : I) :
    |(R * K) a b / π a - 1| ≤ ε := by
  have hnonneg (i : I) : 0 ≤ chiSquared (fun x => K x i) π := by
    rw [chiSquared_eq_centered _ π (fun x => (hπ x).ne') hπsum (hKsum i)]
    exact Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hπ x).le
  have hε : 0 ≤ ε := (hnonneg a).trans (hχ a)
  rw [weighted_reverse_mul_div K R π hreverse a b (hπ a).ne']
  apply abs_le_of_sq_le_sq _ hε
  calc
    ((∑ x, K x a * K x b / π x) - 1) ^ 2 ≤
        chiSquared (fun x => K x a) π * chiSquared (fun x => K x b) π :=
      sq_weighted_overlap_sub_one_le _ _ π hπ hπsum (hKsum a) (hKsum b)
    _ ≤ ε * ε := mul_le_mul (hχ a) (hχ b) (hnonneg b) hε
    _ = ε ^ 2 := (pow_two ε).symm

private theorem sum_on_support {I : Type*} [Fintype I]
    (S : I → Prop) [DecidablePred S] (f : I → ℝ)
    (hf : ∀ i, ¬ S i → f i = 0) :
    (∑ i, f i) = ∑ i : {i // S i}, f i :=
  Finset.sum_congr_set {i | S i} f (fun i => f i) (fun _ _ => rfl) hf

private theorem chiSquared_on_support {I : Type*} [Fintype I]
    (μ π : I → ℝ) [DecidablePred fun i => π i ≠ 0] :
    chiSquared μ π =
      chiSquared (fun i : {i // π i ≠ 0} => μ i) (fun i => π i) := by
  unfold chiSquared
  congr 1
  exact sum_on_support _ _ (fun i hi => by simp [not_not.mp hi])

private theorem mul_on_support {I : Type*} [Fintype I]
    (K R : Matrix I I ℝ) (π : I → ℝ) [DecidablePred fun i => π i ≠ 0]
    (hsupport : ∀ x a, π a ≠ 0 → π x = 0 → K x a = 0)
    (a b : {i // π i ≠ 0}) :
    (R * K) a b =
      (R.submatrix (fun i : {i // π i ≠ 0} => i.val) (fun i : {i // π i ≠ 0} => i.val) *
        K.submatrix (fun i : {i // π i ≠ 0} => i.val) (fun i : {i // π i ≠ 0} => i.val)) a b := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact sum_on_support _ _ (fun i hi => by rw [hsupport i b b.property (not_not.mp hi), mul_zero])

/-- The diagonal half-word identity on the support of a reference law.
Only columns starting in that support must stay there; the weighted reverse
relation is needed only between supported indices. -/
theorem weighted_reverse_mul_diagonal_of_support {I : Type*} [Fintype I]
    (K R : Matrix I I ℝ) (π : I → ℝ)
    (hsupport : ∀ x a, π a ≠ 0 → π x = 0 → K x a = 0)
    (hreverse : ∀ a b, π a ≠ 0 → π b ≠ 0 → R a b = π a / π b * K b a)
    (a : I) (hπa : π a ≠ 0) :
    (R * K) a a / π a - 1 = chiSquared (fun x => K x a) π := by
  classical
  rw [mul_on_support K R π hsupport ⟨a, hπa⟩ ⟨a, hπa⟩,
    chiSquared_on_support]
  exact weighted_reverse_mul_diagonal
    (fun x y : {i // π i ≠ 0} => K x y) (fun x y => R x y) (fun x => π x)
    (fun x y => hreverse x y x.property y.property) ⟨a, hπa⟩ hπa

/-- Uniform chi-square bounds on supported columns control the relative entries
of a weighted-reverse product within that support. This applies to one parity
law while allowing the matrices to act nontrivially on the other parity. -/
theorem abs_weighted_reverse_mul_div_sub_one_le_of_support {I : Type*} [Fintype I]
    (K R : Matrix I I ℝ) (π : I → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) (hKsum : ∀ a, π a ≠ 0 → ∑ x, K x a = 1)
    (hsupport : ∀ x a, π a ≠ 0 → π x = 0 → K x a = 0)
    (hreverse : ∀ a b, π a ≠ 0 → π b ≠ 0 → R a b = π a / π b * K b a)
    {ε : ℝ} (hχ : ∀ a, π a ≠ 0 → chiSquared (fun x => K x a) π ≤ ε)
    (a b : I) (hπa : π a ≠ 0) (hπb : π b ≠ 0) :
    |(R * K) a b / π a - 1| ≤ ε := by
  classical
  rw [mul_on_support K R π hsupport ⟨a, hπa⟩ ⟨b, hπb⟩]
  refine abs_weighted_reverse_mul_div_sub_one_le _ _ (fun i : {i // π i ≠ 0} => π i)
    (fun i => lt_of_le_of_ne (hπ i) (Ne.symm i.property)) ?_ ?_
    (fun x y => hreverse x y x.property y.property) ?_ ⟨a, hπa⟩ ⟨b, hπb⟩
  · rw [← sum_on_support (fun i => π i ≠ 0) π (fun i hi => not_not.mp hi)]
    exact hπsum
  · intro i
    rw [← sum_on_support (fun x => π x ≠ 0) (fun x => K x i)
      (fun x hx => hsupport x i i.property (not_not.mp hx))]
    exact hKsum i i.property
  · intro i
    rw [← chiSquared_on_support (fun x => K x i) π]
    exact hχ i i.property

end SchurWeyl.BrickworkDesign
