module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Periods
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Converse Riemann period theorem

For a symmetric complex matrix with positive definite imaginary part, the
standard coordinate vectors and the period columns are a real basis.
Their integral span is therefore a discrete full lattice. With
`Y = Im τ`, the real bilinear form
`E(u, v) = Re(u)ᵀ Y⁻¹ Im(v) - Im(u)ᵀ Y⁻¹ Re(v)`
is a Riemann form, and these generators give its principal marking.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped BigOperators Matrix
open Complex

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def periodsRealMap (τ : Matrix ι ι ℂ) : (ι ⊕ ι → ℝ) →ₗ[ℝ] (ι → ℂ) where
  toFun u i := (u (.inl i) : ℂ) + ∑ j, (u (.inr j) : ℂ) * τ i j
  map_add' u v := by
    ext i
    simp [Finset.sum_add_distrib,add_mul]
    ring
  map_smul' r u := by
    ext i
    simp [RCLike.real_smul_eq_coe_mul, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
private theorem periodsRealMap_re (τ : Matrix ι ι ℂ) (u : ι ⊕ ι → ℝ) (i : ι) :
    (periodsRealMap τ u i).re = u (.inl i) +
      ((τ.map Complex.re) *ᵥ fun j => u (.inr j)) i := by
  simp [periodsRealMap,Matrix.mulVec,dotProduct, mul_comm]

omit [DecidableEq ι] in
private theorem periodsRealMap_im (τ : Matrix ι ι ℂ) (u : ι ⊕ ι → ℝ) (i : ι) :
    (periodsRealMap τ u i).im = ((τ.map Complex.im) *ᵥ fun j => u (.inr j)) i := by
  simp [periodsRealMap,Matrix.mulVec,dotProduct, mul_comm]

private theorem periodsRealMap_bijective (τ : Matrix ι ι ℂ) (hY : (τ.map Complex.im).PosDef) :
    Function.Bijective (periodsRealMap τ) := by
  let X := τ.map Complex.re
  let Y := τ.map Complex.im
  have hYUnit : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).1 hY.isUnit
  refine ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro u hu
    have hYU : Y *ᵥ (fun j => u (.inr j)) = 0 := by
      funext i
      have H := congrArg (fun z : ι → ℂ => (z i).im) hu
      simpa only [periodsRealMap_im,Pi.zero_apply,zero_im] using H
    have hU : (fun j => u (.inr j)) = 0 := by
      have hi := (Matrix.mulVec_injective_iff_isUnit.2 hY.isUnit)
      exact hi (hYU.trans (Matrix.mulVec_zero _).symm)
    have hXU : (fun i => u (.inl i)) = 0 := by
      funext i
      have H := congrArg (fun z : ι → ℂ => (z i).re) hu
      rw [periodsRealMap_re] at H
      change u (.inl i) + (X *ᵥ (fun j => u (.inr j))) i = 0 at H
      rw [hU,Matrix.mulVec_zero,Pi.zero_apply,add_zero] at H
      exact H
    funext i
    cases i with
    | inl i => exact congrFun hXU i
    | inr i => exact congrFun hU i
  · intro z
    let w := Y⁻¹ *ᵥ (fun i => (z i).im)
    let u : ι ⊕ ι → ℝ := Sum.elim (fun i => (z i).re - (X *ᵥ w) i) w
    have hYw : Y *ᵥ w = fun i => (z i).im := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hYUnit,Matrix.one_mulVec]
    refine ⟨u,?_⟩
    funext i
    apply Complex.ext
    · rw [periodsRealMap_re]
      change (z i).re - (X *ᵥ w) i + (X *ᵥ w) i = (z i).re
      exact sub_add_cancel _ _
    · rw [periodsRealMap_im]
      exact congrFun hYw i

/-- The actual real basis underlying the normalized period lattice. -/
private def periodRealBasis (τ : Matrix ι ι ℂ) (hY : (τ.map Complex.im).PosDef) :
    Module.Basis (ι ⊕ ι) ℝ (ι → ℂ) :=
  (Pi.basisFun ℝ (ι ⊕ ι)).map (LinearEquiv.ofBijective _ (periodsRealMap_bijective τ hY))

private theorem periodRealBasis_inl (τ : Matrix ι ι ℂ) (hY : (τ.map Complex.im).PosDef) (j : ι) :
    periodRealBasis τ hY (.inl j) = Pi.single j 1 := by
  funext i
  simp [periodRealBasis,periodsRealMap,Pi.basisFun_apply,Pi.single_apply]
  split <;> simp_all

private theorem periodRealBasis_inr (τ : Matrix ι ι ℂ) (hY : (τ.map Complex.im).PosDef) (j : ι) :
    periodRealBasis τ hY (.inr j) = fun i => τ i j := by
  funext i
  simp [periodRealBasis,periodsRealMap,Pi.basisFun_apply,Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · simp

private theorem periodLattice_eq_span_basis (τ : Matrix ι ι ℂ) (hY : (τ.map Complex.im).PosDef) :
    periodLattice τ = Submodule.span ℤ (Set.range (periodRealBasis τ hY)) := by
  unfold periodLattice
  congr 1
  ext x
  constructor
  · rintro (⟨i, rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,periodRealBasis_inl τ hY i⟩
    · exact ⟨.inr i,periodRealBasis_inr τ hY i⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl j => exact Or.inl ⟨j,(periodRealBasis_inl τ hY j).symm⟩
    | inr j => exact Or.inr ⟨j,(periodRealBasis_inr τ hY j).symm⟩

private def realVec : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => reLm.comp (LinearMap.proj i)

private def imagVec : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => imLm.comp (LinearMap.proj i)

omit [Fintype ι] [DecidableEq ι] in
private theorem realVec_i (x : ι → ℂ) : realVec (I • x) = -imagVec x := by
  funext i
  change (I * x i).re = -(x i).im
  simp [Complex.mul_re]

omit [Fintype ι] [DecidableEq ι] in
private theorem imagVec_i (x : ι → ℂ) : imagVec (I • x) = realVec x := by
  funext i
  change (I * x i).im = (x i).re
  simp [Complex.mul_im]

private abbrev gram (τ : Matrix ι ι ℂ) := (τ.map Complex.im)⁻¹

private def inverseGramForm (τ : Matrix ι ι ℂ) : LinearMap.BilinForm ℝ (ι → ℂ) :=
  (gram τ).toBilin'.compl₁₂ realVec imagVec - (gram τ).toBilin'.compl₁₂ imagVec realVec

private theorem inverseGramForm_apply (τ : Matrix ι ι ℂ) (x y : ι → ℂ) :
    inverseGramForm τ x y =
      (gram τ).toBilin' (realVec x) (imagVec y) -
      (gram τ).toBilin' (imagVec x) (realVec y) := rfl

private theorem gram_bilin_symm (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef) :
    (gram τ).toBilin'.IsSymm := by
  apply Matrix.isSymm_toBilin'_iff_isSymm.2
  ext i j
  have h := congrFun (congrFun hp.inv.isHermitian.eq i) j
  simpa [Matrix.conjTranspose_apply] using h

private theorem inverseGramForm_alt (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef) :
    (inverseGramForm τ).IsAlt := by
  intro v
  rw [inverseGramForm_apply,(gram_bilin_symm τ hp).eq,sub_self]

private theorem inverseGramForm_compatible (τ : Matrix ι ι ℂ) (x y : ι → ℂ) :
    inverseGramForm τ (I • x) (I • y) = inverseGramForm τ x y := by
  simp only [inverseGramForm_apply, realVec_i, imagVec_i, map_neg, LinearMap.neg_apply]
  ring

private theorem inverseGramForm_pos (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef)
    (x : ι → ℂ) (hx : x ≠ 0) : 0 < inverseGramForm τ x (I • x) := by
  let S := (gram τ).toBilin'
  have hPos (c : ι → ℝ) (hc : c ≠ 0) : 0 < S c c := by
    simpa only [S, Matrix.toBilin'_apply',star_trivial] using hp.inv.dotProduct_mulVec_pos hc
  have hNonneg (c : ι → ℝ) : 0 ≤ S c c := by
    by_cases h : c=0
    · simp [h]
    · exact (hPos c h).le
  rw [inverseGramForm_apply,imagVec_i,realVec_i,map_neg,sub_neg_eq_add]
  change 0 < S (realVec x) (realVec x) + S (imagVec x) (imagVec x)
  by_cases hR : realVec x = 0
  · have hI : imagVec x ≠ 0 := by
      intro hI
      apply hx
      funext i
      apply Complex.ext
      · exact congrFun hR i
      · exact congrFun hI i
    exact add_pos_of_nonneg_of_pos (hNonneg _) (hPos _ hI)
  · exact add_pos_of_pos_of_nonneg (hPos _ hR) (hNonneg _)

omit [Fintype ι] in
private theorem real_standard (j : ι) :
    realVec (Pi.single j (1 : ℂ)) = Pi.single j 1 := by
  ext i
  change ((Pi.single j (1 : ℂ) : ι → ℂ) i).re = (Pi.single j (1 : ℝ) : ι → ℝ) i
  simp only [Pi.single_apply]
  split <;> simp_all

omit [Fintype ι] in
private theorem imag_standard (j : ι) :
    imagVec (Pi.single j (1 : ℂ)) = 0 := by
  ext i
  change ((Pi.single j (1 : ℂ) : ι → ℂ) i).im = 0
  simp only [Pi.single_apply]
  split <;> simp_all

private theorem gram_mul_im (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef) :
    gram τ * τ.map Complex.im = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hp.isUnit)

private theorem gram_im_column (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef) (j : ι) :
    gram τ *ᵥ (fun i => (τ i j).im) = Pi.single j 1 := by
  funext i
  change (gram τ * τ.map Complex.im) i j = (Pi.single j (1 : ℝ) : ι → ℝ) i
  rw [gram_mul_im τ hp]
  simp only [Matrix.one_apply,Pi.single_apply,eq_comm]

private theorem inverseGramForm_aa (τ : Matrix ι ι ℂ) (i j : ι) :
    inverseGramForm τ (Pi.single i 1) (Pi.single j 1) = 0 := by
  simp [inverseGramForm_apply,imag_standard]

private theorem inverseGramForm_ab (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef) (i j : ι) :
    inverseGramForm τ (Pi.single i 1) (fun k => τ k j) = if i=j then 1 else 0 := by
  rw [inverseGramForm_apply,imag_standard,map_zero,LinearMap.zero_apply,sub_zero,real_standard,
    Matrix.toBilin'_apply']
  change dotProduct (Pi.single i 1) (gram τ *ᵥ (fun k => (τ k j).im)) = _
  rw [gram_im_column τ hp j]
  simp [dotProduct,Pi.single_apply,eq_comm]

private theorem inverseGramForm_bb (τ : Matrix ι ι ℂ) (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) (i j : ι) :
    inverseGramForm τ (fun k => τ k i) (fun k => τ k j) = 0 := by
  rw [inverseGramForm_apply,(gram_bilin_symm τ hp).eq (imagVec (fun k => τ k i)),
    Matrix.toBilin'_apply',Matrix.toBilin'_apply']
  change dotProduct (fun k => (τ k i).re) (gram τ *ᵥ (fun k => (τ k j).im)) -
    dotProduct (fun k => (τ k j).re) (gram τ *ᵥ (fun k => (τ k i).im)) = _
  rw [gram_im_column τ hp i,gram_im_column τ hp j]
  have h : τ j i = τ i j := congrFun (congrFun hs.eq i) j
  simp [dotProduct,Pi.single_apply,h]


private def periodIntegralBasis (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef) :
    Module.Basis (ι ⊕ ι) ℤ (periodLattice τ) :=
  ((periodRealBasis τ hp).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (periodLattice_eq_span_basis τ hp).symm)

private theorem periodIntegralBasis_coe (τ : Matrix ι ι ℂ) (hp : (τ.map Complex.im).PosDef)
    (i : ι ⊕ ι) : (periodIntegralBasis τ hp i).val = periodRealBasis τ hp i := by
  simp [periodIntegralBasis,Module.Basis.restrictScalars_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem integral_of_basis_values {J : Type*} [Fintype J] [DecidableEq J]
    {L : Submodule ℤ (ι → ℂ)} (b : Module.Basis J ℤ L)
    (E : LinearMap.BilinForm ℝ (ι → ℂ))
    (h : ∀ i j, ∃ n : ℤ, (n : ℝ) = E (b i).val (b j).val) :
    ∀ u v : L, ∃ n : ℤ, (n : ℝ) = E u.val v.val := by
  choose n hn using h
  intro u v
  let c := b.repr u
  let d := b.repr v
  have hu : u.val = ∑ i, (c i : ℝ) • (b i).val := by
    have H := congrArg (fun x : L => L.subtype x) ((b.sum_repr u).symm)
    simp only [map_sum,map_zsmul] at H
    calc
      u.val = ∑ i, (c i : ℤ) • (b i).val := by simpa only [c, Submodule.subtype_apply] using H
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Int.cast_smul_eq_zsmul ℝ (c i) (b i).val).symm
  have hv : v.val = ∑ i, (d i : ℝ) • (b i).val := by
    have H := congrArg (fun x : L => L.subtype x) ((b.sum_repr v).symm)
    simp only [map_sum,map_zsmul] at H
    calc
      v.val = ∑ i, (d i : ℤ) • (b i).val := by simpa only [d, Submodule.subtype_apply] using H
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Int.cast_smul_eq_zsmul ℝ (d i) (b i).val).symm
  refine ⟨∑ i, ∑ j, c i * d j * n i j,?_⟩
  rw [hu,hv]
  simp [Int.cast_sum,Int.cast_mul,map_sum,LinearMap.sum_apply,← hn,
    mul_comm]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem inverseGramForm_integral (τ : Matrix ι ι ℂ) (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) : ∀ u v : periodLattice τ,
    ∃ a : ℤ, (a : ℝ) = inverseGramForm τ u.val v.val := by
  apply integral_of_basis_values (periodIntegralBasis τ hp)
  intro i j
  rw [periodIntegralBasis_coe,periodIntegralBasis_coe]
  cases i with
  | inl i =>
    rw [periodRealBasis_inl]
    cases j with
    | inl j =>
      rw [periodRealBasis_inl,inverseGramForm_aa]
      exact ⟨0,by simp⟩
    | inr j =>
      rw [periodRealBasis_inr,inverseGramForm_ab τ hp]
      by_cases h : i=j
      · exact ⟨1,by simp [h]⟩
      · exact ⟨0,by simp [h]⟩
  | inr i =>
    rw [periodRealBasis_inr]
    cases j with
    | inl j =>
      rw [periodRealBasis_inl,← (inverseGramForm_alt τ hp).neg_eq,
        inverseGramForm_ab τ hp]
      by_cases h : j=i
      · exact ⟨-1,by simp [h]⟩
      · exact ⟨0,by simp [h]⟩
    | inr j =>
      rw [periodRealBasis_inr,inverseGramForm_bb τ hs hp]
      exact ⟨0,by simp⟩

/-- The standard positive Riemann form on the normalized period lattice,
constructed from the inverse of its positive definite imaginary part. -/
private def normalizedRiemannForm (τ : Matrix ι ι ℂ) (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef) :
    RiemannForm (periodLattice τ) :=
  ⟨inverseGramForm τ,inverseGramForm_alt τ hp,inverseGramForm_compatible τ,
    inverseGramForm_pos τ hp,inverseGramForm_integral τ hs hp⟩

/-- The canonical principal symplectic marking of the normalized lattice. -/
private def normalizedPrincipalMarking (τ : Matrix ι ι ℂ) (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) :
    PrincipalMarking (normalizedRiemannForm τ hs hp) ι where
  basis := periodIntegralBasis τ hp
  aa i j := by
    change inverseGramForm τ (periodIntegralBasis τ hp (.inl i)).val
      (periodIntegralBasis τ hp (.inl j)).val = 0
    rw [periodIntegralBasis_coe,periodIntegralBasis_coe,periodRealBasis_inl,periodRealBasis_inl]
    exact inverseGramForm_aa τ _ _
  bb i j := by
    change inverseGramForm τ (periodIntegralBasis τ hp (.inr i)).val
      (periodIntegralBasis τ hp (.inr j)).val = 0
    rw [periodIntegralBasis_coe,periodIntegralBasis_coe,periodRealBasis_inr,periodRealBasis_inr]
    exact inverseGramForm_bb τ hs hp _ _
  ab i j := by
    change inverseGramForm τ (periodIntegralBasis τ hp (.inl i)).val
      (periodIntegralBasis τ hp (.inr j)).val = if i=j then 1 else 0
    rw [periodIntegralBasis_coe,periodIntegralBasis_coe,periodRealBasis_inl,periodRealBasis_inr]
    exact inverseGramForm_ab τ hp _ _

/-- The converse Riemann period theorem: a symmetric complex matrix with
positive definite imaginary part gives the actual full lattice and a
principally marked Riemann form. -/
public theorem riemannPeriodConverse : RiemannPeriodConverse ι := by
  intro τ hs hp
  let hD : DiscreteTopology (periodLattice τ) := by
    rw [periodLattice_eq_span_basis τ hp]
    infer_instance
  let : DiscreteTopology (periodLattice τ) := hD
  have hL : IsZLattice ℝ (periodLattice τ) := by
    have he := periodLattice_eq_span_basis τ hp
    exact ⟨by
      change Submodule.span ℝ ((periodLattice τ : Submodule ℤ (ι → ℂ)) : Set (ι → ℂ)) = ⊤
      rw [he, ZSpan.span_top]⟩
  refine ⟨hD,hL,normalizedRiemannForm τ hs hp,normalizedPrincipalMarking τ hs hp,?_,?_⟩
  · intro i
    change (periodIntegralBasis τ hp (.inl i)).val = Pi.single i 1
    rw [periodIntegralBasis_coe,periodRealBasis_inl]
  · intro j i
    change (periodIntegralBasis τ hp (.inr j)).val i = τ i j
    rw [periodIntegralBasis_coe,periodRealBasis_inr]

end

end TruthMines.Core.Geometry.Hodge
