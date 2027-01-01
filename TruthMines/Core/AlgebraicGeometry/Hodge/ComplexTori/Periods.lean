module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Geometry.Manifold.Instances.Quotient

section

/-!
# Riemann periods of principally marked complex tori

The quotient is the actual Mathlib additive quotient by a discrete full lattice.
We prove the forward Riemann bilinear relations: the first half of a principal
symplectic marking is a complex basis; in these coordinates the period matrix
is symmetric with positive definite imaginary part, and the change of
coordinates induces a homeomorphic additive equivalence of the actual quotients.
The converse construction is proved in `ComplexTori.Converse`.

Reference: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 4, §2.
-/

open scoped BigOperators Matrix
open Complex

namespace TruthMines.Core.AlgebraicGeometry.Hodge

@[expose] public section
noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- An integral Riemann form on an actual lattice, in the convention
`E(v, i • v) > 0`. This encodes the standard alternating polarization
data, not the existence of an algebraic line bundle. -/
structure RiemannForm (L : Submodule ℤ V) where
  bilin : LinearMap.BilinForm ℝ V
  alternating : bilin.IsAlt
  compatible : ∀ u v : V, bilin (I • u) (I • v) = bilin u v
  positive : ∀ v : V, v ≠ 0 → 0 < bilin v (I • v)
  integral : ∀ u v : L, ∃ a : ℤ, (a : ℝ) = bilin u.val v.val

/-- A symplectic integral basis for the principal Riemann form. -/
structure PrincipalMarking {L : Submodule ℤ V} (R : RiemannForm L) (ι : Type*) [DecidableEq ι] where
  basis : Module.Basis (ι ⊕ ι) ℤ L
  aa : ∀ i j, R.bilin (basis (.inl i)).val (basis (.inl j)).val = 0
  bb : ∀ i j, R.bilin (basis (.inr i)).val (basis (.inr j)).val = 0
  ab : ∀ i j, R.bilin (basis (.inl i)).val (basis (.inr j)).val = if i = j then 1 else 0

abbrev PrincipalMarking.a {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (i : ι) : V := (B.basis (.inl i)).val

abbrev PrincipalMarking.b {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (i : ι) : V := (B.basis (.inr i)).val

/-- The genuine topological group quotient underlying a complex torus. -/
abbrev ComplexTorus (L : Submodule ℤ V) := V ⧸ L.toAddSubgroup

omit [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
/-- Projection to the actual torus quotient is a covering map. -/
theorem torus_projection_covering (L : Submodule ℤ V) [DiscreteTopology L] :
    IsCoveringMap (QuotientAddGroup.mk (s := L.toAddSubgroup)) :=
  (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap

/-- The canonical local chart construction along the quotient projection.
This supplies charts on the actual quotient, not a second torus type. -/
abbrev torusChartedSpace (L : Submodule ℤ V) [DiscreteTopology L] :
    ChartedSpace V (ComplexTorus L) :=
  (torus_projection_covering L).isLocalHomeomorph.chartedSpace Quotient.mk_surjective


private def rSpan {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (c : ι → ℝ) : V := ∑ i, c i • B.a i

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
private theorem rSpan_isotropic {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (c d : ι → ℝ) :
    R.bilin (rSpan B c) (rSpan B d) = 0 := by
  simp [rSpan, map_sum, LinearMap.sum_apply, B.aa]

omit [IsScalarTower ℝ ℂ V] in
private theorem rSpan_injective {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (B : PrincipalMarking R ι) (c : ι → ℝ) (h : rSpan B c = 0) :
    ∀ i, c i = 0 := by
  let b := B.basis.ofZLatticeBasis ℝ L
  have hsum : ∑ i : ι ⊕ ι, (Sum.elim c (fun _ => 0) i) • b i = 0 := by
    rw [Fintype.sum_sum_type]
    simpa [b,rSpan] using h
  have he := Fintype.linearIndependent_iff.1 b.linearIndependent (Sum.elim c (fun _ => 0)) hsum
  exact fun i => he (.inl i)

/-- The first half of a principal marking is linearly independent over the
complex numbers, not just over the reals. The argument uses positivity of
the Riemann form to make the real isotropic span transverse to its complex
translate. -/
theorem firstHalf_complexIndependent {L : Submodule ℤ V}
    [DiscreteTopology L] [IsZLattice ℝ L] {R : RiemannForm L}
    (B : PrincipalMarking R ι) : LinearIndependent ℂ B.a := by
  apply Fintype.linearIndependent_iff.2
  intro c hc
  let x := rSpan B (fun i => (c i).re)
  let y := rSpan B (fun i => (c i).im)
  have hsplit : ∑ i, c i • B.a i = x + I • y := by
    simp only [x,y,rSpan,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    conv_lhs => rw [← Complex.re_add_im (c i)]
    rw [add_smul, mul_comm _ I, mul_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hsplit] at hc
  have hxy : x = -(I • y) := eq_neg_iff_add_eq_zero.mpr hc
  have he : R.bilin y x = 0 := rSpan_isotropic B _ _
  rw [hxy,map_neg,neg_eq_zero] at he
  have hy : y=0 := by
    by_contra hne
    exact (ne_of_gt (R.positive _ hne)) he
  have hx : x=0 := by simpa only [hy,smul_zero,add_zero] using hc
  intro i
  apply Complex.ext
  · exact rSpan_injective B _ hx i
  · exact rSpan_injective B _ hy i


end


noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [FiniteDimensional ℂ V]

/-- The complex basis provided by the first half of a principal symplectic
marking. -/
public def firstHalf_complexBasis {L : Submodule ℤ V}
    [DiscreteTopology L] [IsZLattice ℝ L] {R : RiemannForm L}
    (B : PrincipalMarking R ι) : Module.Basis ι ℂ V := by
  refine basisOfLinearIndependentOfCardEqFinrank' B.a (firstHalf_complexIndependent B) ?_
  have h := Module.finrank_eq_card_basis (B.basis.ofZLatticeBasis ℝ L)
  have h' := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex,h,Fintype.card_sum] at h'
  omega


/-- The full period lattice in its normalized coordinates is generated by
the standard coordinate vectors and the columns of the period matrix. -/
def periodLattice (τ : Matrix ι ι ℂ) : Submodule ℤ (ι → ℂ) :=
  Submodule.span ℤ (Set.range (fun i : ι => Pi.single i (1 : ℂ)) ∪
    Set.range (fun j : ι => fun i : ι => τ i j))

def markedPeriodMatrix {L : Submodule ℤ V} {R : RiemannForm L}
    (B : PrincipalMarking R ι) (e : V ≃ₗ[ℂ] (ι → ℂ)) : Matrix ι ι ℂ :=
  fun i j => e (B.b j) i

/-- The normalized period data, including the map on the actual group quotients
induced by the complex-linear change of coordinates. -/
structure PeriodNormalForm {L : Submodule ℤ V} {R : RiemannForm L} (B : PrincipalMarking R ι) where
  coord : V ≃ₗ[ℂ] (ι → ℂ)
  first : ∀ i, coord (B.a i) = Pi.single i 1
  symmetric : (markedPeriodMatrix B coord).IsSymm
  positive_im : ((markedPeriodMatrix B coord).map Complex.im).PosDef
  torusEquiv : ComplexTorus L ≃+ ComplexTorus (periodLattice (markedPeriodMatrix B coord))
  torusContinuous : Continuous torusEquiv
  inverseContinuous : Continuous torusEquiv.symm
  torusLift : ∀ x, torusEquiv ((QuotientAddGroup.mk' L.toAddSubgroup) x) =
    (QuotientAddGroup.mk' (periodLattice (markedPeriodMatrix B coord)).toAddSubgroup) (coord x)

variable (ι V)

/-- Statement of the forward Riemann period theorem. -/
def RiemannPeriodForward : Prop :=
  ∀ (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
      (R : RiemannForm L) (B : PrincipalMarking R ι), Nonempty (PeriodNormalForm B)

variable {V}

/-- Statement of the converse Riemann period theorem. -/
def RiemannPeriodConverse : Prop :=
  ∀ (τ : Matrix ι ι ℂ), τ.IsSymm → (τ.map Complex.im).PosDef →
    ∃ d : DiscreteTopology (periodLattice τ),
      letI := d
      ∃ _ : IsZLattice ℝ (periodLattice τ),
      ∃ (R : RiemannForm (periodLattice τ)) (B : PrincipalMarking R ι),
        (∀ i, B.a i = Pi.single i 1) ∧ ∀ j i, B.b j i = τ i j

end
end

noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [FiniteDimensional ℂ V]
variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
variable {R : RiemannForm L} (B : PrincipalMarking R ι)

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [FiniteDimensional ℂ V]
  [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Moving the complex structure across the Riemann form reverses the sign. -/
public theorem RiemannForm.bilin_smul_I_left (R : RiemannForm L) (x y : V) :
    R.bilin (I • x) y = -R.bilin x (I • y) := by
  have h := R.compatible x (I • y)
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg] at h
  exact (neg_eq_iff_eq_neg.mp h)

private def polarizationMatrix : Matrix ι ι ℝ :=
  fun i j => R.bilin (B.a i) (I • B.a j)

omit [Fintype ι] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [FiniteDimensional ℂ V]
  [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem polarizationMatrix_swap (i j : ι) :
    polarizationMatrix B i j = polarizationMatrix B j i := by
  unfold polarizationMatrix
  rw [← R.alternating.neg_eq (I • B.a j) (B.a i), R.bilin_smul_I_left, neg_neg]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem i_rSpan (c : ι → ℝ) :
    I • rSpan B c = ∑ i, c i • (I • B.a i) := by
  rw [rSpan,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm (I : ℂ)]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem mixed_rSpan (c d : ι → ℝ) :
    R.bilin (rSpan B c) (I • rSpan B d) = dotProduct c (polarizationMatrix B *ᵥ d) := by
  rw [i_rSpan]
  simp [rSpan,Matrix.mulVec,dotProduct,polarizationMatrix,map_sum,LinearMap.sum_apply,
    Finset.mul_sum,mul_left_comm,mul_comm]
  exact Finset.sum_comm

omit [FiniteDimensional ℂ V] in
/-- Positivity of the polarization matrix on real coefficients follows
from the real independence of the first half of the marking. -/
private theorem polarizationMatrix_posDef : (polarizationMatrix B).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_,?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply] using polarizationMatrix_swap B j i
  · intro c hc
    have h : rSpan B c ≠ 0 := fun h => hc (funext (rSpan_injective B _ h))
    simpa only [star_trivial,mixed_rSpan] using R.positive _ h

private def periodCoordinates : V ≃ₗ[ℂ] (ι → ℂ) :=
  (firstHalf_complexBasis B).equivFun

private theorem periodCoordinates_a (i : ι) : periodCoordinates B (B.a i) = Pi.single i 1 := by
  let b := firstHalf_complexBasis B
  have hi : b i = B.a i := by
    dsimp only [b,firstHalf_complexBasis]
    simp [coe_basisOfLinearIndependentOfCardEqFinrank']
  change b.equivFun (B.a i) = _
  rw [← hi]
  funext j
  simpa only [Pi.single_apply,eq_comm] using b.equivFun_self i j

private theorem periodCoordinates_split (w : V) :
    w = rSpan B (fun i => (periodCoordinates B w i).re) +
      I • rSpan B (fun i => (periodCoordinates B w i).im) := by
  let b₀ := firstHalf_complexBasis B
  have h (i : ι) : b₀ i = B.a i := by
    dsimp only [b₀,firstHalf_complexBasis]
    simp [coe_basisOfLinearIndependentOfCardEqFinrank']
  calc
    w = ∑ i, (periodCoordinates B w i) • B.a i := by
      simpa only [periodCoordinates,b₀,Module.Basis.equivFun_apply,h] using (b₀.sum_repr w).symm
    _ = _ := by
      simp only [rSpan,Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      conv_lhs => rw [← Complex.re_add_im (periodCoordinates B w i)]
      rw [add_smul,mul_comm _ I,mul_smul]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl

/-- Expanding the mixed marking pairings gives `S * Im τ = 1`, where
`S` is the positive Gram matrix of `E(·, i ·)` on the first half. -/
private theorem period_mixed_pairing :
    polarizationMatrix B * (markedPeriodMatrix B (periodCoordinates B)).map Complex.im = 1 := by
  ext i j
  have h (w : ι → ℝ) : R.bilin (B.a i) (rSpan B w) = 0 := by
    simp [rSpan,map_sum,B.aa]
  calc
    (polarizationMatrix B * (markedPeriodMatrix B (periodCoordinates B)).map Complex.im) i j =
        R.bilin (B.a i) (I • rSpan B (fun k => (periodCoordinates B (B.b j) k).im)) := by
      rw [i_rSpan]
      simp [Matrix.mul_apply, Matrix.map_apply, markedPeriodMatrix,
        polarizationMatrix, map_sum, mul_comm]
    _ = R.bilin (B.a i) (B.b j) := by
      conv_rhs => rw [periodCoordinates_split B (B.b j)]
      rw [map_add,h,zero_add]
    _ = (1 : Matrix ι ι ℝ) i j := by rw [B.ab,Matrix.one_apply]

private theorem normalized_period_im_posDef :
    ((markedPeriodMatrix B (periodCoordinates B)).map Complex.im).PosDef := by
  have hs := polarizationMatrix_posDef B
  have hdet := (Matrix.isUnit_iff_isUnit_det (polarizationMatrix B)).1 hs.isUnit
  have eqY : (markedPeriodMatrix B (periodCoordinates B)).map Complex.im =
      (polarizationMatrix B)⁻¹ := by
    have he := congrArg (fun z => (polarizationMatrix B)⁻¹ * z) (period_mixed_pairing B)
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hdet,one_mul,mul_one] at he
    exact he
  rw [eqY]
  exact hs.inv


private theorem pair_normalized_periods (i j : ι) :
    R.bilin (B.b i) (B.b j) =
      (periodCoordinates B (B.b i) j).re - (periodCoordinates B (B.b j) i).re := by
  let xr (l : ι) := fun k => (periodCoordinates B (B.b l) k).re
  let yr (l : ι) := fun k => (periodCoordinates B (B.b l) k).im
  have hCol (l k : ι) : (polarizationMatrix B *ᵥ yr l) k = (1 : Matrix ι ι ℝ) k l := by
    have h := congrFun (congrFun (period_mixed_pairing B) k) l
    exact h
  have hCross (l m : ι) : R.bilin (rSpan B (xr l)) (I • rSpan B (yr m)) = xr l m := by
    rw [mixed_rSpan]
    simp [dotProduct,hCol,Matrix.one_apply, mul_ite]
  have he (l : ι) : B.b l = rSpan B (xr l) + I • rSpan B (yr l) :=
    periodCoordinates_split B (B.b l)
  calc
    _ = R.bilin (rSpan B (xr i) + I • rSpan B (yr i))
        (rSpan B (xr j) + I • rSpan B (yr j)) := congrArg₂ (fun x y : V => R.bilin x y) (he i) (he j)
    _ = _ := by
      simp only [map_add,LinearMap.add_apply,rSpan_isotropic,R.compatible,zero_add,add_zero]
      rw [← R.alternating.neg_eq (rSpan B (xr j)) (I • rSpan B (yr i)), hCross,hCross]
      change -xr j i + xr i j = xr i j - xr j i
      rw [sub_eq_add_neg,add_comm]

/-- The normalized period matrix is symmetric and its imaginary part is
positive definite. Both assertions are proved for the actual Riemann
form on the lattice. -/
private theorem normalized_period_relations :
    (markedPeriodMatrix B (periodCoordinates B)).IsSymm ∧
    ((markedPeriodMatrix B (periodCoordinates B)).map Complex.im).PosDef := by
  have hp := normalized_period_im_posDef B
  refine ⟨?_,hp⟩
  ext i j
  apply Complex.ext
  · have h := B.bb i j
    rw [pair_normalized_periods] at h
    exact sub_eq_zero.mp h
  · have h := congrFun (congrFun hp.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply,markedPeriodMatrix] using h


private theorem periodCoordinates_lattice :
    L.map ((periodCoordinates B).toLinearMap.restrictScalars ℤ) =
      periodLattice (markedPeriodMatrix B (periodCoordinates B)) := by
  let e := periodCoordinates B
  let f := e.toLinearMap.restrictScalars ℤ
  have hspan : Submodule.span ℤ (Set.range (fun i => (B.basis i).val)) = L := by
    have h := congrArg (fun S : Submodule ℤ L => S.map L.subtype) B.basis.span_eq
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype] at h
    rw [← Set.range_comp] at h
    have hr : Set.range (L.subtype ∘ B.basis) = Set.range (fun i => (B.basis i).val) := by
      congr 1
    rw [hr] at h
    exact h
  have hmap : L.map f = Submodule.span ℤ (Set.range (fun i => e (B.basis i).val)) := by
    calc
      L.map f = (Submodule.span ℤ (Set.range (fun i => (B.basis i).val))).map f :=
        congrArg (fun S : Submodule ℤ V => S.map f) hspan.symm
      _ = _ := by
        rw [Submodule.map_span,← Set.range_comp]
        rfl
  rw [hmap]
  unfold periodLattice
  congr 1
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl j => exact Or.inl ⟨j,(periodCoordinates_a B j).symm⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,periodCoordinates_a B i⟩
    · exact ⟨.inr i,rfl⟩

/-- Actual normalized quotient data attached to a principal symplectic marking. -/
private def normalizePeriods : PeriodNormalForm B := by
  let e := periodCoordinates B
  let P := periodLattice (markedPeriodMatrix B e)
  have hP : L.toAddSubgroup.map e.toAddEquiv.toAddMonoidHom = P.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup (periodCoordinates_lattice B)
  let q : ComplexTorus L ≃+ ComplexTorus P :=
    QuotientAddGroup.congr L.toAddSubgroup P.toAddSubgroup e.toAddEquiv hP
  have hq (x : V) : q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (e x) :=
    rfl
  have hi (y : ι → ℂ) : q.symm (QuotientAddGroup.mk y) = QuotientAddGroup.mk (e.symm y) := by
    apply q.injective
    rw [q.apply_symm_apply,hq,e.apply_symm_apply]
  refine ⟨e,periodCoordinates_a B,(normalized_period_relations B).1,
    (normalized_period_relations B).2,q,?_,?_,hq⟩
  · apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2
    have eComp : q ∘ QuotientAddGroup.mk =
        (QuotientAddGroup.mk (s := P.toAddSubgroup)) ∘ e := funext hq
    rw [eComp]
    exact QuotientAddGroup.continuous_mk.comp e.toLinearMap.continuous_of_finiteDimensional
  · apply (QuotientAddGroup.isQuotientMap_mk P.toAddSubgroup).continuous_iff.2
    have eComp : q.symm ∘ QuotientAddGroup.mk =
        (QuotientAddGroup.mk (s := L.toAddSubgroup)) ∘ e.symm := funext hi
    rw [eComp]
    exact QuotientAddGroup.continuous_mk.comp e.symm.toLinearMap.continuous_of_finiteDimensional

/-- Forward Riemann bilinear period theorem on genuine lattice quotients. -/
public theorem riemannPeriodForward : RiemannPeriodForward ι V := by
  intro L hD hL R B
  exact ⟨normalizePeriods B⟩


end

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The genuine quotient by a full discrete lattice is compact. -/
public theorem torus_compact (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (ComplexTorus L) := by
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  have hp (z w : V) (hw : w ∈ L) : p (z+w) = p z := by
    have h0 : p w = 0 := (QuotientAddGroup.eq_zero_iff _).2 hw
    rw [map_add,h0,add_zero]
  have hc := IsZLattice.isCompact_range_of_periodic L p QuotientAddGroup.continuous_mk hp
  have hu : Set.range p = Set.univ := Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective
  rw [hu] at hc
  exact ⟨hc⟩

end

end TruthMines.Core.AlgebraicGeometry.Hodge

end
