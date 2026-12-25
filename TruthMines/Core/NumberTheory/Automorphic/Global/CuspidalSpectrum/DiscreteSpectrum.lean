/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.CuspCriterion
public import TruthMines.Core.RepresentationTheory.CompactBicommutant
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSummand
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalFixedCharacter
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Discrete spectrum of the actual cuspidal Petersson space

Goldfeld--Jacquet, §7 and §8, following the rapid decay theorem:
the fixed split-central-character cusp space is a Hilbert direct sum
of irreducible unitary adelic representations with finite multiplicity.
The summands are actual closed subspaces, not abstract spectral labels.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical ENNReal InnerProductSpace
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => normOneGL n K
local notation "Q" => normOneAutomorphicQuotient n K
local notation "H" => MonoidHom.range (rationalNormOneGL n K)
local notation "π" => inverseCoset H
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
variable (hn : 0<n) (χ : Multiplicative ℝ→*Circle)
local notation "ρ" => cuspHilbertAction μ hn χ

set_option maxHeartbeats 800000 in
/-- Restriction of the actual full adelic action to the norm-one subgroup
is independent of the prescribed positive split-center character. -/
theorem cuspHilbertAction_normOne (g : G) (x : cuspHilbert μ) :
    ρ g.val x=cuspNormOneAction μ g x := by
  apply Subtype.ext
  have hm : determinantModulus n K g.val=1 := g.property
  have hχ : (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g.val))) : ℂ)=1 := by
    rw [hm,Real.log_one,show Multiplicative.ofAdd (0:ℝ)=1 from rfl,map_one]
    rfl
  calc
    _ = (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g.val))) : ℂ) •
        normOneRightRegular μ (normOneProjection hn g.val) x.val :=
      cuspHilbertAction_apply μ hn χ g.val x
    _ = normOneRightRegular μ g x.val := by rw [hχ,one_smul,normOneProjection_normOne hn g]
    _ = _ := (cuspNormOneAction_val μ g x).symm

/-- The invariant-subspace unitary equivalence is exactly the usual
unitary intertwiner condition on the two actual closed restricted actions. -/
theorem invariantUnitaryEquiv_iff_closedAction {J E : Type*}
    [Group J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : J→* (E→L[ℂ]E)) (S R : ClosedSubmodule ℂ E)
    (hS : IsClosedInvariant σ S) (hR : IsClosedInvariant σ R) :
    InvariantUnitaryEquiv σ S R ↔
      ∃ e : S.toSubmodule ≃ₗᵢ[ℂ] R.toSubmodule,
        ∀ g x,e (closedAction σ S hS g x)=closedAction σ R hR g (e x) := by
  constructor
  · rintro ⟨_,_,e,he⟩
    exact ⟨e,fun g x=>Subtype.ext (he g x (hS g x.val x.property))⟩
  · rintro ⟨e,he⟩
    refine ⟨hS,hR,e,fun g x hx=>?_⟩
    exact congrArg Subtype.val (he g x)

private theorem countable_nonzero_hilbertSummands {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (A : Set (ClosedSubmodule ℂ E))
    (hA : ∀ S∈A,S≠⊥)
    (h : IsHilbertSum ℂ (fun i : A=>i.val.toSubmodule) (fun i : A=>i.val.toSubmodule.subtypeₗᵢ)) :
    A.Countable := by
  classical
  choose x hx h0 using fun i : A=>Submodule.exists_mem_ne_zero_of_ne_bot
    (show i.val.toSubmodule≠⊥ from fun he=>hA i.val i.property (ClosedSubmodule.toSubmodule_injective he))
  let v (i : A) : E := (‖x i‖⁻¹ : ℂ) • x i
  have hv (i : A) : ‖v i‖=1 := norm_smul_inv_norm (h0 i)
  have hmem (i : A) : v i∈i.val := i.val.toSubmodule.smul_mem _ (hx i)
  have hd : Pairwise (fun i j : A=>Disjoint (Metric.ball (v i) (1/2)) (Metric.ball (v j) (1/2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hz : ⟪v i,v j⟫_ℂ=0 := h.OrthogonalFamily hij ⟨v i,hmem i⟩ ⟨v j,hmem j⟩
    have hs := norm_sub_sq (𝕜:=ℂ) (v i) (v j)
    rw [hv i,hv j,hz,map_zero] at hs
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i-v j)]
  let : Countable A := hd.countable_of_isOpen_disjoint (fun _=>Metric.isOpen_ball)
    (fun i=>⟨v i,Metric.mem_ball_self (by norm_num)⟩)
  exact Set.to_countable A

set_option maxHeartbeats 1000000 in
/-- The fixed split-center character cuspidal Petersson representation
decomposes into genuine irreducible closed invariant Hilbert summands;
each unitary equivalence class has finite multiplicity. -/
theorem discreteCuspidalSpectrum (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t)) :
    (∀ x : cuspHilbert μ,Continuous fun g=>ρ g x) ∧
    ∃ A : Set (ClosedSubmodule ℂ (cuspHilbert μ)),
      A.Countable ∧
      (∀ S∈A,IsClosedInvariant ρ S ∧ S≠⊥ ∧
        ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
          IsClosedInvariant ρ R → R≤S → R≠⊥ → R=S) ∧
      IsHilbertSum ℂ (fun i : A=>i.val.toSubmodule)
        (fun i : A=>i.val.toSubmodule.subtypeₗᵢ) ∧
      ∀ W : ClosedSubmodule ℂ (cuspHilbert μ), IsClosedInvariant ρ W → W≠⊥ →
        {S | S∈A ∧ InvariantUnitaryEquiv ρ W S}.Finite := by
  refine ⟨cuspHilbertAction_strongContinuous μ hn χ hχ,?_⟩
  have hcomm (T : RestrictedGLTest n K) (L : cuspHilbert μ→L[ℂ]cuspHilbert μ)
      (hL : ∀ g x,L (ρ g x)=ρ g (L x)) (x : cuspHilbert μ) :
      L (compactCuspTest μ hn T x)=compactCuspTest μ hn T (L x) := by
    apply compactCuspTest_commute μ hn T L _ x
    intro g y
    simpa only [cuspHilbertAction_normOne μ hn χ] using hL g.val y
  obtain ⟨A,hA,hSum,hFin⟩ := discreteHilbertSum_of_compact_bicommutant ρ
    (cuspHilbertAction_unitary μ hn χ) (compactCuspTest μ hn)
    (isCompactOperator_compactCuspTest μ hn) (compactCuspTest_separates μ hn) hcomm
  let : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by simp⟩
  let : SecondCountableTopology (normOneL2 n μ) := inferInstance
  let : TopologicalSpace.SeparableSpace (cuspHilbert μ) := inferInstance
  exact ⟨A,countable_nonzero_hilbertSummands A (fun S hS=>(hA S hS).2.1) hSum,hA,hSum,hFin⟩

private theorem closedAction_cyclic_of_minimal
    {J E : Type*} [Group J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ₀ : J→* (E→L[ℂ]E))
    (S : ClosedSubmodule ℂ E) (hS : IsClosedInvariant σ₀ S)
    (hmin : ∀ R : ClosedSubmodule ℂ E,IsClosedInvariant σ₀ R → R≤S → R≠⊥ → R=S)
    (x : S.toSubmodule) (hx : x≠0) :
    (Submodule.span ℂ (range fun g : J=>closedAction σ₀ S hS g x)).topologicalClosure=⊤ := by
  classical
  let σ := closedAction σ₀ S hS
  let P := Submodule.span ℂ (range fun g : J=>σ g x)
  let P' := P.topologicalClosure
  have hclose : IsClosed (P' : Set S.toSubmodule) := Submodule.isClosed_topologicalClosure P
  let R : ClosedSubmodule ℂ E :=
    ⟨P'.map S.toSubmodule.subtype,(S.toSubmodule.isClosedEmbedding_subtype S.isClosed).isClosedMap _ hclose⟩
  have hP (g : J) : P.map (σ g).toLinearMap≤P := by
    change (Submodule.span ℂ (range fun h : J=>σ h x)).map (σ g).toLinearMap≤_
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨g*h,by change σ (g*h) x=σ g (σ h x);rw [map_mul];rfl⟩
  have hR : IsClosedInvariant σ₀ R := by
    intro g y hy
    change y∈P'.map S.toSubmodule.subtype at hy
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
    have hm : MapsTo (σ g) (P : Set S.toSubmodule) P := fun a ha =>
      hP g (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
    refine Submodule.mem_map.mpr ⟨σ g z,?_,rfl⟩
    exact hm.closure (σ g).continuous hz
  have hRS : R≤S := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hxP : x∈P' := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨1,by change σ 1 x=x;rw [map_one];rfl⟩)
  have hR₀ : R≠⊥ := by
    intro h
    have hmem : x.val∈R := Submodule.mem_map.mpr ⟨x,hxP,rfl⟩
    rw [h] at hmem
    exact hx (Subtype.ext hmem)
  have he : R=S := hmin R hR hRS hR₀
  apply top_unique
  intro y _
  have hy : y.val∈R := he.symm ▸ y.property
  obtain ⟨z,hz,heq⟩ := Submodule.mem_map.mp hy
  exact (Subtype.ext heq : z=y) ▸ hz


/-- A nonzero vector in a genuine minimal invariant closed cusp
summand is cyclic for its actual restricted adelic action.  This is
the topological irreducibility hypothesis used by the native Satake
parameter theorem, without any extra admissibility assumption. -/
theorem cuspConstituent_cyclic (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant ρ S)
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant ρ R → R≤S → R≠⊥ → R=S)
    (x : S.toSubmodule) (hx : x≠0) :
    (Submodule.span ℂ (range fun g : AdelicGL n K =>
      closedAction ρ S hS g x)).topologicalClosure=⊤ := by
  exact closedAction_cyclic_of_minimal ρ S hS hmin x hx

set_option maxHeartbeats 800000 in
/-- In every irreducible summand from the actual cuspidal discrete
spectrum, the intrinsic Satake parameter exists uniquely at almost all
finite places with the reciprocal parameter on the actual Hilbert dual.
This uses the existing genuine cuspidal summand action and theorem. -/
theorem cuspConstituent_cofiniteReciprocalParameter {r : ℕ}
    (μ : Measure (normOneGL (r+1) K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ→*Circle) (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos r) χ) S)
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos r) χ) R → R≤S → R≠⊥ → R=S)
    (hS₀ : S≠⊥) :
    HasCofiniteReciprocalParameter (K:=K) (n:=r) (E:=S)
      (cuspidalSummandAction μ χ S hS) := by
  let : CompleteSpace S := S.isClosed.completeSpace_coe
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
    (fun he=>hS₀ (ClosedSubmodule.toSubmodule_injective he))
  exact cuspidalSummand_unramified_reciprocal μ χ S hS hχ
    (cuspConstituent_cyclic μ (Nat.succ_pos r) χ S hS hmin)

set_option maxHeartbeats 1300000 in
/-- Each nonzero closed invariant cusp summand of a continuous fixed
split-center-character representation contains a nonzero actual compact-test
vector represented by a genuine square-integrable cusp function with that
same character and all intrinsic quotient height moments. -/
theorem cuspConstituent_exists_rapidVector
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant ρ S) (hS₀ : S≠⊥) :
    ∃ T : RestrictedGLTest n K,∃ x : cuspHilbert μ,∃ f : squareCuspWithCharacter χ μ,
      x∈S ∧ compactCuspTest μ hn T x∈S ∧ compactCuspTest μ hn T x≠0 ∧
      cuspidalPeterssonVector χ μ f=compactCuspTest μ hn T x ∧
      (∀ g : G,f.val.val.val g.val=quotientConvolution μ T x.val (π g)) ∧
      HasQuotientHeightMoments μ f.val.val.val := by
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show S.toSubmodule≠⊥ from fun he=>hS₀ (ClosedSubmodule.toSubmodule_injective he))
  obtain ⟨T,hT⟩ := compactCuspTest_separates μ hn x hx₀
  have hc := closedCuspConvolution_cuspidal μ hn T x.val x.property
  have hr := integratedCuspTest_mem_range_of_cuspidal μ hn T x.val hc
  rw [←centralCuspToL2_range_eq hn χ μ hχ] at hr
  obtain ⟨f,hf⟩ := hr
  have hfv : cuspidalPeterssonVector χ μ f=compactCuspTest μ hn T x :=
    Subtype.ext (hf.trans (compactCuspTest_val μ hn T x).symm)
  have hfAE : descentCusp f.val.val =ᵐ[normOneAutomorphicMeasure n μ]
      quotientConvolution μ T x.val := by
    have he := (cuspToL2_ae μ f.val).symm
    change (cuspToL2 μ f.val)=integratedCuspTest μ T x.val at hf
    rw [hf] at he
    exact he.trans (integratedCuspTest_ae μ T x.val)
  have hfun := Measure.eq_of_ae_eq hfAE (continuous_descentCusp f.val.val)
    (continuous_quotientConvolution μ T x.val)
  have hrest (g : G) : f.val.val.val g.val=quotientConvolution μ T x.val (π g) :=
    (descentCusp_inverseCoset f.val.val g).symm.trans (congrFun hfun (π g))
  have hM := (GlobalRapidInput.ofClosedCuspConvolution μ hn T x.val x.property).height_moments
  have hm : HasQuotientHeightMoments μ f.val.val.val := by
    intro N
    have h := hM N
    change IntegrableOn (fun g : G=>‖quotientConvolution μ T x.val (π (normOneProjection hn g.val))‖^2 *
      quotientGLHeight g.val^N) _ _ at h
    simp_rw [normOneProjection_normOne] at h
    simpa only [HasQuotientHeightMoments,hrest] using h
  refine ⟨T,x,f,hx,?_,hT,hfv,hrest,hm⟩
  let P := S.toSubmodule.starProjection
  apply (S.toSubmodule.starProjection_eq_self_iff).mp
  rw [compactCuspTest_apply μ hn T x,←P.integral_comp_comm (integrable_closedCuspTest μ T x)]
  apply integral_congr_ae
  filter_upwards [] with g
  apply (S.toSubmodule.starProjection_eq_self_iff).mpr
  apply S.toSubmodule.smul_mem
  rw [←cuspHilbertAction_normOne μ hn χ]
  exact hS g.val x hx

end TruthMines.Core.NumberTheory.Automorphic.Global
end
