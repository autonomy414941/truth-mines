/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineParallel
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.FieldSimp

/-! # Actual horizon sheets of the eigenline cover

The nonzero lapse gradient trivializes the eigenline over each
horizon. This proves the splitting of lifted connected horizons
without any assumed spherical topology. The conformal lapse has
strictly signed normal derivative on the two actual sheets. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "P" => proj S hgap
local notation "DP" => mfderiv I3 I3 (proj S hgap)
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

instance coverT2 [T2Space M] : T2Space C := by
  constructor
  intro x y hxy
  by_cases h : P x=P y
  · let t := trivializationAt Euc3 (TangentSpace I3) (P x)
    let B := P ⁻¹' t.baseSet
    have hB : IsOpen B := t.open_baseSet.preimage (proj_continuous S hgap)
    have hxB : x∈B := show P x∈t.baseSet from mem_baseSet_trivializationAt Euc3 _ _
    have hyB : y∈B := by
      change P y∈t.baseSet
      rw [←h]
      exact hxB
    have hT : t x.1≠t y.1 := by
      intro ht
      exact hxy (Subtype.ext (t.injOn (t.mem_source.mpr hxB) (t.mem_source.mpr hyB) ht))
    obtain ⟨A,D,hA,hD,hx,hy,hd⟩ := t2_separation hT
    let F (z : C) := t z.1
    have hF : ContinuousOn F B := t.continuousOn.comp continuous_subtype_val.continuousOn
      (fun z hz=>t.mem_source.mpr hz)
    refine ⟨B∩F ⁻¹' A,B∩F ⁻¹' D,hF.isOpen_inter_preimage hB hA,
      hF.isOpen_inter_preimage hB hD,⟨hxB,hx⟩,⟨hyB,hy⟩,?_⟩
    exact Set.disjoint_left.mpr (fun q hq hq'=>Set.disjoint_left.mp hd hq.2 hq'.2)
  · obtain ⟨A,D,hA,hD,hx,hy,hd⟩ := t2_separation h
    refine ⟨P ⁻¹' A,P ⁻¹' D,hA.preimage (proj_continuous S hgap),
      hD.preimage (proj_continuous S hgap),hx,hy,?_⟩
    exact Set.disjoint_left.mpr (fun q hq hq'=>Set.disjoint_left.mp hd hq hq')

instance coverLocallyPathConnected : LocallyPathConnectedSpace C :=
  ChartedSpace.locallyPathConnectedSpace HalfSpace3 C

theorem proj_component_surjective [ConnectedSpace M] (z : C) :
    P '' connectedComponent z=univ := by
  have hO : IsOpen (P '' connectedComponent z) :=
    (proj_isLocalHomeomorph S hgap).isOpenMap _ isOpen_connectedComponent
  have hK : IsClosed (P '' connectedComponent z) :=
    proj_isClosedMap S hgap _ isClosed_connectedComponent
  have hn : (P '' connectedComponent z).Nonempty := ⟨P z,z,mem_connectedComponent,rfl⟩
  exact IsClopen.eq_univ ⟨hK,hO⟩ hn

/-- The positive normal, given by the true normalized original lapse gradient.
The formula is used only where that gradient is nonzero. -/
def boundaryMagnitude (p : M) : ℝ :=
  Real.sqrt (S.g.form p (riemannianGrad S.g S.V p) (riemannianGrad S.g S.V p))

def boundaryNormal (p : M) : TangentSpace I3 p :=
  (boundaryMagnitude S p)⁻¹ • riemannianGrad S.g S.V p

theorem boundaryMagnitude_pos {p : M} (hp : p∈I3.boundary M) :
    0<boundaryMagnitude S p :=
  Real.sqrt_pos.2 (S.riemannian p _ (S.gradV_nonvanishing_boundary p hp))

theorem boundaryNormal_unit {p : M} (hp : p∈I3.boundary M) :
    S.g.form p (boundaryNormal S p) (boundaryNormal S p)=1 := by
  let b := boundaryMagnitude S p
  have hb : 0<b := boundaryMagnitude_pos S hp
  have hsq : b^2=S.g.form p (riemannianGrad S.g S.V p) (riemannianGrad S.g S.V p) :=
    Real.sq_sqrt (S.riemannian p _ (S.gradV_nonvanishing_boundary p hp)).le
  change S.g.form p (b⁻¹ • riemannianGrad S.g S.V p) (b⁻¹ • riemannianGrad S.g S.V p)=1
  simp only [map_smul,smul_apply,smul_eq_mul,←hsq]
  field_simp [hb.ne']

theorem boundaryNormal_smooth {p : M} (hp : p∈I3.boundary M) :
    ContMDiffAt I3 I3.tangent ∞ (T% (boundaryNormal S)) p := by
  have h := (Bundle.contMDiffAt_section p).mp
    ((S.g.smooth_form p).clm_bundle_apply₂ (S.gradV_smooth p) (S.gradV_smooth p))
  have hpos := S.riemannian p _ (S.gradV_nonvanishing_boundary p hp)
  have hb := (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp p h
  exact (hb.inv₀ (boundaryMagnitude_pos S hp).ne').smul_section (S.gradV_smooth p)

theorem boundaryNormal_eigen {p : M} (hp : p∈I3.boundary M) (u : TangentSpace I3 p) :
    staticWeyl3 S p (boundaryNormal S p) u =
      staticWeylLargest S hgap p * S.g.form p (boundaryNormal S p) u := by
  obtain ⟨U,ν,_,hU,_,hn⟩ := staticWeyl_exists_local_unit_eigenline S hgap p
  have hB := staticBoundary_grad_eq_normal_projection S hgap hp (ν p)
    (staticWeylLargest_pos S hgap p) (hn p hU).1 (hn p hU).2
  unfold boundaryNormal
  rw [hB]
  simp only [map_smul,smul_apply,smul_eq_mul,(hn p hU).2 u]
  ring

def signedBoundaryNormal (sign : Bool) : Fld :=
  if sign then boundaryNormal S else -boundaryNormal S

theorem signedBoundaryNormal_unit (sign : Bool) {p : M} (hp : p∈I3.boundary M) :
    S.g.form p (signedBoundaryNormal S sign p) (signedBoundaryNormal S sign p)=1 := by
  cases sign <;> simp [signedBoundaryNormal,boundaryNormal_unit S hp]

theorem signedBoundaryNormal_eigen (sign : Bool) {p : M} (hp : p∈I3.boundary M)
    (u : TangentSpace I3 p) : staticWeyl3 S p (signedBoundaryNormal S sign p) u =
      staticWeylLargest S hgap p*S.g.form p (signedBoundaryNormal S sign p) u := by
  cases sign <;> simp [signedBoundaryNormal,boundaryNormal_eigen S hgap hp u]

theorem signedBoundaryNormal_smooth (sign : Bool) {p : M} (hp : p∈I3.boundary M) :
    ContMDiffAt I3 I3.tangent ∞ (T% (signedBoundaryNormal S sign)) p := by
  cases sign
  · exact (boundaryNormal_smooth S hp).neg_section
  · exact boundaryNormal_smooth S hp

def boundarySection (sign : Bool) : M→C :=
  localSection S hgap (I3.boundary M) (signedBoundaryNormal S sign)
    (fun _ hp=>signedBoundaryNormal_unit S sign hp)
    (fun _ hp=>signedBoundaryNormal_eigen S hgap sign hp)

theorem boundarySection_proj (sign : Bool) (p : M) :
    P (boundarySection S hgap sign p)=p := localSection_proj S hgap _ _ _ p

theorem boundarySection_val (sign : Bool) {p : M} (hp : p∈I3.boundary M) :
    (boundarySection S hgap sign p).1=TotalSpace.mk' Euc3 p (signedBoundaryNormal S sign p) :=
  localSection_val S hgap _ _ _ hp

theorem boundarySection_continuous (sign : Bool) :
    ContinuousOn (boundarySection S hgap sign) (I3.boundary M) :=
  localSection_continuousOn S hgap _ (fun _ hp=>(signedBoundaryNormal_smooth S sign hp).contMDiffWithinAt) _ _

theorem boundarySection_ne {p : M} (hp : p∈I3.boundary M) :
    boundarySection S hgap true p≠boundarySection S hgap false p := by
  intro h
  have hh := congrArg Subtype.val h
  rw [boundarySection_val S hgap true hp,boundarySection_val S hgap false hp] at hh
  have he := TotalSpace.mk_injective p hh
  change boundaryNormal S p = -boundaryNormal S p at he
  have hN := congrArg (fun u=>S.g.form p u (boundaryNormal S p)) he
  rw [map_neg,neg_apply,boundaryNormal_unit S hp] at hN
  norm_num at hN

theorem boundarySection_exhaustive (z : C) (hz : z∈I3.boundary C) :
    z=boundarySection S hgap true (P z) ∨ z=boundarySection S hgap false (P z) := by
  have hp : P z∈I3.boundary M := by rw [cover_boundary_eq] at hz; exact hz
  rcases vec_sign S hgap z (boundaryNormal S (P z))
    (boundaryNormal_unit S hp) (boundaryNormal_eigen S hgap hp) with h | h
  · left
    apply Subtype.ext
    rw [boundarySection_val S hgap true hp]
    change TotalSpace.mk' Euc3 (P z) (vec S hgap z)=TotalSpace.mk' Euc3 (P z) (boundaryNormal S (P z))
    rw [h]
  · right
    apply Subtype.ext
    rw [boundarySection_val S hgap false hp]
    change TotalSpace.mk' Euc3 (P z) (vec S hgap z)=TotalSpace.mk' Euc3 (P z) (-boundaryNormal S (P z))
    rw [h]

theorem boundarySection_image_disjoint (A B : Set M) (hAB : Disjoint A B)
    (s t : Bool) : Disjoint (boundarySection S hgap s '' A) (boundarySection S hgap t '' B) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hh := congrArg P he
  rw [boundarySection_proj,boundarySection_proj] at hh
  exact Set.disjoint_left.mp hAB hp (hh ▸ hq)

theorem boundarySection_sign_disjoint (A : Set M) (hA : A⊆I3.boundary M) :
    Disjoint (boundarySection S hgap true '' A) (boundarySection S hgap false '' A) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hh := congrArg P he
  rw [boundarySection_proj,boundarySection_proj] at hh
  subst q
  exact boundarySection_ne S hgap (hA hp) he.symm

/-- Each actual connected compact horizon splits into two connected
compact disjoint lifts, with projection onto the original horizon. -/
theorem horizon_split {A : Set M} (hA : A⊆I3.boundary M)
    (hC : IsCompact A) (hc : IsConnected A) :
    let plus := boundarySection S hgap true '' A
    let minus := boundarySection S hgap false '' A
    IsCompact plus ∧ IsCompact minus ∧ IsConnected plus ∧ IsConnected minus ∧
      Disjoint plus minus ∧ plus∪minus=P ⁻¹' A ∧ P '' plus=A ∧ P '' minus=A := by
  have hP : ContinuousOn (boundarySection S hgap true) A :=
    (boundarySection_continuous S hgap true).mono hA
  have hM : ContinuousOn (boundarySection S hgap false) A :=
    (boundarySection_continuous S hgap false).mono hA
  refine ⟨hC.image_of_continuousOn hP,hC.image_of_continuousOn hM,
    hc.image _ hP,hc.image _ hM,boundarySection_sign_disjoint S hgap A hA,?_,?_,?_⟩
  · ext z
    constructor
    · rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩) <;> simpa only [mem_preimage,boundarySection_proj] using hp
    · intro hz
      have hbd : z∈I3.boundary C := by rw [cover_boundary_eq]; exact hA hz
      rcases boundarySection_exhaustive S hgap z hbd with h|h
      · exact Or.inl ⟨P z,hz,h.symm⟩
      · exact Or.inr ⟨P z,hz,h.symm⟩
  · rw [Set.image_image,show (fun x=>P (boundarySection S hgap true x))=id from funext (boundarySection_proj S hgap true),Set.image_id]
  · rw [Set.image_image,show (fun x=>P (boundarySection S hgap false x))=id from funext (boundarySection_proj S hgap false),Set.image_id]

def conformalLapse (z : C) : ℝ := S.V (P z)*staticWeylScale S hgap (P z)

theorem conformalLapse_smooth : ContMDiff I3 𝓘(ℝ,ℝ) ∞ (conformalLapse S hgap) :=
  (S.V_smooth.comp (proj_smooth S hgap)).mul ((staticWeylScale_smooth S hgap).comp (proj_smooth S hgap))

theorem conformalLapse_zero {z : C} (hz : z∈I3.boundary C) :
    conformalLapse S hgap z=0 := by
  have hp : P z∈I3.boundary M := by rw [cover_boundary_eq] at hz; exact hz
  simp [conformalLapse,S.V_zero_boundary _ hp]

theorem conformalLapse_pos {z : C} (hz : z∈I3.interior C) :
    0<conformalLapse S hgap z := by
  have hp : P z∈I3.interior M := by rw [cover_interior_eq] at hz; exact hz
  exact mul_pos (S.V_pos_interior _ hp) (staticWeylScale_pos S hgap _)

theorem conformalLine_push (z : C) :
    DP z (conformalLine S hgap z)=(staticWeylScale S hgap (P z))⁻¹ • vec S hgap z := by
  simp only [conformalLine,map_smul,tautological_push]

theorem conformalLapse_rate (z : C) (u : TangentSpace I3 z) :
    mvfderiv I3 (conformalLapse S hgap) z u =
      mvfderiv I3 (S.V * staticWeylScale S hgap) (P z) (DP z u) := by
  change mvfderiv I3 ((S.V * staticWeylScale S hgap) ∘ P) z u=_
  exact mvfderiv_comp_apply z
    (((S.V_smooth.mul (staticWeylScale_smooth S hgap)) (P z)).mdifferentiableAt (by simp))
    ((proj_smooth S hgap z).mdifferentiableAt (by simp)) u

theorem conformalLapse_boundary_rate (z : C) (hz : z∈I3.boundary C)
    (s : Bool) (hs : z=boundarySection S hgap s (P z)) :
    mvfderiv I3 (conformalLapse S hgap) z (conformalLine S hgap z) =
      if s then boundaryMagnitude S (P z) else -boundaryMagnitude S (P z) := by
  have hp : P z∈I3.boundary M := by rw [cover_boundary_eq] at hz; exact hz
  have hvec : vec S hgap z=signedBoundaryNormal S s (P z) := by
    have he := congrArg Subtype.val hs
    rw [boundarySection_val S hgap s hp] at he
    exact TotalSpace.mk_injective (P z) he
  have hr := (staticWeylScale_smooth S hgap (P z)).mdifferentiableAt (by simp)
  have hV := (S.V_smooth (P z)).mdifferentiableAt (by simp)
  have hrp := (staticWeylScale_pos S hgap (P z)).ne'
  rw [conformalLapse_rate,conformalLine_push,mvfderiv_mul hV hr,S.V_zero_boundary _ hp]
  simp only [zero_smul,zero_add,smul_apply,map_smul,smul_eq_mul]
  rw [inv_mul_cancel_left₀ hrp]
  rw [hvec,←staticGrad_pair S]
  let b := boundaryMagnitude S (P z)
  have hb : 0<b := boundaryMagnitude_pos S hp
  have hsq : b^2=S.g.form (P z) (riemannianGrad S.g S.V (P z)) (riemannianGrad S.g S.V (P z)) :=
    Real.sq_sqrt (S.riemannian _ _ (S.gradV_nonvanishing_boundary _ hp)).le
  cases s <;> simp only [signedBoundaryNormal, Bool.false_eq_true,ite_false,ite_true,boundaryNormal]
  · change S.g.form (P z) (riemannianGrad S.g S.V (P z))
      (-(b⁻¹ • riemannianGrad S.g S.V (P z))) = -b
    rw [map_neg,map_smul,smul_eq_mul,←hsq]
    field_simp [hb.ne']
  · change S.g.form (P z) (riemannianGrad S.g S.V (P z))
      (b⁻¹ • riemannianGrad S.g S.V (P z))=b
    rw [map_smul,smul_eq_mul,←hsq]
    field_simp [hb.ne']

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The conformal lapse differential lies exactly along the actual global
parallel line, not just along a chosen coordinate direction. -/
theorem conformalLapse_rate_parallel (z : C) (u : TangentSpace I3 z) :
    mvfderiv I3 (conformalLapse S hgap) z u =
      mvfderiv I3 (conformalLapse S hgap) z (conformalLine S hgap z) *
        (conformalMetric S hgap).form z (conformalLine S hgap z) u := by
  obtain ⟨U,ν,e,hU,hze,_,hν,hn,he,hm,hvec⟩ := exists_local_smooth_sheet S hgap z
  have h := staticRepeated_unitLine_lapse_scale S hgap hU ν hν
    (fun q hq=>⟨hn q hq,he q hq⟩) (hm hze) (DP z u)
  rw [conformalLapse_rate,conformalLapse_rate,conformalLine_push]
  change _ = _ * (pullbackMetric S hgap (staticConformalMetric S hgap)).form z _ _
  rw [pullbackMetric_pair,staticConformalMetric_pair,conformalLine_push]
  simp only [map_smul,smul_apply,smul_eq_mul,hvec z hze]
  rw [h]
  field_simp [(staticWeylScale_pos S hgap (P z)).ne']

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
