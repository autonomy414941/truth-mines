/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceWaveFlux5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceBrackets5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeWeightedVectorDivergence_density_change4
    {μ p : Vec4→ℝ} {V : Vec4→Vec4} {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hp : DifferentiableAt ℝ p x)
    (hV : DifferentiableAt ℝ V x) (hm : μ x≠0) (hn : p x≠0) :
    nativeWeightedVectorDivergence4 (fun z=>p z*μ z) V x=
      nativeWeightedVectorDivergence4 μ V x+fderiv ℝ p x (V x)/p x := by
  unfold nativeWeightedVectorDivergence4
  have he : (fun z=>(p z*μ z) • V z)=fun z=>p z • (μ z • V z) := funext fun z=>(smul_smul _ _ _).symm
  rw [he,nativeDivergence_density_mul4 (Z:=fun z=>μ z • V z) hp
    (fun j=>(proj4CLM j).differentiableAt.comp x (hμ.smul hV)),
    map_smul,smul_eq_mul]
  field_simp [hm,hn]; ring

lemma nativeBundleDivergence_density_change4 {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ p : Vec4→ℝ} {V : ι→Vec4→Vec4} (A : ι→Vec4→E→L[ℝ]E)
    (F : ι→Vec4→E) {x : Vec4}
    (hμ : DifferentiableAt ℝ μ x) (hp : DifferentiableAt ℝ p x)
    (hV : ∀ i,DifferentiableAt ℝ (V i) x) (hm : μ x≠0) (hn : p x≠0) :
    nativeBundleDivergence4 (fun z=>p z*μ z) V A F x=
      nativeBundleDivergence4 μ V A F x+∑ i,(fderiv ℝ p x (V i x)/p x) • F i x := by
  unfold nativeBundleDivergence4
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [nativeWeightedVectorDivergence_density_change4 hμ hp (hV i) hm hn,add_smul,add_assoc]

lemma nativeCalR_referenceSpatial_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (calR4 S g) X (nativeReferenceSpatialDirection4 S g w X)=
      calR4 S g X*⟪S.gradR4 (retractSection S X),w⟫_ℝ := by
  have hρ:=(((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hR:=(((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h: fderiv ℝ (nativeCollarCoordinates4 S g) X=_ := (hρ.prodMk hR).fderiv
  have he:=nativeReferenceSpatialDirection_push4 D hx w
  rw [h,ContinuousLinearMap.prod_apply] at he
  exact congrArg Prod.fst he

lemma nativeReferenceBase_eq4
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (i : Fin 5) (X : Vec4) :
    nativeReferenceBase4 S g a b i X=
      nativeReferenceSpatialDirection4 S g (proj4 (basisVec5 i)) X-
        ((basisVec5 i) 0/calR4 S g X) • stationaryTorusGen4 a b X := by
  unfold nativeReferenceBase4
  rw [nativeReferenceDerivativeCLM_apply5,proj4_embed4_5]

lemma nativeCalR_referenceBase_deriv4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {X : Vec4} (hx : X∈S.U_shell) (i : Fin 5) :
    fderiv ℝ (calR4 S g) X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)=
      calR4 S g X*⟪S.gradR4 (retractSection S X),proj4 (basisVec5 i)⟫_ℝ := by
  rw [nativeReferenceBase_eq4,map_sub,map_smul,calR4_drift_zero5 D Ω₁ Ω₂ hx,smul_zero,sub_zero,
    nativeCalR_referenceSpatial_deriv4 D hx]

lemma nativeAbs_mul_log_deriv4 {ρ κ : Vec4→ℝ} {x v : Vec4}
    (hρ : DifferentiableAt ℝ ρ x) (hκ : DifferentiableAt ℝ κ x)
    (hr : ρ x≠0) (hk : κ x≠0) :
    fderiv ℝ (fun z=>|ρ z| * κ z) x v/(|ρ x| * κ x)=
      fderiv ℝ ρ x v/ρ x+fderiv ℝ κ x v/κ x := by
  rcases hr.lt_or_gt with hn|hp
  · rw [(hρ.hasFDerivAt.abs_of_neg hn |>.fun_mul hκ.hasFDerivAt).fderiv]
    simp only [_root_.add_apply,_root_.neg_apply,_root_.smul_apply,smul_eq_mul,abs_of_neg hn]
    field_simp [hr,hk]; ring
  · rw [(hρ.hasFDerivAt.abs_of_pos hp |>.fun_mul hκ.hasFDerivAt).fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,abs_of_pos hp]
    field_simp [hr,hk]; ring

def nativePhysicalWeight4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) : ℝ :=
  |calR4 S g X| * nativePhysicalDensityCorrection4 S g X

def nativeDensityLogCorrection4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (i : Fin 5) (X : Vec4) : ℝ :=
  fderiv ℝ (nativePhysicalWeight4 S g) X (nativeReferenceBase4 S g a b i X)/nativePhysicalWeight4 S g X

/-- The real physical-to-logarithmic density discrepancy has a smooth
extension across the whole horizon for each reference direction.
The singular angular derivative disappears because the actual metric
density drift is flat. The proof uses the signed radial quotient. -/
theorem nativeDensityLogCorrection_extension4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i : Fin 5) :
    ∃ f : Vec4→ℝ,ContDiffOn ℝ ∞ f S.U_shell∧
      ∀ X∈nativeSignedShell4 S,nativeDensityLogCorrection4 S g Ω₁ Ω₂ i X=f X := by
  let κ:=nativePhysicalDensityCorrection4 S g
  let U:=nativeReferenceSpatialDirection4 S g (proj4 (basisVec5 i))
  let h:=fun X=>⟪S.gradR4 (retractSection S X),proj4 (basisVec5 i)⟫_ℝ
  let c:ℝ:=(basisVec5 i) 0
  have hκ:=nativePhysicalDensityCorrection_smooth4 D
  have hflat:=nativePhysicalDensityCorrection_drift_flat5 D
  obtain ⟨Q,hQ,hQeq⟩:=exists_smooth_radial_pow_quotient S 1 hflat.1
    (fun k hk x hx=>by
      have he:k=0:=Nat.lt_one_iff.mp hk
      subst k
      simpa only [Function.iterate_zero,id_eq,iterPderiv5] using hflat.2 x hx [])
  let q:=fun X=>collingFactor4 S g X*Q (embed4_5 0 X)
  have hq : ContDiffOn ℝ ∞ q S.U_shell :=
    (contDiffOn_collingFactor4 D).mul (hQ.comp embedSection_smooth.contDiffOn (embedSection_maps S))
  have hds : ContDiffOn ℝ ∞ (fun X=>fderiv ℝ κ X (U X)) S.U_shell :=
    (hκ.fderiv_of_isOpen S.isOpen_shell (by simp)).clm_apply (nativeReferenceSpatialDirection_smooth4 D _)
  have hhs : ContDiffOn ℝ ∞ h S.U_shell :=
    (S.contDiffOn_gradR4.comp (retractSection_smooth S) (fun _ hx=>(retractSection_mem S hx).1)).inner ℝ contDiffOn_const
  refine ⟨fun X=>h X+(fderiv ℝ κ X (U X)-c*q X)/κ X,
    hhs.add ((hds.sub (contDiffOn_const.mul hq)).div hκ
      (fun _ hx=>(nativePhysicalDensityCorrection_pos4 D hx).ne')) ,?_⟩
  intro X hx
  have hr : calR4 S g X≠0:=div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have hk:κ X≠0:=(nativePhysicalDensityCorrection_pos4 D hx.1).ne'
  have hdρ:=((contDiffOn_calR4 D).contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have hdκ: DifferentiableAt ℝ κ X := (hκ.contDiffAt (S.isOpen_shell.mem_nhds hx.1)).differentiableAt (by simp)
  have he:=hQeq (embed4_5 0 X) (embedSection_maps S hx.1)
  change fderiv ℝ κ (proj4 (embed4_5 0 X)) (stationaryTorusGen4 Ω₁ Ω₂ (proj4 (embed4_5 0 X)))=
    (S.r_fn (proj4 (embed4_5 0 X)))^1*Q (embed4_5 0 X) at he
  rw [proj4_embed4_5,pow_one] at he
  have hqEq : fderiv ℝ κ X (stationaryTorusGen4 Ω₁ Ω₂ X)=calR4 S g X*q X := by
    rw [he]
    unfold calR4 q
    field_simp [(collingFactor4_pos S g X).ne']
  unfold nativeDensityLogCorrection4 nativePhysicalWeight4
  rw [nativeAbs_mul_log_deriv4 hdρ hdκ hr hk,nativeCalR_referenceBase_deriv4 D hx.1]
  change calR4 S g X*h X/calR4 S g X+
    fderiv ℝ κ X (nativeReferenceBase4 S g Ω₁ Ω₂ i X)/κ X=_
  rw [nativeReferenceBase_eq4,map_sub,map_smul,hqEq]
  change calR4 S g X*h X/calR4 S g X+
    (fderiv ℝ κ X (U X)-(c/calR4 S g X)*(calR4 S g X*q X))/κ X=
      h X+(fderiv ℝ κ X (U X)-c*q X)/κ X
  rw [show calR4 S g X*h X/calR4 S g X=h X from by field_simp [hr],
    show (c/calR4 S g X)*(calR4 S g X*q X)=c*q X from by field_simp [hr]]

theorem nativeDensityLogCorrection_uniform4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→
      ∀ i,|nativeDensityLogCorrection4 S g Ω₁ Ω₂ i X|≤C := by
  choose f hf he using nativeDensityLogCorrection_extension4 D
  have hb (i : Fin 5) : ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<S.r₀/2→
      |nativeDensityLogCorrection4 S g Ω₁ Ω₂ i X|≤C := by
    obtain ⟨C,hC,hb⟩:=nativeZeroTime_compact_bound5 S
      (((hf i).comp contDiff_proj4.contDiffOn fun _ hz=>hz).continuousOn)
    refine ⟨C,hC,fun X hx hr=>?_⟩
    rw [he i X hx]
    have hsub : embed4_5 0 X∈S.subcollarSet5 (S.r₀/2) := by
      change proj4 (embed4_5 0 X)∈S.U_shell∧|S.r_fn (proj4 (embed4_5 0 X))|<_
      rw [proj4_embed4_5]
      exact ⟨hx.1,hr⟩
    simpa only [Function.comp_apply,proj4_embed4_5] using hb (embed4_5 0 X) hsub (embed4_5_zero _ _)
  choose C hC hB using hb
  refine ⟨∑ i,C i,Finset.sum_nonneg fun i _=>hC i,fun X hx hr i=>?_⟩
  exact (hB i X hx hr).trans (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
