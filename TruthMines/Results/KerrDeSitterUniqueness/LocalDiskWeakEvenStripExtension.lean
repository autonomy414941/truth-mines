/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
import Mathlib.Tactic

/-! # Local-to-global weak even reflection across a strip

Only actual local integrability, the distributional inequality on an
expanded strip, and almost-everywhere seam parity are used. Positive
compact-test localization prevents any sign loss on overlaps.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Function Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def evenExpandedStrip (ell eps:ℝ):Set Plane :=
  {z | -eps<z 1 ∧ z 1<ell+eps}

theorem evenExpandedStrip_open (ell eps:ℝ):IsOpen (evenExpandedStrip ell eps):=by
  have hc:=PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 1
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private theorem fold_agreement {ell eps:ℝ}(he:0<eps)(hsmall:eps<ell/2)(v:Plane→ℝ)
    (h0:∀ᵐ z ∂volume, |z 1|<eps → v (angularReflect 0 z)=v z)
    (h1:∀ᵐ z ∂volume, |z 1-ell|<eps → v (angularReflect ell z)=v z):
    ∀ᵐ z ∂volume, z∈evenExpandedStrip ell eps → evenPeriodicFold ell v z=v z := by
  have hl:0<ell:=by linarith
  filter_upwards [h0,h1] with z hz0 hz1 hz
  change -eps<z 1 ∧ z 1<ell+eps at hz
  by_cases hn:z 1<0
  · have hr:(angularReflect 0 z) 1∈Icc 0 ell:=by
      rw [(angularReflect_coords 0 z).2]
      constructor <;> linarith [hz.1]
    have hv:evenPeriodicFold ell v (angularReflect 0 z)=evenPeriodicFold ell v z:=by
      unfold evenPeriodicFold
      rw [(angularReflect_coords 0 z).1,(angularReflect_coords 0 z).2,mul_zero,zero_sub,
        foldedAngle_neg]
    rw [←hv,evenPeriodicFold_principal hl v _ hr]
    exact hz0 (by rw [abs_of_neg hn]; linarith [hz.1])
  · by_cases hs:z 1≤ell
    · exact evenPeriodicFold_principal hl v z ⟨le_of_not_gt hn,hs⟩
    · rw [evenPeriodicFold_second hl v z ⟨le_of_not_ge hs,by linarith [hz.2]⟩]
      exact hz1 (by rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hs))]; linarith [hz.2])

private def stripChart (ell:ℝ)(i:ℤ×Bool):Plane≃ᵐPlane :=
  let T:=horizonAffineEquiv 0 ((i.1:ℝ)*(2*ell)) false
  if i.2 then T.trans (angularReflect ell) else T

private theorem stripChart_preserving (ell:ℝ)(i:ℤ×Bool):
    MeasurePreserving (stripChart ell i) volume volume:=by
  rcases i with ⟨n,b⟩
  cases b
  · exact horizonAffine_preserving 0 _ false
  · exact (angularReflect_preserving ell).comp (horizonAffine_preserving 0 _ false)

private theorem stripChart_smooth (ell:ℝ)(i:ℤ×Bool):
    ContDiff ℝ ∞ (stripChart ell i : Plane→Plane):=by
  rcases i with ⟨n,b⟩
  cases b
  · exact horizonAffine_smooth 0 _ false
  · exact (angularReflect_smooth ell).comp (horizonAffine_smooth 0 _ false)

private theorem stripChart_symm_smooth (ell:ℝ)(i:ℤ×Bool):
    ContDiff ℝ ∞ ((stripChart ell i).symm : Plane→Plane):=by
  rcases i with ⟨n,b⟩
  cases b
  · exact horizonAffine_smooth (-0) _ false
  · change ContDiff ℝ ∞ ((horizonAffineEquiv 0 ((n:ℝ)*(2*ell)) false).symm ∘
      (angularReflect ell).symm)
    rw [angularReflect_symm]
    exact (horizonAffine_smooth (-0) _ false).comp (angularReflect_smooth ell)

private theorem stripChart_laplacian (ell:ℝ)(i:ℤ×Bool){f:Plane→ℝ}
    (hf:ContDiff ℝ ∞ f)(z:Plane):
    Laplacian.laplacian (f∘stripChart ell i) z=Laplacian.laplacian f (stripChart ell i z):=by
  rcases i with ⟨n,b⟩
  cases b
  · exact horizonAffine_laplacian 0 _ false hf.contDiffAt
  · change Laplacian.laplacian ((f∘angularReflect ell)∘horizonAffine 0 ((n:ℝ)*(2*ell)) false) z=_
    rw [horizonAffine_laplacian 0 _ false ((hf.comp (angularReflect_smooth ell)).contDiffAt),
      angularReflect_laplacian ell hf]
    rfl

private theorem stripChart_fold {ell:ℝ}(hl:0<ell)(v:Plane→ℝ)(i:ℤ×Bool)(z:Plane):
    evenPeriodicFold ell v (stripChart ell i z)=evenPeriodicFold ell v z:=by
  rcases i with ⟨n,b⟩
  cases b
  · exact evenPeriodicFold_shift hl v z n
  · change evenPeriodicFold ell v (angularReflect ell (horizonAffine 0 ((n:ℝ)*(2*ell)) false z))=_
    rw [evenPeriodicFold_reflect hl,evenPeriodicFold_shift hl]

private theorem stripChart_cover {ell eps:ℝ}(hl:0<ell)(he:0<eps)(z:Plane):
    ∃i:ℤ×Bool,stripChart ell i z∈evenExpandedStrip ell eps:=by
  let p:ℝ:=2*ell
  let n:ℤ:= -⌊z 1/p⌋
  have hp:0<p:=by dsimp [p]; positivity
  have hx:0≤(n:ℝ)*p+z 1 ∧ (n:ℝ)*p+z 1<p:=by
    have ha:((⌊z 1/p⌋:ℤ):ℝ)≤z 1/p:=Int.floor_le _
    have hb:z 1/p<((⌊z 1/p⌋:ℤ):ℝ)+1:=Int.lt_floor_add_one _
    have ha':=((le_div_iff₀ hp).mp ha)
    have hb':=((div_lt_iff₀ hp).mp hb)
    dsimp [n]
    push_cast
    constructor <;> nlinarith
  let w:=horizonAffine 0 ((n:ℝ)*p) false z
  have hw:w 1=(n:ℝ)*p+z 1:=(horizonAffine_coords 0 _ false z).2
  by_cases ht:w 1≤ell
  · refine ⟨(n,false),?_⟩
    change -eps<w 1 ∧ w 1<ell+eps
    exact ⟨by linarith [hx.1,hw],by linarith⟩
  · refine ⟨(n,true),?_⟩
    change -eps<(angularReflect ell w) 1 ∧ (angularReflect ell w) 1<ell+eps
    rw [(angularReflect_coords ell w).2]
    dsimp [p] at hx hw
    constructor <;> linarith [hx.2,hw,lt_of_not_ge ht]

/-- The local weak sign can be summed across a finite open cover, using
only nonnegative smooth compact test pieces. -/
theorem positive_smooth_test_split {U W:Set Plane}(hU:IsOpen U)(hW:IsOpen W)
    {φ:Plane→ℝ}(hφ:IsSmoothTestOn (U∪W) φ)(hn:∀x,0≤φ x):
    ∃ φU φW:Plane→ℝ,IsSmoothTestOn U φU ∧ IsSmoothTestOn W φW ∧
      (∀x,0≤φU x) ∧ (∀x,0≤φW x) ∧ φ=φU+φW:=by
  let K:=tsupport φ \ W
  have hK:IsCompact K:=hφ.2.1.diff hW
  have hKU:K⊆U:=fun x hx=>(hφ.2.2 hx.1).resolve_right hx.2
  obtain ⟨O,hO,hKO,hOU,hc⟩:=exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨η,hη,hη0,hη1,hone⟩:=exists_smoothCutoff_of_isCompact_subset_isOpen hc hU hOU
  let φU:=φ*η
  let φW:=φ*(1-η)
  refine ⟨φU,φW,⟨hφ.1.mul hη.1,hφ.2.1.mul_right,tsupport_mul_subset_right.trans hη.2.2⟩,
    ⟨hφ.1.mul (contDiff_const.sub hη.1),hφ.2.1.mul_right,?_⟩,?_,?_,?_⟩
  · intro x hx
    by_contra hxn
    have hxK:x∈K:=⟨tsupport_mul_subset_left hx,hxn⟩
    have hz:φW=ᶠ[𝓝 x] fun _=>0:=by
      filter_upwards [hO.mem_nhds (hKO hxK)] with y hy
      change φ y*(1-η y)=0
      rw [hone y (subset_closure hy),sub_self,mul_zero]
    have hh:x∉tsupport φW:=by
      rw [tsupport,mem_closure_iff_frequently]
      exact Filter.not_frequently.mpr (hz.mono fun y hy=>notMem_support.mpr hy)
    exact hh hx
  · exact fun x=>mul_nonneg (hn x) (hη0 x)
  · exact fun x=>mul_nonneg (hn x) (sub_nonneg.mpr (hη1 x))
  · funext x
    change φ x=φ x*η x+φ x*(1-η x)
    ring

def WeaklySuperharmonicOn (V:Plane→ℝ)(U:Set Plane):Prop :=
  ∀ φ:Plane→ℝ,IsSmoothTestOn U φ→(∀x,0≤φ x)→
    (∫x,V x*Laplacian.laplacian φ x)≤0

/-- Local weak sign on two overlapping open sets gives the weak sign on
 their union. Integrability is only required on its compact subsets. -/
theorem weak_superharmonic_on_union {V:Plane→ℝ}{U W:Set Plane}
    (hV:∀K:Set Plane,IsCompact K→K⊆U∪W→IntegrableOn V K)
    (hU:IsOpen U)(hW:IsOpen W)(hu:WeaklySuperharmonicOn V U)(hw:WeaklySuperharmonicOn V W):
    WeaklySuperharmonicOn V (U∪W):=by
  intro φ hφ hn
  obtain ⟨a,b,ha,hb,han,hbn,he⟩:=positive_smooth_test_split hU hW hφ hn
  have hi (g:Plane→ℝ)(hs:IsSmoothTestOn (U∪W) g):
      Integrable (fun x=>V x*Laplacian.laplacian g x) := by
    have H:=hV (tsupport g) hs.2.1 hs.2.2
    have H':=H.mul_of_top_right ((weakSchauder_laplacian_continuous (hs.1.of_le (by simp))).memLp_top_of_hasCompactSupport
      (weakSchauder_laplacian_compact hs.2.1) (volume.restrict (tsupport g)))
    have H'' : IntegrableOn (fun x=>V x*Laplacian.laplacian g x) (tsupport g) := by
      rw [show (fun x=>V x*Laplacian.laplacian g x)=Laplacian.laplacian g*V by
        funext x
        exact mul_comm _ _]
      exact H'
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp H''
    intro x hx
    apply weakSchauder_laplacian_tsupport_subset g
    apply subset_tsupport
    intro hz
    exact hx (by simp [hz])
  have hsum:(fun x=>V x*Laplacian.laplacian φ x)=
     (fun x=>V x*Laplacian.laplacian a x)+(fun x=>V x*Laplacian.laplacian b x):=by
    funext x
    rw [he,(ha.1.contDiffAt.of_le (by simp)).laplacian_add (hb.1.contDiffAt.of_le (by simp))]
    simp only [Pi.add_apply,mul_add]
  rw [hsum]
  change (∫ x,V x*Laplacian.laplacian a x+V x*Laplacian.laplacian b x)≤0
  rw [integral_add (hi a ⟨ha.1,ha.2.1,ha.2.2.trans Set.subset_union_left⟩)
    (hi b ⟨hb.1,hb.2.1,hb.2.2.trans Set.subset_union_right⟩)]
  exact add_nonpos (hu a ha han) (hw b hb hbn)

private theorem weakOn_cover {ι:Type*}(V:Plane→ℝ)(hV:LocallyIntegrable V volume)
    (P:ι→Set Plane)(ho:∀i,IsOpen (P i))(hc:∀x,∃i,x∈P i)
    (hw:∀i,WeaklySuperharmonicOn V (P i)):WeaklySuperharmonic V:=by
  classical
  have hfin (t:Finset ι):WeaklySuperharmonicOn V (⋃i∈t,P i):=by
    induction t using Finset.induction_on with
    | empty =>
      intro φ hφ hn
      have hzero:φ=0:=by
        funext x
        exact image_eq_zero_of_notMem_tsupport (fun hx=>by simpa using hφ.2.2 hx)
      rw [hzero]
      change (∫ x,V x*Laplacian.laplacian (fun _ : Plane=> (0:ℝ)) x)≤0
      simp [InnerProductSpace.laplacian_const]
    | @insert i t hit ih =>
      rw [show (⋃j∈insert i t,P j)=P i∪(⋃j∈t,P j) by ext x; simp]
      exact weak_superharmonic_on_union (fun K hk _=>hV.integrableOn_isCompact hk) (ho i) (isOpen_iUnion fun j=>isOpen_iUnion fun _=>ho j) (hw i) ih
  intro φ hφ hn
  obtain ⟨t,ht⟩:=hφ.2.1.elim_finite_subcover P ho (fun x _=>mem_iUnion.mpr (hc x))
  exact hfin t φ ⟨hφ.1,hφ.2.1,ht⟩ hn

private theorem transported_weakOn {V v:Plane→ℝ}{U:Set Plane}
    (T:Plane≃ᵐPlane)(hT:MeasurePreserving T volume volume)
    (hs:ContDiff ℝ ∞ (T:Plane→Plane))(hs':ContDiff ℝ ∞ (T.symm:Plane→Plane))
    (hl:∀(g:Plane→ℝ),ContDiff ℝ ∞ g→∀x,
      Laplacian.laplacian (g∘T) x=Laplacian.laplacian g (T x))
    (ha:∀ᵐ x ∂volume,x∈T⁻¹' U→V x=v (T x))(hv:WeaklySuperharmonicOn v U):
    WeaklySuperharmonicOn V (T⁻¹' U):=by
  intro φ hφ hn
  let ψ:=φ∘T.symm
  have hψs:ContDiff ℝ ∞ ψ:=hφ.1.comp hs'
  have hsub:tsupport ψ⊆T.symm ⁻¹' tsupport φ:=
    tsupport_comp_subset_preimage φ hs'.continuous
  have hpre:T.symm ⁻¹' tsupport φ=T '' tsupport φ:=by
    ext x
    constructor
    · intro hx
      exact ⟨T.symm x,hx,T.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [hpre] at hsub
  have hψ:IsSmoothTestOn U ψ:=⟨hψs,
    (hφ.2.1.image hs.continuous).of_isClosed_subset isClosed_closure hsub,
    fun x hx=>by
      obtain ⟨y,hy,rfl⟩:=hsub hx
      exact hφ.2.2 hy⟩
  have he:ψ∘T=φ:=by
    funext x
    simp [ψ]
  have hlap(x:Plane):Laplacian.laplacian φ x=Laplacian.laplacian ψ (T x):=by
    rw [←hl ψ hψs,he]
  have hEq:(∫x,V x*Laplacian.laplacian φ x)=∫x,v (T x)*Laplacian.laplacian ψ (T x):=by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [←hlap]
    by_cases hh:x∈T⁻¹' U
    · rw [hx hh]
    · have hz:Laplacian.laplacian φ x=0:=image_eq_zero_of_notMem_tsupport
        (fun hm=>hh (hφ.2.2 (weakSchauder_laplacian_tsupport_subset φ hm)))
      simp [hz]
  rw [hEq,hT.integral_comp T.measurableEmbedding (fun x=>v x*Laplacian.laplacian ψ x)]
  exact hv ψ hψ (fun x=>hn (T.symm x))

/-- Repeated even reflection of the actual weak field. Seam parity is
required on both open overlap bands; no pointwise trace is assumed. -/
theorem weak_superharmonic_strip_even_periodic_extension {ell eps:ℝ}
    (he:0<eps)(hsmall:eps<ell/2)(v:Plane→ℝ)(hv:Measurable v)
    (hi:∀K:Set Plane,IsCompact K→K⊆evenExpandedStrip ell eps→IntegrableOn v K)
    (hw:∀φ:Plane→ℝ,IsSmoothTestOn (evenExpandedStrip ell eps) φ→(∀x,0≤φ x)→
      (∫x,v x*Laplacian.laplacian φ x)≤0)
    (h0:∀ᵐ z ∂volume,|z 1|<eps→v (angularReflect 0 z)=v z)
    (h1:∀ᵐ z ∂volume,|z 1-ell|<eps→v (angularReflect ell z)=v z):
    ∃V:Plane→ℝ,Measurable V ∧ LocallyIntegrable V volume ∧ WeaklySuperharmonic V ∧
      V=ᵐ[volume.restrict (evenExpandedStrip ell eps)]v ∧
      (∀z,V (z+(2*ell)•stdBasis 1)=V z) ∧
      (∀z,z 1∈Icc ell (2*ell)→V z=v (angularReflect ell z)):=by
  let V:=evenPeriodicFold ell v
  let U:=evenExpandedStrip ell eps
  let T:=stripChart ell
  let P:ℤ×Bool→Set Plane:=fun i=>T i⁻¹' U
  have hl:0<ell:=by linarith
  have hU:IsOpen U:=evenExpandedStrip_open ell eps
  have hP(i:ℤ×Bool):IsOpen (P i):=hU.preimage (stripChart_smooth ell i).continuous
  have hcover(x:Plane):∃i,x∈P i:=stripChart_cover hl he x
  have ha:∀ᵐ x ∂volume,x∈U→V x=v x:=fold_agreement he hsmall v h0 h1
  have hPa(i:ℤ×Bool):∀ᵐ x ∂volume,x∈P i→V x=v (T i x):=by
    have H:=stripChart_preserving ell i
    have H':∀ᵐ x ∂volume.map (T i),x∈U→V x=v x:=by rwa [H.map_eq]
    filter_upwards [ae_of_ae_map H.measurable.aemeasurable H'] with x hx hxP
    exact (stripChart_fold hl v i x).symm.trans (hx hxP)
  have hVi(i:ℤ×Bool)(K:Set Plane)(hk:IsCompact K)(hKP:K⊆P i):IntegrableOn V K:=by
    have hIK:=hi (T i '' K) (hk.image (stripChart_smooth ell i).continuous) (by
      rintro _ ⟨x,hx,rfl⟩
      exact hKP hx)
    have H:IntegrableOn (v∘T i) ((T i)⁻¹' (T i '' K)) :=
      ((stripChart_preserving ell i).integrableOn_comp_preimage (T i).measurableEmbedding).mpr hIK
    rw [Set.preimage_image_eq _ (T i).injective] at H
    apply H.congr
    filter_upwards [(hPa i).filter_mono ae_restrict_le,ae_restrict_mem hk.measurableSet] with x hx hxK
    exact (hx (hKP hxK)).symm
  have hVl:LocallyIntegrable V volume:=by
    intro x
    obtain ⟨i,hi⟩:=hcover x
    obtain ⟨r,hr,hrK⟩:=Metric.isOpen_iff.mp (hP i) x hi
    have hr2:0<r/2:=by positivity
    exact ⟨closedBall x (r/2),closedBall_mem_nhds x hr2,
      hVi i _ (isCompact_closedBall _ _) ((closedBall_subset_ball (by linarith)).trans hrK)⟩
  refine ⟨V,evenPeriodicFold_measurable ell hv,hVl,
    weakOn_cover V hVl P hP hcover (fun i=>?_),
    (ae_restrict_iff' hU.measurableSet).mpr ha,
    evenPeriodicFold_period hl v,evenPeriodicFold_second hl v⟩
  exact transported_weakOn (T i) (stripChart_preserving ell i)
    (stripChart_smooth ell i) (stripChart_symm_smooth ell i)
    (fun _ h=>stripChart_laplacian ell i h) (hPa i) hw

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
