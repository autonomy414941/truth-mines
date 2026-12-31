module

public import TruthMines.Results.VacuumTrappedSurfaces.GluedVacuumTensor
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric

/-! # Intrinsic realization of the glued vacuum metric

Each local representative is an actual coordinate metric. On the open
whole-slice neighborhood, these representatives give one smooth,
nondegenerate index-one tangent tensor whose full intrinsic Ricci tensor
vanishes in every fibre. No uniform-width coordinate neighborhood or
extrinsic spacetime metric is assumed.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Matrix
open scoped ContDiff Manifold Topology
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Bilin" => (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
variable {a : VacuumInitialData Vec3 S}

/-- Restrict any product atlas chart to the actual open spacetime. -/
def GaussianInitialPatch.restrictedChart (P : GaussianInitialPatch a)
    (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N) : OpenPartialHomeomorph N Vec4 :=
  (productChart P.c).subtypeRestr hn

theorem GaussianInitialPatch.restrictedChart_mem (P : GaussianInitialPatch a)
    (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N) :
    P.restrictedChart N hn ∈ IsManifold.maximalAtlas I₄ ∞ N := by
  exact StructureGroupoid.subtypeRestr_mem_maximalAtlas (G := contDiffGroupoid ∞ I₄) (⟨P.c,P.atlas_mem,rfl⟩ : productChart P.c∈atlas Vec4 (ℝ × S)) hn

@[simp] theorem GaussianInitialPatch.restrictedChart_apply (P : GaussianInitialPatch a)
    (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N) (q : N) :
    P.restrictedChart N hn q = productChart P.c q.val := rfl

@[simp] theorem GaussianInitialPatch.restrictedChart_source (P : GaussianInitialPatch a)
    (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N) :
    (P.restrictedChart N hn).source = (Subtype.val : N → ℝ × S) ⁻¹' (productChart P.c).source :=
  (productChart P.c).subtypeRestr_source hn

/-- The actual pullback of the glued tangent tensor to its open manifold. -/
def restrictForm (N : TopologicalSpace.Opens (ℝ × S)) (B : (ℝ × S) → Bilin)
    (q : N) : TangentSpace I₄ q →L[ℝ] TangentSpace I₄ q →L[ℝ] ℝ :=
  let J := mfderiv I₄ I₄ (Subtype.val : N → ℝ × S) q
  (B q.val).bilinearComp J J

theorem restrictForm_local (P : GaussianInitialPatch a) (N : TopologicalSpace.Opens (ℝ × S)) (hn : Nonempty N)
    (B : (ℝ × S) → Bilin) {q : N} (hq : q.val∈P.domain) (eq : B q.val = P.form q.val) :
    restrictForm N B q = (matrixPair (P.h (P.restrictedChart N hn q))).bilinearComp
      (mfderiv I₄ I₄ (P.restrictedChart N hn) q) (mfderiv I₄ I₄ (P.restrictedChart N hn) q) := by
  let C := productChart P.c
  let c := P.restrictedChart N hn
  have Csm := contMDiffAt_of_mem_maximalAtlas (productChart_mem_maximalAtlas P.c P.atlas_mem) hq.1
  have sub : ContMDiff I₄ I₄ ∞ (Subtype.val : N → ℝ × S) := contMDiff_subtype_val
  have chain := mfderiv_comp (g := (C : ℝ × S → Vec4)) (f := (Subtype.val : N → ℝ × S)) q
    (Csm.mdifferentiableAt (by simp)) (sub.contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv I₄ I₄ c q = _ at chain
  rw [restrictForm,eq]
  apply ContinuousLinearMap.ext; intro v
  apply ContinuousLinearMap.ext; intro w
  change matrixPair (P.h (C q.val)) (mfderiv I₄ I₄ C q.val (mfderiv I₄ I₄ (Subtype.val : N → ℝ × S) q v))
    (mfderiv I₄ I₄ C q.val (mfderiv I₄ I₄ (Subtype.val : N → ℝ × S) q w)) =
    matrixPair (P.h (c q)) (mfderiv I₄ I₄ c q v) (mfderiv I₄ I₄ c q w)
  rw [chain]
  rfl

/-- A local metric representative is smooth when evaluated on the genuine
fields of any maximal-atlas chart, as required by smoothness of the native
tangent tensor section. -/
theorem localPair_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (C c : OpenPartialHomeomorph M Vec4) (hC : C ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {q : M} (qC : q∈C.source) (qc : q∈c.source)
    {h : Sym2Field4} {O : Set Vec4} (vac : SatisfiesEinsteinVacuum4 h O) (qO : C q∈O) (u v : Vec4) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (fun p => matrixPair (h (C p))
      (mfderiv I₄ I₄ C p (AtlasChart.field c u p)) (mfderiv I₄ I₄ C p (AtlasChart.field c v p))) q := by
  let F := fun y : Vec4 => C (c.symm y)
  have Csm := contMDiffAt_of_mem_maximalAtlas hC qC
  have csm := contMDiffAt_of_mem_maximalAtlas hc qc
  have Fsm : ContDiffAt ℝ ∞ F (c q) := by
    have H := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source qc)
    have E : ContMDiffAt I₄ I₄ ∞ C (c.symm (c q)) := (c.left_inv qc).symm ▸ Csm
    exact (E.comp _ H).contDiffAt
  have Fs (w : Vec4) : ContMDiffAt I₄ I₄ ∞ (fun p => fderiv ℝ F (c p) w) q :=
    (((Fsm.fderiv_right (by simp)).clm_apply contDiffAt_const).contMDiffAt).comp q csm
  have hsm : ContDiffAt ℝ ∞ (fun z => fun i j : Fin 4 => h z i j) (C q) := by
    apply contDiffAt_pi.2
    intro i
    apply contDiffAt_pi.2
    intro j
    exact (vac.smooth i j).contDiffAt (vac.isOpen_domain.mem_nhds qO)
  have psm : ContDiffAt ℝ ∞ (fun z => matrixPair (h z)) (C q) := by
    have L : ContDiff ℝ ∞ (matrixPair : (Fin 4 → Fin 4 → ℝ) → Bilin) := ContinuousLinearMap.contDiff _
    exact L.contDiffAt.comp _ hsm
  have Hsm : ContMDiffAt I₄ 𝓘(ℝ,Bilin) ∞ (fun p => matrixPair (h (C p))) q :=
    psm.contMDiffAt.comp q Csm
  have reg := (Hsm.clm_apply (Fs u)).clm_apply (Fs v)
  apply reg.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds qc] with p hp
  rw [AtlasChart.rate c hc hp (C : M → Vec4) u,AtlasChart.rate c hc hp (C : M → Vec4) v]

/-- A matrix pairing in an actual Lorentzian coordinate domain is symmetric. -/
theorem matrixPair4_symm_of_vacuum {h : Sym2Field4} {O : Set Vec4} (vac : SatisfiesEinsteinVacuum4 h O)
    {z : Vec4} (hz : z∈O) (u v : Vec4) : matrixPair (h z) u v = matrixPair (h z) v u := by
  let U : TopologicalSpace.Opens Vec4 := ⟨O,vac.isOpen_domain⟩
  let G := lorentzianOfComponents U h vac.smooth vac.lorentzian
  exact G.symmetric ⟨z,hz⟩ u v

/-- The intrinsic metric germ in a restricted atlas chart is precisely
the local coordinate solution. -/
theorem metricGerm_of_local (P : GaussianInitialPatch a) (N : TopologicalSpace.Opens (ℝ × S))
    (hn : Nonempty N) (B : (ℝ × S) → Bilin) (G : LorentzianMetric I₄ N)
    (hG : G.form = restrictForm N B) {p : N} (ip : p.val∈P.domain) (eq : B =ᶠ[𝓝 p.val] P.form) :
    metricInChart4 G.toPseudoRiemannianMetric (P.restrictedChart N hn) =ᶠ[𝓝 (P.restrictedChart N hn p)] P.h := by
  let C := P.restrictedChart N hn
  have hC := P.restrictedChart_mem N hn
  have pC : p∈C.source := by
    change p∈(P.restrictedChart N hn).source
    rw [GaussianInitialPatch.restrictedChart_source]
    exact ip.1
  have E := continuous_subtype_val.continuousAt (x := p).tendsto.eventually eq
  have H := continuous_subtype_val.continuousAt (x := p).tendsto.eventually (P.open_domain.mem_nhds ip)
  change metricInChart4 G.toPseudoRiemannianMetric C =ᶠ[𝓝 (C p)] P.h
  have inv := C.continuousAt_symm (C.map_source pC)
  have E' : ∀ᶠ z in 𝓝 (C p), B (C.symm z).val = P.form (C.symm z).val := by
    have E0 : ∀ᶠ x : N in 𝓝 (C.symm (C p)), B x.val = P.form x.val := by
      rw [C.left_inv pC]; exact E
    exact inv.tendsto.eventually E0
  have H' : ∀ᶠ z in 𝓝 (C p), (C.symm z).val∈P.domain := by
    have H0 : ∀ᶠ x : N in 𝓝 (C.symm (C p)), x.val∈P.domain := by
      rw [C.left_inv pC]; exact H
    exact inv.tendsto.eventually H0
  filter_upwards [E',H',C.open_target.mem_nhds (C.map_source pC)] with z eqZ domZ zC
  ext μ ν
  change G.form (C.symm z) (AtlasChart.field C (basisVec4 μ) (C.symm z))
    (AtlasChart.field C (basisVec4 ν) (C.symm z)) = _
  rw [hG,restrictForm_local P N hn B domZ eqZ]
  change matrixPair (P.h (C (C.symm z)))
    (mfderiv I₄ I₄ C (C.symm z) (AtlasChart.field C (basisVec4 μ) (C.symm z)))
    (mfderiv I₄ I₄ C (C.symm z) (AtlasChart.field C (basisVec4 ν) (C.symm z))) = _
  have push (k : Fin 4) : mfderiv I₄ I₄ C (C.symm z) (AtlasChart.field C (basisVec4 k) (C.symm z)) = basisVec4 k :=
    AtlasChart.push_field C hC _ (C.map_target zC)
  rw [C.right_inv zC]
  exact (congrArg₂ (fun v w : Vec4 => matrixPair (P.h z) v w) (push μ) (push ν)).trans
    (TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4 (P.h z) μ ν)

/-- Construct the actual smooth Lorentzian metric with vanishing Ricci
tensor from the compatible local representatives on the open whole slice. -/
theorem realize_glued_vacuum (P : S → GaussianInitialPatch a) (N : TopologicalSpace.Opens (ℝ × S))
    (hn : Nonempty N) (B : (ℝ × S) → Bilin)
    (loc : ∀ z∈N,∃ i, z∈(P i).domain ∧ B =ᶠ[𝓝 z] (P i).form) :
    ∃ G : LorentzianMetric I₄ N, G.form = restrictForm N B ∧ G.IsVacuum := by
  let R := restrictForm N B
  have localrep (p : N) := loc p.val p.property
  have sm : ContMDiff I₄ (ModelWithCorners.prod I₄ 𝓘(ℝ,Bilin)) ∞ (fun p : N => TotalSpace.mk' Bilin p (R p)) := by
    apply AtlasChart.bilinearSection_smooth_of_fields
    intro c hc p pc u v
    obtain ⟨i,ip,eq⟩ := localrep p
    let C := (P i).restrictedChart N hn
    have hC := (P i).restrictedChart_mem N hn
    have pC : p∈C.source := by
      change p∈((P i).restrictedChart N hn).source
      rw [GaussianInitialPatch.restrictedChart_source]
      exact ip.1
    have pO : C p∈box (P i).δ (P i).W := ip.2
    have H := localPair_smooth C c hC hc pC pc (P i).vacuum pO u v
    apply H.congr_of_eventuallyEq
    have E := continuous_subtype_val.continuousAt.tendsto.eventually eq
    have D := continuous_subtype_val.continuousAt.tendsto.eventually ((P i).open_domain.mem_nhds ip)
    filter_upwards [E,D] with q eqQ domQ
    rw [show R q = _ from restrictForm_local (P i) N hn B domQ eqQ]
    rfl
  have sym (p : N) (u v : TangentSpace I₄ p) : R p u v = R p v u := by
    obtain ⟨i,ip,eq⟩ := localrep p
    rw [show R p = _ from restrictForm_local (P i) N hn B ip eq.self_of_nhds]
    exact matrixPair4_symm_of_vacuum (P i).vacuum ip.2 _ _
  have index (p : N) : ∃ t : TangentSpace I₄ p, R p t t = -1 ∧
      ∀ u : TangentSpace I₄ p,R p t u = 0 → u ≠ 0 → 0 < R p u u := by
    obtain ⟨i,ip,eq⟩ := localrep p
    let C := (P i).restrictedChart N hn
    let J := mfderiv I₄ I₄ C p
    have pC : p∈C.source := by
      change p∈((P i).restrictedChart N hn).source
      rw [GaussianInitialPatch.restrictedChart_source]
      exact ip.1
    have pO : C p∈box (P i).δ (P i).W := ip.2
    have inv := AtlasChart.deriv_invertible C ((P i).restrictedChart_mem N hn) pC
    obtain ⟨t,tt,pt⟩ := matrix4_index_one _ ((P i).vacuum.lorentzian _ pO)
    obtain ⟨w,hw⟩ := inv.surjective t
    have formula (u v : TangentSpace I₄ p) : R p u v = matrixPair ((P i).h (C p)) (J u) (J v) := by
      rw [show R p = _ from restrictForm_local (P i) N hn B ip eq.self_of_nhds]
      rfl
    refine ⟨w,by rw [formula,hw]; exact tt,?_⟩
    intro u zu nu
    rw [formula,hw] at zu
    rw [formula]
    exact pt _ zu (fun h => nu (inv.injective (h.trans (map_zero _).symm)))
  have nd (p : N) : Function.Injective (R p) := by
    intro u v eq
    obtain ⟨w,_,pos⟩ := index p
    by_contra H
    let z := u-v
    have zz : z ≠ 0 := sub_ne_zero.mpr H
    have Z : R p z = 0 := by rw [show z = u-v from rfl,map_sub,eq,sub_self]
    have wz : R p w z = 0 := by rw [sym,Z]; rfl
    have pz := pos z wz zz
    rw [Z] at pz
    exact (lt_irrefl (0:ℝ)) pz
  let G : LorentzianMetric I₄ N := ⟨⟨R,sm,sym,nd⟩,index⟩
  refine ⟨G,rfl,?_⟩
  obtain ⟨D,hm,ht⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  refine ⟨D,hm,ht,leviCivita_contMDiffOn G.toPseudoRiemannianMetric D hm ht,?_⟩
  intro p
  obtain ⟨i,ip,eq⟩ := localrep p
  let C := (P i).restrictedChart N hn
  have hC := (P i).restrictedChart_mem N hn
  have pC : p∈C.source := by
    change p∈((P i).restrictedChart N hn).source
    rw [GaussianInitialPatch.restrictedChart_source]
    exact ip.1
  have pO : C p∈box (P i).δ (P i).W := ip.2
  have rep := metricGerm_of_local (P i) N hn B G rfl ip eq
  exact (ricci_zero_iff_coordinate_germ G.toPseudoRiemannianMetric D hm ht C hC pC rep).2 ((P i).vacuum.ricci_zero _ pO)

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
