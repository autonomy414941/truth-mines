/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedCylinderLimits
import Mathlib.Tactic

/-! The pointed family consists of actual limits of escaping exteriors
in one fixed spin and area class.  Its functions are only identified
on the signed strip; no global extension outside that strip is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Each member of this sequence is a genuine original exterior. -/
structure ActualTranslatedCylinderSequence (Λ J a0 A:ℝ) where
  S:ℕ→Space
  T:(n:ℕ)→GlobalTwist (S n)
  c:ℕ→ℝ
  center_interior:∀n,c n∈Ioo 0 ((S n).μ*Real.pi)
  left_escape:Tendsto c atTop atTop
  right_escape:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop
  cosmological:∀n,(S n).Λ=Λ
  spin:∀n,(T n).J=J
  area_floor:∀n,a0≤(S n).horizonAreaLeft∧a0≤(S n).horizonAreaRight
  left_ceiling:∀n,(S n).horizonAreaLeft≤A
  right_ceiling:∀n,(S n).horizonAreaRight≤A

def ActualTranslatedCylinderSequence.profiles {Λ J a0 A:ℝ}
    (Q:ActualTranslatedCylinderSequence Λ J a0 A)(n:ℕ)(i:Fin 4):E₂→ℝ:=
  translatedCylinderProfile (Q.S n) (Q.T n) (Q.c n) i

def ActualTranslatedCylinderSequence.subsequence {Λ J a0 A:ℝ}
    (Q:ActualTranslatedCylinderSequence Λ J a0 A)(ψ:ℕ→ℕ)(hψ:StrictMono ψ):
    ActualTranslatedCylinderSequence Λ J a0 A where
  S n:=Q.S (ψ n)
  T n:=Q.T (ψ n)
  c n:=Q.c (ψ n)
  center_interior n:=Q.center_interior (ψ n)
  left_escape:=Q.left_escape.comp hψ.tendsto_atTop
  right_escape:=Q.right_escape.comp hψ.tendsto_atTop
  cosmological n:=Q.cosmological (ψ n)
  spin n:=Q.spin (ψ n)
  area_floor n:=Q.area_floor (ψ n)
  left_ceiling n:=Q.left_ceiling (ψ n)
  right_ceiling n:=Q.right_ceiling (ψ n)

/-- Literal value and all iterated Fréchet derivative convergence on
each compact subset of the signed strip. -/
def TranslatedCylinderJetConvergence (η:ℝ)(q:ℕ→Fin 4→E₂→ℝ)(v:Fin 4→E₂→ℝ):Prop:=
  ∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
    TendstoUniformlyOn (fun n=>q n i) (v i) atTop K∧
    ∀k:ℕ,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (q n i))
      (iteratedFDeriv ℝ k (v i)) atTop K

def ActualTranslatedCylinderLimitFamily (η Λ J a0 A:ℝ):Set (Fin 4→E₂→ℝ):=
  {v | (∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η))) ∧
    (∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
      ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z) ∧
    ∃Q:ActualTranslatedCylinderSequence Λ J a0 A,
      TranslatedCylinderJetConvergence η Q.profiles v}

theorem TranslatedCylinderJetConvergence.point {η:ℝ}
    {q:ℕ→Fin 4→E₂→ℝ}{v:Fin 4→E₂→ℝ}
    (h:TranslatedCylinderJetConvergence η q v)(i:Fin 4){z:E₂}
    (hz:z∈nativeCornerStrip (-η) (Real.pi+η)):
    Tendsto (fun n=>q n i z) atTop (𝓝 (v i z)):=
  ((h i {z} isCompact_singleton (singleton_subset_iff.mpr hz)).1).tendsto_at (mem_singleton z)

private theorem principal_subset_signed {η:ℝ}(hη:0<η):
    translatedCylinderPrincipal⊆nativeCornerStrip (-η) (Real.pi+η):=by
  intro z hz
  change 0≤z 1∧z 1≤Real.pi at hz
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem actualTranslatedCylinderLimitFamily_congr {η Λ J a0 A:ℝ}(hη:0<η)
    {v w:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A)
    (he:∀i,EqOn (w i) (v i) (nativeCornerStrip (-η) (Real.pi+η))):
    w∈ActualTranslatedCylinderLimitFamily η Λ J a0 A:=by
  obtain ⟨hs,hp,Q,hQ⟩:=hv
  refine ⟨fun i=>(hs i).congr (he i),?_,Q,?_⟩
  · intro K hK hKP
    obtain ⟨m,hm,H⟩:=hp K hK hKP
    refine ⟨m,hm,fun z hz=>?_⟩
    rw [he 0 (principal_subset_signed hη (hKP hz)),he 1 (principal_subset_signed hη (hKP hz))]
    exact H z hz
  · intro i K hK hKU
    have H:=hQ i K hK hKU
    refine ⟨H.1.congr_right (fun z hz=>(he i (hKU hz)).symm),fun k=>?_⟩
    apply (H.2 k).congr_right
    intro z hz
    have hnh:∀ᶠ y in 𝓝 z,y∈nativeCornerStrip (-η) (Real.pi+η):=
      (nativeCornerStrip_open _ _).mem_nhds (hKU hz)
    have hg:w i=ᶠ[𝓝 z] v i:=hnh.mono (he i)
    exact ((hg.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds).symm

theorem ActualTranslatedCylinderSequence.exists_family_limit {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (Q:ActualTranslatedCylinderSequence Λ J a0 A):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A,
      TranslatedCylinderJetConvergence η (fun n=>Q.profiles (ψ n)) v:=by
  obtain ⟨ψ,hψ,v,H⟩:=fixedSpin_exists_translatedCylinder_full_limit hΛ hJ hδ hδπ hη hηπ ha0
    Q.S Q.T Q.c Q.center_interior Q.left_escape Q.right_escape Q.cosmological Q.spin Q.area_floor
    Q.left_ceiling Q.right_ceiling
  exact ⟨ψ,hψ,v,⟨H.smooth,H.positive_floors,Q.subsequence ψ hψ,H.convergence⟩,H.convergence⟩

/-- The physical equations and area lower bound are inherited from
the same literal realizing sequence. -/
theorem actualTranslatedCylinderLimitFamily_equations {η Λ J a0 A:ℝ}
    (hη:0<η)(ha0:0≤a0){v:Fin 4→E₂→ℝ}
    (hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A):
    (∀z∈nativeCornerStrip 0 Real.pi,0<translatedCylinderRho v z∧
      translatedScalarSystemAt Λ (translatedCylinderRho v) (translatedCylinderP v)
        (translatedCylinderQ v) (translatedCylinderTwist J v) z) ∧
    (∀z∈nativeCornerStrip 0 Real.pi,
      physicalSubstaticSystemAt (v 2) (v 0) (translatedCylinderAxial v)
        (translatedCylinderTwist J v) z) ∧
    a0/(2*Real.pi)≤finiteAreaDistance 1 (translatedCylinderComparisonFields J v)
      infiniteAreaStrip (0,0) (0,Real.pi):=by
  obtain ⟨hs,hp,Q,hQ⟩:=hv
  exact ⟨translatedCylinder_limit_scalar_equations hη Q.S Q.T Q.c Q.center_interior
      Q.left_escape Q.right_escape Q.cosmological Q.spin id strictMono_id v hs hQ hp,
    translatedCylinder_limit_substatic_equations hη Q.S Q.T Q.c Q.center_interior
      Q.left_escape Q.right_escape Q.spin id strictMono_id v hs hQ hp,
    translatedCylinder_infiniteAreaDistance_lower (J:=J) hη ha0 Q.S Q.T Q.c
      Q.left_escape Q.right_escape Q.area_floor id strictMono_id v hs
      (fun i K hK hKP=>(hQ i K hK (hKP.trans (principal_subset_signed hη))).1) hp⟩

/-- Recenter the actual physical longitudinal coordinate, renormalizing
the first profile at the new midpoint only. -/
def recenterTranslatedCylinder (v:Fin 4→E₂→ℝ)(s:ℝ)(i:Fin 4)(z:E₂):ℝ:=
  if i=0 then v i (z+microscopicEuclidean (s,0))/v 0 (microscopicEuclidean (s,Real.pi/2))
  else v i (z+microscopicEuclidean (s,0))

private theorem translatedCylinderPoint_shift (S:Space)(c s:ℝ)(z:E₂):
    translatedCylinderPoint S (c+s) z=
      translatedCylinderPoint S c (z+microscopicEuclidean (s,0)):=by
  rw [translatedCylinderPoint_eq,translatedCylinderPoint_eq]
  simp only [PiLp.add_apply]
  change ((z 0+(c+s))/S.μ,z 1)=((z 0+s+c)/S.μ,z 1+0)
  congr 1 <;> ring

private theorem translatedCylinderProfile_shift (S:Space)(T:GlobalTwist S)(c s:ℝ)
    (hc:c∈Ioo 0 (S.μ*Real.pi))(hcs:c+s∈Ioo 0 (S.μ*Real.pi)):
    translatedCylinderProfile S T (c+s)=recenterTranslatedCylinder (translatedCylinderProfile S T c) s:=by
  funext i z
  have hm(c':ℝ)(h:c'∈Ioo 0 (S.μ*Real.pi)):
      S.U (translatedCylinderPoint S c' (microscopicEuclidean (0,Real.pi/2)))≠0:=by
    apply (U_pos S ?_).ne'
    rw [translatedCylinderPoint_packed,zero_add]
    exact ⟨⟨div_pos h.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [h.2])⟩,
      ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
  have he:translatedCylinderPoint S (c+s) (microscopicEuclidean (0,Real.pi/2))=
      translatedCylinderPoint S c (microscopicEuclidean (s,Real.pi/2)):=by
    rw [translatedCylinderPoint_packed,translatedCylinderPoint_packed]
    simp [add_comm c s]
  fin_cases i
  · simp only [recenterTranslatedCylinder]
    change S.U (translatedCylinderPoint S (c+s) z)/
      S.U (translatedCylinderPoint S (c+s) (microscopicEuclidean (0,Real.pi/2))) =
      (S.U (translatedCylinderPoint S c (z+microscopicEuclidean (s,0)))/
      S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))))/
      (S.U (translatedCylinderPoint S c (microscopicEuclidean (s,Real.pi/2)))/
      S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))))
    rw [translatedCylinderPoint_shift S c s z,←he]
    field_simp [hm c hc,hm (c+s) hcs]
  · simpa [recenterTranslatedCylinder,translatedCylinderProfile] using
      congrArg S.v₀ (translatedCylinderPoint_shift S c s z)
  · simpa [recenterTranslatedCylinder,translatedCylinderProfile] using
      congrArg S.a (translatedCylinderPoint_shift S c s z)
  · simpa [recenterTranslatedCylinder,translatedCylinderProfile] using
      congrArg (nativeRegularFields S T).W (translatedCylinderPoint_shift S c s z)

theorem actualTranslatedCylinderLimitFamily_recenter {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {v:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A)(s:ℝ):
    recenterTranslatedCylinder v s∈ActualTranslatedCylinderLimitFamily η Λ J a0 A:=by
  obtain ⟨hs,hfloor,Q,hQ⟩:=hv
  have hL:Tendsto (fun n=>Q.c n+s) atTop atTop:=
    tendsto_atTop_add_const_right atTop s Q.left_escape
  have hR:Tendsto (fun n=>(Q.S n).μ*Real.pi-(Q.c n+s)) atTop atTop:=by
    have H:=tendsto_atTop_add_const_right atTop (-s) Q.right_escape
    convert H using 1
    ext n
    ring
  have hvalid:∀ᶠ n in atTop,Q.c n+s∈Ioo 0 ((Q.S n).μ*Real.pi):=by
    filter_upwards [hL.eventually (eventually_ge_atTop (1:ℝ)),
      hR.eventually (eventually_ge_atTop (1:ℝ))] with n h₁ h₂
    exact ⟨by linarith,by linarith⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp hvalid
  let φ:ℕ→ℕ:=fun n=>N+n
  have hφ:StrictMono φ:=fun a b hab=>Nat.add_lt_add_left hab _
  let P:ActualTranslatedCylinderSequence Λ J a0 A:={
    S:=fun n=>Q.S (φ n)
    T:=fun n=>Q.T (φ n)
    c:=fun n=>Q.c (φ n)+s
    center_interior:=fun n=>hN _ (Nat.le_add_right N n)
    left_escape:=hL.comp hφ.tendsto_atTop
    right_escape:=hR.comp hφ.tendsto_atTop
    cosmological:=fun n=>Q.cosmological (φ n)
    spin:=fun n=>Q.spin (φ n)
    area_floor:=fun n=>Q.area_floor (φ n)
    left_ceiling:=fun n=>Q.left_ceiling (φ n)
    right_ceiling:=fun n=>Q.right_ceiling (φ n)}
  obtain ⟨ψ,hψ,w,hw,hW⟩:=P.exists_family_limit hΛ hJ hδ hδπ hη hηπ ha0
  apply actualTranslatedCylinderLimitFamily_congr hη hw
  intro i z hz
  have hz':z+microscopicEuclidean (s,0)∈nativeCornerStrip (-η) (Real.pi+η):=by
    change -η<z 1+0∧z 1+0<Real.pi+η
    change -η<z 1∧z 1<Real.pi+η at hz
    simpa only [add_zero] using hz
  let m:=microscopicEuclidean (s,Real.pi/2)
  have hm:m∈translatedCylinderPrincipal:=⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩
  obtain ⟨p,hp,H⟩:=hfloor {m} isCompact_singleton (singleton_subset_iff.mpr hm)
  have hmpos:0<v 0 m:=hp.trans_le (H _ (mem_singleton _)).1
  have hcomp:=hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hpoint: Tendsto (fun n=>Q.profiles (φ (ψ n)) i (z+microscopicEuclidean (s,0)))
      atTop (𝓝 (v i (z+microscopicEuclidean (s,0)))):=
    (hQ.point i hz').comp hcomp
  have hmid:Tendsto (fun n=>Q.profiles (φ (ψ n)) 0 m) atTop (𝓝 (v 0 m)):=
    (hQ.point 0 (principal_subset_signed hη hm)).comp hcomp
  have Hpoint:=hW.point i hz
  have he(n:ℕ):P.profiles (ψ n) i z=recenterTranslatedCylinder (Q.profiles (φ (ψ n))) s i z:=
    congrFun (congrFun (translatedCylinderProfile_shift (Q.S (φ (ψ n))) (Q.T (φ (ψ n)))
      (Q.c (φ (ψ n))) s (Q.center_interior _) (P.center_interior _)) i) z
  apply (tendsto_nhds_unique Hpoint ?_).symm
  have HH:Tendsto (fun n=>recenterTranslatedCylinder (Q.profiles (φ (ψ n))) s i z)
      atTop (𝓝 (recenterTranslatedCylinder v s i z)):=by
    by_cases hi:i=0
    · subst i
      have Hdiv:=hpoint.div hmid hmpos.ne'
      change Tendsto (fun n=>Q.profiles (φ (ψ n)) 0 (z+microscopicEuclidean (s,0))/
        Q.profiles (φ (ψ n)) 0 m) atTop (𝓝 (v 0 (z+microscopicEuclidean (s,0))/v 0 m)) at Hdiv
      simpa [recenterTranslatedCylinder,m] using Hdiv
    · simpa [recenterTranslatedCylinder,hi] using hpoint
  exact HH.congr (fun n=>(he n).symm)


/-- The normalized midpoint, even polar reflections and elementary-flat
trace are those of the same actual limit, rather than additional
assumptions in the family definition. -/
theorem actualTranslatedCylinderLimitFamily_boundary {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {v:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A):
    v 0 (microscopicEuclidean (0,Real.pi/2))=1 ∧
    (∀i x y,microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η)→
        (microscopicEuclidean (x,-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,-y))=v i (microscopicEuclidean (x,y)))∧
        (microscopicEuclidean (x,2*Real.pi-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,2*Real.pi-y))=v i (microscopicEuclidean (x,y)))) ∧
    (∀x:ℝ,v 1 (microscopicEuclidean (x,0))=Real.exp (v 2 (microscopicEuclidean (x,0)))∧
        v 1 (microscopicEuclidean (x,Real.pi))=Real.exp (v 2 (microscopicEuclidean (x,Real.pi)))):=by
  obtain ⟨_,_,Q,hQ⟩:=hv
  obtain ⟨ψ,hψ,w,H⟩:=fixedSpin_exists_translatedCylinder_full_limit hΛ hJ hδ hδπ hη hηπ ha0
    Q.S Q.T Q.c Q.center_interior Q.left_escape Q.right_escape Q.cosmological Q.spin Q.area_floor
    Q.left_ceiling Q.right_ceiling
  have hw:TranslatedCylinderJetConvergence η (fun n=>Q.profiles (ψ n)) w:=H.convergence
  have he(i:Fin 4){z:E₂}(hz:z∈nativeCornerStrip (-η) (Real.pi+η)):v i z=w i z:=
    tendsto_nhds_unique ((hQ.point i hz).comp hψ.tendsto_atTop) (hw.point i hz)
  have hp(x y:ℝ)(hy:y∈Icc 0 Real.pi):microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η):=
    principal_subset_signed hη hy
  refine ⟨?_,?_,?_⟩
  · rw [he 0 (hp _ _ ⟨(half_pos Real.pi_pos).le,(half_lt_self Real.pi_pos).le⟩)]
    exact H.center_normalized
  · intro i x y hy
    constructor
    · intro hz
      rw [he i hz,he i hy]
      exact (H.reflected i x y hy).1 hz
    · intro hz
      rw [he i hz,he i hy]
      exact (H.reflected i x y hy).2 hz
  · intro x
    have h0:=hp x 0 ⟨le_rfl,Real.pi_pos.le⟩
    have hπ:=hp x Real.pi ⟨Real.pi_pos.le,le_rfl⟩
    rw [he 1 h0,he 2 h0,he 1 hπ,he 2 hπ]
    exact H.strut_free x

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
