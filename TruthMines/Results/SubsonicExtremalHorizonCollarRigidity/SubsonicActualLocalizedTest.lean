/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedCompactTube
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogPeriodicity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailCutoff
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderExtension

/-!
# Genuine compact periodic tests of the prepared variation

The partition weight is pulled back from the true radius-zero
section point. Its support lies in the actual chart piece. The
finite radial cutoff gives compact spatial support; the genuine
periodic fields, rather than a periodic surrogate, are pasted
with zero outside the chart. Both the curvature and transport
components use the same cutoff. The curvature test retains its
zero generator mean, since the cutoff and weight are independent
of generator time.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def angularWeight (_A:p.PreparedPiece (g:=g) Ω i) : E→ℝ :=
  (p.chart i).chartCalibration (p.weight i)

lemma angularWeight_nonneg (z:E):0≤A.angularWeight z :=
  p.nonneg i _

lemma angularWeight_time (z:E) (v:ℝ):A.angularWeight (z+v • e 0)=A.angularWeight z :=
  (p.chart i).chartCalibration_add_time _ v z

lemma angularWeight_radial (z:E) (r:ℝ):A.angularWeight (z+r • e 1)=A.angularWeight z :=
  (p.chart i).chartCalibration_add_radial _ r z

lemma angularWeight_smooth (Γ:E4→ℝ):
    ContDiffOn ℝ ∞ A.angularWeight (A.P.logDomain Γ) :=by
  let c:=p.chart i
  have hproj:ContDiff ℝ ∞ (radialScale 0:E→E):=
    radialScale_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hm:MapsTo (radialScale 0) (A.P.logDomain Γ) A.P.W:=by
    intro z hz
    refine ⟨?_,?_⟩
    · simpa only [radialScale_zero_scale] using hz.1
    · simpa using A.P.pos_R
  have hh:=((c.chartCalibration_smooth (p.smooth i).contDiffOn A.P.W_sub).comp
    hproj.contDiffOn hm)
  refine hh.congr fun z hz=>?_
  simp [angularWeight,chartCalibration_radialScale]
  rfl

def logBase (_A:p.PreparedPiece (g:=g) Ω i) (z:E):E:=embed4 0 (proj4 (radialScale 0 z))

lemma logBase_coord_zero (z:E):A.logBase z 0=0∧A.logBase z 1=0:=by
  exact ⟨rfl,by change radialScale 0 z (0:I4).succ=0;rw [show (0:I4).succ=(1:I) by decide];simp⟩

lemma logBase_reconstruct (z:E):
    A.logBase z+z 0 • e 0+z 1 • e 1=z:=by
  funext a
  refine Fin.cases ?_ (fun b=>?_) a
  · simp [logBase,e]
  · refine Fin.cases ?_ (fun j=>?_) b
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,logBase,embed4_succ_coord,proj4]
      rw [show (0:I4).succ=(1:I) by decide,radialScale_radial]
      simp [e]
    · change radialScale 0 z j.succ.succ+z 0 • e 0 j.succ.succ+
        z 1 • e 1 j.succ.succ=z j.succ.succ
      have h0:j.succ.succ≠(0:I):=by fin_cases j <;> decide
      have h1:j.succ.succ≠(1:I):=by fin_cases j <;> decide
      rw [radialScale_other 0 _ h1]
      simp [e,h0,h1]

lemma angularWeight_active (Γ:E4→ℝ) {z:E} (hz:z∈A.P.logDomain Γ)
    (hχ:A.angularWeight z≠0):A.logBase z∈p.baseSpacetime i :=by
  let c:=p.chart i
  let q:=c.horizonSectionPoint z
  have hW:radialScale 0 z∈A.P.W:=by
    refine ⟨?_,?_⟩
    · simpa only [radialScale_zero_scale] using hz.1
    · simpa using A.P.pos_R
  have hq:q∈S.crossSection:=by
    have h:=c.horizonSectionPoint_mem A.P.W_sub hW
    simpa only [q,horizonSectionPoint,radialScale_zero_scale] using h
  have hqS:q∈p.supportSection i:=⟨hq,subset_closure (show q∈Function.support (p.weight i) from hχ)⟩
  have hcoord:c.coord q=proj4 (radialScale 0 z):=
    c.coord.right_inv (A.P.W_sub hW)
  exact ⟨c.coord q,⟨q,hqS,rfl⟩,by rw [hcoord];rfl⟩

def spatialBand (_A:p.PreparedPiece (g:=g) Ω i) (T N:ℝ):Set E4 :=
  (fun q:E×ℝ=>proj4 (q.1+q.2 • e 1)) '' (p.baseSpacetime i×ˢ Icc T N)

lemma spatialBand_compact (T N:ℝ):IsCompact (A.spatialBand T N) :=
  ((p.baseSpacetime_compact i).prod isCompact_Icc).image
    (continuous_proj4.comp (continuous_fst.add (continuous_snd.smul continuous_const)))

lemma spatialBand_support {Γ:E4→ℝ} {T:ℝ} {N:ℕ}
    {z:E} (hz:z∈A.P.logDomain Γ)
    (hχ:A.angularWeight z*tailCutoff T N (z 1)≠0):
    proj4 z∈A.spatialBand T N :=by
  have hb:=A.angularWeight_active Γ hz (left_ne_zero_of_mul hχ)
  have hT:T≤z 1:=by
    by_contra! h
    exact hχ (by rw [tailCutoff_zero_lower h.le,mul_zero])
  have hN:z 1≤(N:ℝ):=by
    by_contra! h
    exact hχ (by rw [tailCutoff_zero_upper h.le,mul_zero])
  refine ⟨(A.logBase z,z 1),⟨hb,⟨hT,hN⟩⟩,?_⟩
  change proj4 (A.logBase z+z 1 • e 1)=proj4 z
  have he:=A.logBase_reconstruct z
  have he':A.logBase z+z 1 • e 1+z 0 • e 0=z:=by rw [add_right_comm,he]
  have hp:=congrArg proj4 he'
  rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add (z 0)) (A.logBase z+z 1 • e 1)] at hp
  simpa [HorizonShell4.vTranslationFlow] using hp

/-- A compact test supported in the real angular support and the
actual two-ended radial band. -/
def localizedVariation (Γ:E4→ℝ) (sgn:ℝ) (T:ℝ) (N:ℕ) (phase:ℝ→ℝ)
    (s:SubsonicVariationIndex) (z:E):ℝ :=
  Real.exp (phase (z 1))*A.angularWeight z*tailCutoff T N (z 1)*A.P.logVariation Γ sgn s z

lemma localizedVariation_smooth {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {phase:ℝ→ℝ} (hp:ContDiff ℝ ∞ phase)
    (T:ℝ) (N:ℕ) (s:SubsonicVariationIndex):
    ContDiffOn ℝ ∞ (A.localizedVariation Γ sgn T N phase s) (A.P.logDomain Γ) :=by
  have hr:ContDiff ℝ ∞ (fun z:E=>z 1):=(ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff
  exact ((((Real.contDiff_exp.comp (hp.comp hr)).contDiffOn.mul (A.angularWeight_smooth Γ)).mul
    ((tailCutoff_smooth T N).comp hr).contDiffOn).mul
    (A.P.logVariation_smooth hg hΩ A.periodic hs s))

lemma localizedVariation_periodic {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (T:ℝ) (N:ℕ) (phase:ℝ→ℝ)
    (s:SubsonicVariationIndex) {z:E} (hz:z∈A.P.logDomain Γ):
    A.localizedVariation Γ sgn T N phase s (A.P.periodShift Ω z)=
      A.localizedVariation Γ sgn T N phase s z :=by
  unfold localizedVariation PreparedRadialFrame.periodShift
  rw [show (z+HorizonShell4.period Ω • e 0) 1=z 1 by simp [e],
    A.angularWeight_time,A.P.logVariation_periodic hg hΩ A.periodic hs hz]

theorem localizedVariation_extend {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {phase:ℝ→ℝ} (hp:ContDiff ℝ ∞ phase)
    (T:ℝ) (N:ℕ) (s:SubsonicVariationIndex)
    (hband:A.spatialBand T N⊆A.P.logSpatialDomain Γ):
    ∃ u:E→ℝ,CylTest (HorizonShell4.period Ω) u ∧
      (∀ z∈A.P.logDomain Γ,u z=A.localizedVariation Γ sgn T N phase s z) ∧
      (∀ z,proj4 z∉A.spatialBand T N→u z=0) :=by
  have hdom:=A.P.logDomain_eq_preimage A.periodic Γ
  have hsmooth:=A.localizedVariation_smooth hg hΩ hs hp T N s
  rw [hdom] at hsmooth
  obtain ⟨u,hu,he,hzero⟩:=cylLocalTest_extend
    (A.P.logSpatialDomain_open hg) (A.spatialBand_compact T N) hband hsmooth
    (fun v y hy=>by
      have hz:embed4 v y∈A.P.logDomain Γ:=by rw [hdom];simpa only [Set.mem_preimage,proj4_embed4] using hy
      have h:=A.localizedVariation_periodic hg hΩ hs T N phase s hz
      rwa [PreparedRadialFrame.periodShift,←congrFun (HorizonShell4.vTranslationFlow_eq_add _) _,
        HorizonShell4.vTranslationFlow,embed4_zero_coord,proj4_embed4] at h)
    (fun z hz hk=>by
      have hz':z∈A.P.logDomain Γ:=by rwa [hdom]
      have h0:A.angularWeight z*tailCutoff T N (z 1)=0:=
        not_ne_iff.mp (fun h=>hk (A.spatialBand_support hz' h))
      unfold localizedVariation
      rw [mul_assoc (Real.exp _),h0,mul_zero,zero_mul])
  exact ⟨u,hu,fun z hz=>he z (by
    rw [hdom] at hz
    exact hz),hzero⟩

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
