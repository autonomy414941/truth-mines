/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedScalarJetLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderSmoothLimit
import Mathlib.Tactic

/-! The actual physical translated scalar equations, with only the
lapse/density normalization. Their limit follows from the genuine
pointwise smooth jets of the extracted regular profiles and the
positive principal floors. No additional compactness or geometric
splitting assertion is made. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def translatedCylinderAxial (v:Fin 4→E₂→ℝ)(z:E₂):ℝ:=
  v 1 z*Real.sin (z 1)

def translatedCylinderRho (v:Fin 4→E₂→ℝ)(z:E₂):ℝ:=
  v 0 z*translatedCylinderAxial v z

def translatedCylinderP (v:Fin 4→E₂→ℝ)(z:E₂):ℝ:=
  Real.log (translatedCylinderAxial v z)

def translatedCylinderQ (v:Fin 4→E₂→ℝ)(z:E₂):ℝ:=
  translatedCylinderP v z+v 2 z

def translatedCylinderCenter (c:ℝ):E₂:=microscopicEuclidean (c,0)

def translatedCylinderLapseScale (S:Space)(c:ℝ):ℝ:=
  (S.U (translatedCylinderPoint S c (microscopicEuclidean (0,Real.pi/2))))⁻¹

theorem translatedCylinderLapseScale_pos (S:Space){c:ℝ}(hc:c∈Ioo 0 (S.μ*Real.pi)):
    0<translatedCylinderLapseScale S c:=by
  unfold translatedCylinderLapseScale
  apply inv_pos.mpr
  apply U_pos
  rw [translatedCylinderPoint_packed,zero_add]
  exact ⟨⟨div_pos hc.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hc.2])⟩,
    ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩

private theorem translatedCylinderAffine_eq (S:Space)(c:ℝ)(z:E₂):
    physicalTargetPoint S (blowupAffine (translatedCylinderCenter c) 1 z)=
      translatedCylinderPoint S c z:=by
  simp [translatedCylinderCenter,blowupAffine,translatedCylinderPoint]

theorem translatedCylinderAxial_actual (S:Space)(T:GlobalTwist S)(c:ℝ)(z:E₂):
    translatedCylinderAxial (translatedCylinderProfile S T c) z=S.V (translatedCylinderPoint S c z):=by
  unfold translatedCylinderAxial translatedCylinderProfile TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  change S.v₀ (translatedCylinderPoint S c z)*Real.sin (z 1)=_
  rw [translatedCylinderPoint_eq]
  ring

/-- The exact normalized density and the unchanged log-axial,
area-log and twist fields are genuine affine pulls of the four
physical fields. -/
theorem translatedCylinderScalar_fields_actual (S:Space)(T:GlobalTwist S)(c:ℝ):
    translatedCylinderRho (translatedCylinderProfile S T c)=
      blowupScalar (physicalCoord S T 0) (translatedCylinderCenter c) 1 (translatedCylinderLapseScale S c) 0 ∧
    translatedCylinderP (translatedCylinderProfile S T c)=
      blowupScalar (physicalCoord S T 1) (translatedCylinderCenter c) 1 1 0 ∧
    translatedCylinderQ (translatedCylinderProfile S T c)=
      blowupScalar (physicalCoord S T 2) (translatedCylinderCenter c) 1 1 0 ∧
    translatedCylinderTwist T.J (translatedCylinderProfile S T c)=
      blowupScalar (physicalCoord S T 3) (translatedCylinderCenter c) 1 1 0:=by
  refine ⟨?_,?_,?_,?_⟩
  · funext z
    rw [translatedCylinderRho,translatedCylinderAxial_actual]
    change S.U (translatedCylinderPoint S c z)/S.U (translatedCylinderPoint S c
      (microscopicEuclidean (0,Real.pi/2)))*S.V (translatedCylinderPoint S c z)=
      translatedCylinderLapseScale S c*
      (nativeRegularFields S T).rho (physicalTargetPoint S (blowupAffine (translatedCylinderCenter c) 1 z))+0
    rw [translatedCylinderAffine_eq,nativeRegularFields_rho,translatedCylinderLapseScale]
    ring
  · funext z
    rw [translatedCylinderP,translatedCylinderAxial_actual]
    change Real.log (S.V (translatedCylinderPoint S c z))=
      1*(nativeRegularFields S T).logAxial (physicalTargetPoint S (blowupAffine (translatedCylinderCenter c) 1 z))+0
    rw [translatedCylinderAffine_eq,RegularTrialFields.logAxial,nativeRegularFields_axial,one_mul,add_zero]
  · funext z
    rw [translatedCylinderQ,translatedCylinderP,translatedCylinderAxial_actual]
    change Real.log (S.V (translatedCylinderPoint S c z))+S.a (translatedCylinderPoint S c z)=
      1*(nativeRegularFields S T).conformalLogField (physicalTargetPoint S (blowupAffine (translatedCylinderCenter c) 1 z))+0
    rw [translatedCylinderAffine_eq,nativeRegularFields_conformalLogField,one_mul,add_zero]
    ring
  · funext z
    rw [←translatedCylinderTwist_actual]
    change T.Y (translatedCylinderPoint S c z)=1*T.Y
      (physicalTargetPoint S (blowupAffine (translatedCylinderCenter c) 1 z))+0
    rw [translatedCylinderAffine_eq,one_mul,add_zero]

/-- Literal physical translation of the equations. A constant
positive scaling of rho cancels only in its drift ratios and
multiplies its own equation. Neither p nor Y is shifted. -/
theorem translatedCylinder_scalar_system (S:Space)(T:GlobalTwist S){c:ℝ}
    (hc:c∈Ioo 0 (S.μ*Real.pi)){z:E₂}
    (hz:z+translatedCylinderCenter c∈interiorDomain2 S):
    translatedScalarSystemAt S.Λ
      (translatedCylinderRho (translatedCylinderProfile S T c))
      (translatedCylinderP (translatedCylinderProfile S T c))
      (translatedCylinderQ (translatedCylinderProfile S T c))
      (translatedCylinderTwist T.J (translatedCylinderProfile S T c)) z:=by
  obtain ⟨hρ,hp,hq,hY⟩:=translatedCylinderScalar_fields_actual S T c
  rw [hρ,hp,hq,hY]
  let b:=translatedCylinderCenter c
  let w:=blowupAffine b 1 z
  have hw:w∈interiorDomain2 S:=by
    simpa only [w,blowupAffine,one_smul,b] using hz
  let k:=translatedCylinderLapseScale S c
  have hk:k≠0:=(translatedCylinderLapseScale_pos S hc).ne'
  let f:=physicalCoord S T
  let ρ:=blowupScalar (f 0) b 1 k 0
  let p:=blowupScalar (f 1) b 1 1 0
  let q:=blowupScalar (f 2) b 1 1 0
  let Y:=blowupScalar (f 3) b 1 1 0
  have hD(i:Fin 4):DifferentiableAt ℝ (f i) w:=
    ((physicalCoord_smoothOn S T i).contDiffAt ((interiorDomain2_open S).mem_nhds hw)).differentiableAt (by simp)
  have hL(i:Fin 4)(a:ℝ):Δ (blowupScalar (f i) b 1 a 0) z=a*Δ (f i) w:=by
    simpa only [one_pow,mul_one] using blowupScalar_laplacian (interiorDomain2_open S)
      (physicalCoord_smoothOn S T i) (c:=a) (d:=0) hw
  have hG(i j:Fin 4)(a e:ℝ):
      physicalGradientDot (blowupScalar (f i) b 1 a 0) (blowupScalar (f j) b 1 e 0) z=
        a*e*physicalGradientDot (f i) (f j) w:=by
    simpa only [one_pow,mul_one] using physicalGradientDot_blowup
      (z₀:=b) (z:=z) (r:=1) (c:=a) (d:=0) (e:=e) (h:=0) (hD i) (hD j)
  have hV:S.Λ*Real.exp (2*(q z-p z))=S.Λ*Real.exp (2*(f 2 w-f 1 w)):=by
    simp [q,p,blowupScalar,w]
  have hZ(i:Fin 2):hyperbolicZ p Y i z=hyperbolicZ (f 1) (f 3) i w:=by
    unfold hyperbolicZ p Y
    rw [blowupScalar_partial (hD 3) i]
    simp [blowupScalar,w]
  have hE:(∑i:Fin 2,(hyperbolicZ p Y i z)^2)=∑i:Fin 2,(hyperbolicZ (f 1) (f 3) i w)^2:=by
    simp_rw [hZ]
  have hRval:ρ z=k*f 0 w:=by simp [ρ,blowupScalar,w]
  have hEqs:translatedScalarSystemAt S.Λ (f 0) (f 1) (f 2) (f 3) w:=physicalCoord_equations S T hw
  unfold translatedScalarSystemAt at hEqs
  dsimp only at hEqs
  have hrho:0<f 0 w:=physicalCoord_rho_pos S T hw
  change translatedScalarSystemAt S.Λ ρ p q Y z
  unfold translatedScalarSystemAt
  dsimp only
  rw [hV,hE]
  refine ⟨?_,?_,?_,?_⟩
  · rw [show Δ ρ z=k*Δ (f 0) w from hL 0 k,hEqs.1,hRval]
    ring
  · rw [show Δ p z=1*Δ (f 1) w from hL 1 1,hEqs.2.1,
      show physicalGradientDot ρ p z=k*1*physicalGradientDot (f 0) (f 1) w from hG 0 1 k 1,hRval]
    field_simp [hk,hrho.ne']
  · rw [show Δ q z=1*Δ (f 2) w from hL 2 1,hEqs.2.2.1,
      show physicalGradientDot p p z=1*1*physicalGradientDot (f 1) (f 1) w from hG 1 1 1 1]
    ring
  · rw [show Δ Y z=1*Δ (f 3) w from hL 3 1,hEqs.2.2.2,
      show physicalGradientDot ρ Y z=k*1*physicalGradientDot (f 0) (f 3) w from hG 0 3 k 1,
      show physicalGradientDot p Y z=1*1*physicalGradientDot (f 1) (f 3) w from hG 1 3 1 1,hRval]
    field_simp [hk,hrho.ne']

/-- Any actual pointed smooth limit supplied by
exists_translatedCylinder_smooth_limit satisfies the original
physical scalar equations on the whole open principal strip.
At each point a tail is used on which the translated chart truly
lies inside the original rectangle; no totalized logarithm at a
vanishing axial radius is used. -/
theorem translatedCylinder_limit_scalar_equations {η Λ J:ℝ}(hη:0<η)
    (S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ)
    (hc:∀n,c n∈Ioo 0 ((S n).μ*Real.pi))
    (hleft:Tendsto c atTop atTop)
    (hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop)
    (hΛ:∀n,(S n).Λ=Λ)(hJ:∀n,(T n).J=J)
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:Fin 4→E₂→ℝ)
    (hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    (hconv:∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i)
          (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn
          (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S (ψ n)) (T (ψ n)) (c (ψ n)) i))
          (iteratedFDeriv ℝ k (v i)) atTop K)
    (hfloor:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→
        ∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z):
    ∀z∈nativeCornerStrip 0 Real.pi,
      0<translatedCylinderRho v z∧
      translatedScalarSystemAt Λ (translatedCylinderRho v) (translatedCylinderP v) (translatedCylinderQ v)
        (translatedCylinderTwist J v) z:=by
  intro z hz
  have hz':z∈nativeCornerStrip (-η) (Real.pi+η):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hzP:z∈translatedCylinderPrincipal:=⟨hz.1.le,hz.2.le⟩
  obtain ⟨m,hm,hmz⟩:=hfloor {z} isCompact_singleton (singleton_subset_iff.mpr hzP)
  have hp0:0<v 0 z:=hm.trans_le (hmz z (mem_singleton z)).1
  have hp1:0<v 1 z:=hm.trans_le (hmz z (mem_singleton z)).2
  have hsin:0<Real.sin (z 1):=Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have hax:0<translatedCylinderAxial v z:=mul_pos hp1 hsin
  have hrho:0<translatedCylinderRho v z:=mul_pos hp0 hax
  refine ⟨hrho,?_⟩
  have hdom:∀ᶠ n in atTop,z+translatedCylinderCenter (c (ψ n))∈interiorDomain2 (S (ψ n)):=by
    have hL:∀ᶠ n in atTop,-z 0<c (ψ n):=(hleft.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop _)
    have hR:∀ᶠ n in atTop,z 0<(S (ψ n)).μ*Real.pi-c (ψ n):=
      (hright.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop _)
    filter_upwards [hL,hR] with n hnL hnR
    change euclideanPlane (z+translatedCylinderCenter (c (ψ n)))∈Ioo 0 ((S (ψ n)).μ*Real.pi)×ˢIoo 0 Real.pi
    rw [map_add,translatedCylinderCenter,microscopicEuclidean_plane]
    change (z 0+c (ψ n),z 1+0)∈_
    exact ⟨⟨by linarith,by linarith⟩,by rw [add_zero];exact ⟨hz.1,hz.2⟩⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp hdom
  let ind(n:ℕ):ℕ:=ψ (n+N)
  let a(n:ℕ):Fin 4→E₂→ℝ:=translatedCylinderProfile (S (ind n)) (T (ind n)) (c (ind n))
  have hdom'(n:ℕ):z+translatedCylinderCenter (c (ind n))∈interiorDomain2 (S (ind n)):=
    hN (n+N) (Nat.le_add_left N n)
  have G(i:Fin 4):PhysicalScalarJetsAt (fun n=>a n i) (v i) z:=by
    have H:=hconv i {z} isCompact_singleton (singleton_subset_iff.mpr hz')
    refine PhysicalScalarJetsAt.of_iterated (fun n=>(translatedCylinderProfile_smooth _ _ _ i).contDiffAt)
      ((hv i).contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz')) ?_ ?_
    · exact (H.1.tendsto_at (mem_singleton z)).comp (tendsto_add_atTop_nat N)
    · intro k
      exact ((H.2 k).tendsto_at (mem_singleton z)).comp (tendsto_add_atTop_nat N)
  have hy:ContDiff ℝ ∞ (fun z:E₂=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  have Hax:PhysicalScalarJetsAt (fun n=>translatedCylinderAxial (a n)) (translatedCylinderAxial v) z:=
    (G 1).mul (PhysicalScalarJetsAt.fixed hy.sin.contDiffAt)
  have haxn(n:ℕ):0<translatedCylinderAxial (a n) z:=by
    rw [show a n=translatedCylinderProfile (S (ind n)) (T (ind n)) (c (ind n)) from rfl,
      translatedCylinderAxial_actual,translatedCylinderPoint,←translatedCylinderCenter]
    exact V_pos _ (physicalTargetPoint_mem_exterior _ (hdom' n))
  have Hr:PhysicalScalarJetsAt (fun n=>translatedCylinderRho (a n)) (translatedCylinderRho v) z:=(G 0).mul Hax
  have Hp:PhysicalScalarJetsAt (fun n=>translatedCylinderP (a n)) (translatedCylinderP v) z:=
    Hax.log (fun n=>(haxn n).ne') hax.ne'
  have Hq:PhysicalScalarJetsAt (fun n=>translatedCylinderQ (a n)) (translatedCylinderQ v) z:=Hp.add (G 2)
  have Htw1:ContDiff ℝ ∞ (fun z:E₂=>referenceTwist J (euclideanPlane z)):=
    (referenceTwist_smooth J).comp euclideanPlane.contDiff
  have Htw2:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)^4):=hy.sin.pow 4
  have HY:PhysicalScalarJetsAt (fun n=>translatedCylinderTwist J (a n)) (translatedCylinderTwist J v) z:=
    (PhysicalScalarJetsAt.fixed Htw1.contDiffAt).add ((PhysicalScalarJetsAt.fixed Htw2.contDiffAt).mul (G 3))
  apply translatedScalarSystemAt_of_jetLimit Λ Hr Hp Hq HY hrho
  apply Eventually.of_forall
  intro n
  have H:=translatedCylinder_scalar_system (S (ind n)) (T (ind n)) (hc (ind n)) (hdom' n)
  rw [hΛ,hJ] at H
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
