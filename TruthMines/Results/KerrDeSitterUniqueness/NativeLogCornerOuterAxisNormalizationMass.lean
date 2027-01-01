/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAxisTransport
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalizedWindows
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic

/-! # Normalized mass on the actual negative-time outer corner seam

The physical image stays in an open-axis interval of length exactly
the fixed corner radius r0, not the full modulus-dependent length.
The true Jacobian and gradient transport estimates then control the
ordinary corner integrals using the same individual normalization
as the original physical axis windows.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem logCornerAxisOuterSeam_narrow_window (S:Space)(left north:Bool)
    {r0 δ:ℝ}(hr:0<r0)(hrδ:r0≤δ)(hrx:r0≤S.μ*Real.pi/2){z:E₂}
    (hz:z∈logCornerAxisOuterSeam):
    let a:=if left then r0/4 else S.μ*Real.pi-5*r0/4
    let b:=if left then 5*r0/4 else S.μ*Real.pi-r0/4
    physicalTargetPoint S (logCornerPhysicalMap S left north r0 z)∈
      nativeOpenAxisWindow S north δ a b:=by
  let a:=if left then r0/4 else S.μ*Real.pi-5*r0/4
  let b:=if left then 5*r0/4 else S.μ*Real.pi-r0/4
  let r:=logCornerRadius r0 (euclideanPlane z)
  let X:=logCornerX r0 (euclideanPlane z)
  let m:=logCornerPhysicalMap S left north r0
  change physicalTargetPoint S (m z)∈nativeOpenAxisWindow S north δ a b
  have hR:r0/2≤r∧r≤5*r0/4:=logCorner_outer_radius_bounds hr hz.1
  have hrp:0<r:=logCornerRadius_pos hr _
  have hθ:(euclideanPlane z).2∈Icc 0 (Real.pi/6):=hz.2
  have hc:1/2≤Real.cos (euclideanPlane z).2:=by
    have H:=Real.cos_le_cos_of_nonneg_of_le_pi hθ.1
      (show Real.pi/3≤Real.pi by linarith [Real.pi_pos])
      (show (euclideanPlane z).2≤Real.pi/3 by linarith [hθ.2,Real.pi_pos])
    rwa [Real.cos_pi_div_three] at H
  have hXL:r0/4≤X:=by
    change r0/4≤r*Real.cos (euclideanPlane z).2
    calc
      _=(r0/2)*(1/2):=by ring
      _≤r*(1/2):=mul_le_mul_of_nonneg_right hR.1 (by norm_num)
      _≤_:=mul_le_mul_of_nonneg_left hc hrp.le
  have hXU:X≤5*r0/4:=
    (show X≤r from by
      change r*Real.cos (euclideanPlane z).2≤r
      simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) hrp.le).trans hR.2
  have hcoord:(m z) 0=S.μ*logCornerSide left+logCornerSign left*X:=
    (logCornerPhysicalMap_coords S left north r0 z).1
  have hl:a≤(m z) 0:=by
    rw [hcoord]
    cases left <;> simp only [a,logCornerSide,logCornerSign,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [hXL,hXU]
  have hu:(m z) 0≤b:=by
    rw [hcoord]
    cases left <;> simp only [b,logCornerSide,logCornerSign,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [hXL,hXU]
  exact ⟨⟨(div_le_div_iff_of_pos_right S.μ_pos).mpr hl,
    (div_le_div_iff_of_pos_right S.μ_pos).mpr hu⟩,
    (logCornerAxisOuterSeam_window S left north hr hrδ hrx hz).2⟩

/-- The actual normalized outer seam mass has a bound independent of
the physical cylinder length. The two inward horizon signs are both
covered, and D may be any measurable subset of the negative-time
outer sector. -/
theorem nativeLogCorner_outerAxis_normalization_mass (S:Space)(T:GlobalTwist S)
    (left north:Bool){r0 δ B d:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hdr:d≤r0/4)
    (htwist:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {D:Set E₂}(hD:MeasurableSet D)
    (hsub:D⊆euclideanPlane ⁻¹' (Icc (-Real.log (5/4)) 0×ˢ Icc 0 (Real.pi/6))):
    let M:=nativePolarNormalization S T r0 δ B d
    let Gc:=logCornerAxisGradient S left north r0
    let Hc:=logCornerAxisSquareDensity S T left north r0 B
    let C:ℝ:=(⌈r0⌉₊:ℝ)+1
    IntegrableOn Gc D volume∧IntegrableOn Hc D volume∧
    (0≤ᵐ[volume.restrict D] Gc)∧(0≤ᵐ[volume.restrict D] Hc)∧
    (∫z in D,Hc z)/M≤C∧
    (∫z in D,Gc z)/M≤(2/r0)*C+(5/2)*(volume:Measure E₂).real D:=by
  let M:=nativePolarNormalization S T r0 δ B d
  let C:ℝ:=(⌈r0⌉₊:ℝ)+1
  let Gc:=logCornerAxisGradient S left north r0
  let Hc:=logCornerAxisSquareDensity S T left north r0 B
  let m:=logCornerPhysicalMap S left north r0
  let Gp:=nativeOpenAxisGradient S∘physicalTargetPoint S
  let Hp:=nativeOpenAxisSquareDensity S T north B∘physicalTargetPoint S
  let a:=if left then r0/4 else S.μ*Real.pi-5*r0/4
  let b:=if left then 5*r0/4 else S.μ*Real.pi-r0/4
  let P:=physicalTargetPoint S ⁻¹' nativeOpenAxisWindow S north δ a b
  let Q:=m '' D
  have hM1:1≤M:=nativePolarNormalization_pos S T r0 δ B d
  have hM:0<M:=(by norm_num:(0:ℝ)<1).trans_le hM1
  have hO:D⊆logCornerAxisOuterSeam:=by
    intro z hz
    have hp:=hsub hz
    exact ⟨⟨hp.1.1,hp.1.2.trans (Real.log_nonneg (by norm_num:1≤(2:ℝ)))⟩,hp.2⟩
  have ha:d≤a:=by
    cases left <;> simp only [a,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [hdr,hrx,hr]
  have hab:a≤b:=by
    cases left <;> simp only [a,b,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [hr]
  have hb:b≤S.μ*Real.pi-d:=by
    cases left <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [hdr,hrx,hr]
  have hlen:b-a=r0:=by cases left <;> simp only [a,b,Bool.false_eq_true,ite_false,ite_true] <;> ring
  obtain ⟨_,iG,iH,hNG,hNH,_,hGle,hHle,_,_⟩:=
    nativeOpenAxis_normalization_window_bound S T north hr hrx hry hrδ hδ hδπ hB hd htwist
      ha hab hb
  change IntegrableOn Gp P volume at iG
  change IntegrableOn Hp P volume at iH
  change 0≤ᵐ[volume.restrict P] Gp at hNG
  change 0≤ᵐ[volume.restrict P] Hp at hNH
  change (∫z in P,Gp z)≤((⌈b-a⌉₊:ℝ)+1)*M at hGle
  change (∫z in P,Hp z)≤((⌈b-a⌉₊:ℝ)+1)*M at hHle
  rw [hlen] at hGle hHle
  have hGle':(∫z in P,Gp z)≤C*M:=hGle
  have hHle':(∫z in P,Hp z)≤C*M:=hHle
  have hQ:Q⊆P:=by
    rintro x ⟨z,hz,rfl⟩
    exact logCornerAxisOuterSeam_narrow_window S left north hr hrδ hrx (hO hz)
  obtain ⟨_,_,iGc,iHc,hHeq,hGeq,_⟩:=logCornerAxisOuterSeam_transport S T left north
    hr hrδ hrx hδ hδπ (B:=B) hD hO
  change (∫z in Q,Hp z)=(∫z in D,Hc z) at hHeq
  change (r0/2)*(∫z in D,Gc z)≤(∫z in Q,Gp z)+(5*r0/4)*(volume:Measure E₂).real D at hGeq
  have hGc0:0≤ᵐ[volume.restrict D] Gc:=Eventually.of_forall fun _=>norm_nonneg _
  have hHc0:0≤ᵐ[volume.restrict D] Hc:=by
    apply ae_nonneg_of_forall_setIntegral_nonneg iHc
    intro E hE _
    rw [Measure.restrict_restrict hE]
    obtain ⟨_,_,_,_,hEq,_,_⟩:=logCornerAxisOuterSeam_transport S T left north
      hr hrδ hrx hδ hδπ (B:=B) (hE.inter hD) (inter_subset_right.trans hO)
    change (∫z in m '' (E∩D),Hp z)=(∫z in E∩D,Hc z) at hEq
    rw [←hEq]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
      ((Set.image_mono inter_subset_right).trans hQ) hNH)
  have hGQ:(∫z in Q,Gp z)≤C*M:=
    (setIntegral_mono_set iG hNG (Eventually.of_forall hQ)).trans hGle'
  have hHQ:(∫z in Q,Hp z)≤C*M:=
    (setIntegral_mono_set iH hNH (Eventually.of_forall hQ)).trans hHle'
  have H:(∫z in D,Hc z)/M≤C:=(div_le_iff₀ hM).mpr (hHeq ▸ hHQ)
  have G:(r0/2)*(∫z in D,Gc z)≤C*M+(5*r0/4)*(volume:Measure E₂).real D:=
    hGeq.trans (add_le_add hGQ le_rfl)
  let J:ℝ:=(volume:Measure E₂).real D
  have hJ:0≤(5*r0/4)*J:=by positivity
  have G':(r0/2)*((∫z in D,Gc z)/M)≤C+(5*r0/4)*J:=by
    calc
      _=((r0/2)*(∫z in D,Gc z))/M:=by ring
      _≤(C*M+(5*r0/4)*J)/M:=div_le_div_of_nonneg_right G hM.le
      _=C+((5*r0/4)*J)/M:=by rw [add_div,mul_div_cancel_right₀ _ hM.ne']
      _≤_:=add_le_add le_rfl (div_le_self hJ hM1)
  have G'' : (∫z in D,Gc z)/M≤(2/r0)*C+(5/2)*J:=by
    have hh:=mul_le_mul_of_nonneg_left G' (show 0≤2/r0 by positivity)
    convert hh using 1
    · field_simp [hr.ne']
    · field_simp [hr.ne']
      ring
  exact ⟨iGc,iHc,hGc0,hHc0,H,G''⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
