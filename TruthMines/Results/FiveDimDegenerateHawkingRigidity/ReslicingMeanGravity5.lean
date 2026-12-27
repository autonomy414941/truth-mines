/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFirstDriftClosure5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def beltVolumeWeight (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) : ℝ :=
  volumeWeight S g (x 0) (x 1) (x 2)

lemma beltVolumeWeight_pos {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) :
    0<beltVolumeWeight S g x := by
  have hy : x 0∈Ioo (-1:ℝ) 1 := hx
  exact mul_pos (sectionVolDensity4_pos D (S.chart_mem_section _ ⟨hy.1.le,hy.2.le⟩ _ _))
    (S.surfJac_pos _ ⟨hy.1.le,hy.2.le⟩)

lemma beltVolumeWeight_eq_sqrt_det {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) :
    beltVolumeWeight S g x=Real.sqrt (S.sectionChartMetric3 g x).det := by
  unfold beltVolumeWeight volumeWeight
  rw [←sqrt_sectionChartMetric3_det_eq_volDensity_mul_surfJac D (show x 0∈Ioo (-1:ℝ) 1 from hx)]
  congr 3
  ext i
  fin_cases i <;> simp [mkVec3]

lemma beltVolumeWeight_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltVolumeWeight S g) beltDomain3 := by
  have hγ (a b : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.sectionChartMetric3 g x a b) beltDomain3 :=
    ((contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 a) (spatialIdx5 b)).comp
      embedBelt3_5CLM.contDiff.contDiffOn (fun _ hx => (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1)).congr
      fun x hx => sectionChartMetric3_eq_collarBeltMetric5 S g hx a b
  have hd (x : Vec3) (hx : x∈beltDomain3) : 0<(S.sectionChartMetric3 g x).det :=
    Real.sqrt_pos.mp ((beltVolumeWeight_eq_sqrt_det D hx) ▸ beltVolumeWeight_pos D hx)
  exact ((Coordinate.smooth_det hγ).sqrt (fun x hx => (hd x hx).ne')).congr
    fun x hx => beltVolumeWeight_eq_sqrt_det D hx

lemma beltVolumeWeight_periodic (S : CompactT2HorizonShell3) (g : Sym2Field5) :
    beltPeriodic (beltVolumeWeight S g) := by
  intro x _hx
  have h1 : S.chart (x 0) (x 1+2*Real.pi) (x 2)=S.chart (x 0) (x 1) (x 2) := by
    rw [←add_zero (x 2),←S.chart_equivariant,rotT2_4_two_pi_left,rotT2_4_zero]
    simp
  have h2 : S.chart (x 0) (x 1) (x 2+2*Real.pi)=S.chart (x 0) (x 1) (x 2) := by
    rw [←add_zero (x 1),←S.chart_equivariant,rotT2_4_two_pi_right,rotT2_4_zero]
    simp
  constructor <;> rw [shiftBelt_eq] <;> unfold beltVolumeWeight volumeWeight <;> simp only
    [mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two,add_zero,h1,h2]

lemma beltVolumeWeight_drift_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) :
    fderiv ℝ (beltVolumeWeight S g) x (angularVector Ω₁ Ω₂)=0 := by
  let w := angularVector Ω₁ Ω₂
  let W := beltVolumeWeight S g
  have hγ : HasDerivAt (fun t : ℝ => x+t • w) w 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const w
    rw [one_smul] at h
    exact h.const_add x
  have hd : DifferentiableAt ℝ W (x+(0:ℝ) • w) := by
    simpa using ((beltVolumeWeight_smooth D).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have heq : (fun t : ℝ => W (x+t • w))=fun _ => W x := by
    funext t
    change W (x+t • angularVector Ω₁ Ω₂)=W x
    rw [←angularVector_smul,←show shiftBelt x (t*Ω₁) (t*Ω₂)=x+angularVector (t*Ω₁) (t*Ω₂) from rfl,
      shiftBelt_eq]
    unfold W beltVolumeWeight
    simp only [mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two]
    exact volumeWeight_helixInvariant D (show x 0∈Ioo (-1:ℝ) 1 from hx) _ _ t
  change HasDerivAt (fun t : ℝ => W (x+t • w)) _ 0 at hh
  rw [heq] at hh
  simpa [W,w] using hh.unique (hasDerivAt_const (0:ℝ) (W x))

lemma vacuum_weighted_angular_integral {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {c : ℝ} (hc : ∀ x∈beltDomain3, averageBelt (beltAlpha S g) x=c) {x : Vec3} (hx : x∈beltDomain3) :
    boxAverage (fun a b => beltAlpha S g (shiftBelt x a b)*beltVolumeWeight S g (shiftBelt x a b)) =
      c*boxAverage (fun a b => beltVolumeWeight S g (shiftBelt x a b)) := by
  let α := beltAlpha S g
  let F := firstBeltPrimitive S g
  let W := beltVolumeWeight S g
  let w := angularVector Ω₁ Ω₂
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F beltDomain3 :=
    firstPrimitiveBelt_smooth (beltBeta_smooth D 1) (beltBeta_smooth D 2)
  have hW : ContDiffOn ℝ (⊤ : ℕ∞) W beltDomain3 := beltVolumeWeight_smooth D
  have hperF : beltPeriodic F := firstPrimitiveBelt_periodic (beltBeta_periodic D 1) (beltBeta_periodic D 2)
  have hperW : beltPeriodic W := beltVolumeWeight_periodic S g
  have hp : beltPeriodic (fun z => F z*W z) := by
    intro z hz
    constructor
    · change F (shiftBelt z (2*Real.pi) 0)*W (shiftBelt z (2*Real.pi) 0)=F z*W z
      rw [(hperF z hz).1,(hperW z hz).1]
    · change F (shiftBelt z 0 (2*Real.pi))*W (shiftBelt z 0 (2*Real.pi))=F z*W z
      rw [(hperF z hz).2,(hperW z hz).2]
  have hzero := averageBelt_angular_derivative_zero (hF.mul hW) hp hx Ω₁ Ω₂
  have heq : (fun a b => fderiv ℝ (fun z => F z*W z) (shiftBelt x a b) w)=
      fun a b => α (shiftBelt x a b)*W (shiftBelt x a b)-c*W (shiftBelt x a b) := by
    funext a b
    let z := shiftBelt x a b
    have hz := shiftBelt_mem hx a b
    have hdF := (hF.contDiffAt (isOpen_beltDomain3.mem_nhds hz)).differentiableAt (by simp)
    have hdW := (hW.contDiffAt (isOpen_beltDomain3.mem_nhds hz)).differentiableAt (by simp)
    change fderiv ℝ (fun z => F z*W z) z w=_
    have hh := hdF.hasFDerivAt.mul hdW.hasFDerivAt
    change HasFDerivAt (fun z => F z*W z) _ z at hh
    rw [hh.fderiv]
    simp only [_root_.smul_apply,smul_eq_mul,_root_.add_apply]
    have h1 : fderiv ℝ F z w=α z-c := by
      rw [firstBeltPrimitive_drift D hz,hc z hz]
    have h2 : fderiv ℝ W z w=0 := beltVolumeWeight_drift_zero D hz
    rw [h1,h2]
    ring
  change boxAverage (fun a b => fderiv ℝ (fun z => F z*W z) (shiftBelt x a b) w)=0 at hzero
  rw [heq] at hzero
  have hsub := boxAverage_sub_smooth
    ((smooth_shiftBelt_pair hx (beltAlpha_smooth D)).mul (smooth_shiftBelt_pair hx hW))
    ((contDiff_const (c := c)).mul (smooth_shiftBelt_pair hx hW))
  change boxAverage (fun a b => α (shiftBelt x a b)*W (shiftBelt x a b)-c*W (shiftBelt x a b)) =
      _ at hsub
  rw [hsub,boxAverage_const_mul] at hzero
  exact sub_eq_zero.mp hzero

/-- The true unadapted vacuum and its zero-mean surface gravity
force the full two-torus average of the surface gravity to vanish.
Only invariance of the real one-parameter Killing flow is used for
the physical volume weight, including at rational angular velocity. -/
theorem vacuum_alpha_torus_average_zero {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ∀ x∈beltDomain3, averageBelt (beltAlpha S g) x=0 := by
  obtain ⟨c,hc⟩ := vacuum_alpha_torus_average_constant D
  let W : ℝ×ℝ×ℝ→ℝ := fun p =>
    S.sectionVolDensity4 g (embed4_5 0 (S.chart p.1 p.2.1 p.2.2))*S.surfJac p.1
  let Kbox : Set (ℝ×ℝ×ℝ) :=
    Icc (-1:ℝ) 1×ˢ (Icc (0:ℝ) (2*Real.pi)×ˢ Icc (0:ℝ) (2*Real.pi))
  have hW_cont : ContinuousOn W Kbox := by
    have hch_c : ContinuousOn (fun p : ℝ×ℝ×ℝ => embed4_5 0 (S.chart p.1 p.2.1 p.2.2)) Kbox :=
      (contDiff_embed4_5.continuous.comp (continuous_const.prodMk S.cont_chart)).continuousOn
    have hm_c : MapsTo (fun p : ℝ×ℝ×ℝ => embed4_5 0 (S.chart p.1 p.2.1 p.2.2)) Kbox S.collarDomain5 :=
      fun p hp => by
        change proj4 (embed4_5 0 (S.chart p.1 p.2.1 p.2.2))∈S.U_shell
        simpa using (S.chart_mem_section p.1 hp.1 p.2.1 p.2.2).1
    exact ((continuousOn_sectionVolDensity4 S D.vacuum.smooth).comp hch_c hm_c).mul
      (S.cont_surfJac.comp continuous_fst).continuousOn
  have hW_pos : ∀ p∈Kbox, 0<W p := fun p hp =>
    mul_pos (sectionVolDensity4_pos D (S.chart_mem_section p.1 hp.1 p.2.1 p.2.2)) (S.surfJac_pos p.1 hp.1)
  have hvol_pos := triple_intervalIntegral_pos_of_continuousOn hW_cont hW_pos
  have hy_eq (y : ℝ) (hy : y∈Ioo (-1:ℝ) 1) :
      (∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),
        ambientAlpha S g (S.chart y a b)*W (y,a,b)) =
        c*(∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),W (y,a,b)) := by
    let x := mkVec3 y 0 0
    have hx : x∈beltDomain3 := hy
    have h := vacuum_weighted_angular_integral D hc hx
    have heq (a b : ℝ) : shiftBelt x a b=mkVec3 y a b := by
      rw [shiftBelt_eq]
      simp [x,mkVec3]
    have hα (a b : ℝ) : beltAlpha S g (shiftBelt x a b)=ambientAlpha S g (S.chart y a b) := by
      rw [beltAlpha_eq_ambient D (shiftBelt_mem hx a b),heq]
      simp [mkVec3]
    have hw (a b : ℝ) : beltVolumeWeight S g (shiftBelt x a b)=W (y,a,b) := by
      rw [heq]
      simp [beltVolumeWeight,volumeWeight,W,mkVec3]
    simp_rw [hα,hw] at h
    unfold boxAverage at h
    have hpos : 0<((2*Real.pi)^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos))
    apply mul_left_cancel₀ hpos.ne'
    calc
      ((2*Real.pi)^2)⁻¹ * _ = c*(((2*Real.pi)^2)⁻¹ * (∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),W (y,a,b))) := h
      _ = _ := by ring
  have htot : S.totalSurfaceGravityIntegral5 g =
      c*(∫ y in (-1:ℝ)..1,∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi), W (y,a,b)) := by
    unfold CompactT2HorizonShell3.totalSurfaceGravityIntegral5
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro y hy
    change (∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),
      S.horizonSurfaceGravity5 g (embed4_5 0 (S.chart y a b))*
        S.sectionVolDensity4 g (embed4_5 0 (S.chart y a b))*S.surfJac y)=
      c*(∫ a in (0:ℝ)..(2*Real.pi),∫ b in (0:ℝ)..(2*Real.pi),W (y,a,b))
    rw [←hy_eq y hy]
    apply intervalIntegral.integral_congr
    intro a _
    apply intervalIntegral.integral_congr
    intro b _
    unfold ambientAlpha W
    ring
  have hzero := D.zero_mean_surface_gravity
  rw [htot] at hzero
  have hc0 : c=0 := (mul_eq_zero.mp hzero).resolve_right hvol_pos.ne'
  intro x hx
  exact (hc x hx).trans hc0

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
