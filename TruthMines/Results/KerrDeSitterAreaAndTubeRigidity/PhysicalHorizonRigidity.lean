module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PhysicalCollar
import Mathlib.Tactic

/-! # Two-horizon area-density rigidity for the conformal orbit equations

The free inputs are two actual reduced solutions and quantitative geometric
rod regularity. The comparison path, first variation, and lapse ratio are
constructed in the proof. Agreement of the *pointwise* horizon densities
is stronger than agreement of the integrated areas. A value of the lapse
at any one interior point fixes the remaining time normalization.
-/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian


theorem physical_horizon_rigidity {μ Λ a b c d C : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hc : 1 ≤ C)
    {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rF : F.ErnstRegular (Rect a b c d)) (rG : G.ErnstRegular (Rect a b c d))
    (h : PhysicalRodData a b c d C F G) :
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ Rect a b c d,
      G.axial p = F.axial p ∧ G.twist p = F.twist p ∧ G.conformal p = F.conformal p ∧
      G.lapse p = s * F.lapse p := by
  let Ω := Rect a b c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have reg (H : VacuumFields) (S : H.Solves μ Λ Ω) (R : H.ErnstRegular Ω) :
    ContDiffOn ℝ 3 (logAxial H.axial) Ω :=
    contDiffOn_const.mul (R.axial.log (fun p ip => (S.positive p ip).2.ne'))
  have u := reg F hF rF; have v := reg G hG rG
  let A := Uarc F G; let B := Yarc F G
  have g := canonical_plane_geodesic u rF.twist v rG.twist
  have e p := Radial.arc_endpoints (logAxial F.axial p) (F.twist p) (logAxial G.axial p) (G.twist p)
  have rates (p : OrbitPlane) (ip : p∈Ω) :
      ContDiffAt ℝ 1 (speed A 0) p ∧ ContDiffAt ℝ 1 (speed B 0) p := by
    have nh := op.mem_nhds ip
    exact Radial.initial_smooth ((u.contDiffAt nh).of_le (by norm_num))
      ((rF.twist.contDiffAt nh).of_le (by norm_num)) ((v.contDiffAt nh).of_le (by norm_num))
      ((rG.twist.contDiffAt nh).of_le (by norm_num))
  obtain ⟨M,hM,rods,cF,cG⟩ := physical_rods hc hF hG h
  exact normalized_horizon_rigidity hm hl hx hy hM hF hG g (funext fun p => (e p).1)
    (funext fun p => (e p).2.2.1) (funext fun p => (e p).2.1) (funext fun p => (e p).2.2.2)
    (fun p ip => (rates p ip).1.contDiffWithinAt) (fun p ip => (rates p ip).2.contDiffWithinAt) rods cF cG

/-- A single signed scalar test suffices, without pointwise matching of either horizon. -/
theorem signed_horizon_rigidity {μ Λ a b c d C : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hc : 1 ≤ C)
    {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rF : F.ErnstRegular (Rect a b c d)) (rG : G.ErnstRegular (Rect a b c d))
    (h : RegularRodPair a b c d C F G) (P Q : HorizonFace)
    (traces : HasHorizonTraces a b c d C (offset F G) F.axial F.lapse P Q) :
    horizonEntropy μ c d P Q≤0 ∧ (0≤horizonEntropy μ c d P Q →
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ Rect a b c d,
      G.axial p = F.axial p ∧ G.twist p = F.twist p ∧ G.conformal p = F.conformal p ∧
      G.lapse p = s * F.lapse p) := by
  let Ω := Rect a b c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have reg (H : VacuumFields) (S : H.Solves μ Λ Ω) (R : H.ErnstRegular Ω) :
    ContDiffOn ℝ 3 (logAxial H.axial) Ω :=
    contDiffOn_const.mul (R.axial.log (fun p ip => (S.positive p ip).2.ne'))
  have u := reg F hF rF; have v := reg G hG rG
  let A := Uarc F G; let B := Yarc F G
  have g := canonical_plane_geodesic u rF.twist v rG.twist
  have e p := Radial.arc_endpoints (logAxial F.axial p) (F.twist p) (logAxial G.axial p) (G.twist p)
  have rates (p : OrbitPlane) (ip : p∈Ω) :
      ContDiffAt ℝ 1 (speed A 0) p ∧ ContDiffAt ℝ 1 (speed B 0) p := by
    have nh := op.mem_nhds ip
    exact Radial.initial_smooth ((u.contDiffAt nh).of_le (by norm_num))
      ((rF.twist.contDiffAt nh).of_le (by norm_num)) ((v.contDiffAt nh).of_le (by norm_num))
      ((rG.twist.contDiffAt nh).of_le (by norm_num))
  obtain ⟨M,cM,rods,cF,cG⟩ := open_physical_rods hc hF hG h
  have m0 : 0≤M := by linarith
  have asU : ContDiffOn ℝ 1 (speed A 0) Ω := fun p ip => (rates p ip).1.contDiffWithinAt
  have asY : ContDiffOn ℝ 1 (speed B 0) Ω := fun p ip => (rates p ip).2.contDiffWithinAt
  have off : ContDiffOn ℝ 2 (offset F G) Ω := hG.kreg.sub hF.kreg
  have tr : HasHorizonTraces a b c d M (offset F G) F.axial F.lapse P Q := by
    intro p ip
    have t0 : 0≤horizonDist a b p := le_min (sub_nonneg.mpr ip.1.1.le) (sub_nonneg.mpr ip.1.2.le)
    obtain ⟨a,b,c,d,e,f⟩:=traces p ip
    have ci:=mul_le_mul_of_nonneg_right cM t0
    exact ⟨a.trans cM,b.trans cM,c.trans cM,d.trans ci,e.trans ci,f.trans ci⟩
  have fl := horizon_flux_of_physical_traces (μ:=μ) hx hy m0 _ _ _ _ _ _
    (fun p ip => ⟨(hF.Ureg.contDiffAt (op.mem_nhds ip)).differentiableAt (by norm_num),
      (hF.Vreg.contDiffAt (op.mem_nhds ip)).differentiableAt (by norm_num)⟩)
    rods.bound rods.horizonLapse rods.axis P Q tr
    (horizontal_flux_regularity μ hF.Ureg hF.Vreg hF.Yreg off asU asY
      (fun p ip => (hF.positive p ip).2.ne')).continuousOn
  have sign := horizon_comparison_of_flux hm hl hx hy m0 hF hG g (funext fun p => (e p).1)
    (funext fun p => (e p).2.2.1) (funext fun p => (e p).2.1) (funext fun p => (e p).2.2.2)
    asU asY fl (Or.inr (by
      intro p ip
      have v1 := (e p).2.2.1; have v0 := (e p).1
      change |A 1 p-A 0 p-offset F G p|≤_
      change A 1 p=logAxial G.axial p at v1
      change A 0 p=logAxial F.axial p at v0
      rw [v1,v0]
      exact (h.conical p ip).trans ((mul_le_mul_of_nonneg_right cM
        (le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le))).trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) m0))))
  exact ⟨sign.1,fun nonneg => clock_of_equal_fields hm hx hy hF hG
    (sign.2 (le_antisymm sign.1 nonneg)) cF cG⟩

/-- If the interior density agrees, traces on both open horizon faces vanish.
Only linear control of the individual density-ratio trace is needed here. -/
theorem horizonEntropy_zero_of_equal_density {μ a b c d C : ℝ} (hx : a<b) (hy : c<d)
    (hc : 0≤C) {F G : VacuumFields} {L R : HorizonFace}
    (tr : HasHorizonTraces a b c d C (offset F G) F.axial F.lapse L R)
    (h : ∀p∈Rect a b c d, offset F G p=0) : horizonEntropy μ c d L R=0 := by
  have zero (y) (iy : y∈Ioo c d) : L.offset y=0 ∧ R.offset y=0 := by
    let m := (b-a)/2
    have hm : 0<m := half_pos (sub_pos.mpr hx)
    have interior : m/2∈Ioo (0:ℝ) m := ⟨half_pos hm,by linarith⟩
    constructor
    · have rate (s : ℝ) (is' : s∈Ioo (0:ℝ) m) : |L.offset y| ≤ C*(s-0) := by
        have left : a+s≤(a+b)/2 := by dsimp [m] at is';linarith [is'.2]
        have ip : (a+s,y)∈Rect a b c d := ⟨⟨by linarith [is'.1],by linarith [left]⟩,iy⟩
        have v := (tr _ ip).2.2.2.1
        simp only [h _ ip,ite_eq_left left,zero_sub,abs_neg] at v
        exact v.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith)) hc)
      exact zero_of_horizon_normalization (f:=fun _ => L.offset y) hc
        (fun s _ => hasDerivAt_const s _) rate _ interior
    · have rate (s : ℝ) (is' : s∈Ioo (0:ℝ) m) : |R.offset y| ≤ C*(s-0) := by
        have right : ¬ b-s≤(a+b)/2 := by dsimp [m] at is';linarith [is'.2]
        have ip : (b-s,y)∈Rect a b c d := ⟨⟨by linarith [lt_of_not_ge right],by linarith [is'.1]⟩,iy⟩
        have v := (tr _ ip).2.2.2.1
        simp only [h _ ip,ite_eq_right right,zero_sub,abs_neg] at v
        exact v.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith)) hc)
      exact zero_of_horizon_normalization (f:=fun _ => R.offset y) hc
        (fun s _ => hasDerivAt_const s _) rate _ interior
  unfold horizonEntropy
  calc
    _ = ∫ _y in c..d, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hy.le (fun y iy => by
      simp [HorizonFace.current,(zero y iy).1,(zero y iy).2])
    _ = 0 := by simp

theorem normalized_lapse_at_one_point {μ Λ a b c d C : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hc : 1 ≤ C)
    {F G : VacuumFields} (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rF : F.ErnstRegular (Rect a b c d)) (rG : G.ErnstRegular (Rect a b c d))
    (h : PhysicalRodData a b c d C F G) {q : OrbitPlane} (iq : q∈Rect a b c d)
    (clock : G.lapse q = F.lapse q) :
    ∀ p ∈ Rect a b c d, G.axial p = F.axial p ∧ G.twist p = F.twist p ∧
      G.conformal p = F.conformal p ∧ G.lapse p = F.lapse p := by
  obtain ⟨s,_,e⟩ := physical_horizon_rigidity hm hl hx hy hc hF hG rF rG h
  have atq := (e q iq).2.2.2
  have unit : s=1 := by
    apply mul_right_cancel₀ (hF.positive q iq).1.ne'
    rw [← atq,clock,one_mul]
  intro p ip
  simpa only [unit,one_mul] using e p ip

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
