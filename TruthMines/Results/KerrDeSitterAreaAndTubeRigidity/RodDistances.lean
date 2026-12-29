module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Linear lower bounds for the isothermal horizon and axis factors

The clock comparison and Jordan's sine inequality quantify the entire
interval, including either rod and the corner where two rods meet. -/
@[expose] public section
noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge Radial

theorem rod_clock {f : ℝ→ℝ} {m M : ℝ} (C : Clock f m M) (hm : 0<m) {t : ℝ}
    (ht : t∈Ioo (C.time 0) (C.time Real.pi)) :
    min (t-C.time 0) (C.time Real.pi-t)≤(Real.pi/(2*m))*Real.sin (C.time.symm t) := by
  let θ:=C.time.symm t
  have h0 : 0<θ := by simpa [θ] using C.time.symm.strictMono ht.1
  have hπ : θ<Real.pi := by simpa [θ] using C.time.symm.strictMono ht.2
  have e : C.time θ=t:=C.time.apply_symm_apply t
  rcases le_or_gt θ (Real.pi/2) with h|h
  · have b:=(C.bounds 0 θ h0.le).2
    rw [e,sub_zero] at b
    refine (min_le_left _ _).trans (b.trans ?_)
    have a:=(Real.mul_le_sin h0.le h)
    rw [div_mul_eq_mul_div] at a
    apply (div_le_iff₀ hm).2
    have hh := (div_le_iff₀ Real.pi_pos).mp a
    change θ≤Real.pi/(2*m)*Real.sin θ*m
    field_simp [hm.ne']
    linarith
  · have b:=(C.bounds θ Real.pi hπ.le).2;rw [e] at b
    refine (min_le_right _ _).trans (b.trans ?_)
    have a:=Real.mul_le_sin (sub_nonneg.mpr hπ.le) (by linarith : Real.pi-θ≤Real.pi/2)
    rw [Real.sin_pi_sub,div_mul_eq_mul_div] at a
    apply (div_le_iff₀ hm).2
    have hh := (div_le_iff₀ Real.pi_pos).mp a
    change Real.pi-θ≤Real.pi/(2*m)*Real.sin θ*m
    field_simp [hm.ne']
    linarith

theorem radial_factor_eq {l M a rm rp rc : ℝ} (hl : 0<l) (hm : 0≤rm) (mr : rm<rp) (pc : rp<rc)
    (m0 : delta l M a rm=0) (p0 : delta l M a rp=0) (c0 : delta l M a rc=0)
    {θ : ℝ} (h0 : 0<θ) (hπ : θ<Real.pi) :
    dr l M a (angleR rp rc θ)=(rc-rp)/2*Real.sin θ*angleSpeed l rm rp rc θ := by
  let r:=angleR rp rc θ
  have rr:=range_angle pc θ
  have rp0:=hm.trans_lt mr;have rc0:=rp0.trans pc
  have rs : 0≤l*(r-rm)*(r+rm+rp+rc) :=by
    have b : rp≤r:=rr.1
    exact mul_nonneg (mul_nonneg hl.le (by linarith)) (by linarith)
  have sp : 0≤Real.sin θ:=(Real.sin_pos_of_pos_of_lt_pi h0 hπ).le
  have v : ((rc-rp)/2*Real.sin θ)^2=(r-rp)*(rc-r) := by
    dsimp only [r,angleR]
    linear_combination (rc-rp)^2/4*(Real.sin_sq_add_cos_sq θ)
  change Real.sqrt (delta l M a r)=_
  have nn : 0≤(rc-rp)/2*Real.sin θ*angleSpeed l rm rp rc θ :=
    mul_nonneg (mul_nonneg (by linarith) sp) (Real.sqrt_nonneg _)
  rw [←Real.sqrt_sq nn,mul_pow,v,show (angleSpeed l rm rp rc θ)^2=l*(r-rm)*(r+rm+rp+rc) from Real.sq_sqrt rs,
    rootFactor mr pc m0 p0 c0]
  congr 1; ring

theorem polar_factor_eq {l a θ : ℝ} (h0 : 0<θ) (hπ : θ<Real.pi) :
    v (Real.cos θ)*w l a (Real.cos θ)=Real.sin θ*polarSpeed l a θ := by
  have sp := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).le
  have h : 1-(Real.cos θ)^2=(Real.sin θ)^2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp only [v,h,Real.sqrt_sq sp];rfl

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
