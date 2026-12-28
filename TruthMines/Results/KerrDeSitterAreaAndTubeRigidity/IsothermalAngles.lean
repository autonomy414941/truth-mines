module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalClock
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Genuine all-spin rectangular isothermal coordinates

The cosine change of variables removes both horizon square roots before
inverting the time integrals. With the polar angle increasing from north
to south, the polar coordinate u decreases. No conformal change of
variables or nonempty rectangle is postulated. -/
@[expose] public section
noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Radial Gauge

def angleR (rp rc t : ℝ) := (rp+rc-(rc-rp)*Real.cos t)/2
def angleSpeed (l rm rp rc t : ℝ) :=
  Real.sqrt (l*(angleR rp rc t-rm)*(angleR rp rc t+rm+rp+rc))
def polarSpeed (l a t : ℝ) := Real.sqrt (1+l*a^2*(Real.cos t)^2)

theorem range_angle {rp rc : ℝ} (pc : rp<rc) (t : ℝ) :
    rp≤angleR rp rc t ∧ angleR rp rc t≤rc := by
  have b:=Real.cos_le_one t; have c:=Real.neg_one_le_cos t
  unfold angleR
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr pc.le) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr pc.le) (by linarith : 0≤1+Real.cos t)]

theorem clocks {l rm rp rc a : ℝ} (hl : 0<l) (hm : 0≤rm) (mr : rm<rp) (pc : rp<rc) :
    Nonempty (Clock (angleSpeed l rm rp rc)
      (Real.sqrt (l*(rp-rm)*(rp+rm+rp+rc))) (Real.sqrt (l*(rc-rm)*(rc+rm+rp+rc)))) ∧
    Nonempty (Clock (polarSpeed l a) 1 (Real.sqrt (1+l*a^2))) := by
  have rp0:=hm.trans_lt mr; have rc0:=rp0.trans pc
  constructor
  · apply clock_exists
    · unfold angleSpeed angleR;fun_prop
    · apply Real.sqrt_pos.mpr
      exact mul_pos (mul_pos hl (sub_pos.mpr mr)) (by positivity)
    · intro x
      obtain ⟨lo,hi⟩:=range_angle pc x
      unfold angleSpeed
      constructor <;> apply Real.sqrt_le_sqrt
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right lo _) hl.le)
          (by linarith) (by linarith) (mul_nonneg hl.le (by linarith))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right hi _) hl.le)
          (by linarith) (by linarith) (mul_nonneg hl.le (by linarith))
  · apply clock_exists
    · unfold polarSpeed;fun_prop
    · norm_num
    · intro x
      have m : (Real.cos x)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.sin x)]
      unfold polarSpeed
      constructor
      · apply Real.le_sqrt_of_sq_le; nlinarith [mul_nonneg (mul_nonneg hl.le (sq_nonneg a)) (sq_nonneg (Real.cos x))]
      · exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (mul_nonneg hl.le (sq_nonneg a)) (sub_nonneg.mpr m)])

theorem rootFactor {l M a rm rp rc : ℝ} (mr : rm<rp) (pc : rp<rc)
    (m : delta l M a rm=0) (p : delta l M a rp=0) (c : delta l M a rc=0) (r : ℝ) :
    delta l M a r=l*(r-rm)*(r-rp)*(rc-r)*(r+rm+rp+rc) := by
  obtain ⟨ha,hm,hv⟩:=vieta_of_three_horizons mr pc m p c
  unfold delta
  linear_combination ha-r*hm+r^2*hv

theorem radial_angle_ode {l M a rm rp rc m K t : ℝ} (hl : 0<l) (rm0 : 0≤rm)
    (mr : rm<rp) (pc : rp<rc) (m0 : delta l M a rm=0) (p0 : delta l M a rp=0) (c0 : delta l M a rc=0)
    (C : Clock (angleSpeed l rm rp rc) m K) (ht : t∈Ioo (C.time 0) (C.time Real.pi)) :
    let θ:=C.time.symm t
    let r:=angleR rp rc θ
    rp<r ∧ r<rc ∧ HasDerivAt (fun x=>angleR rp rc (C.time.symm x)) (dr l M a r) t := by
  intro θ r
  have th0 : 0<θ := by simpa [θ] using C.time.symm.strictMono ht.1
  have th1 : θ<Real.pi := by simpa [θ] using C.time.symm.strictMono ht.2
  have s:=Real.sin_pos_of_pos_of_lt_pi th0 th1
  have cr : Real.cos θ < 1 := by
    simpa using Real.strictAntiOn_cos
      (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) ⟨th0.le,th1.le⟩ th0
  have cl : -1<Real.cos θ := by
    simpa using Real.strictAntiOn_cos
      ⟨th0.le,th1.le⟩ (show Real.pi∈Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) th1
  have rr : rp<r ∧ r<rc := by
    dsimp only [r,angleR]
    constructor <;> nlinarith [mul_pos (sub_pos.mpr pc) (sub_pos.mpr cr),
      mul_pos (sub_pos.mpr pc) (show 0<1+Real.cos θ by linarith)]
  have v := C.inverseDerivative t
  have der : HasDerivAt (angleR rp rc) ((rc-rp)*Real.sin θ/2) θ := by
    unfold angleR
    simpa only [mul_neg,neg_neg] using ((((Real.hasDerivAt_cos θ).const_mul (rc-rp)).const_sub (rp+rc)).div_const 2)
  refine ⟨rr.1,rr.2,(der.comp t v).congr_deriv ?_⟩
  change ((rc-rp)*Real.sin θ/2)*angleSpeed l rm rp rc θ=Real.sqrt (delta l M a r)
  have rpP:=rm0.trans_lt mr; have rcP:=rpP.trans pc;have rP:=rpP.trans rr.1
  have rad : 0≤l*(r-rm)*(r+rm+rp+rc) := mul_nonneg (mul_nonneg hl.le (by linarith [rr.1])) (by positivity)
  have sq : (angleSpeed l rm rp rc θ)^2=l*(r-rm)*(r+rm+rp+rc) := Real.sq_sqrt rad
  have s2 : ((rc-rp)*Real.sin θ/2)^2=(r-rp)*(rc-r) := by
    dsimp only [r,angleR]
    linear_combination (rc-rp)^2/4*(Real.sin_sq_add_cos_sq θ)
  have factor:=rootFactor mr pc m0 p0 c0 r
  have left0 : 0≤(rc-rp)*Real.sin θ/2*angleSpeed l rm rp rc θ :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rw [←Real.sqrt_sq left0,mul_pow,s2,sq,factor]
  congr 1;ring

theorem polar_angle_ode {l a m K t : ℝ} (C : Clock (polarSpeed l a) m K)
    (ht : t∈Ioo (C.time 0) (C.time Real.pi)) :
    let θ:=C.time.symm t
    let u:=Real.cos θ
    u^2<1 ∧ HasDerivAt (fun x=>Real.cos (C.time.symm x)) (-(v u*w l a u)) t := by
  intro θ u
  have th0 : 0<θ := by simpa [θ] using C.time.symm.strictMono ht.1
  have th1 : θ<Real.pi := by simpa [θ] using C.time.symm.strictMono ht.2
  have s:=Real.sin_pos_of_pos_of_lt_pi th0 th1
  have trig:=Real.sin_sq_add_cos_sq θ
  have v0 : v u=Real.sin θ := by
    unfold v
    rw [show 1-u^2=(Real.sin θ)^2 from by dsimp [u];linarith,Real.sqrt_sq s.le]
  refine ⟨by dsimp [u];nlinarith [sq_pos_of_pos s],?_⟩
  apply ((Real.hasDerivAt_cos θ).comp t (C.inverseDerivative t)).congr_deriv
  change -(Real.sin θ)*polarSpeed l a θ= -(v u*w l a u)
  rw [v0,neg_mul]
  rfl

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
