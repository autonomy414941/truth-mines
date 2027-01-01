/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPShell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Eikonal tube of the embedded (S^1\times S^2)

The normalized meridian and circle coordinates give an explicit retract
onto the section, including its azimuthal fixed axes.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

abbrev RE3 := Fin 3 → ℝ
abbrev RE2 := Fin 2 → ℝ

def ringRho34 (X : E4) : ℝ := Real.sqrt (X 2^2+X 3^2)
def ringRho2 (X : E4) : ℝ := Real.sqrt (X 0^2+X 1^2+(ringRho34 X-2)^2)
def ringRadius (X : E4) : ℝ := ringRho2 X-1
def ringShellDomain : Set E4 := {X | 1/2 < ringRho2 X ∧ ringRho2 X < 3/2}

def ringUnit3 (X : E4) : RE3 := ![X 0/ringRho2 X,X 1/ringRho2 X,(ringRho34 X-2)/ringRho2 X]
def ringUnit2 (X : E4) : RE2 := ![X 2/ringRho34 X,X 3/ringRho34 X]

def ringTube (R : ℝ) (n : RE3) (c : RE2) : E4 :=
  ![R*n 0,R*n 1,(2+R*n 2)*c 0,(2+R*n 2)*c 1]

def ringNormal (n : RE3) (c : RE2) : E4 := ![n 0,n 1,n 2*c 0,n 2*c 1]

lemma ringRho34_sq (X : E4) : ringRho34 X^2=X 2^2+X 3^2 := Real.sq_sqrt (by positivity)
lemma ringRho2_sq (X : E4) :
    ringRho2 X^2=X 0^2+X 1^2+(ringRho34 X-2)^2 := Real.sq_sqrt (by positivity)
lemma ringRho2_pos {X : E4} (hX : X∈ringShellDomain) : 0<ringRho2 X := lt_trans (by norm_num) hX.1
lemma ringRho34_pos {X : E4} (hX : X∈ringShellDomain) : 0<ringRho34 X := by
  have hpos := ringRho2_pos hX
  have h := hX.2
  have hq : 0≤ringRho34 X := Real.sqrt_nonneg _
  nlinarith [ringRho2_sq X,sq_nonneg (X 0),sq_nonneg (X 1),
    sq_nonneg (ringRho34 X), mul_pos hpos (sub_pos.mpr h)]

lemma ringUnit3_norm {X : E4} (hX : X∈ringShellDomain) :
    ringUnit3 X 0^2+ringUnit3 X 1^2+ringUnit3 X 2^2=1 := by
  simp [ringUnit3]
  field_simp [(ringRho2_pos hX).ne']
  linarith [ringRho2_sq X]

lemma ringUnit2_norm {X : E4} (hX : X∈ringShellDomain) :
    ringUnit2 X 0^2+ringUnit2 X 1^2=1 := by
  simp [ringUnit2]
  field_simp [(ringRho34_pos hX).ne']
  linarith [ringRho34_sq X]

lemma ringTube_reconstruct {X : E4} (hX : X∈ringShellDomain) :
    ringTube (ringRho2 X) (ringUnit3 X) (ringUnit2 X)=X := by
  ext i
  fin_cases i <;> simp [ringTube,ringUnit3,ringUnit2] <;>
    field_simp [(ringRho2_pos hX).ne',(ringRho34_pos hX).ne'] <;> ring

lemma ringTube_factor_pos {R : ℝ} {n : RE3}
    (hR : 0<R) (hR' : R<3/2) (hn : n 0^2+n 1^2+n 2^2=1) :
    0<2+R*n 2 := by
  have h : -1≤n 2 := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  nlinarith [mul_nonneg hR.le (show 0≤n 2+1 by linarith)]

lemma ringTube_rho34 {R : ℝ} {n : RE3} {c : RE2} (hR : 0<R) (hR' : R<3/2)
    (hn : n 0^2+n 1^2+n 2^2=1) (hc : c 0^2+c 1^2=1) :
    ringRho34 (ringTube R n c)=2+R*n 2 := by
  have h := ringTube_factor_pos hR hR' hn
  unfold ringRho34
  simp only [ringTube,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  rw [show ((2+R*n 2)*c 0)^2+((2+R*n 2)*c 1)^2=(2+R*n 2)^2 by
    linear_combination (2+R*n 2)^2*hc]
  exact Real.sqrt_sq h.le

lemma ringTube_rho2 {R : ℝ} {n : RE3} {c : RE2} (hR : 0<R) (hR' : R<3/2)
    (hn : n 0^2+n 1^2+n 2^2=1) (hc : c 0^2+c 1^2=1) :
    ringRho2 (ringTube R n c)=R := by
  unfold ringRho2
  rw [ringTube_rho34 hR hR' hn hc]
  simp only [ringTube,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  rw [show (R*n 0)^2+(R*n 1)^2+(2+R*n 2-2)^2=R^2 by linear_combination R^2*hn]
  exact Real.sqrt_sq hR.le

lemma ringTube_units {R : ℝ} {n : RE3} {c : RE2} (hR : 0<R) (hR' : R<3/2)
    (hn : n 0^2+n 1^2+n 2^2=1) (hc : c 0^2+c 1^2=1) :
    ringUnit3 (ringTube R n c)=n ∧ ringUnit2 (ringTube R n c)=c := by
  constructor
  · ext i
    unfold ringUnit3
    rw [ringTube_rho34 hR hR' hn hc,ringTube_rho2 hR hR' hn hc]
    fin_cases i <;> simp [ringTube] <;> field_simp [hR.ne'] <;> ring
  · ext i
    unfold ringUnit2
    rw [ringTube_rho34 hR hR' hn hc]
    fin_cases i <;> simp [ringTube] <;> field_simp [(ringTube_factor_pos hR hR' hn).ne']

lemma ringTube_add (R t : ℝ) (n : RE3) (c : RE2) :
    ringTube R n c+t • ringNormal n c=ringTube (R+t) n c := by
  ext i
  fin_cases i <;> simp [ringTube,ringNormal] <;> ring

lemma ringRho34_cont : Continuous ringRho34 := by unfold ringRho34; fun_prop
lemma ringRho2_cont : Continuous ringRho2 := by
  unfold ringRho2
  exact Real.continuous_sqrt.comp (((by fun_prop : Continuous (fun X:E4=>X 0^2)).add
    (by fun_prop : Continuous (fun X:E4=>X 1^2))).add ((ringRho34_cont.sub continuous_const).pow 2))
lemma ringShell_open : IsOpen ringShellDomain :=
  (isOpen_lt continuous_const ringRho2_cont).inter (isOpen_lt ringRho2_cont continuous_const)

lemma ringRho34_smooth : ContDiffOn ℝ ∞ ringRho34 ringShellDomain := by
  unfold ringRho34
  apply ContDiffOn.sqrt (by fun_prop)
  intro X hX h
  have hp := ringRho34_pos hX
  simp [ringRho34,h] at hp

lemma ringRadius_smooth : ContDiffOn ℝ ∞ ringRadius ringShellDomain := by
  unfold ringRadius ringRho2
  apply ContDiffOn.sub _ contDiffOn_const
  apply ContDiffOn.sqrt
    (((by fun_prop : ContDiffOn ℝ ∞ (fun X:E4=>X 0^2) ringShellDomain).add
      (by fun_prop : ContDiffOn ℝ ∞ (fun X:E4=>X 1^2) ringShellDomain)).add
      ((ringRho34_smooth.sub contDiffOn_const).pow 2))
  intro X hX h
  have hp := ringRho2_pos hX
  simp [ringRho2,h] at hp

lemma ringRadius_partial {X : E4} (hX : X∈ringShellDomain) (i : I4) :
    D4 i ringRadius X=ringNormal (ringUnit3 X) (ringUnit2 X) i := by
  have hp := ringRho34_pos hX
  have hr := ringRho2_pos hX
  have h1 : X 2^2+X 3^2≠0 := by rw [← ringRho34_sq]; exact pow_ne_zero _ hp.ne'
  have h2 : X 0^2+X 1^2+(ringRho34 X-2)^2≠0 := by rw [← ringRho2_sq]; exact pow_ne_zero _ hr.ne'
  have d (i : I4) := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I4=>ℝ) i X
  have p := (((d 2).pow 2).add ((d 3).pow 2)).sqrt h1
  have h := ((((d 0).pow 2).add ((d 1).pow 2)).add ((p.sub_const 2).pow 2)).sqrt h2
  have h' := h.sub_const 1
  change HasFDerivAt ringRadius _ X at h'
  unfold D4 Coordinate.partialAlong
  rw [h'.fderiv]
  fin_cases i <;> norm_num [ringNormal,ringUnit3,ringUnit2,e4,Pi.single_apply,ringRho34,ringRho2,
    ContinuousLinearMap.comp_apply,smul_eq_mul] <;>
    field_simp [hp.ne',hr.ne'] <;> ring

lemma ringGrad_unit {X : E4} (hX : X∈ringShellDomain) :
    dot4 (fun a => D4 a ringRadius X) (fun a => D4 a ringRadius X)=1 := by
  simp_rw [ringRadius_partial hX]
  let n := ringUnit3 X
  let c := ringUnit2 X
  have hn := ringUnit3_norm hX
  have hc := ringUnit2_norm hX
  change dot4 (ringNormal n c) (ringNormal n c)=1
  simp only [dot4,Fin.sum_univ_four,ringNormal,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Fin.isValue]
  linear_combination hn+(ringUnit3 X 2)^2*hc

lemma ringSection_eq :
    {X ∈ ringShellDomain | ringRadius X=0} =
      (fun p : RE3 × RE2 => ringTube 1 p.1 p.2) ''
      ({n : RE3 | n 0^2+n 1^2+n 2^2=1} ×ˢ {c : RE2 | c 0^2+c 1^2=1}) := by
  ext X
  constructor
  · rintro ⟨hX,hr⟩
    have hρ : ringRho2 X=1 := sub_eq_zero.mp hr
    refine ⟨(ringUnit3 X,ringUnit2 X),⟨ringUnit3_norm hX,ringUnit2_norm hX⟩,?_⟩
    change ringTube 1 (ringUnit3 X) (ringUnit2 X)=X
    rw [← hρ,ringTube_reconstruct hX]
  · rintro ⟨⟨n,c⟩,⟨hn,hc⟩,rfl⟩
    have he := ringTube_rho2 (R:=1) (by norm_num) (by norm_num) hn hc
    exact ⟨⟨by linarith,by linarith⟩,sub_eq_zero.mpr he⟩

lemma ringUnitSphere_image (d : ℕ) :
    {X : Fin d→ℝ | ∑ i, X i^2=1} =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d=>ℝ)
  have hnorm (Y : EuclideanSpace ℝ (Fin d)) : ∑ i, (L Y i)^2=‖Y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  ext X
  constructor
  · intro hX
    refine ⟨L.symm X,?_ ,L.apply_symm_apply _⟩
    rw [Metric.mem_sphere,dist_zero_right]
    have h := hnorm (L.symm X)
    rw [L.apply_symm_apply] at h
    change ∑ i, X i^2=1 at hX
    nlinarith [norm_nonneg (L.symm X)]
  · rintro ⟨Y,hY,rfl⟩
    change ∑ i, (L Y i)^2=1
    rw [hnorm]
    have h : ‖Y‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hY
    rw [h,one_pow]

lemma ringUnitSphere_compact (d : ℕ) : IsCompact {X : Fin d→ℝ | ∑ i, X i^2=1} := by
  rw [ringUnitSphere_image]
  exact (isCompact_sphere _ _).image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d=>ℝ)).continuous

lemma ringUnitSphere_connected (d : ℕ) (hd : 1<d) :
    IsConnected {X : Fin d→ℝ | ∑ i, X i^2=1} := by
  rw [ringUnitSphere_image]
  have hdim : 1<Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa using hd
  exact (isConnected_sphere hdim (0:EuclideanSpace ℝ (Fin d)) (by norm_num:(0:ℝ)≤1)).image _
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d=>ℝ)).continuous.continuousOn

lemma ringSection_compact : IsCompact {X ∈ ringShellDomain | ringRadius X=0} := by
  rw [ringSection_eq]
  have h₁ : IsCompact {n : RE3 | n 0^2+n 1^2+n 2^2=1} := by
    simpa [Fin.sum_univ_three] using ringUnitSphere_compact 3
  have h₂ : IsCompact {c : RE2 | c 0^2+c 1^2=1} := by
    simpa [Fin.sum_univ_two] using ringUnitSphere_compact 2
  exact (h₁.prod h₂).image (by unfold ringTube; fun_prop)

lemma ringSection_connected : IsConnected {X ∈ ringShellDomain | ringRadius X=0} := by
  rw [ringSection_eq]
  have h₁ : IsConnected {n : RE3 | n 0^2+n 1^2+n 2^2=1} := by
    simpa [Fin.sum_univ_three] using ringUnitSphere_connected 3 (by norm_num)
  have h₂ : IsConnected {c : RE2 | c 0^2+c 1^2=1} := by
    simpa [Fin.sum_univ_two] using ringUnitSphere_connected 2 (by norm_num)
  exact (h₁.prod h₂).image _ (by unfold ringTube; fun_prop)

def ringRot (free : Bool) (θ : ℝ) (X : E4) : E4 :=
  if free then ![X 0,X 1,Real.cos θ*X 2-Real.sin θ*X 3,Real.sin θ*X 2+Real.cos θ*X 3]
  else ![Real.cos θ*X 0-Real.sin θ*X 1,Real.sin θ*X 0+Real.cos θ*X 1,X 2,X 3]

lemma ringRot_rho2 (free : Bool) (θ : ℝ) (X : E4) : ringRho2 (ringRot free θ X)=ringRho2 X := by
  cases free
  · unfold ringRho2 ringRho34
    congr 1
    simp only [ringRot,Bool.false_eq_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Fin.isValue]
    linear_combination (X 0^2+X 1^2)*Real.cos_sq_add_sin_sq θ
  · have hp : ringRho34 (ringRot true θ X)=ringRho34 X := by
      unfold ringRho34
      congr 1
      simp only [ringRot,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
      linear_combination (X 2^2+X 3^2)*Real.cos_sq_add_sin_sq θ
    unfold ringRho2
    rw [hp]
    rfl

lemma ringRot_smooth (free : Bool) : ContDiff ℝ ∞ (fun p : ℝ × E4 => ringRot free p.1 p.2) := by
  cases free <;> unfold ringRot <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply contDiff_pi.2 <;> intro i <;> fin_cases i <;> simp <;> fun_prop

def ringShell (free : Bool) : HorizonShell4 where
  U_shell := ringShellDomain
  r₀ := 1/2
  r_fn := ringRadius
  rotFlow := ringRot free
  isOpen_shell := ringShell_open
  rad_pos := by norm_num
  smooth_r := ringRadius_smooth
  r_bounds := fun X hX => abs_lt.mpr ⟨by unfold ringRadius; linarith [hX.1],by unfold ringRadius; linarith [hX.2]⟩
  eikonal := fun _ hX => ringGrad_unit hX
  ray_mem := by
    intro q hq hq0 r hr
    have hρ : ringRho2 q=1 := sub_eq_zero.mp hq0
    have hn := ringUnit3_norm hq
    have hc := ringUnit2_norm hq
    have he : q+r • (fun a => D4 a ringRadius q)=ringTube (1+r) (ringUnit3 q) (ringUnit2 q) := by
      simp_rw [ringRadius_partial hq]
      rw [← ringTube_add,← hρ,ringTube_reconstruct hq]
    rw [he]
    have hb := abs_lt.mp hr
    have hR := ringTube_rho2 (R:=1+r) (by linarith [hb.1]) (by linarith [hb.2]) hn hc
    exact ⟨by linarith,by linarith⟩
  ray_r_fn := by
    intro q hq hq0 r hr
    have hρ : ringRho2 q=1 := sub_eq_zero.mp hq0
    have hn := ringUnit3_norm hq
    have hc := ringUnit2_norm hq
    have he : q+r • (fun a => D4 a ringRadius q)=ringTube (1+r) (ringUnit3 q) (ringUnit2 q) := by
      simp_rw [ringRadius_partial hq]
      rw [← ringTube_add,← hρ,ringTube_reconstruct hq]
    have hb := abs_lt.mp hr
    rw [he,ringRadius,ringTube_rho2 (by linarith [hb.1]) (by linarith [hb.2]) hn hc]
    ring
  retract_eq := by
    intro X hX
    have hn := ringUnit3_norm hX
    have hc := ringUnit2_norm hX
    let q := ringTube 1 (ringUnit3 X) (ringUnit2 X)
    have he : X-ringRadius X • (fun a=>D4 a ringRadius X)=q := by
      simp_rw [ringRadius_partial hX]
      change X-ringRadius X • ringNormal (ringUnit3 X) (ringUnit2 X)=q
      rw [sub_eq_add_neg,← neg_smul]
      calc
        _ = ringTube (ringRho2 X) (ringUnit3 X) (ringUnit2 X)+
           (-ringRadius X) • ringNormal (ringUnit3 X) (ringUnit2 X) := by rw [ringTube_reconstruct hX]
        _ = q := by rw [ringTube_add]; unfold q ringRadius; congr 1; ring
    rw [he]
    have hρ : ringRho2 q=1 := ringTube_rho2 (by norm_num) (by norm_num) hn hc
    have hq : q∈ringShellDomain := ⟨by linarith,by linarith⟩
    refine ⟨hq,sub_eq_zero.mpr hρ,?_⟩
    simp_rw [ringRadius_partial hq]
    have hu := ringTube_units (R:=1) (by norm_num) (by norm_num) hn hc
    rw [hu.1,hu.2]
    unfold q
    rw [ringTube_add,show 1+ringRadius X=ringRho2 X by unfold ringRadius; ring,ringTube_reconstruct hX]
  compact_section := ringSection_compact
  connected_section := ringSection_connected
  smooth_rot := (ringRot_smooth free).contDiffOn
  rot_mapsTo := by intro θ X hX; change 1/2<ringRho2 (ringRot free θ X) ∧ _; rwa [ringRot_rho2]
  rot_zero := by intro X _; cases free <;> ext i <;> fin_cases i <;> simp [ringRot]
  rot_add := by intro θ φ X _; cases free <;> ext i <;> fin_cases i <;> simp [ringRot,Real.sin_add,Real.cos_add] <;> ring
  rot_period := by intro X _; cases free <;> ext i <;> fin_cases i <;> simp [ringRot,Real.cos_two_pi,Real.sin_two_pi]
  rot_effective := by
    intro θ hθ
    let q : E4 := ![1,0,2,0]
    have hρ : ringRho2 q=1 := by norm_num [q,ringRho2,ringRho34,show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    refine ⟨q,⟨by linarith,by linarith⟩,sub_eq_zero.mpr hρ,?_⟩
    intro he
    have hcos : Real.cos θ=1 := by
      cases free
      · simpa [q,ringRot] using congrFun he 0
      · have ht := congrFun he 2
        simp [q,ringRot] at ht
        linarith
    have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1,Real.pi_pos]) hθ.2).1 hcos
    exact hθ.1.ne' h0
  rot_preserves_r := by intro θ X _; simp [ringRadius,ringRot_rho2]

lemma ringAzimuth_flow (θ : ℝ) : (ringShell false).rotFlow5 θ=ringAzimuthFlow θ := by
  funext x; ext i; fin_cases i <;> rfl

lemma ringCircle_flow (θ : ℝ) : (ringShell true).rotFlow5 θ=ringCircleFlow θ := by
  funext x; ext i; fin_cases i <;> rfl

lemma ringRotGen (free : Bool) (X : E4) :
    (ringShell free).rotGen X =
      if free then ![0,0,-X 3,X 2] else ![-X 1,X 0,0,0] := by
  cases free <;> ext i <;> fin_cases i <;>
    simp [HorizonShell4.rotGen,ringShell,ringRot,Real.deriv_cos,Real.deriv_sin,
      deriv_const_mul_field,deriv_mul_const_field,deriv_sub,deriv_add]

lemma ringAzimuth_axis :
    ∃ X∈(ringShell false).crossSection,(ringShell false).rotGen X=0 := by
  let X : E4 := ![0,0,3,0]
  have h : ringRho2 X=1 := by norm_num [X,ringRho2,ringRho34,show Real.sqrt (9:ℝ)=3 by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  refine ⟨X,⟨⟨by linarith,by linarith⟩,sub_eq_zero.mpr h⟩,?_⟩
  rw [ringRotGen]
  ext i
  fin_cases i <;> simp [X]

lemma ringCircle_free {X : E4} (hX : X∈(ringShell true).crossSection) :
    (ringShell true).rotGen X≠0 := by
  intro he
  rw [ringRotGen] at he
  have ha := congrFun he 2
  have hb := congrFun he 3
  simp at ha hb
  have hpos := ringRho34_pos hX.1
  simp [ringRho34,ha,hb] at hpos

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
