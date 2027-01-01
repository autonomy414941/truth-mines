/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets

/-! # Actual regular constraint at finite Hölder regularity

The same pointwise expressions as the smooth regular trial fields define
a genuine finite-regularity field. Smooth cosine polynomial Fejér
approximants preserve the four reflection symmetries. Taking pointwise
limits of the true derivative jets transfers the already proved smooth
boundary and corner identities, without assuming density in the Hölder
norm.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The actual finite even periodic B1 trial fields. No extra differentiability
of these Hölder functions is included in the type. -/
structure FiniteRegularTrialFields (m : ℕ) (α : ℝ≥0) where
  r : EvenPeriodic2 (m+2) α
  a : EvenPeriodic2 (m+2) α
  b : EvenPeriodic2 (m+2) α
  W : EvenPeriodic2 (m+2) α

namespace FiniteRegularTrialFields

variable {m : ℕ} {α : ℝ≥0} (F : FiniteRegularTrialFields m α)

def H (p : OrbitPlane) : ℝ := Real.sin p.1*Real.exp (F.r p)
def rho (p : OrbitPlane) : ℝ := Real.sin p.2*F.H p
def axial (p : OrbitPlane) : ℝ := sineExp 1 F.a p
def lapse (p : OrbitPlane) : ℝ := sineExp 0 (fun q => F.r q-F.a q) p
def twist (J : ℝ) (p : OrbitPlane) : ℝ := referenceTwist J p+(Real.sin p.2)^4*F.W p
def Bx (p : OrbitPlane) : ℝ :=
  (1/2:ℝ)*Real.exp (-2*F.a p)*(Real.sin p.2)^2*orbD 0 F.W p
def By (J : ℝ) (p : OrbitPlane) : ℝ :=
  (1/2:ℝ)*Real.exp (-2*F.a p)*Real.sin p.2*twistRegularPolar J F.W p

def logAxial (p : OrbitPlane) : ℝ := Real.log (F.axial p)
def routhianTargetLog (p : OrbitPlane) : ℝ := 2*F.logAxial p
def conformalLogField (p : OrbitPlane) : ℝ := F.logAxial p+F.b p

def constraintRe4 (μ J : ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹^2*orbD 0 (orbD 0 F.rho) p-orbD 1 (orbD 1 F.rho) p-
    2*μ⁻¹^2*orbD 0 F.rho p*(orbD 0 F.a p+orbD 0 F.b p)+
    2*orbD 1 F.rho p*(orbD 1 F.a p+orbD 1 F.b p)+
    2*F.rho p*(μ⁻¹^2*(orbD 0 F.a p)^2-(orbD 1 F.a p)^2)+
    2*F.H p*Real.cos p.2*(orbD 1 F.r p-2*orbD 1 F.a p)+
    2*F.rho p*(μ⁻¹^2*(F.Bx p)^2-(F.By J p)^2)

def constraintIm4 (μ J : ℝ) (p : OrbitPlane) : ℝ :=
  -2*μ⁻¹*(Real.sin p.2*orbD 0 (orbD 1 F.H) p-
    orbD 0 F.rho p*(orbD 1 F.a p+orbD 1 F.b p)-
    orbD 1 F.rho p*(orbD 0 F.a p+orbD 0 F.b p)+
    2*F.rho p*(orbD 0 F.a p*orbD 1 F.a p+F.Bx p*F.By J p)+
    2*F.H p*Real.cos p.2*orbD 0 F.a p)

def regularConstraint (μ J : ℝ) (p : OrbitPlane) : ℂ :=
  (F.constraintRe4 μ J p/4:ℝ)+Complex.I*(F.constraintIm4 μ J p/4:ℝ)

theorem field_contDiff_four (hm : 3≤m) (u : EvenPeriodic2 (m+2) α) :
    ContDiff ℝ 4 (u : OrbitPlane→ℝ) :=
  u.contDiff.of_le (by exact_mod_cast (show 4≤m+2 by omega))

theorem H_contDiff (hm : 3≤m) : ContDiff ℝ 4 F.H :=
  (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_exp.comp
    (field_contDiff_four hm F.r))

theorem rho_contDiff (hm : 3≤m) : ContDiff ℝ 4 F.rho :=
  (Real.contDiff_sin.comp contDiff_snd).mul (F.H_contDiff hm)

theorem axial_contDiff (hm : 3≤m) : ContDiff ℝ 4 F.axial := by
  change ContDiff ℝ 4 (fun p : OrbitPlane => Real.sin p.2 * Real.exp (F.a p))
  exact (Real.contDiff_sin.comp contDiff_snd).mul (Real.contDiff_exp.comp (field_contDiff_four hm F.a))

theorem axial_pos {p : OrbitPlane} (hp : p∈Exterior) : 0<F.axial p :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (Real.exp_pos _)

theorem twist_contDiff (hm : 3≤m) (J : ℝ) : ContDiff ℝ 4 (F.twist J) :=
  ((referenceTwist_smooth J).of_le (by simp)).add
    (((Real.contDiff_sin.comp contDiff_snd).pow 4).mul (field_contDiff_four hm F.W))

theorem logAxial_contDiffOn (hm : 3≤m) : ContDiffOn ℝ 4 F.logAxial Exterior :=
  (F.axial_contDiff hm).contDiffOn.log (fun _ hp => (F.axial_pos hp).ne')

theorem routhianTargetLog_contDiffOn (hm : 3≤m) : ContDiffOn ℝ 4 F.routhianTargetLog Exterior :=
  contDiffOn_const.mul (F.logAxial_contDiffOn hm)

theorem conformalLogField_contDiffOn (hm : 3≤m) : ContDiffOn ℝ 4 F.conformalLogField Exterior :=
  (F.logAxial_contDiffOn hm).add (field_contDiff_four hm F.b).contDiffOn

private theorem Bx_contDiff (hm : 3≤m) : ContDiff ℝ 2 F.Bx := by
  unfold Bx
  have hW : ContDiff ℝ 2 (orbD 0 F.W) := orbD_contDiff_succ (k:=2)
    ((field_contDiff_four hm F.W).of_le (by norm_num)) 0
  exact ((contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((field_contDiff_four hm F.a).of_le (by norm_num))))).mul
    ((Real.contDiff_sin.comp contDiff_snd).pow 2)).mul hW

private theorem By_contDiff (hm : 3≤m) (J : ℝ) : ContDiff ℝ 2 (F.By J) := by
  unfold By twistRegularPolar
  have hW : ContDiff ℝ 2 (orbD 1 F.W) := orbD_contDiff_succ (k:=2)
    ((field_contDiff_four hm F.W).of_le (by norm_num)) 1
  have hW' : ContDiff ℝ 2 (F.W : OrbitPlane→ℝ) := (field_contDiff_four hm F.W).of_le (by norm_num)
  exact ((contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((field_contDiff_four hm F.a).of_le (by norm_num))))).mul
    (Real.contDiff_sin.comp contDiff_snd)).mul
    ((contDiff_const.add ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).mul hW')).add
      ((Real.contDiff_sin.comp contDiff_snd).mul hW))

/-- The actual regularized expression is C² globally, including the poles. -/
theorem regularConstraint_contDiff (hm : 3≤m) (μ J : ℝ) :
    ContDiff ℝ 2 (F.regularConstraint μ J) := by
  have Hs : ContDiff ℝ 2 F.H := (F.H_contDiff hm).of_le (by norm_num)
  have ρs : ContDiff ℝ 2 F.rho := (F.rho_contDiff hm).of_le (by norm_num)
  have ρx' : ContDiff ℝ 3 (orbD 0 F.rho) := orbD_contDiff_succ (k:=3) (F.rho_contDiff hm) 0
  have ρy' : ContDiff ℝ 3 (orbD 1 F.rho) := orbD_contDiff_succ (k:=3) (F.rho_contDiff hm) 1
  have ρx : ContDiff ℝ 2 (orbD 0 F.rho) := ρx'.of_le (by norm_num)
  have ρy : ContDiff ℝ 2 (orbD 1 F.rho) := ρy'.of_le (by norm_num)
  have ρxx := orbD_contDiff_succ (k:=2) ρx' 0
  have ρyy := orbD_contDiff_succ (k:=2) ρy' 1
  have Hxy := orbD_contDiff_succ (k:=2) (orbD_contDiff_succ (k:=3) (F.H_contDiff hm) 1) 0
  have d (u : EvenPeriodic2 (m+2) α) (i : OrbitSlot) : ContDiff ℝ 2 (orbD i u) :=
    orbD_contDiff_succ (k:=2) ((field_contDiff_four hm u).of_le (by norm_num)) i
  have ax := d F.a 0
  have ay := d F.a 1
  have bx := d F.b 0
  have byy := d F.b 1
  have ry := d F.r 1
  have X := F.Bx_contDiff hm
  have Y := F.By_contDiff hm J
  have Re : ContDiff ℝ 2 (F.constraintRe4 μ J) := by
    unfold constraintRe4
    exact ((((((contDiff_const.mul ρxx).sub ρyy).sub
      ((contDiff_const.mul ρx).mul (ax.add bx))).add
      ((contDiff_const.mul ρy).mul (ay.add byy))).add
      ((contDiff_const.mul ρs).mul ((contDiff_const.mul (ax.pow 2)).sub (ay.pow 2)))).add
      (((contDiff_const.mul Hs).mul (Real.contDiff_cos.comp contDiff_snd)).mul
        (ry.sub (contDiff_const.mul ay)))).add
      ((contDiff_const.mul ρs).mul ((contDiff_const.mul (X.pow 2)).sub (Y.pow 2)))
  have Im : ContDiff ℝ 2 (F.constraintIm4 μ J) := by
    unfold constraintIm4
    exact contDiff_const.mul ((((((Real.contDiff_sin.comp contDiff_snd).mul Hxy).sub
      (ρx.mul (ay.add byy))).sub (ρy.mul (ax.add bx))).add
      ((contDiff_const.mul ρs).mul ((ax.mul ay).add (X.mul Y)))).add
      (((contDiff_const.mul Hs).mul (Real.contDiff_cos.comp contDiff_snd)).mul ax))
  unfold regularConstraint
  exact (Complex.ofRealCLM.contDiff.comp (Re.div_const _)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Im.div_const _)))

private theorem reflected_even {k : ℕ} (u : EvenPeriodic2 k α) : IsReflectedEven2D u := by
  intro x y
  refine ⟨u.even_x x y,?_,u.even_y x y,?_⟩
  · simpa only [sub_eq_add_neg,add_comm] using (u.period_x (-x) y).trans (u.even_x x y)
  · simpa only [sub_eq_add_neg,add_comm] using (u.period_y x (-y)).trans (u.even_y x y)

/-- The genuine smooth, reflected Fejér polynomial trial fields. -/
@[no_expose] def smoothApprox (hα : 0<α) (hα₁ : α≤1) (n : ℕ) : RegularTrialFields :=
  { r := fejerPolynomial hα hα₁ n F.r
    a := fejerPolynomial hα hα₁ n F.a
    b := fejerPolynomial hα hα₁ n F.b
    W := fejerPolynomial hα hα₁ n F.W
    r_smooth := (fejerPolynomial_mem hα hα₁ n F.r).contDiff.of_le (by simp)
    a_smooth := (fejerPolynomial_mem hα hα₁ n F.a).contDiff.of_le (by simp)
    b_smooth := (fejerPolynomial_mem hα hα₁ n F.b).contDiff.of_le (by simp)
    W_smooth := (fejerPolynomial_mem hα hα₁ n F.W).contDiff.of_le (by simp)
    r_reflected := reflected_even (fejerPolynomial hα hα₁ n F.r)
    a_reflected := reflected_even (fejerPolynomial hα hα₁ n F.a)
    b_reflected := reflected_even (fejerPolynomial hα hα₁ n F.b)
    W_reflected := reflected_even (fejerPolynomial hα hα₁ n F.W) }

theorem approx_r (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).r) F.r p :=
  fejer_orbitJetLimit hα hα₁ F.r p

theorem approx_a (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).a) F.a p :=
  fejer_orbitJetLimit hα hα₁ F.a p

theorem approx_b (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).b) F.b p :=
  fejer_orbitJetLimit hα hα₁ F.b p

theorem approx_W (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).W) F.W p :=
  fejer_orbitJetLimit hα hα₁ F.W p

theorem approx_H (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).H) F.H p :=
  (OrbitJetLimit.fixed (Real.contDiff_sin.comp contDiff_fst)).mul ((F.approx_r hα hα₁ p).exp)

theorem approx_rho (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).rho) F.rho p :=
  (OrbitJetLimit.fixed (Real.contDiff_sin.comp contDiff_snd)).mul (F.approx_H hα hα₁ p)

theorem approx_axial (hα : 0<α) (hα₁ : α≤1) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).axial) F.axial p :=
  (OrbitJetLimit.fixed (Real.contDiff_sin.comp contDiff_snd)).mul ((F.approx_a hα hα₁ p).exp)

theorem approx_twist (hα : 0<α) (hα₁ : α≤1) (J : ℝ) (p : OrbitPlane) :
    OrbitJetLimit (fun n => (F.smoothApprox hα hα₁ n).twist J) (F.twist J) p :=
  (OrbitJetLimit.fixed ((referenceTwist_smooth J).of_le (by simp))).add
    ((OrbitJetLimit.fixed ((Real.contDiff_sin.comp contDiff_snd).pow 4)).mul (F.approx_W hα hα₁ p))

/-- Transfer the actual regularized values by pointwise convergence of
all constituent derivative jets. -/
theorem approx_constraint (hα : 0<α) (hα₁ : α≤1) (μ J : ℝ) (p : OrbitPlane) :
    Tendsto (fun n => (F.smoothApprox hα hα₁ n).regularConstraint μ J p) atTop
      (𝓝 (F.regularConstraint μ J p)) := by
  let A := F.smoothApprox hα hα₁
  have r := F.approx_r hα hα₁ p
  have a := F.approx_a hα hα₁ p
  have b := F.approx_b hα hα₁ p
  have W := F.approx_W hα hα₁ p
  have H := F.approx_H hα hα₁ p
  have ρ := F.approx_rho hα hα₁ p
  have e : Tendsto (fun n => Real.exp (-2*(A n).a p)) atTop (𝓝 (Real.exp (-2*F.a p))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (a.value.const_mul (-2))
  have X : Tendsto (fun n => (A n).Bx p) atTop (𝓝 (F.Bx p)) := by
    exact ((e.const_mul (1/2:ℝ)).mul_const ((Real.sin p.2)^2)).mul (W.first 0)
  have polar : Tendsto (fun n => twistRegularPolar J (A n).W p) atTop
      (𝓝 (twistRegularPolar J F.W p)) :=
    (tendsto_const_nhds.add (W.value.const_mul (4*Real.cos p.2))).add
      ((W.first 1).const_mul (Real.sin p.2))
  have Y : Tendsto (fun n => (A n).By J p) atTop (𝓝 (F.By J p)) :=
    ((e.const_mul (1/2:ℝ)).mul_const (Real.sin p.2)).mul polar
  have Re : Tendsto (fun n => (A n).constraintRe4 μ J p) atTop (𝓝 (F.constraintRe4 μ J p)) := by
    exact (((((((ρ.second 0 0).const_mul (μ⁻¹^2)).sub (ρ.second 1 1)).sub
       (((ρ.first 0).const_mul (2*μ⁻¹^2)).mul ((a.first 0).add (b.first 0)))).add
       (((ρ.first 1).const_mul 2).mul ((a.first 1).add (b.first 1)))).add
       ((ρ.value.const_mul 2).mul ((((a.first 0).pow 2).const_mul (μ⁻¹^2)).sub ((a.first 1).pow 2)))).add
       (((H.value.const_mul 2).mul_const (Real.cos p.2)).mul
          ((r.first 1).sub ((a.first 1).const_mul 2)))).add
       ((ρ.value.const_mul 2).mul (((X.pow 2).const_mul (μ⁻¹^2)).sub (Y.pow 2)))
  have Im : Tendsto (fun n => (A n).constraintIm4 μ J p) atTop (𝓝 (F.constraintIm4 μ J p)) := by
    exact ((((((H.second 0 1).const_mul (Real.sin p.2)).sub
       ((ρ.first 0).mul ((a.first 1).add (b.first 1)))).sub
       ((ρ.first 1).mul ((a.first 0).add (b.first 0)))).add
       ((ρ.value.const_mul 2).mul (((a.first 0).mul (a.first 1)).add (X.mul Y)))).add
       (((H.value.const_mul 2).mul_const (Real.cos p.2)).mul (a.first 0))).const_mul (-2*μ⁻¹)
  have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp (Re.div_const 4)
  have hIm := Complex.continuous_ofReal.continuousAt.tendsto.comp (Im.div_const 4)
  exact hRe.add (hIm.const_mul Complex.I)

theorem regularConstraint_corner (hα : 0<α) (hα₁ : α≤1) (μ J : ℝ) {p : OrbitPlane}
    (hx : Real.sin p.1=0) (hy : Real.sin p.2=0) : F.regularConstraint μ J p=0 := by
  have ht := F.approx_constraint hα hα₁ μ J p
  have he (n : ℕ) := (F.smoothApprox hα hα₁ n).regularConstraint_corner μ J hx hy
  simp only [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem regularConstraint_re_boundary (hα : 0<α) (hα₁ : α≤1) (μ J : ℝ)
    {p : OrbitPlane} (hp : p∈closedOrbitRect2) (hn : p∉Exterior) :
    (F.regularConstraint μ J p).re=0 := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (F.approx_constraint hα hα₁ μ J p)
  have he (n : ℕ) := (F.smoothApprox hα hα₁ n).regularConstraint_re_boundary μ J hp hn
  simp only [Function.comp_def,he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end FiniteRegularTrialFields
end TruthMines.Results.KerrDeSitterUniqueness
