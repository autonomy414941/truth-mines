/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraint
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge

/-! # Finite Hölder Noether identity and corner compatibility

The actual smooth Routhian quadratic differential agrees with the literal
regularized constraint. This equality transfers to finite Hölder trial
fields using the pointwise first and second jet limits. The existing
finite-order Routhian Noether identity then applies directly, without
approximating any residual equation or assuming smooth density in the
Hölder norm.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff NNReal BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.FiniteRegularTrialFields

variable {m : ℕ} {α : ℝ≥0} (F : FiniteRegularTrialFields m α)

private theorem dz_limit {u : ℕ→OrbitPlane→ℝ} {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (μ : ℝ) (h : ∀ i, Tendsto (fun n => orbD i (u n) p) atTop (𝓝 (orbD i f p))) :
    Tendsto (fun n => dzConformal μ (fun q => (u n q:ℂ)) p) atTop
      (𝓝 (dzConformal μ (fun q => (f q:ℂ)) p)) := by
  simp_rw [dzConformal_ofReal]
  have hX := Complex.continuous_ofReal.continuousAt.tendsto.comp (h 0)
  have hY := Complex.continuous_ofReal.continuousAt.tendsto.comp (h 1)
  exact ((hX.const_mul (μ⁻¹:ℂ)).sub (hY.const_mul Complex.I)).const_mul (1/2:ℂ)

private theorem dzdz_limit {u : ℕ→OrbitPlane→ℝ} {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (μ : ℝ) (h : OrbitJetLimit u f p) :
    Tendsto (fun n => dzConformal μ (dzConformal μ (fun q => (u n q:ℂ))) p) atTop
      (𝓝 (dzConformal μ (dzConformal μ (fun q => (f q:ℂ))) p)) := by
  have e (n : ℕ) := dz_dz_ofReal_eq μ (h.regular n).contDiffAt (p:=p)
  simp_rw [e]
  rw [dz_dz_ofReal_eq μ h.limit_regular.contDiffAt]
  have hR := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((h.second 0 0).const_mul (μ⁻¹^2)).sub (h.second 1 1))
  have hI := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((h.second 0 1).const_mul μ⁻¹)
  exact (hR.sub (hI.const_mul (2*Complex.I))).const_mul (1/4:ℂ)

private theorem orbD_const_mul_at (c : ℝ) {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (i : OrbitSlot) :
    orbD i (fun z => c*f z) p=c*orbD i f p := by
  change fderiv ℝ (fun z => c*f z) p (planarBasis i)=_
  rw [hf.hasFDerivAt.const_mul c |>.fderiv]
  rfl

/-- Literal equality to the true Routhian quadratic differential,
now on finite Hölder fields. -/
theorem regularConstraint_eq_routhian (hα : 0<α) (hα₁ : α≤1) (μ J : ℝ)
    {p : OrbitPlane} (hp : p∈Exterior) :
    F.regularConstraint μ J p =
      routhianQuadraticDiffQ μ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p := by
  let A := F.smoothApprox hα hα₁
  have ρ := F.approx_rho hα hα₁ p
  have ax := F.approx_axial hα hα₁ p
  have b := F.approx_b hα hα₁ p
  have Y := F.approx_twist hα hα₁ J p
  have hn (n : ℕ) : (A n).axial p ≠ 0 := ((A n).axial_pos hp).ne'
  have hn0 : F.axial p ≠ 0 := (F.axial_pos hp).ne'
  have logD (n : ℕ) : DifferentiableAt ℝ (A n).logAxial p :=
    ((ax.regular n).differentiable (by norm_num) p).log (hn n)
  have logD0 : DifferentiableAt ℝ F.logAxial p :=
    (ax.limit_regular.differentiable (by norm_num) p).log hn0
  have lv : Tendsto (fun n => (A n).logAxial p) atTop (𝓝 (F.logAxial p)) :=
    (Real.continuousAt_log hn0).tendsto.comp ax.value
  have ld (i : OrbitSlot) :
      Tendsto (fun n => orbD i (A n).logAxial p) atTop (𝓝 (orbD i F.logAxial p)) := by
    have e (n : ℕ) : orbD i (A n).logAxial p = orbD i (A n).axial p/(A n).axial p :=
      orbD_log_at ((ax.regular n).differentiable (by norm_num) p) (hn n) i
    simp_rw [e]
    rw [show orbD i F.logAxial p=orbD i F.axial p/F.axial p from
      orbD_log_at (ax.limit_regular.differentiable (by norm_num) p) hn0 i]
    exact (ax.first i).div ax.value hn0
  have ud (i : OrbitSlot) :
      Tendsto (fun n => orbD i (A n).routhianTargetLog p) atTop
        (𝓝 (orbD i F.routhianTargetLog p)) := by
    have e (n : ℕ) : orbD i (A n).routhianTargetLog p=2*orbD i (A n).logAxial p :=
      orbD_const_mul_at 2 (logD n) i
    simp_rw [e]
    rw [show orbD i F.routhianTargetLog p=2*orbD i F.logAxial p from
      orbD_const_mul_at 2 logD0 i]
    exact (ld i).const_mul 2
  have kd (i : OrbitSlot) :
      Tendsto (fun n => orbD i (A n).conformalLogField p) atTop
        (𝓝 (orbD i F.conformalLogField p)) := by
    have e (n : ℕ) : orbD i (A n).conformalLogField p=
        orbD i (A n).logAxial p+orbD i (A n).b p := by
      exact orbD_add_at (logD n) ((b.regular n).differentiable (by norm_num) p) i
    simp_rw [e]
    rw [show orbD i F.conformalLogField p=orbD i F.logAxial p+orbD i F.b p from
      orbD_add_at logD0 (b.limit_regular.differentiable (by norm_num) p) i]
    exact (ld i).add (b.first i)
  have uv : Tendsto (fun n => (A n).routhianTargetLog p) atTop (𝓝 (F.routhianTargetLog p)) :=
    lv.const_mul 2
  have ex := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp (uv.const_mul (-2)))
  have ρv := Complex.continuous_ofReal.continuousAt.tendsto.comp ρ.value
  have dzρ := dz_limit μ ρ.first
  have dzk := dz_limit μ kd
  have dzu := dz_limit μ ud
  have dzY := dz_limit μ Y.first
  have ddρ := dzdz_limit μ ρ
  have hQ : Tendsto (fun n => routhianQuadraticDiffQ μ (A n).rho
      (A n).conformalLogField (A n).routhianTargetLog ((A n).twist J) p) atTop
      (𝓝 (routhianQuadraticDiffQ μ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p)) := by
    have ex' : Tendsto (fun n => (Real.exp (-(2*(A n).routhianTargetLog p)):ℂ)) atTop
        (𝓝 (Real.exp (-(2*F.routhianTargetLog p)):ℂ)) := by
      simpa only [neg_mul,Function.comp_def] using ex
    exact (ddρ.sub ((dzρ.const_mul 2).mul dzk)).add
      ((ρv.const_mul (1/2:ℂ)).mul ((dzu.pow 2).add (ex'.mul (dzY.pow 2))))
  have he (n : ℕ) := (A n).regularConstraint_eq_routhian μ J hp
  have hC := F.approx_constraint hα hα₁ μ J p
  change Tendsto (fun n => (A n).regularConstraint μ J p) atTop (𝓝 (F.regularConstraint μ J p)) at hC
  simp_rw [he] at hC
  exact tendsto_nhds_unique hC hQ

/-- The actual forcing expression in Proposition 3.2. -/
def constraintForcing (μ : ℝ) (E G : OrbitPlane→ℝ) (p : OrbitPlane) : ℂ :=
  (F.rho p:ℂ)*dzConformal μ (fun q => (F.logAxial q:ℂ)) p*(E p:ℂ) -
    (1/2:ℂ)*dzConformal μ (fun q => (F.rho q:ℂ)) p*(G p:ℂ)

/-- The off-shell Noether compatibility equation for the finite trial fields.
The existing general C³/C² identity supplies the differentiability step. -/
theorem dbar_regularConstraint_eq_forcing (hm : 3≤m) (hα : 0<α) (hα₁ : α≤1)
    {μ Λ J : ℝ} (hμ : μ≠0)
    {E G : OrbitPlane→ℝ}
    (hR : ∀ p∈Exterior,routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p=0)
    (hY : ∀ p∈Exterior,routhianELY μ F.rho F.routhianTargetLog (F.twist J) p=0)
    (hE : ∀ p∈Exterior,routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog
      (F.twist J) p=F.rho p*E p)
    (hG : ∀ p∈Exterior,routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog
      (F.twist J) p=G p)
    {p : OrbitPlane} (hp : p∈Exterior) :
    dbarConformal μ (F.regularConstraint μ J) p = F.constraintForcing μ E G p := by
  have ho : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have Q : F.regularConstraint μ J =ᶠ[𝓝 p]
      routhianQuadraticDiffQ μ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) :=
    Filter.eventually_of_mem (ho.mem_nhds hp) (fun _ hq => F.regularConstraint_eq_routhian hα hα₁ μ J hq)
  rw [dbarConformal_congr Q,dbar_routhianQuadraticDiffQ_noether_identity
    (Λ:=Λ) hμ ho hp ((F.rho_contDiff hm).of_le (by norm_num)).contDiffOn
    ((F.conformalLogField_contDiffOn hm).of_le (by norm_num))
    ((F.routhianTargetLog_contDiffOn hm).of_le (by norm_num))
    (((F.twist_contDiff hm J).of_le (by norm_num)).contDiffOn)]
  have z : (fun q => (routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog q:ℂ))
      =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hp] with q hq
    simp [hR q hq]
  have zD : dzConformal μ (fun q => (routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog q:ℂ)) p=0 := by
    rw [dzConformal_congr z,dzConformal_const]
  have target : (fun q => (F.routhianTargetLog q:ℂ))=fun q => 2*(F.logAxial q:ℂ) := by
    funext q
    unfold routhianTargetLog
    push_cast
    rfl
  rw [zD,hR p hp,hY p hp,hE p hp,hG p hp,target]
  have D : dzConformal μ (fun q => 2*(F.logAxial q:ℂ)) p =
      2*dzConformal μ (fun q => (F.logAxial q:ℂ)) p :=
    dzConformal_const_mul μ 2 (ComplexDiffAt.ofReal
      (((F.logAxial_contDiffOn hm).contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num)))
  rw [D]
  unfold constraintForcing
  push_cast
  ring

open RegularTrialFields (cornerPoint cornerPoint_mem cornerPoint_sines cornerPotential cornerPotential_smooth)

/-- Evaluation of the finite corrected holomorphic constraint at the four
corners eliminates the three forcing parameters. -/
theorem corner_compatibility (hm : 3≤m) (hα : 0<α) (hα₁ : α≤1)
    {μ J : ℝ} (hμ : 0<μ)
    {f : Fin 3→OrbitPlane→ℝ} (fs : ∀ i,ContDiff ℝ ∞ (f i))
    (f0 : ∀ i,f i (cornerPoint 0)=0)
    (fk : ∀ i j : Fin 3,f i (cornerPoint j.succ)=(if i=j then 1 else 0))
    (β : Fin 3→ℝ)
    (hf : ∀ p∈Exterior,dbarConformal μ (F.regularConstraint μ J) p=
      dbarConformal μ (fun q => Complex.I*(cornerPotential f β q:ℂ)) p) :
    (∀ i,β i=0) ∧ ∀ p∈closedOrbitRect2,F.regularConstraint μ J p=0 := by
  let w := fun q => F.regularConstraint μ J q-Complex.I*(cornerPotential f β q:ℂ)
  have Cs := F.regularConstraint_contDiff hm μ J
  have Ps : ContDiff ℝ 2 (fun q => Complex.I*(cornerPotential f β q:ℂ)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cornerPotential_smooth fs β))).of_le (by simp)
  have ws : ContDiff ℝ 2 w := Cs.sub Ps
  have reS : ContDiff ℝ 2 (fun q => (w q).re) := Complex.reCLM.contDiff.comp ws
  have imS : ContDiff ℝ 2 (fun q => (w q).im) := Complex.imCLM.contDiff.comp ws
  have he : ∀ p∈Exterior,dbarConformal μ w p=0 := by
    intro p hp
    have cD : ComplexDiffAt (F.regularConstraint μ J) p :=
      ⟨(Complex.reCLM.contDiff.comp Cs).differentiable (by norm_num) p,
       (Complex.imCLM.contDiff.comp Cs).differentiable (by norm_num) p⟩
    have pD : ComplexDiffAt (fun q => Complex.I*(cornerPotential f β q:ℂ)) p :=
      ⟨(Complex.reCLM.contDiff.comp Ps).differentiable (by norm_num) p,
       (Complex.imCLM.contDiff.comp Ps).differentiable (by norm_num) p⟩
    unfold w
    rw [dbarConformal_sub μ cD pD,hf p hp,sub_self]
  have hb : ∀ p∈closedOrbitRect2,p∉Exterior→(w p).re=0 := by
    intro p hp hpn
    simp [w,Complex.sub_re,Complex.mul_re,F.regularConstraint_re_boundary hα hα₁ μ J hp hpn]
  obtain ⟨d,hd⟩ := dbar_zero_imaginary_constant hμ ws.continuous.continuousOn
    reS.contDiffOn imS.contDiffOn he hb
  have w0 : w (cornerPoint 0)=0 := by
    unfold w
    rw [F.regularConstraint_corner hα hα₁ μ J
      (cornerPoint_sines 0).1 (cornerPoint_sines 0).2]
    simp [cornerPotential,f0]
  have hd0 := hd _ (cornerPoint_mem 0)
  rw [w0] at hd0
  have d0 : d=0 := by
    have E := congrArg Complex.im hd0
    simpa [Complex.mul_im] using E.symm
  have hw : ∀ p∈closedOrbitRect2,w p=0 := by simpa [d0] using hd
  have β0 (i : Fin 3) : β i=0 := by
    have E := hw _ (cornerPoint_mem i.succ)
    unfold w at E
    rw [F.regularConstraint_corner hα hα₁ μ J
      (cornerPoint_sines i.succ).1 (cornerPoint_sines i.succ).2] at E
    have H := congrArg Complex.im E
    simp [cornerPotential,fk] at H
    exact H
  refine ⟨β0,fun p hp => ?_⟩
  simpa [w,cornerPotential,β0] using hw p hp

private theorem constraintForcing_potential (μ : ℝ) (E G : Fin 3→OrbitPlane→ℝ)
    (β : Fin 3→ℝ) (p : OrbitPlane) :
    F.constraintForcing μ (cornerPotential E β) (cornerPotential G β) p =
      ∑ i, (β i:ℂ)*F.constraintForcing μ (E i) (G i) p := by
  simp only [constraintForcing,cornerPotential,Fin.sum_univ_three]
  push_cast
  ring

private theorem dbar_cornerPotential (μ : ℝ) {f : Fin 3→OrbitPlane→ℝ}
    (fs : ∀ i,ContDiff ℝ ∞ (f i)) (β : Fin 3→ℝ) (p : OrbitPlane) :
    dbarConformal μ (fun q => Complex.I*(cornerPotential f β q:ℂ)) p =
      ∑ i,(β i:ℂ)*dbarConformal μ (fun q => Complex.I*(f i q:ℂ)) p := by
  let g (i : Fin 3) (q : OrbitPlane) := (β i:ℂ)*(Complex.I*(f i q:ℂ))
  have gd (i : Fin 3) : ComplexDiffAt (g i) p := by
    have hh : ContDiff ℝ 1 (g i) := (contDiff_const.mul (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (fs i)))).of_le (by simp)
    exact ⟨(Complex.reCLM.contDiff.comp hh).differentiable (by simp) p,
      (Complex.imCLM.contDiff.comp hh).differentiable (by simp) p⟩
  have hd (i : Fin 3) : ComplexDiffAt (fun q => Complex.I*(f i q:ℂ)) p := by
    exact ⟨(Complex.reCLM.contDiff.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (fs i)))).differentiable (by simp) p,
      (Complex.imCLM.contDiff.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (fs i)))).differentiable (by simp) p⟩
  have he : (fun q => Complex.I*(cornerPotential f β q:ℂ)) =
      fun q => g 0 q+g 1 q+g 2 q := by
    funext q
    simp only [cornerPotential,Fin.sum_univ_three,g]
    push_cast
    ring
  rw [he,dbarConformal_add μ ((gd 0).add (gd 1)) (gd 2),
    dbarConformal_add μ (gd 0) (gd 1)]
  simp only [g,Fin.sum_univ_three,dbarConformal_const_mul μ _ (hd _)]

/-- Proposition 3.2 for the actual finite Hölder trial fields: the literal
augmented residual equations and the actual corner matching functions
force all three auxiliary coefficients and the regular constraint to
vanish. The construction of the variable matching functions is a
separate step of the B1 nonlinear equation. -/
theorem finite_corner_augmentation (hm : 3≤m) (hα : 0<α) (hα₁ : α<1)
    {μ Λ J : ℝ} (hμ : 0<μ) {f E G : Fin 3→OrbitPlane→ℝ}
    (fs : ∀ i,ContDiff ℝ ∞ (f i))
    (f0 : ∀ i,f i (cornerPoint 0)=0)
    (fk : ∀ i j : Fin 3,f i (cornerPoint j.succ)=(if i=j then 1 else 0))
    (β : Fin 3→ℝ)
    (hR : ∀ p∈Exterior,routhianELk μ Λ F.rho F.conformalLogField F.routhianTargetLog p=0)
    (hY : ∀ p∈Exterior,routhianELY μ F.rho F.routhianTargetLog (F.twist J) p=0)
    (hE : ∀ p∈Exterior,routhianELu μ Λ F.rho F.conformalLogField F.routhianTargetLog
      (F.twist J) p=F.rho p*cornerPotential E β p)
    (hG : ∀ p∈Exterior,routhianConstraintC μ Λ F.conformalLogField F.routhianTargetLog
      (F.twist J) p=cornerPotential G β p)
    (hmatch : ∀ i, ∀ p∈Exterior,F.constraintForcing μ (E i) (G i) p =
      dbarConformal μ (fun q=>Complex.I*(f i q:ℂ)) p) :
    (∀ i,β i=0) ∧ ∀ p∈closedOrbitRect2,F.regularConstraint μ J p=0 := by
  apply F.corner_compatibility hm hα hα₁.le hμ fs f0 fk β
  intro p hp
  rw [F.dbar_regularConstraint_eq_forcing hm hα hα₁.le hμ.ne' hR hY hE hG hp,
    F.constraintForcing_potential μ E G β p,dbar_cornerPotential μ fs β p]
  exact Finset.sum_congr rfl (fun i _ => by rw [hmatch i p hp])

end TruthMines.Results.KerrDeSitterUniqueness.FiniteRegularTrialFields
end
