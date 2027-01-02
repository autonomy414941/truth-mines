/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingConstraintJetsNoether
import all TruthMines.Results.KerrDeSitterUniqueness.RegularCornerAugmentation
import Mathlib.Tactic

/-! # Linearized elimination of the three actual corner directions

At the true background all four residuals and the constraint vanish.
Differentiate the full off-shell Noether identity, including the
derivative of the radius residual and the varying horizontal weight.
The real trace and all four corner values of the genuine constraint
rate vanish. Subtract the three actual corner forcing potentials;
the corrected constraint rate is holomorphic. Its real boundary data
and its value at the unforced corner force it to be zero, and the
remaining corner values then eliminate the three rate coefficients.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F : JointRegularFamily)

private def jointExterior : Set JointPoint := {z | z.2 ∈ Exterior}
private theorem jointExterior_open : IsOpen jointExterior :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage continuous_snd

private theorem rawBase_zero (μ₀ Λ J t : ℝ) (hs : F.scale t = 1)
    (hbase : ∀ q ∈ Exterior, TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t) q)
    (k : Fin 4) {p : OrbitPlane} (hp : p ∈ Exterior) :
    F.rawResidual μ₀ Λ J k (t,p) = 0 := by
  unfold rawResidual
  rw [hs,div_one]
  exact residualAt_eq_zero μ₀ _ (hbase p hp) k

theorem rawConstraint_base_zero (hrefl : F.ReflectedFamily) {μ₀ : ℝ} (hμ : 0 < μ₀)
    (Λ J t : ℝ) (hs : F.scale t = 1)
    (hbase : ∀ q ∈ Exterior, TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t) q) :
    ∀ p ∈ closedOrbitRect2,F.rawConstraint hrefl μ₀ J (t,p) = 0 := by
  let T := F.rawTrial hrefl t
  let c := fun q => F.rawConstraint hrefl μ₀ J (t,q)
  have hc : c = T.regularConstraint μ₀ J := by
    funext q
    simp [c,T,rawConstraint,hs]
  have cs : ContDiff ℝ ∞ c := by
    rw [hc]
    exact T.regularConstraint_smooth μ₀ J
  have hbar : ∀ p ∈ Exterior,dbarConformal μ₀ c p = 0 := by
    intro p hp
    have H := F.raw_noether hrefl hμ.ne' Λ J t (by rw [hs];norm_num) hp
    dsimp only at H
    rw [hs,div_one] at H
    have hdz : dzConformal μ₀ (fun q=>((-F.rawResidual μ₀ Λ J 0 (t,q):ℝ):ℂ)) p = 0 :=
      dz_zero_of_vanishes μ₀ hp (fun q hq => by simp [F.rawBase_zero μ₀ Λ J t hs hbase 0 hq])
    rw [hdz] at H
    change dbarConformal μ₀ c p = 0
    simpa [F.rawBase_zero μ₀ Λ J t hs hbase 0 hp,
      F.rawBase_zero μ₀ Λ J t hs hbase 1 hp,
      F.rawBase_zero μ₀ Λ J t hs hbase 2 hp,
      F.rawBase_zero μ₀ Λ J t hs hbase 3 hp] using H
  obtain ⟨b,hb⟩ := dbar_zero_imaginary_constant hμ cs.continuous.continuousOn
    ((Complex.reCLM.contDiff.comp cs).of_le (by simp)).contDiffOn
    ((Complex.imCLM.contDiff.comp cs).of_le (by simp)).contDiffOn hbar
    (fun q hq he => by rw [hc]; exact T.regularConstraint_re_boundary μ₀ J hq he)
  have h0 : c (cornerPoint 0) = 0 := by
    rw [hc]
    exact T.regularConstraint_corner μ₀ J (cornerPoint_sines 0).1 (cornerPoint_sines 0).2
  have H := hb _ (cornerPoint_mem 0)
  rw [h0] at H
  have hb0 : b = 0 := by
    have E := congrArg Complex.im H
    simpa [Complex.mul_im] using E.symm
  exact fun p hp => by simpa [c,hb0] using hb p hp

private theorem rawResidual_smoothOn_joint (μ₀ Λ J : ℝ) (k : Fin 4) :
    ContDiffOn ℝ ∞ (F.rawResidual μ₀ Λ J k) jointExterior := by
  intro z hz
  rcases z with ⟨t,p⟩
  exact (F.rawResidual_smoothAt μ₀ Λ J k hz).contDiffWithinAt

private theorem dz_moving_real_differentiable (μ₀ : ℝ)
    {U : Set JointPoint} (ho : IsOpen U) {f : JointPoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} {p : OrbitPlane}
    (hp : (t,p) ∈ U) (hs : F.scale t = 1) :
    DifferentiableAt ℝ (fun s => dzConformal (μ₀/F.scale s) (fun q=>(f (s,q):ℂ)) p) t := by
  let g : JointPoint → ℂ := fun z => f z
  have hr : ContDiffOn ℝ ∞ (fun z => (g z).re) U := hf
  have hi : ContDiffOn ℝ ∞ (fun z => (g z).im) U := contDiffOn_const
  exact (F.dz_moving_rate μ₀ ho hr hi hp hs).differentiableAt

private theorem dz_radiusResidual_rate_zero (μ₀ Λ J t : ℝ) (hs : F.scale t = 1)
    (hbase : ∀ q ∈ Exterior, TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t) q)
    (hR : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 0 (s,p)) 0 t)
    {p : OrbitPlane} (hp : p ∈ Exterior) :
    HasDerivAt (fun s=>dzConformal (μ₀/F.scale s)
      (fun q=>((-F.rawResidual μ₀ Λ J 0 (s,q):ℝ):ℂ)) p) 0 t := by
  let g : JointPoint → ℂ := fun z => ((-F.rawResidual μ₀ Λ J 0 z:ℝ):ℂ)
  have hr : ContDiffOn ℝ ∞ (fun z => (g z).re) jointExterior :=
    (F.rawResidual_smoothOn_joint μ₀ Λ J 0).neg
  have hi : ContDiffOn ℝ ∞ (fun z => (g z).im) jointExterior := contDiffOn_const
  have hzero : ∀ q ∈ Exterior,g (t,q)=0 := by
    intro q hq
    simp [g,F.rawBase_zero μ₀ Λ J t hs hbase 0 hq]
  have hrate : ∀ q ∈ Exterior,complexParameterRate g t q = 0 := by
    intro q hq
    have hq' : (t,q) ∈ jointExterior := hq
    have H := complexParameterRate_hasDerivAt
      ((hr.contDiffAt (jointExterior_open.mem_nhds hq')).differentiableAt (by simp))
      ((hi.contDiffAt (jointExterior_open.mem_nhds hq')).differentiableAt (by simp))
    have Z : HasDerivAt (fun s=>g (s,q)) 0 t := by
      simpa [g] using (hR q hq).neg.ofReal_comp
    exact H.unique Z
  have H := F.dz_moving_rate μ₀ jointExterior_open hr hi (show (t,p) ∈ jointExterior from hp) hs
  rw [complexX_zero_of_vanishes hp hzero,dz_zero_of_vanishes μ₀ hp hrate,mul_zero,add_zero] at H
  exact H

private theorem mul_residual_rate {t : ℝ} {C : ℝ → ℂ} {r : ℝ → ℝ} {v : ℝ}
    (hc : DifferentiableAt ℝ C t) (h0 : r t = 0) (hr : HasDerivAt r v t) :
    HasDerivAt (fun s=>C s*(r s:ℂ)) (C t*(v:ℂ)) t := by
  have H := hc.hasDerivAt.mul hr.ofReal_comp
  change HasDerivAt (fun s=>C s*(r s:ℂ)) _ t at H
  rw [h0] at H
  simpa only [Complex.ofReal_zero,mul_zero,zero_add] using H

private theorem constraintRate_dbar_of_raw_rates (hrefl : F.ReflectedFamily)
    {μ₀ : ℝ} (hμ : 0 < μ₀) (Λ J t : ℝ) (hs : F.scale t = 1)
    (hbase : ∀ q ∈ Exterior,TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t) q)
    (E G : OrbitPlane → ℝ)
    (hR : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 0 (s,p)) 0 t)
    (hY : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 2 (s,p)) 0 t)
    (hE : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 1 (s,p))
      (((F.rawTarget Λ J).slice t).ρ p*E p) t)
    (hG : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 3 (s,p)) (G p) t)
    {p : OrbitPlane} (hp : p ∈ Exterior) :
    dbarConformal μ₀ (F.constraintRate hrefl μ₀ J t) p =
      (F.rawTrial hrefl t).constraintForcing μ₀ E G p := by
  let A := F.rawTarget Λ J
  let μ := fun s : ℝ => μ₀/F.scale s
  let r := fun (k : Fin 4) (s : ℝ) => F.rawResidual μ₀ Λ J k (s,p)
  let Dz := fun (f : JointPoint → ℝ) (s : ℝ) =>
    dzConformal (μ s) (fun q=>(f (s,q):ℂ)) p
  have hq' : (t,p) ∈ jointExterior := hp
  have hρs : ContDiffOn ℝ ∞ A.ρ jointExterior := (F.rawRho_smooth Λ J).contDiffOn
  have hps : ContDiffOn ℝ ∞ A.p jointExterior :=
    (F.rawP_smoothOn Λ J).mono (fun z hz => hz.2)
  have hqs : ContDiffOn ℝ ∞ A.q jointExterior :=
    (F.rawQ_smoothOn Λ J).mono (fun z hz => hz.2)
  have hYs : ContDiffOn ℝ ∞ A.Y jointExterior := (F.rawTwist_smooth Λ J).contDiffOn
  have hK : DifferentiableAt ℝ (Dz A.q) t :=
    F.dz_moving_real_differentiable μ₀ jointExterior_open hqs hq' hs
  have hDρ : DifferentiableAt ℝ (Dz A.ρ) t :=
    F.dz_moving_real_differentiable μ₀ jointExterior_open hρs hq' hs
  have hU : DifferentiableAt ℝ (Dz (fun z=>2*A.p z)) t :=
    F.dz_moving_real_differentiable μ₀ jointExterior_open (contDiffOn_const.mul hps) hq' hs
  have hDYY : DifferentiableAt ℝ (Dz A.Y) t :=
    F.dz_moving_real_differentiable μ₀ jointExterior_open hYs hq' hs
  have hExp : DifferentiableAt ℝ (fun s=>(Real.exp (-2*A.p (s,p)):ℂ)) t :=
    (((jointSlice_time_rate ((hps.contDiffAt (jointExterior_open.mem_nhds hq')).differentiableAt (by simp))).const_mul (-2)).exp.ofReal_comp).differentiableAt
  have h0 (k : Fin 4) : r k t = 0 := F.rawBase_zero μ₀ Λ J t hs hbase k hp
  have HR : HasDerivAt (fun s=>r 0 s) 0 t := hR p hp
  have HY : HasDerivAt (fun s=>r 2 s) 0 t := hY p hp
  have HE : HasDerivAt (fun s=>r 1 s) (A.ρ (t,p)*E p) t := hE p hp
  have HG : HasDerivAt (fun s=>r 3 s) (G p) t := hG p hp
  have D0 := F.dz_radiusResidual_rate_zero μ₀ Λ J t hs hbase hR hp
  have D1 : HasDerivAt (fun s=>Dz A.q s*(-r 0 s:ℝ)) 0 t := by
    have H := mul_residual_rate hK (show -r 0 t = 0 by rw [h0];simp) HR.neg
    simpa using H
  have D2 := mul_residual_rate hDρ (h0 3) HG
  have D3 := mul_residual_rate hU (h0 1) HE
  have D4' := mul_residual_rate (hDYY.mul hExp) (h0 2) HY
  have D4 : HasDerivAt (fun s=>Dz A.Y s*(Real.exp (-2*A.p (s,p))*r 2 s:ℝ)) 0 t := by
    convert D4' using 1
    · funext s
      simp only [Pi.mul_apply,Complex.ofReal_mul]
      ring
    · simp
  have H := (D0.const_mul (-(1/4:ℂ))).add ((((D1.sub D2).add D3).add D4).const_mul (1/2:ℂ))
  have H' : HasDerivAt (fun s=>dbarConformal (μ s) (fun q=>F.rawConstraint hrefl μ₀ J (s,q)) p)
      (-(1/4:ℂ)*0+(1/2:ℂ)*(0-Dz A.ρ t*(G p:ℂ)+Dz (fun z=>2*A.p z) t*
        ((A.ρ (t,p)*E p:ℝ):ℂ)+0)) t := by
    apply H.congr_of_eventuallyEq
    have hspos : 0 < F.scale t := by rw [hs];norm_num
    filter_upwards [F.scale_smooth.continuous.continuousAt (isOpen_Ioi.mem_nhds hspos)] with s hsp
    exact F.raw_noether hrefl hμ.ne' Λ J s (mem_Ioi.mp hsp).ne' hp
  have cS := F.rawConstraint_smooth hrefl μ₀ J
  have cR := (Complex.reCLM.contDiff.comp cS).contDiffOn (s:=univ)
  have cI := (Complex.imCLM.contDiff.comp cS).contDiffOn (s:=univ)
  have HC := F.dbar_moving_rate μ₀ isOpen_univ cR cI (mem_univ (t,p)) hs
  have hC0 : ∀ q ∈ Exterior,F.rawConstraint hrefl μ₀ J (t,q) = 0 := fun q hq =>
    F.rawConstraint_base_zero hrefl hμ Λ J t hs hbase q ⟨mem_Icc_of_Ioo hq.1,mem_Icc_of_Ioo hq.2⟩
  rw [complexX_zero_of_vanishes hp hC0,mul_zero,add_zero] at HC
  have HH := HC.unique H'
  let T := F.rawTrial hrefl t
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  have hP : (fun q => (A.p (t,q):ℂ)) =ᶠ[𝓝 p] fun q => (T.logAxial q:ℂ) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact congrArg Complex.ofReal (F.rawTrial_logAxial hrefl Λ J t hq).symm
  have hP2 : (fun q=>((2*A.p (t,q):ℝ):ℂ)) =ᶠ[𝓝 p] fun q=>2*(T.logAxial q:ℂ) := by
    filter_upwards [hP] with q hq
    push_cast
    rw [hq]
  have hUdz : Dz (fun z=>2*A.p z) t = 2*dzConformal μ₀ (fun q=>(T.logAxial q:ℂ)) p := by
    unfold Dz μ
    rw [hs,div_one,dzConformal_congr hP2,dzConformal_const_mul μ₀ 2 (ComplexDiffAt.ofReal
      ((T.logAxial_smoothOn.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)))]
  have hρdz : Dz A.ρ t = dzConformal μ₀ (fun q=>(T.rho q:ℂ)) p := by
    unfold Dz μ
    rw [hs,div_one]
    rfl
  change dbarConformal μ₀ (F.constraintRate hrefl μ₀ J t) p = _
  change dbarConformal μ₀ (F.constraintRate hrefl μ₀ J t) p = _ at HH
  rw [hUdz,hρdz] at HH
  unfold constraintForcing
  change _ = (A.ρ (t,p):ℂ)*_*(E p:ℂ)-(1/2:ℂ)*_*(G p:ℂ)
  rw [HH]
  push_cast
  ring

private theorem eliminate_corrected_corner_rate {μ : ℝ} (hμ : 0 < μ)
    {c : OrbitPlane → ℂ} (cs : ContDiff ℝ ∞ c)
    (cb : ∀ p ∈ closedOrbitRect2,p ∉ Exterior → (c p).re=0)
    (cc : ∀ i : Fin 4,c (cornerPoint i)=0)
    {f : Fin 3 → OrbitPlane → ℝ} (fs : ∀ i,ContDiff ℝ ∞ (f i))
    (f0 : ∀ i,f i (cornerPoint 0)=0)
    (fk : ∀ i j : Fin 3,f i (cornerPoint j.succ)=(if i=j then 1 else 0))
    (β : Fin 3 → ℝ)
    (hf : ∀ p ∈ Exterior,dbarConformal μ c p=
      dbarConformal μ (fun q=>I*(cornerPotential f β q:ℂ)) p) :
    (∀ i,β i=0) ∧ ∀ p ∈ closedOrbitRect2,c p=0 := by
  let w:=fun q=>c q-I*(cornerPotential f β q:ℂ)
  have Ps:ContDiff ℝ ∞ (fun q=>I*(cornerPotential f β q:ℂ)):=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cornerPotential_smooth fs β))
  have ws:ContDiff ℝ ∞ w:=cs.sub Ps
  have reS:ContDiff ℝ ∞ (fun q=>(w q).re):=Complex.reCLM.contDiff.comp ws
  have imS:ContDiff ℝ ∞ (fun q=>(w q).im):=Complex.imCLM.contDiff.comp ws
  have he:∀p∈Exterior,dbarConformal μ w p=0:=by
    intro p hp
    have cD:ComplexDiffAt c p:=
      ⟨(Complex.reCLM.contDiff.comp cs).differentiable (by simp) p,
       (Complex.imCLM.contDiff.comp cs).differentiable (by simp) p⟩
    have pD:ComplexDiffAt (fun q=>I*(cornerPotential f β q:ℂ)) p:=
      ⟨(Complex.reCLM.contDiff.comp Ps).differentiable (by simp) p,
       (Complex.imCLM.contDiff.comp Ps).differentiable (by simp) p⟩
    unfold w
    rw [dbarConformal_sub μ cD pD,hf p hp,sub_self]
  have hb:∀p∈closedOrbitRect2,p∉Exterior→(w p).re=0:=by
    intro p hp hpn
    simp [w,Complex.sub_re,Complex.mul_re,cb p hp hpn]
  obtain ⟨d,hd⟩:=dbar_zero_imaginary_constant hμ ws.continuous.continuousOn
    (reS.of_le (by simp)).contDiffOn (imS.of_le (by simp)).contDiffOn he hb
  have w0:w (cornerPoint 0)=0:=by
    unfold w
    rw [cc 0]
    simp [cornerPotential,f0]
  have hd0:=hd _ (cornerPoint_mem 0)
  rw [w0] at hd0
  have d0:d=0:=by
    have E:=congrArg Complex.im hd0
    simpa [Complex.mul_im] using E.symm
  have hw:∀p∈closedOrbitRect2,w p=0:=by simpa [d0] using hd
  have β0(i:Fin 3):β i=0:=by
    have E:=hw _ (cornerPoint_mem i.succ)
    unfold w at E
    rw [cc i.succ] at E
    have H:=congrArg Complex.im E
    simp [cornerPotential,fk] at H
    exact H
  refine ⟨β0,fun p hp=>?_⟩
  simpa [w,cornerPotential,β0] using hw p hp

/-- Forcing data may be selected once at the common background.
The same concrete columns can then be used for any differentiable
family through that background. -/
theorem linearizedCornerAugmentation_of_forcing (hrefl : F.ReflectedFamily)
    {μ₀ : ℝ} (hμ : 0 < μ₀) (Λ J t : ℝ) (hs : F.scale t = 1)
    (hbase : ∀ q ∈ Exterior,TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t) q)
    (f E G : Fin 3 → OrbitPlane → ℝ)
    (fs : ∀ i,ContDiff ℝ ∞ (f i))
    (fv : ∀ (i : Fin 3) (j : Fin 4),f i (cornerPoint j)=(if i.succ=j then 1 else 0))
    (ff : ∀ (i : Fin 3) (p : OrbitPlane),p∈Exterior →
      (F.rawTrial hrefl t).constraintForcing μ₀ (E i) (G i) p =
        dbarConformal μ₀ (fun q=>I*(f i q:ℂ)) p)
    (β : Fin 3 → ℝ)
    (hR : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 0 (s,p)) 0 t)
    (hY : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 2 (s,p)) 0 t)
    (hE : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 1 (s,p))
          (((F.rawTarget Λ J).slice t).ρ p*cornerPotential E β p) t)
    (hG : ∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 3 (s,p))
          (cornerPotential G β p) t) :
    (∀ i,β i=0) ∧
    (∀ p ∈ Exterior,∀ k : Fin 4,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J k (s,p)) 0 t) ∧
    ∀ p ∈ closedOrbitRect2,HasDerivAt (fun s=>F.rawConstraint hrefl μ₀ J (s,p)) 0 t := by
  let T := F.rawTrial hrefl t
  have f0(i:Fin 3):f i (cornerPoint 0)=0:=by rw [fv i 0];simp
  have fk(i j:Fin 3):f i (cornerPoint j.succ)=(if i=j then 1 else 0):=by rw [fv i j.succ];simp
  have hc : ∀ p ∈ Exterior,dbarConformal μ₀ (F.constraintRate hrefl μ₀ J t) p =
      dbarConformal μ₀ (fun q=>I*(cornerPotential f β q:ℂ)) p := by
    intro p hp
    rw [F.constraintRate_dbar_of_raw_rates hrefl hμ Λ J t hs hbase
      (cornerPotential E β) (cornerPotential G β) hR hY hE hG hp]
    change T.constraintForcing μ₀ (cornerPotential E β) (cornerPotential G β) p = _
    rw [T.constraintForcing_sum,dbar_cornerPotential μ₀ fs β]
    apply Finset.sum_congr rfl
    intro i _
    rw [ff i p hp]
  obtain ⟨hb,hc0⟩ := eliminate_corrected_corner_rate hμ
    (F.constraintRate_smooth hrefl μ₀ J t)
    (fun _ hp he=>F.constraintRate_boundary hrefl μ₀ J t hp he)
    (F.constraintRate_corner hrefl μ₀ J t) fs f0 fk β hc
  refine ⟨hb,fun p hp k => ?_,fun p hp=>?_⟩
  · fin_cases k
    · exact hR p hp
    · simpa [cornerPotential,hb] using hE p hp
    · exact hY p hp
    · simpa [cornerPotential,hb] using hG p hp
  · have H := F.constraintRate_hasDerivAt hrefl μ₀ J t p
    rw [hc0 p hp] at H
    exact H


/-- The selected genuine three corner forcing columns are also
eliminated in the homogeneous linearization. The returned zero rates
are actual raw target residual rates and the actual constraint rate
on the closed rectangle, so they feed the physical and axis bridges. -/
theorem exists_linearizedCornerAugmentation (hrefl : F.ReflectedFamily)
    {μ₀ : ℝ} (hμ : 0 < μ₀) (Λ J t : ℝ) (hs : F.scale t = 1)
    (hbase : ∀ q ∈ Exterior,TargetEquationsAt μ₀ ((F.rawTarget Λ J).slice t) q) :
    ∃ E G : Fin 3 → OrbitPlane → ℝ,
      (∀ i,ContDiff ℝ ∞ (E i) ∧ ContDiff ℝ ∞ (G i) ∧
        IsReflectedEven2D (E i) ∧ IsReflectedEven2D (G i)) ∧
      ∀ β : Fin 3 → ℝ,
        (∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 0 (s,p)) 0 t) →
        (∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 2 (s,p)) 0 t) →
        (∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 1 (s,p))
          (((F.rawTarget Λ J).slice t).ρ p*cornerPotential E β p) t) →
        (∀ p ∈ Exterior,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J 3 (s,p))
          (cornerPotential G β p) t) →
        (∀ i,β i=0) ∧
        (∀ p ∈ Exterior,∀ k : Fin 4,HasDerivAt (fun s=>F.rawResidual μ₀ Λ J k (s,p)) 0 t) ∧
        ∀ p ∈ closedOrbitRect2,HasDerivAt (fun s=>F.rawConstraint hrefl μ₀ J (s,p)) 0 t := by
  let T := F.rawTrial hrefl t
  choose f E G fs Es Gs fr Er Gr fv ff using
    fun i:Fin 3=>T.exists_actualCornerForcing hμ.ne' i.succ
  refine ⟨E,G,fun i=>⟨Es i,Gs i,Er i,Gr i⟩,?_⟩
  exact F.linearizedCornerAugmentation_of_forcing hrefl hμ Λ J t hs hbase f E G fs fv ff

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
