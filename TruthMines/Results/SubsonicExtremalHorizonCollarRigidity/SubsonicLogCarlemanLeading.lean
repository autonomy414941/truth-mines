/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPrincipal

/-!
# The actual leading angular Killing commutator

The native horizon angular metric and calibration have already
been proved invariant. We use those identities to calculate the
Lie principal of the actual leading normalized wave tensor.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma cylPrincipalLie_congr_local {U:Set E} (ho:IsOpen U)
    {X X':E→E} {J J':MetricField}
    (hX:EqOn X X' U) (hJ:EqOn J J' U) {z:E} (hz:z∈U) :
    cylPrincipalLie X J z=cylPrincipalLie X' J' z := by
  have hxd (k i:I):D k (fun y=>X y i) z=D k (fun y=>X' y i) z :=
    D_congr_nhds (by filter_upwards [ho.mem_nhds hz] with y hy; rw [hX hy]) k
  have hjd (k i j:I):D k (fun y=>J y i j) z=D k (fun y=>J' y i j) z :=
    D_congr_nhds (by filter_upwards [ho.mem_nhds hz] with y hy; rw [hJ hy]) k
  ext i j
  unfold cylPrincipalLie cylDirection
  simp [hxd,hjd,hX hz,hJ hz]

lemma cylPrincipalLie_smul {U:Set E} (ho:IsOpen U)
    {X:E→E} {J:MetricField} {f:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hJ:∀ i j,ContDiffOn ℝ ∞ (fun y=>J y i j) U)
    {z:E} (hz:z∈U) :
    cylPrincipalLie X (fun y=>f y • J y) z=
      f z • cylPrincipalLie X J z+cylDirection X f z • J z := by
  ext i j
  have h:=cylDirection_mul (X:=X) ho hf (hJ i j) hz
  change cylDirection X (fun y=>f y*J y i j) z-
    (∑ k:I,(D k (fun y=>X y i) z*(f z*J z k j)+
      f z*J z i k*D k (fun y=>X y j) z))=_
  rw [h]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,cylPrincipalLie,mul_sub]
  have he:(∑ k:I,(D k (fun y=>X y i) z*(f z*J z k j)+f z*J z i k*D k (fun y=>X y j) z))=
      f z*(∑ k:I,(D k (fun y=>X y i) z*J z k j+J z i k*D k (fun y=>X y j) z)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>by ring
  rw [he]
  ring

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def chartLeadingLogColumn (k:E4→E4) (z:E) : E :=
  e 1+(c.chartLeadingDrift k z-cylScaledGenerator z)

def chartLeadingLogTangential (g:MetricField) (Γ:E4→ℝ) (k:E4→E4) (z:E) : Matrix I I ℝ :=
  c.chartLeadingAngularPrincipal g Γ z-cylOuter (fun y=>c.chartLeadingDrift k y-cylScaledGenerator y) z

lemma chartLeadingAuxMetric_inv_eq {Ω:ℝ} {g:MetricField} (hg:GaussianNullVacuumData4 S Ω g)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    (c.chartLeadingAuxMetric g z)⁻¹=
      gncBlockInvMat5 0 0 (c.chartHorizonAngularMetric g z)⁻¹ := by
  unfold chartLeadingAuxMetric
  exact gncBlockMat5_inv_eq _ _ _
    (c.angularMetric_symmetric hg (c.chartHorizonDomain_mem hz))
    (c.angularMetric_posDef hg (c.chartHorizonDomain_mem hz)).det_pos.ne'

def angularNullInverse : Matrix I I ℝ := gncBlockInvMat5 0 0 0

lemma angularNullInverse_entry (i j:I): angularNullInverse i j=
    if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [angularNullInverse,gncBlockInvMat5]

lemma chartLeadingAngularPrincipal_aux {Ω:ℝ} {g:MetricField} {Γ:E4→ℝ}
    (hg:GaussianNullVacuumData4 S Ω g) {z:E} (hz:z∈c.chartHorizonDomain) :
    c.chartLeadingAngularPrincipal g Γ z=
      c.chartHorizonGamma Γ z • ((c.chartLeadingAuxMetric g z)⁻¹-angularNullInverse) := by
  rw [c.chartLeadingAuxMetric_inv_eq hg hz]
  let G:=c.chartHorizonGamma Γ z
  let Q:=(c.chartHorizonAngularMetric g z)⁻¹
  ext i j
  fin_cases i <;> fin_cases j
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((1:ℝ)-(1:ℝ))
    simp
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((1:ℝ)-(1:ℝ))
    simp
  · change 0=G*((- (0:ℝ)+(∑ a:Fin 3,(0:ℝ)*(∑ b:Fin 3,Q a b*(0:ℝ))))-(- (0:ℝ)+(∑ a:Fin 3,(0:ℝ)*(∑ b:Fin 3,(0:ℝ)*(0:ℝ)))))
    simp
  · change 0=G*((-(∑ b:Fin 3,(0:ℝ)* Q b 0))-(-(∑ b:Fin 3,(0:ℝ)* (0:ℝ))))
    simp
  · change 0=G*((-(∑ b:Fin 3,(0:ℝ)* Q b 1))-(-(∑ b:Fin 3,(0:ℝ)* (0:ℝ))))
    simp
  · change 0=G*((-(∑ b:Fin 3,(0:ℝ)* Q b 2))-(-(∑ b:Fin 3,(0:ℝ)* (0:ℝ))))
    simp
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((-(∑ b:Fin 3, Q 0 b*(0:ℝ)))-(-(∑ b:Fin 3, (0:ℝ)*(0:ℝ))))
    simp
  · change G*Q 0 0=G*(Q 0 0-(0:ℝ))
    simp
  · change G*Q 0 1=G*(Q 0 1-(0:ℝ))
    simp
  · change G*Q 0 2=G*(Q 0 2-(0:ℝ))
    simp
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((-(∑ b:Fin 3, Q 1 b*(0:ℝ)))-(-(∑ b:Fin 3, (0:ℝ)*(0:ℝ))))
    simp
  · change G*Q 1 0=G*(Q 1 0-(0:ℝ))
    simp
  · change G*Q 1 1=G*(Q 1 1-(0:ℝ))
    simp
  · change G*Q 1 2=G*(Q 1 2-(0:ℝ))
    simp
  · change 0=G*((0:ℝ)-(0:ℝ))
    simp
  · change 0=G*((-(∑ b:Fin 3, Q 2 b*(0:ℝ)))-(-(∑ b:Fin 3, (0:ℝ)*(0:ℝ))))
    simp
  · change G*Q 2 0=G*(Q 2 0-(0:ℝ))
    simp
  · change G*Q 2 1=G*(Q 2 1-(0:ℝ))
    simp
  · change G*Q 2 2=G*(Q 2 2-(0:ℝ))
    simp

lemma chartLeadingAngularPrincipal_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>c.chartLeadingAngularPrincipal g Γ z i j) c.chartHorizonDomain := by
  have hInv:=Coordinate.smooth_inv (c.chartLeadingAuxMetric_smooth hg.toGaussianNullVacuumData4)
    (fun z hz=>c.chartLeadingAuxMetric_det_ne_zero hg.toGaussianNullVacuumData4 hz) i j
  refine ((c.chartHorizonGamma_smooth hg.smooth_Γ).mul
    (hInv.sub (contDiffOn_const (c:=angularNullInverse i j)))).congr ?_
  intro z hz
  rw [c.chartLeadingAngularPrincipal_aux hg.toGaussianNullVacuumData4 hz]
  rfl

lemma chartLeadingAngularPrincipal_shift {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) (s:ℝ) (i:I) (hi:i=0∨i=1) :
    c.chartLeadingAngularPrincipal g Γ (z+s • e i)=c.chartLeadingAngularPrincipal g Γ z := by
  have hQ:c.chartHorizonAngularMetric g (z+s • e i)=c.chartHorizonAngularMetric g z := by
    ext a b
    exact c.chartHorizonAngularMetric_shift hg.toGaussianNullVacuumData4 hΩ hz s i hi a b
  unfold chartLeadingAngularPrincipal chartHorizonGamma
  rw [hQ,c.chartHorizonPoint_shift s z i hi]

/-- Exact angular Killing Lie principal, including the calibration. -/
theorem chartLeadingAngularPrincipal_killing {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    cylPrincipalLie (c.chartLeadingDrift k) (c.chartLeadingAngularPrincipal g Γ) z=0 := by
  let K:=c.chartLeadingDrift k
  let Q:=fun y=>(c.chartLeadingAuxMetric g y)⁻¹
  let N:=fun _ :E=>angularNullInverse
  let G:=c.chartHorizonGamma Γ
  let ho:=c.chartHorizonDomain_open
  have hK:=c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k)
  have hQ:=Coordinate.smooth_inv (c.chartLeadingAuxMetric_smooth hg.toGaussianNullVacuumData4)
    (fun z hz=>c.chartLeadingAuxMetric_det_ne_zero hg.toGaussianNullVacuumData4 hz)
  have hN (i j:I):ContDiffOn ℝ ∞ (fun y=>N y i j) c.chartHorizonDomain:=contDiffOn_const
  have h0 (i:I):D 0 (fun y=>K y i) z=0 :=
    c.chartLeadingDrift_D_zero (contDiffOn_pi.mpr hg.smooth_k) hz 0 i (Or.inl rfl)
  have h1 (i:I):D 1 (fun y=>K y i) z=0 :=
    c.chartLeadingDrift_D_zero (contDiffOn_pi.mpr hg.smooth_k) hz 1 i (Or.inr rfl)
  have hLieN:cylPrincipalLie K N z=0 := by
    ext i j
    have hNd(a b d:I):D a (fun y=>N y b d) z=0:=Coordinate.partialAlong_const e a _ z
    unfold cylPrincipalLie cylDirection
    simp only [hNd,mul_zero,Finset.sum_const_zero,zero_sub,
      Matrix.zero_apply,neg_eq_zero]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha:a=0
    · subst a
      simp [h0]
    · by_cases ha':a=1
      · subst a
        simp [h1]
      · simp [N,angularNullInverse_entry,ha,ha']
  have hLieQ:cylPrincipalLie K Q z=0 :=
    (c.chartLeadingKilling_density_inverse hg hΩ hz).2
  have hG:cylDirection K G z=0 := by
    unfold cylDirection K chartLeadingDrift
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    change angularLift (c.chartHorizonAngularVector k z) 0*D 0 G z+
      (angularLift (c.chartHorizonAngularVector k z) 1*D 1 G z+
        ∑ b:Fin 3,angularLift (c.chartHorizonAngularVector k z) (angularIndex b)*D (angularIndex b) G z)=0
    simp only [angularLift_zero,angularLift_one,angularLift_angular,zero_mul,zero_add]
    exact c.horizonGammaKilling_projected hg hz
  have hQN(i j:I):ContDiffOn ℝ ∞ (fun y=>(Q y-N y) i j) c.chartHorizonDomain :=
    (hQ i j).sub (hN i j)
  rw [cylPrincipalLie_congr_local ho (fun _ _=>rfl)
      (J':=fun y=>G y • (Q y-N y))
      (fun y hy=>c.chartLeadingAngularPrincipal_aux hg.toGaussianNullVacuumData4 hy) hz]
  change cylPrincipalLie K (fun y=>G y • (Q y-N y)) z=0
  rw [cylPrincipalLie_smul ho (f:=G) (J:=fun y=>Q y-N y)
      (c.chartHorizonGamma_smooth hg.smooth_Γ) hQN hz,
    cylPrincipalLie_sub ho hQ hN hz,hLieQ,hLieN,hG]
  simp

/-- Exact Killing invariance in the full leading logarithmic column. -/
theorem chartLeadingLogColumn_angular_lie {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    cylPrincipalLie (c.chartLeadingLogColumn k) (c.chartLeadingAngularPrincipal g Γ) z=0 := by
  let Q:=c.chartLeadingAngularPrincipal g Γ
  let K:=c.chartLeadingDrift k
  let V:=cylScaledGenerator
  have hQ:=c.chartLeadingAngularPrincipal_smooth hg
  have h0 (i j:I):D 0 (fun y=>Q y i j) z=0 := D_zero_of_line_const
    (((hQ i j).contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
    0 (fun s=>congrFun (congrFun (c.chartLeadingAngularPrincipal_shift hg hΩ hz s 0 (Or.inl rfl)) i) j)
  have h1 (i j:I):D 1 (fun y=>Q y i j) z=0 := D_zero_of_line_const
    (((hQ i j).contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
    1 (fun s=>congrFun (congrFun (c.chartLeadingAngularPrincipal_shift hg hΩ hz s 1 (Or.inr rfl)) i) j)
  have hV (a i:I):D a (fun y=>V y i) z=
    (if a=1 then Real.exp (z 1) else 0)*e 0 i := by
    unfold V cylScaledGenerator
    exact cylRadialFunction_D ((Real.hasDerivAt_exp (z 1)).mul_const (e 0 i)) a |>.trans
      (by split <;> simp)
  ext i j
  have he:(cylPrincipalLie (c.chartLeadingLogColumn k) Q z) i j=
      cylPrincipalLie K Q z i j := by
    unfold cylPrincipalLie cylDirection chartLeadingLogColumn
    have hD (a b:I):D a (fun y=>(e 1+(K y-V y)) b) z=
      D a (fun y=>K y b) z-D a (fun y=>V y b) z := by
      have hs:=c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k) b
      have hv:ContDiff ℝ ∞ (fun y=>V y b) := by
        unfold V cylScaledGenerator
        exact ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp).mul contDiff_const
      have hk':DifferentiableAt ℝ (fun y=>K y b) z:=
        (hs.contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)
      have hv':DifferentiableAt ℝ (fun y=>V y b) z:=(hv.differentiable (by simp)).differentiableAt
      have hsub':DifferentiableAt ℝ (fun y=>K y b-V y b) z:=hk'.sub hv'
      change D a (fun y=>e 1 b+(K y b-V y b)) z=_
      unfold D
      rw [Coordinate.partialAlong_add e (f₁:=fun _ :E=>e 1 b)
        (f₂:=fun y=>K y b-V y b) (differentiableAt_const _) hsub' a,
        Coordinate.partialAlong_const,zero_add,Coordinate.partialAlong_sub e hk' hv' a]
    change (∑ a:I,(e 1+(K z-V z)) a*D a (fun y=>Q y i j) z)-
      (∑ a:I,(D a (fun y=>(e 1+(K y-V y)) i) z*Q z a j+
        Q z i a*D a (fun y=>(e 1+(K y-V y)) j) z))=_
    simp only [hD,hV]
    have hterm(a:I):(e 1+(K z-V z)) a*D a (fun y=>Q y i j) z=
        K z a*D a (fun y=>Q y i j) z := by
      by_cases h:a=0
      · subst a; simp [h0]
      · by_cases h':a=1
        · subst a; simp [h1]
        · simp [V,cylScaledGenerator,e,h,h']
    have hterm' (a:I):
        (D a (fun y=>K y i) z-(if a=1 then Real.exp (z 1) else 0)*e 0 i)*Q z a j+
          Q z i a*(D a (fun y=>K y j) z-(if a=1 then Real.exp (z 1) else 0)*e 0 j)=
        D a (fun y=>K y i) z*Q z a j+Q z i a*D a (fun y=>K y j) z := by
      by_cases h:a=1
      · subst a; simp [Q,chartLeadingAngularPrincipal]
      · simp [h]
    simp only [hterm,hterm']
  rw [he,c.chartLeadingAngularPrincipal_killing hg hΩ hz]

theorem chartLeadingLogTangential_commutator {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) :
    cylPrincipalLie (c.chartLeadingLogColumn k) (c.chartLeadingLogTangential g Γ k) z=
      cylMixedOuter cylScaledGenerator (fun y=>c.chartLeadingDrift k y-cylScaledGenerator y) z+
      cylMixedOuter (fun y=>c.chartLeadingDrift k y-cylScaledGenerator y) cylScaledGenerator z := by
  let K:=c.chartLeadingDrift k
  let V:=cylScaledGenerator
  let B:=fun y=>K y-V y
  let X:=c.chartLeadingLogColumn k
  have hKs:=c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k)
  have hVs(i:I):ContDiff ℝ ∞ (fun y=>V y i) := by
    unfold V cylScaledGenerator
    exact ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.exp).mul contDiff_const
  have hBs(i:I):ContDiffOn ℝ ∞ (fun y=>B y i) c.chartHorizonDomain:=
    (hKs i).sub (hVs i).contDiffOn
  have hB : cylBracket X B z= -V z := by
    funext i
    have hx (a:I):D a (fun y=>X y i) z=D a (fun y=>B y i) z := by
      change D a (fun y=>e 1 i+B y i) z=_
      unfold D
      rw [Coordinate.partialAlong_add e (differentiableAt_const _)
        (((hBs i).contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp)),
        Coordinate.partialAlong_const,zero_add]
    unfold cylBracket cylDirection
    simp only [hx]
    change (∑ a:I,(e 1 a+B z a)*D a (fun y=>B y i) z)-
      (∑ a:I,B z a*D a (fun y=>B y i) z)= -V z i
    simp only [add_mul,Finset.sum_add_distrib,add_sub_cancel_right]
    have hsum:(∑ a:I,e 1 a*D a (fun y=>B y i) z)=D 1 (fun y=>B y i) z := by
      rw [Finset.sum_eq_single 1]
      · simp [e]
      · intro a _ ha;simp [e,ha]
      · simp
    rw [hsum]
    change D 1 (fun y=>K y i-V y i) z=_
    have hzero:=c.chartLeadingDrift_D_zero (contDiffOn_pi.mpr hg.smooth_k) hz 1 i (Or.inr rfl)
    unfold D
    rw [Coordinate.partialAlong_sub e
      (((hKs i).contDiffAt (c.chartHorizonDomain_open.mem_nhds hz)).differentiableAt (by simp))
      ((hVs i).differentiable (by simp)).differentiableAt]
    change D 1 (fun y=>K y i) z-D 1 (fun y=>V y i) z=_
    rw [hzero]
    have hv:D 1 (fun y=>V y i) z=V z i := by
      unfold V cylScaledGenerator
      simpa using cylRadialFunction_D ((Real.hasDerivAt_exp (z 1)).mul_const (e 0 i)) 1
    rw [hv,zero_sub]
  exact cylLeadingPrincipal_commutator c.chartHorizonDomain_open hBs
    (c.chartLeadingAngularPrincipal_smooth hg) hz
    (c.chartLeadingLogColumn_angular_lie hg hΩ hz) hB

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
