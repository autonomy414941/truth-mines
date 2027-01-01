/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularParallelComponents

/-!
# The exact affine radial gauge

The first radial derivative of the transported time vector in the
radial direction vanishes at the horizon. The transported radial
vector itself is the coordinate radial vector, by uniqueness for the
actual Levi-Civita ODE. Both are needed for the signed divisibility
and constant boosted radial connection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma radialScale_zero_add_radial (z:E) (s:ℝ) :
    radialScale 0 (z+s • e 1)=radialScale 0 z := by
  funext i
  by_cases hi:i=1
  · subst i; simp
  · rw [radialScale_other 0 _ hi,radialScale_other 0 _ hi]
    simp [e,Ne.symm hi]

lemma radialScale_add_self (z:E) : radialScale 0 z+z 1 • e 1=z := by
  funext i
  by_cases hi:i=1
  · subst i; simp [e]
  · rw [Pi.add_apply,radialScale_other 0 _ hi]
    simp [e,Ne.symm hi]

theorem connection_radial_radial_zero {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {z:E} (hz:z∈c.spacetimeDomain) (a:I) :
    c.Γc g z a 1 1=0 := by
  unfold Γc Coordinate.christoffel
  simp only [(c.metric_radial_deriv_zero hg hz _ _).1,
    (c.metric_radial_deriv_zero hg hz _ _).2,add_zero,sub_zero,
    mul_zero,Finset.sum_const_zero]

/-- The lifted smooth parallel fields solve the literal radial
partial derivative equation everywhere on the cylinder. -/
theorem liftedRadialFrame_deriv {Ω:ℝ} {g:MetricField}
    {F:ℝ→E→FrameColumns} {U:Set E} {R:ℝ}
    (hU:IsOpen U)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-R) R×ˢ U))
    (hder:∀ r∈Ioo (-R) R,∀ y∈U,∀ i a:I,
      HasDerivAt (fun s=>F s y i a)
        (-∑ b:I,c.Γc g (y+r • e 1) a 1 b*F r y i b) r)
    {z:E} (hz:z∈radialCylinder U R) (i a:I) :
    D 1 (fun y=>liftedRadialFrame F y i a) z=
      -∑ b:I,c.Γc g z a 1 b*liftedRadialFrame F z i b := by
  let y:=radialScale 0 z
  have he : y+z 1 • e 1=z := radialScale_add_self z
  have hr : (z 1)∈Ioo (-R) R := abs_lt.mp hz.2
  have hf : DifferentiableAt ℝ (fun p=>liftedRadialFrame F p i a) z :=
    ((contDiffOn_pi.mp (contDiffOn_pi.mp (liftedRadialFrame_smooth hF) i) a).contDiffAt
      ((radialCylinder_open hU R).mem_nhds hz)).differentiableAt (by simp)
  have hf' : HasFDerivAt (fun p=>liftedRadialFrame F p i a)
      (fderiv ℝ (fun p=>liftedRadialFrame F p i a) z) (y+z 1 • e 1) := by
    rw [he]
    exact hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt (z 1) (affineLine_hasDerivAt y (e 1) (z 1))
  have h' := hder (z 1) hr y hz.1 i a
  rw [he] at h'
  have heq : (fun s=>liftedRadialFrame F (y+s • e 1) i a)=(fun s=>F s y i a) := by
    funext s
    unfold liftedRadialFrame
    rw [radialScale_zero_add_radial,show radialScale 0 y=y by simp [y]]
    simp [y,e]
  change HasDerivAt (fun s=>liftedRadialFrame F (y+s • e 1) i a)
    (fderiv ℝ (fun p=>liftedRadialFrame F p i a) z (e 1)) (z 1) at h
  rw [heq] at h
  exact h.unique h'

theorem liftedRadialFrame_time_radial_zero {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g)
    {F:ℝ→E→FrameColumns} {U:Set E} {R:ℝ}
    (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (hF:ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Ioo (-R) R×ˢ U))
    (hinit:∀ z∈U,F 0 z=e)
    (hder:∀ r∈Ioo (-R) R,∀ y∈U,∀ i a:I,
      HasDerivAt (fun s=>F s y i a)
        (-∑ b:I,c.Γc g (y+r • e 1) a 1 b*F r y i b) r)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    D 1 (fun y=>liftedRadialFrame F y 0 1) z=0 := by
  rw [c.liftedRadialFrame_deriv (Ω:=Ω) hU hF hder hz 0 1,liftedRadialFrame_horizon hinit hz hr]
  simp only [e,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [c.connection_symm_lower hg (hsub hz) 1 1 0,c.horizon_connection_radial_time_zero hg (hsub hz) hr 1,neg_zero]

/-- The coordinate radial vector is itself transported, because the
actual affine Gaussian-null Christoffels with two radial slots vanish. -/
theorem radialParallel_radial_vector {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {R:ℝ} (hR:0<R) {y:E}
    (hy:∀ r∈Ioo (-R) R,y+r • e 1∈c.spacetimeDomain)
    {F:ℝ→FrameColumns}
    (hinit:F 0=e)
    (hder:∀ r∈Ioo (-R) R,∀ i a:I,HasDerivAt (fun s=>F s i a)
      (-∑ b:I,c.Γc g (y+r • e 1) a 1 b*F r i b) r)
    {r:ℝ} (hr:r∈Ioo (-R) R) :
    F r 1=e 1 := by
  let Dm:=c.spacetimeDomain×ˢ (univ:Set E)
  let V:=fun p:E×E=>(e 1,fun a:I=>-∑ b:I,c.Γc g p.1 a 1 b*p.2 b)
  have hv : ContDiffOn ℝ 1 V Dm := by
    unfold V
    apply contDiffOn_const.prodMk
    apply contDiffOn_pi.mpr
    intro a
    exact (ContDiffOn.sum fun b _=>
      (((c.connection_smooth hg a 1 b).of_le (by simp : (1:ℕ∞)≤∞)).comp
        contDiff_fst.contDiffOn (fun _ hp=>hp.1)).mul
        (((ContinuousLinearMap.proj b:E→L[ℝ]ℝ).contDiff.comp contDiff_snd).contDiffOn)).neg
  let γ:=fun s:ℝ=>(y+s • e 1,F s 1)
  let η:=fun s:ℝ=>(y+s • e 1,e 1)
  have hγ:∀ s∈Ioo (-R) R,γ s∈Dm∧HasDerivAt γ (V (γ s)) s := by
    intro s hs
    refine ⟨⟨hy s hs,trivial⟩,?_⟩
    exact (affineLine_hasDerivAt y (e 1) s).prodMk (hasDerivAt_pi.mpr fun a=>hder s hs 1 a)
  have hη:∀ s∈Ioo (-R) R,η s∈Dm∧HasDerivAt η (V (η s)) s := by
    intro s hs
    refine ⟨⟨hy s hs,trivial⟩,?_⟩
    have hzero : (V (η s)).2=0 := by
      funext a
      change -(∑ b:I,c.Γc g (y+s • e 1) a 1 b*e 1 b)=0
      rw [Finset.sum_eq_single 1]
      · simp only [c.connection_radial_radial_zero hg (hy s hs) a,zero_mul,neg_zero]
      · intro b _ hb
        simp [e,hb,Ne.symm hb]
      · simp
    have he: V (η s)=(e 1,0) := Prod.ext rfl hzero
    rw [he]
    exact (affineLine_hasDerivAt y (e 1) s).prodMk (hasDerivAt_const s (e 1))
  have h0:(0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
  have hs:γ 0=η 0 := by simp [γ,η,hinit]
  exact congrArg Prod.snd (TruthMines.Core.Analysis.ODE.ode_solution_unique_on_Ioo
    (c.spacetimeDomain_open.prod isOpen_univ) hv h0 hγ hη hs hr)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
