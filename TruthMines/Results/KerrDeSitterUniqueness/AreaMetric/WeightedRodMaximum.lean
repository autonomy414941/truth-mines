module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RotationPotential
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentBoundary
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RouthianVariational
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # A weak maximum test at the genuinely vanishing rod weight

Rather than substituting a singular drift coefficient at an axis
or a corner, multiply the exact divergence equation by a genuinely
smooth increasing positive-part test. Its normal current has zero
trace on the closed rectangle. The existing flux exhaustion proves
the required pointwise vanishing in the regular interior. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem zero_normal_trace_collar_flux {a b c d:ℝ}(ab:a<b)(cd:c<d)
    {J:Fin 2→Plane→ℝ}
    (reg:∀i,∀p∈orbitRect a b c d,ContDiffAt ℝ 1 (J i) p)
    (xzero:∀y∈Icc c d,J 0 (a,y)=0∧J 0 (b,y)=0)
    (yzero:∀x∈Icc a b,J 1 (x,c)=0∧J 1 (x,d)=0):
    Tendsto (shrunkRectBoundaryFlux a b c d (fun _ _=>1) J) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let D:=orbitRect a b c d
  have derivCont (i:Fin 2):ContinuousOn (fun p=>‖fderiv ℝ (J i) p‖) D:=by
    intro p hp
    exact ((reg i p hp).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  have ne:D.Nonempty:=⟨(a,c),⟨⟨le_rfl,ab.le⟩,⟨le_rfl,cd.le⟩⟩⟩
  obtain ⟨p,hp,mp⟩:=(orbitRect_isCompact a b c d).exists_isMaxOn ne (derivCont 0)
  obtain ⟨q,hq,mq⟩:=(orbitRect_isCompact a b c d).exists_isMaxOn ne (derivCont 1)
  let K:=max ‖fderiv ℝ (J 0) p‖ ‖fderiv ℝ (J 1) q‖
  have K0:0≤K:=(norm_nonneg _).trans (le_max_left _ _)
  have db(i:Fin 2)(z:Plane)(hz:z∈D):‖fderiv ℝ (J i) z‖≤K:=by
    fin_cases i
    · exact (mp hz).trans (le_max_left _ _)
    · exact (mq hz).trans (le_max_right _ _)
  have conv:Convex ℝ D:=(convex_Icc a b).prod (convex_Icc c d)
  have diff(i:Fin 2)(z r:Plane)(hz:z∈D)(hr:r∈D)(zero:J i r=0):
      |J i z|≤K*‖z-r‖:=by
    have H:=Convex.norm_image_sub_le_of_norm_fderiv_le (s:=D) (f:=J i) (C:=K)
      (fun r hr=>(reg i r hr).differentiableAt (by norm_num))
      (db i) conv hr hz
    rw [zero,sub_zero,Real.norm_eq_abs] at H
    exact H
  apply FourCurrent.normal_collar_flux_tendsto ab cd K0
  · intro z hz
    have hD:z∈D:=⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    have l:=diff 0 z (a,z.2) hD ⟨⟨le_rfl,ab.le⟩,hD.2⟩ (xzero _ hD.2).1
    have r:=diff 0 z (b,z.2) hD ⟨⟨ab.le,le_rfl⟩,hD.2⟩ (xzero _ hD.2).2
    have e₁:‖z-(a,z.2)‖=z.1-a:=by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1.1.le),hz.1.1.le]
    have e₂:‖z-(b,z.2)‖=b-z.1:=by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hz.1.2.le),hz.1.2.le]
    rw [e₁] at l
    rw [e₂] at r
    rcases le_total (z.1-a) (b-z.1) with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · intro z hz
    have hD:z∈D:=⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    have l:=diff 1 z (z.1,c) hD ⟨hD.1,⟨le_rfl,cd.le⟩⟩ (yzero _ hD.1).1
    have r:=diff 1 z (z.1,d) hD ⟨hD.1,⟨cd.le,le_rfl⟩⟩ (yzero _ hD.1).2
    have e₁:‖z-(z.1,c)‖=z.2-c:=by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.2.1.le),hz.2.1.le]
    have e₂:‖z-(z.1,d)‖=d-z.2:=by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hz.2.2.le),hz.2.2.le]
    rw [e₁] at l
    rw [e₂] at r
    rcases le_total (z.2-c) (d-z.2) with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]

def positivePartCurrent (μ B:ℝ)(w q:Plane→ℝ)(i:Fin 2)(p:Plane):ℝ :=
  conformalWeights μ i p*w p*directional (directions i) q p*expNegInvGlue (q p-B)

theorem positivePart_divergence {μ B:ℝ}{w q:Plane→ℝ}{p:Plane}
    (hw:DifferentiableAt ℝ w p)(hq:ContDiffAt ℝ 2 q p):
    weightedDivergence directions (fun _ _=>1) (positivePartCurrent μ B w q) p=
      conformalDiv μ w q p*expNegInvGlue (q p-B)+
        w p*conformalDot μ q q p*deriv expNegInvGlue (q p-B) := by
  let E:=fun x=>expNegInvGlue (q x-B)
  have dQ:=hq.differentiableAt (by norm_num)
  have eD:DifferentiableAt ℝ E p:=(expNegInvGlue.contDiff (n:=1)).contDiffAt.differentiableAt (by norm_num) |>.comp p (dQ.sub_const _)
  have d(i:Fin 2):DifferentiableAt ℝ (directional (directions i) q) p:=
    (directional_contDiffAt (n:=1) (directions i) hq).differentiableAt (by norm_num)
  have D(i:Fin 2):directional (directions i) E p=
      deriv expNegInvGlue (q p-B)*directional (directions i) q p:=by
    have H:=dir_chain (v:=directions i) (dQ.sub_const B)
      (((expNegInvGlue.contDiff (n:=1)).contDiffAt.differentiableAt (by norm_num)).hasDerivAt)
    rw [directional_sub_real _ dQ (differentiableAt_const _),directional_const,sub_zero] at H
    exact H
  let G:=fun x=>w x*E x
  have dG:DifferentiableAt ℝ G p:=hw.mul eD
  have J0:positivePartCurrent μ B w q 0=(fun x=>μ⁻¹^2*(G x*dxConformal q x)):=by
    funext x;norm_num [positivePartCurrent,conformalWeights,G,E,dxConformal];ring
  have J1:positivePartCurrent μ B w q 1=(fun x=>G x*dyConformal q x):=by
    funext x;norm_num [positivePartCurrent,conformalWeights,G,E,dyConformal];ring
  have div:weightedDivergence directions (fun _ _=>1) (positivePartCurrent μ B w q) p=conformalDiv μ G q p:=by
    unfold weightedDivergence conformalDiv dxConformal dyConformal
    simp only [Fin.sum_univ_two,one_smul]
    rw [J0,J1]
    have H:=directional_mul_real (directions 0)
      (a:=fun _:Plane=>μ⁻¹^2) (b:=fun x=>G x*directional (directions 0) q x)
      (differentiableAt_const _) (dG.mul (d 0))
    rw [directional_const,zero_mul,zero_add] at H
    exact congrArg (fun t=>t+directional (directions 1) (fun x=>G x*directional (directions 1) q x) p) H
  rw [div,div_expand μ dG hq,div_expand μ hw hq]
  change w p*E p*conformalLaplacian μ q p+conformalDot μ (fun x=>w x*E x) q p =
    _*E p+_
  rw [dot_mul_left μ hw eD]
  have H:conformalDot μ E q p=conformalDot μ q q p*deriv expNegInvGlue (q p-B):=by
    unfold conformalDot dxConformal dyConformal
    rw [D 0,D 1]
    ring
  rw [H]
  ring

/-- Strictly positive zeroth-order coefficient excludes any violation
of the bound, including limits at degenerate rods. The normal trace
condition is on a true smooth weighted current, not on a prescribed
solution of the singular drift equation. -/
theorem weighted_positive_part_maximum {μ B a b c d:ℝ}(B0:0≤B)(ab:a<b)(cd:c<d)
    {w q C:Plane→ℝ}
    (qreg:∀p∈orbitRect a b c d,ContDiffAt ℝ 2 q p)
    (wreg:∀p∈Ioo a b×ˢIoo c d,DifferentiableAt ℝ w p)
    (wpos:∀p∈Ioo a b×ˢIoo c d,0<w p)
    (Cpos:∀p∈Ioo a b×ˢIoo c d,0<C p)
    (pde:∀p∈Ioo a b×ˢIoo c d,conformalDiv μ w q p=w p*q p*C p)
    (Jreg:∀i,∀p∈orbitRect a b c d,ContDiffAt ℝ 1 (positivePartCurrent μ B w q i) p)
    (xzero:∀y∈Icc c d,positivePartCurrent μ B w q 0 (a,y)=0∧positivePartCurrent μ B w q 0 (b,y)=0)
    (yzero:∀x∈Icc a b,positivePartCurrent μ B w q 1 (x,c)=0∧positivePartCurrent μ B w q 1 (x,d)=0):
    ∀p∈orbitRect a b c d,q p≤B := by
  let Ω:=Ioo a b×ˢIoo c d
  let D:=orbitRect a b c d
  let J:=positivePartCurrent μ B w q
  have sub:Ω⊆D:=Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have reg(i:Fin 2):ContDiffOn ℝ 1 (fun p=>1*J i p) Ω:=by
    simp only [one_mul]
    exact fun p hp=>(Jreg i p (sub hp)).contDiffWithinAt
  have X(p:Plane)(hp:p∈Ω):
      weightedDivergence directions (fun _ _=>1) J p=
        w p*q p*C p*expNegInvGlue (q p-B)+
          w p*conformalDot μ q q p*deriv expNegInvGlue (q p-B):=by
    rw [positivePart_divergence (wreg p hp) (qreg p (sub hp)),pde p hp]
  have der(z:ℝ):0≤deriv expNegInvGlue z:=expNegInvGlue.monotone.deriv_nonneg
  have dot(p:Plane):0≤conformalDot μ q q p:=by
    unfold conformalDot
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have nn:∀p∈Ω,0≤weightedDivergence directions (fun _ _=>1) J p:=by
    intro p hp
    rw [X p hp]
    have A:0≤w p*q p*C p*expNegInvGlue (q p-B):=by
      by_cases h:q p≤B
      · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]
      · have qp:0≤q p:=B0.trans (lt_of_not_ge h).le
        exact mul_nonneg (mul_nonneg (mul_nonneg (wpos p hp).le qp) (Cpos p hp).le)
          (expNegInvGlue.nonneg _)
    exact add_nonneg A (mul_nonneg (mul_nonneg (wpos p hp).le (dot p)) (der _))
  have z:=nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    (reg 0) (reg 1) nn (zero_normal_trace_collar_flux ab cd Jreg xzero yzero)
  have upper:∀p∈Ω,q p≤B:=by
    intro p hp
    by_contra! h
    have A:0<w p*q p*C p*expNegInvGlue (q p-B):=
      mul_pos (mul_pos (mul_pos (wpos p hp) (B0.trans_lt h)) (Cpos p hp))
        (expNegInvGlue.pos_of_pos (sub_pos.mpr h))
    have V:=z p hp
    rw [X p hp] at V
    have n:0≤w p*conformalDot μ q q p*deriv expNegInvGlue (q p-B):=
      mul_nonneg (mul_nonneg (wpos p hp).le (dot p)) (der _)
    linarith only [A,n,V]
  have cdq:ContinuousOn q D:=fun p hp=>(qreg p hp).continuousAt.continuousWithinAt
  have dense:D⊆closure Ω:=by
    simp [D,Ω,orbitRect,closure_prod_eq,closure_Ioo ab.ne,closure_Ioo cd.ne,Subset.rfl]
  intro p hp
  letI : NeBot (𝓝[Ω] p):=mem_closure_iff_nhdsWithin_neBot.mp (dense hp)
  have E:∀ᶠ z in 𝓝[Ω] p,q z≤B:=
    (show ∀ᶠ z in 𝓝[Ω] p,z∈Ω from self_mem_nhdsWithin).mono upper
  exact le_of_tendsto ((qreg p hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) E

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
