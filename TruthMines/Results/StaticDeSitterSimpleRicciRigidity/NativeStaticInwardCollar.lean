/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInwardHalfSpaceFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Local inward flow collar in genuine half-space coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped ContDiff Topology

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The actual transverse Jacobian of a boundary-origin flow is invertible. -/
theorem inward_collar_jacobian {b : E} {H : (ℝ×E)→(ℝ×E)}
    (hH : DifferentiableAt ℝ H (0,b)) (v : ℝ×E) (hv : 0<v.1)
    (ht : HasDerivAt (fun t=>H (t,b)) v 0)
    (hface : (fun y=>H (0,y)) =ᶠ[𝓝 b] fun y=>(0,y)) :
    Function.Bijective (fderiv ℝ H (0,b)) := by
  let L := fderiv ℝ H (0,b)
  have hL := hH.hasFDerivAt
  have hL1 : L (1,0)=v := by
    have hc := hL.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) b))
    exact hc.unique ht
  have hL2 (y : E) : L (0,y)=(0,y) := by
    have hh := hL.comp b (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) b)
    have h2 := (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) b).congr_of_eventuallyEq hface
    exact congrArg (fun A=>A y) (hh.unique h2)
  have hLe (z : ℝ×E) : L z=z.1 • v+(0,z.2) := by
    have he : z=z.1 • (1,(0:E)) + (0,z.2) := by ext <;> simp
    calc
      L z=L (z.1 • (1,(0:E))+(0,z.2)) := congrArg L he
      _=z.1 • v+(0,z.2) := by rw [map_add,map_smul,hL1,hL2]
  constructor
  · intro z w h
    have h' : z.1 • v+(0,z.2)=w.1 • v+(0,w.2) := by
      rw [←hLe,←hLe]; exact h
    have hh := congrArg Prod.fst h'
    change z.1*v.1+0=w.1*v.1+0 at hh
    have hf : z.1=w.1 := mul_right_cancel₀ hv.ne' (by simpa only [add_zero] using hh)
    have hs := congrArg Prod.snd h'
    change z.1 • v.2+z.2=w.1 • v.2+w.2 at hs
    rw [hf] at hs
    exact Prod.ext hf (add_left_cancel hs)
  · intro w
    let t := w.1/v.1
    let y := w.2-t • v.2
    refine ⟨(t,y),?_⟩
    change L (t,y)=w
    rw [hLe]
    apply Prod.ext
    · change t*v.1+0=w.1
      dsimp [t]; field_simp; ring
    · change t • v.2+y=w.2
      simp [y]

/-- An actual local homeomorphism with a boundary face fixed pointwise.
    The map is C¹ on a signed open box; on the inward side the literal
    vector field equation holds and the initial face has smooth germs. -/
theorem inward_halfSpace_collar [FiniteDimensional ℝ E] (X : (ℝ×E)→(ℝ×E))
    (hX : ContDiffOn ℝ ∞ X (positiveHalfSpace E)) (b : E)
    (hXb : 0<(X (0,b)).1) {R : ℝ} (hR : 0<R) :
    ∃ (P : OpenPartialHomeomorph (ℝ×E) (ℝ×E)) (ρ : ℝ),
      0<ρ ∧ (0,b)∈P.source ∧ P.source⊆ball (0,b) ρ ∧
      P (0,b)=(0,b) ∧
      ContDiffOn ℝ 1 P (ball (0,b) ρ) ∧
      (∀ z∈ball (0,b) ρ, P z∈ball (0,b) R ∧
        (0≤(P z).1 ↔ 0≤z.1) ∧ (0<(P z).1 ↔ 0<z.1)) ∧
      (∀ y∈ball b ρ, P (0,y)=(0,y)) ∧
      (∀ z∈ball (0,b) ρ, 0≤z.1 →
        HasDerivAt (fun t=>P (t,z.2)) (X (P z)) z.1) ∧
      (∀ y∈ball b ρ, ContDiffWithinAt ℝ ∞ P
        (ball (0,b) ρ ∩ positiveHalfSpace E) (0,y)) := by
  obtain ⟨φ,δ,r,hδ,hr,hC,hzero,hactual,hSmooth⟩ :=
    inward_halfSpace_smooth_initial_flow X hX (a:=(0,b)) ⟨le_rfl,mem_univ _⟩ hXb
  let H : (ℝ×E)→(ℝ×E) := fun z=>φ z.1 (0,z.2)
  let O : Set (ℝ×E) := Ioo (-δ) δ ×ˢ ball b r
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have hbO : (0,b)∈O := ⟨⟨by linarith,hδ⟩,mem_ball_self hr⟩
  have hm (y : E) (hy : y∈ball b r) : ((0:ℝ),y)∈ball (0,b) r := by
    simpa only [mem_ball,dist_prod_same_left] using hy
  have hH : ContDiffOn ℝ 1 H O := by
    apply hC.comp (f:=fun z : ℝ×E=>(z.1,((0:ℝ),z.2))) (s:=O)
    · exact (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
    · exact fun z hz=>⟨hz.1,hm _ hz.2⟩
  have hHb : H (0,b)=(0,b) := hzero _ (mem_ball_self hr)
  have hface : (fun y=>H (0,y))=ᶠ[𝓝 b] fun y=>(0,y) := by
    filter_upwards [ball_mem_nhds b hr] with y hy
    exact hzero _ (hm y hy)
  have hD0 : HasDerivAt (fun t=>H (t,b)) (X (0,b)) 0 := by
    have hh := (hactual (0,b) ⟨mem_ball_self hr,le_rfl,mem_univ _⟩ 0 ⟨le_rfl,hδ⟩).2.2
    simpa only [hzero _ (mem_ball_self hr)] using hh
  have hH₀ := hH.contDiffAt (hO.mem_nhds hbO)
  have hbij := inward_collar_jacobian (hH₀.differentiableAt (by simp)) (X (0,b))
    hXb hD0 hface
  let L := (LinearEquiv.ofBijective (fderiv ℝ H (0,b)).toLinearMap hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt H (L : (ℝ×E)→L[ℝ](ℝ×E)) (0,b) := by
    convert (hH₀.differentiableAt (by simp)).hasFDerivAt using 1
    ext z <;> rfl
  let Q := hH₀.toOpenPartialHomeomorph H hL (by simp)
  have hbQ : (0,b)∈Q.source := hH₀.mem_toOpenPartialHomeomorph_source hL (by simp)
  let a : (ℝ×E)→ℝ := fun z=>(fderiv ℝ H z (1,0)).1
  have ha : ContinuousOn a O := continuous_fst.comp_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const)
  have hab : 0<a (0,b) := by
    have hc := (hH₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) b))
    have he := hc.unique hD0
    simpa only [a,he] using hXb
  have hOp : IsOpen (O∩a ⁻¹' Ioi 0) := ha.isOpen_inter_preimage hO isOpen_Ioi
  have hOr : IsOpen (O∩H ⁻¹' ball (0,b) R) := hH.continuousOn.isOpen_inter_preimage hO isOpen_ball
  have hN : (O∩a ⁻¹' Ioi 0) ∩ (O∩H ⁻¹' ball (0,b) R)∈𝓝 (0,b) :=
    (hOp.inter hOr).mem_nhds ⟨⟨hbO,hab⟩,hbO,by rw [mem_preimage,hHb]; exact mem_ball_self hR⟩
  obtain ⟨ρ,hρ,hρN⟩ := Metric.mem_nhds_iff.mp hN
  let P := Q.restrOpen (ball (0,b) ρ) isOpen_ball
  have hPH : (P : (ℝ×E)→(ℝ×E))=H := rfl
  have hρO : ball (0,b) ρ⊆O := fun z hz=>(hρN hz).1.1
  refine ⟨P,ρ,hρ,⟨hbQ,mem_ball_self hρ⟩,inter_subset_right,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [hPH]; exact hHb
  · rw [hPH]; exact hH.mono hρO
  · intro z hz
    have hzO := hρO hz
    have hzR : H z∈ball (0,b) R := (hρN hz).2.2
    have hfacez : H (0,z.2)=(0,z.2) := hzero _ (hm _ hzO.2)
    let g : ℝ→ℝ := fun t=>(H (t,z.2)).1
    have hgz : g 0=0 := congrArg Prod.fst hfacez
    have hbint : ∀ t∈Icc (min 0 z.1) (max 0 z.1), (t,z.2)∈ball (0,b) ρ := by
      intro t ht
      rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hz ⊢
      refine ⟨lt_of_le_of_lt ?_ hz.1,hz.2⟩
      rw [abs_le]
      exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans ht.1,
        ht.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    have hgd : ∀ t∈Icc (min 0 z.1) (max 0 z.1), HasDerivAt g (a (t,z.2)) t := by
      intro t ht
      have hq := hbint t ht
      have hc : HasFDerivAt H (fderiv ℝ H (t,z.2)) (t,z.2) :=
        ((hH.contDiffAt (hO.mem_nhds (hρO hq))).differentiableAt (by simp : (1:ℕ∞ω)≠0)).hasFDerivAt
      have hm' : HasDerivAt (fun s : ℝ=>(s,z.2)) (1,0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z.2)
      have h1 : HasDerivAt (fun s=>H (s,z.2)) (fderiv ℝ H (t,z.2) (1,0)) t :=
        hc.comp_hasDerivAt_of_eq t hm' rfl
      exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t h1
    have hmono : StrictMonoOn g (Icc (min 0 z.1) (max 0 z.1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun t ht=>(hgd t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [(hgd t (interior_subset ht)).deriv]
        exact (hρN (hbint t (interior_subset ht))).1.2
    have h0 : (0:ℝ)∈Icc (min 0 z.1) (max 0 z.1) := ⟨min_le_left _ _,le_max_left _ _⟩
    have h1 : z.1∈Icc (min 0 z.1) (max 0 z.1) := ⟨min_le_right _ _,le_max_right _ _⟩
    rw [hPH]
    refine ⟨hzR,?_⟩
    change (0≤g z.1↔0≤z.1) ∧ (0<g z.1↔0<z.1)
    exact ⟨by simpa only [hgz] using hmono.le_iff_le h0 h1,
      by simpa only [hgz] using hmono.lt_iff_lt h0 h1⟩
  · intro y hy
    rw [hPH]
    have hq : ((0:ℝ),y)∈ball (0,b) ρ := by simpa only [mem_ball,dist_prod_same_left] using hy
    exact hzero _ (hm _ (hρO hq).2)
  · intro z hz ht
    rw [hPH]
    have hq := hρO hz
    exact (hactual (0,z.2) ⟨hm _ hq.2,le_rfl,mem_univ _⟩ z.1 ⟨ht,hq.1.2⟩).2.2
  · intro y hy
    rw [hPH]
    have hq : ((0:ℝ),y)∈ball (0,b) ρ := by simpa only [mem_ball,dist_prod_same_left] using hy
    have hy' := (hρO hq).2
    have hh := hSmooth (0,y) ⟨hm _ hy',le_rfl,mem_univ _⟩
    let J : (ℝ×E)→(ℝ×(ℝ×E)) := fun z=>(z.1,((0:ℝ),z.2))
    have hJ : ContDiff ℝ ∞ J :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have hmap : MapsTo J (ball (0,b) ρ∩positiveHalfSpace E)
        (Ico 0 δ ×ˢ (ball (0,b) r∩positiveHalfSpace E)) := by
      intro z hz
      exact ⟨⟨hz.2.1,(hρO hz.1).1.2⟩,hm _ (hρO hz.1).2,le_rfl,mem_univ _⟩
    exact hh.comp (f:=J) (0,y) hJ.contDiffWithinAt hmap

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
