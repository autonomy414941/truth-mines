/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteEvenPeriodicRadialHolder
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Local finite-order even radial lifting

A smooth odd cutoff of arcsine, composed with sine and cosine,
places a real local even field in the actual even-even periodic
Hölder space. The local lift is recovered by a literal affine
change in the tangential variable. This uses the finite-jet
radial theorem, not an analytic regularity assumption on the data.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped NNReal ContDiff Topology BoundedContinuousFunction
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem exists_odd_arcsin_cutoff:
    ∃ψ:ℝ→ℝ,ContDiff ℝ ∞ ψ∧(∀t,ψ (-t)= -ψ t)∧
      ∀t∈Icc (-(1:ℝ)/2) (1/2),ψ t=Real.arcsin t:=by
  obtain ⟨g,hg,_,he⟩:=exists_compact_smooth_extension
    (K:=Icc (-(1:ℝ)/2) (1/2)) (U:=Ioo (-1:ℝ) 1) isCompact_Icc isOpen_Ioo
    (by intro t ht;exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (f:=Real.arcsin) (fun t ht=>Real.contDiffAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))
  let ψ:=fun t:ℝ=>(g t-g (-t))/2
  refine ⟨ψ,(hg.sub (hg.comp contDiff_id.neg)).div_const _,?_,?_⟩
  · intro t
    simp only [ψ,neg_neg]
    ring
  · intro t ht
    have hm: -t∈Icc (-(1:ℝ)/2) (1/2):=⟨by linarith [ht.2],by linarith [ht.1]⟩
    change (g t-g (-t))/2=Real.arcsin t
    rw [(he t ht).eq_of_nhds,(he (-t) hm).eq_of_nhds,Real.arcsin_neg]
    ring

private theorem odd_arcsin_sin_local {ψ:ℝ→ℝ}
    (hψ:∀t∈Icc (-(1:ℝ)/2) (1/2),ψ t=Real.arcsin t){t:ℝ}(ht:|t|≤1/4):
    ψ (Real.sin t)=t:=by
  have hs:|Real.sin t|≤1/2:=Real.abs_sin_le_abs.trans (ht.trans (by norm_num))
  have hmem:Real.sin t∈Icc (-(1:ℝ)/2) (1/2):=by
    have H:=abs_le.mp hs
    exact ⟨by linarith [H.1],H.2⟩
  rw [hψ _ hmem,Real.arcsin_sin]
  · linarith [(abs_le.mp ht).1,Real.pi_gt_three]
  · linarith [(abs_le.mp ht).2,Real.pi_gt_three]

private theorem smooth_biperiodic_jet_bound (φ:ℝ×ℝ→ℝ×ℝ)(hφ:ContDiff ℝ ∞ φ)
    (hx:∀x y,φ (x+2*Real.pi,y)=φ (x,y))
    (hy:∀x y,φ (x,y+2*Real.pi)=φ (x,y))(m:ℕ):
    ∃B≥0,∀j≤m,∀z,‖iteratedFDeriv ℝ j φ z‖≤B:=by
  let P:=2*Real.pi
  have hP:0<P:=by dsimp [P];positivity
  let K:Set (ℝ×ℝ):=Icc 0 P×ˢ Icc 0 P
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have H(j:Fin (m+1)):∃C≥0,∀z:ℝ×ℝ,‖iteratedFDeriv ℝ j.val φ z‖≤C:=by
    have hxj(y:ℝ):Function.Periodic (fun x=>iteratedFDeriv ℝ j.val φ (x,y)) P:=by
      intro x
      have he:(fun z:ℝ×ℝ=>φ (z+(P,0)))=φ:=funext fun z=>by
        rw [show z+(P,0)=(z.1+P,z.2) by apply Prod.ext <;> simp]
        exact hx z.1 z.2
      have hd:=congrFun (congrArg (iteratedFDeriv ℝ j.val) he) (x,y)
      rw [iteratedFDeriv_comp_add_right] at hd
      simpa using hd
    have hyj(x:ℝ):Function.Periodic (fun y=>iteratedFDeriv ℝ j.val φ (x,y)) P:=by
      intro y
      have he:(fun z:ℝ×ℝ=>φ (z+(0,P)))=φ:=funext fun z=>by
        rw [show z+(0,P)=(z.1,z.2+P) by apply Prod.ext <;> simp]
        exact hy z.1 z.2
      have hd:=congrFun (congrArg (iteratedFDeriv ℝ j.val) he) (x,y)
      rw [iteratedFDeriv_comp_add_right] at hd
      simpa using hd
    obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn
      (hφ.continuous_iteratedFDeriv (show (j.val:ℕ∞ω)≤∞ by simp)).continuousOn
    refine ⟨max C 0,le_max_right _ _,?_⟩
    intro z
    let a:=⌊z.1/P⌋
    let b:=⌊z.2/P⌋
    let w:ℝ×ℝ:=(z.1-a*P,z.2-b*P)
    have hw:w∈K:=⟨⟨Int.sub_floor_div_mul_nonneg _ hP,(Int.sub_floor_div_mul_lt _ hP).le⟩,
      ⟨Int.sub_floor_div_mul_nonneg _ hP,(Int.sub_floor_div_mul_lt _ hP).le⟩⟩
    have he:iteratedFDeriv ℝ j.val φ z=iteratedFDeriv ℝ j.val φ w:=by
      calc
        _=iteratedFDeriv ℝ j.val φ (z.1-a*P,z.2):=((hxj z.2).sub_int_mul_eq a).symm
        _=_:=((hyj (z.1-a*P)).sub_int_mul_eq b).symm
    rw [he]
    exact (hC w hw).trans (le_max_left _ _)
  choose C hC hbound using H
  refine ⟨∑j:Fin (m+1),C j,Finset.sum_nonneg fun j _=>hC j,?_⟩
  intro j hj z
  let l:Fin (m+1):=⟨j,by omega⟩
  exact (hbound l z).trans (Finset.single_le_sum (f:=C) (fun i _=>hC i) (Finset.mem_univ l))

private theorem exists_biperiodic_comp_bound (φ:ℝ×ℝ→ℝ×ℝ)(hφ:ContDiff ℝ ∞ φ)
    (hx:∀x y,φ (x+2*Real.pi,y)=φ (x,y))
    (hy:∀x y,φ (x,y+2*Real.pi)=φ (x,y))(m:ℕ)(α:ℝ≥0)(hα:α≤1):
    ∃C≥0,∀u:BoundedHolder (ℝ×ℝ) ℝ m α,
      ∃v:BoundedHolder (ℝ×ℝ) ℝ m α,(v:ℝ×ℝ→ℝ)=(u:ℝ×ℝ→ℝ)∘φ∧‖v‖≤C*‖u‖:=by
  obtain ⟨B,hB,hj⟩:=smooth_biperiodic_jet_bound φ hφ hx hy (m+1)
  have hb:=Real.coe_toNNReal B hB
  have hl:LipschitzWith B.toNNReal φ:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (hφ.differentiable (by simp))
    intro z
    rw [←NNReal.coe_le_coe,coe_nnnorm,hb,←norm_iteratedFDeriv_one]
    exact hj 1 (by omega) z
  let v:=BoundedHolder.ofFun φ (hasBoundedHolder_of_derivative_bound hα
    (hφ.of_le (by simp)) B.toNNReal (by simpa only [hb] using hj) :
      HasBoundedHolder m α φ)
  have hv:(v:ℝ×ℝ→ℝ×ℝ)=φ:=BoundedHolder.coe_ofFun _ _
  let D:=max 1 (2*‖v‖)
  have hD:1≤D:=le_max_left _ _
  have hφ':HolderJetBoundsOn m α D φ univ:=by
    rw [←hv]
    have hh:=HolderJetBoundsOn.ofBoundedHolder v hα
    refine ⟨hh.smooth,fun j hj x hx=>(hh.norm_le j hj x hx).trans (le_max_right _ _),?_⟩
    intro j hj x hx y hy
    exact (hh.norm_sub_le j hj x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨K,hK,hcomp⟩:=HolderJetBoundsOn.exists_comp_bound
    (E:=ℝ×ℝ) (F:=ℝ×ℝ) (G:=ℝ) m α D B.toNNReal hD
  refine ⟨2*K,by positivity,?_⟩
  intro u
  have h:=hcomp hφ' hl.lipschitzOnWith (mapsTo_univ _ _) (by positivity)
    (HolderJetBoundsOn.ofBoundedHolder u hα)
  exact ⟨ofJetBounds h (by positivity),coe_ofJetBounds _ _,(norm_ofJetBounds_le _ _).trans_eq (by ring)⟩

private def reflectFirstCLM:(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem reflectFirstCLM_apply(z:ℝ×ℝ):reflectFirstCLM z=(-z.1,z.2):=rfl

private theorem reflectFirstCLM_norm_le:‖reflectFirstCLM‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [reflectFirstCLM_apply,Prod.norm_def,Prod.norm_def,norm_neg,one_mul]

variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X]

omit [FiniteDimensional ℝ X] [Nontrivial X] in
private def reflectLastCLM:(X×ℝ)→L[ℝ](X×ℝ):=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (-(ContinuousLinearMap.snd ℝ X ℝ))

omit [FiniteDimensional ℝ X] [Nontrivial X] in
private theorem reflectLastCLM_apply(z:X×ℝ):reflectLastCLM z=(z.1,-z.2):=rfl

omit [FiniteDimensional ℝ X] [Nontrivial X] in
private theorem reflectLastCLM_norm_le:‖(reflectLastCLM:(X×ℝ)→L[ℝ](X×ℝ))‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [reflectLastCLM_apply,Prod.norm_def,Prod.norm_def,norm_neg,one_mul]

/-- A local genuinely even finite-order bounded Hölder representative
lifts radially through its axis without derivative or exponent loss.
The resulting bounded Hölder representative agrees on the indicated
closed cylinder; its norm is uniform in the tangential center and
in radii at most 1/4. -/
theorem exists_finiteLocal_radial_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃ C≥0,∀ (U:BoundedHolder (ℝ×ℝ) ℝ m α) (t₀ r:ℝ),0<r → r≤1/4 →
      (∀ x y, |x|≤r → |y-t₀|≤r → U (-x,y)=U (x,y)) →
      ∃V:BoundedHolder (X×ℝ) ℝ m α,
        EqOn V (radialExtend (U:ℝ×ℝ→ℝ)) {z:X×ℝ|‖z.1‖≤r∧ |z.2-t₀|≤r}∧‖V‖≤C*‖U‖:=by
  obtain ⟨ψ,hψ,hodd,hψeq⟩:=exists_odd_arcsin_cutoff
  let φ:ℝ×ℝ→ℝ×ℝ:=fun z=>(ψ (Real.sin z.1),ψ (Real.cos z.2))
  have hφ:ContDiff ℝ ∞ φ:=
    (hψ.comp (Real.contDiff_sin.comp contDiff_fst)).prodMk
      (hψ.comp (Real.contDiff_cos.comp contDiff_snd))
  have hφx(x y:ℝ):φ (x+2*Real.pi,y)=φ (x,y):=by simp [φ,Real.sin_add_two_pi]
  have hφy(x y:ℝ):φ (x,y+2*Real.pi)=φ (x,y):=by simp [φ,Real.cos_add_two_pi]
  obtain ⟨A,hA,hComp⟩:=exists_biperiodic_comp_bound φ hφ hφx hφy m α hα₁
  obtain ⟨B,hB,hLift⟩:=exists_finiteEvenPeriodic_radial_bound (X:=X) m α hα hα₁
  refine ⟨4*A*B,by positivity,?_⟩
  intro U t₀ r hr hr' heven
  let U₀:=BoundedHolder.affineHolder (ContinuousLinearMap.id ℝ (ℝ×ℝ)) (0,t₀)
    ContinuousLinearMap.norm_id_le hα₁ U
  let U₁:=BoundedHolder.affineHolder reflectFirstCLM (0,t₀) reflectFirstCLM_norm_le hα₁ U
  let E:BoundedHolder (ℝ×ℝ) ℝ m α:=(1/2:ℝ)•(U₀+U₁)
  have hE(z:ℝ×ℝ):E z=(U (z.1,z.2+t₀)+U (-z.1,z.2+t₀))/2:=by
    simp [E,U₀,U₁,reflectFirstCLM_apply,BoundedHolder.add_apply,BoundedHolder.smul_apply,
      show z+(0,t₀)=(z.1,z.2+t₀) by apply Prod.ext <;> simp]
    ring
  have hEeven(x y:ℝ):E (-x,y)=E (x,y):=by
    rw [hE,hE]
    simp only [neg_neg]
    ring
  have hEbound:‖E‖≤2*‖U‖:=by
    change ‖(1/2:ℝ)•(U₀+U₁)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    have h0:=BoundedHolder.norm_affineHolder_le (ContinuousLinearMap.id ℝ (ℝ×ℝ)) (0,t₀)
      ContinuousLinearMap.norm_id_le hα₁ U
    have h1:=BoundedHolder.norm_affineHolder_le reflectFirstCLM (0,t₀) reflectFirstCLM_norm_le hα₁ U
    have H:‖U₀+U₁‖≤4*‖U‖:=(norm_add_le _ _).trans (by
      change ‖U₀‖+‖U₁‖≤_
      linarith)
    linarith
  obtain ⟨P,hP,hPbound⟩:=hComp E
  have hPeq(z:ℝ×ℝ):P z=E (φ z):=congrFun hP z
  have hPper:P∈evenPeriodicSubmodule2 m α (2*Real.pi):=by
    apply (mem_evenPeriodicSubmodule2_iff _ _).2
    refine ⟨?_,?_,?_,?_⟩
    · intro x y;rw [hPeq,hPeq,hφx]
    · intro x y;rw [hPeq,hPeq,hφy]
    · intro x y
      rw [hPeq,hPeq]
      change E (ψ (Real.sin (-x)),ψ (Real.cos y))=E (ψ (Real.sin x),ψ (Real.cos y))
      rw [Real.sin_neg,hodd,hEeven]
    · intro x y
      rw [hPeq,hPeq]
      change E (ψ (Real.sin x),ψ (Real.cos (-y)))=E (ψ (Real.sin x),ψ (Real.cos y))
      rw [Real.cos_neg]
  let p:EvenPeriodic2 m α:=⟨P,hPper⟩
  obtain ⟨v,hv,hvbound⟩:=hLift p
  let V:=BoundedHolder.affineHolder (reflectLastCLM:(X×ℝ)→L[ℝ](X×ℝ)) (0,Real.pi/2+t₀)
    reflectLastCLM_norm_le hα₁ v
  refine ⟨V,?_,?_⟩
  · intro z hz
    change ‖z.1‖≤r∧|z.2-t₀|≤r at hz
    have hx:|‖z.1‖|≤1/4:=by rw [abs_of_nonneg (norm_nonneg z.1)];exact hz.1.trans hr'
    have hy:|z.2-t₀|≤1/4:=hz.2.trans hr'
    change V z=U (‖z.1‖,z.2)
    have H:V z=v (z.1,Real.pi/2-(z.2-t₀)):=by
      rw [BoundedHolder.affineHolder_apply,reflectLastCLM_apply]
      congr 1
      apply Prod.ext
      · simp
      · change -z.2+(Real.pi/2+t₀)=_
        ring
    rw [H,congrFun hv]
    change P (‖z.1‖,Real.pi/2-(z.2-t₀))=_
    rw [hPeq]
    change E (ψ (Real.sin ‖z.1‖),ψ (Real.cos (Real.pi/2-(z.2-t₀))))=_
    rw [Real.cos_pi_div_two_sub,odd_arcsin_sin_local hψeq hx,odd_arcsin_sin_local hψeq hy,hE]
    rw [sub_add_cancel,heven _ _ (by simpa only [abs_of_nonneg (norm_nonneg z.1)] using hz.1) hz.2]
    ring
  · calc
      ‖V‖≤2*‖v‖:=BoundedHolder.norm_affineHolder_le _ _ _ _ _
      _≤2*(B*‖p‖):=mul_le_mul_of_nonneg_left hvbound (by norm_num)
      _≤2*(B*(A*‖E‖)):=by
        gcongr
        exact hPbound
      _≤2*(B*(A*(2*‖U‖))):=by gcongr
      _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
