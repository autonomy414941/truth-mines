/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundFixedJet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# The actual skew isotropy and its fixed twist direction

All identities are obtained by differentiating the established
section isometry and the given equivariant k on the literal fixed
section point.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma uniform_variational_zero (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell)
    (u : E4) :
    HasDerivAt (fun t=>fderiv ℝ (S.rotFlow t) q u) (fderiv ℝ S.rotGen q u) 0 := by
  simpa only [S.rot_zero q hq,uniform_rot_zero_deriv S hq,ContinuousLinearMap.id_apply] using
    uniform_variational S 0 hq u

lemma uniform_axis_B_tangent (S : HorizonShell4) {q u : E4}
    (hq : q∈S.crossSection) (hz : S.rotGen q=0) (hu : dot4 (S.gradR q) u=0) :
    dot4 (S.gradR q) (fderiv ℝ S.rotGen q u)=0 := by
  let L : E4→L[ℝ]ℝ := ∑ i:I4,S.gradR q i • ContinuousLinearMap.proj i
  have hL (w : E4) : L w=dot4 (S.gradR q) w := by
    simp [L,dot4,ContinuousLinearMap.sum_apply,smul_eq_mul]
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (uniform_variational_zero S hq.1 u)
  have he : (fun t=>L (fderiv ℝ (S.rotFlow t) q u))=fun _ : ℝ=>0 := by
    funext t
    rw [hL]
    have ht := uniform_rot_deriv_tangent S t hq.1 u
    rw [uniform_axis_fixed S hq.1 hz t] at ht
    exact ht.trans hu
  simp only [Function.comp_def,he,hL] at h
  exact h.unique (hasDerivAt_const 0 _)

lemma uniform_axis_Bk_zero {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {q : E4} (hq : q∈S.crossSection) (hz : S.rotGen q=0) :
    fderiv ℝ S.rotGen q (k q)=0 := by
  have h := uniform_variational_zero S hq.1 (k q)
  have he : (fun t=>fderiv ℝ (S.rotFlow t) q (k q))=fun _ : ℝ=>k q := by
    funext t
    rw [hg.rot_equivariant_k t q hq,uniform_axis_fixed S hq.1 hz t]
  rw [he] at h
  exact h.unique (hasDerivAt_const 0 _)

lemma uniform_section_pair_deriv {g : MetricField} {q u v u' v' : E4}
    {U V : ℝ→E4} (hU0 : U 0=u) (hV0 : V 0=v)
    (hU : HasDerivAt U u' 0) (hV : HasDerivAt V v' 0) :
    HasDerivAt (fun t=>sectionForm g q (U t) (V t))
      (sectionForm g q u' v+sectionForm g q u v') 0 := by
  have hUf := uniformEmbed4.hasFDerivAt.comp_hasDerivAt 0 hU
  have hVf := uniformEmbed4.hasFDerivAt.comp_hasDerivAt 0 hV
  have hX (i : I) : HasDerivAt (fun t=>embed4 0 (U t) i) (embed4 0 u' i) 0 := by
    simpa only [Function.comp_def,uniformEmbed4_apply,ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj i : E→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hUf
  have hY (i : I) : HasDerivAt (fun t=>embed4 0 (V t) i) (embed4 0 v' i) 0 := by
    simpa only [Function.comp_def,uniformEmbed4_apply,ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj i : E→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hVf
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun (i:I) t=>
    ∑ j:I,g (embed4 0 q) i j*embed4 0 (U t) i*embed4 0 (V t) j)
    (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ)
      (A:=fun (j:I) t=>g (embed4 0 q) i j*embed4 0 (U t) i*embed4 0 (V t) j)
      (fun j _=>((hX i).const_mul _).mul (hY j)))
  unfold sectionForm form
  convert h using 1
  simp only [hU0,hV0,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma uniform_axis_B_skew {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    (hΩ : Ω≠0) {q : E4} (hq : q∈S.crossSection) (hz : S.rotGen q=0)
    (u v : E4) (hu : dot4 (S.gradR q) u=0) (hv : dot4 (S.gradR q) v=0) :
    sectionForm g q (fderiv ℝ S.rotGen q u) v+sectionForm g q u (fderiv ℝ S.rotGen q v)=0 := by
  let A := fun t=>fderiv ℝ (S.rotFlow t) q
  have hA0 (w : E4) : A 0 w=w := by
    unfold A;rw [uniform_rot_zero_deriv S hq.1,ContinuousLinearMap.id_apply]
  have h := uniform_section_pair_deriv (g:=g) (q:=q) (hA0 u) (hA0 v)
    (uniform_variational_zero S hq.1 u) (uniform_variational_zero S hq.1 v)
  have he : (fun t=>sectionForm g q (A t u) (A t v))=fun _ : ℝ=>sectionForm g q u v := by
    funext t
    have hh := uniform_section_rot_isometry hg hΩ t hq u v hu hv
    rw [uniform_axis_fixed S hq.1 hz t] at hh
    exact hh
  change HasDerivAt (fun t=>sectionForm g q (A t u) (A t v)) _ 0 at h
  rw [he] at h
  exact h.unique (hasDerivAt_const 0 _)

lemma uniform_axis_B_perp_k {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    (hΩ : Ω≠0) {q u : E4} (hq : q∈S.crossSection) (hz : S.rotGen q=0)
    (hu : dot4 (S.gradR q) u=0) :
    sectionForm g q (k q) (fderiv ℝ S.rotGen q u)=0 := by
  have h := uniform_axis_B_skew hg hΩ hq hz u (k q) hu (hg.tangent_k q hq.1)
  rw [uniform_axis_Bk_zero hg hq hz] at h
  have hzero : sectionForm g q u 0=0 := by simp [sectionForm,form,embed4_zero_zero]
  rw [hzero,add_zero] at h
  have hq0 : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨?_,?_⟩
    · rw [proj4_embed4];exact hq.1
    · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
  unfold sectionForm at ⊢ h
  rw [form_symm (hg.symmetric _ hq0)]
  exact h

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
