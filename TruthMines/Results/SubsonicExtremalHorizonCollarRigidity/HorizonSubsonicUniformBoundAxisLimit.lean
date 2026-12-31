/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundAxisLinear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extending perpendicular subsonicity to every direction at an axis

A true tangent curve is obtained using the native normal projection.
The scaled generator tends to the nonzero actual infinitesimal
isotropy vector. Orthogonal projection against this scaled generator
and continuity then give the sharp limiting bound for k at an axis.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma uniform_section_positive {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {q : E4} (hq : q∈S.crossSection) {w : E4}
    (hw : dot4 (S.gradR q) w=0) (hn : w≠0) : 0<sectionForm g q w w := by
  have hx : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨?_,?_⟩
    · rw [proj4_embed4];exact hq.1
    · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
  apply hg.section_spacelike _ hx w
  · rwa [proj4_embed4]
  · exact hn

lemma uniform_section_nonneg {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {q : E4} (hq : q∈S.crossSection) {w : E4}
    (hw : dot4 (S.gradR q) w=0) : 0≤sectionForm g q w w := by
  by_cases hn : w=0
  · subst w;simp [sectionForm,form,embed4_zero_zero]
  · exact (uniform_section_positive hg hq hw hn).le

lemma uniform_section_symm {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {q : E4} (hq : q∈S.crossSection) (u w : E4) : sectionForm g q u w=sectionForm g q w u := by
  have hx : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨?_,?_⟩
    · rw [proj4_embed4];exact hq.1
    · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
  exact form_symm (hg.symmetric _ hx) _ _

lemma uniform_section_sub_left (g : MetricField) (q u v w : E4) :
    sectionForm g q (u-v) w=sectionForm g q u w-sectionForm g q v w := by
  unfold sectionForm
  rw [sub_eq_add_neg,← neg_one_smul ℝ v,embed4_zero_add,embed4_zero_smul,form_add_left,form_smul_left]
  ring

lemma uniform_section_smul_left (g : MetricField) (q u w : E4) (c : ℝ) :
    sectionForm g q (c • u) w=c*sectionForm g q u w := by
  unfold sectionForm
  rw [embed4_zero_smul,form_smul_left]

lemma uniform_section_tendsto {α : Type*} {l : Filter α} {S : HorizonShell4} {Ω δ : ℝ}
    {g : MetricField} {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {q : E4} (hq : q∈S.crossSection) {Q U V : α→E4} {u v : E4}
    (hQ : Tendsto Q l (𝓝 q)) (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun t=>sectionForm g (Q t) (U t) (V t)) l (𝓝 (sectionForm g q u v)) := by
  have hx : embed4 0 q∈S.collar S.r₀ := by
    refine ⟨?_,?_⟩
    · rw [proj4_embed4];exact hq.1
    · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
  have emb {X : α→E4} {x : E4} (h : Tendsto X l (𝓝 x)) :
      Tendsto (fun t=>embed4 0 (X t)) l (𝓝 (embed4 0 x)) := by
    simpa only [Function.comp_def,uniformEmbed4_apply] using uniformEmbed4.continuous.continuousAt.tendsto.comp h
  have hG (i j : I) : Tendsto (fun t=>g (embed4 0 (Q t)) i j) l (𝓝 (g (embed4 0 q) i j)) :=
    ((hg.smooth i j).continuousOn.continuousAt ((S.collar_isOpen S.r₀).mem_nhds hx)).tendsto.comp (emb hQ)
  have hX (i : I) : Tendsto (fun t=>embed4 0 (U t) i) l (𝓝 (embed4 0 u i)) :=
    (continuous_apply i).continuousAt.tendsto.comp (emb hU)
  have hY (i : I) : Tendsto (fun t=>embed4 0 (V t) i) l (𝓝 (embed4 0 v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp (emb hV)
  unfold sectionForm form
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  exact ((hG i j).mul (hX i)).mul (hY j)

lemma uniform_axis_curve (S : HorizonShell4) {q u : E4} (hq : q∈S.crossSection)
    (hu : dot4 (S.gradR q) u=0) :
    HasDerivAt (fun t : ℝ=>S.normalProjection (q+t • u)) u 0 := by
  have hline : HasDerivAt (fun t : ℝ=>q+t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add q)
  have hN : HasFDerivAt S.normalProjection (S.normalProjectionDerivative q) (q+0 • u) := by
    simpa only [zero_smul,add_zero] using S.normalProjection_hasFDerivAt_section hq
  have h := hN.comp_hasDerivAt 0 hline
  have he : S.normalProjectionDerivative q u=u := by
    unfold HorizonShell4.normalProjectionDerivative
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,S.gradR_fderiv_apply,hu,zero_smul,sub_zero]
  rwa [he] at h

lemma uniform_exists_perp (S : HorizonShell4) (g : MetricField) (q Z : E4) :
    ∃ w : E4, w≠0 ∧ dot4 (S.gradR q) w=0 ∧ sectionForm g q Z w=0 := by
  let F : E4→ₗ[ℝ] ℝ×ℝ :=
    { toFun := fun w=>(dot4 (S.gradR q) w,sectionForm g q Z w)
      map_add' := by
        intro u v
        apply Prod.ext
        · simp [dot4,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        · simp [sectionForm,form,embed4_zero_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        apply Prod.ext
        · change dot4 (S.gradR q) (c • u)=c*dot4 (S.gradR q) u
          unfold dot4
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Pi.smul_apply,smul_eq_mul]
          ring
        · change sectionForm g q Z (c • u)=c*sectionForm g q Z u
          unfold sectionForm form
          rw [embed4_zero_smul]
          simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring }
  have h : ¬ Function.Injective F := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [E4,I4,Module.finrank_fintype_fun_eq_card,Module.finrank_prod,Module.finrank_self] at hh
  push_neg at h
  obtain ⟨u,v,huv,hne⟩ := h
  have hzero : F (u-v)=0 := by rw [map_sub,huv,sub_self]
  exact ⟨u-v,sub_ne_zero.mpr hne,congrArg Prod.fst hzero,congrArg Prod.snd hzero⟩

lemma uniform_margin_le_one {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) :
    δ≤1 := by
  obtain ⟨q,hq,hr,hne⟩ := S.rot_effective Real.pi ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  have hq' : q∈S.crossSection := ⟨hq,hr⟩
  have hz : S.rotGen q≠0 := fun h=>hne (uniform_axis_fixed S hq h Real.pi)
  obtain ⟨w,hwn,hw,hZw⟩ := uniform_exists_perp S g q (S.rotGen q)
  have hpositive := uniform_section_positive hg hq' hw hwn
  have h := (sq_nonneg (sectionForm g q (k q) w)).trans (hg.subsonic_perp_twist q hq' hz w hw hZw)
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hn) (hg.pos_Γ q hq')) hpositive)

theorem uniform_axis_k_norm {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    (hΩ : Ω≠0) {q : E4} (hq : q∈S.crossSection) (hz : S.rotGen q=0) :
    sectionForm g q (k q) (k q)≤(1-δ)*Γ q := by
  obtain ⟨u,hu,hB⟩ := uniform_axis_generator_nontrivial_tangent S hq hz
  let B := fderiv ℝ S.rotGen q u
  let Q := fun t : ℝ=>S.normalProjection (q+t • u)
  let V := fun t : ℝ=>t⁻¹ • S.rotGen (Q t)
  let l := 𝓝[≠] (0:ℝ)
  have hQ0 : Q 0=q := by simp [Q,S.normalProjection_section hq]
  have hQd : HasDerivAt Q u 0 := uniform_axis_curve S hq hu
  have hQt : Tendsto Q l (𝓝 q) := by
    have h := hQd.continuousAt.tendsto.mono_left (show l≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    rwa [hQ0] at h
  have hQmem : ∀ᶠ t in l, Q t∈S.crossSection := by
    have hc : ContinuousAt (fun t:ℝ=>q+t • u) 0 := by fun_prop
    have hmem := hc.preimage_mem_nhds (show S.U_shell∈𝓝 (q+0 • u) from
      by simpa only [zero_smul,add_zero] using S.isOpen_shell.mem_nhds hq.1)
    filter_upwards [hmem.filter_mono (show l≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)] with t ht
    exact S.normalProjection_mem ht
  have hZdiff : DifferentiableAt ℝ S.rotGen (Q 0) := by
    rw [hQ0]
    exact ((uniform_rotGen_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hZd := hZdiff.hasFDerivAt.comp_hasDerivAt 0 hQd
  have hVt : Tendsto V l (𝓝 B) := by
    simpa only [Function.comp_def,hQ0,hz,zero_add,sub_zero,B,V,l] using hZd.tendsto_slope_zero
  have hBt : dot4 (S.gradR q) B=0 := uniform_axis_B_tangent S hq hz hu
  have hBk : sectionForm g q (k q) B=0 := uniform_axis_B_perp_k hg hΩ hq hz hu
  have hBV : 0<sectionForm g q B B := uniform_section_positive hg hq hBt hB
  have hkC : ContinuousAt k q :=
    ((contDiffOn_pi.2 hg.smooth_k).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).continuousAt
  have hkt : Tendsto (fun t=>k (Q t)) l (𝓝 (k q)) := hkC.tendsto.comp hQt
  have hΓt : Tendsto (fun t=>Γ (Q t)) l (𝓝 (Γ q)) :=
    (hg.smooth_Γ.continuousOn.continuousAt (S.isOpen_shell.mem_nhds hq.1)).tendsto.comp hQt
  let a := fun t=>sectionForm g (Q t) (k (Q t)) (V t)/sectionForm g (Q t) (V t) (V t)
  have hat : Tendsto a l (𝓝 0) := by
    have h := (uniform_section_tendsto hg hq hQt hkt hVt).div
      (uniform_section_tendsto hg hq hQt hVt hVt) hBV.ne'
    simpa only [a,hBk,zero_div] using h
  let W := fun t=>k (Q t)-a t • V t
  have hWt : Tendsto W l (𝓝 (k q)) := by
    simpa only [W,zero_smul,sub_zero] using hkt.sub (hat.smul hVt)
  have hVne : ∀ᶠ t in l,V t≠0 := hVt.eventually (eventually_ne_nhds hB)
  have htne : ∀ᶠ t in l,t≠0 := eventually_mem_nhdsWithin
  have hineq : ∀ᶠ t in l, (sectionForm g (Q t) (k (Q t)) (W t))^2≤
      (1-δ)*Γ (Q t)*sectionForm g (Q t) (W t) (W t) := by
    filter_upwards [hQmem,hVne,htne] with t hqt hv ht
    let x := Q t
    let v := V t
    let w := W t
    have hvT : dot4 (S.gradR x) v=0 := by
      change S.gradR x ⬝ᵥ (t⁻¹ • S.rotGen x)=0
      rw [dotProduct_smul,smul_eq_mul,← dot4_eq_dotProduct,uniform_rotGen_tangent S hqt.1,mul_zero]
    have hkT := hg.tangent_k x hqt.1
    have hwT : dot4 (S.gradR x) w=0 := by
      change S.gradR x ⬝ᵥ (k x-a t • v)=0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,← dot4_eq_dotProduct,← dot4_eq_dotProduct,hkT,hvT,mul_zero,sub_zero]
    have hvpos : 0<sectionForm g x v v := uniform_section_positive hg hqt hvT hv
    have hWV : sectionForm g x v w=0 := by
      rw [uniform_section_symm hg hqt v w]
      change sectionForm g x (k x-a t • v) v=0
      rw [uniform_section_sub_left,uniform_section_smul_left]
      change sectionForm g x (k x) v-
        (sectionForm g x (k x) v/sectionForm g x v v)*sectionForm g x v v=0
      rw [div_mul_cancel₀ _ hvpos.ne',sub_self]
    have hZv : S.rotGen x=t • v := by
      change _=t • (t⁻¹ • S.rotGen x)
      rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
    have hZ0 : S.rotGen x≠0 := fun h=>hv (by dsimp [v,V,x];rw [h,smul_zero])
    have hZw : sectionForm g x (S.rotGen x) w=0 := by
      rw [hZv,uniform_section_smul_left,hWV,mul_zero]
    exact hg.subsonic_perp_twist x hqt hZ0 w hwT hZw
  have hlim := le_of_tendsto_of_tendsto
    ((uniform_section_tendsto hg hq hQt hkt hWt).pow 2)
    ((tendsto_const_nhds.mul hΓt).mul (uniform_section_tendsto hg hq hQt hWt hWt)) hineq
  by_cases hk0 : k q=0
  · have hδle := uniform_margin_le_one hg
    rw [hk0]
    have hz0 : sectionForm g q 0 0=0 := by simp [sectionForm,form,embed4_zero_zero]
    rw [hz0]
    exact mul_nonneg (sub_nonneg.mpr hδle) (hg.pos_Γ q hq).le
  · have hkk := uniform_section_positive hg hq (hg.tangent_k q hq.1) hk0
    rw [pow_two] at hlim
    exact le_of_mul_le_mul_right hlim hkk

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
