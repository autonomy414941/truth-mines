/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundAxisLimit
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Uniform perpendicular-twist estimate, including rotation axes

Compactness is applied to the true tangent unit sphere bundle of
the embedded section. The strict δ/2 margin separates the positive
part of the defect from the vanishing rotation covector. Homogeneity
then proves the uniform estimate in all tangent directions.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma uniform_zero_rotation_cov_bound {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    (hΩ : Ω≠0) {q w : E4} (hq : q∈S.crossSection)
    (hw : dot4 (S.gradR q) w=0) (hZw : sectionForm g q (S.rotGen q) w=0) :
    (sectionForm g q (k q) w)^2≤(1-δ)*Γ q*sectionForm g q w w := by
  by_cases hz : S.rotGen q=0
  · have hx : embed4 0 q∈S.collar S.r₀ := by
      refine ⟨?_,?_⟩
      · rw [proj4_embed4];exact hq.1
      · rw [proj4_embed4,hq.2,abs_zero];exact S.rad_pos
    have hca := sectionForm_cauchy (hg.symmetric _ hx)
      (fun _ ht hn=>uniform_section_positive hg hq ht hn) (hg.tangent_k q hq.1) hw
    exact hca.trans (mul_le_mul_of_nonneg_right (uniform_axis_k_norm hg hΩ hq hz)
      (uniform_section_nonneg hg hq hw))
  · exact hg.subsonic_perp_twist q hq hz w hw hZw

/-- Uniform scalar domination on a compact set when the zero set of the
nonnegative weight lies in the strictly negative defect region. -/
lemma uniform_compact_defect {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) {A B : X→ℝ}
    (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hBn : ∀ x∈K,0≤B x) (hz : ∀ x∈K,B x=0→A x<0) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈K,A x≤C*B x := by
  let H := K ∩ A ⁻¹' Ici 0
  have hHc : IsClosed H := hA.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici
  have hHK : H⊆K := fun _ hx=>hx.1
  have hH : IsCompact H := hK.of_isClosed_subset hHc hHK
  have hBpos (x : X) (hx : x∈H) : 0<B x := by
    apply lt_of_le_of_ne (hBn x hx.1)
    intro h
    exact (not_lt_of_ge hx.2) (hz x hx.1 h.symm)
  obtain ⟨b,hb,hbB⟩ := hH.exists_forall_le' (hB.mono hHK) hBpos
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hA).bddAbove
  let C := max M 0/b
  have hC : 0≤C := div_nonneg (le_max_right _ _) hb.le
  refine ⟨C,hC,?_⟩
  intro x hx
  by_cases ha : 0≤A x
  · have hxb := hbB x (show x∈H from ⟨hx,ha⟩)
    have hm : A x≤M := hM (mem_image_of_mem A hx)
    calc
      A x≤max M 0 := hm.trans (le_max_left _ _)
      _ = C*b := by unfold C;rw [div_mul_cancel₀ _ hb.ne']
      _ ≤ C*B x := mul_le_mul_of_nonneg_left hxb hC
  · exact (le_of_not_ge ha).trans (mul_nonneg hC (hBn x hx))

theorem horizon_subsonic_uniform_bound {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField}
    {Γ : E4→ℝ} {k : E4→E4} (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω≠0) :
    ∃ C : ℝ, 0≤C ∧ ∀ q∈S.crossSection,∀ w:E4,dot4 (S.gradR q) w=0→
      (sectionForm g q (k q) w)^2≤(1-δ/2)*Γ q*sectionForm g q w w+
        C*(sectionForm g q (S.rotGen q) w)^2 := by
  let K : Set (E4×E4) := S.crossSection ×ˢ Metric.sphere (0:E4) 1
  let D : E4×E4→ℝ := fun p=>dot4 (S.gradR p.1) p.2
  let T := K ∩ D ⁻¹' {0}
  let A : E4×E4→ℝ := fun p=>(sectionForm g p.1 (k p.1) p.2)^2-
    (1-δ/2)*Γ p.1*sectionForm g p.1 p.2 p.2
  let B : E4×E4→ℝ := fun p=>(sectionForm g p.1 (S.rotGen p.1) p.2)^2
  have hK : IsCompact K := S.compact_section.prod (isCompact_sphere _ _)
  have hD : ContinuousOn D K := by
    intro p hp
    have hq : p.1∈S.U_shell := hp.1.1
    have hG := (S.gradR_contDiffOn.continuousOn.continuousAt (S.isOpen_shell.mem_nhds hq)).comp
      continuous_fst.continuousAt
    have h : Tendsto (fun x : E4×E4=>S.gradR x.1) (𝓝[K] p) (𝓝 (S.gradR p.1)) :=
      hG.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto D (𝓝[K] p) (𝓝 (D p))
    unfold D dot4
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_apply i).continuousAt.tendsto.comp h).mul
      (((continuous_apply i).continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  have hT : IsCompact T := hK.of_isClosed_subset
    (hD.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) (fun _ h=>h.1)
  have hQ (p : E4×E4) : Tendsto Prod.fst (𝓝[K] p) (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hW (p : E4×E4) : Tendsto Prod.snd (𝓝[K] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hA : ContinuousOn A K := by
    intro p hp
    have hq : p.1∈S.crossSection := hp.1
    have hkC : ContinuousAt k p.1 :=
      ((contDiffOn_pi.2 hg.smooth_k).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).continuousAt
    have hkT := hkC.tendsto.comp (hQ p)
    have hΓT := (hg.smooth_Γ.continuousOn.continuousAt (S.isOpen_shell.mem_nhds hq.1)).tendsto.comp (hQ p)
    change Tendsto A (𝓝[K] p) (𝓝 (A p))
    exact ((uniform_section_tendsto hg hq (hQ p) hkT (hW p)).pow 2).sub
      ((tendsto_const_nhds.mul hΓT).mul (uniform_section_tendsto hg hq (hQ p) (hW p) (hW p)))
  have hB : ContinuousOn B K := by
    intro p hp
    have hq : p.1∈S.crossSection := hp.1
    have hZT := ((uniform_rotGen_smooth S).continuousOn.continuousAt
      (S.isOpen_shell.mem_nhds hq.1)).tendsto.comp (hQ p)
    change Tendsto B (𝓝[K] p) (𝓝 (B p))
    exact (uniform_section_tendsto hg hq (hQ p) hZT (hW p)).pow 2
  have hTK : T⊆K := fun _ h=>h.1
  have hBn (p : E4×E4) (_ : p∈T) : 0≤B p := sq_nonneg _
  have hzero (p : E4×E4) (hp : p∈T) (hBp : B p=0) : A p<0 := by
    have hq : p.1∈S.crossSection := hp.1.1
    have hw : dot4 (S.gradR p.1) p.2=0 := hp.2
    have hn : ‖p.2‖=1 := by simpa [Metric.mem_sphere] using hp.1.2
    have hwne : p.2≠0 := by intro h;rw [h,norm_zero] at hn;norm_num at hn
    have hZw : sectionForm g p.1 (S.rotGen p.1) p.2=0 := by
      change (sectionForm g p.1 (S.rotGen p.1) p.2)^2=0 at hBp
      nlinarith
    have h := uniform_zero_rotation_cov_bound hg hΩ hq hw hZw
    have hgpos := hg.pos_Γ p.1 hq
    have hww := uniform_section_positive hg hq hw hwne
    have hδ : 0<δ := hg.margin_pos
    have hp' : 0<δ/2*Γ p.1*sectionForm g p.1 p.2 p.2 :=
      mul_pos (mul_pos (by positivity) hgpos) hww
    change (sectionForm g p.1 (k p.1) p.2)^2-
      (1-δ/2)*Γ p.1*sectionForm g p.1 p.2 p.2<0
    nlinarith [h,hp']
  obtain ⟨C,hC,hCT⟩ := uniform_compact_defect hT (hA.mono hTK) (hB.mono hTK) hBn hzero
  refine ⟨C,hC,?_⟩
  intro q hq w hw
  by_cases hn : w=0
  · subst w;simp [sectionForm,form,embed4_zero_zero]
  let c := ‖w‖⁻¹
  let v := c • w
  have hwpos : 0<‖w‖ := norm_pos_iff.mpr hn
  have hc : 0<c := inv_pos.mpr hwpos
  have hvnorm : ‖v‖=1 := by
    unfold v c
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),inv_mul_cancel₀ hwpos.ne']
  have hv : dot4 (S.gradR q) v=0 := by
    change S.gradR q ⬝ᵥ (c • w)=0
    rw [dotProduct_smul,smul_eq_mul,← dot4_eq_dotProduct,hw,mul_zero]
  have hqv : (q,v)∈T := ⟨⟨hq,by simpa [Metric.mem_sphere] using hvnorm⟩,hv⟩
  have hh := hCT (q,v) hqv
  change (sectionForm g q (k q) v)^2-(1-δ/2)*Γ q*sectionForm g q v v≤
    C*(sectionForm g q (S.rotGen q) v)^2 at hh
  have hsmulR (u : E4) : sectionForm g q u v=c*sectionForm g q u w := by
    unfold v
    rw [uniform_section_symm hg hq u (c • w),sectionForm_smul_left,uniform_section_symm hg hq w u]
  have hww : sectionForm g q v v=c^2*sectionForm g q w w := by
    rw [hsmulR v]
    unfold v
    rw [sectionForm_smul_left]
    ring
  rw [hsmulR (k q),hww,hsmulR (S.rotGen q)] at hh
  have hscaled : c^2 * (sectionForm g q (k q) w)^2 ≤
      c^2 * ((1-δ/2)*Γ q*sectionForm g q w w + C*(sectionForm g q (S.rotGen q) w)^2) := by
    nlinarith [hh]
  exact le_of_mul_le_mul_left hscaled (sq_pos_of_ne_zero hc.ne')

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
