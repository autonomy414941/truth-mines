/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianOrbitGram5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- A quarter-turn and its inverse about a collapsed circle fix the base
point. Their difference is twice the infinitesimal circle generator. -/
lemma orbitGenerator4_quarter_difference (i : Fin 2) (v : Vec4) :
    orbitGenerator4 i v =
      (1/2:ℝ) • (rotT2_4 (if i=0 then Real.pi/2 else 0) (if i=1 then Real.pi/2 else 0) v -
        rotT2_4 (if i=0 then -(Real.pi/2) else 0) (if i=1 then -(Real.pi/2) else 0) v) := by
  rw [orbitGenerator4_coord]
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [rotT2_4,mkVec4,Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,Real.cos_pi_div_two] <;> ring

lemma orbitGenerator4_fixed_rotation {q : Vec4} {i : Fin 2} (hz : orbitGenerator4 i q=0)
    (a : ℝ) :
    rotT2_4 (if i=0 then a else 0) (if i=1 then a else 0) q=q := by
  rw [orbitGenerator4_coord] at hz
  have hzj (j : Fin 4) := congr_arg (fun v : Vec4 => v j) hz
  fin_cases i
  · have h0 : q 0=0 := by simpa [mkVec4] using hzj 1
    have h1 : q 1=0 := by simpa [mkVec4] using hzj 0
    ext j; fin_cases j <;> simp [rotT2_4,mkVec4,h0,h1]
  · have h2 : q 2=0 := by simpa [mkVec4] using hzj 3
    have h3 : q 3=0 := by simpa [mkVec4] using hzj 2
    ext j; fin_cases j <;> simp [rotT2_4,mkVec4,h2,h3]

lemma orbitGenerator4_at_collapsed_skew {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {i : Fin 2} (hz : orbitGenerator4 i q=0)
    {v : Vec4} (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) :
    bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) (embed4_5 0 (orbitGenerator4 i v))=0 := by
  let a : ℝ := if i=0 then Real.pi/2 else 0
  let b : ℝ := if i=1 then Real.pi/2 else 0
  have hqR : rotT2_4 a b q=q := orbitGenerator4_fixed_rotation hz _
  have hqa : (if i=0 then -(Real.pi/2) else 0)= -a := by by_cases h : i=0 <;> simp [a,h]
  have hqb : (if i=1 then -(Real.pi/2) else 0)= -b := by by_cases h : i=1 <;> simp [b,h]
  have hvR : @inner ℝ Vec4 _ (S.gradR4 q) (rotT2_4 (-a) (-b) v)=0 := by
    have hq' : rotT2_4 (-a) (-b) q=q := by
      rw [←hqa,←hqb]; exact orbitGenerator4_fixed_rotation hz _
    rw [←hq',S.gradR4_rotT2_4 _ _ hq.1,rotT2_4_inner]
    exact hv
  have hi := D.section_metric_torus_invariant q hq a b v (rotT2_4 (-a) (-b) v) hv hvR
  rw [hqR,rotT2_4_comp,add_neg_cancel,add_neg_cancel,rotT2_4_zero] at hi
  have hsym : (g (embed4_5 0 q)).IsSymm :=
    (D.vacuum.lorentzian _ (embedSection_maps S hq.1)).isSymm
  rw [bilinForm5_symm hsym] at hi
  have he (u v : Vec4) :
      embed4_5 0 ((1/2:ℝ) • (u-v))=(1/2:ℝ) • (embed4_5 0 u-embed4_5 0 v) := by
    ext j; fin_cases j <;> simp [embed4_5,mkVec5]
  have hlin (u w : Vec5) :
      bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) ((1/2:ℝ) • (u-w)) =
        (1/2:ℝ)*(bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) u-
          bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) w) := by
    simp only [bilinForm5,Fin.sum_univ_five,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [orbitGenerator4_quarter_difference,hqa,hqb,he,hlin,hi,sub_self,mul_zero]

/-- Differentiating the mixed component at a collapsed circle leaves only
the infinitesimal rotation of the meridian tangent, which is skew by the
actual isotropy action. -/
lemma meridianOrbitMixed_deriv_zero_at_collapsed
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ α : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {i : Fin 2}
    (hz : orbitGenerator4 i (S.meridianArc α)=0) :
    deriv (fun t => meridianOrbitMixed5 S g t i) α=0 := by
  let q := S.meridianArc α
  let v := deriv S.meridianArc α
  let z := fun t => orbitGenerator4 i (S.meridianArc t)
  have hzder : HasDerivAt z (orbitGenerator4 i v) α := by
    have hd := (S.smooth_meridianArc.differentiable (by simp) α).hasDerivAt
    have he : (fun t => z t)=fun t => (1/2:ℝ) •
      (rotationCLM (if i=0 then Real.pi/2 else 0) (if i=1 then Real.pi/2 else 0) (S.meridianArc t) -
        rotationCLM (if i=0 then -(Real.pi/2) else 0) (if i=1 then -(Real.pi/2) else 0) (S.meridianArc t)) := by
      funext t
      simp only [z,rotationCLM_apply]
      exact orbitGenerator4_quarter_difference i _
    change HasDerivAt (fun t => z t) _ α
    rw [he]
    have hh := (((rotationCLM (if i=0 then Real.pi/2 else 0)
      (if i=1 then Real.pi/2 else 0)).hasFDerivAt.comp_hasDerivAt α hd).sub
        ((rotationCLM (if i=0 then -(Real.pi/2) else 0)
          (if i=1 then -(Real.pi/2) else 0)).hasFDerivAt.comp_hasDerivAt α hd)).const_smul (1/2:ℝ)
    convert hh using 1
    · rfl
    · rw [orbitGenerator4_quarter_difference]
      simp only [rotationCLM_apply,v]
  have haux (a b : Fin 4) :
      HasDerivAt (fun t => spatialG4 g (S.meridianArc t) a b*deriv S.meridianArc t a*z t b)
        (spatialG4 g q a b*v a*orbitGenerator4 i v b) α := by
    have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => spatialG4 g (S.meridianArc t) a b) := by
      rw [←contDiffOn_univ]
      exact (spatialG4_smooth D.vacuum a b).comp S.smooth_meridianArc.contDiffOn
        (fun t _ => (meridianArc_mem_crossSectionSet3 S t).1)
    have hv : ContDiff ℝ (⊤ : ℕ∞) (fun t => deriv S.meridianArc t a) :=
      (proj4CLM a).contDiff.comp (contDiff_deriv_top S.smooth_meridianArc)
    have h₁ := ((hγ.mul hv).differentiable (by simp) α).hasDerivAt
    have h₂ : HasDerivAt (fun t => z t b) (orbitGenerator4 i v b) α :=
      (proj4CLM b).hasFDerivAt.comp_hasDerivAt α hzder
    have hh := h₁.mul h₂
    have hz0 : z α b=0 := by simp [z,hz]
    convert hh using 1
    rw [hz0,mul_zero,zero_add]
  have hh := HasDerivAt.fun_sum (fun a (_ : a∈(univ:Finset (Fin 4))) =>
    HasDerivAt.fun_sum fun b (_ : b∈(univ:Finset (Fin 4))) => haux a b)
  have he : (fun t => meridianOrbitMixed5 S g t i)=
      fun t => ∑ a : Fin 4,∑ b : Fin 4,spatialG4 g (S.meridianArc t) a b*deriv S.meridianArc t a*z t b := by
    funext t
    exact spatialG4_pair_eq _ _ _ _
  rw [he,hh.deriv]
  rw [←spatialG4_pair_eq]
  exact orbitGenerator4_at_collapsed_skew D
    (meridianArc_mem_crossSectionSet3 S α) hz (inner_gradR4_deriv_meridianArc S α)

/-- The adjugate numerator of the horizontal connection, prior to
division by the squared orbit-area density and the meridian sine. -/
def meridianHorizontalNumerator5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (α : ℝ) (i : Fin 2) : ℝ :=
  (meridianOrbitGram5 S g α).adjugate.mulVec (meridianOrbitMixed5 S g α) i

lemma meridianHorizontalNumerator_formula
    (S : CompactT2HorizonShell3) (g : Sym2Field5) (α : ℝ) :
    meridianHorizontalNumerator5 S g α 0=
      meridianOrbitGram5 S g α 1 1*meridianOrbitMixed5 S g α 0-
      meridianOrbitGram5 S g α 0 1*meridianOrbitMixed5 S g α 1 ∧
    meridianHorizontalNumerator5 S g α 1=
      meridianOrbitGram5 S g α 0 0*meridianOrbitMixed5 S g α 1-
      meridianOrbitGram5 S g α 1 0*meridianOrbitMixed5 S g α 0 := by
  simp [meridianHorizontalNumerator5,Matrix.mulVec,dotProduct,Matrix.adjugate_fin_two,Fin.sum_univ_two]
  constructor
  all_goals ring

lemma meridianHorizontalNumerator_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α => meridianHorizontalNumerator5 S g α i) := by
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun α => meridianHorizontalNumerator5 S g α 0)
    have he : (fun α => meridianHorizontalNumerator5 S g α 0)=
        fun α => meridianOrbitGram5 S g α 1 1*meridianOrbitMixed5 S g α 0-
          meridianOrbitGram5 S g α 0 1*meridianOrbitMixed5 S g α 1 :=
      funext fun α => (meridianHorizontalNumerator_formula S g α).1
    rw [he]
    exact ((meridianOrbitGram5_smooth hg 1 1).mul (meridianOrbitMixed5_smooth hg 0)).sub
      ((meridianOrbitGram5_smooth hg 0 1).mul (meridianOrbitMixed5_smooth hg 1))
  · change ContDiff ℝ (⊤ : ℕ∞) (fun α => meridianHorizontalNumerator5 S g α 1)
    have he : (fun α => meridianHorizontalNumerator5 S g α 1)=
        fun α => meridianOrbitGram5 S g α 0 0*meridianOrbitMixed5 S g α 1-
          meridianOrbitGram5 S g α 1 0*meridianOrbitMixed5 S g α 0 :=
      funext fun α => (meridianHorizontalNumerator_formula S g α).2
    rw [he]
    exact ((meridianOrbitGram5_smooth hg 0 0).mul (meridianOrbitMixed5_smooth hg 1)).sub
      ((meridianOrbitGram5_smooth hg 1 0).mul (meridianOrbitMixed5_smooth hg 0))

lemma meridianHorizontalNumerator_reflect
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    {c a b : ℝ} (hrefl : ∀ t,S.meridianArc (c-t)=rotT2_4 a b (S.meridianArc t))
    (t : ℝ) (i : Fin 2) :
    meridianHorizontalNumerator5 S g (c-t) i= -meridianHorizontalNumerator5 S g t i := by
  unfold meridianHorizontalNumerator5
  rw [meridianOrbitGram_reflect D hrefl]
  have he : meridianOrbitMixed5 S g (c-t)= -meridianOrbitMixed5 S g t := by
    funext j; exact meridianOrbitMixed_reflect D hrefl t j
  rw [he,Matrix.mulVec_neg]
  rfl

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
