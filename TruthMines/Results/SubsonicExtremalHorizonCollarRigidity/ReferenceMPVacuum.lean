/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPChartPullback
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Global vacuum verification, including the polar axes

The true Cartesian metric is nonsingular by its Gaussian-null pairing
and positive transverse section. Its verified rational belt pulls back
the metric on a dense image; the curvature pullback theorem therefore
gives the genuine Ricci tensor on the full punctured collar.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma refForm_nondegenerate {m : Matrix I I ℝ} {n : E}
    (hs : m.IsSymm) (hn0 : n 0=0) (hn : mpCov n n=1)
    (hgn : ∀ w, form m n w=w 0)
    (hpos : ∀ w : E, w 0=0 → mpCov n w=0 → w≠0 → 0<form m w w) :
    m.det≠0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  let z := u-v
  have hz : m *ᵥ z=0 := by unfold z; rw [Matrix.mulVec_sub,he,sub_self]
  have hf (w : E) : form m z w=0 := by
    rw [form_symm hs,form_eq_dotProduct,hz,dotProduct_zero]
  have hz0 : z 0=0 := by rw [← hgn z,form_symm hs,hf]
  let c := mpCov n z
  let w := z-c • n
  have hw0 : w 0=0 := by simp [w,hz0,hn0]
  have hw : mpCov n w=0 := by
    change n ⬝ᵥ (z-c • n)=0
    rw [dotProduct_sub,dotProduct_smul]
    change mpCov n z-c*mpCov n n=0
    rw [hn,mul_one]
    exact sub_self _
  have hz' : z=c • n+w := by unfold w; abel
  have hwform : form m w w=0 := by
    have h := hf w
    rw [hz',form_add_left,form_smul_left,hgn,hw0,mul_zero,zero_add] at h
    exact h
  have hwzero : w=0 := by
    by_contra! hn'
    exact (hpos w hw0 hw hn').ne' hwform
  have hc : c=0 := by
    have h := hf (e 0)
    rw [hz',hwzero,add_zero,form_smul_left,hgn] at h
    simpa [e] using h
  apply sub_eq_zero.mp
  change z=0
  rw [hz',hwzero,hc,zero_smul,zero_add]

lemma referenceMP_det_ne {a b : ℝ} (ha : 0<a) (hb : 0<b) {x : E} (hx : 0<rho4 x) :
    (referenceMP a b x).det≠0 :=
  refForm_nondegenerate (referenceMP_symm a b x) (mpN_time x) (mpCov_mpN hx)
    (referenceMP_gaussian_null a b hx) (fun _ hw ht hn=>referenceMP_section_pos ha hb hx hw ht hn)

lemma refAngle_exists (u v R : ℝ) (hR : 0≤R) (h : u^2+v^2=R^2) :
    ∃ θ : ℝ, R*Real.cos θ=u ∧ R*Real.sin θ=v := by
  let z : ℂ := ⟨u,v⟩
  have hn : ‖z‖=R := by
    have he := Complex.sq_norm z
    simp [z,Complex.normSq_apply] at he
    nlinarith [norm_nonneg z]
  exact ⟨z.arg, by rw [← hn,Complex.norm_mul_cos_arg],
    by rw [← hn,Complex.norm_mul_sin_arg]⟩

lemma mpChart_dense {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    mpPositiveDomain ⊆ closure (mpChart a b '' mpChartDom a b) := by
  intro x hx
  let ρ := rho4 x
  let y := mpY1 x
  have hρ : 0<ρ := hx
  have hy₁ : 0≤y := mpY1_nonneg x
  have hy₂ : y≤1 := by dsimp [y]; linarith [mpNormSums hx,mpY2_nonneg x]
  have h1 : mpN x 1^2+mpN x 2^2=(Real.sqrt y)^2 := by rw [Real.sq_sqrt hy₁]; rfl
  have h2 : mpN x 3^2+mpN x 4^2=(Real.sqrt (1-y))^2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hy₂)]
    exact (eq_sub_of_add_eq (by rw [add_comm]; exact mpNormSums hx))
  obtain ⟨θ,hθc,hθs⟩ := refAngle_exists _ _ _ (Real.sqrt_nonneg y) h1
  obtain ⟨φ,hφc,hφs⟩ := refAngle_exists _ _ _ (Real.sqrt_nonneg (1-y)) h2
  let yt := fun t : ℝ=>(1-t)*y+t/2
  let F := fun t : ℝ => ![x 0,ρ*Real.sqrt (yt t)*Real.cos θ,ρ*Real.sqrt (yt t)*Real.sin θ,
      ρ*Real.sqrt (1-yt t)*Real.cos φ,ρ*Real.sqrt (1-yt t)*Real.sin φ]
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun _ : ℝ=>x 0); exact continuous_const
    · change Continuous (fun t=>ρ*Real.sqrt (yt t)*Real.cos θ)
      unfold yt; fun_prop
    · change Continuous (fun t=>ρ*Real.sqrt (yt t)*Real.sin θ)
      unfold yt; fun_prop
    · change Continuous (fun t=>ρ*Real.sqrt (1-yt t)*Real.cos φ)
      unfold yt; fun_prop
    · change Continuous (fun t=>ρ*Real.sqrt (1-yt t)*Real.sin φ)
      unfold yt; fun_prop
  have h0 : F 0=x := by
    have hyt : yt 0=y := by simp [yt]
    ext i
    fin_cases i
    · rfl
    · change ρ*Real.sqrt (yt 0)*Real.cos θ=x 1
      rw [hyt,mul_assoc,hθc]
      simp [ρ,mpN,mpRadialDir]
      field_simp [show rho4 x≠0 from hρ.ne']
    · change ρ*Real.sqrt (yt 0)*Real.sin θ=x 2
      rw [hyt,mul_assoc,hθs]
      simp [ρ,mpN,mpRadialDir]
      field_simp [show rho4 x≠0 from hρ.ne']
    · change ρ*Real.sqrt (1-yt 0)*Real.cos φ=x 3
      rw [hyt,mul_assoc,hφc]
      simp [ρ,mpN,mpRadialDir]
      field_simp [show rho4 x≠0 from hρ.ne']
    · change ρ*Real.sqrt (1-yt 0)*Real.sin φ=x 4
      rw [hyt,mul_assoc,hφs]
      simp [ρ,mpN,mpRadialDir]
      field_simp [show rho4 x≠0 from hρ.ne']
  have hm : F '' Ioo (0:ℝ) 1 ⊆ mpChart a b '' mpChartDom a b := by
    rintro _ ⟨t,ht,rfl⟩
    change 0<t ∧ t<1 at ht
    have hyt₁ : 0<yt t := by unfold yt; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) hy₁]
    have hyt₂ : yt t<1 := by unfold yt; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hy₂)]
    have hΓ := mpGammaZ_pos ha hb hyt₁.le hyt₂.le
    have hα := mpAngle1_pos ha hb
    have hβ := mpAngle2_pos ha hb
    let w : E := ![x 0,(ρ-1)/mpGammaZ a b (yt t),yt t,θ/mpAngle1 a b,φ/mpAngle2 a b]
    refine ⟨w,?_,?_⟩
    · refine ⟨⟨hyt₁,hyt₂⟩,?_⟩
      change 0<1+mpGammaZ a b (yt t)*((ρ-1)/mpGammaZ a b (yt t))
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hΓ.ne']
      linarith
    · have hsc : 1+mpGammaZ a b (w 2)*w 1=ρ := by
        change 1+mpGammaZ a b (yt t)*((ρ-1)/mpGammaZ a b (yt t))=ρ
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hΓ.ne']
        ring
      have hθ : mpAngle1 a b*w 3=θ := by change mpAngle1 a b*(θ/mpAngle1 a b)=θ; rw [← mul_div_assoc,mul_div_cancel_left₀ _ hα.ne']
      have hφ : mpAngle2 a b*w 4=φ := by change mpAngle2 a b*(φ/mpAngle2 a b)=φ; rw [← mul_div_assoc,mul_div_cancel_left₀ _ hβ.ne']
      ext i
      refine Fin.cases ?_ (fun k=>?_) i
      · rfl
      · change (1+mpGammaZ a b (w 2)*w 1)*mpPolar a b w k.succ=F t k.succ
        rw [hsc]
        -- The chart scale is simplified before evaluation of the polar coordinates.
        fin_cases k <;> simp only [mpPolar,hθ,hφ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
        all_goals first | rfl | (simp [F,w] <;> ring) | ring
  have ht0 : (0:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (zero_ne_one : (0:ℝ)≠1)]; exact ⟨le_rfl,zero_le_one⟩
  have hh := mem_closure_image hc.continuousAt ht0
  rw [h0] at hh
  exact closure_mono hm hh

theorem referenceMP_vacuum {a b : ℝ} (ha : 0<a) (hb : 0<b) {x : E} (hx : 0<rho4 x) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (referenceMP a b))) x i j=0 := by
  apply Coordinate.ricci_eq_zero_of_dense_chart_pullback e refProj refFrame
    (mpChartDom_open a b) mpPositiveDomain_open
    (mpChart_smooth a b) (mpChart_mapsTo a b) (mpChart_dense ha hb)
    (referenceMP_smooth ha hb) (fun y _=>referenceMP_symm a b y)
    (fun i j=>(RefBelt.metric_smooth (mpBeltGNum a b) (mpBeltGDen a b)
       (fun _ hy=>(mpBelt_denominators ha hb hy).1) i j).mono (fun _ h=>h.1))
    (fun y hy=>mpChart_pullback ha hb hy)
    (fun _ hy=>mpBelt_det_ne ha hb hy.1)
    (fun _ hy=>referenceMP_det_ne ha hb hy)
    (fun _ hy=>mpBelt_ricci_zero ha hb hy.1) x hx

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
