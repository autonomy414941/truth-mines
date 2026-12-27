module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalTorsionDecomposition

/-!
# Exact smooth radial residual and annular coefficient solver

A vanishing axial component has no hidden division by the radius:
at the pole the needed scalar is the integral form of Hadamard's
lemma. Outside a smaller disk three even quadratic gradients span
all covectors and give an explicit smooth coefficient system.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

lemma radialResidual {f g : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f)
    (hg : ContDiff ℝ smoothOrder g) (hf₀ : f 0=0)
    (he : ∀ p,normSq2 p<1/4 → -p.2*f p+p.1*g p=0)
    {p : Pt2} (hp : normSq2 p<1/4) :
    f p=p.1*axisDivide f p ∧ g p=p.2*axisDivide f p := by
  have hq : normSq2 ((0,p.2):Pt2)<1/4 := by
    simp only [normSq2,zero_pow (by decide : (2:ℕ)≠0),zero_add] at hp ⊢
    nlinarith [sq_nonneg p.1]
  have hbase : f (0,p.2)=0 := by
    by_cases h : p.2=0
    · rw [h]; exact hf₀
    · have h' := he (0,p.2) hq
      simp only [Prod.fst,Prod.snd,zero_mul,add_zero,neg_mul,neg_eq_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left h
  have hx : f p=p.1*axisDivide f p := by rw [axisDivide_spec hf p,hbase,zero_add]
  refine ⟨hx,?_⟩
  by_cases h : p.1=0
  · have hd (t : ℝ) := (hf.differentiable (by simp [smoothOrder]) (t,p.2))
    have hd' (t : ℝ) := (hg.differentiable (by simp [smoothOrder]) (t,p.2))
    have H : HasDerivAt (fun t : ℝ=> -p.2*f (t,p.2)+t*g (t,p.2))
        (-p.2*pderivX f (0,p.2)+g (0,p.2)) 0 := by
      have h1 := (hasDerivAt_pderivX (hd 0)).const_mul (-p.2)
      have h2 := (hasDerivAt_id (0:ℝ)).fun_mul (hasDerivAt_pderivX (hd' 0))
      simpa using h1.fun_add h2
    have hc : Continuous (fun t : ℝ=>normSq2 (t,p.2)) := by
      unfold normSq2
      fun_prop
    have hh : (fun t : ℝ=> -p.2*f (t,p.2)+t*g (t,p.2))=ᶠ[𝓝 (0:ℝ)] fun _=>0 := by
      have ht : ∀ᶠ t in 𝓝 (0:ℝ),normSq2 (t,p.2)<1/4 :=
        (hc.continuousAt (x:=0)).eventually (gt_mem_nhds hq)
      filter_upwards [ht] with t ht using he (t,p.2) ht
    have hz := H.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hh)
    have hp' : p=(0,p.2) := by ext <;> simp [h]
    rw [hp',axisDivide_on_axis]
    linarith
  · have h' := he p hp
    rw [hx] at h'
    apply (mul_left_cancel₀ h)
    linear_combination h'

lemma axisDivide_even {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (hfo : ∀ p,f (-p) = -f p) (p : Pt2) :
    axisDivide f (-p)=axisDivide f p := by
  unfold axisDivide
  apply intervalIntegral.integral_congr
  intro t _
  have he : (t*(-p).1,(-p).2)= -((t*p.1,p.2):Pt2) := by ext <;> simp
  change pderivX f (t*(-p).1,(-p).2)=pderivX f (t*p.1,p.2)
  rw [he]
  unfold pderivX
  rw [odd_fderiv hf hfo]

def radialCoeff (f : Pt2→ℝ) :=
  fun p=>poleCut (1/16) (1/8) p*axisDivide f p

def outerX (f : Pt2→ℝ) := fun p=>f p-p.1*radialCoeff f p
def outerY (f g : Pt2→ℝ) := fun p=>g p-p.2*radialCoeff f p

lemma radialCoeff_smooth {f : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (radialCoeff f) :=
  (poleCut_smooth _ _).mul (axisDivide_smooth hf)

lemma radialCoeff_even {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (hfo : ∀ p,f (-p) = -f p) (p : Pt2) :
    radialCoeff f (-p)=radialCoeff f p := by
  unfold radialCoeff
  rw [poleCut_even,axisDivide_even hf hfo]

lemma outer_zero {f g : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g)
    (hf₀ : f 0=0) (he : ∀ p,normSq2 p<1/4 → -p.2*f p+p.1*g p=0)
    {p : Pt2} (hp : normSq2 p≤1/16) :
    outerX f p=0 ∧ outerY f g p=0 := by
  obtain ⟨hx,hy⟩ := radialResidual hf hg hf₀ he (lt_of_le_of_lt hp (by norm_num))
  unfold outerX outerY radialCoeff
  rw [poleCut_one (by norm_num : (1/16:ℝ)<1/8) hp,one_mul,← hx,← hy]
  simp

/-- A positive smooth denominator which equals the true radius
squared outside the region where the annular covector vanishes. -/
def safeRadius (p : Pt2) := normSq2 p+poleCut 0 (1/32) p

lemma safeRadius_pos (p : Pt2) : 0<safeRadius p := by
  by_cases hp : normSq2 p=0
  · simp only [safeRadius,hp,poleCut_one (by norm_num : (0:ℝ)<1/32) hp.le,zero_add,zero_lt_one]
  · have he : 0<normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
    have hn : 0≤poleCut 0 (1/32) p := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    exact add_pos_of_pos_of_nonneg he hn

lemma safeRadius_smooth : ContDiff ℝ smoothOrder safeRadius := by
  have h : ContDiff ℝ smoothOrder normSq2 := by unfold normSq2; fun_prop
  exact h.add (poleCut_smooth _ _)

lemma safeRadius_even (p : Pt2) : safeRadius (-p)=safeRadius p := by
  simp [safeRadius,normSq2,poleCut_even]

lemma safeRadius_eq {p : Pt2} (hp : 1/16<normSq2 p) :
    safeRadius p=normSq2 p := by
  unfold safeRadius
  rw [poleCut_zero (by norm_num : (0:ℝ)<1/32) (by linarith : (1/32:ℝ)≤normSq2 p),add_zero]

def annularCoeff (f g : Pt2→ℝ) (i j : Fin 2) (p : Pt2) :=
  let x : Fin 2→ℝ := ![p.1,p.2]
  let r : Fin 2→ℝ := ![f p,g p]
  (r i*x j+x i*r j)/safeRadius p-
    (f p*p.1+g p*p.2)*x i*x j/(safeRadius p)^2

lemma annularCoeff_smooth {f g : Pt2→ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) (i j : Fin 2) :
    ContDiff ℝ smoothOrder (annularCoeff f g i j) := by
  have h := safeRadius_smooth
  have hn : ∀ p,safeRadius p≠0 := fun p=>(safeRadius_pos p).ne'
  have hx (k : Fin 2) : ContDiff ℝ smoothOrder (fun p : Pt2=>(![p.1,p.2]:Fin 2→ℝ) k) := by
    fin_cases k
    · exact contDiff_fst
    · exact contDiff_snd
  have hr (k : Fin 2) : ContDiff ℝ smoothOrder (fun p : Pt2=>(![f p,g p]:Fin 2→ℝ) k) := by
    fin_cases k
    · exact hf
    · exact hg
  exact (((hr i).mul (hx j)).add ((hx i).mul (hr j))).div h hn |>.sub
    (((((hf.mul contDiff_fst).add (hg.mul contDiff_snd)).mul (hx i)).mul (hx j)).div (h.pow 2)
      (fun p=>pow_ne_zero 2 (hn p)))

lemma annularCoeff_even {f g : Pt2→ℝ}
    (hf : ∀ p,f (-p) = -f p) (hg : ∀ p,g (-p) = -g p) (i j : Fin 2) (p : Pt2) :
    annularCoeff f g i j (-p)=annularCoeff f g i j p := by
  unfold annularCoeff
  fin_cases i <;> fin_cases j <;> simp [hf,hg,safeRadius_even] <;> ring

theorem annularCoeff_spec {f g : Pt2→ℝ}
    (hz : ∀ p,normSq2 p≤1/16 → f p=0 ∧ g p=0) (p : Pt2) :
    f p=annularCoeff f g 0 0 p*p.1+annularCoeff f g 0 1 p*p.2 ∧
    g p=annularCoeff f g 0 1 p*p.1+annularCoeff f g 1 1 p*p.2 := by
  by_cases hp : normSq2 p≤1/16
  · obtain ⟨h₁,h₂⟩ := hz p hp
    simp [annularCoeff,h₁,h₂]
  · have hN : normSq2 p≠0 := by
      have h := lt_of_not_ge hp
      linarith
    have he := safeRadius_eq (lt_of_not_ge hp)
    simp only [annularCoeff,he]
    unfold normSq2 at hN ⊢
    simp
    constructor <;> field_simp [hN] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
