module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ChartCutoff

/-!
# Smooth annular coefficients for three compact quadratic gradients

The error covector vanishes on a disk about the pole. A positive extension
of the squared radius keeps the coefficients smooth there. On the annulus
the three quadratic gradients recover the covector exactly.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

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
  fin_cases i <;> fin_cases j <;> simp [hf,hg,safeRadius_even]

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

/-- The fixed quadratic coordinate functions can be made compact in
the regular chart without changing their derivatives on the support
of the solved coefficients. -/
def baseline (i : Fin 3) (p : Pt2) :=
  poleCut (13/4) (7/2) p*(![p.1^2/2,p.1*p.2,p.2^2/2]:Fin 3→ℝ) i

lemma baseline_smooth (i : Fin 3) : ContDiff ℝ smoothOrder (baseline i) := by
  have h := poleCut_smooth (13/4) (7/2)
  unfold baseline
  fin_cases i <;> simp <;> fun_prop

lemma baseline_even (i : Fin 3) (p : Pt2) : baseline i (-p)=baseline i p := by
  unfold baseline
  fin_cases i <;> simp [poleCut_even]

lemma baseline_gradient {p : Pt2} (hp : normSq2 p<13/4) :
    pderivX (baseline 0) p=p.1 ∧ pderivY (baseline 0) p=0 ∧
    pderivX (baseline 1) p=p.2 ∧ pderivY (baseline 1) p=p.1 ∧
    pderivX (baseline 2) p=0 ∧ pderivY (baseline 2) p=p.2 := by
  have hn : Continuous normSq2 := by unfold normSq2; fun_prop
  have ho : IsOpen {q : Pt2|normSq2 q<13/4} := isOpen_lt hn continuous_const
  have he (i : Fin 3) : baseline i =ᶠ[𝓝 p] fun q=>(![q.1^2/2,q.1*q.2,q.2^2/2]:Fin 3→ℝ) i := by
    filter_upwards [ho.mem_nhds hp] with q hq
    change normSq2 q<13/4 at hq
    unfold baseline
    rw [poleCut_one (by norm_num : (13/4:ℝ)<7/2) hq.le,one_mul]
  have h₀ := (he 0).fderiv_eq (𝕜:=ℝ)
  have h₁ := (he 1).fderiv_eq (𝕜:=ℝ)
  have h₂ := (he 2).fderiv_eq (𝕜:=ℝ)
  simp only [pderivX,pderivY,h₀,h₁,h₂,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  change pderivX (fun q : Pt2=>q.1^2/2) p=p.1 ∧ pderivY (fun q : Pt2=>q.1^2/2) p=0 ∧
    pderivX (fun q : Pt2=>q.1*q.2) p=p.2 ∧ pderivY (fun q : Pt2=>q.1*q.2) p=p.1 ∧
    pderivX (fun q : Pt2=>q.2^2/2) p=0 ∧ pderivY (fun q : Pt2=>q.2^2/2) p=p.2
  have hX := (hasDerivAt_pow 2 p.1).div_const 2
  have hY := (hasDerivAt_pow 2 p.2).div_const 2
  have hs₀ : DifferentiableAt ℝ (fun q : Pt2=>q.1^2/2) p := by fun_prop
  have hs₁ : DifferentiableAt ℝ (fun q : Pt2=>q.2^2/2) p := by fun_prop
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (hasDerivAt_pderivX hs₀).unique (hX.congr_deriv (by ring))
  · exact (hasDerivAt_pderivY hs₀).unique (hasDerivAt_const p.2 (p.1^2/2))
  · rw [pderivX_mul differentiableAt_fst differentiableAt_snd,pderivX_fst,pderivX_snd]; ring
  · rw [pderivY_mul differentiableAt_fst differentiableAt_snd,pderivY_fst,pderivY_snd]; ring
  · exact (hasDerivAt_pderivX hs₁).unique (hasDerivAt_const p.1 (p.2^2/2))
  · exact (hasDerivAt_pderivY hs₁).unique (hY.congr_deriv (by ring))

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
