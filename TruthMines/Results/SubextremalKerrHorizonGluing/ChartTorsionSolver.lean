module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalRadialResidual

/-!
# Complete local covector decomposition for the intrinsic bridge

The rotation memory accounts for the axial obstruction near a pole.
The remaining covector is an explicit combination of three fixed
quadratic gradients with smooth even compact coefficients.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def residueX (f g : Pt2→ℝ) := fun p=>f p-rotationX f g p
def residueY (f g : Pt2→ℝ) := fun p=>g p-rotationY f g p

def coefficient (f g : Pt2→ℝ) (i j : Fin 2) (p : Pt2) :=
  (if i=j then radialCoeff (residueX f g) p else 0)+
    annularCoeff (outerX (residueX f g)) (outerY (residueX f g) (residueY f g)) i j p

variable {f g : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g)
include hf hg

lemma residueX_smooth : ContDiff ℝ smoothOrder (residueX f g) :=
  hf.sub (rotationX_smooth hf hg)

lemma residueY_smooth : ContDiff ℝ smoothOrder (residueY f g) :=
  hg.sub (rotationY_smooth hf hg)

lemma residue_odd (hfo : ∀ p,f (-p) = -f p) (hgo : ∀ p,g (-p) = -g p) (p : Pt2) :
    residueX f g (-p) = -residueX f g p ∧ residueY f g (-p) = -residueY f g p := by
  obtain ⟨hx,hy⟩ := rotation_odd hf hg hfo hgo p
  simp [residueX,residueY,hfo,hgo,hx,hy]
  constructor <;> ring

lemma coefficient_smooth (i j : Fin 2) : ContDiff ℝ smoothOrder (coefficient f g i j) := by
  have h₁ := residueX_smooth hf hg
  have h₂ := residueY_smooth hf hg
  have h := radialCoeff_smooth h₁
  have hx : ContDiff ℝ smoothOrder (outerX (residueX f g)) := by
    unfold outerX
    fun_prop
  have hy : ContDiff ℝ smoothOrder (outerY (residueX f g) (residueY f g)) := by
    unfold outerY
    fun_prop
  have ha := annularCoeff_smooth hx hy i j
  by_cases he : i=j
  · convert h.add ha using 1
    funext p; simp [coefficient,he]
  · convert ha using 1
    funext p; simp [coefficient,he]

lemma coefficient_even (hfo : ∀ p,f (-p) = -f p) (hgo : ∀ p,g (-p) = -g p)
    (i j : Fin 2) (p : Pt2) : coefficient f g i j (-p)=coefficient f g i j p := by
  have h := radialCoeff_even ((residueX_smooth hf hg).differentiable (by simp [smoothOrder]))
    (fun q=>(residue_odd hf hg hfo hgo q).1)
  have hx (q : Pt2) : outerX (residueX f g) (-q) = -outerX (residueX f g) q := by
    unfold outerX
    rw [(residue_odd hf hg hfo hgo q).1,h]
    simp
    ring
  have hy (q : Pt2) : outerY (residueX f g) (residueY f g) (-q)=
      -outerY (residueX f g) (residueY f g) q := by
    unfold outerY
    rw [(residue_odd hf hg hfo hgo q).2,h]
    simp
    ring
  unfold coefficient
  rw [h,annularCoeff_even hx hy]

omit hf hg in
lemma rotation_zero_outside {p : Pt2} (hp : 1/2<normSq2 p) :
    rotationX f g p=0 ∧ rotationY f g p=0 := by
  have hn : Continuous normSq2 := by unfold normSq2; fun_prop
  have ho : IsOpen {q : Pt2|1/2<normSq2 q} := isOpen_lt continuous_const hn
  have he : compactPotential f g =ᶠ[𝓝 p] (fun _=>0) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    change 1/2<normSq2 q at hq
    unfold compactPotential
    rw [poleCut_zero (by norm_num : (1/4:ℝ)<1/2) hq.le,zero_mul]
  have h := he.fderiv_eq (𝕜:=ℝ)
  simp [rotationX,rotationY,pderivX,pderivY,h]

omit hf hg in
lemma coefficient_supported (hfz : ∀ p,3≤normSq2 p→ f p=0)
    (hgz : ∀ p,3≤normSq2 p→ g p=0) (i j : Fin 2) {p : Pt2} (hp : 3≤normSq2 p) :
    coefficient f g i j p=0 := by
  obtain ⟨hx,hy⟩ := rotation_zero_outside (f:=f) (g:=g) (lt_of_lt_of_le (by norm_num : (1/2:ℝ)<3) hp)
  have h₀ : residueX f g p=0 := by simp [residueX,hfz p hp,hx]
  have h₁ : residueY f g p=0 := by simp [residueY,hgz p hp,hy]
  have hr : radialCoeff (residueX f g) p=0 := by
    unfold radialCoeff
    rw [poleCut_zero (by norm_num : (1/16:ℝ)<1/8) (by linarith : (1/8:ℝ)≤normSq2 p),zero_mul]
  unfold coefficient annularCoeff
  fin_cases i <;> fin_cases j <;> simp [outerX,outerY,h₀,h₁,hr]

theorem coefficient_spec (hfo : ∀ p,f (-p) = -f p) (hgo : ∀ p,g (-p) = -g p) (p : Pt2) :
    f p=rotationX f g p+coefficient f g 0 0 p*p.1+coefficient f g 0 1 p*p.2 ∧
    g p=rotationY f g p+coefficient f g 0 1 p*p.1+coefficient f g 1 1 p*p.2 := by
  have hf₀ : f 0=0 := by have hh := hfo 0; simp at hh; linarith
  have hg₀ : g 0=0 := by have hh := hgo 0; simp at hh; linarith
  have hR₀ : residueX f g 0=0 := by
    have hh := (residue_odd hf hg hfo hgo 0).1; simp at hh; linarith
  have he (q : Pt2) (hq : normSq2 q<1/4) :
      -q.2*residueX f g q+q.1*residueY f g q=0 :=
    axial_removed hf hg hq hf₀ hg₀
  have h := annularCoeff_spec (fun q hq=>outer_zero (residueX_smooth hf hg)
    (residueY_smooth hf hg) hR₀ he hq) p
  unfold outerX outerY at h
  unfold coefficient outerX outerY residueX residueY
  simp only [Fin.reduceEq,↓reduceIte,zero_add]
  unfold residueX residueY at h
  constructor
  · linear_combination h.1
  · linear_combination h.2

/-- The fixed quadratic coordinate functions can be made compact in
the regular chart without changing their derivatives on the support
of the solved coefficients. -/
def baseline (i : Fin 3) (p : Pt2) :=
  poleCut (13/4) (7/2) p*(![p.1^2/2,p.1*p.2,p.2^2/2]:Fin 3→ℝ) i

omit hf hg in
lemma baseline_smooth (i : Fin 3) : ContDiff ℝ smoothOrder (baseline i) := by
  have h := poleCut_smooth (13/4) (7/2)
  unfold baseline
  fin_cases i <;> simp <;> fun_prop

omit hf hg in
lemma baseline_even (i : Fin 3) (p : Pt2) : baseline i (-p)=baseline i p := by
  unfold baseline
  fin_cases i <;> simp [poleCut_even]

omit hf hg in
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
    Matrix.head_cons,Matrix.cons_val_two]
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
