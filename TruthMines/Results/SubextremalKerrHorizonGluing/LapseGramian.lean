module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalRank

/-!
# Exact two-dimensional Gramian right inverse

The actual lapse sensitivity arising from the two terminal adjoint
solutions has a positive Gram matrix by the optical rank theorem.
Integrating smooth compact lapse variations against these two
sensitivities gives a right inverse, with no singularity when the
reference shear vanishes on the gap.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

variable {a b : ℝ} {w f g : ℝ→ℝ}

def gram (a b : ℝ) (w f g : ℝ→ℝ) : ℝ :=
  ∫ t in a..b,w t*f t*g t

lemma gram_symm (a b : ℝ) (w f g : ℝ→ℝ) :
    gram a b w f g=gram a b w g f := by
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma gram_quadratic (hw : Continuous w) (hf : Continuous f) (hg : Continuous g)
    (x y : ℝ) :
    (∫ t in a..b,w t*(x*f t+y*g t)^2)=
      x^2*gram a b w f f+2*x*y*gram a b w f g+y^2*gram a b w g g := by
  let a₁ : ℝ→ℝ := fun t=>x^2*(w t*f t*f t)
  let a₂ : ℝ→ℝ := fun t=>(2*x*y)*(w t*f t*g t)
  let a₃ : ℝ→ℝ := fun t=>y^2*(w t*g t*g t)
  have h₁ : Continuous a₁ := continuous_const.mul ((hw.mul hf).mul hf)
  have h₂ : Continuous a₂ := continuous_const.mul ((hw.mul hf).mul hg)
  have h₃ : Continuous a₃ := continuous_const.mul ((hw.mul hg).mul hg)
  have he : (∫ t in a..b,w t*(x*f t+y*g t)^2)=
      ∫ t in a..b,a₁ t+a₂ t+a₃ t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [a₁,a₂,a₃]
    ring
  have h12 : Continuous (fun t=>a₁ t+a₂ t) := h₁.add h₂
  rw [he,intervalIntegral.integral_add (h12.intervalIntegrable _ _)
    (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  unfold a₁ a₂ a₃ gram
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Strict quadratic positivity follows from separation at some point
where the smooth time cutoff is positive. -/
theorem gram_positive (hab : a<b) (hw : Continuous w) (hf : Continuous f) (hg : Continuous g)
    (hwp : ∀ t∈Icc a b,0≤w t)
    (hsep : ∀ x y : ℝ,x≠0 ∨ y≠0 → ∃ t∈Icc a b,0<w t ∧ x*f t+y*g t≠0)
    {x y : ℝ} (hxy : x≠0 ∨ y≠0) :
    0<x^2*gram a b w f f+2*x*y*gram a b w f g+y^2*gram a b w g g := by
  rw [← gram_quadratic hw hf hg x y]
  apply intervalIntegral.integral_pos hab
    (hw.mul (((hf.const_mul x).add (hg.const_mul y)).pow 2)).continuousOn
  · intro t ht
    exact mul_nonneg (hwp t (Ioc_subset_Icc_self ht)) (sq_nonneg _)
  · obtain ⟨t,ht,htw,hneq⟩ := hsep x y hxy
    exact ⟨t,ht,mul_pos htw (sq_pos_of_ne_zero hneq)⟩

def gramDet (a b : ℝ) (w f g : ℝ→ℝ) :=
  gram a b w f f*gram a b w g g-gram a b w f g^2

theorem gramDet_pos (hab : a<b) (hw : Continuous w) (hf : Continuous f) (hg : Continuous g)
    (hwp : ∀ t∈Icc a b,0≤w t)
    (hsep : ∀ x y : ℝ,x≠0 ∨ y≠0 → ∃ t∈Icc a b,0<w t ∧ x*f t+y*g t≠0) :
    0<gramDet a b w f g := by
  have h11 : 0<gram a b w f f := by
    simpa using gram_positive hab hw hf hg hwp hsep (x:=1) (y:=0)
      (Or.inl one_ne_zero)
  have h := gram_positive hab hw hf hg hwp hsep
    (x:= -gram a b w f g) (y:=gram a b w f f) (Or.inr h11.ne')
  have he : (-gram a b w f g)^2*gram a b w f f+
      2*(-gram a b w f g)*gram a b w f f*gram a b w f g+
      gram a b w f f^2*gram a b w g g =
      gram a b w f f*gramDet a b w f g := by unfold gramDet; ring
  rw [he] at h
  exact pos_of_mul_pos_right h h11.le

/-- Two adjoint solutions with standard terminal conditions separate
all covectors in the actual sensitivity plane. The zero-shear and
positive-shear points may vary with the generator. -/
theorem adjoint_sensitivities_separate {a b : ℝ}
    {φ p e om : ℝ→ℝ} {L M : Fin 2 → ℝ→ℝ}
    (hφ : ∀ t∈Icc a b,HasDerivAt φ (p t) t)
    (hφp : ∀ t∈Icc a b,0<φ t)
    (hpp : ∀ t∈Icc a b,0<p t)
    (hom : Continuous om)
    (hL : ∀ (i : Fin 2) (t : ℝ),t∈Icc a b →HasDerivAt (L i) (e t*M i t) t)
    (hM : ∀ (i : Fin 2) (t : ℝ),t∈Icc a b →HasDerivAt (M i) (-L i t-2*om t*M i t) t)
    {r s T : ℝ} (hr : r∈Icc a b) (hs : s∈Icc a b) (hT : T∈Icc a b)
    (he₀ : e r=0) (he₁ : e s≠0)
    (hL0 : L 0 T=1) (hL1 : L 1 T=0) (hM0 : M 0 T=0) (hM1 : M 1 T=1)
    {x y : ℝ} (hxy : x≠0 ∨ y≠0) :
    ∃ t∈Icc a b,x*(p t*L 0 t+e t*φ t*M 0 t)+
      y*(p t*L 1 t+e t*φ t*M 1 t)≠0 := by
  by_contra hh
  push Not at hh
  let l : ℝ→ℝ := fun t=>x*L 0 t+y*L 1 t
  let m : ℝ→ℝ := fun t=>x*M 0 t+y*M 1 t
  have hl (t : ℝ) (ht : t∈Icc a b) : HasDerivAt l (e t*m t) t := by
    convert ((hL 0 t ht).const_mul x).add ((hL 1 t ht).const_mul y) using 1
    dsimp [m]; ring
  have hm (t : ℝ) (ht : t∈Icc a b) : HasDerivAt m (-l t-2*om t*m t) t := by
    convert ((hM 0 t ht).const_mul x).add ((hM 1 t ht).const_mul y) using 1
    dsimp [l,m]; ring
  have he (t : ℝ) (ht : t∈Icc a b) : p t*l t+e t*φ t*m t=0 := by
    dsimp [l,m]
    linear_combination hh t ht
  obtain ⟨h₁,h₂⟩ := lapse_adjoint_nonvanishing hφ hφp hpp hom hl hm hr hs he₀ he₁ he T hT
  have hx : x=0 := by simpa [l,hL0,hL1] using h₁
  have hy : y=0 := by simpa [m,hM0,hM1] using h₂
  exact hxy.elim (fun h=>h hx) (fun h=>h hy)

end TruthMines.SubextremalKerrHorizonGluing.Optics
