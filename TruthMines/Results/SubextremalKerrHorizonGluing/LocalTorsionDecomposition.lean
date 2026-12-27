module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalAxialPotential

/-!
# Smooth half-turn covectors at the pole

The axial component of an odd covector is removed by a smooth compact
rotation memory. A residual with zero axial component near the pole is
a smooth radial covector, not a quotient singular at the pole.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open Parametric TruthMines.BlackHoleUniqueness

lemma odd_fderiv {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (ho : ∀ p,f (-p) = -f p) (p : Pt2) :
    fderiv ℝ f (-p)=fderiv ℝ f p := by
  have hneg : HasFDerivAt (fun p : Pt2=> -p) (-ContinuousLinearMap.id ℝ Pt2) p :=
    (hasFDerivAt_id (𝕜:=ℝ) p).neg
  have h := ((hf (-p)).hasFDerivAt.comp p hneg).congr_of_eventuallyEq
    (Eventually.of_forall fun q=>(ho q).symm)
  have h' := (hf p).hasFDerivAt.neg
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun (h.unique h') v
  simpa using he

lemma even_fderiv {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (ho : ∀ p,f (-p)=f p) (p : Pt2) :
    fderiv ℝ f (-p)= -(fderiv ℝ f p) := by
  have hneg : HasFDerivAt (fun p : Pt2=> -p) (-ContinuousLinearMap.id ℝ Pt2) p :=
    (hasFDerivAt_id (𝕜:=ℝ) p).neg
  have h := ((hf (-p)).hasFDerivAt.comp p hneg).congr_of_eventuallyEq
    (Eventually.of_forall fun q=>(ho q).symm)
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun (h.unique (hf p).hasFDerivAt) v
  simp at he ⊢
  linarith

lemma splitX_even {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (ho : ∀ p,f (-p) = -f p) (p : Pt2) : splitX f (-p)=splitX f p :=
  radialAverage_even (fun p=>by simp only [pderivX,odd_fderiv hf ho]) p

lemma splitY_even {f : Pt2→ℝ} (hf : Differentiable ℝ f)
    (ho : ∀ p,f (-p) = -f p) (p : Pt2) : splitY f (-p)=splitY f p :=
  radialAverage_even (fun p=>by simp only [pderivY,odd_fderiv hf ho]) p

lemma density_even (p : Pt2) : roundAreaWeight2 (-p)=roundAreaWeight2 p := by
  simp [roundAreaWeight2,normSq2]

lemma quadraticPotential_even {a b c : Pt2→ℝ}
    (ha : ∀ p,a (-p)=a p) (hb : ∀ p,b (-p)=b p) (hc : ∀ p,c (-p)=c p)
    (p : Pt2) : quadraticPotential a b c (-p)=quadraticPotential a b c p := by
  simp [quadraticPotential,radialSolve,radialAverage_even ha,radialAverage_even hb,
    radialAverage_even hc]

lemma localAxialPotential_even {f g : Pt2→ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfo : ∀ p,f (-p) = -f p) (hgo : ∀ p,g (-p) = -g p) (p : Pt2) :
    localAxialPotential f g (-p)=localAxialPotential f g p := by
  unfold localAxialPotential
  apply quadraticPotential_even
  · intro q; rw [density_even,splitX_even hg hgo]
  · intro q; rw [density_even,splitY_even hg hgo,splitX_even hf hfo]
  · intro q; rw [density_even,splitY_even hf hfo]

def poleCut (a b : ℝ) (p : Pt2) :=
  1-Real.smoothTransition ((normSq2 p-a)/(b-a))

lemma poleCut_smooth (a b : ℝ) : ContDiff ℝ smoothOrder (poleCut a b) := by
  have h : ContDiff ℝ smoothOrder normSq2 := by unfold normSq2; fun_prop
  unfold poleCut
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((h.sub contDiff_const).div_const _))

lemma poleCut_even (a b : ℝ) (p : Pt2) :
    poleCut a b (-p)=poleCut a b p := by simp [poleCut,normSq2]

lemma poleCut_one {a b : ℝ} (hab : a<b) {p : Pt2} (hp : normSq2 p≤a) :
    poleCut a b p=1 := by
  unfold poleCut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
    (sub_pos.mpr hab).le),sub_zero]

lemma poleCut_zero {a b : ℝ} (hab : a<b) {p : Pt2} (hp : b≤normSq2 p) :
    poleCut a b p=0 := by
  unfold poleCut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)),sub_self]

def compactPotential (f g : Pt2→ℝ) :=
  fun p=>poleCut (1/4) (1/2) p*localAxialPotential f g p

def rotationAmplitude (f g : Pt2→ℝ) :=
  fun p=>compactPotential f g p/roundAreaWeight2 p

def rotationX (f g : Pt2→ℝ) :=
  fun p=> -pderivY (compactPotential f g) p/(2*roundAreaWeight2 p)

def rotationY (f g : Pt2→ℝ) :=
  fun p=>pderivX (compactPotential f g) p/(2*roundAreaWeight2 p)

variable {f g : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g)
include hf hg

lemma compactPotential_smooth : ContDiff ℝ smoothOrder (compactPotential f g) :=
  (poleCut_smooth _ _).mul (localAxialPotential_smooth hf hg)

lemma rotationAmplitude_smooth : ContDiff ℝ smoothOrder (rotationAmplitude f g) :=
  (compactPotential_smooth hf hg).div contDiff_roundAreaWeight2 (fun p=>(roundAreaWeight2_pos p).ne')

lemma rotationX_smooth : ContDiff ℝ smoothOrder (rotationX f g) :=
  (contDiff_smooth_pderivY (compactPotential_smooth hf hg)).neg.div
    (contDiff_const.mul contDiff_roundAreaWeight2) (fun p=>mul_ne_zero (by norm_num) (roundAreaWeight2_pos p).ne')

lemma rotationY_smooth : ContDiff ℝ smoothOrder (rotationY f g) :=
  (contDiff_smooth_pderivX (compactPotential_smooth hf hg)).div
    (contDiff_const.mul contDiff_roundAreaWeight2) (fun p=>mul_ne_zero (by norm_num) (roundAreaWeight2_pos p).ne')

lemma compactPotential_even (hfo : ∀ p,f (-p) = -f p) (hgo : ∀ p,g (-p) = -g p) (p : Pt2) :
    compactPotential f g (-p)=compactPotential f g p := by
  unfold compactPotential
  rw [poleCut_even,localAxialPotential_even (hf.differentiable (by simp [smoothOrder]))
    (hg.differentiable (by simp [smoothOrder])) hfo hgo]

lemma rotation_odd (hfo : ∀ p,f (-p) = -f p) (hgo : ∀ p,g (-p) = -g p) (p : Pt2) :
    rotationX f g (-p) = -rotationX f g p ∧ rotationY f g (-p) = -rotationY f g p := by
  have h := even_fderiv ((compactPotential_smooth hf hg).differentiable (by simp [smoothOrder]))
    (compactPotential_even hf hg hfo hgo) p
  simp [rotationX,rotationY,pderivX,pderivY,h,density_even,neg_div]

omit hf hg in
lemma compactPotential_germ {p : Pt2} (hp : normSq2 p<1/4) :
    compactPotential f g =ᶠ[𝓝 p] localAxialPotential f g := by
  have ho : IsOpen {q : Pt2|normSq2 q<1/4} :=
    isOpen_lt (by unfold normSq2; fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hp] with q hq
  change normSq2 q<1/4 at hq
  unfold compactPotential
  rw [poleCut_one (by norm_num : (1/4:ℝ)<1/2) hq.le,one_mul]

lemma axial_removed {p : Pt2} (hp : normSq2 p<1/4) (hf₀ : f 0=0) (hg₀ : g 0=0) :
    -p.2*(f p-rotationX f g p)+p.1*(g p-rotationY f g p)=0 := by
  have h := localAxialPotential_radial hf hg hf₀ hg₀ p
  unfold radial at h
  unfold rotationX rotationY
  have he := (compactPotential_germ (f:=f) (g:=g) hp).fderiv_eq (𝕜:=ℝ)
  simp only [pderivX,pderivY,he] at h ⊢
  field_simp [(roundAreaWeight2_pos p).ne']
  linear_combination -h

/-- Smooth division in just the first coordinate, valid also at zero. -/
def axisDivide (f : Pt2→ℝ) (p : Pt2) :=
  ∫ t in (0:ℝ)..1,pderivX f (t*p.1,p.2)

omit hg in
lemma axisDivide_smooth : ContDiff ℝ smoothOrder (axisDivide f) := by
  let F (q : Pt2×ℝ) := pderivX f (q.2*q.1.1,q.1.2)
  have hF : ContDiff ℝ ∞ F := by
    have h := contDiff_smooth_pderivX hf
    unfold F
    simpa [smoothOrder,Function.comp_def] using h.comp (by fun_prop : ContDiff ℝ smoothOrder
      (fun q : Pt2×ℝ=>(q.2*q.1.1,q.1.2)))
  let Q := paths hF.continuous
  have hQ : ContDiff ℝ ∞ Q := paths_smooth hF
  have h : ContDiff ℝ ∞ (fun r : Path ℝ=>evaluate (F:=ℝ) last (primitive r)) :=
    (evaluate (F:=ℝ) last).contDiff.comp (primitive (Y:=ℝ)).contDiff
  have he : (evaluate (F:=ℝ) last ∘ primitive (Y:=ℝ)) ∘ Q=axisDivide f := by
    funext p
    change (∫ t in (0:ℝ)..1,Q p (time t))=axisDivide f p
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change F (p,(time t:ℝ))=pderivX f (t*p.1,p.2)
    rw [coe_time ht]
  rw [← he]
  simpa [smoothOrder,Function.comp_def] using h.comp hQ

omit hg in
lemma axisDivide_spec (p : Pt2) :
    f p=f (0,p.2)+p.1*axisDivide f p := by
  have h : Continuous (fun t : ℝ=>p.1*pderivX f (t*p.1,p.2)) := by
    have h' := (contDiff_smooth_pderivX hf).continuous
    fun_prop
  have hD (t : ℝ) : HasDerivAt (fun s : ℝ=>f (s*p.1,p.2)) (p.1*pderivX f (t*p.1,p.2)) t := by
    have h₀ := hasDerivAt_pderivX (x:=t*p.1) (y:=p.2)
      (hf.differentiable (by simp [smoothOrder]) (t*p.1,p.2))
    simpa [mul_comm,Function.comp_def] using h₀.comp t (((hasDerivAt_id t).mul_const p.1))
  unfold axisDivide
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t) (h.intervalIntegrable _ _)]
  simp

omit hf hg in
lemma axisDivide_on_axis (y : ℝ) : axisDivide f (0,y)=pderivX f (0,y) := by
  simp [axisDivide]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
