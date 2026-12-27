module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationWindowConstraint
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExponentialRotationMemory

/-!
# Time integration of the true angular divergence

The angular derivatives commute with the compact weighted memory
integral. This identifies the actual torsion forcing with the
weighted divergence of the accumulated matrix, rather than a
pointwise or approximate description of rotation.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Parametric

def cutPoint (p : Pt2) (t : ℝ) := mkVec4 0 t p.1 p.2

lemma cutPoint_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : Pt2×ℝ=>cutPoint q.1 q.2) := by
  have h : (fun q : Pt2×ℝ=>cutPoint q.1 q.2)=
      fun q=>q.2•basisVec4 1+q.1.1•basisVec4 2+q.1.2•basisVec4 3 := by
    funext q
    ext i
    fin_cases i <;> simp [cutPoint,basisVec4_apply]
  rw [h]
  fun_prop

lemma cutPoint_shift_x (p : Pt2) (t u : ℝ) :
    cutPoint (p.1+u,p.2) t=cutPoint p t+u•basisVec4 2 := by
  ext i
  fin_cases i <;> simp [cutPoint,basisVec4_apply]

lemma cutPoint_shift_y (p : Pt2) (t u : ℝ) :
    cutPoint (p.1,p.2+u) t=cutPoint p t+u•basisVec4 3 := by
  ext i
  fin_cases i <;> simp [cutPoint,basisVec4_apply]

lemma cutPoint_pderivX {f : Vec4→ℝ} (p : Pt2) (t : ℝ)
    (hf : DifferentiableAt ℝ f (cutPoint p t)) :
    pderivX (fun q=>f (cutPoint q t)) p=pderiv4 2 f (cutPoint p t) := by
  have h₀ : DifferentiableAt ℝ (fun q=>cutPoint q t) p := by
    have hc : ContDiff ℝ 1 (fun q=>cutPoint q t) :=
      cutPoint_smooth.comp (contDiff_id.prodMk (contDiff_const (c:=t)))
    exact hc.differentiable one_ne_zero p
  have h₁ := hasDerivAt_pderivX (x:=p.1) (y:=p.2) (hf.comp p h₀)
  have h₁' : HasDerivAt (fun u : ℝ=>f (cutPoint (u,p.2) t)) (pderivX (fun q=>f (cutPoint q t)) p)
      (p.1+id (0:ℝ)) := by simpa only [id,add_zero,Prod.mk.eta,Function.comp_def] using h₁
  have h₂ := h₁'.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add p.1)
  have h₃ := pderiv4_hasDerivAt hf 2
  have h₄ : HasDerivAt (fun u : ℝ=>f (cutPoint p t+u•basisVec4 2))
      (pderivX (fun q=>f (cutPoint q t)) p) 0 := by
    convert h₂ using 1
    · funext u
      exact congrArg f (cutPoint_shift_x p t u).symm
    · simp
  exact h₄.unique h₃

lemma cutPoint_pderivY {f : Vec4→ℝ} (p : Pt2) (t : ℝ)
    (hf : DifferentiableAt ℝ f (cutPoint p t)) :
    pderivY (fun q=>f (cutPoint q t)) p=pderiv4 3 f (cutPoint p t) := by
  have h₀ : DifferentiableAt ℝ (fun q=>cutPoint q t) p := by
    have hc : ContDiff ℝ 1 (fun q=>cutPoint q t) :=
      cutPoint_smooth.comp (contDiff_id.prodMk (contDiff_const (c:=t)))
    exact hc.differentiable one_ne_zero p
  have h₁ := hasDerivAt_pderivY (x:=p.1) (y:=p.2) (hf.comp p h₀)
  have h₁' : HasDerivAt (fun u : ℝ=>f (cutPoint (p.1,u) t)) (pderivY (fun q=>f (cutPoint q t)) p)
      (p.2+id (0:ℝ)) := by simpa only [id,add_zero,Prod.mk.eta,Function.comp_def] using h₁
  have h₂ := h₁'.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add p.2)
  have h₃ := pderiv4_hasDerivAt hf 3
  have h₄ : HasDerivAt (fun u : ℝ=>f (cutPoint p t+u•basisVec4 3))
      (pderivY (fun q=>f (cutPoint q t)) p) 0 := by
    convert h₂ using 1
    · funext u
      exact congrArg f (cutPoint_shift_y p t u).symm
    · simp
  exact h₄.unique h₃

def memory (a b : ℝ) (f : Vec4→ℝ) (p : Pt2) :=
  ∫ t in a..b,Real.exp t*f (cutPoint p t)

variable {f : Vec4→ℝ} {a b : ℝ}

lemma memory_joint_smooth (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun q : Pt2×ℝ=>Real.exp q.2*f (cutPoint q.1 q.2)) :=
  contDiff_snd.exp.mul (hf.comp cutPoint_smooth)

lemma memory_differentiable (hf : ContDiff ℝ 1 f) :
    Differentiable ℝ (memory a b f) := by
  intro p
  exact (integral_derivative (F:=fun q : Pt2×ℝ=>Real.exp q.2*f (cutPoint q.1 q.2))
    (a:=a) (b:=b) (x:=p) (fun t _=>(memory_joint_smooth hf).contDiffAt)).1.differentiableAt

lemma memory_pderivX (hf : ContDiff ℝ 1 f) (p : Pt2) :
    pderivX (memory a b f) p=memory a b (pderiv4 2 f) p := by
  unfold pderivX memory
  rw [integral_partial (F:=fun q : Pt2×ℝ=>Real.exp q.2*f (cutPoint q.1 q.2))
    (fun t _=>(memory_joint_smooth hf).contDiffAt)]
  apply intervalIntegral.integral_congr
  intro t _
  change pderivX (fun q=>Real.exp t*f (cutPoint q t)) p=_
  have h := hf.differentiable one_ne_zero (cutPoint p t)
  have hc : ContDiff ℝ 1 (fun q : Pt2=>cutPoint q t) :=
    cutPoint_smooth.comp (contDiff_id.prodMk (contDiff_const (c:=t)))
  have h' : DifferentiableAt ℝ (fun q=>f (cutPoint q t)) p :=
    h.comp p (hc.differentiable one_ne_zero p)
  rw [pderivX_mul (differentiableAt_const _) h',pderivX_const,zero_mul,zero_add,cutPoint_pderivX p t h]

lemma memory_pderivY (hf : ContDiff ℝ 1 f) (p : Pt2) :
    pderivY (memory a b f) p=memory a b (pderiv4 3 f) p := by
  unfold pderivY memory
  rw [integral_partial (F:=fun q : Pt2×ℝ=>Real.exp q.2*f (cutPoint q.1 q.2))
    (fun t _=>(memory_joint_smooth hf).contDiffAt)]
  apply intervalIntegral.integral_congr
  intro t _
  change pderivY (fun q=>Real.exp t*f (cutPoint q t)) p=_
  have h := hf.differentiable one_ne_zero (cutPoint p t)
  have hc : ContDiff ℝ 1 (fun q : Pt2=>cutPoint q t) :=
    cutPoint_smooth.comp (contDiff_id.prodMk (contDiff_const (c:=t)))
  have h' : DifferentiableAt ℝ (fun q=>f (cutPoint q t)) p :=
    h.comp p (hc.differentiable one_ne_zero p)
  rw [pderivY_mul (differentiableAt_const _) h',pderivY_const,zero_mul,zero_add,cutPoint_pderivY p t h]

lemma memory_slice_continuous (hf : Continuous f) (p : Pt2) :
    Continuous (fun t=>Real.exp t*f (cutPoint p t)) :=
  Real.continuous_exp.mul (hf.comp ((cutPoint_smooth (n:=1)).continuous.comp
    (continuous_const.prodMk continuous_id)))

lemma memory_add {f g : Vec4→ℝ} (hf : Continuous f) (hg : Continuous g) (p : Pt2) :
    memory a b (fun z=>f z+g z) p=memory a b f p+memory a b g p := by
  unfold memory
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((memory_slice_continuous hf p).intervalIntegrable _ _)
    ((memory_slice_continuous hg p).intervalIntegrable _ _)

lemma memory_volume (i : Fin 4) (hi : i=2 ∨ i=3) (p : Pt2) :
    memory a b (fun z=>volumeD i z*f z) p=
      (if i=2 then pderivX roundAreaWeight2 p else pderivY roundAreaWeight2 p)/
        roundAreaWeight2 p*memory a b f p := by
  unfold memory
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rcases hi with rfl|rfl
  · rw [Polarization.volumeD_x]
    simp [cutPoint]
    ring
  · rw [Polarization.volumeD_y]
    simp [cutPoint]
    ring

variable {ρ χ : Vec4→ℝ} (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ)
include hr hc

theorem memory_divergence (j : Fin 2) (p : Pt2) :
    memory a b (weightedDiv ρ χ j) p=
      pderivX (memory a b (velocity ρ χ 0 j)) p+
      pderivY (memory a b (velocity ρ χ 1 j)) p+
      pderivX roundAreaWeight2 p/roundAreaWeight2 p*memory a b (velocity ρ χ 0 j) p+
      pderivY roundAreaWeight2 p/roundAreaWeight2 p*memory a b (velocity ρ χ 1 j) p := by
  have h₀ := velocity_smooth hr hc 0 j
  have h₁ := velocity_smooth hr hc 1 j
  have h₂ : Continuous (pderiv4 2 (velocity ρ χ 0 j)) :=
    continuous_iff_continuousAt.mpr fun z=>
      (contDiffAt_pderiv4 (n:=0) 2 h₀.contDiffAt (by decide)).continuousAt
  have h₃ : Continuous (pderiv4 3 (velocity ρ χ 1 j)) :=
    continuous_iff_continuousAt.mpr fun z=>
      (contDiffAt_pderiv4 (n:=0) 3 h₁.contDiffAt (by decide)).continuousAt
  have hv (i : Fin 4) : Continuous (volumeD i) := by
    have h : Continuous (pderiv4 i roundWeight4) :=
      continuous_iff_continuousAt.mpr fun z=>
        (contDiffAt_pderiv4 (n:=0) i (contDiff_roundWeight4 (n:=1)).contDiffAt (by decide)).continuousAt
    exact h.div (contDiff_roundWeight4 (n:=1)).continuous roundWeight4_ne_zero
  have hx : Continuous (fun z=>volumeD 2 z*velocity ρ χ 0 j z) := (hv 2).mul h₀.continuous
  have hy : Continuous (fun z=>volumeD 3 z*velocity ρ χ 1 j z) := (hv 3).mul h₁.continuous
  have hsum : Continuous (fun z=>pderiv4 2 (velocity ρ χ 0 j) z+pderiv4 3 (velocity ρ χ 1 j) z) :=
    h₂.add h₃
  have hsum' : Continuous (fun z=>pderiv4 2 (velocity ρ χ 0 j) z+pderiv4 3 (velocity ρ χ 1 j) z+
      volumeD 2 z*velocity ρ χ 0 j z) := hsum.add hx
  unfold weightedDiv
  rw [memory_add hsum' hy,memory_add hsum hx,memory_add h₂ h₃,
    ← memory_pderivX h₀,← memory_pderivY h₁,memory_volume 2 (Or.inl rfl),
    memory_volume 3 (Or.inr rfl)]
  simp

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
