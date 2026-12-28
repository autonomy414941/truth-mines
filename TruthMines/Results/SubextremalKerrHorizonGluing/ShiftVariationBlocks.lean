module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalizedShift
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulsePointwiseCalculus

/-!
# Linearization of the true angular constraint at stationary data

The time-dependent angular connection is linearized directly, with
the derivative of the inverse metric multiplying a zero background
time derivative. This produces the primitive of the torsion response.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness Optics

namespace ShiftVariation

variable {A : ℝ→Base} {z : Vec4}

structure Regular (A : ℝ→Base) (z : Vec4) : Prop where
  l : AtSmooth 4 (fun t=>(A t).l) z
  m : AtSmooth 4 (fun t=>(A t).m) z
  n : AtSmooth 4 (fun t=>(A t).n) z
  det : (A 0).det z≠0

namespace Regular

lemma determinant (h : Regular A z) : AtSmooth 4 (fun t=>(A t).det) z := by
  convert (h.l.times h.n).minus (h.m.times h.m) using 1
  funext t q
  unfold Base.det
  ring

lemma inverseXX (h : Regular A z) : AtSmooth 4 (fun t=>(A t).x) z :=
  h.n.quotient h.determinant h.det

lemma inverseXY (h : Regular A z) : AtSmooth 4 (fun t=>(A t).y) z := by
  convert ((AtSmooth.const 0).minus h.m).quotient h.determinant h.det using 1
  funext t q
  simp [Base.y]

lemma inverseYY (h : Regular A z) : AtSmooth 4 (fun t=>(A t).w) z :=
  h.l.quotient h.determinant h.det

lemma blockXX (h : Regular A z) (i : Fin 4) :
    AtSmooth 3 (fun t=>(A t).xx i) z := by
  have he := (((h.inverseXX.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times
    (h.l.partialDeriv (m:=3) i)).plus
      ((h.inverseXY.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times (h.m.partialDeriv (m:=3) i))).scale (1/2)
  convert he using 1
  funext t q
  unfold Base.xx pd
  ring

lemma blockXY (h : Regular A z) (i : Fin 4) :
    AtSmooth 3 (fun t=>(A t).xy i) z := by
  have he := (((h.inverseXX.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times
    (h.m.partialDeriv (m:=3) i)).plus
      ((h.inverseXY.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times (h.n.partialDeriv (m:=3) i))).scale (1/2)
  convert he using 1
  funext t q
  unfold Base.xy pd
  ring

lemma blockYX (h : Regular A z) (i : Fin 4) :
    AtSmooth 3 (fun t=>(A t).yx i) z := by
  have he := (((h.inverseXY.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times
    (h.l.partialDeriv (m:=3) i)).plus
      ((h.inverseYY.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times (h.m.partialDeriv (m:=3) i))).scale (1/2)
  convert he using 1
  funext t q
  unfold Base.yx pd
  ring

lemma blockYY (h : Regular A z) (i : Fin 4) :
    AtSmooth 3 (fun t=>(A t).yy i) z := by
  have he := (((h.inverseXY.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times
    (h.m.partialDeriv (m:=3) i)).plus
      ((h.inverseYY.lower (by norm_num : (3:WithTop ℕ∞)≤4)).times (h.n.partialDeriv (m:=3) i))).scale (1/2)
  convert he using 1
  funext t q
  unfold Base.yy pd
  ring

lemma trace (h : Regular A z) (i : Fin 4) : AtSmooth 3 (fun t=>(A t).tr i) z :=
  (h.blockXX i).plus (h.blockYY i)

end Regular

structure VelocityZero (A : ℝ→Base) (z : Vec4) : Prop where
  l : pderiv4 1 (A 0).l z=0
  m : pderiv4 1 (A 0).m z=0
  n : pderiv4 1 (A 0).n z=0

lemma VelocityZero.blocks (h : VelocityZero A z) :
    (A 0).xx 1 z=0 ∧ (A 0).xy 1 z=0 ∧
      (A 0).yx 1 z=0 ∧ (A 0).yy 1 z=0 := by
  simp [Base.xx,Base.xy,Base.yx,Base.yy,h.l,h.m,h.n]

lemma halfVelocityVariation {a b f g : Family}
    (ha : AtSmooth 1 a z) (hb : AtSmooth 1 b z) (hf : AtSmooth 2 f z) (hg : AtSmooth 2 g z)
    (hf₀ : pderiv4 1 (f 0) z=0) (hg₀ : pderiv4 1 (g 0) z=0) :
    variation (fun t q=>(a t q*pderiv4 1 (f t) q+b t q*pderiv4 1 (g t) q)/2) z =
    (a 0 z*pderiv4 1 (variation f) z+b 0 z*pderiv4 1 (variation g) z)/2 := by
  have hd := ((ha.times (hf.partialDeriv (m:=1) 1)).plus
    (hb.times (hg.partialDeriv (m:=1) 1))).scale (1/2)
  have hf' := hf.partialDeriv (m:=1) 1
  have hg' := hg.partialDeriv (m:=1) 1
  have h := ((variation_spec ha.pointDiff).fun_mul (variation_spec hf'.pointDiff)).fun_add
    ((variation_spec hb.pointDiff).fun_mul (variation_spec hg'.pointDiff))
  have h' := h.const_mul (1/2)
  have hS : AtSmooth 1 (fun t q=>(a t q*pderiv4 1 (f t) q+b t q*pderiv4 1 (g t) q)/2) z := by
    convert hd using 1
    funext t q
    unfold pd
    ring
  apply (variation_spec hS.pointDiff).unique
  convert h' using 1
  · funext t
    unfold pd
    ring
  · rw [variation_partial 1 hf,variation_partial 1 hg]
    simp only [pd,hf₀,hg₀,mul_zero,zero_add]
    ring

def responseXX (A : ℝ→Base) (z : Vec4) :=
  ((A 0).x z*variation (fun t=>(A t).l) z+(A 0).y z*variation (fun t=>(A t).m) z)/2

def responseXY (A : ℝ→Base) (z : Vec4) :=
  ((A 0).x z*variation (fun t=>(A t).m) z+(A 0).y z*variation (fun t=>(A t).n) z)/2

def responseYX (A : ℝ→Base) (z : Vec4) :=
  ((A 0).y z*variation (fun t=>(A t).l) z+(A 0).w z*variation (fun t=>(A t).m) z)/2

def responseYY (A : ℝ→Base) (z : Vec4) :=
  ((A 0).y z*variation (fun t=>(A t).m) z+(A 0).w z*variation (fun t=>(A t).n) z)/2

/-- The derivative of the inverse matrix in the generator direction
vanishes on a stationary angular background. -/
lemma VelocityZero.inverse (h : VelocityZero A z) (hr : Regular A z) :
    pderiv4 1 (A 0).x z=0 ∧ pderiv4 1 (A 0).y z=0 ∧ pderiv4 1 (A 0).w z=0 := by
  have hi : DifferentiableAt ℝ (fun q : Vec4=>((0:ℝ),q)) z := ((hasFDerivAt_const (0:ℝ) z).prodMk (hasFDerivAt_id z)).differentiableAt
  have l : DifferentiableAt ℝ (A 0).l z := (hr.l.lower (by norm_num : (1:WithTop ℕ∞)≤4)).pointDiff.comp z hi
  have m : DifferentiableAt ℝ (A 0).m z := (hr.m.lower (by norm_num : (1:WithTop ℕ∞)≤4)).pointDiff.comp z hi
  have n : DifferentiableAt ℝ (A 0).n z := (hr.n.lower (by norm_num : (1:WithTop ℕ∞)≤4)).pointDiff.comp z hi
  have hd : DifferentiableAt ℝ (A 0).det z := (l.fun_mul n).fun_sub (m.pow 2)
  have he : pderiv4 1 (A 0).det z=0 := by
    unfold Base.det
    rw [show (fun q=>(A 0).l q*(A 0).n q-((A 0).m q)^2)=
      (fun q=>(A 0).l q*(A 0).n q-(A 0).m q*(A 0).m q) by funext; ring,
      pderiv4_sub (l.fun_mul n) (m.fun_mul m),pderiv4_mul l n,pderiv4_mul m m,h.l,h.m,h.n]
    ring
  have m' : DifferentiableAt ℝ (fun q=> -(A 0).m q) z := m.neg
  unfold Base.x Base.y Base.w
  rw [pderiv4_div_of_ne n hd hr.det,pderiv4_div_of_ne m' hd hr.det,pderiv4_div_of_ne l hd hr.det,
    pderiv4_neg 1,h.l,h.m,h.n,he]
  simp

lemma response_deriv {a b f g : Family}
    (ha : AtSmooth 1 a z) (hb : AtSmooth 1 b z) (hf : AtSmooth 2 f z) (hg : AtSmooth 2 g z)
    (ha₀ : pderiv4 1 (a 0) z=0) (hb₀ : pderiv4 1 (b 0) z=0)
    (hf₀ : pderiv4 1 (f 0) z=0) (hg₀ : pderiv4 1 (g 0) z=0) :
    variation (fun t q=>(a t q*pderiv4 1 (f t) q+b t q*pderiv4 1 (g t) q)/2) z =
      pderiv4 1 (fun q=>(a 0 q*variation f q+b 0 q*variation g q)/2) z := by
  rw [halfVelocityVariation ha hb hf hg hf₀ hg₀]
  have hi : DifferentiableAt ℝ (fun q : Vec4=>((0:ℝ),q)) z := ((hasFDerivAt_const (0:ℝ) z).prodMk (hasFDerivAt_id z)).differentiableAt
  have hA : DifferentiableAt ℝ (a 0) z := ha.pointDiff.comp z hi
  have hB : DifferentiableAt ℝ (b 0) z := hb.pointDiff.comp z hi
  have hF := (variation_regular (m:=1) hf).differentiableAt one_ne_zero
  have hG := (variation_regular (m:=1) hg).differentiableAt one_ne_zero
  rw [show (fun q=>(a 0 q*variation f q+b 0 q*variation g q)/2)=
    (fun q=>(1/2:ℝ)*(a 0 q*variation f q+b 0 q*variation g q)) by funext; ring,
    pderiv4_const_mul ((hA.fun_mul hF).fun_add (hB.fun_mul hG)),
    pderiv4_add (hA.fun_mul hF) (hB.fun_mul hG),
    pderiv4_mul hA hF,pderiv4_mul hB hG,ha₀,hb₀]
  ring

theorem variationBlocks (h : Regular A z) (hz : VelocityZero A z) :
    variation (fun t=>(A t).xx 1) z=pderiv4 1 (responseXX A) z ∧
    variation (fun t=>(A t).xy 1) z=pderiv4 1 (responseXY A) z ∧
    variation (fun t=>(A t).yx 1) z=pderiv4 1 (responseYX A) z ∧
    variation (fun t=>(A t).yy 1) z=pderiv4 1 (responseYY A) z := by
  obtain ⟨hx,hy,hw⟩ := hz.inverse h
  exact ⟨response_deriv (h.inverseXX.lower (by norm_num)) (h.inverseXY.lower (by norm_num))
    (h.l.lower (by norm_num)) (h.m.lower (by norm_num)) hx hy hz.l hz.m,
    response_deriv (h.inverseXX.lower (by norm_num)) (h.inverseXY.lower (by norm_num))
      (h.m.lower (by norm_num)) (h.n.lower (by norm_num)) hx hy hz.m hz.n,
    response_deriv (h.inverseXY.lower (by norm_num)) (h.inverseYY.lower (by norm_num))
      (h.l.lower (by norm_num)) (h.m.lower (by norm_num)) hy hw hz.l hz.m,
    response_deriv (h.inverseXY.lower (by norm_num)) (h.inverseYY.lower (by norm_num))
      (h.m.lower (by norm_num)) (h.n.lower (by norm_num)) hy hw hz.m hz.n⟩

end ShiftVariation

end TruthMines.SubextremalKerrHorizonGluing.Pulse
