module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerGram
public import TruthMines.Core.Geometry.Lorentzian.Ernst.RodCornerHeight
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weyl coordinates at a regular nondegenerate horizon-axis corner

The regular rotation coordinate is the first quadrant coordinate and
the regular nondegenerate horizon coordinate is the second. The meridional
metric has smooth diagonal components and the off-diagonal component
vanishes at both edges. The area radius is the product of the two regular
coordinates and the positive Killing Gram factor. The oriented Hodge
conjugacy fixes the Weyl height, and implies sector-uniform norm scale.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

/-- Closed reflected local quadrant, before passing to singular Weyl coordinates. -/
def closedCornerQuadrant (r : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 r) ×ˢ (Icc 0 r)

/-- Coordinate Hodge star on one-forms for a positive meridional metric,
oriented by the first and then the second regular coordinate. -/
def meridionalHodge (q : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(q 0 1*α 0-q 0 0*α 1)/√q.det,
    (q 1 1*α 0-q 1 0*α 1)/√q.det]

/-- Smooth coefficients and first radius-factor derivatives in the regular
quadrant. The mixed metric entry is the product of the two coordinates
and the stored smooth coefficient, not a new metric replacement. -/
structure RegularCornerCoefficients where
  qAA : ℝ × ℝ → ℝ
  qHH : ℝ × ℝ → ℝ
  qMixedFactor : ℝ × ℝ → ℝ
  kappa : ℝ × ℝ → ℝ
  kappaA : ℝ × ℝ → ℝ
  kappaH : ℝ × ℝ → ℝ

namespace RegularCornerCoefficients

variable (D : RegularCornerCoefficients)

/-- Components of the regular meridional metric. -/
def metric (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![D.qAA p, p.1*p.2*D.qMixedFactor p; p.1*p.2*D.qMixedFactor p, D.qHH p]

def areaRadius (p : ℝ × ℝ) : ℝ := p.1*p.2*D.kappa p

/-- The coordinate differential of the Killing area radius after the
product rule. Its components are certified by the two derivative lemmas. -/
def areaDifferential (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![p.2*(D.kappa p+p.1*D.kappaA p), p.1*(D.kappa p+p.2*D.kappaH p)]

theorem areaDifferential_axis (p : ℝ × ℝ)
    (h : HasDerivAt (fun s => D.kappa (s,p.2)) (D.kappaA p) p.1) :
    HasDerivAt (fun s => D.areaRadius (s,p.2)) (D.areaDifferential p 0) p.1 := by
  convert ((hasDerivAt_id p.1).mul_const p.2).mul h using 1
  · funext s; rfl
  · simp [areaDifferential]; ring

theorem areaDifferential_horizon (p : ℝ × ℝ)
    (h : HasDerivAt (fun t => D.kappa (p.1,t)) (D.kappaH p) p.2) :
    HasDerivAt (fun t => D.areaRadius (p.1,t)) (D.areaDifferential p 1) p.2 := by
  convert ((hasDerivAt_id p.2).const_mul p.1).mul h using 1
  · funext t; rfl
  · simp [areaDifferential]; ring

/-- Positive scaled axial rate of the conjugate height, extended smoothly
through the axis coordinate zero. -/
def axisRate (p : ℝ × ℝ) : ℝ :=
  (D.qAA p*(D.kappa p+p.2*D.kappaH p) -
    (p.2)^2*D.qMixedFactor p*(D.kappa p+p.1*D.kappaA p))/√(D.metric p).det

/-- Positive scaled horizon rate of the conjugate height. -/
def horizonRate (p : ℝ × ℝ) : ℝ :=
  (D.qHH p*(D.kappa p+p.1*D.kappaA p) -
    (p.1)^2*D.qMixedFactor p*(D.kappa p+p.2*D.kappaH p))/√(D.metric p).det

theorem hodge_axis (p : ℝ × ℝ) :
    meridionalHodge (D.metric p) (D.areaDifferential p) 0 = -p.1*D.axisRate p := by
  simp [meridionalHodge, metric, areaDifferential, axisRate]
  ring

theorem hodge_horizon (p : ℝ × ℝ) :
    meridionalHodge (D.metric p) (D.areaDifferential p) 1 = p.2*D.horizonRate p := by
  simp [meridionalHodge, metric, areaDifferential, horizonRate]
  ring

/-- Regular metric and radius-factor coefficients at the actual junction. -/
structure RegularAtCorner (D : RegularCornerCoefficients) : Prop where
  cAA : ContinuousAt D.qAA 0
  cHH : ContinuousAt D.qHH 0
  cMixed : ContinuousAt D.qMixedFactor 0
  cK : ContinuousAt D.kappa 0
  cKA : ContinuousAt D.kappaA 0
  cKH : ContinuousAt D.kappaH 0
  pAA : 0 < D.qAA 0
  pHH : 0 < D.qHH 0
  pK : 0 < D.kappa 0

private theorem det_identity (p : ℝ × ℝ) :
    (D.metric p).det = D.qAA p * D.qHH p - (p.1*p.2*D.qMixedFactor p)^2 := by
  simp [metric, Matrix.det_fin_two, pow_two]

theorem RegularAtCorner.rates_continuous_positive (h : D.RegularAtCorner) :
    (ContinuousAt D.axisRate 0 ∧ 0 < D.axisRate 0) ∧
    (ContinuousAt D.horizonRate 0 ∧ 0 < D.horizonRate 0) := by
  have hx : ContinuousAt (fun p : ℝ × ℝ => p.1) 0 := continuous_fst.continuousAt
  have hy : ContinuousAt (fun p : ℝ × ℝ => p.2) 0 := continuous_snd.continuousAt
  have dpos : 0 < (D.metric 0).det := by
    simpa [det_identity] using mul_pos h.pAA h.pHH
  have cd : ContinuousAt (fun p => √(D.metric p).det) 0 := by
    apply Real.continuous_sqrt.continuousAt.comp
    simp only [det_identity]
    exact (h.cAA.mul h.cHH).sub (((hx.mul hy).mul h.cMixed).pow 2)
  have dn : √(D.metric 0).det ≠ 0 := (Real.sqrt_pos.mpr dpos).ne'
  have pa : 0 < D.axisRate 0 := by
    simpa [axisRate] using div_pos (mul_pos h.pAA h.pK) (Real.sqrt_pos.mpr dpos)
  have ph : 0 < D.horizonRate 0 := by
    simpa [horizonRate] using div_pos (mul_pos h.pHH h.pK) (Real.sqrt_pos.mpr dpos)
  refine ⟨⟨?_,pa⟩,⟨?_,ph⟩⟩
  · unfold axisRate
    exact ((h.cAA.mul (h.cK.add (hy.mul h.cKH))).sub
      (((hy.pow 2).mul h.cMixed).mul (h.cK.add (hx.mul h.cKA)))).div cd dn
  · unfold horizonRate
    exact ((h.cHH.mul (h.cK.add (hx.mul h.cKA))).sub
      (((hx.pow 2).mul h.cMixed).mul (h.cK.add (hy.mul h.cKH)))).div cd dn

end RegularCornerCoefficients

/-- The two actual coordinate derivatives of the product radius. -/
def radiusCoordinateDerivatives (D : RegularCornerCoefficients) (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![deriv (fun u => D.areaRadius (u,p.2)) p.1, deriv (fun v => D.areaRadius (p.1,v)) p.2]

/-- The geometric conjugacy statement `dz = *dρ` in the regular
coordinate patch, written as both genuine directional derivatives. -/
structure WeylConjugacyOn (D : RegularCornerCoefficients) (z : ℝ × ℝ → ℝ)
    (s : Set (ℝ × ℝ)) : Prop where
  radius_axis : ∀ p ∈ s, HasDerivAt (fun u => D.areaRadius (u,p.2)) (D.areaDifferential p 0) p.1
  radius_horizon : ∀ p ∈ s, HasDerivAt (fun v => D.areaRadius (p.1,v)) (D.areaDifferential p 1) p.2
  height_axis : ∀ p ∈ s,
    HasDerivAt (fun u => z (u,p.2)) (meridionalHodge (D.metric p) (radiusCoordinateDerivatives D p) 0) p.1
  height_horizon : ∀ p ∈ s,
    HasDerivAt (fun v => z (p.1,v)) (meridionalHodge (D.metric p) (radiusCoordinateDerivatives D p) 1) p.2

private theorem radiusCoordinateDerivatives_eq {D : RegularCornerCoefficients} {p : ℝ × ℝ}
    (ha : HasDerivAt (fun u => D.areaRadius (u,p.2)) (D.areaDifferential p 0) p.1)
    (hh : HasDerivAt (fun v => D.areaRadius (p.1,v)) (D.areaDifferential p 1) p.2) :
    radiusCoordinateDerivatives D p = D.areaDifferential p := by
  funext i
  fin_cases i
  · exact ha.deriv
  · exact hh.deriv

/-- Evaluate the genuine Weyl radius differential from its regular factorization. -/
theorem WeylConjugacyOn.radiusDifferential_eq {D : RegularCornerCoefficients}
    {z : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (h : WeylConjugacyOn D z s) {p : ℝ × ℝ} (hp : p ∈ s) :
    radiusCoordinateDerivatives D p = D.areaDifferential p :=
  radiusCoordinateDerivatives_eq (h.radius_axis p hp) (h.radius_horizon p hp)

/-- Build the conjugacy interface using the regular radius factor and
its actual coordinate derivatives. -/
theorem WeylConjugacyOn.of_factorDerivatives
    {D : RegularCornerCoefficients} {z : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hkA : ∀ p ∈ s, HasDerivAt (fun u => D.kappa (u,p.2)) (D.kappaA p) p.1)
    (hkH : ∀ p ∈ s, HasDerivAt (fun v => D.kappa (p.1,v)) (D.kappaH p) p.2)
    (hzA : ∀ p ∈ s,
      HasDerivAt (fun u => z (u,p.2)) (meridionalHodge (D.metric p) (D.areaDifferential p) 0) p.1)
    (hzH : ∀ p ∈ s,
      HasDerivAt (fun v => z (p.1,v)) (meridionalHodge (D.metric p) (D.areaDifferential p) 1) p.2) :
    WeylConjugacyOn D z s := by
  have ha p hp := D.areaDifferential_axis p (hkA p hp)
  have hh p hp := D.areaDifferential_horizon p (hkH p hp)
  refine ⟨ha,hh,?_,?_⟩
  · intro p hp
    rw [radiusCoordinateDerivatives_eq (ha p hp) (hh p hp)]
    exact hzA p hp
  · intro p hp
    rw [radiusCoordinateDerivatives_eq (ha p hp) (hh p hp)]
    exact hzH p hp

end

end TruthMines.Core.Geometry.Lorentzian.Ernst
