module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPulseMemory
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereIntegration

/-!
# Pole-regular rotating pulse amplitudes

Using arsinh of the compact amplitude, rather than a cutoff times
the hyperbolic radius, makes the anisotropic entry exactly a fourth
power at the opposite pole. The other stereographic chart can then
be written as an ordinary smooth polynomial tensor, with no
division by the squared distance to that pole.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def pulseRho (A t : ℝ) := Real.arsinh (A*amplitudeCut t)

lemma pulseRho_smooth (A : ℝ) : ContDiff ℝ ∞ (pulseRho A) :=
  Real.contDiff_arsinh.comp (contDiff_const.mul amplitudeCut_smooth)

lemma pulseRho_sinh (A t : ℝ) : Real.sinh (pulseRho A t)=A*amplitudeCut t :=
  Real.sinh_arsinh _

theorem poleRotation_memory (u v A σ : ℝ) (i j : Fin 2) :
    fourReading u v (pulseRho A) (fun t=>σ*turnPhase t) i j=
      σ*turnFactor u v*A^2*(!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [fourReading_memory u v (pulseRho_smooth A) (contDiff_const.mul turnPhase_smooth)]
  have he (t : ℝ) : deriv (fun t=>σ*turnPhase t) t*(Real.sinh (pulseRho A t))^2=
      (σ*A^2)*deriv turnPhase t := by
    rw [((turnPhase_smooth.differentiable (by simp) t).hasDerivAt.const_mul σ).deriv,pulseRho_sinh]
    by_cases hl : (1/4:ℝ)≤t
    · by_cases hr : t≤3/4
      · rw [amplitudeCut_one hl hr,mul_one]; ring
      · rw [turnPhase_deriv_zero_right (by linarith : (5/8:ℝ)<t)]; ring
    · rw [turnPhase_deriv_zero_left (by linarith : t<3/8)]; ring
  simp_rw [he,sumReading_smul]
  unfold turnFactor
  ring

/-- Local angular tensor relative to the round stereographic
coordinate metric. Both entries of the anisotropy are linear in the
actual hyperbolic sine A*amplitudeCut, not its approximation. -/
def regularShape (w χ : ℝ) : Fin 3→ℝ :=
  ![Real.sqrt (1+w^2)+w*Real.cos χ,w*Real.sin χ,Real.sqrt (1+w^2)-w*Real.cos χ]

lemma regularShape_eq (w χ : ℝ) : regularShape w χ=shape (Real.arsinh w) χ := by
  funext i
  have he : Real.cosh (Real.arsinh w)=Real.sqrt (1+w^2) := by
    have h := Real.cosh_sq_sub_sinh_sq (Real.arsinh w)
    rw [Real.sinh_arsinh] at h
    rw [← Real.sqrt_sq (Real.cosh_pos _).le]
    congr 1
    linarith
  fin_cases i <;> simp [regularShape,shape,Real.sinh_arsinh,he]

/-- Dimensionless orthogonal part of the stereographic Jacobian is
the actual reflection in the radial direction. Its spin-two action
has quartic numerators. -/
def quarticCos (p : Pt2) :=
  (p.2^2-p.1^2)^2-(-2*p.1*p.2)^2

def quarticSin (p : Pt2) :=
  2*(p.2^2-p.1^2)*(-2*p.1*p.2)

lemma quartic_norm (p : Pt2) : quarticCos p^2+quarticSin p^2=(normSq2 p)^4 := by
  unfold quarticCos quarticSin normSq2
  ring

def reflectedShape (w Q χ : ℝ) (p : Pt2) : Fin 3→ℝ :=
  let C := Q*(quarticCos p*Real.cos χ+quarticSin p*Real.sin χ)
  let S := Q*(quarticSin p*Real.cos χ-quarticCos p*Real.sin χ)
  ![Real.sqrt (1+w^2)+C,S,Real.sqrt (1+w^2)-C]

lemma reflectedShape_det (Q χ : ℝ) (p : Pt2) :
    let w := (normSq2 p)^2*Q
    reflectedShape w Q χ p 0*reflectedShape w Q χ p 2-
      (reflectedShape w Q χ p 1)^2=1 := by
  dsimp only
  simp [reflectedShape]
  have h := Real.sq_sqrt (show 0≤1+((normSq2 p)^2*Q)^2 by positivity)
  have hq := quartic_norm p
  linear_combination h - Q^2*(normSq2 p)^4*Real.sin_sq_add_cos_sq χ -
    Q^2*((Real.cos χ)^2+(Real.sin χ)^2)*hq

lemma reflectedShape_pole (Q χ : ℝ) :
    reflectedShape 0 Q χ (0,0)=![1,0,1] := by
  funext i
  fin_cases i <;> simp [reflectedShape,quarticCos,quarticSin]

lemma reflectedShape_pos (Q χ : ℝ) (p : Pt2) :
    0<reflectedShape ((normSq2 p)^2*Q) Q χ p 0 := by
  let w := (normSq2 p)^2*Q
  let S := Real.sqrt (1+w^2)
  let C := Q*(quarticCos p*Real.cos χ+quarticSin p*Real.sin χ)
  let D := Q*(quarticSin p*Real.cos χ-quarticCos p*Real.sin χ)
  have h : S^2-C^2-D^2=1 := by
    have he := reflectedShape_det Q χ p
    change (S+C)*(S-C)-D^2=1 at he
    linear_combination he
  have hS : 0<S := Real.sqrt_pos.mpr (by positivity)
  change 0<S+C
  nlinarith [sq_nonneg (S+C),sq_nonneg (S-C),sq_nonneg D]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
