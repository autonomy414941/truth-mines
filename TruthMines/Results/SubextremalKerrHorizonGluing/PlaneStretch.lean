module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PlaneShear

/-!
# Expansion and shear energy of polarized angular data
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


open Real

variable {i : Fin 4} {z : Vec4}

lemma Base.energy (A : Base) (z : Vec4) :
    sphereMetricVShearSq4 A.l A.m A.n z = 4*A.contract 1 z := by
  simp only [sphereMetricVShearSq4,contract,xx,xy,yx,yy,x,y,w,det,div_eq_mul_inv]
  ring

lemma angular_weight (z : Vec4) : PD 1 z roundWeight4 0 := by
  have hd : DifferentiableAt ℝ roundWeight4 z :=
    (contDiff_roundWeight4 (n := 1)).differentiable one_ne_zero z
  refine ⟨hd,pderiv4_eq_zero_of_indep hd ?_⟩
  intro t
  simp [roundWeight4,basisVec4_apply]

def density (z : Vec4) := exp (z 1)

lemma density_time (z : Vec4) : PD 1 z density (density z) :=
  (PD.time z).exp.value (mul_one _)

lemma density_angle (hi : i ≠ 1) : PD i z density 0 :=
  (PD.angle hi).exp.value (mul_zero _)

def windowArea (z : Vec4) := density z * roundWeight4 z

lemma windowArea_pos (z : Vec4) : 0 < windowArea z :=
  mul_pos (exp_pos _) (roundWeight4_pos z)

lemma windowArea_time (z : Vec4) : PD 1 z windowArea (windowArea z * 1) := by
  apply ((density_time z).mul (angular_weight z)).value
  rw [mul_zero,add_zero,mul_one]
  rfl

def volumeD (i : Fin 4) (z : Vec4) := pderiv4 i roundWeight4 z / roundWeight4 z

lemma windowArea_angle (hi : i ≠ 1) :
    PD i z windowArea (windowArea z * volumeD i z) := by
  apply ((density_angle hi).mul (PD.of_diff i
    ((contDiff_roundWeight4 (n := 1)).differentiable one_ne_zero z))).value
  unfold windowArea volumeD
  rw [zero_mul,zero_add,mul_assoc,mul_div_cancel₀ _ (roundWeight4_ne_zero z)]

namespace Polarization

variable (E : Polarization) (Ω : Vec4 → ℝ) {ρ : Vec4 → ℝ}

def window (ρ : Vec4 → ℝ) := E.shear Ω windowArea ρ

lemma expansion (hρ : DifferentiableAt ℝ ρ z) :
    (E.window Ω ρ).Logarithmic E 1 z 1 (pderiv4 1 ρ z) :=
  E.logarithmic Ω (windowArea_pos _).ne' (windowArea_time _) (PD.of_diff _ hρ)

lemma angular (hρ : DifferentiableAt ℝ ρ z) (hi : i ≠ 1) :
    (E.window Ω ρ).Logarithmic E i z (volumeD i z) (pderiv4 i ρ z) :=
  E.logarithmic Ω (windowArea_pos _).ne' (windowArea_angle hi) (PD.of_diff _ hρ)

lemma energy (hρ : DifferentiableAt ℝ ρ z) :
    let A := E.shear Ω roundWeight4 ρ
    sphereMetricVShearSq4 A.l A.m A.n z = 2 * (pderiv4 1 ρ z) ^ 2 := by
  have he := E.logarithmic Ω (roundWeight4_ne_zero z)
    ((angular_weight z).value (mul_zero _).symm) (PD.of_diff _ hρ)
  dsimp only
  rw [Base.energy,he.inner he]
  ring

end Polarization

end TruthMines.SubextremalKerrHorizonGluing.Optics
