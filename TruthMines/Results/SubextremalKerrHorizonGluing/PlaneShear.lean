module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion
public import TruthMines.Results.SubextremalKerrHorizonGluing.DirectionalRule

/-!
# Plane polarized shears in angular area coordinates
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


open Real

structure Polarization where
  x : ℝ
  y : ℝ
  unit : x^2 + y^2 = 1

namespace Polarization

def plus : Polarization := ⟨1,0,by norm_num⟩

def cross : Polarization := ⟨0,1,by norm_num⟩

/-- The determinant-one factor is the exponential of the symmetric
trace-free matrix with first row (x,y), multiplied by the amplitude. -/
def shear (E : Polarization) (Ω F ρ : Vec4 → ℝ) : Base where
  Ω := Ω
  l z := F z * (cosh (ρ z) + E.x * sinh (ρ z))
  m z := F z * (E.y * sinh (ρ z))
  n z := F z * (cosh (ρ z) - E.x * sinh (ρ z))

variable (E : Polarization) {Ω F ρ : Vec4 → ℝ} {z : Vec4} {i : Fin 4}

lemma det (Ω F ρ : Vec4 → ℝ) (z : Vec4) : (E.shear Ω F ρ).det z = F z ^ 2 := by
  simp only [shear,Base.det]
  linear_combination (F z)^2 * Real.cosh_sq_sub_sinh_sq (ρ z) -
    (F z)^2 * Real.sinh (ρ z)^2 * E.unit

lemma pos (Ω : Vec4 → ℝ) (h : 0 < F z) (ρ : Vec4 → ℝ) : 0 < (E.shear Ω F ρ).l z := by
  refine mul_pos h ?_
  have hm : |E.x * sinh (ρ z)| < cosh (ρ z) := by
    refine (sq_lt_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).mp ?_
    rw [sq_abs,mul_pow]
    nlinarith [Real.cosh_sq_sub_sinh_sq (ρ z),congrArg (fun v => v * sinh (ρ z)^2) E.unit,
      sq_nonneg (E.y * sinh (ρ z))]
  linarith [neg_abs_le (E.x * sinh (ρ z))]

lemma columns (Ω : Vec4 → ℝ) {t a : ℝ} (hF : PD i z F (F z * t)) (hρ : PD i z ρ a) :
    let B := E.shear Ω F ρ
    pderiv4 i B.l z = B.l z * (t + E.x*a) + B.m z * (E.y*a) ∧
    pderiv4 i B.m z = B.m z * (t + E.x*a) + B.n z * (E.y*a) ∧
    pderiv4 i B.m z = B.l z * (E.y*a) + B.m z * (t - E.x*a) ∧
    pderiv4 i B.n z = B.m z * (E.y*a) + B.n z * (t - E.x*a) := by
  have hu := hρ.sinh.scale E.x
  have hv := hρ.sinh.scale E.y
  simp only [shear]
  rw [(hF.mul (hρ.cosh.add hu)).eq,(hF.mul hv).eq,(hF.mul (hρ.cosh.sub hu)).eq]
  refine ⟨?_,by ring,by ring,?_⟩
  · linear_combination -F z * a * sinh (ρ z) * E.unit
  · linear_combination -F z * a * sinh (ρ z) * E.unit

end Polarization

namespace Base

variable {A : Base} {i : Fin 4} {z : Vec4}

lemma column {u v : Vec4 → ℝ} {s t : ℝ}
    (h : A.det z ≠ 0)
    (hu : pderiv4 i u z = A.l z * s + A.m z * t)
    (hv : pderiv4 i v z = A.m z * s + A.n z * t) :
    (A.x z * pderiv4 i u z + A.y z * pderiv4 i v z) / 2 = s / 2 ∧
    (A.y z * pderiv4 i u z + A.w z * pderiv4 i v z) / 2 = t / 2 := by
  rw [hu,hv,x,y,w]
  constructor <;> field_simp [h] <;> unfold det <;> ring

structure Logarithmic (A : Base) (E : Polarization) (i : Fin 4) (z : Vec4)
    (t a : ℝ) : Prop where
  xx : A.xx i z = (t + E.x*a)/2
  xy : A.xy i z = (E.y*a)/2
  yx : A.yx i z = (E.y*a)/2
  yy : A.yy i z = (t - E.x*a)/2

variable {E : Polarization} {s t a b : ℝ}

lemma Logarithmic.trace (h : A.Logarithmic E i z t a) : A.tr i z = t := by
  rw [tr,h.xx,h.yy]
  ring

lemma Logarithmic.inner (h : A.Logarithmic E i z t a) (k : A.Logarithmic E 1 z s b) :
    A.contract i z = (t*s + a*b)/2 := by
  rw [contract,h.xx,h.xy,h.yx,h.yy,k.xx,k.xy,k.yx,k.yy]
  linear_combination a*b/2 * E.unit

end Base

theorem Polarization.logarithmic (E : Polarization) (Ω : Vec4 → ℝ)
    {F ρ : Vec4 → ℝ} {i : Fin 4} {z : Vec4} {t a : ℝ}
    (hf : F z ≠ 0) (hF : PD i z F (F z * t)) (hρ : PD i z ρ a) :
    (E.shear Ω F ρ).Logarithmic E i z t a := by
  have hd := (E.det Ω F ρ z).trans_ne (pow_ne_zero _ hf)
  obtain ⟨ha,hb,hc,hd'⟩ := E.columns Ω hF hρ
  obtain ⟨hu,hv⟩ := Base.column hd ha hb
  obtain ⟨hx,hy⟩ := Base.column hd hc hd'
  exact ⟨hu,hx,hv,hy⟩

end TruthMines.SubextremalKerrHorizonGluing.Optics
