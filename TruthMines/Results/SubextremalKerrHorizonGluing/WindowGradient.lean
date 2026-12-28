module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion
public import TruthMines.Results.SubextremalKerrHorizonGluing.DirectionalRule

/-!
# Polarized shear, expansion and angular forcing
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

/-! ## Plane polarized shears in angular area coordinates -/

section PlaneShear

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

end PlaneShear

/-! ## Expansion and shear energy of polarized angular data -/

section PlaneStretch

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

end Polarization

end PlaneStretch

/-! ## The divergence of a shear on the exponential area interval -/

section WindowShear

namespace Polarization

variable {E : Polarization} {Ω ρ : Vec4 → ℝ} {z : Vec4}

def lateral (ρ : Vec4 → ℝ) (i : Fin 4) (z : Vec4) :=
  pderiv4 i (pderiv4 1 ρ) z + volumeD i z * pderiv4 1 ρ z

lemma columns_on_window (E : Polarization) (Ω : Vec4 → ℝ) (hρ : ContDiffAt ℝ 2 ρ z) :
    let A := E.window Ω ρ
    (A.xx 1 =ᶠ[𝓝 z] fun u => (1 + E.x * pderiv4 1 ρ u) / 2) ∧
    (A.xy 1 =ᶠ[𝓝 z] fun u => E.y * pderiv4 1 ρ u / 2) ∧
    (A.yx 1 =ᶠ[𝓝 z] fun u => E.y * pderiv4 1 ρ u / 2) ∧
    (A.yy 1 =ᶠ[𝓝 z] fun u => (1 - E.x * pderiv4 1 ρ u) / 2) ∧
    (A.tr 1 =ᶠ[𝓝 z] fun _ => 1) := by
  have hc := hρ.eventually (by decide)
  have he := hc.mono fun _ hu => E.expansion Ω (hu.differentiableAt (by decide))
  exact ⟨he.mono fun _ hu => hu.xx,he.mono fun _ hu => hu.xy,he.mono fun _ hu => hu.yx,
    he.mono fun _ hu => hu.yy,he.mono fun _ hu => hu.trace⟩

lemma half {i : Fin 4} {f : Vec4 → ℝ} {d : ℝ}
    (h : PD i z f d) : PD i z (fun u => f u / 2) (d / 2) :=
  (h.div (PD.const 2) (by norm_num)).value (by ring)

lemma divergence_x (E : Polarization) (Ω : Vec4 → ℝ) (hρ : ContDiffAt ℝ 2 ρ z) :
    let A := E.window Ω ρ
    A.div 2 (A.xx 1) (A.yx 1) z =
      (E.x * lateral ρ 2 z + E.y * lateral ρ 3 z - pderiv4 1 ρ z * pderiv4 2 ρ z)/2 := by
  have hs := hρ.differentiableAt (by decide)
  have hv := (contDiffAt_pderiv4 (n := 1) 1 hρ (by decide)).differentiableAt one_ne_zero
  obtain ⟨ha,_,hb,_,_⟩ := E.columns_on_window Ω hρ
  have h₂ := E.angular Ω hs (by decide : (2 : Fin 4) ≠ 1)
  have h₃ := E.angular Ω hs (by decide : (3 : Fin 4) ≠ 1)
  have h₁ := E.expansion Ω hs
  dsimp only [Base.div,lateral]
  rw [pderiv4_eq_of_eventuallyEq ha,pderiv4_eq_of_eventuallyEq hb,
    (half ((PD.const 1).add ((PD.of_diff 2 hv).scale E.x))).eq,
    (half ((PD.of_diff 3 hv).scale E.y)).eq,h₂.trace,h₃.trace,h₁.xx,h₁.yx,h₂.inner h₁]
  ring

lemma divergence_y (E : Polarization) (Ω : Vec4 → ℝ) (hρ : ContDiffAt ℝ 2 ρ z) :
    let A := E.window Ω ρ
    A.div 3 (A.xy 1) (A.yy 1) z =
      (E.y * lateral ρ 2 z - E.x * lateral ρ 3 z - pderiv4 1 ρ z * pderiv4 3 ρ z)/2 := by
  have hs := hρ.differentiableAt (by decide)
  have hv := (contDiffAt_pderiv4 (n := 1) 1 hρ (by decide)).differentiableAt one_ne_zero
  obtain ⟨_,ha,_,hb,_⟩ := E.columns_on_window Ω hρ
  have h₂ := E.angular Ω hs (by decide : (2 : Fin 4) ≠ 1)
  have h₃ := E.angular Ω hs (by decide : (3 : Fin 4) ≠ 1)
  have h₁ := E.expansion Ω hs
  dsimp only [Base.div,lateral]
  rw [pderiv4_eq_of_eventuallyEq ha,pderiv4_eq_of_eventuallyEq hb,
    (half ((PD.of_diff 2 hv).scale E.y)).eq,
    (half ((PD.const 1).sub ((PD.of_diff 3 hv).scale E.x))).eq,
    h₂.trace,h₃.trace,h₁.xy,h₁.yy,h₃.inner h₁]
  ring

end Polarization

end WindowShear

/-! ## Forcing terms on a polarized interval of exponential area -/

namespace Polarization

variable {E : Polarization} {Ω ρ : Vec4 → ℝ} {z : Vec4}

def expense (ρ : Vec4 → ℝ) (z : Vec4) := (1 + pderiv4 1 ρ z ^ 2)/4

def work (ρ : Vec4 → ℝ) (i : Fin 4) (z : Vec4) :=
  pderiv4 1 ρ z * (pderiv4 i ρ z + 2 * pderiv4 i (pderiv4 1 ρ) z)

def impulse (ρ : Vec4 → ℝ) (i : Fin 4) (a b : ℝ) (z : Vec4) :=
  density z / 2 * (work ρ i z - a * lateral ρ 2 z - b * lateral ρ 3 z)

lemma charge (hρ : ContDiffAt ℝ 2 ρ z)
    (h : (E.window Ω ρ).logD 1 =ᶠ[𝓝 z] expense ρ) (i : Fin 4) :
    pderiv4 i ((E.window Ω ρ).logD 1) z = pderiv4 1 ρ z * pderiv4 i (pderiv4 1 ρ) z / 2 := by
  have hp := PD.of_diff i ((contDiffAt_pderiv4 (n := 1) 1 hρ
    (by decide)).differentiableAt one_ne_zero)
  have ha := (((PD.const 1).add (hp.mul hp)).div (PD.const 4) (by norm_num)).eq
  simp only [← sq] at ha
  rw [pderiv4_eq_of_eventuallyEq h]
  unfold expense
  rw [ha]
  ring

theorem gradient_x (hρ : ContDiffAt ℝ 2 ρ z)
    (h : (E.window Ω ρ).logD 1 =ᶠ[𝓝 z] expense ρ) :
    let A := E.window Ω ρ
    A.gradient density 2 (A.xx 1) (A.yx 1) z = impulse ρ 2 E.x E.y z := by
  have ht := (E.columns_on_window Ω hρ).2.2.2.2
  dsimp only [Base.gradient,impulse,work]
  rw [pderiv4_eq_of_eventuallyEq ht,pderiv4_const,charge hρ h,E.divergence_x Ω hρ]
  ring

theorem gradient_y (hρ : ContDiffAt ℝ 2 ρ z)
    (h : (E.window Ω ρ).logD 1 =ᶠ[𝓝 z] expense ρ) :
    let A := E.window Ω ρ
    A.gradient density 3 (A.xy 1) (A.yy 1) z = impulse ρ 3 E.y (-E.x) z := by
  have ht := (E.columns_on_window Ω hρ).2.2.2.2
  dsimp only [Base.gradient,impulse,work]
  rw [pderiv4_eq_of_eventuallyEq ht,pderiv4_const,charge hρ h,E.divergence_y Ω hρ]
  ring

end Polarization

end TruthMines.SubextremalKerrHorizonGluing.Optics
