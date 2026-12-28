module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeElimination
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudePhase

/-!
# Rational coefficients of the first Kerr moment
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Latitude

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ## Rational factors of the separated Kerr equations -/

def Z := sectionOf (fun t => (t : ℂ)) Complex.ofRealCLM.contDiff.contDiffOn

@[simp] lemma ev_Z (z : inside) : ev z Z = (z.val : ℂ) := rfl

@[simp] lemma D_one : D 1 = 0 := by simpa using D_C 1
@[simp] lemma D_Z : D Z = 1 := by
  refine D_eq (u := fun t => (t : ℂ)) (fun _ => rfl) ?_
  intro z
  rw [map_one]
  exact Complex.ofRealCLM.hasDerivAt

def Nonzero (p : A) : Prop := ∀ z, ev z p ≠ 0

def reciprocal (p : A) (hp : Nonzero p) : A :=
  sectionOf (fun x => (extend p x)⁻¹) ((extend_smooth p).inv fun z hz =>
    by rw [extend_eq hz]; exact hp _)

@[simp] lemma ev_reciprocal (p : A) (hp : Nonzero p) (z : inside) :
    ev z (reciprocal p hp) = (ev z p)⁻¹ := by simp [reciprocal, extend_eq z.property]

lemma recip_cancel {p : A} (hp : Nonzero p) : p * reciprocal p hp = 1 := by
  ext z
  simp [hp _]

lemma D_reciprocal {p : A} (hp : Nonzero p) :
    D (reciprocal p hp) = -D p * (reciprocal p hp)^2 := by
  have h := congrArg D (recip_cancel hp)
  rw [D_mul, D_one] at h
  linear_combination reciprocal p hp * h - D (reciprocal p hp) * recip_cancel hp

def radial : A := 1-Z*Z

lemma radial_ne : Nonzero radial := by
  intro z
  have h : 0 < 1 - z.val*z.val := by nlinarith [z.property.1, z.property.2]
  simpa [radial] using Complex.ofReal_ne_zero.mpr h.ne'

def invR := reciprocal radial radial_ne
def drift : A := -(Z+Z) * invR

@[simp] lemma D_invR : D invR = -drift * invR := by
  have hr : D radial = -(Z+Z) := by simp [radial]
  unfold drift invR
  rw [D_reciprocal, hr]
  ring

lemma D_drift : D drift = -2*invR - drift*drift := by
  rw [show drift = (0-(Z+Z))*invR by simp [drift], D_mul, D_invR, D_sub, D_zero, D_add, D_Z]
  unfold drift
  ring

def spin (b : ℝ) : ℂ := Complex.I * b
def h (b : ℝ) : ℂ := 1 - spin b ^ 2
def T (b : ℝ) : A := 1 + C (spin b) * Z

lemma T_ne (b : ℝ) : Nonzero (T b) := by
  intro z he
  have hre := congrArg Complex.re he
  simp [T, spin] at hre

def invT (b : ℝ) := reciprocal (T b) (T_ne b)
def twist (b : ℝ) : A := C (spin b) * invT b

lemma h_eq (b : ℝ) : h b = ((1+b^2 : ℝ) : ℂ) := by
  simp [h, spin, mul_pow, Complex.I_sq]

lemma h_ne (b : ℝ) : h b ≠ 0 := by
  rw [h_eq, Complex.ofReal_ne_zero]
  positivity

@[simp] lemma D_T (b : ℝ) : D (T b) = C (spin b) := by simp [T]

lemma D_T' (b : ℝ) : D (T b) = twist b * T b := by
  rw [D_T, twist, invT, mul_comm _ (T b), ← mul_assoc, mul_comm (T b),
    mul_assoc, recip_cancel, mul_one]

@[simp] lemma D_invT (b : ℝ) : D (invT b) = -twist b * invT b := by
  rw [invT, D_reciprocal, D_T]
  unfold twist invT
  ring

lemma D_twist (b : ℝ) : D (twist b) = -twist b * twist b := by
  rw [twist, D_mul, D_C, D_invT]
  unfold twist
  ring

/-! ## The four coefficient identities for the Kerr first moment -/

def halfGap (b : ℝ) := (1-b^2)/2

def y (b m : ℝ) : A := C m * invR - C (rate b m (halfGap b)) + twist b
def x (b m : ℝ) : A := drift - y b m
def curvature (b : ℝ) : A := C (h b) * T (-b) * invR * (invT b * invT b)
def residue (b m : ℝ) : A :=
  C (-6 * frequency b m (halfGap b) / h b) * T (-b) * invR

lemma spin_neg (b : ℝ) : spin (-b) = -spin b := by simp [spin]

lemma freq_eq (b m : ℝ) :
    frequency b m (halfGap b) = (1 + spin b ^ 2)/2 + spin b * m := by
  have he : frequency b m (halfGap b) = (halfGap b : ℂ) + Complex.I * (b*m : ℝ) := by
    simp [frequency, Complex.ext_iff]
  rw [he]
  simp [halfGap, spin, mul_pow, Complex.I_sq]
  ring

lemma rate_eq (b m δ : ℝ) :
    rate b m δ = -spin b * frequency b m δ / h b := by
  rw [eq_div_iff (h_ne b), h_eq]
  have h0 : 1+b^2 ≠ 0 := by positivity
  apply Complex.ext <;> simp [frequency, rate, spin, pow_two] <;> field_simp

lemma rate_neg (b m δ : ℝ) : rate (-b) (-m) δ = -rate b m δ := by
  apply Complex.ext <;> simp [rate] <;> ring

lemma freq_neg (b m δ : ℝ) : frequency (-b) (-m) δ = frequency b m δ := by
  simp [frequency]

lemma halfGap_neg (b : ℝ) : halfGap (-b) = halfGap b := by simp [halfGap]

lemma diff_xy (b m : ℝ) :
    x (-b) (-m) + twist b - y b m = drift - twist (-b) := by
  simp only [x, y, halfGap_neg, rate_neg, Complex.ofReal_neg, map_neg]
  ring

lemma D_curvature (b : ℝ) :
    D (curvature b) + (drift - twist (-b) + 2 * twist b) * curvature b = 0 := by
  unfold curvature
  simp only [D_mul, D_C, D_T', D_invR, D_invT]
  ring

lemma D_residue (b m : ℝ) :
    D (residue b m) + (drift - twist (-b)) * residue b m = 0 := by
  unfold residue
  simp only [D_mul, D_C, D_T', D_invR]
  ring

lemma D_y (b m : ℝ) :
    D (y b m) = -C m * drift * invR - twist b * twist b := by
  simp only [y, D_add, D_sub, D_mul, D_C, D_invR, D_twist]
  ring

/-! ## The mixed curvature term and the nonvanishing subextremal residue -/

private lemma mix_scalar (a z m : ℂ) (hr : 1-z*z ≠ 0) (hh : 1-a^2 ≠ 0)
    (hT : 1+a*z ≠ 0) (hS : 1+ -a*z ≠ 0) :
    let R := (1-z*z)⁻¹
    let H := -(z+z)*R
    let W := a*(1+a*z)⁻¹
    let U := -a*(1+ -a*z)⁻¹
    let q := (1+a^2)/2+a*m
    let l := -a*q/(1-a^2)
    let y := m*R-l+W
    let dy := -m*H*R - W*W
    let p := (1-a^2)*(1+ -a*z)*R*((1+a*z)⁻¹*(1+a*z)⁻¹)
    (-2*R) - H*H - dy - dy + (H-U+2*W)*(H-y-y) - p =
      (-6*q/(1-a^2))*(1+ -a*z)*R := by
  dsimp only
  simp only [← pow_two, neg_mul, ← sub_eq_add_neg] at hr hS ⊢
  have hp : 1 + z*a ≠ 0 := by rwa [mul_comm]
  have hm : 1 - z*a ≠ 0 := by rwa [mul_comm]
  field_simp [hr, hh, hS, hT, hp, hm]
  ring

lemma mixed (b m : ℝ) :
    D (x b m - y b m) + (drift - twist (-b) + 2*twist b)*(x b m - y b m) -
      curvature b = residue b m := by
  rw [x, D_sub, D_sub, D_drift, D_y]
  apply ext
  intro z
  have hr := radial_ne z
  have hT := T_ne b z
  have hS := T_ne (-b) z
  simp only [T, radial, spin_neg, map_add, map_sub, map_mul, map_one, ev_Z, ev_C] at hr hT hS
  simp only [drift, y, twist, residue, curvature, invR, invT, ev_reciprocal, T,
    radial, rate_eq, freq_eq, spin_neg, h, map_neg, map_add, map_sub, map_mul,
    map_ofNat, map_one, ev_Z, ev_C]
  exact mix_scalar (spin b) z.val m hr (h_ne b) hT hS

theorem kerr_relations (b m : ℝ) :
    Relations (x b m) (y b m) (x (-b) (-m)) (twist b) (curvature b) (residue b m) := by
  have he : x (-b) (-m) + 3 * twist b - y b m = drift - twist (-b) + 2 * twist b := by
    rw [← diff_xy b m]; ring
  exact ⟨D_twist b, he.symm ▸ D_curvature b, by rw [he]; exact mixed b m,
    by rw [diff_xy]; exact D_residue b m⟩

lemma curvature_nonzero (b : ℝ) : Nonzero (curvature b) := by
  intro z
  simp [curvature, invR, invT, h_ne, T_ne b z, T_ne (-b) z, radial_ne z]

lemma residue_nonzero {b : ℝ} (hb : |b| < 1) (m : ℝ) : Nonzero (residue b m) := by
  have hc : frequency b m (halfGap b) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [frequency, halfGap, Complex.zero_re] at hr
    nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  intro z
  simp [residue, invR, T_ne (-b) z, radial_ne z, hc, div_eq_mul_inv, h_ne]

end TruthMines.SubextremalKerrHorizonGluing.Latitude
