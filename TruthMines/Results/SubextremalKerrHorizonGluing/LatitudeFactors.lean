module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeElimination
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudePhase

/-!
# Rational factors of the separated Kerr equations
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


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

end TruthMines.SubextremalKerrHorizonGluing.Latitude
