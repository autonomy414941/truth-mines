module

public import DirectSCC.Flow.Radial
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.AlignedFrame

/-! # A squared-time support in a normal chart -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def energy (A : Form E) (x : E) := (2:ℝ)⁻¹ * (-(A x x))
def speed (A : Form E) (x : E) := Real.sqrt (-A x x)
def rest (A : Form E) (l : ℝ) (x : E) := (2:ℝ)⁻¹ * ((l - speed A x) * (l - speed A x))

variable {A : Form E} {x : E}

lemma energy_deriv (ha : ∀ x y, A x y = A y x) (x : E) :
    HasFDerivAt (energy A) (-A x) x := by
  have hd := (A.hasFDerivAt (x:=x)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have h := hd.neg.const_mul (2:ℝ)⁻¹
  convert! h using 1
  ext v
  simp [ha x v, smul_eq_mul]
  ring

lemma speed_smooth (hx : A x x < 0) : ContDiffAt ℝ ∞ (speed A) x := by
  have hu : ContDiffAt ℝ ∞ (fun y => A y y) x :=
    A.contDiff.contDiffAt.clm_apply contDiffAt_id
  exact hu.neg.sqrt (neg_ne_zero.mpr hx.ne)

lemma speed_gt (hx : A x x < 0) : 0 < speed A x := Real.sqrt_pos.mpr (neg_pos.mpr hx)

lemma speed_sq (hx : A x x < 0) : speed A x ^ 2 = - A x x :=
  Real.sq_sqrt (neg_nonneg.mpr hx.le)

lemma speed_scale (A : Form E) (x : E) (s : ℝ) : speed A (s • x) = |s| * speed A x := by
  unfold speed
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [show -(s * (s * A x x)) = s^2 * (-A x x) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma speed_deriv (ha : ∀ x y, A x y = A y x) (hx : A x x < 0) :
    HasFDerivAt (speed A) (-(speed A x)⁻¹ • A x) x := by
  have hd := (A.hasFDerivAt (x:=x)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have h := hd.neg.sqrt (neg_ne_zero.mpr hx.ne)
  convert! h using 1
  ext v
  simp [speed, ha x v, smul_eq_mul]
  ring

lemma rest_smooth (l : ℝ) (hx : A x x < 0) : ContDiffAt ℝ ∞ (rest A l) x := by
  have h := contDiffAt_const (c := l) |>.sub (speed_smooth hx)
  exact contDiffAt_const.mul (h.mul h)

lemma rest_deriv (l : ℝ) (ha : ∀ x y, A x y = A y x) (hx : A x x < 0) :
    HasFDerivAt (rest A l) (((l - speed A x) / speed A x) • A x) x := by
  have hd := (speed_deriv ha hx).const_sub l
  convert! (hd.mul hd).const_mul (2:ℝ)⁻¹ using 1
  ext v
  simp [smul_eq_mul]
  ring

lemma broken_max {A R : Form E} {F : E → E} {u v : E} {s r : ℝ}
    (hv : A v v < 0) (hs' : s < r)
    (hu : R u u = A v v) (he : F (s • v) = (s - r) • u)
    (h : ∀ᶠ z in 𝓝 (s • v), A z z < 0 ∧ speed A z + speed R (F z) ≤ r * speed A v) :
    IsLocalMax (energy A - rest R (r * speed A v) ∘ F) (s • v) := by
  have h0 : energy A (s • v) - rest R (r * speed A v) (F (s • v)) = 0 := by
    have hu' : speed R u = speed A v := by unfold speed; rw [hu]
    unfold energy rest
    rw [he, speed_scale, hu', abs_of_neg (sub_neg.mpr hs')]
    simp only [map_smul, smul_apply, smul_eq_mul]
    linear_combination -(s^2/2) * speed_sq hv
  change ∀ᶠ z in 𝓝 (s • v), energy A z - rest R (r * speed A v) (F z) ≤
    energy A (s • v) - rest R (r * speed A v) (F (s • v))
  rw [h0]
  filter_upwards [h] with z hz
  have h' := pow_le_pow_left₀ (speed_gt hz.1).le (le_sub_iff_add_le.mpr hz.2) 2
  unfold energy rest
  nlinarith [speed_sq hz.1]

lemma radial_rest {A R : Form E} {F : E → E} {B : E → Form E}
    {u v : E} {s r : ℝ} (hv : A v v < 0) (hs' : s < r)
    (hr : ∀ x y, R x y = R y x) (hu : R u u = A v v)
    (he : F (s • v) = (s - r) • u)
    (hc : B (F (s • v)) (F (s • v)) = R (F (s • v)))
    (hd : fderiv ℝ F (s • v) (s • v) = s • u) :
    fderiv ℝ (rest R (r * speed A v)) (F (s • v)) = -rayCov B F (s • v) := by
  have hh : R (F (s • v)) (F (s • v)) < 0 := by
    rw [he]
    simp only [map_smul,smul_apply,smul_eq_mul,hu]
    have := sub_neg.mpr hs'
    exact mul_neg_of_neg_of_pos this (mul_pos_of_neg_of_neg this hv)
  rw [(rest_deriv _ hr hh).fderiv, ← hc, rayCov, hd, he, speed_scale,
    show speed R u = speed A v by unfold speed;rw [hu], abs_of_neg (sub_neg.mpr hs'),
    map_smul, map_smul, smul_smul]
  rw [show ((r * speed A v - -(s-r) * speed A v) / (-(s-r) * speed A v)) * (s-r) = -s by
    have hsp := speed_gt hv
    have hne : s - r ≠ 0 := sub_ne_zero.mpr hs'.ne
    field_simp
    ring]
  exact neg_smul s _

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
