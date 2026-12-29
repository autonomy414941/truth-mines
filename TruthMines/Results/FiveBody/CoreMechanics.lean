module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Module

/-!
# Core Mechanics and Pair Dynamics

Frames, radial/tidal kernels, Newton derivatives, binding work, Jacobi coordinates, pair dynamics, flight bounds, and outer torque.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Orthogonal frames for angular momentum estimates

We work with Euclidean coordinates and Lebesgue volume. The frame can depend on
the variables in an outer integral. No measurable choice of frames is needed.
-/

section

open NormedSpace
open scoped Matrix

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Orbital angular momentum of a Jacobi vector and its conjugate momentum. -/
def spin (x p : Space) : Space := WithLp.toLp 2 (x.ofLp ⨯₃ p.ofLp)

private lemma dot (x y : Space) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma spin_swap (x y : Space) : spin x y = -spin y x := by
  unfold spin
  rw [← cross_anticomm]
  rfl

@[simp] lemma self_spin (x y : Space) : ⟪x, spin x y⟫ = 0 := by
  rw [dot]
  exact dot_self_cross _ _

@[simp] lemma other_spin (x y : Space) : ⟪y, spin x y⟫ = 0 := by
  rw [dot]
  exact dot_cross_self _ _

lemma spin_inner_rotate (x y z : Space) : ⟪spin x y, z⟫ = ⟪x, spin y z⟫ := by
  rw [real_inner_comm, dot, dot]
  exact triple_product_permutation _ _ _

lemma norm_spin_sq (x y : Space) : ‖spin x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, dot, dot, dot, dot]
  change (x.ofLp ⨯₃ y.ofLp) ⬝ᵥ (x.ofLp ⨯₃ y.ofLp) = _
  rw [cross_dot_cross, dotProduct_comm y.ofLp x.ofLp, sq]

lemma norm_spin_le (x y : Space) : ‖spin x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_spin_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma inner_bound {u : Space} (hu : ‖u‖ = 1) (p : Space) : |⟪u,p⟫| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs, hu] using norm_inner_le_norm (𝕜 := ℝ) u p

lemma spin_smul_left (r : ℝ) (x y : Space) : spin (r • x) y = r • spin x y := by
  unfold spin
  rw [WithLp.ofLp_smul, map_smul]
  rfl

lemma spin_smul_right (r : ℝ) (x y : Space) : spin x (r • y) = r • spin x y := by
  unfold spin
  rw [WithLp.ofLp_smul, map_smul]
  rfl

lemma spin_sub (x y z : Space) : spin x (y-z) = spin x y - spin x z := by
  unfold spin
  rw [WithLp.ofLp_sub, map_sub]
  rfl

lemma continuous_spin : Continuous (fun z : Space × Space => spin z.1 z.2) := by
  unfold spin
  simp only [cross_apply]
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma norm_spin_of_orthogonal {x y : Space} (h : ⟪x, y⟫ = 0) :
    ‖spin x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [norm_spin_sq, h, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_pow]

lemma ortho_frame {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ Space, B 0 = a ∧ B 1 = b ∧ B 2 = spin a b := by
  let f : Fin 3 → Space := ![a, b, spin a b]
  have hba := (real_inner_comm _ _).trans hab
  have hc : ‖spin a b‖ = 1 := by rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  have hca : ⟪spin a b,a⟫ = 0 := by rw [real_inner_comm, self_spin]
  have hcb : ⟪spin a b,b⟫ = 0 := by rw [real_inner_comm, other_spin]
  have ho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hab, hba, hca, hcb, ha, hb, hc]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space])
  refine ⟨OrthonormalBasis.mk ho hs.ge, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact ⟨rfl,rfl,rfl⟩

end

/-!
## Scalar remainder bounds for the Newton kernel

For a = ‖y‖, b = ‖y+z‖, u = ‖z‖, d = ⟪y,z⟫ the identity
2a(b-a)-2d = u²-(b-a)² controls the error made by linearizing
the distance. Only the inequality a ≤ 2b is needed below.
-/

section

namespace Radial

variable {a b d u : ℝ}

lemma distance_error (ha : 0 < a) (hu : |b-a| ≤ u)
    (hid : b^2 = a^2 + 2*d + u^2) :
    |(b-a) - d/a| ≤ u^2 / (2*a) := by
  rw [← mul_le_mul_iff_right₀ (show 0 < 2*a by positivity),
    mul_div_cancel₀ _ (by positivity), ← abs_of_pos (show 0 < 2*a by positivity)]
  rw [← abs_mul, show 2*a * (b-a-d/a) = u^2 - (b-a)^2 by
    field_simp; nlinarith only [hid]]
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_self _ (sq_nonneg _)

lemma inv_error (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hu : |b-a| ≤ u) (hid : b^2 = a^2 + 2*d + u^2) :
    |-(1/b) + 1/a - d/a^3| ≤ 3 * u^2 / a^3 := by
  have he := distance_error ha hu hid
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  rw [show -(1/b) + 1/a - d/a^3 = ((b-a) - d/a)/a^2 - (b-a)^2/(a^2*b)
      by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (show 0 < a^2 by positivity),
      abs_of_nonneg (show 0 ≤ (b-a)^2/(a^2*b) by positivity)]
  calc
    _ ≤ u^2 / (2*a) / a^2 + u^2 / (a^2*(a/2)) := by gcongr; linarith
    _ = 5/2 * u^2 / a^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

lemma inv_cube_diff (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hu : |b-a| ≤ u) : |1/b^3 - 1/a^3| ≤ 14*u/a^4 := by
  have hu0 := (abs_nonneg _).trans hu
  rw [show 1/b^3 - 1/a^3 = -(b-a)*(a^2+a*b+b^2)/(a^3*b^3) by field_simp; ring,
    abs_div, abs_mul, abs_neg, abs_of_pos (show 0 < a^2+a*b+b^2 by positivity),
    abs_of_pos (show 0 < a^3*b^3 by positivity)]
  have he : a^2 + a*b + b^2 ≤ 7*b^2 := by
    nlinarith only [pow_le_pow_left₀ ha.le hab 2, mul_le_mul_of_nonneg_right hab hb.le]
  calc
    _ ≤ u*(7*b^2)/(a^3*b^3) := by gcongr
    _ = 7*u/(a^3*b) := by field_simp
    _ ≤ 7*u/(a^3*(a/2)) := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma inv_cube_error (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b)
    (hu : |b-a| ≤ u) (hid : b^2 = a^2 + 2*d + u^2) :
    |1/b^3 - 1/a^3 + 3*d/a^5| ≤ 24*u^2/a^5 := by
  have he := distance_error ha hu hid
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  have hp : a^2 + 2*a*b + 3*b^2 ≤ 11*b^2 := by
    nlinarith only [pow_le_pow_left₀ ha.le hab 2, mul_le_mul_of_nonneg_right hab hb.le]
  rw [show 1/b^3 - 1/a^3 + 3*d/a^5 =
    (b-a)^2*(a^2+2*a*b+3*b^2)/(a^4*b^3) - 3*((b-a)-d/a)/a^4 by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ (b-a)^2*(a^2+2*a*b+3*b^2)/(a^4*b^3) by positivity),
    abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num),
    abs_of_pos (show 0 < a^4 by positivity)]
  calc
    _ ≤ u^2 * (11*b^2)/(a^4*b^3) + 3*(u^2/(2*a))/a^4 := by gcongr
    _ = 11*u^2/(a^4*b) + 3*(u^2/(2*a))/a^4 := by field_simp
    _ ≤ 11*u^2/(a^4*(a/2)) + 3*(u^2/(2*a))/a^4 := by gcongr; linarith
    _ = 47/2*u^2/a^5 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end Radial

end

/-!
## Newtonian potential, gradient and tidal tensor
-/

/-- Potential per unit mass product. -/
def newton (y : Space) : ℝ := -(1/‖y‖)

/-- Its gradient at nonzero separation. -/
def grav (y : Space) : Space := (1/‖y‖^3) • y

/-- Linear part of the change of gradient. -/
def tidal (y z : Space) : Space :=
  (1/‖y‖^3) • z - (3*⟪y,z⟫/‖y‖^5) • y

lemma grav_neg (y : Space) : grav (-y) = -grav y := by
  simp [grav]

lemma grav_norm (y : Space) : ‖grav y‖ = 1/‖y‖^2 := by
  rw [grav, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : y = 0
  · simp [h]
  · have := norm_pos_iff.mpr h
    field_simp

lemma tidal_smul (y z : Space) (r : ℝ) : tidal y (r • z) = r • tidal y z := by
  rw [tidal, tidal, real_inner_smul_right]
  module

lemma half_norm {y z : Space} (h : ‖z‖ ≤ ‖y‖/2) : ‖y‖ ≤ 2*‖y+z‖ := by
  have he := norm_sub_norm_le y (y+z)
  rw [sub_add_cancel_left, norm_neg] at he
  linarith

lemma perturb_nonzero {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) : y+z ≠ 0 :=
  norm_pos_iff.mp (by linarith [half_norm h,norm_pos_iff.mpr hy])

lemma radial_diff (y z : Space) : |‖y+z‖ - ‖y‖| ≤ ‖z‖ := by
  simpa using abs_norm_sub_norm_le (y+z) y

lemma newton_error {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    |newton (y+z) - newton y - ⟪grav y,z⟫| ≤ 3 * ‖z‖^2 / ‖y‖^3 := by
  simp only [newton, sub_neg_eq_add, grav, real_inner_smul_left, one_div, inv_mul_eq_div]
  simpa only [one_div] using Radial.inv_error (norm_pos_iff.mpr hy) (norm_pos_iff.mpr (perturb_nonzero hy h))
    (half_norm h) (radial_diff _ _) (norm_add_sq_real _ _)

lemma grav_variation {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    ‖grav (y+z) - grav y‖ ≤ 22 * ‖z‖ / ‖y‖^3 := by
  have ha := norm_pos_iff.mpr hy
  have hb := norm_pos_iff.mpr (perturb_nonzero hy h)
  have hc := half_norm h
  have hd := Radial.inv_cube_diff ha hb hc (radial_diff _ _)
  rw [grav,grav, show (1/‖y+z‖^3) • (y+z) - (1/‖y‖^3) • y =
    (1/‖y+z‖^3 - 1/‖y‖^3) • y + (1/‖y+z‖^3) • z by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (show 0 < 1 / ‖y+z‖^3 by positivity)]
  calc
    _ ≤ 14*‖z‖/‖y‖^4 * ‖y‖ + 1/(‖y‖/2)^3 * ‖z‖ := by gcongr; linarith
    _ = _ := by field_simp; ring

lemma grav_error {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    ‖grav (y+z) - grav y - tidal y z‖ ≤ 38 * ‖z‖^2 / ‖y‖^4 := by
  have ha := norm_pos_iff.mpr hy
  have hb := norm_pos_iff.mpr (perturb_nonzero hy h)
  have hc := half_norm h
  have hd := Radial.inv_cube_diff ha hb hc (radial_diff _ _)
  have he := Radial.inv_cube_error ha hb hc (radial_diff _ _) (norm_add_sq_real _ _)
  rw [show grav (y+z) - grav y - tidal y z =
    (1/‖y+z‖^3 - 1/‖y‖^3 + 3*⟪y,z⟫/‖y‖^5) • y + (1/‖y+z‖^3 - 1/‖y‖^3) • z by
      unfold grav tidal; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 24*‖z‖^2/‖y‖^5 * ‖y‖ + 14*‖z‖/‖y‖^4 * ‖z‖ := by gcongr
    _ = _ := by field_simp; ring

/-!
## Tidal correction for two arbitrary positive masses

With separation x from the first to the second body and y from their
barycenter to an external unit mass, the displacements from the individual
bodies to that mass are y + l x and y + r x. The opposite signs make
the first-order terms cancel.
-/

section

structure PairMass where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace PairMass
variable (m : PairMass)

def total := m.a + m.b
def μ := m.a*m.b/m.total
def l := m.b/m.total
def r := -(m.a/m.total)

lemma total_pos : 0 < m.total := add_pos m.ha m.hb
lemma μ_pos : 0 < m.μ := div_pos (mul_pos m.ha m.hb) m.total_pos
lemma l_mul : m.a*m.l = m.μ := by unfold l μ; ring
lemma r_mul : m.b*m.r = -m.μ := by unfold r μ; ring
lemma reduced : m.μ*m.total = m.a*m.b := div_mul_cancel₀ _ m.total_pos.ne'
lemma diff : m.l-m.r = 1 := by
  rw [l,r,sub_neg_eq_add,← add_div,add_comm]
  exact div_self m.total_pos.ne'

lemma left_norm (x : Space) : ‖m.l • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, l, abs_of_pos (div_pos m.hb m.total_pos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one m.total_pos).mpr
    (le_add_of_nonneg_left m.ha.le))

lemma right_norm (x : Space) : ‖m.r • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, r, abs_neg, abs_of_pos (div_pos m.ha m.total_pos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one m.total_pos).mpr
    (le_add_of_nonneg_right m.hb.le))

def correction (x y : Space) : ℝ :=
  m.a*(newton (y+m.l • x) - newton y) + m.b*(newton (y+m.r • x) - newton y)

def residual (x y : Space) : Space :=
  m.a • (grav (y+m.l • x) - grav y) + m.b • (grav (y+m.r • x) - grav y)

def perturbation (x y : Space) : Space :=
  grav (y+m.r • x) - grav (y+m.l • x)

lemma correction_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    |m.correction x y| ≤ m.total * (3*‖x‖^2 / ‖y‖^3) := by
  have h₁ := newton_error hy ((m.left_norm x).trans h)
  have h₂ := newton_error hy ((m.right_norm x).trans h)
  have he : m.correction x y =
      m.a*(newton (y+m.l • x) - newton y - ⟪grav y,m.l • x⟫) +
      m.b*(newton (y+m.r • x) - newton y - ⟪grav y,m.r • x⟫) := by
    rw [correction,real_inner_smul_right,real_inner_smul_right, mul_sub m.a (_-_) _,
      mul_sub m.b (_-_) _, ← mul_assoc, ← mul_assoc m.b, m.l_mul, m.r_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos m.ha, abs_of_pos m.hb, total, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (by gcongr; exact m.left_norm x)) m.ha.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; exact m.right_norm x)) m.hb.le)

lemma residual_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    ‖m.residual x y‖ ≤ m.total * (38*‖x‖^2 / ‖y‖^4) := by
  have h₁ := grav_error hy ((m.left_norm x).trans h)
  have h₂ := grav_error hy ((m.right_norm x).trans h)
  have he : m.residual x y =
      m.a • (grav (y+m.l • x) - grav y - tidal y (m.l • x)) +
      m.b • (grav (y+m.r • x) - grav y - tidal y (m.r • x)) := by
    rw [residual,tidal_smul,tidal_smul,smul_sub m.a (_-_) _,smul_sub m.b (_-_) _,
      smul_smul, smul_smul, m.l_mul, m.r_mul,neg_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos m.ha, abs_of_pos m.hb, total, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (by gcongr; exact m.left_norm x)) m.ha.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; exact m.right_norm x)) m.hb.le)

lemma perturbation_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    ‖m.perturbation x y‖ ≤ 44*‖x‖ / ‖y‖^3 := by
  have h₁ := grav_variation hy ((m.left_norm x).trans h)
  have h₂ := grav_variation hy ((m.right_norm x).trans h)
  rw [perturbation, ← sub_sub_sub_cancel_right _ _ (grav y)]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ 22*‖x‖/‖y‖^3 + 22*‖x‖/‖y‖^3 :=
      add_le_add (h₂.trans (by gcongr; exact m.right_norm x))
        (h₁.trans (by gcongr; exact m.left_norm x))
    _ = _ := by ring

end PairMass

end

/-!
## Derivatives along trajectories

The binary velocity is the relative velocity. In particular the
kinetic coefficient is the reduced mass divided by two.
-/

section

lemma norm_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => ‖f s‖) (⟪f t,v⟫/‖f t‖) t := by
  have hn := norm_pos_iff.mpr ht
  have h := hf.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  field_simp

lemma newton_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => newton (f s)) ⟪grav (f t),v⟫ t := by
  have hn := norm_pos_iff.mpr ht
  have h := ((norm_deriv hf ht).inv hn.ne').neg
  simp only [newton,grav,one_div,real_inner_smul_left]
  convert h using 1
  field_simp

namespace PairMass
variable (m : PairMass)

def energy (x v : Space) : ℝ := (m.μ/2) * ‖v‖^2 + (m.a*m.b)*newton x

def acceleration (x f : Space) : Space := -(m.total • grav x) + f

lemma energy_deriv {x v : ℝ → Space} {f : Space} {t : ℝ} (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (m.acceleration (x t) f) t) (hn : x t ≠ 0) :
    HasDerivAt (fun s => m.energy (x s) (v s)) (m.μ * ⟪f,v t⟫) t := by
  have h := (hv.norm_sq.const_mul (m.μ/2)).add ((newton_deriv hx hn).const_mul (m.a*m.b))
  unfold energy
  convert h using 1
  rw [acceleration, inner_add_right, inner_neg_right,real_inner_smul_right,
    real_inner_comm (grav (x t)) (v t), real_inner_comm f (v t), ← m.reduced]
  ring

lemma correction_deriv {x y : ℝ → Space} {v u : Space} {t : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y u t)
    (hn : y t ≠ 0) (hxy : ‖x t‖ ≤ ‖y t‖/2) :
    HasDerivAt (fun s => m.correction (x s) (y s))
      (⟪m.residual (x t) (y t),u⟫ - m.μ * ⟪m.perturbation (x t) (y t),v⟫) t := by
  have h₀ := newton_deriv hy hn
  have h₁ := newton_deriv (hy.add (hx.const_smul m.l))
    (perturb_nonzero hn ((m.left_norm _).trans hxy))
  have h₂ := newton_deriv (hy.add (hx.const_smul m.r))
    (perturb_nonzero hn ((m.right_norm _).trans hxy))
  have h := ((h₁.sub h₀).const_mul m.a).add ((h₂.sub h₀).const_mul m.b)
  unfold correction
  convert h using 1
  simp only [residual,perturbation,Pi.add_apply,Pi.smul_apply,inner_add_left,inner_sub_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linear_combination -⟪grav (y t + m.l • x t),v⟫ * m.l_mul -
    ⟪grav (y t + m.r • x t),v⟫ * m.r_mul

end PairMass

end

/-!
## Work on the corrected binding energy

The sum is over the bodies outside the binary. Their displacements and
velocities are measured relative to the binary center. No bound on the
individual velocities inside the binary is required.
-/

section

variable {ι : Type*} [Fintype ι]

def work (w : ι → ℝ) (y u : ι → Space) : ℝ := ∑ i, w i * (‖u i‖ / ‖y i‖^4)

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

def externalForce (x : Space) (y : ι → Space) : Space :=
  ∑ i, w i • m.perturbation x (y i)

def bias (x : Space) (y : ι → Space) : ℝ :=
  ∑ i, w i * m.correction x (y i)

def transfer (x : Space) (y u : ι → Space) : ℝ :=
  ∑ i, w i * ⟪m.residual x (y i),u i⟫

lemma corrected_deriv {x v : ℝ → Space} {y : ℝ → ι → Space} {u : ι → Space} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (m.acceleration (x t) (m.externalForce w (x t) (y t))) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (u i) t)
    (hn : x t ≠ 0) (hn' : ∀ i, y t i ≠ 0) (hxy : ∀ i, ‖x t‖ ≤ ‖y t i‖/2) :
    HasDerivAt (fun s => m.energy (x s) (v s) + m.bias w (x s) (y s))
      (m.transfer w (x t) (y t) u) t := by
  have he := m.energy_deriv hx hv hn
  have hb := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (m.correction_deriv hx (hy i) (hn' i) (hxy i)).const_mul (w i))
  convert he.add hb using 1
  · rfl
  simp only [externalForce, transfer, sum_inner, real_inner_smul_left, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bias_bound (hw : ∀ i, 0 ≤ w i) {x : Space} {y : ι → Space} {D : ℝ} (hd : 0 < D)
    (hxy : ‖x‖ ≤ D/2) (hy : ∀ i, D ≤ ‖y i‖) :
    |m.bias w x y| ≤ (∑ i, w i) * (m.total * (3 * ‖x‖^2 / D^3)) := by
  unfold bias
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hy i
  have h := m.correction_bound (norm_pos_iff.mp (hd.trans_le hi)) (hxy.trans (by gcongr))
  rw [abs_mul, abs_of_nonneg (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact h.trans (mul_le_mul_of_nonneg_left (by gcongr) m.total_pos.le)

lemma transfer_bound (hw : ∀ i, 0 ≤ w i) {x : Space} {y : ι → Space} (u : ι → Space)
    {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i, ‖x‖ ≤ ‖y i‖/2) :
    |m.transfer w x y u| ≤ (38*m.total*r^2) * work w y u := by
  unfold work transfer
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hw i)]
  have he : |⟪m.residual x (y i),u i⟫| ≤ ‖m.residual x (y i)‖ * ‖u i‖ := by
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (m.residual x (y i)) (u i)
  calc
    _ ≤ w i * ((m.total * (38*‖x‖^2 / ‖y i‖^4)) * ‖u i‖) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
        (m.residual_bound (hy i) (hxy i)) (norm_nonneg _))) (hw i)
    _ ≤ w i * ((m.total * (38*r^2 / ‖y i‖^4)) * ‖u i‖) := by
      have := m.total_pos
      have := hw i
      gcongr
    _ = _ := by ring

lemma radius_of_binding {x v : Space} {E : ℝ} (hE : 0 < E)
    (h : m.energy x v ≤ -E) : ‖x‖ ≤ m.a*m.b/E := by
  have he := (le_add_of_nonneg_left (mul_nonneg (half_pos m.μ_pos).le (sq_nonneg ‖v‖))).trans h
  by_cases hn : x = 0
  · rw [hn,norm_zero]
    exact (div_pos (mul_pos m.ha m.hb) hE).le
  rw [newton, mul_neg,neg_le_neg_iff, ← mul_div_assoc, mul_one] at he
  exact (le_div_iff₀' hE).mpr ((le_div_iff₀ (norm_pos_iff.mpr hn)).mp he)

end PairMass

end

/-!
## Comparing trajectory changes with integrated costs
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} {g : ℝ → ℝ}

lemma change_le_integral (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ g t) :
    ‖f b - f a‖ ≤ ∫ t in a..b, g t := by
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hab ?_ ?_ (Eventually.of_forall ?_) ?_
  · intro t ht
    obtain ⟨d,h,_⟩ := hf t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d,h,_⟩ := hf t (Ioo_subset_Icc_self ht)
    exact h.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d,h,he⟩ := hf t (Ioo_subset_Icc_self ht)
    rwa [h.deriv]
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

lemma change_le_const (hab : a ≤ b) {C : ℝ}
    (hf : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ C) :
    ‖f b - f a‖ ≤ (b-a)*C := by
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    change_le_integral hab (g := fun _ => C) continuousOn_const hf

lemma change_from_below {p : ℝ → ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hp : ∀ t ∈ Icc a b, ∃ d, HasDerivAt p d t ∧ g t ≤ d) :
    (∫ t in a..b, g t) ≤ p b - p a := by
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := deriv p) hab _ _
    hg.integrableOn_Icc
  · intro t ht
    obtain ⟨d,h,he⟩ := hp t (Ioo_subset_Icc_self ht)
    rwa [h.deriv]
  · intro t ht
    obtain ⟨d,h,_⟩ := hp t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d,h,_⟩ := hp t (Ioo_subset_Icc_self ht)
    rw [h.deriv]
    exact h.hasDerivWithinAt

lemma increase_le_change {p : ℝ → ℝ} (hab : a ≤ b) {C : ℝ}
    (hp : ∀ t ∈ Icc a b, ∃ d, HasDerivAt p d t ∧ C ≤ d) :
    (b-a)*C ≤ p b - p a := by
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    change_from_below hab (g := fun _ => C) continuousOn_const hp

end

/-!
## Integrated work forced by a binding threshold crossing

On a terminal interval where the binding is at least v²/2 and each
exterior body is at distance at least A/v² from the binary center,
one crossing forces an integral of order v⁶. The size required of A
is independent of v.
-/

section

variable {ι : Type*} [Fintype ι]

lemma continuous_work {w : ι → ℝ} {y u : ℝ → ι → Space} {s : Set ℝ}
    (hy : ∀ i, ContinuousOn (fun t => y t i) s)
    (hu : ∀ i, ContinuousOn (fun t => u t i) s)
    (hn : ∀ t ∈ s, ∀ i, y t i ≠ 0) : ContinuousOn (fun t => work w (y t) (u t)) s := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.mul ((hu i).norm.div ((hy i).norm.pow 4)
    (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t ht i))))

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

def hardRadius : ℝ := 2*(m.a*m.b)

lemma hardRadius_pos : 0 < m.hardRadius := mul_pos (by norm_num) (mul_pos m.ha m.hb)

lemma hard_bound {v : ℝ} (hv : 0 < v) {x z : Space}
    (h : m.energy x z ≤ -(v^2/2)) : ‖x‖ ≤ m.hardRadius/v^2 := by
  refine (m.radius_of_binding (by positivity) h).trans_eq ?_
  unfold hardRadius
  ring

lemma hard_bias (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8)
    {x : Space} {y : ι → Space} (hx : ‖x‖ ≤ m.hardRadius/v^2)
    (hy : ∀ i, A/v^2 ≤ ‖y i‖) : |m.bias w x y| ≤ v^2/8 := by
  have hh : ‖x‖ ≤ A/v^2/2 := hx.trans (by rw [div_right_comm A]; gcongr)
  refine (m.bias_bound w hw (by positivity) hh hy).trans ?_
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have ht := m.total_pos
  calc
    _ ≤ (∑ i, w i) * (m.total * (3 * (m.hardRadius/v^2)^2 / (A/v^2)^3)) := by gcongr
    _ = ((∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3))) * v^2 := by field_simp
    _ ≤ (1/8)*v^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

/-- All external masses enter the work integral linearly. This includes
the case where one of them is itself part of a second close pair. -/
theorem crossing_work (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8)
    {a b : ℝ} (hab : a ≤ b) {x z : ℝ → Space} {y u : ℝ → ι → Space}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t) t)
    (hz : ∀ t ∈ Icc a b,
      HasDerivAt z (m.acceleration (x t) (m.externalForce w (x t) (y t))) t)
    (hy : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => y s i) (u t i) t)
    (hu : ∀ i, ContinuousOn (fun t => u t i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, x t ≠ 0) (hd : ∀ t ∈ Icc a b, ∀ i, A/v^2 ≤ ‖y t i‖)
    (he : ∀ t ∈ Icc a b, m.energy (x t) (z t) ≤ -(v^2/2))
    (he₁ : m.energy (x a) (z a) = -(v^2/2)) (he₂ : m.energy (x b) (z b) = -(v^2)) :
    v^6 ≤ (152 * m.total * m.hardRadius^2) * ∫ t in a..b, work w (y t) (u t) := by
  let F (t : ℝ) := m.energy (x t) (z t) + m.bias w (x t) (y t)
  have hr t ht := m.hard_bound hv (he t ht)
  have hb t ht := m.hard_bias w hw hv ha h₁ h₂ (hr t ht) (hd t ht)
  have low : v^2/4 ≤ ‖F b - F a‖ := by
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (neg_le_abs _)
    unfold F
    rw [he₁,he₂]
    linarith [(abs_le.mp (hb a (left_mem_Icc.mpr hab))).1,
      (abs_le.mp (hb b (right_mem_Icc.mpr hab))).2]
  have hny : ∀ t ∈ Icc a b, ∀ i, y t i ≠ 0 :=
    fun t ht i => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hd t ht i))
  have hc := continuous_work (w := w)
    (fun i t ht => (hy t ht i).continuousAt.continuousWithinAt) hu hny
  have high : ‖F b - F a‖ ≤ ∫ t in a..b,
      (38*m.total*(m.hardRadius/v^2)^2)*work w (y t) (u t) := by
    apply change_le_integral hab (continuousOn_const.mul hc)
    intro t ht
    have hh : ∀ i, ‖x t‖ ≤ ‖y t i‖/2 := by
      intro i
      refine (hr t ht).trans (le_trans ?_ (div_le_div_of_nonneg_right (hd t ht i) (by norm_num)))
      rw [div_right_comm A]
      gcongr
    refine ⟨_,m.corrected_deriv w (hx t ht) (hz t ht) (hy t ht) (hn t ht) (hny t ht) hh,?_⟩
    rw [Real.norm_eq_abs]
    exact m.transfer_bound w hw (u t) (hr t ht) (hny t ht) hh
  rw [intervalIntegral.integral_const_mul] at high
  have h := low.trans high
  field_simp at h
  linarith only [h]

end PairMass
/-- The two size requirements in the crossing bound hold simultaneously
above a fixed threshold for each choice of masses. -/
theorem PairMass.eventually_large (m : PairMass) (w : ι → ℝ) :
    ∀ᶠ A : ℝ in atTop, 0 < A ∧ m.hardRadius ≤ A/2 ∧
      (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8 := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*m.hardRadius),
    eventually_ge_atTop (24*(∑ i, w i)*m.total*m.hardRadius^2)] with A hA hB hC
  have ha : 0 < A := by linarith
  refine ⟨ha,by linarith,?_⟩
  have hp := pow_le_pow_right₀ hA (by decide : 1 ≤ 3)
  rw [pow_one] at hp
  field_simp
  linarith only [hC,hp]

end

/-!
## Two-group Jacobi identities
-/

section

lemma spin_add_right (x y z : Space) : spin x (y+z) = spin x y + spin x z := by
  obtain ⟨a,rfl⟩ : ∃ a, z = -a := ⟨-z,by simp⟩
  rw [← sub_eq_add_neg, spin_sub, show spin x (-a) = -spin x a by
    simpa using spin_smul_right (-1) x a]
  abel

lemma spin_add_left (x y z : Space) : spin (x+y) z = spin x z + spin y z := by
  rw [spin_swap, spin_add_right, spin_swap z x,spin_swap z y]
  abel

lemma spin_sub_left (x y z : Space) : spin (x-y) z = spin x z - spin y z := by
  rw [spin_swap, spin_sub, spin_swap z x,spin_swap z y]
  abel

@[simp] lemma spin_self (x : Space) : spin x x = 0 := by
  unfold spin
  rw [cross_self]
  rfl

namespace PairMass
variable (m : PairMass)

def center (q₁ q₂ : Space) := q₁ + m.l • (q₂-q₁)

lemma right_center (q₁ q₂ : Space) : m.center q₁ q₂ = q₂ + m.r • (q₂-q₁) := by
  unfold center
  rw [show m.l = 1+m.r by linarith [m.diff],add_smul,one_smul]
  abel

lemma momentum (q₁ q₂ : Space) :
    m.total • m.center q₁ q₂ = m.a • q₁ + m.b • q₂ := by
  rw [center,smul_add,smul_smul,l,mul_div_cancel₀ _ m.total_pos.ne',total]
  module

lemma center_sub (q₁ q₂ u₁ u₂ : Space) :
    m.center q₁ q₂ - m.center u₁ u₂ = m.center (q₁-u₁) (q₂-u₂) := by
  unfold center
  module

lemma center_deriv {q₁ q₂ : ℝ → Space} {u₁ u₂ : Space} {t : ℝ}
    (h₁ : HasDerivAt q₁ u₁ t) (h₂ : HasDerivAt q₂ u₂ t) :
    HasDerivAt (fun s => m.center (q₁ s) (q₂ s)) (m.center u₁ u₂) t :=
  h₁.add ((h₂.sub h₁).const_smul m.l)

lemma jacobi_inner (q₁ q₂ u₁ u₂ : Space) :
    m.a*⟪q₁,u₁⟫ + m.b*⟪q₂,u₂⟫ =
      m.total*⟪m.center q₁ q₂,m.center u₁ u₂⟫ + ⟪q₂-q₁,m.μ • (u₂-u₁)⟫ := by
  rw [← real_inner_smul_left (m.center q₁ q₂), m.momentum, inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,inner_sub_left]
  nth_rw 1 [center]
  rw [m.right_center u₁ u₂]
  simp only [inner_add_right,real_inner_smul_right]
  linear_combination -⟪q₁,u₂-u₁⟫ * m.l_mul - ⟪q₂,u₂-u₁⟫ * m.r_mul

lemma jacobi_norm (q₁ q₂ : Space) :
    m.a*‖q₁‖^2 + m.b*‖q₂‖^2 =
      m.total*‖m.center q₁ q₂‖^2 + m.μ*‖q₂-q₁‖^2 := by
  simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq] using
    m.jacobi_inner q₁ q₂ q₁ q₂

lemma jacobi_spin (q₁ q₂ u₁ u₂ : Space) :
    m.a • spin q₁ u₁ + m.b • spin q₂ u₂ =
      m.total • spin (m.center q₁ q₂) (m.center u₁ u₂) + spin (q₂-q₁) (m.μ • (u₂-u₁)) := by
  rw [← spin_smul_left m.total, m.momentum,
    spin_add_left,spin_smul_left,spin_smul_left,spin_smul_right,spin_sub_left]
  nth_rw 1 [center]
  rw [m.right_center u₁ u₂]
  simp only [spin_add_right,spin_smul_right,smul_add,smul_smul,m.l_mul,m.r_mul,neg_smul]
  rw [smul_sub m.μ]
  abel

end PairMass

end

/-!
## From particle equations to relative motion
-/

section

variable {ι : Type*} [Fintype ι]

/-- Acceleration at q due to a finite family of sources. -/
def field (w : ι → ℝ) (Q : ι → Space) (q : Space) :=
  ∑ i, w i • grav (Q i - q)

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

lemma particle_one (q₁ q₂ Q : Space) :
    Q - m.center q₁ q₂ + m.l • (q₂-q₁) = Q-q₁ := by
  rw [center]
  abel

lemma particle_two (q₁ q₂ Q : Space) :
    Q - m.center q₁ q₂ + m.r • (q₂-q₁) = Q-q₂ := by
  rw [right_center]
  abel

lemma field_difference (q₁ q₂ : Space) (Q : ι → Space) :
    field w Q q₂ - field w Q q₁ =
      m.externalForce w (q₂-q₁) (fun i => Q i - m.center q₁ q₂) := by
  simp only [externalForce,perturbation,particle_two,particle_one]
  simp only [smul_sub,Finset.sum_sub_distrib,field]

lemma relative_acceleration (q₁ q₂ : Space) (Q : ι → Space) :
    (m.a • grav (q₁-q₂) + field w Q q₂) - (m.b • grav (q₂-q₁) + field w Q q₁) =
      m.acceleration (q₂-q₁) (m.externalForce w (q₂-q₁) (fun i => Q i - m.center q₁ q₂)) := by
  rw [← m.field_difference, acceleration, total, ← neg_sub q₂ q₁, grav_neg]
  module

lemma center_acceleration (q₁ q₂ : Space) (Q : ι → Space) :
    m.center (m.b • grav (q₂-q₁) + field w Q q₁)
      (m.a • grav (q₁-q₂) + field w Q q₂) =
      m.center (field w Q q₁) (field w Q q₂) := by
  apply smul_right_injective Space m.total_pos.ne'
  dsimp only
  rw [momentum,momentum,← neg_sub q₂ q₁,grav_neg]
  module

/-- Integrated crossing inequality in individual particle coordinates.
There is no hypothesis on accelerations of the external bodies. -/
theorem particle_crossing (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8)
    {a b : ℝ} (hab : a ≤ b) {q₁ q₂ z₁ z₂ : ℝ → Space} {Q U : ℝ → ι → Space}
    (hq₁ : ∀ t ∈ Icc a b, HasDerivAt q₁ (z₁ t) t)
    (hq₂ : ∀ t ∈ Icc a b, HasDerivAt q₂ (z₂ t) t)
    (hz₁ : ∀ t ∈ Icc a b, HasDerivAt z₁
      (m.b • grav (q₂ t-q₁ t) + field w (Q t) (q₁ t)) t)
    (hz₂ : ∀ t ∈ Icc a b, HasDerivAt z₂
      (m.a • grav (q₁ t-q₂ t) + field w (Q t) (q₂ t)) t)
    (hQ : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => Q s i) (U t i) t)
    (hU : ∀ i, ContinuousOn (fun t => U t i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, q₂ t ≠ q₁ t)
    (hd : ∀ t ∈ Icc a b, ∀ i, A/v^2 ≤ ‖Q t i - m.center (q₁ t) (q₂ t)‖)
    (he : ∀ t ∈ Icc a b, m.energy (q₂ t-q₁ t) (z₂ t-z₁ t) ≤ -(v^2/2))
    (he₁ : m.energy (q₂ a-q₁ a) (z₂ a-z₁ a) = -(v^2/2))
    (he₂ : m.energy (q₂ b-q₁ b) (z₂ b-z₁ b) = -(v^2)) :
    v^6 ≤ (152 * m.total * m.hardRadius^2) * ∫ t in a..b,
      work w (fun i => Q t i - m.center (q₁ t) (q₂ t))
        (fun i => U t i - m.center (z₁ t) (z₂ t)) := by
  refine m.crossing_work w hw hv ha h₁ h₂ hab (x := fun t => q₂ t-q₁ t)
    (z := fun t => z₂ t-z₁ t) (y := fun t i => Q t i - m.center (q₁ t) (q₂ t))
    (u := fun t i => U t i - m.center (z₁ t) (z₂ t)) ?_ ?_ ?_ ?_
    (fun t ht => sub_ne_zero.mpr (hn t ht)) hd he he₁ he₂
  · exact fun t ht => (hq₂ t ht).sub (hq₁ t ht)
  · intro t ht
    rw [← relative_acceleration]
    exact (hz₂ t ht).sub (hz₁ t ht)
  · exact fun t ht i => (hQ t ht i).sub (m.center_deriv (hq₁ t ht) (hq₂ t ht))
  · intro i
    exact (hU i).sub fun t ht =>
      (m.center_deriv (hz₁ t ht) (hz₂ t ht)).continuousAt.continuousWithinAt

end PairMass

end

/-!
## Motions of particles and centers, with time in either orientation

The velocity coordinate is always the derivative with respect to the
chosen time parameter. Reversing time negates velocity and leaves the
second derivative unchanged.
-/

section

def spinMap : Space →L[ℝ] Space →L[ℝ] Space :=
  (LinearMap.mk₂ ℝ spin spin_add_left spin_smul_left spin_add_right spin_smul_right).mkContinuous₂
    1 fun x y => by rw [one_mul]; exact norm_spin_le x y

lemma spin_deriv {x y : ℝ → Space} {u v : Space} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => spin (x s) (y s)) (spin (x t) v + spin u (y t)) t :=
  ContinuousLinearMap.hasDerivAt_of_bilinear (B := spinMap) (fun _ => hx) (fun _ => hy)

structure Motion where
  q : ℝ → Space
  u : ℝ → Space

namespace Motion

instance : Sub Motion := ⟨fun X Y => ⟨X.q - Y.q,X.u - Y.u⟩⟩

@[simp] lemma sub_q (X Y : Motion) (t : ℝ) : (X-Y).q t = X.q t - Y.q t := rfl
@[simp] lemma sub_u (X Y : Motion) (t : ℝ) : (X-Y).u t = X.u t - Y.u t := rfl

def bary (m : PairMass) (X Y : Motion) : Motion :=
  ⟨fun t => m.center (X.q t) (Y.q t),fun t => m.center (X.u t) (Y.u t)⟩

def reverse (X : Motion) (T : ℝ) : Motion := ⟨fun t => X.q (T-t),fun t => -X.u (T-t)⟩

def Moves (X : Motion) (t : ℝ) := HasDerivAt X.q (X.u t) t
def Accel (X : Motion) (t : ℝ) (a : Space) := HasDerivAt X.u a t

def orbitSpin (X : Motion) (t : ℝ) := spin (X.q t) (X.u t)

variable {X Y : Motion} {t T : ℝ} {a b : Space}

lemma Moves.sub (hx : X.Moves t) (hy : Y.Moves t) : (X-Y).Moves t :=
  HasDerivAt.sub hx hy
lemma Accel.sub (hx : X.Accel t a) (hy : Y.Accel t b) : (X-Y).Accel t (a-b) :=
  HasDerivAt.sub hx hy
lemma Moves.bary (m : PairMass) (hx : X.Moves t) (hy : Y.Moves t) :
    (Motion.bary m X Y).Moves t := m.center_deriv hx hy
lemma Accel.bary (m : PairMass) (hx : X.Accel t a) (hy : Y.Accel t b) :
    (Motion.bary m X Y).Accel t (m.center a b) := m.center_deriv hx hy

lemma Moves.reverse (hx : X.Moves (T-t)) : (X.reverse T).Moves t := by
  unfold Moves at hx ⊢
  have he := hx.scomp t ((hasDerivAt_const t T).sub (hasDerivAt_id' t))
  simp only [zero_sub, neg_smul, one_smul] at he
  exact he

lemma Accel.reverse (hx : X.Accel (T-t) a) : (X.reverse T).Accel t a := by
  unfold Accel at hx ⊢
  have he := (hx.scomp t ((hasDerivAt_const t T).sub (hasDerivAt_id' t))).neg
  simp only [zero_sub, neg_smul, one_smul,neg_neg] at he
  exact he

lemma orbit_deriv (hx : X.Moves t) (ha : X.Accel t a) :
    HasDerivAt X.orbitSpin (spin (X.q t) a) t := by
  have h := spin_deriv hx ha
  rw [spin_self,add_zero] at h
  exact h

lemma torque_deriv {k : ℝ} (hx : X.Moves t)
    (ha : X.Accel t (k • grav (X.q t) + a)) :
    HasDerivAt X.orbitSpin (spin (X.q t) a) t := by
  simpa only [grav, spin_add_right, spin_smul_right,spin_self,smul_zero,zero_add] using
    orbit_deriv hx ha

lemma Moves.continuous (hx : X.Moves t) : ContinuousAt X.q t := HasDerivAt.continuousAt hx
lemma Accel.continuous (hx : X.Accel t a) : ContinuousAt X.u t := HasDerivAt.continuousAt hx

end Motion

end

/-!
## Kinematics of a backward trace

A uniform bound on acceleration gives a quadratic error term in the
free-flight approximation. A large outward velocity along a fixed
direction prevents a return while the acceleration bound holds.
-/

section

namespace Motion

def Controlled (X : Motion) (t A : ℝ) :=
  X.Moves t ∧ ∃ a, X.Accel t a ∧ ‖a‖ ≤ A

variable {X Y : Motion} {A B t T R U : ℝ}

lemma Controlled.sub (hx : X.Controlled t A) (hy : Y.Controlled t B) :
    (X-Y).Controlled t (A+B) := by
  obtain ⟨h₁,a,h₂,h₃⟩ := hx
  obtain ⟨h₄,b,h₅,h₆⟩ := hy
  exact ⟨h₁.sub h₄,a-b,h₂.sub h₅,norm_sub_le_of_le h₃ h₆⟩

lemma Controlled.mono (hx : X.Controlled t A) (hle : A ≤ B) :
    X.Controlled t B := by
  obtain ⟨h,a,ha,hh⟩ := hx
  exact ⟨h,a,ha,hh.trans hle⟩

lemma impulse (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.u t - X.u 0‖ ≤ t*A := by
  simpa only [sub_zero] using change_le_const (f := X.u) ht (C := A) (fun s hs => (h s hs).2)

lemma drift (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, X.Moves s)
    (hu : ∀ s ∈ Icc 0 t, ‖X.u s‖ ≤ U) : ‖X.q t - X.q 0‖ ≤ t*U := by
  simpa only [sub_zero] using change_le_const (f := X.q) ht (C := U)
    (fun s hs => ⟨_,h s hs,hu s hs⟩)

lemma speed (hA : 0 ≤ A) (hu : ‖X.u 0‖ ≤ U) (ht : t ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.u t‖ ≤ U + T*A := by
  have he := (norm_sub_norm_le _ _).trans (impulse ht.1 h)
  linarith [mul_le_mul_of_nonneg_right ht.2 hA]

lemma reach (hA : 0 ≤ A) (hu : ‖X.u 0‖ ≤ U) (hq : ‖X.q 0‖ ≤ R)
    (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.q t‖ ≤ R + T*(U+T*A) := by
  have hb : ∀ s ∈ Icc 0 t, ‖X.u s‖ ≤ U+T*A := by
    intro s hs
    exact speed hA hu ⟨hs.1,hs.2.trans ht.2⟩ fun z hz => h z (Icc_subset_Icc_right hs.2 hz)
  have he := (norm_sub_norm_le _ _).trans (drift ht.1 (fun s hs => (h s hs).1) hb)
  have hn := (norm_nonneg _).trans (hb t (right_mem_Icc.mpr ht.1))
  linarith [mul_le_mul_of_nonneg_right ht.2 hn]

lemma free_error (hA : 0 ≤ A) (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ‖X.q t - (X.q 0 + t • X.u 0)‖ ≤ T^2*A := by
  let f (s : ℝ) := X.q s - s • X.u 0
  have h₁ : ∀ s ∈ Icc 0 t, ∃ d, HasDerivAt f d s ∧ ‖d‖ ≤ T*A := by
    intro s hs
    have hu := (hasDerivAt_id' s).smul_const (X.u 0)
    rw [one_smul] at hu
    exact ⟨_,HasDerivAt.sub (h s hs).1 hu, (impulse hs.1
      (fun z hz => h z (Icc_subset_Icc_right hs.2 hz))).trans
        (mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hA)⟩
  have he := change_le_const ht.1 h₁
  rw [show f 0 = X.q 0 by simp [f],show f t = X.q t - t • X.u 0 by rfl,sub_zero,
    sub_sub,add_comm (t • X.u 0)] at he
  have hT := ht.1.trans ht.2
  exact he.trans (by rw [sq, mul_assoc]; gcongr; exact ht.2)

lemma outward {e : Space} (he : ‖e‖ = 1) (hA : 0 ≤ A) (ht : t ∈ Icc 0 T)
    (hu : T*A ≤ ⟪e,X.u 0⟫) (h : ∀ s ∈ Icc 0 t, X.Controlled s A) :
    ⟪e,X.q 0⟫ ≤ ‖X.q t‖ := by
  have h₁ : ∀ s ∈ Icc 0 t, ∃ d, HasDerivAt (fun z => ⟪e,X.q z⟫) d s ∧ 0 ≤ d := by
    intro s hs
    have hp := (inner_bound he _).trans (impulse (X := X) hs.1
      (fun z hz => h z (Icc_subset_Icc_right hs.2 hz)))
    rw [inner_sub_right] at hp
    refine ⟨_,(hasDerivAt_const s e).inner ℝ (h s hs).1,?_⟩
    rw [inner_zero_left,add_zero]
    linarith [(abs_le.mp hp).1,mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hA]
  have hv := increase_le_change ht.1 h₁
  have := (le_abs_self _).trans (inner_bound he (X.q t))
  linarith

end Motion

end

/-!
## Outer relative spin during a backward trace

Only the noncentral acceleration enters the torque. Thus a much larger
mutual force between the two singles is compatible with the bound.
-/

section

namespace Motion

variable {X : Motion} {A B R U H t T δ : ℝ}

lemma torque_change (ht : 0 ≤ t) (hR : 0 ≤ R) (_hB : 0 ≤ B)
    (hq : ∀ s ∈ Icc 0 t, ‖X.q s‖ ≤ R)
    (hm : ∀ s ∈ Icc 0 t, X.Moves s)
    (hf : ∀ s ∈ Icc 0 t, ∃ (k : ℝ) (a : Space),
      X.Accel s (k • grav (X.q s) + a) ∧ ‖a‖ ≤ B) :
    ‖X.orbitSpin t - X.orbitSpin 0‖ ≤ t * (R*B) := by
  have h : ‖X.orbitSpin t - X.orbitSpin 0‖ ≤ (t-0)*(R*B) := by
    refine change_le_const ht ?_
    intro s hs
    obtain ⟨k,a,ha,he⟩ := hf s hs
    exact ⟨_,torque_deriv (hm s hs) ha,(norm_spin_le _ _).trans
      (mul_le_mul (hq s hs) he (norm_nonneg _) hR)⟩
  simpa only [sub_zero] using h

/-- At the end of the trace, either the original data bound the spin,
or the two exterior particles are within δ of one another. -/
lemma outer_spin_bound (ht : t ∈ Icc 0 T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hq : ‖X.q 0‖ ≤ R) (hu : ‖X.u 0‖ ≤ U)
    (hm : ∀ s ∈ Icc 0 t, X.Controlled s A)
    (hf : ∀ s ∈ Icc 0 t, ∃ (k : ℝ) (a : Space),
      X.Accel s (k • grav (X.q s) + a) ∧ ‖a‖ ≤ B)
    (hend : ‖X.orbitSpin t‖ ≤ H ∨ ‖X.q t‖ ≤ δ) :
    ‖X.orbitSpin 0‖ ≤ max H (δ*(U+T*A)) + T*((R+T*(U+T*A))*B) := by
  have hT := ht.1.trans ht.2
  have hr : ∀ s ∈ Icc 0 t, ‖X.q s‖ ≤ R+T*(U+T*A) := fun s hs =>
    reach hA hu hq ⟨hs.1,hs.2.trans ht.2⟩ fun z hz => hm z (Icc_subset_Icc_right hs.2 hz)
  have he : ‖X.orbitSpin t‖ ≤ max H (δ*(U+T*A)) := by
    rcases hend with h|h
    · exact h.trans (le_max_left _ _)
    · exact le_max_of_le_right ((norm_spin_le _ _).trans
        (mul_le_mul h (speed hA hu ht hm) (norm_nonneg _) hδ))
  have hc := torque_change ht.1 (by positivity) hB hr (fun s hs => (hm s hs).1) hf
  rw [norm_sub_rev] at hc
  have hh := (norm_sub_norm_le _ _).trans (hc.trans (mul_le_mul_of_nonneg_right ht.2
    (by positivity)))
  linarith

end Motion

end

end TruthMines.FiveBody
