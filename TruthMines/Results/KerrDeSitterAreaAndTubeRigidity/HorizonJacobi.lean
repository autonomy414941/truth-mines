module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RouthianVariational
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # Full pointwise Routhian Hessian, including the kinetic term

For the hyperbolic target metric `du² + exp(-2u) dY²`, a spatial
derivative of a geodesic interpolation is a Jacobi field. The three squares
below are its covariant-derivative norm and its sectional-curvature term.
The cosmological potential alone is *not* strictly convex along every ray.
-/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
open Set

def wt (u : ℝ→ℝ) (s : ℝ) := Real.exp (-2*u s)
def kinetic (u V Z : ℝ→ℝ) (s : ℝ) := ((V s)^2+wt u s*(Z s)^2)/2
def kineticRate (u p V Z v z : ℝ→ℝ) (s : ℝ) :=
  V s*v s+wt u s*(Z s*z s-p s*(Z s)^2)
def indexForm (u p q V Z v z : ℝ→ℝ) (s : ℝ) :=
  (v s+wt u s*q s*Z s)^2+wt u s*(z s-p s*Z s-q s*V s)^2+
    wt u s*(p s*Z s-q s*V s)^2

private theorem dwt {s : ℝ} {u p : ℝ→ℝ} (du : HasDerivAt u (p s) s) :
    HasDerivAt (wt u) (-2*p s*wt u s) s := by
  exact (du.const_mul (-2)).exp.congr_deriv (by unfold wt; ring)

theorem kinetic_hasDerivAt {s : ℝ} {u p V Z v z : ℝ→ℝ}
    (du : HasDerivAt u (p s) s) (dV : HasDerivAt V (v s) s) (dZ : HasDerivAt Z (z s) s) :
    HasDerivAt (kinetic u V Z) (kineticRate u p V Z v z s) s := by
  exact (((dV.pow 2).add ((dwt du).mul (dZ.pow 2))).div_const 2).congr_deriv (by
    simp only [kineticRate,Pi.pow_apply]; ring)

/-- The second variation is calculated from the hyperbolic geodesic ODE
and its linearization, not from a convexity or a Hessian hypothesis. Here
`p=∂s u, q=∂s Y, V=∂x u, Z=∂x Y, v=∂s V, z=∂s Z`. -/
theorem kineticRate_hasDerivAt {s : ℝ} {u p q V Z v z : ℝ→ℝ}
    (du : HasDerivAt u (p s) s)
    (dp : HasDerivAt p (-(wt u s)*(q s)^2) s)
    (dV : HasDerivAt V (v s) s) (dZ : HasDerivAt Z (z s) s)
    (dv : HasDerivAt v (2*wt u s*(V s*(q s)^2-q s*z s)) s)
    (dz : HasDerivAt z (2*(v s*q s+p s*z s)) s) :
    HasDerivAt (kineticRate u p V Z v z) (indexForm u p q V Z v z s) s := by
  exact ((dV.mul dv).add ((dwt du).mul ((dZ.mul dz).sub (dp.mul (dZ.pow 2))))).congr_deriv (by
    simp only [indexForm,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]; ring)

theorem index_nonneg (u p q V Z v z : ℝ→ℝ) (s : ℝ) :
    0 ≤ indexForm u p q V Z v z s := by unfold indexForm wt; positivity

/-- The potential's actual null space. Failure of strictness along the
simultaneous scaling direction is what requires a rod normalization. -/
theorem potential_null_iff {Λ k u k' p q : ℝ} (hl : 0<Λ) :
    2*Λ*Real.exp (2*k-u)*((2*k'-p)^2+Real.exp (-2*u)*q^2)=0 ↔
      2*k'=p ∧ q=0 := by
  have h : 0<2*Λ*Real.exp (2*k-u) := by positivity
  rw [mul_eq_zero,or_iff_right h.ne']
  constructor
  · intro e
    have t:=Real.exp_pos (-2*u)
    have p0 : (2*k'-p)^2=0 := by nlinarith only [e,sq_nonneg (2*k'-p),mul_nonneg t.le (sq_nonneg q)]
    have q0 : Real.exp (-2*u)*q^2=0 := by linarith
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp p0),sq_eq_zero_iff.mp ((mul_eq_zero.mp q0).resolve_left t.ne')⟩
  · rintro ⟨a,rfl⟩; rw [a]; ring

/-- If both endpoints solve the pointwise constraint, the supporting
derivative is nonpositive. The sign is *derived* from the second variation.
If it vanishes, convexity and equality of the endpoints force constancy
everywhere on the segment; this is stronger than an integral sign alone. -/
theorem constraint_support {f f' f'' : ℝ→ℝ}
    (df : ∀s∈Icc (0:ℝ) 1, HasDerivAt f (f' s) s)
    (ddf : ∀s∈Ioo (0:ℝ) 1, HasDerivAt f' (f'' s) s)
    (nonneg : ∀s∈Ioo (0:ℝ) 1, 0≤f'' s) (endpoints : f 0=f 1) :
    f' 0≤0 ∧ (f' 0=0 → ∀s∈Icc (0:ℝ) 1, f s=f 0) := by
  have conv : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=f') (f'':=f'') (convex_Icc _ _)
    · exact fun s is => (df _ is).continuousAt.continuousWithinAt
    · intro s is
      exact (df s (interior_subset is)).hasDerivWithinAt
    · simpa only [interior_Icc] using fun s (is: s∈Ioo (0:ℝ) 1) => (ddf s is).hasDerivWithinAt (s:=Ioo (0:ℝ) 1)
    · simpa only [interior_Icc] using nonneg
  have i₀ : (0:ℝ)∈Icc 0 1 := by norm_num
  have i₁ : (1:ℝ)∈Icc 0 1 := by norm_num
  have e:=conv.le_slope_of_hasDerivAt i₀ i₁ zero_lt_one (df 0 i₀)
  have q₀ : f' 0≤0 := by simpa [slope_def_field,endpoints] using e
  refine ⟨q₀,?_⟩
  intro zero s is
  rcases eq_or_lt_of_le is.1 with eq|pos
  · rw [←eq]
  have lb:=conv.le_slope_of_hasDerivAt i₀ is pos (df 0 i₀)
  rw [zero,slope_def_field,sub_zero] at lb
  have low : f 0≤f s := by
    have e : 0*s≤f s-f 0 := (le_div_iff₀ pos).mp lb
    linarith
  have ub:=conv.2 i₀ i₁ (show 0≤1-s from sub_nonneg.mpr is.2) is.1 (by ring)
  simp [endpoints,smul_eq_mul] at ub
  exact le_antisymm (by nlinarith only [ub,endpoints]) low

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
