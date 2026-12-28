module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentSquare
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! # A differential four-current identity without the Weyl scalar

Coordinates are ordinary oriented isothermal coordinates, rescaled in the first
direction when the conformal rectangle has a non-unit modulus.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

open scoped ComplexConjugate Topology
open Filter

theorem chiral_congr (s:ℂ) {z:ℂ} {f g:ℂ→ℂ} (h:f=ᶠ[𝓝 z]g) : d s f z=d s g z:=by
  unfold d;rw [h.fderiv_eq]
open Complex Filter
open scoped Topology

theorem d_mul (s : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    d s (fun x => f x * g x) z = d s f z * g z + f z * d s g z := by
  simp [d, fderiv_fun_mul hf hg, smul_eq_mul]; ring

theorem d_add (s : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    d s (fun x => f x + g x) z = d s f z + d s g z := by
  simp [d, fderiv_fun_add hf hg]; ring

theorem d_sub (s : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    d s (fun x => f x - g x) z = d s f z - d s g z := by
  simp [d, fderiv_fun_sub hf hg]; ring

private theorem d_const (s c z : ℂ) : d s (fun _ => c) z = 0 := by simp [d]

theorem d_conj (s : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    d s (fun x => conj (f x)) z = conj (d (conj s) f z) := by
  have e := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => conj (f x)) z = _ at e
  have htwo : conj (2 : ℂ) = 2 := by apply Complex.ext <;> norm_num
  simp [d, e, htwo]

/-- The differential identity for the reduced chiral Bianchi system. Its
hypotheses involve only the first derivatives of the fields; no current
identity, eigenvalue estimate or division by the Weyl scalar is assumed. -/
theorem divergence
    (ω T U P Q A C : ℂ → ℂ) (z L β : ℂ) (w n₂ : ℝ)
    (hω : DifferentiableAt ℝ ω z) (hT : DifferentiableAt ℝ T z)
    (hU : DifferentiableAt ℝ U z) (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) (hA : DifferentiableAt ℝ A z)
    (hC : DifferentiableAt ℝ C z) (hw : ω z = (w : ℂ))
    (hw₁ : d I ω z = conj L * w / 2) (hw₂ : d (-I) ω z = L * w / 2)
    (hp : d (-I) T z = P z) (hq : d I U z = Q z)
    (ha : d I A z = -conj β * A z - (conj L * A z + L * conj (A z)) / 2)
    (hc : d (-I) C z = β * C z - (L * C z + conj L * conj (C z)) / 2)
    (h₁ : d I P z = -(conj β + conj L / 2) * P z +
      (A z * Q z + L * conj (A z) * U z + 3*(n₂ : ℂ)*T z)/2)
    (h₂ : d (-I) Q z = (β - L/2) * Q z +
      (C z * P z + conj L * conj (C z) * T z + 3*(n₂ : ℂ)*U z)/2) :
    (d I (fun x => ω x * (12 * P x * conj (T x) -
        U x * conj (T x) * (4 * A x + conj (C x)))) z +
     d (-I) (fun x => ω x * (5 * Q x * conj (U x))) z).re =
      w * (12 * Complex.normSq (q₁ (A z) (C z) β (P z) (T z) (U z)) +
           5 * Complex.normSq (q₂ (A z) (C z) β (Q z) (T z) (U z)) +
           k₁ n₂ (A z) (C z) β * Complex.normSq (T z) +
           k₂ n₂ (A z) (C z) β * Complex.normSq (U z) +
           (cross L (A z) (C z) β * U z * conj (T z)).re) := by
  rw [← complete]
  have hTc : DifferentiableAt ℝ (fun x => conj (T x)) z :=
    Complex.conjCLE.differentiableAt.comp z hT
  have hUc : DifferentiableAt ℝ (fun x => conj (U x)) z :=
    Complex.conjCLE.differentiableAt.comp z hU
  have hCc : DifferentiableAt ℝ (fun x => conj (C x)) z :=
    Complex.conjCLE.differentiableAt.comp z hC
  simp (disch := first | assumption | fun_prop) only [d_sub, d_add, d_mul, d_conj, d_const, map_neg,
    Complex.conj_I, neg_neg, hp, hq, ha, hc, h₁, h₂, hw₁, hw₂, hw]
  simp only [expandedDensity, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, div_eq_mul_inv]
  norm_num
  ring

/-- Eliminate the two shifted Weyl components from a chiral first-order
system. The sign of the connection and which complex derivative is taken
are parameters, so this one product calculation covers both chiralities. -/
theorem eliminate_chiral {s z ξ b l j W n₂ : ℂ}
    (g m m' v v' t u : ℂ → ℂ)
    (hg : DifferentiableAt ℝ g z) (hm : DifferentiableAt ℝ m z)
    (hv : DifferentiableAt ℝ v z) (hu : DifferentiableAt ℝ u z)
    (dg : d s g z = ξ*g z)
    (dm : d s m z = -(ξ+b+l/2)*m z+(3/2)*v z*m' z+W*t z)
    (dv : d s v z = -b*v z-(l*v z+j*conj (v z))/2)
    (du : d s u z = (3/2)*g z*m' z-v' z*t z)
    (prod : v z*v' z = n₂-g z*W) :
    d s (fun x => (3/2:ℂ)*g x*m x-v x*u x) z =
      -(b+l/2)*((3/2)*g z*m z-v z*u z) +
      (v z*(d s u z)+j*conj (v z)*u z+3*n₂*t z)/2 := by
  simp (disch := first | assumption | fun_prop) only [d_sub,d_mul,d_const,zero_mul,zero_add,
    dg,dm,dv,du]
  linear_combination (3/2:ℂ)*t z*prod

/-- Non-divisive Type-D endpoint of the linearized frame system:
if both geometric defects vanish on a neighborhood, the two shifted Weyl
components vanish even at a zero of the Weyl scalar. -/
theorem weyl_components_of_zero {z : ℂ} {T U : ℂ→ℂ} {g A C mp mm : ℂ}
    (hg : g ≠ 0) (hT : T =ᶠ[nhds z] fun _ => 0) (hU : U =ᶠ[nhds z] fun _ => 0)
    (first : d (-I) T z=(3/2)*g*mp-A*U z)
    (second : d I U z=(3/2)*g*mm-C*T z) : mp=0 ∧ mm=0 := by
  have tz := hT.self_of_nhds
  have uz := hU.self_of_nhds
  change T z=0 at tz
  change U z=0 at uz
  have zero_d {f : ℂ→ℂ} (e : f =ᶠ[nhds z] fun _ => 0) (s : ℂ) : d s f z=0 := by
    unfold d
    rw [e.fderiv_eq]
    simp
  rw [zero_d hT,uz,mul_zero,sub_zero] at first
  rw [zero_d hU,tz,mul_zero,sub_zero] at second
  exact ⟨(mul_eq_zero.mp first.symm).resolve_left (mul_ne_zero (by norm_num) hg),
    (mul_eq_zero.mp second.symm).resolve_left (mul_ne_zero (by norm_num) hg)⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
