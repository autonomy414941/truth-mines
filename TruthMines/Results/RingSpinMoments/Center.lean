module

public import TruthMines.Results.RingSpinMoments.RingProfile
import Mathlib.Tactic.LinearCombination

/-! Germs of the symmetric midpoint and scale, with their first derivatives. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


lemma unit_at_zero {a : R} (ha : atZero a ≠ 0) : IsUnit a := by
  obtain ⟨f,hf,rfl⟩ := lift a
  obtain ⟨z,hz,he⟩ := smooth_ratio (a := fun _ => 1) contDiff_const hf ha
  exact isUnit_iff_exists_inv'.mpr ⟨ofFun z hz,Subtype.ext
    (Germ.coe_eq.mpr (show (z*f) =ᶠ[𝓝 0] (1 : ℝ → ℝ) from he))⟩

variable {r : RingData} (q : Profiles r)

def U := ofFun (fun s => q.u s-1) (q.u_smooth.sub contDiff_const)
def D := ofFun q.d q.d_smooth
def B := ofFun q.b q.b_smooth
def U1 := ofFun (deriv q.u) (contDiff_infty_iff_deriv.mp q.u_smooth).2
def D1 := ofFun (deriv q.d) (contDiff_infty_iff_deriv.mp q.d_smooth).2
def B1 := ofFun (deriv q.b) (contDiff_infty_iff_deriv.mp q.b_smooth).2

@[simp] lemma U_zero : atZero (U q) = -1 := by simp [U,q.root]

@[simp] lemma D_zero : atZero (D q) = c r * g0 r := by
  simp [D,q.start,gProfile,g_neg_one]

lemma D_regular : IsRegular (D q) :=
  (unit_at_zero (by rw [D_zero]; exact mul_ne_zero (c_ne r) (g0_ne r))).isRegular

lemma centered : U q + 1 = signed * D q - signed^2 * B q := by
  apply Subtype.ext
  have he : (fun s => q.u s - 1 + 1) =ᶠ[𝓝 (0:ℝ)] (fun s => s*q.d s-s^2*q.b s) :=
    Eventually.of_forall fun s => (sub_add_cancel _ _).trans (q.center s)
  exact Germ.coe_eq.mpr he

lemma centered_deriv : U1 q = D q + signed * D1 q - 2*signed*B q-signed^2*B1 q := by
  apply Subtype.ext
  have he : deriv q.u =ᶠ[𝓝 (0:ℝ)] (fun s =>
      q.d s+s*deriv q.d s-2*s*q.b s-s^2*deriv q.b s) :=
    Eventually.of_forall (p_gradient q)
  exact Germ.coe_eq.mpr he

lemma size_eq : signed * D q^2 = algebraMap ℝ R (c r) * G r (U q) := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun s => s*q.d s^2) =ᶠ[𝓝 (0:ℝ)]
    (fun s => c r * G r (q.u s-1)) from p_diagonal q)

lemma grad_eq :
    D q * Gp r (U q) * (2*signed*U1 q) =
      2*G r (U q) * (D q + 2*signed*D1 q) := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun s => q.d s * Gp r (q.u s-1) * (2*s*deriv q.u s))
    =ᶠ[𝓝 (0:ℝ)] (fun s => 2*G r (q.u s-1)*(q.d s+2*s*deriv q.d s)) from p_relation q)

lemma slope_eq : D q^3 = 4*algebraMap ℝ R (c r)*P r (U q) (U q)*U1 q := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun s => q.d s^3) =ᶠ[𝓝 (0:ℝ)]
    (fun s => 4*c r*pProfile r (q.u s)*deriv q.u s) from q.slope)

lemma leading : 4*signed*P r (U q) (U q)*U1 q = G r (U q)*D q := by
  apply (unit_at_zero (a := algebraMap ℝ R (c r))
    (by simpa using c_ne r)).isRegular.left
  linear_combination D q*size_eq q - signed*slope_eq q

end Chart

end TruthMines.Results.RingSpinMoments
