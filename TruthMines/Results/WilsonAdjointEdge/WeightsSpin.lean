module
public import TruthMines.Results.WilsonAdjointEdge.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Scalar localization weights on spin fields and exact one-edge identities. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+}

theorem sum_shift (i : Fin 4) (f : Vertex L → ℝ) :
    ∑ x, f (shiftSite x i) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.ofBijective _ (shift_inj i).bijective_of_finite) f

theorem factor_sq (a b : ℝ) (u v : Spin) :
    dist (a • u) (b • v) ^ 2 =
      a^2 * ‖u‖^2 + b^2 * ‖v‖^2 - 2*a*b*⟪u, v⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs,sq_abs]
  ring

theorem weighted_sq {u v : Spin} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) :
    dist (a • u) (b • v) ^ 2 = (b-a)^2 + a*b*dist u v ^ 2 := by
  rw [factor_sq,dist_eq_norm,norm_sub_sq_real,hu,hv]
  ring

def weightField (b : Vertex L → ℝ) (u : Wave L) : Field L :=
  fun x => (b x • u x).ofLp

theorem spin_weight (b : Vertex L → ℝ) (u : Wave L) (x : Vertex L) :
    spin (weightField b u) x = b x • u x := rfl

theorem weighted_mass (b : Vertex L → ℝ) (u : Wave L) :
    mass (weightField b u) = ∑ x, b x ^ 2 * ‖u x‖^2 := by
  simp only [spin_mass,spin_weight,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem weight_support {b : Vertex L → ℝ} {s : Finset (Vertex L)}
    (h : ∀ x, x ∉ s → b x = 0) (u : Wave L) : Supported s (weightField b u) := by
  intro x hx
  rw [weightField,h x hx,zero_smul]
  rfl

theorem sum_correction (c : ℝ) (f : Vertex L → ℝ) :
    (∑ i : Fin 4, ∑ x, (f x ^ 2 + f (shiftSite x i) ^ 2) / 2 * c) =
      4 * (∑ x, f x ^ 2) * c := by
  simp only [← Finset.sum_mul,← Finset.sum_div, Finset.sum_add_distrib,
    sum_shift (L := L) _ (fun x => f x ^ 2)]
  simp

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
