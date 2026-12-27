module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Real-order modified Bessel function of the first kind

DLMF 10.25.2: the standard power series for nonnegative real order,
with absolute convergence. The natural-order compatibility with the
existing angular convention is proved where the Laurent expansion lives.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Analysis.ModifiedBessel

noncomputable section
open scoped BigOperators Topology

/-- Real-order modified Bessel function of the first kind in the standard
DLMF 10.25.2 power-series form (used for nonnegative order and positive
argument). This extends, rather than replacing, the integer-order angular
integral convention. -/
def modifiedBesselIReal (ν t : ℝ) : ℝ :=
  (t / 2) ^ ν * ∑' k : ℕ, (t^2 / 4)^k /
    ((k.factorial : ℝ) * Real.Gamma (ν + k + 1))


/-- The defining Bessel series converges absolutely for any nonnegative real
order, not only the integer and half-integer orders needed on spheres. -/
theorem modifiedBesselSeries_summable {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) :
    Summable (fun k : ℕ => (t^2/4)^k / ((k.factorial : ℝ) * Real.Gamma (ν+k+1))) := by
  let a := Real.Gamma (ν+1)
  have ha : 0 < a := Real.Gamma_pos_of_pos (by linarith : 0 < ν+1)
  have hGamma (k : ℕ) : a ≤ Real.Gamma (ν+k+1) := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [Nat.cast_succ, show ν+((k : ℝ)+1)+1 = (ν+k+1)+1 by ring,
        Real.Gamma_add_one (by positivity : (ν+(k : ℝ)+1) ≠ 0)]
      have hge : 1 ≤ ν+(k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hp : 0 ≤ Real.Gamma (ν+k+1) := le_trans ha.le ih
      exact ih.trans (by simpa using mul_le_mul_of_nonneg_right hge hp)
  have hp (k : ℕ) : 0 < Real.Gamma (ν+k+1) := ha.trans_le (hGamma k)
  have hExp : Summable (fun k : ℕ => (t^2/4)^k / (k.factorial : ℝ)) := by
    exact (NormedSpace.expSeries_div_hasSum_exp (t^2/4)).summable
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => a⁻¹ * ((t^2/4)^k / (k.factorial : ℝ)))
    (fun k => by positivity) (fun k => ?_) (hExp.mul_left a⁻¹)
  have hf : 0 < (k.factorial : ℝ) := by positivity
  calc
    _ ≤ (t^2/4)^k / ((k.factorial : ℝ) * a) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hf ha)
        (mul_le_mul_of_nonneg_left (hGamma k) hf.le)
    _ = _ := by field_simp [hf.ne', ha.ne']

end
end TruthMines.Core.Analysis.ModifiedBessel
