module

public import TruthMines.Results.Unlinking.Multiplicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Local integrability of the critical negative moment -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp Polynomial
namespace TruthMines.Results.Unlinking


/-- Totalized at zero, a null set in each nonzero polynomial chart. -/
def inverseRoot (d : ℕ) (z : ℝ) : ℝ := |z| ^ (-(d : ℝ)⁻¹)

theorem inv_nn (d : ℕ) (z : ℝ) : 0 ≤ inverseRoot d z := by unfold inverseRoot; positivity
theorem inv_pos (d : ℕ) {z : ℝ} (hz : z ≠ 0) : 0 < inverseRoot d z :=
  Real.rpow_pos_of_pos (abs_pos.mpr hz) _
@[fun_prop] theorem measurable_inverseRoot (d : ℕ) : Measurable (inverseRoot d) := by
  unfold inverseRoot
  fun_prop

theorem inv_scale {d : ℕ} (hd : 0 < d) (r z : ℝ) :
    inverseRoot d (r^d * z) = |r|⁻¹ * inverseRoot d z := by
  unfold inverseRoot
  rw [abs_mul, abs_pow, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (pow_nonneg (abs_nonneg r) _), Real.pow_rpow_inv_natCast
      (abs_nonneg _) hd.ne']

private theorem local_factor {α : ℝ} (ha : α < 1) (z : ℝ) :
    LocallyIntegrable (fun x : ℝ => |x-z| ^ (-α)) volume := by
  have hh : LocallyIntegrable (fun x : ℝ => |x| ^ (-α)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (by simp) (C := 1) (α := α)
      (by simpa using ha) (ae_of_all _ fun x => ?_) (by apply Measurable.aestronglyMeasurable; fun_prop)
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [locallyIntegrable_iff]
  intro K hk
  let e := fun x => x - z
  have hi := hh.integrableOn_isCompact (hk.image (by fun_prop : Continuous e))
  exact (((measurePreserving_sub_right volume z).integrableOn_comp_preimage
    (MeasurableEquiv.subRight z).measurableEmbedding).mpr hi).mono_set (subset_preimage_image e K)

theorem local_polynomial {d : ℕ} (hd : 0 < d) (p : Polynomial ℝ) (hp : p ≠ 0)
    (hm : ∀ z, rootMultiplicity z p < d) :
    LocallyIntegrable (fun t => inverseRoot d (p.eval t)) volume := by
  intro z
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  have hn' : q.eval z ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  let α := (rootMultiplicity z p : ℝ) / d
  have ha : α < 1 := by
    unfold α
    rw [div_lt_one (by positivity : 0 < (d : ℝ))]
    exact_mod_cast hm z
  have he : (fun t => inverseRoot d (p.eval t)) =
      fun t => |t-z|^(-α) * inverseRoot d (q.eval t) := by
    funext t
    unfold inverseRoot
    rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, abs_mul, abs_pow,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (abs_nonneg _)]
    congr 2
    unfold α
    ring
  have hmem : {x | q.eval x ≠ 0} ∈ 𝓝 z :=
    q.continuous.continuousAt.eventually (eventually_ne_nhds hn')
  obtain ⟨r, hr, hq'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
  rw [he]
  refine ⟨_, Metric.closedBall_mem_nhds _ hr, IntegrableOn.mul_continuousOn
    ((local_factor ha z).integrableOn_isCompact (isCompact_closedBall _ _)) ?_
      (isCompact_closedBall _ _)⟩
  intro x hx
  exact (q.continuous.continuousAt.abs.rpow_const (Or.inl
    (abs_ne_zero.mpr (hq' hx)))).continuousWithinAt

theorem Chart.bounded_integral {F : PairFn} {d : ℕ} (h : Chart F d) :
    IntegrableOn (fun t => inverseRoot d (F t 1)) (Icc (-1) 1) := by
  obtain ⟨p, hp, he, hm⟩ := h.multiplicities
  simp only [he]
  exact (local_polynomial h.pos p hp hm).integrableOn_isCompact isCompact_Icc

end TruthMines.Results.Unlinking
