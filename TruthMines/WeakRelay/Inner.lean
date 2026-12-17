module

public import TruthMines.WeakRelay.Expansion
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public noncomputable section

namespace TruthMines.WeakRelay
open Filter Topology
variable {s u : ℝ}

def direct (s : ℝ) := Real.log (1+s) / 2

theorem near_pos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin

namespace Profile
variable (F : Profile)

theorem eventually_joint (hs : 0 < s) (h : F.Admissible s) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), (F.design s u).feasible s (u^4) ∧
      (F.design s u).rate = Real.log ((1+s)^2 + u^3 * F.jointTerm s u) / 4 := by
  filter_upwards [near_pos,(F.fresh_near hs).filter_mono nhdsWithin_le_nhds,
    (F.dominates hs h).filter_mono nhdsWithin_le_nhds] with u hu hf ht
  refine ⟨F.powers hs h hf.le,?_⟩
  rw [Code.rate,F.joint_expansion hf.le,F.private_expansion hf.le]
  apply min_eq_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have := ht.1
  apply Real.log_le_log (by positivity)
  linarith only [mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg u)]

/-- Exact first nonzero term for a fixed two-use profile. -/
theorem gain_limit (hs : 0 < s) (h : F.Admissible s) :
    Tendsto (fun u => ((F.design s u).rate - direct s) / u^3) (𝓝[>] (0:ℝ))
      (𝓝 (F.a*F.c/(1+s))) := by
  have hm : 0 < 1+s := by linarith
  let z (u : ℝ) := u^3 * F.jointTerm s u
  have hz : Tendsto z (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous z := (continuous_id.pow 3).mul (F.joint_cont s)
      have hz0 : z 0 = 0 := by simp [z]
      simpa only [hz0] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds
        (s := Set.Ioi (0 : ℝ)))
    filter_upwards [near_pos,(F.dominates hs h).filter_mono nhdsWithin_le_nhds] with u hu ht
    exact (mul_pos (pow_pos hu 3) ht.1).ne'
  have ht := ((Real.hasDerivAt_log (pow_ne_zero 2 hm.ne')).tendsto_slope_zero.comp hz).mul
    (((F.joint_cont s).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  have he : ((1+s)^2)⁻¹ * F.jointTerm s 0 / 4 = F.a * F.c / (1+s) := by
    rw [F.joint_zero]
    field_simp
  rw [← he]
  refine (ht.div_const 4).congr' ?_
  filter_upwards [near_pos,F.eventually_joint hs h,
    (F.dominates hs h).filter_mono nhdsWithin_le_nhds] with u hu ha hb
  simp only [Function.comp_apply,smul_eq_mul,ha.2,direct,z,Real.log_pow]
  have hpos := hb.1
  push_cast
  field_simp
  ring

end Profile

end TruthMines.WeakRelay
