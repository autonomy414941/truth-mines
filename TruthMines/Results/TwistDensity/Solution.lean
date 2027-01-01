module

public import TruthMines.Results.TwistDensity.Statement
import TruthMines.Results.TwistDensity.Closure
import TruthMines.Results.TwistDensity.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (smoothingConstant)

open HybridDensity Filter
open scoped Classical Topology

private theorem small_factor (C : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, C * T ^ (-a) ≤ b := by
  have ht : Tendsto (fun T : ℝ => C * T ^ (-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul C
  exact ht.eventually (ge_mem_nhds hb)

public theorem localDensity : Claim.localDensity := by
  intro d hd F hf σ p ε hσ hσ' hp hp' he
  obtain ⟨P⟩ := plan_exists hd hσ hσ' hp' he
  obtain ⟨K,hK,tests⟩ := P.tests hf
  obtain ⟨A,hA,hg,_⟩ := hf.strip_bound
  obtain ⟨R,hR,hr⟩ := hf.reflection_bound hσ hσ'
  let k := 3 * d + 5
  have hD : 0 < P.D := by linarith [P.large]
  have hz := P.small
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    ((eventually_load hf hσ P.loss).and
      (((tendsto_rpow_atTop hD).eventually (eventually_ge_atTop (2 * (k : ℝ)))).and
      ((small_factor (smoothingConstant k σ * R) (show 0 < 5 * P.z by positivity)
        (by norm_num : (0:ℝ) < 1 / 2)).and
      (small_factor (errorFactor F k σ R) hz (by norm_num : (0:ℝ) < 1 / 8)))))
  let H := max 2 T₀
  let E := target d σ p ε
  have hH : 1 ≤ H := le_max_of_le_left (by norm_num)
  have hE : 0 ≤ E := by
    have hs : 0 ≤ 1 - σ := by linarith
    unfold E target
    positivity
  refine ⟨K * H ^ E,by positivity,?_⟩
  intro T ht B hb Z hi hm
  let U := max H T
  have hu : T ≤ U := le_max_right _ _
  have hu' : 1 ≤ U := by linarith
  obtain ⟨load,hy,hc,hc'⟩ := hT₀ U ((le_max_right _ _ : T₀ ≤ H).trans (le_max_left _ _))
  obtain ⟨hs,g⟩ := load B Z hi (by
    intro z hz
    obtain ⟨hx,hb,hq,ht,hl,hr⟩ := hm z hz
    exact ⟨hx,hb,hq.trans hu,ht,hl,hr⟩)
  have hbu := hb.trans (Real.rpow_le_rpow (by linarith) hu hp)
  rw [count_copies]
  have hcard : ((Z.biUnion (copies F)).card : ℝ) ≤ K * U ^ E := by
    by_contra! hj
    have hc0 := (tests hs hbu g hj.le (show 1 ≤ k by unfold k; omega)).empty
      hs hf hg hA hr hR le_rfl hc hy hc'
    exact (not_lt_of_ge hc0) (lt_trans (by positivity) hj)
  refine hcard.trans ?_
  have hub : U ≤ H * T := max_le (le_mul_of_one_le_right (by positivity) (by linarith))
    (le_mul_of_one_le_left (by linarith) hH)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hub hE) hK.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by linarith),← mul_assoc]
  rfl

end TruthMines.Results.TwistDensity
