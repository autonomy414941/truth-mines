module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Contact
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Holomorphic normal form for the collision of two mirror intersections

The branch of square root on a neighborhood of a unit is obtained
by the inverse function theorem. No global branch cut is imposed.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter
open scoped Topology

theorem square_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases h : z = 0
  · simp [h]
  unfold Complex.sqrt
  rw [Complex.cpow_def,ite_eq_right h,← Complex.exp_nat_mul]
  convert Complex.exp_log h using 2
  push_cast
  ring

theorem sqrt_germ {x : ℂ} (hx : x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ z in 𝓝 x, g z ^ 2 = z := by
  let a := Complex.sqrt x
  have hx' : a^2 = x := square_sqrt x
  have ha : a ≠ 0 := fun h => hx (by rw [← hx',h]; norm_num)
  let f := fun z : ℂ => z^2
  have hf : AnalyticAt ℂ f a := by unfold f; fun_prop
  have hd : deriv f a ≠ 0 := by
    have he : HasDerivAt f (2*a) a := by
      simpa [f] using! (hasDerivAt_id' a).pow 2
    rw [he.deriv]
    exact mul_ne_zero two_ne_zero ha
  have hh : f a = x := hx'
  rw [← hh]
  exact ⟨_,hf.analyticAt_localInverse hd,hf.hasStrictDerivAt.eventually_right_inverse hd⟩

theorem square_germ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : analyticOrderAt f 0 = ↑(2:ℕ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
      f =ᶠ[𝓝 0] fun r => (g r)^2 := by
  obtain ⟨a,ha,ha₀,he⟩ := hf.analyticOrderAt_eq_natCast.mp h
  obtain ⟨s,hs,hsq⟩ := sqrt_germ ha₀
  have ht : AnalyticAt ℂ (s ∘ a) 0 := hs.comp ha
  refine ⟨fun r => r*(s (a r)),analyticAt_id.mul ht,by simp,?_,?_⟩
  · have hd := (hasDerivAt_id' (0:ℂ)).mul ht.differentiableAt.hasDerivAt
    have hn : s (a 0) ≠ 0 := by
      intro hz
      exact ha₀ (by rw [← hsq.self_of_nhds,hz]; norm_num)
    change deriv ((fun r => r) * (s ∘ a)) (0:ℂ) ≠ 0
    rw [hd.deriv]
    simpa using hn
  · filter_upwards [he,ha.continuousAt.eventually hsq] with r hr hsr
    rw [hr,mul_pow,hsr,smul_eq_mul,sub_zero]

end Tilt

end Bend

end

end TruthMines.ElevenTwist
