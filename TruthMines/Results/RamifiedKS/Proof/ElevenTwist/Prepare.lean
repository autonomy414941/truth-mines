module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Scale

/-!
# Preparation on the closed disk, including variation of the constant remainder
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

structure Prepared (F : Params → A) (x : Params → Remainders) : Prop where
  analytic : AnalyticAt ℂ x 0
  origin : x 0 = 0
  factor : ∀ᶠ b in 𝓝 0, scaleTwo (x b) = F b
  constant_term : ∀ v, (fderiv ℂ x 0 v).1 = constant (fderiv ℂ F 0 v)

theorem prepare_one {F : Params → A} (ha : AnalyticAt ℂ F 0) (h₀ : F 0 = Z) :
    ∃ x : Params → ℂ × A, AnalyticAt ℂ x 0 ∧ x 0 = 0 ∧
      ∀ᶠ b in 𝓝 0, scaleOne (x b) = F b := by
  obtain ⟨J,hj,hl,hr⟩ := inverse_germ holomorphic_scaleOne
    (by rw [jacobian_one];exact separate.symm.bijective)
  have he := hl.self_of_nhds
  rw [zero_scaleOne,← h₀] at hj he hr
  exact ⟨J ∘ F,hj.comp ha,he,ha.continuousAt.eventually hr⟩

theorem prepare_two {F : Params → A} (ha : AnalyticAt ℂ F 0) (h₀ : F 0 = Z^2) :
    ∃ x, Prepared F x := by
  obtain ⟨J,hj,hl,hr⟩ := inverse_germ holomorphic_scaleTwo
    (by rw [jacobian_two];exact joinTwo.bijective)
  have he := hl.self_of_nhds
  rw [zero_scaleTwo,← h₀] at hj he hr
  let x := J ∘ F
  have hx : AnalyticAt ℂ x 0 := hj.comp ha
  have hx₀ : x 0 = 0 := he
  have h : ∀ᶠ b in 𝓝 0, scaleTwo (x b) = F b := ha.continuousAt.eventually hr
  refine ⟨x,hx,hx₀,h,?_⟩
  have hh : AnalyticAt ℂ scaleTwo (x 0) := hx₀.symm ▸ holomorphic_scaleTwo
  have hd := hh.differentiableAt.hasFDerivAt.comp 0 hx.differentiableAt.hasFDerivAt
  have ht : fderiv ℂ F 0 = (fderiv ℂ scaleTwo (x 0)).comp (fderiv ℂ x 0) :=
    (hd.congr_of_eventuallyEq (EventuallyEq.symm h)).fderiv
  rw [hx₀,jacobian_two] at ht
  intro v
  rw [ht]
  exact (constant_joinTwo _).symm

def mid (x : Remainders) := -x.2.1/2
def opening (x : Remainders) := mid x ^ 2 - x.1

theorem mid_zero : mid 0 = 0 := by simp [mid]
theorem opening_zero : opening 0 = 0 := by simp [opening,mid_zero]

theorem quadratic (x : Remainders) (z : D) :
    (scaleTwo x).val z = ((z.val - mid x)^2 - opening x) * (1 + x.2.2.val z) := by
  rw [scaleTwo,pow_two]
  change (z.val*z.val + x.1*1 + x.2.1*z.val)*(1+x.2.2.val z) = _
  unfold opening mid
  ring

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
