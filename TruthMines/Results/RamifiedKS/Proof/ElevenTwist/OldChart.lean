module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.InnerEvaluation

/-!
# Normalization of the transition at a nonorthogonal mirror

The unfolded coordinates are R and c R + D. Along the old curve
D vanishes and R is an ordinary parameter. The period-space quotient
coordinate z then pulls back to D times (2 c R + D).
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def central (R : ℂ × ℂ → ℂ) (t : ℂ) := R (t,0)

def vertical (D : ℂ × ℂ → ℂ) (t : ℂ) := fderiv ℂ D (t,0) (0,1)

structure OldChart (R D : ℂ × ℂ → ℂ) : Prop where
  first : AnalyticAt ℂ R 0
  last : AnalyticAt ℂ D 0
  center : central R 0 = 0
  base : ∀ᶠ t in 𝓝 0, central D t = 0
  along : deriv (central R) 0 ≠ 0
  across : vertical D 0 ≠ 0

theorem central_analytic {R : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ R 0) :
    AnalyticAt ℂ (central R) 0 :=
  h.comp (f:=fun z : ℂ => (z,(0:ℂ))) (x:=0) (analyticAt_id.prod analyticAt_const)

theorem vertical_analytic {R : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ R 0) :
    AnalyticAt ℂ (vertical R) 0 := by
  let e := ContinuousLinearMap.apply ℂ ℂ ((0,1):ℂ × ℂ)
  exact (e.analyticAt _).comp (h.fderiv.comp (f:=fun z : ℂ => (z,(0:ℂ))) (x:=0)
    (analyticAt_id.prod analyticAt_const))

structure Normalizer (a : ℂ) (R D : ℂ × ℂ → ℂ) (j m : ℂ → ℂ) : Prop where
  hj : AnalyticAt ℂ j 0
  hm : AnalyticAt ℂ m 0
  j₀ : j 0 = 0
  unit : m 0 ≠ 0
  left : ∀ᶠ t in 𝓝 0, j (central R t) = t
  right : ∀ᶠ t in 𝓝 0, central R (j t) = t
  factor : ∀ᶠ t in 𝓝 0, t * m t = 2*a*central R t*vertical D t

theorem normalize {a : ℂ} (ha : a ≠ 0) {R D : ℂ × ℂ → ℂ} (e : OldChart R D) :
    ∃ j m, Normalizer a R D j m := by
  have h := central_analytic e.first
  let j := h.hasStrictDerivAt.localInverse _ _ _ e.along
  have hj : AnalyticAt ℂ j (central R 0) := h.analyticAt_localInverse e.along
  have hl : ∀ᶠ t in 𝓝 0, j (central R t) = t :=
    h.hasStrictDerivAt.eventually_left_inverse e.along
  have hr : ∀ᶠ t in 𝓝 (central R 0), central R (j t) = t :=
    h.hasStrictDerivAt.eventually_right_inverse e.along
  rw [e.center] at hj hr
  have hd : analyticOrderAt (central R) 0 = ↑(1:ℕ) := by
    simpa using h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e.center e.along
  obtain ⟨g,hg,hg₀,he⟩ := h.analyticOrderAt_eq_natCast.mp hd
  refine ⟨j,fun t => 2*a*g t*vertical D t,
    hj,(analyticAt_const.mul hg).mul (vertical_analytic e.last),
    by simpa only [e.center] using hl.self_of_nhds,?_,hl,hr,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hg₀) e.across
  · filter_upwards [he] with t ht
    rw [ht,smul_eq_mul,sub_zero,pow_one]
    ring

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
