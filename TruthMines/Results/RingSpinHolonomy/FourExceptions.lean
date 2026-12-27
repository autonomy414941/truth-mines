module

public import TruthMines.Results.RingSpinHolonomy.CurvaturePolynomial
public import TruthMines.Results.RingSpinHolonomy.Isolated

/-! All but four shape ratios obstruct even invariant spinor lines. -/
@[expose] public noncomputable section
open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {A : Law n}

/-- Scale is inverse radius. The exceptional set is uniform in the
second radial component a and in the higher order remainders. -/
theorem Natural.exceptions (h : Natural A) {t α : ℝ} (ht : 0 < t) (ha : 0 < α) (u : ℝ) :
    ∃ B : Finset ℝ, B.card ≤ 4 ∧ ∀ x ∉ B, ∀ a : ℝ, ∀ r : ℝ → Test n, ContDiff ℝ 2 r →
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        let p := arc (rates n (x*u,u)) (bare n (0,a,shape t α x)) r s
        ¬CommonLine (curvature A p) (curvature12 A p) := by
  obtain ⟨B, hB, hF⟩ := h.four ht ha u
  refine ⟨B, hB, fun x hx a r hr => ?_⟩
  let p := arc (rates n (x*u,u)) (bare n (0,a,shape t α x)) r
  have hk (k : Ix) : ∀ᶠ s in 𝓝[>] (0 : ℝ), coefficient A k (p s) ≠ 0 := by
    apply isolated ((h.coef_smooth k).comp (arc_smooth _ _ hr))
    exact fun he => hF x hx k ((h.second_scale k t α u x a hr).symm.trans he)
  filter_upwards [eventually_all.mpr hk] with s hs _ hc
  obtain ⟨k,hk⟩ := h.necessary (p s) hc
  exact hs k hk

end TruthMines.Results.RingSpinHolonomy
