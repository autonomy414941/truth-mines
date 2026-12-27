module

public import Scratch15.Recover

/-! Centered finite-width losses and recovery of their increasing limit.
The hypotheses come from the geometric estimates. No equality of an
infinite-width moment and a weak limit is postulated. -/
public section

noncomputable section
set_option autoImplicit false

namespace Projection.Restore
open Filter Topology

def loss (V : ℝ → ℝ → ℝ) (x y : ℝ) := x*y-V x y

/-- Deletion gives secant bounds at the *effective* widths. -/
theorem mono {V : ℝ → ℝ → ℝ} {x y X Y : ℝ}
    (hx : x ≤ X) (hy : y ≤ Y)
    (sx : ∀ a b : ℝ, a ≤ b → V b y - V a y ≤ (b-a)*y)
    (sy : ∀ a b : ℝ, a ≤ b → V X b - V X a ≤ X*(b-a)) :
    loss V x y ≤ loss V X Y := by
  unfold loss
  linarith only [sx x X hx,sy y Y hy]

/-- An upper estimate for adding a wave and a separate one for
adding its opposite imply a limit using fixed-width comparisons.
The compensating wave is already chosen separately for each n. -/
theorem energy {E c : ℝ} {U L : ℕ → ℝ} {M : ℕ → ℕ → ℝ}
    (h : Tendsto L atTop (𝓝 E))
    (hc : ∀ k, Tendsto (fun n => M k n) atTop (𝓝 (L k)))
    (hlo : ∀ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M k n ≤ U n-c+ε)
    (hhi : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, U n ≤ E+c+ε) :
    Tendsto U atTop (𝓝 (E+c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by linarith
  obtain ⟨k,hk⟩ := ((Metric.tendsto_nhds.mp h) _ he).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hc k)) _ he,hlo k _ he,hhi _ he]
    with n h1 h2 h3
  rw [Real.dist_eq,abs_lt] at hk h1 ⊢
  constructor <;> linarith only [hk,h1,h2,h3,he]

/-- Prefix comparison after taking the first limit at each finite
width. It suffices to bound the sum of the upper terms by C and
restore the subtracted endpoints, first at any fixed width j. -/
theorem tail {e C : ℝ} {M L A B : ℕ → ℝ}
    (hM : Tendsto M atTop (𝓝 C))
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, A n ≤ C+ε)
    (hB : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M j ≤ B n+ε)
    (hlo : ∀ n, L n ≤ e)
    (hprefix : ∀ᶠ n in atTop, e-L n ≤ A n-B n) :
    Tendsto L atTop (𝓝 e) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by linarith
  obtain ⟨j,hj⟩ := ((Metric.tendsto_nhds.mp hM) _ he).exists
  filter_upwards [hA _ he,hB j _ he,hprefix] with n h1 h2 h3
  rw [Real.dist_eq,abs_lt] at hj ⊢
  constructor <;> linarith only [hj,h1,h2,h3,he,hlo n]

end Projection.Restore
