module

public import TruthMines.Results.MetricVoting.Statement.Four

/-!
# The four-candidate case of optimal randomized metric distortion

Charikar and Ramakrishnan, *Metric Distortion Bounds for Randomized Social Choice*
(SODA 2022), Conjecture 1. We use a variational form of their four-candidate lower
bound so the claim does not depend on rounding the entries of their Table 1.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

theorem WeaklyAttainable.strict {D : ℝ} (h : WeaklyAttainable D) : Attainable D := by
  intro V _ _ P hP
  obtain ⟨p,hp⟩ := h V P hP
  exact ⟨p, fun d hd => hp d.toPseudoMetricSpace fun v i j hij => (hd v i j hij).le⟩

end TruthMines.MetricVoting.Four
