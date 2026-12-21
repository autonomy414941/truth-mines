module

public import TruthMines.MetricVoting.Model

/-!
# The four-candidate case of optimal randomized metric distortion

Charikar and Ramakrishnan, *Metric Distortion Bounds for Randomized Social Choice*
(SODA 2022), Conjecture 1. We use a variational form of their four-candidate lower
bound so the claim does not depend on rounding the entries of their Table 1.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

abbrev C := Fin 4

/-- A rule can choose a lottery from the rankings alone. It must compare favorably
with every candidate in every strict metric realization of these same rankings. -/
def Attainable (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
      ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a

/-- The upper bound allows coincident points, and any reported strict order
breaking ties in the distances. Labels are kept separate in the domain of the
pseudometric even when their distance is zero. -/
def WeaklyAttainable (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        D * ∑ v, d.dist (.inl v) (.inr a)

theorem WeaklyAttainable.strict {D : ℝ} (h : WeaklyAttainable D) : Attainable D := by
  intro V _ _ P hP
  obtain ⟨p,hp⟩ := h V P hP
  exact ⟨p, fun d hd => hp d.toPseudoMetricSpace fun v i j hij => (hd v i j hij).le⟩

/-- The comparison matrix in equation (3) of Charikar and Ramakrishnan has
parameters a,b,c. The equations below make the four columns have equal weighted
sum with multipliers x,y,z,u, respectively. Their common value is
(1−x²−y²−z²−u²)/2. This tests a single explicit three-parameter family. -/
def FamilyBound (D : ℝ) : Prop :=
  ∀ x y z u a b c : ℝ, 0 ≤ u → u ≤ z → z ≤ y → y ≤ x →
    x + y + z + u = 1 → 0 < z + u →
    0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ c → c ≤ 1 → 1 ≤ a + b + c →
    2 * (1 - x) * a = (1 - x)^2 + y^2 + z^2 + u^2 →
    2 * (1 - x) * (z + u) * b = (z + u)^2 + z^2 + u^2 →
    (z + u) * c = u →
    1 - x^2 - y^2 - z^2 - u^2 ≤
      (D - 1) * (1 - x*a - y*b - z*(1 - a - b))

end TruthMines.MetricVoting.Four
