module

public import TruthMines.Results.MetricVoting.Statement.Model

/-!
# Sharp metric distortion for the two-level biases of Charikar and Ramakrishnan

See *Metric Distortion Bounds for Randomized Social Choice* (SODA 2022),
equation (3), Definition 5 and Theorem 6 in the preprint. The candidate count
is k + 3. The last k names form the symmetric block in equation (3).
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

abbrev Names (k : ℕ) := Fin 3 ⊕ Fin k

/-- The normalized inequalities of Definition 5 for all favored sets S.
A voter contributes on the left when the entire set precedes j, and
on the right when the set fails to occupy the first |S| positions. -/
def Generalized (k : ℕ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → Names k → ℕ), Valid P →
    ∃ p : Lottery (Names k), ∀ S : Finset (Names k), S.Nonempty →
      ∑ j, p.prob j * (∑ v, if ∀ i ∈ S, P v i < P v j then (1:ℝ) else 0) ≤
        (D-1)/2 * ∑ v, if ∃ j, j ∉ S ∧ ∃ i ∈ S, P v j < P v i then (1:ℝ) else 0

/-- For the upper bound allow coincident labels and arbitrary voter locations.
At a comparison candidate a, all other candidates at positive distance from a
are at the same distance. The singleton and generalized (0,1,2,3) metrics are
special cases, using their favored candidate as the comparison candidate. -/
def Weak (k : ℕ) (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → Names k → ℕ), Valid P →
    ∃ p : Lottery (Names k), ∀ d : PseudoMetricSpace (V ⊕ Names k),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : Names k, (∃ r : ℝ, 0 ≤ r ∧ ∀ j : Names k,
        d.dist (.inr a) (.inr j) = 0 ∨ d.dist (.inr a) (.inr j) = r) →
      ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        D * ∑ v, d.dist (.inl v) (.inr a)

/-- For the lower bound even genuine metrics with strict rankings and
equidistant candidates force the same constant. -/
def Strict (k : ℕ) (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → Names k → ℕ), Valid P →
    ∃ p : Lottery (Names k), ∀ d : MetricSpace (V ⊕ Names k), Realizes P d →
      (∃ r : ℝ, 0 < r ∧ ∀ i j : Names k, i ≠ j → d.dist (.inr i) (.inr j) = r) →
      ∀ a : Names k, ∑ j, p.prob j * cost d j ≤ D * cost d a

/-- The three free weights x, y, z determine the remaining mass v and
the pairwise frequencies a, b, c. Each tail name has weight r*v for r = 1/k.
At r = 0 this gives the limiting formula. -/
def Family (r D : ℝ) : Prop :=
  ∀ x y z v a b c : ℝ, 0 ≤ v → 0 < z → r*v ≤ z → z ≤ y → y ≤ x →
    x+y+z+v = 1 →
    0 ≤ a → 0 ≤ b → a+b ≤ 1 → 0 ≤ c → c ≤ 1 → 1 ≤ a+b+c →
    2*(1-x)*a = (1-x)^2+y^2+z^2+r*v^2 →
    2*(1-x)*(z+v)*b = (z+v)^2+z^2+r*v^2 →
    2*(z+v)*c = v+r*v →
    1-x^2-y^2-z^2-r*v^2 ≤ (D-1)*(1-x*a-y*b-z*(1-a-b))

end TruthMines.MetricVoting.TwoLevel
