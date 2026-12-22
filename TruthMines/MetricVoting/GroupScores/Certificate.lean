module

public import TruthMines.MetricVoting.GroupScores.Intervals

/-!
# Interface to the group-score certificate

The numerical witness is in `certificates/randomized-metric-distortion`.
`GridChecks` derives the analytic conditions here. All inputs to the reduction are
univariate functions, inequalities on real variables, and a test with at most
three summands. In particular there are no hypotheses about voting rules,
ballot profiles, fixed points, or metric spaces in `Checks`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

/-- Single lottery chosen from the ordinal profile, simultaneous over every
weakly consistent pseudometric and every comparison candidate. -/
def Universal (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]
    (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        D * ∑ v, d.dist (.inl v) (.inr a)

/-- Rank tables and primitives. Extend the densities constantly and the
primitives linearly outside the unit interval. -/
structure Tables where
  L : ℝ
  D : ℝ
  A : ℝ → ℝ
  W : ℝ → ℝ
  T : ℝ → ℝ
  Q : ℝ → ℝ
  J : ℝ → ℝ
  e : ℝ → ℝ
  d : ℝ → ℝ
  c : ℝ → ℝ
  t : ℝ → ℝ
  h : ℝ → ℝ

def cap : ℝ := 5/52
def smallWeight (s : ℝ) : ℝ := 100*s / (100+891*s)

theorem cap_pos : 0 < cap := by norm_num [cap]

namespace Tables
variable (f : Tables)

/-- The score with all residual mass packed to the left, (2). -/
def packed (q b z : ℝ) : ℝ :=
  f.A q + f.L - f.T z - f.Q z + f.Q (q+z-b) - f.Q q

/-- The baseline is the primitive `-J`. Subtract the charge K times Q. -/
def net (K : ℝ) (x : ℝ) : ℝ := -f.J x - K * f.Q x

/-- Equation (12) with preceding residual mass p and residual length l. -/
def correction (K w q z p l : ℝ) : ℝ :=
  w * (f.A q + f.L - f.T z - f.Q z) + f.J 1 - f.J z +
    (K-w) * (f.Q q - f.Q (q+l)) - inc (f.net K) (max q p) l

/-- Equations (10) and (13). Labels are arbitrary, but there are at most
three. The key induces a permutation, packed in order of decreasing key.
A possible extra charge h(u) is allowed only if no distinguished term leads. -/
def Boxes : Prop :=
  ∀ {ι : Type} (I : Finset ι) (s : ι → ℝ), I.card ≤ 3 →
    (∀ i ∈ I, 0 < s i ∧ s i < 4/5) → mass s I ≤ 1 →
    (I.card < 3 → mass s I = 1) →
    ∃ (K : ℝ) (w : ι → ℝ), 0 ≤ K ∧ K ≤ cap ∧ (∀ i ∈ I, 0 ≤ w i ∧ w i ≤ K) ∧
    ∀ (q z : ι → ℝ) (key : ι → ℕ) (u : ℝ), Set.InjOn key I →
      (∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1 - s i ∧ 1 - s i ≤ z i ∧ z i ≤ 1) →
      (∀ i ∈ I, ∀ j ∈ I, z i < 1 → z j < 1 → i = j) →
      0 ≤ u → u ≤ 1/4 → u ≤ 1 - mass s I → (∀ i ∈ I, u ≤ s i) →
      (∀ i ∈ I, z i < 1 → u = 0) →
      let l := fun i => s i + z i - 1;
      -f.J 1 + (∑ i ∈ I, f.correction K (w i) (q i) (z i) (offset l key I i) (l i))
        + f.h u < 0

/-- Conditions of §3. The first estimate only needs the positive part of A.
The certificate uses a piecewise linear majorant with nonnegative multiplier. -/
structure MetricTests : Prop where
  D0 : 0 ≤ f.D
  D1 : f.D ≤ 7/50
  W0 : f.W 0 = 0
  Wmono : Monotone f.W
  e0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f.e x
  e_le : ∀ x, 0 ≤ x → x ≤ 1 → f.e x ≤ f.D * max (-f.A x) 0
  slope : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
    -(7/50) * (f.A y - f.A x) ≤ f.e y - f.e x ∧
    f.e y - f.e x ≤ (f.A y - f.A x)/4
  mult : ∀ b, 0 ≤ b → b ≤ 1 →
    0 < f.d b ∧ 0 ≤ f.c b ∧ -f.d b ≤ f.t b ∧ f.t b ≤ f.d b ∧
    -(7/50) * f.t b ≤ f.c b ∧ f.t b/4 ≤ f.c b ∧ (0 ≤ f.A b → 0 ≤ f.t b)
  first : ∀ q b, 0 ≤ q → q ≤ b → b ≤ 1 →
    f.d b * (q + f.W q - f.L) ≤
      f.packed q b 1 + f.c b * f.A q - f.t b * f.e q -
        f.D * (f.d b - f.t b) * max (f.A q) 0
  second : ∀ q b z, 0 ≤ q → q ≤ b → b ≤ z → z ≤ 1 →
    f.d b * (q + f.W q - f.W z) ≤
      f.packed q b z + f.c b * f.A z - f.t b * f.e z

/-- Equations (8) and (9) and the shape conditions used in §§4–5.
The increment conditions follow from monotonicity of X and of A minus KX,
and the sign at the right endpoint for K equal to the cap. -/
structure PartitionTests : Prop where
  J0 : f.J 0 = 0
  inc_net : ∀ K, 0 ≤ K → K ≤ cap → IncreasingInc (f.net K)
  net_sign : ∀ x t, 0 ≤ x → 0 ≤ t → x+t ≤ 1 → inc (f.net cap) x t ≤ 0
  h0 : f.h 0 = 0
  hmono : Monotone f.h
  h_le : f.h (1/4) ≤ cap * f.T 1
  small : ∀ q s z, 0 ≤ s → s ≤ 1/4 → 0 ≤ q → q ≤ 1-s → 1-s ≤ z → z ≤ 1 →
    smallWeight s * f.packed q (1-s) z -
      (f.J q - f.J (q+z-(1-s)) + f.J z - f.J 1) ≤ if z = 1 then 0 else f.h s
  large : ∀ q, 0 ≤ q → q ≤ 1/5 → cap * (f.A q + f.L - f.Q q) ≤ f.J q
  boxes : f.Boxes

/-- All analytic assumptions on the witness. -/
structure Checks : Prop where
  contA : Continuous f.A
  contT : Continuous f.T
  contQ : Continuous f.Q
  monoA : Monotone f.A
  monoT : Monotone f.T
  T0 : f.T 0 = 0
  T1 : f.T 1 = f.L - f.Q 1
  Q0 : f.Q 0 = 0
  inc_Q : IncreasingInc f.Q
  Q_lower : ∀ x t, 0 ≤ x → 0 ≤ t → x+t ≤ 1 → (52/5)*t*f.A x ≤ inc f.Q x t
  metric : f.MetricTests
  partition : f.PartitionTests

end Tables
end TruthMines.MetricVoting.GroupScores
