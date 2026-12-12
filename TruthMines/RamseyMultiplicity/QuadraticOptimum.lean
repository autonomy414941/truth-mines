module

public import TruthMines.RamseyMultiplicity.QuadraticLower
public import TruthMines.RamseyMultiplicity.Limit

/-!
# Sharp limits of uniform quadratic colourings for Ramsey multiplicity

Give each vertex an independent uniform label x in a finite elementary
abelian 2-group. Colour a pair with labels x,y by the quadratic sign q(x+y).
Allow degenerate polar forms and repeated labels. We divide the probability
of a monochromatic t-clique by the fair random benchmark 2 / 2^choose(t,2).

* `quadratic_minimum` and `quadratic_equality_iff` determine the least
  factor relative to the fair random colouring and characterize equality
  by the mean sign. For t = 4, 5, 6, 7 the optimal mean is −1/32.
  For every t ≥ 8 it is −2⁻⁽ᵗ⁻¹⁾.
* `quadratic_uniform_optimum` gives the sharp uniform factor over t ≥ 6.
  Even choosing the space and form separately at every order cannot
  improve the peak at t = 12.
* `quadratic_large_obstruction` rules out a factor below 0.760438370
  at any t ≥ 64 in this class.
* `QuadraticLimit` proves that the minima converge and locates the limit
  between 0.760438370746 and 0.760438370747. `QuadraticRigidity` shows
  that a factor at most 0.823589 forces the optimal bias for t ≥ 64.
* `QuadraticBlowup` proves the same minimum for limits of balanced
  blow-ups as the total number of vertices tends to infinity at fixed t.

## Relation to the Ramsey multiplicity problem

Even-Zohar and Linial, Section 4 of <https://arxiv.org/abs/1312.1205>,
identify Thomason's parity product of a complete graph and matchings on
four vertices with a binary quadratic Cayley graph. The bounds in
`TruthMines.RamseyMultiplicity` use one specific product per clique size.
Here we minimize over all spaces and forms at each size. In particular,
changing the rank or sign type within this family cannot give the decay
to zero conjectured by Rödl for the unrestricted ratio. See the introduction
and Section 2.1 of Even-Zohar and Feinstein, <https://arxiv.org/abs/2612.16697>.

These are restrictions on a construction for upper bounds. They give no
lower bound on the unrestricted Ramsey multiplicity constant. In particular,
restricting the labels to a quadric or changing individual edge probabilities
can leave this class.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset
variable {V : Type} [AddCommGroup V] [Fintype V]

/-- Mean quadratic sign under uniform sampling. -/
def bias (Q : Quadratic V) := ∑ x, uniform V x * Q.q x

theorem uniform_law (Q : Quadratic V) : Law Q (uniform V) (bias Q) := by
  refine ⟨?_, fun _ _ _ => rfl, rfl⟩
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- Probability that all edges on t vertices have the same colour, divided by
the random benchmark. All label assignments, including collisions, count. -/
noncomputable def quadraticRatio (Q : Quadratic V) (t : ℕ) : ℚ :=
  (∑ f : Fin t → V, (2:ℚ)^(t.choose 2) * monoCount (colour Q f) t) /
    (2 * Fintype.card (Fin t → V))

theorem quadraticRatio_eq (Q : Quadratic V) (t : ℕ) (ht : 2 ≤ t) :
    quadraticRatio Q t = (count Q 1 t (uniform V) + count Q (-1) t (uniform V))/2 := by
  have hc : (Fintype.card (Fin t → V) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [quadraticRatio, sampling_identity Q t t ht, sum_const, card_univ, nsmul_eq_mul,
    Nat.choose_self, Nat.cast_one, mul_one]
  field_simp

/-- The factor on t vertices is also the first-moment factor for every host order. -/
theorem quadratic_sampling (Q : Quadratic V) (t N : ℕ) (ht : 2 ≤ t) :
    ∑ f : Fin N → V, (2:ℚ)^(t.choose 2) * monoCount (colour Q f) t =
      Fintype.card (Fin N → V) * (2 * quadraticRatio Q t * N.choose t) := by
  rw [quadraticRatio_eq Q t ht, sampling_identity Q t N ht, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Indexed by the number n of vertices left after rooting a clique. -/
def optimum (n : ℕ) := ellipticSum n (bestExponent n) / 2

theorem optimum_random (n : ℕ) (hn : 3 ≤ n) : optimum n < 1 := by
  unfold optimum
  by_cases hu : n < 5
  · linarith [initial_small n hn hu]
  · linarith [best_small n (by omega)]

theorem quadratic_elliptic (Q : Quadratic V) (n m : ℕ) (hn : 1 ≤ n)
    (hg : bias Q = -d m) : quadraticRatio Q (n+1) = ellipticSum n m / 2 := by
  have H := uniform_law Q
  rw [hg] at H
  have hx := (neg_ne_zero.mpr (d_pos m).ne')
  rw [quadraticRatio_eq Q _ (by omega), H.root_count, H.root_count,
    H.red_count n hx, H.blue_count n (.inr rfl) hx]
  rfl

theorem quadratic_strict (Q : Quadratic V) (n : ℕ) (hn : 3 ≤ n)
    (hne : bias Q ≠ -d (bestExponent n)) : optimum n < quadraticRatio Q (n+1) := by
  have H := uniform_law Q
  rcases lt_or_ge (bias Q) 0 with hg|hg
  · obtain ⟨m, hm, he⟩ := H.negative_dyadic hg
    rw [quadratic_elliptic Q n m (by omega) he, optimum]
    apply div_lt_div_of_pos_right _ (by norm_num)
    apply elliptic_min n m hn hm (by rintro rfl; contradiction)
    rw [he] at H
    rw [← H.blue_count n (.inr rfl) (neg_ne_zero.mpr (d_pos m).ne')]
    exact negative_count_nonneg _ (marked_nonneg H.weight_nonneg (.inr rfl))
  · rw [quadraticRatio_eq Q _ (by omega)]
    linarith [H.nonnegative_bias n hn hg, optimum_random n hn]

/-- The bias is unique. No rigidity of the underlying labelling is required. -/
theorem quadratic_equality_iff (Q : Quadratic V) (n : ℕ) (hn : 3 ≤ n) :
    quadraticRatio Q (n+1) = optimum n ↔ bias Q = -d (bestExponent n) := by
  constructor
  · intro he
    exact of_not_not fun h => (quadratic_strict Q n hn h).ne he.symm
  · exact quadratic_elliptic Q n _ (by omega)

theorem quadratic_bound (Q : Quadratic V) (n : ℕ) (hn : 3 ≤ n) :
    optimum n ≤ quadraticRatio Q (n+1) := by
  by_cases h : bias Q = -d (bestExponent n)
  · exact ((quadratic_equality_iff Q n hn).mpr h).symm.le
  · exact (quadratic_strict Q n hn h).le

/-- All factors attainable in the uniform binary quadratic family at order t. -/
def quadraticFactors (t : ℕ) : Set ℚ :=
  {r | ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (Q : Quadratic W),
    quadraticRatio Q t = r}

theorem quadratic_minimum (n : ℕ) (hn : 3 ≤ n) :
    IsLeast (quadraticFactors (n+1)) (optimum n) := by
  constructor
  · have hm : 1 ≤ bestExponent n := by unfold bestExponent; split <;> omega
    obtain ⟨W, A, F, Q, _, H⟩ := exists_quad _ hm
    exact ⟨W, A, F, Q, (quadratic_equality_iff Q n hn).mpr H.bias⟩
  · rintro _ ⟨W, A, F, Q, rfl⟩
    exact quadratic_bound Q n hn

theorem quadratic_uniform_optimum :
    IsGreatest (optimum '' {n | 5 ≤ n}) (ratio 11) := by
  constructor
  · exact ⟨11, by decide, rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    change 5 ≤ n at hn
    by_cases h : n ≤ 6
    · rcases (show n = 5 ∨ n = 6 by omega) with rfl|rfl <;> decide +kernel
    · simp only [optimum, bestExponent, ite_eq_right h]
      exact ratio_le_peak n hn

/-- For every sufficiently large order the optimum lies in an interval
of width two billionths. -/
theorem optimum_large (n : ℕ) (hn : 63 ≤ n) :
    760438370/1000000000 < optimum n ∧ optimum n < 760438372/1000000000 := by
  have he : optimum n = ratio n := by
    simp only [optimum, bestExponent, ite_eq_right (show ¬ n ≤ 6 by omega)]
    rfl
  rw [he]
  refine ⟨?_, ratio_large n hn⟩
  have hr (m : ℕ) (hm : 32 ≤ m) :
      520876741/1000000000 + 2*(520876741/1000000000)*d m ≤ red m (-d m) := by
    induction m, hm using Nat.le_induction with
    | base => decide +kernel
    | succ m hm ih => exact red_propagate m m _ (by norm_num) (by omega) ih
  have hc : cost n * d n < 1/1000000000 := by
    have hu := d_mono (show 32 ≤ (n+1)/2 by omega)
    rw [show d 32 = 1/4294967296 by norm_num [d]] at hu
    linarith [cost_d n]
  have hb := blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) (d_pos n).le (by linarith)
  unfold ratio
  linarith [hr n (by omega), d_pos n]

theorem quadratic_large_obstruction (Q : Quadratic V) (n : ℕ) (hn : 63 ≤ n) :
    760438370/1000000000 < quadraticRatio Q (n+1) :=
  (optimum_large n hn).1.trans_le (quadratic_bound Q n (by omega))

end TruthMines.RamseyMultiplicity
