module

public import TruthMines.Results.IndependentBases.Intersection

/-!
# Approximants in a completion

For a common target, the two systems give one sequence accurate
to every exponential order, with a fixed linear height bound.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A B E : Type} [Field K] [NumberField K] [Sampling] [Fintype A] [Fintype B]
  [NormedField E] {σ : K →+* E} {z : E}
  {x : A → ℕ → K} {y : B → ℕ → K} {u t : ℕ → ℕ → K}
  {v w : Place K} {p q : ℝ × ℝ} {a : ℕ → K}

/-- Arbitrarily precise approximations with a varying outer index. -/
def approximates (σ : K →+* E) (z : E) (u : ℕ → ℕ → K) :=
  ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ n in along, ‖σ (u j n) - z‖ ≤ scale r n

/-- All precisions with one moderate sequence. -/
def allOrders (σ : K →+* E) (z : E) (a : ℕ → K) :=
  Moderate a ∧ ∀ r : ℝ, ∀ᶠ n in along, ‖σ (a n) - z‖ ≤ scale r n

private theorem close_sub {r : ℝ} (hv : ∀ a, v.abv a = ‖σ a‖)
    {x y : ℕ → K} (hm : Moderate x) (hm' : Moderate y)
    (hx : ∀ᶠ n in along, ‖σ (x n) - z‖ ≤ scale (r-2) n)
    (hy : ∀ᶠ n in along, ‖σ (y n) - z‖ ≤ scale (r-2) n) :
    x - y ∈ slower v r := by
  have ht : Tiny v (-(r-1)) (x-y) := by
    filter_upwards [hx,hy,(absorb (show r-2 < r-1 by linarith) 2).filter_mono along_le]
      with n h₁ h₂ h₃
    rw [Pi.sub_apply,hv,map_sub,neg_mul,neg_neg]
    rw [two_mul] at h₃
    rw [norm_sub_rev] at h₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (h₃.trans' (add_le_add h₁ h₂))
  refine ⟨moderate_sub hm hm',fun hn => ?_⟩
  have h := rate_le_of_tiny (moderate_sub hm hm') ht hn
  linarith

theorem limit_point (hv : ∀ a, v.abv a = ‖σ a‖)
    (ha : approximates σ z u) (hs : stabilizes v u) :
    ∃ a, allOrders σ z a := by
  obtain ⟨a,hm,hs⟩ := hs
  refine ⟨a,hm,fun r => ?_⟩
  obtain ⟨j,hj,hj'⟩ := ((ha (r-1)).and (hs (r-1))).exists
  filter_upwards [hj,tiny_of_below hj',(absorb (show r-1 < r by linarith) 2).filter_mono along_le]
    with n h₁ h₂ h₃
  rw [Pi.sub_apply,hv,map_sub,neg_mul,neg_neg,norm_sub_rev] at h₂
  rw [two_mul] at h₃
  exact (norm_sub_le_norm_sub_add_norm_sub _ (σ (u j n)) _).trans ((add_le_add h₂ h₁).trans h₃)

theorem common_point (hv : ∀ a, v.abv a = ‖σ a‖) (h : transverse p q)
    (hx : ∀ i, Moderate (x i)) (hy : ∀ i, Moderate (y i))
    (hu : uses v w p x u) (ht : uses v w q y t)
    (ha : approximates σ z u) (hb : approximates σ z t) :
    ∃ a, allOrders σ z a := by
  apply limit_point hv ha
  refine common_limit h hx hy hu ht ?_ ?_
  · intro r
    filter_upwards [ha (r-2)] with j hj
    filter_upwards [ha (r-2)] with k hk
    exact close_sub hv (hu.moderate hx j) (hu.moderate hx k) hj hk
  · intro r
    filter_upwards [ha (r-2),hb (r-2)] with j hj hk
    exact close_sub hv (hu.moderate hx j) (ht.moderate hy j) hj hk

omit [NumberField K] in
theorem approximates_of_bound {c : ℝ} (hc : 0 < c)
    (h : ∀ j, ∀ᶠ n in along, ‖σ (u j n) - z‖ ≤ scale (-(j*c)) n) :
    approximates σ z u := by
  intro r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-r / c))]
    with j hj
  have h' := (div_le_iff₀ hc).mp hj
  exact (h j).mono fun n hn => hn.trans (scale_mono (by linarith) n)

end TruthMines.IndependentBases
