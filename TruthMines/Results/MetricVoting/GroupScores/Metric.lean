module

public import TruthMines.Results.MetricVoting.GroupScores.Equilibrium
public import TruthMines.Results.MetricVoting.GroupScores.Potential
import TruthMines.Results.MetricVoting.GroupScores.Layers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From ballot inequalities to metric distortion

For voter v use a shift of twice the distance to the benchmark. The names
whose excess cost exceeds a threshold are a final part of the ordinal ballot,
so the increments of the potential over their mass telescope. No assumption
of strict distances, or of positive benchmark cost, is used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {C V : Type} [Fintype C]

/-- At threshold u, keep the names whose cost to this voter exceeds that
of the benchmark by more than u. -/
private def high (x : C → ℝ) (u : ℝ) : Finset C :=
  univ.filter fun i => u < x i

private theorem pulse_sum (p x : C → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ i, p i * pulse (x i) u = mass p (high x u) := by
  simp [mass, high, sum_filter, pulse, hu]

private theorem shifted_sum (h x : C → ℝ) {D u : ℝ} (hu : 0 ≤ u) (hd : D ≤ u) :
    ∑ i, h i * (pulse (x i + D) u - pulse D u) = mass h (high x (u-D)) := by
  simp [mass, high, sum_filter, pulse, hu, hd.not_gt, sub_lt_iff_lt_add]

private theorem shifted_zero (h x : C → ℝ) (hx : ∀ i, 0 ≤ x i) {D u : ℝ} (hu : 0 ≤ u)
    (hd : u < D) : ∑ i, h i * (pulse (x i + D) u - pulse D u) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have hi := hd.trans_le (le_add_of_nonneg_left (hx i))
  simp [pulse, hu, hd, hi]

private theorem high_initial {P : C → ℕ} {x : C → ℝ}
    (hx : ∀ i j, P i ≤ P j → x i ≤ x j) (u : ℝ) : Initial P (high x u) := by
  intro i hi j hij
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 (hx i j hij.le)⟩

private theorem high_left (p : Lottery C) {P : C → ℕ} {x : C → ℝ} {S : Finset C}
    (hx : ∀ i j, P i ≤ P j → x i ≤ x j) {u : ℝ} (hs : ∀ i ∈ S, x i ≤ u) :
    mass p.prob (high x u) ≤ left p.prob P S := by
  apply mass_mono p.nonneg
  intro j hj
  exact mem_below.mpr fun i hi =>
    lt_of_not_ge (fun h => (mem_filter.mp hj).2.not_ge ((hx j i h).trans (hs _ hi)))

private theorem high_right (p : Lottery C) {P : C → ℕ} {x : C → ℝ} {S : Finset C}
    (hx : ∀ i j, P i ≤ P j → x i ≤ x j) {u : ℝ} (hs : ∀ i ∉ S, u < x i) :
    right p.prob P S ≤ mass p.prob (high x u) := by
  have hh : (high x u)ᶜ ⊆ above P S := by
    intro j hj
    refine mem_above.mpr fun i hi => lt_of_not_ge fun h => ?_
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, (hs i hi).trans_le (hx i j h)⟩)
  have he := mass_mono p.nonneg hh
  rw [mass_compl] at he
  unfold right
  linarith

variable [Fintype V] {P : V → C → ℕ} {p : Lottery C} {a : C}
  {δ : V → ℝ} {f : Tables}

private def increment (f : Tables) (p : Lottery C) (P : V → C → ℕ)
    (δ : V → ℝ) (v : V) (i : C) : ℝ :=
  inc (f.potential (δ v)) (rank p.prob (P v) i) (p.prob i)

private theorem ballot_layer (hf : f.Checks) (hp : Valid P) (hd : Adjustment f (reference p P a) δ)
    {S : Finset C} (ha : a ∈ S) (v : V) (x : C → ℝ) (D u : ℝ)
    (hx : ∀ i j, P v i ≤ P v j → x i ≤ x j) (hx0 : ∀ i, 0 ≤ x i) (hu : 0 ≤ u)
    (hlo : ∀ i ∈ S, x i ≤ u) (hhi : ∀ i ∉ S, u-D < x i) (hxa : x a = 0) :
    layer f.L D p.prob x (increment f p P δ v) u ≤ f.charge p P a δ S v := by
  let W := f.potential (δ v)
  have hW : Monotone W := potential_mono hf (hd.low v)
  have harea (t : ℝ) : mass (increment f p P δ v) (high x t) =
      W (mass p.prob (high x t)) - W 0 :=
    initial_value (hp v).1 W p.prob (high_initial hx t)
  have hleft := high_left p hx hlo
  have hl := hW hleft
  unfold layer
  rw [pulse_sum p.prob x hu, pulse_sum _ x hu, harea]
  rcases lt_or_ge u D with h | h
  · rw [shifted_zero _ _ hx0 hu h, show pulse D u = 1 by simp [pulse, hu, h]]
    have h0 : 0 ≤ W 0 := by
      unfold W Tables.potential
      rw [hf.metric.W0, zero_add]
      exact mul_nonneg (hd.low v) (le_max_right _ _)
    have hh := charge_first hf hp hd ha v
    dsimp only [W] at *
    linarith only [hleft, hl, h0, hh]
  · rw [shifted_sum _ _ hu h, harea, show pulse D u = 0 by simp [pulse, h.not_gt]]
    have hr := high_right p hx hhi
    have ha' : mass p.prob (high x (u-D)) ≤ reference p P a v := by
      rw [reference, ← left_singleton]
      exact high_left p hx (by simpa [hxa] using sub_nonneg.mpr h)
    have hh := charge_second hf hp hd v (hr.trans ha')
    have hz := hW hr
    dsimp only [W] at *
    linarith only [hleft, hl, hz, hh]

private theorem compare_cost (hf : f.Checks) (hp : Valid P)
    (he : ∀ S : Finset C, S.Nonempty → ∑ v, f.score p.prob (P v) S ≤ 0)
    (a : C) (d : PseudoMetricSpace (V ⊕ C))
    (hcons : ∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) :
    ∑ i, p.prob i * (∑ v, d.dist (.inl v) (.inr i)) ≤
      (1+2*f.L) * ∑ v, d.dist (.inl v) (.inr a) := by
  let _ : PseudoMetricSpace (V ⊕ C) := d
  let c (v : V) (i : C) := d.dist (.inl v) (.inr i)
  let ρ (i : C) := d.dist (.inr a) (.inr i)
  let x (v : V) (i : C) := max (c v i - c v a) 0
  let D (v : V) := 2*c v a
  have hc (v : V) (i : C) : 0 ≤ c v i := dist_nonneg
  have hd0 (v : V) : 0 ≤ D v := mul_nonneg (by norm_num) (hc v a)
  have hx0 (v : V) (i : C) : 0 ≤ x v i := le_max_right _ _
  have hx (v : V) (i j : C) (h : P v i ≤ P v j) : x v i ≤ x v j := by
    rcases h.eq_or_lt with h | h
    · rw [(hp v).1 h]
    · exact max_le_max_right _ (sub_le_sub_right (hcons v i j h) _)
  have hlow (v : V) (i : C) : c v i ≤ c v a + ρ i :=
    d.dist_triangle (.inl v) (.inr a) (.inr i)
  have hhigh (v : V) (i : C) : ρ i ≤ c v a + c v i := by
    have h := d.dist_triangle (.inr a) (.inl v) (.inr i)
    rw [d.dist_comm (.inr a) (.inl v)] at h
    exact h
  obtain ⟨δ, hd⟩ := exists_adjustment hf (reference p P a)
    (fun v => rank_nonneg p (P v) a) (fun v => rank_le p (P v) a) (anchor_sum hf p he a)
  have layers (u : ℝ) (hu : 0 ≤ u) :
      ∑ v, layer f.L (D v) p.prob (x v) (increment f p P δ v) u ≤ 0 := by
    let S := univ.filter fun i => ρ i ≤ u
    have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _, by simpa [ρ, d.dist_self] using hu⟩
    refine le_trans (sum_le_sum ?_) (charge_sum hf hd (he S ⟨a, ha⟩))
    intro v _
    refine ballot_layer hf hp hd ha v (x v) (D v) u (hx v) (hx0 v) hu ?_ ?_ ?_
    · intro i hi
      have hh : ρ i ≤ u := (mem_filter.mp hi).2
      exact max_le (by linarith only [hlow v i, hh]) hu
    · intro i hi
      have hh : u < ρ i := lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact lt_of_lt_of_le (show u - 2*c v a < c v i - c v a by
        linarith only [hh, hhigh v i]) (le_max_left _ _)
    · simp [x]
  have hi := integrate_layers f.L D p.prob x (increment f p P δ) hd0 hx0 layers
  have hv (v : V) : (∑ i, p.prob i * c v i) - (1+2*f.L)*c v a ≤
      (∑ i, p.prob i * x v i) - f.L * D v := by
    have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (le_max_left (c v i - c v a) 0) (p.nonneg i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul] at h
    unfold x D
    linarith only [h]
  have ht := (sum_le_sum (s := univ) fun v _ => hv v).trans hi
  rw [sum_sub_distrib, ← mul_sum, sub_nonpos, sum_comm] at ht
  simp only [mul_sum]
  simpa only [mul_sum, c] using ht

theorem universal_of_checks (hf : f.Checks)
    (fp : ∀ C : Type, ∀ [Fintype C], CubeFP C) : Universal (1+2*f.L) := by
  intro C V _ _ _ _ P hp
  obtain ⟨p, he⟩ := exists_equilibrium (fp C) hf hp
  exact ⟨p, fun d h a => compare_cost hf hp he a d h⟩

end TruthMines.MetricVoting.GroupScores
