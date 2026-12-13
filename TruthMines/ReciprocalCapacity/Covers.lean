module

public import TruthMines.ReciprocalCapacity.Criterion
public import TruthMines.ReciprocalCapacity.Dyadic

/-!
# Countable covers of small total volume and finite mean depth

A cover element of depth n is a ball of radius 3 · 2⁻ⁿ. Its volume
budget is 2⁻ⁿᵈ. The mass still uncovered after depth j is the tail of
the least covering depth. Only its sum, the first moment, is required
to be finite.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ σ : Measure X} {d : ℕ} {c C : ℝ≥0∞}

/-- Points still uncovered after using all balls of depth at most j. -/
def missed (u : Set (X × ℕ)) (j : ℕ) : Set X :=
  {x | ∀ p ∈ u, p.2 ≤ j → 3 * radius p.2 ≤ dist x p.1}

/-- Arbitrarily small total volume budget with finite expected covering depth. -/
def Coverable (d : ℕ) (μ : Measure X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : Set (X × ℕ), u.Countable ∧
    (∑' p : u, ENNReal.ofReal (radius p.val.2) ^ d) < ε ∧
    (∑' j, μ (missed u j)) < ∞

lemma radius_anti : Antitone radius := by
  intro i j h
  unfold radius
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) h)

private lemma compare_depth {n m : ℕ} (h : radius n ≤ 3 / 2 * radius m) : m ≤ n := by
  by_contra! hlt
  have hr := radius_anti (Nat.succ_le_of_lt hlt)
  have he : radius (n + 1) = radius n / 2 := by
    simp [radius, pow_succ, div_eq_mul_inv, mul_comm]
  linarith [radius_pos n]

omit [SecondCountableTopology X] [BorelSpace X] in
private lemma small_bound (h : Regular d σ c C) (x : X) (n : ℕ) :
    c * ENNReal.ofReal (radius n)^d ≤ σ (ball x (radius n)) := by
  have hs : c ≤ factor d n * σ (ball x (radius n)) :=
    le_trans le_self_add (h.lower x n)
  apply le_trans (mul_le_mul_left hs _)
  rw [mul_right_comm, factor_radius, one_mul]

omit [SecondCountableTopology X] [BorelSpace X] in
private lemma large_bound (h : Regular d σ c C) (x : X) (n : ℕ) :
    σ (ball x (4 * radius n)) ≤ C * ENNReal.ofReal (radius n)^d := by
  apply le_trans _ (mul_le_mul_left (h.upper x n) _)
  rw [mul_right_comm, factor_radius, one_mul]

theorem coverable_of_capacity (h : Regular d σ c C) (hc : Capacity μ σ) :
    Coverable d μ := by
  intro ε hε
  obtain ⟨F, _, hF, hk⟩ := hc (c * ε) (ENNReal.mul_pos h.pos.ne' hε.ne')
  let B (p : X × ℕ) := ball p.1 (radius p.2)
  let t := {p : X × ℕ | B p ⊆ Fᶜ}
  obtain ⟨u, hu, hd, he⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B t (fun p => radius p.2) (3/2) (by norm_num) (fun _ _ => (radius_pos _).le) 1
    (fun _ _ => radius_le_one _) (fun p _ => ⟨p.1, mem_ball_self (radius_pos _)⟩)
  have hcount := hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun p _ => ⟨p.1, mem_ball_self (radius_pos _)⟩)
  refine ⟨u, hcount, ?_, ?_⟩
  · have hs : c * (∑' p : u, ENNReal.ofReal (radius p.val.2)^d) ≤ σ Fᶜ := by
      rw [← ENNReal.tsum_mul_left]
      calc
        _ ≤ ∑' p : u, σ (B p) := ENNReal.tsum_le_tsum (fun _ => small_bound h _ _)
        _ ≤ _ := by
          rw [← measure_biUnion hcount hd (fun _ _ => measurableSet_ball)]
          exact measure_mono (iUnion₂_subset fun _ hp => hu hp)
    by_contra! hle
    exact hF.not_ge ((mul_le_mul_right hle c).trans hs)
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => measure_mono ?_) hk
    intro x hx
    by_contra hn
    have hm : (x,n) ∈ t := by
      intro y hy hy'
      exact hn (mem_thickening_iff.mpr ⟨y,hy',by rw [dist_comm]; exact hy⟩)
    obtain ⟨p, hp, hi, hle⟩ := he (x,n) hm
    have hl := hx p hp (compare_depth hle)
    have hh : dist x p.1 < radius n + radius p.2 :=
      dist_lt_add_of_nonempty_ball_inter_ball hi
    change radius n ≤ 3 / 2 * radius p.2 at hle
    linarith [radius_pos p.2]

omit [SecondCountableTopology X] [BorelSpace X] in
theorem capacity_of_coverable (h : Regular d σ c C) (hc : Coverable d μ) :
    Capacity μ σ := by
  intro ε hε
  have ht := (ENNReal.add_lt_top.mpr ⟨h.finite, ENNReal.one_lt_top⟩).ne
  obtain ⟨u, hu, hsum, htail⟩ := hc (ε / (C + 1)) (ENNReal.div_pos hε.ne' ht)
  let G := ⋃ p ∈ u, ball p.1 (4 * radius p.2)
  have hopen : IsOpen G := isOpen_biUnion (fun _ _ => isOpen_ball)
  refine ⟨Gᶜ, hopen.isClosed_compl, ?_, ?_⟩
  · rw [compl_compl]
    apply lt_of_le_of_lt _ ((ENNReal.lt_div_iff_mul_lt (Or.inl (by simp))
      (Or.inl ht)).mp hsum)
    rw [mul_comm _ (C + 1), ← ENNReal.tsum_mul_left]
    exact (measure_biUnion_le σ hu _).trans <| ENNReal.tsum_le_tsum fun p =>
      (large_bound h p.val.1 p.val.2).trans (mul_le_mul_left le_self_add _)
  · apply lt_of_le_of_lt _ htail
    refine ENNReal.tsum_le_tsum fun n => measure_mono ?_
    intro x hx p hp hle
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    by_contra! hbad
    apply hy
    refine mem_iUnion₂.mpr ⟨p, hp, ?_⟩
    rw [mem_ball]
    linarith [dist_triangle y x p.1, radius_anti hle, dist_comm x y]

theorem capacity_iff_coverable (h : Regular d σ c C) : Capacity μ σ ↔ Coverable d μ :=
  ⟨coverable_of_capacity h, capacity_of_coverable h⟩

end TruthMines.ReciprocalCapacity
