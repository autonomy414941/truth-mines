module

public import Mathlib.Analysis.Normed.Module.Convex
public import TruthMines.Core.Probability.StatMech.RandomCurves.Tightness

/-!
# Polygonal curves

`polygon p m` is the curve which runs with constant speed on each edge through the points
`p 0, p 1, …, p m`.

* `Crosses.exists_indices`: the crossings of an annulus by a polygonal curve with short edges are
  crossings by separate segments of the sequence of its vertices.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open unitInterval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ → F} {m : ℕ} {δ : ℝ}

/-- The polygonal curve with the vertices `p 0, p 1, …, p m`. -/
noncomputable def polygon (p : ℕ → F) (m : ℕ) : C(I, F) where
  toFun t := p 0 + ∑ i ∈ Finset.range m, max 0 (min 1 ((m : ℝ) * t - i)) • (p (i + 1) - p i)
  continuous_toFun := by fun_prop

theorem polygon_apply {t : I} {j : ℕ} {θ : ℝ} (hj : j < m) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ht : (m : ℝ) * t = j + θ) : polygon p m t = p j + θ • (p (j + 1) - p j) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = j + (n + 1) := ⟨m - j - 1, by omega⟩
  change p 0 + ∑ i ∈ Finset.range (j + (n + 1)), _ = _
  rw [ht, Finset.sum_range_add, Finset.sum_range_succ']
  have h₁ : ∑ i ∈ Finset.range j, max 0 (min 1 ((j : ℝ) + θ - i)) • (p (i + 1) - p i) =
      p j - p 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  have h₂ : ∑ i ∈ Finset.range n, max 0 (min 1 ((j : ℝ) + θ - (j + (i + 1) : ℕ))) •
      (p (j + (i + 1) + 1) - p (j + (i + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    push_cast
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]
  rw [h₁, h₂, add_zero, add_sub_cancel_left, min_eq_right hθ', max_eq_right hθ]
  abel

/-- The point of a polygonal curve at a given time lies on the edge which starts at the vertex with
the index `⌊m t⌋`. -/
theorem polygon_mem_segment (p : ℕ → F) (m : ℕ) (t : I) :
    (⌊(m : ℝ) * t⌋₊ < m ∧ polygon p m t ∈ segment ℝ (p ⌊(m : ℝ) * t⌋₊) (p (⌊(m : ℝ) * t⌋₊ + 1))) ∨
      ⌊(m : ℝ) * t⌋₊ = m ∧ polygon p m t = p m := by
  have h₀ : 0 ≤ (m : ℝ) * t := mul_nonneg m.cast_nonneg t.2.1
  have h₁ : (m : ℝ) * t ≤ m := mul_le_of_le_one_right m.cast_nonneg t.2.2
  have h₂ := Nat.floor_le h₀
  have h₃ := (Nat.lt_floor_add_one ((m : ℝ) * t)).le
  rcases h₁.eq_or_lt with h | h
  · refine .inr ⟨by rw [h, Nat.floor_natCast], ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [polygon]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [polygon_apply (j := n) (θ := 1) n.lt_succ_self zero_le_one le_rfl
        (h.trans (by push_cast; ring)), one_smul, add_sub_cancel]
  · have hlt : ⌊(m : ℝ) * t⌋₊ < m := (Nat.floor_lt h₀).2 h
    refine .inl ⟨hlt, ?_⟩
    rw [segment_eq_image', polygon_apply hlt (θ := (m : ℝ) * t - ⌊(m : ℝ) * t⌋₊)
      (by linarith) (by linarith) (by ring)]
    exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

theorem polygon_mem {s : Set F} (hs : Convex ℝ s) (h : ∀ i ≤ m, p i ∈ s) (t : I) :
    polygon p m t ∈ s := by
  rcases polygon_mem_segment p m t with ⟨hlt, h'⟩ | ⟨-, h'⟩
  · exact hs.segment_subset (h _ hlt.le) (h _ hlt) h'
  · exact h' ▸ h m le_rfl

theorem dist_polygon_le (hδ : 0 ≤ δ) (h : ∀ i < m, dist (p i) (p (i + 1)) ≤ δ) (t : I) :
    dist (polygon p m t) (p ⌊(m : ℝ) * t⌋₊) ≤ δ := by
  rcases polygon_mem_segment p m t with ⟨hlt, h'⟩ | ⟨h₁, h'⟩
  · exact (convex_closedBall (p ⌊(m : ℝ) * t⌋₊) δ).segment_subset
      (Metric.mem_closedBall_self hδ) (by simpa [dist_comm] using h _ hlt) h'
  · rw [h', h₁, dist_self]
    exact hδ

/-- If a polygonal curve with edges of length at most `δ` crosses an annulus `k` times, then `k`
separate segments of the sequence of its vertices cross the annulus which is smaller by `δ` on both
sides. -/
theorem Crosses.exists_indices {x : F} {r R : ℝ} {k : ℕ} (h : Crosses (polygon p m) x r R k)
    (hδ : 0 ≤ δ) (hp : ∀ i < m, dist (p i) (p (i + 1)) ≤ δ) :
    ∃ a b : Fin k → ℕ, (∀ i, a i ≤ b i) ∧ (∀ i, b i ≤ m) ∧ (∀ i j, i < j → b i ≤ a j) ∧
      ∀ i, dist (p (a i)) x ≤ r + δ ∧ R - δ ≤ dist (p (b i)) x ∨
        dist (p (b i)) x ≤ r + δ ∧ R - δ ≤ dist (p (a i)) x := by
  obtain ⟨s, t, hst, hts, h⟩ := h
  have hmono {u v : I} (huv : u ≤ v) : ⌊(m : ℝ) * u⌋₊ ≤ ⌊(m : ℝ) * v⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left huv m.cast_nonneg)
  have h₁ (u : I) : dist (p ⌊(m : ℝ) * u⌋₊) x ≤ dist (polygon p m u) x + δ := by
    linarith [dist_triangle_left (p ⌊(m : ℝ) * u⌋₊) x (polygon p m u), dist_polygon_le hδ hp u]
  have h₂ (u : I) : dist (polygon p m u) x - δ ≤ dist (p ⌊(m : ℝ) * u⌋₊) x := by
    linarith [dist_triangle (polygon p m u) (p ⌊(m : ℝ) * u⌋₊) x, dist_polygon_le hδ hp u]
  refine ⟨fun i ↦ ⌊(m : ℝ) * s i⌋₊, fun i ↦ ⌊(m : ℝ) * t i⌋₊, fun i ↦ hmono (hst i), fun i ↦ ?_,
    fun i j hij ↦ hmono (hts i j hij), fun i ↦ (h i).imp ?_ ?_⟩
  · exact Nat.floor_le_of_le (mul_le_of_le_one_right m.cast_nonneg (t i).2.2)
  · rintro ⟨h, h'⟩
    exact ⟨by linarith [h₁ (s i)], by linarith [h₂ (t i)]⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith [h₁ (t i)], by linarith [h₂ (s i)]⟩

end TruthMines.Core.Probability.StatMech
