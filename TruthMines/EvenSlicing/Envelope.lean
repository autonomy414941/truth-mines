module

public import TruthMines.EvenSlicing.Pulse

/-!
# Compact envelopes for the transport dual
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

variable {d m : ℕ}

abbrev Disk (d : ℕ) := ↥(closedBall (0 : Space d) 1)

lemma disk_bound (x : Disk d) : ‖(x : Space d)‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using x.property

lemma disk_diam (x y : Disk d) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq]
  exact (dist_le_norm_add_norm ..).trans (by linarith [disk_bound x, disk_bound y])

lemma disk_nonempty (d : ℕ) : (univ : Set (Disk d)).Nonempty :=
  ⟨⟨0,mem_closedBall_self (by norm_num)⟩, mem_univ _⟩

/-- Subtracting the minimum of the second potential gives these bounds. -/
structure Envelope (d m : ℕ) where
  u : C(Disk d, ℝ)
  v : C(Disk d, ℝ)
  feasible : ∀ a b, u a - v b ≤ dist a b ^ (m+1)
  top : ∀ a, u a ≤ 2^(m+1)
  bot : ∀ b, 0 ≤ v b

namespace Envelope

variable (E : Envelope d m)

abbrev Label (d : ℕ) := Option (Disk d)

def left : Label d → ℝ
  | none => 0
  | some a => E.u a

def right : Label d → ℝ
  | none => 0
  | some a => E.v a

/-- The extra site is the exterior of the open ball of radius three. -/
def radius (x : Space d) : Label d → ℝ
  | none => max 0 (3-‖x‖)
  | some a => dist x a.val

lemma radius_nonneg (x : Space d) (i : Label d) : 0 ≤ radius x i := by
  cases i
  · exact le_max_left _ _
  · exact dist_nonneg

lemma radius_add (x y : Space d) (i : Label d) : radius y i ≤ radius x i + dist x y := by
  cases i with
  | none =>
    simp only [radius]
    rw [dist_eq_norm]
    have := norm_sub_norm_le x y
    exact max_le (by positivity) (by linarith [le_max_right (0:ℝ) (3-‖x‖)])
  | some a =>
    simp only [radius]
    linarith [dist_triangle_left y a.val x]

lemma compatible (x : Space d) (i k : Label d) :
    E.left i - E.right k ≤ (radius x i + radius x k)^(m+1) := by
  have hn := pow_nonneg (add_nonneg (radius_nonneg x i) (radius_nonneg x k)) (m+1)
  cases i with
  | none =>
    cases k with
    | none => exact (sub_self (0:ℝ)).le.trans hn
    | some b => exact (sub_nonpos.mpr (E.bot b)).trans hn
  | some a =>
    cases k with
    | none =>
      simpa only [left, right, sub_zero, radius] using
        (E.top a).trans (pow_le_pow_left₀ (by norm_num)
          (show 2 ≤ dist x a.val + max 0 (3-‖x‖) by
            rw [dist_eq_norm]
            linarith [disk_bound a, norm_sub_norm_le x a.val, le_max_right (0:ℝ) (3-‖x‖)])
          (m+1))
    | some b =>
      exact (E.feasible a b).trans
        (pow_le_pow_left₀ dist_nonneg (dist_triangle_left a.val b.val x) _)

def fee (m : ℕ) (x : Space d) (i : Label d) := (4 * radius x i)^(m+1)

def lower (x : Space d) (i : Label d) := E.left i - fee m x i
def upper (x : Space d) (i : Label d) := E.right i + fee m x i

private lemma maximum {f : Label d → ℝ} (hf : Continuous (fun i : Disk d => f (some i))) :
    ∃ i, ∀ k, f k ≤ f i := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn (disk_nonempty d) hf.continuousOn
  have h (b : Disk d) : f (some b) ≤ f (some a) := ha (mem_univ b)
  rcases le_total (f none) (f (some a)) with h0 | h0
  · exact ⟨some a, fun | none => h0 | some b => h b⟩
  · exact ⟨none, fun | none => le_rfl | some b => (h b).trans h0⟩

lemma lower_exists (x : Space d) : ∃ i, ∀ k, E.lower x k ≤ E.lower x i := by
  apply maximum
  simp only [lower, left, fee, radius]
  fun_prop

lemma upper_exists (x : Space d) : ∃ i, ∀ k, E.upper x i ≤ E.upper x k := by
  obtain ⟨i,hi⟩ := maximum (f := fun i => -E.upper x i) (by
    simp only [upper, right, fee, radius]
    fun_prop)
  exact ⟨i, fun k => neg_le_neg_iff.mp (hi k)⟩

def lo (x : Space d) := (E.lower_exists x).choose
def hi (x : Space d) := (E.upper_exists x).choose
def L (x : Space d) := E.lower x (E.lo x)
def U (x : Space d) := E.upper x (E.hi x)

lemma le_L (x : Space d) (i : Label d) : E.lower x i ≤ E.L x :=
  (E.lower_exists x).choose_spec i

lemma U_le (x : Space d) (i : Label d) : E.U x ≤ E.upper x i :=
  (E.upper_exists x).choose_spec i

def gap (x : Space d) := E.U x - E.L x
def midpoint (x : Space d) := (E.U x + E.L x) / 2

end Envelope

end TruthMines.EvenSlicing
