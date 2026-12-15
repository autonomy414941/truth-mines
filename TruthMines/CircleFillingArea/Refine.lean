module

public import TruthMines.CircleFillingArea.SquareChain
public import TruthMines.CircleFillingArea.Gluing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Refinement of straight edges

Uniform subdivision defines an additive operation on chains. Refining each
short straight edge further changes the chain by a fan. The resulting number
of quadrangles grows at most linearly in the final number of subedges.
-/

@[expose] public noncomputable section

open Finset Set

namespace TruthMines.CircleFillingArea.Rectangles

open Grid

variable {X : Type*}

def samples (c : ℝ → X) (n : ℕ) : Chain X := path (fun i ↦ c (coord n i)) n

lemma samples_apply (c : ℝ → X) (n : ℕ) (W : X → X → ℝ) :
    samples c n W = action (fun x y ↦ edge x y W) c n := by
  simp only [samples, path, Finset.sum_apply, action]

lemma samples_reverse (c : ℝ → X) (n : ℕ) :
    samples (fun t ↦ c (1 - t)) n = -samples c n := by
  ext W
  rw [Pi.neg_apply, samples_apply, samples_apply]
  exact action_reverse (fun p q ↦ by rw [edge_rev p q]; rfl) _ _

lemma samples_arcs (c : ℝ → X) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range m, samples (arc c m i) n = samples c (m * n) := by
  ext W
  rw [Finset.sum_apply, samples_apply, ← sum_arc_action _ _ _ _ hn,
    Fin.sum_univ_eq_sum_range (fun i ↦ action (fun x y ↦ edge x y W) (arc c m i) n)]
  simp_rw [samples_apply]

lemma samples_constant (x : X) (n : ℕ) : samples (fun _ ↦ x) n = 0 := by
  simp [samples, path, edge_self]

lemma short_refinement [PseudoMetricSpace X] {m n : ℕ} {δ : ℝ} (c : ℝ → X) (hn : 0 < n)
    (h : ∀ i < m, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      dist (arc c m i t) (arc c m i u) ≤ δ) :
    Fills δ (samples c (m*n) - samples c m) ((m*n : ℕ) * δ ^ 2) := by
  have hs (i : ℕ) (hi : i ∈ range m) : Fills δ
      (samples (arc c m i) n - edge (c (coord m i)) (c (coord m (i+1)))) (n * δ ^ 2) := by
    have hu := h i (mem_range.mp hi)
    have ht := Fills.fan (fun j ↦ arc c m i (coord n j)) n
      (fun j hj ↦ hu _ (coord_mem (Nat.zero_le n)) _ (coord_mem hj))
      (fun j hj ↦ hu _ (coord_mem hj.le) _ (coord_mem (Nat.succ_le_of_lt hj)))
    have h₀ : arc c m i 0 = c (coord m i) := by simp [arc, coord]
    have h₁ : arc c m i 1 = c (coord m (i+1)) := by simp [arc, coord]
    rw [coord_self hn, coord_zero, h₀, h₁] at ht
    exact ht
  have ht := Fills.sum _ _ _ hs
  rw [sum_sub_distrib, samples_arcs _ _ hn, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
    ← Nat.cast_mul] at ht
  exact ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (a b : E) (t : ℝ) : E := a + t • (b - a)

lemma line_add (a v : E) : line a (a + v) = fun t ↦ a + t • v := by
  ext1 t
  simp only [line, add_sub_cancel_left]

lemma line_dist (a b : E) (s t : ℝ) :
    dist (line a b s) (line a b t) = |s - t| * ‖b - a‖ := by
  rw [dist_eq_norm]
  unfold line
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]

def segment (n : ℕ) (a b : E) : Chain E := samples (line a b) n

lemma segment_rev (n : ℕ) (a b : E) : segment n a b = -segment n b a := by
  have he : line a b = fun t ↦ line b a (1 - t) := by ext1 t; unfold line; module
  unfold segment
  rw [he, samples_reverse]

lemma segment_self (n : ℕ) (a : E) : segment n a a = 0 := by
  have h : line a a = fun _ ↦ a := by ext1 t; simp [line]
  rw [segment, h, samples_constant]

def refineChain (n : ℕ) : Chain E →+ Chain E where
  toFun z W := z (fun a b ↦ segment n a b W / 2)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma refine_edge (n : ℕ) (a b : E) : refineChain n (edge a b) = segment n a b := by
  ext W
  change segment n a b W / 2 - segment n b a W / 2 = segment n a b W
  rw [segment_rev n b a, Pi.neg_apply]
  ring

lemma segment_refine (a b : E) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ : ℝ}
    (hd : ‖b - a‖ ≤ m * δ) :
    Fills δ (segment (m*n) a b - segment m a b) ((m*n : ℕ) * δ ^ 2) := by
  refine short_refinement _ hn fun i _ s hs t ht ↦ ?_
  unfold arc
  rw [line_dist, ← sub_div, add_sub_add_left_eq_sub, abs_div, Nat.abs_cast, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm δ]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
    ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)).trans hd

lemma segment_mid (x u : E) {n : ℕ} (hn : 0 < n) :
    segment n x (x + u) + segment n (x + u) (x + u + u) = segment (2*n) x (x + u + u) := by
  have he (i : ℕ) : arc (line x (x + u + u)) 2 i =
      line (x + (i : ℝ) • u) (x + (i : ℝ) • u + u) := by
    ext1 t
    unfold arc line
    norm_num
    module
  have h := samples_arcs (line x (x + u + u)) 2 hn
  rw [sum_range_succ, sum_range_one, he, he] at h
  simpa [segment] using h

end TruthMines.CircleFillingArea.Rectangles
