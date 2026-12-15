module

public import TruthMines.CircleFillingArea.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An area bound from a calibration on a chain of squares

Each side of each square is parametrized with the induced orientation.
The boundary is prescribed by matching paths, with the opposite orientation
on the prescribed arcs. No disk topology or injectivity of a chart map is needed.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TruthMines.CircleFillingArea

namespace Grid

variable {X : Type*}

lemma coord_mem {n i : ℕ} (hi : i ≤ n) : coord n i ∈ Icc 0 1 := by
  by_cases hn : n = 0
  · simp [hn, coord]
  refine ⟨by unfold coord; positivity, ?_⟩
  rw [coord, div_le_iff₀ (by positivity : 0 < (n : ℝ)), one_mul]
  exact_mod_cast hi

lemma action_congr {f g : ℝ → X} (W : X → X → ℝ) (n : ℕ) (h : EqOn f g (Icc 0 1)) :
    action W f n = action W g n := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [h (coord_mem hi'.le), h (coord_mem (Nat.succ_le_of_lt hi'))]

private lemma coord_sub {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    coord n (n - i) = 1 - coord n i := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [coord, Nat.cast_sub hi, sub_div, div_self hn'.ne', coord]

lemma action_reverse {W : X → X → ℝ} (hW : ∀ p q, W p q = -W q p)
    (f : ℝ → X) (n : ℕ) : action W (fun t ↦ f (1 - t)) n = -action W f n := by
  unfold action
  rw [← Finset.sum_range_reflect (fun j ↦ W (f (coord n j)) (f (coord n (j+1)))) n,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hn : 0 < n := by omega
  rw [show n - 1 - i + 1 = n - i by omega, show n - 1 - i = n - (i + 1) by omega,
    coord_sub hn hi'.le, coord_sub hn (Nat.succ_le_of_lt hi'), hW]

private lemma sum_blocks (h : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, h (i * n + j)) =
      ∑ k ∈ Finset.range (m * n), h k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

def arc (c : ℝ → X) (m i : ℕ) (t : ℝ) : X := c ((i + t) / m)

lemma sum_arc_action (W : X → X → ℝ) (c : ℝ → X) (m n : ℕ) (hn : 0 < n) :
    (∑ i : Fin m, action W (arc c m i) n) = action W c (m * n) := by
  have hc (i j : ℕ) : arc c m i (coord n j) = c (coord (m * n) (i * n + j)) := by
    unfold arc coord
    congr 1
    push_cast
    by_cases hm : m = 0
    · simp [hm]
    field_simp
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ action W (arc c m i) n)]
  unfold action
  simp_rw [hc, ← Nat.add_assoc]
  exact sum_blocks (fun k ↦ W (c (coord (m*n) k)) (c (coord (m*n) (k+1)))) m n

/-- Sides in positive cyclic order. -/
def side : Fin 4 → ℝ → Plane
  | 0 => fun t ↦ (t, 0)
  | 1 => fun t ↦ (1, t)
  | 2 => fun t ↦ (1 - t, 1)
  | 3 => fun t ↦ (0, 1 - t)

lemma sum_side_action {W : X → X → ℝ} (hW : ∀ p q, W p q = -W q p)
    (f : Plane → X) (n : ℕ) :
    (∑ i : Fin 4, action W (f ∘ side i) n) = boundaryAction W f n := by
  rw [Fin.sum_univ_four]
  change action W (fun t ↦ f (t, 0)) n + action W (fun t ↦ f (1, t)) n +
    action W (fun t ↦ f (1 - t, 1)) n + action W (fun t ↦ f (0, 1 - t)) n = _
  rw [action_reverse hW (fun t ↦ f (t, 1)), action_reverse hW (fun t ↦ f (0, t))]
  simp only [boundaryAction, sub_eq_add_neg]

end Grid

open Grid

variable {X J : Type*} [PseudoMetricSpace X]

/-- The extra paths are the prescribed boundary segments, reversed. -/
def gluingPath (P : J → Patch X) (c : ℝ → X) (m : ℕ) :
    ((J × Fin 4) ⊕ Fin m) → ℝ → X
  | .inl (j, i) => (P j).map ∘ side i
  | .inr i => fun t ↦ arc c m i (1 - t)

/-- The oriented edge multiset, including the reversed boundary, is invariant
under reversal. This is a geometric condition on paths in `X`. -/
def Spans (P : J → Patch X) (c : ℝ → X) : Prop :=
  ∃ (m : ℕ), 0 < m ∧ ∃ e : Equiv.Perm ((J × Fin 4) ⊕ Fin m),
    ∀ a, EqOn (gluingPath P c m (e a)) (fun t ↦ gluingPath P c m a (1 - t)) (Icc 0 1)

variable [Fintype J]

omit [PseudoMetricSpace X] in
private lemma action_pairing {I : Type*} [Fintype I] (p : I → ℝ → X)
    (e : Equiv.Perm I) (he : ∀ a, EqOn (p (e a)) (fun t ↦ p a (1 - t)) (Icc 0 1))
    {W : X → X → ℝ} (hW : ∀ x y, W x y = -W y x) (n : ℕ) :
    ∑ a, action W (p a) n = 0 := by
  have heq : ∑ a, action W (p a) n = -∑ a, action W (p a) n := by
    conv_lhs => rw [← Equiv.sum_comp e (fun a ↦ action W (p a) n)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (action_congr W n (he a)).trans (action_reverse hW (p a) n)
  linarith

theorem Spans.uniform_boundaryAction {P : J → Patch X} {c : ℝ → X} (hc : Spans P c) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → ∀ W : X → X → ℝ, (∀ x y, W x y = -W y x) →
      ∑ j, boundaryAction W (P j).map n = action W c (m * n) := by
  obtain ⟨m, hm, e, he⟩ := hc
  refine ⟨m, hm, fun n hn W hW ↦ ?_⟩
  have h := action_pairing (gluingPath P c m) e he hW n
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [gluingPath, sum_side_action hW, action_reverse hW, Finset.sum_neg_distrib,
    sum_arc_action W c m n hn] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

/-- A finite family of nonexpanding coordinates transfers the planar comass
inequality to the area of every parametrized chain with the given boundary. -/
theorem Spans.action_le_area {P : J → Patch X} {c : ℝ → X} (hc : Spans P c)
    {ι : Type*} [Fintype ι] {F : X → ι → ℝ} (hF : LipschitzWith 1 F)
    {S : Set (ι → ℝ)} (hS : ∀ y, F y ∈ S) (C : Calibration S)
    {b : ℝ} (hb : Tendsto (action (edge C.form) (F ∘ c)) atTop (𝓝 b)) :
    b ≤ ∑ j, (P j).area := by
  choose z hz hlim using fun j ↦ (P j).calibration hF hS C
  have hsum := tendsto_finsetSum Finset.univ (fun j _ ↦ hlim j)
  obtain ⟨m, hm, h⟩ := hc.uniform_boundaryAction
  have ht : Tendsto (fun n : ℕ ↦ m * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hm) tendsto_id
  have hs : Tendsto (fun n : ℕ ↦ action (edge C.form) (F ∘ c) (m * n))
      atTop (𝓝 (∑ j, z j)) :=
    hsum.congr' ((eventually_gt_atTop 0).mono fun n hn ↦
      h n hn (fun x y ↦ edge C.form (F x) (F y)) (fun x y ↦ edge_swap C.form _ _))
  rw [tendsto_nhds_unique (hb.comp ht) hs]
  exact Finset.sum_le_sum fun j _ ↦ hz j

end TruthMines.CircleFillingArea
