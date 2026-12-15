module

public import TruthMines.CircleFillingArea.Gluing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Circle fillings and finite families of antipodal distances

The circle has circumference `2π` and is parametrized by turns. The target
inequality is Gromov's filling area conjecture for the circle. Following the
antipodal-coordinate approach of Züst and Tang, the calibration problem does
not refer to a filling. The number of labels may grow without bound as the
allowed error tends to zero.

* Gromov, *Filling Riemannian manifolds*, §2.2.
* Züst, [*The Riemannian hemisphere is almost calibrated in the injective
  hull of its boundary*](https://arxiv.org/abs/2104.04498).
* Tang, [*A lower bound for the filling area of the circle*](https://hexagonmath.org/abs/2611.00218v2).
-/

@[expose] public noncomputable section

open Set Filter Topology Real

namespace TruthMines.CircleFillingArea

def circleDist (s t : ℝ) : ℝ := 2 * π * min |s - t| (1 - |s - t|)

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}

/-- The ambient metric on the boundary agrees with the arc metric. -/
def IsCircle (c : ℝ → X) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (c s) (c t) = circleDist s t

/-- One label for each pair, in the first half turn. -/
def Anchors (a : ι → ℝ) : Prop := ∀ i, a i ∈ Icc 0 (1/2 : ℝ)

def profiles (a : ι → ℝ) : Set (ι → ℝ) :=
  {p | (∀ i, |p i| ≤ π / 2) ∧
    (∀ i j, |p i - p j| ≤ 2 * π * |a i - a j|) ∧
    (∀ i j, |p i + p j| ≤ π - 2 * π * |a i - a j|)}

def triangleWave (a : ι → ℝ) (s : ℝ) (i : ι) : ℝ := π / 2 - circleDist s (a i)

def distances (a : ι → ℝ) (c : ℝ → X) (x : X) (i : ι) : ℝ :=
  (dist x (c (a i + 1/2)) - dist x (c (a i))) / 2

lemma circleDist_half {s t : ℝ} (hs : s ∈ Icc 0 (1/2 : ℝ)) (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    circleDist s t = 2 * π * |s - t| := by
  have h : |s - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rw [circleDist, min_eq_left (by linarith)]

lemma circleDist_antipode {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    circleDist s (t + 1/2) = π - circleDist s t := by
  have h : -(1/2) ≤ s - t := by linarith [hs.1, ht.2]
  have h' : s - t ≤ 1 := by linarith [hs.2, ht.1]
  unfold circleDist
  rw [← sub_sub]
  rcases le_total (s - t) 0 with h₀ | h₀
  · rw [abs_of_nonpos (by linarith : s - t - 1/2 ≤ 0), abs_of_nonpos h₀,
      min_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg h₀]
    rcases le_total (s - t) (1/2) with h₁ | h₁
    · rw [abs_of_nonpos (by linarith : s - t - 1/2 ≤ 0),
        min_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - t - 1/2),
        min_eq_left (by linarith), min_eq_right (by linarith)]
      ring

private lemma first_mem {s : ℝ} (hs : s ∈ Icc 0 (1/2 : ℝ)) : s ∈ Icc (0 : ℝ) 1 :=
  ⟨hs.1, by linarith [hs.2]⟩

private lemma second_mem {s : ℝ} (hs : s ∈ Icc 0 (1/2 : ℝ)) :
    s + 1/2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma IsCircle.distances_boundary {c : ℝ → X} (hc : IsCircle c)
    {a : ι → ℝ} (ha : Anchors a) :
    EqOn (distances a c ∘ c) (triangleWave a) (Icc 0 1) := by
  intro t ht
  funext i
  rw [Function.comp_apply, distances, triangleWave,
    hc t ht _ (second_mem (ha i)), hc t ht _ (first_mem (ha i)),
    circleDist_antipode ht (ha i)]
  ring

lemma distances_lipschitz [Fintype ι] (a : ι → ℝ) (c : ℝ → X) :
    LipschitzWith 1 (distances a c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have hb := abs_le.mp (abs_dist_sub_le x y (c (a i + 1/2)))
  have ha := abs_le.mp (abs_dist_sub_le x y (c (a i)))
  rw [Real.dist_eq, distances, distances, abs_le]
  constructor <;> linarith

lemma IsCircle.distances_mem {c : ℝ → X} (hc : IsCircle c)
    {a : ι → ℝ} (ha : Anchors a) (x : X) : distances a c x ∈ profiles a := by
  have h (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      |dist x (c s) - dist x (c t)| ≤ circleDist s t := by
    rw [← hc s hs t ht, dist_comm x (c s), dist_comm x (c t)]
    exact abs_dist_sub_le _ _ _
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hh := h _ _ (first_mem (ha i)) (second_mem (ha i))
    rw [circleDist_antipode (first_mem (ha i)) (ha i), circleDist_half (ha i) (ha i),
      sub_self, abs_zero, mul_zero, sub_zero, abs_le] at hh
    rw [distances, abs_le]
    constructor <;> linarith
  · have h₁ := h _ _ (first_mem (ha i)) (first_mem (ha j))
    have h₂ := h _ _ (second_mem (ha i)) (second_mem (ha j))
    rw [circleDist_half (ha i) (ha j), abs_le] at h₁
    rw [circleDist, add_sub_add_right_eq_sub, ← circleDist, circleDist_half (ha i) (ha j),
      abs_le] at h₂
    rw [distances, distances, abs_le]
    constructor <;> linarith
  · have h₁ := h _ _ (first_mem (ha i)) (second_mem (ha j))
    have h₂ := h _ _ (first_mem (ha j)) (second_mem (ha i))
    rw [circleDist_antipode (first_mem (ha i)) (ha j), circleDist_half (ha i) (ha j),
      abs_le] at h₁
    rw [circleDist_antipode (first_mem (ha j)) (ha i), circleDist_half (ha j) (ha i),
      abs_sub_comm (a j), abs_le] at h₂
    rw [distances, distances, abs_le]
    constructor <;> linarith

variable {J : Type*} [Fintype J]

theorem IsCircle.bound_of_calibration [Fintype ι] {c : ℝ → X} (hc : IsCircle c)
    {P : J → Patch X} (hP : Spans P c) {a : ι → ℝ} (ha : Anchors a)
    (C : Calibration (profiles a)) {b : ℝ}
    (hb : Tendsto (Grid.action (edge C.form) (triangleWave a)) atTop (𝓝 b)) :
    b ≤ ∑ j, (P j).area :=
  hP.action_le_area (distances_lipschitz a c) (hc.distances_mem ha) C
    (hb.congr (fun n ↦ Grid.action_congr _ n (hc.distances_boundary ha).symm))

/-- The outstanding analytic problem. Each positive tolerance permits a
different number of coordinates. Both the domain of the comass constraint and
the boundary curve are given by explicit elementary formulas. -/
def SharpCalibrations : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a : Fin n → ℝ), Anchors a ∧
    ∃ (C : Calibration (profiles a)) (b : ℝ), 2 * π - ε ≤ b ∧
      Tendsto (Grid.action (edge C.form) (triangleWave a)) atTop (𝓝 b)

/-- Reduction for arbitrary parametrized Riemannian chains. -/
theorem area_ge_two_pi_of_sharpCalibrations (H : SharpCalibrations)
    {c : ℝ → X} (hc : IsCircle c) {P : J → Patch X} (hP : Spans P c) :
    2 * π ≤ ∑ j, (P j).area := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, a, ha, C, b, hb, hlim⟩ := H ε hε
  exact sub_le_iff_le_add.mp (hb.trans (hc.bound_of_calibration hP ha C hlim))

end TruthMines.CircleFillingArea
