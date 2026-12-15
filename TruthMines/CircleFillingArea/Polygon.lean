module

public import TruthMines.CircleFillingArea.Subdivision
public import TruthMines.CircleFillingArea.Circle
import Mathlib.Tactic.Linarith

/-!
# A finite polygon problem for Gromov's circle conjecture

For a fixed number of antipodal pairs the prescribed polygon has exactly
two sides per pair. Its vertices and the allowed region for the triangle
vertices are explicit, independent of any metric filling. Only the number of
triangles and the choice of their vertices are free.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.CircleFillingArea

open Grid

def regularAnchors (n : ℕ) (i : Fin n) : ℝ := coord (2 * n) i

lemma anchors_regular (n : ℕ) : Anchors (regularAnchors n) := by
  intro i
  have hn := Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  unfold regularAnchors coord
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < ((2 * n : ℕ) : ℝ))]
  push_cast
  linarith

private lemma triangleWave_arc {n : ℕ} (i : Fin (2*n)) (j : Fin n) :
    ∃ b v : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      arc (triangleWave (regularAnchors n)) (2*n) i t j = b + t * v := by
  let d : ℝ := ((2 * n : ℕ) : ℝ)
  have hn := Nat.zero_lt_of_lt j.isLt
  have hd : 0 < d := by unfold d; positivity
  have he : d = 2 * n := by simp [d]
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
  let x (t : ℝ) := ((i.val : ℝ) + t - j.val) / d
  have hc (t : ℝ) : arc (triangleWave (regularAnchors n)) (2*n) i t j =
      π / 2 - 2 * π * min |x t| (1 - |x t|) := by
    simp only [arc, triangleWave, regularAnchors, coord, circleDist, x, d, sub_div]
  rcases lt_or_ge i.val j.val with h | h
  · have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    refine ⟨π / 2 + 2 * π * x 0, 2 * π / d, fun t ht ↦ ?_⟩
    have hu : x t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hd.le
    have hl : -(1/2) ≤ x t := (le_div_iff₀ hd).mpr
      (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) i.val])
    rw [hc t, abs_of_nonpos hu, min_eq_left (by linarith)]
    unfold x
    ring
  have hij : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
  rcases lt_or_ge i.val (j.val + n) with h' | h'
  · have hij' : (i.val : ℝ) + 1 ≤ j.val + (n : ℝ) := by exact_mod_cast h'
    refine ⟨π / 2 - 2 * π * x 0, -(2 * π / d), fun t ht ↦ ?_⟩
    have hl : 0 ≤ x t := div_nonneg (by linarith [ht.1]) hd.le
    have hu : x t ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith [ht.2])
    rw [hc t, abs_of_nonneg hl, min_eq_left (by linarith)]
    unfold x
    ring
  · have hij' : (j.val : ℝ) + n ≤ i.val := by exact_mod_cast h'
    refine ⟨π / 2 - 2 * π * (1 - x 0), 2 * π / d, fun t ht ↦ ?_⟩
    have hl : 1/2 ≤ x t := (le_div_iff₀ hd).mpr (by linarith [ht.1])
    rw [hc t, abs_of_nonneg (by linarith : 0 ≤ x t), min_eq_right (by linarith)]
    unfold x
    ring

theorem polygonal_regular (n : ℕ) : Polygonal (triangleWave (regularAnchors n)) (2 * n) := by
  intro i
  choose b v hv using triangleWave_arc i
  refine ⟨v, fun t ht ↦ ?_⟩
  funext j
  have h := hv j 0 (by simp)
  simp only [arc, add_zero, zero_mul] at h
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv j t ht]
  exact congrArg (· + t * v j) h.symm

/-- Sharp lower bounds on integral fillings of regular polygons. For each
tolerance this asks for one polygon, with no limiting or differentiability
conditions on its fillings. -/
def SharpPolygons : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
    TriangleBound (profiles (regularAnchors n)) (triangleWave (regularAnchors n)) (2*n)
      (2 * π - ε)

variable {X J : Type*} [PseudoMetricSpace X] [Fintype J]

theorem IsCircle.bound_of_polygon {c : ℝ → X} (hc : IsCircle c) {P : J → Patch X}
    (hP : Spans P c) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (H : TriangleBound (profiles (regularAnchors n)) (triangleWave (regularAnchors n)) (2*n) B) :
    B ≤ ∑ j, (P j).area := by
  have ha := anchors_regular n
  have hγ := hc.distances_boundary ha
  have hs (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      triangleWave (regularAnchors n) t ∈ profiles (regularAnchors n) := by
    rw [← hγ ht]
    exact hc.distances_mem ha _
  exact hP.bound_of_triangles (distances_lipschitz _ _) (hc.distances_mem ha)
    hγ (by positivity : 0 < 2*n) (H.subdivide hs (polygonal_regular n))

/-- The polygon criterion uses integral chains and does not assume the
existence of any differential form or real-valued calibration. -/
theorem area_ge_two_pi_of_sharpPolygons (H : SharpPolygons)
    {c : ℝ → X} (hc : IsCircle c) {P : J → Patch X} (hP : Spans P c) :
    2 * π ≤ ∑ j, (P j).area := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, h⟩ := H ε hε
  exact sub_le_iff_le_add.mp (hc.bound_of_polygon hP hn h)

end TruthMines.CircleFillingArea
