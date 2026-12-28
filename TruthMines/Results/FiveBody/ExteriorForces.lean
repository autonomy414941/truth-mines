module

public import TruthMines.Results.FiveBody.Stopping

/-!
# Exterior forces at a hard pair before the triple stop
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

abbrev Others {ι : Type*} (i j : ι) := {k : ι // i ≠ k ∧ j ≠ k}

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable {i j : ι}

omit [Fintype ι] in
lemma PairMass.center_dist (p : PairMass) (x y z : Space) :
    ‖z-x‖ ≤ ‖z-p.center x y‖ + ‖y-x‖ ∧ ‖z-y‖ ≤ ‖z-p.center x y‖ + ‖y-x‖ := by
  constructor
  · rw [← p.particle_one x y z]
    exact (norm_add_le _ _).trans (add_le_add_right (p.left_norm _) _)
  · rw [← p.particle_two x y z]
    exact (norm_add_le _ _).trans (add_le_add_right (p.right_norm _) _)

omit [Fintype ι] in
lemma Safe.exterior {x y : Config ι} (h : Safe hm A v x y) (hv : 0 < v) (hij : i ≠ j)
    (ha : (massesAt hm i j).hardRadius ≤ A/2) (he : binding hm x y i j ≤ -(v^2/2))
    (k : Others i j) :
    A/v^2 ≤ ‖x k - (massesAt hm i j).center (x i) (x j)‖ := by
  let p := massesAt hm i j
  have hp := p.hardRadius_pos
  have hx := (p.hard_bound hv he).trans (div_le_div_of_nonneg_right ha (sq_nonneg _))
  have hs := h.spread hij k.2.1 k.2.2
  obtain ⟨hl,hr⟩ := p.center_dist (x i) (x j) (x k)
  have hA : 0 < A := by linarith
  have hv' : 0 < A/v^2 := by positivity
  rw [div_right_comm] at hx
  rw [mul_div_assoc] at hs
  simp only [diameter,le_max_iff] at hs
  change _ ≤ ‖x k - p.center (x i) (x j)‖
  rcases hs with (hs|hs)|hs <;> linarith

variable [DecidableEq ι]

lemma others_sum {E : Type*} [AddCommMonoid E] (hij : i ≠ j) (f : ι → E) :
    (∑ k, f k) = f i + (f j + ∑ k : Others i j, f k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _
    (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)]
  congr 2
  refine Finset.sum_subtype _ ?_ _
  intro k
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

lemma force_first (hij : i ≠ j) (m : ι → ℝ) (x : Config ι) :
    force m x i = m j • grav (x j-x i) +
      field (fun k : Others i j => m k) (fun k => x k) (x i) := by
  unfold force field
  rw [others_sum hij,sub_self,grav_zero,smul_zero,zero_add]

lemma force_second (hij : i ≠ j) (m : ι → ℝ) (x : Config ι) :
    force m x j = m i • grav (x i-x j) +
      field (fun k : Others i j => m k) (fun k => x k) (x j) := by
  unfold force field
  rw [others_sum hij,sub_self,grav_zero,smul_zero,zero_add]

end TruthMines.FiveBody
