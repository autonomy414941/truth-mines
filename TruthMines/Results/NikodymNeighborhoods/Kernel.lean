module

public import TruthMines.Results.NikodymNeighborhoods.Overlap
public import TruthMines.Results.NikodymNeighborhoods.Scales

/-!
# Dyadic majorant for the pair intersections
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

namespace Family

variable {z : Plane → ℝ} (F : Family z)

def term (p : Plane) (j : ℕ) :=
  (F.near p (dyad j)).indicator (fun _ => ENNReal.ofReal ((2:ℝ)^(j+1)))

def kernel (p q : Plane) : ℕ → ℝ≥0∞
  | 0 => 1
  | n+1 => kernel p q n + F.term p n q

lemma term_measurable (p : Plane) (j : ℕ) : Measurable (F.term p j) :=
  measurable_const.indicator (F.measurable_near p (dyad j))

lemma kernel_measurable (p : Plane) (n : ℕ) : Measurable (fun q => F.kernel p q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (F.term_measurable p n)

private lemma majorize {p q : Plane} {M : ℝ≥0∞} {A : ℝ} (hA : 0 ≤ A) (n : ℕ)
    (ht : M ≤ ENNReal.ofReal (A * 2^n))
    (hf : ∀ i ≤ n, dyad i ≤ dist (param F.v p) (param F.v q) →
      M ≤ ENNReal.ofReal (A * 2^i)) :
    M ≤ ENNReal.ofReal A * F.kernel p q n := by
  induction n with
  | zero => simpa [kernel] using ht
  | succ n ih =>
    rw [kernel]
    by_cases h : q ∈ F.near p (dyad n)
    · apply ht.trans
      rw [ENNReal.ofReal_mul hA,term,indicator_of_mem h]
      exact mul_le_mul_right (le_add_self) _
    apply le_trans _ (mul_le_mul_right (le_self_add) _)
    exact ih (hf n (by omega) (le_of_not_gt h)) (fun i hi => hf i (by omega))

theorem overlap_kernel {p : Plane} (hp : p ∈ F.S) (q : Plane)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (n : ℕ) :
    volume (tube F.v ε (dyad n) p ∩ tube F.v ε (dyad n) q) ≤
      ENNReal.ofReal (64 * (dyad n)^2) * F.kernel p q n := by
  have hd := dyad_pos n
  apply F.majorize (by positivity)
  · apply (crude _ _ _ he he' hd).trans
    apply ENNReal.ofReal_le_ofReal
    unfold dyad
    field_simp
    norm_num
  intro i _ hi
  apply (overlap (F.sub hp) he he' hd (dyad_pos i) hi).trans
  simp [dyad]

lemma kernel_avg_succ (p : Plane) (n : ℕ) :
    (∫⁻ q, F.kernel p q (n+1) ∂F.μ) = (∫⁻ q, F.kernel p q n ∂F.μ) +
      ENNReal.ofReal ((2:ℝ)^(n+1)) * F.μ (F.near p (dyad n)) := by
  simp only [kernel]
  rw [lintegral_add_right _ (F.term_measurable p n),term,
    lintegral_indicator_const (F.measurable_near p (dyad n))]

lemma kernel_avg_bound (p : Plane) (n : ℕ) :
    (∫⁻ q, F.kernel p q n ∂F.μ) ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) := by
  induction n with
  | zero =>
    simp only [kernel,lintegral_const,one_mul]
    exact F.mass_le.trans (by norm_num)
  | succ n ih =>
    rw [kernel_avg_succ]
    have h := (measure_mono (subset_univ (F.near p (dyad n)))).trans F.mass_le
    apply (add_le_add ih (mul_le_of_le_one_right (by positivity) h)).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ _ (n+1),mul_two]

end Family

end TruthMines.Results.NikodymNeighborhoods
