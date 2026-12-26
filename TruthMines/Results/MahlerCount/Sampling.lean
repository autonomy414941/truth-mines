module

public import TruthMines.Results.MahlerCount.Fourier

/-!
# From pointwise sampling to coefficient distance
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def radius (d : ℕ) : ℝ := 1 - (2*(d:ℝ))⁻¹
def Accurate (d S : ℕ) : Prop := 2*(d:ℝ) * (2/3:ℝ)^S ≤ 1/(S:ℝ)^10
def site (d S : ℕ) (j : ℕ) := node (d*S) (radius d) j

variable {d S : ℕ}

theorem radius_bounds (hd : 0 < d) :
    0 < radius d ∧ radius d < 1 ∧ 1/2 ≤ radius d ^ d ∧ radius d ^ d ≤ 2/3 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let a := (2*(d:ℝ))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a ≤ 1/2 := by
    dsimp [a]
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hc : d*a = (1/2:ℝ) := by dsimp [a]; field_simp
  have hr : radius d = 1 - a := rfl
  have hr0 : 0 < radius d := by linarith
  refine ⟨hr0, by linarith, ?_, ?_⟩
  · have h := one_add_mul_le_pow (a := -a) (by linarith) d
    rw [mul_neg, hc, ← sub_eq_add_neg (1:ℝ) a, ← hr] at h
    linarith
  have h : (radius d) * (1+a) ≤ 1 := by rw [hr]; nlinarith
  have h1 := pow_le_one₀ (mul_nonneg hr0.le (by linarith : 0 ≤ 1+a)) h (n := d)
  rw [mul_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := a) (by linarith) d)
    (pow_nonneg hr0.le d)
  rw [hc] at h2
  linarith

theorem site_inside (hd : 0 < d) (hs : 0 < S) (j : ℕ) : ‖site d S j‖ < 1 := by
  obtain ⟨h,hh,_⟩ := radius_bounds hd
  rw [site, node_norm (Nat.mul_pos hd hs) h.le]
  exact hh

private theorem close_reading (hd : 0 < d) (hs : 0 < S) (ha : Accurate d S)
    {u : Series} (hu : Contractive u) (j : ℕ) :
    ‖value u (site d S j) - reading (d*S) (radius d) u j‖ ≤ 1/(S:ℝ)^10 := by
  obtain ⟨h,_,_,hp⟩ := radius_bounds hd
  have ht := Contractive.tail hu (d*S) (site_inside hd hs j)
  refine ht.trans (le_trans ?_ ha)
  rw [site, node_norm (Nat.mul_pos hd hs) h.le, pow_mul,
    show (1 - radius d)⁻¹ = 2*d by simp [radius]]
  gcongr

private theorem read_diff (hd : 0 < d) (hs : 0 < S) (ha : Accurate d S)
    {u v : Series} (hu : Contractive u) (hv : Contractive v) (j : ℕ)
    (hc : ‖value u (site d S j) - value v (site d S j)‖ ≤ 16/(S:ℝ)^10) :
    ‖reading (d*S) (radius d) (u-v) j‖ ≤ 18/(S:ℝ)^10 := by
  let x := site d S j
  let read (w : Series) := reading (d*S) (radius d) w j
  have h : read (u-v) = -(value u x - read u) +
      (value u x - value v x) + (value v x - read v) := by
    dsimp [read, reading]
    simp only [map_sub, sub_mul, sum_sub_distrib]
    ring
  change ‖read (u-v)‖ ≤ _
  rw [h]
  refine (norm_add_le ..).trans ?_
  apply le_trans (add_le_add (norm_add_le ..) (close_reading hd hs ha hv j))
  rw [norm_neg]
  exact (add_le_add_left (add_le_add (close_reading hd hs ha hu j) hc) _).trans (by
    ring_nf; exact le_rfl)

theorem coefficient_distance (hd : 0 < d) (hs : 2 ≤ S) (ha : Accurate d S)
    {u v : Series} (hu : Contractive u) (hv : Contractive v)
    (hc : ∀ j < d*S, ‖value u (site d S j) - value v (site d S j)‖ ≤ 16/(S:ℝ)^10) :
    energy d (u-v) ≤ (36/(S:ℝ)^10)^2 := by
  have hs0 : 0 < S := by omega
  obtain ⟨hr0,hr,hr',_⟩ := radius_bounds hd
  have hh := reading_bound (Nat.mul_pos hd hs0) hr0.le (u-v)
    (fun j hj => read_diff hd hs0 ha hu hv j (hc j hj))
  have hdS : d+1 ≤ d*S := by nlinarith
  have hq : energy d (u-v) * (1/2:ℝ)^2 ≤ (18/(S:ℝ)^10)^2 := by
    apply le_trans _ hh
    unfold energy
    rw [sum_mul]
    refine le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (range_mono hdS) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro k hk
    have hl := hr'.trans (pow_le_pow_of_le_one hr0.le hr.le
      (Nat.le_of_lt_succ (mem_range.mp hk)))
    gcongr
  rw [show (36:ℝ)/(S:ℝ)^10 = 2*(18/(S:ℝ)^10) by ring]
  linarith

end TruthMines.Results.MahlerCount
