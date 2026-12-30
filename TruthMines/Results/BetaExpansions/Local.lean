module

public import TruthMines.Results.BetaExpansions.Remainders
public import TruthMines.Results.BetaExpansions.Accuracy

/-!
# Local control of all remainders up to a linear cutoff

Every place has its own constant, and may use a different approximation
length. Almost all places have the stronger uniform bound one.
-/

public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.BetaExpansions

open Core.NumberTheory Arith Transcendence.CurvePeriods Filter Real
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α Z : K} {f : ℤ → K} {d : ℕ → ℤ}

private theorem integral (x : K) : ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (Place.eventually_one hx).mono fun _ h => h.le

theorem outside (ha : α ≠ 0) (hd : (Set.range d).Finite) (f : ℤ → K) (Z : K) :
    ∃ S : Marks K, ∀ v ∉ S, ∀ i, v.abv (remainder α f d Z i) ≤ 1 := by
  have : Finite (Set.range d) := hd.to_subtype
  have he : ∀ᶠ v : Place K in cofinite, ∀ a : Set.range d, v.abv (f a) ≤ 1 :=
    eventually_all.mpr fun a => integral _
  have hf := eventually_cofinite.mp
    (Place.eventually_iff_fin.mp ((Place.eventually_one ha).and ((integral Z).and he)))
  refine ⟨⟨hf.toFinset⟩,fun v hv i => ?_⟩
  cases v with
  | inf w => exact (hv trivial).elim
  | fin w =>
    have h' : w ∉ hf.toFinset := hv
    have h := not_not.mp (mt hf.mem_toFinset.mpr h')
    have hb := noncontracting h.1.ge h.2.1 (d := d) (f := f)
      (fun k => h.2.2 ⟨_,Set.mem_range_self k⟩) i
    rwa [ite_eq_right (Place.not_isInf_fin _)] at hb

private theorem linear_bound (v : Place K) {D : ℝ} (hD : 1 ≤ D)
    {k N n : ℕ} (hk : k ≤ N*n) (hn : 0 < n) :
    (if v.IsInf then (k+1 : ℝ)*D else D) ≤ ((N+1 : ℝ)*D)*n := by
  have h : (k : ℝ) ≤ N * (n : ℝ) := by exact_mod_cast hk
  have h' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_right_comm _ D, add_mul (N : ℝ), one_mul]
  split
  · exact mul_le_mul_of_nonneg_right (add_le_add h h') (zero_le_one.trans hD)
  · exact le_mul_of_one_le_left (zero_le_one.trans hD)
      (h'.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg n))))

variable [Algebra K ℂ] [Sampling] {B : ℕ}

theorem HasPrefixes.local_bound (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : HasPrefixes α f d 0)
    (hz : series α f d = algebraMap K ℂ Z) (v : Place K) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in along, ∀ i ≤ L*n, v.abv (remainder α f d Z i) ≤ C*n := by
  obtain ⟨E,-,hE⟩ := letter_bound hd fun a => v.abv (f a)
  let D := max 1 (max E (v.abv Z))
  have hD : 1 ≤ D := le_max_left ..
  have hd' (k : ℕ) : v.abv (f (d k)) ≤ D :=
    (hE k).trans ((le_max_left ..).trans (le_max_right ..))
  have hC (N : ℕ) : 1 ≤ (N+1 : ℝ) * D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  rcases le_or_gt 1 (v.abv α) with hv | hv
  · have hZ : v.abv Z ≤ D := (le_max_right ..).trans (le_max_right ..)
    refine ⟨_,hC L,?_⟩
    filter_upwards [(eventually_gt_atTop 0).filter_mono along_le] with n hn i hi
    exact (noncontracting hv hZ hd' i).trans (linear_bound v hD hi hn)
  obtain ⟨N,m,hm⟩ := HasPrefixes.local_prefix ha hα hd hw hz v hv (-(L * log (v.abv α))) L
  refine ⟨_,hC N,?_⟩
  filter_upwards [hm,(eventually_gt_atTop 0).filter_mono along_le] with n h hn i hi
  have he : exp (-(-(L * log (v.abv α)) * n)) = v.abv α ^ (L*n) := by
    rw [← exp_log (pow_pos (v.abv.pos ha) (L*n)), log_pow, Nat.cast_mul]
    congr 1
    ring
  have ht := h.2.2
  rw [he] at ht
  have hx := ht.trans (pow_le_pow_of_le_one (v.abv.nonneg _) hv.le hi)
  exact (contracting ha hv hD hd' (hi.trans h.1) hx).trans
    (linear_bound v hD ((Nat.sub_le ..).trans h.2.1) hn)

theorem local_bound (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words d (4*n) ≤ B*n)
    (hz : series α f d = algebraMap K ℂ Z) (v : Place K) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in along, ∀ i ≤ L*n, v.abv (remainder α f d Z i) ≤ C*n :=
  HasPrefixes.local_bound ha hα hd (prefixes_of_words ha hα f hd hw) hz v L

end TruthMines.BetaExpansions
