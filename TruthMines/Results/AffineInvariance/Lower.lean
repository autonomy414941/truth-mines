module

public import TruthMines.Results.AffineInvariance.Valuations

/-! # The uniform lower bound -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset Real
open scoped Classical

variable {p K : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {D : ℝ}

lemma log_prime (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma bounded.lower (h : bounded A K D) (hK : 2 ≤ K)
    (hl : p ≤ 4 * A.card) (hu : 4 * A.card ≤ 3 * p) :
    scale p K ≤ 10000 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD := (changes_nonneg A _ _).trans (h 1 0
    ⟨one_ne_zero, ⟨1, by omega, .inl (by simp)⟩, small_zero⟩)
  have he := energy_lower hl hu
  rcases le_or_gt p K with hk | hk
  · have hm : (p : ℝ) ≤ 16 * D := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith [h.large hk]
    exact (mul_le_of_le_one_right hp.le (min_le_left _ _)).trans (by linarith)
  have hlog := log_prime p
  have hk' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let t := ⌊12 * log p / K⌋₊ + 1
  have hfloor : (t : ℝ) = ⌊12 * log p / K⌋₊ + (1 : ℝ) := by simp [t]
  have hlt : 12 * log p < (t : ℝ) * K := by
    rw [hfloor]
    exact (div_lt_iff₀ hk').mp (Nat.lt_floor_add_one _)
  have hd : (p : ℝ) ≤ 320 * t * D := by
    by_contra! hsmall
    have hbudget : 20 * (t : ℝ) * p * D ≤ energy A := by
      nlinarith [mul_lt_mul_of_pos_right hsmall hp]
    exact hlt.not_ge (h.budget hk (by unfold t; omega) hbudget
      (by nlinarith [sq_pos_of_pos hp]) hK)
  let y := min 1 ((K : ℝ) / log p)
  have hy : 0 ≤ y := le_min (by norm_num) (by positivity)
  have hty : (t : ℝ) * y ≤ 13 := by
    rw [hfloor, add_mul, one_mul]
    have h₁ : (⌊12 * log p / K⌋₊ : ℝ) * y ≤ 12 := by
      calc
        _ ≤ 12 * log p / K * ((K : ℝ) / log p) :=
          mul_le_mul (Nat.floor_le (by positivity)) (min_le_right _ _) hy (by positivity)
        _ = 12 := by field_simp
    linarith [show y ≤ 1 from min_le_left _ _]
  change (p : ℝ) * y ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hd hy, mul_le_mul_of_nonneg_right hty hD]

theorem lower (hK : 2 ≤ K) (A : Finset (ZMod p)) (hl : p ≤ 4 * A.card)
    (hu : 4 * A.card ≤ 3 * p) :
    ∃ a b : ZMod p, allowed K a b ∧ scale p K ≤ 10000 * changes A a b := by
  let S := univ.filter (fun z : ZMod p × ZMod p => allowed K z.1 z.2)
  have hS : S.Nonempty :=
    ⟨(1,0), mem_filter.mpr ⟨mem_univ _, one_ne_zero, ⟨1, by omega, .inl (by simp)⟩, small_zero⟩⟩
  obtain ⟨⟨a,b⟩, hab, h⟩ := S.exists_max_image (fun z => changes A z.1 z.2) hS
  have hmax : bounded A K (changes A a b) :=
    fun u v huv => h (u,v) (mem_filter.mpr ⟨mem_univ _, huv⟩)
  exact ⟨a,b, (mem_filter.mp hab).2, hmax.lower hK hl hu⟩

end TruthMines.Results.AffineInvariance
