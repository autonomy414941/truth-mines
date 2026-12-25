module

public import TruthMines.Results.IsingGap.SiteWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A maximum principle for dual Walsh moments. Every order at least two
has enough diagonal cost to absorb all the interaction multipliers. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairing_expansion (J : Bonds V) (f g : Obs V) :
    pairing J f g = ∑ S, coeff g S * pairing J f (word S) := by
  have he : g = ∑ S, coeff g S • word S := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expansion]
  calc
    _ = pairing J f (∑ S, coeff g S • word S) := congrArg (pairing J f) he
    _ = _ := by simp only [pair_sum, pair_scale]

theorem dual_estimate {J : Bonds V} {f : Obs V} {W : Weight V} {c : ℝ}
    (h : ∀ S, |pairing J f (word S)| ≤ c * W S) (g : Obs V) :
    |pairing J f g| ≤ c * mass W g := by
  rw [pairing_expansion, mass, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro S _
  rw [abs_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h S) (abs_nonneg _)

theorem mass_word (W : Weight V) (S : Finset V) : mass W (word S) = W S := by
  have he (T : Finset V) : coeff (word S) T = if T = S then 1 else 0 := by
    split
    next ht =>
      subst T
      have hh (x : State V) : word S x * word S x = 1 := by
        rcases word_sign S x with h | h <;> rw [h] <;> norm_num
      simp only [coeff, hh, sum_const, card_univ, nsmul_eq_mul, mul_one]
      simp [State]
    next ht =>
      have hn : ∃ i, ¬(i ∈ T ↔ i ∈ S) := by
        by_contra! h
        exact ht (Finset.ext h)
      obtain ⟨i, hi⟩ := hn
      have hh := coeff_part i (word S) T
      rw [part_word] at hh
      have hz : coeff (0 : Obs V) T = 0 := by simp [coeff]
      by_cases ha : i ∈ S <;> by_cases hb : i ∈ T <;> simp [ha, hb, hz] at hi hh
      all_goals first | exact hh | exact hh.symm
  simp [mass, he, apply_ite abs, ite_mul]

theorem Slow.word_identity {J : Bonds V} {f : Obs V} (hf : Slow J f)
    (hJ : Ferromagnetic J) (S : Finset V) :
    (S.card - gap J) * pairing J f (word S) =
      ∑ i ∈ S, pairing J f (multiplier J i * word S) := by
  have he : generator J (word S) =
      (S.card : ℝ) • word S - ∑ i ∈ S, multiplier J i * word S := by
    have hu (i : V) : bias J i * diff i (word S) =
        if i ∈ S then multiplier J i * word S else 0 := by
      rw [diff, part_word]
      split
      · unfold multiplier; ring
      · simp
    rw [generator_eq, orderPart]
    simp only [part_word, hu, ← sum_filter]
    ext x; simp [Finset.sum_apply]
  have hh := self_adjoint hJ f (word S)
  rw [he, pair_sub, pair_scale, pair_sum, hf.eigen, pair_scale, pairing_comm J (word S)] at hh
  linarith


variable [Nonempty V] {J : Bonds V} {f : Obs V} {e : ℝ} {B : Weight V}

theorem Slow.moments (hf : Slow J f) (hJ : Ferromagnetic J)
    (he : 0 < e) (hB : Controlled J B) (h1 : ∀ i, site J f e i ≤ B {i}) :
    ∀ S, |pairing J f (word S)| ≤ B S := by
  let r (S : Finset V) := |pairing J f (word S)| / B S
  obtain ⟨S, _, hmax⟩ := exists_max_image univ r univ_nonempty
  have hb (T : Finset V) : |pairing J f (word T)| ≤ r S * B T :=
    (div_le_iff₀ (hB.pos T)).mp (hmax _ (mem_univ T))
  have hr : r S ≤ 1 := by
    rcases S.eq_empty_or_nonempty with h0 | hn
    · subst S
      have hh := hf.odd.centered J
      unfold Centered at hh
      simp [r, hh]
    by_cases hc : S.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hc
      rw [show r {i} = |signal J f i| / B {i} by simp [signal, r],
        div_le_one (hB.pos _), abs_of_nonneg (hf.signal_nonneg hJ i)]
      exact (le_add_of_nonneg_right he.le).trans (h1 i)
    have hc' : (2 : ℝ) ≤ S.card := by
      have hh := card_pos.mpr hn
      exact_mod_cast (show 2 ≤ S.card by omega)
    have hgap := gap_le_one hJ
    have hr0 : 0 ≤ r S := div_nonneg (abs_nonneg _) (hB.pos _).le
    have hh := abs_sum_le_sum_abs (fun i => pairing J f (multiplier J i * word S)) S
    rw [← hf.word_identity hJ, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (S.card : ℝ) - gap J)] at hh
    have hm (i : V) :
        |pairing J f (multiplier J i * word S)| ≤ |pairing J f (word S)| / 10 := by
      refine (dual_estimate hb _).trans ?_
      have hh' := multiplier_small hJ hB i (word S)
      rw [mass_word] at hh'
      apply (mul_le_mul_of_nonneg_left hh' hr0).trans
      unfold r
      exact le_of_eq (by have := hB.pos S; field_simp)
    have hv := hh.trans (sum_le_sum (fun i _ => hm i))
    rw [sum_const, nsmul_eq_mul] at hv
    have hz : |pairing J f (word S)| = 0 := by
      by_contra ht
      have hp := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht)
      linarith [mul_pos (show 0 < (S.card : ℝ) - gap J - S.card / 10 by linarith) hp]
    simp [r, hz]
  intro T
  exact (hb T).trans (mul_le_of_le_one_left (hB.pos T).le hr)

end TruthMines.Results.IsingGap
