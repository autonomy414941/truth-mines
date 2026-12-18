module

public import TruthMines.MahlerCount.Energy

/-!
# Finite averaging of truncated coefficient vectors
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries


/-- The real inner product of two finite coefficient vectors. -/
private def pairing (d : ℕ) (u v : Series) :=
  ∑ k ∈ range (d+1), (conj (coeff k u) * coeff k v).re

private theorem energy_plus (d : ℕ) (u v : Series) :
    energy d (u+v) = energy d u + energy d v + 2 * pairing d u v := by
  unfold energy pairing
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_add, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem greedy {d : ℕ} (hd : 0 < d) (v : Fin d → Series)
    (hz : ∑ i, v i = 0) (u : Series) : ∃ i, pairing d u (v i) ≤ 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  have hs : ∑ i, pairing d u (v i) = 0 := by
    unfold pairing
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← Complex.re_sum, ← mul_sum, ← map_sum, hz]
    simp
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (f := fun i => pairing d u (v i))
    (g := fun _ => 0) univ_nonempty (by rw [hs, sum_const_zero])
  exact ⟨i, hi⟩

theorem empirical {d : ℕ} (hd : 0 < d) (v : Fin d → Series)
    (hz : ∑ i, v i = 0) {E : ℝ} (he : ∀ i, energy d (v i) ≤ E) (m : ℕ) :
    ∃ a : Fin m → Fin d, energy d (∑ j, v (a j)) ≤ m * E := by
  induction m with
  | zero => exact ⟨Fin.elim0, by simp [energy]⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨i, hi⟩ := greedy hd v hz (∑ j, v (a j))
    refine ⟨Fin.cons i a, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one]
    rw [add_comm (v i), energy_plus]
    linarith [he i]

theorem norm_each {d : ℕ} {u : Series} {L : ℝ} (h : ∀ k ≤ d, ‖coeff k u‖ ≤ L) :
    energy d u ≤ (d+1:ℝ) * L^2 := by
  refine le_trans (sum_le_card_nsmul _ _ (L^2) ?_) ?_
  · intro k hk
    have hh := h k (Nat.le_of_lt_succ (mem_range.mp hk))
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hh)).mpr hh
  · simp [nsmul_eq_mul]

theorem energy_scaled (d : ℕ) (a : ℂ) (u : Series) :
    energy d (C a * u) = ‖a‖^2 * energy d u := by
  simp only [energy, coeff_C_mul, norm_mul, mul_pow, mul_sum]

def averageWord {m : ℕ} (d : ℕ) (g : Fin m → Series) : Series :=
  C ((d:ℂ)/m) * ∑ j, g j

theorem choose_average {d m S : ℕ} (hd : 0 < d) (hm : 0 < m) (hsize : d ≤ m*S)
    (f : Fin d → Series) (hf : ∀ i k, k ≤ d → ‖coeff k (f i)‖ ≤ S) :
    ∃ a : Fin m → Fin d,
      energy d ((∑ i, f i) - averageWord d (fun j => f (a j))) ≤
        8 * (d:ℝ)^2 * (S:ℝ)^3 := by
  let v (i : Fin d) : Series := (∑ j, f j) - C (d:ℂ) * f i
  have hz : ∑ i, v i = 0 := by
    simp [v, sum_sub_distrib, ← mul_sum, nsmul_eq_mul]
  have he : ∀ i, energy d (v i) ≤ ((d:ℝ)+1) * (d*S+d*S:ℝ)^2 := by
    refine fun i => norm_each fun k hk => ?_
    unfold v
    rw [map_sub, map_sum, coeff_C_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      simpa [nsmul_eq_mul] using sum_le_card_nsmul univ
        (fun j => ‖coeff k (f j)‖) (S:ℝ) (fun j _ => hf j k hk)
    · rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hf i k hk) (by positivity)
  obtain ⟨a, ha⟩ := empirical hd v hz he m
  refine ⟨a, ?_⟩
  have hh : ∑ j, v (a j) =
      C (m:ℂ) * ((∑ i, f i) - averageWord d (fun j => f (a j))) := by
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [v, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, averageWord, mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hm']
    simp only [map_natCast]
  rw [hh, energy_scaled, Complex.norm_natCast] at ha
  have hm' : 0 < (m:ℝ) := by positivity
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : (d:ℝ) ≤ m * (S:ℝ) := by exact_mod_cast hsize
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
  apply ha.trans
  calc
    _ ≤ (m:ℝ) * ((d+d) * (d*S+d*S:ℝ)^2) := by gcongr
    _ = (8*(m:ℝ)*d^2*S^2) * d := by ring
    _ ≤ (8*(m:ℝ)*d^2*S^2) * (m*S) := by gcongr
    _ = _ := by ring

end TruthMines.MahlerCount
