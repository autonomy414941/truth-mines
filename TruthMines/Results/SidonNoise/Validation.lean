module

public import TruthMines.Results.SidonNoise.Arithmetic

/-!
# Soundness of the rational noise profile checks
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

namespace Check

variable {m d D K H : ℕ} {P V : Rows}

theorem law_of_test (h : lawTest m P D H = true) :
    ∃ p : Law (Fin m), (∀ i, p.w i = Grid.val (weight P i)) ∧
      (∀ i, 0 < p.w i) ∧ (∀ i, p.w i.rev = p.w i) ∧
      0 < Grid.val D ∧ log (Grid.val D) ≤ p.entropy := by
  simp only [lawTest, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨ht,hd⟩,he⟩,hrows⟩ := h
  have hr (i : Fin m) : (1 ≤ weight P i ∧ weight P i.rev = weight P i) ∧
      lower scale (weight P i) (bits P i) = true := by
    simpa only [Fin.val_rev, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] using
      of_each hrows i i.isLt
  have hp (i : Fin m) := val_pos (hr i).1.1
  have hf : ∑ i : Fin m, Grid.val (weight P i) = 1 := by
    simp only [Grid.val, div_eq_mul_inv, ← sum_mul, ← total_fin (weight P) m, ht]
    exact mul_inv_cancel₀ scale_pos.ne'
  let p : Law (Fin m) := ⟨fun i ↦ Grid.val (weight P i), fun i ↦ (hp i).le, hf⟩
  refine ⟨p, fun i ↦ rfl, hp, fun i ↦ congrArg Grid.val (hr i).1.2, ?_, ?_⟩
  · simp only [upper, Bool.and_eq_true, Nat.ble_eq] at hd
    exact val_pos hd.1.1
  · refine (log_upper hd).trans ((mean_bound (P := P) (f := bits P) he).trans ?_)
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    change Grid.val (bits P i) ≤ -log ((weight P i : ℝ) / scale)
    rw [← log_inv, inv_div]
    exact log_lower (hr i).2

theorem cost_of_test (h : m*scale + 2 * total (coeff d V) d ≤ K + 2*d*scale) :
    (m:ℝ) + 2 * ((∑ j ∈ range d, Grid.val (coeff d V j)) - d) ≤ Grid.val K := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hh
  rw [total_cast] at hh
  simp only [Grid.val, div_eq_mul_inv, ← sum_mul]
  have hs := scale_pos
  field_simp
  linarith

theorem profile (h : valid m d P V D K H = true) :
    ∃ (p : Law (Fin m)) (u : ℕ → ℝ), Profile p u d (Grid.val D) (Grid.val K) := by
  rw [valid, Bool.and_eq_true] at h
  obtain ⟨hp,hv⟩ := h
  obtain ⟨p,hpw,hpos,hs,hd,he⟩ := law_of_test hp
  simp only [edgeTest, Bool.and_eq_true, Nat.ble_eq] at hv
  obtain ⟨hk,hr⟩ := hv
  have hj (j : ℕ) (hj : j < d) : (1 ≤ coeff d V j ∧
      lowerShift (coeff d V j) (score d V j) = true) ∧
      base*scale ≤ total (fun i ↦ weight P i * score d V (j+i)) m := by
    simpa only [Bool.and_eq_true, Nat.ble_eq] using of_each hr j hj
  let u := fun j ↦ Grid.val (coeff d V j)
  have ht (i : ℕ) (hi : d ≤ i) : u i = 1 := by
    simp [u, coeff, not_lt.mpr hi, Grid.val, scale_pos.ne']
  have hb (i : ℕ) : Grid.val (score d V i) ≤ log (u i) + 10 := by
    rcases lt_or_ge i d with hi|hi
    · exact score_bound (hj i hi).1.2
    · rw [ht i hi, score, ite_eq_right (not_lt.mpr hi), base_val, log_one, zero_add]
  refine ⟨p,u,hpos,hs,hd,he,?_,ht,cost_of_test hk,?_⟩
  · intro j
    rcases lt_or_ge j d with h'|h'
    · exact val_pos (hj j h').1.1
    · rw [ht j h']; exact one_pos
  · intro j
    rcases lt_or_ge j d with h'|h'
    · have hsum : base*scale ≤ total (fun i ↦ weight P i * score d V (j+i)) m :=
        (hj j h').2
      rw [mul_comm base] at hsum
      have hh := mean_bound (P := P) (f := fun i ↦ score d V (j+i)) hsum
      simp only [base_val, ← hpw] at hh
      have hmean : 10 ≤ p.mean (fun i ↦ log (u (j+i.val)) + 10) :=
        hh.trans (p.mono fun i _ ↦ hb _)
      rw [Law.add, Law.const] at hmean
      linarith
    · have htail (i : Fin m) : u (j+i.val) = 1 := ht _ (by omega)
      simp [htail]

end Check

end TruthMines.Results.SidonNoise
