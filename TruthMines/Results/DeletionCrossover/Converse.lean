module

public import TruthMines.Results.DeletionCrossover.BlockBound
public import TruthMines.Results.DeletionCrossover.Optimization

/-!
# Uniform upper bound on the capacity per survivor
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

lemma overhead_bound {L M : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hL : 2 ≤ L) (hl : 1 ≤ log L) (hM : L ≤ M) (hM' : M ≤ L+1) :
    overhead L⁻¹ d M / M ≤ 10*log L/L := by
  have hp : 0 < L := by linarith
  have hM₀ : 0 < M := by linarith
  have hl₀ : 0 ≤ log L := by linarith
  have h₁ : L⁻¹*M ≤ 2 := by rw [inv_mul_le_iff₀ hp]; linarith
  have h₂ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h₃ : L⁻¹ ^ 2 * (M^2+d*M) ≤ 6 := by
    have hu : L⁻¹*d ≤ 1 := (mul_le_of_le_one_right (by positivity) hd'.le).trans h₂
    have a := mul_le_mul h₁ h₁ (by positivity) (by norm_num)
    have b := mul_le_mul hu h₁ (by positivity) zero_le_one
    linarith only [a,b]
  have h₄ : log ((1+L⁻¹)/L⁻¹) ≤ 2*log L := by
    rw [show (1+L⁻¹)/L⁻¹ = L+1 by field_simp]
    rw [two_mul, ← log_mul hp.ne' hp.ne']
    exact log_le_log (by positivity) (by nlinarith)
  have h₅ : overhead L⁻¹ d M ≤ 10*log L := by
    unfold overhead
    linarith only [hl, h₁, h₃, h₄]
  rw [div_le_div_iff₀ hM₀ hp]
  exact mul_le_mul h₅ hM hp.le (by positivity)

/-- Uniform in d, with no bound on how fast it can tend to one. -/
theorem capacity_upper (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (hL : 2 ≤ log q) (hl : 1 ≤ log (log q)) (ht : 132*log (log q) ≤ log q) :
    (capacity q d - benchmark q d)/(1-d) ≤
      envelope ((1-d)*log q) + 142*log (log q)/log q := by
  let L := log q
  let n := ⌈L/(1-d)⌉₊
  have hp := sub_pos.mpr hd'
  have hL₀ : 0 < L := by unfold L; linarith
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hlo : L ≤ (1-d)*n := (div_le_iff₀' hp).mp (Nat.le_ceil _)
  have hhi : (1-d)*n ≤ L+1 := by
    have h : (n:ℝ) < L/(1-d)+1 := Nat.ceil_lt_add_one (by positivity)
    have v := (lt_div_iff₀' hp).mp (show (n:ℝ)-1 < L/(1-d) by linarith)
    linarith only [hd,v]
  have hf : tariff q L⁻¹ = L - 2*log L := by
    rw [tariff, log_inv, mul_neg]
    rfl
  have h := finite_converse hq hd hd' (inv_pos.mpr hL₀) hn
    (U := envelope ((1-d)*L) + 132*log L/L) (by
      intro k hk
      rw [hf]
      exact multiplicity_bound hd hd' hL hl ht k
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hp.le).trans hhi))
  apply h.trans
  apply (add_le_add_right (overhead_bound hd hd' hL hl hlo hhi) _).trans
  unfold L
  exact le_of_eq (by ring)

end

end TruthMines.Results.DeletionCrossover
