module

public import TruthMines.Results.DegreeTrace.Distinct
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting possible low-order power sums
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

abbrev Records (k d : ℕ) := Fin (d+1) → Fin (k^(d+2))

def record (hk : 1 < k) (d : ℕ) (S : ↥(range k).powerset) : Records k d :=
  fun i => ⟨∑ a ∈ S.val, a^i.val,by
    have hh := mem_powerset.mp S.property
    have he := card_le_card hh
    rw [card_range] at he
    calc
      _ ≤ ∑ _ ∈ S.val, k^d := by
        refine sum_le_sum fun a ha => ?_
        exact (Nat.pow_le_pow_left (mem_range.mp (hh ha)).le _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      _ = S.val.card * k^d := by simp
      _ ≤ k^(d+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ he
      _ < _ := Nat.pow_lt_pow_right hk (by omega)⟩

lemma moment_collision (hk : 1 < k) (hc : (k^(d+2))^(d+1) < 2^k) :
    ∃ S T : Finset ℕ, S ⊆ range k ∧ T ⊆ range k ∧ S ≠ T ∧ Match S T d := by
  obtain ⟨S,T,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (record hk d)
    (by simpa only [Records,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      card_powerset,card_range] using hc)
  refine ⟨S.val,T.val,mem_powerset.mp S.property,mem_powerset.mp T.property,
    fun h => hne (Subtype.ext h),fun j hj => ?_⟩
  exact congrArg Fin.val (congrFun he ⟨j,Nat.lt_succ_of_le hj⟩)

def width (s l : ℕ) := 100*s^2*l

lemma width_pos (hs : 1 ≤ s) (hl : 1 ≤ l) : 1 < width s l := by
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hs 2)) hl
  exact lt_of_lt_of_le (by decide : 1 < 100*1^2*1) ht

lemma enough_patterns (hs : 1 ≤ s) (hl : 1 ≤ l) (hk : k = width s l)
    (ht : log (k:ℝ) ≤ l) :
    (k^(s+2))^(s+1) < 2^k := by
  have hp : 1 < k := hk ▸ width_pos hs hl
  apply (Nat.cast_lt (α := ℝ)).mp
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have hw : (k:ℝ) = 100*(s:ℝ)^2*l := by exact_mod_cast hk
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have he : (k:ℝ) = exp (log k) := (exp_log (by positivity)).symm
  have h₂ : (2:ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
  rw [he,h₂,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
  push_cast
  have hu : ((s:ℝ)+1)*(s+2) ≤ 6*(s:ℝ)^2 := by nlinarith
  calc
    _ ≤ ((s:ℝ)+1)*(s+2)*l := by rw [← mul_assoc]; gcongr
    _ ≤ 6*(s:ℝ)^2*l := mul_le_mul_of_nonneg_right hu (by positivity)
    _ < (k:ℝ)*(1/2) := by rw [hw]; linarith [show 0 < (s:ℝ)^2*l by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)

end

end TruthMines.Results.DegreeTrace
