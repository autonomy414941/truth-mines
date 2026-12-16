module

public import TruthMines.MatrixTrace.Marks
public import TruthMines.CircularTrace.Factors

/-!
# Simultaneous control of the final generating function
-/

@[expose] public section

namespace TruthMines.MatrixTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace

variable {n D r R : ℕ} {δ ε : ℝ} {z : ℂ} {P : MarkOn Bits} {F : Probe}

lemma Layer.rows (hF : State 0 δ r F) : Layer n δ ε 0 r (fun U _ => F U) := by
  induction hF with
  | scalar hc => exact .scalar hc
  | mix _ _ h ihA ihB => exact ihA.mix ihB h
  | step hz h0 _ ih => exact .step hz (fun _ => h0) ih

lemma Balanced.total (h : Balanced n D ε 0 δ r P) (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hz : Disk 0 δ 1 z) (hr : r+2 ≤ R) :
    Layer n δ ε (D*R) R (fun U I => totalMark z P (columns U I.val)) := by
  have hd : Disk 0 δ (r+2) 1 := ⟨by simp,by simp⟩
  have ht := Nat.mul_le_mul_left D (show r ≤ R by omega)
  refine Layer.widen (D := D*r) (r := r+2) ?_ hδ he ht hr
  refine .step hd (by simp [totalMark,columns]) fun x => ?_
  have h₁ := (h.2 x).mul (Layer.rows
    (CircularTrace.geometric_state (ι := Bits) hz le_rfl hδ)) hδ he
  rw [Nat.add_zero] at h₁
  have hc : ‖(1:ℂ)/4^r‖ ≤ 1 := by
    rw [norm_div,norm_one,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  convert h₁.scale hc using 1
  funext U I
  simp only [columns,List.map_append,List.map_singleton,total_append,weighted,
    List.length_map,restricted,pow_succ]
  field_simp
  ring

end

end TruthMines.MatrixTrace
