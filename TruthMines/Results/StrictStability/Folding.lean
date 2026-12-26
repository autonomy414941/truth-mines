module

public import TruthMines.Results.StrictStability.Alternating

/-! Exact folding with squared scale, by the four-trace recursion. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix

def pad : Bool → Word → Word
  | _, [] => []
  | b, a::w => b :: a :: pad (!b) w

@[simp] theorem length_pad (b : Bool) (w : Word) : (pad b w).length = 2*w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih => simp [pad,ih]; omega

theorem pad_append (b : Bool) (v w : Word) :
    pad b (v++w) = pad b v ++ pad (if Even v.length then b else !b) w := by
  induction v generalizing b with
  | nil => simp [pad]
  | cons a v ih =>
    simp [pad,ih,Nat.even_add_one]
    by_cases he : Even v.length <;> simp [←Nat.not_even_iff_odd,he]

theorem step_trans (K : ℤ) (u : ℂ) : (stepM K u false)ᵀ = stepM K u true := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stepM,spin]

theorem rot_conj (A : Mat₂) : A * rotJ * Aᵀ = A.det • rotJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotJ,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def foldedD (K : ℤ) (u : ℂ) :=
  stepM K u false * baseB K u * stepM K u true

theorem folded_symm (K : ℤ) (u : ℂ) : (foldedD K u)ᵀ = foldedD K u := by
  unfold foldedD
  rw [←step_trans,transpose_mul,transpose_mul,transpose_transpose,baseB_symm,mul_assoc]

namespace Small

variable {K : ℤ} {u : ℂ} (h : Small K u)
include h

theorem folded_det :
    (foldedD K u).det = 2*u*((2-K:ℂ)*u)*(2*u) := by
  rw [foldedD,det_mul,det_mul,h.step_det,h.step_det,h.base_det]

theorem folded_trace :
    (foldedD K u * baseB K u).trace = baseX K (2*u^2) := by
  have he : (foldedD K u * baseB K u).trace =
      (diagP K u^2 + diagQ K u^2)^2 - 2*(diagP K u * diagQ K u)^2 +
        2*skewA K u^2*(diagP K u * diagQ K u) := by
    simp only [foldedD,stepM,baseB,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.of_apply,cons_val_zero,cons_val_one,spin,Bool.false_eq_true,ite_false,ite_true,
      Int.cast_neg,Int.cast_one]
    ring
  rw [he,h.pq_sq,h.pq,a_sq]
  unfold baseX
  rcases h.typeK with rfl|rfl|rfl <;> push_cast <;> ring

theorem folded_block (a : Bool) :
    stepM K u false * stepM K u a * stepM K u true =
      twist (foldedD K u) (skewA K u * (2*u)) a := by
  conv_lhs => arg 1; arg 2; rw [step_twist]
  have hr := rot_conj (stepM K u false)
  rw [step_trans,h.step_det] at hr
  unfold twist foldedD
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hr,smul_smul,mul_assoc (spin a:ℂ)]

theorem pad_run (w : Word) (hw : Even w.length) :
    runM K u (pad false w) =
    blocks (fun i j => twist (foldedD K u) (skewA K u * (2*u)) i *
      twist (baseB K u) (skewA K u) j) w := by
  induction w using blocks.induct with
  | case1 i j w ih =>
    have hh : Even w.length := by simpa [Nat.even_add_one] using hw
    simp only [pad,Bool.not_false,Bool.not_true,run_cons,blocks,ih hh]
    rw [←mul_assoc,←mul_assoc,←mul_assoc,h.folded_block,step_twist K u j]
  | case2 w hn =>
    match w with
    | [] => rfl
    | [a] => simp at hw
    | i::j::w => exact (hn i j w rfl).elim

theorem pad_trace (hu : u ≠ 0) (w : Word) (hw : Even w.length) :
    (runM K u (pad false w)).trace = codeTrace K (2*u^2) w := by
  rw [h.pad_run w hw]
  refine alternating_trace _ _ _ _ _ _ _ (folded_symm K u) (baseB_symm K u)
    (mul_ne_zero (h.anz hu) (by exact mul_ne_zero two_ne_zero hu)) (h.anz hu) ?_ ?_ ?_ ?_ w
  · linear_combination 2*u * a_sq K u
  · rw [mul_pow,a_sq,h.folded_det]; field_simp [h.knz]
  · rw [a_sq,h.base_det]; field_simp [h.knz]
  · rw [mul_div_cancel₀ _ (mul_ne_zero h.knz (by exact mul_ne_zero two_ne_zero (pow_ne_zero _ hu)))]
    exact h.folded_trace

theorem trace_fold (hu : u ≠ 0) (h' : Small K (2*u^2)) (w : Word) (hw : Even w.length) :
    (runM K u (pad false w)).trace = (runM K (2*u^2) w).trace :=
  (h.pad_trace hu w hw).trans (h'.trace_code (mul_ne_zero two_ne_zero (pow_ne_zero _ hu)) w hw).symm

end Small

end TruthMines.Results.StrictStability
