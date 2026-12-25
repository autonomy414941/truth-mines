module

public import TruthMines.Results.StrictStability.PairTrace

/-! Pairing formulas for alternating symmetric and skew-symmetric parts. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix

def rotJ : Mat₂ := !![0,-1;1,0]

theorem rot_sq : rotJ * rotJ = -(1:Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotJ,Matrix.mul_apply,Fin.sum_univ_two]

theorem rot_det : rotJ.det = 1 := by simp [rotJ,det_fin_two]

theorem rot_trace (D : Mat₂) (h : Dᵀ = D) : (D * rotJ).trace = 0 := by
  have he := congrArg (fun M : Mat₂ => M 0 1) h
  change D 1 0 = D 0 1 at he
  simp [trace_fin_two,rotJ,Matrix.mul_apply,Fin.sum_univ_two,he]

def twist (D : Mat₂) (b : ℂ) (a : Bool) := D + ((spin a:ℂ)*b) • rotJ

theorem alternating_trace (D H : Mat₂) (b a m c t : ℂ)
    (hd : Dᵀ = D) (hh : Hᵀ = H) (hb : b ≠ 0) (ha : a ≠ 0)
    (hm : b*a = m) (hc : -D.det = b^2 * c) (hk : -H.det = a^2 * c)
    (ht : (D*H).trace = m*t) (w : Word) :
    (blocks (fun i j => twist D b i * twist H a j) w).trace =
      (Four.calcTrace m c t w).e := by
  let A := (-b⁻¹) • (D * rotJ)
  let B := a⁻¹ • (rotJ * H)
  have he : A.trace = 0 := by simp [A,rot_trace D hd]
  have hf : B.trace = 0 := by
    unfold B
    rw [trace_smul,trace_mul_comm,rot_trace H hh,smul_zero]
  have hg : (A*B).trace = t := by
    unfold A B
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,←mul_assoc rotJ,rot_sq]
    simp only [neg_mul,one_mul,mul_neg,trace_smul,trace_neg,smul_eq_mul,ht,←hm]
    field_simp
  have hr : Relations A B c t := by
    refine ⟨he,hf,?_,?_,?_,hg⟩
    · rw [traceless_sq A he]
      suffices -A.det = c by rw [this]
      simp only [A,det_smul,det_mul,rot_det,Fintype.card_fin,mul_one,neg_sq,←mul_neg,hc]
      field_simp
    · rw [traceless_sq B hf]
      suffices -B.det = c by rw [this]
      simp only [B,det_smul,det_mul,rot_det,Fintype.card_fin,one_mul,←mul_neg,hk]
      field_simp
    · rw [traceless_mul A B he hf,hg]
  apply hr.blocks_trace
  intro i j
  have h₁ : b • (A + (spin i:ℂ) • (1:Mat₂)) = -(twist D b i * rotJ) := by
    simp [A,twist,smul_add,add_mul,rot_sq,smul_smul,hb,mul_comm b,add_comm]
  have h₂ : a • (B + (-(spin j:ℂ)) • (1:Mat₂)) = rotJ * twist H a j := by
    simp [B,twist,smul_add,mul_add,rot_sq,smul_smul,ha,mul_comm a]
  rw [←hm, mul_smul,←mul_smul_comm,←smul_mul_assoc,h₁,h₂,
    neg_mul,mul_assoc,←mul_assoc rotJ,rot_sq]
  simp

def baseB (K : ℤ) (u : ℂ) : Mat₂ :=
  !![diagP K u,0;0,diagQ K u]

theorem baseB_symm (K : ℤ) (u : ℂ) : (baseB K u)ᵀ = baseB K u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseB]

theorem step_twist (K : ℤ) (u : ℂ) (a : Bool) :
    stepM K u a = twist (baseB K u) (skewA K u) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseB,stepM,twist,rotJ]

def codeTrace {F : Type} [Field F] (K : ℤ) (u : F) (w : Word) :=
  (Four.calcTrace (K*u) (-(2-K:F)/K) ((1+2*(2-K:F)*(1-K)*u^2)/(K*u)) w).e

theorem codeTrace_map {F L : Type} [Field F] [Field L] (f : F →+* L)
    (K : ℤ) (u : F) (w : Word) :
    f (codeTrace K u w) = codeTrace K (f u) w := by
  unfold codeTrace
  change (Four.map f _).e = _
  rw [Four.map_calc]
  simp only [map_mul,map_add,map_div₀,map_neg,map_sub,map_one,map_intCast,map_pow,
    show f 2 = 2 by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]

theorem Small.knz {K : ℤ} {u : ℂ} (h : Small K u) : (K:ℂ) ≠ 0 := by
  rcases h.typeK with rfl|rfl|rfl <;> norm_num

theorem Small.anz {K : ℤ} {u : ℂ} (h : Small K u) (hu : u ≠ 0) : skewA K u ≠ 0 := by
  intro he
  have hh := a_sq K u
  rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
  exact mul_ne_zero h.knz hu hh.symm

theorem Small.base_det {K : ℤ} {u : ℂ} (h : Small K u) : (baseB K u).det = (2-K:ℂ)*u := by
  simp [baseB,det_fin_two,h.pq]

theorem Small.trace_code {K : ℤ} {u : ℂ} (h : Small K u) (hu : u ≠ 0)
    (w : Word) (hw : Even w.length) : (runM K u w).trace = codeTrace K u w := by
  have he : runM K u w = blocks (fun i j => twist (baseB K u) (skewA K u) i *
      twist (baseB K u) (skewA K u) j) w := by
    induction w using blocks.induct with
    | case1 i j w ih =>
      rw [run_cons,run_cons,←mul_assoc,step_twist,step_twist,blocks,ih]
      simpa [Nat.even_add_one] using hw
    | case2 w hn =>
      match w with
      | [] => rfl
      | [a] => simp at hw
      | i::j::w => exact (hn i j w rfl).elim
  rw [he]
  refine alternating_trace _ _ _ _ _ _ _ (baseB_symm K u) (baseB_symm K u)
    (h.anz hu) (h.anz hu) ?_ ?_ ?_ ?_ w
  · rw [←sq,a_sq]
  · rw [a_sq,h.base_det]; field_simp [h.knz]
  · rw [a_sq,h.base_det]; field_simp [h.knz]
  · rw [mul_div_cancel₀ _ (mul_ne_zero h.knz hu)]
    simpa [baseB,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,sq,baseX] using h.pq_sq

end TruthMines.Results.StrictStability
