module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterSlice
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution

/-! Comparing variable-length spans using separate immutable
start/length registers and the actual mutable slice comparator. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterSlice

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def setup (r : Roles S) (i j n : S)
    (hi : ∀ k, r k ≠ i) (hj : ∀ k, r k ≠ j) (hn : ∀ k, r k ≠ n) : RegCmd S A :=
  .seq (.copy i (r 0) (Ne.symm (hi 0)))
    (.seq (.copy j (r 1) (Ne.symm (hj 1)))
      (.seq (.copy n (r 2) (Ne.symm (hn 2)))
        (.seq (.clear (r 3)) (.seq (.clear (r 4))
          (.seq (.clear (r 6)) (.clear (r 7)))))))

/-- First compare lengths. Equal lengths trigger a bounded slice
scan; unequal lengths cannot denote equal binary identifiers. -/
def compareSpans (r : Roles S) (a b : A) (i j n m : S)
    (hi : ∀ k, r k ≠ i) (hj : ∀ k, r k ≠ j)
    (hn : ∀ k, r k ≠ n) (hm : ∀ k, r k ≠ m) : RegCmd S A :=
  .seq (markEQ n m (r 5) (r 7) (Ne.symm (hm 7)) (Ne.symm (hn 7)))
    (.ifNonzero (r 5) (.seq (setup r i j n hi hj hn) (compare r a b)) .skip)

omit [DecidableEq A] in
private theorem set_role_ne' (M : Registers S A) (r : Roles S) {i j : Fin 8}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

attribute [local simp] set_role_ne'

omit [DecidableEq S] [DecidableEq A] in
private theorem compare_not_writesScalar (r : Roles S) (a b : A) (q : S)
    (hq : ∀ k, r k ≠ q) : ¬(compare r a b).writesScalar q := by
  simp [compare,step,markEQ,markGE,RegCmd.writesScalar,hq]

omit [DecidableEq S] [DecidableEq A] in
theorem compareSpans_not_writesScalar (r : Roles S) (a b : A) (i j n m q : S)
    (hi : ∀ k, r k ≠ i) (hj : ∀ k, r k ≠ j)
    (hn : ∀ k, r k ≠ n) (hm : ∀ k, r k ≠ m)
    (hq : ∀ k, r k ≠ q) :
    ¬(compareSpans r a b i j n m hi hj hn hm).writesScalar q := by
  simp [compareSpans,setup,markEQ,markGE,RegCmd.writesScalar,hq,
    compare_not_writesScalar r a b q hq]

omit [DecidableEq S] [DecidableEq A] in
theorem compareSpans_not_writesArray (r : Roles S) (a b : A) (i j n m : S)
    (hi : ∀ k, r k ≠ i) (hj : ∀ k, r k ≠ j)
    (hn : ∀ k, r k ≠ n) (hm : ∀ k, r k ≠ m) (c : A) :
    ¬(compareSpans r a b i j n m hi hj hn hm).writesArray c := by
  simp [compareSpans,setup,compare,step,markEQ,markGE,RegCmd.writesArray]

/-- Data hypotheses for immutable spans, with bounded scratch storage.
The previously computed comparison result is allowed to be either bit. -/
structure SpanData (r : Roles S) (a b : A) (i j n m : S) (M : Registers S A) (B : ℕ) : Prop where
  left_size : (encodeCells (M.array a)).length ≤ B
  right_size : (encodeCells (M.array b)).length ≤ B
  left_length : (M.array a).length ≤ B
  right_length : (M.array b).length ≤ B
  left_values : ∀ x ∈ M.array a, x ≤ B
  right_values : ∀ x ∈ M.array b, x ≤ B
  left_span : M.scalar i+M.scalar n ≤ (M.array a).length
  right_span : M.scalar j+M.scalar m ≤ (M.array b).length
  scratch : ∀ k, M.scalar (r k) ≤ B+1
  scratch_zero : M.scalar (r 7) = 0

private theorem setup_exec (r : Roles S) (a b : A) (i j n m : S)
    (hi : ∀ k, r k ≠ i) (hj : ∀ k, r k ≠ j) (hn : ∀ k, r k ≠ n)
    (M : Registers S A) (B : ℕ) (h : SpanData r a b i j n m M B)
    (hf : M.scalar (r 5) = 1) :
    ∃ N t, t ≤ 40*(B+2) ∧ RegExec (setup r i j n hi hj hn) M N t ∧
      (∀ c : A, N.array c = M.array c) ∧ DataBound r a b N B ∧
      N.scalar (r 0) = M.scalar i ∧ N.scalar (r 1) = M.scalar j ∧
      N.scalar (r 2) = M.scalar n ∧ N.scalar (r 5) = 1 := by
  let N₁ := M.setScalar (r 0) (M.scalar i)
  have h₁ := RegExec.copy M i (r 0) (Ne.symm (hi 0))
  let N₂ := N₁.setScalar (r 1) (M.scalar j)
  have h₂ := RegExec.copy N₁ j (r 1) (Ne.symm (hj 1))
  have h1j : N₁.scalar j = M.scalar j := Registers.scalar_set_ne _ (Ne.symm (hj 0)) _
  rw [h1j] at h₂
  let N₃ := N₂.setScalar (r 2) (M.scalar n)
  have h₂n : N₂.scalar n = M.scalar n := by
    rw [Registers.scalar_set_ne _ (Ne.symm (hn 1)),Registers.scalar_set_ne _ (Ne.symm (hn 0))]
  have h₃ := RegExec.copy N₂ n (r 2) (Ne.symm (hn 2))
  rw [h₂n] at h₃
  let N₄ := N₃.setScalar (r 3) 0
  let N₅ := N₄.setScalar (r 4) 0
  let N₆ := N₅.setScalar (r 6) 0
  let N := N₆.setScalar (r 7) 0
  have hh := RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃
    (RegExec.seq (RegExec.clear N₃ (r 3)) (RegExec.seq (RegExec.clear N₄ (r 4))
      (RegExec.seq (RegExec.clear N₅ (r 6)) (RegExec.clear N₆ (r 7)))))))
  have ha (c : A) : N.array c = M.array c := by simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
  have hdata : DataBound r a b N B := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ha]; exact h.left_size
    · rw [ha]; exact h.right_size
    · rw [ha]; exact h.left_length
    · rw [ha]; exact h.right_length
    · rw [ha]; exact h.left_values
    · rw [ha]; exact h.right_values
    · simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
    · simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
    · simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
    · simp [N,N₆,N₅,N₄,N₃,N₂,N₁,hf]
    · simp [N]
  refine ⟨N,_,?_,hh,ha,hdata,?_ ,?_ ,?_ ,?_⟩
  · simp [N₆,N₅,N₄,N₃,N₂,N₁]
    have h0 := h.scratch 0
    have h1 := h.scratch 1
    have h2 := h.scratch 2
    have h3 := h.scratch 3
    have h4 := h.scratch 4
    have h6 := h.scratch 6
    have h7 := h.scratch 7
    have hL := h.left_length
    have hR := h.right_length
    have hsL := h.left_span
    have hsR := h.right_span
    omega
  · simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
  · simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
  · simp [N,N₆,N₅,N₄,N₃,N₂,N₁]
  · simp [N,N₆,N₅,N₄,N₃,N₂,N₁,hf]

theorem compareSpans_exec (r : Roles S) (a b : A) (i j n m : S)
    (hi : ∀ k, r k ≠ i) (hj : ∀ k, r k ≠ j)
    (hn : ∀ k, r k ≠ n) (hm : ∀ k, r k ≠ m)
    (M : Registers S A) (B : ℕ) (h : SpanData r a b i j n m M B) :
    ∃ N t, t ≤ 400*(B+2)*(B+2) ∧
      RegExec (compareSpans r a b i j n m hi hj hn hm) M N t ∧
      N.scalar (r 5) = (if M.scalar n = M.scalar m ∧
        span (M.array a) (M.scalar i) (M.scalar n) =
          span (M.array b) (M.scalar j) (M.scalar m) then 1 else 0) ∧
      (∀ k, N.scalar (r k) ≤ B+1) ∧ N.scalar (r 7) = 0 := by
  obtain ⟨t,ht,h₁⟩ := markEQ_exec M n m (r 5) (r 7)
    (Ne.symm (hn 5)) (Ne.symm (hm 5)) (Ne.symm (hn 7)) (Ne.symm (hm 7))
    (role_ne r (by decide)) h.scratch_zero
  let P := M.setScalar (r 5) (if M.scalar n = M.scalar m then 1 else 0)
  have ht' : t ≤ 160*(B+2) := by
    have hL := h.left_length
    have hR := h.right_length
    have hsL := h.left_span
    have hsR := h.right_span
    have hf := h.scratch 5
    omega
  by_cases he : M.scalar n = M.scalar m
  · have hPf : P.scalar (r 5) = 1 := by simp [P,he]
    have haP (c : A) : P.array c = M.array c := rfl
    have hiP : P.scalar i = M.scalar i := Registers.scalar_set_ne _ (Ne.symm (hi 5)) _
    have hjP : P.scalar j = M.scalar j := Registers.scalar_set_ne _ (Ne.symm (hj 5)) _
    have hnP : P.scalar n = M.scalar n := Registers.scalar_set_ne _ (Ne.symm (hn 5)) _
    have hmP : P.scalar m = M.scalar m := Registers.scalar_set_ne _ (Ne.symm (hm 5)) _
    have hdata : SpanData r a b i j n m P B :=
      ⟨h.left_size,h.right_size,h.left_length,h.right_length,h.left_values,h.right_values,
        by rw [hiP,hnP]; exact h.left_span,by rw [hjP,hmP]; exact h.right_span,
        fun k => by by_cases hk : k = 5; subst k; rw [hPf]; omega; simpa [P,hk] using h.scratch k,
        by simp [P,h.scratch_zero]⟩
    obtain ⟨Q,u,hu,h₂,haQ,hQ,hiQ,hjQ,hnQ,hfQ⟩ :=
      setup_exec r a b i j n m hi hj hn P B hdata hPf
    obtain ⟨N,v,hv,h₃,_,hNd,hiN,hjN,hrN,hval⟩ := compare_exec r a b Q B hQ
      (by rw [hiQ,hnQ,haQ]; exact hdata.left_span)
      (by rw [hjQ,hnQ,haQ,hnP,he,← hmP]; exact hdata.right_span)
    rw [hiQ,hjQ,hnQ,haQ a,haQ b,hiP,hjP,hnP,haP a,haP b,hfQ] at hval
    rw [hnQ,hnP] at hv
    have hV : v ≤ 201*(B+2)*(B+2) := hv.trans
      (Nat.mul_le_mul_left _ (by have hL := h.left_length; have hsL := h.left_span; omega))
    refine ⟨N,_,?_,RegExec.seq h₁ (RegExec.ifTrue (show 0 < P.scalar (r 5) by omega) (RegExec.seq h₂ h₃)),?_,?_,hNd.scratch_zero⟩
    · have htu : t+1+u ≤ 199*(B+2)*(B+2) := by
        have hlinear : t+1+u ≤ 201*(B+2) := by omega
        have hm' : 201*(B+2) ≤ 199*(B+2)*(B+2) := by
          calc
            _ ≤ 398*(B+2) := Nat.mul_le_mul_right _ (by decide)
            _ = 199*(B+2)*2 := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        exact hlinear.trans hm'
      rw [show 400*(B+2)*(B+2) = 199*(B+2)*(B+2)+201*(B+2)*(B+2) by ring]
      omega
    · simpa [he] using hval
    · intro k
      have hL := h.left_length
      have hR := h.right_length
      have hsL := h.left_span
      have hsR := h.right_span
      rw [hiQ,hnQ,hiP,hnP] at hiN
      rw [hjQ,hnQ,hjP,hnP,he] at hjN
      have h1 := hNd.scratch_left
      have h2 := hNd.scratch_right
      have h3 := hNd.overall_flag
      have h4 := hNd.cell_flag
      have h5 := hNd.scratch_zero
      fin_cases k <;> simp_all <;> omega
  · have hPf : P.scalar (r 5) = 0 := by simp [P,he]
    refine ⟨P,_,?_,RegExec.seq h₁ (RegExec.ifFalse hPf (RegExec.skip P)),by simp [hPf,he],?_,by simp [P,h.scratch_zero]⟩
    · have hlin : t+2 ≤ 400*(B+2) := by omega
      exact hlin.trans (Nat.le_mul_of_pos_right _ (by omega))
    · intro k
      by_cases hk : k = 5
      · subst k; simp [hPf]
      · simpa [P,hk] using h.scratch k

end TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterSlice
