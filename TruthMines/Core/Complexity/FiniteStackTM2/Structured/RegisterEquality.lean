module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterModulo
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterFrames

/-! Bounded-magnitude exact equality test on the same actual scalar
register representation used for index and finite-field arithmetic. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def markEQ (x y flag tmp : S) (hyt : y ≠ tmp) (hxt : x ≠ tmp) : RegCmd S A :=
  .seq (markGE x y flag tmp hyt)
    (.seq (.copy x tmp hxt) (.seq (.sub y tmp)
      (.seq (.ifNonzero tmp (.clear flag) .skip) (.clear tmp))))

/-- Equality without converting the data to any larger integer
representation. The temporary register is restored to zero. -/
theorem markEQ_exec (M : Registers S A) (x y flag tmp : S)
    (hxf : x ≠ flag) (hyf : y ≠ flag) (hxt : x ≠ tmp) (hyt : y ≠ tmp)
    (hft : flag ≠ tmp) (ht : M.scalar tmp = 0) :
    ∃ t ≤ 40*(M.scalar x+M.scalar y+M.scalar flag+3),
      RegExec (markEQ x y flag tmp hyt hxt) M
        (M.setScalar flag (if M.scalar x = M.scalar y then 1 else 0)) t := by
  obtain ⟨n,hn,h₁⟩ := markGE_exec M x y flag tmp hxt hyt hft ht
  let N₁ := M.setScalar flag (if M.scalar y ≤ M.scalar x then 1 else 0)
  have h1x : N₁.scalar x = M.scalar x := Registers.scalar_set_ne _ hxf _
  have h1y : N₁.scalar y = M.scalar y := Registers.scalar_set_ne _ hyf _
  have h1t : N₁.scalar tmp = 0 := by rw [Registers.scalar_set_ne _ (Ne.symm hft),ht]
  have h1f : N₁.scalar flag = (if M.scalar y ≤ M.scalar x then 1 else 0) := by simp [N₁]
  let N₂ := N₁.setScalar tmp (M.scalar x)
  have h₂ := RegExec.copy N₁ x tmp hxt
  rw [h1x,h1t] at h₂
  have h2y : N₂.scalar y = M.scalar y := by rw [Registers.scalar_set_ne _ hyt,h1y]
  have h2t : N₂.scalar tmp = M.scalar x := by simp [N₂]
  have h₃ := RegExec.sub N₂ y tmp
  rw [h2y,h2t] at h₃
  let N₃ := N₂.setScalar tmp (M.scalar x-M.scalar y)
  have h3t : N₃.scalar tmp = M.scalar x-M.scalar y := by simp [N₃]
  have h3f : N₃.scalar flag = (if M.scalar y ≤ M.scalar x then 1 else 0) := by
    rw [Registers.scalar_set_ne _ hft,Registers.scalar_set_ne _ hft,h1f]
  let b := if M.scalar x = M.scalar y then 1 else 0
  let N₄ := N₃.setScalar flag b
  have h₄ : ∃ m ≤ 4,
      RegExec (.ifNonzero tmp (.clear flag) .skip) N₃ N₄ m := by
    by_cases hp : M.scalar y < M.scalar x
    · have hpos : 0 < N₃.scalar tmp := by rw [h3t]; omega
      have hb : b = 0 := by simp [b,show M.scalar x ≠ M.scalar y by omega]
      have hh := RegExec.clear N₃ flag
      rw [h3f,ite_eq_left (show M.scalar y ≤ M.scalar x by omega)] at hh
      exact ⟨4,le_rfl,by simpa [N₄,hb] using
        (RegExec.ifTrue (q := (.skip : RegCmd S A)) hpos hh)⟩
    · have hzero : N₃.scalar tmp = 0 := by rw [h3t]; omega
      have hb : N₃.scalar flag = b := by
        rw [h3f]
        by_cases he : M.scalar x = M.scalar y
        · simp [b,he]
        · simp [b,he,show ¬M.scalar y ≤ M.scalar x by omega]
      have he : N₄ = N₃ := by dsimp [N₄]; rw [← hb,Registers.setScalar_self]
      rw [he]
      exact ⟨2,by decide,RegExec.ifFalse hzero (RegExec.skip N₃)⟩
  obtain ⟨m,hm,h₄⟩ := h₄
  have h4t : N₄.scalar tmp = M.scalar x-M.scalar y := by
    rw [Registers.scalar_set_ne _ (Ne.symm hft),h3t]
  have h₅ := RegExec.clear N₄ tmp
  rw [h4t] at h₅
  have he : N₄.setScalar tmp 0 = M.setScalar flag b := by
    dsimp [N₄,N₃,N₂,N₁]
    simp only [Registers.setScalar_idem]
    rw [Registers.setScalar_comm (M.setScalar flag _) (Ne.symm hft)]
    simp only [Registers.setScalar_idem]
    rw [Registers.setScalar_comm M hft,← ht,Registers.setScalar_self]
  rw [he] at h₅
  refine ⟨_,?_ ,RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ (RegExec.seq h₄ h₅)))⟩
  omega

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
