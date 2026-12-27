module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StackMacros
public import Mathlib.Data.List.Basic

/-! Unary bounded-magnitude arithmetic on the same structured finite
stack machine. A prime residue is represented by a unary stack;
because the moduli have linear magnitude, these operations have
polynomial actual machine cost. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K Γ : Type} [DecidableEq K]

/-- Subtract the length of a temporary unary stack from the target,
saturating at zero and consuming the temporary. -/
def drainSubtract (tmp dst : K) : Cmd K Γ :=
  .loop tmp Option.isSome (.seq (.pop tmp) (.pop dst))

theorem drainSubtract_exec (tmp dst : K) (hne : tmp ≠ dst)
    (a : Γ) (m n : ℕ) (S : K → List Γ)
    (hm : S tmp = List.replicate m a) (hn : S dst = List.replicate n a) :
    Exec (drainSubtract tmp dst) S
      (update (update S tmp []) dst (List.replicate (n-m) a)) (3*m+1) := by
  induction m generalizing n S with
  | zero =>
      have he : update (update S tmp []) dst (List.replicate (n-0) a) = S := by
        funext k
        by_cases hk : k = dst
        · subst k; simp [hn]
        · by_cases hk' : k = tmp
          · subst k; simp [hne, hm]
          · simp [hk, hk']
      rw [he]
      exact Exec.loopFalse (by simp [hm])
  | succ m ih =>
      let S₁ := update S tmp (S tmp).tail
      let S' := update S₁ dst (S₁ dst).tail
      have h₁dst : S₁ dst = S dst := by simp [S₁, Ne.symm hne]
      have h'tmp : S' tmp = List.replicate m a := by simp [S', S₁, hm, hne]
      have h'dst : S' dst = List.replicate (n-1) a := by simp [S', h₁dst, hn]
      have hr := ih (n-1) S' h'tmp h'dst
      have he : update (update S' tmp []) dst (List.replicate (n-1-m) a) =
          update (update S tmp []) dst (List.replicate (n-(m+1)) a) := by
        rw [show n-1-m = n-(m+1) by omega]
        funext k
        by_cases hk : k = dst
        · subst k; simp
        · by_cases hk' : k = tmp
          · subst k; simp [hne]
          · simp [S', S₁, hk, hk']
      rw [he] at hr
      have hstep : Exec (.seq (.pop tmp) (.pop dst)) S S' (1+1) :=
        Exec.seq (Exec.pop tmp S) (Exec.pop dst S₁)
      have h := Exec.loopTrue (show ((S tmp).head?).isSome = true by simp [hm]) hstep hr
      simpa only [drainSubtract, show 3*(m+1)+1 = 1+(1+1)+(3*m+1) by omega] using h

/-- Add a unary source into a destination, preserving the source unless
it is itself the destination. The two temporary stacks are empty at
entry and again at return. -/
def addUnary (src dst tmp scratch : K) : Cmd K Γ :=
  .seq (copyStack src tmp scratch) (reverseMove tmp dst)

theorem addUnary_exec (src dst tmp scratch : K)
    (hst : src ≠ tmp) (hss : src ≠ scratch) (hts : tmp ≠ scratch) (htd : tmp ≠ dst)
    (a : Γ) (m n : ℕ) (S : K → List Γ)
    (hm : S src = List.replicate m a) (hn : S dst = List.replicate n a)
    (ht : S tmp = []) (hs : S scratch = []) :
    Exec (addUnary src dst tmp scratch) S
      (update S dst (List.replicate (m+n) a)) (7*m+3) := by
  let S' := update S tmp (S src ++ S tmp)
  have h₁ := copyStack_exec src tmp scratch hst hss hts S hs
  have h₂ := reverseMove_exec tmp dst htd S'
  have htmp : S' tmp = List.replicate m a := by simp [S', hm, ht]
  have hdst : S' dst = List.replicate n a := by simp [S', Ne.symm htd, hn]
  have he : update (update S' tmp []) dst ((S' tmp).reverse ++ S' dst) =
      update S dst (List.replicate (m+n) a) := by
    rw [htmp, hdst, List.reverse_replicate, ← List.replicate_add]
    have hh : update S' tmp [] = S := by
      dsimp [S']
      rw [update_idem, ← ht, update_eq_self]
    rw [hh]
  rw [he, htmp, List.length_replicate] at h₂
  rw [show (S src).length = m by simp [hm]] at h₁
  have h := Exec.seq h₁ h₂
  simpa only [addUnary, show 7*m+3 = (5*m+2)+(2*m+1) by omega] using h

/-- Saturating subtraction, with the source untouched unless it is also
the destination. -/
def subUnary (src dst tmp scratch : K) : Cmd K Γ :=
  .seq (copyStack src tmp scratch) (drainSubtract tmp dst)

theorem subUnary_exec (src dst tmp scratch : K)
    (hst : src ≠ tmp) (hss : src ≠ scratch) (hts : tmp ≠ scratch) (htd : tmp ≠ dst)
    (a : Γ) (m n : ℕ) (S : K → List Γ)
    (hm : S src = List.replicate m a) (hn : S dst = List.replicate n a)
    (ht : S tmp = []) (hs : S scratch = []) :
    Exec (subUnary src dst tmp scratch) S
      (update S dst (List.replicate (n-m) a)) (8*m+3) := by
  let S' := update S tmp (S src ++ S tmp)
  have h₁ := copyStack_exec src tmp scratch hst hss hts S hs
  have htmp : S' tmp = List.replicate m a := by simp [S', hm, ht]
  have hdst : S' dst = List.replicate n a := by simp [S', Ne.symm htd, hn]
  have h₂ := drainSubtract_exec tmp dst htd a m n S' htmp hdst
  have he : update (update S' tmp []) dst (List.replicate (n-m) a) =
      update S dst (List.replicate (n-m) a) := by
    have hh : update S' tmp [] = S := by
      dsimp [S']
      rw [update_idem, ← ht, update_eq_self]
    rw [hh]
  rw [he] at h₂
  rw [show (S src).length = m by simp [hm]] at h₁
  have h := Exec.seq h₁ h₂
  simpa only [subUnary, show 8*m+3 = (5*m+2)+(3*m+1) by omega] using h

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

