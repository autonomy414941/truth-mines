module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured

/-! Basic structured stack macros used by the arithmetic interpreter.
Every cost is measured in the exact symbol-step semantics of Structured,
hence in actual compiled TM2 steps. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K Γ : Type} [DecidableEq K]

/-- Erase a stack by single-symbol removals. -/
def clear (s : K) : Cmd K Γ :=
  .loop s Option.isSome (.pop s)

/-- Transfer all symbols one by one, reversing their order. -/
def reverseMove (s t : K) : Cmd K Γ :=
  .loop s Option.isSome (.move s t)

theorem clear_exec (s : K) (S : K → List Γ) :
    Exec (clear s) S (update S s []) (2 * (S s).length + 1) := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
      have he : update S s [] = S := by
        funext k
        by_cases hk : k = s <;> simp [hk, hxs]
      rw [he]
      exact Exec.loopFalse (by simp [hxs])
  | cons a xs ih =>
      let S' := update S s (S s).tail
      have hS' : S' s = xs := by simp [S', hxs]
      have hr := ih S' hS'
      have he : update S' s [] = update S s [] := by simp [S']
      rw [he] at hr
      have hstep : Exec (.pop s) S S' 1 := Exec.pop _ _
      have h := Exec.loopTrue (show ((S s).head?).isSome = true by simp [hxs]) hstep hr
      simpa only [clear, List.length_cons, show 2 * (xs.length + 1) + 1 = 1 + 1 + (2 * xs.length + 1) by omega] using h

theorem reverseMove_exec (s t : K) (hne : s ≠ t) (S : K → List Γ) :
    Exec (reverseMove s t) S
      (update (update S s []) t ((S s).reverse ++ S t)) (2 * (S s).length + 1) := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
      have he : update (update S s []) t ([].reverse ++ S t) = S := by
        funext k
        by_cases hk : k = t
        · subst k; simp
        · by_cases hk' : k = s
          · subst k; simp [hne, hxs]
          · simp [hk, hk']
      rw [he]
      exact Exec.loopFalse (by simp [hxs])
  | cons a xs ih =>
      let S' := takeTop S s t true
      have hS' : S' = update (update S s xs) t (a :: S t) := by
        simp [S', takeTop, hxs, Ne.symm hne]
      have hs : S' s = xs := by simp [hS', hne]
      have ht : S' t = a :: S t := by simp [hS']
      have hr := ih S' hs
      have he : update (update S' s []) t (xs.reverse ++ S' t) =
          update (update S s []) t ((a :: xs).reverse ++ S t) := by
        rw [ht, hS']
        funext k
        by_cases hk : k = t
        · subst k; simp [List.reverse_cons, List.append_assoc]
        · by_cases hk' : k = s <;> simp [hk, hk', hne]
      rw [he] at hr
      have h := Exec.loopTrue (show ((S s).head?).isSome = true by simp [hxs])
        (Exec.move s t S) hr
      simpa only [reverseMove, List.length_cons, show 2 * (xs.length + 1) + 1 = 1 + 1 + (2 * xs.length + 1) by omega] using h

/-- Copy a single symbol from a stack to the destination, then move it
to the recovery stack. The latter step restores the original ordering
when applied to the reversed input. -/
def restoreCopy (tmp src dst : K) : Cmd K Γ :=
  .loop tmp Option.isSome (.seq (.copyTop tmp dst) (.move tmp src))

theorem restoreCopy_exec (tmp src dst : K) (hts : tmp ≠ src)
    (htd : tmp ≠ dst) (hsd : src ≠ dst) (S : K → List Γ) :
    Exec (restoreCopy tmp src dst) S
      (update (update (update S tmp []) src ((S tmp).reverse ++ S src))
        dst ((S tmp).reverse ++ S dst)) (3 * (S tmp).length + 1) := by
  generalize hxs : S tmp = xs
  induction xs generalizing S with
  | nil =>
      have he : update (update (update S tmp []) src ([].reverse ++ S src))
          dst ([].reverse ++ S dst) = S := by
        funext k
        by_cases hk : k = dst
        · subst k; simp
        · by_cases hk' : k = src
          · subst k; simp [hk]
          · by_cases hk'' : k = tmp
            · subst k; simp [hts, htd, hxs]
            · simp [hk, hk', hk'']
      rw [he]
      exact Exec.loopFalse (by simp [hxs])
  | cons a xs ih =>
      let S₁ := takeTop S tmp dst false
      let S' := takeTop S₁ tmp src true
      have hS₁ : S₁ = update S dst (a :: S dst) := by simp [S₁, takeTop, hxs]
      have h₁tmp : S₁ tmp = a :: xs := by simp [hS₁, htd, hxs]
      have h₁src : S₁ src = S src := by simp [hS₁, hsd]
      have hS' : S' = update (update (update S dst (a :: S dst)) tmp xs)
          src (a :: S src) := by
        unfold S' takeTop
        rw [h₁tmp]
        simp [hS₁, Ne.symm hts, hsd]
      have htmp : S' tmp = xs := by simp [hS', hts]
      have hsrc : S' src = a :: S src := by simp [hS']
      have hdst : S' dst = a :: S dst := by simp [hS', Ne.symm hsd, Ne.symm htd]
      have hr := ih S' htmp
      have he : update (update (update S' tmp []) src (xs.reverse ++ S' src))
          dst (xs.reverse ++ S' dst) =
          update (update (update S tmp []) src ((a :: xs).reverse ++ S src))
            dst ((a :: xs).reverse ++ S dst) := by
        rw [hsrc, hdst, hS']
        funext k
        by_cases hk : k = dst
        · subst k; simp [List.reverse_cons, List.append_assoc]
        · by_cases hk' : k = src
          · subst k; simp [hk, List.reverse_cons, List.append_assoc]
          · by_cases hk'' : k = tmp <;> simp [hk, hk', hk'', hts, htd]
      rw [he] at hr
      have hstep : Exec (.seq (.copyTop tmp dst) (.move tmp src)) S S' (1 + 1) :=
        Exec.seq (Exec.copyTop tmp dst S) (Exec.move tmp src S₁)
      have h := Exec.loopTrue (show ((S tmp).head?).isSome = true by simp [hxs]) hstep hr
      simpa only [restoreCopy, List.length_cons, show 3 * (xs.length + 1) + 1 = 1 + (1 + 1) + (3 * xs.length + 1) by omega] using h

/-- Duplicate the whole source while preserving it, with two scratch-
stack loops and no unbounded primitive. -/
def copyStack (src dst tmp : K) : Cmd K Γ :=
  .seq (reverseMove src tmp) (restoreCopy tmp src dst)

theorem copyStack_exec (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp)
    (hdt : dst ≠ tmp) (S : K → List Γ) (hempty : S tmp = []) :
    Exec (copyStack src dst tmp) S (update S dst (S src ++ S dst))
      (5 * (S src).length + 2) := by
  let S' := update (update S src []) tmp ((S src).reverse ++ S tmp)
  have hsrc : S' src = [] := by simp [S', hst]
  have htmp : S' tmp = (S src).reverse := by simp [S', hempty]
  have hdst : S' dst = S dst := by simp [S', hdt, Ne.symm hsd]
  have h₁ := reverseMove_exec src tmp hst S
  have h₂ := restoreCopy_exec tmp src dst (Ne.symm hst) (Ne.symm hdt) hsd S'
  have he : update (update (update S' tmp []) src ((S' tmp).reverse ++ S' src))
      dst ((S' tmp).reverse ++ S' dst) = update S dst (S src ++ S dst) := by
    rw [hsrc, htmp, hdst, List.reverse_reverse, List.append_nil]
    funext k
    by_cases hk : k = dst
    · subst k; simp
    · by_cases hk' : k = src
      · subst k; simp [hk]
      · by_cases hk'' : k = tmp
        · subst k; simp [hk, hk', hempty]
        · simp [S', hk, hk', hk'']
  rw [he, htmp, List.length_reverse] at h₂
  have h := Exec.seq h₁ h₂
  simpa only [copyStack, show 5 * (S src).length + 2 = (2 * (S src).length + 1) + (3 * (S src).length + 1) by omega] using h

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

