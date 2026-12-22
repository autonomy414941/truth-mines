module

public import TruthMines.Core.Complexity.FiniteStackTM2.StackTransfer

/-! # Composition of polynomial-time machines through a finite alphabet

This is the original machine construction used by the gate compiler, on Mathlib's
`Turing.FinTM2` and `Turing.TM2ComputableInPolyTime`. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2

open scoped BigOperators
open Turing StateTransition

def compProg {βΓ : Type} [Inhabited βΓ]
    (tm₁ tm₂ : FinTM2) (out₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (in₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    (tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit) →
      Turing.TM2.Stmt (sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit) ((tm₁.σ × Option βΓ) × tm₂.σ)
  | Sum.inl l₁ =>
      embedStmtL (Γ₂ := tm₂.Γ) (σ₂ := tm₂.σ) id (Sum.inr (Sum.inl false))
        (embedStmtL (Γ₂ := fun _ : Unit => βΓ) (σ₂ := Option βΓ) Sum.inl
          (Sum.inr (Sum.inl false)) (tm₁.m l₁))
  | Sum.inr (Sum.inl false) =>
      revTransferStmt
        (Γ := sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (Sum.inl (Sum.inl tm₁.k₁)) (Sum.inl (Sum.inr ())) out₁.toFun (default : βΓ)
        (fun v => v.1.2) (fun v o => ((v.1.1, o), v.2))
        (Sum.inr (Sum.inl false)) (Sum.inr (Sum.inl true))
  | Sum.inr (Sum.inl true) =>
      revTransferStmt
        (Γ := sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ)
        (Sum.inl (Sum.inr ())) (Sum.inr tm₂.k₀) in₂.invFun (in₂.invFun (default : βΓ))
        (fun v => v.1.2.map in₂.invFun)
        (fun v o => ((v.1.1, o.map in₂.toFun), v.2))
        (Sum.inr (Sum.inl true)) (Sum.inr (Sum.inr (Sum.inl tm₂.main)))
  | Sum.inr (Sum.inr (Sum.inl l₂)) =>
      embedStmtR (Γ₁ := sumΓ tm₁.Γ (fun _ : Unit => βΓ)) (σ₁ := tm₁.σ × Option βΓ)
        (fun l => Sum.inr (Sum.inr (Sum.inl l))) (Sum.inr (Sum.inr (Sum.inr ()))) (tm₂.m l₂)
  | Sum.inr (Sum.inr (Sum.inr ())) => .halt

abbrev compFinTM2 {βΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    (tm₁ tm₂ : FinTM2) (out₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (in₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) : FinTM2 :=
  letI : DecidableEq tm₁.K := tm₁.kDecidableEq
  letI : Fintype tm₁.K := tm₁.kFin
  letI : Fintype tm₁.Λ := tm₁.ΛFin
  letI : Fintype tm₁.σ := tm₁.σFin
  letI : DecidableEq tm₂.K := tm₂.kDecidableEq
  letI : Fintype tm₂.K := tm₂.kFin
  letI : Fintype tm₂.Λ := tm₂.ΛFin
  letI : Fintype tm₂.σ := tm₂.σFin
  let Γ_all : ((tm₁.K ⊕ Unit) ⊕ tm₂.K) → Type :=
    sumΓ (sumΓ tm₁.Γ (fun _ : Unit => βΓ)) tm₂.Γ
  letI : Fintype (Γ_all (Sum.inl (Sum.inl tm₁.k₀))) := tm₁.Γk₀Fin
  { K := (tm₁.K ⊕ Unit) ⊕ tm₂.K
    k₀ := Sum.inl (Sum.inl tm₁.k₀)
    k₁ := Sum.inr tm₂.k₁
    Γ := Γ_all
    Λ := tm₁.Λ ⊕ Bool ⊕ tm₂.Λ ⊕ Unit
    main := Sum.inl tm₁.main
    σ := (tm₁.σ × Option βΓ) × tm₂.σ
    initialState := ((tm₁.initialState, none), tm₂.initialState)
    m := compProg tm₁ tm₂ out₁ in₂ }

/-- General polynomial-time composition of any two `TM2ComputableInPolyTime` functions across a
finite intermediate alphabet `βΓ`. -/
noncomputable def compComputableInPolyTime
    {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hf.time + (Polynomial.C 2 * outLenPoly hf + Polynomial.C 3) +
    hg.time.comp (outLenPoly hf)
  outputsFun a := by
    let _ : DecidableEq hf.tm.K := hf.tm.kDecidableEq
    let _ : DecidableEq hg.tm.K := hg.tm.kDecidableEq
    have out1 := hf.outputsFun a
    have out2 := hg.outputsFun (f a)
    let in1 : List (hf.tm.Γ hf.tm.k₀) := List.map hf.inputAlphabet.invFun (ea a)
    let midB : List βΓ := eb (f a)
    let mid1 : List (hf.tm.Γ hf.tm.k₁) := List.map hf.outputAlphabet.invFun midB
    let mid2 : List (hg.tm.Γ hg.tm.k₀) := List.map hg.inputAlphabet.invFun midB
    let outG : List (hg.tm.Γ hg.tm.k₁) := List.map hg.outputAlphabet.invFun (ec (g (f a)))
    let lbl2a : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inl false)
    let lbl2b : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inl true)
    let lblDone : hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ ⊕ Unit := Sum.inr (Sum.inr (Sum.inr ()))
    let emptyBuf : ∀ _ : Unit, List βΓ := fun _ => []
    let emptyG : ∀ k : hg.tm.K, List (hg.tm.Γ k) := fun _ => []
    let prog := compProg hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet
    have hinit_stk :
        (initList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1).stk =
          sumStk (sumStk (initList hf.tm in1).stk emptyBuf) emptyG := by
      funext k
      rcases k with (k₁ | _) | k₂
      · by_cases hk : k₁ = hf.tm.k₀
        · subst hk
          have h1 := initList_stk_eq
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk]
        · have hne : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
              Sum.inl (Sum.inl hf.tm.k₀) := by simp [hk]
          have h1 := initList_stk_ne
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk, initList_stk_ne hf.tm in1 hk]
      · have hne : (Sum.inl (Sum.inr ()) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
            Sum.inl (Sum.inl hf.tm.k₀) := by simp
        exact initList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
      · have hne : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠
            Sum.inl (Sum.inl hf.tm.k₀) := by simp
        exact initList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1 hne
    -- Phase 1: direct `k`-step induction tracking `hf.tm` on active configurations!
    have hsim1 : ∀ (k : ℕ) (ck : Turing.TM2.Cfg hf.tm.Γ hf.tm.Λ hf.tm.σ),
        (flip bind (Turing.TM2.step hf.tm.m))^[k] (some (initList hf.tm in1)) = some ck →
        (flip bind (Turing.TM2.step prog))^[k]
          (some { l := some (Sum.inl hf.tm.main)
                  var := ((hf.tm.initialState, none), hg.tm.initialState)
                  stk := sumStk (sumStk (initList hf.tm in1).stk emptyBuf) emptyG }) =
        some { l := Option.casesOn ck.l (some lbl2a) (fun l₁ => some (Sum.inl l₁))
               var := ((ck.var, none), hg.tm.initialState)
               stk := sumStk (sumStk ck.stk emptyBuf) emptyG } := by
      intro k
      induction k with
      | zero =>
          intro ck h0
          rw [Function.iterate_zero_apply] at h0
          injection h0 with h0'
          rw [← h0']; rfl
      | succ m ih =>
          intro ck hsucc
          rw [Nat.add_comm m 1, Function.iterate_add_apply] at hsucc
          rcases hfm : (flip bind (Turing.TM2.step hf.tm.m))^[m] (some (initList hf.tm in1))
              with _ | ⟨_ | lm, vm, Sm⟩
          · rw [hfm, Function.iterate_one, flip_bind_none] at hsucc; cases hsucc
          · rw [hfm, Function.iterate_one, flip_bind_some] at hsucc
            cases hsucc
          · have ihm := ih ⟨some lm, vm, Sm⟩ hfm
            rw [Nat.add_comm m 1, Function.iterate_add_apply, ihm,
              Function.iterate_one, flip_bind_some]
            rw [hfm, Function.iterate_one, flip_bind_some] at hsucc
            dsimp only [Turing.TM2.step] at hsucc ⊢
            injection hsucc with hck
            dsimp only [prog, compProg, lbl2a]
            rw [stepAux_embedStmtL (Γ₂ := hg.tm.Γ) (σ₂ := hg.tm.σ) id
                  (Sum.inr (Sum.inl false)) _
                  (vm, none) hg.tm.initialState (sumStk Sm emptyBuf) emptyG,
                stepAux_embedStmtL (Γ₂ := fun _ : Unit => βΓ) (σ₂ := Option βΓ) Sum.inl
                  (Sum.inr (Sum.inl false)) (hf.tm.m lm) vm none Sm emptyBuf,
                hck]
            cases ck.l <;> rfl
    have hp1 := hsim1 out1.steps (haltList hf.tm mid1) out1.evals_in_steps
    have hp1_pre := congrArg
      (fun S => (flip bind (Turing.TM2.step prog))^[out1.steps]
        (some { l := some (Sum.inl hf.tm.main)
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := S }))
      hinit_stk
    let hp1' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        (initList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) in1)
        (some { l := some lbl2a
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := sumStk (sumStk (haltList hf.tm mid1).stk emptyBuf) emptyG }) :=
      ⟨out1.steps, hp1_pre.trans hp1⟩
    -- Phase 2a: transfer `Sum.inl (Sum.inl hf.tm.k₁)` -> `Sum.inl (Sum.inr ())`.
    let k_f1 : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inl (Sum.inl hf.tm.k₁)
    let k_buf : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inl (Sum.inr ())
    let k_g0 : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K := Sum.inr hg.tm.k₀
    let S_p1 := sumStk (sumStk (haltList hf.tm mid1).stk emptyBuf) emptyG
    have hp2a := revTransfer_evals prog k_f1 k_buf (by simp [k_f1, k_buf])
      hf.outputAlphabet.toFun (default : βΓ) (fun v => v.1.2) (fun v o => ((v.1.1, o), v.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl) lbl2a lbl2b rfl
      mid1 ((hf.tm.initialState, none), hg.tm.initialState) S_p1 rfl
      (by simp [S_p1, k_f1])
    have hmid1_map : mid1.map hf.outputAlphabet.toFun = midB := by
      simp [mid1, List.map_map, Function.comp_def]
    have hbuf0 : S_p1 k_buf = [] := rfl
    rw [hbuf0, List.append_nil, hmid1_map, show mid1.length = midB.length by simp [mid1]] at hp2a
    let hp2a' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lbl2a
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := S_p1 }
        (some { l := some lbl2b
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := Function.update (Function.update S_p1 k_f1 []) k_buf midB.reverse }) :=
      ⟨midB.length + 1, hp2a⟩
    -- Phase 2b: transfer `k_buf` -> `k_g0`.
    let S_p2a := Function.update (Function.update S_p1 k_f1 []) k_buf midB.reverse
    have hp2b := revTransfer_evals prog k_buf k_g0 (by simp [k_buf, k_g0])
      hg.inputAlphabet.invFun (hg.inputAlphabet.invFun (default : βΓ))
      (fun v => v.1.2.map hg.inputAlphabet.invFun)
      (fun v o => ((v.1.1, o.map hg.inputAlphabet.toFun), v.2))
      (fun _ o => by cases o <;> simp)
      (fun _ _ _ => rfl)
      (fun ⟨⟨_, o⟩, _⟩ => by cases o <;> simp)
      lbl2b (Sum.inr (Sum.inr (Sum.inl hg.tm.main))) rfl
      midB.reverse ((hf.tm.initialState, none), hg.tm.initialState) S_p2a rfl
      (Function.update_self ..)
    have hg0_empty : S_p2a k_g0 = [] := by
      dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyG]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
    have hrev_map : (midB.reverse.map hg.inputAlphabet.invFun).reverse = mid2 := by
      rw [← List.map_reverse, List.reverse_reverse]
    rw [hg0_empty, List.append_nil, List.length_reverse, hrev_map] at hp2b
    let emptyL : ∀ k : hf.tm.K ⊕ Unit, List (sumΓ hf.tm.Γ (fun _ => βΓ) k) := fun _ => []
    have hstk_p2b : Function.update (Function.update S_p2a k_buf []) k_g0 mid2 =
        sumStk emptyL (initList hg.tm mid2).stk := by
      funext k
      rcases k with (k₁ | _) | k₂
      · by_cases hk1 : k₁ = hf.tm.k₁
        · subst hk1; dsimp [S_p2a, k_g0, k_buf, k_f1, emptyL]; simp [Function.update]
        · dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyL]
          have h1 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₀ := by simp
          have h2 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inr ()) := by simp
          have h3 : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inl hf.tm.k₁) := by simp [hk1]
          simp [Function.update, h1, h2, h3, haltList_stk_ne hf.tm mid1 hk1]
      · dsimp [S_p2a, k_g0, k_buf, emptyL]; simp [Function.update]
      · by_cases hk2 : k₂ = hg.tm.k₀
        · subst hk2; simp [k_g0, Function.update]
        · dsimp [S_p2a, S_p1, k_g0, k_buf, k_f1, emptyG]
          have h1 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₀ := by simp [hk2]
          have h2 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inr ()) := by simp
          have h3 : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inl (Sum.inl hf.tm.k₁) := by simp
          simp [Function.update, h1, h2, h3, initList_stk_ne hg.tm mid2 hk2]
    rw [hstk_p2b] at hp2b
    let hp2b' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lbl2b
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := S_p2a }
        (some { l := some (Sum.inr (Sum.inr (Sum.inl hg.tm.main)))
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := sumStk emptyL (initList hg.tm mid2).stk }) :=
      ⟨midB.length + 1, hp2b⟩
    -- Phase 3: simulate `hg.tm` via `evalsTo_embedStmtR`, plus 1 final halt step!
    have hp3 := evalsTo_embedStmtR hg.tm prog (fun l => Sum.inr (Sum.inr (Sum.inl l))) lblDone
      (fun _ => rfl) out2.steps (initList hg.tm mid2) (haltList hg.tm outG)
      (hf.tm.initialState, none) emptyL rfl out2.evals_in_steps
    have hhalt_stk : sumStk emptyL (haltList hg.tm outG).stk =
        (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk := by
      funext k
      rcases k with (k₁ | _) | k₂
      · have hne : (Sum.inl (Sum.inl k₁) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp
        exact (haltList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne).symm
      · have hne : (Sum.inl (Sum.inr ()) : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp
        exact (haltList_stk_ne
          (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne).symm
      · by_cases hk : k₂ = hg.tm.k₁
        · subst hk
          have h1 := haltList_stk_eq
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk]
        · have hne : (Sum.inr k₂ : (hf.tm.K ⊕ Unit) ⊕ hg.tm.K) ≠ Sum.inr hg.tm.k₁ := by simp [hk]
          have h1 := haltList_stk_ne
            (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG hne
          dsimp only [compFinTM2] at h1
          rw [h1]; simp [sumStk, haltList_stk_ne hg.tm outG hk]
    rw [hhalt_stk] at hp3
    let hp3' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some (Sum.inr (Sum.inr (Sum.inl hg.tm.main)))
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := sumStk emptyL (initList hg.tm mid2).stk }
        (some { l := some lblDone
                var := ((hf.tm.initialState, none), hg.tm.initialState)
                stk := (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk }) :=
      ⟨out2.steps, hp3⟩
    let hp4' : EvalsTo (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet).step
        { l := some lblDone
          var := ((hf.tm.initialState, none), hg.tm.initialState)
          stk := (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG).stk }
        (some (haltList (compFinTM2 hf.tm hg.tm hf.outputAlphabet hg.inputAlphabet) outG)) :=
      ⟨1, rfl⟩
    let evAll := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq hp1' hp2a') hp2b') hp3') hp4'
    have hmid_le : midB.length ≤ (outLenPoly hf).eval (ea a).length :=
      tm2ComputableInPolyTime_output_length_le hf a
    have hs1 : out1.steps ≤ hf.time.eval (ea a).length := out1.steps_le_m
    have hs2 : out2.steps ≤ hg.time.eval midB.length := out2.steps_le_m
    have hs2' : out2.steps ≤ (hg.time.comp (outLenPoly hf)).eval (ea a).length := by
      rw [Polynomial.eval_comp]
      exact le_trans hs2 (poly_eval_mono hg.time hmid_le)
    refine ⟨evAll, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp only [evAll, evalsTo_seq, EvalsTo.trans, hp1', hp2a', hp2b', hp3', hp4']
    omega

end TruthMines.Core.Complexity.FiniteStackTM2
end
