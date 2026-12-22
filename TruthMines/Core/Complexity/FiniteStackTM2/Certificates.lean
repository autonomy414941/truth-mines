module

public import TruthMines.Core.Complexity.FiniteStackTM2.Composition

/-! # Finite-work-alphabet certificates, symbol mapping and change of encoding

This is the original machine construction used by the gate compiler, on Mathlib's
`Turing.FinTM2` and `Turing.TM2ComputableInPolyTime`. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2

open scoped BigOperators
open Turing StateTransition

inductive MapStk : Type
  | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype MapStk where
  elems := {.s0, .s1, .s2}
  complete x := by cases x <;> simp

abbrev mapStkΓ (αΓ βΓ : Type) : MapStk → Type
  | .s0 => αΓ
  | .s1 => βΓ
  | .s2 => βΓ

def mapListProg {αΓ βΓ : Type} [Inhabited βΓ] (g : αΓ → βΓ) :
    MapStk → Turing.TM2.Stmt (mapStkΓ αΓ βΓ) MapStk (Option βΓ)
  | .s0 => revTransferStmt (Γ := mapStkΓ αΓ βΓ) .s0 .s1 g (default : βΓ) id (fun _ o => o) .s0 .s1
  | .s1 => revTransferStmt (Γ := mapStkΓ αΓ βΓ) .s1 .s2 id (default : βΓ) id (fun _ o => o) .s1 .s2
  | .s2 => .halt

abbrev mapListFinTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := mapStkΓ αΓ βΓ
  Λ := MapStk
  main := .s0
  σ := Option βΓ
  initialState := none
  Γk₀Fin := ‹Fintype αΓ›
  m := mapListProg g

/-- Linear-time `FinTM2` (with finite stack alphabets on all stacks) computing `List.map g`
for any symbol map `g : αΓ → βΓ` between finite alphabets. -/
noncomputable def mapListComputableInPolyTime
    {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) where
  tm := mapListFinTM2 g
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun xs := by
    let prog := mapListProg g
    let in0 : List αΓ := List.map (Equiv.refl αΓ).invFun xs
    let out0 : List βΓ := List.map (Equiv.refl βΓ).invFun (xs.map g)
    have hin0 : in0 = xs := List.map_id xs
    have hout0 : out0 = xs.map g := List.map_id (xs.map g)
    have h0_stk : (initList (mapListFinTM2 g) in0).stk .s0 = xs := by
      have h1 := initList_stk_eq (mapListFinTM2 g) in0
      dsimp only [mapListFinTM2] at h1
      exact h1.trans hin0
    have hp1 := revTransfer_evals prog .s0 .s1 (by decide) g (default : βΓ) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s0 .s1 rfl
      xs none (initList (mapListFinTM2 g) in0).stk rfl h0_stk
    have h1_empty : (initList (mapListFinTM2 g) in0).stk .s1 = [] := rfl
    rw [h1_empty, List.append_nil] at hp1
    let S1 := Function.update (Function.update (initList (mapListFinTM2 g) in0).stk .s0 []) .s1
      (xs.map g).reverse
    have hp2 := revTransfer_evals prog .s1 .s2 (by decide) id (default : βΓ) id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s1 .s2 rfl
      (xs.map g).reverse none S1 rfl (Function.update_self ..)
    have h2_empty : S1 .s2 = [] := rfl
    rw [h2_empty, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
      List.length_map] at hp2
    have hstk_end : Function.update (Function.update S1 .s1 []) .s2 (xs.map g) =
        (haltList (mapListFinTM2 g) out0).stk := by
      funext k
      cases k <;> simp [S1, mapListFinTM2, haltList, Function.update, hout0]
    rw [hstk_end] at hp2
    let ev1 : EvalsTo (mapListFinTM2 g).step (initList (mapListFinTM2 g) in0)
        (some ⟨some .s1, none, S1⟩) := ⟨xs.length + 1, hp1⟩
    let ev2 : EvalsTo (mapListFinTM2 g).step ⟨some .s1, none, S1⟩
        (some ⟨some .s2, none, (haltList (mapListFinTM2 g) out0).stk⟩) := ⟨xs.length + 1, hp2⟩
    let ev3 : EvalsTo (mapListFinTM2 g).step
        ⟨some .s2, none, (haltList (mapListFinTM2 g) out0).stk⟩
        (some (haltList (mapListFinTM2 g) out0)) := ⟨1, rfl⟩
    refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      id_eq]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
    omega

/-- Strengthened polynomial-time `TM2` computability certificate packaging Mathlib's
`Turing.TM2ComputableInPolyTime` together with `Fintype` witnesses for **every** internal stack
`k : tm.K` (not merely `tm.k₀`). -/
structure FinStackTM2ComputableInPolyTime {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Type 1 where
  toTM2 : TM2ComputableInPolyTime ea eb f
  stkAlphabetFin : ∀ k : toTM2.tm.K, Fintype (toTM2.tm.Γ k)

abbrev sumΓFintype {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (h₁ : ∀ k, Fintype (Γ₁ k)) (h₂ : ∀ k, Fintype (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, Fintype (sumΓ Γ₁ Γ₂ k)
  | Sum.inl k => h₁ k
  | Sum.inr k => h₂ k

noncomputable def compFinStackTM2
    {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : FinStackTM2ComputableInPolyTime ea eb f)
    (hg : FinStackTM2ComputableInPolyTime eb ec g) :
    FinStackTM2ComputableInPolyTime ea ec (g ∘ f) where
  toTM2 := compComputableInPolyTime hf.toTM2 hg.toTM2
  stkAlphabetFin :=
    sumΓFintype (sumΓFintype hf.stkAlphabetFin (fun _ => inferInstance)) hg.stkAlphabetFin

noncomputable def mapListFinStackTM2
    {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (g : αΓ → βΓ) :
    FinStackTM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.map g) where
  toTM2 := mapListComputableInPolyTime g
  stkAlphabetFin
    | .s0 => ‹Fintype αΓ›
    | .s1 => ‹Fintype βΓ›
    | .s2 => ‹Fintype βΓ›

/-- Transport a `TM2ComputableInPolyTime` certificate along matching serialized inputs/outputs. -/
noncomputable def tm2Reencode
    {α₁ α₂ β₁ β₂ αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : TM2ComputableInPolyTime ea₁ eb₁ f₁)
    (castIn : α₂ → α₁)
    (h_in : ∀ a₂, ea₁ (castIn a₂) = ea₂ a₂)
    (h_out : ∀ a₂, eb₁ (f₁ (castIn a₂)) = eb₂ (f₂ a₂)) :
    TM2ComputableInPolyTime ea₂ eb₂ f₂ where
  tm := hf.tm
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hf.outputAlphabet
  time := hf.time
  outputsFun a₂ := by
    simpa only [h_in a₂, h_out a₂] using hf.outputsFun (castIn a₂)

noncomputable def finStackReencode
    {α₁ α₂ β₁ β₂ αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ}
    {eb₁ : β₁ → List βΓ} {eb₂ : β₂ → List βΓ}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : FinStackTM2ComputableInPolyTime ea₁ eb₁ f₁)
    (castIn : α₂ → α₁)
    (h_in : ∀ a₂, ea₁ (castIn a₂) = ea₂ a₂)
    (h_out : ∀ a₂, eb₁ (f₁ (castIn a₂)) = eb₂ (f₂ a₂)) :
    FinStackTM2ComputableInPolyTime ea₂ eb₂ f₂ where
  toTM2 := tm2Reencode hf.toTM2 castIn h_in h_out
  stkAlphabetFin := hf.stkAlphabetFin

end TruthMines.Core.Complexity.FiniteStackTM2
end
