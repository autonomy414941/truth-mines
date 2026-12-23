module

public import TruthMines.NexpVsCoNexp.Statement

/-!
# The statement is inhabited

A constant checker is a polynomial-time `FinTM2`, so the empty and the full language lie in
`NEXP ∩ coNEXP`.  This only confirms that the definitions in `Statement.lean` can be met by an
explicit machine; it has no bearing on the conjecture.
-/

@[expose] public section

namespace TruthMines.NexpVsCoNexp

open Turing

/-- Stack alphabets of the constant checker: the input stack `false` and the output stack
`true`. -/
abbrev constΓ : Bool → Type
  | false => Option Bool
  | true => Bool

/-- Pop the input stack until it is empty, then push the bit `b` and halt. -/
def constProg (b : Bool) : Unit → TM2.Stmt constΓ Unit Bool := fun _ =>
  .pop false (fun _ o => o.isSome)
    (.branch (fun s => s) (.load (fun _ => false) (.goto fun _ => ()))
      (.push true (fun _ => b) .halt))

/-- The constant checker as a `FinTM2`. -/
abbrev constFinTM2 (b : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := constΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := constProg b

/-- On an empty input stack the constant checker pushes its bit and halts. -/
theorem constProg_step_nil (b : Bool) (S : ∀ k, List (constΓ k)) (hS : S false = [])
    (hT : S true = []) :
    TM2.step (constProg b) ⟨some (), false, S⟩ =
      some ⟨none, false, Function.update (Function.update S false []) true [b]⟩ := by
  simp [TM2.step, constProg, TM2.stepAux, hS, hT]

/-- On a nonempty input stack the constant checker removes the top symbol and loops. -/
theorem constProg_step_cons (b : Bool) (S : ∀ k, List (constΓ k)) (a : Option Bool)
    (l : List (Option Bool)) (hS : S false = a :: l) :
    TM2.step (constProg b) ⟨some (), false, S⟩ =
      some ⟨some (), false, Function.update S false l⟩ := by
  simp [TM2.step, constProg, TM2.stepAux, hS]

/-- The constant checker empties an input stack of length `n` in `n + 1` steps. -/
theorem constProg_run (b : Bool) (l : List (Option Bool)) (S : ∀ k, List (constΓ k))
    (hS : S false = l) (hT : S true = []) :
    (flip bind (TM2.step (constProg b)))^[l.length + 1]
        (some (⟨some (), false, S⟩ : TM2.Cfg constΓ Unit Bool)) =
      some ⟨none, false, Function.update (Function.update S false []) true [b]⟩ := by
  induction l generalizing S with
  | nil => exact constProg_step_nil b S hS hT
  | cons a l ih =>
    have h := ih (Function.update S false l) (Function.update_self ..)
      (by rw [Function.update_of_ne (by decide), hT])
    rw [Function.update_idem] at h
    rw [List.length_cons, Function.iterate_succ_apply]
    show (flip bind (TM2.step (constProg b)))^[l.length + 1]
      (TM2.step (constProg b) ⟨some (), false, S⟩) = _
    rw [constProg_step_cons b S a l hS]
    exact h

/-- The constant function `fun _ => b` on encoded pairs is computable in linear time. -/
noncomputable def constComputable (b : Bool) :
    TM2ComputableInPolyTime pairEncoding bitEncoding (fun _ => b) where
  tm := constFinTM2 b
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun a := by
    have hin : List.map (Equiv.refl (Option Bool)).invFun (pairEncoding a) = pairEncoding a :=
      List.map_id _
    have hout : List.map (Equiv.refl Bool).invFun (bitEncoding b) = [b] := List.map_id _
    refine ⟨⟨(pairEncoding a).length + 1, ?_⟩, ?_⟩
    · have hrun := constProg_run b (pairEncoding a)
        (initList (constFinTM2 b) (pairEncoding a)).stk rfl rfl
      show (flip bind (TM2.step (constProg b)))^[(pairEncoding a).length + 1]
          (some (initList (constFinTM2 b)
            (List.map (Equiv.refl (Option Bool)).invFun (pairEncoding a)))) =
        Option.map (haltList (constFinTM2 b))
          (some (List.map (Equiv.refl Bool).invFun (bitEncoding b)))
      rw [hin, hout]
      refine hrun.trans ?_
      simp only [Option.map_some]
      congr 2
      funext k
      cases k <;> rfl
    · simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- The empty language is in `NEXP`. -/
theorem inNEXP_empty : InNEXP ∅ :=
  ⟨fun _ => false, 0, ⟨constComputable false⟩, fun _ => by simp⟩

/-- The full language is in `NEXP`. -/
theorem inNEXP_univ : InNEXP Set.univ :=
  ⟨fun _ => true, 0, ⟨constComputable true⟩,
    fun _ => ⟨fun _ => ⟨[], Nat.zero_le _, rfl⟩, fun _ => trivial⟩⟩

/-- `NEXP ∩ coNEXP` contains the empty language. -/
theorem empty_mem_NEXP_inter_coNEXP : (∅ : Set (List Bool)) ∈ NEXP ∩ coNEXP :=
  ⟨inNEXP_empty, by
    show InNEXP (∅ : Set (List Bool))ᶜ
    rw [Set.compl_empty]
    exact inNEXP_univ⟩

end TruthMines.NexpVsCoNexp
