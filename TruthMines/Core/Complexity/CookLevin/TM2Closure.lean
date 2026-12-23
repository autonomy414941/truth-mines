module

public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.TM2Kit

/-!
# Closure properties of `InP` and `InNP` via concrete `FinStackTM2` constructions

This module supplies the uniform polynomial-time closure theorems left open after `Classes.lean`:

- `fstFinStackTM2` and `InP.to_inNP`: every language in `P` belongs to `NP` (with zero-length
  witness bound).
- `mapFstFinStackTM2`: given a `FinStackTM2ComputableInPolyTime` function `f`, lift it to
  `(x, w) ↦ (f x, w)` using `FiniteStackTM2.Simulation.evalsTo_embedStmtR`.
- `hornerPolyCarryFinStackTM2`: evaluate any polynomial `q : Polynomial ℕ` in unary via Horner's
  rule while carrying `(x, w)` untouched.
- `hornerUnaryFinStackTM2`: compute `x ↦ x.map .inl ++ (List.replicate (q.eval x.length) false).map .inr`.
- `checkWitLenTagFinStackTM2` and `guardFinStackTM2`: enforce exact witness length
  `w.length ≤ q.eval y.length` before running an arbitrary `FinStackTM2` verifier.
- `InNP.of_reducible`: closure of `InNP` under `PolyTimeReducible`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Computability Turing StateTransition
open scoped Classical
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ### Projection `fst` and `InP → InNP` -/

inductive FstLbl : Type | scan | rev | halt deriving DecidableEq
instance : Fintype FstLbl := ⟨{.scan, .rev, .halt}, fun k => by cases k <;> simp⟩

inductive FstStk : Type | s0 | s1 | s2 deriving DecidableEq
instance : Fintype FstStk := ⟨{.s0, .s1, .s2}, fun k => by cases k <;> simp⟩

abbrev fstΓ (αΓ βΓ : Type) : FstStk → Type
  | .s0 => αΓ ⊕ βΓ
  | .s1 => αΓ
  | .s2 => αΓ

def fstProg {αΓ βΓ : Type} [Inhabited αΓ] :
    FstLbl → Turing.TM2.Stmt (fstΓ αΓ βΓ) FstLbl (Option (αΓ ⊕ βΓ) × Option αΓ)
  | .scan =>
      .pop .s0 (fun v x => (x, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => match v.1 with | some (.inl _) => true | _ => false)
            (.push .s1 (fun v => match v.1 with | some (.inl a) => a | _ => default)
              (.load (fun _ => (none, none)) (.goto fun _ => .scan)))
            (.load (fun _ => (none, none)) (.goto fun _ => .scan)))
          (.load (fun _ => (none, none)) (.goto fun _ => .rev)))
  | .rev =>
      revTransferStmt .s1 .s2 id default Prod.snd (fun v o => (v.1, o)) .rev .halt
  | .halt => .halt

abbrev fstFinTM2 {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] : FinTM2 where
  K := FstStk
  k₀ := .s0
  k₁ := .s2
  Γ := fstΓ αΓ βΓ
  Λ := FstLbl
  main := .scan
  σ := Option (αΓ ⊕ βΓ) × Option αΓ
  initialState := (none, none)
  m := fstProg

lemma fst_scan_evals {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ]
    (s : List (αΓ ⊕ βΓ)) (S : ∀ k, List (fstΓ αΓ βΓ k)) (h0 : S .s0 = s) :
    (flip bind (Turing.TM2.step (fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m))^[s.length + 1]
        (some ⟨some .scan, (none, none), S⟩) =
      some ⟨some .rev, (none, none),
        Function.update (Function.update S .s0 []) .s1
          ((s.filterMap (fun | .inl a => some a | .inr _ => none)).reverse ++ S .s1)⟩ := by
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      have hstep : Turing.TM2.step (fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
          ⟨some .scan, (none, none), S⟩ = some ⟨some .rev, (none, none), S⟩ := by
        change some (Turing.TM2.stepAux (fstProg .scan) (none, none) S) = _
        simp only [fstProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      change Turing.TM2.step (fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
        ⟨some .scan, (none, none), S⟩ = _
      rw [hstep]
      congr 2; funext k; cases k <;> simp [Function.update, h0]
  | cons x rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases x with
      | inl a =>
          let S' := Function.update (Function.update S .s0 rest) .s1 (a :: S .s1)
          have hstep : Turing.TM2.step (fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
              ⟨some .scan, (none, none), S⟩ = some ⟨some .scan, (none, none), S'⟩ := by
            change some (Turing.TM2.stepAux (fstProg .scan) (none, none) S) = _
            simp only [fstProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            rfl
          rw [hstep, ih S' rfl]
          congr 2; funext k
          cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
      | inr b =>
          let S' := Function.update S .s0 rest
          have hstep : Turing.TM2.step (fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
              ⟨some .scan, (none, none), S⟩ = some ⟨some .scan, (none, none), S'⟩ := by
            change some (Turing.TM2.stepAux (fstProg .scan) (none, none) S) = _
            simp only [fstProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            rfl
          rw [hstep, ih S' rfl]
          congr 2; funext k
          cases k <;> simp [S', Function.update]

/-- Linear-time `FinStackTM2` extracting the `Sum.inl` elements of a tagged list. -/
noncomputable def fstFinStackTM2 {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] :
    FinStackTM2ComputableInPolyTime (id : List (αΓ ⊕ βΓ) → List (αΓ ⊕ βΓ))
      (id : List αΓ → List αΓ)
      (fun s => s.filterMap (fun | .inl a => some a | .inr _ => none)) where
  toTM2 :=
    { tm := fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)
      inputAlphabet := Equiv.refl (αΓ ⊕ βΓ)
      outputAlphabet := Equiv.refl αΓ
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
      outputsFun := fun s => by
        let M := fstFinTM2 (αΓ := αΓ) (βΓ := βΓ)
        let out := s.filterMap (fun | .inl a => some a | .inr _ => none)
        have h0 : (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)).stk .s0 = s := by
          have := initList_stk_eq M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)
          dsimp only [M, fstFinTM2] at this
          simpa [List.map_id] using this
        have hp1 := fst_scan_evals s _ h0
        have h1_emp : (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)).stk .s1 = [] := rfl
        rw [h1_emp, List.append_nil] at hp1
        let S1 := Function.update
          (Function.update (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)).stk .s0 [])
          .s1 out.reverse
        have hp2 := revTransfer_evals M.m .s1 .s2 (fun h => by cases h) id default
          Prod.snd (fun v o => (v.1, o)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .rev .halt rfl out.reverse (none, none) S1 rfl rfl
        have hS1_s2 : S1 .s2 = [] := rfl
        rw [hS1_s2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp2
        have hstk_end : Function.update (Function.update S1 .s1 []) .s2 out =
            (haltList M (out.map (Equiv.refl αΓ).invFun)).stk := by
          funext k; cases k <;> simp [S1, M, fstFinTM2, haltList, Function.update, List.map_id]
        rw [hstk_end] at hp2
        have hlen : out.length ≤ s.length := List.length_filterMap_le _ _
        let ev1 : EvalsTo (Turing.TM2.step M.m) (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun))
            (some ⟨some .rev, (none, none), S1⟩) := ⟨s.length + 1, hp1⟩
        let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .rev, (none, none), S1⟩
            (some ⟨some .halt, (none, none),
              (haltList M (out.map (Equiv.refl αΓ).invFun)).stk⟩) := ⟨out.length + 1, hp2⟩
        let ev3 : EvalsTo (Turing.TM2.step M.m)
            ⟨some .halt, (none, none), (haltList M (out.map (Equiv.refl αΓ).invFun)).stk⟩
            (some (haltList M (out.map (Equiv.refl αΓ).invFun))) := ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          id_eq]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
        omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .s1 => inferInstance
    | .s2 => inferInstance

/-- Every language in `P` belongs to `NP` (with constant-zero witness bound). -/
theorem InP.to_inNP {αΓ : Type} [Fintype αΓ] [Inhabited αΓ] {L : Language αΓ} (hP : InP L) :
    InNP L := by
  rcases hP with ⟨f, hf_iff, ⟨hf_tm⟩⟩
  have hfst := finStackReencode (eb₂ := (id : List αΓ → List αΓ))
    (f₂ := fun p : List αΓ × List Bool => p.1)
    (fstFinStackTM2 (αΓ := αΓ) (βΓ := Bool))
    (encodingProd (encodingList αΓ) (encodingList Bool)).encode
    (fun _ => rfl)
    (fun p => by
      simp [encodingProd, encodingList, List.filterMap_append, List.filterMap_map,
        List.filterMap_some])
  have hcomp := compFinStackTM2 hfst (finStackOfTM2 hf_tm)
  refine ⟨0, fun p => f p.1, fun x => ?_, ⟨hcomp.toTM2⟩⟩
  constructor
  · intro hx
    exact ⟨[], by simp, (hf_iff x).mp hx⟩
  · rintro ⟨_, _, hv⟩
    exact (hf_iff x).mpr hv

/-! ### Lifting a `FinStackTM2` function to `(x, w) ↦ (f x, w)` -/

inductive MapFstAuxStk : Type | inp | wRev | xRev | out | outRev deriving DecidableEq
instance : Fintype MapFstAuxStk :=
  ⟨{.inp, .wRev, .xRev, .out, .outRev}, fun k => by cases k <;> simp⟩

abbrev mapFstAuxΓ (αΓ βΓ : Type) : MapFstAuxStk → Type
  | .inp => αΓ ⊕ Bool
  | .wRev => Bool
  | .xRev => αΓ
  | .out => βΓ ⊕ Bool
  | .outRev => βΓ

structure MapFstAuxState (αΓ βΓ : Type) where
  inp : Option (αΓ ⊕ Bool)
  w : Option Bool
  x : Option αΓ
  out : Option (βΓ ⊕ Bool)
  outR : Option βΓ
deriving DecidableEq

instance {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] : Fintype (MapFstAuxState αΓ βΓ) :=
  Fintype.ofEquiv
    (Option (αΓ ⊕ Bool) × Option Bool × Option αΓ × Option (βΓ ⊕ Bool) × Option βΓ)
    { toFun := fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩
      invFun := fun s => ⟨s.inp, s.w, s.x, s.out, s.outR⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

def mapFstAuxEmpty (αΓ βΓ : Type) : MapFstAuxState αΓ βΓ := ⟨none, none, none, none, none⟩

inductive MapFstLbl (Λ : Type) : Type
  | splitX | splitW | loadX | run (l : Λ) | emitW | revOut | emitOut | halt
deriving DecidableEq

instance {Λ : Type} [Fintype Λ] : Fintype (MapFstLbl Λ) :=
  Fintype.ofEquiv (Λ ⊕ Fin 7)
    { toFun := fun
        | .inl l => .run l
        | .inr 0 => .splitX
        | .inr 1 => .splitW
        | .inr 2 => .loadX
        | .inr 3 => .emitW
        | .inr 4 => .revOut
        | .inr 5 => .emitOut
        | .inr 6 => .halt
      invFun := fun
        | .run l => .inl l
        | .splitX => .inr 0
        | .splitW => .inr 1
        | .loadX => .inr 2
        | .emitW => .inr 3
        | .revOut => .inr 4
        | .emitOut => .inr 5
        | .halt => .inr 6
      left_inv := fun x => by cases x with | inl _ => rfl | inr i => fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

def mapFstProg {αΓ βΓ : Type} [Inhabited αΓ] [Inhabited βΓ]
    (sub : FinTM2) (eIn : αΓ ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ βΓ) :
    let _ := sub.kDecidableEq
    MapFstLbl sub.Λ →
      Turing.TM2.Stmt (sumΓ (mapFstAuxΓ αΓ βΓ) sub.Γ) (MapFstLbl sub.Λ)
        (MapFstAuxState αΓ βΓ × sub.σ)
  | .splitX =>
      .pop (.inl .inp) (fun v o => ({ v.1 with inp := o }, v.2))
        (.branch (fun v => v.1.inp.isSome)
          (.branch (fun v => match v.1.inp with | some (.inl _) => true | _ => false)
            (.push (.inl .xRev) (fun v => match v.1.inp with | some (.inl a) => a | _ => default)
              (.load (fun v => (mapFstAuxEmpty αΓ βΓ, v.2)) (.goto fun _ => .splitX)))
            (.push (.inl .wRev) (fun v => match v.1.inp with | some (.inr b) => b | _ => false)
              (.load (fun v => (mapFstAuxEmpty αΓ βΓ, v.2)) (.goto fun _ => .splitW))))
          (.load (fun v => (mapFstAuxEmpty αΓ βΓ, v.2)) (.goto fun _ => .loadX)))
  | .splitW =>
      .pop (.inl .inp) (fun v o => ({ v.1 with inp := o }, v.2))
        (.branch (fun v => v.1.inp.isSome)
          (.branch (fun v => match v.1.inp with | some (.inr _) => true | _ => false)
            (.push (.inl .wRev) (fun v => match v.1.inp with | some (.inr b) => b | _ => false)
              (.load (fun v => (mapFstAuxEmpty αΓ βΓ, v.2)) (.goto fun _ => .splitW)))
            (.load (fun v => (mapFstAuxEmpty αΓ βΓ, v.2)) (.goto fun _ => .splitW)))
          (.load (fun v => (mapFstAuxEmpty αΓ βΓ, v.2)) (.goto fun _ => .loadX)))
  | .loadX =>
      revTransferStmt (.inl .xRev) (.inr sub.k₀) eIn (eIn default)
        (fun v => v.1.x.map eIn) (fun v o => ({ v.1 with x := o.map eIn.symm }, v.2))
        .loadX (.run sub.main)
  | .run l =>
      embedStmtR MapFstLbl.run MapFstLbl.emitW (sub.m l)
  | .emitW =>
      revTransferStmt (.inl .wRev) (.inl .out) Sum.inr (.inr false)
        (fun v => v.1.out) (fun v o => ({ v.1 with out := o }, v.2))
        .emitW .revOut
  | .revOut =>
      revTransferStmt (.inr sub.k₁) (.inl .outRev) eOut default
        (fun v => v.1.outR) (fun v o => ({ v.1 with outR := o }, v.2))
        .revOut .emitOut
  | .emitOut =>
      revTransferStmt (.inl .outRev) (.inl .out) Sum.inl (.inl default)
        (fun v => v.1.out) (fun v o => ({ v.1 with out := o }, v.2))
        .emitOut .halt
  | .halt => .halt

lemma mapFst_split_evals {αΓ βΓ : Type} [Inhabited αΓ] [Inhabited βΓ]
    (sub : FinTM2) (eIn : αΓ ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ βΓ) :
    let _ := sub.kDecidableEq
    let M := mapFstProg sub eIn eOut
    (∀ (w : List Bool) (S : ∀ k, List (sumΓ (mapFstAuxΓ αΓ βΓ) sub.Γ k)),
      S (.inl .inp) = w.map Sum.inr →
      (flip bind (Turing.TM2.step M))^[w.length + 1]
          (some ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩) =
        some ⟨some .loadX, (mapFstAuxEmpty αΓ βΓ, sub.initialState),
          Function.update (Function.update S (.inl .inp) []) (.inl .wRev)
            (w.reverse ++ S (.inl .wRev))⟩) ∧
    (∀ (x : List αΓ) (w : List Bool) (S : ∀ k, List (sumΓ (mapFstAuxΓ αΓ βΓ) sub.Γ k)),
      S (.inl .inp) = x.map Sum.inl ++ w.map Sum.inr →
      (flip bind (Turing.TM2.step M))^[x.length + w.length + 1]
          (some ⟨some .splitX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩) =
        some ⟨some .loadX, (mapFstAuxEmpty αΓ βΓ, sub.initialState),
          Function.update
            (Function.update (Function.update S (.inl .inp) []) (.inl .xRev)
              (x.reverse ++ S (.inl .xRev)))
            (.inl .wRev) (w.reverse ++ S (.inl .wRev))⟩) := by
  let _ := sub.kDecidableEq
  let M := mapFstProg sub eIn eOut
  have hW : ∀ (w : List Bool) (S : ∀ k, List (sumΓ (mapFstAuxΓ αΓ βΓ) sub.Γ k)),
      S (.inl .inp) = w.map Sum.inr →
      (flip bind (Turing.TM2.step M))^[w.length + 1]
          (some ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩) =
        some ⟨some .loadX, (mapFstAuxEmpty αΓ βΓ, sub.initialState),
          Function.update (Function.update S (.inl .inp) []) (.inl .wRev)
            (w.reverse ++ S (.inl .wRev))⟩ := by
    intro w
    induction w with
    | nil =>
        intro S h0
        simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
        change Turing.TM2.step M ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ = _
        have hstep : Turing.TM2.step M
            ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ =
            some ⟨some .loadX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ := by
          change some (Turing.TM2.stepAux (M .splitW) _ S) = _
          simp only [M, mapFstProg, Turing.TM2.stepAux, h0, List.map_nil, List.head?_nil,
            List.tail_nil, Option.isSome_none, cond, mapFstAuxEmpty]
          congr 2; funext k
          by_cases hk : k = .inl .inp
          · subst hk; simp [Function.update, h0]
          · simp [Function.update, hk]
        rw [hstep]
        congr 2; funext k
        by_cases h1 : k = .inl .wRev
        · subst h1; simp [Function.update]
        · by_cases h2 : k = .inl .inp
          · subst h2; simp [Function.update, h0]
          · simp [Function.update, h1, h2]
    | cons b rest ih =>
        intro S h0
        rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
          Function.iterate_succ_apply, flip_bind_some]
        let S' := Function.update (Function.update S (.inl .inp) (rest.map Sum.inr))
          (.inl .wRev) (b :: S (.inl .wRev))
        have hstep : Turing.TM2.step M
            ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ =
            some ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S'⟩ := by
          change some (Turing.TM2.stepAux (M .splitW) _ S) = _
          simp only [M, mapFstProg, Turing.TM2.stepAux, h0, List.map_cons, List.head?_cons,
            List.tail_cons, Option.isSome_some, cond, mapFstAuxEmpty]
          congr 2
        rw [hstep, ih S' rfl]
        congr 2; funext k
        by_cases h1 : k = .inl .wRev
        · subst h1; simp [S', Function.update, List.reverse_cons, List.append_assoc]
        · by_cases h2 : k = .inl .inp
          · subst h2; simp [Function.update]
          · simp [S', Function.update, h1, h2]
  refine ⟨hW, ?_⟩
  intro x
  induction x with
  | nil =>
      intro w S h0
      cases w with
      | nil =>
          simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
          change Turing.TM2.step M ⟨some .splitX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ = _
          have hstep : Turing.TM2.step M
              ⟨some .splitX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ =
              some ⟨some .loadX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ := by
            change some (Turing.TM2.stepAux (M .splitX) _ S) = _
            simp only [M, mapFstProg, Turing.TM2.stepAux, h0, List.map_nil, List.nil_append,
              List.head?_nil, List.tail_nil, Option.isSome_none, cond, mapFstAuxEmpty]
            congr 2; funext k
            by_cases hk : k = .inl .inp
            · subst hk; simp [Function.update, h0]
            · simp [Function.update, hk]
          rw [hstep]
          congr 2; funext k
          by_cases h1 : k = .inl .wRev
          · subst h1; simp [Function.update]
          · by_cases h2 : k = .inl .xRev
            · subst h2; simp [Function.update]
            · by_cases h3 : k = .inl .inp
              · subst h3; simp [Function.update, h0]
              · simp [Function.update, h1, h2, h3]
      | cons b rest =>
          simp only [List.length_nil, Nat.zero_add, List.length_cons]
          rw [show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
            Function.iterate_succ_apply, flip_bind_some]
          let S' := Function.update (Function.update S (.inl .inp) (rest.map Sum.inr))
            (.inl .wRev) (b :: S (.inl .wRev))
          have hstep : Turing.TM2.step M
              ⟨some .splitX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ =
              some ⟨some .splitW, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S'⟩ := by
            change some (Turing.TM2.stepAux (M .splitX) _ S) = _
            simp only [M, mapFstProg, Turing.TM2.stepAux, h0, List.map_nil, List.nil_append,
              List.map_cons, List.head?_cons, List.tail_cons, Option.isSome_some, cond,
              mapFstAuxEmpty]
            congr 2
          rw [hstep, hW rest S' rfl]
          congr 2; funext k
          by_cases h1 : k = .inl .wRev
          · subst h1; simp [S', Function.update, List.reverse_cons, List.append_assoc]
          · by_cases h2 : k = .inl .xRev
            · subst h2; simp [S', Function.update]
            · by_cases h3 : k = .inl .inp
              · subst h3; simp [Function.update]
              · simp [S', Function.update, h1, h2, h3]
  | cons a rest ih =>
      intro w S h0
      rw [List.length_cons, show rest.length + 1 + w.length + 1 = (rest.length + w.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      let S' := Function.update (Function.update S (.inl .inp) (rest.map Sum.inl ++ w.map Sum.inr))
        (.inl .xRev) (a :: S (.inl .xRev))
      have hstep : Turing.TM2.step M
          ⟨some .splitX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S⟩ =
          some ⟨some .splitX, (mapFstAuxEmpty αΓ βΓ, sub.initialState), S'⟩ := by
        change some (Turing.TM2.stepAux (M .splitX) _ S) = _
        simp only [M, mapFstProg, Turing.TM2.stepAux, h0, List.map_cons, List.cons_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond, mapFstAuxEmpty]
        congr 2
      rw [hstep, ih w S' rfl]
      congr 2; funext k
      by_cases h1 : k = .inl .wRev
      · subst h1; simp [S', Function.update]
      · by_cases h2 : k = .inl .xRev
        · subst h2; simp [S', Function.update, List.reverse_cons, List.append_assoc]
        · by_cases h3 : k = .inl .inp
          · subst h3; simp [Function.update]
          · simp [S', Function.update, h1, h2, h3]

/-- Auxiliary `FinTM2` lifting `sub` on the first component of a tagged pair `(x, w)`. -/
noncomputable abbrev mapFstFinTM2 {αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    (sub : FinTM2) (hfin : ∀ k, Fintype (sub.Γ k))
    (eIn : αΓ ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ βΓ) : FinTM2 :=
  letI : DecidableEq sub.K := sub.kDecidableEq
  letI : Fintype sub.K := sub.kFin
  letI : Fintype sub.Λ := sub.ΛFin
  letI : Fintype sub.σ := sub.σFin
  letI : ∀ k, Fintype (sub.Γ k) := hfin
  { K := MapFstAuxStk ⊕ sub.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := sumΓ (mapFstAuxΓ αΓ βΓ) sub.Γ
    Λ := MapFstLbl sub.Λ
    main := .splitX
    σ := MapFstAuxState αΓ βΓ × sub.σ
    initialState := (mapFstAuxEmpty αΓ βΓ, sub.initialState)
    m := mapFstProg sub eIn eOut }

/-- Lift a `FinStackTM2ComputableInPolyTime` map `f : List αΓ → List βΓ` to
`(x, w) ↦ (f x, w)` over `encodingProd (encodingList _) (encodingList Bool)`. -/
noncomputable def mapFstFinStackTM2 {αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    {f : List αΓ → List βΓ}
    (hf : FinStackTM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) f) :
    FinStackTM2ComputableInPolyTime
      (encodingProd (encodingList αΓ) (encodingList Bool)).encode
      (encodingProd (encodingList βΓ) (encodingList Bool)).encode
      (fun p => (f p.1, p.2)) :=
  let sub := hf.toTM2.tm
  letI : DecidableEq sub.K := sub.kDecidableEq
  letI : Fintype sub.Λ := sub.ΛFin
  letI : Fintype sub.σ := sub.σFin
  letI : ∀ k, Fintype (sub.Γ k) := hf.stkAlphabetFin
  let eIn : αΓ ≃ sub.Γ sub.k₀ := hf.toTM2.inputAlphabet.symm
  let eOut : sub.Γ sub.k₁ ≃ βΓ := hf.toTM2.outputAlphabet
  let M := mapFstFinTM2 sub hf.stkAlphabetFin eIn eOut
  { toTM2 :=
      { tm := M
        inputAlphabet := Equiv.refl (αΓ ⊕ Bool)
        outputAlphabet := Equiv.refl (βΓ ⊕ Bool)
        time := Polynomial.C 4 * (Polynomial.X + outLenPoly hf.toTM2) +
          hf.toTM2.time + Polynomial.C 10
        outputsFun := fun ⟨x, w⟩ => by
          have h0 : (initList M (((encodingProd (encodingList αΓ) (encodingList Bool)).encode (x, w)).map
              (Equiv.refl (αΓ ⊕ Bool)).invFun)).stk (.inl .inp) =
              x.map Sum.inl ++ w.map Sum.inr := by
            have := initList_stk_eq M
              (((encodingProd (encodingList αΓ) (encodingList Bool)).encode (x, w)).map
                (Equiv.refl (αΓ ⊕ Bool)).invFun)
            dsimp only [M] at this
            simpa [encodingProd, encodingList, List.map_id] using this
          let S0 := (initList M
            (((encodingProd (encodingList αΓ) (encodingList Bool)).encode (x, w)).map
              (Equiv.refl (αΓ ⊕ Bool)).invFun)).stk
          have hS0_other : ∀ k : MapFstAuxStk ⊕ sub.K, k ≠ .inl .inp → S0 k = [] := fun k hk =>
            initList_stk_ne M _ hk
          have hp1 := (mapFst_split_evals sub eIn eOut).2 x w S0 h0
          have hxR_emp : S0 (.inl .xRev) = [] := hS0_other _ (by intro h; cases h)
          have hwR_emp : S0 (.inl .wRev) = [] := hS0_other _ (by intro h; cases h)
          rw [hxR_emp, hwR_emp, List.append_nil, List.append_nil] at hp1
          let S1 := Function.update
            (Function.update (Function.update S0 (.inl .inp) []) (.inl .xRev) x.reverse)
            (.inl .wRev) w.reverse
          have hp2 := revTransfer_evals M.m (.inl .xRev) (.inr sub.k₀) (by simp)
            eIn (eIn default)
            (fun v => v.1.x.map eIn) (fun v o => ({ v.1 with x := o.map eIn.symm }, v.2))
            (fun _ _ => by simp) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _, _, _⟩, _⟩ => by simp)
            .loadX (.run sub.main) rfl x.reverse (mapFstAuxEmpty αΓ βΓ, sub.initialState) S1 rfl
            (by dsimp only [S1]; rw [Function.update_of_ne (by intro h; cases h), Function.update_self])
          have hS1_k0 : S1 (.inr sub.k₀) = [] := by
            simp [S1, Function.update, hS0_other]
          rw [hS1_k0, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp2
          let S_aux : ∀ k, List (mapFstAuxΓ αΓ βΓ k) :=
            fun | .inp => [] | .wRev => w.reverse | .xRev => [] | .out => [] | .outRev => []
          let S_sub_init := (initList sub (x.map hf.toTM2.inputAlphabet.invFun)).stk
          have hS2_eq : Function.update (Function.update S1 (.inl .xRev) []) (.inr sub.k₀)
              (x.map eIn) = sumStk S_aux S_sub_init := by
            funext k; cases k with
            | inl a =>
                cases a <;> dsimp only [S1, S_aux, sumStk] <;>
                  (repeat first | rw [Function.update_self] | rw [Function.update_of_ne (by intro h; cases h)]) <;>
                  rfl
            | inr b =>
                dsimp only [S1, S_sub_init, sumStk]
                by_cases hb : b = sub.k₀
                · subst hb
                  rw [Function.update_self, initList_stk_eq]; simp [eIn]
                · rw [Function.update_of_ne (fun h => hb (Sum.inr.inj h)),
                      Function.update_of_ne (by intro h; cases h),
                      Function.update_of_ne (by intro h; cases h),
                      Function.update_of_ne (by intro h; cases h),
                      Function.update_of_ne (by intro h; cases h),
                      hS0_other _ (by intro h; cases h),
                      initList_stk_ne sub _ hb]
          rw [hS2_eq] at hp2
          let hout := hf.toTM2.outputsFun x
          let c_end := haltList sub ((f x).map hf.toTM2.outputAlphabet.invFun)
          have hsub_ev : (flip bind (Turing.TM2.step sub.m))^[hout.steps]
              (some (initList sub (x.map hf.toTM2.inputAlphabet.invFun))) = some c_end :=
            hout.evals_in_steps
          have hp3 := evalsTo_embedStmtR sub M.m MapFstLbl.run MapFstLbl.emitW (fun _ => rfl)
            hout.steps (initList sub (x.map hf.toTM2.inputAlphabet.invFun)) c_end
            (mapFstAuxEmpty αΓ βΓ) S_aux rfl hsub_ev
          dsimp only [initList, Option.casesOn] at hp3
          let S3 := sumStk S_aux c_end.stk
          have hp4 := revTransfer_evals M.m (.inl .wRev) (.inl .out) (by intro h; cases h)
            Sum.inr (.inr false)
            (fun v => v.1.out) (fun v o => ({ v.1 with out := o }, v.2))
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl)
            .emitW .revOut rfl w.reverse (mapFstAuxEmpty αΓ βΓ, c_end.var) S3 rfl
            (by simp [S3, S_aux])
          have hS3_out : S3 (.inl .out) = [] := rfl
          rw [hS3_out, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp4
          let S4 := Function.update (Function.update S3 (.inl .wRev) []) (.inl .out) (w.map Sum.inr)
          have hc1 : c_end.stk sub.k₁ = (f x).map hf.toTM2.outputAlphabet.invFun :=
            haltList_stk_eq sub ((f x).map hf.toTM2.outputAlphabet.invFun)
          have hp5 := revTransfer_evals M.m (.inr sub.k₁) (.inl .outRev) (by simp)
            eOut default
            (fun v => v.1.outR) (fun v o => ({ v.1 with outR := o }, v.2))
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl)
            .revOut .emitOut rfl ((f x).map hf.toTM2.outputAlphabet.invFun)
            (mapFstAuxEmpty αΓ βΓ, c_end.var) S4 rfl (by simp [S4, S3, hc1])
          have hS4_outRev : S4 (.inl .outRev) = [] := rfl
          have hmap_fx : (((f x).map hf.toTM2.outputAlphabet.invFun).map eOut).reverse =
              (f x).reverse := by
            simp [List.map_map, Function.comp_def, eOut]
          rw [hS4_outRev, List.append_nil, hmap_fx, List.length_map] at hp5
          let S5 := Function.update (Function.update S4 (.inr sub.k₁) []) (.inl .outRev) (f x).reverse
          have hp6 := revTransfer_evals M.m (.inl .outRev) (.inl .out) (by intro h; cases h)
            Sum.inl (.inl default)
            (fun v => v.1.out) (fun v o => ({ v.1 with out := o }, v.2))
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl)
            .emitOut .halt rfl (f x).reverse (mapFstAuxEmpty αΓ βΓ, c_end.var) S5 rfl rfl
          have hS5_out : S5 (.inl .out) = w.map Sum.inr := by simp [S5, S4, Function.update]
          rw [hS5_out, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp6
          have hS6_eq : Function.update (Function.update S5 (.inl .outRev) []) (.inl .out)
              ((f x).map Sum.inl ++ w.map Sum.inr) =
              (haltList M (((encodingProd (encodingList βΓ) (encodingList Bool)).encode
                (f x, w)).map (Equiv.refl (βΓ ⊕ Bool)).invFun)).stk := by
            funext k; cases k with
            | inl a =>
                cases a <;>
                  simp [S5, S4, S3, S_aux, M, haltList, encodingProd, encodingList,
                    Function.update]
            | inr b =>
                by_cases hb : b = sub.k₁
                · subst hb; simp [S5, S4, S3, M, haltList, Function.update]
                · have hce : c_end.stk b = [] := haltList_stk_ne sub _ hb
                  simp [S5, S4, S3, M, haltList, Function.update, hb, hce]
          rw [hS6_eq] at hp6
          let ev1 : EvalsTo (Turing.TM2.step M.m) _ (some ⟨some .loadX, _, S1⟩) :=
            ⟨x.length + w.length + 1, hp1⟩
          let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .loadX, _, S1⟩
              (some ⟨some (.run sub.main), _, sumStk S_aux S_sub_init⟩) :=
            ⟨x.length + 1, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step M.m) ⟨some (.run sub.main), _, sumStk S_aux S_sub_init⟩
              (some ⟨some .emitW, _, S3⟩) :=
            ⟨hout.steps, hp3⟩
          let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitW, _, S3⟩
              (some ⟨some .revOut, _, S4⟩) :=
            ⟨w.length + 1, hp4⟩
          let ev5 : EvalsTo (Turing.TM2.step M.m) ⟨some .revOut, _, S4⟩
              (some ⟨some .emitOut, _, S5⟩) :=
            ⟨(f x).length + 1, hp5⟩
          let ev6 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitOut, _, S5⟩
              (some ⟨some .halt, _,
                (haltList M (((encodingProd (encodingList βΓ) (encodingList Bool)).encode
                  (f x, w)).map (Equiv.refl (βΓ ⊕ Bool)).invFun)).stk⟩) :=
            ⟨(f x).length + 1, hp6⟩
          let ev7 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, _, _⟩
              (some (haltList M (((encodingProd (encodingList βΓ) (encodingList Bool)).encode
                (f x, w)).map (Equiv.refl (βΓ ⊕ Bool)).invFun))) := ⟨1, rfl⟩
          refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
            (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
          have hlen_in : ((encodingProd (encodingList αΓ) (encodingList Bool)).encode (x, w)).length =
              x.length + w.length := by simp [encodingProd, encodingList]
          have hfx_le : (f x).length ≤ (outLenPoly hf.toTM2).eval x.length := by
            simpa using tm2ComputableInPolyTime_output_length_le hf.toTM2 x
          have hfx_mono : (outLenPoly hf.toTM2).eval x.length ≤
              (outLenPoly hf.toTM2).eval (x.length + w.length) :=
            poly_eval_mono _ (Nat.le_add_right _ _)
          have ht_le : hout.steps ≤ hf.toTM2.time.eval x.length := by simpa using hout.steps_le_m
          have ht_mono : hf.toTM2.time.eval x.length ≤ hf.toTM2.time.eval (x.length + w.length) :=
            poly_eval_mono _ (Nat.le_add_right _ _)
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            hlen_in]
          dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
          omega }
    stkAlphabetFin := sumΓFintype (Γ₁ := mapFstAuxΓ αΓ βΓ) (fun k => by cases k <;> infer_instance)
      hf.stkAlphabetFin }

/-! ### Unary polynomial evaluation via Horner's rule -/

abbrev TriBool := Bool ⊕ Bool ⊕ Bool

inductive HornerLbl : Type
  | split | pushC | outer | copy1 | copy2 | emitA | emitW | emitX | halt
deriving DecidableEq
instance : Fintype HornerLbl :=
  ⟨{.split, .pushC, .outer, .copy1, .copy2, .emitA, .emitW, .emitX, .halt},
    fun k => by cases k <;> simp⟩

inductive HornerStk : Type
  | s0 | sx | sx2 | sw | sa | sout | sfin
deriving DecidableEq
instance : Fintype HornerStk :=
  ⟨{.s0, .sx, .sx2, .sw, .sa, .sout, .sfin}, fun k => by cases k <;> simp⟩

abbrev hornerΓ : HornerStk → Type
  | .s0 => TriBool
  | .sx => Bool
  | .sx2 => Bool
  | .sw => Bool
  | .sa => Bool
  | .sout => Bool
  | .sfin => TriBool

structure HornerState where
  inp : Option TriBool
  b : Option Bool
deriving DecidableEq
instance : Fintype HornerState :=
  Fintype.ofEquiv (Option TriBool × Option Bool)
    { toFun := fun ⟨i, b⟩ => ⟨i, b⟩
      invFun := fun s => ⟨s.inp, s.b⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

def hornerProg (c : ℕ) : HornerLbl → Turing.TM2.Stmt hornerΓ HornerLbl HornerState
  | .split =>
      .pop .s0 (fun v o => { v with inp := o })
        (.branch (fun v => v.inp.isSome)
          (.branch (fun v => match v.inp with | some (.inl _) => true | _ => false)
            (.push .sx (fun v => match v.inp with | some (.inl b) => b | _ => false)
              (.load (fun _ => ⟨none, none⟩) (.goto fun _ => .split)))
            (.branch (fun v => match v.inp with | some (.inr (.inl _)) => true | _ => false)
              (.push .sw (fun v => match v.inp with | some (.inr (.inl b)) => b | _ => false)
                (.load (fun _ => ⟨none, none⟩) (.goto fun _ => .split)))
              (.push .sa (fun v => match v.inp with | some (.inr (.inr b)) => b | _ => false)
                (.load (fun _ => ⟨none, none⟩) (.goto fun _ => .split)))))
          (.load (fun _ => ⟨none, none⟩) (.goto fun _ => .pushC)))
  | .pushC => pushConstStmt .sout (List.replicate c false) .outer
  | .outer =>
      .pop .sa (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.load (fun _ => ⟨none, none⟩) (.goto fun _ => .copy1))
          (.load (fun _ => ⟨none, none⟩) (.goto fun _ => .emitA)))
  | .copy1 =>
      dupRevTransferStmt .sx .sx2 .sout id false (fun _ => false) false
        (fun v => v.b) (fun v o => { v with b := o }) .copy1 .copy2
  | .copy2 =>
      revTransferStmt .sx2 .sx id false
        (fun v => v.b) (fun v o => { v with b := o }) .copy2 .outer
  | .emitA =>
      revTransferStmt .sout .sfin (fun b => .inr (.inr b)) (.inr (.inr false))
        (fun v => v.inp) (fun v o => { v with inp := o }) .emitA .emitW
  | .emitW =>
      revTransferStmt .sw .sfin (fun b => .inr (.inl b)) (.inr (.inl false))
        (fun v => v.inp) (fun v o => { v with inp := o }) .emitW .emitX
  | .emitX =>
      revTransferStmt .sx .sfin Sum.inl (.inl false)
        (fun v => v.inp) (fun v o => { v with inp := o }) .emitX .halt
  | .halt => .halt

abbrev hornerFinTM2 (c : ℕ) : FinTM2 where
  K := HornerStk
  k₀ := .s0
  k₁ := .sfin
  Γ := hornerΓ
  Λ := HornerLbl
  main := .split
  σ := HornerState
  initialState := ⟨none, none⟩
  m := hornerProg c

def encodeTri (x w acc : List Bool) : List TriBool :=
  x.map Sum.inl ++ w.map (Sum.inr ∘ Sum.inl) ++ acc.map (Sum.inr ∘ Sum.inr)

def hornerStepFn (c : ℕ) (s : List TriBool) : List TriBool :=
  let x := s.filterMap (fun | .inl b => some b | _ => none)
  let w := s.filterMap (fun | .inr (.inl b) => some b | _ => none)
  let a := s.filterMap (fun | .inr (.inr b) => some b | _ => none)
  encodeTri x w (List.replicate (c + x.length * a.length) false)

private lemma hornerStepFn_encodeTri (c : ℕ) (x w acc : List Bool) :
    hornerStepFn c (encodeTri x w acc) =
      encodeTri x w (List.replicate (c + x.length * acc.length) false) := by
  simp [hornerStepFn, encodeTri, List.filterMap_append, List.filterMap_map, Function.comp_def]

lemma horner_split_evals (c : ℕ) (s : List TriBool) (S : ∀ k, List (hornerΓ k))
    (h0 : S .s0 = s) :
    (flip bind (Turing.TM2.step (hornerFinTM2 c).m))^[s.length + 1]
        (some ⟨some .split, ⟨none, none⟩, S⟩) =
      some ⟨some .pushC, ⟨none, none⟩,
        Function.update
          (Function.update
            (Function.update (Function.update S .s0 []) .sx
              ((s.filterMap (fun | .inl b => some b | _ => none)).reverse ++ S .sx))
            .sw ((s.filterMap (fun | .inr (.inl b) => some b | _ => none)).reverse ++ S .sw))
          .sa ((s.filterMap (fun | .inr (.inr b) => some b | _ => none)).reverse ++ S .sa)⟩ := by
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      have hstep : Turing.TM2.step (hornerFinTM2 c).m ⟨some .split, ⟨none, none⟩, S⟩ =
          some ⟨some .pushC, ⟨none, none⟩, S⟩ := by
        change some (Turing.TM2.stepAux (hornerProg c .split) ⟨none, none⟩ S) = _
        simp only [hornerProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      change Turing.TM2.step (hornerFinTM2 c).m ⟨some .split, ⟨none, none⟩, S⟩ = _
      rw [hstep]; congr 2; funext k; cases k <;> simp [Function.update, h0]
  | cons t rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases t with
      | inl b =>
          let S' := Function.update (Function.update S .s0 rest) .sx (b :: S .sx)
          have hstep : Turing.TM2.step (hornerFinTM2 c).m ⟨some .split, ⟨none, none⟩, S⟩ =
              some ⟨some .split, ⟨none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (hornerProg c .split) ⟨none, none⟩ S) = _
            simp only [hornerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            exact rfl
          rw [hstep, ih S' rfl]
          congr 2; funext k
          cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
      | inr u =>
          cases u with
          | inl b =>
              let S' := Function.update (Function.update S .s0 rest) .sw (b :: S .sw)
              have hstep : Turing.TM2.step (hornerFinTM2 c).m ⟨some .split, ⟨none, none⟩, S⟩ =
                  some ⟨some .split, ⟨none, none⟩, S'⟩ := by
                change some (Turing.TM2.stepAux (hornerProg c .split) ⟨none, none⟩ S) = _
                simp only [hornerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
                  Option.isSome_some, cond]
                exact rfl
              rw [hstep, ih S' rfl]
              congr 2; funext k
              cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
          | inr b =>
              let S' := Function.update (Function.update S .s0 rest) .sa (b :: S .sa)
              have hstep : Turing.TM2.step (hornerFinTM2 c).m ⟨some .split, ⟨none, none⟩, S⟩ =
                  some ⟨some .split, ⟨none, none⟩, S'⟩ := by
                change some (Turing.TM2.stepAux (hornerProg c .split) ⟨none, none⟩ S) = _
                simp only [hornerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
                  Option.isSome_some, cond]
                exact rfl
              rw [hstep, ih S' rfl]
              congr 2; funext k
              cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]

lemma horner_outer_evals (c : ℕ) (x : List Bool) :
    ∀ (a : List Bool) (k0 : ℕ) (S : ∀ k, List (hornerΓ k)),
      S .sa = a → S .sx = x.reverse → S .sx2 = [] →
      S .sout = List.replicate k0 false →
      (flip bind (Turing.TM2.step (hornerFinTM2 c).m))^[a.length * (2 * x.length + 3) + 1]
          (some ⟨some .outer, ⟨none, none⟩, S⟩) =
        some ⟨some .emitA, ⟨none, none⟩,
          Function.update (Function.update S .sa []) .sout
            (List.replicate (k0 + x.length * a.length) false)⟩ := by
  intro a
  induction a with
  | nil =>
      intro k0 S ha _ _ hout
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Function.iterate_one]
      have hstep : Turing.TM2.step (hornerFinTM2 c).m ⟨some .outer, ⟨none, none⟩, S⟩ =
          some ⟨some .emitA, ⟨none, none⟩, S⟩ := by
        change some (Turing.TM2.stepAux (hornerProg c .outer) ⟨none, none⟩ S) = _
        simp only [hornerProg, Turing.TM2.stepAux, ha, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, ha]
      change Turing.TM2.step (hornerFinTM2 c).m ⟨some .outer, ⟨none, none⟩, S⟩ = _
      rw [hstep]; congr 2; funext k; cases k <;> simp [Function.update, ha, hout]
  | cons b rest ih =>
      intro k0 S ha hx hx2 hout
      have hstep0 : Turing.TM2.step (hornerFinTM2 c).m ⟨some .outer, ⟨none, none⟩, S⟩ =
          some ⟨some .copy1, ⟨none, none⟩, Function.update S .sa rest⟩ := by
        change some (Turing.TM2.stepAux (hornerProg c .outer) ⟨none, none⟩ S) = _
        simp only [hornerProg, Turing.TM2.stepAux, ha, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond]
      let S1 := Function.update S .sa rest
      have hdup := dupRevTransfer_evals (hornerFinTM2 c).m .sx .sx2 .sout
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) id false (fun _ => false) false
        (fun v => v.b) (fun v o => { v with b := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .copy1 .copy2 rfl x.reverse ⟨none, none⟩ S1 rfl (by simp [S1, hx])
      have hS1_x2 : S1 .sx2 = [] := by simp [S1, hx2]
      have hS1_out : S1 .sout = List.replicate k0 false := by simp [S1, hout]
      rw [hS1_x2, hS1_out, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse,
        List.map_const', List.reverse_replicate, ← List.replicate_add] at hdup
      let S2 := Function.update (Function.update (Function.update S1 .sx []) .sx2 x)
        .sout (List.replicate (x.length + k0) false)
      have hdup' : (flip bind (Turing.TM2.step (hornerFinTM2 c).m))^[x.length + 1]
          (some ⟨some .copy1, ⟨none, none⟩, S1⟩) =
          some ⟨some .copy2, ⟨none, none⟩, S2⟩ := by
        simpa [S2, List.length_reverse] using hdup
      have hrev := revTransfer_evals (hornerFinTM2 c).m .sx2 .sx (by intro h; cases h) id false
        (fun v => v.b) (fun v o => { v with b := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .copy2 .outer rfl x ⟨none, none⟩ S2 rfl rfl
      have hS2_x : S2 .sx = [] := by simp [S2]
      rw [hS2_x, List.append_nil, List.map_id] at hrev
      let S3 := Function.update (Function.update S2 .sx2 []) .sx x.reverse
      have hrest := ih (k0 + x.length) S3 (by simp [S3, S2, S1]) (by simp [S3])
        (by simp [S3]) (by simp [S3, S2, Nat.add_comm])
      have hiter : (flip bind (Turing.TM2.step (hornerFinTM2 c).m))^[
          (1 + (x.length + 1) + (x.length + 1)) + (rest.length * (2 * x.length + 3) + 1)]
          (some ⟨some .outer, ⟨none, none⟩, S⟩) =
          some ⟨some .emitA, ⟨none, none⟩,
            Function.update (Function.update S3 .sa []) .sout
              (List.replicate (k0 + x.length + x.length * rest.length) false)⟩ := by
        have h1 : (flip bind (Turing.TM2.step (hornerFinTM2 c).m))^[1]
            (some ⟨some .outer, ⟨none, none⟩, S⟩) = some ⟨some .copy1, ⟨none, none⟩, S1⟩ := by
          rw [Function.iterate_one, flip_bind_some]; exact hstep0
        exact iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ h1 hdup') hrev) hrest
      have hcnt : (1 + (x.length + 1) + (x.length + 1)) + (rest.length * (2 * x.length + 3) + 1) =
          (b :: rest).length * (2 * x.length + 3) + 1 := by
        simp only [List.length_cons]; ring
      rw [hcnt] at hiter
      rw [hiter]
      congr 2; funext k
      cases k <;> simp [S3, S2, S1, Function.update, hx, hx2, Nat.mul_succ]
      ring

/-- Quadratic-time `FinStackTM2` computing one Horner step `(x, w, acc) ↦ (x, w, c + |x|*|acc|)`. -/
noncomputable def hornerStepCarryFinStackTM2 (c : ℕ) :
    FinStackTM2ComputableInPolyTime (id : List TriBool → List TriBool)
      (id : List TriBool → List TriBool) (hornerStepFn c) where
  toTM2 :=
    { tm := hornerFinTM2 c
      inputAlphabet := Equiv.refl TriBool
      outputAlphabet := Equiv.refl TriBool
      time := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C (c + 8)
      outputsFun := fun s => by
        let M := hornerFinTM2 c
        let x := s.filterMap (fun | .inl b => some b | _ => none)
        let w := s.filterMap (fun | .inr (.inl b) => some b | _ => none)
        let a := s.filterMap (fun | .inr (.inr b) => some b | _ => none)
        have hx_le : x.length ≤ s.length := List.length_filterMap_le _ _
        have hw_le : w.length ≤ s.length := List.length_filterMap_le _ _
        have ha_le : a.length ≤ s.length := List.length_filterMap_le _ _
        have h0 : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .s0 = s := by
          have := initList_stk_eq M (s.map (Equiv.refl TriBool).invFun)
          dsimp only [M, hornerFinTM2] at this
          simpa [List.map_id] using this
        have hp1 := horner_split_evals c s _ h0
        have hS0 : ∀ k : HornerStk, k ≠ .s0 →
            (initList M (s.map (Equiv.refl TriBool).invFun)).stk k = [] := fun k hk =>
          initList_stk_ne M _ hk
        have hpx : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .sx = [] := hS0 _ (by intro h; cases h)
        have hpw : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .sw = [] := hS0 _ (by intro h; cases h)
        have hpa : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .sa = [] := hS0 _ (by intro h; cases h)
        rw [hpx, hpw, hpa, List.append_nil, List.append_nil, List.append_nil] at hp1
        let S1 := Function.update
          (Function.update
            (Function.update (Function.update (initList M (s.map (Equiv.refl TriBool).invFun)).stk .s0 [])
              .sx x.reverse)
            .sw w.reverse)
          .sa a.reverse
        have hstep2 : Turing.TM2.step M.m ⟨some .pushC, ⟨none, none⟩, S1⟩ =
            some ⟨some .outer, ⟨none, none⟩, Function.update S1 .sout (List.replicate c false)⟩ := by
          have h := stepAux_pushConstStmt (K := HornerStk) (Γ := hornerΓ) (Λ := HornerLbl)
            (σ := HornerState) .sout (List.replicate c false) .outer ⟨none, none⟩ S1
          have hsout : S1 .sout = [] := by simp [S1]
          change some (Turing.TM2.stepAux (hornerProg c .pushC) ⟨none, none⟩ S1) = _
          dsimp only [hornerProg]
          rw [h, hsout, List.append_nil, List.reverse_replicate]
        let S2 := Function.update S1 .sout (List.replicate c false)
        have hp3 := horner_outer_evals c x a.reverse c S2 rfl (by simp [S2, S1])
          (by simp [S2, S1]) rfl
        rw [List.length_reverse] at hp3
        let S3 := Function.update (Function.update S2 .sa []) .sout
          (List.replicate (c + x.length * a.length) false)
        have hp4 := revTransfer_evals M.m .sout .sfin (by intro h; cases h)
          (fun b => .inr (.inr b)) (.inr (.inr false))
          (fun v => v.inp) (fun v o => { v with inp := o })
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .emitA .emitW rfl (List.replicate (c + x.length * a.length) false) ⟨none, none⟩ S3 rfl rfl
        have hS3_fin : S3 .sfin = [] := by simp [S3, S2, S1]
        rw [hS3_fin, List.append_nil, List.map_replicate, List.reverse_replicate,
          List.length_replicate] at hp4
        let S4 := Function.update (Function.update S3 .sout []) .sfin
          (List.replicate (c + x.length * a.length) (Sum.inr (Sum.inr false)))
        have hp5 := revTransfer_evals M.m .sw .sfin (by intro h; cases h)
          (fun b => .inr (.inl b)) (.inr (.inl false))
          (fun v => v.inp) (fun v o => { v with inp := o })
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .emitW .emitX rfl w.reverse ⟨none, none⟩ S4 rfl (by simp [S4, S3, S2, S1])
        rw [List.map_reverse, List.reverse_reverse, List.length_reverse] at hp5
        let S5 := Function.update (Function.update S4 .sw []) .sfin
          (w.map (Sum.inr ∘ Sum.inl) ++
            List.replicate (c + x.length * a.length) (Sum.inr (Sum.inr false)))
        have hp6 := revTransfer_evals M.m .sx .sfin (by intro h; cases h)
          Sum.inl (.inl false)
          (fun v => v.inp) (fun v o => { v with inp := o })
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .emitX .halt rfl x.reverse ⟨none, none⟩ S5 rfl (by simp [S5, S4, S3, S2, S1])
        rw [List.map_reverse, List.reverse_reverse, List.length_reverse] at hp6
        have hS6_eq : Function.update (Function.update S5 .sx []) .sfin
            (encodeTri x w (List.replicate (c + x.length * a.length) false)) =
            (haltList M ((hornerStepFn c s).map (Equiv.refl TriBool).invFun)).stk := by
          funext k; cases k <;>
            simp [S5, S4, S3, S2, S1, M, hornerFinTM2, haltList, hornerStepFn, encodeTri,
              Function.update, List.map_id, List.append_assoc, x, w, a]
        let ev1 : EvalsTo (Turing.TM2.step M.m) _ (some ⟨some .pushC, ⟨none, none⟩, S1⟩) :=
          ⟨s.length + 1, hp1⟩
        let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .pushC, ⟨none, none⟩, S1⟩
            (some ⟨some .outer, ⟨none, none⟩, S2⟩) :=
          ⟨1, by rw [Function.iterate_one, flip_bind_some]; exact hstep2⟩
        let ev3 : EvalsTo (Turing.TM2.step M.m) ⟨some .outer, ⟨none, none⟩, S2⟩
            (some ⟨some .emitA, ⟨none, none⟩, S3⟩) := ⟨a.length * (2 * x.length + 3) + 1, hp3⟩
        let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitA, ⟨none, none⟩, S3⟩
            (some ⟨some .emitW, ⟨none, none⟩, S4⟩) := ⟨c + x.length * a.length + 1, hp4⟩
        let ev5 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitW, ⟨none, none⟩, S4⟩
            (some ⟨some .emitX, ⟨none, none⟩, S5⟩) := ⟨w.length + 1, hp5⟩
        let ev6 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitX, ⟨none, none⟩, S5⟩
            (some ⟨some .halt, ⟨none, none⟩,
              (haltList M ((hornerStepFn c s).map (Equiv.refl TriBool).invFun)).stk⟩) :=
          ⟨x.length + 1, by
            rw [show x.map Sum.inl ++ S5 .sfin =
              encodeTri x w (List.replicate (c + x.length * a.length) false) by
                simp [S5, encodeTri, List.map_replicate, List.append_assoc]] at hp6
            rw [hS6_eq] at hp6; exact hp6⟩
        let ev7 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, ⟨none, none⟩, _⟩
            (some (haltList M ((hornerStepFn c s).map (Equiv.refl TriBool).invFun))) := ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
          (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, id_eq, sq]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
        have hpart : ∀ l : List TriBool,
            (l.filterMap (fun | .inl b => some b | _ => none)).length +
            (l.filterMap (fun | .inr (.inl b) => some b | _ => none)).length +
            (l.filterMap (fun | .inr (.inr b) => some b | _ => none)).length = l.length := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih =>
              cases hd with
              | inl _ => simp; omega
              | inr r => cases r <;> (simp; omega)
        have hxyz : x.length + w.length + a.length = s.length := hpart s
        have hmul : x.length * a.length ≤ s.length * s.length := Nat.mul_le_mul hx_le ha_le
        have ha_expand : a.length * (2 * x.length + 3) = 2 * (x.length * a.length) + 3 * a.length := by ring
        omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .sx => inferInstance
    | .sx2 => inferInstance
    | .sw => inferInstance
    | .sa => inferInstance
    | .sout => inferInstance
    | .sfin => inferInstance

def hornerFold (cs : List ℕ) (s : List TriBool) : List TriBool :=
  cs.foldl (fun acc c => hornerStepFn c acc) s

def hornerCoeffs (q : Polynomial ℕ) : List ℕ :=
  (List.range (q.natDegree + 1)).reverse.map q.coeff

private lemma hornerFold_encodeTri_rep (cs : List ℕ) (x w : List Bool) (k : ℕ) :
    hornerFold cs (encodeTri x w (List.replicate k false)) =
      encodeTri x w (List.replicate (cs.foldl (fun a c => c + x.length * a) k) false) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c rs ih =>
      simp only [hornerFold, List.foldl_cons, hornerStepFn_encodeTri, List.length_replicate]
      exact ih (c + x.length * k)

private lemma foldl_horner_range (q : Polynomial ℕ) (n : ℕ) :
    ∀ k : ℕ, ((List.range k).reverse.map q.coeff).foldl (fun a c => c + n * a) 0 =
      ∑ i ∈ Finset.range k, q.coeff i * n ^ i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldl_cons, Nat.mul_zero, Nat.add_zero]
      have hgen : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun r c => c + n * r) a =
            l.foldl (fun r c => c + n * r) 0 + a * n ^ l.length := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons c rs ihr =>
            intro a
            simp only [List.foldl_cons, List.length_cons, Nat.pow_succ, Nat.mul_zero, Nat.add_zero]
            rw [ihr (c + n * a), ihr c]
            ring
      rw [hgen, ih, List.length_map, List.length_reverse, List.length_range,
        Finset.sum_range_succ, Nat.add_comm]

lemma hornerFold_coeffs_eval (q : Polynomial ℕ) (x w : List Bool) :
    hornerFold (hornerCoeffs q) (encodeTri x w []) =
      encodeTri x w (List.replicate (q.eval x.length) false) := by
  have := hornerFold_encodeTri_rep (hornerCoeffs q) x w 0
  simp only [List.replicate_zero] at this
  rw [this, hornerCoeffs, foldl_horner_range q x.length (q.natDegree + 1),
    Polynomial.eval_eq_sum_range]

noncomputable def hornerFoldFinStackTM2 : ∀ cs : List ℕ,
    FinStackTM2ComputableInPolyTime (id : List TriBool → List TriBool)
      (id : List TriBool → List TriBool) (hornerFold cs)
  | [] => idFinStackTM2 id
  | c :: rs => compFinStackTM2 (hornerStepCarryFinStackTM2 c) (hornerFoldFinStackTM2 rs)

/-- Polynomial-time `FinStackTM2` mapping `(x, w)` to `(x, w, replicate (q.eval x.length) false)`. -/
noncomputable def hornerPolyCarryFinStackTM2 (q : Polynomial ℕ) :
    FinStackTM2ComputableInPolyTime
      (encodingProd (encodingList Bool) (encodingList Bool)).encode
      (id : List TriBool → List TriBool)
      (fun p => encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false)) :=
  let lift : List (Bool ⊕ Bool) → List TriBool :=
    List.map (fun | .inl b => .inl b | .inr b => .inr (.inl b))
  have h1 := mapListFinStackTM2 (αΓ := Bool ⊕ Bool) (βΓ := TriBool)
    (fun | .inl b => .inl b | .inr b => .inr (.inl b))
  have h2 := compFinStackTM2 h1 (hornerFoldFinStackTM2 (hornerCoeffs q))
  finStackReencode
    (eb₂ := (id : List TriBool → List TriBool))
    (f₂ := fun p : List Bool × List Bool => encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
    h2 (encodingProd (encodingList Bool) (encodingList Bool)).encode
    (fun _ => rfl)
    (fun ⟨x, w⟩ => by
      have hl : lift ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w)) =
          encodeTri x w [] := by
        simp [lift, encodeTri, encodingProd, encodingList, List.map_map, Function.comp_def]
      show hornerFold (hornerCoeffs q) (lift _) = _
      rw [hl, hornerFold_coeffs_eval]
      simp [encodeTri])

/-! ### Exact witness-length checking and guarded verifier execution -/

inductive CmpLenLbl : Type
  | split | cmp | emitW | emitY | clearAOk | clearY | clearW | clearA | clearSW | pushNone | halt
deriving DecidableEq
instance : Fintype CmpLenLbl :=
  ⟨{.split, .cmp, .emitW, .emitY, .clearAOk, .clearY, .clearW, .clearA, .clearSW, .pushNone, .halt},
    fun k => by cases k <;> simp⟩

inductive CmpLenStk : Type
  | s0 | sy | sw | swKeep | sa | sout
deriving DecidableEq
instance : Fintype CmpLenStk :=
  ⟨{.s0, .sy, .sw, .swKeep, .sa, .sout}, fun k => by cases k <;> simp⟩

abbrev cmpLenΓ : CmpLenStk → Type
  | .s0 => TriBool
  | .sy => Bool
  | .sw => Bool
  | .swKeep => Bool
  | .sa => Bool
  | .sout => Option (Bool ⊕ Bool)

structure CmpLenState where
  inp : Option TriBool
  b : Option Bool
  out : Option (Option (Bool ⊕ Bool))
deriving DecidableEq
instance : Fintype CmpLenState :=
  Fintype.ofEquiv (Option TriBool × Option Bool × Option (Option (Bool ⊕ Bool)))
    { toFun := fun ⟨i, b, o⟩ => ⟨i, b, o⟩
      invFun := fun s => ⟨s.inp, s.b, s.out⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

def cmpLenProg : CmpLenLbl → Turing.TM2.Stmt cmpLenΓ CmpLenLbl CmpLenState
  | .split =>
      .pop .s0 (fun v o => { v with inp := o })
        (.branch (fun v => v.inp.isSome)
          (.branch (fun v => match v.inp with | some (.inl _) => true | _ => false)
            (.push .sy (fun v => match v.inp with | some (.inl b) => b | _ => false)
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .split)))
            (.branch (fun v => match v.inp with | some (.inr (.inl _)) => true | _ => false)
              (.push .sw (fun v => match v.inp with | some (.inr (.inl b)) => b | _ => false)
                (.push .swKeep (fun v => match v.inp with | some (.inr (.inl b)) => b | _ => false)
                  (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .split))))
              (.push .sa (fun v => match v.inp with | some (.inr (.inr b)) => b | _ => false)
                (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .split)))))
          (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .cmp)))
  | .cmp =>
      .pop .sw (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.pop .sa (fun v o => { v with b := o })
            (.branch (fun v => v.b.isSome)
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .cmp))
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .clearY))))
          (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .emitW)))
  | .emitW =>
      revTransferStmt .swKeep .sout (fun b => some (.inr b)) none
        (fun v => v.out) (fun v o => { v with out := o }) .emitW .emitY
  | .emitY =>
      revTransferStmt .sy .sout (fun b => some (.inl b)) none
        (fun v => v.out) (fun v o => { v with out := o }) .emitY .clearAOk
  | .clearAOk => clearStackStmt .sa (fun v => v.b) (fun v o => { v with b := o }) .clearAOk .halt
  | .clearY => clearStackStmt .sy (fun v => v.b) (fun v o => { v with b := o }) .clearY .clearW
  | .clearW => clearStackStmt .swKeep (fun v => v.b) (fun v o => { v with b := o }) .clearW .clearA
  | .clearA => clearStackStmt .sa (fun v => v.b) (fun v o => { v with b := o }) .clearA .clearSW
  | .clearSW => clearStackStmt .sw (fun v => v.b) (fun v o => { v with b := o }) .clearSW .pushNone
  | .pushNone => pushConstStmt .sout [none] .halt
  | .halt => .halt

abbrev cmpLenFinTM2 : FinTM2 where
  K := CmpLenStk
  k₀ := .s0
  k₁ := .sout
  Γ := cmpLenΓ
  Λ := CmpLenLbl
  main := .split
  σ := CmpLenState
  initialState := ⟨none, none, none⟩
  m := cmpLenProg

def cmpLenTagFn (s : List TriBool) : List (Option (Bool ⊕ Bool)) :=
  let y := s.filterMap (fun | .inl b => some b | _ => none)
  let w := s.filterMap (fun | .inr (.inl b) => some b | _ => none)
  let a := s.filterMap (fun | .inr (.inr b) => some b | _ => none)
  if w.length ≤ a.length then (y.map Sum.inl ++ w.map Sum.inr).map some else [none]

lemma cmpLen_split_evals (s : List TriBool) (S : ∀ k, List (cmpLenΓ k)) (h0 : S .s0 = s) :
    (flip bind (Turing.TM2.step cmpLenFinTM2.m))^[s.length + 1]
        (some ⟨some .split, ⟨none, none, none⟩, S⟩) =
      some ⟨some .cmp, ⟨none, none, none⟩,
        Function.update
          (Function.update
            (Function.update
              (Function.update (Function.update S .s0 []) .sy
                ((s.filterMap (fun | .inl b => some b | _ => none)).reverse ++ S .sy))
              .sw ((s.filterMap (fun | .inr (.inl b) => some b | _ => none)).reverse ++ S .sw))
            .swKeep ((s.filterMap (fun | .inr (.inl b) => some b | _ => none)).reverse ++ S .swKeep))
          .sa ((s.filterMap (fun | .inr (.inr b) => some b | _ => none)).reverse ++ S .sa)⟩ := by
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
          some ⟨some .cmp, ⟨none, none, none⟩, S⟩ := by
        change some (Turing.TM2.stepAux (cmpLenProg .split) ⟨none, none, none⟩ S) = _
        simp only [cmpLenProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      change Turing.TM2.step cmpLenFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ = _
      rw [hstep]; congr 2; funext k; cases k <;> simp [Function.update, h0]
  | cons t rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases t with
      | inl b =>
          let S' := Function.update (Function.update S .s0 rest) .sy (b :: S .sy)
          have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
              some ⟨some .split, ⟨none, none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (cmpLenProg .split) ⟨none, none, none⟩ S) = _
            simp only [cmpLenProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            exact rfl
          rw [hstep, ih S' rfl]; congr 2; funext k
          cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
      | inr u =>
          cases u with
          | inl b =>
              let S' := Function.update
                (Function.update (Function.update S .s0 rest) .sw (b :: S .sw))
                .swKeep (b :: S .swKeep)
              have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
                  some ⟨some .split, ⟨none, none, none⟩, S'⟩ := by
                change some (Turing.TM2.stepAux (cmpLenProg .split) ⟨none, none, none⟩ S) = _
                simp only [cmpLenProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
                  Option.isSome_some, cond]
                exact rfl
              rw [hstep, ih S' rfl]; congr 2; funext k
              cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
          | inr b =>
              let S' := Function.update (Function.update S .s0 rest) .sa (b :: S .sa)
              have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
                  some ⟨some .split, ⟨none, none, none⟩, S'⟩ := by
                change some (Turing.TM2.stepAux (cmpLenProg .split) ⟨none, none, none⟩ S) = _
                simp only [cmpLenProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
                  Option.isSome_some, cond]
                exact rfl
              rw [hstep, ih S' rfl]; congr 2; funext k
              cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]

lemma cmpLen_cmp_evals :
    ∀ (w a : List Bool) (S : ∀ k, List (cmpLenΓ k)),
      S .sw = w → S .sa = a →
      ∃ steps : ℕ, steps ≤ w.length + 1 ∧
        (flip bind (Turing.TM2.step cmpLenFinTM2.m))^[steps]
            (some ⟨some .cmp, ⟨none, none, none⟩, S⟩) =
          some ⟨some (if w.length ≤ a.length then .emitW else .clearY), ⟨none, none, none⟩,
            Function.update (Function.update S .sw (w.drop (a.length + 1))) .sa
              (a.drop w.length)⟩ := by
  intro w
  induction w with
  | nil =>
      intro a S hw ha
      refine ⟨1, le_rfl, ?_⟩
      have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
          some ⟨some .emitW, ⟨none, none, none⟩, S⟩ := by
        change some (Turing.TM2.stepAux (cmpLenProg .cmp) ⟨none, none, none⟩ S) = _
        simp only [cmpLenProg, Turing.TM2.stepAux, hw, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, hw]
      change Turing.TM2.step cmpLenFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ = _
      rw [hstep]; simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_nil, List.drop_zero]
      congr 2; funext k; cases k <;> simp [Function.update, hw, ha]
  | cons bw rw ih =>
      intro a S hw ha
      cases a with
      | nil =>
          refine ⟨1, by simp, ?_⟩
          have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
              some ⟨some .clearY, ⟨none, none, none⟩, Function.update S .sw rw⟩ := by
            change some (Turing.TM2.stepAux (cmpLenProg .cmp) ⟨none, none, none⟩ S) = _
            have hupd_sa : Function.update S .sw rw .sa = [] := by
              rw [Function.update_of_ne (by intro h; cases h), ha]
            simp only [cmpLenProg, Turing.TM2.stepAux, hw, List.head?_cons, List.tail_cons,
              Option.isSome_some, hupd_sa, List.head?_nil, List.tail_nil, Option.isSome_none, cond]
            congr 2; funext k; cases k <;> simp [Function.update, ha]
          change Turing.TM2.step cmpLenFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ = _
          rw [hstep]; simp only [List.length_cons, List.length_nil,
            List.drop_succ_cons, List.drop_zero, List.drop_nil]
          congr 2; funext k; cases k <;> simp [Function.update, ha]
      | cons ba ra =>
          let S' := Function.update (Function.update S .sw rw) .sa ra
          have hstep : Turing.TM2.step cmpLenFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
              some ⟨some .cmp, ⟨none, none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (cmpLenProg .cmp) ⟨none, none, none⟩ S) = _
            have hupd_sa : Function.update S .sw rw .sa = ba :: ra := by
              rw [Function.update_of_ne (by intro h; cases h), ha]
            simp only [cmpLenProg, Turing.TM2.stepAux, hw, List.head?_cons, List.tail_cons,
              Option.isSome_some, hupd_sa, cond]
            rfl
          rcases ih ra S' rfl (by simp [S']) with ⟨steps, hst, hrun⟩
          refine ⟨steps + 1, by simp; omega, ?_⟩
          rw [Function.iterate_succ_apply, flip_bind_some, hstep, hrun]
          simp only [List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons]
          congr 2; funext k; cases k <;> simp [S', Function.update]

/-- Linear-time `FinStackTM2` tagging `(y, w)` with `[none]` iff `w.length > a.length`. -/
noncomputable def cmpLenTagFinStackTM2 :
    FinStackTM2ComputableInPolyTime (id : List TriBool → List TriBool)
      (id : List (Option (Bool ⊕ Bool)) → List (Option (Bool ⊕ Bool))) cmpLenTagFn where
  toTM2 :=
    { tm := cmpLenFinTM2
      inputAlphabet := Equiv.refl TriBool
      outputAlphabet := Equiv.refl (Option (Bool ⊕ Bool))
      time := Polynomial.C 5 * Polynomial.X + Polynomial.C 12
      outputsFun := fun s => by
        let M := cmpLenFinTM2
        let y := s.filterMap (fun | .inl b => some b | _ => none)
        let w := s.filterMap (fun | .inr (.inl b) => some b | _ => none)
        let a := s.filterMap (fun | .inr (.inr b) => some b | _ => none)
        have hy_le : y.length ≤ s.length := List.length_filterMap_le _ _
        have hw_le : w.length ≤ s.length := List.length_filterMap_le _ _
        have ha_le : a.length ≤ s.length := List.length_filterMap_le _ _
        have h0 : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .s0 = s := by
          have := initList_stk_eq M (s.map (Equiv.refl TriBool).invFun)
          dsimp only [M, cmpLenFinTM2] at this
          simpa [List.map_id] using this
        have hS0 : ∀ k : CmpLenStk, k ≠ .s0 →
            (initList M (s.map (Equiv.refl TriBool).invFun)).stk k = [] := fun k hk =>
          initList_stk_ne M _ hk
        have hp1 := cmpLen_split_evals s _ h0
        have hpy : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .sy = [] := hS0 _ (by intro h; cases h)
        have hpw : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .sw = [] := hS0 _ (by intro h; cases h)
        have hpk : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .swKeep = [] := hS0 _ (by intro h; cases h)
        have hpa : (initList M (s.map (Equiv.refl TriBool).invFun)).stk .sa = [] := hS0 _ (by intro h; cases h)
        rw [hpy, hpw, hpk, hpa] at hp1
        simp only [List.append_nil] at hp1
        let S1 := Function.update
          (Function.update
            (Function.update
              (Function.update (Function.update (initList M (s.map (Equiv.refl TriBool).invFun)).stk .s0 [])
                .sy y.reverse)
              .sw w.reverse)
            .swKeep w.reverse)
          .sa a.reverse
        have hex := cmpLen_cmp_evals w.reverse a.reverse S1 (by simp [S1]) rfl
        have hst_spec := Classical.choose_spec hex
        have hst_le : Classical.choose hex ≤ w.length + 1 := by
          simpa [List.length_reverse] using hst_spec.1
        have hp2 := hst_spec.2
        conv_rhs at hp2 => simp only [List.length_reverse]
        by_cases hwa : w.length ≤ a.length
        · simp only [hwa, ↓reduceIte] at hp2
          let S2 := Function.update (Function.update S1 .sw (w.reverse.drop (a.length + 1)))
            .sa (a.reverse.drop w.length)
          have hp3 := revTransfer_evals M.m .swKeep .sout (by intro h; cases h)
            (fun b => some (.inr b)) none
            (fun v => v.out) (fun v o => { v with out := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
            .emitW .emitY rfl w.reverse ⟨none, none, none⟩ S2 rfl (by simp [S2, S1])
          have hS2_out : S2 .sout = [] := by simp [S2, S1]
          rw [hS2_out, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp3
          let S3 := Function.update (Function.update S2 .swKeep []) .sout (w.map (some ∘ Sum.inr))
          have hp4 := revTransfer_evals M.m .sy .sout (by intro h; cases h)
            (fun b => some (.inl b)) none
            (fun v => v.out) (fun v o => { v with out := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
            .emitY .clearAOk rfl y.reverse ⟨none, none, none⟩ S3 rfl (by simp [S3, S2, S1])
          rw [List.map_reverse, List.reverse_reverse, List.length_reverse] at hp4
          let S4 := Function.update (Function.update S3 .sy []) .sout
            (y.map (fun b => some (.inl b)) ++ w.map (fun b => some (.inr b)))
          have hp5 := clearStack_evals M.m .sa (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clearAOk .halt rfl
            (a.reverse.drop w.length) ⟨none, none, none⟩ S4 rfl (by simp [S4, S3, S2])
          have hdrop_a_le : (a.reverse.drop w.length).length ≤ a.length := by simp
          have hS5_out : Function.update S4 .sa [] =
              (haltList M ((cmpLenTagFn s).map (Equiv.refl (Option (Bool ⊕ Bool))).invFun)).stk := by
            have hdrop : w.reverse.drop (a.length + 1) = [] :=
              List.drop_eq_nil_of_le (by simp; omega)
            dsimp only [w, a] at hwa
            funext k; cases k <;> simp [S4, S3, S2, S1, M, cmpLenFinTM2, haltList, cmpLenTagFn,
              Function.update, List.map_append, List.map_map, Function.comp_def, hdrop, hwa]
            rfl
          let ev1 : EvalsTo (Turing.TM2.step M.m) _ (some ⟨some .cmp, ⟨none, none, none⟩, S1⟩) :=
            ⟨s.length + 1, hp1⟩
          let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .cmp, ⟨none, none, none⟩, S1⟩
              (some ⟨some .emitW, ⟨none, none, none⟩, S2⟩) := ⟨Classical.choose hex, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitW, ⟨none, none, none⟩, S2⟩
              (some ⟨some .emitY, ⟨none, none, none⟩, S3⟩) := ⟨w.length + 1, hp3⟩
          let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitY, ⟨none, none, none⟩, S3⟩
              (some ⟨some .clearAOk, ⟨none, none, none⟩, S4⟩) :=
            ⟨y.length + 1, by dsimp only [S4]; rw [show S3 .sout = w.map (fun b => some (.inr b)) from rfl] at hp4; exact hp4⟩
          let ev5 : EvalsTo (Turing.TM2.step M.m) ⟨some .clearAOk, ⟨none, none, none⟩, S4⟩
              (some ⟨some .halt, ⟨none, none, none⟩,
                (haltList M ((cmpLenTagFn s).map (Equiv.refl (Option (Bool ⊕ Bool))).invFun)).stk⟩) :=
            ⟨(a.reverse.drop w.length).length + 1, by rw [hS5_out] at hp5; exact hp5⟩
          let ev6 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, ⟨none, none, none⟩, _⟩
              (some (haltList M ((cmpLenTagFn s).map (Equiv.refl (Option (Bool ⊕ Bool))).invFun))) :=
            ⟨1, rfl⟩
          refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6, ?_⟩
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
          dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6]; omega
        · simp only [hwa, ↓reduceIte] at hp2
          let S2 := Function.update (Function.update S1 .sw (w.reverse.drop (a.length + 1)))
            .sa (a.reverse.drop w.length)
          have hp3 := clearStack_evals M.m .sy (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clearY .clearW rfl
            y.reverse ⟨none, none, none⟩ S2 rfl (by simp [S2, S1])
          rw [List.length_reverse] at hp3
          let S3 := Function.update S2 .sy []
          have hp4 := clearStack_evals M.m .swKeep (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clearW .clearA rfl
            w.reverse ⟨none, none, none⟩ S3 rfl (by simp [S3, S2, S1])
          rw [List.length_reverse] at hp4
          let S4 := Function.update S3 .swKeep []
          have hp5 := clearStack_evals M.m .sa (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clearA .clearSW rfl
            (a.reverse.drop w.length) ⟨none, none, none⟩ S4 rfl (by simp [S4, S3, S2])
          have hdrop_le : (a.reverse.drop w.length).length ≤ a.length := by simp
          let S5 := Function.update S4 .sa []
          have hp6 := clearStack_evals M.m .sw (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clearSW .pushNone rfl
            (w.reverse.drop (a.length + 1)) ⟨none, none, none⟩ S5 rfl (by simp [S5, S4, S3, S2])
          have hdrop_w_le : (w.reverse.drop (a.length + 1)).length ≤ w.length := by simp
          let S6 := Function.update S5 .sw []
          have hstep7 : Turing.TM2.step M.m ⟨some .pushNone, ⟨none, none, none⟩, S6⟩ =
              some ⟨some .halt, ⟨none, none, none⟩,
                (haltList M ((cmpLenTagFn s).map (Equiv.refl (Option (Bool ⊕ Bool))).invFun)).stk⟩ := by
            have h := stepAux_pushConstStmt (K := CmpLenStk) (Γ := cmpLenΓ)
              (Λ := CmpLenLbl) (σ := CmpLenState)
              .sout [none] CmpLenLbl.halt ⟨none, none, none⟩ S6
            change some (Turing.TM2.stepAux (cmpLenProg .pushNone) ⟨none, none, none⟩ S6) = _
            dsimp only [cmpLenProg]; rw [h]
            congr 2; funext k; cases k <;>
              (try dsimp only [w, a] at hwa) <;>
                simp [S6, S5, S4, S3, S2, S1, M, cmpLenFinTM2, haltList, cmpLenTagFn, Function.update, hwa]
          let ev1 : EvalsTo (Turing.TM2.step M.m) _ (some ⟨some .cmp, ⟨none, none, none⟩, S1⟩) :=
            ⟨s.length + 1, hp1⟩
          let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .cmp, ⟨none, none, none⟩, S1⟩
              (some ⟨some .clearY, ⟨none, none, none⟩, S2⟩) := ⟨Classical.choose hex, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step M.m) ⟨some .clearY, ⟨none, none, none⟩, S2⟩
              (some ⟨some .clearW, ⟨none, none, none⟩, S3⟩) := ⟨y.length + 1, hp3⟩
          let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some .clearW, ⟨none, none, none⟩, S3⟩
              (some ⟨some .clearA, ⟨none, none, none⟩, S4⟩) := ⟨w.length + 1, hp4⟩
          let ev5 : EvalsTo (Turing.TM2.step M.m) ⟨some .clearA, ⟨none, none, none⟩, S4⟩
              (some ⟨some .clearSW, ⟨none, none, none⟩, S5⟩) := ⟨(a.reverse.drop w.length).length + 1, hp5⟩
          let ev6 : EvalsTo (Turing.TM2.step M.m) ⟨some .clearSW, ⟨none, none, none⟩, S5⟩
              (some ⟨some .pushNone, ⟨none, none, none⟩, S6⟩) := ⟨(w.reverse.drop (a.length + 1)).length + 1, hp6⟩
          let ev7 : EvalsTo (Turing.TM2.step M.m) ⟨some .pushNone, ⟨none, none, none⟩, S6⟩
              (some ⟨some .halt, ⟨none, none, none⟩,
                (haltList M ((cmpLenTagFn s).map (Equiv.refl (Option (Bool ⊕ Bool))).invFun)).stk⟩) :=
            ⟨1, by rw [Function.iterate_one]; dsimp only [flip, Option.bind]; exact hstep7⟩
          let ev8 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, ⟨none, none, none⟩, _⟩
              (some (haltList M ((cmpLenTagFn s).map (Equiv.refl (Option (Bool ⊕ Bool))).invFun))) :=
            ⟨1, rfl⟩
          refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
            (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7) ev8, ?_⟩
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
          have hpart : ∀ l : List TriBool,
              (l.filterMap (fun | .inl b => some b | _ => none)).length +
              (l.filterMap (fun | .inr (.inl b) => some b | _ => none)).length +
              (l.filterMap (fun | .inr (.inr b) => some b | _ => none)).length = l.length := by
            intro l; induction l with
            | nil => simp
            | cons hd tl ih =>
                cases hd with
                | inl _ => simp; omega
                | inr r => cases r <;> (simp; omega)
          have hxyz : y.length + w.length + a.length = s.length := hpart s
          dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8]; omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .sy => inferInstance
    | .sw => inferInstance
    | .swKeep => inferInstance
    | .sa => inferInstance
    | .sout => inferInstance

/-- Guarded execution of a Boolean-output `FinStackTM2` verifier on `List (Option αΓ)`:
outputs `[false]` on `[none]`, and runs `hV` on `xs` for `xs.map some`. -/
inductive GuardAuxStk : Type | inp | tmp | rev | out deriving DecidableEq
instance : Fintype GuardAuxStk := ⟨{.inp, .tmp, .rev, .out}, fun k => by cases k <;> simp⟩

abbrev guardAuxΓ (αΓ : Type) : GuardAuxStk → Type
  | .inp => Option αΓ
  | .tmp => αΓ
  | .rev => Bool
  | .out => Bool

inductive GuardLbl (Λ : Type) : Type
  | check | copy | clearInp | pushFalse | loadSub | run (l : Λ) | revOut | emitOut | halt
deriving DecidableEq

instance {Λ : Type} [Fintype Λ] : Fintype (GuardLbl Λ) :=
  Fintype.ofEquiv (Λ ⊕ Fin 8)
    { toFun := fun
        | .inl l => .run l
        | .inr 0 => .check
        | .inr 1 => .copy
        | .inr 2 => .clearInp
        | .inr 3 => .pushFalse
        | .inr 4 => .loadSub
        | .inr 5 => .revOut
        | .inr 6 => .emitOut
        | .inr 7 => .halt
      invFun := fun
        | .run l => .inl l
        | .check => .inr 0
        | .copy => .inr 1
        | .clearInp => .inr 2
        | .pushFalse => .inr 3
        | .loadSub => .inr 4
        | .revOut => .inr 5
        | .emitOut => .inr 6
        | .halt => .inr 7
      left_inv := fun x => by cases x with | inl _ => rfl | inr i => fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

structure GuardAuxState (αΓ : Type) where
  inp : Option (Option αΓ)
  tmp : Option αΓ
  b : Option Bool
deriving DecidableEq
instance {αΓ : Type} [Fintype αΓ] : Fintype (GuardAuxState αΓ) :=
  Fintype.ofEquiv (Option (Option αΓ) × Option αΓ × Option Bool)
    { toFun := fun ⟨a, b, c⟩ => ⟨a, b, c⟩
      invFun := fun s => ⟨s.inp, s.tmp, s.b⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

def guardProg {αΓ : Type} [Inhabited αΓ]
    (sub : FinTM2) (eIn : αΓ ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ Bool) :
    let _ := sub.kDecidableEq
    GuardLbl sub.Λ →
      Turing.TM2.Stmt (sumΓ (guardAuxΓ αΓ) sub.Γ) (GuardLbl sub.Λ)
        (GuardAuxState αΓ × sub.σ)
  | .check =>
      .peek (.inl .inp) (fun v o => ({ v.1 with inp := o }, v.2))
        (.branch (fun v => match v.1.inp with | some none => true | _ => false)
          (.load (fun v => (⟨none, none, none⟩, v.2)) (.goto fun _ => .clearInp))
          (.load (fun v => (⟨none, none, none⟩, v.2)) (.goto fun _ => .copy)))
  | .copy =>
      .pop (.inl .inp) (fun v o => ({ v.1 with inp := o }, v.2))
        (.branch (fun v => v.1.inp.isSome)
          (.branch (fun v => match v.1.inp with | some (some _) => true | _ => false)
            (.push (.inl .tmp) (fun v => match v.1.inp with | some (some a) => a | _ => default)
              (.load (fun v => (⟨none, none, none⟩, v.2)) (.goto fun _ => .copy)))
            (.load (fun v => (⟨none, none, none⟩, v.2)) (.goto fun _ => .copy)))
          (.load (fun v => (⟨none, none, none⟩, v.2)) (.goto fun _ => .loadSub)))
  | .clearInp =>
      clearStackStmt (.inl .inp) (fun v => v.1.inp) (fun v o => ({ v.1 with inp := o }, v.2))
        .clearInp .pushFalse
  | .pushFalse => pushConstStmt (.inl .out) [false] .halt
  | .loadSub =>
      revTransferStmt (.inl .tmp) (.inr sub.k₀) eIn (eIn default)
        (fun v => v.1.tmp.map eIn) (fun v o => ({ v.1 with tmp := o.map eIn.symm }, v.2))
        .loadSub (.run sub.main)
  | .run l => embedStmtR GuardLbl.run GuardLbl.revOut (sub.m l)
  | .revOut =>
      revTransferStmt (.inr sub.k₁) (.inl .rev) eOut false
        (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
        .revOut .emitOut
  | .emitOut =>
      revTransferStmt (.inl .rev) (.inl .out) id false
        (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
        .emitOut .halt
  | .halt => .halt

lemma guard_copy_evals {αΓ : Type} [Inhabited αΓ]
    (sub : FinTM2) (eIn : αΓ ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ Bool) :
    let _ := sub.kDecidableEq
    let M := guardProg sub eIn eOut
    ∀ (xs : List αΓ) (S : ∀ k, List (sumΓ (guardAuxΓ αΓ) sub.Γ k)),
      S (.inl .inp) = xs.map some →
      (flip bind (Turing.TM2.step M))^[xs.length + 1]
          (some ⟨some .copy, (⟨none, none, none⟩, sub.initialState), S⟩) =
        some ⟨some .loadSub, (⟨none, none, none⟩, sub.initialState),
          Function.update (Function.update S (.inl .inp) []) (.inl .tmp)
            (xs.reverse ++ S (.inl .tmp))⟩ := by
  let _ := sub.kDecidableEq
  let M := guardProg sub eIn eOut
  intro _ _ xs
  induction xs with
  | nil =>
      intro S h0
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      have hstep : Turing.TM2.step M ⟨some .copy, (⟨none, none, none⟩, sub.initialState), S⟩ =
          some ⟨some .loadSub, (⟨none, none, none⟩, sub.initialState), S⟩ := by
        change some (Turing.TM2.stepAux (M .copy) _ S) = _
        simp only [M, guardProg, Turing.TM2.stepAux, h0, List.map_nil, List.head?_nil,
          List.tail_nil, Option.isSome_none, cond]
        congr 2; funext k
        by_cases hk : k = .inl .inp
        · subst hk; simp [Function.update, h0]
        · simp [Function.update, hk]
      change Turing.TM2.step M ⟨some .copy, (⟨none, none, none⟩, sub.initialState), S⟩ = _
      rw [hstep]; congr 2; funext k
      by_cases h1 : k = .inl .tmp
      · subst h1; simp [Function.update]
      · by_cases h2 : k = .inl .inp
        · subst h2; simp [Function.update, h0]
        · simp [Function.update, h1, h2]
  | cons a rest ih =>
      intro S h0
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      let S' := Function.update (Function.update S (.inl .inp) (rest.map some))
        (.inl .tmp) (a :: S (.inl .tmp))
      have hstep : Turing.TM2.step M ⟨some .copy, (⟨none, none, none⟩, sub.initialState), S⟩ =
          some ⟨some .copy, (⟨none, none, none⟩, sub.initialState), S'⟩ := by
        change some (Turing.TM2.stepAux (M .copy) _ S) = _
        simp only [M, guardProg, Turing.TM2.stepAux, h0, List.map_cons, List.head?_cons,
          List.tail_cons, Option.isSome_some, cond]
        rw [Function.update_of_ne (by intro h; cases h)]
      rw [hstep, ih S' rfl]; congr 2; funext k
      by_cases h1 : k = .inl .tmp
      · subst h1; simp [S', Function.update, List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = .inl .inp
        · subst h2; simp [Function.update]
        · simp [S', Function.update, h1, h2]

/-- Auxiliary `FinTM2` guarding `sub` on `Option`-tagged pair inputs. -/
noncomputable abbrev guardFinTM2 {αΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    (sub : FinTM2) (hfin : ∀ k, Fintype (sub.Γ k))
    (eIn : (αΓ ⊕ Bool) ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ Bool) : FinTM2 :=
  letI : DecidableEq sub.K := sub.kDecidableEq
  letI : Fintype sub.K := sub.kFin
  letI : Fintype sub.Λ := sub.ΛFin
  letI : Fintype sub.σ := sub.σFin
  letI : ∀ k, Fintype (sub.Γ k) := hfin
  { K := GuardAuxStk ⊕ sub.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := sumΓ (guardAuxΓ (αΓ ⊕ Bool)) sub.Γ
    Λ := GuardLbl sub.Λ
    main := .check
    σ := GuardAuxState (αΓ ⊕ Bool) × sub.σ
    initialState := (⟨none, none, none⟩, sub.initialState)
    m := guardProg sub eIn eOut }

/-- Encoding of `Option (List αΓ × List Bool)` over `Option (αΓ ⊕ Bool)` using `[none]` for `none`
and `some`-tagged pair encoding for `some p`. -/
abbrev optPairEnc {αΓ : Type} (o : Option (List αΓ × List Bool)) : List (Option (αΓ ⊕ Bool)) :=
  match o with
  | none => [none]
  | some p => ((encodingProd (encodingList αΓ) (encodingList Bool)).encode p).map some

/-- `guardOptFinStackTM2`: clean specification on `Option (List αΓ × List Bool)` inputs,
avoiding arbitrary malformed `Option` lists. -/
noncomputable def guardOptFinStackTM2 {αΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    {V : List αΓ × List Bool → Bool}
    (hV : FinStackTM2ComputableInPolyTime
      (encodingProd (encodingList αΓ) (encodingList Bool)).encode encodeBool V) :
    FinStackTM2ComputableInPolyTime
      (optPairEnc (αΓ := αΓ))
      encodeBool
      (fun o => match o with | none => false | some p => V p) :=
  let sub := hV.toTM2.tm
  letI : DecidableEq sub.K := sub.kDecidableEq
  letI : Fintype sub.Λ := sub.ΛFin
  letI : Fintype sub.σ := sub.σFin
  letI : ∀ k, Fintype (sub.Γ k) := hV.stkAlphabetFin
  let eIn : (αΓ ⊕ Bool) ≃ sub.Γ sub.k₀ := hV.toTM2.inputAlphabet.symm
  let eOut : sub.Γ sub.k₁ ≃ Bool := hV.toTM2.outputAlphabet
  let M := guardFinTM2 sub hV.stkAlphabetFin eIn eOut
  { toTM2 :=
      { tm := M
        inputAlphabet := Equiv.refl (Option (αΓ ⊕ Bool))
        outputAlphabet := Equiv.refl Bool
        time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * outLenPoly hV.toTM2 +
          hV.toTM2.time + Polynomial.C 10
        outputsFun := fun o => by
          cases o with
          | none =>
              have h0 : (initList M (([none] : List (Option (αΓ ⊕ Bool))).map
                  (Equiv.refl _).invFun)).stk (.inl .inp) = [none] := by
                have := initList_stk_eq M (([none] : List (Option (αΓ ⊕ Bool))).map
                  (Equiv.refl _).invFun)
                dsimp only [M] at this; simpa [List.map_id] using this
              have hS0 : ∀ k : GuardAuxStk ⊕ sub.K, k ≠ .inl .inp →
                  (initList M (([none] : List (Option (αΓ ⊕ Bool))).map
                    (Equiv.refl _).invFun)).stk k = [] := fun k hk => initList_stk_ne M _ hk
              have hstep1 : Turing.TM2.step M.m
                  (initList M (([none] : List (Option (αΓ ⊕ Bool))).map (Equiv.refl _).invFun)) =
                  some ⟨some .clearInp, (⟨none, none, none⟩, sub.initialState),
                    (initList M (([none] : List (Option (αΓ ⊕ Bool))).map (Equiv.refl _).invFun)).stk⟩ := by
                change some (Turing.TM2.stepAux (M.m .check) _ _) = _
                simp only [M, guardProg, Turing.TM2.stepAux, cond]
                rfl
              have hp2 := clearStack_evals M.m (.inl .inp)
                (fun v => v.1.inp) (fun v o => ({ v.1 with inp := o }, v.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl)
                .clearInp .pushFalse rfl [none] (⟨none, none, none⟩, sub.initialState) _ rfl h0
              let S2 := Function.update
                (initList M (([none] : List (Option (αΓ ⊕ Bool))).map (Equiv.refl _).invFun)).stk
                (.inl .inp) []
              have hstep3 : Turing.TM2.step M.m
                  ⟨some .pushFalse, (⟨none, none, none⟩, sub.initialState), S2⟩ =
                  some ⟨some .halt, (⟨none, none, none⟩, sub.initialState),
                    (haltList M ((encodeBool false).map (Equiv.refl Bool).invFun)).stk⟩ := by
                have h := stepAux_pushConstStmt (K := GuardAuxStk ⊕ sub.K)
                  (Γ := sumΓ (guardAuxΓ (αΓ ⊕ Bool)) sub.Γ) (Λ := GuardLbl sub.Λ)
                  (σ := GuardAuxState (αΓ ⊕ Bool) × sub.σ)
                  (.inl .out) [false] GuardLbl.halt (⟨none, none, none⟩, sub.initialState) S2
                change some (Turing.TM2.stepAux (guardProg sub eIn eOut .pushFalse) _ S2) = _
                dsimp only [guardProg]; rw [h]
                congr 2; funext k; cases k with
                | inl a => cases a <;> simp [S2, M, haltList, encodeBool, Function.update]
                | inr b => simp [S2, M, haltList, Function.update]
              let ev1 : EvalsTo (Turing.TM2.step M.m)
                  (initList M (([none] : List (Option (αΓ ⊕ Bool))).map (Equiv.refl _).invFun))
                  (some ⟨some .clearInp, (⟨none, none, none⟩, sub.initialState),
                    (initList M (([none] : List (Option (αΓ ⊕ Bool))).map (Equiv.refl _).invFun)).stk⟩) :=
                ⟨1, by
                  rw [Function.iterate_one]
                  dsimp only [flip, Option.bind]; exact hstep1⟩
              let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .clearInp, _, _⟩
                  (some ⟨some .pushFalse, _, S2⟩) := ⟨2, hp2⟩
              let ev3 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .pushFalse, (⟨none, none, none⟩, sub.initialState), S2⟩
                  (some ⟨some .halt, (⟨none, none, none⟩, sub.initialState),
                    (haltList M ((encodeBool false).map (Equiv.refl Bool).invFun)).stk⟩) :=
                ⟨1, by rw [Function.iterate_one]; dsimp only [flip, Option.bind]; exact hstep3⟩
              let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, _, _⟩
                  (some (haltList M ((encodeBool false).map (Equiv.refl Bool).invFun))) := ⟨1, rfl⟩
              refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4, ?_⟩
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, List.length_singleton]
              dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]; omega
          | some p =>
              let xs := (encodingProd (encodingList αΓ) (encodingList Bool)).encode p
              have h0 : (initList M ((xs.map some).map (Equiv.refl _).invFun)).stk (.inl .inp) =
                  xs.map some := by
                have := initList_stk_eq M ((xs.map some).map (Equiv.refl _).invFun)
                dsimp only [M] at this; simpa [List.map_id] using this
              have hS0 : ∀ k : GuardAuxStk ⊕ sub.K, k ≠ .inl .inp →
                  (initList M ((xs.map some).map (Equiv.refl _).invFun)).stk k = [] := fun k hk =>
                initList_stk_ne M _ hk
              have hstep1 : Turing.TM2.step M.m
                  (initList M ((xs.map some).map (Equiv.refl _).invFun)) =
                  some ⟨some .copy, (⟨none, none, none⟩, sub.initialState),
                    (initList M ((xs.map some).map (Equiv.refl _).invFun)).stk⟩ := by
                change some (Turing.TM2.stepAux (M.m .check) _ _) = _
                cases xs with
                | nil =>
                    simp only [M, guardProg, Turing.TM2.stepAux, List.map_nil, cond]
                    rfl
                | cons _ _ =>
                    simp only [M, guardProg, Turing.TM2.stepAux, List.map_cons, cond]
                    rfl
              have hp2 := guard_copy_evals sub eIn eOut xs _ h0
              have htmp0 : (initList M ((xs.map some).map (Equiv.refl _).invFun)).stk (.inl .tmp) = [] :=
                hS0 _ (by intro h; cases h)
              rw [htmp0, List.append_nil] at hp2
              let S2 := Function.update
                (Function.update (initList M ((xs.map some).map (Equiv.refl _).invFun)).stk (.inl .inp) [])
                (.inl .tmp) xs.reverse
              have hp3 := revTransfer_evals M.m (.inl .tmp) (.inr sub.k₀) (by simp)
                eIn (eIn default)
                (fun v => v.1.tmp.map eIn) (fun v o => ({ v.1 with tmp := o.map eIn.symm }, v.2))
                (fun _ _ => by simp) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => by simp)
                .loadSub (.run sub.main) rfl xs.reverse (⟨none, none, none⟩, sub.initialState) S2 rfl rfl
              have hS2_k0 : S2 (.inr sub.k₀) = [] := by simp [S2, Function.update]
              rw [hS2_k0, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp3
              let S_aux : ∀ k, List (guardAuxΓ (αΓ ⊕ Bool) k) := fun _ => []
              let S_sub := (initList sub (xs.map hV.toTM2.inputAlphabet.invFun)).stk
              have hS3_eq : Function.update (Function.update S2 (.inl .tmp) []) (.inr sub.k₀)
                  (xs.map eIn) = sumStk S_aux S_sub := by
                funext k; cases k with
                | inl a =>
                    cases a <;> dsimp only [S2, S_aux, sumStk] <;>
                      (repeat first | rw [Function.update_self] | rw [Function.update_of_ne (by intro h; cases h)]) <;>
                      rfl
                | inr b =>
                    dsimp only [S2, S_sub, sumStk]
                    by_cases hb : b = sub.k₀
                    · subst hb
                      rw [Function.update_self, initList_stk_eq]; simp [eIn]
                    · rw [Function.update_of_ne (fun h => hb (Sum.inr.inj h)),
                          Function.update_of_ne (by intro h; cases h),
                          Function.update_of_ne (by intro h; cases h)]
                      exact (hS0 (.inr b) (by intro h; cases h)).trans (initList_stk_ne sub _ hb).symm
              rw [hS3_eq] at hp3
              let hout := hV.toTM2.outputsFun p
              let c_end := haltList sub ((encodeBool (V p)).map hV.toTM2.outputAlphabet.invFun)
              have hp4 := evalsTo_embedStmtR sub M.m GuardLbl.run GuardLbl.revOut (fun _ => rfl)
                hout.steps (initList sub (xs.map hV.toTM2.inputAlphabet.invFun)) c_end
                ⟨none, none, none⟩ S_aux rfl hout.evals_in_steps
              let S4 := sumStk S_aux c_end.stk
              have hc1 : c_end.stk sub.k₁ = (encodeBool (V p)).map hV.toTM2.outputAlphabet.invFun :=
                haltList_stk_eq sub ((encodeBool (V p)).map hV.toTM2.outputAlphabet.invFun)
              have hp5 := revTransfer_evals M.m (.inr sub.k₁) (.inl .rev) (by simp)
                eOut false
                (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl)
                .revOut .emitOut rfl ((encodeBool (V p)).map hV.toTM2.outputAlphabet.invFun)
                (⟨none, none, none⟩, c_end.var) S4 rfl (by simp [S4, hc1])
              have hmap_out : (((encodeBool (V p)).map hV.toTM2.outputAlphabet.invFun).map eOut).reverse =
                  (encodeBool (V p)).reverse := by
                simp [List.map_map, Function.comp_def, eOut]
              have hS4_rev : S4 (.inl .rev) = [] := rfl
              rw [hS4_rev, List.append_nil, hmap_out, List.length_map] at hp5
              let S5 := Function.update (Function.update S4 (.inr sub.k₁) []) (.inl .rev)
                (encodeBool (V p)).reverse
              have hp6 := revTransfer_evals M.m (.inl .rev) (.inl .out) (by intro h; cases h)
                id false
                (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl)
                .emitOut .halt rfl (encodeBool (V p)).reverse (⟨none, none, none⟩, c_end.var) S5 rfl rfl
              have hS5_out : S5 (.inl .out) = [] := rfl
              rw [hS5_out, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp6
              have hS6_eq : Function.update (Function.update S5 (.inl .rev) []) (.inl .out)
                  (encodeBool (V p)) =
                  (haltList M ((encodeBool (V p)).map (Equiv.refl Bool).invFun)).stk := by
                funext k; cases k with
                | inl a => cases a <;> simp [S5, S4, S_aux, M, haltList, Function.update, List.map_id]
                | inr b =>
                    by_cases hb : b = sub.k₁
                    · subst hb; simp [S5, S4, M, haltList, Function.update]
                    · have hce : c_end.stk b = [] := haltList_stk_ne sub _ hb
                      simp [S5, S4, M, haltList, Function.update, hb, hce]
              let ev1 : EvalsTo (Turing.TM2.step M.m)
                  (initList M ((xs.map some).map (Equiv.refl _).invFun))
                  (some ⟨some .copy, (⟨none, none, none⟩, sub.initialState),
                    (initList M ((xs.map some).map (Equiv.refl _).invFun)).stk⟩) :=
                ⟨1, by
                  rw [Function.iterate_one]
                  dsimp only [flip, Option.bind]; exact hstep1⟩
              let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .copy, _, _⟩
                  (some ⟨some .loadSub, _, S2⟩) := ⟨xs.length + 1, hp2⟩
              let ev3 : EvalsTo (Turing.TM2.step M.m) ⟨some .loadSub, _, S2⟩
                  (some ⟨some (.run sub.main), _, sumStk S_aux S_sub⟩) := ⟨xs.length + 1, hp3⟩
              let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some (.run sub.main), _, sumStk S_aux S_sub⟩
                  (some ⟨some .revOut, _, S4⟩) := ⟨hout.steps, hp4⟩
              let ev5 : EvalsTo (Turing.TM2.step M.m) ⟨some .revOut, _, S4⟩
                  (some ⟨some .emitOut, _, S5⟩) := ⟨(encodeBool (V p)).length + 1, hp5⟩
              let ev6 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .emitOut, (⟨none, none, none⟩, c_end.var), S5⟩
                  (some ⟨some .halt, (⟨none, none, none⟩, c_end.var),
                    (haltList M ((encodeBool (V p)).map (Equiv.refl Bool).invFun)).stk⟩) :=
                ⟨(encodeBool (V p)).length + 1, by rw [hS6_eq] at hp6; exact hp6⟩
              let ev7 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, _, _⟩
                  (some (haltList M ((encodeBool (V p)).map (Equiv.refl Bool).invFun))) := ⟨1, rfl⟩
              refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
                (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
              have hout_le : (encodeBool (V p)).length ≤ (outLenPoly hV.toTM2).eval xs.length := by
                simpa [xs] using tm2ComputableInPolyTime_output_length_le hV.toTM2 p
              have ht_le : hout.steps ≤ hV.toTM2.time.eval xs.length := by
                simpa [xs] using hout.steps_le_m
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, List.length_map]
              dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
              dsimp only [xs] at hout_le ht_le ⊢
              omega }
    stkAlphabetFin := sumΓFintype (Γ₁ := guardAuxΓ (αΓ ⊕ Bool)) (fun k => by cases k <;> infer_instance)
      hV.stkAlphabetFin }

/-- `InNP` is closed under polynomial-time many-one reductions (`L₁ ≤_p L₂` and `L₂ ∈ NP`
imply `L₁ ∈ NP`). -/
theorem InNP.of_reducible {L₁ L₂ : Language Bool}
    (hred : PolyTimeReducible L₁ L₂) (hNP : InNP L₂) : InNP L₁ := by
  rcases hred with ⟨f, hf_iff, ⟨hf_tm⟩⟩
  rcases hNP with ⟨q, V, hV_iff, ⟨hV_tm⟩⟩
  let hMap := mapFstFinStackTM2 (finStackOfTM2 hf_tm)
  let hHorner := hornerPolyCarryFinStackTM2 q
  let hHorner' := finStackReencode
    (eb₂ := fun p : List Bool × List Bool => encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
    (f₂ := fun p : List Bool × List Bool => p)
    hHorner id (fun _ => rfl) (fun _ => rfl)
  let hCmp := finStackReencode
    (eb₂ := optPairEnc (αΓ := Bool))
    (f₂ := fun p : List Bool × List Bool =>
      if p.2.length ≤ q.eval p.1.length then some p else none)
    cmpLenTagFinStackTM2
    (fun p : List Bool × List Bool => encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
    (fun _ => rfl)
    (fun p => by
      simp only [cmpLenTagFn, encodeTri, List.filterMap_append, List.filterMap_map,
        Function.comp_def, List.length_replicate, List.filterMap_some,
        List.filterMap_none, List.append_nil, List.nil_append]
      by_cases hw : p.2.length ≤ q.eval p.1.length
      · simp [hw, optPairEnc, encodingProd, encodingList, List.map_append, List.map_map, Function.comp_def]
      · simp [hw, optPairEnc])
  let hGuard := guardOptFinStackTM2 (finStackOfTM2 hV_tm)
  let hChain1 := compFinStackTM2 hMap hHorner'
  let hChain2 := compFinStackTM2 hChain1 hCmp
  let hChain3 := compFinStackTM2 hChain2 hGuard
  let p₁ : Polynomial ℕ := q.comp (outLenPoly hf_tm)
  refine ⟨p₁, _, ?_, ⟨hChain3.toTM2⟩⟩
  intro x
  rw [hf_iff x, hV_iff (f x)]
  have hfx_le : (f x).length ≤ (outLenPoly hf_tm).eval x.length := by
    simpa using tm2ComputableInPolyTime_output_length_le hf_tm x
  constructor
  · rintro ⟨w, hw, hvw⟩
    refine ⟨w, le_trans hw ?_, ?_⟩
    · simp only [p₁, Polynomial.eval_comp]
      exact poly_eval_mono q hfx_le
    · simp [Function.comp_def, hw, hvw]
  · rintro ⟨w, _, hvw⟩
    simp only [Function.comp_def] at hvw
    by_cases hw : w.length ≤ q.eval (f x).length
    · simp only [hw, ↓reduceIte] at hvw
      exact ⟨w, hw, hvw⟩
    · simp only [hw, ↓reduceIte] at hvw
      cases hvw
