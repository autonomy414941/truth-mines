module

public import TruthMines.Core.Complexity.CookLevin.CNF
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.TM2Kit
public import TruthMines.Core.Complexity.CookLevin.TM2Closure
public import TruthMines.Core.Complexity.CookLevin.Tableau

/-!
# Polynomial-Time Cook–Levin Reduction (`InNP L → PolyTimeReducible L SAT`)

Constructs, for any binary language `L ∈ NP` (with witness polynomial `q` and genuine Mathlib
`TM2ComputableInPolyTime` verifier `V`), a uniform polynomial-time `FinTM2` reduction mapping
`x : List Bool` to `encodeCNFBits (spec.tableauCNF (B_of x.length) (q.eval x.length) x)` and
proves `sat_npHard : NPHard SAT`.

The reduction composes three genuine `TM2ComputableInPolyTime` machines via
`FiniteStackTM2.compComputableInPolyTime`:
1. `prepCountsTM2`: computes `x`, `P = q.eval x.length` witness markers (via
   `hornerPolyCarryFinStackTM2`), and `B = c₁ + d * (encodeNat x.length).length` width bits.
2. `emitTableauTM2`: runs the exact 5-phase template loop matching `TableauSpec.tableauCNF`.
3. `encodeTokensFinStackTM2`: encodes `List CNFToken` into binary `List Bool`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Computability Turing
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ### Polynomial sizing helpers -/

/-- Sum of all coefficients of a polynomial over `ℕ`. -/
noncomputable def polyCoeffSum (p : Polynomial ℕ) : ℕ :=
  p.sum (fun _ c => c)

lemma poly_eval_le_coeffSum (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ polyCoeffSum p * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum]
  unfold polyCoeffSum Polynomial.sum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have hed : e ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp e he
  exact Nat.mul_le_mul_left _ <|
    (Nat.pow_le_pow_left (Nat.le_succ n) e).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hed)

lemma encodeNat_len_le (n : ℕ) : (encodeNat n).length ≤ n := by
  have hpos : ∀ p : PosNum, (encodePosNum p).length ≤ (p : ℕ) := by
    intro p; induction p with
    | one => simp [encodePosNum]
    | bit0 m ih =>
        have hm : 1 ≤ (m : ℕ) := Nat.succ_le_of_lt (PosNum.cast_pos m)
        simp only [encodePosNum, List.length_cons, PosNum.cast_bit0]; omega
    | bit1 m ih =>
        simp only [encodePosNum, List.length_cons, PosNum.cast_bit1]; omega
  change (encodeNum (n : Num)).length ≤ n
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p =>
      have hn : n = (p : ℕ) := by
        have := congrArg (fun m : Num => (m : ℕ)) h
        simpa using this
      rw [hn]; exact hpos p

lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-! ### Stage 1: Preparing `x`, `P = q.eval x.length`, and `B = c₁ + d * bitLen x.length` -/

/-- Token alphabet emitted by Stage 1 and consumed by Stage 2. -/
inductive PrepTok : Type
  | xBit (b : Bool)
  | pMark
  | bZero
  deriving DecidableEq

instance : Fintype PrepTok :=
  Fintype.ofList [.xBit false, .xBit true, .pMark, .bZero] (by
    intro x; cases x with
    | xBit b => cases b <;> simp
    | pMark => simp
    | bZero => simp)

instance : Inhabited PrepTok := ⟨.bZero⟩

/-- Canonical Stage-1 stream `x.map .xBit ++ replicate P .pMark ++ replicate B .bZero`. -/
def prepEncode (q : Polynomial ℕ) (c₁ d : ℕ) (x : List Bool) : List PrepTok :=
  x.map .xBit ++
    List.replicate (q.eval x.length) .pMark ++
    List.replicate (c₁ + d * (encodeNat x.length).length) .bZero

/-! #### `injLeftFinStackTM2 : x ↦ pairBoolEncoding.encode (x, [])` -/

private inductive InjLLbl : Type | toTmp | toOut | halt deriving DecidableEq
private instance : Fintype InjLLbl := Fintype.ofList [.toTmp, .toOut, .halt] (by intro l; cases l <;> simp)

private inductive InjLStk : Type | inp | tmp | out deriving DecidableEq
private instance : Fintype InjLStk := Fintype.ofList [.inp, .tmp, .out] (by intro k; cases k <;> simp)

private abbrev injLΓ : InjLStk → Type
  | .inp => Bool
  | .tmp => Bool ⊕ Bool
  | .out => Bool ⊕ Bool

private def injLProg : InjLLbl → Turing.TM2.Stmt injLΓ InjLLbl (Option (Bool ⊕ Bool))
  | .toTmp => revTransferStmt .inp .tmp Sum.inl (.inl false) id (fun _ o => o) .toTmp .toOut
  | .toOut => revTransferStmt .tmp .out id (.inl false) id (fun _ o => o) .toOut .halt
  | .halt => .halt

private abbrev injLFinTM2 : FinTM2 where
  K := InjLStk
  k₀ := .inp
  k₁ := .out
  Γ := injLΓ
  Λ := InjLLbl
  main := .toTmp
  σ := Option (Bool ⊕ Bool)
  initialState := none
  m := injLProg

private noncomputable def injLeftTM2 :
    TM2ComputableInPolyTime (id : List Bool → List Bool) pairBoolEncoding.encode (fun x => (x, [])) where
  tm := injLFinTM2
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun x => by
    let c₀ := initList injLFinTM2 (x.map (Equiv.refl Bool).invFun)
    have h0 : c₀.stk .inp = x := by simp [c₀, initList, Turing.initList]
    have ht : c₀.stk .tmp = [] := by simp [c₀, initList, Turing.initList]
    have ho : c₀.stk .out = [] := by simp [c₀, initList, Turing.initList]
    have h1 := revTransfer_evals injLProg .inp .tmp (by intro h; cases h)
      Sum.inl (.inl false) id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      .toTmp .toOut rfl x none c₀.stk rfl h0
    rw [ht, List.append_nil] at h1
    let S1 := Function.update (Function.update c₀.stk .inp []) .tmp (x.map Sum.inl).reverse
    have h2 := revTransfer_evals injLProg .tmp .out (by intro h; cases h)
      id (.inl false) id (fun _ o => o) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      .toOut .halt rfl (x.map Sum.inl).reverse none S1 rfl (by simp [S1])
    rw [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse,
      show S1 .out = [] by simp [S1, ho], List.append_nil] at h2
    have h3 : (flip bind (Turing.TM2.step injLProg))^[1]
        (some ⟨some .halt, none,
          Function.update (Function.update S1 .tmp []) .out (x.map Sum.inl)⟩) =
        some ⟨none, none,
          Function.update (Function.update S1 .tmp []) .out (x.map Sum.inl)⟩ := by
      change (Turing.TM2.step injLProg ⟨some .halt, none, _⟩) = some _
      simp [Turing.TM2.step, Turing.TM2.stepAux, injLProg]
    have hrun := iterate_step_trans _ (iterate_step_trans _ h1 h2) h3
    refine ⟨⟨(x.length + 1) + (x.length + 1) + 1, ?_⟩, ?_⟩
    · simp only [FinTM2.step, Option.map_some, Equiv.invFun_as_coe, Equiv.refl_symm,
        Equiv.coe_refl, List.map_id, id_eq]
      have hc₀ : initList injLFinTM2 x = ⟨some .toTmp, none, c₀.stk⟩ := by
        dsimp only [c₀]
        simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
        rfl
      rw [hc₀]
      exact hrun.trans (by
        congr 2; funext k; cases k <;>
          simp [S1, Function.update, pairBoolEncoding, encodingProd,
            encodingList, c₀, initList, Turing.initList])
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        id_eq]
      omega

/-! #### `prepFromTriTM2 : encodeTri x [] (replicate P false) ↦ prepEncode q c₁ d x` -/

private inductive PrepLbl : Type
  | read | incLen | incLenRes | emitLen | emitP | emitX | halt
  deriving DecidableEq
private instance : Fintype PrepLbl :=
  Fintype.ofList [.read, .incLen, .incLenRes, .emitLen, .emitP, .emitX, .halt]
    (by intro l; cases l <;> simp)

private inductive PrepStk : Type
  | inp | xRev | pOut | len | lenTmp | out
  deriving DecidableEq
private instance : Fintype PrepStk :=
  Fintype.ofList [.inp, .xRev, .pOut, .len, .lenTmp, .out]
    (by intro k; cases k <;> simp)

private abbrev prepΓ : PrepStk → Type
  | .inp => TriBool
  | .xRev => Bool
  | .pOut => Unit
  | .len => Bool
  | .lenTmp => Bool
  | .out => PrepTok

private structure PrepState where
  tri : Option TriBool
  b : Option Bool
  u : Option Unit
  pt : Option PrepTok
  deriving DecidableEq

private instance : Fintype PrepState :=
  Fintype.ofEquiv (Option TriBool × Option Bool × Option Unit × Option PrepTok)
    { toFun := fun ⟨t, b, u, p⟩ => ⟨t, b, u, p⟩
      invFun := fun s => (s.tri, s.b, s.u, s.pt)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def prepProg (c₁ d : ℕ) : PrepLbl → Turing.TM2.Stmt prepΓ PrepLbl PrepState
  | .read =>
      .pop .inp (fun v o => { v with tri := o })
        (.branch (fun v => v.tri.isSome)
          (.branch (fun v => match v.tri with | some (.inl _) => true | _ => false)
            (.push .xRev (fun v => match v.tri with | some (.inl b) => b | _ => false)
              (.load (fun v => { v with tri := none }) (.goto fun _ => .incLen)))
            (.branch (fun v => match v.tri with | some (.inr (.inr _)) => true | _ => false)
              (.push .pOut (fun _ => ())
                (.load (fun v => { v with tri := none }) (.goto fun _ => .read)))
              (.load (fun v => { v with tri := none }) (.goto fun _ => .read))))
          (.load (fun v => { v with tri := none }) (.goto fun _ => .emitLen)))
  | .incLen =>
      binIncUnbLoopStmt .len .lenTmp (Equiv.refl Bool) (Equiv.refl Bool)
        (fun v => v.b) (fun v o => { v with b := o }) .incLen .incLenRes
  | .incLenRes =>
      revTransferStmt .lenTmp .len id false (fun v => v.b) (fun v o => { v with b := o })
        .incLenRes .read
  | .emitLen =>
      .pop .len (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.load (fun v => { v with b := none })
            (pushConstStmt .out (List.replicate d .bZero) .emitLen))
          (.load (fun v => { v with b := none })
            (pushConstStmt .out (List.replicate c₁ .bZero) .emitP)))
  | .emitP =>
      revTransferStmt .pOut .out (fun _ => .pMark) .bZero
        (fun v => v.pt)
        (fun v o => { v with pt := o }) .emitP .emitX
  | .emitX =>
      revTransferStmt .xRev .out .xBit .bZero
        (fun v => v.pt)
        (fun v o => { v with pt := o }) .emitX .halt
  | .halt => .halt

private abbrev prepFinTM2 (c₁ d : ℕ) : FinTM2 where
  K := PrepStk
  k₀ := .inp
  k₁ := .out
  Γ := prepΓ
  Λ := PrepLbl
  main := .read
  σ := PrepState
  initialState := ⟨none, none, none, none⟩
  m := prepProg c₁ d

private lemma prep_emitLen_evals (c₁ d : ℕ) :
    ∀ (xs : List Bool) (v : PrepState) (S : ∀ k, List (prepΓ k)),
      v.b = none → S .len = xs →
      (flip bind (Turing.TM2.step (prepProg c₁ d)))^[xs.length + 1]
          (some ⟨some .emitLen, v, S⟩) =
        some ⟨some .emitP, v,
          Function.update (Function.update S .len []) .out
            (List.replicate (c₁ + d * xs.length) .bZero ++ S .out)⟩ := by
  intro xs; induction xs with
  | nil =>
      intro v S hb hlen
      rw [List.length_nil, Nat.zero_add, Function.iterate_one]; dsimp only [flip, Option.bind]
      change some (Turing.TM2.stepAux (prepProg c₁ d .emitLen) v S) = _
      simp only [prepProg, Turing.TM2.stepAux, hlen, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond, stepAux_pushConstStmt, List.reverse_replicate]
      simp only [Option.some.injEq, Turing.TM2.Cfg.mk.injEq, true_and]
      exact ⟨by cases v; simp_all, by funext k; cases k <;> simp [Function.update]⟩
  | cons x rest ih =>
      intro v S hb hlen
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      let S1 := Function.update (Function.update S .len rest) .out
        (List.replicate d .bZero ++ S .out)
      have h1 : Turing.TM2.step (prepProg c₁ d) ⟨some .emitLen, v, S⟩ =
          some ⟨some .emitLen, v, S1⟩ := by
        change some (Turing.TM2.stepAux (prepProg c₁ d .emitLen) v S) = _
        simp only [prepProg, Turing.TM2.stepAux, hlen, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond, stepAux_pushConstStmt, List.reverse_replicate]
        simp only [Option.some.injEq, Turing.TM2.Cfg.mk.injEq, true_and]
        exact ⟨by cases v; simp_all, by funext k; cases k <;> simp [S1, Function.update]⟩
      rw [h1, ih v S1 hb (by simp [S1])]
      congr 2; funext k; cases k <;> simp [S1, Function.update]
      rw [← List.append_assoc, ← List.replicate_add]; congr 2; ring

private lemma prep_read_evals (c₁ d Lmax : ℕ) :
    ∀ (inp : List TriBool) (xr : List Bool) (pr : List Unit) (cnt : ℕ)
      (v : PrepState) (S : ∀ k, List (prepΓ k)),
      v.tri = none → v.b = none → v.u = none → v.pt = none →
      cnt + inp.length ≤ Lmax →
      xr.length + pr.length + inp.length ≤ Lmax →
      S .inp = inp → S .xRev = xr → S .pOut = pr →
      S .len = encodeNat cnt → S .lenTmp = [] → S .out = [] →
      ∃ n : ℕ,
        n ≤ inp.length * (3 * Lmax + 6) + (3 * Lmax + 6) ∧
        (flip bind (Turing.TM2.step (prepProg c₁ d)))^[n]
            (some ⟨some .read, v, S⟩) =
          some (haltList (prepFinTM2 c₁ d)
            ((xr.reverse ++ inp.filterMap (fun | .inl b => some b | _ => none)).map .xBit ++
              List.replicate (pr.length + (inp.filterMap (fun | .inr (.inr _) => some () | _ => none)).length) .pMark ++
              List.replicate (c₁ + d * (encodeNat (cnt + (inp.filterMap (fun | .inl b => some b | _ => none)).length)).length) .bZero)) := by
  intro inp; induction inp with
  | nil =>
      intro xr pr cnt v S htri hb hu hpt hmax hxp hI hX hP hL hLT hO
      have hlen_le : (encodeNat cnt).length ≤ Lmax :=
        (encodeNat_len_le cnt).trans (by simp at hmax; omega)
      let v1 : PrepState := { v with tri := none }
      have h0 : Turing.TM2.step (prepProg c₁ d) ⟨some .read, v, S⟩ = some ⟨some .emitLen, v1, S⟩ := by
        change some (Turing.TM2.stepAux (prepProg c₁ d .read) v S) = _
        simp [prepProg, Turing.TM2.stepAux, hI, v1]
      have h1 := prep_emitLen_evals c₁ d (encodeNat cnt) v1 S hb hL
      let S1 := Function.update (Function.update S .len []) .out
        (List.replicate (c₁ + d * (encodeNat cnt).length) .bZero ++ S .out)
      have h2 := revTransfer_evals (prepProg c₁ d) .pOut .out (by intro h; cases h)
        (fun _ => .pMark) .bZero
        (fun w => w.pt) (fun w o => { w with pt := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .emitP .emitX rfl pr v1 S1 (by simp [v1, hpt]) (by simp [S1, hP])
      let S2 := Function.update (Function.update S1 .pOut []) .out
        ((pr.map (fun _ => .pMark)).reverse ++ S1 .out)
      have h3 := revTransfer_evals (prepProg c₁ d) .xRev .out (by intro h; cases h)
        .xBit .bZero
        (fun w => w.pt) (fun w o => { w with pt := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .emitX .halt rfl xr v1 S2 (by simp [v1, hpt]) (by simp [S2, S1, hX])
      have h0' : (flip bind (Turing.TM2.step (prepProg c₁ d)))^[1] (some ⟨some .read, v, S⟩) =
          some ⟨some .emitLen, v1, S⟩ := h0
      let S3 := Function.update (Function.update S2 .xRev []) .out
        ((xr.map .xBit).reverse ++ S2 .out)
      have h4 : (flip bind (Turing.TM2.step (prepProg c₁ d)))^[1]
          (some ⟨some .halt, v1, S3⟩) = some ⟨none, v1, S3⟩ := rfl
      have hrun := iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ h0' h1) (iterate_step_trans _ h2 h3)) h4
      refine ⟨1 + ((encodeNat cnt).length + 1) + ((pr.length + 1) + (xr.length + 1)) + 1,
        by simp only [List.length_nil, Nat.add_zero] at hxp ⊢; omega, ?_⟩
      rw [hrun]
      have hv_eq : v1 = (prepFinTM2 c₁ d).initialState := by
        dsimp only [v1, prepFinTM2]; cases v; simp_all
      have hS_eq : S3 = (haltList (prepFinTM2 c₁ d)
          (List.map PrepTok.xBit xr.reverse ++ List.replicate pr.length PrepTok.pMark ++
            List.replicate (c₁ + d * (encodeNat cnt).length) PrepTok.bZero)).stk := by
        funext k; cases k <;> simp [S3, S2, S1, Function.update, hI, hLT, hO, haltList, Turing.haltList,
          List.map_reverse, List.reverse_replicate, List.append_assoc]
      exact congrArg some (by
        simp only [List.filterMap_nil, List.length_nil, Nat.add_zero, List.append_nil]
        dsimp only [haltList, Turing.haltList] at hS_eq ⊢
        rw [hv_eq]; exact congrArg (Turing.TM2.Cfg.mk none _) hS_eq)
  | cons a rest ih =>
      intro xr pr cnt v S htri hb hu hpt hmax hxp hI hX hP hL hLT hO
      cases a with
      | inl b =>
          let v1 : PrepState := { v with tri := none }
          let S1 := Function.update (Function.update S .inp rest) .xRev (b :: xr)
          have h0 : Turing.TM2.step (prepProg c₁ d) ⟨some .read, v, S⟩ = some ⟨some .incLen, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (prepProg c₁ d .read) v S) = _
            simp [prepProg, Turing.TM2.stepAux, hI, hX, v1, S1]
          rcases binIncUnb_evals (prepProg c₁ d) .len .lenTmp (by intro h; cases h)
            (Equiv.refl Bool) (Equiv.refl Bool) (fun w => w.b) (fun w o => { w with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
            .incLen .incLenRes .read rfl (by simp only [prepProg, revTransferStmt, Equiv.refl_symm, Equiv.coe_refl, Option.map_map, Option.isSome_map]; congr; funext x; cases x; simp) (encodeNat cnt) v1 S1 hb
            (by simp [S1, hL]) (by simp [S1, hLT]) with ⟨ni, hni, hi⟩
          rw [binIncUnbounded_encodeNat] at hi
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hi
          let S2 := Function.update S1 .len (encodeNat (cnt + 1))
          rcases ih (b :: xr) pr (cnt + 1) v1 S2 rfl hb hu hpt
            (by simp only [List.length_cons] at hmax ⊢; omega) (by simp only [List.length_cons] at hxp ⊢; omega)
            (by simp [S2, S1]) (by simp [S2, S1]) (by simp [S2, S1, hP])
            (by simp [S2]) (by simp [S2, S1, hLT]) (by simp [S2, S1, hO])
            with ⟨nr, hnr, hr⟩
          have hlen_c : (encodeNat cnt).length ≤ Lmax :=
            (encodeNat_len_le cnt).trans (by simp at hmax; omega)
          have h0' : (flip bind (Turing.TM2.step (prepProg c₁ d)))^[1] (some ⟨some .read, v, S⟩) =
              some ⟨some .incLen, v1, S1⟩ := h0
          have hrun := iterate_step_trans _ h0' (iterate_step_trans _ hi hr)
          refine ⟨1 + (ni + nr), ?_, ?_⟩
          · simp only [List.length_cons, Nat.add_one_mul] at hnr ⊢; omega
          · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append, List.length_cons, Nat.add_assoc, Nat.add_comm] at hrun ⊢
            exact hrun
      | inr x =>
          cases x with
          | inl _ =>
              let v1 : PrepState := { v with tri := none }
              let S1 := Function.update S .inp rest
              have h0 : Turing.TM2.step (prepProg c₁ d) ⟨some .read, v, S⟩ = some ⟨some .read, v1, S1⟩ := by
                change some (Turing.TM2.stepAux (prepProg c₁ d .read) v S) = _
                simp [prepProg, Turing.TM2.stepAux, hI, v1, S1]
              rcases ih xr pr cnt v1 S1 rfl hb hu hpt
                (by simp only [List.length_cons] at hmax ⊢; omega) (by simp only [List.length_cons] at hxp ⊢; omega)
                (by simp [S1]) (by simp [S1, hX]) (by simp [S1, hP])
                (by simp [S1, hL]) (by simp [S1, hLT]) (by simp [S1, hO])
                with ⟨nr, hnr, hr⟩
              refine ⟨1 + nr, ?_, ?_⟩
              · simp only [List.length_cons, Nat.add_one_mul] at hnr ⊢; omega
              · have h0' : (flip bind (Turing.TM2.step (prepProg c₁ d)))^[1] (some ⟨some .read, v, S⟩) =
                    some ⟨some .read, v1, S1⟩ := h0
                exact iterate_step_trans _ h0' hr
          | inr _ =>
              let v1 : PrepState := { v with tri := none }
              let S1 := Function.update (Function.update S .inp rest) .pOut (() :: pr)
              have h0 : Turing.TM2.step (prepProg c₁ d) ⟨some .read, v, S⟩ = some ⟨some .read, v1, S1⟩ := by
                change some (Turing.TM2.stepAux (prepProg c₁ d .read) v S) = _
                simp [prepProg, Turing.TM2.stepAux, hI, hP, v1, S1]
              rcases ih xr (() :: pr) cnt v1 S1 rfl hb hu hpt
                (by simp only [List.length_cons] at hmax ⊢; omega)
                (by simp only [List.length_cons] at hxp ⊢; omega)
                (by simp [S1]) (by simp [S1, hX]) (by simp [S1])
                (by simp [S1, hL]) (by simp [S1, hLT]) (by simp [S1, hO])
                with ⟨nr, hnr, hr⟩
              refine ⟨1 + nr, ?_, ?_⟩
              · simp only [List.length_cons, Nat.add_one_mul] at hnr ⊢; omega
              · have h0' : (flip bind (Turing.TM2.step (prepProg c₁ d)))^[1] (some ⟨some .read, v, S⟩) =
                    some ⟨some .read, v1, S1⟩ := h0
                have hrun := iterate_step_trans _ h0' hr
                simp only [List.filterMap_cons, List.length_cons,
                  Nat.add_assoc, Nat.add_comm] at hrun ⊢
                exact hrun

private def prepToksOfTri (c₁ d : ℕ) (inp : List TriBool) : List PrepTok :=
  (inp.filterMap (fun | .inl b => some b | _ => none)).map .xBit ++
    List.replicate (inp.filterMap (fun | .inr (.inr _) => some () | _ => none)).length .pMark ++
    List.replicate (c₁ + d * (encodeNat (inp.filterMap (fun | .inl b => some b | _ => none)).length).length) .bZero

private noncomputable def prepFromTriTM2 (c₁ d : ℕ) :
    TM2ComputableInPolyTime (id : List TriBool → List TriBool) (id : List PrepTok → List PrepTok) (prepToksOfTri c₁ d) where
  tm := prepFinTM2 c₁ d
  inputAlphabet := Equiv.refl TriBool
  outputAlphabet := Equiv.refl PrepTok
  time := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X + Polynomial.C 6
  outputsFun := fun inp => by
    let c₀ := initList (prepFinTM2 c₁ d) (inp.map (Equiv.refl TriBool).invFun)
    have hS0 : ∀ k, k ≠ .inp → c₀.stk k = [] := fun k hk => by
      simp [c₀, initList, Turing.initList, hk]
    have hex := prep_read_evals c₁ d inp.length inp [] [] 0 ⟨none, none, none, none⟩ c₀.stk
      rfl rfl rfl rfl (by simp) (by simp)
      (by simp [c₀, initList, Turing.initList])
      (by simp [hS0]) (by simp [hS0]) (by simp [hS0]; rfl) (by simp [hS0]) (by simp [hS0])
    refine ⟨⟨Classical.choose hex, ?_⟩, ?_⟩
    · have h2 := (Classical.choose_spec hex).2
      simp only [List.reverse_nil, List.nil_append] at h2
      simp only [FinTM2.step, Option.map_some, id_eq, Equiv.invFun_as_coe, Equiv.refl_symm,
        Equiv.coe_refl, List.map_id]
      have hc₀ : initList (prepFinTM2 c₁ d) inp = ⟨some .read, ⟨none, none, none, none⟩, c₀.stk⟩ := by
        dsimp only [c₀]
        simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
        rfl
      rw [hc₀]
      refine h2.trans (congrArg (fun l => some (haltList (prepFinTM2 c₁ d) l)) ?_)
      simp only [prepToksOfTri, List.length_nil, Nat.zero_add]
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, id_eq]
      have hle := (Classical.choose_spec hex).1
      nlinarith

/-- Composed Stage 1 machine computing `prepEncode q c₁ d` from `x : List Bool`. -/
private noncomputable def prepCountsTM2 (q : Polynomial ℕ) (c₁ d : ℕ) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (prepEncode q c₁ d) id :=
  let h1 : TM2ComputableInPolyTime (id : List Bool → List Bool) pairBoolEncoding.encode
      (fun x => (x, [])) := injLeftTM2
  let h2 : TM2ComputableInPolyTime pairBoolEncoding.encode
      (id : List TriBool → List TriBool)
      (fun p => encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false)) :=
    (hornerPolyCarryFinStackTM2 q).toTM2
  let h12 : TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List TriBool → List TriBool)
      (fun x => encodeTri x [] (List.replicate (q.eval x.length) false)) :=
    compComputableInPolyTime h1 h2
  let h123 := compComputableInPolyTime h12 (prepFromTriTM2 c₁ d)
  { tm := h123.tm
    inputAlphabet := h123.inputAlphabet
    outputAlphabet := h123.outputAlphabet
    time := h123.time
    outputsFun := fun x => by
      have heq : prepToksOfTri c₁ d (encodeTri x [] (List.replicate (q.eval x.length) false)) =
          prepEncode q c₁ d x := by
        simp [prepToksOfTri, encodeTri, prepEncode, List.filterMap_append, List.filterMap_map,
          Function.comp_def]
      simpa [heq] using h123.outputsFun x }

/-! ### Stage 2: Generic template-executing `FinTM2` emitting `encodeCNF (tableauCNF ...)` -/

/-- Micro-instructions of the fixed template interpreter. -/
private inductive TmplStep : Type
  | pushBit (b : Bool)
  | emitTime (s : TimeSel)
  | emitPos (s : PosSel)
  | finishLit (pol : Bool)
  | endClause
  deriving DecidableEq

private instance : Fintype TmplStep :=
  Fintype.ofList
    [.pushBit false, .pushBit true,
     .emitTime .zero, .emitTime .last, .emitTime .t, .emitTime .t1,
     .emitPos .none, .emitPos .zero, .emitPos .one, .emitPos .j, .emitPos .j1,
     .finishLit false, .finishLit true, .endClause]
    (by
      intro s; cases s with
      | pushBit b => cases b <;> simp
      | emitTime ts => cases ts <;> simp
      | emitPos p => cases p <;> simp
      | finishLit b => cases b <;> simp
      | endClause => simp)

private def compileLitTmpl (lt : LitTmpl) : List TmplStep :=
  lt.tag.map .pushBit ++ [.emitTime lt.time, .emitPos lt.pos, .finishLit lt.pol]

private def compileProgTmpl (pt : ProgTmpl) : List TmplStep :=
  pt.flatMap (fun ct => ct.flatMap compileLitTmpl ++ [.endClause])

private def runTmplSpec (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool) :
    List TmplStep → List CNFToken
  | [] => []
  | .pushBit b :: rest => (if b then .bit1 else .bit0) :: runTmplSpec B tBits t1Bits jBits j1Bits rest
  | .emitTime s :: rest =>
      (selTimeBits B tBits t1Bits s).map (fun b => if b then .bit1 else .bit0) ++
        runTmplSpec B tBits t1Bits jBits j1Bits rest
  | .emitPos s :: rest =>
      (selPosBits B jBits j1Bits s).map (fun b => if b then .bit1 else .bit0) ++
        runTmplSpec B tBits t1Bits jBits j1Bits rest
  | .finishLit p :: rest =>
      .bit1 :: (if p then .litPos else .litNeg) :: runTmplSpec B tBits t1Bits jBits j1Bits rest
  | .endClause :: rest => .endClause :: runTmplSpec B tBits t1Bits jBits j1Bits rest

private lemma runTmplSpec_append (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool)
    (xs ys : List TmplStep) :
    runTmplSpec B tBits t1Bits jBits j1Bits (xs ++ ys) =
      runTmplSpec B tBits t1Bits jBits j1Bits xs ++
        runTmplSpec B tBits t1Bits jBits j1Bits ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [runTmplSpec, ih, List.append_assoc]

private lemma runTmplSpec_pushBits (B : ℕ) (tBits t1Bits jBits j1Bits bs : List Bool) :
    runTmplSpec B tBits t1Bits jBits j1Bits (bs.map .pushBit) =
      bs.map (fun b => if b then .bit1 else .bit0) := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [runTmplSpec, ih]

private lemma runTmplSpec_compileProgTmpl (B : ℕ) (tBits t1Bits jBits j1Bits : List Bool)
    (pt : ProgTmpl) :
    runTmplSpec B tBits t1Bits jBits j1Bits (compileProgTmpl pt) =
      encodeCNF (evalProgTmpl B tBits t1Bits jBits j1Bits pt) := by
  induction pt with
  | nil => rfl
  | cons ct rest ih =>
      simp only [compileProgTmpl, List.flatMap_cons, runTmplSpec_append, evalProgTmpl,
        List.map_cons, encodeCNF]
      rw [show List.flatMap (fun ct => List.flatMap compileLitTmpl ct ++ [TmplStep.endClause]) rest =
          compileProgTmpl rest from rfl, ih]
      congr 1
      simp only [runTmplSpec, evalClauseTmpl, encodeClause]
      induction ct with
      | nil => rfl
      | cons lt lts ihl =>
          simp only [List.flatMap_cons, runTmplSpec_append, compileLitTmpl,
            runTmplSpec_pushBits, runTmplSpec, List.map_cons, List.append_assoc,
            ihl, encodeLit_evalLitTmpl, litTmplRawBits, List.map_append]

private inductive TmplId : Type
  | init0 | initXF | initXT | initP | initT | ctrlU | ctrlT | cellU | stk0 | stkS | stkL
  deriving DecidableEq

private instance : Fintype TmplId :=
  Fintype.ofList
    [.init0, .initXF, .initXT, .initP, .initT, .ctrlU, .ctrlT, .cellU, .stk0, .stkS, .stkL]
    (by intro t; cases t <;> simp)

private noncomputable def tmplOf (spec : TableauSpec) : TmplId → ProgTmpl
  | .init0 => spec.initCtrlTmpl ++ spec.acceptTmpl
  | .initXF => spec.initXBitTmpl false
  | .initXT => spec.initXBitTmpl true
  | .initP => spec.initPMarkTmpl
  | .initT => spec.initTailTmpl
  | .ctrlU => spec.ctrlUniqTmpl
  | .ctrlT => spec.ctrlTransTmpl
  | .cellU => spec.cellUniqTmpl
  | .stk0 => spec.stackZeroTmpl
  | .stkS => spec.stackStepTmpl
  | .stkL => spec.stackLastTmpl

private noncomputable def maxTmplLen (spec : TableauSpec) : ℕ :=
  Finset.univ.sup (fun tid : TmplId => (compileProgTmpl (tmplOf spec tid)).length)

private lemma tmpl_len_le_max (spec : TableauSpec) (tid : TmplId) :
    (compileProgTmpl (tmplOf spec tid)).length ≤ maxTmplLen spec :=
  Finset.le_sup (f := fun t : TmplId => (compileProgTmpl (tmplOf spec t)).length)
    (Finset.mem_univ tid)

private inductive EmitRet : Type
  | afterInit0 | afterInitX | afterInitP | afterInitT
  | afterCtrlU | afterCtrlT | afterCellU
  | afterStk0 | afterStkS | afterStkL
  deriving DecidableEq

private instance : Fintype EmitRet :=
  Fintype.ofList
    [.afterInit0, .afterInitX, .afterInitP, .afterInitT,
     .afterCtrlU, .afterCtrlT, .afterCellU,
     .afterStk0, .afterStkS, .afterStkL]
    (by intro r; cases r <;> simp)

private inductive EmitStk : Type
  | inp | xRev | x | p | zB | t | t1 | j | j1 | tmp | tmpl | outRev | out
  deriving DecidableEq

private instance : Fintype EmitStk :=
  Fintype.ofList
    [.inp, .xRev, .x, .p, .zB, .t, .t1, .j, .j1, .tmp, .tmpl, .outRev, .out]
    (by intro k; cases k <;> simp)

private abbrev emitΓ : EmitStk → Type
  | .inp => PrepTok
  | .xRev => Bool
  | .x => Bool
  | .p => Unit
  | .zB => Bool
  | .t => Bool
  | .t1 => Bool
  | .j => Bool
  | .j1 => Bool
  | .tmp => Bool
  | .tmpl => TmplStep
  | .outRev => CNFToken
  | .out => CNFToken

private structure EmitState where
  pt : Option PrepTok
  b : Option Bool
  u : Option Unit
  carry : Bool
  ts : Option TmplStep
  tok : Option CNFToken
  tid : TmplId
  ret : EmitRet
  deriving DecidableEq

private def emitInit : EmitState :=
  ⟨none, none, none, false, none, none, .init0, .afterInit0⟩

private instance : Fintype EmitState :=
  Fintype.ofEquiv
    (Option PrepTok × Option Bool × Option Unit × Bool × Option TmplStep × Option CNFToken × TmplId × EmitRet)
    { toFun := fun ⟨pt, b, u, c, ts, tok, tid, ret⟩ => ⟨pt, b, u, c, ts, tok, tid, ret⟩
      invFun := fun s => (s.pt, s.b, s.u, s.carry, s.ts, s.tok, s.tid, s.ret)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private inductive EmitLbl : Type
  | splitInp | revX
  | loadTmpl | tmplLoop
  | dupZB0a | dupZB0b | dupZB1a | dupZB1b
  | dupZBO1a | dupZBO1b
  | dupTa | dupTb | dupT1a | dupT1b
  | dupJa | dupJb | dupJ1a | dupJ1b
  | p1CopyZBJ1 | p1CopyZBJ2
  | p1XLoop | p1XInc | p1XIncR
  | p1PLoop | p1PCopyJ1 | p1PCopyJ2 | p1PJ1Inc | p1PJ1IncR | p1PRun | p1PMoveJ1 | p1PMoveJ2 | p1PMoveJ3
  | p1TLoop | p1TInc | p1TIncR | p1TClrJ
  | p2Start1 | p2Start2 | p2Loop | p2CopyT1 | p2CopyT2 | p2T1Inc | p2T1IncR
  | p2MoveT1 | p2MoveT2 | p2MoveT3 | p2ClrT | p2ClrT1
  | p3Start1 | p3Start2 | p3Outer1 | p3Outer2 | p3Inner | p3JInc | p3JIncR
  | p3TInc | p3TIncR | p3TIncRes | p3Next | p3ClrT
  | p4Start1 | p4Start2 | p4OuterCopy1 | p4OuterCopy2 | p4T1Inc | p4T1IncR
  | p4JStart1 | p4JStart2 | p4JCopy1 | p4JCopy2 | p4J1Inc | p4J1IncR | p4JRun
  | p4JMove1 | p4JMove2 | p4JMove3 | p4JClrJ | p4JClrJ1
  | p4TMove1 | p4TMove2 | p4TMove3 | p4ClrT | p4ClrT1
  | p5ClrZB | p5RevOut | halt
  deriving DecidableEq

private instance : Fintype EmitLbl :=
  Fintype.ofList
    [.splitInp, .revX, .loadTmpl, .tmplLoop,
     .dupZB0a, .dupZB0b, .dupZB1a, .dupZB1b, .dupZBO1a, .dupZBO1b,
     .dupTa, .dupTb, .dupT1a, .dupT1b, .dupJa, .dupJb, .dupJ1a, .dupJ1b,
     .p1CopyZBJ1, .p1CopyZBJ2,
     .p1XLoop, .p1XInc, .p1XIncR,
     .p1PLoop, .p1PCopyJ1, .p1PCopyJ2, .p1PJ1Inc, .p1PJ1IncR, .p1PRun, .p1PMoveJ1, .p1PMoveJ2, .p1PMoveJ3,
     .p1TLoop, .p1TInc, .p1TIncR, .p1TClrJ,
     .p2Start1, .p2Start2, .p2Loop, .p2CopyT1, .p2CopyT2, .p2T1Inc, .p2T1IncR,
     .p2MoveT1, .p2MoveT2, .p2MoveT3, .p2ClrT, .p2ClrT1,
     .p3Start1, .p3Start2, .p3Outer1, .p3Outer2, .p3Inner, .p3JInc, .p3JIncR,
     .p3TInc, .p3TIncR, .p3TIncRes, .p3Next, .p3ClrT,
     .p4Start1, .p4Start2, .p4OuterCopy1, .p4OuterCopy2, .p4T1Inc, .p4T1IncR,
     .p4JStart1, .p4JStart2, .p4JCopy1, .p4JCopy2, .p4J1Inc, .p4J1IncR, .p4JRun,
     .p4JMove1, .p4JMove2, .p4JMove3, .p4JClrJ, .p4JClrJ1,
     .p4TMove1, .p4TMove2, .p4TMove3, .p4ClrT, .p4ClrT1,
     .p5ClrZB, .p5RevOut, .halt]
    (by intro l; cases l <;> simp)

private def emitRetLbl : EmitRet → EmitLbl
  | .afterInit0 => .p1CopyZBJ1
  | .afterInitX => .p1XInc
  | .afterInitP => .p1PMoveJ1
  | .afterInitT => .p1TInc
  | .afterCtrlU => .p2CopyT1
  | .afterCtrlT => .p2MoveT1
  | .afterCellU => .p3JInc
  | .afterStk0 => .p4JStart1
  | .afterStkS => .p4JMove1
  | .afterStkL => .p4JClrJ

private def bitTokC (b : Bool) : CNFToken := if b then .bit1 else .bit0

private noncomputable def loadTmplStmt (spec : TableauSpec) : List TmplId → Turing.TM2.Stmt emitΓ EmitLbl EmitState
  | [] => .goto fun _ => .tmplLoop
  | tid :: rest =>
      .branch (fun v => v.tid == tid)
        (pushConstStmt .tmpl (compileProgTmpl (tmplOf spec tid)).reverse .tmplLoop)
        (loadTmplStmt spec rest)

private noncomputable def emitProg (spec : TableauSpec) :
    EmitLbl → Turing.TM2.Stmt emitΓ EmitLbl EmitState
  | .splitInp =>
      .pop .inp (fun v o => { v with pt := o })
        (.branch (fun v => v.pt.isSome)
          (.branch (fun v => match v.pt with | some (.xBit _) => true | _ => false)
            (.push .xRev (fun v => match v.pt with | some (.xBit b) => b | _ => false)
              (.load (fun v => { v with pt := none }) (.goto fun _ => .splitInp)))
            (.branch (fun v => v.pt == some .pMark)
              (.push .p (fun _ => ())
                (.load (fun v => { v with pt := none }) (.goto fun _ => .splitInp)))
              (.push .zB (fun _ => false)
                (.load (fun v => { v with pt := none }) (.goto fun _ => .splitInp)))))
          (.load (fun v => { v with pt := none }) (.goto fun _ => .revX)))
  | .revX =>
      revTransferStmt .xRev .x id false (fun v => v.b) (fun v o => { v with b := o })
        .revX .loadTmpl
  | .loadTmpl =>
      loadTmplStmt spec [.init0, .initXF, .initXT, .initP, .initT,
        .ctrlU, .ctrlT, .cellU, .stk0, .stkS, .stkL]
  | .tmplLoop =>
      .pop .tmpl (fun v o => { v with ts := o })
        (.branch (fun v => v.ts.isSome)
          (.branch (fun v => v.ts == some (.pushBit false))
            (.push .outRev (fun _ => .bit0) (.load (fun v => { v with ts := none }) (.goto fun _ => .tmplLoop)))
            (.branch (fun v => v.ts == some (.pushBit true))
              (.push .outRev (fun _ => .bit1) (.load (fun v => { v with ts := none }) (.goto fun _ => .tmplLoop)))
              (.branch (fun v => v.ts == some (.finishLit false))
                (.push .outRev (fun _ => .bit1) (.push .outRev (fun _ => .litNeg)
                  (.load (fun v => { v with ts := none }) (.goto fun _ => .tmplLoop))))
                (.branch (fun v => v.ts == some (.finishLit true))
                  (.push .outRev (fun _ => .bit1) (.push .outRev (fun _ => .litPos)
                    (.load (fun v => { v with ts := none }) (.goto fun _ => .tmplLoop))))
                  (.branch (fun v => v.ts == some .endClause)
                    (.push .outRev (fun _ => .endClause)
                      (.load (fun v => { v with ts := none }) (.goto fun _ => .tmplLoop)))
                    (.branch (fun v => v.ts == some (.emitTime .zero))
                      (.load (fun v => { v with ts := none }) (.goto fun _ => .dupZB0a))
                      (.branch (fun v => v.ts == some (.emitTime .last))
                        (.load (fun v => { v with ts := none }) (.goto fun _ => .dupZB1a))
                        (.branch (fun v => v.ts == some (.emitTime .t))
                          (.load (fun v => { v with ts := none }) (.goto fun _ => .dupTa))
                          (.branch (fun v => v.ts == some (.emitTime .t1))
                            (.load (fun v => { v with ts := none }) (.goto fun _ => .dupT1a))
                            (.branch (fun v => v.ts == some (.emitPos .zero))
                              (.load (fun v => { v with ts := none }) (.goto fun _ => .dupZB0a))
                              (.branch (fun v => v.ts == some (.emitPos .one))
                                (.load (fun v => { v with ts := none }) (.goto fun _ => .dupZBO1a))
                                (.branch (fun v => v.ts == some (.emitPos .j))
                                  (.load (fun v => { v with ts := none }) (.goto fun _ => .dupJa))
                                  (.branch (fun v => v.ts == some (.emitPos .j1))
                                    (.load (fun v => { v with ts := none }) (.goto fun _ => .dupJ1a))
                                    (.load (fun v => { v with ts := none }) (.goto fun _ => .tmplLoop)))))))))))))))
          (.load (fun v => { v with ts := none }) (.goto fun v => emitRetLbl v.ret)))
  | .dupZB0a => dupRevTransferStmt .zB .tmp .outRev id false (fun _ => .bit0) .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupZB0a .dupZB0b
  | .dupZB0b => revTransferStmt .tmp .zB id false (fun v => v.b) (fun v o => { v with b := o }) .dupZB0b .tmplLoop
  | .dupZB1a => dupRevTransferStmt .zB .tmp .outRev id false (fun _ => .bit1) .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupZB1a .dupZB1b
  | .dupZB1b => revTransferStmt .tmp .zB id false (fun v => v.b) (fun v o => { v with b := o }) .dupZB1b .tmplLoop
  | .dupZBO1a =>
      .pop .zB (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.push .outRev (fun _ => .bit1)
            (.push .tmp (fun v => v.b.getD false)
              (.load (fun v => { v with b := none }) (.goto fun _ => .dupZBO1b))))
          (.load (fun v => { v with b := none }) (.goto fun _ => .tmplLoop)))
  | .dupZBO1b => dupRevTransferStmt .zB .tmp .outRev id false (fun _ => .bit0) .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupZBO1b .dupZB0b
  | .dupTa => dupRevTransferStmt .t .tmp .outRev id false bitTokC .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupTa .dupTb
  | .dupTb => revTransferStmt .tmp .t id false (fun v => v.b) (fun v o => { v with b := o }) .dupTb .tmplLoop
  | .dupT1a => dupRevTransferStmt .t1 .tmp .outRev id false bitTokC .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupT1a .dupT1b
  | .dupT1b => revTransferStmt .tmp .t1 id false (fun v => v.b) (fun v o => { v with b := o }) .dupT1b .tmplLoop
  | .dupJa => dupRevTransferStmt .j .tmp .outRev id false bitTokC .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupJa .dupJb
  | .dupJb => revTransferStmt .tmp .j id false (fun v => v.b) (fun v o => { v with b := o }) .dupJb .tmplLoop
  | .dupJ1a => dupRevTransferStmt .j1 .tmp .outRev id false bitTokC .bit0 (fun v => v.b) (fun v o => { v with b := o }) .dupJ1a .dupJ1b
  | .dupJ1b => revTransferStmt .tmp .j1 id false (fun v => v.b) (fun v o => { v with b := o }) .dupJ1b .tmplLoop
  -- Phase 1: copy zB -> j, then initX, initP, initT
  | .p1CopyZBJ1 => revTransferStmt .zB .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p1CopyZBJ1 .p1CopyZBJ2
  | .p1CopyZBJ2 => dupRevTransferStmt .tmp .zB .j id false id false (fun v => v.b) (fun v o => { v with b := o }) .p1CopyZBJ2 .p1XLoop
  | .p1XLoop =>
      .pop .x (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.branch (fun v => v.b.getD false)
            (.load (fun v => { v with b := none, tid := .initXT, ret := .afterInitX }) (.goto fun _ => .loadTmpl))
            (.load (fun v => { v with b := none, tid := .initXF, ret := .afterInitX }) (.goto fun _ => .loadTmpl)))
          (.load (fun v => { v with b := none }) (.goto fun _ => .p1PLoop)))
  | .p1XInc => binIncFixedLoopStmt .j .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p1XInc .p1XIncR
  | .p1XIncR => revTransferStmt .tmp .j id false (fun v => v.b) (fun v o => { v with b := o }) .p1XIncR .p1XLoop
  | .p1PLoop =>
      .pop .p (fun v o => { v with u := o })
        (.branch (fun v => v.u.isSome)
          (.load (fun v => { v with u := none }) (.goto fun _ => .p1PCopyJ1))
          (.load (fun v => { v with u := none }) (.goto fun _ => .p1TLoop)))
  | .p1PCopyJ1 => revTransferStmt .j .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p1PCopyJ1 .p1PCopyJ2
  | .p1PCopyJ2 => dupRevTransferStmt .tmp .j .j1 id false id false (fun v => v.b) (fun v o => { v with b := o }) .p1PCopyJ2 .p1PJ1Inc
  | .p1PJ1Inc => binIncFixedLoopStmt .j1 .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p1PJ1Inc .p1PJ1IncR
  | .p1PJ1IncR => revTransferStmt .tmp .j1 id false (fun v => v.b) (fun v o => { v with b := o }) .p1PJ1IncR .p1PRun
  | .p1PRun => .load (fun v => { v with tid := .initP, ret := .afterInitP }) (.goto fun _ => .loadTmpl)
  | .p1PMoveJ1 => clearStackStmt .j (fun v => v.b) (fun v o => { v with b := o }) .p1PMoveJ1 .p1PMoveJ2
  | .p1PMoveJ2 => revTransferStmt .j1 .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p1PMoveJ2 .p1PMoveJ3
  | .p1PMoveJ3 => revTransferStmt .tmp .j id false (fun v => v.b) (fun v o => { v with b := o }) .p1PMoveJ3 .p1PLoop
  | .p1TLoop => .load (fun v => { v with tid := .initT, ret := .afterInitT }) (.goto fun _ => .loadTmpl)
  | .p1TInc => binIncFixedLoopStmt .j .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p1TInc .p1TIncR
  | .p1TIncR => revTransferStmt .tmp .j id false (fun v => v.b) (fun v o => { v with b := o }) .p1TIncR .p1TClrJ
  | .p1TClrJ => .branch (fun v => v.carry) (clearStackStmt .j (fun v => v.b) (fun v o => { v with b := o }) .p1TClrJ .p2Start1) (.goto fun _ => .p1TLoop)
  -- Phase 2: ctrlUniq + ctrlTrans
  | .p2Start1 => revTransferStmt .zB .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p2Start1 .p2Start2
  | .p2Start2 => dupRevTransferStmt .tmp .zB .t id false id false (fun v => v.b) (fun v o => { v with b := o }) .p2Start2 .p2Loop
  | .p2Loop => .load (fun v => { v with tid := .ctrlU, ret := .afterCtrlU }) (.goto fun _ => .loadTmpl)
  | .p2CopyT1 => revTransferStmt .t .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p2CopyT1 .p2CopyT2
  | .p2CopyT2 => dupRevTransferStmt .tmp .t .t1 id false id false (fun v => v.b) (fun v o => { v with b := o }) .p2CopyT2 .p2T1Inc
  | .p2T1Inc => binIncFixedLoopStmt .t1 .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p2T1Inc .p2T1IncR
  | .p2T1IncR => revTransferStmt .tmp .t1 id false (fun v => v.b) (fun v o => { v with b := o }) .p2T1IncR .p2ClrT
  | .p2MoveT1 => clearStackStmt .t (fun v => v.b) (fun v o => { v with b := o }) .p2MoveT1 .p2MoveT2
  | .p2MoveT2 => revTransferStmt .t1 .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p2MoveT2 .p2MoveT3
  | .p2MoveT3 => revTransferStmt .tmp .t id false (fun v => v.b) (fun v o => { v with b := o }) .p2MoveT3 .p2Loop
  | .p2ClrT =>
      .branch (fun v => v.carry)
        (clearStackStmt .t (fun v => v.b) (fun v o => { v with b := o }) .p2ClrT .p2ClrT1)
        (.load (fun v => { v with tid := .ctrlT, ret := .afterCtrlT }) (.goto fun _ => .loadTmpl))
  | .p2ClrT1 => clearStackStmt .t1 (fun v => v.b) (fun v o => { v with b := o }) .p2ClrT1 .p3Start1
  -- Phase 3: cellUniq
  | .p3Start1 => revTransferStmt .zB .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p3Start1 .p3Start2
  | .p3Start2 => dupRevTransferStmt .tmp .zB .t id false id false (fun v => v.b) (fun v o => { v with b := o }) .p3Start2 .p3Outer1
  | .p3Outer1 => revTransferStmt .zB .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p3Outer1 .p3Outer2
  | .p3Outer2 => dupRevTransferStmt .tmp .zB .j id false id false (fun v => v.b) (fun v o => { v with b := o }) .p3Outer2 .p3Inner
  | .p3Inner => .load (fun v => { v with tid := .cellU, ret := .afterCellU }) (.goto fun _ => .loadTmpl)
  | .p3JInc => binIncFixedLoopStmt .j .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p3JInc .p3JIncR
  | .p3JIncR => revTransferStmt .tmp .j id false (fun v => v.b) (fun v o => { v with b := o }) .p3JIncR .p3TInc
  | .p3TInc =>
      .branch (fun v => v.carry)
        (.pop .j (fun v o => { v with b := o })
          (.branch (fun v => v.b.isSome)
            (.load (fun v => { v with b := none }) (.goto fun _ => .p3TInc))
            (.load (fun v => { v with b := none }) (.goto fun _ => .p3TIncR))))
        (.goto fun _ => .p3Inner)
  | .p3TIncR => binIncFixedLoopStmt .t .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p3TIncR .p3TIncRes
  | .p3TIncRes => revTransferStmt .tmp .t id false (fun v => v.b) (fun v o => { v with b := o }) .p3TIncRes .p3Next
  | .p3Next => .branch (fun v => v.carry) (.goto fun _ => .p3ClrT) (.goto fun _ => .p3Outer1)
  | .p3ClrT => clearStackStmt .t (fun v => v.b) (fun v o => { v with b := o }) .p3ClrT .p4Start1
  -- Phase 4: stackZero + stackStep + stackLast
  | .p4Start1 => revTransferStmt .zB .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p4Start1 .p4Start2
  | .p4Start2 => dupRevTransferStmt .tmp .zB .t id false id false (fun v => v.b) (fun v o => { v with b := o }) .p4Start2 .p4OuterCopy1
  | .p4OuterCopy1 => revTransferStmt .t .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p4OuterCopy1 .p4OuterCopy2
  | .p4OuterCopy2 => dupRevTransferStmt .tmp .t .t1 id false id false (fun v => v.b) (fun v o => { v with b := o }) .p4OuterCopy2 .p4T1Inc
  | .p4T1Inc => binIncFixedLoopStmt .t1 .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p4T1Inc .p4T1IncR
  | .p4T1IncR => revTransferStmt .tmp .t1 id false (fun v => v.b) (fun v o => { v with b := o }) .p4T1IncR .p4ClrT
  | .p4JStart1 => revTransferStmt .zB .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p4JStart1 .p4JStart2
  | .p4JStart2 => dupRevTransferStmt .tmp .zB .j id false id false (fun v => v.b) (fun v o => { v with b := o }) .p4JStart2 .p4JCopy1
  | .p4JCopy1 => revTransferStmt .j .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p4JCopy1 .p4JCopy2
  | .p4JCopy2 => dupRevTransferStmt .tmp .j .j1 id false id false (fun v => v.b) (fun v o => { v with b := o }) .p4JCopy2 .p4J1Inc
  | .p4J1Inc => binIncFixedLoopStmt .j1 .tmp (Equiv.refl Bool) (Equiv.refl Bool) (fun v => v.b) (fun v o => { v with b := o }) (fun v c => { v with carry := c }) .p4J1Inc .p4J1IncR
  | .p4J1IncR => revTransferStmt .tmp .j1 id false (fun v => v.b) (fun v o => { v with b := o }) .p4J1IncR .p4JRun
  | .p4JRun =>
      .branch (fun v => v.carry)
        (.load (fun v => { v with tid := .stkL, ret := .afterStkL }) (.goto fun _ => .loadTmpl))
        (.load (fun v => { v with tid := .stkS, ret := .afterStkS }) (.goto fun _ => .loadTmpl))
  | .p4JMove1 => clearStackStmt .j (fun v => v.b) (fun v o => { v with b := o }) .p4JMove1 .p4JMove2
  | .p4JMove2 => revTransferStmt .j1 .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p4JMove2 .p4JMove3
  | .p4JMove3 => revTransferStmt .tmp .j id false (fun v => v.b) (fun v o => { v with b := o }) .p4JMove3 .p4JCopy1
  | .p4JClrJ => clearStackStmt .j (fun v => v.b) (fun v o => { v with b := o }) .p4JClrJ .p4JClrJ1
  | .p4JClrJ1 => clearStackStmt .j1 (fun v => v.b) (fun v o => { v with b := o }) .p4JClrJ1 .p4TMove1
  | .p4TMove1 => clearStackStmt .t (fun v => v.b) (fun v o => { v with b := o }) .p4TMove1 .p4TMove2
  | .p4TMove2 => revTransferStmt .t1 .tmp id false (fun v => v.b) (fun v o => { v with b := o }) .p4TMove2 .p4TMove3
  | .p4TMove3 => revTransferStmt .tmp .t id false (fun v => v.b) (fun v o => { v with b := o }) .p4TMove3 .p4OuterCopy1
  | .p4ClrT =>
      .branch (fun v => v.carry)
        (clearStackStmt .t (fun v => v.b) (fun v o => { v with b := o }) .p4ClrT .p4ClrT1)
        (.load (fun v => { v with tid := .stk0, ret := .afterStk0 }) (.goto fun _ => .loadTmpl))
  | .p4ClrT1 => clearStackStmt .t1 (fun v => v.b) (fun v o => { v with b := o }) .p4ClrT1 .p5ClrZB
  -- Phase 5: clear zB, reverse outRev -> out, halt
  | .p5ClrZB => clearStackStmt .zB (fun v => v.b) (fun v o => { v with b := o }) .p5ClrZB .p5RevOut
  | .p5RevOut => revTransferStmt .outRev .out id .bit0 (fun v => v.tok) (fun v o => { v with tok := o }) .p5RevOut .halt
  | .halt => .load (fun _ => emitInit) .halt


private noncomputable abbrev emitFinTM2 (spec : TableauSpec) : FinTM2 where
  K := EmitStk
  k₀ := .inp
  k₁ := .out
  Γ := emitΓ
  Λ := EmitLbl
  main := .splitInp
  σ := EmitState
  initialState := emitInit
  m := emitProg spec

/-! ### Helper evaluation lemmas for `emitProg` -/

private lemma emit_step1 {spec : TableauSpec} {c₁ c₂ : Turing.TM2.Cfg emitΓ EmitLbl EmitState}
    (h : Turing.TM2.step (emitProg spec) c₁ = some c₂) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[1] (some c₁) = some c₂ := by
  rw [Function.iterate_one]; exact h

private lemma natToBitsLSB_one {B : ℕ} (hB : 1 ≤ B) :
    natToBitsLSB B 1 = true :: List.replicate (B - 1) false := by
  cases B with
  | zero => omega
  | succ B => simp [natToBitsLSB, natToBitsLSB_zero]

private lemma emit_dupZB0_evals (spec : TableauSpec) (B : ℕ) (v : EmitState)
    (S : ∀ k, List (emitΓ k)) (hb : v.b = none)
    (hZB : S .zB = List.replicate B false) (hT : S .tmp = []) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[2 * B + 2] (some ⟨some .dupZB0a, v, S⟩) =
      some ⟨some .tmplLoop, v,
        Function.update S .outRev
          (((List.replicate B false).map bitTokC).reverse ++ S .outRev)⟩ := by
  have h1 := dupRevTransfer_evals (emitProg spec) .zB .tmp .outRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id false (fun _ => .bit0) .bit0 (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .dupZB0a .dupZB0b rfl (List.replicate B false) v S hb hZB
  rw [List.length_replicate, hT, List.append_nil, List.map_id] at h1
  let S1 := Function.update (Function.update (Function.update S .zB []) .tmp
    (List.replicate B false).reverse) .outRev
    (((List.replicate B false).map (fun _ => .bit0)).reverse ++ S .outRev)
  have h2 := revTransfer_evals (emitProg spec) .tmp .zB (by intro h; cases h)
    id false (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .dupZB0b .tmplLoop rfl (List.replicate B false).reverse v S1 hb (by simp [S1])
  rw [List.length_reverse, List.length_replicate, List.map_id, List.reverse_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show (B + 1) + (B + 1) = 2 * B + 2 by omega] at hrun
  rw [hrun]; congr 2; funext k; cases k <;> simp [S1, Function.update, hZB, hT, bitTokC]

private lemma emit_dupZB1_evals (spec : TableauSpec) (B : ℕ) (v : EmitState)
    (S : ∀ k, List (emitΓ k)) (hb : v.b = none)
    (hZB : S .zB = List.replicate B false) (hT : S .tmp = []) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[2 * B + 2] (some ⟨some .dupZB1a, v, S⟩) =
      some ⟨some .tmplLoop, v,
        Function.update S .outRev
          (((List.replicate B true).map bitTokC).reverse ++ S .outRev)⟩ := by
  have h1 := dupRevTransfer_evals (emitProg spec) .zB .tmp .outRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id false (fun _ => .bit1) .bit0 (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .dupZB1a .dupZB1b rfl (List.replicate B false) v S hb hZB
  rw [List.length_replicate, hT, List.append_nil, List.map_id] at h1
  let S1 := Function.update (Function.update (Function.update S .zB []) .tmp
    (List.replicate B false).reverse) .outRev
    (((List.replicate B false).map (fun _ => .bit1)).reverse ++ S .outRev)
  have h2 := revTransfer_evals (emitProg spec) .tmp .zB (by intro h; cases h)
    id false (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .dupZB1b .tmplLoop rfl (List.replicate B false).reverse v S1 hb (by simp [S1])
  rw [List.length_reverse, List.length_replicate, List.map_id, List.reverse_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show (B + 1) + (B + 1) = 2 * B + 2 by omega] at hrun
  rw [hrun]; congr 2; funext k; cases k <;> simp [S1, Function.update, hZB, hT, bitTokC]

private lemma emit_dupZBO1_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) (v : EmitState)
    (S : ∀ k, List (emitΓ k)) (hb : v.b = none)
    (hZB : S .zB = List.replicate B false) (hT : S .tmp = []) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[2 * B + 2] (some ⟨some .dupZBO1a, v, S⟩) =
      some ⟨some .tmplLoop, v,
        Function.update S .outRev
          (((natToBitsLSB B 1).map bitTokC).reverse ++ S .outRev)⟩ := by
  have hrep : List.replicate B false = false :: List.replicate (B - 1) false := by
    cases B with
    | zero => omega
    | succ B => rfl
  let S1 := Function.update (Function.update (Function.update S .zB (List.replicate (B - 1) false))
    .outRev (.bit1 :: S .outRev)) .tmp [false]
  have h0 : Turing.TM2.step (emitProg spec) ⟨some .dupZBO1a, v, S⟩ =
      some ⟨some .dupZBO1b, v, S1⟩ := by
    change some (Turing.TM2.stepAux (emitProg spec .dupZBO1a) v S) = _
    simp only [emitProg, Turing.TM2.stepAux, hZB, hrep, List.head?_cons, List.tail_cons,
      Option.isSome_some, cond, Option.getD_some]
    congr 2
    · cases v; simp_all
    · funext k; cases k <;> simp [S1, Function.update, hT]
  have h1 := dupRevTransfer_evals (emitProg spec) .zB .tmp .outRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id false (fun _ => .bit0) .bit0 (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .dupZBO1b .dupZB0b rfl (List.replicate (B - 1) false) v S1 hb (by simp [S1])
  rw [List.length_replicate, List.map_id] at h1
  let S2 := Function.update (Function.update (Function.update S1 .zB []) .tmp
    ((List.replicate (B - 1) false).reverse ++ [false])) .outRev
    (((List.replicate (B - 1) false).map (fun _ => .bit0)).reverse ++ S1 .outRev)
  have h2 := revTransfer_evals (emitProg spec) .tmp .zB (by intro h; cases h)
    id false (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .dupZB0b .tmplLoop rfl ((List.replicate (B - 1) false).reverse ++ [false]) v S2 hb (by simp [S2])
  have hrev_eq : ((List.replicate (B - 1) false).reverse ++ [false]).reverse =
      List.replicate B false := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_singleton,
      List.singleton_append, hrep]
  have hlen_eq : ((List.replicate (B - 1) false).reverse ++ [false]).length = B := by
    simp; omega
  rw [hlen_eq, List.map_id, hrev_eq] at h2
  have hrun := iterate_step_trans _ (emit_step1 h0) (iterate_step_trans _ h1 h2)
  rw [show 1 + ((B - 1 + 1) + (B + 1)) = 2 * B + 2 by omega] at hrun
  rw [hrun, natToBitsLSB_one hB]; congr 2
  funext k; cases k <;> simp [S2, S1, Function.update, hZB, hT, bitTokC, List.append_assoc]

private lemma emit_dupBool_evals (spec : TableauSpec) (src : EmitStk) (la lb : EmitLbl)
    (hs_t : src ≠ .tmp) (hs_o : src ≠ .outRev)
    (e : emitΓ src ≃ Bool) (xs : List Bool) (v : EmitState) (S : ∀ k, List (emitΓ k))
    (hb : v.b = none) (hS : S src = xs.map e.symm) (hT : S .tmp = [])
    (hma : emitProg spec la = dupRevTransferStmt src .tmp .outRev e false
      (fun x => bitTokC (e x)) .bit0
      (fun u => u.b.map e.symm) (fun u o => { u with b := o.map e }) la lb)
    (hmb : emitProg spec lb = revTransferStmt .tmp src e.symm (e.symm false)
      (fun u => u.b.map e.symm) (fun u o => { u with b := o.map e }) lb .tmplLoop) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[2 * xs.length + 2] (some ⟨some la, v, S⟩) =
      some ⟨some .tmplLoop, v,
        Function.update S .outRev ((xs.map bitTokC).reverse ++ S .outRev)⟩ := by
  have h1 := dupRevTransfer_evals (emitProg spec) src .tmp .outRev hs_t hs_o (by intro h; cases h)
    e false (fun x => bitTokC (e x)) .bit0
    (fun u => u.b.map e.symm) (fun u o => { u with b := o.map e })
    (fun u o => by simp [Option.map_map, Function.comp_def])
    (fun u o₁ o₂ => by simp)
    (fun u => by simp [Option.map_map, Function.comp_def])
    la lb hma (xs.map e.symm) v S (by simp [hb]) hS
  rw [List.length_map, hT, List.append_nil, List.map_map, List.map_map] at h1
  have hm1 : List.map (⇑e ∘ ⇑e.symm) xs = xs := by simp [Function.comp_def]
  have hm2 : List.map ((fun x => bitTokC (e x)) ∘ ⇑e.symm) xs = xs.map bitTokC := by
    simp [Function.comp_def]
  rw [hm1, hm2] at h1
  let S1 := Function.update (Function.update (Function.update S src []) .tmp xs.reverse)
    .outRev ((xs.map bitTokC).reverse ++ S .outRev)
  have h2 := revTransfer_evals (emitProg spec) .tmp src hs_t.symm
    e.symm (e.symm false)
    (fun u => u.b.map e.symm) (fun u o => { u with b := o.map e })
    (fun u o => by simp [Option.map_map, Function.comp_def])
    (fun u o₁ o₂ => by simp)
    (fun u => by simp [Option.map_map, Function.comp_def])
    lb .tmplLoop hmb xs.reverse v S1 (by simp [hb]) (by simp [S1])
  rw [List.length_reverse, ← List.map_reverse, List.reverse_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show (xs.length + 1) + (xs.length + 1) = 2 * xs.length + 2 by omega] at hrun
  rw [hrun]; congr 2; funext k
  by_cases hko : k = .outRev
  · subst hko; simp [S1, Function.update, hs_o.symm]
  · by_cases hkt : k = .tmp
    · subst hkt; simp [Function.update, hT, hs_t.symm]
    · by_cases hks : k = src
      · subst hks; simp [S1, Function.update, hS, hs_t, hs_o]
      · simp [S1, Function.update, hko, hkt, hks]

private lemma emit_copyBool_evals (spec : TableauSpec) (src dst : EmitStk) (la lb lnext : EmitLbl)
    (hs_t : src ≠ .tmp) (hd_t : dst ≠ .tmp) (hs_d : src ≠ dst)
    (es : emitΓ src ≃ Bool) (ed : emitΓ dst ≃ Bool)
    (xs : List Bool) (v : EmitState) (S : ∀ k, List (emitΓ k))
    (hb : v.b = none) (hS : S src = xs.map es.symm) (hD : S dst = []) (hT : S .tmp = [])
    (hma : emitProg spec la = revTransferStmt src .tmp es false
      (fun u => u.b) (fun u o => { u with b := o }) la lb)
    (hmb : emitProg spec lb = dupRevTransferStmt .tmp src dst es.symm (es.symm false) ed.symm (ed.symm false)
      (fun u => u.b) (fun u o => { u with b := o }) lb lnext) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[2 * xs.length + 2] (some ⟨some la, v, S⟩) =
      some ⟨some lnext, v, Function.update S dst (xs.map ed.symm)⟩ := by
  have h1 := revTransfer_evals (emitProg spec) src .tmp hs_t
    es false (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    la lb hma (xs.map es.symm) v S hb hS
  rw [List.length_map, hT, List.append_nil, List.map_map,
    show List.map (⇑es ∘ ⇑es.symm) xs = xs by simp [Function.comp_def]] at h1
  let S1 := Function.update (Function.update S src []) .tmp xs.reverse
  have h2 := dupRevTransfer_evals (emitProg spec) .tmp src dst hs_t.symm hd_t.symm hs_d
    es.symm (es.symm false) ed.symm (ed.symm false)
    (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    lb lnext hmb xs.reverse v S1 hb (by simp [S1])
  rw [List.length_reverse, ← List.map_reverse, List.reverse_reverse,
    ← List.map_reverse, List.reverse_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show (xs.length + 1) + (xs.length + 1) = 2 * xs.length + 2 by omega] at hrun
  rw [hrun]; congr 2; funext k
  by_cases hkd : k = dst
  · subst hkd; simp [S1, Function.update, hD, hd_t, hs_d.symm]
  · by_cases hkt : k = .tmp
    · subst hkt; simp [Function.update, hT, hs_t.symm, hd_t.symm]
    · by_cases hks : k = src
      · subst hks; simp [S1, Function.update, hS, hs_t, hs_d]
      · simp [S1, Function.update, hkd, hkt, hks]

private lemma emit_moveBool_evals (spec : TableauSpec) (src dst : EmitStk) (l1 l2 l3 lnext : EmitLbl)
    (hs_t : src ≠ .tmp) (hd_t : dst ≠ .tmp) (hs_d : src ≠ dst)
    (es : emitΓ src ≃ Bool) (ed : emitΓ dst ≃ Bool)
    (xs ys : List Bool) (v : EmitState) (S : ∀ k, List (emitΓ k))
    (hb : v.b = none) (hS : S src = xs.map es.symm) (hD : S dst = ys.map ed.symm) (hT : S .tmp = [])
    (hm1 : emitProg spec l1 = clearStackStmt dst
      (fun u => u.b.map ed.symm) (fun u o => { u with b := o.map ed }) l1 l2)
    (hm2 : emitProg spec l2 = revTransferStmt src .tmp es false
      (fun u => u.b) (fun u o => { u with b := o }) l2 l3)
    (hm3 : emitProg spec l3 = revTransferStmt .tmp dst ed.symm (ed.symm false)
      (fun u => u.b.map ed.symm) (fun u o => { u with b := o.map ed }) l3 lnext) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[ys.length + 2 * xs.length + 3] (some ⟨some l1, v, S⟩) =
      some ⟨some lnext, v,
        Function.update (Function.update S src []) dst (xs.map ed.symm)⟩ := by
  have h1 := clearStack_evals (emitProg spec) dst
    (fun u => u.b.map ed.symm) (fun u o => { u with b := o.map ed })
    (fun u o => by simp [Option.map_map, Function.comp_def])
    (fun u o₁ o₂ => by simp)
    (fun u => by simp [Option.map_map, Function.comp_def])
    l1 l2 hm1 (ys.map ed.symm) v S (by simp [hb]) hD
  rw [List.length_map] at h1
  let S1 := Function.update S dst []
  have h2 := revTransfer_evals (emitProg spec) src .tmp hs_t
    es false (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    l2 l3 hm2 (xs.map es.symm) v S1 hb (by simp [S1, hs_d, hS])
  rw [List.length_map, show S1 .tmp = [] by simp [S1, hd_t.symm, hT], List.append_nil,
    List.map_map, show List.map (⇑es ∘ ⇑es.symm) xs = xs by simp [Function.comp_def]] at h2
  let S2 := Function.update (Function.update S1 src []) .tmp xs.reverse
  have h3 := revTransfer_evals (emitProg spec) .tmp dst hd_t.symm
    ed.symm (ed.symm false)
    (fun u => u.b.map ed.symm) (fun u o => { u with b := o.map ed })
    (fun u o => by simp [Option.map_map, Function.comp_def])
    (fun u o₁ o₂ => by simp)
    (fun u => by simp [Option.map_map, Function.comp_def])
    l3 lnext hm3 xs.reverse v S2 (by simp [hb]) (by simp [S2])
  rw [List.length_reverse, ← List.map_reverse, List.reverse_reverse,
    show S2 dst = [] by simp [S2, S1, hd_t, hs_d.symm], List.append_nil] at h3
  have hrun := iterate_step_trans _ (iterate_step_trans _ h1 h2) h3
  rw [show (ys.length + 1) + (xs.length + 1) + (xs.length + 1) = ys.length + 2 * xs.length + 3 by omega] at hrun
  rw [hrun]; congr 2; funext k
  by_cases hkd : k = dst
  · subst hkd; simp [Function.update]
  · by_cases hkt : k = .tmp
    · subst hkt; simp [Function.update, hT, hs_t.symm, hd_t.symm]
    · by_cases hks : k = src
      · subst hks; simp [S2, S1, Function.update, hs_t, hs_d]
      · simp [S2, S1, Function.update, hkd, hkt, hks]

private lemma emit_incNat_evals (spec : TableauSpec) (cnt : EmitStk) (l1 l2 lnext : EmitLbl)
    (hc_t : cnt ≠ .tmp) (e : emitΓ cnt ≃ Bool)
    (B i : ℕ) (hi : i < 2 ^ B) (v : EmitState) (S : ∀ k, List (emitΓ k))
    (hb : v.b = none) (hC : S cnt = (natToBitsLSB B i).map e.symm) (hT : S .tmp = [])
    (hm1 : emitProg spec l1 = binIncFixedLoopStmt cnt .tmp e (Equiv.refl Bool)
      (fun u => u.b) (fun u o => { u with b := o }) (fun u c => { u with carry := c }) l1 l2)
    (hm2 : emitProg spec l2 = revTransferStmt .tmp cnt e.symm (e.symm false)
      (fun u => u.b.map e.symm) (fun u o => { u with b := o.map e }) l2 lnext) :
    ∃ n : ℕ, n ≤ 2 * B + 2 ∧
      (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some l1, v, S⟩) =
        some ⟨some lnext,
          { v with carry := decide (¬ (i + 1 < 2 ^ B)) },
          Function.update S cnt
            ((natToBitsLSB B (if i + 1 < 2 ^ B then i + 1 else 0)).map e.symm)⟩ := by
  rcases binIncFixed_evals (emitProg spec) cnt .tmp hc_t e (Equiv.refl Bool)
    (fun u => u.b) (fun u o => { u with b := o }) (fun u c => { u with carry := c })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    l1 l2 lnext hm1 hm2 (natToBitsLSB B i) v S hb hC hT with ⟨n, hn, hrun⟩
  rw [natToBitsLSB_length] at hn
  rw [binIncFixed_natToBitsLSB hi] at hrun
  refine ⟨n, hn, ?_⟩
  by_cases hlt : i + 1 < 2 ^ B <;> simpa [hlt] using hrun

/-! ### Template loader and interpreter correctness -/

private lemma emit_loadTmplStmt_evals (spec : TableauSpec) (tid : TmplId) (v : EmitState)
    (S : ∀ k, List (emitΓ k)) (htid : v.tid = tid) :
    ∀ (tids : List TmplId), tid ∈ tids →
      Turing.TM2.stepAux (loadTmplStmt spec tids) v S =
        ⟨some .tmplLoop, v,
          Function.update S .tmpl ((compileProgTmpl (tmplOf spec tid)) ++ S .tmpl)⟩ := by
  intro tids hmem
  induction tids with
  | nil => cases hmem
  | cons hd tl ih =>
      simp only [loadTmplStmt, Turing.TM2.stepAux, htid]
      by_cases heq : tid = hd
      · subst heq
        simp only [beq_self_eq_true, Bool.cond_true]
        rw [stepAux_pushConstStmt, List.reverse_reverse]
      · have hne : (tid == hd) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hne, Bool.cond_false]
        exact ih ((List.mem_cons.mp hmem).resolve_left heq)

private lemma emit_loadTmpl_evals (spec : TableauSpec) (tid : TmplId) (v : EmitState)
    (S : ∀ k, List (emitΓ k)) (htid : v.tid = tid) (hTmpl : S .tmpl = []) :
    Turing.TM2.step (emitProg spec) ⟨some .loadTmpl, v, S⟩ =
      some ⟨some .tmplLoop, v, Function.update S .tmpl (compileProgTmpl (tmplOf spec tid))⟩ := by
  change some (Turing.TM2.stepAux (loadTmplStmt spec _) v S) = _
  rw [emit_loadTmplStmt_evals spec tid v S htid _ (by cases tid <;> simp), hTmpl, List.append_nil]

private lemma emit_tmplLoop_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B)
    (t t1 j j1 : List Bool) (ht : t.length ≤ B) (ht1 : t1.length ≤ B)
    (hj : j.length ≤ B) (hj1 : j1.length ≤ B) :
    ∀ (steps : List TmplStep) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      v.ts = none → v.b = none →
      S .zB = List.replicate B false → S .tmp = [] →
      S .t = t → S .t1 = t1 → S .j = j → S .j1 = j1 →
      S .tmpl = steps →
      ∃ n : ℕ, n ≤ steps.length * (2 * B + 4) + 1 ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .tmplLoop, v, S⟩) =
          some ⟨some (emitRetLbl v.ret), v,
            Function.update (Function.update S .tmpl []) .outRev
              ((runTmplSpec B t t1 j j1 steps).reverse ++ S .outRev)⟩ := by
  intro steps
  induction steps with
  | nil =>
      intro v S hts hb _ _ _ _ _ _ hTmpl
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .tmplLoop, v, S⟩ =
          some ⟨some (emitRetLbl v.ret), v, S⟩ := by
        change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
        have hveq : { v with ts := none } = v := by cases v; simp_all
        simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq]
      exact ⟨1, by simp, by rw [emit_step1 h0]; congr 2; funext k; cases k <;> simp [Function.update, hTmpl, runTmplSpec]⟩
  | cons st more ih =>
      intro v S hts hb hZB hT hSt hSt1 hSj hSj1 hTmpl
      have hveq : { v with ts := none } = v := by cases v; simp_all
      let S1 := Function.update S .tmpl more
      have hstep_push : ∀ (toks : List CNFToken),
          Turing.TM2.step (emitProg spec) ⟨some .tmplLoop, v, S⟩ =
            some ⟨some .tmplLoop, v, Function.update S1 .outRev (toks.reverse ++ S .outRev)⟩ →
          runTmplSpec B t t1 j j1 (st :: more) = toks ++ runTmplSpec B t t1 j j1 more →
          ∃ n : ℕ, n ≤ (st :: more).length * (2 * B + 4) + 1 ∧
            (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .tmplLoop, v, S⟩) =
              some ⟨some (emitRetLbl v.ret), v,
                Function.update (Function.update S .tmpl []) .outRev
                  ((runTmplSpec B t t1 j j1 (st :: more)).reverse ++ S .outRev)⟩ := by
        intro toks hs hspec
        let S2 := Function.update S1 .outRev (toks.reverse ++ S .outRev)
        rcases ih v S2 hts hb (by simp [S2, S1, hZB]) (by simp [S2, S1, hT])
          (by simp [S2, S1, hSt]) (by simp [S2, S1, hSt1]) (by simp [S2, S1, hSj])
          (by simp [S2, S1, hSj1]) (by simp [S2, S1]) with ⟨nr, hnr, hrun⟩
        refine ⟨1 + nr, by simp only [List.length_cons] at hnr ⊢; nlinarith, ?_⟩
        rw [iterate_step_trans _ (emit_step1 hs) hrun, hspec]
        congr 2; funext k; cases k <;> simp [S2, S1, Function.update, List.reverse_append, List.append_assoc]
      have hstep_sub : ∀ (lbl : EmitLbl) (toks : List CNFToken) (ns : ℕ),
          ns ≤ 2 * B + 2 →
          Turing.TM2.step (emitProg spec) ⟨some .tmplLoop, v, S⟩ = some ⟨some lbl, v, S1⟩ →
          (flip bind (Turing.TM2.step (emitProg spec)))^[ns] (some ⟨some lbl, v, S1⟩) =
            some ⟨some .tmplLoop, v, Function.update S1 .outRev (toks.reverse ++ S1 .outRev)⟩ →
          runTmplSpec B t t1 j j1 (st :: more) = toks ++ runTmplSpec B t t1 j j1 more →
          ∃ n : ℕ, n ≤ (st :: more).length * (2 * B + 4) + 1 ∧
            (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .tmplLoop, v, S⟩) =
              some ⟨some (emitRetLbl v.ret), v,
                Function.update (Function.update S .tmpl []) .outRev
                  ((runTmplSpec B t t1 j j1 (st :: more)).reverse ++ S .outRev)⟩ := by
        intro lbl toks ns hns hs hsub hspec
        let S2 := Function.update S1 .outRev (toks.reverse ++ S1 .outRev)
        rcases ih v S2 hts hb (by simp [S2, S1, hZB]) (by simp [S2, S1, hT])
          (by simp [S2, S1, hSt]) (by simp [S2, S1, hSt1]) (by simp [S2, S1, hSj])
          (by simp [S2, S1, hSj1]) (by simp [S2, S1]) with ⟨nr, hnr, hrun⟩
        refine ⟨1 + ns + nr, by simp only [List.length_cons] at hnr ⊢; nlinarith, ?_⟩
        rw [iterate_step_trans _ (iterate_step_trans _ (emit_step1 hs) hsub) hrun, hspec]
        congr 2; funext k; cases k <;> simp [S2, S1, Function.update, List.reverse_append, List.append_assoc]
      cases st with
      | pushBit b =>
          cases b
          · exact hstep_push [.bit0] (by
              change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
              simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1, Function.update_comm])
              (by simp [runTmplSpec])
          · exact hstep_push [.bit1] (by
              change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
              simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1, Function.update_comm])
              (by simp [runTmplSpec])
      | finishLit p =>
          cases p
          · exact hstep_push [.bit1, .litNeg] (by
              change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
              simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1, Function.update_comm])
              (by simp [runTmplSpec])
          · exact hstep_push [.bit1, .litPos] (by
              change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
              simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1, Function.update_comm])
              (by simp [runTmplSpec])
      | endClause =>
          exact hstep_push [.endClause] (by
            change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
            simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1, Function.update_comm])
            (by simp [runTmplSpec])
      | emitTime sel =>
          cases sel
          · exact hstep_sub .dupZB0a ((List.replicate B false).map bitTokC) (2 * B + 2) le_rfl
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupZB0_evals spec B v S1 hb (by simp [S1, hZB]) (by simp [S1, hT]))
              (by simp [runTmplSpec, selTimeBits, bitTokC])
          · exact hstep_sub .dupZB1a ((List.replicate B true).map bitTokC) (2 * B + 2) le_rfl
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupZB1_evals spec B v S1 hb (by simp [S1, hZB]) (by simp [S1, hT]))
              (by simp [runTmplSpec, selTimeBits, bitTokC])
          · exact hstep_sub .dupTa (t.map bitTokC) (2 * t.length + 2) (by omega)
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupBool_evals spec .t .dupTa .dupTb (by intro h; cases h) (by intro h; cases h)
                (Equiv.refl Bool) t v S1 hb (by simp [S1, hSt]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg]))
              (by simp [runTmplSpec, selTimeBits, bitTokC])
          · exact hstep_sub .dupT1a (t1.map bitTokC) (2 * t1.length + 2) (by omega)
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupBool_evals spec .t1 .dupT1a .dupT1b (by intro h; cases h) (by intro h; cases h)
                (Equiv.refl Bool) t1 v S1 hb (by simp [S1, hSt1]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg]))
              (by simp [runTmplSpec, selTimeBits, bitTokC])
      | emitPos sel =>
          cases sel
          · exact hstep_push [] (by
              change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
              simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1, Function.update_comm])
              (by simp [runTmplSpec, selPosBits])
          · exact hstep_sub .dupZB0a ((List.replicate B false).map bitTokC) (2 * B + 2) le_rfl
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupZB0_evals spec B v S1 hb (by simp [S1, hZB]) (by simp [S1, hT]))
              (by simp [runTmplSpec, selPosBits, bitTokC])
          · exact hstep_sub .dupZBO1a ((natToBitsLSB B 1).map bitTokC) (2 * B + 2) le_rfl
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupZBO1_evals spec B hB v S1 hb (by simp [S1, hZB]) (by simp [S1, hT]))
              (by simp [runTmplSpec, selPosBits, bitTokC, natToBitsLSB_one hB])
          · exact hstep_sub .dupJa (j.map bitTokC) (2 * j.length + 2) (by omega)
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupBool_evals spec .j .dupJa .dupJb (by intro h; cases h) (by intro h; cases h)
                (Equiv.refl Bool) j v S1 hb (by simp [S1, hSj]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg]))
              (by simp [runTmplSpec, selPosBits, bitTokC])
          · exact hstep_sub .dupJ1a (j1.map bitTokC) (2 * j1.length + 2) (by omega)
              (by change some (Turing.TM2.stepAux (emitProg spec .tmplLoop) v S) = _
                  simp [emitProg, Turing.TM2.stepAux, hTmpl, hveq, S1])
              (emit_dupBool_evals spec .j1 .dupJ1a .dupJ1b (by intro h; cases h) (by intro h; cases h)
                (Equiv.refl Bool) j1 v S1 hb (by simp [S1, hSj1]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg]))
              (by simp [runTmplSpec, selPosBits, bitTokC])

private lemma emit_runTmpl_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B)
    (tid : TmplId) (ret : EmitRet) (t t1 j j1 : List Bool)
    (ht : t.length ≤ B) (ht1 : t1.length ≤ B) (hj : j.length ≤ B) (hj1 : j1.length ≤ B)
    (v : EmitState) (S : ∀ k, List (emitΓ k))
    (hts : v.ts = none) (hb : v.b = none) (htid : v.tid = tid) (hret : v.ret = ret)
    (hZB : S .zB = List.replicate B false) (hT : S .tmp = []) (hTmpl : S .tmpl = [])
    (hSt : S .t = t) (hSt1 : S .t1 = t1) (hSj : S .j = j) (hSj1 : S .j1 = j1) :
    ∃ n : ℕ, n ≤ maxTmplLen spec * (2 * B + 4) + 2 ∧
      (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .loadTmpl, v, S⟩) =
        some ⟨some (emitRetLbl ret), v,
          Function.update S .outRev
            ((encodeCNF (evalProgTmpl B t t1 j j1 (tmplOf spec tid))).reverse ++ S .outRev)⟩ := by
  have hl := emit_loadTmpl_evals spec tid v S htid hTmpl
  let S1 := Function.update S .tmpl (compileProgTmpl (tmplOf spec tid))
  rcases emit_tmplLoop_evals spec B hB t t1 j j1 ht ht1 hj hj1
    (compileProgTmpl (tmplOf spec tid)) v S1 hts hb
    (by simp [S1, hZB]) (by simp [S1, hT]) (by simp [S1, hSt]) (by simp [S1, hSt1])
    (by simp [S1, hSj]) (by simp [S1, hSj1]) (by simp [S1]) with ⟨nr, hnr, hrun⟩
  rw [runTmplSpec_compileProgTmpl] at hrun
  have hml := tmpl_len_le_max spec tid
  refine ⟨1 + nr, by nlinarith, ?_⟩
  rw [iterate_step_trans _ (emit_step1 hl) hrun, hret]
  congr 2; funext k; cases k <;> simp [S1, Function.update, hTmpl]

private lemma runTmplSpec_length_le (B : ℕ) (t t1 j j1 : List Bool)
    (ht : t.length ≤ B) (ht1 : t1.length ≤ B) (hj : j.length ≤ B) (hj1 : j1.length ≤ B)
    (steps : List TmplStep) :
    (runTmplSpec B t t1 j j1 steps).length ≤ steps.length * (B + 2) := by
  induction steps with
  | nil => simp [runTmplSpec]
  | cons s rest ih =>
      have hs : (runTmplSpec B t t1 j j1 [s]).length ≤ B + 2 := by
        cases s with
        | pushBit _ => simp [runTmplSpec]
        | emitTime sel => cases sel <;> simp [runTmplSpec, selTimeBits] <;> omega
        | emitPos sel => cases sel <;> simp [runTmplSpec, selPosBits] <;> omega
        | finishLit _ => simp [runTmplSpec]
        | endClause => simp [runTmplSpec]
      have hsp : runTmplSpec B t t1 j j1 (s :: rest) =
          runTmplSpec B t t1 j j1 [s] ++ runTmplSpec B t t1 j j1 rest := by
        simpa using runTmplSpec_append B t t1 j j1 [s] rest
      rw [hsp, List.length_append, List.length_cons]
      nlinarith

private lemma encodeCNF_evalProgTmpl_len_le (spec : TableauSpec) (B : ℕ)
    (tid : TmplId) (t t1 j j1 : List Bool)
    (ht : t.length ≤ B) (ht1 : t1.length ≤ B) (hj : j.length ≤ B) (hj1 : j1.length ≤ B) :
    (encodeCNF (evalProgTmpl B t t1 j j1 (tmplOf spec tid))).length ≤
      maxTmplLen spec * (B + 2) := by
  rw [← runTmplSpec_compileProgTmpl]
  exact (runTmplSpec_length_le B t t1 j j1 ht ht1 hj hj1 _).trans
    (Nat.mul_le_mul_right _ (tmpl_len_le_max spec tid))

/-! ### Phase 0–5 evaluation lemmas -/

private lemma emit_splitInp_evals (spec : TableauSpec) :
    ∀ (toks : List PrepTok) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      v.pt = none → S .inp = toks →
      (flip bind (Turing.TM2.step (emitProg spec)))^[toks.length + 1] (some ⟨some .splitInp, v, S⟩) =
        some ⟨some .revX, v,
          Function.update
            (Function.update
              (Function.update
                (Function.update S .inp [])
                .xRev ((toks.filterMap (fun | .xBit b => some b | _ => none)).reverse ++ S .xRev))
              .p ((toks.filterMap (fun | .pMark => some () | _ => none)).reverse ++ S .p))
            .zB ((toks.filterMap (fun | .bZero => some false | _ => none)).reverse ++ S .zB)⟩ := by
  intro toks
  induction toks with
  | nil =>
      intro v S hpt hI
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .splitInp, v, S⟩ =
          some ⟨some .revX, v, S⟩ := by
        change some (Turing.TM2.stepAux (emitProg spec .splitInp) v S) = _
        have hveq : { v with pt := none } = v := by cases v; simp_all
        simp [emitProg, Turing.TM2.stepAux, hI, hveq]
      rw [List.length_nil, Nat.zero_add, emit_step1 h0]
      congr 2; funext k; cases k <;> simp [Function.update, hI]
  | cons tok rest ih =>
      intro v S hpt hI
      have hveq : { v with pt := none } = v := by cases v; simp_all
      cases tok with
      | xBit b =>
          let S1 := Function.update (Function.update S .inp rest) .xRev (b :: S .xRev)
          have h0 : Turing.TM2.step (emitProg spec) ⟨some .splitInp, v, S⟩ =
              some ⟨some .splitInp, v, S1⟩ := by
            change some (Turing.TM2.stepAux (emitProg spec .splitInp) v S) = _
            simp [emitProg, Turing.TM2.stepAux, hI, hveq, S1]
          have hr := ih v S1 hpt (by simp [S1])
          rw [List.length_cons, show rest.length + 1 + 1 = 1 + (rest.length + 1) by omega,
            iterate_step_trans _ (emit_step1 h0) hr]
          congr 2; funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      | pMark =>
          let S1 := Function.update (Function.update S .inp rest) .p (() :: S .p)
          have h0 : Turing.TM2.step (emitProg spec) ⟨some .splitInp, v, S⟩ =
              some ⟨some .splitInp, v, S1⟩ := by
            change some (Turing.TM2.stepAux (emitProg spec .splitInp) v S) = _
            simp [emitProg, Turing.TM2.stepAux, hI, hveq, S1]
          have hr := ih v S1 hpt (by simp [S1])
          rw [List.length_cons, show rest.length + 1 + 1 = 1 + (rest.length + 1) by omega,
            iterate_step_trans _ (emit_step1 h0) hr]
          congr 2; funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      | bZero =>
          let S1 := Function.update (Function.update S .inp rest) .zB (false :: S .zB)
          have h0 : Turing.TM2.step (emitProg spec) ⟨some .splitInp, v, S⟩ =
              some ⟨some .splitInp, v, S1⟩ := by
            change some (Turing.TM2.stepAux (emitProg spec .splitInp) v S) = _
            simp [emitProg, Turing.TM2.stepAux, hI, hveq, S1]
          have hr := ih v S1 hpt (by simp [S1])
          rw [List.length_cons, show rest.length + 1 + 1 = 1 + (rest.length + 1) by omega,
            iterate_step_trans _ (emit_step1 h0) hr]
          congr 2; funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]

private lemma emit_clearBranch_evals (spec : TableauSpec) (lbl nextLbl : EmitLbl)
    (stk : EmitStk) (e : emitΓ stk ≃ Bool)
    (v : EmitState) (S : ∀ k, List (emitΓ k)) (xs : List Bool)
    (hS : S stk = xs.map e.symm)
    (hstep_nil : ∀ St : ∀ k, List (emitΓ k), St stk = [] →
      Turing.TM2.step (emitProg spec) ⟨some lbl, v, St⟩ = some ⟨some nextLbl, v, St⟩)
    (hstep_cons : ∀ (x : emitΓ stk) (xr : List (emitΓ stk)) (St : ∀ k, List (emitΓ k)),
      St stk = x :: xr →
      Turing.TM2.step (emitProg spec) ⟨some lbl, v, St⟩ =
        some ⟨some lbl, v, Function.update St stk xr⟩) :
    (flip bind (Turing.TM2.step (emitProg spec)))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
      some ⟨some nextLbl, v, Function.update S stk []⟩ := by
  have hgo : ∀ (ys : List (emitΓ stk)) (St : ∀ k, List (emitΓ k)),
      St stk = ys →
      (flip bind (Turing.TM2.step (emitProg spec)))^[ys.length + 1] (some ⟨some lbl, v, St⟩) =
        some ⟨some nextLbl, v, Function.update St stk []⟩ := by
    intro ys; induction ys with
    | nil =>
        intro St hys
        rw [List.length_nil, Nat.zero_add, emit_step1 (hstep_nil St hys)]
        congr 2; funext k; by_cases hk : k = stk
        · subst hk; simp [Function.update, hys]
        · simp [Function.update, hk]
    | cons y yr ih =>
        intro St hys
        let St1 := Function.update St stk yr
        rw [List.length_cons, show yr.length + 1 + 1 = 1 + (yr.length + 1) by omega,
          iterate_step_trans _ (emit_step1 (hstep_cons y yr St hys)) (ih St1 (by simp [St1]))]
        congr 2; funext k; by_cases hk : k = stk
        · subst hk; simp [St1]
        · simp [St1, Function.update, hk]
  simpa [List.length_map] using hgo (xs.map e.symm) S hS

private lemma emit_phase1a_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (xs : List Bool) (i : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      i + xs.length < 2 ^ B →
      v.b = none → v.ts = none →
      S .x = xs → S .zB = List.replicate B false →
      S .j = natToBitsLSB B i → S .j1 = [] →
      S .t = [] → S .t1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ xs.length * (maxTmplLen spec * (2 * B + 4) + 2 * B + 5) + 1 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p1XLoop, v, S⟩) =
          some ⟨some .p1PLoop, v',
            Function.update (Function.update (Function.update S .x [])
              .j (natToBitsLSB B (i + xs.length)))
              .outRev
              ((encodeCNF ((xs.zipIdx i).flatMap (fun (b, j) =>
                evalProgTmpl B (List.replicate B false) (List.replicate B false)
                  (natToBitsLSB B j) (natToBitsLSB B (j + 1)) (spec.initXBitTmpl b)))).reverse ++
                S .outRev)⟩ := by
  intro xs
  induction xs with
  | nil =>
      intro i v S _ hb hts hX _ hJ _ _ _ _ _
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p1XLoop, v, S⟩ =
          some ⟨some .p1PLoop, v, S⟩ := by
        change some (Turing.TM2.stepAux (emitProg spec .p1XLoop) v S) = _
        have hveq : { v with b := none } = v := by cases v; simp_all
        simp [emitProg, Turing.TM2.stepAux, hX, hveq]
      refine ⟨v, 1, by simp, hb, hts, rfl, rfl, rfl, ?_⟩
      rw [emit_step1 h0]; congr 2; funext k; cases k <;> simp [Function.update, hX, hJ, encodeCNF]
  | cons b rest ih =>
      intro i v S hi hb hts hX hZB hJ hJ1 hSt hSt1 hT hTmpl
      let tid := if b then TmplId.initXT else TmplId.initXF
      let v1 : EmitState := { v with b := none, tid := tid, ret := .afterInitX }
      let S1 := Function.update S .x rest
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p1XLoop, v, S⟩ =
          some ⟨some .loadTmpl, v1, S1⟩ := by
        change some (Turing.TM2.stepAux (emitProg spec .p1XLoop) v S) = _
        cases b <;> simp [emitProg, Turing.TM2.stepAux, hX, v1, tid, S1]
      rcases emit_runTmpl_evals spec B hB tid .afterInitX [] [] (natToBitsLSB B i) []
        (by simp) (by simp) (by simp) (by simp) v1 S1 (by simp [v1, hts]) (by simp [v1])
        rfl rfl (by simp [S1, hZB]) (by simp [S1, hT]) (by simp [S1, hTmpl])
        (by simp [S1, hSt]) (by simp [S1, hSt1]) (by simp [S1, hJ]) (by simp [S1, hJ1])
        with ⟨nr, hnr, hr⟩
      have htmpl_eq : evalProgTmpl B [] [] (natToBitsLSB B i) [] (tmplOf spec tid) =
          evalProgTmpl B (List.replicate B false) (List.replicate B false)
            (natToBitsLSB B i) (natToBitsLSB B (i + 1)) (spec.initXBitTmpl b) := by
        have htid_eq : tmplOf spec tid = spec.initXBitTmpl b := by cases b <;> rfl
        rw [htid_eq]
        simp only [evalProgTmpl, List.map_inj_left]
        intro ct hct
        simp only [evalClauseTmpl, List.map_inj_left]
        intro lt hlt
        simp only [TableauSpec.initXBitTmpl, List.mem_cons, List.mem_map, List.mem_filter] at hct
        have hpos : lt.pos = .j ∧ lt.time = .zero := by
          rcases hct with rfl | ⟨k, _, rfl⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt <;>
            subst hlt <;> simp [TableauSpec.cellLitT]
        cases lt with | mk tm ps pol =>
          simp only at hpos; rcases hpos with ⟨rfl, rfl⟩
          simp [evalLitTmpl, litTmplRawBits, selTimeBits, selPosBits]
      rw [htmpl_eq] at hr
      let tokB := encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (natToBitsLSB B i) (natToBitsLSB B (i + 1)) (spec.initXBitTmpl b))
      let S2 := Function.update S1 .outRev (tokB.reverse ++ S1 .outRev)
      rcases emit_incNat_evals spec .j .p1XInc .p1XIncR .p1XLoop (by intro h; cases h)
        (Equiv.refl Bool) B i (by simp at hi; omega) v1 S2 (by simp [v1])
        (by simp [S2, S1, hJ]) (by simp [S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) with ⟨ni, hni, hinc⟩
      have hilt : i + 1 < 2 ^ B := by simp at hi; omega
      have hinc' : (flip bind (Turing.TM2.step (emitProg spec)))^[ni] (some ⟨some .p1XInc, v1, S2⟩) =
          some ⟨some .p1XLoop, { v1 with carry := false }, Function.update S2 .j (natToBitsLSB B (i + 1))⟩ := by
        simpa [hilt, Equiv.refl_symm, Equiv.coe_refl, List.map_id] using hinc
      let v2 : EmitState := { v1 with carry := false }
      let S3 := Function.update S2 .j (natToBitsLSB B (i + 1))
      rcases ih (i + 1) v2 S3 (by simp at hi ⊢; omega) (by simp [v2, v1]) (by simp [v2, v1, hts])
        (by simp [S3, S2, S1]) (by simp [S3, S2, S1, hZB]) (by simp [S3])
        (by simp [S3, S2, S1, hJ1]) (by simp [S3, S2, S1, hSt]) (by simp [S3, S2, S1, hSt1])
        (by simp [S3, S2, S1, hT]) (by simp [S3, S2, S1, hTmpl])
        with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hrest⟩
      refine ⟨v', 1 + nr + ni + nrest, ?_, hb', hts', hu', hpt', htok', ?_⟩
      · simp only [List.length_cons] at hnrest ⊢; nlinarith
      · rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (emit_step1 h0) hr) hinc') hrest]
        refine congrArg (fun (st : ∀ k, List (emitΓ k)) => some (Turing.TM2.Cfg.mk (some EmitLbl.p1PLoop) v' st)) ?_
        funext k
        cases k with
        | outRev =>
            simp only [S3, S2, S1, Function.update_self,
              Function.update_of_ne (by decide : EmitStk.outRev ≠ EmitStk.j),
              Function.update_of_ne (by decide : EmitStk.outRev ≠ EmitStk.x),
              List.zipIdx_cons, List.flatMap_cons]
            rw [show encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
                  (natToBitsLSB B i) (natToBitsLSB B (i + 1)) (spec.initXBitTmpl b) ++
                (rest.zipIdx (i + 1)).flatMap (fun p =>
                  evalProgTmpl B (List.replicate B false) (List.replicate B false)
                    (natToBitsLSB B p.2) (natToBitsLSB B (p.2 + 1)) (spec.initXBitTmpl p.1))) =
                tokB ++ encodeCNF ((rest.zipIdx (i + 1)).flatMap (fun p =>
                  evalProgTmpl B (List.replicate B false) (List.replicate B false)
                    (natToBitsLSB B p.2) (natToBitsLSB B (p.2 + 1)) (spec.initXBitTmpl p.1))) by
              simp [tokB, encodeCNF, List.flatMap_append]]
            rw [List.reverse_append, List.append_assoc]
        | x => simp [Function.update]
        | j =>
            simp only [S3, S2, S1, Function.update_self,
              Function.update_of_ne (by decide : EmitStk.j ≠ EmitStk.outRev),
              List.length_cons]
            congr 1; omega
        | inp | xRev | p | zB | j1 | t | t1 | tmp | tmpl | out =>
            simp [S3, S2, S1, Function.update]

private lemma emit_phase1b_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (r i : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      i + r < 2 ^ B →
      v.b = none → v.u = none → v.ts = none →
      S .p = List.replicate r () → S .zB = List.replicate B false →
      S .j = natToBitsLSB B i → S .j1 = [] →
      S .t = [] → S .t1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ r * (maxTmplLen spec * (2 * B + 4) + 8 * B + 14) + 1 ∧
        v'.b = none ∧ v'.u = none ∧ v'.ts = none ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p1PLoop, v, S⟩) =
          some ⟨some .p1TLoop, v',
            Function.update (Function.update (Function.update S .p [])
              .j (natToBitsLSB B (i + r)))
              .outRev
              ((encodeCNF ((List.range r).flatMap (fun k =>
                evalProgTmpl B (List.replicate B false) (List.replicate B false)
                  (natToBitsLSB B (i + k)) (natToBitsLSB B (i + k + 1)) spec.initPMarkTmpl))).reverse ++
                S .outRev)⟩ := by
  intro r
  induction r with
  | zero =>
      intro i v S _ hb hu hts hP _ hJ _ _ _ _ _
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p1PLoop, v, S⟩ =
          some ⟨some .p1TLoop, v, S⟩ := by
        change some (Turing.TM2.stepAux (emitProg spec .p1PLoop) v S) = _
        have hveq : { v with u := none } = v := by cases v; simp_all
        simp [emitProg, Turing.TM2.stepAux, hP, hveq]
      refine ⟨v, 1, by simp, hb, hu, hts, rfl, rfl, ?_⟩
      rw [emit_step1 h0]; congr 2; funext k; cases k <;> simp [Function.update, hP, hJ, encodeCNF]
  | succ r ih =>
      intro i v S hi hb hu hts hP hZB hJ hJ1 hSt hSt1 hT hTmpl
      let S1 := Function.update S .p (List.replicate r ())
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p1PLoop, v, S⟩ =
          some ⟨some .p1PCopyJ1, v, S1⟩ := by
        change some (Turing.TM2.stepAux (emitProg spec .p1PLoop) v S) = _
        have hveq : { v with u := none } = v := by cases v; simp_all
        simp [emitProg, Turing.TM2.stepAux, hP, List.replicate_succ, hveq, S1]
      have hcp := emit_copyBool_evals spec .j .j1 .p1PCopyJ1 .p1PCopyJ2 .p1PJ1Inc
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B i) v S1 hb
        (by simp [S1, hJ]) (by simp [S1, hJ1]) (by simp [S1, hT]) rfl rfl
      rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcp
      let S2 := Function.update S1 .j1 (natToBitsLSB B i)
      rcases emit_incNat_evals spec .j1 .p1PJ1Inc .p1PJ1IncR .p1PRun (by intro h; cases h)
        (Equiv.refl Bool) B i (by omega) v S2 hb (by simp [S2]) (by simp [S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg])
        with ⟨ni, hni, hinc⟩
      have hilt : i + 1 < 2 ^ B := by omega
      simp only [hilt, not_true_eq_false, decide_false, ↓reduceIte, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
      let v1 : EmitState := { v with carry := false }
      let S3 := Function.update S2 .j1 (natToBitsLSB B (i + 1))
      let v2 : EmitState := { v1 with tid := .initP, ret := .afterInitP }
      have hpr : Turing.TM2.step (emitProg spec) ⟨some .p1PRun, v1, S3⟩ =
          some ⟨some .loadTmpl, v2, S3⟩ := rfl
      rcases emit_runTmpl_evals spec B hB .initP .afterInitP [] [] (natToBitsLSB B i) (natToBitsLSB B (i + 1))
        (by simp) (by simp) (by simp) (by simp) v2 S3 (by simp [v2, v1, hts]) (by simp [v2, v1, hb])
        rfl rfl (by simp [S3, S2, S1, hZB]) (by simp [S3, S2, S1, hT]) (by simp [S3, S2, S1, hTmpl])
        (by simp [S3, S2, S1, hSt]) (by simp [S3, S2, S1, hSt1])
        (by simp [S3, S2, S1, hJ]) (by simp [S3]) with ⟨nr, hnr, hr⟩
      have htmpl_eq : evalProgTmpl B [] [] (natToBitsLSB B i) (natToBitsLSB B (i + 1)) spec.initPMarkTmpl =
          evalProgTmpl B (List.replicate B false) (List.replicate B false)
            (natToBitsLSB B i) (natToBitsLSB B (i + 1)) spec.initPMarkTmpl := by
        simp only [evalProgTmpl, List.map_inj_left]
        intro ct hct
        simp only [evalClauseTmpl, List.map_inj_left]
        intro lt hlt
        simp only [TableauSpec.initPMarkTmpl, List.mem_cons, List.mem_map, List.mem_filter] at hct
        have htm : lt.time = .zero := by
          rcases hct with rfl | rfl | ⟨k, _, rfl⟩ <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt <;>
            rcases hlt with rfl | rfl | rfl <;> simp [TableauSpec.cellLitT]
        cases lt with | mk tm ps pol =>
          simp only at htm; subst htm; simp [evalLitTmpl, litTmplRawBits, selTimeBits]
      dsimp only [tmplOf] at hr; rw [htmpl_eq] at hr
      let tokP := encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (natToBitsLSB B i) (natToBitsLSB B (i + 1)) spec.initPMarkTmpl)
      let S4 := Function.update S3 .outRev (tokP.reverse ++ S3 .outRev)
      have hmv := emit_moveBool_evals spec .j1 .j .p1PMoveJ1 .p1PMoveJ2 .p1PMoveJ3 .p1PLoop
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B (i + 1)) (natToBitsLSB B i) v2 S4
        (by simp [v2, v1, hb]) (by simp [S4, S3]) (by simp [S4, S3, S2, S1, hJ])
        (by simp [S4, S3, S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) (by simp [emitProg])
      rw [natToBitsLSB_length, natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hmv
      let S5 := Function.update (Function.update S4 .j1 []) .j (natToBitsLSB B (i + 1))
      rcases ih (i + 1) v2 S5 (by omega) (by simp [v2, v1, hb]) (by simp [v2, v1, hu])
        (by simp [v2, v1, hts]) (by simp [S5, S4, S3, S2, S1]) (by simp [S5, S4, S3, S2, S1, hZB])
        (by simp [S5]) (by simp [S5]) (by simp [S5, S4, S3, S2, S1, hSt])
        (by simp [S5, S4, S3, S2, S1, hSt1]) (by simp [S5, S4, S3, S2, S1, hT])
        (by simp [S5, S4, S3, S2, S1, hTmpl])
        with ⟨v', nrest, hnrest, hb', hu', hts', hpt', htok', hrest⟩
      refine ⟨v', 1 + (2 * B + 2) + ni + 1 + nr + (B + 2 * B + 3) + nrest, by nlinarith,
        hb', hu', hts', hpt', htok', ?_⟩
      rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ (emit_step1 h0) hcp) hinc) (emit_step1 hpr))
        hr) hmv) hrest]
      congr 2; funext k; cases k <;>
        simp [S5, S4, S3, S2, S1, tokP, Function.update, hJ1, encodeCNF,
          List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma emit_phase1c_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (rem i : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      1 ≤ rem → i + rem = 2 ^ B →
      v.b = none → v.ts = none →
      S .zB = List.replicate B false → S .j = natToBitsLSB B i → S .j1 = [] →
      S .t = [] → S .t1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ rem * (maxTmplLen spec * (2 * B + 4) + 2 * B + 6) + B + 1 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p1TLoop, v, S⟩) =
          some ⟨some .p2Start1, v',
            Function.update (Function.update S .j [])
              .outRev
              ((encodeCNF ((List.range rem).flatMap (fun k =>
                evalProgTmpl B (List.replicate B false) (List.replicate B false)
                  (natToBitsLSB B (i + k)) (List.replicate B false) spec.initTailTmpl))).reverse ++
                S .outRev)⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
      intro i v S _ hsum hb hts hZB hJ hJ1 hSt hSt1 hT hTmpl
      let v1 : EmitState := { v with tid := .initT, ret := .afterInitT }
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p1TLoop, v, S⟩ =
          some ⟨some .loadTmpl, v1, S⟩ := rfl
      rcases emit_runTmpl_evals spec B hB .initT .afterInitT [] [] (natToBitsLSB B i) []
        (by simp) (by simp) (by simp) (by simp) v1 S (by simp [v1, hts]) (by simp [v1, hb])
        rfl rfl hZB hT hTmpl hSt hSt1 hJ hJ1 with ⟨nr, hnr, hr⟩
      have htmpl_eq : evalProgTmpl B [] [] (natToBitsLSB B i) [] spec.initTailTmpl =
          evalProgTmpl B (List.replicate B false) (List.replicate B false)
            (natToBitsLSB B i) (List.replicate B false) spec.initTailTmpl := by
        simp only [evalProgTmpl, List.map_inj_left]
        intro ct hct
        simp only [evalClauseTmpl, List.map_inj_left]
        intro lt hlt
        simp only [TableauSpec.initTailTmpl, List.mem_map] at hct
        rcases hct with ⟨k, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        subst hlt; simp [TableauSpec.cellLitT, evalLitTmpl, litTmplRawBits, selTimeBits, selPosBits]
      dsimp only [tmplOf] at hr; rw [htmpl_eq] at hr
      let tokT := encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (natToBitsLSB B i) (List.replicate B false) spec.initTailTmpl)
      let S1 := Function.update S .outRev (tokT.reverse ++ S .outRev)
      rcases emit_incNat_evals spec .j .p1TInc .p1TIncR .p1TClrJ (by intro h; cases h)
        (Equiv.refl Bool) B i (by omega) v1 S1 (by simp [v1, hb])
        (by simp [S1, hJ]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg]) with ⟨ni, hni, hinc⟩
      cases rem with
      | zero =>
          have hnlt : ¬ (i + 1 < 2 ^ B) := by omega
          simp only [hnlt, not_false_eq_true, decide_true, ↓reduceIte, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v2 : EmitState := { v1 with carry := true }
          let S2 := Function.update S1 .j (natToBitsLSB B 0)
          have hclr := emit_clearBranch_evals spec .p1TClrJ .p2Start1 .j (Equiv.refl Bool)
            v2 S2 (natToBitsLSB B 0) (by simp [S2])
            (fun St hst => by
              change some (Turing.TM2.stepAux (emitProg spec .p1TClrJ) v2 St) = _
              have hveq : { v2 with b := none } = v2 := by dsimp only [v2, v1]; cases v; simp_all
              change some (Turing.TM2.stepAux (clearStackStmt EmitStk.j (fun (u : EmitState) => u.b) (fun u o => { u with b := o }) EmitLbl.p1TClrJ EmitLbl.p2Start1) v2 St) = _
              simp [clearStackStmt, Turing.TM2.stepAux, hst, hveq])
            (fun x xr St hst => by
              have hveq : { v2 with b := none } = v2 := by dsimp only [v2, v1]; cases v; simp_all
              change some (Turing.TM2.stepAux (clearStackStmt EmitStk.j (fun (u : EmitState) => u.b) (fun u o => { u with b := o }) EmitLbl.p1TClrJ EmitLbl.p2Start1) v2 St) = _
              simp [clearStackStmt, Turing.TM2.stepAux, hst, hveq])
          rw [natToBitsLSB_length] at hclr
          refine ⟨v2, 1 + nr + ni + (B + 1), by nlinarith, by simp [v2, v1, hb],
            by simp [v2, v1, hts], rfl, rfl, rfl, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (emit_step1 h0) hr) hinc) hclr]
          congr 2; funext k; cases k <;>
            simp [S2, S1, tokT, Function.update, encodeCNF, List.range_one]
      | succ rem' =>
          have hilt : i + 1 < 2 ^ B := by omega
          simp only [hilt, not_true_eq_false, decide_false, ↓reduceIte, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v2 : EmitState := { v1 with carry := false }
          let S2 := Function.update S1 .j (natToBitsLSB B (i + 1))
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p1TClrJ, v2, S2⟩ =
              some ⟨some .p1TLoop, v2, S2⟩ := rfl
          rcases ih (i + 1) v2 S2 (by omega) (by omega) (by simp [v2, v1, hb]) (by simp [v2, v1, hts])
            (by simp [S2, S1, hZB]) (by simp [S2]) (by simp [S2, S1, hJ1])
            (by simp [S2, S1, hSt]) (by simp [S2, S1, hSt1]) (by simp [S2, S1, hT])
            (by simp [S2, S1, hTmpl]) with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hrest⟩
          refine ⟨v', 1 + nr + ni + 1 + nrest, by nlinarith, hb', hts', hu', hpt', htok', ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (emit_step1 h0) hr) hinc) (emit_step1 hbr)) hrest]
          congr 2; funext k; cases k <;>
            simp [S2, S1, tokT, Function.update, encodeCNF,
              List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
              List.reverse_append, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma emit_phase2_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (rem i : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      1 ≤ rem → i + rem = 2 ^ B →
      v.b = none → v.ts = none →
      S .zB = List.replicate B false → S .t = natToBitsLSB B i → S .t1 = [] →
      S .j = [] → S .j1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ rem * (2 * maxTmplLen spec * (2 * B + 4) + 10 * B + 20) + 2 * B + 4 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p2Loop, v, S⟩) =
          some ⟨some .p3Start1, v',
            Function.update (Function.update S .t [])
              .outRev
              ((encodeCNF ((List.range rem).flatMap (fun k =>
                evalProgTmpl B (natToBitsLSB B (i + k)) (List.replicate B false)
                  (List.replicate B false) (List.replicate B false) spec.ctrlUniqTmpl ++
                if i + k + 1 < 2 ^ B
                then evalProgTmpl B (natToBitsLSB B (i + k)) (natToBitsLSB B (i + k + 1))
                  (List.replicate B false) (List.replicate B false) spec.ctrlTransTmpl
                else []))).reverse ++ S .outRev)⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
      intro i v S _ hsum hb hts hZB hSt hSt1 hSj hSj1 hT hTmpl
      let v1 : EmitState := { v with tid := .ctrlU, ret := .afterCtrlU }
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p2Loop, v, S⟩ =
          some ⟨some .loadTmpl, v1, S⟩ := rfl
      rcases emit_runTmpl_evals spec B hB .ctrlU .afterCtrlU (natToBitsLSB B i) [] [] []
        (by simp) (by simp) (by simp) (by simp) v1 S (by simp [v1, hts]) (by simp [v1, hb])
        rfl rfl hZB hT hTmpl hSt hSt1 hSj hSj1 with ⟨nu, hnu, hu⟩
      have htu_eq : evalProgTmpl B (natToBitsLSB B i) [] [] [] spec.ctrlUniqTmpl =
          evalProgTmpl B (natToBitsLSB B i) (List.replicate B false)
            (List.replicate B false) (List.replicate B false) spec.ctrlUniqTmpl := by
        simp only [evalProgTmpl, List.map_inj_left]; intro ct hct
        simp only [evalClauseTmpl, List.map_inj_left]; intro lt hlt
        simp only [TableauSpec.ctrlUniqTmpl, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, List.mem_flatMap] at hct
        have hok : lt.time = .t ∧ (lt.pos = .none ∨ lt.pos = .zero) := by
          rcases hct with (rfl | ⟨c₁, _, hmem⟩) | ⟨c₁, _, hmem⟩
          · rcases List.mem_map.mp hlt with ⟨c, _, rfl⟩; simp [TableauSpec.ctrlLitT]
          · rcases hmem with ⟨c₂, _, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl <;> simp [TableauSpec.ctrlLitT]
          · rcases hmem with ⟨k, _, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl <;> simp [TableauSpec.ctrlLitT, TableauSpec.cellLitT]
        cases lt with | mk tm ps pol =>
          simp only at hok; rcases hok with ⟨rfl, rfl | rfl⟩ <;> simp [evalLitTmpl, litTmplRawBits, selTimeBits, selPosBits]
      dsimp only [tmplOf] at hu; rw [htu_eq] at hu
      let tokU := encodeCNF (evalProgTmpl B (natToBitsLSB B i) (List.replicate B false)
        (List.replicate B false) (List.replicate B false) spec.ctrlUniqTmpl)
      let S1 := Function.update S .outRev (tokU.reverse ++ S .outRev)
      have hcp := emit_copyBool_evals spec .t .t1 .p2CopyT1 .p2CopyT2 .p2T1Inc
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B i) v1 S1 (by simp [v1, hb])
        (by simp [S1, hSt]) (by simp [S1, hSt1]) (by simp [S1, hT]) rfl rfl
      rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcp
      let S2 := Function.update S1 .t1 (natToBitsLSB B i)
      rcases emit_incNat_evals spec .t1 .p2T1Inc .p2T1IncR .p2ClrT (by intro h; cases h)
        (Equiv.refl Bool) B i (by omega) v1 S2 (by simp [v1, hb])
        (by simp [S2]) (by simp [S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) with ⟨ni, hni, hinc⟩
      cases rem with
      | zero =>
          have hnlt : ¬ (i + 1 < 2 ^ B) := by omega
          simp only [hnlt, not_false_eq_true, decide_true, ↓reduceIte] at hinc
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v2 : EmitState := { v1 with carry := true }
          let S3 := Function.update S2 .t1 (natToBitsLSB B 0)
          have hclrT := emit_clearBranch_evals spec .p2ClrT .p2ClrT1 .t (Equiv.refl Bool)
            v2 S3 (natToBitsLSB B i) (by simp [S3, S2, S1, hSt])
            (fun St hst => by
              change some (Turing.TM2.stepAux (emitProg spec .p2ClrT) v2 St) = _
              have hveq : { v2 with b := none } = v2 := by dsimp only [v2, v1]; cases v; simp_all
              change some (Turing.TM2.stepAux (clearStackStmt EmitStk.t (fun (u : EmitState) => u.b) (fun u o => { u with b := o }) EmitLbl.p2ClrT EmitLbl.p2ClrT1) v2 St) = _
              simp [clearStackStmt, Turing.TM2.stepAux, hst, hveq])
            (fun x xr St hst => by
              have hveq : { v2 with b := none } = v2 := by dsimp only [v2, v1]; cases v; simp_all
              change some (Turing.TM2.stepAux (clearStackStmt EmitStk.t (fun (u : EmitState) => u.b) (fun u o => { u with b := o }) EmitLbl.p2ClrT EmitLbl.p2ClrT1) v2 St) = _
              simp [clearStackStmt, Turing.TM2.stepAux, hst, hveq])
          rw [natToBitsLSB_length] at hclrT
          let S4 := Function.update S3 .t []
          have hclrT1 := clearStack_evals (emitProg spec) .t1 (fun u => u.b) (fun u o => { u with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p2ClrT1 .p3Start1 rfl
            (natToBitsLSB B 0) v2 S4 (by simp [v2, v1, hb]) (by simp [S4, S3])
          rw [natToBitsLSB_length] at hclrT1
          refine ⟨v2, 1 + nu + (2 * B + 2) + ni + (B + 1) + (B + 1), by nlinarith,
            by simp [v2, v1, hb], by simp [v2, v1, hts], rfl, rfl, rfl, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _ (emit_step1 h0) hu) hcp) hinc) hclrT) hclrT1]
          congr 2; funext k; cases k <;>
            simp [S4, S3, S2, S1, tokU, hnlt, Function.update, hSt1, encodeCNF, List.range_one]
      | succ rem' =>
          have hilt : i + 1 < 2 ^ B := by omega
          simp only [hilt, not_true_eq_false, decide_false, ↓reduceIte, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v2 : EmitState := { v1 with carry := false }
          let S3 := Function.update S2 .t1 (natToBitsLSB B (i + 1))
          let v3 : EmitState := { v2 with tid := .ctrlT, ret := .afterCtrlT }
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p2ClrT, v2, S3⟩ =
              some ⟨some .loadTmpl, v3, S3⟩ := rfl
          rcases emit_runTmpl_evals spec B hB .ctrlT .afterCtrlT (natToBitsLSB B i) (natToBitsLSB B (i + 1)) [] []
            (by simp) (by simp) (by simp) (by simp) v3 S3 (by simp [v3, v2, v1, hts]) (by simp [v3, v2, v1, hb])
            rfl rfl (by simp [S3, S2, S1, hZB]) (by simp [S3, S2, S1, hT]) (by simp [S3, S2, S1, hTmpl])
            (by simp [S3, S2, S1, hSt]) (by simp [S3]) (by simp [S3, S2, S1, hSj]) (by simp [S3, S2, S1, hSj1])
            with ⟨nt, hnt, ht⟩
          have htt_eq : evalProgTmpl B (natToBitsLSB B i) (natToBitsLSB B (i + 1)) [] [] spec.ctrlTransTmpl =
              evalProgTmpl B (natToBitsLSB B i) (natToBitsLSB B (i + 1))
                (List.replicate B false) (List.replicate B false) spec.ctrlTransTmpl := by
            simp only [evalProgTmpl, List.map_inj_left]; intro ct hct
            simp only [evalClauseTmpl, List.map_inj_left]; intro lt hlt
            simp only [TableauSpec.ctrlTransTmpl, List.mem_flatMap, List.mem_map, List.mem_filter] at hct
            rcases hct with ⟨c₁, _, c₂, _, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            have hok : lt.pos = .none := by rcases hlt with rfl | rfl <;> simp [TableauSpec.ctrlLitT]
            cases lt with | mk tm ps pol =>
              simp only at hok; subst hok; simp [evalLitTmpl, litTmplRawBits, selPosBits]
          dsimp only [tmplOf] at ht; rw [htt_eq] at ht
          let tokT := encodeCNF (evalProgTmpl B (natToBitsLSB B i) (natToBitsLSB B (i + 1))
            (List.replicate B false) (List.replicate B false) spec.ctrlTransTmpl)
          let S4 := Function.update S3 .outRev (tokT.reverse ++ S3 .outRev)
          have hmv := emit_moveBool_evals spec .t1 .t .p2MoveT1 .p2MoveT2 .p2MoveT3 .p2Loop
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B (i + 1)) (natToBitsLSB B i) v3 S4
            (by simp [v3, v2, v1, hb]) (by simp [S4, S3]) (by simp [S4, S3, S2, S1, hSt])
            (by simp [S4, S3, S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) (by simp [emitProg])
          rw [natToBitsLSB_length, natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hmv
          let S5 := Function.update (Function.update S4 .t1 []) .t (natToBitsLSB B (i + 1))
          rcases ih (i + 1) v3 S5 (by omega) (by omega) (by simp [v3, v2, v1, hb]) (by simp [v3, v2, v1, hts])
            (by simp [S5, S4, S3, S2, S1, hZB]) (by simp [S5]) (by simp [S5])
            (by simp [S5, S4, S3, S2, S1, hSj]) (by simp [S5, S4, S3, S2, S1, hSj1])
            (by simp [S5, S4, S3, S2, S1, hT]) (by simp [S5, S4, S3, S2, S1, hTmpl])
            with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hrest⟩
          refine ⟨v', 1 + nu + (2 * B + 2) + ni + 1 + nt + (B + 2 * B + 3) + nrest, by nlinarith,
            hb', hts', hu', hpt', htok', ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
              (emit_step1 h0) hu) hcp) hinc) (emit_step1 hbr)) ht) hmv) hrest]
          congr 2; funext k; cases k <;>
            simp [S5, S4, S3, S2, S1, tokU, tokT, hilt, Function.update, hSt1, encodeCNF,
              List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
              List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma emit_phase3_inner_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) (ti : ℕ) :
    ∀ (rem j : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      1 ≤ rem → j + rem = 2 ^ B → ti < 2 ^ B →
      v.b = none → v.ts = none →
      S .zB = List.replicate B false → S .t = natToBitsLSB B ti → S .t1 = [] →
      S .j = natToBitsLSB B j → S .j1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ rem * (maxTmplLen spec * (2 * B + 4) + 2 * B + 6) + 3 * B + 5 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        v'.carry = decide (¬ (ti + 1 < 2 ^ B)) ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p3Inner, v, S⟩) =
          some ⟨some .p3Next, v',
            Function.update (Function.update (Function.update S .j [])
              .t (natToBitsLSB B (if ti + 1 < 2 ^ B then ti + 1 else 0)))
              .outRev
              ((encodeCNF ((List.range rem).flatMap (fun k =>
                evalProgTmpl B (natToBitsLSB B ti) (List.replicate B false)
                  (natToBitsLSB B (j + k)) (List.replicate B false) spec.cellUniqTmpl))).reverse ++
                S .outRev)⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
      intro j v S _ hsum hti hb hts hZB hSt hSt1 hSj hSj1 hT hTmpl
      let v1 : EmitState := { v with tid := .cellU, ret := .afterCellU }
      have h0 : Turing.TM2.step (emitProg spec) ⟨some .p3Inner, v, S⟩ =
          some ⟨some .loadTmpl, v1, S⟩ := rfl
      rcases emit_runTmpl_evals spec B hB .cellU .afterCellU (natToBitsLSB B ti) [] (natToBitsLSB B j) []
        (by simp) (by simp) (by simp) (by simp) v1 S (by simp [v1, hts]) (by simp [v1, hb])
        rfl rfl hZB hT hTmpl hSt hSt1 hSj hSj1 with ⟨nu, hnu, hu⟩
      have hcu_eq : evalProgTmpl B (natToBitsLSB B ti) [] (natToBitsLSB B j) [] spec.cellUniqTmpl =
          evalProgTmpl B (natToBitsLSB B ti) (List.replicate B false)
            (natToBitsLSB B j) (List.replicate B false) spec.cellUniqTmpl := by
        simp only [evalProgTmpl, List.map_inj_left]; intro ct hct
        simp only [evalClauseTmpl, List.map_inj_left]; intro lt hlt
        simp only [TableauSpec.cellUniqTmpl, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_filter] at hct
        have hok : lt.time = .t ∧ lt.pos = .j := by
          rcases hct with ⟨k, _, rfl | ⟨a₁, _, a₂, _, rfl⟩⟩
          · rcases List.mem_map.mp hlt with ⟨a, _, rfl⟩; simp [TableauSpec.cellLitT]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl <;> simp [TableauSpec.cellLitT]
        cases lt with | mk tm ps pol =>
          simp only at hok; rcases hok with ⟨rfl, rfl⟩; simp [evalLitTmpl, litTmplRawBits, selTimeBits, selPosBits]
      dsimp only [tmplOf] at hu; rw [hcu_eq] at hu
      let tokC := encodeCNF (evalProgTmpl B (natToBitsLSB B ti) (List.replicate B false)
        (natToBitsLSB B j) (List.replicate B false) spec.cellUniqTmpl)
      let S1 := Function.update S .outRev (tokC.reverse ++ S .outRev)
      rcases emit_incNat_evals spec .j .p3JInc .p3JIncR .p3TInc (by intro h; cases h)
        (Equiv.refl Bool) B j (by omega) v1 S1 (by simp [v1, hb])
        (by simp [S1, hSj]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg]) with ⟨nj, hnj, hincJ⟩
      cases rem with
      | zero =>
          have hnlt : ¬ (j + 1 < 2 ^ B) := by omega
          simp only [hnlt, not_false_eq_true, decide_true, ↓reduceIte] at hincJ
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hincJ
          let v2 : EmitState := { v1 with carry := true }
          let S2 := Function.update S1 .j (natToBitsLSB B 0)
          have hclrJ := emit_clearBranch_evals spec .p3TInc .p3TIncR .j (Equiv.refl Bool)
            v2 S2 (natToBitsLSB B 0) (by simp [S2])
            (fun St hst => by
              change some (Turing.TM2.stepAux (emitProg spec .p3TInc) v2 St) = _
              have hveq : { v2 with b := none } = v2 := by dsimp only [v2, v1]; cases v; simp_all
              simp [emitProg, Turing.TM2.stepAux, hst, hveq, v2])
            (fun x xr St hst => by
              change some (Turing.TM2.stepAux (emitProg spec .p3TInc) v2 St) = _
              have hveq : { v2 with b := none } = v2 := by dsimp only [v2, v1]; cases v; simp_all
              simp [emitProg, Turing.TM2.stepAux, hst, hveq, v2])
          rw [natToBitsLSB_length] at hclrJ
          let S3 := Function.update S2 .j []
          rcases emit_incNat_evals spec .t .p3TIncR .p3TIncRes .p3Next (by intro h; cases h)
            (Equiv.refl Bool) B ti hti v2 S3 (by simp [v2, v1, hb])
            (by simp [S3, S2, S1, hSt]) (by simp [S3, S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) with ⟨nt, hnt, hincT⟩
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hincT
          let v' : EmitState := { v2 with carry := decide (¬ (ti + 1 < 2 ^ B)) }
          refine ⟨v', 1 + nu + nj + (B + 1) + nt, by nlinarith, by simp [v', v2, v1, hb],
            by simp [v', v2, v1, hts], rfl, rfl, rfl, rfl, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (emit_step1 h0) hu) hincJ) hclrJ) hincT]
          congr 2; funext k; cases k <;> simp [S3, S2, S1, tokC, Function.update, encodeCNF, List.range_one]
      | succ rem' =>
          have hilt : j + 1 < 2 ^ B := by omega
          simp only [hilt, not_true_eq_false, decide_false, ↓reduceIte, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hincJ
          let v2 : EmitState := { v1 with carry := false }
          let S2 := Function.update S1 .j (natToBitsLSB B (j + 1))
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p3TInc, v2, S2⟩ =
              some ⟨some .p3Inner, v2, S2⟩ := rfl
          rcases ih (j + 1) v2 S2 (by omega) (by omega) hti (by simp [v2, v1, hb]) (by simp [v2, v1, hts])
            (by simp [S2, S1, hZB]) (by simp [S2, S1, hSt]) (by simp [S2, S1, hSt1])
            (by simp [S2]) (by simp [S2, S1, hSj1]) (by simp [S2, S1, hT]) (by simp [S2, S1, hTmpl])
            with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hcarry', hrest⟩
          refine ⟨v', 1 + nu + nj + 1 + nrest, by nlinarith, hb', hts', hu', hpt', htok', hcarry', ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (emit_step1 h0) hu) hincJ) (emit_step1 hbr)) hrest]
          congr 2; funext k; cases k <;>
            simp [S2, S1, tokC, Function.update, encodeCNF,
              List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
              List.reverse_append, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma emit_phase3_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (rem ti : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      1 ≤ rem → ti + rem = 2 ^ B →
      v.b = none → v.ts = none →
      S .zB = List.replicate B false → S .t = natToBitsLSB B ti → S .t1 = [] →
      S .j = [] → S .j1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ rem * (2 ^ B * (maxTmplLen spec * (2 * B + 4) + 2 * B + 6) + 5 * B + 9) + B + 1 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p3Outer1, v, S⟩) =
          some ⟨some .p4Start1, v',
            Function.update (Function.update S .t [])
              .outRev
              ((encodeCNF ((List.range rem).flatMap (fun kt =>
                (List.range (2 ^ B)).flatMap (fun kj =>
                  evalProgTmpl B (natToBitsLSB B (ti + kt)) (List.replicate B false)
                    (natToBitsLSB B kj) (List.replicate B false) spec.cellUniqTmpl)))).reverse ++
                S .outRev)⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
      intro ti v S _ hsum hb hts hZB hSt hSt1 hSj hSj1 hT hTmpl
      have hcp := emit_copyBool_evals spec .zB .j .p3Outer1 .p3Outer2 .p3Inner
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B 0) v S hb
        (by rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id, natToBitsLSB_zero]; exact hZB) hSj hT rfl rfl
      rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcp
      let S1 := Function.update S .j (natToBitsLSB B 0)
      rcases emit_phase3_inner_evals spec B hB ti (2 ^ B) 0 v S1
        Nat.one_le_two_pow (by omega) (by omega) hb hts
        (by simp [S1, hZB]) (by simp [S1, hSt]) (by simp [S1, hSt1])
        (by simp [S1]) (by simp [S1, hSj1]) (by simp [S1, hT]) (by simp [S1, hTmpl])
        with ⟨v1, nin, hnin, hb1, hts1, hu1, hpt1, htok1, hcarry1, hin⟩
      let tokRow := encodeCNF ((List.range (2 ^ B)).flatMap (fun kj =>
        evalProgTmpl B (natToBitsLSB B ti) (List.replicate B false)
          (natToBitsLSB B kj) (List.replicate B false) spec.cellUniqTmpl))
      let S2 := Function.update (Function.update (Function.update S1 .j [])
        .t (natToBitsLSB B (if ti + 1 < 2 ^ B then ti + 1 else 0)))
        .outRev (tokRow.reverse ++ S1 .outRev)
      have hin' : (flip bind (Turing.TM2.step (emitProg spec)))^[nin]
          (some ⟨some .p3Inner, v, S1⟩) = some ⟨some .p3Next, v1, S2⟩ := by
        simpa [S2, tokRow] using hin
      cases rem with
      | zero =>
          have hnlt : ¬ (ti + 1 < 2 ^ B) := by omega
          have hcT : v1.carry = true := by simp [hcarry1, hnlt]
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p3Next, v1, S2⟩ =
              some ⟨some .p3ClrT, v1, S2⟩ := by
            change some (Turing.TM2.stepAux (emitProg spec .p3Next) v1 S2) = _
            simp [emitProg, Turing.TM2.stepAux, hcT]
          have hclr := clearStack_evals (emitProg spec) .t (fun u => u.b) (fun u o => { u with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p3ClrT .p4Start1 rfl
            (natToBitsLSB B 0) v1 S2 hb1 (by simp [S2, hnlt])
          rw [natToBitsLSB_length] at hclr
          refine ⟨v1, (2 * B + 2) + nin + 1 + (B + 1), by nlinarith, hb1, hts1, hu1, hpt1, htok1, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ hcp hin') (emit_step1 hbr)) hclr]
          congr 2; funext k; cases k <;>
            simp [S2, S1, tokRow, Function.update, hSj, List.range_one]
      | succ rem' =>
          have hilt : ti + 1 < 2 ^ B := by omega
          have hcF : v1.carry = false := by simp [hcarry1, hilt]
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p3Next, v1, S2⟩ =
              some ⟨some .p3Outer1, v1, S2⟩ := by
            change some (Turing.TM2.stepAux (emitProg spec .p3Next) v1 S2) = _
            simp [emitProg, Turing.TM2.stepAux, hcF]
          rcases ih (ti + 1) v1 S2 (by omega) (by omega) hb1 hts1
            (by simp [S2, S1, hZB]) (by simp [S2, hilt]) (by simp [S2, S1, hSt1])
            (by simp [S2]) (by simp [S2, S1, hSj1]) (by simp [S2, S1, hT]) (by simp [S2, S1, hTmpl])
            with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hrest⟩
          refine ⟨v', (2 * B + 2) + nin + 1 + nrest, by nlinarith, hb', hts',
            hu'.trans hu1, hpt'.trans hpt1, htok'.trans htok1, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ hcp hin') (emit_step1 hbr)) hrest]
          congr 2; funext k; cases k <;>
            simp [S2, S1, tokRow, Function.update, hSj, encodeCNF,
              List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
              List.reverse_append, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma emit_phase4_inner_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) (ti : ℕ)
    (_hti1 : ti + 1 < 2 ^ B) :
    ∀ (rem j : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      1 ≤ rem → j + rem = 2 ^ B →
      v.b = none → v.ts = none →
      S .zB = List.replicate B false →
      S .t = natToBitsLSB B ti → S .t1 = natToBitsLSB B (ti + 1) →
      S .j = natToBitsLSB B j → S .j1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ rem * (maxTmplLen spec * (2 * B + 4) + 8 * B + 14) + 2 * B + 2 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p4JCopy1, v, S⟩) =
          some ⟨some .p4TMove1, v',
            Function.update (Function.update S .j [])
              .outRev
              ((encodeCNF ((List.range (rem - 1)).flatMap (fun k =>
                evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
                  (natToBitsLSB B (j + k)) (natToBitsLSB B (j + k + 1)) spec.stackStepTmpl) ++
                evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
                  (natToBitsLSB B (2 ^ B - 1)) (List.replicate B false) spec.stackLastTmpl)).reverse ++
                S .outRev)⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
      intro j v S _ hsum hb hts hZB hSt hSt1 hSj hSj1 hT hTmpl
      have hcp := emit_copyBool_evals spec .j .j1 .p4JCopy1 .p4JCopy2 .p4J1Inc
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B j) v S hb (by simpa using hSj) hSj1 hT rfl rfl
      rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcp
      let S1 := Function.update S .j1 (natToBitsLSB B j)
      rcases emit_incNat_evals spec .j1 .p4J1Inc .p4J1IncR .p4JRun (by intro h; cases h)
        (Equiv.refl Bool) B j (by omega) v S1 hb (by simp [S1]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg])
        with ⟨ni, hni, hinc⟩
      cases rem with
      | zero =>
          have hj_eq : j = 2 ^ B - 1 := by omega
          have hnlt : ¬ (j + 1 < 2 ^ B) := by omega
          simp only [hnlt, not_false_eq_true, decide_true, ↓reduceIte] at hinc
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v1 : EmitState := { v with carry := true }
          let S2 := Function.update S1 .j1 (natToBitsLSB B 0)
          let v2 : EmitState := { v1 with tid := .stkL, ret := .afterStkL }
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p4JRun, v1, S2⟩ =
              some ⟨some .loadTmpl, v2, S2⟩ := rfl
          rcases emit_runTmpl_evals spec B hB .stkL .afterStkL
            (natToBitsLSB B ti) (natToBitsLSB B (ti + 1)) (natToBitsLSB B j) (natToBitsLSB B 0)
            (by simp) (by simp) (by simp) (by simp) v2 S2 (by simp [v2, v1, hts]) (by simp [v2, v1, hb])
            rfl rfl (by simp [S2, S1, hZB]) (by simp [S2, S1, hT]) (by simp [S2, S1, hTmpl])
            (by simp [S2, S1, hSt]) (by simp [S2, S1, hSt1]) (by simp [S2, S1, hSj]) (by simp [S2])
            with ⟨nl, hnl, hl⟩
          have hsl_eq : evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
                (natToBitsLSB B j) (natToBitsLSB B 0) spec.stackLastTmpl =
              evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
                (natToBitsLSB B (2 ^ B - 1)) (List.replicate B false) spec.stackLastTmpl := by
            rw [hj_eq, natToBitsLSB_zero]
          dsimp only [tmplOf] at hl; rw [hsl_eq] at hl
          let tokL := encodeCNF (evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
            (natToBitsLSB B (2 ^ B - 1)) (List.replicate B false) spec.stackLastTmpl)
          let S3 := Function.update S2 .outRev (tokL.reverse ++ S2 .outRev)
          have hcj := clearStack_evals (emitProg spec) .j (fun u => u.b) (fun u o => { u with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p4JClrJ .p4JClrJ1 rfl
            (natToBitsLSB B j) v2 S3 (by simp [v2, v1, hb]) (by simp [S3, S2, S1, hSj])
          rw [natToBitsLSB_length] at hcj
          let S4 := Function.update S3 .j []
          have hcj1 := clearStack_evals (emitProg spec) .j1 (fun u => u.b) (fun u o => { u with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p4JClrJ1 .p4TMove1 rfl
            (natToBitsLSB B 0) v2 S4 (by simp [v2, v1, hb]) (by simp [S4, S3, S2])
          rw [natToBitsLSB_length] at hcj1
          refine ⟨v2, (2 * B + 2) + ni + 1 + nl + (B + 1) + (B + 1), by nlinarith,
            by simp [v2, v1, hb], by simp [v2, v1, hts], rfl, rfl, rfl, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _ hcp hinc) (emit_step1 hbr)) hl) hcj) hcj1]
          congr 2; funext k; cases k <;> simp [S4, S3, S2, S1, tokL, Function.update, hSj1]
      | succ rem' =>
          have hjlt : j + 1 < 2 ^ B := by omega
          simp only [hjlt, not_true_eq_false, decide_false, ↓reduceIte] at hinc
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v1 : EmitState := { v with carry := false }
          let S2 := Function.update S1 .j1 (natToBitsLSB B (j + 1))
          let v2 : EmitState := { v1 with tid := .stkS, ret := .afterStkS }
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p4JRun, v1, S2⟩ =
              some ⟨some .loadTmpl, v2, S2⟩ := rfl
          rcases emit_runTmpl_evals spec B hB .stkS .afterStkS
            (natToBitsLSB B ti) (natToBitsLSB B (ti + 1)) (natToBitsLSB B j) (natToBitsLSB B (j + 1))
            (by simp) (by simp) (by simp) (by simp) v2 S2 (by simp [v2, v1, hts]) (by simp [v2, v1, hb])
            rfl rfl (by simp [S2, S1, hZB]) (by simp [S2, S1, hT]) (by simp [S2, S1, hTmpl])
            (by simp [S2, S1, hSt]) (by simp [S2, S1, hSt1]) (by simp [S2, S1, hSj]) (by simp [S2])
            with ⟨ns, hns, hs⟩
          let tokS := encodeCNF (evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
            (natToBitsLSB B j) (natToBitsLSB B (j + 1)) spec.stackStepTmpl)
          let S3 := Function.update S2 .outRev (tokS.reverse ++ S2 .outRev)
          have hmv := emit_moveBool_evals spec .j1 .j .p4JMove1 .p4JMove2 .p4JMove3 .p4JCopy1
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B (j + 1)) (natToBitsLSB B j) v2 S3
            (by simp [v2, v1, hb]) (by simp [S3, S2]) (by simp [S3, S2, S1, hSj])
            (by simp [S3, S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) (by simp [emitProg])
          rw [natToBitsLSB_length, natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hmv
          let S4 := Function.update (Function.update S3 .j1 []) .j (natToBitsLSB B (j + 1))
          rcases ih (j + 1) v2 S4 (by omega) (by omega) (by simp [v2, v1, hb]) (by simp [v2, v1, hts])
            (by simp [S4, S3, S2, S1, hZB]) (by simp [S4, S3, S2, S1, hSt]) (by simp [S4, S3, S2, S1, hSt1])
            (by simp [S4]) (by simp [S4]) (by simp [S4, S3, S2, S1, hT]) (by simp [S4, S3, S2, S1, hTmpl])
            with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hrest⟩
          refine ⟨v', (2 * B + 2) + ni + 1 + ns + (B + 2 * B + 3 + nrest), by nlinarith,
            hb', hts', hu', hpt', htok', ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ hcp hinc) (emit_step1 hbr)) hs) (iterate_step_trans _ hmv hrest)]
          congr 2; funext k; cases k <;>
            simp [S4, S3, S2, S1, tokS, Function.update, hSj1, encodeCNF,
              List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
              List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma emit_phase4_evals (spec : TableauSpec) (B : ℕ) (hB : 1 ≤ B) :
    ∀ (rem ti : ℕ) (v : EmitState) (S : ∀ k, List (emitΓ k)),
      1 ≤ rem → ti + rem = 2 ^ B →
      v.b = none → v.ts = none →
      S .zB = List.replicate B false → S .t = natToBitsLSB B ti → S .t1 = [] →
      S .j = [] → S .j1 = [] → S .tmp = [] → S .tmpl = [] →
      ∃ (v' : EmitState) (n : ℕ),
        n ≤ rem * (2 ^ B * (maxTmplLen spec * (2 * B + 4) + 8 * B + 14) +
            maxTmplLen spec * (2 * B + 4) + 12 * B + 22) + 2 * B + 4 ∧
        v'.b = none ∧ v'.ts = none ∧ v'.u = v.u ∧ v'.pt = v.pt ∧ v'.tok = v.tok ∧
        (flip bind (Turing.TM2.step (emitProg spec)))^[n] (some ⟨some .p4OuterCopy1, v, S⟩) =
          some ⟨some .p5ClrZB, v',
            Function.update (Function.update S .t [])
              .outRev
              ((encodeCNF ((List.range (rem - 1)).flatMap (fun kt =>
                evalProgTmpl B (natToBitsLSB B (ti + kt)) (natToBitsLSB B (ti + kt + 1))
                  (List.replicate B false) (List.replicate B false) spec.stackZeroTmpl ++
                (List.range (2 ^ B - 1)).flatMap (fun kj =>
                  evalProgTmpl B (natToBitsLSB B (ti + kt)) (natToBitsLSB B (ti + kt + 1))
                    (natToBitsLSB B kj) (natToBitsLSB B (kj + 1)) spec.stackStepTmpl) ++
                evalProgTmpl B (natToBitsLSB B (ti + kt)) (natToBitsLSB B (ti + kt + 1))
                  (natToBitsLSB B (2 ^ B - 1)) (List.replicate B false) spec.stackLastTmpl))).reverse ++
                S .outRev)⟩ := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem ih =>
      intro ti v S _ hsum hb hts hZB hSt hSt1 hSj hSj1 hT hTmpl
      have hcp := emit_copyBool_evals spec .t .t1 .p4OuterCopy1 .p4OuterCopy2 .p4T1Inc
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B ti) v S hb (by simpa using hSt) hSt1 hT rfl rfl
      rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcp
      let S1 := Function.update S .t1 (natToBitsLSB B ti)
      rcases emit_incNat_evals spec .t1 .p4T1Inc .p4T1IncR .p4ClrT (by intro h; cases h)
        (Equiv.refl Bool) B ti (by omega) v S1 hb (by simp [S1]) (by simp [S1, hT]) (by simp [emitProg]) (by simp [emitProg])
        with ⟨ni, hni, hinc⟩
      cases rem with
      | zero =>
          have hnlt : ¬ (ti + 1 < 2 ^ B) := by omega
          simp only [hnlt, not_false_eq_true, decide_true, ↓reduceIte] at hinc
          simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v1 : EmitState := { v with carry := true }
          let S2 := Function.update S1 .t1 (natToBitsLSB B 0)
          have hclrT := emit_clearBranch_evals spec .p4ClrT .p4ClrT1 .t (Equiv.refl Bool)
            v1 S2 (natToBitsLSB B ti) (by simp [S2, S1, hSt])
            (fun St hst => by
              change some (Turing.TM2.stepAux (emitProg spec .p4ClrT) v1 St) = _
              have hveq : { v1 with b := none } = v1 := by dsimp only [v1]; cases v; simp_all
              change some (Turing.TM2.stepAux (clearStackStmt EmitStk.t (fun (u : EmitState) => u.b) (fun u o => { u with b := o }) EmitLbl.p4ClrT EmitLbl.p4ClrT1) v1 St) = _
              simp [clearStackStmt, Turing.TM2.stepAux, hst, hveq])
            (fun x xr St hst => by
              have hveq : { v1 with b := none } = v1 := by dsimp only [v1]; cases v; simp_all
              change some (Turing.TM2.stepAux (clearStackStmt EmitStk.t (fun (u : EmitState) => u.b) (fun u o => { u with b := o }) EmitLbl.p4ClrT EmitLbl.p4ClrT1) v1 St) = _
              simp [clearStackStmt, Turing.TM2.stepAux, hst, hveq])
          rw [natToBitsLSB_length] at hclrT
          let S3 := Function.update S2 .t []
          have hclrT1 := clearStack_evals (emitProg spec) .t1 (fun u => u.b) (fun u o => { u with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p4ClrT1 .p5ClrZB rfl
            (natToBitsLSB B 0) v1 S3 (by simp [v1, hb]) (by simp [S3, S2])
          rw [natToBitsLSB_length] at hclrT1
          refine ⟨v1, (2 * B + 2) + ni + (B + 1) + (B + 1), by simp only [Nat.zero_add, Nat.one_mul]; omega,
            by simp [v1, hb], by simp [v1, hts], rfl, rfl, rfl, ?_⟩
          rw [iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ hcp hinc) hclrT) hclrT1]
          congr 2; funext k; cases k <;> simp [S3, S2, S1, Function.update, hSt1, encodeCNF]
      | succ rem' =>
          have hilt : ti + 1 < 2 ^ B := by omega
          simp only [hilt, not_true_eq_false, decide_false, ↓reduceIte, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hinc
          let v1 : EmitState := { v with carry := false }
          let S2 := Function.update S1 .t1 (natToBitsLSB B (ti + 1))
          let v2 : EmitState := { v1 with tid := .stk0, ret := .afterStk0 }
          have hbr : Turing.TM2.step (emitProg spec) ⟨some .p4ClrT, v1, S2⟩ =
              some ⟨some .loadTmpl, v2, S2⟩ := rfl
          rcases emit_runTmpl_evals spec B hB .stk0 .afterStk0
            (natToBitsLSB B ti) (natToBitsLSB B (ti + 1)) [] []
            (by simp) (by simp) (by simp) (by simp) v2 S2 (by simp [v2, v1, hts]) (by simp [v2, v1, hb])
            rfl rfl (by simp [S2, S1, hZB]) (by simp [S2, S1, hT]) (by simp [S2, S1, hTmpl])
            (by simp [S2, S1, hSt]) (by simp [S2]) (by simp [S2, S1, hSj]) (by simp [S2, S1, hSj1])
            with ⟨n0, hn0, hs0⟩
          have hs0_eq : evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1)) [] [] spec.stackZeroTmpl =
              evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
                (List.replicate B false) (List.replicate B false) spec.stackZeroTmpl := by
            simp only [evalProgTmpl, List.map_inj_left]; intro ct hct
            simp only [evalClauseTmpl, List.map_inj_left]; intro lt hlt
            simp only [TableauSpec.stackZeroTmpl, List.mem_flatMap] at hct
            rcases hct with ⟨c, _, k, _, hmem⟩
            cases hop : microStepOp spec.tm c k with
            | noop => rw [hop] at hmem; simp at hmem
            | pop => rw [hop] at hmem; simp at hmem
            | push b =>
                rw [hop] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                subst hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
                rcases hlt with rfl | rfl <;>
                  simp [TableauSpec.ctrlLitT, TableauSpec.cellLitT, evalLitTmpl, litTmplRawBits, selTimeBits, selPosBits]
          dsimp only [tmplOf] at hs0; rw [hs0_eq] at hs0
          let tok0 := encodeCNF (evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
            (List.replicate B false) (List.replicate B false) spec.stackZeroTmpl)
          let S3 := Function.update S2 .outRev (tok0.reverse ++ S2 .outRev)
          have hcpJ := emit_copyBool_evals spec .zB .j .p4JStart1 .p4JStart2 .p4JCopy1
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B 0) v2 S3 (by simp [v2, v1, hb])
            (by rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id, natToBitsLSB_zero]; simp [S3, S2, S1, hZB])
            (by simp [S3, S2, S1, hSj]) (by simp [S3, S2, S1, hT]) rfl rfl
          rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcpJ
          let S4 := Function.update S3 .j (natToBitsLSB B 0)
          rcases emit_phase4_inner_evals spec B hB ti hilt (2 ^ B) 0 v2 S4
            Nat.one_le_two_pow (by omega) (by simp [v2, v1, hb]) (by simp [v2, v1, hts])
            (by simp [S4, S3, S2, S1, hZB]) (by simp [S4, S3, S2, S1, hSt]) (by simp [S4, S3, S2])
            (by simp [S4]) (by simp [S4, S3, S2, S1, hSj1]) (by simp [S4, S3, S2, S1, hT])
            (by simp [S4, S3, S2, S1, hTmpl])
            with ⟨v3, nin, hnin, hb3, hts3, hu3, hpt3, htok3, hin⟩
          let tokRow := encodeCNF ((List.range (2 ^ B - 1)).flatMap (fun kj =>
            evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
              (natToBitsLSB B kj) (natToBitsLSB B (kj + 1)) spec.stackStepTmpl) ++
            evalProgTmpl B (natToBitsLSB B ti) (natToBitsLSB B (ti + 1))
              (natToBitsLSB B (2 ^ B - 1)) (List.replicate B false) spec.stackLastTmpl)
          let S5 := Function.update (Function.update S4 .j []) .outRev (tokRow.reverse ++ S4 .outRev)
          have hmv := emit_moveBool_evals spec .t1 .t .p4TMove1 .p4TMove2 .p4TMove3 .p4OuterCopy1
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B (ti + 1)) (natToBitsLSB B ti) v3 S5
            hb3 (by simp [S5, S4, S3, S2]) (by simp [S5, S4, S3, S2, S1, hSt])
            (by simp [S5, S4, S3, S2, S1, hT]) (by simp [emitProg]) (by simp [emitProg]) (by simp [emitProg])
          rw [natToBitsLSB_length, natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hmv
          let S6 := Function.update (Function.update S5 .t1 []) .t (natToBitsLSB B (ti + 1))
          rcases ih (ti + 1) v3 S6 (by omega) (by omega) hb3 hts3
            (by simp [S6, S5, S4, S3, S2, S1, hZB]) (by simp [S6]) (by simp [S6])
            (by simp [S6, S5, S4]) (by simp [S6, S5, S4, S3, S2, S1, hSj1])
            (by simp [S6, S5, S4, S3, S2, S1, hT]) (by simp [S6, S5, S4, S3, S2, S1, hTmpl])
            with ⟨v', nrest, hnrest, hb', hts', hu', hpt', htok', hrest⟩
          refine ⟨v', (2 * B + 2) + ni + 1 + n0 + (2 * B + 2) + nin + (B + 2 * B + 3) + nrest,
            by nlinarith, hb', hts', hu'.trans (hu3.trans rfl), hpt'.trans (hpt3.trans rfl),
            htok'.trans (htok3.trans rfl), ?_⟩
          have s1 := iterate_step_trans _ hcp hinc
          have s2 := iterate_step_trans _ s1 (emit_step1 hbr)
          have s3 := iterate_step_trans _ s2 hs0
          have s4 := iterate_step_trans _ s3 hcpJ
          have s5 := iterate_step_trans _ s4 hin
          simp only [Nat.zero_add] at s5
          have s6 := iterate_step_trans _ s5 hmv
          have s7 := iterate_step_trans _ s6 hrest
          rw [s7]
          refine congrArg (fun (st : ∀ k, List (emitΓ k)) => some (Turing.TM2.Cfg.mk (some EmitLbl.p5ClrZB) v' st)) ?_
          funext k
          cases k with
          | outRev =>
              simp only [S6, S5, S4, S3, S2, S1, Function.update_self,
                Function.update_of_ne (by decide : EmitStk.outRev ≠ EmitStk.t),
                Function.update_of_ne (by decide : EmitStk.outRev ≠ EmitStk.t1),
                Function.update_of_ne (by decide : EmitStk.outRev ≠ EmitStk.j)]
              have hrem : rem' + 1 + 1 - 1 = rem' + 1 := by omega
              have hrem' : rem' + 1 - 1 = rem' := by omega
              rw [hrem, hrem', List.range_succ_eq_map, List.flatMap_cons]
              simp only [tok0, tokRow,
                show ∀ a b : CNF, encodeCNF (a ++ b) = encodeCNF a ++ encodeCNF b from
                  fun a b => by simp [encodeCNF, List.flatMap_append],
                List.flatMap_map, List.reverse_append, List.append_assoc,
                Nat.succ_eq_add_one, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          | t | t1 | j => simp [S6, S5, S4, S3, S2, S1, Function.update, hSt1, hSj]
          | inp | xRev | x | p | zB | j1 | tmp | tmpl | out =>
              simp [S6, S5, S4, S3, S2, S1, Function.update]

/-! ### Stage 2 polynomial-time machine `emitTableauTM2` -/

private lemma two_pow_encodeNat_le (n : ℕ) : 2 ^ (encodeNat n).length ≤ 2 * n + 1 := by
  have hpos : ∀ p : PosNum, 2 ^ (encodePosNum p).length ≤ 2 * (p : ℕ) := by
    intro p; induction p with
    | one => simp [encodePosNum]
    | bit0 m ih =>
        simp only [encodePosNum, List.length_cons, Nat.pow_succ, PosNum.cast_bit0]; omega
    | bit1 m ih =>
        simp only [encodePosNum, List.length_cons, Nat.pow_succ, PosNum.cast_bit1]; omega
  change 2 ^ (encodeNum (n : Num)).length ≤ 2 * n + 1
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p =>
      have hn : n = (p : ℕ) := by
        have := congrArg (fun m : Num => (m : ℕ)) h
        simpa using this
      rw [hn]; exact (hpos p).trans (Nat.le_succ _)

private lemma succ_le_two_pow_encodeNat (n : ℕ) : n + 1 ≤ 2 ^ (encodeNat n).length := by
  have hpos : ∀ p : PosNum, (p : ℕ) < 2 ^ (encodePosNum p).length := by
    intro p; induction p with
    | one => simp [encodePosNum]
    | bit0 m ih =>
        simp only [encodePosNum, List.length_cons, Nat.pow_succ, PosNum.cast_bit0]; omega
    | bit1 m ih =>
        simp only [encodePosNum, List.length_cons, Nat.pow_succ, PosNum.cast_bit1]; omega
  change n + 1 ≤ 2 ^ (encodeNum (n : Num)).length
  cases h : (n : Num) with
  | zero =>
      have hn : n = 0 := by
        have := congrArg (fun m : Num => (m : ℕ)) h
        simpa using this
      rw [hn]; simp [encodeNum]
  | pos p =>
      have hn : n = (p : ℕ) := by
        have := congrArg (fun m : Num => (m : ℕ)) h
        simpa using this
      rw [hn]; exact Nat.succ_le_of_lt (hpos p)

private lemma tableauCNF_encode_len_le (spec : TableauSpec) (B P : ℕ) (x : List Bool)
    (_hB : 1 ≤ B) (hXP : x.length + P < 2 ^ B) :
    (encodeCNF (spec.tableauCNF B P x)).length ≤
      (4 * 2 ^ B * 2 ^ B + 4 * 2 ^ B) * (maxTmplLen spec * (B + 2)) := by
  set M := 2 ^ B
  set K := maxTmplLen spec * (B + 2)
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have hblen : ∀ n, (natToBitsLSB B n).length ≤ B := fun n => by simp
  have hzb : (List.replicate B false).length ≤ B := by simp
  have hflat : ∀ {β : Type} (xs : List β) (f : β → List CNFToken) (bound : ℕ),
      (∀ a ∈ xs, (f a).length ≤ bound) → (xs.flatMap f).length ≤ xs.length * bound := by
    intro β xs f bound hf; induction xs with
    | nil => simp
    | cons a rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have := hf a (by simp)
        have := ih (fun b hb => hf b (by simp [hb]))
        nlinarith
  have htmpl : ∀ tid t t1 j j1,
      t.length ≤ B → t1.length ≤ B → j.length ≤ B → j1.length ≤ B →
      (encodeCNF (evalProgTmpl B t t1 j j1 (tmplOf spec tid))).length ≤ K :=
    fun tid t t1 j j1 ht ht1 hj hj1 =>
      encodeCNF_evalProgTmpl_len_le spec B tid t t1 j j1 ht ht1 hj hj1
  have hp0 : (encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
      (List.replicate B false) (List.replicate B false) (spec.initCtrlTmpl ++ spec.acceptTmpl))).length ≤ K :=
    htmpl .init0 _ _ _ _ hzb hzb hzb hzb
  have hp1a : (encodeCNF ((x.zipIdx).flatMap (fun (b, i) =>
      evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (natToBitsLSB B i) (natToBitsLSB B (i + 1)) (spec.initXBitTmpl b)))).length ≤ x.length * K := by
    rw [show encodeCNF _ = (x.zipIdx).flatMap (fun (b, i) =>
        encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
          (natToBitsLSB B i) (natToBitsLSB B (i + 1)) (spec.initXBitTmpl b))) by
      simp [encodeCNF, List.flatMap_assoc]]
    refine (hflat x.zipIdx _ K fun ⟨b, i⟩ _ => ?_).trans (by simp)
    cases b
    · exact htmpl .initXF _ _ _ _ hzb hzb (hblen _) (hblen _)
    · exact htmpl .initXT _ _ _ _ hzb hzb (hblen _) (hblen _)
  have hp1b : (encodeCNF ((List.range P).flatMap (fun r =>
      evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (natToBitsLSB B (x.length + r)) (natToBitsLSB B (x.length + r + 1)) spec.initPMarkTmpl))).length ≤ P * K := by
    rw [show encodeCNF _ = (List.range P).flatMap (fun r =>
        encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
          (natToBitsLSB B (x.length + r)) (natToBitsLSB B (x.length + r + 1)) spec.initPMarkTmpl)) by
      simp [encodeCNF, List.flatMap_assoc]]
    refine (hflat _ _ K fun _ _ => htmpl .initP _ _ _ _ hzb hzb (hblen _) (hblen _)).trans (by simp)
  have hp1c : (encodeCNF ((List.range (M - (x.length + P))).flatMap (fun r =>
      evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (natToBitsLSB B (x.length + P + r)) (List.replicate B false) spec.initTailTmpl))).length ≤ M * K := by
    rw [show encodeCNF _ = (List.range (M - (x.length + P))).flatMap (fun r =>
        encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
          (natToBitsLSB B (x.length + P + r)) (List.replicate B false) spec.initTailTmpl)) by
      simp [encodeCNF, List.flatMap_assoc]]
    refine (hflat _ _ K fun _ _ => htmpl .initT _ _ _ _ hzb hzb (hblen _) hzb).trans ?_
    simp only [List.length_range]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hp2 : (encodeCNF ((List.range M).flatMap (fun t =>
      evalProgTmpl B (natToBitsLSB B t) (List.replicate B false)
        (List.replicate B false) (List.replicate B false) spec.ctrlUniqTmpl ++
      if t + 1 < M then evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
        (List.replicate B false) (List.replicate B false) spec.ctrlTransTmpl else []))).length ≤ M * (2 * K) := by
    rw [show encodeCNF _ = (List.range M).flatMap (fun t =>
        encodeCNF (evalProgTmpl B (natToBitsLSB B t) (List.replicate B false)
          (List.replicate B false) (List.replicate B false) spec.ctrlUniqTmpl) ++
        if t + 1 < M then encodeCNF (evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
          (List.replicate B false) (List.replicate B false) spec.ctrlTransTmpl) else []) by
      unfold encodeCNF; rw [List.flatMap_assoc]
      apply List.flatMap_congr; intro t _
      by_cases h : t + 1 < M <;> simp [h, List.flatMap_append]]
    refine (hflat _ _ (2 * K) fun t _ => ?_).trans (by simp)
    rw [List.length_append]
    have h1 := htmpl .ctrlU (natToBitsLSB B t) (List.replicate B false) (List.replicate B false) (List.replicate B false) (hblen _) hzb hzb hzb
    dsimp only [tmplOf] at h1
    by_cases hlt : t + 1 < M
    · simp only [hlt, ↓reduceIte]; have h2 := htmpl .ctrlT (natToBitsLSB B t) (natToBitsLSB B (t + 1)) (List.replicate B false) (List.replicate B false) (hblen _) (hblen _) hzb hzb; dsimp only [tmplOf] at h2; omega
    · simp only [hlt, ↓reduceIte, List.length_nil]; omega
  have hp3 : (encodeCNF ((List.range M).flatMap (fun t =>
      (List.range M).flatMap (fun j =>
        evalProgTmpl B (natToBitsLSB B t) (List.replicate B false)
          (natToBitsLSB B j) (List.replicate B false) spec.cellUniqTmpl)))).length ≤ M * (M * K) := by
    rw [show encodeCNF _ = (List.range M).flatMap (fun t =>
        (List.range M).flatMap (fun j =>
          encodeCNF (evalProgTmpl B (natToBitsLSB B t) (List.replicate B false)
            (natToBitsLSB B j) (List.replicate B false) spec.cellUniqTmpl))) by
      simp [encodeCNF, List.flatMap_assoc]]
    refine (hflat _ _ (M * K) fun t _ => ?_).trans (by simp)
    exact (hflat _ _ K fun _ _ => htmpl .cellU _ _ _ _ (hblen _) hzb (hblen _) hzb).trans (by simp)
  have hp4 : (encodeCNF ((List.range (M - 1)).flatMap (fun t =>
      evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
        (List.replicate B false) (List.replicate B false) spec.stackZeroTmpl ++
      (List.range (M - 1)).flatMap (fun j =>
        evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
          (natToBitsLSB B j) (natToBitsLSB B (j + 1)) spec.stackStepTmpl) ++
      evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
        (natToBitsLSB B (M - 1)) (List.replicate B false) spec.stackLastTmpl))).length ≤ M * ((M + 1) * K) := by
    rw [show encodeCNF _ = (List.range (M - 1)).flatMap (fun t =>
        encodeCNF (evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
          (List.replicate B false) (List.replicate B false) spec.stackZeroTmpl) ++
        (List.range (M - 1)).flatMap (fun j =>
          encodeCNF (evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
            (natToBitsLSB B j) (natToBitsLSB B (j + 1)) spec.stackStepTmpl)) ++
        encodeCNF (evalProgTmpl B (natToBitsLSB B t) (natToBitsLSB B (t + 1))
          (natToBitsLSB B (M - 1)) (List.replicate B false) spec.stackLastTmpl)) by
      simp [encodeCNF, List.flatMap_assoc, List.flatMap_append]]
    refine (hflat _ _ ((M + 1) * K) fun t _ => ?_).trans ?_
    · rw [List.length_append, List.length_append]
      have h0 := htmpl .stk0 (natToBitsLSB B t) (natToBitsLSB B (t + 1)) (List.replicate B false) (List.replicate B false) (hblen _) (hblen _) hzb hzb
      dsimp only [tmplOf] at h0
      have hs := hflat (List.range (M - 1)) _ K fun j _ => by
        have h := htmpl .stkS (natToBitsLSB B t) (natToBitsLSB B (t + 1)) (natToBitsLSB B j) (natToBitsLSB B (j + 1)) (hblen _) (hblen _) (hblen _) (hblen _)
        dsimp only [tmplOf] at h; exact h
      simp only [List.length_range] at hs
      have hl := htmpl .stkL (natToBitsLSB B t) (natToBitsLSB B (t + 1)) (natToBitsLSB B (M - 1)) (List.replicate B false) (hblen _) (hblen _) (hblen _) hzb
      dsimp only [tmplOf] at hl
      have hm1 : M - 1 + 2 = M + 1 := by omega
      nlinarith
    · simp only [List.length_range]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold TableauSpec.tableauCNF
  have henc_app : ∀ a b : CNF, (encodeCNF (a ++ b)).length = (encodeCNF a).length + (encodeCNF b).length :=
    fun a b => by simp [encodeCNF, List.flatMap_append]
  simp only [henc_app, show 2 ^ B = M from rfl]
  have hM2 : M ≤ M * M := by nlinarith
  have h1sum : x.length * K + P * K + (M - (x.length + P)) * K = M * K := by
    rw [← Nat.add_mul, ← Nat.add_mul, show x.length + P + (M - (x.length + P)) = M by omega]
  nlinarith

private lemma emit_total_bound (B P xl T n0 n1a n1b n1c n2 n3 n4 outLen inpLen : ℕ)
    (hB : 1 ≤ B) (hXP : xl + P < 2 ^ B) (hlinp : inpLen = xl + P + B)
    (hn0 : n0 ≤ T * (2 * B + 4) + 2)
    (hn1a : n1a ≤ xl * (T * (2 * B + 4) + 2 * B + 5) + 1)
    (hn1b : n1b ≤ P * (T * (2 * B + 4) + 8 * B + 14) + 1)
    (hn1c : n1c ≤ (2 ^ B - (xl + P)) * (T * (2 * B + 4) + 2 * B + 6) + B + 1)
    (hn2 : n2 ≤ 2 ^ B * (2 * T * (2 * B + 4) + 10 * B + 20) + 2 * B + 4)
    (hn3 : n3 ≤ 2 ^ B * (2 ^ B * (T * (2 * B + 4) + 2 * B + 6) + 5 * B + 9) + B + 1)
    (hn4 : n4 ≤ 2 ^ B * (2 ^ B * (T * (2 * B + 4) + 8 * B + 14) + T * (2 * B + 4) + 12 * B + 22) + 2 * B + 4)
    (hout : outLen ≤ (4 * 2 ^ B * 2 ^ B + 4 * 2 ^ B) * (T * (B + 2))) :
    inpLen + 1 + (xl + 1) + n0 + (2 * B + 2) + n1a + n1b + n1c +
      (2 * B + 2) + n2 + (2 * B + 2) + n3 + (2 * B + 2) + n4 + (B + 1) +
      (outLen + 1 + 1) ≤
      100 * (T + 4) * (2 ^ B) ^ 3 := by
  set M := 2 ^ B
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hBM : B ≤ M := (nat_lt_two_pow B).le
  have hB2M : B + 2 ≤ 2 * M := by
    have : ∀ k, 1 ≤ k → k + 2 ≤ 2 * 2 ^ k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
          cases k with
          | zero => decide
          | succ k => rw [Nat.pow_succ]; have := ih (by omega); omega
    exact this B hB
  have hM2 : M ≤ M ^ 2 := by simpa only [sq, mul_one] using Nat.mul_le_mul_left M hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by rw [pow_succ M 2]; exact Nat.le_mul_of_pos_right (M ^ 2) hM1
  have hM13 : M ≤ M ^ 3 := hM2.trans hM3
  have h2B4 : 2 * B + 4 ≤ 4 * M := by omega
  have hT2B4 : T * (2 * B + 4) ≤ 4 * T * M := by
    calc T * (2 * B + 4) ≤ T * (4 * M) := Nat.mul_le_mul_left T h2B4
      _ = 4 * T * M := by ring
  have h1a_in : T * (2 * B + 4) + 2 * B + 5 ≤ (4 * T + 5) * M := by
    calc T * (2 * B + 4) + 2 * B + 5 = T * (2 * B + 4) + (2 * B + 5) := Nat.add_assoc _ _ _
      _ ≤ 4 * T * M + 5 * M := Nat.add_le_add hT2B4 (by omega)
      _ = (4 * T + 5) * M := by ring
  have h1b_in : T * (2 * B + 4) + 8 * B + 14 ≤ (4 * T + 16) * M := by
    calc T * (2 * B + 4) + 8 * B + 14 = T * (2 * B + 4) + (8 * B + 14) := Nat.add_assoc _ _ _
      _ ≤ 4 * T * M + 16 * M := Nat.add_le_add hT2B4 (by omega)
      _ = (4 * T + 16) * M := by ring
  have h1c_in : T * (2 * B + 4) + 2 * B + 6 ≤ (4 * T + 6) * M := by
    calc T * (2 * B + 4) + 2 * B + 6 = T * (2 * B + 4) + (2 * B + 6) := Nat.add_assoc _ _ _
      _ ≤ 4 * T * M + 6 * M := Nat.add_le_add hT2B4 (by omega)
      _ = (4 * T + 6) * M := by ring
  have hn1a' : n1a ≤ (4 * T + 5) * M ^ 2 + M :=
    calc n1a ≤ xl * (T * (2 * B + 4) + 2 * B + 5) + 1 := hn1a
      _ ≤ M * ((4 * T + 5) * M) + M := Nat.add_le_add (Nat.mul_le_mul (by omega) h1a_in) hM1
      _ = (4 * T + 5) * M ^ 2 + M := by ring
  have hn1b' : n1b ≤ (4 * T + 16) * M ^ 2 + M :=
    calc n1b ≤ P * (T * (2 * B + 4) + 8 * B + 14) + 1 := hn1b
      _ ≤ M * ((4 * T + 16) * M) + M := Nat.add_le_add (Nat.mul_le_mul (by omega) h1b_in) hM1
      _ = (4 * T + 16) * M ^ 2 + M := by ring
  have hn1c' : n1c ≤ (4 * T + 6) * M ^ 2 + 2 * M :=
    calc n1c ≤ (M - (xl + P)) * (T * (2 * B + 4) + 2 * B + 6) + B + 1 := hn1c
      _ ≤ M * ((4 * T + 6) * M) + 2 * M := by
          have hmul := Nat.mul_le_mul (Nat.sub_le M (xl + P)) h1c_in; omega
      _ = (4 * T + 6) * M ^ 2 + 2 * M := by ring
  have h2_in : 2 * T * (2 * B + 4) + 10 * B + 20 ≤ (8 * T + 20) * M := by
    have h2T : 2 * T * (2 * B + 4) ≤ 8 * T * M := by
      calc 2 * T * (2 * B + 4) = 2 * (T * (2 * B + 4)) := by ring
        _ ≤ 2 * (4 * T * M) := Nat.mul_le_mul_left 2 hT2B4
        _ = 8 * T * M := by ring
    calc 2 * T * (2 * B + 4) + 10 * B + 20 = 2 * T * (2 * B + 4) + (10 * B + 20) := Nat.add_assoc _ _ _
      _ ≤ 8 * T * M + 20 * M := Nat.add_le_add h2T (by omega)
      _ = (8 * T + 20) * M := by ring
  have hn2' : n2 ≤ (8 * T + 20) * M ^ 2 + 4 * M :=
    calc n2 ≤ M * (2 * T * (2 * B + 4) + 10 * B + 20) + 2 * B + 4 := hn2
      _ ≤ M * ((8 * T + 20) * M) + 4 * M := by
          have hmul := Nat.mul_le_mul_left M h2_in; omega
      _ = (8 * T + 20) * M ^ 2 + 4 * M := by ring
  have h3_in : M * (T * (2 * B + 4) + 2 * B + 6) + 5 * B + 9 ≤ (4 * T + 16) * M ^ 2 :=
    calc M * (T * (2 * B + 4) + 2 * B + 6) + 5 * B + 9
        = M * (T * (2 * B + 4) + 2 * B + 6) + (5 * B + 9) := Nat.add_assoc _ _ _
      _ ≤ M * ((4 * T + 6) * M) + 10 * M ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left M h1c_in)
            ((show 5 * B + 9 ≤ 10 * M by omega).trans (Nat.mul_le_mul_left 10 hM2))
      _ = (4 * T + 16) * M ^ 2 := by ring
  have hn3' : n3 ≤ (4 * T + 16) * M ^ 3 + 2 * M :=
    calc n3 ≤ M * (M * (T * (2 * B + 4) + 2 * B + 6) + 5 * B + 9) + B + 1 := hn3
      _ ≤ M * ((4 * T + 16) * M ^ 2) + 2 * M := by
          have hmul := Nat.mul_le_mul_left M h3_in; omega
      _ = (4 * T + 16) * M ^ 3 + 2 * M := by ring
  have h4_in : M * (T * (2 * B + 4) + 8 * B + 14) + T * (2 * B + 4) + 12 * B + 22 ≤
      (8 * T + 40) * M ^ 2 :=
    calc M * (T * (2 * B + 4) + 8 * B + 14) + T * (2 * B + 4) + 12 * B + 22
        = (M * (T * (2 * B + 4) + 8 * B + 14) + T * (2 * B + 4)) + (12 * B + 22) :=
          Nat.add_assoc _ _ _
      _ ≤ (M * ((4 * T + 16) * M) + 4 * T * M ^ 2) + 24 * M ^ 2 :=
          Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left M h1b_in)
              (hT2B4.trans (Nat.mul_le_mul_left (4 * T) hM2)))
            ((show 12 * B + 22 ≤ 24 * M by omega).trans (Nat.mul_le_mul_left 24 hM2))
      _ = (8 * T + 40) * M ^ 2 := by ring
  have hn4' : n4 ≤ (8 * T + 40) * M ^ 3 + 4 * M :=
    calc n4 ≤ M * (M * (T * (2 * B + 4) + 8 * B + 14) + T * (2 * B + 4) + 12 * B + 22) +
            2 * B + 4 := hn4
      _ ≤ M * ((8 * T + 40) * M ^ 2) + 4 * M := by
          have hmul := Nat.mul_le_mul_left M h4_in; omega
      _ = (8 * T + 40) * M ^ 3 + 4 * M := by ring
  have hout' : outLen ≤ 16 * T * M ^ 3 := by
    have ha : 4 * M * M + 4 * M ≤ 8 * M ^ 2 :=
      calc 4 * M * M + 4 * M = 4 * M ^ 2 + 4 * M := by ring
        _ ≤ 4 * M ^ 2 + 4 * M ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hM2) _
        _ = 8 * M ^ 2 := by ring
    have hb : T * (B + 2) ≤ 2 * T * M :=
      calc T * (B + 2) ≤ T * (2 * M) := Nat.mul_le_mul_left T hB2M
        _ = 2 * T * M := by ring
    calc outLen ≤ (4 * M * M + 4 * M) * (T * (B + 2)) := hout
      _ ≤ (8 * M ^ 2) * (2 * T * M) := Nat.mul_le_mul ha hb
      _ = 16 * T * M ^ 3 := by ring
  have hhead : inpLen + 1 + (xl + 1) + n0 + (2 * B + 2) + (2 * B + 2) +
      (2 * B + 2) + (2 * B + 2) + (B + 1) + 2 ≤ 4 * T * M ^ 3 + 26 * M ^ 3 := by
    have hb0 : 4 * T * M ≤ 4 * T * M ^ 3 := Nat.mul_le_mul_left (4 * T) hM13
    have hrest : inpLen + 1 + (xl + 1) + (2 * B + 2) + (2 * B + 2) +
        (2 * B + 2) + (2 * B + 2) + (B + 1) + 2 + 2 ≤ 26 * M := by omega
    calc inpLen + 1 + (xl + 1) + n0 + (2 * B + 2) + (2 * B + 2) +
          (2 * B + 2) + (2 * B + 2) + (B + 1) + 2
        ≤ (inpLen + 1 + (xl + 1) + (2 * B + 2) + (2 * B + 2) +
          (2 * B + 2) + (2 * B + 2) + (B + 1) + 2) + (4 * T * M + 2) := by omega
      _ = (inpLen + 1 + (xl + 1) + (2 * B + 2) + (2 * B + 2) +
          (2 * B + 2) + (2 * B + 2) + (B + 1) + 2 + 2) + 4 * T * M := by ring
      _ ≤ 26 * M + 4 * T * M ^ 3 := Nat.add_le_add hrest hb0
      _ ≤ 26 * M ^ 3 + 4 * T * M ^ 3 := Nat.add_le_add_right (Nat.mul_le_mul_left 26 hM13) _
      _ = 4 * T * M ^ 3 + 26 * M ^ 3 := by ring
  have h1a'' : n1a ≤ (4 * T + 6) * M ^ 3 := by
    calc n1a ≤ (4 * T + 5) * M ^ 2 + M := hn1a'
      _ ≤ (4 * T + 5) * M ^ 3 + M ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left _ hM3) hM13
      _ = (4 * T + 6) * M ^ 3 := by ring
  have h1b'' : n1b ≤ (4 * T + 17) * M ^ 3 := by
    calc n1b ≤ (4 * T + 16) * M ^ 2 + M := hn1b'
      _ ≤ (4 * T + 16) * M ^ 3 + M ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left _ hM3) hM13
      _ = (4 * T + 17) * M ^ 3 := by ring
  have h1c'' : n1c ≤ (4 * T + 8) * M ^ 3 := by
    calc n1c ≤ (4 * T + 6) * M ^ 2 + 2 * M := hn1c'
      _ ≤ (4 * T + 6) * M ^ 3 + 2 * M ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hM3) (Nat.mul_le_mul_left 2 hM13)
      _ = (4 * T + 8) * M ^ 3 := by ring
  have h2'' : n2 ≤ (8 * T + 24) * M ^ 3 := by
    calc n2 ≤ (8 * T + 20) * M ^ 2 + 4 * M := hn2'
      _ ≤ (8 * T + 20) * M ^ 3 + 4 * M ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hM3) (Nat.mul_le_mul_left 4 hM13)
      _ = (8 * T + 24) * M ^ 3 := by ring
  have h3'' : n3 ≤ (4 * T + 18) * M ^ 3 := by
    calc n3 ≤ (4 * T + 16) * M ^ 3 + 2 * M := hn3'
      _ ≤ (4 * T + 16) * M ^ 3 + 2 * M ^ 3 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hM13) _
      _ = (4 * T + 18) * M ^ 3 := by ring
  have h4'' : n4 ≤ (8 * T + 44) * M ^ 3 := by
    calc n4 ≤ (8 * T + 40) * M ^ 3 + 4 * M := hn4'
      _ ≤ (8 * T + 40) * M ^ 3 + 4 * M ^ 3 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 4 hM13) _
      _ = (8 * T + 44) * M ^ 3 := by ring
  calc inpLen + 1 + (xl + 1) + n0 + (2 * B + 2) + n1a + n1b + n1c +
        (2 * B + 2) + n2 + (2 * B + 2) + n3 + (2 * B + 2) + n4 + (B + 1) +
        (outLen + 1 + 1)
      = (inpLen + 1 + (xl + 1) + n0 + (2 * B + 2) + (2 * B + 2) +
          (2 * B + 2) + (2 * B + 2) + (B + 1) + 2) + n1a + n1b + n1c + n2 + n3 + n4 +
          outLen := by ring
    _ ≤ (4 * T * M ^ 3 + 26 * M ^ 3) + (4 * T + 6) * M ^ 3 + (4 * T + 17) * M ^ 3 +
          (4 * T + 8) * M ^ 3 + (8 * T + 24) * M ^ 3 + (4 * T + 18) * M ^ 3 +
          (8 * T + 44) * M ^ 3 + 16 * T * M ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hhead h1a'') h1b'') h1c'') h2'') h3'')
          h4'') hout'
    _ = (52 * T + 143) * M ^ 3 := by ring
    _ ≤ 100 * (T + 4) * M ^ 3 := Nat.mul_le_mul_right (M ^ 3) (by omega)

private lemma emitTableau_evals (spec : TableauSpec) (B P : ℕ) (x : List Bool)
    (hB : 1 ≤ B) (hXP : x.length + P < 2 ^ B) :
    let inp := x.map .xBit ++ List.replicate P .pMark ++ List.replicate B .bZero
    ∃ n : ℕ, n ≤ 100 * (maxTmplLen spec + 4) * (2 ^ B) ^ 3 ∧
      (flip bind (Turing.TM2.step (emitProg spec)))^[n]
        (some (initList (emitFinTM2 spec) inp)) =
        some (haltList (emitFinTM2 spec) (encodeCNF (spec.tableauCNF B P x))) := by
  intro inp
  let c₀ := initList (emitFinTM2 spec) inp
  have hS0 : ∀ k, k ≠ .inp → c₀.stk k = [] := fun k hk => by
    simp [c₀, initList, Turing.initList, hk]
  have hsplit := emit_splitInp_evals spec inp emitInit c₀.stk rfl
    (by simp [c₀, initList, Turing.initList])
  have hx0 : c₀.stk .xRev = [] := hS0 .xRev (by intro h; cases h)
  have hp0' : c₀.stk .p = [] := hS0 .p (by intro h; cases h)
  have hzb0 : c₀.stk .zB = [] := hS0 .zB (by intro h; cases h)
  rw [hx0, hp0', hzb0, List.append_nil, List.append_nil, List.append_nil] at hsplit
  have hsplit_clean :
      (flip bind (Turing.TM2.step (emitProg spec)))^[inp.length + 1]
        (some ⟨some .splitInp, emitInit, c₀.stk⟩) =
      some ⟨some .revX, emitInit,
        Function.update (Function.update (Function.update (Function.update c₀.stk .inp [])
          .xRev x.reverse) .p (List.replicate P ())) .zB (List.replicate B false)⟩ :=
    hsplit.trans (by
      congr 2; funext k; cases k <;>
        simp [inp, Function.update, List.filterMap_append, List.filterMap_map,
          List.reverse_replicate])
  let S1 := Function.update (Function.update (Function.update (Function.update c₀.stk .inp [])
    .xRev x.reverse) .p (List.replicate P ())) .zB (List.replicate B false)
  have hrevX := revTransfer_evals (emitProg spec) .xRev .x (by intro h; cases h)
    id false (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .revX .loadTmpl rfl
    x.reverse emitInit S1 rfl (by simp [S1])
  rw [List.length_reverse, List.map_id, List.reverse_reverse,
    show S1 .x = [] by simp [S1, hS0], List.append_nil] at hrevX
  let S2 := Function.update (Function.update S1 .xRev []) .x x
  rcases emit_runTmpl_evals spec B hB .init0 .afterInit0 [] [] [] []
    (by simp) (by simp) (by simp) (by simp) emitInit S2 rfl rfl rfl rfl
    (by simp [S2, S1]) (by simp [S2, S1, hS0]) (by simp [S2, S1, hS0])
    (by simp [S2, S1, hS0]) (by simp [S2, S1, hS0]) (by simp [S2, S1, hS0]) (by simp [S2, S1, hS0])
    with ⟨n0, hn0, h0⟩
  have hp0_eq : evalProgTmpl B [] [] [] [] (tmplOf spec .init0) =
      evalProgTmpl B (List.replicate B false) (List.replicate B false)
        (List.replicate B false) (List.replicate B false) (spec.initCtrlTmpl ++ spec.acceptTmpl) := by
    simp only [tmplOf, evalProgTmpl, List.map_inj_left]; intro ct hct
    simp only [evalClauseTmpl, List.map_inj_left]; intro lt hlt
    simp only [TableauSpec.initCtrlTmpl, TableauSpec.acceptTmpl, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hct
    have hok : (lt.time = .zero ∨ lt.time = .last) ∧ (lt.pos = .none ∨ lt.pos = .zero ∨ lt.pos = .one) := by
      rcases hct with rfl | hmem
      · rcases List.mem_map.mp hlt with ⟨c, _, rfl⟩; simp [TableauSpec.ctrlLitT]
      rcases hmem with rfl | rfl | rfl
      · rcases List.mem_map.mp hlt with ⟨c, _, rfl⟩; simp [TableauSpec.ctrlLitT]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt; subst hlt; simp [TableauSpec.cellLitT]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt; subst hlt; simp [TableauSpec.cellLitT]
    cases lt with | mk tm ps pol =>
      simp only at hok; rcases hok with ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
        simp [evalLitTmpl, litTmplRawBits, selTimeBits, selPosBits]
  rw [hp0_eq] at h0
  let tok0 := encodeCNF (evalProgTmpl B (List.replicate B false) (List.replicate B false)
    (List.replicate B false) (List.replicate B false) (spec.initCtrlTmpl ++ spec.acceptTmpl))
  let S3 := Function.update S2 .outRev (tok0.reverse ++ S2 .outRev)
  have hcp0 := emit_copyBool_evals spec .zB .j .p1CopyZBJ1 .p1CopyZBJ2 .p1XLoop
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B 0) emitInit S3 rfl
    (by rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id, natToBitsLSB_zero]; simp [S3, S2, S1])
    (by simp [S3, S2, S1, hS0]) (by simp [S3, S2, S1, hS0]) rfl rfl
  rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hcp0
  let S4 := Function.update S3 .j (natToBitsLSB B 0)
  rcases emit_phase1a_evals spec B hB x 0 emitInit S4 (by omega) rfl rfl
    (by simp [S4, S3, S2]) (by simp [S4, S3, S2, S1]) (by simp [S4])
    (by simp [S4, S3, S2, S1, hS0]) (by simp [S4, S3, S2, S1, hS0])
    (by simp [S4, S3, S2, S1, hS0]) (by simp [S4, S3, S2, S1, hS0]) (by simp [S4, S3, S2, S1, hS0])
    with ⟨v1a, n1a, hn1a, hb1a, hts1a, hu1a, hpt1a, htok1a, h1a⟩
  let tok1a := encodeCNF ((x.zipIdx).flatMap (fun (b, j) =>
    evalProgTmpl B (List.replicate B false) (List.replicate B false)
      (natToBitsLSB B j) (natToBitsLSB B (j + 1)) (spec.initXBitTmpl b)))
  let S5 := Function.update (Function.update (Function.update S4 .x [])
    .j (natToBitsLSB B x.length)) .outRev (tok1a.reverse ++ S4 .outRev)
  have h1a' : (flip bind (Turing.TM2.step (emitProg spec)))^[n1a]
      (some ⟨some .p1XLoop, emitInit, S4⟩) = some ⟨some .p1PLoop, v1a, S5⟩ := by
    simpa [S5, tok1a, List.zipIdx] using h1a
  rcases emit_phase1b_evals spec B hB P x.length v1a S5 hXP hb1a (by simpa [emitInit] using hu1a) hts1a
    (by simp [S5, S4, S3, S2, S1]) (by simp [S5, S4, S3, S2, S1]) (by simp [S5])
    (by simp [S5, S4, S3, S2, S1, hS0]) (by simp [S5, S4, S3, S2, S1, hS0])
    (by simp [S5, S4, S3, S2, S1, hS0]) (by simp [S5, S4, S3, S2, S1, hS0])
    (by simp [S5, S4, S3, S2, S1, hS0])
    with ⟨v1b, n1b, hn1b, hb1b, hu1b, hts1b, hpt1b, htok1b, h1b⟩
  let tok1b := encodeCNF ((List.range P).flatMap (fun k =>
    evalProgTmpl B (List.replicate B false) (List.replicate B false)
      (natToBitsLSB B (x.length + k)) (natToBitsLSB B (x.length + k + 1)) spec.initPMarkTmpl))
  let S6 := Function.update (Function.update (Function.update S5 .p [])
    .j (natToBitsLSB B (x.length + P))) .outRev (tok1b.reverse ++ S5 .outRev)
  rcases emit_phase1c_evals spec B hB (2 ^ B - (x.length + P)) (x.length + P) v1b S6
    (by omega) (by omega) hb1b hts1b (by simp [S6, S5, S4, S3, S2, S1])
    (by simp [S6]) (by simp [S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S6, S5, S4, S3, S2, S1, hS0]) (by simp [S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S6, S5, S4, S3, S2, S1, hS0]) (by simp [S6, S5, S4, S3, S2, S1, hS0])
    with ⟨v1c, n1c, hn1c, hb1c, hts1c, hu1c, hpt1c, htok1c, h1c⟩
  let tok1c := encodeCNF ((List.range (2 ^ B - (x.length + P))).flatMap (fun k =>
    evalProgTmpl B (List.replicate B false) (List.replicate B false)
      (natToBitsLSB B (x.length + P + k)) (List.replicate B false) spec.initTailTmpl))
  let S7 := Function.update (Function.update S6 .j []) .outRev (tok1c.reverse ++ S6 .outRev)
  have hp2s := emit_copyBool_evals spec .zB .t .p2Start1 .p2Start2 .p2Loop
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B 0) v1c S7 hb1c
    (by rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id, natToBitsLSB_zero]; simp [S7, S6, S5, S4, S3, S2, S1])
    (by simp [S7, S6, S5, S4, S3, S2, S1, hS0]) (by simp [S7, S6, S5, S4, S3, S2, S1, hS0]) rfl rfl
  rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hp2s
  let S8 := Function.update S7 .t (natToBitsLSB B 0)
  rcases emit_phase2_evals spec B hB (2 ^ B) 0 v1c S8 Nat.one_le_two_pow (by omega) hb1c hts1c
    (by simp [S8, S7, S6, S5, S4, S3, S2, S1]) (by simp [S8])
    (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hS0]) (by simp [S8, S7])
    (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hS0]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    with ⟨v2, n2, hn2, hb2, hts2, _, _, htok2, h2⟩
  let tok2 := encodeCNF ((List.range (2 ^ B)).flatMap (fun k =>
    evalProgTmpl B (natToBitsLSB B k) (List.replicate B false)
      (List.replicate B false) (List.replicate B false) spec.ctrlUniqTmpl ++
    if k + 1 < 2 ^ B
    then evalProgTmpl B (natToBitsLSB B k) (natToBitsLSB B (k + 1))
      (List.replicate B false) (List.replicate B false) spec.ctrlTransTmpl
    else []))
  let S9 := Function.update (Function.update S8 .t []) .outRev (tok2.reverse ++ S8 .outRev)
  have h2' : (flip bind (Turing.TM2.step (emitProg spec)))^[n2]
      (some ⟨some .p2Loop, v1c, S8⟩) = some ⟨some .p3Start1, v2, S9⟩ := by
    simpa [S9, tok2] using h2
  have hp3s := emit_copyBool_evals spec .zB .t .p3Start1 .p3Start2 .p3Outer1
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B 0) v2 S9 hb2
    (by rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id, natToBitsLSB_zero]; simp [S9, S8, S7, S6, S5, S4, S3, S2, S1])
    (by simp [S9, S8]) (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0]) rfl rfl
  rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hp3s
  let S10 := Function.update S9 .t (natToBitsLSB B 0)
  rcases emit_phase3_evals spec B hB (2 ^ B) 0 v2 S10 Nat.one_le_two_pow (by omega) hb2 hts2
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]) (by simp [S10])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0]) (by simp [S10, S9, S8, S7])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    with ⟨v3, n3, hn3, hb3, hts3, _, _, htok3, h3⟩
  let tok3 := encodeCNF ((List.range (2 ^ B)).flatMap (fun kt =>
    (List.range (2 ^ B)).flatMap (fun kj =>
      evalProgTmpl B (natToBitsLSB B kt) (List.replicate B false)
        (natToBitsLSB B kj) (List.replicate B false) spec.cellUniqTmpl)))
  let S11 := Function.update (Function.update S10 .t []) .outRev (tok3.reverse ++ S10 .outRev)
  have h3' : (flip bind (Turing.TM2.step (emitProg spec)))^[n3]
      (some ⟨some .p3Outer1, v2, S10⟩) = some ⟨some .p4Start1, v3, S11⟩ := by
    simpa [S11, tok3] using h3
  have hp4s := emit_copyBool_evals spec .zB .t .p4Start1 .p4Start2 .p4OuterCopy1
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (Equiv.refl Bool) (Equiv.refl Bool) (natToBitsLSB B 0) v3 S11 hb3
    (by rw [Equiv.refl_symm, Equiv.coe_refl, List.map_id, natToBitsLSB_zero]; simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1])
    (by simp [S11, S10]) (by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0]) rfl rfl
  rw [natToBitsLSB_length, Equiv.refl_symm, Equiv.coe_refl, List.map_id] at hp4s
  let S12 := Function.update S11 .t (natToBitsLSB B 0)
  rcases emit_phase4_evals spec B hB (2 ^ B) 0 v3 S12 Nat.one_le_two_pow (by omega) hb3 hts3
    (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]) (by simp [S12])
    (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0]) (by simp [S12, S11, S10, S9, S8, S7])
    (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0])
    with ⟨v4, n4, hn4, hb4, _, _, _, htok4, h4⟩
  let tok4 := encodeCNF ((List.range (2 ^ B - 1)).flatMap (fun kt =>
    evalProgTmpl B (natToBitsLSB B kt) (natToBitsLSB B (kt + 1))
      (List.replicate B false) (List.replicate B false) spec.stackZeroTmpl ++
    (List.range (2 ^ B - 1)).flatMap (fun kj =>
      evalProgTmpl B (natToBitsLSB B kt) (natToBitsLSB B (kt + 1))
        (natToBitsLSB B kj) (natToBitsLSB B (kj + 1)) spec.stackStepTmpl) ++
    evalProgTmpl B (natToBitsLSB B kt) (natToBitsLSB B (kt + 1))
      (natToBitsLSB B (2 ^ B - 1)) (List.replicate B false) spec.stackLastTmpl))
  let S13 := Function.update (Function.update S12 .t []) .outRev (tok4.reverse ++ S12 .outRev)
  have h4' : (flip bind (Turing.TM2.step (emitProg spec)))^[n4]
      (some ⟨some .p4OuterCopy1, v3, S12⟩) = some ⟨some .p5ClrZB, v4, S13⟩ := by
    simpa [S13, tok4] using h4
  have hclrZB := clearStack_evals (emitProg spec) .zB (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p5ClrZB .p5RevOut rfl
    (List.replicate B false) v4 S13 hb4 (by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1])
  rw [List.length_replicate] at hclrZB
  let S14 := Function.update S13 .zB []
  let outToks := encodeCNF (spec.tableauCNF B P x)
  have hOR : S14 .outRev = outToks.reverse := by
    simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0,
      tok0, tok1a, tok1b, tok1c, tok2, tok3, tok4, outToks,
      TableauSpec.tableauCNF, encodeCNF, List.flatMap_append,
      List.reverse_append, List.append_assoc]
  have htok4_none : v4.tok = none := by
    rw [htok4, htok3, htok2, htok1c, htok1b, htok1a]; rfl
  have hrevOut := revTransfer_evals (emitProg spec) .outRev .out (by intro h; cases h)
    id .bit0 (fun u => u.tok) (fun u o => { u with tok := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .p5RevOut .halt rfl
    outToks.reverse v4 S14 htok4_none hOR
  rw [List.length_reverse, List.map_id, List.reverse_reverse,
    show S14 .out = [] by simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0],
    List.append_nil] at hrevOut
  let S15 := Function.update (Function.update S14 .outRev []) .out outToks
  have hhalt : Turing.TM2.step (emitProg spec) ⟨some .halt, v4, S15⟩ =
      some ⟨none, emitInit, S15⟩ := rfl
  have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
    (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
      (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ hsplit_clean hrevX) h0) hcp0) h1a') h1b) h1c) hp2s)
      h2') hp3s) h3') hp4s) h4') hclrZB) (iterate_step_trans _ hrevOut (emit_step1 hhalt))
  have hout_len : outToks.length ≤ (4 * 2 ^ B * 2 ^ B + 4 * 2 ^ B) * (maxTmplLen spec * (B + 2)) :=
    tableauCNF_encode_len_le spec B P x hB hXP
  refine ⟨_, ?_, hrun.trans ?_⟩
  · exact emit_total_bound B P x.length (maxTmplLen spec) n0 n1a n1b n1c n2 n3 n4 outToks.length
      inp.length hB hXP (by simp [inp]; omega) hn0 hn1a hn1b hn1c hn2 hn3 hn4 hout_len
  · congr 2; funext k; cases k <;>
      simp [S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hS0,
        Function.update, outToks]

private noncomputable def emitTableauTM2 (spec : TableauSpec) (q : Polynomial ℕ) (c₁ d : ℕ)
    (hc₁ : 1 ≤ c₁)
    (hXP : ∀ x : List Bool, x.length + q.eval x.length < 2 ^ (c₁ + d * (encodeNat x.length).length)) :
    TM2ComputableInPolyTime
      (prepEncode q c₁ d)
      (id : List CNFToken → List CNFToken)
      (fun x => encodeCNF (spec.tableauCNF (c₁ + d * (encodeNat x.length).length) (q.eval x.length) x)) where
  tm := emitFinTM2 spec
  inputAlphabet := Equiv.refl PrepTok
  outputAlphabet := Equiv.refl CNFToken
  time := Polynomial.C (100 * (maxTmplLen spec + 4) * 2 ^ (3 * c₁)) *
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ (3 * d)
  outputsFun := fun x => by
    let B := c₁ + d * (encodeNat x.length).length
    let P := q.eval x.length
    have hB : 1 ≤ B := by omega
    have hex := emitTableau_evals spec B P x hB (hXP x)
    have hspec := Classical.choose_spec hex
    have hM_le : 2 ^ B ≤ 2 ^ c₁ * (2 * (prepEncode q c₁ d x).length + 1) ^ d := by
      have hxlen : x.length ≤ (prepEncode q c₁ d x).length := by simp [prepEncode]
      have hpow : 2 ^ (encodeNat x.length).length ≤ 2 * (prepEncode q c₁ d x).length + 1 :=
        (two_pow_encodeNat_le x.length).trans (by omega)
      calc 2 ^ B = 2 ^ c₁ * (2 ^ (encodeNat x.length).length) ^ d := by
            simp only [B, Nat.pow_add, Nat.pow_mul, Nat.mul_comm d]
        _ ≤ 2 ^ c₁ * (2 * (prepEncode q c₁ d x).length + 1) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow d)
    have hbound : Classical.choose hex ≤
        Polynomial.eval (prepEncode q c₁ d x).length
          (Polynomial.C (100 * (maxTmplLen spec + 4) * 2 ^ (3 * c₁)) *
            (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ^ (3 * d)) := by
      have hcube : (2 ^ B) ^ 3 ≤
          2 ^ (3 * c₁) * (2 * (prepEncode q c₁ d x).length + 1) ^ (3 * d) := by
        calc (2 ^ B) ^ 3 ≤ (2 ^ c₁ * (2 * (prepEncode q c₁ d x).length + 1) ^ d) ^ 3 :=
              Nat.pow_le_pow_left hM_le 3
          _ = 2 ^ (3 * c₁) * (2 * (prepEncode q c₁ d x).length + 1) ^ (3 * d) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; ring_nf
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      exact hspec.1.trans (by
        rw [show 100 * (maxTmplLen spec + 4) * 2 ^ (3 * c₁) *
            (2 * (prepEncode q c₁ d x).length + 1) ^ (3 * d) =
          100 * (maxTmplLen spec + 4) *
            (2 ^ (3 * c₁) * (2 * (prepEncode q c₁ d x).length + 1) ^ (3 * d)) by ring]
        exact Nat.mul_le_mul_left _ hcube)
    refine ⟨⟨Classical.choose hex, ?_⟩, hbound⟩
    have h2 := hspec.2
    simp only [FinTM2.step, Option.map_some, id_eq, prepEncode, B, P, Equiv.invFun_as_coe,
      Equiv.refl_symm, Equiv.coe_refl, List.map_id, List.append_assoc] at h2 ⊢
    exact h2

/-! ### Determinism and stack-growth bounds for `sat_npHard` -/

private lemma tm2_halted_unique (tm : FinTM2) {t₁ t₂ : ℕ} {c : tm.Cfg}
    {v₁ v₂ : tm.σ} {S₁ S₂ : ∀ k, List (tm.Γ k)}
    (h₁ : (flip bind tm.step)^[t₁] (some c) = some ⟨none, v₁, S₁⟩)
    (h₂ : (flip bind tm.step)^[t₂] (some c) = some ⟨none, v₂, S₂⟩) :
    v₁ = v₂ ∧ S₁ = S₂ := by
  have hnone : ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (k : ℕ),
      (flip bind tm.step)^[k] (some (⟨none, v, S⟩ : tm.Cfg)) = none ∨
      (k = 0 ∧ (flip bind tm.step)^[k] (some (⟨none, v, S⟩ : tm.Cfg)) = some ⟨none, v, S⟩) := by
    intro v S k; cases k with
    | zero => exact Or.inr ⟨rfl, rfl⟩
    | succ k =>
        left
        have h1 : (flip bind tm.step) (some (⟨none, v, S⟩ : tm.Cfg)) = none := rfl
        rw [Function.iterate_succ_apply, h1]
        clear h₁ h₂
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply, show flip bind tm.step none = none from rfl, ih]
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, h₁] at h₂
    rcases hnone v₁ S₁ k with hn | ⟨rfl, heq⟩
    · rw [hn] at h₂; cases h₂
    · rw [heq] at h₂; cases h₂; exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, h₂] at h₁
    rcases hnone v₂ S₂ k with hn | ⟨rfl, heq⟩
    · rw [hn] at h₁; cases h₁
    · rw [heq] at h₁; cases h₁; exact ⟨rfl, rfl⟩

private lemma microStep_stk_len_le (tm : FinTM2) (cfg : MicroCfg tm) (i : ℕ) (k : tm.K) :
    (((microStep tm)^[i] cfg).stk k).length ≤ (cfg.stk k).length + i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      set c := (microStep tm)^[i] cfg
      have h1 : ((microStep tm c).stk k).length ≤ (c.stk k).length + 1 := by
        dsimp only [microStep]
        cases microStepOp tm (c.pc, c.var, fun k' => (c.stk k').head?) k with
        | noop => simp [applyStackOp]
        | push _ => simp [applyStackOp]
        | pop => cases c.stk k <;> simp [applyStackOp]; omega
      omega

/-- **Cook–Levin theorem (NP-hardness of SAT)**: every binary language in `NP` reduces in
polynomial time (via a genuine Mathlib `TM2ComputableInPolyTime` machine) to `SAT`. -/
theorem sat_npHard : NPHard SAT := by
  intro L hL
  rcases hL with ⟨q, V, hV_iff, ⟨hV_tm⟩⟩
  let hV_fs : FinStackTM2ComputableInPolyTime pairBoolEncoding.encode encodeBool V :=
    finStackOfTM2 hV_tm
  let spec : TableauSpec :=
    { tm := hV_fs.toTM2.tm
      stkFin := hV_fs.stkAlphabetFin
      e₀ := hV_fs.toTM2.inputAlphabet
      e₁ := hV_fs.toTM2.outputAlphabet }
  let p := hV_fs.toTM2.time
  let Cq := polyCoeffSum q + 1
  let Cp := polyCoeffSum p + 1
  let d := (q.natDegree + 1) * (p.natDegree + 1)
  let Ctot := (Cq + 2) + tmMaxMicro spec.tm * Cp * (Cq + 2) ^ p.natDegree + 2
  let c₁ := Ctot + 1
  have hB_bound : ∀ x w : List Bool, w.length ≤ q.eval x.length →
      x.length + q.eval x.length + p.eval (pairBoolEncoding.encode (x, w)).length * tmMaxMicro spec.tm + 1 <
        2 ^ (c₁ + d * (encodeNat x.length).length) := by
    intro x w hw
    set n := x.length
    set P := q.eval n
    have hP : P ≤ Cq * (n + 1) ^ q.natDegree :=
      (poly_eval_le_coeffSum q n).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hn_le : n ≤ (n + 1) ^ (q.natDegree + 1) := by
      calc n ≤ n + 1 := Nat.le_succ n
        _ = (n + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 1) ^ (q.natDegree + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hP_le : P ≤ Cq * (n + 1) ^ (q.natDegree + 1) :=
      hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    have hpair_len : (pairBoolEncoding.encode (x, w)).length = n + w.length := by
      simp [pairBoolEncoding, encodingProd, encodingList, n]
    have hpl1 : (pairBoolEncoding.encode (x, w)).length + 1 ≤
        (Cq + 2) * (n + 1) ^ (q.natDegree + 1) := by
      have h1 : 1 ≤ (n + 1) ^ (q.natDegree + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      nlinarith
    have hp_ev : p.eval (pairBoolEncoding.encode (x, w)).length ≤
        Cp * (Cq + 2) ^ p.natDegree * (n + 1) ^ ((q.natDegree + 1) * p.natDegree) := by
      calc p.eval (pairBoolEncoding.encode (x, w)).length
          ≤ Cp * ((pairBoolEncoding.encode (x, w)).length + 1) ^ p.natDegree :=
            (poly_eval_le_coeffSum p _).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
        _ ≤ Cp * ((Cq + 2) * (n + 1) ^ (q.natDegree + 1)) ^ p.natDegree :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpl1 _)
        _ = Cp * (Cq + 2) ^ p.natDegree * (n + 1) ^ ((q.natDegree + 1) * p.natDegree) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have hpow_le : (n + 1) ^ ((q.natDegree + 1) * p.natDegree) ≤ (n + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [d]; nlinarith)
    have hpow_q : (n + 1) ^ (q.natDegree + 1) ≤ (n + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp only [d]; nlinarith)
    have h1d : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hlhs : n + P + p.eval (pairBoolEncoding.encode (x, w)).length * tmMaxMicro spec.tm + 1 ≤
        Ctot * (n + 1) ^ d := by
      have hterm1 : n + P + 1 ≤ (Cq + 2) * (n + 1) ^ d := by nlinarith
      have hterm2 : p.eval (pairBoolEncoding.encode (x, w)).length * tmMaxMicro spec.tm ≤
          (tmMaxMicro spec.tm * Cp * (Cq + 2) ^ p.natDegree) * (n + 1) ^ d := by
        calc p.eval (pairBoolEncoding.encode (x, w)).length * tmMaxMicro spec.tm
            ≤ (Cp * (Cq + 2) ^ p.natDegree * (n + 1) ^ ((q.natDegree + 1) * p.natDegree)) *
                tmMaxMicro spec.tm := Nat.mul_le_mul_right _ hp_ev
          _ ≤ (Cp * (Cq + 2) ^ p.natDegree * (n + 1) ^ d) * tmMaxMicro spec.tm :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
          _ = (tmMaxMicro spec.tm * Cp * (Cq + 2) ^ p.natDegree) * (n + 1) ^ d := by ring
      dsimp only [Ctot]; nlinarith
    have hpow_n : (n + 1) ^ d ≤ 2 ^ (d * (encodeNat n).length) := by
      calc (n + 1) ^ d ≤ (2 ^ (encodeNat n).length) ^ d :=
            Nat.pow_le_pow_left (succ_le_two_pow_encodeNat n) d
        _ = 2 ^ (d * (encodeNat n).length) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hc1_lt : Ctot < 2 ^ c₁ := by
      have := nat_lt_two_pow c₁; omega
    calc n + P + p.eval (pairBoolEncoding.encode (x, w)).length * tmMaxMicro spec.tm + 1
        ≤ Ctot * (n + 1) ^ d := hlhs
      _ ≤ Ctot * 2 ^ (d * (encodeNat n).length) := Nat.mul_le_mul_left _ hpow_n
      _ < 2 ^ c₁ * 2 ^ (d * (encodeNat n).length) :=
          Nat.mul_lt_mul_of_pos_right hc1_lt (Nat.pos_of_ne_zero (by positivity))
      _ = 2 ^ (c₁ + d * (encodeNat n).length) := by rw [← Nat.pow_add]
  have hXP : ∀ x : List Bool, x.length + q.eval x.length < 2 ^ (c₁ + d * (encodeNat x.length).length) :=
    fun x => Nat.lt_of_le_of_lt (by omega) (hB_bound x [] (Nat.zero_le _))
  have hc₁ : 1 ≤ c₁ := by omega
  let f1 := prepCountsTM2 q c₁ d
  let f2 := emitTableauTM2 spec q c₁ d hc₁ hXP
  let f3 := encodeTokensFinStackTM2.toTM2
  let f123 := compComputableInPolyTime (compComputableInPolyTime f1 f2) f3
  refine ⟨fun x => encodeTokens (encodeCNF (spec.tableauCNF (c₁ + d * (encodeNat x.length).length) (q.eval x.length) x)),
    ?_, ⟨f123⟩⟩
  intro x
  set B := c₁ + d * (encodeNat x.length).length
  set P := q.eval x.length
  have hB : 1 ≤ B := by omega
  have hiff_sat : (encodeTokens (encodeCNF (spec.tableauCNF B P x)) ∈ SAT) ↔
      (spec.tableauCNF B P x).Satisfiable := by
    change (∃ φ, decodeCNFBits (encodeCNFBits (spec.tableauCNF B P x)) = some φ ∧ φ.Satisfiable) ↔ _
    simp [decodeCNFBits_encodeCNFBits]
  rw [hiff_sat, hV_iff x]
  have haccept_time : ∀ w : List Bool, w.length ≤ P →
      (∃ t v S, (flip bind spec.tm.step)^[t]
          (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
          some ⟨none, v, S⟩ ∧ S spec.tm.k₁ = [spec.e₁.symm true]) →
      ∃ t v S, t * tmMaxMicro spec.tm ≤ 2 ^ B - 1 ∧
        (∀ i ≤ t * tmMaxMicro spec.tm, ∀ k,
          (((microStep spec.tm)^[i]
            (toMicroCfg spec.tm
              (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm)))).stk k).length
            < 2 ^ B) ∧
        (flip bind spec.tm.step)^[t]
          (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
          some ⟨none, v, S⟩ ∧
        S spec.tm.k₁ = [spec.e₁.symm true] := by
    rintro w hw ⟨t₀, v₀, S₀, hrun₀, hout₀⟩
    have hVout := hV_fs.toTM2.outputsFun (x, w)
    have hrunV : (flip bind spec.tm.step)^[hVout.steps]
        (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
        some (haltList spec.tm ((encodeBool (V (x, w))).map spec.e₁.symm)) :=
      hVout.evals_in_steps
    have heq := tm2_halted_unique spec.tm hrun₀ hrunV
    have hS_eq : S₀ spec.tm.k₁ = [spec.e₁.symm (V (x, w))] := by
      have := congrFun heq.2 spec.tm.k₁
      simpa [haltList, Turing.haltList, encodeBool] using this
    have ht_le : hVout.steps ≤ p.eval (pairBoolEncoding.encode (x, w)).length := hVout.steps_le_m
    have hbig := hB_bound x w hw
    have hmicro_le : hVout.steps * tmMaxMicro spec.tm ≤ 2 ^ B - 1 := by
      have h1 := Nat.mul_le_mul_right (tmMaxMicro spec.tm) ht_le
      dsimp only [B, P] at *; omega
    refine ⟨hVout.steps, _, _, hmicro_le, ?_, hrunV, ?_⟩
    · intro i hi k
      have hst := microStep_stk_len_le spec.tm
        (toMicroCfg spec.tm (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) i k
      have hinit_len : ((toMicroCfg spec.tm
          (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))).stk k).length ≤
          x.length + P := by
        by_cases hk : k = spec.tm.k₀
        · subst hk
          simp [toMicroCfg, initList, Turing.initList, pairBoolEncoding, encodingProd, encodingList]
          omega
        · simp [toMicroCfg, initList, Turing.initList, hk]
      have h1 := Nat.mul_le_mul_right (tmMaxMicro spec.tm) ht_le
      dsimp only [B, P] at *; omega
    · have h := hS_eq.symm.trans hout₀
      simp only [List.cons.injEq, and_true] at h
      simp [encodeBool, spec.e₁.symm.injective h]
  rw [spec.tableauCNF_satisfiable_iff B P x hB (hXP x) haccept_time]
  constructor
  · rintro ⟨w, hw, hVw⟩
    have hVout := hV_fs.toTM2.outputsFun (x, w)
    have hrunV : (flip bind spec.tm.step)^[hVout.steps]
        (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
        some (haltList spec.tm ((encodeBool (V (x, w))).map spec.e₁.symm)) :=
      hVout.evals_in_steps
    refine ⟨w, hw, hVout.steps, _, _, hrunV, ?_⟩
    simp [hVw, encodeBool]
  · rintro ⟨w, hw, t₀, v₀, S₀, hrun₀, hout₀⟩
    have hVout := hV_fs.toTM2.outputsFun (x, w)
    have hrunV : (flip bind spec.tm.step)^[hVout.steps]
        (some (initList spec.tm ((pairBoolEncoding.encode (x, w)).map spec.e₀.symm))) =
        some (haltList spec.tm ((encodeBool (V (x, w))).map spec.e₁.symm)) :=
      hVout.evals_in_steps
    have heq := tm2_halted_unique spec.tm hrun₀ hrunV
    have hS_eq := congrFun heq.2 spec.tm.k₁
    rw [hout₀] at hS_eq
    simp [encodeBool] at hS_eq
    exact ⟨w, hw, hS_eq⟩

end TruthMines.Core.Complexity.CookLevin
