import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Berkowitz–Valiant Monotone-Slice DAG Equivalence and Razborov Approximation Obstruction

This module pairs a non-weakening reduction from unrestricted Boolean DAG circuit lower bounds to
monotone DAG circuit lower bounds with a sharp combinatorial obstruction explaining why Razborov's
bounded-width monotone DNF method of approximations fails on slice functions:

1. **Berkowitz–Valiant Non-Weakening General-DAG-to-Monotone-DAG Slice Reduction**
   (Berkowitz 1982; Valiant, *SIAM J. Comput.* 15(2), 1986):
   - Formalizes wire-sharing straight-line general Boolean DAG circuits (`GeneralChain n w`) with
     arbitrary internal `NOT`, `AND`, `OR`, and constant gates, alongside purely monotone DAG
     circuits (`MonotoneChain n w`) with zero negation gates (`evalMonotoneChain_monotone`).
   - Proves that every `k`-slice `sliceFun k f` of an arbitrary Boolean function `f` is monotone
     (`sliceFun_monotone`) and recovers `f` at `k = hammingWeight x` (`sliceFun_self_weight`).
   - Constructs explicit dynamic-programming monotone threshold and punctured pseudo-complement
     sub-DAGs (`generalChain_to_monotoneChain_slice`):
     every general DAG of `s` internal gates computing `f` compiles into a purely monotone DAG of
     at most `2 * s + 2 * n * (k + 1) + 2 * n * n * k + 4` gates computing `sliceFun k f`
     identically on all `2 ^ n` inputs.

2. **Razborov Bounded-Width Monotone Approximator Double-Counting Obstruction on Slice Functions**
   (Razborov, STOC 1989):
   - Proves `razborov_slice_approximator_double_counting` and
     `razborov_slice_approximator_error_lower_bound`: for every width-`≤ w` monotone DNF `terms`
     (`w < k ≤ n`) and every nonempty set `P` of weight-`k` positive inputs (`α = |P| / C(n, k)`),
     `(k - w) * (|P| - FN_P) ≤ (n - k + 1) * FP_{N_{k-1}}` and
     `Pr_{x ∈ P}[FN] + (1 / α) * Pr_{y ∈ N_{k-1}}[FP] ≥ 1 - w / k`.
-/

namespace TruthMines.PvsNPBarriers.MonotoneSlice

open scoped BigOperators

/-! ## Section 1: Hamming Weight and Monotone Slice Functions -/

/-- An `n`-bit Boolean input vector. -/
abbrev BoolVec (n : ℕ) := Fin n → Bool

/-- Coordinatewise Boolean order `x ≤ y` on `{false, true} ^ n`. -/
def BoolLe {n : ℕ} (x y : BoolVec n) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

instance instDecidableBoolLe {n : ℕ} (x y : BoolVec n) : Decidable (BoolLe x y) :=
  Fintype.decidableForallFintype

/-- Set of `true` coordinates of `x`. -/
def trueCoords {n : ℕ} (x : BoolVec n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = true)

/-- Set of `false` coordinates of `x`. -/
def falseCoords {n : ℕ} (x : BoolVec n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = false)

/-- Number of `true` coordinates in `x`. -/
def hammingWeight {n : ℕ} (x : BoolVec n) : ℕ :=
  (trueCoords x).card

theorem hammingWeight_add_falseCoords_card {n : ℕ} (x : BoolVec n) :
    hammingWeight x + (falseCoords x).card = n := by
  unfold hammingWeight trueCoords falseCoords
  have hCompl :
      Finset.univ.filter (fun i : Fin n => x i = false) =
        (Finset.univ.filter (fun i : Fin n => x i = true))ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    cases x i <;> simp
  rw [hCompl, Finset.card_add_card_compl, Fintype.card_fin]

theorem hammingWeight_mono {n : ℕ} {x y : BoolVec n} (h : BoolLe x y) :
    hammingWeight x ≤ hammingWeight y := by
  apply Finset.card_le_card
  intro i hi
  simp only [trueCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

theorem eq_of_boolLe_of_hammingWeight_eq {n : ℕ} {x y : BoolVec n}
    (hLe : BoolLe x y) (hWt : hammingWeight x = hammingWeight y) :
    x = y := by
  have hSub : trueCoords x ⊆ trueCoords y := by
    intro i hi
    simp only [trueCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hLe i hi
  have hSetEq := Finset.eq_of_subset_of_card_le hSub (le_of_eq hWt.symm)
  funext i
  have hMemIff : i ∈ trueCoords x ↔ i ∈ trueCoords y := by rw [hSetEq]
  simp only [trueCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hMemIff
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- Berkowitz's `k`-th monotone slice of an arbitrary Boolean function `f : BoolVec n → Bool`. -/
def sliceFun {n : ℕ} (k : ℕ) (f : BoolVec n → Bool) (x : BoolVec n) : Bool :=
  if hammingWeight x < k then false
  else if hammingWeight x = k then f x
  else true

theorem sliceFun_self_weight {n : ℕ} (f : BoolVec n → Bool) (x : BoolVec n) :
    sliceFun (hammingWeight x) f x = f x := by
  simp [sliceFun]

theorem sliceFun_monotone {n : ℕ} (k : ℕ) (f : BoolVec n → Bool)
    {x y : BoolVec n} (hLe : BoolLe x y) :
    sliceFun k f x = true → sliceFun k f y = true := by
  have hWtLe := hammingWeight_mono hLe
  by_cases hxk : hammingWeight x < k
  · simp [sliceFun, hxk]
  · have hyNotLt : ¬ (hammingWeight y < k) := by omega
    by_cases hyeq : hammingWeight y = k
    · have hxeq : hammingWeight x = k := by omega
      have hEqVec : x = y := eq_of_boolLe_of_hammingWeight_eq hLe (by omega)
      intro hfx
      simpa [hEqVec] using hfx
    · intro _
      simp [sliceFun, hyNotLt, hyeq]

theorem sliceFun_eq_monotoneComb {n : ℕ} (k : ℕ) (f : BoolVec n → Bool) (x : BoolVec n) :
    sliceFun k f x =
      ((f x && decide (k ≤ hammingWeight x)) || decide (k + 1 ≤ hammingWeight x)) := by
  unfold sliceFun
  by_cases hlt : hammingWeight x < k
  · have hnk : ¬ (k ≤ hammingWeight x) := by omega
    have hnkSucc : ¬ (k + 1 ≤ hammingWeight x) := by omega
    simp [hlt, hnk, hnkSucc]
  · by_cases heq : hammingWeight x = k
    · simp [heq]
    · have hkSucc : k + 1 ≤ hammingWeight x := by omega
      simp [hlt, heq, hkSucc]

/-! ## Section 2: Wire-Sharing General and Monotone Straight-Line DAG Circuits -/

/-- Internal gate operations of an unrestricted Boolean DAG on `w` currently available wires. -/
inductive GeneralGate (w : ℕ) where
  | const (b : Bool)
  | notWire (u : Fin w)
  | andWire (u v : Fin w)
  | orWire (u v : Fin w)

/-- Acyclic straight-line general Boolean DAG growing from `wIn` wires to `wOut` wires. -/
inductive GeneralChain : ℕ → ℕ → Type where
  | nil (w : ℕ) : GeneralChain w w
  | snoc {wIn wOut : ℕ} (ch : GeneralChain wIn wOut) (g : GeneralGate wOut) :
      GeneralChain wIn (wOut + 1)

/-- Number of internal gates in a general DAG chain. -/
def generalChainLen : {wIn wOut : ℕ} → GeneralChain wIn wOut → ℕ
  | _, _, .nil _ => 0
  | _, _, .snoc ch _ => generalChainLen ch + 1

def evalGeneralGate {w : ℕ} (g : GeneralGate w) (env : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .notWire u => !(env u)
  | .andWire u v => env u && env v
  | .orWire u v => env u || env v

/-- Evaluates all wires of a general DAG chain starting from an initial wire assignment `env`. -/
def evalGeneralChain :
    {wIn wOut : ℕ} → GeneralChain wIn wOut → (Fin wIn → Bool) → (Fin wOut → Bool)
  | _, _, .nil _, env => env
  | _, _, .snoc ch g, env =>
      let prev := evalGeneralChain ch env
      Fin.snoc prev (evalGeneralGate g prev)

/-- Internal gate operations of a purely monotone Boolean DAG (zero negation gates). -/
inductive MonotoneGate (w : ℕ) where
  | const (b : Bool)
  | andWire (u v : Fin w)
  | orWire (u v : Fin w)

/-- Acyclic straight-line purely monotone Boolean DAG growing from `wIn` wires to `wOut` wires. -/
inductive MonotoneChain : ℕ → ℕ → Type where
  | nil (w : ℕ) : MonotoneChain w w
  | snoc {wIn wOut : ℕ} (ch : MonotoneChain wIn wOut) (g : MonotoneGate wOut) :
      MonotoneChain wIn (wOut + 1)

/-- Number of internal monotone gates in `ch`. -/
def monotoneChainLen : {wIn wOut : ℕ} → MonotoneChain wIn wOut → ℕ
  | _, _, .nil _ => 0
  | _, _, .snoc ch _ => monotoneChainLen ch + 1

theorem monotoneChain_le : {wIn wOut : ℕ} → MonotoneChain wIn wOut → wIn ≤ wOut
  | _, _, .nil _ => le_rfl
  | _, _, .snoc ch _ => Nat.le_succ_of_le (monotoneChain_le ch)

/-- Sequential composition of monotone DAG segments (preserving full DAG wire-sharing). -/
def transMonotoneChain {w₁ w₂ : ℕ} (c₁ : MonotoneChain w₁ w₂) :
    {w₃ : ℕ} → MonotoneChain w₂ w₃ → MonotoneChain w₁ w₃
  | _, .nil _ => c₁
  | _, .snoc c₂ g => (transMonotoneChain c₁ c₂).snoc g

theorem monotoneChainLen_trans {w₁ w₂ : ℕ} (c₁ : MonotoneChain w₁ w₂) :
    ∀ {w₃ : ℕ} (c₂ : MonotoneChain w₂ w₃),
      monotoneChainLen (transMonotoneChain c₁ c₂) = monotoneChainLen c₁ + monotoneChainLen c₂
  | _, .nil _ => by simp [transMonotoneChain, monotoneChainLen]
  | _, .snoc c₂ g => by
      simp [transMonotoneChain, monotoneChainLen, monotoneChainLen_trans c₁ c₂, Nat.add_assoc]

def evalMonotoneGate {w : ℕ} (g : MonotoneGate w) (env : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .andWire u v => env u && env v
  | .orWire u v => env u || env v

/-- Evaluates all wires of a monotone DAG chain starting from `env`. -/
def evalMonotoneChain :
    {wIn wOut : ℕ} → MonotoneChain wIn wOut → (Fin wIn → Bool) → (Fin wOut → Bool)
  | _, _, .nil _, env => env
  | _, _, .snoc ch g, env =>
      let prev := evalMonotoneChain ch env
      Fin.snoc prev (evalMonotoneGate g prev)

theorem evalMonotoneChain_trans {w₁ w₂ : ℕ} (c₁ : MonotoneChain w₁ w₂) (env : Fin w₁ → Bool) :
    ∀ {w₃ : ℕ} (c₂ : MonotoneChain w₂ w₃),
      evalMonotoneChain (transMonotoneChain c₁ c₂) env =
        evalMonotoneChain c₂ (evalMonotoneChain c₁ env)
  | _, .nil _ => by simp [transMonotoneChain, evalMonotoneChain]
  | _, .snoc c₂ g => by simp [transMonotoneChain, evalMonotoneChain, evalMonotoneChain_trans c₁ env c₂]

theorem evalMonotoneChain_castLE :
    ∀ {w₁ w₂ : ℕ} (ch : MonotoneChain w₁ w₂) (env : Fin w₁ → Bool) (u : Fin w₁),
      evalMonotoneChain ch env (Fin.castLE (monotoneChain_le ch) u) = env u
  | _, _, .nil _, _, _ => by simp [evalMonotoneChain]
  | _, _, .snoc ch g, env, u => by
      have hCast :
          Fin.castLE (monotoneChain_le (ch.snoc g)) u =
            (Fin.castLE (monotoneChain_le ch) u).castSucc := rfl
      rw [hCast, evalMonotoneChain, Fin.snoc_castSucc]
      exact evalMonotoneChain_castLE ch env u

/-- Every wire computed by a `MonotoneChain` is syntactically monotone with respect to `BoolLe`. -/
theorem evalMonotoneChain_monotone :
    ∀ {wIn wOut : ℕ} (ch : MonotoneChain wIn wOut) {x y : Fin wIn → Bool},
      (∀ i : Fin wIn, x i = true → y i = true) →
      ∀ u : Fin wOut, evalMonotoneChain ch x u = true → evalMonotoneChain ch y u = true
  | _, _, .nil _, _, _, hxy, u, hu => by
      simpa [evalMonotoneChain] using hxy u (by simpa [evalMonotoneChain] using hu)
  | _, _, .snoc ch g, x, y, hxy, u, hu => by
      have ih := evalMonotoneChain_monotone ch hxy
      revert hu
      refine Fin.lastCases ?_ ?_ u
      · intro hu
        rw [evalMonotoneChain, Fin.snoc_last] at hu ⊢
        cases g with
        | const b => exact hu
        | andWire a b =>
            simp only [evalMonotoneGate, Bool.and_eq_true] at hu ⊢
            exact ⟨ih a hu.1, ih b hu.2⟩
        | orWire a b =>
            simp only [evalMonotoneGate, Bool.or_eq_true] at hu ⊢
            exact hu.elim (fun ha => Or.inl (ih a ha)) (fun hb => Or.inr (ih b hb))
      · intro v hu
        rw [evalMonotoneChain, Fin.snoc_castSucc] at hu ⊢
        exact ih v hu

/-! ## Section 3: Dynamic-Programming Monotone Threshold Sub-DAGs -/

/-- Bundles a monotone DAG extension from `wIn` to `wOut` together with wire handles `α wOut`. -/
structure MonoExt (wIn : ℕ) (α : ℕ → Type) where
  wOut : ℕ
  chain : MonotoneChain wIn wOut
  payload : α wOut

/-- Number of `true` wires in `ws` under wire environment `env`. -/
def listTrueCount {w : ℕ} (env : Fin w → Bool) (ws : List (Fin w)) : ℕ :=
  (ws.filter env).length

/-- Updates entries `1 .. m` (`m ≤ K`) of an existing threshold vector `dp : Fin (K + 1) → Fin w`
with a new active wire `u : Fin w`, reading the original `dp` wires in `w` directly via DAG
wire-sharing (`2 * m` monotone gates). -/
def dpInnerLoop {K : ℕ} :
    (m : ℕ) → (hm : m ≤ K) → {w : ℕ} → (u : Fin w) → (dp : Fin (K + 1) → Fin w) →
      MonoExt w (fun w' => Fin (K + 1) → Fin w')
  | 0, _, w, _, dp =>
      { wOut := w
        chain := .nil w
        payload := dp }
  | m + 1, hm, w, u, dp =>
      let prev := dpInnerLoop m (Nat.le_of_succ_le hm) u dp
      let hLe := monotoneChain_le prev.chain
      let uLifted : Fin prev.wOut := Fin.castLE hLe u
      let idxPrev : Fin (K + 1) := ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
      let idxCur : Fin (K + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      let oldPrev : Fin prev.wOut := Fin.castLE hLe (dp idxPrev)
      let gAnd : MonotoneGate prev.wOut := .andWire uLifted oldPrev
      let wAfterAnd := prev.wOut + 1
      let chAnd : MonotoneChain w wAfterAnd := prev.chain.snoc gAnd
      let wAnd : Fin wAfterAnd := Fin.last prev.wOut
      let oldCur : Fin wAfterAnd := (Fin.castLE hLe (dp idxCur)).castSucc
      let gOr : MonotoneGate wAfterAnd := .orWire oldCur wAnd
      let wAfterOr := wAfterAnd + 1
      let chOr : MonotoneChain w wAfterOr := chAnd.snoc gOr
      let wOr : Fin wAfterOr := Fin.last wAfterAnd
      { wOut := wAfterOr
        chain := chOr
        payload := fun r =>
          if r.val = m + 1 then wOr
          else (prev.payload r).castSucc.castSucc }

theorem dpInnerLoop_len {K : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ K) {w : ℕ} (u : Fin w) (dp : Fin (K + 1) → Fin w),
      monotoneChainLen (dpInnerLoop m hm u dp).chain = 2 * m
  | 0, _, _, _, _ => by simp [dpInnerLoop, monotoneChainLen]
  | m + 1, hm, _, u, dp => by
      simp only [dpInnerLoop, monotoneChainLen]
      rw [dpInnerLoop_len m (Nat.le_of_succ_le hm) u dp]
      omega

theorem dpInnerLoop_spec {K : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ K) {w : ℕ} (u : Fin w) (dp : Fin (K + 1) → Fin w)
      (env : Fin w → Bool) (c : ℕ),
      (∀ r : Fin (K + 1), env (dp r) = decide (r.val ≤ c)) →
      ∀ r : Fin (K + 1), r.val ≤ m →
        evalMonotoneChain (dpInnerLoop m hm u dp).chain env
          ((dpInnerLoop m hm u dp).payload r) =
            decide (r.val ≤ c + (if env u = true then 1 else 0))
  | 0, _, _, u, dp, env, c, hdp, r, hr => by
      have hrZero : r.val = 0 := by omega
      simp only [dpInnerLoop, evalMonotoneChain]
      rw [hdp r, hrZero]
      simp
  | m + 1, hm, _, u, dp, env, c, hdp, r, hr => by
      by_cases hEq : r.val = m + 1
      · simp only [dpInnerLoop, hEq, ↓reduceIte, evalMonotoneChain, Fin.snoc_last,
          evalMonotoneGate, Fin.snoc_castSucc]
        rw [evalMonotoneChain_castLE, evalMonotoneChain_castLE, evalMonotoneChain_castLE]
        rw [hdp ⟨m + 1, Nat.lt_succ_of_le hm⟩,
            hdp ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩]
        dsimp
        cases env u
        · simp
        · by_cases hmc : m ≤ c
          · have hSucc : m + 1 ≤ c + 1 := Nat.succ_le_succ hmc
            simp [hmc, hSucc]
          · have hNotC : ¬ (m + 1 ≤ c) := by omega
            have hNotSucc : ¬ (m + 1 ≤ c + 1) := by omega
            simp [hmc, hNotC, hNotSucc]
      · have hLeM : r.val ≤ m := by omega
        simp only [dpInnerLoop, hEq, ↓reduceIte, evalMonotoneChain, Fin.snoc_castSucc]
        exact dpInnerLoop_spec m (Nat.le_of_succ_le hm) u dp env c hdp r hLeM

/-- Dynamic-programming monotone sub-DAG computing `decide (r.val ≤ listTrueCount env ws)` for all
`r : Fin (K + 1)` simultaneously using `2 * ws.length * K` monotone gates. -/
def dpThresholdList {w : ℕ} (K : ℕ) (wFalse wTrue : Fin w) :
    List (Fin w) → MonoExt w (fun w' => Fin (K + 1) → Fin w')
  | [] =>
      { wOut := w
        chain := .nil w
        payload := fun r => if r.val = 0 then wTrue else wFalse }
  | u :: rest =>
      let sub := dpThresholdList K wFalse wTrue rest
      let uLifted : Fin sub.wOut := Fin.castLE (monotoneChain_le sub.chain) u
      let step := dpInnerLoop K le_rfl uLifted sub.payload
      { wOut := step.wOut
        chain := transMonotoneChain sub.chain step.chain
        payload := step.payload }

theorem dpThresholdList_len {w : ℕ} (K : ℕ) (wFalse wTrue : Fin w) :
    ∀ (ws : List (Fin w)),
      monotoneChainLen (dpThresholdList K wFalse wTrue ws).chain = 2 * ws.length * K
  | [] => by simp [dpThresholdList, monotoneChainLen]
  | u :: rest => by
      simp only [dpThresholdList, monotoneChainLen_trans, List.length_cons]
      rw [dpThresholdList_len K wFalse wTrue rest, dpInnerLoop_len]
      ring

theorem dpThresholdList_spec {w : ℕ} (K : ℕ) (wFalse wTrue : Fin w) (env : Fin w → Bool)
    (hF : env wFalse = false) (hT : env wTrue = true) :
    ∀ (ws : List (Fin w)) (r : Fin (K + 1)),
      evalMonotoneChain (dpThresholdList K wFalse wTrue ws).chain env
        ((dpThresholdList K wFalse wTrue ws).payload r) =
          decide (r.val ≤ listTrueCount env ws)
  | [], r => by
      simp only [dpThresholdList, evalMonotoneChain, listTrueCount, List.filter_nil,
        List.length_nil]
      by_cases hr : r.val = 0
      · simp [hr, hT]
      · have hpos : ¬ (r.val ≤ 0) := by omega
        simp [hr, hF, hpos]
  | u :: rest, r => by
      simp only [dpThresholdList]
      rw [evalMonotoneChain_trans]
      let sub := dpThresholdList K wFalse wTrue rest
      have hSubSpec : ∀ q : Fin (K + 1),
          evalMonotoneChain sub.chain env (sub.payload q) =
            decide (q.val ≤ listTrueCount env rest) :=
        dpThresholdList_spec K wFalse wTrue env hF hT rest
      have hStep :=
        dpInnerLoop_spec K le_rfl
          (Fin.castLE (monotoneChain_le sub.chain) u) sub.payload
          (evalMonotoneChain sub.chain env)
          (listTrueCount env rest) hSubSpec r (Nat.le_of_lt_succ r.isLt)
      rw [evalMonotoneChain_castLE sub.chain env u] at hStep
      have hCount :
          listTrueCount env (u :: rest) =
            listTrueCount env rest + (if env u = true then 1 else 0) := by
        unfold listTrueCount
        cases hEnvU : env u <;> simp [hEnvU]
      rw [hCount]
      exact hStep

/-! ## Section 4: Berkowitz–Valiant General-DAG-to-Monotone-DAG Slice Compiler -/

private lemma listTrueCount_allInputs {n w : ℕ} (env : Fin w → Bool)
    (inWire : Fin n → Fin w) (x : BoolVec n)
    (hIn : ∀ i : Fin n, env (inWire i) = x i) :
    listTrueCount env ((List.finRange n).map inWire) = hammingWeight x := by
  unfold listTrueCount hammingWeight trueCoords
  rw [List.filter_map, List.length_map]
  have hFn : env ∘ inWire = x := by
    funext i; exact hIn i
  rw [hFn]
  have hNodup : ((List.finRange n).filter x).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hNodup]
  congr 1
  ext i
  simp

private lemma listTrueCount_puncturedInputs {n w : ℕ} (env : Fin w → Bool)
    (inWire : Fin n → Fin w) (x : BoolVec n)
    (hIn : ∀ j : Fin n, env (inWire j) = x j) (i : Fin n) :
    listTrueCount env (((List.finRange n).filter (fun j => decide (j ≠ i))).map inWire) =
      ((trueCoords x).erase i).card := by
  unfold listTrueCount
  rw [List.filter_map, List.length_map, List.filter_filter]
  have hFn : (fun j => (env ∘ inWire) j && decide (j ≠ i)) =
      (fun j => x j && decide (j ≠ i)) := by
    funext j; simp [hIn j]
  rw [hFn]
  have hNodup : ((List.finRange n).filter (fun j => x j && decide (j ≠ i))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hNodup]
  congr 1
  ext j
  simp [trueCoords, and_comm]

private lemma decide_punctured_eq_not_on_slice {n : ℕ} (k : ℕ) (x : BoolVec n)
    (hWt : hammingWeight x = k) (i : Fin n) :
    decide (k ≤ ((trueCoords x).erase i).card) = !(x i) := by
  by_cases hxi : x i = true
  · have hMem : i ∈ trueCoords x := by simp [trueCoords, hxi]
    have hPos : 1 ≤ k := by
      rw [← hWt]
      exact Finset.card_pos.mpr ⟨i, hMem⟩
    have hErase : ((trueCoords x).erase i).card = k - 1 := by
      rw [Finset.card_erase_of_mem hMem]
      exact congrArg (· - 1) hWt
    rw [hErase, hxi]
    have hNotLe : ¬ (k ≤ k - 1) := by omega
    simp [hNotLe]
  · have hFalse : x i = false := Bool.eq_false_iff.mpr hxi
    have hNotMem : i ∉ trueCoords x := by simp [trueCoords, hFalse]
    have hErase : (trueCoords x).erase i = trueCoords x := Finset.erase_eq_of_notMem hNotMem
    rw [hErase, hFalse]
    change decide (k ≤ hammingWeight x) = !false
    rw [hWt]
    simp

/-- Sequentially builds punctured pseudo-complement wires `THR_k^{n-1}(x_{-i})` for every `i` in
`idxs : List (Fin n)`, keeping earlier coordinate handles untouched. -/
def buildPuncturedPseudoComplements {n : ℕ} (k : ℕ) :
    (idxs : List (Fin n)) → {w : ℕ} → (wFalse wTrue : Fin w) →
      (inWire curNeg : Fin n → Fin w) →
      MonoExt w (fun w' => Fin n → Fin w')
  | [], w, _, _, _, curNeg =>
      { wOut := w
        chain := .nil w
        payload := curNeg }
  | i :: rest, _, wFalse, wTrue, inWire, curNeg =>
      let puncList := ((List.finRange n).filter (fun j => decide (j ≠ i))).map inWire
      let dp := dpThresholdList k wFalse wTrue puncList
      let hLe := monotoneChain_le dp.chain
      let wOutI : Fin dp.wOut := dp.payload ⟨k, Nat.lt_succ_self k⟩
      let nextNeg : Fin n → Fin dp.wOut := fun j =>
        if j = i then wOutI else Fin.castLE hLe (curNeg j)
      let nextIn : Fin n → Fin dp.wOut := fun j => Fin.castLE hLe (inWire j)
      let tailExt :=
        buildPuncturedPseudoComplements k rest
          (Fin.castLE hLe wFalse) (Fin.castLE hLe wTrue) nextIn nextNeg
      { wOut := tailExt.wOut
        chain := transMonotoneChain dp.chain tailExt.chain
        payload := tailExt.payload }

theorem buildPuncturedPseudoComplements_len {n : ℕ} (k : ℕ) :
    ∀ (idxs : List (Fin n)) {w : ℕ} (wFalse wTrue : Fin w) (inWire curNeg : Fin n → Fin w),
      monotoneChainLen
        (buildPuncturedPseudoComplements k idxs wFalse wTrue inWire curNeg).chain ≤
          2 * idxs.length * n * k
  | [], _, _, _, _, _ => by simp [buildPuncturedPseudoComplements, monotoneChainLen]
  | i :: rest, _, wFalse, wTrue, inWire, curNeg => by
      let puncList := ((List.finRange n).filter (fun j => decide (j ≠ i))).map inWire
      let dp := dpThresholdList k wFalse wTrue puncList
      let hLe := monotoneChain_le dp.chain
      let nextNeg : Fin n → Fin dp.wOut := fun j =>
        if j = i then dp.payload ⟨k, Nat.lt_succ_self k⟩ else Fin.castLE hLe (curNeg j)
      let nextIn : Fin n → Fin dp.wOut := fun j => Fin.castLE hLe (inWire j)
      have hSub := dpThresholdList_len k wFalse wTrue puncList
      have hListLen : puncList.length ≤ n := by
        dsimp [puncList]
        rw [List.length_map]
        exact le_trans (List.length_filter_le _ _) (by simp)
      have hStepLe : monotoneChainLen dp.chain ≤ 2 * n * k := by
        dsimp [dp]
        rw [hSub]
        exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hListLen)
      have hTail :=
        buildPuncturedPseudoComplements_len k rest
          (Fin.castLE hLe wFalse) (Fin.castLE hLe wTrue) nextIn nextNeg
      have hArith : 2 * n * k + 2 * rest.length * n * k = 2 * (rest.length + 1) * n * k := by ring
      change monotoneChainLen (transMonotoneChain dp.chain
        (buildPuncturedPseudoComplements k rest
          (Fin.castLE hLe wFalse) (Fin.castLE hLe wTrue) nextIn nextNeg).chain) ≤
        2 * (rest.length + 1) * n * k
      rw [monotoneChainLen_trans]
      omega

theorem buildPuncturedPseudoComplements_spec {n : ℕ} (k : ℕ) :
    ∀ (idxs : List (Fin n)) {w : ℕ} (wFalse wTrue : Fin w) (inWire curNeg : Fin n → Fin w)
      (env : Fin w → Bool) (x : BoolVec n),
      env wFalse = false → env wTrue = true →
      (∀ j : Fin n, env (inWire j) = x j) →
      hammingWeight x = k →
      ∀ j : Fin n,
        evalMonotoneChain
          (buildPuncturedPseudoComplements k idxs wFalse wTrue inWire curNeg).chain env
          ((buildPuncturedPseudoComplements k idxs wFalse wTrue inWire curNeg).payload j) =
            (if j ∈ idxs then !(x j) else env (curNeg j))
  | [], _, _, _, _, curNeg, env, _, _, _, _, _, j => by
      simp [buildPuncturedPseudoComplements, evalMonotoneChain]
  | i :: rest, _, wFalse, wTrue, inWire, curNeg, env, x, hF, hT, hIn, hWt, j => by
      dsimp [buildPuncturedPseudoComplements]
      rw [evalMonotoneChain_trans]
      let puncList := ((List.finRange n).filter (fun q => decide (q ≠ i))).map inWire
      let dp := dpThresholdList k wFalse wTrue puncList
      let hLe := monotoneChain_le dp.chain
      have hFDp : evalMonotoneChain dp.chain env (Fin.castLE hLe wFalse) = false := by
        rw [evalMonotoneChain_castLE]; exact hF
      have hTDp : evalMonotoneChain dp.chain env (Fin.castLE hLe wTrue) = true := by
        rw [evalMonotoneChain_castLE]; exact hT
      have hInDp : ∀ q : Fin n, evalMonotoneChain dp.chain env (Fin.castLE hLe (inWire q)) = x q := by
        intro q; rw [evalMonotoneChain_castLE]; exact hIn q
      have hTail :=
        buildPuncturedPseudoComplements_spec k rest
          (Fin.castLE hLe wFalse) (Fin.castLE hLe wTrue)
          (fun q => Fin.castLE hLe (inWire q))
          (fun q => if q = i then dp.payload ⟨k, Nat.lt_succ_self k⟩
                    else Fin.castLE hLe (curNeg q))
          (evalMonotoneChain dp.chain env) x hFDp hTDp hInDp hWt j
      rw [hTail]
      by_cases hjRest : j ∈ rest
      · have hjCons : j ∈ i :: rest := List.mem_cons_of_mem i hjRest
        simp [hjRest, hjCons]
      · by_cases hji : j = i
        · subst hji
          have hjCons : j ∈ j :: rest := List.mem_cons_self
          simp only [hjRest, ↓reduceIte, hjCons]
          have hDpVal := dpThresholdList_spec k wFalse wTrue env hF hT puncList
            ⟨k, Nat.lt_succ_self k⟩
          dsimp [dp]
          rw [hDpVal, listTrueCount_puncturedInputs env inWire x hIn j]
          exact decide_punctured_eq_not_on_slice k x hWt j
        · have hjNotCons : j ∉ i :: rest := by simp [hjRest, hji]
          simp only [hjRest, hji, ↓reduceIte, hjNotCons]
          exact evalMonotoneChain_castLE dp.chain env (curNeg j)

/-- Dual-rail De Morgan simulation of an unrestricted general DAG `C : GeneralChain n wGen` inside
a purely monotone DAG, adding at most `2 * generalChainLen C` monotone gates. -/
def dualRailSimulate {n : ℕ} :
    {wGen : ℕ} → (C : GeneralChain n wGen) →
      {w₀ : ℕ} → (wFalse wTrue : Fin w₀) → (posIn negIn : Fin n → Fin w₀) →
      MonoExt w₀ (fun w' => (Fin wGen → Fin w') × (Fin wGen → Fin w'))
  | _, .nil _, w₀, _, _, posIn, negIn =>
      { wOut := w₀
        chain := .nil w₀
        payload := (posIn, negIn) }
  | _, .snoc C' g, _, wFalse, wTrue, posIn, negIn =>
      let sub := dualRailSimulate C' wFalse wTrue posIn negIn
      let hLe := monotoneChain_le sub.chain
      let wF : Fin sub.wOut := Fin.castLE hLe wFalse
      let wT : Fin sub.wOut := Fin.castLE hLe wTrue
      let pMap := sub.payload.1
      let nMap := sub.payload.2
      match g with
      | .const b =>
          { wOut := sub.wOut
            chain := sub.chain
            payload :=
              (Fin.snoc pMap (if b then wT else wF),
               Fin.snoc nMap (if b then wF else wT)) }
      | .notWire u =>
          { wOut := sub.wOut
            chain := sub.chain
            payload := (Fin.snoc pMap (nMap u), Fin.snoc nMap (pMap u)) }
      | .andWire u v =>
          let ch₁ := sub.chain.snoc (.andWire (pMap u) (pMap v))
          let wPos : Fin (sub.wOut + 1) := Fin.last sub.wOut
          let ch₂ := ch₁.snoc (.orWire (nMap u).castSucc (nMap v).castSucc)
          let wNeg : Fin (sub.wOut + 2) := Fin.last (sub.wOut + 1)
          { wOut := sub.wOut + 2
            chain := ch₂
            payload :=
              (Fin.snoc (fun q => (pMap q).castSucc.castSucc) wPos.castSucc,
               Fin.snoc (fun q => (nMap q).castSucc.castSucc) wNeg) }
      | .orWire u v =>
          let ch₁ := sub.chain.snoc (.orWire (pMap u) (pMap v))
          let wPos : Fin (sub.wOut + 1) := Fin.last sub.wOut
          let ch₂ := ch₁.snoc (.andWire (nMap u).castSucc (nMap v).castSucc)
          let wNeg : Fin (sub.wOut + 2) := Fin.last (sub.wOut + 1)
          { wOut := sub.wOut + 2
            chain := ch₂
            payload :=
              (Fin.snoc (fun q => (pMap q).castSucc.castSucc) wPos.castSucc,
               Fin.snoc (fun q => (nMap q).castSucc.castSucc) wNeg) }

theorem dualRailSimulate_len {n : ℕ} :
    ∀ {wGen : ℕ} (C : GeneralChain n wGen)
      {w₀ : ℕ} (wFalse wTrue : Fin w₀) (posIn negIn : Fin n → Fin w₀),
      monotoneChainLen (dualRailSimulate C wFalse wTrue posIn negIn).chain ≤
        2 * generalChainLen C
  | _, .nil _, _, _, _, _, _ => by simp [dualRailSimulate, monotoneChainLen, generalChainLen]
  | _, .snoc C' g, _, wFalse, wTrue, posIn, negIn => by
      have ih := dualRailSimulate_len C' wFalse wTrue posIn negIn
      cases g <;> simp only [dualRailSimulate, monotoneChainLen, generalChainLen] <;> omega

theorem dualRailSimulate_spec {n : ℕ} :
    ∀ {wGen : ℕ} (C : GeneralChain n wGen)
      {w₀ : ℕ} (wFalse wTrue : Fin w₀) (posIn negIn : Fin n → Fin w₀)
      (env : Fin w₀ → Bool) (x : BoolVec n),
      env wFalse = false → env wTrue = true →
      (∀ i : Fin n, env (posIn i) = x i) →
      (∀ i : Fin n, env (negIn i) = !(x i)) →
      ∀ u : Fin wGen,
        evalMonotoneChain (dualRailSimulate C wFalse wTrue posIn negIn).chain env
          ((dualRailSimulate C wFalse wTrue posIn negIn).payload.1 u) =
            evalGeneralChain C x u ∧
        evalMonotoneChain (dualRailSimulate C wFalse wTrue posIn negIn).chain env
          ((dualRailSimulate C wFalse wTrue posIn negIn).payload.2 u) =
            !(evalGeneralChain C x u)
  | _, .nil _, _, _, _, posIn, negIn, env, x, _, _, hPos, hNeg, u => by
      simp only [dualRailSimulate, evalMonotoneChain, evalGeneralChain]
      exact ⟨hPos u, hNeg u⟩
  | _, .snoc C' g, _, wFalse, wTrue, posIn, negIn, env, x, hF, hT, hPos, hNeg, u => by
      let sub := dualRailSimulate C' wFalse wTrue posIn negIn
      let hLe := monotoneChain_le sub.chain
      have ih := dualRailSimulate_spec C' wFalse wTrue posIn negIn env x hF hT hPos hNeg
      have hFSub : evalMonotoneChain sub.chain env (Fin.castLE hLe wFalse) = false := by
        rw [evalMonotoneChain_castLE]; exact hF
      have hTSub : evalMonotoneChain sub.chain env (Fin.castLE hLe wTrue) = true := by
        rw [evalMonotoneChain_castLE]; exact hT
      cases g with
      | const b =>
          refine Fin.lastCases ?_ ?_ u
          · dsimp [dualRailSimulate]
            simp only [Fin.snoc_last, evalGeneralChain, evalGeneralGate]
            dsimp [sub, hLe] at hFSub hTSub
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hFSub, by rw [hTSub]; rfl⟩
            · simp only [↓reduceIte]
              exact ⟨hTSub, by rw [hFSub]; rfl⟩
          · intro q
            dsimp [dualRailSimulate]
            simp only [Fin.snoc_castSucc, evalGeneralChain]
            exact ih q
      | notWire a =>
          refine Fin.lastCases ?_ ?_ u
          · dsimp [dualRailSimulate]
            simp only [Fin.snoc_last, evalGeneralChain, evalGeneralGate]
            have hA := ih a
            exact ⟨hA.2, by rw [hA.1, Bool.not_not]⟩
          · intro q
            dsimp [dualRailSimulate]
            simp only [Fin.snoc_castSucc, evalGeneralChain]
            exact ih q
      | andWire a b =>
          refine Fin.lastCases ?_ ?_ u
          · dsimp [dualRailSimulate]
            simp only [Fin.snoc_last, evalMonotoneChain, Fin.snoc_castSucc, evalMonotoneGate,
              evalGeneralChain, evalGeneralGate]
            have hA := ih a
            have hB := ih b
            rw [hA.1, hB.1, hA.2, hB.2, Bool.not_and]
            exact ⟨rfl, rfl⟩
          · intro q
            dsimp [dualRailSimulate]
            simp only [Fin.snoc_castSucc, evalMonotoneChain, evalGeneralChain]
            exact ih q
      | orWire a b =>
          refine Fin.lastCases ?_ ?_ u
          · dsimp [dualRailSimulate]
            simp only [Fin.snoc_last, evalMonotoneChain, Fin.snoc_castSucc, evalMonotoneGate,
              evalGeneralChain, evalGeneralGate]
            have hA := ih a
            have hB := ih b
            rw [hA.1, hB.1, hA.2, hB.2, Bool.not_or]
            exact ⟨rfl, rfl⟩
          · intro q
            dsimp [dualRailSimulate]
            simp only [Fin.snoc_castSucc, evalMonotoneChain, evalGeneralChain]
            exact ih q

/-- **Berkowitz–Valiant Non-Weakening General-DAG-to-Monotone-DAG Slice Reduction**:
Every unrestricted Boolean DAG `C : GeneralChain n wGen` of `s = generalChainLen C` internal gates
(with output wire `outWire : Fin wGen`) compiles for every `k` into an explicit purely monotone
straight-line DAG `M : MonotoneChain n wMono` (`monotoneChainLen M ≤ 2 * s + 2 * n * (k + 1) +
2 * n * n * k + 4`) computing `sliceFun k (fun x => evalGeneralChain C x outWire)` on all `2 ^ n`
Boolean inputs `x : BoolVec n`. -/
theorem generalChain_to_monotoneChain_slice {n wGen : ℕ}
    (C : GeneralChain n wGen) (outWire : Fin wGen) (k : ℕ) :
    ∃ (wMono : ℕ) (M : MonotoneChain n wMono) (monoOut : Fin wMono),
      monotoneChainLen M ≤
        2 * generalChainLen C + 2 * n * (k + 1) + 2 * n * n * k + 4 ∧
      ∀ x : BoolVec n,
        evalMonotoneChain M x monoOut =
          sliceFun k (fun y => evalGeneralChain C y outWire) x := by
  let chConst : MonotoneChain n (n + 2) :=
    ((MonotoneChain.nil n).snoc (.const false)).snoc (.const true)
  let wF₀ : Fin (n + 2) := (Fin.last n).castSucc
  let wT₀ : Fin (n + 2) := Fin.last (n + 1)
  let in₀ : Fin n → Fin (n + 2) := fun i => i.castSucc.castSucc

  let dpFull := dpThresholdList (k + 1) wF₀ wT₀ ((List.finRange n).map in₀)
  let ch₁ := transMonotoneChain chConst dpFull.chain
  let hLe₁ := monotoneChain_le dpFull.chain
  let wF₁ : Fin dpFull.wOut := Fin.castLE hLe₁ wF₀
  let wT₁ : Fin dpFull.wOut := Fin.castLE hLe₁ wT₀
  let in₁ : Fin n → Fin dpFull.wOut := fun i => Fin.castLE hLe₁ (in₀ i)
  let wThrK₁ : Fin dpFull.wOut := dpFull.payload ⟨k, by omega⟩
  let wThrKSucc₁ : Fin dpFull.wOut := dpFull.payload ⟨k + 1, by omega⟩

  let punc := buildPuncturedPseudoComplements k (List.finRange n) wF₁ wT₁ in₁ (fun _ => wF₁)
  let ch₂ := transMonotoneChain ch₁ punc.chain
  let hLe₂ := monotoneChain_le punc.chain
  let wF₂ : Fin punc.wOut := Fin.castLE hLe₂ wF₁
  let wT₂ : Fin punc.wOut := Fin.castLE hLe₂ wT₁
  let in₂ : Fin n → Fin punc.wOut := fun i => Fin.castLE hLe₂ (in₁ i)
  let neg₂ : Fin n → Fin punc.wOut := punc.payload
  let wThrK₂ : Fin punc.wOut := Fin.castLE hLe₂ wThrK₁
  let wThrKSucc₂ : Fin punc.wOut := Fin.castLE hLe₂ wThrKSucc₁

  let dr := dualRailSimulate C wF₂ wT₂ in₂ neg₂
  let ch₃ := transMonotoneChain ch₂ dr.chain
  let hLe₃ := monotoneChain_le dr.chain
  let wPosOut : Fin dr.wOut := dr.payload.1 outWire
  let wThrK₃ : Fin dr.wOut := Fin.castLE hLe₃ wThrK₂
  let wThrKSucc₃ : Fin dr.wOut := Fin.castLE hLe₃ wThrKSucc₂

  let ch₄ := ch₃.snoc (.andWire wPosOut wThrK₃)
  let wConj : Fin (dr.wOut + 1) := Fin.last dr.wOut
  let ch₅ := ch₄.snoc (.orWire wConj wThrKSucc₃.castSucc)
  let wFinal : Fin (dr.wOut + 2) := Fin.last (dr.wOut + 1)

  refine ⟨dr.wOut + 2, ch₅, wFinal, ?_, ?_⟩
  · have hLenConst : monotoneChainLen chConst = 2 := by simp [chConst, monotoneChainLen]
    have hLenDp : monotoneChainLen dpFull.chain = 2 * n * (k + 1) := by
      dsimp [dpFull]
      rw [dpThresholdList_len]
      simp
    have hLenPunc : monotoneChainLen punc.chain ≤ 2 * n * n * k := by
      have h := buildPuncturedPseudoComplements_len k (List.finRange n) wF₁ wT₁ in₁ (fun _ => wF₁)
      simpa [punc] using h
    have hLenDr : monotoneChainLen dr.chain ≤ 2 * generalChainLen C :=
      dualRailSimulate_len C wF₂ wT₂ in₂ neg₂
    have hTotal :
        monotoneChainLen ch₅ =
          monotoneChainLen chConst + monotoneChainLen dpFull.chain +
            monotoneChainLen punc.chain + monotoneChainLen dr.chain + 2 := by
      simp [ch₅, ch₄, ch₃, ch₂, ch₁, monotoneChainLen, monotoneChainLen_trans]
    omega
  · intro x
    let env₀ := evalMonotoneChain chConst x
    have hF₀ : env₀ wF₀ = false := by simp [env₀, chConst, wF₀, evalMonotoneChain, evalMonotoneGate]
    have hT₀ : env₀ wT₀ = true := by simp [env₀, chConst, wT₀, evalMonotoneChain, evalMonotoneGate]
    have hIn₀ : ∀ i : Fin n, env₀ (in₀ i) = x i := by
      intro i; simp [env₀, chConst, in₀, evalMonotoneChain]

    let env₁ := evalMonotoneChain ch₁ x
    have hEnv₁ : env₁ = evalMonotoneChain dpFull.chain env₀ :=
      evalMonotoneChain_trans chConst x dpFull.chain
    have hF₁ : env₁ wF₁ = false := by
      rw [hEnv₁]; exact (evalMonotoneChain_castLE dpFull.chain env₀ wF₀).trans hF₀
    have hT₁ : env₁ wT₁ = true := by
      rw [hEnv₁]; exact (evalMonotoneChain_castLE dpFull.chain env₀ wT₀).trans hT₀
    have hIn₁ : ∀ i : Fin n, env₁ (in₁ i) = x i := by
      intro i; rw [hEnv₁]; exact (evalMonotoneChain_castLE dpFull.chain env₀ (in₀ i)).trans (hIn₀ i)
    have hThrK₁ : env₁ wThrK₁ = decide (k ≤ hammingWeight x) := by
      rw [hEnv₁]
      have hSpec := dpThresholdList_spec (k + 1) wF₀ wT₀ env₀ hF₀ hT₀ ((List.finRange n).map in₀)
        ⟨k, by omega⟩
      rw [listTrueCount_allInputs env₀ in₀ x hIn₀] at hSpec
      exact hSpec
    have hThrKSucc₁ : env₁ wThrKSucc₁ = decide (k + 1 ≤ hammingWeight x) := by
      rw [hEnv₁]
      have hSpec := dpThresholdList_spec (k + 1) wF₀ wT₀ env₀ hF₀ hT₀ ((List.finRange n).map in₀)
        ⟨k + 1, by omega⟩
      rw [listTrueCount_allInputs env₀ in₀ x hIn₀] at hSpec
      exact hSpec

    let env₂ := evalMonotoneChain ch₂ x
    have hEnv₂ : env₂ = evalMonotoneChain punc.chain env₁ :=
      evalMonotoneChain_trans ch₁ x punc.chain
    have hF₂ : env₂ wF₂ = false := by
      rw [hEnv₂]; exact (evalMonotoneChain_castLE punc.chain env₁ wF₁).trans hF₁
    have hT₂ : env₂ wT₂ = true := by
      rw [hEnv₂]; exact (evalMonotoneChain_castLE punc.chain env₁ wT₁).trans hT₁
    have hIn₂ : ∀ i : Fin n, env₂ (in₂ i) = x i := by
      intro i; rw [hEnv₂]; exact (evalMonotoneChain_castLE punc.chain env₁ (in₁ i)).trans (hIn₁ i)
    have hThrK₂ : env₂ wThrK₂ = decide (k ≤ hammingWeight x) := by
      rw [hEnv₂]; exact (evalMonotoneChain_castLE punc.chain env₁ wThrK₁).trans hThrK₁
    have hThrKSucc₂ : env₂ wThrKSucc₂ = decide (k + 1 ≤ hammingWeight x) := by
      rw [hEnv₂]; exact (evalMonotoneChain_castLE punc.chain env₁ wThrKSucc₁).trans hThrKSucc₁

    let env₃ := evalMonotoneChain ch₃ x
    have hEnv₃ : env₃ = evalMonotoneChain dr.chain env₂ :=
      evalMonotoneChain_trans ch₂ x dr.chain
    have hThrK₃ : env₃ wThrK₃ = decide (k ≤ hammingWeight x) := by
      rw [hEnv₃]; exact (evalMonotoneChain_castLE dr.chain env₂ wThrK₂).trans hThrK₂
    have hThrKSucc₃ : env₃ wThrKSucc₃ = decide (k + 1 ≤ hammingWeight x) := by
      rw [hEnv₃]; exact (evalMonotoneChain_castLE dr.chain env₂ wThrKSucc₂).trans hThrKSucc₂

    have hFinalEval :
        evalMonotoneChain ch₅ x wFinal = ((env₃ wPosOut && env₃ wThrK₃) || env₃ wThrKSucc₃) := by
      simp [ch₅, ch₄, wFinal, wConj, env₃, evalMonotoneChain, evalMonotoneGate]
    rw [hFinalEval, hThrK₃, hThrKSucc₃, sliceFun_eq_monotoneComb]

    by_cases hlt : hammingWeight x < k
    · have hnk : ¬ (k ≤ hammingWeight x) := by omega
      have hnkSucc : ¬ (k + 1 ≤ hammingWeight x) := by omega
      simp [hnk, hnkSucc]
    · by_cases heq : hammingWeight x = k
      · have hNeg₂ : ∀ i : Fin n, env₂ (neg₂ i) = !(x i) := by
          intro i
          rw [hEnv₂]
          have hPunc :=
            buildPuncturedPseudoComplements_spec k (List.finRange n) wF₁ wT₁ in₁ (fun _ => wF₁)
              env₁ x hF₁ hT₁ hIn₁ heq i
          simpa [List.mem_finRange] using hPunc
        have hDrOut : env₃ wPosOut = evalGeneralChain C x outWire := by
          rw [hEnv₃]
          exact (dualRailSimulate_spec C wF₂ wT₂ in₂ neg₂ env₂ x hF₂ hT₂ hIn₂ hNeg₂ outWire).1
        rw [hDrOut]
      · have hkSucc : k + 1 ≤ hammingWeight x := by omega
        simp [hkSucc]

/-! ## Section 5: Razborov Bounded-Width Monotone Approximator Obstruction on Slice Functions -/

/-- Evaluates a monotone DNF given as a finite family `terms` of variable subsets. -/
def evalMonotoneDnf {n : ℕ} (terms : Finset (Finset (Fin n))) (x : BoolVec n) : Bool :=
  decide (∃ T ∈ terms, ∀ i ∈ T, x i = true)

/-- Exact Hamming slice `{x ∈ BoolVec n | hammingWeight x = k}`. -/
def exactHammingSlice (n k : ℕ) : Finset (BoolVec n) :=
  Finset.univ.filter (fun x : BoolVec n => hammingWeight x = k)

/-- Negative boundary slice `{y ∈ BoolVec n | hammingWeight y = k - 1}` (on every element of which
`sliceFun k f y = false` whenever `1 ≤ k`). -/
def negSliceBoundary (n k : ℕ) : Finset (BoolVec n) :=
  exactHammingSlice n (k - 1)

@[simp]
theorem mem_exactHammingSlice {n k : ℕ} {x : BoolVec n} :
    x ∈ exactHammingSlice n k ↔ hammingWeight x = k := by
  simp [exactHammingSlice]

@[simp]
theorem mem_negSliceBoundary {n k : ℕ} {y : BoolVec n} :
    y ∈ negSliceBoundary n k ↔ hammingWeight y = k - 1 := by
  simp [negSliceBoundary]

theorem sliceFun_eq_false_on_negSliceBoundary {n k : ℕ} (hk : 1 ≤ k)
    (f : BoolVec n → Bool) {y : BoolVec n} (hy : y ∈ negSliceBoundary n k) :
    sliceFun k f y = false := by
  have hWt : hammingWeight y = k - 1 := mem_negSliceBoundary.mp hy
  have hlt : hammingWeight y < k := by omega
  simp [sliceFun, hlt]

/-- Number of false negatives of `terms` on a positive weight-`k` test set `P`. -/
def falseNegCount {n : ℕ} (terms : Finset (Finset (Fin n))) (P : Finset (BoolVec n)) : ℕ :=
  (P.filter (fun x => evalMonotoneDnf terms x = false)).card

/-- Number of false positives of `terms` on the negative weight-`(k - 1)` boundary
`negSliceBoundary n k`. -/
def falsePosBoundaryCount {n : ℕ} (terms : Finset (Finset (Fin n))) (k : ℕ) : ℕ :=
  ((negSliceBoundary n k).filter (fun y => evalMonotoneDnf terms y = true)).card

/-- Sets coordinate `i` of `x` to `false`. -/
def flipBitOff {n : ℕ} (x : BoolVec n) (i : Fin n) : BoolVec n :=
  Function.update x i false

/-- Sets coordinate `i` of `y` to `true`. -/
def flipBitOn {n : ℕ} (y : BoolVec n) (i : Fin n) : BoolVec n :=
  Function.update y i true

private lemma trueCoords_flipBitOff {n : ℕ} (x : BoolVec n) (i : Fin n) :
    trueCoords (flipBitOff x i) = (trueCoords x).erase i := by
  ext j
  simp only [trueCoords, flipBitOff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, Function.update_apply]
  by_cases hji : j = i <;> simp [hji]

private lemma trueCoords_flipBitOn {n : ℕ} (y : BoolVec n) (i : Fin n) :
    trueCoords (flipBitOn y i) = insert i (trueCoords y) := by
  ext j
  simp only [trueCoords, flipBitOn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Function.update_apply]
  by_cases hji : j = i <;> simp [hji]

private lemma hammingWeight_flipBitOff_of_mem {n : ℕ} {x : BoolVec n} {i : Fin n}
    (hi : i ∈ trueCoords x) :
    hammingWeight (flipBitOff x i) = hammingWeight x - 1 := by
  unfold hammingWeight
  rw [trueCoords_flipBitOff, Finset.card_erase_of_mem hi]

private lemma hammingWeight_flipBitOn_of_mem {n : ℕ} {y : BoolVec n} {i : Fin n}
    (hi : i ∈ falseCoords y) :
    hammingWeight (flipBitOn y i) = hammingWeight y + 1 := by
  have hiNotTrue : i ∉ trueCoords y := by
    have hyi : y i = false := by simpa [falseCoords] using hi
    simp [trueCoords, hyi]
  unfold hammingWeight
  rw [trueCoords_flipBitOn, Finset.card_insert_of_notMem hiNotTrue]

private lemma boolLe_flipBitOff {n : ℕ} (x : BoolVec n) (i : Fin n) :
    BoolLe (flipBitOff x i) x := by
  intro j hj
  by_cases hji : j = i
  · subst hji; simp [flipBitOff] at hj
  · simpa [flipBitOff, hji] using hj

private lemma exists_unique_diff_of_cover {n k : ℕ} (hk : 1 ≤ k)
    {x y : BoolVec n} (hx : hammingWeight x = k) (hy : hammingWeight y = k - 1)
    (hLe : BoolLe y x) :
    ∃ i ∈ falseCoords y, x = flipBitOn y i := by
  have hSub : trueCoords y ⊆ trueCoords x := by
    intro j hj
    simp only [trueCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hLe j hj
  have hDiffCard : (trueCoords x \ trueCoords y).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub]
    change hammingWeight x - hammingWeight y = 1
    omega
  obtain ⟨i, hiEq⟩ := Finset.card_eq_one.mp hDiffCard
  have hiMem : i ∈ trueCoords x \ trueCoords y := by rw [hiEq]; exact Finset.mem_singleton_self i
  rw [Finset.mem_sdiff] at hiMem
  have hiFalse : i ∈ falseCoords y := by
    simp only [trueCoords, falseCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hiMem ⊢
    cases hyi : y i <;> simp_all
  refine ⟨i, hiFalse, ?_⟩
  have hSetEq : trueCoords x = insert i (trueCoords y) := by
    rw [← Finset.sdiff_union_of_subset hSub, hiEq, Finset.singleton_union]
  rw [← trueCoords_flipBitOn y i] at hSetEq
  funext j
  have hMem : j ∈ trueCoords x ↔ j ∈ trueCoords (flipBitOn y i) := by rw [hSetEq]
  simp only [trueCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
  by_cases hxj : x j = true <;> by_cases hfj : flipBitOn y i j = true
  · rw [hxj, hfj]
  · exfalso; exact hfj (hMem.mp hxj)
  · exfalso; exact hxj (hMem.mpr hfj)
  · rw [Bool.eq_false_iff.mpr hxj, Bool.eq_false_iff.mpr hfj]

/-- **Razborov Bounded-Width Monotone Approximator Double-Counting Obstruction**:
For every monotone DNF `terms` of term width at most `w` (`w < k ≤ n`) and every set `P` of
weight-`k` inputs, every input in `P` accepted by `terms` forces at least `k - w` false positives
in `negSliceBoundary n k` while each negative boundary input is covered by at most `n - k + 1`
weight-`k` inputs:
`(k - w) * (P.card - falseNegCount terms P) ≤ (n - k + 1) * falsePosBoundaryCount terms k`. -/
theorem razborov_slice_approximator_double_counting
    {n k w : ℕ} (hwk : w < k) (hkn : k ≤ n)
    (terms : Finset (Finset (Fin n)))
    (hWidth : ∀ T ∈ terms, T.card ≤ w)
    (P : Finset (BoolVec n))
    (hPWeight : ∀ x ∈ P, hammingWeight x = k) :
    (k - w) * (P.card - falseNegCount terms P) ≤
      (n - k + 1) * falsePosBoundaryCount terms k := by
  have hkPos : 1 ≤ k := by omega
  let Pacc := P.filter (fun x => evalMonotoneDnf terms x = true)
  let Nacc := (negSliceBoundary n k).filter (fun y => evalMonotoneDnf terms y = true)
  let E := (Pacc ×ˢ Nacc).filter (fun p => decide (BoolLe p.2 p.1))

  have hPaccCard : Pacc.card = P.card - falseNegCount terms P := by
    have hPart :
        Pacc.card + (P.filter (fun x => evalMonotoneDnf terms x = false)).card = P.card := by
      have hNot :
          P.filter (fun x => evalMonotoneDnf terms x = false) =
            P.filter (fun x => ¬ (evalMonotoneDnf terms x = true)) := by
        refine Finset.filter_congr (fun x _ => ?_)
        cases evalMonotoneDnf terms x <;> simp
      rw [hNot]
      exact Finset.card_filter_add_card_filter_not (fun x => evalMonotoneDnf terms x = true)
    unfold falseNegCount
    omega

  have hLower : (k - w) * Pacc.card ≤ E.card := by
    have hFiberSum :
        E.card = ∑ x ∈ Pacc, (Nacc.filter (fun y => decide (BoolLe y x) = true)).card := by
      dsimp [E]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hFiberSum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
    have hxAcc : evalMonotoneDnf terms x = true := (Finset.mem_filter.mp hx).2
    have hxWt : hammingWeight x = k := hPWeight x hxP
    simp only [evalMonotoneDnf, decide_eq_true_eq] at hxAcc
    obtain ⟨T, hTMem, hTSub⟩ := hxAcc
    have hTSubTrue : T ⊆ trueCoords x := by
      intro i hi
      simp [trueCoords, hTSub i hi]
    let candIdx := trueCoords x \ T
    have hCandCard : k - w ≤ candIdx.card := by
      dsimp [candIdx]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTSubTrue]
      have hTw := hWidth T hTMem
      change hammingWeight x - T.card ≥ k - w
      omega
    have hInj : Set.InjOn (flipBitOff x) candIdx := by
      intro i₁ hi₁ i₂ _ hEq
      have hi₁True : x i₁ = true := by
        have h := (Finset.mem_sdiff.mp hi₁).1
        simpa [trueCoords] using h
      have hAt₁ : flipBitOff x i₂ i₁ = false := by
        rw [← hEq]
        simp [flipBitOff]
      by_contra hne
      have hSame : flipBitOff x i₂ i₁ = x i₁ := by simp [flipBitOff, hne]
      rw [hSame, hi₁True] at hAt₁
      cases hAt₁
    have hImgSub : candIdx.image (flipBitOff x) ⊆
        Nacc.filter (fun y => decide (BoolLe y x) = true) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hiTrue : i ∈ trueCoords x := (Finset.mem_sdiff.mp hi).1
      have hiNotT : i ∉ T := (Finset.mem_sdiff.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨?_, decide_eq_true (boolLe_flipBitOff x i)⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_negSliceBoundary, hammingWeight_flipBitOff_of_mem hiTrue, hxWt]
      · simp only [evalMonotoneDnf, decide_eq_true_eq]
        refine ⟨T, hTMem, fun j hj => ?_⟩
        have hji : j ≠ i := fun hEq => hiNotT (hEq ▸ hj)
        simp [flipBitOff, hji, hTSub j hj]
    calc
      k - w ≤ candIdx.card := hCandCard
      _ = (candIdx.image (flipBitOff x)).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ (Nacc.filter (fun y => decide (BoolLe y x) = true)).card :=
        Finset.card_le_card hImgSub

  have hUpper : E.card ≤ (n - k + 1) * Nacc.card := by
    have hFiberSum :
        E.card = ∑ y ∈ Nacc, (Pacc.filter (fun x => decide (BoolLe y x) = true)).card := by
      dsimp [E]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hFiberSum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun y hy => ?_)
    have hyBound : y ∈ negSliceBoundary n k := (Finset.mem_filter.mp hy).1
    have hyWt : hammingWeight y = k - 1 := mem_negSliceBoundary.mp hyBound
    have hFalseCard : (falseCoords y).card = n - k + 1 := by
      have hSum := hammingWeight_add_falseCoords_card y
      omega
    have hSubImg :
        Pacc.filter (fun x => decide (BoolLe y x) = true) ⊆
          (falseCoords y).image (flipBitOn y) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxP : x ∈ P := (Finset.mem_filter.mp hx.1).1
      have hxWt : hammingWeight x = k := hPWeight x hxP
      have hLe : BoolLe y x := of_decide_eq_true hx.2
      obtain ⟨i, hiF, rfl⟩ := exists_unique_diff_of_cover hkPos hxWt hyWt hLe
      exact Finset.mem_image_of_mem (flipBitOn y) hiF
    calc
      (Pacc.filter (fun x => decide (BoolLe y x) = true)).card
          ≤ ((falseCoords y).image (flipBitOn y)).card := Finset.card_le_card hSubImg
      _ ≤ (falseCoords y).card := Finset.card_image_le
      _ = n - k + 1 := hFalseCard

  rw [← hPaccCard]
  exact le_trans hLower hUpper

/-- Exact bipartite incidence identity `k * |exactHammingSlice n k| = (n - k + 1) * |negSliceBoundary n k|`
for `1 ≤ k ≤ n`. -/
theorem mul_card_exactHammingSlice_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * (exactHammingSlice n k).card = (n - k + 1) * (negSliceBoundary n k).card := by
  let S := exactHammingSlice n k
  let B := negSliceBoundary n k
  let E := (S ×ˢ B).filter (fun p => decide (BoolLe p.2 p.1))
  have hLeft : E.card = k * S.card := by
    have hSum : E.card = ∑ x ∈ S, (B.filter (fun y => decide (BoolLe y x) = true)).card := by
      dsimp [E]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hSum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxWt : hammingWeight x = k := mem_exactHammingSlice.mp hx
    have hEqImg :
        B.filter (fun y => decide (BoolLe y x) = true) =
          (trueCoords x).image (flipBitOff x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hyB, hLeDec⟩
        have hyWt : hammingWeight y = k - 1 := mem_negSliceBoundary.mp hyB
        obtain ⟨i, hiF, hFlipOn⟩ :=
          exists_unique_diff_of_cover hk hxWt hyWt (of_decide_eq_true hLeDec)
        refine ⟨i, ?_, ?_⟩
        · rw [hFlipOn, trueCoords_flipBitOn]
          exact Finset.mem_insert_self i _
        · funext j
          rw [hFlipOn]
          by_cases hji : j = i
          · subst hji
            have hyi : y j = false := by simpa [falseCoords] using hiF
            simp [flipBitOff, flipBitOn, hyi]
          · simp [flipBitOff, flipBitOn, hji]
      · rintro ⟨i, hiT, rfl⟩
        refine ⟨?_, decide_eq_true (boolLe_flipBitOff x i)⟩
        dsimp [B]
        rw [mem_negSliceBoundary, hammingWeight_flipBitOff_of_mem hiT, hxWt]
    have hInj : Set.InjOn (flipBitOff x) (trueCoords x) := by
      intro i₁ hi₁ i₂ _ hEq
      have hi₁True : x i₁ = true := by simpa [trueCoords] using hi₁
      have hAt₁ : flipBitOff x i₂ i₁ = false := by rw [← hEq]; simp [flipBitOff]
      by_contra hne
      have hSame : flipBitOff x i₂ i₁ = x i₁ := by simp [flipBitOff, hne]
      rw [hSame, hi₁True] at hAt₁
      cases hAt₁
    rw [hEqImg, Finset.card_image_of_injOn hInj]
    exact hxWt
  have hRight : E.card = (n - k + 1) * B.card := by
    have hSum : E.card = ∑ y ∈ B, (S.filter (fun x => decide (BoolLe y x) = true)).card := by
      dsimp [E]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hSum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyWt : hammingWeight y = k - 1 := mem_negSliceBoundary.mp hy
    have hEqImg :
        S.filter (fun x => decide (BoolLe y x) = true) =
          (falseCoords y).image (flipBitOn y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hxS, hLeDec⟩
        have hxWt : hammingWeight x = k := mem_exactHammingSlice.mp hxS
        obtain ⟨i, hiF, hFlipOn⟩ :=
          exists_unique_diff_of_cover hk hxWt hyWt (of_decide_eq_true hLeDec)
        exact ⟨i, hiF, hFlipOn.symm⟩
      · rintro ⟨i, hiF, rfl⟩
        refine ⟨?_, ?_⟩
        · dsimp [S]
          rw [mem_exactHammingSlice, hammingWeight_flipBitOn_of_mem hiF, hyWt]
          omega
        · refine decide_eq_true (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji; simp [flipBitOn]
          · simp [flipBitOn, hji, hj]
    have hInj : Set.InjOn (flipBitOn y) (falseCoords y) := by
      intro i₁ hi₁ i₂ _ hEq
      have hi₁False : y i₁ = false := by simpa [falseCoords] using hi₁
      have hAt₁ : flipBitOn y i₂ i₁ = true := by rw [← hEq]; simp [flipBitOn]
      by_contra hne
      have hSame : flipBitOn y i₂ i₁ = y i₁ := by simp [flipBitOn, hne]
      rw [hSame, hi₁False] at hAt₁
      cases hAt₁
    rw [hEqImg, Finset.card_image_of_injOn hInj]
    have hSum := hammingWeight_add_falseCoords_card y
    omega
  rw [← hLeft, hRight]

/-- **Razborov Normalized Slice Approximation Error Floor**:
For every width-`≤ w` monotone DNF `terms` (`w < k ≤ n`) and every nonempty positive weight-`k`
test set `P ⊆ exactHammingSlice n k`, denoting `α = |P| / |exactHammingSlice n k|`:
`1 - w / k ≤ FN_P / |P| + (|exactHammingSlice n k| / |P|) * (FP_{N_{k-1}} / |negSliceBoundary n k|)`. -/
theorem razborov_slice_approximator_error_lower_bound
    {n k w : ℕ} (hwk : w < k) (hkn : k ≤ n)
    (terms : Finset (Finset (Fin n)))
    (hWidth : ∀ T ∈ terms, T.card ≤ w)
    (P : Finset (BoolVec n))
    (hPNonempty : P.Nonempty)
    (hPWeight : ∀ x ∈ P, hammingWeight x = k) :
    (1 : ℚ) - (w : ℚ) / (k : ℚ) ≤
      (falseNegCount terms P : ℚ) / (P.card : ℚ) +
        ((exactHammingSlice n k).card : ℚ) / (P.card : ℚ) *
          ((falsePosBoundaryCount terms k : ℚ) / ((negSliceBoundary n k).card : ℚ)) := by
  have hkPos : 1 ≤ k := by omega
  have hDbl := razborov_slice_approximator_double_counting hwk hkn terms hWidth P hPWeight
  have hBip := mul_card_exactHammingSlice_eq hkPos hkn
  have hFnLe : falseNegCount terms P ≤ P.card := Finset.card_filter_le P _
  have ⟨x₀, hx₀⟩ := hPNonempty
  have hPCardPos : (0 : ℚ) < (P.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hPNonempty)
  have hKPosQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hTrueNonempty : (trueCoords x₀).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < hammingWeight x₀
    rw [hPWeight x₀ hx₀]
    omega
  obtain ⟨i₀, hi₀⟩ := hTrueNonempty
  have hBNonempty : (negSliceBoundary n k).Nonempty := by
    refine ⟨flipBitOff x₀ i₀, ?_⟩
    rw [mem_negSliceBoundary, hammingWeight_flipBitOff_of_mem hi₀, hPWeight x₀ hx₀]
  have hBCardPos : (0 : ℚ) < ((negSliceBoundary n k).card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hBNonempty)

  have hDblQ :
      ((k : ℚ) - (w : ℚ)) * ((P.card : ℚ) - (falseNegCount terms P : ℚ)) ≤
        ((n - k + 1 : ℕ) : ℚ) * (falsePosBoundaryCount terms k : ℚ) := by
    have hCast : ((k - w : ℕ) : ℚ) * ((P.card - falseNegCount terms P : ℕ) : ℚ) ≤
        ((n - k + 1 : ℕ) : ℚ) * (falsePosBoundaryCount terms k : ℚ) := by
      exact_mod_cast hDbl
    rw [Nat.cast_sub (le_of_lt hwk), Nat.cast_sub hFnLe] at hCast
    exact hCast
  have hBipQ :
      (k : ℚ) * ((exactHammingSlice n k).card : ℚ) =
        ((n - k + 1 : ℕ) : ℚ) * ((negSliceBoundary n k).card : ℚ) := by
    exact_mod_cast hBip

  have hDenPos : (0 : ℚ) < (k : ℚ) * (P.card : ℚ) * ((negSliceBoundary n k).card : ℚ) :=
    mul_pos (mul_pos hKPosQ hPCardPos) hBCardPos
  rw [← mul_le_mul_iff_of_pos_right hDenPos]
  have hKNe : (k : ℚ) ≠ 0 := ne_of_gt hKPosQ
  have hPNe : (P.card : ℚ) ≠ 0 := ne_of_gt hPCardPos
  have hBNe : ((negSliceBoundary n k).card : ℚ) ≠ 0 := ne_of_gt hBCardPos
  have hLhsEq :
      ((1 : ℚ) - (w : ℚ) / (k : ℚ)) *
        ((k : ℚ) * (P.card : ℚ) * ((negSliceBoundary n k).card : ℚ)) =
          ((k : ℚ) - (w : ℚ)) * (P.card : ℚ) * ((negSliceBoundary n k).card : ℚ) := by
    field_simp
  have hRhsEq :
      ((falseNegCount terms P : ℚ) / (P.card : ℚ) +
        ((exactHammingSlice n k).card : ℚ) / (P.card : ℚ) *
          ((falsePosBoundaryCount terms k : ℚ) / ((negSliceBoundary n k).card : ℚ))) *
        ((k : ℚ) * (P.card : ℚ) * ((negSliceBoundary n k).card : ℚ)) =
          (k : ℚ) * (falseNegCount terms P : ℚ) * ((negSliceBoundary n k).card : ℚ) +
            ((k : ℚ) * ((exactHammingSlice n k).card : ℚ)) *
              (falsePosBoundaryCount terms k : ℚ) := by
    field_simp
  rw [hLhsEq, hRhsEq, hBipQ]
  have hMulB := mul_le_mul_of_nonneg_right hDblQ (le_of_lt hBCardPos)
  have hSubNonneg :
      (0 : ℚ) ≤ (w : ℚ) * (falseNegCount terms P : ℚ) * ((negSliceBoundary n k).card : ℚ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg w) (Nat.cast_nonneg _)) (le_of_lt hBCardPos)
  linarith

end TruthMines.PvsNPBarriers.MonotoneSlice
