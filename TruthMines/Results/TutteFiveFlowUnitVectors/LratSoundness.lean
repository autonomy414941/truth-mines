module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.TutteFiveFlowUnitVectors.LratChecker

/-!
# Soundness of the Static-DAG Sliced Pure-Kernel LRAT Checker

Proves that chaining `verifyStepSlice vIdx learned startIdx cnt words = true` from `0` to `nSteps`
together with `learned.lookup 12 (nSteps - 1) = some []` (`0 < nSteps`) refutes the existence of
any nowhere-zero integer `6`-flow tuple `q : Fin 119 → ℤ` satisfying `q 0 = domValAt vIdx`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

/-- Signed integer value in `{-5, -4, -3, -2, -1, 1, 2, 3, 4, 5}` at domain index `0..9`. -/
def domValAt (idx : Nat) : Int :=
  (domPlus10At idx : Int) - 10

/-- A `119`-tuple `q : Fin 119 → ℤ` is a valid nowhere-zero integer `6`-flow on the `109`-triple
incidence system stored in `configTripleTrie`. -/
def IsConfigIntSixFlowTuple (q : Fin 119 → ℤ) : Prop :=
  (∀ i : Fin 119, q i ≠ 0 ∧ |q i| ≤ 5) ∧
  ∀ tid : Nat, tid < 109 →
    match configTripleTrie.lookup 7 tid with
    | none => True
    | some ((i1, s1), (i2, s2), (i3, s3)) =>
      ∀ (h1 : i1 < 119) (h2 : i2 < 119) (h3 : i3 < 119),
        (if s1 then q ⟨i1, h1⟩ else -q ⟨i1, h1⟩) +
        (if s2 then q ⟨i2, h2⟩ else -q ⟨i2, h2⟩) +
        (if s3 then q ⟨i3, h3⟩ else -q ⟨i3, h3⟩) = 0

def checkAllTripleIndices : List Nat → Bool
  | [] => true
  | tid :: rest =>
    let ok :=
      match configTripleTrie.lookup 7 tid with
      | none => false
      | some ((i1, _), (i2, _), (i3, _)) => decide (i1 < 119 ∧ i2 < 119 ∧ i3 < 119)
    ok && checkAllTripleIndices rest

private theorem checkAllTripleIndices_range :
    checkAllTripleIndices (List.range 109) = true := by
  decide +kernel

private lemma checkAllTripleIndices_mem :
    ∀ (xs : List Nat) (tid : Nat),
      checkAllTripleIndices xs = true → tid ∈ xs →
      ∃ i1 s1 i2 s2 i3 s3,
        configTripleTrie.lookup 7 tid = some ((i1, s1), (i2, s2), (i3, s3)) ∧
        i1 < 119 ∧ i2 < 119 ∧ i3 < 119
  | [], _, _, hmem => nomatch hmem
  | _ :: xs, tid, hchk, hmem => by
    simp only [checkAllTripleIndices, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | htail
    · cases hlook : configTripleTrie.lookup 7 tid with
      | none => simp [hlook] at hchk
      | some t =>
        rcases t with ⟨⟨i1, s1⟩, ⟨i2, s2⟩, ⟨i3, s3⟩⟩
        simp only [hlook, decide_eq_true_eq] at hchk
        exact ⟨i1, s1, i2, s2, i3, s3, rfl, hchk.1.1, hchk.1.2.1, hchk.1.2.2⟩
    · exact checkAllTripleIndices_mem xs tid hchk.2 htail

lemma configTripleTrie_lookup_lt {tid : Nat} (htid : tid < 109) :
    ∃ i1 s1 i2 s2 i3 s3,
      configTripleTrie.lookup 7 tid = some ((i1, s1), (i2, s2), (i3, s3)) ∧
      i1 < 119 ∧ i2 < 119 ∧ i3 < 119 :=
  checkAllTripleIndices_mem (List.range 109) tid checkAllTripleIndices_range
    (List.mem_range.mpr htid)

def evalVar (q : Fin 119 → ℤ) (v : Nat) : Bool :=
  let i := v / 9
  let k := (v % 9) + 1
  if h : i < 119 then decide (domValAt k ≤ q ⟨i, h⟩) else false

def flowAssign (q : Fin 119 → ℤ) (v : Nat) : Bool :=
  evalVar q (v % 2048)

def evalLit (A : Nat → Bool) (u : Nat) : Bool :=
  if u % 2 == 0 then A (u / 2) else !(A (u / 2))

def evalClause (A : Nat → Bool) (cls : List Nat) : Bool :=
  cls.any (evalLit A)

private lemma evalLit_oppLit (A : Nat → Bool) (u : Nat) :
    evalLit A (oppLit u) = !(evalLit A u) := by
  unfold evalLit oppLit
  by_cases h : u % 2 = 0
  · have h1 : (u + 1) % 2 ≠ 0 := by omega
    have h2 : (u + 1) / 2 = u / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (u - 1) % 2 = 0 := by omega
    have h2 : (u - 1) / 2 = u / 2 := by omega
    simp [h, h1, h2]

private lemma flowAssign_evalLit_mod (q : Fin 119 → ℤ) {k u : Nat}
    (hmod : k % (2 ^ 12) = u % (2 ^ 12)) :
    evalLit (flowAssign q) k = evalLit (flowAssign q) u := by
  have h4096 : k % 4096 = u % 4096 := hmod
  have hpar : k % 2 = u % 2 := by omega
  have hdiv : (k / 2) % 2048 = (u / 2) % 2048 := by omega
  unfold evalLit flowAssign
  rw [hpar, hdiv]

private lemma mkBoolNodeL_eq (l r : BoolTrie) : mkBoolNodeL l r = .node l r := by
  cases l <;> rfl

private lemma mkBoolNodeR_eq (l r : BoolTrie) : mkBoolNodeR l r = .node l r := by
  cases r <;> rfl

private lemma boolTrie_get_empty : ∀ d k, BoolTrie.get d k .empty = false
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma mod_two_pow_succ_eq {k u d : Nat}
    (hpar : (k % 2 == 0) = (u % 2 == 0))
    (hdiv : (k / 2) % (2 ^ d) = (u / 2) % (2 ^ d)) :
    k % (2 ^ (d + 1)) = u % (2 ^ (d + 1)) := by
  have hpar_eq : k % 2 = u % 2 := by
    by_cases hk : k % 2 = 0 <;> by_cases hu : u % 2 = 0
    · omega
    · simp [hk, hu] at hpar
    · simp [hk, hu] at hpar
    · omega
  have key : ∀ n : Nat, n % (2 ^ (d + 1)) = n % 2 + 2 * ((n / 2) % (2 ^ d)) := fun n => by
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [hp]
    have h2d_pos : 0 < 2 ^ d := by positivity
    have hlt : n % 2 + 2 * ((n / 2) % (2 ^ d)) < 2 * 2 ^ d := by
      have h1 : n % 2 < 2 := Nat.mod_lt n (by decide)
      have h2 : (n / 2) % (2 ^ d) < 2 ^ d := Nat.mod_lt (n / 2) h2d_pos
      omega
    have hdecomp : n = (n % 2 + 2 * ((n / 2) % (2 ^ d))) + (2 * 2 ^ d) * ((n / 2) / (2 ^ d)) := by
      have ha := Nat.mod_add_div n 2
      have hb := Nat.mod_add_div (n / 2) (2 ^ d)
      calc
        n = n % 2 + 2 * (n / 2) := ha.symm
        _ = n % 2 + 2 * ((n / 2) % (2 ^ d) + (2 ^ d) * ((n / 2) / (2 ^ d))) :=
            congrArg (fun x => n % 2 + 2 * x) hb.symm
        _ = (n % 2 + 2 * ((n / 2) % (2 ^ d))) + (2 * 2 ^ d) * ((n / 2) / (2 ^ d)) := by ring
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [key k, key u, hpar_eq, hdiv]

private lemma boolTrie_get_set :
    ∀ (d u k : Nat) (bt : BoolTrie),
      (bt.set d u).get d k = true →
      k % (2 ^ d) = u % (2 ^ d) ∨ bt.get d k = true
  | 0, _, _, _, _ => Or.inl (by rw [pow_zero, Nat.mod_one, Nat.mod_one])
  | d + 1, u, k, .empty, h => by
    dsimp only [BoolTrie.set] at h
    cases hu : (u % 2 == 0) <;> cases hk : (k % 2 == 0)
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, mkBoolNodeR_eq, BoolTrie.get, hk] at h
      rcases boolTrie_get_set d (u / 2) (k / 2) .empty h with hmod | hemp
      · exact Or.inl (mod_two_pow_succ_eq (hk.trans hu.symm) hmod)
      · rw [boolTrie_get_empty] at hemp; cases hemp
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, mkBoolNodeR_eq, BoolTrie.get, hk,
        boolTrie_get_empty] at h
    · simp only [hu, ↓reduceIte, mkBoolNodeL_eq, BoolTrie.get, hk, Bool.false_eq_true,
        boolTrie_get_empty] at h
    · simp only [hu, ↓reduceIte, mkBoolNodeL_eq, BoolTrie.get, hk] at h
      rcases boolTrie_get_set d (u / 2) (k / 2) .empty h with hmod | hemp
      · exact Or.inl (mod_two_pow_succ_eq (hk.trans hu.symm) hmod)
      · rw [boolTrie_get_empty] at hemp; cases hemp
  | d + 1, u, k, .tr, h => by
    dsimp only [BoolTrie.set] at h
    cases hu : (u % 2 == 0) <;> cases hk : (k % 2 == 0)
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, mkBoolNodeR_eq, BoolTrie.get, hk] at h
      rcases boolTrie_get_set d (u / 2) (k / 2) .empty h with hmod | hemp
      · exact Or.inl (mod_two_pow_succ_eq (hk.trans hu.symm) hmod)
      · rw [boolTrie_get_empty] at hemp; cases hemp
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, mkBoolNodeR_eq, BoolTrie.get, hk,
        boolTrie_get_empty] at h
    · simp only [hu, ↓reduceIte, mkBoolNodeL_eq, BoolTrie.get, hk, Bool.false_eq_true,
        boolTrie_get_empty] at h
    · simp only [hu, ↓reduceIte, mkBoolNodeL_eq, BoolTrie.get, hk] at h
      rcases boolTrie_get_set d (u / 2) (k / 2) .empty h with hmod | hemp
      · exact Or.inl (mod_two_pow_succ_eq (hk.trans hu.symm) hmod)
      · rw [boolTrie_get_empty] at hemp; cases hemp
  | d + 1, u, k, .node l r, h => by
    dsimp only [BoolTrie.set, BoolTrie.get] at h ⊢
    cases hu : (u % 2 == 0) <;> cases hk : (k % 2 == 0)
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, mkBoolNodeR_eq, BoolTrie.get, hk] at h ⊢
      rcases boolTrie_get_set d (u / 2) (k / 2) r h with hmod | hold
      · exact Or.inl (mod_two_pow_succ_eq (hk.trans hu.symm) hmod)
      · exact Or.inr hold
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, mkBoolNodeR_eq, BoolTrie.get, hk] at h ⊢
      exact Or.inr h
    · simp only [hu, ↓reduceIte, mkBoolNodeL_eq, BoolTrie.get, hk, Bool.false_eq_true] at h ⊢
      exact Or.inr h
    · simp only [hu, ↓reduceIte, mkBoolNodeL_eq, BoolTrie.get, hk] at h ⊢
      rcases boolTrie_get_set d (u / 2) (k / 2) l h with hmod | hold
      · exact Or.inl (mod_two_pow_succ_eq (hk.trans hu.symm) hmod)
      · exact Or.inr hold

def TrieSound (q : Fin 119 → ℤ) (bt : BoolTrie) : Prop :=
  ∀ k : Nat, bt.get 12 k = true → evalLit (flowAssign q) k = true

private lemma trieSound_empty (q : Fin 119 → ℤ) : TrieSound q .empty := by
  intro k hk; rw [boolTrie_get_empty] at hk; cases hk

private lemma trieSound_set {q : Fin 119 → ℤ} {bt : BoolTrie} {u : Nat}
    (hbt : TrieSound q bt) (hu : evalLit (flowAssign q) u = true) :
    TrieSound q (bt.set 12 u) := by
  intro k hk
  rcases boolTrie_get_set 12 u k bt hk with hmod | hold
  · rw [flowAssign_evalLit_mod q hmod]; exact hu
  · exact hbt k hold

private lemma trieSound_assumeNeg {q : Fin 119 → ℤ} :
    ∀ (cls : List Nat) (bt : BoolTrie),
      TrieSound q bt →
      evalClause (flowAssign q) cls = false →
      TrieSound q (assumeNeg bt cls)
  | [], bt, hbt, _ => hbt
  | l :: ls, bt, hbt, hfalse => by
    simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hfalse
    have hopp : evalLit (flowAssign q) (oppLit l) = true := by
      rw [evalLit_oppLit, hfalse.1]; rfl
    have hset : TrieSound q (bt.set 12 (oppLit l)) := trieSound_set hbt hopp
    unfold assumeNeg
    cases hs : bt.set 12 (oppLit l) with
    | empty =>
      rw [hs] at hset
      exact trieSound_assumeNeg ls .empty hset hfalse.2
    | tr =>
      rw [hs] at hset
      exact trieSound_assumeNeg ls .tr hset hfalse.2
    | node a b =>
      rw [hs] at hset
      exact trieSound_assumeNeg ls (.node a b) hset hfalse.2

private lemma propClause_sound_aux {q : Fin 119 → ℤ} {assign : BoolTrie}
    (hassign : TrieSound q assign) :
    ∀ (ls : List Nat) (acc : Option Nat),
      ((∃ l ∈ ls, evalLit (flowAssign q) l = true) ∨
        (∃ u, acc = some u ∧ evalLit (flowAssign q) u = true)) →
      propClause assign ls acc ≠ .conflict ∧
        ∀ u, propClause assign ls acc = .unit u → evalLit (flowAssign q) u = true
  | [], acc, hdisj => by
    rcases hdisj with ⟨_, hmem, _⟩ | ⟨u, rfl, hu⟩
    · cases hmem
    · refine ⟨by simp [propClause], fun u' hu' => ?_⟩
      simp only [propClause, PropRes.unit.injEq] at hu'
      subst hu'; exact hu
  | l :: ls, none, hdisj => by
    unfold propClause
    cases hget : assign.get 12 (oppLit l)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply propClause_sound_aux hassign ls (some l)
      rcases hdisj with ⟨x, hxmem, hx⟩ | ⟨_, hnone, _⟩
      · rcases List.mem_cons.mp hxmem with rfl | hxtail
        · exact Or.inr ⟨x, rfl, hx⟩
        · exact Or.inl ⟨x, hxtail, hx⟩
      · cases hnone
    · simp only [↓reduceIte]
      have hl_false : evalLit (flowAssign q) l = false := by
        have hopp := hassign (oppLit l) hget
        rw [evalLit_oppLit] at hopp; simpa using hopp
      apply propClause_sound_aux hassign ls none
      rcases hdisj with ⟨x, hxmem, hx⟩ | ⟨_, hnone, _⟩
      · rcases List.mem_cons.mp hxmem with rfl | hxtail
        · rw [hl_false] at hx; cases hx
        · exact Or.inl ⟨x, hxtail, hx⟩
      · cases hnone
  | l :: ls, some u, hdisj => by
    unfold propClause
    cases hget : assign.get 12 (oppLit l)
    · by_cases hlu : l = u
      · subst hlu
        simp only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        apply propClause_sound_aux hassign ls (some l)
        rcases hdisj with ⟨x, hxmem, hx⟩ | hacc
        · rcases List.mem_cons.mp hxmem with rfl | hxtail
          · exact Or.inr ⟨x, rfl, hx⟩
          · exact Or.inl ⟨x, hxtail, hx⟩
        · exact Or.inr hacc
      · have hlu_f : (l == u) = false := beq_false_of_ne hlu
        simp only [Bool.false_eq_true, hlu_f, ↓reduceIte]
        exact ⟨nofun, fun _ h => by cases h⟩
    · simp only [↓reduceIte]
      have hl_false : evalLit (flowAssign q) l = false := by
        have hopp := hassign (oppLit l) hget
        rw [evalLit_oppLit] at hopp; simpa using hopp
      apply propClause_sound_aux hassign ls (some u)
      rcases hdisj with ⟨x, hxmem, hx⟩ | hacc
      · rcases List.mem_cons.mp hxmem with rfl | hxtail
        · rw [hl_false] at hx; cases hx
        · exact Or.inl ⟨x, hxtail, hx⟩
      · exact Or.inr hacc

def evalSymLit (A : Nat → Bool) : SymLit → Bool
  | .constTrue => true
  | .constFalse => false
  | .lit u => evalLit A u

private lemma evalSymLit_neg (A : Nat → Bool) (sl : SymLit) :
    evalSymLit A sl.neg = !(evalSymLit A sl) := by
  cases sl with
  | constTrue => rfl
  | constFalse => rfl
  | lit u => exact evalLit_oppLit A u

private lemma symClauseToList_sat {A : Nat → Bool} {l1 l2 l3 : SymLit} {c : List Nat}
    (h123 : evalSymLit A l1 = true ∨ evalSymLit A l2 = true ∨ evalSymLit A l3 = true)
    (hsym : symClauseToList l1 l2 l3 = some c) :
    evalClause A c = true := by
  cases l1 <;> cases l2 <;> cases l3 <;>
    simp [symClauseToList, evalSymLit, evalClause] at hsym h123 ⊢
  all_goals
    subst hsym
    simpa [List.any_cons, Bool.or_eq_true] using h123

private lemma evalSymLit_sgeLitFast {q : Fin 119 → ℤ} {i : Nat} (hi : i < 119)
    (hq0 : q ⟨i, hi⟩ ≠ 0) (hq5 : |q ⟨i, hi⟩| ≤ 5) (pos : Bool) (v10 : Nat) :
    evalSymLit (flowAssign q) (sgeLitFast i pos v10) =
      decide (((v10 : Int) - 10) ≤ (if pos then q ⟨i, hi⟩ else -q ⟨i, hi⟩)) := by
  have hqi_bounds : -5 ≤ q ⟨i, hi⟩ ∧ q ⟨i, hi⟩ ≤ 5 := abs_le.mp hq5
  unfold sgeLitFast firstGeIdxFast
  by_cases hv5 : v10 ≤ 5
  · simp only [hv5, ↓reduceIte, beq_self_eq_true, evalSymLit]
    symm; rw [decide_eq_true_eq]
    cases pos <;> simp <;> omega
  · simp only [hv5, ↓reduceIte]
    by_cases hv9 : v10 ≤ 9
    · have hidx0 : (v10 - 5 == 0) = false := by apply beq_false_of_ne; omega
      have hidx10 : ¬ (10 ≤ v10 - 5) := by omega
      simp only [hv9, ↓reduceIte, hidx0, Bool.false_eq_true, hidx10]
      cases pos
      · have hlt : i * 9 + (9 - (v10 - 5)) < 2048 := by omega
        have hdiv : (i * 9 + (9 - (v10 - 5))) / 9 = i := by omega
        have hmod : (i * 9 + (9 - (v10 - 5))) % 9 + 1 = 15 - v10 := by omega
        have hdom : domValAt (15 - v10) = 11 - (v10 : Int) := by
          unfold domValAt domPlus10At
          have : ¬ (15 - v10 < 5) := by omega
          simp only [this, ↓reduceIte]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, evalSymLit, evalLit]
        have hodd : (2 * (i * 9 + (9 - (v10 - 5))) + 1) % 2 ≠ 0 := by omega
        have hhalf : (2 * (i * 9 + (9 - (v10 - 5))) + 1) / 2 = i * 9 + (9 - (v10 - 5)) := by omega
        simp only [beq_iff_eq, hodd, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt,
          evalVar, hdiv, hmod, hi, dite_true, hdom]
        by_cases hle : (11 - (v10 : Int)) ≤ q ⟨i, hi⟩
        · have hnot : ¬ (((v10 : Int) - 10) ≤ -q ⟨i, hi⟩) := by omega
          simp [hle, hnot]
        · have hyes : ((v10 : Int) - 10) ≤ -q ⟨i, hi⟩ := by omega
          simp [hle, hyes]
      · have hlt : i * 9 + (v10 - 5 - 1) < 2048 := by omega
        have hdiv : (i * 9 + (v10 - 5 - 1)) / 9 = i := by omega
        have hmod : (i * 9 + (v10 - 5 - 1)) % 9 + 1 = v10 - 5 := by omega
        have hdom : domValAt (v10 - 5) = (v10 : Int) - 10 := by
          unfold domValAt domPlus10At
          have : v10 - 5 < 5 := by omega
          simp only [this, ↓reduceIte]; omega
        simp only [↓reduceIte, evalSymLit, evalLit]
        have heven : (2 * (i * 9 + (v10 - 5 - 1))) % 2 = 0 := by omega
        have hhalf : (2 * (i * 9 + (v10 - 5 - 1))) / 2 = i * 9 + (v10 - 5 - 1) := by omega
        simp only [beq_iff_eq, heven, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt,
          evalVar, hdiv, hmod, hi, dite_true, hdom]
    · simp only [hv9, ↓reduceIte]
      by_cases hv11 : v10 ≤ 11
      · simp only [hv11, ↓reduceIte]
        have h0 : (5 == 0) = false := rfl
        have h10 : ¬ (10 ≤ 5) := by decide
        simp only [h0, Bool.false_eq_true, ↓reduceIte, h10]
        cases pos
        · have hlt : i * 9 + 4 < 2048 := by omega
          have hdiv : (i * 9 + 4) / 9 = i := by omega
          have hmod : (i * 9 + 4) % 9 + 1 = 5 := by omega
          have hdom : domValAt 5 = 1 := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, evalSymLit, evalLit]
          have hodd : (2 * (i * 9 + 4) + 1) % 2 ≠ 0 := by omega
          have hhalf : (2 * (i * 9 + 4) + 1) / 2 = i * 9 + 4 := by omega
          simp only [beq_iff_eq, hodd, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt,
            evalVar, hdiv, hmod, hi, dite_true, hdom]
          by_cases hle : (1 : Int) ≤ q ⟨i, hi⟩
          · have hnot : ¬ (((v10 : Int) - 10) ≤ -q ⟨i, hi⟩) := by omega
            simp [hle, hnot]
          · have hyes : ((v10 : Int) - 10) ≤ -q ⟨i, hi⟩ := by omega
            simp [hle, hyes]
        · have hlt : i * 9 + 4 < 2048 := by omega
          have hdiv : (i * 9 + 4) / 9 = i := by omega
          have hmod : (i * 9 + 4) % 9 + 1 = 5 := by omega
          have hdom : domValAt 5 = 1 := rfl
          simp only [↓reduceIte, evalSymLit, evalLit]
          have heven : (2 * (i * 9 + 4)) % 2 = 0 := by omega
          have hhalf : (2 * (i * 9 + 4)) / 2 = i * 9 + 4 := by omega
          simp only [beq_iff_eq, heven, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt,
            evalVar, hdiv, hmod, hi, dite_true, hdom]
          by_cases hle : (1 : Int) ≤ q ⟨i, hi⟩
          · have hyes : ((v10 : Int) - 10) ≤ q ⟨i, hi⟩ := by omega
            simp [hle, hyes]
          · have hnot : ¬ (((v10 : Int) - 10) ≤ q ⟨i, hi⟩) := by omega
            simp [hle, hnot]
      · simp only [hv11, ↓reduceIte]
        by_cases hv15 : v10 ≤ 15
        · have hidx0 : (v10 - 6 == 0) = false := by apply beq_false_of_ne; omega
          have hidx10 : ¬ (10 ≤ v10 - 6) := by omega
          simp only [hv15, ↓reduceIte, hidx0, Bool.false_eq_true, hidx10]
          cases pos
          · have hlt : i * 9 + (9 - (v10 - 6)) < 2048 := by omega
            have hdiv : (i * 9 + (9 - (v10 - 6))) / 9 = i := by omega
            have hmod : (i * 9 + (9 - (v10 - 6))) % 9 + 1 = 16 - v10 := by omega
            have hdom : domValAt (16 - v10) = 11 - (v10 : Int) := by
              unfold domValAt domPlus10At
              have : 16 - v10 < 5 := by omega
              simp only [this, ↓reduceIte]; omega
            simp only [Bool.false_eq_true, ↓reduceIte, evalSymLit, evalLit]
            have hodd : (2 * (i * 9 + (9 - (v10 - 6))) + 1) % 2 ≠ 0 := by omega
            have hhalf : (2 * (i * 9 + (9 - (v10 - 6))) + 1) / 2 = i * 9 + (9 - (v10 - 6)) := by
              omega
            simp only [beq_iff_eq, hodd, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt,
              evalVar, hdiv, hmod, hi, dite_true, hdom]
            by_cases hle : (11 - (v10 : Int)) ≤ q ⟨i, hi⟩
            · have hnot : ¬ (((v10 : Int) - 10) ≤ -q ⟨i, hi⟩) := by omega
              simp [hle, hnot]
            · have hyes : ((v10 : Int) - 10) ≤ -q ⟨i, hi⟩ := by omega
              simp [hle, hyes]
          · have hlt : i * 9 + (v10 - 6 - 1) < 2048 := by omega
            have hdiv : (i * 9 + (v10 - 6 - 1)) / 9 = i := by omega
            have hmod : (i * 9 + (v10 - 6 - 1)) % 9 + 1 = v10 - 6 := by omega
            have hdom : domValAt (v10 - 6) = (v10 : Int) - 10 := by
              unfold domValAt domPlus10At
              have : ¬ (v10 - 6 < 5) := by omega
              simp only [this, ↓reduceIte]; omega
            simp only [↓reduceIte, evalSymLit, evalLit]
            have heven : (2 * (i * 9 + (v10 - 6 - 1))) % 2 = 0 := by omega
            have hhalf : (2 * (i * 9 + (v10 - 6 - 1))) / 2 = i * 9 + (v10 - 6 - 1) := by omega
            simp only [beq_iff_eq, heven, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt,
              evalVar, hdiv, hmod, hi, dite_true, hdom]
        · simp only [hv15, ↓reduceIte]
          have h0 : (10 == 0) = false := rfl
          have h10 : 10 ≤ 10 := le_rfl
          simp only [h0, Bool.false_eq_true, ↓reduceIte, h10, evalSymLit]
          symm; rw [decide_eq_false_iff_not]
          cases pos <;> simp <;> omega

/-- Universal satisfaction of all learned clauses at indices `< bound`. -/
def AllLearnedUpToSat (q : Fin 119 → ℤ) (learned : ClauseTrie) (bound : Nat) : Prop :=
  ∀ r : Nat, r < bound → ∀ c : List Nat,
    learned.lookup 12 r = some c → evalClause (flowAssign q) c = true

lemma allLearnedUpToSat_zero (q : Fin 119 → ℤ) (learned : ClauseTrie) :
    AllLearnedUpToSat q learned 0 :=
  fun _ hr => absurd hr (Nat.not_lt_zero _)

private lemma lookupAllowedClause_sat {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    {vIdx : Nat} (hv_lo : 5 ≤ vIdx) (hv_hi : vIdx ≤ 9) (hq_anchor : q ⟨0, by decide⟩ = domValAt vIdx)
    {learned : ClauseTrie} {stepIdx : Nat} (hprev : AllLearnedUpToSat q learned stepIdx)
    {code : Nat} {cls : List Nat}
    (hlook : lookupAllowedClause configTripleTrie vIdx learned stepIdx code = some cls) :
    evalClause (flowAssign q) cls = true := by
  unfold lookupAllowedClause at hlook
  by_cases hc952 : code < 952
  · simp only [hc952, ↓reduceIte, Option.some.injEq] at hlook
    set i := code / 8
    set k := (code % 8) + 2
    subst hlook
    have hi : i < 119 := by omega
    have hlt1 : i * 9 + (k - 1) < 2048 := by omega
    have hlt2 : i * 9 + (k - 2) < 2048 := by omega
    have hdiv1 : (i * 9 + (k - 1)) / 9 = i := by omega
    have hmod1 : (i * 9 + (k - 1)) % 9 + 1 = k := by omega
    have hdiv2 : (i * 9 + (k - 2)) / 9 = i := by omega
    have hmod2 : (i * 9 + (k - 2)) % 9 + 1 = k - 1 := by omega
    have hodd1 : (2 * (i * 9 + (k - 1)) + 1) % 2 ≠ 0 := by omega
    have hhalf1 : (2 * (i * 9 + (k - 1)) + 1) / 2 = i * 9 + (k - 1) := by omega
    have heven2 : (2 * (i * 9 + (k - 2))) % 2 = 0 := by omega
    have hhalf2 : (2 * (i * 9 + (k - 2))) / 2 = i * 9 + (k - 2) := by omega
    have hl1 : evalLit (flowAssign q) (2 * (i * 9 + (k - 1)) + 1) =
        !(decide (domValAt k ≤ q ⟨i, hi⟩)) := by
      unfold evalLit
      simp only [beq_iff_eq, hodd1, ↓reduceIte, hhalf1, flowAssign, Nat.mod_eq_of_lt hlt1,
        evalVar, hdiv1, hmod1, hi, dite_true]
    have hl2 : evalLit (flowAssign q) (2 * (i * 9 + (k - 2))) =
        decide (domValAt (k - 1) ≤ q ⟨i, hi⟩) := by
      unfold evalLit
      simp only [beq_iff_eq, heven2, ↓reduceIte, hhalf2, flowAssign, Nat.mod_eq_of_lt hlt2,
        evalVar, hdiv2, hmod2, hi, dite_true]
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, hl1, hl2,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    have hmono : domValAt (k - 1) ≤ domValAt k := by
      unfold domValAt domPlus10At; split_ifs <;> omega
    omega
  · simp only [hc952, ↓reduceIte] at hlook
    by_cases heq952 : code = 952
    · subst heq952
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      have hlt : vIdx - 1 < 2048 := by omega
      have hdiv : (vIdx - 1) / 9 = 0 := by omega
      have hmod : (vIdx - 1) % 9 + 1 = vIdx := by omega
      have heven : (2 * (vIdx - 1)) % 2 = 0 := by omega
      have hhalf : (2 * (vIdx - 1)) / 2 = vIdx - 1 := by omega
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, beq_iff_eq,
        heven, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt, evalVar, hdiv, hmod,
        show (0 : Nat) < 119 by decide, dite_true, decide_eq_true_eq]
      omega
    · have hne952 : (code == 952) = false := beq_false_of_ne heq952
      rw [hne952] at hlook
      try simp only [Bool.false_eq_true, ↓reduceIte] at hlook
      by_cases heq953 : code = 953
      · subst heq953
        simp only [beq_self_eq_true, ↓reduceIte] at hlook
        by_cases hv8 : vIdx ≤ 8
        · simp only [hv8, ↓reduceIte, Option.some.injEq] at hlook
          subst hlook
          have hlt : vIdx < 2048 := by omega
          have hdiv : vIdx / 9 = 0 := by omega
          have hmod : vIdx % 9 + 1 = vIdx + 1 := by omega
          have hodd : (2 * vIdx + 1) % 2 ≠ 0 := by omega
          have hhalf : (2 * vIdx + 1) / 2 = vIdx := by omega
          simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, beq_iff_eq,
            hodd, ↓reduceIte, hhalf, flowAssign, Nat.mod_eq_of_lt hlt, evalVar, hdiv, hmod,
            show (0 : Nat) < 119 by decide, dite_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          have hstrict : domValAt vIdx < domValAt (vIdx + 1) := by
            unfold domValAt domPlus10At; split_ifs <;> omega
          omega
        · simp [hv8] at hlook
      · have hne953 : (code == 953) = false := beq_false_of_ne heq953
        rw [hne953] at hlook
        try simp only [Bool.false_eq_true, ↓reduceIte] at hlook
        by_cases hc22754 : code < 22754
        · simp only [hc22754, ↓reduceIte] at hlook
          let rem := code - 954
          let bIdx := rem % 10
          let rem1 := rem / 10
          let aIdx := rem1 % 10
          let rem2 := rem1 / 10
          let sf := rem2 % 2
          let tid := rem2 / 2
          have htid : tid < 109 := by omega
          rcases configTripleTrie_lookup_lt htid with
            ⟨i1, s1, i2, s2, i3, s3, htr_eq, hi1, hi2, hi3⟩
          have htr_sum := hq.2 tid htid
          rw [htr_eq] at hlook htr_sum
          have hsum0 := htr_sum hi1 hi2 hi3
          let t1 := if sf == 0 then s1 else !s1
          let t2 := if sf == 0 then s2 else !s2
          let nt3 := if sf == 0 then !s3 else s3
          let a10 := domPlus10At aIdx
          let b10 := domPlus10At bIdx
          refine symClauseToList_sat ?_ hlook
          rw [evalSymLit_neg, evalSymLit_neg,
            evalSymLit_sgeLitFast hi1 (hq.1 ⟨i1, hi1⟩).1 (hq.1 ⟨i1, hi1⟩).2 t1 a10,
            evalSymLit_sgeLitFast hi2 (hq.1 ⟨i2, hi2⟩).1 (hq.1 ⟨i2, hi2⟩).2 t2 b10,
            evalSymLit_sgeLitFast hi3 (hq.1 ⟨i3, hi3⟩).1 (hq.1 ⟨i3, hi3⟩).2 nt3 ((a10 + b10) - 10)]
          have ha10_ge : 5 ≤ a10 := by unfold a10 domPlus10At; split_ifs <;> omega
          have hb10_ge : 5 ≤ b10 := by unfold b10 domPlus10At; split_ifs <;> omega
          have hab_eq : (((a10 + b10 - 10 : Nat) : Int) - 10) =
              ((a10 : Int) - 10) + ((b10 : Int) - 10) := by omega
          let X1 : Int := if t1 then q ⟨i1, hi1⟩ else -q ⟨i1, hi1⟩
          let X2 : Int := if t2 then q ⟨i2, hi2⟩ else -q ⟨i2, hi2⟩
          let X3 : Int := if nt3 then q ⟨i3, hi3⟩ else -q ⟨i3, hi3⟩
          have hXsum : X1 + X2 = X3 := by
            have hsf : sf = 0 ∨ sf = 1 := by omega
            rcases hsf with hsf0 | hsf1
            · simp only [X1, X2, X3, t1, t2, nt3, hsf0, beq_self_eq_true, ↓reduceIte]
              cases s3 <;> simp at hsum0 ⊢ <;> omega
            · have hne0 : (sf == 0) = false := by rw [hsf1]; rfl
              simp only [X1, X2, X3, t1, t2, nt3, hne0, Bool.false_eq_true, ↓reduceIte]
              cases s1 <;> cases s2 <;> simp at hsum0 ⊢ <;> omega
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          change ¬ (((a10 : Int) - 10) ≤ X1) ∨ ¬ (((b10 : Int) - 10) ≤ X2) ∨
            ((((a10 + b10 - 10 : Nat) : Int) - 10) ≤ X3)
          rw [hab_eq]; omega
        · simp only [hc22754, ↓reduceIte] at hlook
          by_cases hlt_step : code - 22754 < stepIdx
          · simp only [hlt_step, ↓reduceIte] at hlook
            exact hprev (code - 22754) hlt_step cls hlook
          · simp [hlt_step] at hlook

private lemma runSliceHintSub_sound {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    {vIdx : Nat} (hv_lo : 5 ≤ vIdx) (hv_hi : vIdx ≤ 9) (hq_anchor : q ⟨0, by decide⟩ = domValAt vIdx)
    {learned : ClauseTrie} {stepIdx : Nat} (hprev : AllLearnedUpToSat q learned stepIdx) :
    ∀ (n : Nat) (assign : BoolTrie) (xs : List Nat) (ok : Bool) (assign' : BoolTrie)
      (xs' : List Nat),
      TrieSound q assign →
      runSliceHintSub configTripleTrie vIdx learned stepIdx n assign xs =
        some (ok, assign', xs') →
      ok = false ∧ TrieSound q assign'
  | 0, assign, xs, ok, assign', xs', htr, hrun => by
    simp only [runSliceHintSub, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, htr⟩
  | _ + 1, _, [], _, _, _, _, hrun => by simp [runSliceHintSub] at hrun
  | n + 1, assign, h :: xs, ok, assign', xs', htr, hrun => by
    unfold runSliceHintSub at hrun
    cases hlook : lookupAllowedClause configTripleTrie vIdx learned stepIdx h with
    | none => simp [hlook] at hrun
    | some cls =>
      rw [hlook] at hrun
      dsimp only at hrun
      have hcls_sat : evalClause (flowAssign q) cls = true :=
        lookupAllowedClause_sat hq hv_lo hv_hi hq_anchor hprev hlook
      have hex : ∃ l ∈ cls, evalLit (flowAssign q) l = true := by
        simpa [evalClause] using hcls_sat
      have hprop := propClause_sound_aux htr cls none (Or.inl hex)
      cases hp : propClause assign cls none with
      | conflict => exact False.elim (hprop.1 hp)
      | invalid => simp [hp] at hrun
      | unit u =>
        rw [hp] at hrun
        dsimp only at hrun
        have hu : evalLit (flowAssign q) u = true := hprop.2 u hp
        have hset : TrieSound q (assign.set 12 u) := trieSound_set htr hu
        cases hs : assign.set 12 u with
        | empty =>
          rw [hs] at hrun hset
          exact runSliceHintSub_sound hq hv_lo hv_hi hq_anchor hprev n .empty xs ok assign' xs' hset hrun
        | tr =>
          rw [hs] at hrun hset
          exact runSliceHintSub_sound hq hv_lo hv_hi hq_anchor hprev n .tr xs ok assign' xs' hset hrun
        | node a b =>
          rw [hs] at hrun hset
          exact runSliceHintSub_sound hq hv_lo hv_hi hq_anchor hprev n (.node a b) xs ok assign' xs' hset hrun

private lemma runSliceHints_no_conflict {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    {vIdx : Nat} (hv_lo : 5 ≤ vIdx) (hv_hi : vIdx ≤ 9) (hq_anchor : q ⟨0, by decide⟩ = domValAt vIdx)
    {learned : ClauseTrie} {stepIdx : Nat} (hprev : AllLearnedUpToSat q learned stepIdx) :
    ∀ (b remH : Nat) (assign : BoolTrie) (xs xs' : List Nat),
      TrieSound q assign →
      runSliceHints configTripleTrie vIdx learned stepIdx b remH assign xs ≠ some (true, xs')
  | 0, remH, assign, xs, xs', htr => by
    unfold runSliceHints
    cases hsub : runSliceHintSub configTripleTrie vIdx learned stepIdx remH assign xs with
    | none => simp
    | some triple =>
      rcases triple with ⟨ok, assign', xs1⟩
      have hok := (runSliceHintSub_sound hq hv_lo hv_hi hq_anchor hprev remH assign xs
        ok assign' xs1 htr hsub).1
      subst hok; simp
  | b + 1, remH, assign, xs, xs', htr => by
    unfold runSliceHints
    cases hsub : runSliceHintSub configTripleTrie vIdx learned stepIdx 32 assign xs with
    | none => simp
    | some triple =>
      rcases triple with ⟨ok, assign', xs1⟩
      rcases runSliceHintSub_sound hq hv_lo hv_hi hq_anchor hprev 32 assign xs
        ok assign' xs1 htr hsub with ⟨rfl, htr'⟩
      exact runSliceHints_no_conflict hq hv_lo hv_hi hq_anchor hprev b remH assign' xs1 xs' htr'

private lemma checkSliceStepsAux_sound {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    {vIdx : Nat} (hv_lo : 5 ≤ vIdx) (hv_hi : vIdx ≤ 9) (hq_anchor : q ⟨0, by decide⟩ = domValAt vIdx)
    {learned : ClauseTrie} :
    ∀ (cnt stepIdx : Nat) (xs : List Nat),
      AllLearnedUpToSat q learned stepIdx →
      checkSliceStepsAux configTripleTrie vIdx learned cnt stepIdx xs = true →
      AllLearnedUpToSat q learned (stepIdx + cnt)
  | 0, stepIdx, _, hprev, _ => by simpa using hprev
  | _ + 1, _, [], _, hchk => by simp [checkSliceStepsAux] at hchk
  | cnt + 1, stepIdx, lenH :: xs, hprev, hchk => by
    unfold checkSliceStepsAux at hchk
    by_cases hlen0 : lenH = 0
    · simp [hlen0] at hchk
    · have hlen_f : (lenH == 0) = false := beq_false_of_ne hlen0
      simp only [hlen_f, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hlook : learned.lookup 12 stepIdx with
      | none => simp [hlook] at hchk
      | some cls =>
        rw [hlook] at hchk
        dsimp only at hchk
        cases hrun :
            runSliceHints configTripleTrie vIdx learned stepIdx
              ((lenH - 1) / 32) ((lenH - 1) % 32 + 1) (assumeNeg .empty cls) xs with
        | none => simp [hrun] at hchk
        | some pair =>
          rcases pair with ⟨ok, xs'⟩
          rw [hrun] at hchk
          cases ok with
          | false => simp at hchk
          | true =>
            dsimp only at hchk
            have hcls_sat : evalClause (flowAssign q) cls = true := by
              by_cases hcs : evalClause (flowAssign q) cls = true
              · exact hcs
              · have hcf : evalClause (flowAssign q) cls = false := Bool.eq_false_iff.mpr hcs
                have htr0 : TrieSound q (assumeNeg .empty cls) :=
                  trieSound_assumeNeg cls .empty (trieSound_empty q) hcf
                exact False.elim
                  (runSliceHints_no_conflict hq hv_lo hv_hi hq_anchor hprev
                    ((lenH - 1) / 32) ((lenH - 1) % 32 + 1)
                    (assumeNeg .empty cls) xs xs' htr0 hrun)
            have hnext : AllLearnedUpToSat q learned (stepIdx + 1) := by
              intro r hr c hc
              by_cases hrs : r < stepIdx
              · exact hprev r hrs c hc
              · have hreq : r = stepIdx := by omega
                subst hreq
                rw [hlook] at hc
                injection hc with hcc
                subst hcc
                exact hcls_sat
            have hih := checkSliceStepsAux_sound hq hv_lo hv_hi hq_anchor cnt (stepIdx + 1) xs'
              hnext hchk
            have hadd : stepIdx + 1 + cnt = stepIdx + (cnt + 1) := by omega
            rwa [hadd] at hih

/-- **Composable Slice Soundness**: each verified slice extends `AllLearnedUpToSat` from `startIdx`
to `startIdx + cnt`. -/
theorem allLearnedUpToSat_of_verifyStepSlice
    {q : Fin 119 → ℤ} (hq : IsConfigIntSixFlowTuple q)
    {vIdx : Nat} (hv_lo : 5 ≤ vIdx) (hv_hi : vIdx ≤ 9)
    (hq_anchor : q ⟨0, by decide⟩ = domValAt vIdx)
    {learned : ClauseTrie} {startIdx cnt : Nat} {words : List Nat}
    (hprev : AllLearnedUpToSat q learned startIdx)
    (hslice : verifyStepSlice vIdx learned startIdx cnt words = true) :
    AllLearnedUpToSat q learned (startIdx + cnt) :=
  checkSliceStepsAux_sound hq hv_lo hv_hi hq_anchor cnt startIdx
    (unpackSliceWords words []) hprev hslice

/-- Reaching the empty clause `[]` at `finalIdx < bound` contradicts `AllLearnedUpToSat`. -/
theorem false_of_allLearnedUpToSat_empty
    {q : Fin 119 → ℤ} {learned : ClauseTrie} {bound finalIdx : Nat}
    (hall : AllLearnedUpToSat q learned bound)
    (hlt : finalIdx < bound)
    (hempty : learned.lookup 12 finalIdx = some []) :
    False := by
  have hsat := hall finalIdx hlt [] hempty
  simp [evalClause] at hsat

end TruthMines.Results.TutteFiveFlowUnitVectors
