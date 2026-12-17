import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import TruthMines.CernyCubicResetBound.AutomataAndCorank

/-!
# Regular Automata: Word Collections, Double-Counting Identities, and Satisfiability

This module formalizes Rystsov's class of regular deterministic finite automata
(Rystsov 1995; Volkov `arXiv:2508.15655`, Entry D4) on the shared `Automaton` model,
proves exact preimage double-counting identities and automatic strong connectivity,
and certifies non-vacuity at every order `n ≥ 2` via the Černý series.
-/

namespace TruthMines.RegularAutomataReset

open scoped BigOperators
open TruthMines.CernyCubicResetBound

section Collection

variable {Q α : Type*} [DecidableEq Q]

/-- `W` is a regular collection of words of multiplicity `m ≥ 1` for `A` if for every ordered
pair of states `(p, r)` there are exactly `m` words in `W` sending `p` to `r`. -/
def IsRegularCollection (A : Automaton Q α) (W : Finset (List α)) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p r : Q, (W.filter (fun w => A.eval p w = r)).card = m

/-- `A` admits a regular word collection whose words all have length at most `ℓ`. -/
def IsRegularWithBound (A : Automaton Q α) (ℓ : ℕ) : Prop :=
  ∃ (W : Finset (List α)) (m : ℕ),
    (∀ w ∈ W, w.length ≤ ℓ) ∧ IsRegularCollection A W m

/-- An automaton `A` is *regular* (Rystsov 1995; Volkov `arXiv:2508.15655`, Entry D4) if there
exists a finite set of words `W` containing the empty word, all of length strictly less than
`|Q|`, and an integer `m ≥ 1` such that for any `p, r ∈ Q` there are exactly `m` words in `W`
sending `p` to `r`. -/
def IsRegular [Fintype Q] (A : Automaton Q α) : Prop :=
  ∃ (W : Finset (List α)) (m : ℕ),
    ([] : List α) ∈ W ∧
    (∀ w ∈ W, w.length < Fintype.card Q) ∧
    1 ≤ m ∧
    ∀ p r : Q, (W.filter (fun w => A.eval p w = r)).card = m

lemma IsRegular.isRegularWithBound [Fintype Q] [Nonempty Q] {A : Automaton Q α}
    (hReg : IsRegular A) :
    IsRegularWithBound A (Fintype.card Q - 1) := by
  have _hPos : 1 ≤ Fintype.card Q := Fintype.card_pos
  rcases hReg with ⟨W, m, -, hLen, hm, hCount⟩
  refine ⟨W, m, ?_, hm, hCount⟩
  intro w hw
  have hLt := hLen w hw
  omega

end Collection

section DoubleCounting

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

@[simp]
lemma preimage_nil (A : Automaton Q α) (T : Finset Q) :
    A.preimage T [] = T := by
  ext q
  simp

lemma preimage_append (A : Automaton Q α) (T : Finset Q) (x y : List α) :
    A.preimage T (x ++ y) = A.preimage (A.preimage T y) x := by
  ext q
  simp [Automaton.eval_append]

omit [Fintype Q] in
lemma IsRegularCollection.isStronglyConnected {A : Automaton Q α}
    {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m) :
    A.IsStronglyConnected := by
  intro src dst
  have hPos : 0 < (W.filter (fun w => A.eval src w = dst)).card := by
    rw [hCol.2 src dst]
    exact hCol.1
  rcases Finset.card_pos.mp hPos with ⟨w, hw⟩
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

lemma IsRegularCollection.card_filter_mem_preimage {A : Automaton Q α}
    {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m)
    (T : Finset Q) (q : Q) :
    (W.filter (fun y => q ∈ A.preimage T y)).card = m * T.card := by
  classical
  have hDecomp :
      W.filter (fun y => q ∈ A.preimage T y) =
        T.biUnion (fun r => W.filter (fun y => A.eval q y = r)) := by
    ext y
    simp only [Finset.mem_filter, Automaton.mem_preimage, Finset.mem_biUnion]
    constructor
    · rintro ⟨hyW, hyT⟩
      exact ⟨A.eval q y, hyT, hyW, rfl⟩
    · rintro ⟨r, hrT, hyW, rfl⟩
      exact ⟨hyW, hrT⟩
  rw [hDecomp, Finset.card_biUnion]
  · simp [hCol.2 q, Nat.mul_comm]
  · intro r₁ _ r₂ _ hNe
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h1 : A.eval q y = r₁ := (Finset.mem_filter.mp hy₁).2
    have h2 : A.eval q y = r₂ := (Finset.mem_filter.mp hy₂).2
    exact hNe (h1.symm.trans h2)

lemma IsRegularCollection.card_eq_mul_card [Nonempty Q] {A : Automaton Q α}
    {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m) :
    W.card = m * Fintype.card Q := by
  rcases ‹Nonempty Q› with ⟨q₀⟩
  have hUniv : W.filter (fun y => q₀ ∈ A.preimage Finset.univ y) = W := by
    ext y
    simp
  rw [← hUniv, hCol.card_filter_mem_preimage Finset.univ q₀, Finset.card_univ]

lemma IsRegularCollection.card_filter_notMem_preimage [Nonempty Q] {A : Automaton Q α}
    {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m)
    (T : Finset Q) (q : Q) :
    (W.filter (fun y => q ∉ A.preimage T y)).card = m * (Fintype.card Q - T.card) := by
  have hCompl :
      W.filter (fun y => q ∉ A.preimage T y) =
        W.filter (fun y => q ∈ A.preimage (Finset.univ \ T) y) := by
    ext y
    simp
  rw [hCompl, hCol.card_filter_mem_preimage (Finset.univ \ T) q,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

lemma IsRegularCollection.sum_card_preimage_append [Nonempty Q] {A : Automaton Q α}
    {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m)
    (T : Finset Q) (x : List α) :
    ∑ y ∈ W, (A.preimage T (x ++ y)).card = W.card * T.card := by
  have hEach :
      ∀ y : List α,
        (A.preimage T (x ++ y)).card =
          ∑ p : Q, if A.eval p x ∈ A.preimage T y then 1 else 0 := by
    intro y
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp [Automaton.eval_append]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  have hInner :
      ∀ p : Q,
        (∑ y ∈ W, if A.eval p x ∈ A.preimage T y then 1 else 0) = m * T.card := by
    intro p
    rw [← Finset.card_filter]
    exact hCol.card_filter_mem_preimage T (A.eval p x)
  simp_rw [hInner]
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hCol.card_eq_mul_card]
  ring

lemma IsRegularCollection.exists_card_lt_preimage_append_of_ne [Nonempty Q]
    {A : Automaton Q α} {W : Finset (List α)} {m : ℕ} (hCol : IsRegularCollection A W m)
    {T : Finset Q} {x y₀ : List α} (hy₀ : y₀ ∈ W)
    (hNe : (A.preimage T (x ++ y₀)).card ≠ T.card) :
    ∃ y ∈ W, T.card < (A.preimage T (x ++ y)).card := by
  by_contra hNoGt
  push Not at hNoGt
  have hStrictAt : (A.preimage T (x ++ y₀)).card < T.card :=
    lt_of_le_of_ne (hNoGt y₀ hy₀) hNe
  have hSumLt :
      ∑ y ∈ W, (A.preimage T (x ++ y)).card < ∑ _y ∈ W, T.card :=
    Finset.sum_lt_sum (fun y hy => hNoGt y hy) ⟨y₀, hy₀, hStrictAt⟩
  rw [hCol.sum_card_preimage_append T x, Finset.sum_const, Nat.nsmul_eq_mul] at hSumLt
  exact lt_irrefl _ hSumLt

lemma exists_letter_two_le_card_preimage_singleton {A : Automaton Q α}
    (hCard : 2 ≤ Fintype.card Q) (hSync : A.IsSynchronizing) :
    ∃ (sym : α) (q₀ : Q), 2 ≤ (A.preimage {q₀} [sym]).card := by
  by_contra hAllLeOne
  push Not at hAllLeOne
  have hStepInj : ∀ sym : α, Function.Injective (fun q : Q => A.step q sym) := by
    intro sym q₁ q₂ hEq
    by_contra hNe
    have hSub : ({q₁, q₂} : Finset Q) ⊆ A.preimage {A.step q₁ sym} [sym] := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq₂
      · simp
      · rcases Finset.mem_singleton.mp hq₂ with rfl
        simp [hEq.symm]
    have hTwo : 2 ≤ (A.preimage {A.step q₁ sym} [sym]).card := by
      calc
        2 = ({q₁, q₂} : Finset Q).card := (Finset.card_pair hNe).symm
        _ ≤ (A.preimage {A.step q₁ sym} [sym]).card := Finset.card_le_card hSub
    have hLt := hAllLeOne sym (A.step q₁ sym)
    omega
  have hEvalInj : ∀ w : List α, Function.Injective (fun q : Q => A.eval q w) := by
    intro w
    induction w with
    | nil => exact Function.injective_id
    | cons sym rest ih =>
        intro q₁ q₂ hEq
        exact hStepInj sym (ih hEq)
  rcases hSync with ⟨w, target, hTarget⟩
  have hNontriv : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases @exists_pair_ne Q hNontriv with ⟨q₁, q₂, hNe⟩
  exact hNe (hEvalInj w ((hTarget q₁).trans (hTarget q₂).symm))

end DoubleCounting

section CernyWitness

/-- The `n`-state Černý automaton (`n ≥ 2`): `false` merges `0 ↦ 1` while fixing all other states,
and `true` shifts `q ↦ (q + 1) mod n`. -/
def cernyAutomaton (n : ℕ) (hn : 2 ≤ n) : Automaton (Fin n) Bool where
  step q b :=
    match b with
    | false => if q.val = 0 then ⟨1, by omega⟩ else q
    | true => ⟨(q.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma cernyAutomaton_eval_replicate_true {n : ℕ} (hn : 2 ≤ n) (q : Fin n) (k : ℕ) :
    ((cernyAutomaton n hn).eval q (List.replicate k true)).val = (q.val + k) % n := by
  induction k generalizing q with
  | zero =>
      simp [Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
      rw [List.replicate_succ, Automaton.eval_cons, ih]
      change (((q.val + 1) % n) + k) % n = (q.val + (k + 1)) % n
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-- For every `n ≥ 2`, the `n`-state Černý automaton is regular (Volkov Entry D4) and
synchronizing. -/
theorem cernyAutomaton_isRegular_and_isSynchronizing (n : ℕ) (hn : 2 ≤ n) :
    IsRegular (cernyAutomaton n hn) ∧ (cernyAutomaton n hn).IsSynchronizing := by
  constructor
  · let W : Finset (List Bool) := (Finset.range n).image (fun k => List.replicate k true)
    refine ⟨W, 1, ?_, ?_, le_rfl, ?_⟩
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
      simp only [List.length_replicate, Fintype.card_fin]
      exact Finset.mem_range.mp hk
    · intro p r
      let k₀ : ℕ := (r.val + n - p.val) % n
      have hk₀Lt : k₀ < n := Nat.mod_lt _ (by omega)
      have hFilterEq :
          W.filter (fun w => (cernyAutomaton n hn).eval p w = r) =
            {List.replicate k₀ true} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwW, hEval⟩
          rcases Finset.mem_image.mp hwW with ⟨k, hkRange, rfl⟩
          have hkLt : k < n := Finset.mem_range.mp hkRange
          have hVal := congrArg Fin.val hEval
          rw [cernyAutomaton_eval_replicate_true hn p k] at hVal
          have hkEq : k = k₀ := by
            have hpLt := p.isLt
            have hrLt := r.isLt
            dsimp [k₀]
            by_cases hCmp : p.val ≤ r.val
            · have h1 : (r.val + n - p.val) % n = r.val - p.val := by
                have hRewrite : r.val + n - p.val = (r.val - p.val) + n := by omega
                rw [hRewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              by_cases hSum : p.val + k < n
              · rw [Nat.mod_eq_of_lt hSum] at hVal
                omega
              · have hSubMod : (p.val + k) % n = p.val + k - n := by
                  have hEqAdd : p.val + k = (p.val + k - n) + n := by omega
                  conv_lhs => rw [hEqAdd]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hSubMod] at hVal
                omega
            · have h1 : (r.val + n - p.val) % n = r.val + n - p.val :=
                Nat.mod_eq_of_lt (by omega)
              rw [h1]
              by_cases hSum : p.val + k < n
              · rw [Nat.mod_eq_of_lt hSum] at hVal
                omega
              · have hSubMod : (p.val + k) % n = p.val + k - n := by
                  have hEqAdd : p.val + k = (p.val + k - n) + n := by omega
                  conv_lhs => rw [hEqAdd]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hSubMod] at hVal
                omega
          rw [hkEq]
        · rintro rfl
          refine ⟨Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr hk₀Lt, rfl⟩, ?_⟩
          ext
          rw [cernyAutomaton_eval_replicate_true hn p k₀]
          dsimp [k₀]
          rw [Nat.add_mod_mod]
          have hpLt := p.isLt
          have hrLt := r.isLt
          have hSumEq : p.val + (r.val + n - p.val) = r.val + n := by omega
          rw [hSumEq, Nat.add_mod_right, Nat.mod_eq_of_lt hrLt]
      rw [hFilterEq, Finset.card_singleton]
  · let decWord : List Bool := false :: List.replicate (n - 1) true
    have hDec : ∀ q : Fin n, ((cernyAutomaton n hn).eval q decWord).val = q.val - 1 := by
      intro q
      dsimp [decWord]
      rw [cernyAutomaton_eval_replicate_true]
      dsimp [cernyAutomaton]
      have hqLt := q.isLt
      split_ifs with hZero
      · have hEqN : 1 + (n - 1) = n := by omega
        rw [hEqN, Nat.mod_self, hZero]
      · have hEqAdd : q.val + (n - 1) = (q.val - 1) + n := by omega
        rw [hEqAdd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hIter :
        ∀ (t : ℕ) (q : Fin n),
          ((cernyAutomaton n hn).eval q ((List.replicate t decWord).flatten)).val = q.val - t := by
      intro t
      induction t with
      | zero => intro q; simp
      | succ t ih =>
          intro q
          rw [List.replicate_succ, List.flatten_cons, Automaton.eval_append, ih, hDec]
          omega
    refine ⟨(List.replicate (n - 1) decWord).flatten, ⟨0, by omega⟩, fun q => ?_⟩
    ext
    rw [hIter (n - 1) q]
    have hqLt := q.isLt
    simp only
    omega

end CernyWitness

end TruthMines.RegularAutomataReset
