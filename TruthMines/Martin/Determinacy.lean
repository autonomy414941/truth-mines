module

public import TruthMines.Martin.Games
import Mathlib.Tactic.Linarith

/-! # Martin's Borel Determinacy via k-coverings and closed unraveling -/

@[expose] public noncomputable section

open scoped Classical
open Set Filter Topology

namespace TruthMines.Martin

/-! ## Shortest suffix utilities -/

/-- Length-`n` suffix of a reversed history `u` (i.e., first `n` moves). -/
def suffixOfLen {A : Type} (u : List A) (n : ℕ) : List A :=
  u.drop (u.length - n)

theorem suffixOfLen_suffix {A : Type} (u : List A) (n : ℕ) :
    suffixOfLen u n <:+ u :=
  List.drop_suffix _ _

theorem suffixOfLen_length {A : Type} {u : List A} {n : ℕ} (h : n ≤ u.length) :
    (suffixOfLen u n).length = n := by
  simp [suffixOfLen]; omega

theorem suffixOfLen_self {A : Type} (u : List A) :
    suffixOfLen u u.length = u := by
  simp [suffixOfLen]

theorem suffixOfLen_takeRev {A : Type} {m n : ℕ} (h : n ≤ m) (x : ℕ → A) :
    suffixOfLen (takeRev m x) n = takeRev n x := by
  simp only [suffixOfLen, takeRev_length]
  have hdrop := takeRev_drop (m - n) n x
  rwa [show m - n + n = m by omega] at hdrop

theorem suffixOfLen_of_suffix {A : Type} {u v : List A} {n : ℕ}
    (huv : u <:+ v) (hn : n ≤ u.length) :
    suffixOfLen v n = suffixOfLen u n := by
  have hle : n ≤ v.length := le_trans hn huv.length_le
  exact eq_of_suffix_same_length
    (suffixOfLen_suffix v n)
    ((suffixOfLen_suffix u n).trans huv)
    (by rw [suffixOfLen_length hle, suffixOfLen_length hn])

theorem suffixOfLen_eq_of_suffix {A : Type} {u v : List A} (h : u <:+ v) :
    suffixOfLen v u.length = u :=
  (suffix_iff_drop.mp h).2

/-- The unique shortest suffix of `u` satisfying `P`. -/
def shortestSuffix {A : Type} (P : List A → Prop) (u : List A)
    (h : ∃ v, v <:+ u ∧ P v) : List A :=
  have hex : ∃ n, n ≤ u.length ∧ P (suffixOfLen u n) := by
    obtain ⟨v, hv, hPv⟩ := h
    exact ⟨v.length, hv.length_le, by rwa [suffixOfLen_eq_of_suffix hv]⟩
  suffixOfLen u (Nat.find hex)

theorem shortestSuffix_suffix {A : Type} (P : List A → Prop) (u : List A)
    (h : ∃ v, v <:+ u ∧ P v) : shortestSuffix P u h <:+ u :=
  suffixOfLen_suffix u _

theorem shortestSuffix_prop {A : Type} (P : List A → Prop) (u : List A)
    (h : ∃ v, v <:+ u ∧ P v) : P (shortestSuffix P u h) := by
  dsimp only [shortestSuffix]
  exact (Nat.find_spec (show ∃ n, n ≤ u.length ∧ P (suffixOfLen u n) from by
    obtain ⟨v, hv, hPv⟩ := h
    exact ⟨v.length, hv.length_le, by rwa [suffixOfLen_eq_of_suffix hv]⟩)).2

theorem shortestSuffix_length_le {A : Type} (P : List A → Prop) (u : List A)
    (h : ∃ v, v <:+ u ∧ P v) {w : List A} (hw : w <:+ u) (hPw : P w) :
    (shortestSuffix P u h).length ≤ w.length := by
  dsimp only [shortestSuffix]
  have hex : ∃ n, n ≤ u.length ∧ P (suffixOfLen u n) :=
    ⟨w.length, hw.length_le, by rwa [suffixOfLen_eq_of_suffix hw]⟩
  rw [suffixOfLen_length (Nat.find_spec hex).1]
  exact Nat.find_min' hex ⟨hw.length_le, by rwa [suffixOfLen_eq_of_suffix hw]⟩

theorem shortestSuffix_eq_of_suffix {A : Type} (P : List A → Prop) {u u' : List A}
    (hsub : u <:+ u') (hu : ∃ v, v <:+ u ∧ P v) (hu' : ∃ v, v <:+ u' ∧ P v) :
    shortestSuffix P u' hu' = shortestSuffix P u hu := by
  have hle1 : (shortestSuffix P u' hu').length ≤ (shortestSuffix P u hu).length :=
    shortestSuffix_length_le P u' hu' ((shortestSuffix_suffix P u hu).trans hsub)
      (shortestSuffix_prop P u hu)
  have hle_u : (shortestSuffix P u' hu').length ≤ u.length :=
    le_trans hle1 (shortestSuffix_suffix P u hu).length_le
  have hsuf_u : shortestSuffix P u' hu' <:+ u := by
    have h1 := suffixOfLen_eq_of_suffix (shortestSuffix_suffix P u' hu')
    rw [suffixOfLen_of_suffix hsub hle_u] at h1
    rw [← h1]
    exact suffixOfLen_suffix u _
  have hle2 : (shortestSuffix P u hu).length ≤ (shortestSuffix P u' hu').length :=
    shortestSuffix_length_le P u hu hsuf_u (shortestSuffix_prop P u' hu')
  exact eq_of_suffix_same_length
    (shortestSuffix_suffix P u' hu')
    ((shortestSuffix_suffix P u hu).trans hsub)
    (le_antisymm hle1 hle2)

theorem shortestSuffix_takeRev {A : Type} (P : List A → Prop) (x : ℕ → A)
    (hex : ∃ n, P (takeRev n x)) {m : ℕ} (hm : Nat.find hex ≤ m) :
    shortestSuffix P (takeRev m x)
      ⟨takeRev (Nat.find hex) x, takeRev_suffix hm x, Nat.find_spec hex⟩ =
      takeRev (Nat.find hex) x := by
  set n₀ := Nat.find hex
  have hex' : ∃ v, v <:+ takeRev m x ∧ P v := ⟨takeRev n₀ x, takeRev_suffix hm x, Nat.find_spec hex⟩
  have h1 := shortestSuffix_suffix P (takeRev m x) hex'
  have hlen1 : (shortestSuffix P (takeRev m x) hex').length ≤ n₀ := by
    have := shortestSuffix_length_le P (takeRev m x) hex'
      (takeRev_suffix hm x) (Nat.find_spec hex)
    simpa using this
  have hteq : takeRev (shortestSuffix P (takeRev m x) hex').length x =
      shortestSuffix P (takeRev m x) hex' := takeRev_eq_of_suffix h1
  have hP : P (takeRev (shortestSuffix P (takeRev m x) hex').length x) := by
    rw [hteq]; exact shortestSuffix_prop P (takeRev m x) hex'
  have hlen2 : n₀ ≤ (shortestSuffix P (takeRev m x) hex').length := Nat.find_min' hex hP
  exact eq_of_suffix_same_length h1 (takeRev_suffix hm x)
    (by rw [takeRev_length]; exact le_antisymm hlen1 hlen2)

/-! ## Quasi-strategies for Martin's Closed Unraveling Lemma -/

/-- A Player-I quasi-strategy in `T` starting from position `v₀`:
nonempty legal moves for I (even lengths), all legal moves for II (odd lengths). -/
structure IsQuasiI {A : Type} (T : PrunedTree A) (v₀ : List A) (Q : List A → Prop) : Prop where
  base : Q v₀
  subset : ∀ v, Q v → v₀ <:+ v ∧ T.mem v
  prefix_closed : ∀ a v, v₀ <:+ v → Q (a :: v) → Q v
  moveI : ∀ v, Q v → v.length % 2 = 0 → ∃ a, Q (a :: v)
  moveII : ∀ v a, Q v → v.length % 2 = 1 → T.mem (a :: v) → Q (a :: v)

/-- A Player-II quasi-strategy in `T` starting from position `w₀`:
nonempty legal moves for II (odd lengths), all legal moves for I (even lengths). -/
structure IsQuasiII {A : Type} (T : PrunedTree A) (w₀ : List A) (Q : List A → Prop) : Prop where
  base : Q w₀
  subset : ∀ v, Q v → w₀ <:+ v ∧ T.mem v
  prefix_closed : ∀ a v, w₀ <:+ v → Q (a :: v) → Q v
  moveII : ∀ v, Q v → v.length % 2 = 1 → ∃ a, Q (a :: v)
  moveI : ∀ v a, Q v → v.length % 2 = 0 → T.mem (a :: v) → Q (a :: v)

theorem IsQuasiI.full {A : Type} (T : PrunedTree A) {v₀ : List A} (hv₀ : T.mem v₀) :
    IsQuasiI T v₀ (fun v => v₀ <:+ v ∧ T.mem v) where
  base := ⟨List.suffix_rfl, hv₀⟩
  subset _ h := h
  prefix_closed a v hv h := ⟨hv, T.prefix_closed a v h.2⟩
  moveI v h _ :=
    let ⟨a, ha⟩ := T.pruned v h.2
    ⟨a, h.1.trans (List.suffix_cons a v), ha⟩
  moveII v a h _ ha := ⟨h.1.trans (List.suffix_cons a v), ha⟩

theorem IsQuasiII.full {A : Type} (T : PrunedTree A) {w₀ : List A} (hw₀ : T.mem w₀) :
    IsQuasiII T w₀ (fun v => w₀ <:+ v ∧ T.mem v) where
  base := ⟨List.suffix_rfl, hw₀⟩
  subset _ h := h
  prefix_closed a v hv h := ⟨hv, T.prefix_closed a v h.2⟩
  moveII v h _ :=
    let ⟨a, ha⟩ := T.pruned v h.2
    ⟨a, h.1.trans (List.suffix_cons a v), ha⟩
  moveI v a h _ ha := ⟨h.1.trans (List.suffix_cons a v), ha⟩

theorem IsQuasiI.pruned {A : Type} {T : PrunedTree A} {v₀ : List A} {Q : List A → Prop}
    (hQ : IsQuasiI T v₀ Q) {v : List A} (hv : Q v) : ∃ a, Q (a :: v) := by
  by_cases hev : v.length % 2 = 0
  · exact hQ.moveI v hv hev
  · have hodd : v.length % 2 = 1 := by omega
    obtain ⟨a, ha⟩ := T.pruned v (hQ.subset v hv).2
    exact ⟨a, hQ.moveII v a hv hodd ha⟩

/-! ## Martin's Closed Unraveling Construction (Kechris Lemma 20.6) -/

/-- Alphabet for Martin's closed unraveling tree `T'`. Stays in `Type 0` whenever `A : Type 0`. -/
inductive UnravelMove (A : Type) : Type
  | plain (a : A)
  | qI (a : A) (Q : List A → Prop)
  | opt0 (b : A) (v : List A)
  | opt1 (b : A) (Q : List A → Prop)

/-- Projection from unraveling moves back to `A`. -/
def UnravelMove.step {A : Type} : UnravelMove A → A
  | .plain a => a
  | .qI a _ => a
  | .opt0 b _ => b
  | .opt1 b _ => b

@[simp] theorem map_step_plain {A : Type} (u : List A) :
    (u.map UnravelMove.plain).map UnravelMove.step = u := by
  induction u with
  | nil => rfl
  | cons a s ih => simp [UnravelMove.step, ih]

/-- Predicate recognizing Option 1 moves (used to show preimage of closed `F` is clopen). -/
def UnravelMove.isOpt1 {A : Type} : UnravelMove A → Bool
  | .opt1 _ _ => true
  | _ => false

/-- Lift a reversed history `u` in `T` by inserting `m1` at move index `2 * k`
and `m2` at move index `2 * k + 1`, with `.plain` everywhere else. -/
def liftWith2 {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) : List A → List (UnravelMove A)
  | [] => []
  | a :: s =>
    let mv :=
      if s.length = 2 * k then m1
      else if s.length = 2 * k + 1 then m2
      else .plain a
    mv :: liftWith2 k m1 m2 s

@[simp] theorem liftWith2_length {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) (u : List A) :
    (liftWith2 k m1 m2 u).length = u.length := by
  induction u with
  | nil => rfl
  | cons a s ih => simp [liftWith2, ih]

theorem liftWith2_short {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) {u : List A}
    (hu : u.length ≤ 2 * k) : liftWith2 k m1 m2 u = u.map .plain := by
  induction u with
  | nil => rfl
  | cons a s ih =>
    simp only [List.length_cons] at hu
    have h1 : s.length ≠ 2 * k := by omega
    have h2 : s.length ≠ 2 * k + 1 := by omega
    simp [liftWith2, h1, h2, ih (by omega)]

theorem liftWith2_takeRev {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) (n : ℕ) (x : ℕ → A) :
    liftWith2 k m1 m2 (takeRev n x) =
      takeRev n (fun i => if i = 2 * k then m1 else if i = 2 * k + 1 then m2 else .plain (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [takeRev_succ, liftWith2, ih]

theorem moveAt_cons_lt {A : Type} (a : A) (s : List A) {i : ℕ} (hi : i < s.length) :
    moveAt (a :: s) i = moveAt s i := by
  simp only [moveAt, List.length_cons, show i < s.length + 1 by omega, hi,
    ↓reduceDIte, List.get_eq_getElem]
  congr 1
  have hidx : s.length + 1 - 1 - i = (s.length - 1 - i) + 1 := by omega
  simp only [hidx, List.getElem_cons_succ]

theorem moveAt_cons_self {A : Type} (a : A) (s : List A) :
    moveAt (a :: s) s.length = some a := by
  simp [moveAt]

theorem moveAt_of_suffix {A : Type} {u v : List A} (h : u <:+ v) {i : ℕ} (hi : i < u.length) :
    moveAt v i = moveAt u i := by
  obtain ⟨d, rfl⟩ := h
  induction d with
  | nil => rfl
  | cons a d ih =>
    rw [List.cons_append, moveAt_cons_lt a (d ++ u) (by simp; omega), ih]

theorem moveAt_liftWith2_eq1 {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) {u : List A}
    (h : 2 * k < u.length) : moveAt (liftWith2 k m1 m2 u) (2 * k) = some m1 := by
  induction u with
  | nil => simp at h
  | cons a s ih =>
    simp only [List.length_cons] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with hEq | hLt
    · simp only [liftWith2, hEq.symm, ↓reduceIte]
      have hlen : (liftWith2 k m1 m2 s).length = 2 * k := by simp [hEq]
      rw [← hlen, moveAt_cons_self]
    · simp only [liftWith2]
      rw [moveAt_cons_lt _ (liftWith2 k m1 m2 s) (by simp; omega)]
      exact ih hLt

theorem moveAt_liftWith2_eq2 {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) {u : List A}
    (h : 2 * k + 1 < u.length) : moveAt (liftWith2 k m1 m2 u) (2 * k + 1) = some m2 := by
  induction u with
  | nil => simp at h
  | cons a s ih =>
    simp only [List.length_cons] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with hEq | hLt
    · have hne : ¬ 2 * k + 1 = 2 * k := by omega
      simp only [liftWith2, ← hEq, hne, ↓reduceIte]
      have hlen : (liftWith2 k m1 m2 s).length = 2 * k + 1 := by simp [hEq]
      rw [← hlen, moveAt_cons_self]
    · simp only [liftWith2]
      rw [moveAt_cons_lt _ (liftWith2 k m1 m2 s) (by simp; omega)]
      exact ih hLt

theorem liftWith2_map_step {A : Type} (k : ℕ) (m1 m2 : UnravelMove A) {u : List A}
    (h1 : 2 * k < u.length → moveAt u (2 * k) = some m1.step)
    (h2 : 2 * k + 1 < u.length → moveAt u (2 * k + 1) = some m2.step) :
    (liftWith2 k m1 m2 u).map UnravelMove.step = u := by
  induction u with
  | nil => rfl
  | cons a s ih =>
    simp only [liftWith2, List.map_cons, List.cons.injEq]
    constructor
    · split_ifs with hs1 hs2
      · have hm := h1 (by simp [hs1])
        rw [← hs1, moveAt_cons_self] at hm
        injection hm with hEq; exact hEq.symm
      · have hm := h2 (by simp [hs2])
        rw [← hs2, moveAt_cons_self] at hm
        injection hm with hEq; exact hEq.symm
      · rfl
    · apply ih
      · intro hlt
        have hm := h1 (by simp; omega)
        rwa [moveAt_cons_lt a s hlt] at hm
      · intro hlt
        have hm := h2 (by simp; omega)
        rwa [moveAt_cons_lt a s hlt] at hm

/-- Single-step legality condition for Martin's closed unraveling tree `T'`. -/
def stepLegal {A : Type} (T : PrunedTree A) (S : List A → Prop) (k : ℕ)
    (a' : UnravelMove A) (s' : List (UnravelMove A)) : Prop :=
  let u := s'.map UnravelMove.step
  if s'.length < 2 * k then
    ∃ a, a' = .plain a ∧ T.mem (a :: u)
  else if s'.length = 2 * k then
    ∃ a Q_I, a' = .qI a Q_I ∧ T.mem (a :: u) ∧ IsQuasiI T (a :: u) Q_I
  else if s'.length = 2 * k + 1 then
    match s' with
    | .qI _ Q_I :: _ =>
      (∃ b v, a' = .opt0 b v ∧ T.mem (b :: u) ∧ (b :: u) <:+ v ∧ Q_I v ∧ ¬ S v) ∨
      (∃ b Q_II, a' = .opt1 b Q_II ∧ T.mem (b :: u) ∧ IsQuasiII T (b :: u) Q_II ∧
        ∀ w, Q_I w → Q_II w → S w)
    | _ => False
  else
    match moveAt s' (2 * k), moveAt s' (2 * k + 1) with
    | some (.qI _ _), some (.opt0 _ v) =>
      ∃ c, a' = .plain c ∧ T.mem (c :: u) ∧ (u.length < v.length → (c :: u) <:+ v)
    | some (.qI _ Q_I), some (.opt1 _ Q_II) =>
      ∃ c, a' = .plain c ∧ Q_I (c :: u) ∧ Q_II (c :: u)
    | _, _ => False

/-- Tree membership predicate for Martin's closed unraveling tree `T'`. -/
def unravelMem {A : Type} (T : PrunedTree A) (S : List A → Prop) (k : ℕ) :
    List (UnravelMove A) → Prop
  | [] => True
  | a' :: s' => unravelMem T S k s' ∧ stepLegal T S k a' s'

theorem stepLegal_lt {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {a' : UnravelMove A} {s' : List (UnravelMove A)} (h : s'.length < 2 * k) :
    stepLegal T S k a' s' ↔ ∃ a, a' = .plain a ∧ T.mem (a :: s'.map UnravelMove.step) := by
  simp only [stepLegal, h, ↓reduceIte]

theorem stepLegal_eq {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {a' : UnravelMove A} {s' : List (UnravelMove A)} (h : s'.length = 2 * k) :
    stepLegal T S k a' s' ↔
      ∃ a Q_I, a' = .qI a Q_I ∧ T.mem (a :: s'.map UnravelMove.step) ∧
        IsQuasiI T (a :: s'.map UnravelMove.step) Q_I := by
  simp only [stepLegal, h, lt_self_iff_false, ↓reduceIte]

theorem stepLegal_succ {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {a' : UnravelMove A} {a : A} {Q_I : List A → Prop} {rest : List (UnravelMove A)}
    (h : rest.length = 2 * k) :
    stepLegal T S k a' (.qI a Q_I :: rest) ↔
      (∃ b v, a' = .opt0 b v ∧ T.mem (b :: (UnravelMove.qI a Q_I :: rest).map UnravelMove.step) ∧
        (b :: (UnravelMove.qI a Q_I :: rest).map UnravelMove.step) <:+ v ∧ Q_I v ∧ ¬ S v) ∨
      (∃ b Q_II, a' = .opt1 b Q_II ∧ T.mem (b :: (UnravelMove.qI a Q_I :: rest).map UnravelMove.step) ∧
        IsQuasiII T (b :: (UnravelMove.qI a Q_I :: rest).map UnravelMove.step) Q_II ∧
        ∀ w, Q_I w → Q_II w → S w) := by
  have h1 : ¬ 2 * k + 1 < 2 * k := by omega
  have h2 : ¬ 2 * k + 1 = 2 * k := by omega
  simp only [stepLegal, List.length_cons, h, h1, h2, ↓reduceIte]

theorem stepLegal_ge_opt0 {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {a' : UnravelMove A} {s' : List (UnravelMove A)} (h : 2 * k + 2 ≤ s'.length)
    {a : A} {Q_I : List A → Prop} {b : A} {v : List A}
    (hm1 : moveAt s' (2 * k) = some (.qI a Q_I))
    (hm2 : moveAt s' (2 * k + 1) = some (.opt0 b v)) :
    stepLegal T S k a' s' ↔
      ∃ c, a' = .plain c ∧ T.mem (c :: s'.map UnravelMove.step) ∧
        ((s'.map UnravelMove.step).length < v.length → (c :: s'.map UnravelMove.step) <:+ v) := by
  have h1 : ¬ s'.length < 2 * k := by omega
  have h2 : ¬ s'.length = 2 * k := by omega
  have h3 : ¬ s'.length = 2 * k + 1 := by omega
  simp only [stepLegal, h1, h2, h3, ↓reduceIte, hm1, hm2]

theorem stepLegal_ge_opt1 {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {a' : UnravelMove A} {s' : List (UnravelMove A)} (h : 2 * k + 2 ≤ s'.length)
    {a : A} {Q_I : List A → Prop} {b : A} {Q_II : List A → Prop}
    (hm1 : moveAt s' (2 * k) = some (.qI a Q_I))
    (hm2 : moveAt s' (2 * k + 1) = some (.opt1 b Q_II)) :
    stepLegal T S k a' s' ↔
      ∃ c, a' = .plain c ∧ Q_I (c :: s'.map UnravelMove.step) ∧ Q_II (c :: s'.map UnravelMove.step) := by
  have h1 : ¬ s'.length < 2 * k := by omega
  have h2 : ¬ s'.length = 2 * k := by omega
  have h3 : ¬ s'.length = 2 * k + 1 := by omega
  simp only [stepLegal, h1, h2, h3, ↓reduceIte, hm1, hm2]

theorem unravelMem_of_suffix {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {u v : List (UnravelMove A)} (huv : u <:+ v) (hv : unravelMem T S k v) :
    unravelMem T S k u := by
  obtain ⟨d, rfl⟩ := huv
  induction d with
  | nil => exact hv
  | cons _ d ih => exact ih hv.1

theorem unravelMem_map_mem {A : Type} (T : PrunedTree A) (S : List A → Prop) (k : ℕ)
    {s' : List (UnravelMove A)} (hs : unravelMem T S k s') :
    T.mem (s'.map UnravelMove.step) := by
  cases s' with
  | nil => exact T.root
  | cons a' s' =>
    have hstep := hs.2
    simp only [stepLegal] at hstep
    split_ifs at hstep with h1 h2 h3
    · rcases hstep with ⟨a, rfl, hmem⟩; exact hmem
    · rcases hstep with ⟨a, Q_I, rfl, hmem, _⟩; exact hmem
    · cases s' with
      | nil => exact False.elim hstep
      | cons m rest =>
        cases m with
        | plain _ | opt0 _ _ | opt1 _ _ => exact False.elim hstep
        | qI _ Q_I =>
          rcases hstep with ⟨b, v, rfl, hmem, _, _, _⟩ | ⟨b, Q_II, rfl, hmem, _, _⟩
          · exact hmem
          · exact hmem
    · cases hm1 : moveAt s' (2 * k) with
      | none => rw [hm1] at hstep; exact False.elim hstep
      | some m1 =>
        cases m1 with
        | plain _ | opt0 _ _ | opt1 _ _ => rw [hm1] at hstep; exact False.elim hstep
        | qI _ Q_I =>
          cases hm2 : moveAt s' (2 * k + 1) with
          | none => rw [hm1, hm2] at hstep; exact False.elim hstep
          | some m2 =>
            cases m2 with
            | plain _ | qI _ _ => rw [hm1, hm2] at hstep; exact False.elim hstep
            | opt0 _ v =>
              rw [hm1, hm2] at hstep
              rcases hstep with ⟨c, rfl, hmem, _⟩
              exact hmem
            | opt1 _ Q_II =>
              rw [hm1, hm2] at hstep
              rcases hstep with ⟨c, rfl, hQI, _⟩
              -- Q_I came from the move at 2*k, which is valid in T!
              -- Extract IsQuasiI from unravelMem at suffix of length 2*k+1:
              have hlen : 2 * k + 1 ≤ s'.length := by omega
              have hsuf := suffixOfLen_suffix s' (2 * k + 1)
              have hmem_suf : unravelMem T S k (suffixOfLen s' (2 * k + 1)) :=
                unravelMem_of_suffix hsuf hs.1
              have hlen_suf : (suffixOfLen s' (2 * k + 1)).length = 2 * k + 1 :=
                suffixOfLen_length hlen
              cases hsuf_eq : suffixOfLen s' (2 * k + 1) with
              | nil => simp [hsuf_eq] at hlen_suf
              | cons m0 rest0 =>
                have hrest_len : rest0.length = 2 * k := by
                  rw [hsuf_eq, List.length_cons] at hlen_suf; omega
                have hmv := moveAt_of_suffix hsuf (show 2 * k < (suffixOfLen s' (2 * k + 1)).length by omega)
                rw [hm1, hsuf_eq, ← hrest_len, moveAt_cons_self] at hmv
                injection hmv with hm0
                subst hm0
                rw [hsuf_eq] at hmem_suf
                have hst0 := (stepLegal_eq hrest_len).mp hmem_suf.2
                rcases hst0 with ⟨a0, Q0, hEq, _, hQI0⟩
                injection hEq with _ hQeq
                subst hQeq
                exact (hQI0.subset _ hQI).2

/-- Extract `IsQuasiI` for the move at index `2 * k` of any valid position `s'` of length `> 2 * k`. -/
theorem unravelMem_moveAt_qI {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {s' : List (UnravelMove A)} (hs : unravelMem T S k s') (hlen : 2 * k < s'.length) :
    ∃ a Q_I, moveAt s' (2 * k) = some (.qI a Q_I) ∧
      IsQuasiI T ((suffixOfLen s' (2 * k + 1)).map UnravelMove.step) Q_I := by
  have hsuf := suffixOfLen_suffix s' (2 * k + 1)
  have hlen_suf : (suffixOfLen s' (2 * k + 1)).length = 2 * k + 1 := suffixOfLen_length (by omega)
  have hmem_suf : unravelMem T S k (suffixOfLen s' (2 * k + 1)) :=
    unravelMem_of_suffix hsuf hs
  cases hsuf_eq : suffixOfLen s' (2 * k + 1) with
  | nil => simp [hsuf_eq] at hlen_suf
  | cons m0 rest0 =>
    have hrest_len : rest0.length = 2 * k := by
      rw [hsuf_eq, List.length_cons] at hlen_suf; omega
    rw [hsuf_eq] at hmem_suf
    have hst0 := (stepLegal_eq hrest_len).mp hmem_suf.2
    rcases hst0 with ⟨a, Q_I, rfl, _, hQI⟩
    have hmv := moveAt_of_suffix hsuf (show 2 * k < (suffixOfLen s' (2 * k + 1)).length by omega)
    rw [hsuf_eq] at hmv
    have hmv' : moveAt (UnravelMove.qI a Q_I :: rest0) (2 * k) = some (.qI a Q_I) := by
      rw [← hrest_len, moveAt_cons_self]
    rw [hmv'] at hmv
    exact ⟨a, Q_I, hmv, by simpa [List.map_cons, UnravelMove.step] using hQI⟩

/-- Extract Option 0 or Option 1 data at index `2 * k + 1` of any valid position `s'` of length `> 2 * k + 1`. -/
theorem unravelMem_moveAt_opt {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {s' : List (UnravelMove A)} (hs : unravelMem T S k s') (hlen : 2 * k + 1 < s'.length) :
    ∃ a Q_I, moveAt s' (2 * k) = some (.qI a Q_I) ∧
      IsQuasiI T ((suffixOfLen s' (2 * k + 1)).map UnravelMove.step) Q_I ∧
      ((∃ b v, moveAt s' (2 * k + 1) = some (.opt0 b v) ∧
          ((suffixOfLen s' (2 * k + 2)).map UnravelMove.step) <:+ v ∧ Q_I v ∧ ¬ S v) ∨
       (∃ b Q_II, moveAt s' (2 * k + 1) = some (.opt1 b Q_II) ∧
          IsQuasiII T ((suffixOfLen s' (2 * k + 2)).map UnravelMove.step) Q_II ∧
          ∀ w, Q_I w → Q_II w → S w)) := by
  obtain ⟨a, Q_I, hmv1, hQI⟩ := unravelMem_moveAt_qI hs (by omega)
  have hsuf := suffixOfLen_suffix s' (2 * k + 2)
  have hlen_suf : (suffixOfLen s' (2 * k + 2)).length = 2 * k + 2 := suffixOfLen_length (by omega)
  have hmem_suf : unravelMem T S k (suffixOfLen s' (2 * k + 2)) :=
    unravelMem_of_suffix hsuf hs
  cases hsuf_eq : suffixOfLen s' (2 * k + 2) with
  | nil => simp [hsuf_eq] at hlen_suf
  | cons m1 rest1 =>
    have hrest_len : rest1.length = 2 * k + 1 := by
      rw [hsuf_eq, List.length_cons] at hlen_suf; omega
    cases hrest1 : rest1 with
    | nil => simp [hrest1] at hrest_len
    | cons m0 rest0 =>
      have hmv0 := moveAt_of_suffix hsuf (show 2 * k < (suffixOfLen s' (2 * k + 2)).length by omega)
      rw [hmv1, hsuf_eq, hrest1] at hmv0
      have hlen0 : rest0.length = 2 * k := by rw [hrest1, List.length_cons] at hrest_len; omega
      rw [moveAt_cons_lt m1 (m0 :: rest0) (by simp [hlen0]), ← hlen0, moveAt_cons_self] at hmv0
      injection hmv0 with hm0_eq
      subst hm0_eq
      rw [hsuf_eq, hrest1] at hmem_suf
      have hst := (stepLegal_succ hlen0).mp hmem_suf.2
      have hmv2 := moveAt_of_suffix hsuf (show 2 * k + 1 < (suffixOfLen s' (2 * k + 2)).length by omega)
      rw [hsuf_eq, hrest1] at hmv2
      have hmv2' : moveAt (m1 :: UnravelMove.qI a Q_I :: rest0) (2 * k + 1) = some m1 := by
        rw [show 2 * k + 1 = (UnravelMove.qI a Q_I :: rest0).length by simp [hlen0], moveAt_cons_self]
      rw [hmv2'] at hmv2
      refine ⟨a, Q_I, hmv1, hQI, ?_⟩
      rcases hst with ⟨b, v, rfl, _, hsuf_v, hQIv, hnotS⟩ | ⟨b, Q_II, rfl, _, hQII, hstay⟩
      · left; exact ⟨b, v, hmv2, by simpa [List.map_cons, UnravelMove.step] using hsuf_v, hQIv, hnotS⟩
      · right; exact ⟨b, Q_II, hmv2, by simpa [List.map_cons, UnravelMove.step] using hQII, hstay⟩

/-- In Option 0, every valid position `s'` with `s'.length ≤ v.length` projects to a suffix of `v`. -/
theorem unravelMem_opt0_suffix {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {s' : List (UnravelMove A)} (hs : unravelMem T S k s')
    {b : A} {v : List A} (hmv2 : moveAt s' (2 * k + 1) = some (.opt0 b v))
    (hlen : 2 * k + 2 ≤ s'.length) (hle : s'.length ≤ v.length) :
    s'.map UnravelMove.step <:+ v := by
  induction s' with
  | nil => simp at hlen
  | cons a' s' ih =>
    simp only [List.length_cons] at hlen hle
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (show 2 * k + 1 < s'.length + 1 by omega)) with hEq | hLt
    · have hsuf_eq : suffixOfLen (a' :: s') (2 * k + 2) = a' :: s' := by
        rw [show 2 * k + 2 = (a' :: s').length by simp; omega, suffixOfLen_self]
      obtain ⟨_, _, _, _, hopt⟩ := unravelMem_moveAt_opt hs (by simp; omega)
      rcases hopt with ⟨b', v', hmv', hsuf_v, _, _⟩ | ⟨_, _, hmv', _, _⟩
      · rw [hmv2] at hmv'; injection hmv' with hEq'; injection hEq' with _ hv'
        subst hv'
        rwa [hsuf_eq] at hsuf_v
      · rw [hmv2] at hmv'; cases hmv'
    · obtain ⟨a, Q_I, hmv1, _⟩ := unravelMem_moveAt_qI hs.1 (by omega)
      rw [moveAt_cons_lt a' s' (by omega)] at hmv2
      have hst := (stepLegal_ge_opt0 (by omega) hmv1 hmv2).mp hs.2
      rcases hst with ⟨c, rfl, _, hstep_v⟩
      simpa [List.map_cons, UnravelMove.step] using hstep_v (by simp; omega)

/-- In Option 1, every valid position `s'` of length `≥ 2 * k + 2` lies in `Q_I ∩ Q_II`. -/
theorem unravelMem_opt1_mem {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {s' : List (UnravelMove A)} (hs : unravelMem T S k s')
    {a b : A} {Q_I Q_II : List A → Prop}
    (hmv1 : moveAt s' (2 * k) = some (.qI a Q_I))
    (hmv2 : moveAt s' (2 * k + 1) = some (.opt1 b Q_II))
    (hlen : 2 * k + 2 ≤ s'.length) :
    Q_I (s'.map UnravelMove.step) ∧ Q_II (s'.map UnravelMove.step) := by
  cases s' with
  | nil => simp at hlen
  | cons a' s' =>
    simp only [List.length_cons] at hlen
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (show 2 * k + 1 < s'.length + 1 by omega)) with hEq | hLt
    · have hsuf2 : suffixOfLen (a' :: s') (2 * k + 2) = a' :: s' := by
        rw [show 2 * k + 2 = (a' :: s').length by simp; omega, suffixOfLen_self]
      have hsuf1 : suffixOfLen (a' :: s') (2 * k + 1) = s' := by
        rw [show 2 * k + 1 = s'.length by omega]
        exact suffixOfLen_eq_of_suffix (List.suffix_cons a' s')
      obtain ⟨a₀, Q₀, hmv1', hQI, hopt⟩ := unravelMem_moveAt_opt hs (by simp; omega)
      rw [hmv1] at hmv1'; injection hmv1' with hEq1; injection hEq1 with _ hQ1
      subst hQ1
      rcases hopt with ⟨_, _, hmv2', _, _, _⟩ | ⟨b₀, Q₂, hmv2', hQII, _⟩
      · rw [hmv2] at hmv2'; cases hmv2'
      · rw [hmv2] at hmv2'; injection hmv2' with hEq2; injection hEq2 with _ hQ2
        subst hQ2
        rw [hsuf2] at hQII
        rw [hsuf1] at hQI
        have hmem_T := unravelMem_map_mem T S k hs
        refine ⟨?_, hQII.base⟩
        have hodd : (s'.map UnravelMove.step).length % 2 = 1 := by simp; omega
        exact hQI.moveII (s'.map UnravelMove.step) a'.step hQI.base hodd hmem_T
    · have hst := hs.2
      have hne1 : ¬ s'.length < 2 * k := by omega
      have hne2 : ¬ s'.length = 2 * k := by omega
      have hne3 : ¬ s'.length = 2 * k + 1 := by omega
      rw [moveAt_cons_lt a' s' (by omega)] at hmv1 hmv2
      simp only [stepLegal, hne1, hne2, hne3, ↓reduceIte, hmv1, hmv2] at hst
      rcases hst with ⟨c, rfl, hQI, hQII⟩
      exact ⟨hQI, hQII⟩

/-- Martin's closed unraveling pruned tree `T'`. -/
def unravelTree {A : Type} (T : PrunedTree A) (S : List A → Prop) (k : ℕ) :
    PrunedTree (UnravelMove A) where
  mem := unravelMem T S k
  root := trivial
  prefix_closed _ _ h := h.1
  pruned s' hs := by
    let u := s'.map UnravelMove.step
    have hu : T.mem u := unravelMem_map_mem T S k hs
    by_cases h1 : s'.length < 2 * k
    · obtain ⟨a, ha⟩ := T.pruned u hu
      exact ⟨.plain a, hs, by simp [stepLegal, h1, u, ha]⟩
    · by_cases h2 : s'.length = 2 * k
      · obtain ⟨a, ha⟩ := T.pruned u hu
        refine ⟨.qI a (fun v => (a :: u) <:+ v ∧ T.mem v), hs, ?_⟩
        rw [stepLegal_eq h2]
        exact ⟨a, _, rfl, ha, IsQuasiI.full T ha⟩
      · by_cases h3 : s'.length = 2 * k + 1
        · obtain ⟨a, Q_I, hmv1, hQI⟩ := unravelMem_moveAt_qI hs (by omega)
          cases hs'_eq : s' with
          | nil => simp [hs'_eq] at h3
          | cons m0 rest0 =>
            have hrest_len : rest0.length = 2 * k := by rw [hs'_eq, List.length_cons] at h3; omega
            rw [hs'_eq, ← hrest_len, moveAt_cons_self] at hmv1
            injection hmv1 with hm0
            subst hm0
            have hs_cons : unravelMem T S k (.qI a Q_I :: rest0) := hs'_eq ▸ hs
            obtain ⟨b, hb⟩ := T.pruned u hu
            have hu_eq : (UnravelMove.qI a Q_I :: rest0).map UnravelMove.step = u := by
              simp [u, hs'_eq]
            by_cases hex : ∃ v, (b :: u) <:+ v ∧ Q_I v ∧ ¬ S v
            · obtain ⟨v, hsv, hQIv, hnotS⟩ := hex
              refine ⟨.opt0 b v, hs_cons, ?_⟩
              rw [stepLegal_succ hrest_len, hu_eq]
              left; exact ⟨b, v, rfl, hb, hsv, hQIv, hnotS⟩
            · push Not at hex
              refine ⟨.opt1 b (fun w => (b :: u) <:+ w ∧ T.mem w), hs_cons, ?_⟩
              rw [stepLegal_succ hrest_len, hu_eq]
              right
              exact ⟨b, _, rfl, hb, IsQuasiII.full T hb, fun w hQIw hQIIw => hex w hQIIw.1 hQIw⟩
        · have hge : 2 * k + 2 ≤ s'.length := by omega
          obtain ⟨a, Q_I, hmv1, hQI, hopt⟩ := unravelMem_moveAt_opt hs (by omega)
          rcases hopt with ⟨b, v, hmv2, hsuf_v, hQIv, _⟩ | ⟨b, Q_II, hmv2, hQII, _⟩
          · by_cases hlt : u.length < v.length
            · have hu_suf : u <:+ v := unravelMem_opt0_suffix hs hmv2 hge (by rw [List.length_map] at hlt; omega)
              obtain ⟨d, hd⟩ := hu_suf
              have hd_ne : d ≠ [] := by
                intro hnil; rw [hnil, List.nil_append] at hd
                have := congrArg List.length hd; omega
              have hd_last : ∃ d' c, d = d' ++ [c] := by
                refine ⟨d.dropLast, d.getLast hd_ne, (List.dropLast_append_getLast hd_ne).symm⟩
              obtain ⟨d', c, hdc⟩ := hd_last
              have hcu_suf : (c :: u) <:+ v := ⟨d', by simpa [hdc, List.append_assoc] using hd⟩
              have hTcu : T.mem (c :: u) := T.mem_of_suffix hcu_suf (hQI.subset v hQIv).2
              refine ⟨.plain c, hs, ?_⟩
              rw [stepLegal_ge_opt0 hge hmv1 hmv2]
              exact ⟨c, rfl, hTcu, fun _ => hcu_suf⟩
            · obtain ⟨c, hc⟩ := T.pruned u hu
              refine ⟨.plain c, hs, ?_⟩
              rw [stepLegal_ge_opt0 hge hmv1 hmv2]
              exact ⟨c, rfl, hc, fun h => absurd h hlt⟩
          · have ⟨hQIu, hQIIu⟩ := unravelMem_opt1_mem hs hmv1 hmv2 hge
            by_cases hev : u.length % 2 = 0
            · obtain ⟨c, hc⟩ := hQI.moveI u hQIu hev
              have hQIIc := hQII.moveI u c hQIIu hev (hQI.subset _ hc).2
              refine ⟨.plain c, hs, ?_⟩
              rw [stepLegal_ge_opt1 hge hmv1 hmv2]
              exact ⟨c, rfl, hc, hQIIc⟩
            · have hodd : u.length % 2 = 1 := by omega
              obtain ⟨c, hc⟩ := hQII.moveII u hQIIu hodd
              have hQIc := hQI.moveII u c hQIu hodd (hQII.subset _ hc).2
              refine ⟨.plain c, hs, ?_⟩
              rw [stepLegal_ge_opt1 hge hmv1 hmv2]
              exact ⟨c, rfl, hQIc, hc⟩

theorem unravelMem_short_iff {A : Type} (T : PrunedTree A) (S : List A → Prop) (k : ℕ)
    {s' : List (UnravelMove A)} (hlen : s'.length ≤ 2 * k) :
    unravelMem T S k s' ↔ T.mem (s'.map UnravelMove.step) ∧ s' = (s'.map UnravelMove.step).map .plain := by
  induction s' with
  | nil => simp [unravelMem, T.root]
  | cons a' s' ih =>
    simp only [List.length_cons] at hlen
    have hlt : s'.length < 2 * k := by omega
    simp only [unravelMem, stepLegal, hlt, ↓reduceIte, ih (by omega), List.map_cons]
    constructor
    · rintro ⟨⟨_, hs_eq⟩, a, rfl, hmem⟩
      exact ⟨hmem, by congr 1⟩
    · rintro ⟨hmem, heq⟩
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨ha', hs_eq⟩
      refine ⟨⟨T.prefix_closed _ _ hmem, hs_eq⟩, a'.step, ha', hmem⟩

theorem unravelMem_map_plain {A : Type} (T : PrunedTree A) (S : List A → Prop) (k : ℕ)
    {u : List A} (hu : T.mem u) (hlen : u.length ≤ 2 * k) :
    unravelMem T S k (u.map .plain) := by
  rw [unravelMem_short_iff T S k (by simpa using hlen), map_step_plain]
  exact ⟨hu, rfl⟩

/-- Legality of `liftWith2` in Option 0 once `v` is a valid Option-0 target. -/
theorem unravelMem_liftWith2_opt0 {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {u₀ : List A} (hu₀ : T.mem u₀) (hu₀_len : u₀.length = 2 * k)
    {a b : A} {Q_I : List A → Prop} {v : List A}
    (ha : T.mem (a :: u₀)) (hQI : IsQuasiI T (a :: u₀) Q_I)
    (hb : T.mem (b :: a :: u₀)) (hsv : (b :: a :: u₀) <:+ v) (hQIv : Q_I v) (hnotS : ¬ S v)
    {u : List A} (hu : T.mem u) (hw₀ : (b :: a :: u₀) <:+ u)
    (hmatch : ∀ n, 2 * k + 2 ≤ n → n ≤ u.length → n ≤ v.length → suffixOfLen u n <:+ v) :
    unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b v) u) := by
  induction u with
  | nil => simp [liftWith2, unravelMem]
  | cons c s ih =>
    have hlt_or_eq : (b :: a :: u₀).length ≤ (c :: s).length := hw₀.length_le
    simp only [List.length_cons, hu₀_len] at hlt_or_eq
    rcases Nat.eq_or_lt_of_le (show 2 * k + 1 ≤ s.length by omega) with hs_eq | hs_gt
    · -- s.length = 2 * k + 1, so c :: s = b :: a :: u₀!
      have hcs : c :: s = b :: a :: u₀ :=
        eq_of_suffix_same_length List.suffix_rfl hw₀ (by simp [hu₀_len, hs_eq])
      obtain rfl : c = b := (List.cons.inj hcs).1
      obtain rfl : s = a :: u₀ := (List.cons.inj hcs).2
      have hne1 : ¬ 2 * k + 1 = 2 * k := by omega
      simp only [liftWith2, List.length_cons, hu₀_len, hne1, ↓reduceIte]
      rw [liftWith2_short k _ _ (by omega)]
      refine ⟨⟨unravelMem_map_plain T S k hu₀ (by omega), ?_⟩, ?_⟩
      · rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
        exact ⟨a, Q_I, rfl, ha, hQI⟩
      · rw [stepLegal_succ (by simp [hu₀_len]), List.map_cons, UnravelMove.step, map_step_plain]
        left; exact ⟨c, v, rfl, hb, hsv, hQIv, hnotS⟩
    · -- s.length ≥ 2 * k + 2
      have hbw_s : (b :: a :: u₀) <:+ s := by
        obtain ⟨d, hd⟩ := hw₀
        cases d with
        | nil => rw [List.nil_append] at hd; have := congrArg List.length hd; simp [hu₀_len] at this; omega
        | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
      have hs_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b v) s) := by
        apply ih (T.prefix_closed c s hu) hbw_s
        intro n hn1 hn2 hn3
        have := hmatch n hn1 (by simp; omega) hn3
        rwa [suffixOfLen_of_suffix (List.suffix_cons c s) hn2] at this
      have hne1 : ¬ s.length = 2 * k := by omega
      have hne2 : ¬ s.length = 2 * k + 1 := by omega
      simp only [liftWith2, hne1, hne2, ↓reduceIte, unravelMem]
      refine ⟨hs_mem, ?_⟩
      have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt0 b v) (show 2 * k < s.length by omega)
      have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt0 b v) (show 2 * k + 1 < s.length by omega)
      rw [stepLegal_ge_opt0 (by simp; omega) hmv1 hmv2]
      have hmap_s : (liftWith2 k (.qI a Q_I) (.opt0 b v) s).map UnravelMove.step = s := by
        apply liftWith2_map_step
        · intro _
          rw [moveAt_of_suffix hbw_s (by simp [hu₀_len])]
          rw [moveAt_cons_lt b (a :: u₀) (by simp [hu₀_len]), ← hu₀_len, moveAt_cons_self]
          rfl
        · intro _
          rw [moveAt_of_suffix hbw_s (by simp [hu₀_len])]
          rw [show 2 * k + 1 = (a :: u₀).length by simp [hu₀_len], moveAt_cons_self]
          rfl
      rw [hmap_s]
      refine ⟨c, rfl, hu, fun hlt_v => ?_⟩
      have := hmatch (c :: s).length (by simp; omega) le_rfl (by simp; omega)
      rwa [suffixOfLen_self] at this

/-- Legality of `liftWith2` in Option 1 when `u` lies in `Q_I ∩ Q_II`. -/
theorem unravelMem_liftWith2_opt1 {A : Type} {T : PrunedTree A} {S : List A → Prop} {k : ℕ}
    {u₀ : List A} (hu₀ : T.mem u₀) (hu₀_len : u₀.length = 2 * k)
    {a b : A} {Q_I Q_II : List A → Prop}
    (ha : T.mem (a :: u₀)) (hQI : IsQuasiI T (a :: u₀) Q_I)
    (hb : T.mem (b :: a :: u₀)) (hQII : IsQuasiII T (b :: a :: u₀) Q_II)
    (hstay : ∀ w, Q_I w → Q_II w → S w)
    {u : List A} (hw₀ : (b :: a :: u₀) <:+ u) (hQIu : Q_I u) (hQIIu : Q_II u) :
    unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) u) := by
  induction u with
  | nil => simp [liftWith2, unravelMem]
  | cons c s ih =>
    have hlt_or_eq : (b :: a :: u₀).length ≤ (c :: s).length := hw₀.length_le
    simp only [List.length_cons, hu₀_len] at hlt_or_eq
    rcases Nat.eq_or_lt_of_le (show 2 * k + 1 ≤ s.length by omega) with hs_eq | hs_gt
    · have hcs : c :: s = b :: a :: u₀ :=
        eq_of_suffix_same_length List.suffix_rfl hw₀ (by simp [hu₀_len, hs_eq])
      obtain rfl : c = b := (List.cons.inj hcs).1
      obtain rfl : s = a :: u₀ := (List.cons.inj hcs).2
      have hne1 : ¬ 2 * k + 1 = 2 * k := by omega
      simp only [liftWith2, List.length_cons, hu₀_len, hne1, ↓reduceIte]
      rw [liftWith2_short k _ _ (by omega)]
      refine ⟨⟨unravelMem_map_plain T S k hu₀ (by omega), ?_⟩, ?_⟩
      · rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
        exact ⟨a, Q_I, rfl, ha, hQI⟩
      · rw [stepLegal_succ (by simp [hu₀_len]), List.map_cons, UnravelMove.step, map_step_plain]
        right; exact ⟨c, Q_II, rfl, hb, hQII, hstay⟩
    · have hbw_s : (b :: a :: u₀) <:+ s := by
        obtain ⟨d, hd⟩ := hw₀
        cases d with
        | nil => rw [List.nil_append] at hd; have := congrArg List.length hd; simp [hu₀_len] at this; omega
        | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
      have hQIs : Q_I s := hQI.prefix_closed c s ((List.suffix_cons b (a :: u₀)).trans hbw_s) hQIu
      have hQIIs : Q_II s := hQII.prefix_closed c s hbw_s hQIIu
      have hs_mem := ih hbw_s hQIs hQIIs
      have hne1 : ¬ s.length = 2 * k := by omega
      have hne2 : ¬ s.length = 2 * k + 1 := by omega
      simp only [liftWith2, hne1, hne2, ↓reduceIte, unravelMem]
      refine ⟨hs_mem, ?_⟩
      have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k < s.length by omega)
      have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k + 1 < s.length by omega)
      rw [stepLegal_ge_opt1 (by simp; omega) hmv1 hmv2]
      have hmap_s : (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) s).map UnravelMove.step = s := by
        apply liftWith2_map_step
        · intro _
          rw [moveAt_of_suffix hbw_s (by simp [hu₀_len])]
          rw [moveAt_cons_lt b (a :: u₀) (by simp [hu₀_len]), ← hu₀_len, moveAt_cons_self]
          rfl
        · intro _
          rw [moveAt_of_suffix hbw_s (by simp [hu₀_len])]
          rw [show 2 * k + 1 = (a :: u₀).length by simp [hu₀_len], moveAt_cons_self]
          rfl
      rw [hmap_s]
      exact ⟨c, rfl, hQIu, hQIIu⟩

/-! ### Strategy lifting for Martin's Closed Unraveling -/

section UnravelCovering

variable {A : Type} (T : PrunedTree A) (S : List A → Prop)
  (hS_closed : ∀ a s, S (a :: s) → S s) (k : ℕ)

/-- Maximal `U_win`-avoiding Player-II quasi-strategy above `w₀` relative to `Q_I`. -/
def maxQuasiII (Q_I : List A → Prop) (w₀ : List A) : List A → Prop :=
  fun w => w₀ <:+ w ∧ T.mem w ∧
    ∀ z, w₀ <:+ z → z <:+ w → Q_I z → ¬ OpenWins Q_I (fun y => ¬ S y) false z

theorem isQuasiII_maxQuasiII {v₀ : List A} {b : A} {Q_I : List A → Prop}
    (hQI : IsQuasiI T v₀ Q_I) (hv₀_odd : v₀.length % 2 = 1)
    (hb : T.mem (b :: v₀))
    (hnot : ¬ OpenWins Q_I (fun y => ¬ S y) false (b :: v₀)) :
    IsQuasiII T (b :: v₀) (maxQuasiII T S Q_I (b :: v₀)) ∧
    ∀ w, Q_I w → maxQuasiII T S Q_I (b :: v₀) w → S w := by
  set w₀ := b :: v₀
  have hQIw₀ : Q_I w₀ := hQI.moveII v₀ b hQI.base hv₀_odd hb
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨List.suffix_rfl, hb, fun z hz1 hz2 _ => ?_⟩
      have : z = w₀ := eq_of_suffix_same_length hz2 List.suffix_rfl
        (le_antisymm hz2.length_le hz1.length_le)
      rwa [this]
    · intro w hw; exact ⟨hw.1, hw.2.1⟩
    · intro c w hw₀w hcw
      exact ⟨hw₀w, T.prefix_closed c w hcw.2.1,
        fun z hz1 hz2 => hcw.2.2 z hz1 (hz2.trans (List.suffix_cons c w))⟩
    · intro w hw hodd
      by_cases hQIw : Q_I w
      · have hnotw : ¬ OpenWins Q_I (fun y => ¬ S y) false w :=
          hw.2.2 w hw.1 List.suffix_rfl hQIw
        have hex : ∃ c, Q_I (c :: w) ∧ ¬ OpenWins Q_I (fun y => ¬ S y) false (c :: w) := by
          by_contra hall
          push Not at hall
          exact hnotw (OpenWins.move_closed hQIw (by simp [isTurnII, hodd]) hall)
        obtain ⟨c, hQIc, hnotc⟩ := hex
        refine ⟨c, hw.1.trans (List.suffix_cons c w), (hQI.subset _ hQIc).2, fun z hz1 hz2 hQIz => ?_⟩
        rcases Nat.eq_or_lt_of_le hz2.length_le with hEq | hLt
        · have : z = c :: w := eq_of_suffix_same_length hz2 List.suffix_rfl hEq
          rwa [this]
        · have hz_w : z <:+ w := by
            obtain ⟨d, hd⟩ := hz2
            cases d with
            | nil => simp at hd; rw [hd] at hLt; simp at hLt
            | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
          exact hw.2.2 z hz1 hz_w hQIz
      · obtain ⟨c, hc⟩ := T.pruned w hw.2.1
        refine ⟨c, hw.1.trans (List.suffix_cons c w), hc, fun z hz1 hz2 hQIz => ?_⟩
        rcases Nat.eq_or_lt_of_le hz2.length_le with hEq | hLt
        · have : z = c :: w := eq_of_suffix_same_length hz2 List.suffix_rfl hEq
          rw [this] at hQIz
          exact absurd (hQI.prefix_closed c w ((List.suffix_cons b v₀).trans hw.1) hQIz) hQIw
        · have hz_w : z <:+ w := by
            obtain ⟨d, hd⟩ := hz2
            cases d with
            | nil => simp at hd; rw [hd] at hLt; simp at hLt
            | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
          exact hw.2.2 z hz1 hz_w hQIz
    · intro w c hw hev hc
      refine ⟨hw.1.trans (List.suffix_cons c w), hc, fun z hz1 hz2 hQIz => ?_⟩
      rcases Nat.eq_or_lt_of_le hz2.length_le with hEq | hLt
      · have hzc : z = c :: w := eq_of_suffix_same_length hz2 List.suffix_rfl hEq
        subst hzc
        have hQIw : Q_I w := hQI.prefix_closed c w ((List.suffix_cons b v₀).trans hw.1) hQIz
        have hnotw := hw.2.2 w hw.1 List.suffix_rfl hQIw
        intro hwin
        exact hnotw (OpenWins.move_open hQIw (isTurnII_eq_false.mpr hev) hQIz hwin)
      · have hz_w : z <:+ w := by
          obtain ⟨d, hd⟩ := hz2
          cases d with
          | nil => simp at hd; rw [hd] at hLt; simp at hLt
          | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
        exact hw.2.2 z hz1 hz_w hQIz
  · intro w hQIw hw
    by_contra hnotS
    exact hw.2.2 w hw.1 List.suffix_rfl hQIw (OpenWins.here hQIw hnotS)

/-- Lift a Player I strategy `σ'` on `unravelTree T S k` to `T`. -/
def unravelLiftI (σ' : StratI (unravelTree T S k)) : StratI T where
  play u :=
    if hlt : u.length < 2 * k then
      (σ'.play (u.map .plain)).step
    else if heq : u.length = 2 * k then
      (σ'.play (u.map .plain)).step
    else if hmem : T.mem u ∧ 2 * k + 2 ≤ u.length then
      let u₀ := suffixOfLen u (2 * k)
      let m1 := σ'.play (u₀.map .plain)
      match m1 with
      | .qI a Q_I =>
        let v₀ := a :: u₀
        if hv₀ : v₀ <:+ u then
          let w₀ := suffixOfLen u (2 * k + 2)
          match moveAt u (2 * k + 1) with
          | some b =>
            if hnotS : ∃ v, w₀ <:+ v ∧ v <:+ u ∧ Q_I v ∧ ¬ S v then
              let v := shortestSuffix (fun y => w₀ <:+ y ∧ Q_I y ∧ ¬ S y) u
                (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
              (σ'.play (liftWith2 k (.qI a Q_I) (.opt0 b v) u)).step
            else if hwin : Q_I u ∧ ∃ z, w₀ <:+ z ∧ z <:+ u ∧ Q_I z ∧ OpenWins Q_I (fun y => ¬ S y) false z then
              let z₀ := shortestSuffix (fun y => w₀ <:+ y ∧ Q_I y ∧ OpenWins Q_I (fun x => ¬ S x) false y) u
                (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)
              have hz₀_win : OpenWins Q_I (fun y => ¬ S y) false z₀ :=
                (shortestSuffix_prop (fun y => w₀ <:+ y ∧ Q_I y ∧ OpenWins Q_I (fun x => ¬ S x) false y) u
                  (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)).2.2
              let a₀ := T.nonempty_alpha.some
              (hz₀_win.exists_strategy a₀).choose u
            else
              let Q_II := maxQuasiII T S Q_I w₀
              if hQIu : Q_I u then
                (σ'.play (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) u)).step
              else (T.pruned u hmem.1).choose
          | none => (T.pruned u hmem.1).choose
        else (T.pruned u hmem.1).choose
      | _ => (T.pruned u hmem.1).choose
    else if hm : T.mem u then (T.pruned u hm).choose
    else T.nonempty_alpha.some
  legal u hu hev := by
    by_cases hlt : u.length < 2 * k
    · rw [dite_eq_left hlt]
      have hu' := unravelMem_map_plain T S k hu (by omega)
      have hplay := σ'.legal (u.map .plain) hu' (by simpa using hev)
      have hmap := unravelMem_map_mem T S k hplay
      rw [List.map_cons, map_step_plain] at hmap; exact hmap
    · by_cases heq : u.length = 2 * k
      · rw [dite_eq_right hlt, dite_eq_left heq]
        have hu' := unravelMem_map_plain T S k hu (by omega)
        have hplay := σ'.legal (u.map .plain) hu' (by simpa using hev)
        have hmap := unravelMem_map_mem T S k hplay
        rw [List.map_cons, map_step_plain] at hmap; exact hmap
      · have hge : 2 * k + 2 ≤ u.length := by omega
        have hmem : T.mem u ∧ 2 * k + 2 ≤ u.length := ⟨hu, hge⟩
        rw [dite_eq_right hlt, dite_eq_right heq, dite_eq_left hmem]
        set u₀ := suffixOfLen u (2 * k)
        have hu₀_len : u₀.length = 2 * k := suffixOfLen_length (by omega)
        have hu₀_mem : T.mem u₀ := T.mem_of_suffix (suffixOfLen_suffix u (2 * k)) hu
        have hu₀' := unravelMem_map_plain T S k hu₀_mem (by omega)
        have hm1_legal := σ'.legal (u₀.map .plain) hu₀' (by simp [hu₀_len])
        dsimp only
        cases hm1 : σ'.play (u₀.map .plain) with
        | plain _ | opt0 _ _ | opt1 _ _ => exact (T.pruned u hu).choose_spec
        | qI a Q_I =>
          rw [hm1] at hm1_legal
          have hst1 := (stepLegal_eq (by simp [hu₀_len])).mp hm1_legal.2
          rw [map_step_plain] at hst1
          rcases hst1 with ⟨a', Q', hEq, ha, hQI⟩
          injection hEq with haEq hQEq
          subst haEq; subst hQEq
          dsimp only
          by_cases hv₀ : (a :: u₀) <:+ u
          · rw [dite_eq_left hv₀]
            cases hmb : moveAt u (2 * k + 1) with
            | none => exact (T.pruned u hu).choose_spec
            | some b =>
              dsimp only
              have hw₀_eq : suffixOfLen u (2 * k + 2) = b :: a :: u₀ := by
                have hlen2 : (suffixOfLen u (2 * k + 2)).length = 2 * k + 2 :=
                  suffixOfLen_length (by omega)
                cases hw : suffixOfLen u (2 * k + 2) with
                | nil => simp [hw] at hlen2
                | cons b' r =>
                  have hr_len : r.length = 2 * k + 1 := by rw [hw, List.length_cons] at hlen2; omega
                  have hr_suf : r <:+ u := (List.suffix_cons b' r).trans (by rw [← hw]; exact suffixOfLen_suffix u _)
                  have hr_eq : r = a :: u₀ := eq_of_suffix_same_length hr_suf hv₀ (by simp [hr_len, hu₀_len])
                  have hmv := moveAt_of_suffix (i := 2 * k + 1) (suffixOfLen_suffix u (2 * k + 2)) (by rw [hlen2]; omega)
                  rw [hmb, hw, ← hr_len, moveAt_cons_self] at hmv
                  injection hmv with hb'
                  rw [hb', hr_eq]
              have hb : T.mem (b :: a :: u₀) := by
                rw [← hw₀_eq]; exact T.mem_of_suffix (suffixOfLen_suffix u (2 * k + 2)) hu
              have hw₀_suf : (b :: a :: u₀) <:+ u := by
                rw [← hw₀_eq]; exact suffixOfLen_suffix u (2 * k + 2)
              by_cases hnotS : ∃ v, suffixOfLen u (2 * k + 2) <:+ v ∧ v <:+ u ∧ Q_I v ∧ ¬ S v
              · rw [dite_eq_left hnotS]
                set v := shortestSuffix (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y) u
                  (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
                have hv_suf_u : v <:+ u := shortestSuffix_suffix (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y) u
                  (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
                have hv_prop := shortestSuffix_prop (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y) u
                  (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
                have hv_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b v) u) := by
                  apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb
                    (by rw [← hw₀_eq]; exact hv_prop.1) hv_prop.2.1 hv_prop.2.2 hu hw₀_suf
                  intro n _ hn_u hn_v
                  rw [suffixOfLen_of_suffix hv_suf_u hn_v]
                  exact suffixOfLen_suffix v n
                have hplay := σ'.legal _ hv_mem (by simp [hev])
                have hmap := unravelMem_map_mem T S k hplay
                have hmap_u : (liftWith2 k (.qI a Q_I) (.opt0 b v) u).map UnravelMove.step = u := by
                  apply liftWith2_map_step
                  · intro _
                    rw [moveAt_of_suffix hw₀_suf (by simp [hu₀_len])]
                    rw [moveAt_cons_lt b (a :: u₀) (by simp [hu₀_len]), ← hu₀_len, moveAt_cons_self]
                    rfl
                  · intro _; exact hmb
                simpa [List.map_cons, hmap_u] using hmap
              · rw [dite_eq_right hnotS]
                by_cases hwin : Q_I u ∧ ∃ z, suffixOfLen u (2 * k + 2) <:+ z ∧ z <:+ u ∧ Q_I z ∧
                    OpenWins Q_I (fun y => ¬ S y) false z
                · rw [dite_eq_left hwin]
                  set z₀ := shortestSuffix (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧
                    OpenWins Q_I (fun x => ¬ S x) false y) u
                    (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)
                  have hz₀_suf : z₀ <:+ u := shortestSuffix_suffix _ u _
                  have hz₀_prop := shortestSuffix_prop (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧
                    OpenWins Q_I (fun x => ¬ S x) false y) u
                    (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)
                  have hleg := (hz₀_prop.2.2.exists_strategy T.nonempty_alpha.some).choose_spec.1
                    u hz₀_suf hwin.1 (isTurnII_eq_false.mpr hev) (hQI.pruned hwin.1)
                  exact (hQI.subset _ hleg).2
                · rw [dite_eq_right hwin]
                  by_cases hQIu : Q_I u
                  · rw [dite_eq_left hQIu]
                    have hnotw₀ : ¬ OpenWins Q_I (fun y => ¬ S y) false (b :: a :: u₀) := by
                      intro hw
                      exact hwin ⟨hQIu, b :: a :: u₀, by rw [hw₀_eq], hw₀_suf,
                        hQI.moveII (a :: u₀) b hQI.base (by simp [hu₀_len]) hb, hw⟩
                    have ⟨hQII, hstay⟩ := isQuasiII_maxQuasiII T S hQI (by simp [hu₀_len]) hb hnotw₀
                    have hQIIu : maxQuasiII T S Q_I (b :: a :: u₀) u := by
                      refine ⟨hw₀_suf, hu, fun z hz1 hz2 hQIz hwz => ?_⟩
                      exact hwin ⟨hQIu, z, by rwa [hw₀_eq], hz2, hQIz, hwz⟩
                    have hu'_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt1 b (maxQuasiII T S Q_I (suffixOfLen u (2 * k + 2)))) u) := by
                      rw [hw₀_eq]
                      exact unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay hw₀_suf hQIu hQIIu
                    have hplay := σ'.legal _ hu'_mem (by simp [hev])
                    have hmap := unravelMem_map_mem T S k hplay
                    have hmap_u : (liftWith2 k (.qI a Q_I) (.opt1 b (maxQuasiII T S Q_I (suffixOfLen u (2 * k + 2)))) u).map UnravelMove.step = u := by
                      apply liftWith2_map_step
                      · intro _
                        rw [moveAt_of_suffix hw₀_suf (by simp [hu₀_len])]
                        rw [moveAt_cons_lt b (a :: u₀) (by simp [hu₀_len]), ← hu₀_len, moveAt_cons_self]
                        rfl
                      · intro _; exact hmb
                    simpa [List.map_cons, hmap_u] using hmap
                  · rw [dite_eq_right hQIu]; exact (T.pruned u hu).choose_spec
          · rw [dite_eq_right hv₀]; exact (T.pruned u hu).choose_spec

theorem unravelLiftI_causal (σ₁ σ₂ : StratI (unravelTree T S k)) (m : ℕ)
    (h : ∀ v, unravelMem T S k v → v.length ≤ m → v.length % 2 = 0 → σ₁.play v = σ₂.play v)
    (u : List A) (hu : T.mem u) (hle : u.length ≤ m) (hev : u.length % 2 = 0) :
    (unravelLiftI T S k σ₁).play u = (unravelLiftI T S k σ₂).play u := by
  dsimp only [unravelLiftI]
  by_cases hlt : u.length < 2 * k
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    have hu' := unravelMem_map_plain T S k hu (by omega)
    exact congrArg UnravelMove.step (h (u.map .plain) hu' (by simpa using hle) (by simpa using hev))
  · by_cases heq : u.length = 2 * k
    · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_left heq, dite_eq_left heq]
      have hu' := unravelMem_map_plain T S k hu (by omega)
      exact congrArg UnravelMove.step (h (u.map .plain) hu' (by simpa using hle) (by simpa using hev))
    · have hge : 2 * k + 2 ≤ u.length := by omega
      have hmem : T.mem u ∧ 2 * k + 2 ≤ u.length := ⟨hu, hge⟩
      rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right heq, dite_eq_right heq, dite_eq_left hmem, dite_eq_left hmem]
      set u₀ := suffixOfLen u (2 * k)
      have hu₀_len : u₀.length = 2 * k := suffixOfLen_length (by omega)
      have hu₀_mem : T.mem u₀ := T.mem_of_suffix (suffixOfLen_suffix u (2 * k)) hu
      have hu₀' := unravelMem_map_plain T S k hu₀_mem (by omega)
      have hm1_eq : σ₁.play (u₀.map .plain) = σ₂.play (u₀.map .plain) :=
        h (u₀.map .plain) hu₀' (by simp [hu₀_len]; omega) (by simp [hu₀_len])
      rw [← hm1_eq]
      have hm1_legal := σ₁.legal (u₀.map .plain) hu₀' (by simp [hu₀_len])
      cases hm1 : σ₁.play (u₀.map .plain) with
      | plain _ | opt0 _ _ | opt1 _ _ => rfl
      | qI a Q_I =>
        rw [hm1] at hm1_legal
        have hst1 := (stepLegal_eq (by simp [hu₀_len])).mp hm1_legal.2
        rw [map_step_plain] at hst1
        rcases hst1 with ⟨a', Q', hEq, ha, hQI⟩
        injection hEq with haEq hQEq
        subst haEq; subst hQEq
        dsimp only
        by_cases hv₀ : (a :: u₀) <:+ u
        · rw [dite_eq_left hv₀, dite_eq_left hv₀]
          cases hmb : moveAt u (2 * k + 1) with
          | none => rfl
          | some b =>
            dsimp only
            have hw₀_eq : suffixOfLen u (2 * k + 2) = b :: a :: u₀ := by
              have hlen2 : (suffixOfLen u (2 * k + 2)).length = 2 * k + 2 :=
                suffixOfLen_length (by omega)
              cases hw : suffixOfLen u (2 * k + 2) with
              | nil => simp [hw] at hlen2
              | cons b' r =>
                have hr_len : r.length = 2 * k + 1 := by rw [hw, List.length_cons] at hlen2; omega
                have hr_suf : r <:+ u := (List.suffix_cons b' r).trans (by rw [← hw]; exact suffixOfLen_suffix u _)
                have hr_eq : r = a :: u₀ := eq_of_suffix_same_length hr_suf hv₀ (by simp [hr_len, hu₀_len])
                have hmv := moveAt_of_suffix (i := 2 * k + 1) (suffixOfLen_suffix u (2 * k + 2)) (by rw [hlen2]; omega)
                rw [hmb, hw, ← hr_len, moveAt_cons_self] at hmv
                injection hmv with hb'
                rw [hb', hr_eq]
            have hb : T.mem (b :: a :: u₀) := by
              rw [← hw₀_eq]; exact T.mem_of_suffix (suffixOfLen_suffix u (2 * k + 2)) hu
            have hw₀_suf : (b :: a :: u₀) <:+ u := by
              rw [← hw₀_eq]; exact suffixOfLen_suffix u (2 * k + 2)
            by_cases hnotS : ∃ v, suffixOfLen u (2 * k + 2) <:+ v ∧ v <:+ u ∧ Q_I v ∧ ¬ S v
            · rw [dite_eq_left hnotS, dite_eq_left hnotS]
              set v := shortestSuffix (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y) u
                (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
              have hv_suf_u : v <:+ u := shortestSuffix_suffix (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y) u
                (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
              have hv_prop := shortestSuffix_prop (fun y => suffixOfLen u (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y) u
                (let ⟨v, h1, h2, h3, h4⟩ := hnotS; ⟨v, h2, h1, h3, h4⟩)
              have hv_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b v) u) := by
                apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb
                  (by rw [← hw₀_eq]; exact hv_prop.1) hv_prop.2.1 hv_prop.2.2 hu hw₀_suf
                intro n _ hn_u hn_v
                rw [suffixOfLen_of_suffix hv_suf_u hn_v]
                exact suffixOfLen_suffix v n
              exact congrArg UnravelMove.step (h _ hv_mem (by simp [hle]) (by simp [hev]))
            · rw [dite_eq_right hnotS, dite_eq_right hnotS]
              by_cases hwin : Q_I u ∧ ∃ z, suffixOfLen u (2 * k + 2) <:+ z ∧ z <:+ u ∧ Q_I z ∧
                  OpenWins Q_I (fun y => ¬ S y) false z
              · rw [dite_eq_left hwin, dite_eq_left hwin]
              · rw [dite_eq_right hwin, dite_eq_right hwin]
                by_cases hQIu : Q_I u
                · rw [dite_eq_left hQIu, dite_eq_left hQIu]
                  have hnotw₀ : ¬ OpenWins Q_I (fun y => ¬ S y) false (b :: a :: u₀) := by
                    intro hw
                    exact hwin ⟨hQIu, b :: a :: u₀, by rw [hw₀_eq], hw₀_suf,
                      hQI.moveII (a :: u₀) b hQI.base (by simp [hu₀_len]) hb, hw⟩
                  have ⟨hQII, hstay⟩ := isQuasiII_maxQuasiII T S hQI (by simp [hu₀_len]) hb hnotw₀
                  have hQIIu : maxQuasiII T S Q_I (b :: a :: u₀) u := by
                    refine ⟨hw₀_suf, hu, fun z hz1 hz2 hQIz hwz => ?_⟩
                    exact hwin ⟨hQIu, z, by rwa [hw₀_eq], hz2, hQIz, hwz⟩
                  have hu'_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt1 b (maxQuasiII T S Q_I (suffixOfLen u (2 * k + 2)))) u) := by
                    rw [hw₀_eq]
                    exact unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay hw₀_suf hQIu hQIIu
                  exact congrArg UnravelMove.step (h _ hu'_mem (by simp [hle]) (by simp [hev]))
                · rw [dite_eq_right hQIu, dite_eq_right hQIu]
        · rw [dite_eq_right hv₀, dite_eq_right hv₀]

theorem unravelLiftI_agree (σ' : StratI (unravelTree T S k)) (u' : List (UnravelMove A))
    (hu' : unravelMem T S k u') (hlt : u'.length < 2 * k) (hev : u'.length % 2 = 0) :
    (unravelLiftI T S k σ').play (u'.map UnravelMove.step) = (σ'.play u').step := by
  have hlen : (u'.map UnravelMove.step).length < 2 * k := by simpa using hlt
  have hshort := (unravelMem_short_iff T S k (by omega)).mp hu'
  simp only [unravelLiftI, hlen, ↓reduceDIte]
  rw [← hshort.2]

/-- Realization lemma for `unravelLiftI`. -/
theorem unravelLiftI_realize (σ' : StratI (unravelTree T S k)) (x : Body T)
    (hx : ConsistentI (unravelLiftI T S k σ') x) :
    ∃ x' : Body (unravelTree T S k), ConsistentI σ' x' ∧ ∀ n, (x'.val n).step = x.val n := by
  set u₀ := takeRev (2 * k) x.val
  have hu₀_len : u₀.length = 2 * k := takeRev_length _ _
  have hu₀_mem : T.mem u₀ := x.property (2 * k)
  have hu₀' := unravelMem_map_plain T S k hu₀_mem (by omega)
  have hm1_legal := σ'.legal (u₀.map .plain) hu₀' (by simp [hu₀_len])
  have hst1 := (stepLegal_eq (by simp [hu₀_len])).mp hm1_legal.2
  rw [map_step_plain] at hst1
  rcases hst1 with ⟨a, Q_I, hm1_eq, ha, hQI⟩
  have hxa : x.val (2 * k) = a := by
    have hc := hx (2 * k) (by omega)
    have hlt : ¬ (takeRev (2 * k) x.val).length < 2 * k := by simp
    have heq : (takeRev (2 * k) x.val).length = 2 * k := by simp
    dsimp only [unravelLiftI] at hc
    rw [dite_eq_right hlt, dite_eq_left heq] at hc
    rw [hc]; change (σ'.play (u₀.map .plain)).step = a; rw [hm1_eq]; rfl
  set b := x.val (2 * k + 1)
  have hv₀_eq : takeRev (2 * k + 1) x.val = a :: u₀ := by simp [takeRev_succ, hxa, u₀]
  have hw₀_eq : takeRev (2 * k + 2) x.val = b :: a :: u₀ := by rw [takeRev_succ, hv₀_eq]
  have hb : T.mem (b :: a :: u₀) := by rw [← hw₀_eq]; exact x.property (2 * k + 2)
  have hQIw₀ : Q_I (b :: a :: u₀) := hQI.moveII (a :: u₀) b hQI.base (by simp [hu₀_len]) hb
  -- Key invariant: as long as x has not yet exited S, takeRev n x stays in Q_I!
  have hQI_while_S : ∀ n, 2 * k + 2 ≤ n →
      (∀ j, 2 * k + 2 ≤ j → j < n → S (takeRev j x.val)) → Q_I (takeRev n x.val) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      intro hS_prev
      rcases Nat.eq_or_lt_of_le (show 2 * k + 2 ≤ n + 1 by omega) with hEq | hLt
      · have : n + 1 = 2 * k + 2 := hEq.symm
        rw [this, hw₀_eq]; exact hQIw₀
      · have hn_ge : 2 * k + 2 ≤ n := by omega
        have hQIn : Q_I (takeRev n x.val) := ih hn_ge (fun j hj1 hj2 => hS_prev j hj1 (by omega))
        rw [takeRev_succ]
        by_cases hodd : n % 2 = 1
        · exact hQI.moveII (takeRev n x.val) (x.val n) hQIn (by simpa using hodd)
            (by rw [← takeRev_succ]; exact x.property (n + 1))
        · have hev : n % 2 = 0 := by omega
          have hc := hx n hev
          have hSn : ∀ j, 2 * k + 2 ≤ j → j ≤ n → S (takeRev j x.val) :=
            fun j hj1 hj2 => hS_prev j hj1 (by omega)
          have hnot_ex : ¬ ∃ v, (b :: a :: u₀) <:+ v ∧ v <:+ takeRev n x.val ∧ Q_I v ∧ ¬ S v := by
            rintro ⟨v, hv1, hv2, _, hnotSv⟩
            have hteq := takeRev_eq_of_suffix hv2
            have hv_le : v.length ≤ n := by simpa using hv2.length_le
            have hv_ge : 2 * k + 2 ≤ v.length := by have := hv1.length_le; simp [hu₀_len] at this; omega
            have := hSn v.length hv_ge hv_le
            rw [hteq] at this
            exact hnotSv this
          have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
          have hne1 : ¬ (takeRev n x.val).length = 2 * k := by simp; omega
          have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 2 ≤ (takeRev n x.val).length :=
            ⟨x.property n, by simp; omega⟩
          have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ :=
            suffixOfLen_takeRev (by omega) x.val
          have hsuf2 : suffixOfLen (takeRev n x.val) (2 * k + 2) = b :: a :: u₀ := by
            rw [suffixOfLen_takeRev (by omega) x.val, hw₀_eq]
          have hv₀_suf : (a :: u₀) <:+ takeRev n x.val := by
            rw [← hv₀_eq]; exact takeRev_suffix (by omega) x.val
          have hmv_b : moveAt (takeRev n x.val) (2 * k + 1) = some b :=
            moveAt_takeRev n x.val (by omega)
          have hnot_ex' : ¬ ∃ v, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ v ∧
              v <:+ takeRev n x.val ∧ Q_I v ∧ ¬ S v := by rwa [hsuf2]
          rw [hc]
          dsimp only [unravelLiftI]
          rw [dite_eq_right hlt1, dite_eq_right hne1, dite_eq_left hmemn]
          simp only [hsuf0, hm1_eq, hmv_b]
          rw [dite_eq_left hv₀_suf, dite_eq_right hnot_ex']
          by_cases hwin : Q_I (takeRev n x.val) ∧
              ∃ z, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ z ∧ z <:+ takeRev n x.val ∧ Q_I z ∧
                OpenWins Q_I (fun y => ¬ S y) false z
          · rw [dite_eq_left hwin]
            set z₀ := shortestSuffix (fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧
              OpenWins Q_I (fun w => ¬ S w) false y) (takeRev n x.val)
              (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)
            have hz₀_suf := shortestSuffix_suffix (fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧
              OpenWins Q_I (fun w => ¬ S w) false y) (takeRev n x.val)
              (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)
            have hz₀_prop := shortestSuffix_prop (fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧
              OpenWins Q_I (fun w => ¬ S w) false y) (takeRev n x.val)
              (let ⟨z, h1, h2, h3, h4⟩ := hwin.2; ⟨z, h2, h1, h3, h4⟩)
            exact (hz₀_prop.2.2.exists_strategy T.nonempty_alpha.some).choose_spec.1
              (takeRev n x.val) hz₀_suf hQIn (isTurnII_eq_false.mpr (by simpa using hev)) (hQI.pruned hQIn)
          · rw [dite_eq_right hwin, dite_eq_left hQIn, hsuf2]
            have hnotw₀ : ¬ OpenWins Q_I (fun y => ¬ S y) false (b :: a :: u₀) := by
              intro hw
              exact hwin ⟨hQIn, b :: a :: u₀, by rw [hsuf2],
                by rw [← hw₀_eq]; exact takeRev_suffix hn_ge x.val, hQIw₀, hw⟩
            have ⟨hQII, hstay⟩ := isQuasiII_maxQuasiII T S hQI (by simp [hu₀_len]) hb hnotw₀
            have hQIIu : maxQuasiII T S Q_I (b :: a :: u₀) (takeRev n x.val) := by
              refine ⟨by rw [← hw₀_eq]; exact takeRev_suffix hn_ge x.val, x.property n,
                fun z hz1 hz2 hQIz hwz => hwin ⟨hQIn, z, by rwa [hsuf2], hz2, hQIz, hwz⟩⟩
            have hu'_mem := unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
              (by rw [← hw₀_eq]; exact takeRev_suffix hn_ge x.val) hQIn hQIIu
            have hplay := σ'.legal _ hu'_mem (by simp [hev])
            have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt1 b (maxQuasiII T S Q_I (b :: a :: u₀))) (show 2 * k < (takeRev n x.val).length by simp; omega)
            have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt1 b (maxQuasiII T S Q_I (b :: a :: u₀))) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
            have hst := (stepLegal_ge_opt1 (by simp; omega) hmv1 hmv2).mp hplay.2
            have hmap_n : (liftWith2 k (.qI a Q_I) (.opt1 b (maxQuasiII T S Q_I (b :: a :: u₀))) (takeRev n x.val)).map UnravelMove.step = takeRev n x.val := by
              apply liftWith2_map_step
              · intro _; rw [moveAt_takeRev n x.val (by omega), hxa]; rfl
              · intro _; rw [moveAt_takeRev n x.val (by omega)]; rfl
            rw [hmap_n] at hst
            rcases hst with ⟨c, hceq, hQIc, _⟩
            rw [hceq]; exact hQIc
  -- Now split on whether x ever exits S at some n ≥ 2*k+2!
  by_cases hexS : ∃ n, 2 * k + 2 ≤ n ∧ ¬ S (takeRev n x.val)
  · -- Subcase A: x exits S at least m₀ = Nat.find hexS! Lift via Option 0!
    set m₀ := Nat.find hexS
    have hm₀_spec := Nat.find_spec hexS
    have hm₀_ge : 2 * k + 2 ≤ m₀ := hm₀_spec.1
    have hm₀_notS : ¬ S (takeRev m₀ x.val) := hm₀_spec.2
    have hS_before : ∀ j, 2 * k + 2 ≤ j → j < m₀ → S (takeRev j x.val) := by
      intro j hj1 hj2
      by_contra hns
      exact Nat.find_min hexS hj2 ⟨hj1, hns⟩
    set v := takeRev m₀ x.val
    have hv_len : v.length = m₀ := takeRev_length _ _
    have hQIv : Q_I v := hQI_while_S m₀ hm₀_ge hS_before
    have hsv : (b :: a :: u₀) <:+ v := by rw [← hw₀_eq]; exact takeRev_suffix hm₀_ge x.val
    let x'val : ℕ → UnravelMove A := fun i =>
      if i = 2 * k then .qI a Q_I
      else if i = 2 * k + 1 then .opt0 b v
      else .plain (x.val i)
    have hx'step : ∀ n, (x'val n).step = x.val n := by
      intro n; simp only [x'val]
      split_ifs with h1 h2
      · subst h1; exact hxa.symm
      · subst h2; rfl
      · rfl
    have hx'mem : ∀ n, unravelMem T S k (takeRev n x'val) := by
      intro n
      rw [← liftWith2_takeRev]
      by_cases hle : n ≤ 2 * k
      · rw [liftWith2_short k _ _ (by simp; omega)]
        exact unravelMem_map_plain T S k (x.property n) (by simp; omega)
      · by_cases heq1 : n = 2 * k + 1
        · subst heq1
          have hmem2 : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev (2 * k + 2) x.val)) := by
            apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb hsv hQIv hm₀_notS (x.property (2 * k + 2))
              (by rw [hw₀_eq])
            intro r hr1 hr2 hr3
            have hr_eq : r = 2 * k + 2 := by simp at hr2; omega
            subst hr_eq
            rw [suffixOfLen_takeRev le_rfl, hw₀_eq]; exact hsv
          have hstep2 : liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev (2 * k + 2) x.val) =
              .opt0 b v :: liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev (2 * k + 1) x.val) := by
            simp [takeRev_succ, liftWith2]
          rw [hstep2] at hmem2
          exact hmem2.1
        · have hge2 : 2 * k + 2 ≤ n := by omega
          apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb hsv hQIv hm₀_notS (x.property n)
            (by rw [← hw₀_eq]; exact takeRev_suffix hge2 x.val)
          intro r hr1 hr2 hr3
          rw [suffixOfLen_takeRev (by simpa using hr2) x.val]
          exact takeRev_suffix (by rw [hv_len] at hr3; exact hr3) x.val
    refine ⟨⟨x'val, hx'mem⟩, ?_, hx'step⟩
    intro n hev
    rw [← liftWith2_takeRev]
    by_cases hlt : n < 2 * k
    · have hc := hx n hev
      have hlt_len : (takeRev n x.val).length < 2 * k := by simp; omega
      simp only [unravelLiftI, hlt_len, ↓reduceDIte] at hc
      rw [liftWith2_short k _ _ (by simp; omega)]
      have hplay := σ'.legal ((takeRev n x.val).map .plain) (unravelMem_map_plain T S k (x.property n) (by simp; omega)) (by simp [hev])
      have hst := hplay.2
      simp only [stepLegal, List.length_map, takeRev_length, hlt, ↓reduceIte] at hst
      rcases hst with ⟨c, hceq, _⟩
      have hne1 : n ≠ 2 * k := by omega
      have hne2 : n ≠ 2 * k + 1 := by omega
      simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]
    · by_cases heq : n = 2 * k
      · subst heq
        rw [liftWith2_short k _ _ (by simp)]
        simp only [x'val, ↓reduceIte]
        exact hm1_eq.symm
      · have hge2 : 2 * k + 2 ≤ n := by omega
        have hne1 : n ≠ 2 * k := by omega
        have hne2 : n ≠ 2 * k + 1 := by omega
        by_cases hlt_m0 : n < m₀
        · -- Unique legal move in Option 0 along v!
          have hmem_n : (unravelTree T S k).mem (liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev n x.val)) := by
            rw [liftWith2_takeRev]; exact hx'mem n
          have hplay := σ'.legal (liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev n x.val)) hmem_n (by simp [hev])
          have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt0 b v) (show 2 * k < (takeRev n x.val).length by simp; omega)
          have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt0 b v) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
          have hst := (stepLegal_ge_opt0 (by simp; omega) hmv1 hmv2).mp hplay.2
          have hmap_n : (liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev n x.val)).map UnravelMove.step = takeRev n x.val := by
            apply liftWith2_map_step
            · intro _; rw [moveAt_takeRev n x.val (by omega), hxa]; rfl
            · intro _; rw [moveAt_takeRev n x.val (by omega)]; rfl
          rw [hmap_n] at hst
          rcases hst with ⟨c, hceq, _, hsuf_c⟩
          have hc_suf : (c :: takeRev n x.val) <:+ v := hsuf_c (by simp [hv_len]; omega)
          have hx_suf : (x.val n :: takeRev n x.val) <:+ v := by
            rw [← takeRev_succ]; exact takeRev_suffix (by omega) x.val
          have hceqx : x.val n = c := suffix_cons_unique hx_suf hc_suf
          simp only [x'val, hne1, hne2, ↓reduceIte, hceqx, hceq]
        · -- n ≥ m₀: Case 1 of unravelLiftI applies with shortestSuffix = v!
          have hn_ge : m₀ ≤ n := by omega
          have hc := hx n hev
          have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
          have hne_eq : ¬ (takeRev n x.val).length = 2 * k := by simp; omega
          have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 2 ≤ (takeRev n x.val).length :=
            ⟨x.property n, by simp; omega⟩
          have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ :=
            suffixOfLen_takeRev (by omega) x.val
          have hsuf2 : suffixOfLen (takeRev n x.val) (2 * k + 2) = b :: a :: u₀ := by
            rw [suffixOfLen_takeRev (by omega) x.val, hw₀_eq]
          have hv₀_suf : (a :: u₀) <:+ takeRev n x.val := by
            rw [← hv₀_eq]; exact takeRev_suffix (by omega) x.val
          have hmv_b : moveAt (takeRev n x.val) (2 * k + 1) = some b :=
            moveAt_takeRev n x.val (by omega)
          have hnotS_ex : ∃ w, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ w ∧
              w <:+ takeRev n x.val ∧ Q_I w ∧ ¬ S w :=
            ⟨v, by rw [hsuf2]; exact hsv, takeRev_suffix hn_ge x.val, hQIv, hm₀_notS⟩
          have hss_eq : ∀ hp, shortestSuffix (fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y)
              (takeRev n x.val) hp = v := by
            intro hp
            set P : List A → Prop := fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧ ¬ S y
            have h1 := shortestSuffix_suffix P (takeRev n x.val) hp
            have h2 := shortestSuffix_prop P (takeRev n x.val) hp
            have hle1 : (shortestSuffix P (takeRev n x.val) hp).length ≤ m₀ := by
              have := shortestSuffix_length_le P (takeRev n x.val) hp (takeRev_suffix hn_ge x.val)
                ⟨by rw [hsuf2]; exact hsv, hQIv, hm₀_notS⟩
              simpa [hv_len] using this
            have hge1 : 2 * k + 2 ≤ (shortestSuffix P (takeRev n x.val) hp).length := by
              have := h2.1.length_le; rw [hsuf2] at this; simp [hu₀_len] at this; omega
            have hteq := takeRev_eq_of_suffix h1
            have hnotS_ss : ¬ S (takeRev (shortestSuffix P (takeRev n x.val) hp).length x.val) := by
              rw [hteq]; exact h2.2.2
            have hle2 : m₀ ≤ (shortestSuffix P (takeRev n x.val) hp).length :=
              Nat.find_min' hexS ⟨hge1, hnotS_ss⟩
            exact eq_of_suffix_same_length h1 (takeRev_suffix hn_ge x.val)
              (by rw [hv_len]; exact le_antisymm hle1 hle2)
          dsimp only [unravelLiftI] at hc
          rw [dite_eq_right hlt1, dite_eq_right hne_eq, dite_eq_left hmemn] at hc
          simp only [hsuf0, hm1_eq, hmv_b] at hc
          rw [dite_eq_left hv₀_suf, dite_eq_left hnotS_ex, hss_eq] at hc
          have hmem_n : (unravelTree T S k).mem (liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev n x.val)) := by
            rw [liftWith2_takeRev]; exact hx'mem n
          have hplay := σ'.legal (liftWith2 k (.qI a Q_I) (.opt0 b v) (takeRev n x.val)) hmem_n (by simp [hev])
          have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt0 b v) (show 2 * k < (takeRev n x.val).length by simp; omega)
          have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt0 b v) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
          have hst := (stepLegal_ge_opt0 (by simp; omega) hmv1 hmv2).mp hplay.2
          rcases hst with ⟨c, hceq, _, _⟩
          simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]
  · -- Subcase B: ∀ n ≥ 2*k+2, S (takeRev n x.val)!
    push Not at hexS
    have hQI_all : ∀ n, 2 * k + 2 ≤ n → Q_I (takeRev n x.val) :=
      fun n hn => hQI_while_S n hn (fun j hj _ => hexS j hj)
    -- Show ¬ OpenWins Q_I (¬ S) false (takeRev n x.val) for all n ≥ 2*k+2 (otherwise exit strategy would force ¬ S)!
    have hnot_win : ∀ n, 2 * k + 2 ≤ n → ¬ OpenWins Q_I (fun y => ¬ S y) false (takeRev n x.val) := by
      by_contra hexW
      push Not at hexW
      set n₀ := Nat.find hexW
      have hn₀_spec := Nat.find_spec hexW
      have hn₀_ge : 2 * k + 2 ≤ n₀ := hn₀_spec.1
      have hn₀_win : OpenWins Q_I (fun y => ¬ S y) false (takeRev n₀ x.val) := hn₀_spec.2
      set z₀ := takeRev n₀ x.val
      have hz₀_len : z₀.length = n₀ := takeRev_length _ _
      have hcons_exit : ∀ n, z₀.length ≤ n → isTurnII (takeRev n x.val) = false →
          x.val n = (hn₀_win.exists_strategy T.nonempty_alpha.some).choose (takeRev n x.val) := by
        intro n hn htn
        have hev : n % 2 = 0 := by simpa using isTurnII_eq_false.mp htn
        have hn_ge : 2 * k + 2 ≤ n := by omega
        have hc := hx n hev
        have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
        have hne_eq : ¬ (takeRev n x.val).length = 2 * k := by simp; omega
        have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 2 ≤ (takeRev n x.val).length :=
          ⟨x.property n, by simp; omega⟩
        have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ :=
          suffixOfLen_takeRev (by omega) x.val
        have hsuf2 : suffixOfLen (takeRev n x.val) (2 * k + 2) = b :: a :: u₀ := by
          rw [suffixOfLen_takeRev (by omega) x.val, hw₀_eq]
        have hv₀_suf : (a :: u₀) <:+ takeRev n x.val := by
          rw [← hv₀_eq]; exact takeRev_suffix (by omega) x.val
        have hmv_b : moveAt (takeRev n x.val) (2 * k + 1) = some b :=
          moveAt_takeRev n x.val (by omega)
        have hnot_exS : ¬ ∃ v, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ v ∧ v <:+ takeRev n x.val ∧ Q_I v ∧ ¬ S v := by
          rw [hsuf2]
          rintro ⟨v, hv1, hv2, _, hns⟩
          have hge_v : 2 * k + 2 ≤ v.length := by have := hv1.length_le; simp [hu₀_len] at this; omega
          have := hexS v.length hge_v
          rw [takeRev_eq_of_suffix hv2] at this
          exact hns this
        have hwin_ex : Q_I (takeRev n x.val) ∧ ∃ z, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ z ∧ z <:+ takeRev n x.val ∧
            Q_I z ∧ OpenWins Q_I (fun y => ¬ S y) false z :=
          ⟨hQI_all n hn_ge, z₀, by rw [hsuf2, ← hw₀_eq]; exact takeRev_suffix hn₀_ge x.val,
            takeRev_suffix (by omega) x.val, hQI_all n₀ hn₀_ge, hn₀_win⟩
        have hss_eq : ∀ hp, shortestSuffix (fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧
            OpenWins Q_I (fun w => ¬ S w) false y) (takeRev n x.val) hp = z₀ := by
          intro hp
          set P : List A → Prop := fun y => suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ y ∧ Q_I y ∧
            OpenWins Q_I (fun w => ¬ S w) false y
          have h1 := shortestSuffix_suffix P (takeRev n x.val) hp
          have h2 := shortestSuffix_prop P (takeRev n x.val) hp
          have hle1 : (shortestSuffix P (takeRev n x.val) hp).length ≤ n₀ := by
            have := shortestSuffix_length_le P (takeRev n x.val) hp (takeRev_suffix (by omega) x.val)
              ⟨by rw [hsuf2, ← hw₀_eq]; exact takeRev_suffix hn₀_ge x.val, hQI_all n₀ hn₀_ge, hn₀_win⟩
            simpa [hz₀_len] using this
          have hge1 : 2 * k + 2 ≤ (shortestSuffix P (takeRev n x.val) hp).length := by
            have := h2.1.length_le; rw [hsuf2] at this; simp [hu₀_len] at this; omega
          have hwin_ss : OpenWins Q_I (fun y => ¬ S y) false
              (takeRev (shortestSuffix P (takeRev n x.val) hp).length x.val) := by
            rw [takeRev_eq_of_suffix h1]; exact h2.2.2
          have hle2 : n₀ ≤ (shortestSuffix P (takeRev n x.val) hp).length :=
            Nat.find_min' hexW ⟨hge1, hwin_ss⟩
          exact eq_of_suffix_same_length h1 (takeRev_suffix (by omega) x.val)
            (by rw [hz₀_len]; exact le_antisymm hle1 hle2)
        dsimp only [unravelLiftI] at hc
        rw [dite_eq_right hlt1, dite_eq_right hne_eq, dite_eq_left hmemn] at hc
        simp only [hsuf0, hm1_eq, hmv_b] at hc
        rw [dite_eq_left hv₀_suf, dite_eq_right hnot_exS, dite_eq_left hwin_ex] at hc
        rw [hc]
        have hcho : ∀ (P₁ P₂ : (List A → A) → Prop), P₁ = P₂ →
            ∀ (h1 : ∃ g, P₁ g) (h2 : ∃ g, P₂ g),
            h1.choose (takeRev n x.val) = h2.choose (takeRev n x.val) := by
          rintro P _ rfl h1 h2; rfl
        apply hcho
        rw [hss_eq]
      obtain ⟨m, hm, hnotSm⟩ := (hn₀_win.exists_strategy T.nonempty_alpha.some).choose_spec.2
        x.val (fun m hm => hQI_all m (by omega)) (by simp [z₀]) hcons_exit
      exact hnotSm (hexS m (by omega))
    -- Lift via Option 1 with Q_II = maxQuasiII T S Q_I (b :: a :: u₀)!
    set Q_II := maxQuasiII T S Q_I (b :: a :: u₀)
    have hnotw₀ : ¬ OpenWins Q_I (fun y => ¬ S y) false (b :: a :: u₀) := by
      rw [← hw₀_eq]; exact hnot_win (2 * k + 2) le_rfl
    have ⟨hQII, hstay⟩ := isQuasiII_maxQuasiII T S hQI (by simp [hu₀_len]) hb hnotw₀
    have hQII_all : ∀ n, 2 * k + 2 ≤ n → Q_II (takeRev n x.val) := by
      intro n hn
      refine ⟨by rw [← hw₀_eq]; exact takeRev_suffix hn x.val, x.property n, fun z hz1 hz2 _ => ?_⟩
      have hgez : 2 * k + 2 ≤ z.length := by have := hz1.length_le; simp [hu₀_len] at this; omega
      rw [← takeRev_eq_of_suffix hz2]
      exact hnot_win z.length hgez
    let x'val : ℕ → UnravelMove A := fun i =>
      if i = 2 * k then .qI a Q_I
      else if i = 2 * k + 1 then .opt1 b Q_II
      else .plain (x.val i)
    have hx'step : ∀ n, (x'val n).step = x.val n := by
      intro n; simp only [x'val]
      split_ifs with h1 h2
      · subst h1; exact hxa.symm
      · subst h2; rfl
      · rfl
    have hx'mem : ∀ n, unravelMem T S k (takeRev n x'val) := by
      intro n
      rw [← liftWith2_takeRev]
      by_cases hle : n ≤ 2 * k
      · rw [liftWith2_short k _ _ (by simp; omega)]
        exact unravelMem_map_plain T S k (x.property n) (by simp; omega)
      · by_cases heq1 : n = 2 * k + 1
        · subst heq1
          have hmem2 := unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
            (u := takeRev (2 * k + 2) x.val) (by rw [hw₀_eq]) (hQI_all (2 * k + 2) le_rfl) (hQII_all (2 * k + 2) le_rfl)
          have hstep2 : liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev (2 * k + 2) x.val) =
              .opt1 b Q_II :: liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev (2 * k + 1) x.val) := by
            simp [takeRev_succ, liftWith2]
          rw [hstep2] at hmem2
          exact hmem2.1
        · have hge2 : 2 * k + 2 ≤ n := by omega
          exact unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
            (by rw [← hw₀_eq]; exact takeRev_suffix hge2 x.val) (hQI_all n hge2) (hQII_all n hge2)
    refine ⟨⟨x'val, hx'mem⟩, ?_, hx'step⟩
    intro n hev
    rw [← liftWith2_takeRev]
    by_cases hlt : n < 2 * k
    · have hc := hx n hev
      have hlt_len : (takeRev n x.val).length < 2 * k := by simp; omega
      simp only [unravelLiftI, hlt_len, ↓reduceDIte] at hc
      rw [liftWith2_short k _ _ (by simp; omega)]
      have hplay := σ'.legal ((takeRev n x.val).map .plain) (unravelMem_map_plain T S k (x.property n) (by simp; omega)) (by simp [hev])
      have hst := hplay.2
      simp only [stepLegal, List.length_map, takeRev_length, hlt, ↓reduceIte] at hst
      rcases hst with ⟨c, hceq, _⟩
      have hne1 : n ≠ 2 * k := by omega
      have hne2 : n ≠ 2 * k + 1 := by omega
      simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]
    · by_cases heq : n = 2 * k
      · subst heq
        rw [liftWith2_short k _ _ (by simp)]
        simp only [x'val, ↓reduceIte]
        exact hm1_eq.symm
      · have hge2 : 2 * k + 2 ≤ n := by omega
        have hne1 : n ≠ 2 * k := by omega
        have hne2 : n ≠ 2 * k + 1 := by omega
        have hc := hx n hev
        have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
        have hne_eq : ¬ (takeRev n x.val).length = 2 * k := by simp; omega
        have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 2 ≤ (takeRev n x.val).length :=
          ⟨x.property n, by simp; omega⟩
        have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ :=
          suffixOfLen_takeRev (by omega) x.val
        have hsuf2 : suffixOfLen (takeRev n x.val) (2 * k + 2) = b :: a :: u₀ := by
          rw [suffixOfLen_takeRev (by omega) x.val, hw₀_eq]
        have hv₀_suf : (a :: u₀) <:+ takeRev n x.val := by
          rw [← hv₀_eq]; exact takeRev_suffix (by omega) x.val
        have hmv_b : moveAt (takeRev n x.val) (2 * k + 1) = some b :=
          moveAt_takeRev n x.val (by omega)
        have hnot_exS : ¬ ∃ v, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ v ∧ v <:+ takeRev n x.val ∧ Q_I v ∧ ¬ S v := by
          rw [hsuf2]
          rintro ⟨v, hv1, hv2, _, hns⟩
          have hge_v : 2 * k + 2 ≤ v.length := by have := hv1.length_le; simp [hu₀_len] at this; omega
          have := hexS v.length hge_v
          rw [takeRev_eq_of_suffix hv2] at this
          exact hns this
        have hnot_exW : ¬ (Q_I (takeRev n x.val) ∧ ∃ z, suffixOfLen (takeRev n x.val) (2 * k + 2) <:+ z ∧ z <:+ takeRev n x.val ∧
            Q_I z ∧ OpenWins Q_I (fun y => ¬ S y) false z) := by
          rw [hsuf2]
          rintro ⟨_, z, hz1, hz2, _, hwz⟩
          have hgez : 2 * k + 2 ≤ z.length := by have := hz1.length_le; simp [hu₀_len] at this; omega
          have := hnot_win z.length hgez
          rw [takeRev_eq_of_suffix hz2] at this
          exact this hwz
        dsimp only [unravelLiftI] at hc
        rw [dite_eq_right hlt1, dite_eq_right hne_eq, dite_eq_left hmemn] at hc
        simp only [hsuf0, hm1_eq, hmv_b] at hc
        rw [dite_eq_left hv₀_suf, dite_eq_right hnot_exS, dite_eq_right hnot_exW, dite_eq_left (hQI_all n hge2), hsuf2] at hc
        have hmem_n : (unravelTree T S k).mem (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val)) := by
          rw [liftWith2_takeRev]; exact hx'mem n
        have hplay := σ'.legal (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val)) hmem_n (by simp [hev])
        have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k < (takeRev n x.val).length by simp; omega)
        have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
        have hst := (stepLegal_ge_opt1 (by simp; omega) hmv1 hmv2).mp hplay.2
        rcases hst with ⟨c, hceq, _, _⟩
        change x.val n = (σ'.play (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val))).step at hc
        simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]

/-! ### Lifting Player II strategies in Martin's Closed Unraveling -/

/-- Option-0 target positions above `a :: u₀` induced by Player II's strategy `τ'`. -/
def opt0Targets (τ' : StratII (unravelTree T S k)) (u₀ : List A) (a : A) : List A → Prop :=
  fun w => (a :: u₀) <:+ w ∧ T.mem w ∧
    ∃ Q_I, IsQuasiI T (a :: u₀) Q_I ∧ ∃ b, τ'.play (.qI a Q_I :: u₀.map .plain) = .opt0 b w

/-- Maximal `V_win`-avoiding Player-I quasi-strategy above `a :: u₀`. -/
def maxQuasiI (τ' : StratII (unravelTree T S k)) (u₀ : List A) (a : A) : List A → Prop :=
  fun w => (a :: u₀) <:+ w ∧ T.mem w ∧
    ∀ z, (a :: u₀) <:+ z → z <:+ w →
      ¬ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ' u₀ a) true z

theorem isQuasiI_maxQuasiI (τ' : StratII (unravelTree T S k)) {u₀ : List A} {a : A}
    (ha : T.mem (a :: u₀))
    (hnot : ¬ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ' u₀ a) true (a :: u₀)) :
    IsQuasiI T (a :: u₀) (maxQuasiI T S k τ' u₀ a) := by
  set v₀ := a :: u₀
  set R : List A → Prop := fun y => v₀ <:+ y ∧ T.mem y
  set W := opt0Targets T S k τ' u₀ a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨List.suffix_rfl, ha, fun z hz1 hz2 => ?_⟩
    have : z = v₀ := eq_of_suffix_same_length hz2 List.suffix_rfl
      (le_antisymm hz2.length_le hz1.length_le)
    rwa [this]
  · intro w hw; exact ⟨hw.1, hw.2.1⟩
  · intro c w hv₀w hcw
    exact ⟨hv₀w, T.prefix_closed c w hcw.2.1,
      fun z hz1 hz2 => hcw.2.2 z hz1 (hz2.trans (List.suffix_cons c w))⟩
  · intro w hw hev
    have hnotw : ¬ OpenWins R W true w := hw.2.2 w hw.1 List.suffix_rfl
    have hex : ∃ c, R (c :: w) ∧ ¬ OpenWins R W true (c :: w) := by
      by_contra hall
      push Not at hall
      exact hnotw (OpenWins.move_closed ⟨hw.1, hw.2.1⟩ (by simp [isTurnII, hev]) hall)
    obtain ⟨c, hRc, hnotc⟩ := hex
    refine ⟨c, hRc.1, hRc.2, fun z hz1 hz2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hz2.length_le with hEq | hLt
    · have : z = c :: w := eq_of_suffix_same_length hz2 List.suffix_rfl hEq
      rwa [this]
    · have hz_w : z <:+ w := by
        obtain ⟨d, hd⟩ := hz2
        cases d with
        | nil => simp at hd; rw [hd] at hLt; simp at hLt
        | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
      exact hw.2.2 z hz1 hz_w
  · intro w c hw hodd hc
    refine ⟨hw.1.trans (List.suffix_cons c w), hc, fun z hz1 hz2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hz2.length_le with hEq | hLt
    · have hzc : z = c :: w := eq_of_suffix_same_length hz2 List.suffix_rfl hEq
      subst hzc
      intro hwin
      exact hw.2.2 w hw.1 List.suffix_rfl
        (OpenWins.move_open ⟨hw.1, hw.2.1⟩ (isTurnII_eq_true.mpr hodd) ⟨hw.1.trans (List.suffix_cons c w), hc⟩ hwin)
    · have hz_w : z <:+ w := by
        obtain ⟨d, hd⟩ := hz2
        cases d with
        | nil => simp at hd; rw [hd] at hLt; simp at hLt
        | cons _ d => exact ⟨d, (List.cons.inj hd).2⟩
      exact hw.2.2 z hz1 hz_w

theorem play_maxQuasiI_is_opt1 (τ' : StratII (unravelTree T S k)) {u₀ : List A} {a : A}
    (hu₀_len : u₀.length = 2 * k) (ha : T.mem (a :: u₀))
    (hnot : ¬ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ' u₀ a) true (a :: u₀)) :
    ∃ b Q_II, τ'.play (.qI a (maxQuasiI T S k τ' u₀ a) :: u₀.map .plain) = .opt1 b Q_II ∧
      T.mem (b :: a :: u₀) ∧ IsQuasiII T (b :: a :: u₀) Q_II ∧
      ∀ w, maxQuasiI T S k τ' u₀ a w → Q_II w → S w := by
  set Q_I := maxQuasiI T S k τ' u₀ a
  have hQI := isQuasiI_maxQuasiI T S k τ' ha hnot
  have hu₀_mem : T.mem u₀ := T.prefix_closed a u₀ ha
  have hu₀' := unravelMem_map_plain T S k hu₀_mem (by omega)
  have hv₀'_mem : unravelMem T S k (.qI a Q_I :: u₀.map .plain) := by
    refine ⟨hu₀', ?_⟩
    rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
    exact ⟨a, Q_I, rfl, ha, hQI⟩
  have hplay := τ'.legal (.qI a Q_I :: u₀.map .plain) hv₀'_mem (by simp [hu₀_len])
  have hst := (stepLegal_succ (by simp [hu₀_len])).mp hplay.2
  rw [List.map_cons, UnravelMove.step, map_step_plain] at hst
  rcases hst with ⟨b, v, heq, hb, hsv, hQIv, _⟩ | ⟨b, Q_II, heq, hb, hQII, hstay⟩
  · exfalso
    have hv_target : opt0Targets T S k τ' u₀ a v :=
      ⟨(List.suffix_cons b (a :: u₀)).trans hsv, (hQI.subset v hQIv).2, Q_I, hQI, b, heq⟩
    exact hQIv.2.2 v hQIv.1 List.suffix_rfl (OpenWins.here ⟨hQIv.1, hQIv.2.1⟩ hv_target)
  · exact ⟨b, Q_II, heq, hb, hQII, hstay⟩

/-- Lift a Player II strategy `τ'` on `unravelTree T S k` to `T`. -/
def unravelLiftII (τ' : StratII (unravelTree T S k)) : StratII T where
  play u :=
    if hlt : u.length < 2 * k then
      (τ'.play (u.map .plain)).step
    else if hmem : T.mem u ∧ 2 * k + 1 ≤ u.length then
      let u₀ := suffixOfLen u (2 * k)
      match moveAt u (2 * k) with
      | some a =>
        let v₀ := a :: u₀
        let R : List A → Prop := fun y => v₀ <:+ y ∧ T.mem y
        let W := opt0Targets T S k τ' u₀ a
        if hhit : ∃ w, w <:+ u ∧ W w then
          let w := shortestSuffix W u hhit
          have hwW : W w := shortestSuffix_prop W u hhit
          let Q_I := hwW.2.2.choose
          let b := hwW.2.2.choose_spec.2.choose
          (τ'.play (liftWith2 k (.qI a Q_I) (.opt0 b w) u)).step
        else if hwin : ∃ z, v₀ <:+ z ∧ z <:+ u ∧ OpenWins R W true z then
          let z₀ := shortestSuffix (fun y => v₀ <:+ y ∧ OpenWins R W true y) u
            (let ⟨z, h1, h2, h3⟩ := hwin; ⟨z, h2, h1, h3⟩)
          have hz₀_win : OpenWins R W true z₀ :=
            (shortestSuffix_prop (fun y => v₀ <:+ y ∧ OpenWins R W true y) u
              (let ⟨z, h1, h2, h3⟩ := hwin; ⟨z, h2, h1, h3⟩)).2
          (hz₀_win.exists_strategy T.nonempty_alpha.some).choose u
        else
          let Q_I := maxQuasiI T S k τ' u₀ a
          match τ'.play (.qI a Q_I :: u₀.map .plain) with
          | .opt1 b Q_II =>
            if u.length = 2 * k + 1 then b
            else if hQIIu : Q_II u then
              (τ'.play (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) u)).step
            else (T.pruned u hmem.1).choose
          | _ => (T.pruned u hmem.1).choose
      | none => (T.pruned u hmem.1).choose
    else if hm : T.mem u then (T.pruned u hm).choose
    else T.nonempty_alpha.some
  legal u hu hodd := by
    by_cases hlt : u.length < 2 * k
    · rw [dite_eq_left hlt]
      have hu' := unravelMem_map_plain T S k hu (by omega)
      have hplay := τ'.legal (u.map .plain) hu' (by simpa using hodd)
      have hmap := unravelMem_map_mem T S k hplay
      rw [List.map_cons, map_step_plain] at hmap
      exact hmap
    · have hge : 2 * k + 1 ≤ u.length := by omega
      have hmem : T.mem u ∧ 2 * k + 1 ≤ u.length := ⟨hu, hge⟩
      rw [dite_eq_right hlt, dite_eq_left hmem]
      set u₀ := suffixOfLen u (2 * k)
      have hu₀_len : u₀.length = 2 * k := suffixOfLen_length (by omega)
      have hu₀_mem : T.mem u₀ := T.mem_of_suffix (suffixOfLen_suffix u (2 * k)) hu
      cases hma : moveAt u (2 * k) with
      | none => exact (T.pruned u hu).choose_spec
      | some a =>
        dsimp only
        have hv₀_eq : suffixOfLen u (2 * k + 1) = a :: u₀ := by
          have hlen1 : (suffixOfLen u (2 * k + 1)).length = 2 * k + 1 := suffixOfLen_length (by omega)
          cases hv : suffixOfLen u (2 * k + 1) with
          | nil => simp [hv] at hlen1
          | cons a' r =>
            have hr_len : r.length = 2 * k := by rw [hv, List.length_cons] at hlen1; omega
            have hr_suf : r <:+ u := (List.suffix_cons a' r).trans (by rw [← hv]; exact suffixOfLen_suffix u _)
            have hr_eq : r = u₀ := eq_of_suffix_same_length hr_suf (suffixOfLen_suffix u (2 * k)) (by rw [hr_len, hu₀_len])
            have hmv := moveAt_of_suffix (i := 2 * k) (suffixOfLen_suffix u (2 * k + 1)) (by rw [hlen1]; omega)
            rw [hma, hv, ← hr_len, moveAt_cons_self] at hmv
            injection hmv with ha'
            rw [ha', hr_eq]
        have ha : T.mem (a :: u₀) := by
          rw [← hv₀_eq]; exact T.mem_of_suffix (suffixOfLen_suffix u (2 * k + 1)) hu
        have hv₀_suf : (a :: u₀) <:+ u := by
          rw [← hv₀_eq]; exact suffixOfLen_suffix u (2 * k + 1)
        set R : List A → Prop := fun y => (a :: u₀) <:+ y ∧ T.mem y
        set W := opt0Targets T S k τ' u₀ a
        by_cases hhit : ∃ w, w <:+ u ∧ W w
        · rw [dite_eq_left hhit]
          set w := shortestSuffix W u hhit
          have hw_suf : w <:+ u := shortestSuffix_suffix W u hhit
          have hwW : W w := shortestSuffix_prop W u hhit
          set Q_I := hwW.2.2.choose
          have hQI : IsQuasiI T (a :: u₀) Q_I := hwW.2.2.choose_spec.1
          set b := hwW.2.2.choose_spec.2.choose
          have hτ_eq : τ'.play (.qI a Q_I :: u₀.map .plain) = .opt0 b w :=
            hwW.2.2.choose_spec.2.choose_spec
          have hv₀'_mem : unravelMem T S k (.qI a Q_I :: u₀.map .plain) := by
            refine ⟨unravelMem_map_plain T S k hu₀_mem (by omega), ?_⟩
            rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
            exact ⟨a, Q_I, rfl, ha, hQI⟩
          have hplay0 := τ'.legal (.qI a Q_I :: u₀.map .plain) hv₀'_mem (by simp [hu₀_len])
          rw [hτ_eq] at hplay0
          have hst0 := (stepLegal_succ (by simp [hu₀_len])).mp hplay0.2
          rw [List.map_cons, UnravelMove.step, map_step_plain] at hst0
          rcases hst0 with ⟨b', w', hEq, hb, hbw, hQIw, hnotSw⟩ | ⟨_, _, hEq, _, _, _⟩
          · injection hEq with hb' hw'
            subst hb'; subst hw'
            have hbw_u : (b :: a :: u₀) <:+ u := hbw.trans hw_suf
            have hu'_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b w) u) := by
              apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb hbw hQIw hnotSw hu hbw_u
              intro n _ hn_u hn_w
              rw [suffixOfLen_of_suffix hw_suf hn_w]
              exact suffixOfLen_suffix w n
            have hplay := τ'.legal _ hu'_mem (by simp [hodd])
            have hmap := unravelMem_map_mem T S k hplay
            have hmap_u : (liftWith2 k (.qI a Q_I) (.opt0 b w) u).map UnravelMove.step = u := by
              apply liftWith2_map_step
              · intro _; exact hma
              · intro _
                rw [moveAt_of_suffix hbw_u (by simp [hu₀_len])]
                rw [show 2 * k + 1 = (a :: u₀).length by simp [hu₀_len], moveAt_cons_self]
                rfl
            simpa [List.map_cons, hmap_u] using hmap
          · cases hEq
        · rw [dite_eq_right hhit]
          by_cases hwin : ∃ z, (a :: u₀) <:+ z ∧ z <:+ u ∧ OpenWins R W true z
          · rw [dite_eq_left hwin]
            set z₀ := shortestSuffix (fun y => (a :: u₀) <:+ y ∧ OpenWins R W true y) u
              (let ⟨z, h1, h2, h3⟩ := hwin; ⟨z, h2, h1, h3⟩)
            have hz₀_suf := shortestSuffix_suffix (fun y => (a :: u₀) <:+ y ∧ OpenWins R W true y) u
              (let ⟨z, h1, h2, h3⟩ := hwin; ⟨z, h2, h1, h3⟩)
            have hz₀_prop := shortestSuffix_prop (fun y => (a :: u₀) <:+ y ∧ OpenWins R W true y) u
              (let ⟨z, h1, h2, h3⟩ := hwin; ⟨z, h2, h1, h3⟩)
            have hRu : R u := ⟨hv₀_suf, hu⟩
            have hRu_ext : ∃ c, R (c :: u) :=
              let ⟨c, hc⟩ := T.pruned u hu
              ⟨c, hv₀_suf.trans (List.suffix_cons c u), hc⟩
            have hleg := (hz₀_prop.2.exists_strategy T.nonempty_alpha.some).choose_spec.1
              u hz₀_suf hRu (isTurnII_eq_true.mpr hodd) hRu_ext
            exact hleg.2
          · rw [dite_eq_right hwin]
            have hnot_v0 : ¬ OpenWins R W true (a :: u₀) :=
              fun hw => hwin ⟨a :: u₀, List.suffix_rfl, hv₀_suf, hw⟩
            obtain ⟨b, Q_II, hτ_eq, hb, hQII, hstay⟩ :=
              play_maxQuasiI_is_opt1 T S k τ' hu₀_len ha hnot_v0
            rw [hτ_eq]
            dsimp only
            by_cases hlen1 : u.length = 2 * k + 1
            · rw [ite_eq_left hlen1]
              have hu_eq : u = a :: u₀ :=
                eq_of_suffix_same_length List.suffix_rfl hv₀_suf (by simp [hlen1, hu₀_len])
              rwa [hu_eq]
            · rw [ite_eq_right hlen1]
              by_cases hQIIu : Q_II u
              · rw [dite_eq_left hQIIu]
                have hQIu : maxQuasiI T S k τ' u₀ a u :=
                  ⟨hv₀_suf, hu, fun z hz1 hz2 hwz => hwin ⟨z, hz1, hz2, hwz⟩⟩
                have hbw_u : (b :: a :: u₀) <:+ u := (hQII.subset u hQIIu).1
                have hu'_mem := unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha
                  (isQuasiI_maxQuasiI T S k τ' ha hnot_v0) hb hQII hstay hbw_u hQIu hQIIu
                have hplay := τ'.legal _ hu'_mem (by simp [hodd])
                have hmap := unravelMem_map_mem T S k hplay
                have hmap_u : (liftWith2 k (.qI a (maxQuasiI T S k τ' u₀ a)) (.opt1 b Q_II) u).map UnravelMove.step = u := by
                  apply liftWith2_map_step
                  · intro _; exact hma
                  · intro _
                    rw [moveAt_of_suffix hbw_u (by simp [hu₀_len])]
                    rw [show 2 * k + 1 = (a :: u₀).length by simp [hu₀_len], moveAt_cons_self]
                    rfl
                simpa [List.map_cons, hmap_u] using hmap
              · rw [dite_eq_right hQIIu]; exact (T.pruned u hu).choose_spec

private theorem choose_opt0_eq {τ₁ τ₂ : StratII (unravelTree T S k)} {u₀ : List A} {a : A}
    (hagree : ∀ Q_I, IsQuasiI T (a :: u₀) Q_I →
      τ₁.play (.qI a Q_I :: u₀.map .plain) = τ₂.play (.qI a Q_I :: u₀.map .plain))
    {w₁ w₂ : List A} (hw : w₁ = w₂)
    (h1 : opt0Targets T S k τ₁ u₀ a w₁) (h2 : opt0Targets T S k τ₂ u₀ a w₂) :
    h1.2.2.choose = h2.2.2.choose ∧
    h1.2.2.choose_spec.2.choose = h2.2.2.choose_spec.2.choose := by
  subst hw
  have hP : (fun Q_I => IsQuasiI T (a :: u₀) Q_I ∧ ∃ b, τ₁.play (.qI a Q_I :: u₀.map .plain) = .opt0 b w₁) =
            (fun Q_I => IsQuasiI T (a :: u₀) Q_I ∧ ∃ b, τ₂.play (.qI a Q_I :: u₀.map .plain) = .opt0 b w₁) := by
    funext Q_I; apply propext
    constructor <;> rintro ⟨hQI, b, hb⟩
    · exact ⟨hQI, b, by rw [← hagree Q_I hQI, hb]⟩
    · exact ⟨hQI, b, by rw [hagree Q_I hQI, hb]⟩
  have hQ : h1.2.2.choose = h2.2.2.choose := by
    have htr : ∀ (P₁ P₂ : (List A → Prop) → Prop), P₁ = P₂ →
        ∀ (p1 : ∃ Q, P₁ Q) (p2 : ∃ Q, P₂ Q), p1.choose = p2.choose := by
      rintro P _ rfl p1 p2; rfl
    exact htr _ _ hP h1.2.2 h2.2.2
  refine ⟨hQ, ?_⟩
  have hb1 := h1.2.2.choose_spec.2.choose_spec
  have hb2 := h2.2.2.choose_spec.2.choose_spec
  have h12 : τ₁.play (.qI a h1.2.2.choose :: u₀.map .plain) =
      τ₂.play (.qI a h2.2.2.choose :: u₀.map .plain) := by
    rw [← hQ, hagree h1.2.2.choose h1.2.2.choose_spec.1]
  rw [hb1, hb2] at h12
  injection h12

theorem unravelLiftII_causal (τ₁ τ₂ : StratII (unravelTree T S k)) (m : ℕ)
    (h : ∀ v, unravelMem T S k v → v.length ≤ m → v.length % 2 = 1 → τ₁.play v = τ₂.play v)
    (u : List A) (hu : T.mem u) (hle : u.length ≤ m) (hodd : u.length % 2 = 1) :
    (unravelLiftII T S k τ₁).play u = (unravelLiftII T S k τ₂).play u := by
  dsimp only [unravelLiftII]
  by_cases hlt : u.length < 2 * k
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    have hu' := unravelMem_map_plain T S k hu (by omega)
    exact congrArg UnravelMove.step (h (u.map .plain) hu' (by simpa using hle) (by simpa using hodd))
  · have hge : 2 * k + 1 ≤ u.length := by omega
    have hmem : T.mem u ∧ 2 * k + 1 ≤ u.length := ⟨hu, hge⟩
    rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_left hmem, dite_eq_left hmem]
    set u₀ := suffixOfLen u (2 * k)
    have hu₀_len : u₀.length = 2 * k := suffixOfLen_length (by omega)
    have hu₀_mem : T.mem u₀ := T.mem_of_suffix (suffixOfLen_suffix u (2 * k)) hu
    cases hma : moveAt u (2 * k) with
    | none => rfl
    | some a =>
      dsimp only
      have hv₀_eq : suffixOfLen u (2 * k + 1) = a :: u₀ := by
        have hlen1 : (suffixOfLen u (2 * k + 1)).length = 2 * k + 1 := suffixOfLen_length (by omega)
        cases hv : suffixOfLen u (2 * k + 1) with
        | nil => simp [hv] at hlen1
        | cons a' r =>
          have hr_len : r.length = 2 * k := by rw [hv, List.length_cons] at hlen1; omega
          have hr_suf : r <:+ u := (List.suffix_cons a' r).trans (by rw [← hv]; exact suffixOfLen_suffix u _)
          have hr_eq : r = u₀ := eq_of_suffix_same_length hr_suf (suffixOfLen_suffix u (2 * k)) (by rw [hr_len, hu₀_len])
          have hmv := moveAt_of_suffix (i := 2 * k) (suffixOfLen_suffix u (2 * k + 1)) (by rw [hlen1]; omega)
          rw [hma, hv, ← hr_len, moveAt_cons_self] at hmv
          injection hmv with ha'
          rw [ha', hr_eq]
      have ha : T.mem (a :: u₀) := by
        rw [← hv₀_eq]; exact T.mem_of_suffix (suffixOfLen_suffix u (2 * k + 1)) hu
      have hv₀_suf : (a :: u₀) <:+ u := by
        rw [← hv₀_eq]; exact suffixOfLen_suffix u (2 * k + 1)
      have hagree_2k1 : ∀ Q_I, IsQuasiI T (a :: u₀) Q_I →
          τ₁.play (.qI a Q_I :: u₀.map .plain) = τ₂.play (.qI a Q_I :: u₀.map .plain) := by
        intro Q_I hQI
        have hv₀'_mem : unravelMem T S k (.qI a Q_I :: u₀.map .plain) := by
          refine ⟨unravelMem_map_plain T S k hu₀_mem (by omega), ?_⟩
          rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
          exact ⟨a, Q_I, rfl, ha, hQI⟩
        exact h _ hv₀'_mem (by simp [hu₀_len]; omega) (by simp [hu₀_len])
      have hW_eq : opt0Targets T S k τ₁ u₀ a = opt0Targets T S k τ₂ u₀ a := by
        funext w; apply propext
        simp only [opt0Targets]
        constructor <;> rintro ⟨h1, h2, Q_I, hQI, b, hb⟩
        · exact ⟨h1, h2, Q_I, hQI, b, by rw [← hagree_2k1 Q_I hQI, hb]⟩
        · exact ⟨h1, h2, Q_I, hQI, b, by rw [hagree_2k1 Q_I hQI, hb]⟩
      have hmax_eq : maxQuasiI T S k τ₁ u₀ a = maxQuasiI T S k τ₂ u₀ a := by
        funext w; simp [maxQuasiI, hW_eq]
      by_cases hhit : ∃ w, w <:+ u ∧ opt0Targets T S k τ₁ u₀ a w
      · have hhit2 : ∃ w, w <:+ u ∧ opt0Targets T S k τ₂ u₀ a w := by rwa [← hW_eq]
        rw [dite_eq_left hhit, dite_eq_left hhit2]
        set w1 := shortestSuffix (opt0Targets T S k τ₁ u₀ a) u hhit
        set w2 := shortestSuffix (opt0Targets T S k τ₂ u₀ a) u hhit2
        have hw_eq : w1 = w2 := by
          have htr : ∀ (W₁ W₂ : List A → Prop), W₁ = W₂ →
              ∀ (p1 : ∃ w, w <:+ u ∧ W₁ w) (p2 : ∃ w, w <:+ u ∧ W₂ w),
              shortestSuffix W₁ u p1 = shortestSuffix W₂ u p2 := by
            rintro W _ rfl p1 p2; rfl
          exact htr _ _ hW_eq hhit hhit2
        have hwW1 : opt0Targets T S k τ₁ u₀ a w1 := shortestSuffix_prop _ u hhit
        have hwW2 : opt0Targets T S k τ₂ u₀ a w2 := shortestSuffix_prop _ u hhit2
        obtain ⟨hQ_eq, hb_eq⟩ := choose_opt0_eq T S k hagree_2k1 hw_eq hwW1 hwW2
        set Q_I := hwW1.2.2.choose
        set b := hwW1.2.2.choose_spec.2.choose
        have hQI : IsQuasiI T (a :: u₀) Q_I := hwW1.2.2.choose_spec.1
        have hτ1 : τ₁.play (.qI a Q_I :: u₀.map .plain) = .opt0 b w1 := hwW1.2.2.choose_spec.2.choose_spec
        have hv₀'_mem : unravelMem T S k (.qI a Q_I :: u₀.map .plain) := by
          refine ⟨unravelMem_map_plain T S k hu₀_mem (by omega), ?_⟩
          rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
          exact ⟨a, Q_I, rfl, ha, hQI⟩
        have hplay0 := τ₁.legal (.qI a Q_I :: u₀.map .plain) hv₀'_mem (by simp [hu₀_len])
        rw [hτ1] at hplay0
        have hst0 := (stepLegal_succ (by simp [hu₀_len])).mp hplay0.2
        rw [List.map_cons, UnravelMove.step, map_step_plain] at hst0
        rcases hst0 with ⟨b', w', hEq, hb, hbw, hQIw, hnotSw⟩ | ⟨_, _, hEq, _, _, _⟩
        · injection hEq with hb' hw'; subst hb'; subst hw'
          have hw_suf : w1 <:+ u := shortestSuffix_suffix _ u hhit
          have hu'_mem : unravelMem T S k (liftWith2 k (.qI a Q_I) (.opt0 b w1) u) := by
            apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb hbw hQIw hnotSw hu (hbw.trans hw_suf)
            intro n _ hn_u hn_w
            rw [suffixOfLen_of_suffix hw_suf hn_w]
            exact suffixOfLen_suffix w1 n
          have harg : liftWith2 k (.qI a Q_I) (.opt0 b w1) u =
              liftWith2 k (.qI a hwW2.2.2.choose) (.opt0 hwW2.2.2.choose_spec.2.choose w2) u :=
            congrArg₂ (fun m1 m2 => liftWith2 k m1 m2 u)
              (congrArg (UnravelMove.qI a) hQ_eq) (congrArg₂ UnravelMove.opt0 hb_eq hw_eq)
          change (τ₁.play (liftWith2 k (.qI a Q_I) (.opt0 b w1) u)).step =
              (τ₂.play (liftWith2 k (.qI a hwW2.2.2.choose) (.opt0 hwW2.2.2.choose_spec.2.choose w2) u)).step
          rw [← harg]
          exact congrArg UnravelMove.step (h _ hu'_mem (by simp [hle]) (by simp [hodd]))
        · cases hEq
      · have hhit2 : ¬ ∃ w, w <:+ u ∧ opt0Targets T S k τ₂ u₀ a w := by rwa [← hW_eq]
        rw [dite_eq_right hhit, dite_eq_right hhit2]
        by_cases hwin : ∃ z, (a :: u₀) <:+ z ∧ z <:+ u ∧
            OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ₁ u₀ a) true z
        · have hwin2 : ∃ z, (a :: u₀) <:+ z ∧ z <:+ u ∧
              OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ₂ u₀ a) true z := by
            rwa [← hW_eq]
          rw [dite_eq_left hwin, dite_eq_left hwin2]
          have hfn : ∀ (W₁ W₂ : List A → Prop) (hW : W₁ = W₂)
              (h1 : ∃ z, (a :: u₀) <:+ z ∧ z <:+ u ∧ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) W₁ true z)
              (h2 : ∃ z, (a :: u₀) <:+ z ∧ z <:+ u ∧ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) W₂ true z),
              ((shortestSuffix_prop (fun y => (a :: u₀) <:+ y ∧ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) W₁ true y) u
                  (let ⟨z, a1, a2, a3⟩ := h1; ⟨z, a2, a1, a3⟩)).2.exists_strategy T.nonempty_alpha.some).choose u =
              ((shortestSuffix_prop (fun y => (a :: u₀) <:+ y ∧ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) W₂ true y) u
                  (let ⟨z, a1, a2, a3⟩ := h2; ⟨z, a2, a1, a3⟩)).2.exists_strategy T.nonempty_alpha.some).choose u := by
            intro W₁ W₂ hW h1 h2; subst hW; rfl
          exact hfn _ _ hW_eq hwin hwin2
        · have hwin2 : ¬ ∃ z, (a :: u₀) <:+ z ∧ z <:+ u ∧
              OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ₂ u₀ a) true z := by
            rwa [← hW_eq]
          rw [dite_eq_right hwin, dite_eq_right hwin2]
          have hnot_v0 : ¬ OpenWins (fun y => (a :: u₀) <:+ y ∧ T.mem y) (opt0Targets T S k τ₁ u₀ a) true (a :: u₀) :=
            fun hw => hwin ⟨a :: u₀, List.suffix_rfl, hv₀_suf, hw⟩
          have hQI := isQuasiI_maxQuasiI T S k τ₁ ha hnot_v0
          obtain ⟨b, Q_II, hτ1_eq, hb, hQII, hstay⟩ := play_maxQuasiI_is_opt1 T S k τ₁ hu₀_len ha hnot_v0
          have hτ2_eq : τ₂.play (.qI a (maxQuasiI T S k τ₂ u₀ a) :: u₀.map .plain) = .opt1 b Q_II := by
            rw [← hmax_eq, ← hagree_2k1 _ hQI, hτ1_eq]
          rw [hτ1_eq, hτ2_eq]
          dsimp only
          by_cases hlen1 : u.length = 2 * k + 1
          · rw [ite_eq_left hlen1, ite_eq_left hlen1]
          · rw [ite_eq_right hlen1, ite_eq_right hlen1]
            by_cases hQIIu : Q_II u
            · rw [dite_eq_left hQIIu, dite_eq_left hQIIu]
              have hQIu : maxQuasiI T S k τ₁ u₀ a u :=
                ⟨hv₀_suf, hu, fun z hz1 hz2 hwz => hwin ⟨z, hz1, hz2, hwz⟩⟩
              have hu'_mem := unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
                (hQII.subset u hQIIu).1 hQIu hQIIu
              rw [← hmax_eq]
              exact congrArg UnravelMove.step (h _ hu'_mem (by simp [hle]) (by simp [hodd]))
            · rw [dite_eq_right hQIIu, dite_eq_right hQIIu]

theorem unravelLiftII_agree (τ' : StratII (unravelTree T S k)) (u' : List (UnravelMove A))
    (hu' : unravelMem T S k u') (hlt : u'.length < 2 * k) (hodd : u'.length % 2 = 1) :
    (unravelLiftII T S k τ').play (u'.map UnravelMove.step) = (τ'.play u').step := by
  have hlen : (u'.map UnravelMove.step).length < 2 * k := by simpa using hlt
  have hshort := (unravelMem_short_iff T S k (by omega)).mp hu'
  simp only [unravelLiftII, hlen, ↓reduceDIte]
  rw [← hshort.2]

/-- Realization lemma for `unravelLiftII`. -/
theorem unravelLiftII_realize (τ' : StratII (unravelTree T S k)) (x : Body T)
    (hx : ConsistentII (unravelLiftII T S k τ') x) :
    ∃ x' : Body (unravelTree T S k), ConsistentII τ' x' ∧ ∀ n, (x'.val n).step = x.val n := by
  set u₀ := takeRev (2 * k) x.val
  have hu₀_len : u₀.length = 2 * k := takeRev_length _ _
  have hu₀_mem : T.mem u₀ := x.property (2 * k)
  set a := x.val (2 * k)
  have hv₀_eq : takeRev (2 * k + 1) x.val = a :: u₀ := by simp [takeRev_succ, u₀, a]
  have ha : T.mem (a :: u₀) := by rw [← hv₀_eq]; exact x.property (2 * k + 1)
  set R : List A → Prop := fun y => (a :: u₀) <:+ y ∧ T.mem y
  set W := opt0Targets T S k τ' u₀ a
  by_cases hexV : ∃ n, 2 * k + 1 ≤ n ∧ OpenWins R W true (takeRev n x.val)
  · -- Subcase A: x enters V_win at least n₀, so g_reach forces x into W at some least m₀!
    set n₀ := Nat.find hexV
    have hn₀_spec := Nat.find_spec hexV
    have hn₀_ge : 2 * k + 1 ≤ n₀ := hn₀_spec.1
    have hn₀_win : OpenWins R W true (takeRev n₀ x.val) := hn₀_spec.2
    have hhit_W : ∃ m, 2 * k + 1 ≤ m ∧ W (takeRev m x.val) := by
      by_contra hnoW
      push Not at hnoW
      set z₀ := takeRev n₀ x.val
      have hz₀_len : z₀.length = n₀ := takeRev_length _ _
      have hcons_reach : ∀ n, z₀.length ≤ n → isTurnII (takeRev n x.val) = true →
          x.val n = (hn₀_win.exists_strategy T.nonempty_alpha.some).choose (takeRev n x.val) := by
        intro n hn htn
        have hodd : n % 2 = 1 := by simpa using isTurnII_eq_true.mp htn
        have hn_ge : 2 * k + 1 ≤ n := by omega
        have hc := hx n hodd
        have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
        have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 1 ≤ (takeRev n x.val).length :=
          ⟨x.property n, by simp; omega⟩
        have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ := suffixOfLen_takeRev (by omega) x.val
        have hmv_a : moveAt (takeRev n x.val) (2 * k) = some a := moveAt_takeRev n x.val (by omega)
        have hno_hit : ¬ ∃ w, w <:+ takeRev n x.val ∧ W w := by
          rintro ⟨w, hw_suf, hwW⟩
          have hge_w : 2 * k + 1 ≤ w.length := by have := hwW.1.length_le; simp [hu₀_len] at this; omega
          have := hnoW w.length hge_w
          rw [takeRev_eq_of_suffix hw_suf] at this
          exact this hwW
        have hwin_ex : ∃ z, (a :: u₀) <:+ z ∧ z <:+ takeRev n x.val ∧ OpenWins R W true z :=
          ⟨z₀, by rw [← hv₀_eq]; exact takeRev_suffix hn₀_ge x.val, takeRev_suffix (by omega) x.val, hn₀_win⟩
        have hss_eq : ∀ hp, shortestSuffix (fun y => (a :: u₀) <:+ y ∧ OpenWins R W true y) (takeRev n x.val) hp = z₀ := by
          intro hPex
          set P : List A → Prop := fun y => (a :: u₀) <:+ y ∧ OpenWins R W true y
          have h1 := shortestSuffix_suffix P (takeRev n x.val) hPex
          have h2 := shortestSuffix_prop P (takeRev n x.val) hPex
          have hle1 : (shortestSuffix P (takeRev n x.val) hPex).length ≤ n₀ := by
            have := shortestSuffix_length_le P (takeRev n x.val) hPex (takeRev_suffix (by omega) x.val)
              ⟨by rw [← hv₀_eq]; exact takeRev_suffix hn₀_ge x.val, hn₀_win⟩
            simpa [hz₀_len] using this
          have hge1 : 2 * k + 1 ≤ (shortestSuffix P (takeRev n x.val) hPex).length := by
            have := h2.1.length_le; simp [hu₀_len] at this; omega
          have hwin_ss : OpenWins R W true (takeRev (shortestSuffix P (takeRev n x.val) hPex).length x.val) := by
            rw [takeRev_eq_of_suffix h1]; exact h2.2
          have hle2 : n₀ ≤ (shortestSuffix P (takeRev n x.val) hPex).length :=
            Nat.find_min' hexV ⟨hge1, hwin_ss⟩
          exact eq_of_suffix_same_length h1 (takeRev_suffix (by omega) x.val)
            (by rw [hz₀_len]; exact le_antisymm hle1 hle2)
        dsimp only [unravelLiftII] at hc
        rw [dite_eq_right hlt1, dite_eq_left hmemn] at hc
        simp only [hsuf0, hmv_a] at hc
        rw [dite_eq_right hno_hit, dite_eq_left hwin_ex] at hc
        rw [hc]
        have hcho : ∀ (P₁ P₂ : (List A → A) → Prop), P₁ = P₂ →
            ∀ (h1 : ∃ g, P₁ g) (h2 : ∃ g, P₂ g),
            h1.choose (takeRev n x.val) = h2.choose (takeRev n x.val) := by
          rintro P _ rfl h1 h2; rfl
        apply hcho
        simp only [hsuf0]
        rw [hss_eq]
      obtain ⟨m, hm, hWm⟩ := (hn₀_win.exists_strategy T.nonempty_alpha.some).choose_spec.2
        x.val (fun m hm => ⟨by rw [← hv₀_eq]; exact takeRev_suffix (by omega) x.val, x.property m⟩)
        (by simp [z₀]) hcons_reach
      exact hnoW m (by omega) hWm
    -- Let m₀ be the LEAST m ≥ 2*k+1 with W (takeRev m x.val)!
    set m₀ := Nat.find hhit_W
    have hm₀_spec := Nat.find_spec hhit_W
    have hm₀_ge1 : 2 * k + 1 ≤ m₀ := hm₀_spec.1
    set w := takeRev m₀ x.val
    have hw_len : w.length = m₀ := takeRev_length _ _
    have hwW : W w := hm₀_spec.2
    set Q_I := hwW.2.2.choose
    have hQI : IsQuasiI T (a :: u₀) Q_I := hwW.2.2.choose_spec.1
    set b := hwW.2.2.choose_spec.2.choose
    have hτ_eq : τ'.play (.qI a Q_I :: u₀.map .plain) = .opt0 b w :=
      hwW.2.2.choose_spec.2.choose_spec
    have hv₀'_mem : unravelMem T S k (.qI a Q_I :: u₀.map .plain) := by
      refine ⟨unravelMem_map_plain T S k hu₀_mem (by omega), ?_⟩
      rw [stepLegal_eq (by simp [hu₀_len]), map_step_plain]
      exact ⟨a, Q_I, rfl, ha, hQI⟩
    have hplay0 := τ'.legal (.qI a Q_I :: u₀.map .plain) hv₀'_mem (by simp [hu₀_len])
    rw [hτ_eq] at hplay0
    have hst0 := (stepLegal_succ (by simp [hu₀_len])).mp hplay0.2
    rw [List.map_cons, UnravelMove.step, map_step_plain] at hst0
    rcases hst0 with ⟨b', w', hEq, hb, hbw, hQIw, hnotSw⟩ | ⟨_, _, hEq, _, _, _⟩
    · injection hEq with hb' hw'; subst hb'; subst hw'
      have hm₀_ge : 2 * k + 2 ≤ m₀ := by have := hbw.length_le; simp [hu₀_len, hw_len] at this; omega
      have hxb : x.val (2 * k + 1) = b := by
        have h1 : (x.val (2 * k + 1) :: a :: u₀) <:+ w := by
          rw [← hv₀_eq, ← takeRev_succ]; exact takeRev_suffix hm₀_ge x.val
        exact suffix_cons_unique h1 hbw
      have hw₀_eq : takeRev (2 * k + 2) x.val = b :: a :: u₀ := by rw [takeRev_succ, hv₀_eq, hxb]
      let x'val : ℕ → UnravelMove A := fun i =>
        if i = 2 * k then .qI a Q_I
        else if i = 2 * k + 1 then .opt0 b w
        else .plain (x.val i)
      have hx'step : ∀ n, (x'val n).step = x.val n := by
        intro n; simp only [x'val]
        split_ifs with h1 h2
        · subst h1; rfl
        · subst h2; exact hxb.symm
        · rfl
      have hx'mem : ∀ n, unravelMem T S k (takeRev n x'val) := by
        intro n
        rw [← liftWith2_takeRev]
        by_cases hle : n ≤ 2 * k
        · rw [liftWith2_short k _ _ (by simp; omega)]
          exact unravelMem_map_plain T S k (x.property n) (by simp; omega)
        · by_cases heq1 : n = 2 * k + 1
          · subst heq1
            rw [hv₀_eq]
            have hne_l1 : ¬ (u₀.length = 2 * k + 1) := by omega
            simp only [liftWith2, hu₀_len, ↓reduceIte]
            rw [liftWith2_short k _ _ (by omega)]
            exact hv₀'_mem
          · have hge2 : 2 * k + 2 ≤ n := by omega
            apply unravelMem_liftWith2_opt0 hu₀_mem hu₀_len ha hQI hb hbw hQIw hnotSw (x.property n)
              (by rw [← hw₀_eq]; exact takeRev_suffix hge2 x.val)
            intro r _ hr2 hr3
            rw [suffixOfLen_takeRev (by simpa using hr2) x.val]
            exact takeRev_suffix (by rw [hw_len] at hr3; exact hr3) x.val
      refine ⟨⟨x'val, hx'mem⟩, ?_, hx'step⟩
      intro n hodd
      rw [← liftWith2_takeRev]
      by_cases hlt : n < 2 * k
      · have hc := hx n hodd
        have hlt_len : (takeRev n x.val).length < 2 * k := by simp; omega
        simp only [unravelLiftII, hlt_len, ↓reduceDIte] at hc
        rw [liftWith2_short k _ _ (by simp; omega)]
        have hplay := τ'.legal ((takeRev n x.val).map .plain) (unravelMem_map_plain T S k (x.property n) (by simp; omega)) (by simp [hodd])
        have hst := hplay.2
        simp only [stepLegal, List.length_map, takeRev_length, hlt, ↓reduceIte] at hst
        rcases hst with ⟨c, hceq, _⟩
        have hne1 : n ≠ 2 * k := by omega
        have hne2 : n ≠ 2 * k + 1 := by omega
        simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]
      · by_cases heq1 : n = 2 * k + 1
        · subst heq1
          have hne_eq : ¬ (2 * k + 1 = 2 * k) := by omega
          simp only [x'val, hne_eq, ↓reduceIte, hv₀_eq, liftWith2, hu₀_len]
          rw [liftWith2_short k _ _ (by omega)]
          exact hτ_eq.symm
        · have hge2 : 2 * k + 2 ≤ n := by omega
          have hne1 : n ≠ 2 * k := by omega
          have hne2 : n ≠ 2 * k + 1 := by omega
          by_cases hlt_m0 : n < m₀
          · have hmem_n : (unravelTree T S k).mem (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val)) := by
              rw [liftWith2_takeRev]; exact hx'mem n
            have hplay := τ'.legal (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val)) hmem_n (by simp [hodd])
            have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt0 b w) (show 2 * k < (takeRev n x.val).length by simp; omega)
            have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt0 b w) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
            have hst := (stepLegal_ge_opt0 (by simp; omega) hmv1 hmv2).mp hplay.2
            have hmap_n : (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val)).map UnravelMove.step = takeRev n x.val := by
              apply liftWith2_map_step
              · intro _; rw [moveAt_takeRev n x.val (by omega)]; rfl
              · intro _; rw [moveAt_takeRev n x.val (by omega), hxb]; rfl
            rw [hmap_n] at hst
            rcases hst with ⟨c, hceq, _, hsuf_c⟩
            have hc_suf : (c :: takeRev n x.val) <:+ w := hsuf_c (by simp [hw_len]; omega)
            have hx_suf : (x.val n :: takeRev n x.val) <:+ w := by
              rw [← takeRev_succ]; exact takeRev_suffix (by omega) x.val
            have hceqx : x.val n = c := suffix_cons_unique hx_suf hc_suf
            simp only [x'val, hne1, hne2, ↓reduceIte, hceqx, hceq]
          · have hn_ge : m₀ ≤ n := by omega
            have hc := hx n hodd
            have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
            have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 1 ≤ (takeRev n x.val).length :=
              ⟨x.property n, by simp; omega⟩
            have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ := suffixOfLen_takeRev (by omega) x.val
            have hmv_a : moveAt (takeRev n x.val) (2 * k) = some a := moveAt_takeRev n x.val (by omega)
            have hhit_n : ∃ y, y <:+ takeRev n x.val ∧ W y := ⟨w, takeRev_suffix hn_ge x.val, hwW⟩
            have hss_eq : shortestSuffix W (takeRev n x.val) hhit_n = w := by
              have h1 := shortestSuffix_suffix W (takeRev n x.val) hhit_n
              have h2 := shortestSuffix_prop W (takeRev n x.val) hhit_n
              have hle1 : (shortestSuffix W (takeRev n x.val) hhit_n).length ≤ m₀ := by
                have := shortestSuffix_length_le W (takeRev n x.val) hhit_n (takeRev_suffix hn_ge x.val) hwW
                simpa [hw_len] using this
              have hge1 : 2 * k + 1 ≤ (shortestSuffix W (takeRev n x.val) hhit_n).length := by
                have := h2.1.length_le; simp [hu₀_len] at this; omega
              have hW_ss : W (takeRev (shortestSuffix W (takeRev n x.val) hhit_n).length x.val) := by
                rw [takeRev_eq_of_suffix h1]; exact h2
              have hle2 : m₀ ≤ (shortestSuffix W (takeRev n x.val) hhit_n).length :=
                Nat.find_min' hhit_W ⟨hge1, hW_ss⟩
              exact eq_of_suffix_same_length h1 (takeRev_suffix hn_ge x.val)
                (by rw [hw_len]; exact le_antisymm hle1 hle2)
            dsimp only [unravelLiftII] at hc
            rw [dite_eq_right hlt1, dite_eq_left hmemn] at hc
            simp only [hsuf0, hmv_a] at hc
            rw [dite_eq_left hhit_n] at hc
            have hstep_eq :
                (let y := shortestSuffix W (takeRev n x.val) hhit_n
                 have hyW : W y := shortestSuffix_prop W (takeRev n x.val) hhit_n
                 (τ'.play (liftWith2 k (.qI a hyW.2.2.choose) (.opt0 hyW.2.2.choose_spec.2.choose y) (takeRev n x.val))).step) =
                (τ'.play (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val))).step := by
              have htr : ∀ (y : List A) (hyW : W y), y = w →
                  (τ'.play (liftWith2 k (.qI a hyW.2.2.choose) (.opt0 hyW.2.2.choose_spec.2.choose y) (takeRev n x.val))).step =
                  (τ'.play (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val))).step := by
                rintro y hyW rfl; rfl
              exact htr _ (shortestSuffix_prop W (takeRev n x.val) hhit_n) hss_eq
            rw [hstep_eq] at hc
            have hmem_n : (unravelTree T S k).mem (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val)) := by
              rw [liftWith2_takeRev]; exact hx'mem n
            have hplay := τ'.legal (liftWith2 k (.qI a Q_I) (.opt0 b w) (takeRev n x.val)) hmem_n (by simp [hodd])
            have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt0 b w) (show 2 * k < (takeRev n x.val).length by simp; omega)
            have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt0 b w) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
            have hst := (stepLegal_ge_opt0 (by simp; omega) hmv1 hmv2).mp hplay.2
            rcases hst with ⟨c, hceq, _, _⟩
            simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]
    · cases hEq
  · -- Subcase B: ∀ n ≥ 2*k+1, ¬ OpenWins R W true (takeRev n x.val)! Lift via Option 1!
    push Not at hexV
    set Q_I := maxQuasiI T S k τ' u₀ a
    have hnot_v0 : ¬ OpenWins R W true (a :: u₀) := by rw [← hv₀_eq]; exact hexV (2 * k + 1) le_rfl
    have hQI := isQuasiI_maxQuasiI T S k τ' ha hnot_v0
    obtain ⟨b, Q_II, hτ_eq, hb, hQII, hstay⟩ := play_maxQuasiI_is_opt1 T S k τ' hu₀_len ha hnot_v0
    have hQI_all : ∀ n, 2 * k + 1 ≤ n → Q_I (takeRev n x.val) := by
      intro n hn
      refine ⟨by rw [← hv₀_eq]; exact takeRev_suffix hn x.val, x.property n, fun z hz1 hz2 => ?_⟩
      have hgez : 2 * k + 1 ≤ z.length := by have := hz1.length_le; simp [hu₀_len] at this; omega
      rw [← takeRev_eq_of_suffix hz2]
      exact hexV z.length hgez
    have hno_hit_all : ∀ n, 2 * k + 1 ≤ n → ¬ ∃ w, w <:+ takeRev n x.val ∧ W w := by
      rintro n _ ⟨w, hw_suf, hwW⟩
      have hgew : 2 * k + 1 ≤ w.length := by have := hwW.1.length_le; simp [hu₀_len] at this; omega
      have hnv := hexV w.length hgew
      rw [takeRev_eq_of_suffix hw_suf] at hnv
      exact hnv (OpenWins.here ⟨hwW.1, hwW.2.1⟩ hwW)
    have hno_win_all : ∀ n, 2 * k + 1 ≤ n → ¬ ∃ z, (a :: u₀) <:+ z ∧ z <:+ takeRev n x.val ∧ OpenWins R W true z := by
      rintro n _ ⟨z, hz1, hz2, hwz⟩
      have hgez : 2 * k + 1 ≤ z.length := by have := hz1.length_le; simp [hu₀_len] at this; omega
      have hnv := hexV z.length hgez
      rw [takeRev_eq_of_suffix hz2] at hnv
      exact hnv hwz
    have hxb : x.val (2 * k + 1) = b := by
      have hc := hx (2 * k + 1) (by omega)
      have hlt1 : ¬ (takeRev (2 * k + 1) x.val).length < 2 * k := by simp
      have hmem1 : T.mem (takeRev (2 * k + 1) x.val) ∧ 2 * k + 1 ≤ (takeRev (2 * k + 1) x.val).length :=
        ⟨x.property (2 * k + 1), by simp⟩
      have hsuf0 : suffixOfLen (takeRev (2 * k + 1) x.val) (2 * k) = u₀ := suffixOfLen_takeRev (by omega) x.val
      have hmv_a : moveAt (takeRev (2 * k + 1) x.val) (2 * k) = some a := moveAt_takeRev (2 * k + 1) x.val (by omega)
      dsimp only [unravelLiftII] at hc
      rw [dite_eq_right hlt1, dite_eq_left hmem1] at hc
      simp only [hsuf0, hmv_a] at hc
      rw [dite_eq_right (hno_hit_all (2 * k + 1) le_rfl), dite_eq_right (hno_win_all (2 * k + 1) le_rfl), hτ_eq] at hc
      simpa [takeRev_length] using hc
    have hw₀_eq : takeRev (2 * k + 2) x.val = b :: a :: u₀ := by rw [takeRev_succ, hv₀_eq, hxb]
    have hQII_all : ∀ n, 2 * k + 2 ≤ n → Q_II (takeRev n x.val) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le (show 2 * k + 2 ≤ n + 1 by omega) with hEq | hLt
        · rw [← hEq, hw₀_eq]; exact hQII.base
        · have hn_ge : 2 * k + 2 ≤ n := by omega
          have hQIIn := ih hn_ge
          rw [takeRev_succ]
          by_cases hev : n % 2 = 0
          · exact hQII.moveI (takeRev n x.val) (x.val n) hQIIn (by simpa using hev)
              (by rw [← takeRev_succ]; exact x.property (n + 1))
          · have hodd : n % 2 = 1 := by omega
            have hc := hx n hodd
            have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
            have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 1 ≤ (takeRev n x.val).length :=
              ⟨x.property n, by simp; omega⟩
            have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ := suffixOfLen_takeRev (by omega) x.val
            have hmv_a : moveAt (takeRev n x.val) (2 * k) = some a := moveAt_takeRev n x.val (by omega)
            have hne_len : ¬ (takeRev n x.val).length = 2 * k + 1 := by simp; omega
            dsimp only [unravelLiftII] at hc
            rw [dite_eq_right hlt1, dite_eq_left hmemn] at hc
            simp only [hsuf0, hmv_a] at hc
            rw [dite_eq_right (hno_hit_all n (by omega)), dite_eq_right (hno_win_all n (by omega)), hτ_eq] at hc
            dsimp only at hc
            rw [ite_eq_right hne_len, dite_eq_left hQIIn] at hc
            have hu'_mem := unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
              (by rw [← hw₀_eq]; exact takeRev_suffix hn_ge x.val) (hQI_all n (by omega)) hQIIn
            have hplay := τ'.legal _ hu'_mem (by simp [hodd])
            have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k < (takeRev n x.val).length by simp; omega)
            have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
            have hst := (stepLegal_ge_opt1 (by simp; omega) hmv1 hmv2).mp hplay.2
            have hmap_n : (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val)).map UnravelMove.step = takeRev n x.val := by
              apply liftWith2_map_step
              · intro _; rw [moveAt_takeRev n x.val (by omega)]; rfl
              · intro _; rw [moveAt_takeRev n x.val (by omega), hxb]; rfl
            rw [hmap_n] at hst
            rcases hst with ⟨c, hceq, _, hQIIc⟩
            rw [hc, hceq]; exact hQIIc
    let x'val : ℕ → UnravelMove A := fun i =>
      if i = 2 * k then .qI a Q_I
      else if i = 2 * k + 1 then .opt1 b Q_II
      else .plain (x.val i)
    have hx'step : ∀ n, (x'val n).step = x.val n := by
      intro n; simp only [x'val]
      split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; exact hxb.symm
      · rfl
    have hx'mem : ∀ n, unravelMem T S k (takeRev n x'val) := by
      intro n
      rw [← liftWith2_takeRev]
      by_cases hle : n ≤ 2 * k
      · rw [liftWith2_short k _ _ (by simp; omega)]
        exact unravelMem_map_plain T S k (x.property n) (by simp; omega)
      · by_cases heq1 : n = 2 * k + 1
        · subst heq1
          have hmem2 := unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
            (u := takeRev (2 * k + 2) x.val) (by rw [hw₀_eq]) (hQI_all (2 * k + 2) (by omega)) (hQII_all (2 * k + 2) le_rfl)
          have hstep2 : liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev (2 * k + 2) x.val) =
              .opt1 b Q_II :: liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev (2 * k + 1) x.val) := by
            simp [takeRev_succ, liftWith2]
          rw [hstep2] at hmem2
          exact hmem2.1
        · have hge2 : 2 * k + 2 ≤ n := by omega
          exact unravelMem_liftWith2_opt1 hu₀_mem hu₀_len ha hQI hb hQII hstay
            (by rw [← hw₀_eq]; exact takeRev_suffix hge2 x.val) (hQI_all n (by omega)) (hQII_all n hge2)
    refine ⟨⟨x'val, hx'mem⟩, ?_, hx'step⟩
    intro n hodd
    rw [← liftWith2_takeRev]
    by_cases hlt : n < 2 * k
    · have hc := hx n hodd
      have hlt_len : (takeRev n x.val).length < 2 * k := by simp; omega
      simp only [unravelLiftII, hlt_len, ↓reduceDIte] at hc
      rw [liftWith2_short k _ _ (by simp; omega)]
      have hplay := τ'.legal ((takeRev n x.val).map .plain) (unravelMem_map_plain T S k (x.property n) (by simp; omega)) (by simp [hodd])
      have hst := hplay.2
      simp only [stepLegal, List.length_map, takeRev_length, hlt, ↓reduceIte] at hst
      rcases hst with ⟨c, hceq, _⟩
      have hne1 : n ≠ 2 * k := by omega
      have hne2 : n ≠ 2 * k + 1 := by omega
      simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]
    · by_cases heq1 : n = 2 * k + 1
      · subst heq1
        have hne_eq : ¬ (2 * k + 1 = 2 * k) := by omega
        simp only [x'val, hne_eq, ↓reduceIte, hv₀_eq, liftWith2, hu₀_len]
        rw [liftWith2_short k _ _ (by omega)]
        exact hτ_eq.symm
      · have hge2 : 2 * k + 2 ≤ n := by omega
        have hne1 : n ≠ 2 * k := by omega
        have hne2 : n ≠ 2 * k + 1 := by omega
        have hc := hx n hodd
        have hlt1 : ¬ (takeRev n x.val).length < 2 * k := by simp; omega
        have hmemn : T.mem (takeRev n x.val) ∧ 2 * k + 1 ≤ (takeRev n x.val).length :=
          ⟨x.property n, by simp; omega⟩
        have hsuf0 : suffixOfLen (takeRev n x.val) (2 * k) = u₀ := suffixOfLen_takeRev (by omega) x.val
        have hmv_a : moveAt (takeRev n x.val) (2 * k) = some a := moveAt_takeRev n x.val (by omega)
        have hne_len : ¬ (takeRev n x.val).length = 2 * k + 1 := by simp; omega
        dsimp only [unravelLiftII] at hc
        rw [dite_eq_right hlt1, dite_eq_left hmemn] at hc
        simp only [hsuf0, hmv_a] at hc
        rw [dite_eq_right (hno_hit_all n (by omega)), dite_eq_right (hno_win_all n (by omega)), hτ_eq] at hc
        dsimp only at hc
        rw [ite_eq_right hne_len, dite_eq_left (hQII_all n hge2)] at hc
        have hmem_n : (unravelTree T S k).mem (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val)) := by
          rw [liftWith2_takeRev]; exact hx'mem n
        have hplay := τ'.legal (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val)) hmem_n (by simp [hodd])
        have hmv1 := moveAt_liftWith2_eq1 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k < (takeRev n x.val).length by simp; omega)
        have hmv2 := moveAt_liftWith2_eq2 k (.qI a Q_I) (.opt1 b Q_II) (show 2 * k + 1 < (takeRev n x.val).length by simp; omega)
        have hst := (stepLegal_ge_opt1 (by simp; omega) hmv1 hmv2).mp hplay.2
        rcases hst with ⟨c, hceq, _, _⟩
        change x.val n = (τ'.play (liftWith2 k (.qI a Q_I) (.opt1 b Q_II) (takeRev n x.val))).step at hc
        simp only [x'val, hne1, hne2, ↓reduceIte, hc, hceq, UnravelMove.step]

/-- The `k`-covering associated with Martin's Closed Unraveling Lemma. -/
def unravelCov : Covering k (unravelTree T S k) T where
  step := UnravelMove.step
  mem_map _ hu := unravelMem_map_mem T S k hu
  bij_inj u v hu hv h1 h2 hmap := by
    rw [(unravelMem_short_iff T S k h1).mp hu |>.2,
      (unravelMem_short_iff T S k h2).mp hv |>.2, hmap]
  bij_surj u hu hlen := ⟨u.map .plain, unravelMem_map_plain T S k hu hlen, map_step_plain u⟩
  liftI := unravelLiftI T S k
  liftII := unravelLiftII T S k
  causalI := unravelLiftI_causal T S k
  causalII := unravelLiftII_causal T S k
  agreeI_le := unravelLiftI_agree T S k
  agreeII_le := unravelLiftII_agree T S k
  realizeI := unravelLiftI_realize T S k
  realizeII := unravelLiftII_realize T S k

end UnravelCovering

/-! ## Unraveling and Martin's Borel Determinacy Theorem -/

/-- A `k`-unraveling of a payoff set `E ⊆ Body T`: a `k`-covering `T' → T` whose
preimage of `E` is clopen. Lives in `Type 1` while keeping the alphabet `A' : Type 0`. -/
structure Unraveling {A : Type} (T : PrunedTree A) (k : ℕ) (E : Set (Body T)) : Type 1 where
  A' : Type
  T' : PrunedTree A'
  cov : Covering k T' T
  clopen : @IsClopen (Body T') (bodyTop T') (cov.proj ⁻¹' E)

/-- Martin's Closed Unraveling Lemma (Kechris Lemma 20.6): every closed set has a `k`-unraveling. -/
theorem unravel_closed {A : Type} (T : PrunedTree A) (k : ℕ) {F : Set (Body T)}
    (hF : @IsClosed (Body T) (bodyTop T) F) : Nonempty (Unraveling T k F) := by
  obtain ⟨S, hS_closed, hS⟩ := (isClosed_iff_subtree T F).mp hF
  refine ⟨⟨UnravelMove A, unravelTree T S k, unravelCov T S k, ?_⟩⟩
  let : TopologicalSpace (UnravelMove A) := ⊥
  have : DiscreteTopology (UnravelMove A) := ⟨rfl⟩
  let : TopologicalSpace (Body (unravelTree T S k)) := bodyTop (unravelTree T S k)
  have heq : (unravelCov T S k).proj ⁻¹' F =
      (fun x' : Body (unravelTree T S k) => x'.val (2 * k + 1)) ⁻¹' {m | m.isOpt1 = true} := by
    ext x'
    simp only [mem_preimage, mem_ofPred_eq, hS]
    have hmem2 := x'.property (2 * k + 2)
    obtain ⟨a, Q_I, hmv1, _, hopt⟩ := unravelMem_moveAt_opt hmem2 (by simp)
    have hmv1_x : x'.val (2 * k) = .qI a Q_I := by
      rw [moveAt_takeRev (2 * k + 2) x'.val (by omega)] at hmv1
      injection hmv1
    rcases hopt with ⟨b, v, hmv2, hsuf_v, _, hnotSv⟩ | ⟨b, Q_II, hmv2, _, hstay⟩
    · have hmv2_x : x'.val (2 * k + 1) = .opt0 b v := by
        rw [moveAt_takeRev (2 * k + 2) x'.val (by omega)] at hmv2
        injection hmv2
      rw [hmv2_x]
      simp only [UnravelMove.isOpt1, Bool.false_eq_true, iff_false, not_forall]
      refine ⟨v.length, ?_⟩
      have hv_ge : 2 * k + 2 ≤ v.length := by
        have := hsuf_v.length_le
        rw [List.length_map, suffixOfLen_length (by simp)] at this
        exact this
      have hmv2_v : moveAt (takeRev v.length x'.val) (2 * k + 1) = some (.opt0 b v) := by
        rw [moveAt_takeRev v.length x'.val (by omega), hmv2_x]
      have hsuf_v' := unravelMem_opt0_suffix (x'.property v.length) hmv2_v (by simp; omega) (by simp)
      have heq_v : (takeRev v.length x'.val).map UnravelMove.step = v :=
        eq_of_suffix_same_length hsuf_v' List.suffix_rfl (by simp)
      have hproj_v : takeRev v.length ((unravelCov T S k).proj x').val = v := by
        change takeRev v.length (UnravelMove.step ∘ x'.val) = v
        rw [← takeRev_map]
        exact heq_v
      rwa [hproj_v]
    · have hmv2_x : x'.val (2 * k + 1) = .opt1 b Q_II := by
        rw [moveAt_takeRev (2 * k + 2) x'.val (by omega)] at hmv2
        injection hmv2
      rw [hmv2_x]
      simp only [UnravelMove.isOpt1, iff_true]
      have hS_ge : ∀ n, 2 * k + 2 ≤ n → S (takeRev n ((unravelCov T S k).proj x').val) := by
        intro n hn
        have hmv1_n : moveAt (takeRev n x'.val) (2 * k) = some (.qI a Q_I) := by
          rw [moveAt_takeRev n x'.val (by omega), hmv1_x]
        have hmv2_n : moveAt (takeRev n x'.val) (2 * k + 1) = some (.opt1 b Q_II) := by
          rw [moveAt_takeRev n x'.val (by omega), hmv2_x]
        have ⟨hQIn, hQIIn⟩ := unravelMem_opt1_mem (x'.property n) hmv1_n hmv2_n (by simp; omega)
        have hproj_n : takeRev n ((unravelCov T S k).proj x').val =
            (takeRev n x'.val).map UnravelMove.step := by
          change takeRev n (UnravelMove.step ∘ x'.val) = _; rw [← takeRev_map]
        rw [hproj_n]
        exact hstay _ hQIn hQIIn
      intro n
      by_cases hn : 2 * k + 2 ≤ n
      · exact hS_ge n hn
      · have hS2 := hS_ge (2 * k + 2) le_rfl
        have hsuf := takeRev_suffix (show n ≤ 2 * k + 2 by omega) ((unravelCov T S k).proj x').val
        obtain ⟨d, hd⟩ := hsuf
        rw [← hd] at hS2
        clear hd
        induction d with
        | nil => exact hS2
        | cons c d ih => exact ih (hS_closed c _ hS2)
  rw [heq]
  exact (isClopen_discrete _).preimage (continuous_body_eval (unravelTree T S k) (2 * k + 1))

/-- A subset `E ⊆ X` of a topological space is unravelable if every continuous pullback
to any pruned tree admits a `k`-unraveling for every `k`. -/
def Unravelable {X : Type} [TopologicalSpace X] (E : Set X) : Prop :=
  ∀ (A : Type) (T : PrunedTree A) (f : Body T → X),
    @Continuous (Body T) X (bodyTop T) _ f → ∀ k : ℕ, Nonempty (Unraveling T k (f ⁻¹' E))

theorem unravelable_of_isOpen {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    Unravelable U := by
  intro A T f hf k
  have hcl : @IsClosed (Body T) (bodyTop T) (f ⁻¹' U)ᶜ := by
    let : TopologicalSpace (Body T) := bodyTop T
    exact (hU.preimage hf).isClosed_compl
  obtain ⟨u⟩ := unravel_closed T k hcl
  refine ⟨⟨u.A', u.T', u.cov, ?_⟩⟩
  let : TopologicalSpace (Body u.T') := bodyTop u.T'
  have hcomp : u.cov.proj ⁻¹' (f ⁻¹' U) = (u.cov.proj ⁻¹' (f ⁻¹' U)ᶜ)ᶜ := by
    ext x; simp
  rw [hcomp]
  exact u.clopen.compl

theorem unravelable_empty {X : Type} [TopologicalSpace X] : Unravelable (∅ : Set X) :=
  unravelable_of_isOpen isOpen_empty

theorem unravelable_compl {X : Type} [TopologicalSpace X] {E : Set X} (hE : Unravelable E) :
    Unravelable Eᶜ := by
  intro A T f hf k
  obtain ⟨u⟩ := hE A T f hf k
  refine ⟨⟨u.A', u.T', u.cov, ?_⟩⟩
  let : TopologicalSpace (Body u.T') := bodyTop u.T'
  simpa [preimage_compl] using u.clopen.compl

/-- Helper stage for building the inverse-limit chain in `unravelable_iUnion`. -/
structure UnravelStage {A₀ : Type} (T₀ : PrunedTree A₀) (k : ℕ) : Type 1 where
  An : Type
  Tn : PrunedTree An
  toBase : Covering k Tn T₀

theorem unravelable_iUnion {X : Type} [TopologicalSpace X] {E : ℕ → Set X}
    (hE : ∀ n, Unravelable (E n)) : Unravelable (⋃ n, E n) := by
  intro A₀ T₀ f hf k
  -- Build a chain of stages recursively: at step n, unravel E n with covering parameter k + n!
  let stepUnrav : (n : ℕ) → (s : UnravelStage T₀ k) →
      Unraveling s.Tn (k + n) ((f ∘ s.toBase.proj) ⁻¹' E n) :=
    fun n s =>
      have hcont : @Continuous (Body s.Tn) X (bodyTop s.Tn) _ (f ∘ s.toBase.proj) := by
        let : TopologicalSpace (Body s.Tn) := bodyTop s.Tn
        let : TopologicalSpace (Body T₀) := bodyTop T₀
        exact hf.comp s.toBase.proj_continuous
      Classical.choice (hE n s.An s.Tn (f ∘ s.toBase.proj) hcont (k + n))
  let nextStage : (n : ℕ) → UnravelStage T₀ k → UnravelStage T₀ k :=
    fun n s =>
      let u := stepUnrav n s
      ⟨u.A', u.T', s.toBase.comp (u.cov.weaken (by omega))⟩
  let stage : ℕ → UnravelStage T₀ k :=
    Nat.rec ⟨A₀, T₀, Covering.id k T₀⟩ nextStage
  let A : ℕ → Type := fun n => (stage n).An
  let T : ∀ n, PrunedTree (A n) := fun n => (stage n).Tn
  let c : ∀ n, Covering (k + n) (T (n + 1)) (T n) :=
    fun n => (stepUnrav n (stage n)).cov
  -- Show (stage n).toBase.proj = (chainComp c 0 n _).proj by induction on n!
  have hproj_eq : ∀ n (x : Body (T n)),
      (stage n).toBase.proj x = (chainComp c 0 n (Nat.zero_le n)).proj x := by
    intro n
    induction n with
    | zero =>
      intro x; apply Subtype.ext; funext m
      change x.val m = (chainComp c 0 0 (Nat.zero_le 0)).step (x.val m)
      rw [chainComp_self c 0 le_rfl]; rfl
    | succ n ih =>
      intro x
      change (stage n).toBase.proj ((c n).proj x) = _
      rw [ih ((c n).proj x)]
      apply Subtype.ext; funext m
      change (chainComp c 0 n (Nat.zero_le n)).step ((c n).step (x.val m)) =
        (chainComp c 0 (n + 1) (Nat.zero_le (n + 1))).step (x.val m)
      exact (chainComp_step_succ c 0 n (Nat.zero_le n) (x.val m)).symm
  let cLim : Covering k (invTree c) T₀ := Covering.invLimit c
  -- In Body (invTree c), the preimage of ⋃ n, E n is OPEN (countable union of clopen sets)!
  have hopen : @IsOpen (Body (invTree c)) (bodyTop (invTree c)) (cLim.proj ⁻¹' (f ⁻¹' ⋃ n, E n)) := by
    let : TopologicalSpace (Body (invTree c)) := bodyTop (invTree c)
    rw [preimage_iUnion, preimage_iUnion]
    apply isOpen_iUnion
    intro n
    have heq_n : cLim.proj ⁻¹' (f ⁻¹' E n) =
        invProjAt c (n + 1) ⁻¹' ((stepUnrav n (stage n)).cov.proj ⁻¹' ((f ∘ (stage n).toBase.proj) ⁻¹' E n)) := by
      ext x'
      simp only [mem_preimage, Function.comp_apply]
      have h1 : cLim.proj x' = (chainComp c 0 (n + 1) (Nat.zero_le (n + 1))).proj (invProjAt c (n + 1) x') :=
        (invProjAt_comp_chain c (n + 1) x').symm
      have h2 : (stage (n + 1)).toBase.proj (invProjAt c (n + 1) x') =
          (stage n).toBase.proj ((stepUnrav n (stage n)).cov.proj (invProjAt c (n + 1) x')) := rfl
      rw [h1, ← hproj_eq (n + 1) (invProjAt c (n + 1) x'), h2]
    rw [heq_n]
    let : TopologicalSpace (Body (stepUnrav n (stage n)).T') := bodyTop (stepUnrav n (stage n)).T'
    exact (stepUnrav n (stage n)).clopen.isOpen.preimage (invProjAt_continuous c (n + 1))
  -- Unravel the complement of this open set on invTree c to make it clopen!
  have hcl : @IsClosed (Body (invTree c)) (bodyTop (invTree c)) (cLim.proj ⁻¹' (f ⁻¹' ⋃ n, E n))ᶜ := by
    let : TopologicalSpace (Body (invTree c)) := bodyTop (invTree c)
    exact hopen.isClosed_compl
  obtain ⟨uFin⟩ := unravel_closed (invTree c) k hcl
  refine ⟨⟨uFin.A', uFin.T', cLim.comp uFin.cov, ?_⟩⟩
  let : TopologicalSpace (Body uFin.T') := bodyTop uFin.T'
  have hcomp : (cLim.comp uFin.cov).proj ⁻¹' (f ⁻¹' ⋃ n, E n) =
      (uFin.cov.proj ⁻¹' (cLim.proj ⁻¹' (f ⁻¹' ⋃ n, E n))ᶜ)ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, not_not]
    rfl
  rw [hcomp]
  exact uFin.clopen.compl

/-- Every Borel set in any topological space `X` is unravelable! -/
theorem unravelable_of_borel {X : Type} [TopologicalSpace X] {E : Set X}
    (hE : @MeasurableSet X (borel X) E) : Unravelable E := by
  refine MeasurableSpace.generateFrom_induction (p := fun s _ => Unravelable s)
    {U : Set X | IsOpen U}
    (fun s hs _ => unravelable_of_isOpen hs)
    unravelable_empty
    (fun s _ hs => unravelable_compl hs)
    (fun f _ hf => unravelable_iUnion hf)
    E hE

/-- Martin's Borel Determinacy Theorem for any pruned tree `T` on any alphabet `A : Type 0`. -/
theorem borel_determined {A : Type} (T : PrunedTree A) {S : Set (Body T)}
    (hS : @MeasurableSet (Body T) (@borel (Body T) (bodyTop T)) S) : Determined T S := by
  let : TopologicalSpace (Body T) := bodyTop T
  have hunr : Unravelable S := unravelable_of_borel hS
  obtain ⟨u⟩ := hunr A T _root_.id continuous_id 0
  let : TopologicalSpace (Body u.T') := bodyTop u.T'
  exact u.cov.determined_of_preimage (closed_determined u.T' (u.cov.proj ⁻¹' S) u.clopen.isClosed)

/-- Full binary tree on `Bool`. -/
def fullBoolTree : PrunedTree Bool where
  mem _ := True
  root := trivial
  prefix_closed _ _ _ := trivial
  pruned _ _ := ⟨false, trivial⟩

/-- Martin's Borel Determinacy Theorem specialized to Cantor space `ℕ → Bool`
with Mathlib's standard Borel `MeasurableSpace`. -/
theorem borel_determined_cantor {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    (∃ σ : List Bool → Bool, ∀ x : ℕ → Bool,
      (∀ n, n % 2 = 0 → x n = σ (takeRev n x)) → x ∈ B) ∨
    (∃ τ : List Bool → Bool, ∀ x : ℕ → Bool,
      (∀ n, n % 2 = 1 → x n = τ (takeRev n x)) → x ∉ B) := by
  let : TopologicalSpace (Body fullBoolTree) := bodyTop fullBoolTree
  let : MeasurableSpace (Body fullBoolTree) := @borel _ (bodyTop fullBoolTree)
  have : BorelSpace (Body fullBoolTree) := ⟨rfl⟩
  have hcont : Continuous (Subtype.val : Body fullBoolTree → (ℕ → Bool)) := by
    refine continuous_pi fun n => ?_
    change @Continuous (Body fullBoolTree) Bool (bodyTop fullBoolTree) _ _
    rw [DiscreteTopology.eq_bot (α := Bool)]
    exact continuous_body_eval fullBoolTree n
  have hdet := borel_determined fullBoolTree (hcont.measurable hB)
  rcases hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · left
    exact ⟨σ.play, fun x hx => hσ ⟨x, fun _ => trivial⟩ hx⟩
  · right
    exact ⟨τ.play, fun x hx => hτ ⟨x, fun _ => trivial⟩ hx⟩

end TruthMines.Martin

