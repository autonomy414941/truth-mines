module

public import TruthMines.Results.PlanarHappyEndingProblem.HereditaryCyclicCompression

/-!
# Hereditary Convex Cycle and `Trie4` Dual-LP Verification Framework (`n = 11`)

This module provides the pure-kernel framework for verifying hereditary convex cycle and `4`-cap
block dual-LP certificates on both the balanced class `C_11` (`12,870` states in
`antitoneProfiles 8 8`) and the residual class `D_11` (`8,437` states in
`allowedResidualProfiles 11`), without `native_decide` or external axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

/-! ## 1. LSB-First Depth-4 16-ary Trie (`16^4 = 65,536` slots) -/

inductive Trie4 (α : Type) where
  | empty : Trie4 α
  | leaf : α → Trie4 α
  | node :
      Trie4 α → Trie4 α → Trie4 α → Trie4 α →
      Trie4 α → Trie4 α → Trie4 α → Trie4 α →
      Trie4 α → Trie4 α → Trie4 α → Trie4 α →
      Trie4 α → Trie4 α → Trie4 α → Trie4 α → Trie4 α

namespace Trie4

def getChild {α : Type} (i : ℕ) :
    Trie4 α → Trie4 α → Trie4 α → Trie4 α →
    Trie4 α → Trie4 α → Trie4 α → Trie4 α →
    Trie4 α → Trie4 α → Trie4 α → Trie4 α →
    Trie4 α → Trie4 α → Trie4 α → Trie4 α → Trie4 α
  | t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15 =>
    if Nat.ble i 7 then
      if Nat.ble i 3 then
        if Nat.ble i 1 then (if Nat.beq i 0 then t0 else t1)
        else (if Nat.beq i 2 then t2 else t3)
      else
        if Nat.ble i 5 then (if Nat.beq i 4 then t4 else t5)
        else (if Nat.beq i 6 then t6 else t7)
    else
      if Nat.ble i 11 then
        if Nat.ble i 9 then (if Nat.beq i 8 then t8 else t9)
        else (if Nat.beq i 10 then t10 else t11)
      else
        if Nat.ble i 13 then (if Nat.beq i 12 then t12 else t13)
        else (if Nat.beq i 14 then t14 else t15)

def setChild {α : Type} (i : ℕ) (v : Trie4 α) :
    Trie4 α → Trie4 α → Trie4 α → Trie4 α →
    Trie4 α → Trie4 α → Trie4 α → Trie4 α →
    Trie4 α → Trie4 α → Trie4 α → Trie4 α →
    Trie4 α → Trie4 α → Trie4 α → Trie4 α → Trie4 α
  | t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15 =>
    if Nat.ble i 7 then
      if Nat.ble i 3 then
        if Nat.ble i 1 then
          if Nat.beq i 0 then .node v t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
          else .node t0 v t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
        else
          if Nat.beq i 2 then .node t0 t1 v t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
          else .node t0 t1 t2 v t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
      else
        if Nat.ble i 5 then
          if Nat.beq i 4 then .node t0 t1 t2 t3 v t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
          else .node t0 t1 t2 t3 t4 v t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
        else
          if Nat.beq i 6 then .node t0 t1 t2 t3 t4 t5 v t7 t8 t9 t10 t11 t12 t13 t14 t15
          else .node t0 t1 t2 t3 t4 t5 t6 v t8 t9 t10 t11 t12 t13 t14 t15
    else
      if Nat.ble i 11 then
        if Nat.ble i 9 then
          if Nat.beq i 8 then .node t0 t1 t2 t3 t4 t5 t6 t7 v t9 t10 t11 t12 t13 t14 t15
          else .node t0 t1 t2 t3 t4 t5 t6 t7 t8 v t10 t11 t12 t13 t14 t15
        else
          if Nat.beq i 10 then .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 v t11 t12 t13 t14 t15
          else .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 v t12 t13 t14 t15
      else
        if Nat.ble i 13 then
          if Nat.beq i 12 then .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 v t13 t14 t15
          else .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 v t14 t15
        else
          if Nat.beq i 14 then .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 v t15
          else .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 v

def getAux {α : Type} (d : α) : ℕ → ℕ → Trie4 α → α
  | 0, _, .leaf v => v
  | 0, _, _ => d
  | s + 1, k, .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 =>
    getAux d s (k / 16) (getChild (k % 16) t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15)
  | _ + 1, _, _ => d

def get {α : Type} (d : α) (t : Trie4 α) (k : ℕ) : α :=
  getAux d 4 k t

def modifyAux {α : Type} (d : α) (f : α → α) : ℕ → ℕ → Trie4 α → Trie4 α
  | 0, _, .leaf v => .leaf (f v)
  | 0, _, _ => .leaf (f d)
  | s + 1, k, .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 =>
    let idx := k % 16
    let ch := getChild idx t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
    setChild idx (modifyAux d f s (k / 16) ch) t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  | s + 1, k, _ =>
    setChild (k % 16) (modifyAux d f s (k / 16) .empty)
      .empty .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty .empty .empty .empty .empty .empty

def modify {α : Type} (d : α) (t : Trie4 α) (k : ℕ) (f : α → α) : Trie4 α :=
  modifyAux d f 4 k t

private lemma getChild_empty {α : Type} (i : ℕ) :
    getChild i (.empty : Trie4 α) .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty .empty .empty .empty .empty .empty = .empty := by
  unfold getChild
  split_ifs <;> rfl

private lemma getAux_empty {α : Type} (d : α) : ∀ (s k : ℕ), getAux d s k .empty = d
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma getChild_setChild_same {α : Type} {i : ℕ} (hi : i < 16) (v : Trie4 α)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : Trie4 α) :
    (match setChild i v t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 with
    | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      getChild i c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    | _ => .empty) = v := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma getChild_setChild_diff {α : Type} {i j : ℕ} (hi : i < 16) (hj : j < 16)
    (hne : j ≠ i) (v : Trie4 α)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : Trie4 α) :
    (match setChild i v t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 with
    | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      getChild j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    | _ => .empty) = getChild j t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
  first | exact (hne rfl).elim | rfl

private lemma getAux_setChild {α : Type} (d : α) (s k : ℕ) {i : ℕ} (hi : i < 16) (v : Trie4 α)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : Trie4 α) :
    getAux d (s + 1) k (setChild i v t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15) =
    getAux d s (k / 16)
      (match setChild i v t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 with
      | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
        getChild (k % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      | _ => .empty) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma getAux_modifyAux_same {α : Type} (d : α) (f : α → α) :
    ∀ (s k : ℕ) (t : Trie4 α), getAux d s k (modifyAux d f s k t) = f (getAux d s k t)
  | 0, _, .leaf v => rfl
  | 0, _, .empty => rfl
  | 0, _, .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | s + 1, k, .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 => by
    unfold modifyAux
    rw [getAux_setChild d s k (Nat.mod_lt k (by omega)),
      getChild_setChild_same (Nat.mod_lt k (by omega))]
    exact getAux_modifyAux_same d f s (k / 16) _
  | s + 1, k, .empty => by
    unfold modifyAux
    rw [getAux_setChild d s k (Nat.mod_lt k (by omega)),
      getChild_setChild_same (Nat.mod_lt k (by omega))]
    rw [getAux_modifyAux_same d f s (k / 16) .empty, getAux_empty, getAux_empty]
  | s + 1, k, .leaf _ => by
    unfold modifyAux
    rw [getAux_setChild d s k (Nat.mod_lt k (by omega)),
      getChild_setChild_same (Nat.mod_lt k (by omega))]
    rw [getAux_modifyAux_same d f s (k / 16) .empty, getAux_empty]; rfl

lemma getAux_modifyAux_ne {α : Type} (d : α) (f : α → α) :
    ∀ (s k k' : ℕ) (t : Trie4 α), k < 16 ^ s → k' < 16 ^ s → k' ≠ k →
      getAux d s k' (modifyAux d f s k t) = getAux d s k' t
  | 0, k, k', _, hk, hk', hne => by simp at hk hk'; omega
  | s + 1, k, k', .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15, hk, hk', hne => by
    unfold modifyAux
    rw [getAux_setChild d s k' (Nat.mod_lt k (by omega))]
    by_cases hMod : k' % 16 = k % 16
    · have hDivNe : k' / 16 ≠ k / 16 := by omega
      have hDiv1 : k / 16 < 16 ^ s := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hk
      have hDiv2 : k' / 16 < 16 ^ s := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hk'
      rw [hMod, getChild_setChild_same (Nat.mod_lt k (by omega)),
        getAux_modifyAux_ne d f s (k / 16) (k' / 16) _ hDiv1 hDiv2 hDivNe]
      simp [getAux, hMod]
    · rw [getChild_setChild_diff (Nat.mod_lt k (by omega)) (Nat.mod_lt k' (by omega)) hMod]
      rfl
  | s + 1, k, k', .empty, hk, hk', hne => by
    unfold modifyAux
    rw [getAux_setChild d s k' (Nat.mod_lt k (by omega))]
    by_cases hMod : k' % 16 = k % 16
    · have hDivNe : k' / 16 ≠ k / 16 := by omega
      have hDiv1 : k / 16 < 16 ^ s := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hk
      have hDiv2 : k' / 16 < 16 ^ s := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hk'
      rw [hMod, getChild_setChild_same (Nat.mod_lt k (by omega)),
        getAux_modifyAux_ne d f s (k / 16) (k' / 16) .empty hDiv1 hDiv2 hDivNe,
        getAux_empty, getAux_empty]
    · rw [getChild_setChild_diff (Nat.mod_lt k (by omega)) (Nat.mod_lt k' (by omega)) hMod,
        getChild_empty, getAux_empty, getAux_empty]
  | s + 1, k, k', .leaf _, hk, hk', hne => by
    unfold modifyAux
    rw [getAux_setChild d s k' (Nat.mod_lt k (by omega))]
    by_cases hMod : k' % 16 = k % 16
    · have hDivNe : k' / 16 ≠ k / 16 := by omega
      have hDiv1 : k / 16 < 16 ^ s := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hk
      have hDiv2 : k' / 16 < 16 ^ s := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hk'
      rw [hMod, getChild_setChild_same (Nat.mod_lt k (by omega)),
        getAux_modifyAux_ne d f s (k / 16) (k' / 16) .empty hDiv1 hDiv2 hDivNe,
        getAux_empty]; rfl
    · rw [getChild_setChild_diff (Nat.mod_lt k (by omega)) (Nat.mod_lt k' (by omega)) hMod,
        getChild_empty, getAux_empty]; rfl

lemma get_modify {α : Type} (d : α) (t : Trie4 α) {k k' : ℕ} (hk : k < 65536) (hk' : k' < 65536)
    (f : α → α) :
    get d (modify d t k f) k' = if k' = k then f (get d t k') else get d t k' := by
  by_cases h : k' = k
  · subst h; simp [get, modify, getAux_modifyAux_same]
  · simp [get, modify, h, getAux_modifyAux_ne d f 4 k k' t (by omega) (by omega) h]

def ofListAux {α : Type} (d : α) : ℕ → List α → Trie4 α → Trie4 α
  | _, [], t => t
  | idx, x :: xs, t => ofListAux d (idx + 1) xs (modify d t idx (fun _ => x))

def ofList {α : Type} (d : α) (xs : List α) : Trie4 α :=
  ofListAux d 0 xs .empty

lemma get_ofListAux {α : Type} (d : α) :
    ∀ (idx : ℕ) (xs : List α) (t : Trie4 α) (k : ℕ),
      idx + xs.length ≤ 65536 → k < 65536 →
      get d (ofListAux d idx xs t) k =
        if h : idx ≤ k ∧ k < idx + xs.length then xs[k - idx] else get d t k
  | idx, [], t, k, _, _ => by simp [ofListAux]
  | idx, x :: xs, t, k, hLen, hk => by
    have hIdx : idx < 65536 := by simp at hLen; omega
    have hLen' : (idx + 1) + xs.length ≤ 65536 := by simp at hLen; omega
    rw [ofListAux, get_ofListAux d (idx + 1) xs _ k hLen' hk, get_modify d t hIdx hk]
    by_cases h1 : idx + 1 ≤ k ∧ k < idx + 1 + xs.length
    · have h2 : idx ≤ k ∧ k < idx + (x :: xs).length := by simp; omega
      have hNe : k ≠ idx := by omega
      simp only [h1, h2, hNe, ↓reduceIte]
      have hkIdx : k - idx = (k - (idx + 1)) + 1 := by omega
      simp [hkIdx]
    · by_cases hEq : k = idx
      · subst hEq
        have h2 : k ≤ k ∧ k < k + (x :: xs).length := by simp
        rw [dite_eq_right (fun h => (h1 h).elim)]
        simp
      · have h2 : ¬(idx ≤ k ∧ k < idx + (x :: xs).length) := by simp; omega
        rw [dite_eq_right (fun h => (h1 h).elim), ite_eq_right (fun h => (hEq h).elim),
          dite_eq_right (fun h => (h2 h).elim)]

lemma get_ofList {α : Type} (d : α) (xs : List α) (hLen : xs.length ≤ 65536)
    {k : ℕ} (hk : k < xs.length) :
    get d (ofList d xs) k = xs[k] := by
  rw [ofList, get_ofListAux d 0 xs .empty k (by simpa using hLen) (by omega)]
  simp [hk]

end Trie4

/-! ## 2. Antitone State Generation & Indexing -/

def genAntitoneAux : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | mx, H + 1 =>
    (List.range (mx + 1)).reverse.flatMap fun v =>
      (genAntitoneAux v H).map (v :: ·)

lemma mem_genAntitoneAux :
    ∀ (H mx : ℕ) (l : List ℕ), l.length = H →
      (∀ x ∈ l, x ≤ mx) → l.Pairwise (· ≥ ·) → l ∈ genAntitoneAux mx H
  | 0, _, [], _, _, _ => by simp [genAntitoneAux]
  | H + 1, mx, v :: vs, hLen, hLe, hPw => by
    simp only [genAntitoneAux, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    have hv : v ≤ mx := hLe v (by simp)
    refine ⟨v, by omega, vs, mem_genAntitoneAux H v vs (by simpa using hLen) ?_ hPw.tail, rfl⟩
    intro x hx
    exact (List.pairwise_cons.mp hPw).1 x hx

lemma nodup_genAntitoneAux : ∀ (H mx : ℕ), (genAntitoneAux mx H).Nodup
  | 0, _ => by simp [genAntitoneAux]
  | H + 1, mx => by
    simp only [genAntitoneAux]
    refine (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
    · intro v _
      exact (nodup_genAntitoneAux H v).map (List.cons_injective)
    · have hNd : (List.range (mx + 1)).reverse.Nodup := List.nodup_reverse.mpr List.nodup_range
      exact (List.nodup_iff_pairwise_ne.mp hNd).imp fun {a b} hab => by
        intro l ha hb
        rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨_, _, hEq⟩
        injection hEq with hHead _
        exact hab hHead.symm

def listOfProfile {W H : ℕ} (w : Fin H → Fin (W + 1)) : List ℕ :=
  (List.finRange H).map (fun r => (w r).1)

lemma listOfProfile_inj {W H : ℕ} : Function.Injective (@listOfProfile W H) := by
  intro w₁ w₂ hEq
  funext r
  apply Fin.ext
  have hAt := congrArg (fun l : List ℕ => l[r.1]!) hEq
  simpa [listOfProfile, r.2] using hAt

lemma listOfProfile_mem_genAntitoneAux {W H : ℕ} {w : Fin H → Fin (W + 1)}
    (hw : w ∈ antitoneProfiles W H) :
    listOfProfile w ∈ genAntitoneAux W H := by
  have hwAnti := (Finset.mem_filter.mp hw).2
  refine mem_genAntitoneAux H W (listOfProfile w) (by simp [listOfProfile]) ?_ ?_
  · intro x hx
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact Nat.lt_succ_iff.mp (w r).2
  · rw [listOfProfile, List.pairwise_map]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange]
    exact hwAnti ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (le_of_lt hij))

/-! ## 3. Hereditary Convex Cycle Verification (`PairStats` & `CheckTriple`) -/

structure HBox where
  valid : Bool
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
deriving DecidableEq

def hMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b

def hMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private lemma hMin_le_left (a b : ℕ) : hMin a b ≤ a := by
  unfold hMin; split_ifs with h
  · exact le_rfl
  · have : ¬(a ≤ b) := by rwa [Nat.ble_eq] at h
    omega

private lemma hMin_le_right (a b : ℕ) : hMin a b ≤ b := by
  unfold hMin; split_ifs with h
  · exact Nat.ble_eq.mp h
  · exact le_rfl

private lemma le_hMax_left (a b : ℕ) : a ≤ hMax a b := by
  unfold hMax; split_ifs with h
  · exact Nat.ble_eq.mp h
  · exact le_rfl

private lemma le_hMax_right (a b : ℕ) : b ≤ hMax a b := by
  unfold hMax; split_ifs with h
  · exact le_rfl
  · have : ¬(a ≤ b) := by rwa [Nat.ble_eq] at h
    omega

def hPairStatsAux : ℕ → List ℕ → List ℕ → HBox → HBox
  | _, [], _, d => d
  | _, _, [], d => d
  | r, u :: us, v :: vs, d =>
    let d' :=
      if Nat.ble (u + 1) v then
        let x1 := u + 1
        let x2 := v
        let y := r + 1
        if !d.valid then ⟨true, x1, x2, y, y⟩
        else ⟨true, hMin d.a1 x1, hMax d.a2 x2, hMin d.b1 y, hMax d.b2 y⟩
      else d
    hPairStatsAux (r + 1) us vs d'

def pairStats (u v : List ℕ) : HBox :=
  hPairStatsAux 0 u v ⟨false, 255, 0, 255, 0⟩

def checkOne (wantCup : Bool) (d1 d2 d3 : HBox) : Bool :=
  if !d1.valid || !d2.valid || !d3.valid then true
  else if wantCup then Nat.ble d2.a2 d1.a1
  else Nat.ble d2.b2 d1.b1

def checkTriple (ui uj uk : List ℕ) : Bool :=
  let ij0 := pairStats ui uj
  let ij1 := pairStats uj ui
  let ik0 := pairStats ui uk
  let ik1 := pairStats uk ui
  let jk0 := pairStats uj uk
  let jk1 := pairStats uk uj
  checkOne true ij0 jk0 ik0 &&
  checkOne true jk0 ik1 ij1 &&
  checkOne true ik1 ij0 jk1 &&
  checkOne false ik0 jk1 ij0 &&
  checkOne false jk1 ij1 ik1 &&
  checkOne false ij1 ik0 jk0

def hCheckTripleBi (ij ik jk : HBox × HBox) : Bool :=
  checkOne true ij.1 jk.1 ik.1 &&
  checkOne true jk.1 ik.2 ij.2 &&
  checkOne true ik.2 ij.1 jk.2 &&
  checkOne false ik.1 jk.2 ij.1 &&
  checkOne false jk.2 ij.2 ik.2 &&
  checkOne false ij.2 ik.1 jk.1

def hBuildPairRow (x : List ℕ) : List (List ℕ) → List (HBox × HBox)
  | [] => []
  | y :: ys => (pairStats x y, pairStats y x) :: hBuildPairRow x ys

def hBuildPairTri : List (List ℕ) → List (List (HBox × HBox))
  | [] => []
  | x :: xs => hBuildPairRow x xs :: hBuildPairTri xs

def hCheckAligned (ij : HBox × HBox) : List (HBox × HBox) → List (HBox × HBox) → Bool
  | ik :: iks, jk :: jks => hCheckTripleBi ij ik jk && hCheckAligned ij iks jks
  | _, _ => true

def hCheckRow : List (HBox × HBox) → List (List (HBox × HBox)) → Bool
  | ij :: ijs, rowJ :: rest => hCheckAligned ij ijs rowJ && hCheckRow ijs rest
  | _, _ => true

def hCheckTri : List (List (HBox × HBox)) → Bool
  | [] => true
  | row :: rest => hCheckRow row rest && hCheckTri rest

def checkPairsProfsSpec (x : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | y :: ys => (ys.all fun z => checkTriple x y z) && checkPairsProfsSpec x ys

def checkAllTriplesProfsSpec : List (List ℕ) → Bool
  | [] => true
  | x :: xs => checkPairsProfsSpec x xs && checkAllTriplesProfsSpec xs

private lemma hCheckAligned_eq (x y : List ℕ) :
    ∀ (zs : List (List ℕ)),
      hCheckAligned (pairStats x y, pairStats y x) (hBuildPairRow x zs) (hBuildPairRow y zs) =
        zs.all (fun z => checkTriple x y z)
  | [] => rfl
  | z :: zs => by
    simp only [hBuildPairRow, hCheckAligned, List.all_cons, hCheckAligned_eq x y zs]
    rfl

private lemma hCheckRow_eq (x : List ℕ) :
    ∀ (ys : List (List ℕ)),
      hCheckRow (hBuildPairRow x ys) (hBuildPairTri ys) = checkPairsProfsSpec x ys
  | [] => rfl
  | y :: ys => by
    simp only [hBuildPairRow, hBuildPairTri, hCheckRow, checkPairsProfsSpec,
      hCheckAligned_eq x y ys, hCheckRow_eq x ys]

private lemma hCheckTri_eq :
    ∀ (ps : List (List ℕ)), hCheckTri (hBuildPairTri ps) = checkAllTriplesProfsSpec ps
  | [] => rfl
  | x :: xs => by
    simp only [hBuildPairTri, hCheckTri, checkAllTriplesProfsSpec, hCheckRow_eq x xs,
      hCheckTri_eq xs]

def checkAllTriples (pt : Trie4 (List ℕ)) (xs : List ℕ) : Bool :=
  hCheckTri (hBuildPairTri (xs.map (pt.get [])))

def hNatMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else hNatMem x ys

private lemma hNatMem_iff (x : ℕ) : ∀ (ys : List ℕ), hNatMem x ys = true ↔ x ∈ ys
  | [] => by simp [hNatMem]
  | y :: ys => by
    unfold hNatMem
    cases hBeq : Nat.beq x y
    · have hxy : x ≠ y := fun h => by rw [Nat.beq_eq.mpr h] at hBeq; cases hBeq
      simp [hxy, hNatMem_iff x ys]
    · simp [Nat.beq_eq.mp hBeq]

def hNatNodup : List ℕ → Bool
  | [] => true
  | x :: xs => if hNatMem x xs then false else hNatNodup xs

private lemma hNatNodup_iff : ∀ (xs : List ℕ), hNatNodup xs = true ↔ xs.Nodup
  | [] => by simp [hNatNodup]
  | x :: xs => by
    unfold hNatNodup
    cases hMem : hNatMem x xs
    · have hxNotMem : x ∉ xs := fun h => by rw [(hNatMem_iff x xs).mpr h] at hMem; cases hMem
      simp [hxNotMem, hNatNodup_iff xs]
    · have hxMem : x ∈ xs := (hNatMem_iff x xs).mp hMem
      simp [hxMem]

def validCycleIds (N : ℕ) (pt : Trie4 (List ℕ)) (cyc : List ℕ) : Bool :=
  Nat.ble 11 cyc.length &&
  cyc.all (fun id => Nat.ble (id + 1) N) &&
  hNatNodup cyc &&
  checkAllTriples pt cyc

lemma validCycleIds_iff {N : ℕ} {pt : Trie4 (List ℕ)} {cyc : List ℕ} :
    validCycleIds N pt cyc = true ↔
      11 ≤ cyc.length ∧ (∀ id ∈ cyc, id < N) ∧ cyc.Nodup ∧ checkAllTriples pt cyc = true := by
  simp only [validCycleIds, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, hNatNodup_iff]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, fun id hid => by have := h2 id hid; omega, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, fun id hid => by have := h2 id hid; omega⟩, h3⟩, h4⟩⟩

private lemma hPairStatsAux_mono :
    ∀ (r : ℕ) (us vs : List ℕ) (d : HBox), d.valid = true →
      (hPairStatsAux r us vs d).valid = true ∧
      (hPairStatsAux r us vs d).a1 ≤ d.a1 ∧ d.a2 ≤ (hPairStatsAux r us vs d).a2 ∧
      (hPairStatsAux r us vs d).b1 ≤ d.b1 ∧ d.b2 ≤ (hPairStatsAux r us vs d).b2
  | _, [], _, d, hv => ⟨hv, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | _, _ :: _, [], d, hv => ⟨hv, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | r, u :: us, v :: vs, d, hv => by
    unfold hPairStatsAux
    cases hLt : Nat.ble (u + 1) v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hPairStatsAux_mono (r + 1) us vs d hv
    · simp only [↓reduceIte, hv, Bool.not_true, Bool.false_eq_true]
      have ih := hPairStatsAux_mono (r + 1) us vs
        ⟨true, hMin d.a1 (u + 1), hMax d.a2 v, hMin d.b1 (r + 1), hMax d.b2 (r + 1)⟩ rfl
      exact ⟨ih.1, le_trans ih.2.1 (hMin_le_left _ _), le_trans (le_hMax_left _ _) ih.2.2.1,
        le_trans ih.2.2.2.1 (hMin_le_left _ _), le_trans (le_hMax_left _ _) ih.2.2.2.2⟩

private lemma hPairStatsAux_mem :
    ∀ (r : ℕ) (us vs : List ℕ) (d : HBox) (k : ℕ) (hk : k < us.length) (hk2 : k < vs.length),
      us[k] < vs[k] →
      (hPairStatsAux r us vs d).valid = true ∧
      (hPairStatsAux r us vs d).a1 ≤ us[k] + 1 ∧
      vs[k] ≤ (hPairStatsAux r us vs d).a2 ∧
      (hPairStatsAux r us vs d).b1 ≤ r + k + 1 ∧
      r + k + 1 ≤ (hPairStatsAux r us vs d).b2
  | _, [], _, _, k, hk, _, _ => by simp at hk
  | _, _, [], _, k, _, hk2, _ => by simp at hk2
  | r, u :: us, v :: vs, d, 0, _, _, hLt => by
    simp only [List.getElem_cons_zero] at hLt ⊢
    unfold hPairStatsAux
    have hBle : Nat.ble (u + 1) v = true := Nat.ble_eq.mpr (by omega)
    simp only [hBle, ↓reduceIte]
    split_ifs with hv
    · exact hPairStatsAux_mono (r + 1) us vs ⟨true, u + 1, v, r + 1, r + 1⟩ rfl
    · have ih := hPairStatsAux_mono (r + 1) us vs
        ⟨true, hMin d.a1 (u + 1), hMax d.a2 v, hMin d.b1 (r + 1), hMax d.b2 (r + 1)⟩ rfl
      exact ⟨ih.1, le_trans ih.2.1 (hMin_le_right _ _), le_trans (le_hMax_right _ _) ih.2.2.1,
        le_trans ih.2.2.2.1 (hMin_le_right _ _), le_trans (le_hMax_right _ _) ih.2.2.2.2⟩
  | r, u :: us, v :: vs, d, k + 1, hk, hk2, hLt => by
    simp only [List.getElem_cons_succ] at hLt ⊢
    unfold hPairStatsAux
    let d' := if Nat.ble (u + 1) v then
      let x1 := u + 1; let x2 := v; let y := r + 1
      if !d.valid then ⟨true, x1, x2, y, y⟩
      else ⟨true, hMin d.a1 x1, hMax d.a2 x2, hMin d.b1 y, hMax d.b2 y⟩
      else d
    have ih := hPairStatsAux_mem (r + 1) us vs d' k (by simp at hk; omega) (by simp at hk2; omega) hLt
    exact ⟨ih.1, ih.2.1, ih.2.2.1, Nat.le_trans ih.2.2.2.1 (by omega), Nat.le_trans (by omega) ih.2.2.2.2⟩

lemma pairStats_mem {us vs : List ℕ} {k : ℕ} (hk : k < us.length) (hk2 : k < vs.length)
    (hLt : us[k] < vs[k]) :
    (pairStats us vs).valid = true ∧
    (pairStats us vs).a1 ≤ us[k] + 1 ∧
    vs[k] ≤ (pairStats us vs).a2 ∧
    (pairStats us vs).b1 ≤ k + 1 ∧
    k + 1 ≤ (pairStats us vs).b2 := by
  simpa [pairStats] using hPairStatsAux_mem 0 us vs ⟨false, 255, 0, 255, 0⟩ k hk hk2 hLt

private lemma checkPairsProfsSpec_sound (x : List ℕ) :
    ∀ (ys : List (List ℕ)), checkPairsProfsSpec x ys = true →
      ∀ {i j : ℕ} (hi : i < ys.length) (hj : j < ys.length), i < j →
        checkTriple x ys[i] ys[j] = true
  | [], _, i, _, hi, _, _ => by simp at hi
  | _ :: ys, h, 0, j + 1, _, hj, _ => by
    simp only [checkPairsProfsSpec, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1 _ (List.getElem_mem (by simp at hj; omega))
  | _ :: ys, h, i + 1, j + 1, hi, hj, _ => by
    simp only [checkPairsProfsSpec, Bool.and_eq_true] at h
    exact checkPairsProfsSpec_sound x ys h.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

private lemma checkAllTriplesProfsSpec_sound :
    ∀ (ps : List (List ℕ)), checkAllTriplesProfsSpec ps = true →
      ∀ {i j k : ℕ} (hi : i < ps.length) (hj : j < ps.length) (hk : k < ps.length),
        i < j → j < k →
        checkTriple ps[i] ps[j] ps[k] = true
  | [], _, i, _, _, hi, _, _, _, _ => by simp at hi
  | p :: ps, h, 0, j + 1, k + 1, _, hj, hk, _, _ => by
    simp only [checkAllTriplesProfsSpec, Bool.and_eq_true] at h
    exact checkPairsProfsSpec_sound p ps h.1
      (by simp at hj; omega) (by simp at hk; omega) (by omega)
  | _ :: ps, h, i + 1, j + 1, k + 1, hi, hj, hk, _, _ => by
    simp only [checkAllTriplesProfsSpec, Bool.and_eq_true] at h
    exact checkAllTriplesProfsSpec_sound ps h.2
      (by simp at hi; omega) (by simp at hj; omega) (by simp at hk; omega) (by omega) (by omega)

lemma checkAllTriples_sound (pt : Trie4 (List ℕ)) (xs : List ℕ)
    (h : checkAllTriples pt xs = true)
    {i j k : ℕ} (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hij : i < j) (hjk : j < k) :
    checkTriple (pt.get [] xs[i]) (pt.get [] xs[j]) (pt.get [] xs[k]) = true := by
  have hSpec : checkAllTriplesProfsSpec (xs.map (pt.get [])) = true := by
    rwa [checkAllTriples, hCheckTri_eq] at h
  have hP := checkAllTriplesProfsSpec_sound (xs.map (pt.get [])) hSpec
    (by simpa using hi) (by simpa using hj) (by simpa using hk) hij hjk
  simpa using hP

/-! ## 4. General Profile-to-Convex-11-Gon Contradiction for Valid Cycles -/

private lemma pairStats_bounds_of_lt {N H : ℕ}
    (aLab bLab : Fin N → Fin N → ℕ)
    (hBds : ∀ {u v : Fin N}, u < v → 1 ≤ aLab u v ∧ 1 ≤ bLab u v ∧ bLab u v ≤ H)
    (prof : Fin N → List ℕ)
    (hProfLen : ∀ v : Fin N, (prof v).length = H)
    (hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab u v - 1]'(by have := (hBds huv).2; rw [hProfLen u]; omega) < aLab u v ∧
      aLab u v ≤ (prof v)[bLab u v - 1]'(by have := (hBds huv).2; rw [hProfLen v]; omega))
    {u v : Fin N} (huv : u < v) :
    (pairStats (prof u) (prof v)).valid = true ∧
    (pairStats (prof u) (prof v)).a1 ≤ aLab u v ∧
    aLab u v ≤ (pairStats (prof u) (prof v)).a2 ∧
    (pairStats (prof u) (prof v)).b1 ≤ bLab u v ∧
    bLab u v ≤ (pairStats (prof u) (prof v)).b2 := by
  have hb := (hBds huv).2
  have hr1 : bLab u v - 1 < (prof u).length := by rw [hProfLen u]; omega
  have hr2 : bLab u v - 1 < (prof v).length := by rw [hProfLen v]; omega
  have hStep := hStepDiff huv
  have hPS := pairStats_mem hr1 hr2 (by omega)
  refine ⟨hPS.1, by omega, by omega, by omega, by omega⟩

private lemma checkTriple_orient_pos {N H : ℕ} (cfg : OrderedPlanarConfig N)
    (aLab bLab : Fin N → Fin N → ℕ)
    (hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLab u v ∧ 1 ≤ bLab u v ∧ bLab u v ≤ H) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLab t u < aLab u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab t u < bLab u v))
    (prof : Fin N → List ℕ)
    (hProfLen : ∀ v : Fin N, (prof v).length = H)
    (hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) < aLab u v ∧
      aLab u v ≤ (prof v)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega))
    {x y z : Fin N} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hTri : checkTriple (prof x) (prof y) (prof z) = true) :
    0 < orient (cfg.pts x) (cfg.pts y) (cfg.pts z) := by
  simp only [checkTriple, Bool.and_eq_true] at hTri
  rcases hTri with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  rcases lt_or_gt_of_ne hxy with hxyLt | hyxLt <;>
  rcases lt_or_gt_of_ne hyz with hyzLt | hzyLt <;>
  rcases lt_or_gt_of_ne hxz with hxzLt | hzxLt
  · -- 1. x < y < z
    rcases cfg.cupTriple_or_capTriple hxyLt hyzLt with hCup | hCap
    · exact hCup.2.2
    · exfalso
      have hb1 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hxyLt
      have hb2 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hyzLt
      have hb3 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hxzLt
      simp only [checkOne, hb1.1, hb2.1, hb3.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Nat.ble_eq] at h1
      have hGrow := hProps.2.1 hCap
      omega
  · exfalso; exact lt_asymm (lt_trans hxyLt hyzLt) hzxLt
  · -- 2. x < z < y
    have hOr : orient (cfg.pts x) (cfg.pts y) (cfg.pts z) = -orient (cfg.pts x) (cfg.pts z) (cfg.pts y) := by
      unfold orient; ring
    rw [hOr]
    rcases cfg.cupTriple_or_capTriple hxzLt hzyLt with hCup | hCap
    · exfalso
      have hb1 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hxzLt
      have hb2 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hzyLt
      have hb3 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hxyLt
      simp only [checkOne, hb1.1, hb2.1, hb3.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Nat.ble_eq] at h4
      have hGrow := hProps.2.2 hCup
      omega
    · linarith [hCap.2.2]
  · -- 3. z < x < y
    have hOr : orient (cfg.pts x) (cfg.pts y) (cfg.pts z) = orient (cfg.pts z) (cfg.pts x) (cfg.pts y) := by
      unfold orient; ring
    rw [hOr]
    rcases cfg.cupTriple_or_capTriple hzxLt hxyLt with hCup | hCap
    · exact hCup.2.2
    · exfalso
      have hb1 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hzxLt
      have hb2 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hxyLt
      have hb3 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hzyLt
      simp only [checkOne, hb1.1, hb2.1, hb3.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Nat.ble_eq] at h3
      have hGrow := hProps.2.1 hCap
      omega
  · -- 4. y < x < z
    have hOr : orient (cfg.pts x) (cfg.pts y) (cfg.pts z) = -orient (cfg.pts y) (cfg.pts x) (cfg.pts z) := by
      unfold orient; ring
    rw [hOr]
    rcases cfg.cupTriple_or_capTriple hyxLt hxzLt with hCup | hCap
    · exfalso
      have hb1 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hyxLt
      have hb2 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hxzLt
      have hb3 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hyzLt
      simp only [checkOne, hb1.1, hb2.1, hb3.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Nat.ble_eq] at h6
      have hGrow := hProps.2.2 hCup
      omega
    · linarith [hCap.2.2]
  · -- 5. y < z < x
    have hOr : orient (cfg.pts x) (cfg.pts y) (cfg.pts z) = orient (cfg.pts y) (cfg.pts z) (cfg.pts x) := by
      unfold orient; ring
    rw [hOr]
    rcases cfg.cupTriple_or_capTriple hyzLt hzxLt with hCup | hCap
    · exact hCup.2.2
    · exfalso
      have hb1 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hyzLt
      have hb2 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hzxLt
      have hb3 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hyxLt
      simp only [checkOne, hb1.1, hb2.1, hb3.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Nat.ble_eq] at h2
      have hGrow := hProps.2.1 hCap
      omega
  · exfalso; exact lt_asymm (lt_trans hyxLt hxzLt) hzyLt
  · -- 6. z < y < x
    have hOr : orient (cfg.pts x) (cfg.pts y) (cfg.pts z) = -orient (cfg.pts z) (cfg.pts y) (cfg.pts x) := by
      unfold orient; ring
    rw [hOr]
    rcases cfg.cupTriple_or_capTriple hzyLt hyxLt with hCup | hCap
    · exfalso
      have hb1 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hzyLt
      have hb2 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hyxLt
      have hb3 := pairStats_bounds_of_lt aLab bLab hProps.1 prof hProfLen hStepDiff hzxLt
      simp only [checkOne, hb1.1, hb2.1, hb3.1, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Nat.ble_eq] at h5
      have hGrow := hProps.2.2 hCup
      omega
    · linarith [hCap.2.2]

theorem hereditary_cycle_occ_le_10 {N H : ℕ} (cfg : OrderedPlanarConfig N)
    (hAvoid : ∀ f : Fin 11 → Point,
      (∀ j : Fin 11, f j ∈ Finset.univ.image cfg.pts) →
      InConvexPosition (Finset.univ.image f) →
      (Finset.univ.image f).card = 11 → False)
    (aLab bLab : Fin N → Fin N → ℕ)
    (hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLab u v ∧ 1 ≤ bLab u v ∧ bLab u v ≤ H) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLab t u < aLab u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab t u < bLab u v))
    (prof : Fin N → List ℕ)
    (hProfLen : ∀ v : Fin N, (prof v).length = H)
    (hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) < aLab u v ∧
      aLab u v ≤ (prof v)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega))
    (S : ℕ) (pt : Trie4 (List ℕ))
    (hPtInj : ∀ {id₁ id₂ : ℕ}, id₁ < S → id₂ < S → pt.get [] id₁ = pt.get [] id₂ → id₁ = id₂)
    (cyc : List ℕ)
    (hValid : validCycleIds S pt cyc = true)
    (occ : Finset ℕ)
    (hOcc : ∀ id ∈ occ, ∃ v : Fin N, pt.get [] id = prof v) :
    (cyc.filter (· ∈ occ)).length ≤ 10 := by
  by_contra hGt
  have hLen11 : 11 ≤ (cyc.filter (· ∈ occ)).length := by omega
  let sub := (cyc.filter (· ∈ occ)).take 11
  have hSubLen : sub.length = 11 := List.length_take_of_le hLen11
  have hSubAll : ∀ id ∈ sub, id ∈ cyc ∧ id ∈ occ := by
    intro id hid
    have hMem := List.mem_filter.mp (List.mem_of_mem_take hid)
    exact ⟨hMem.1, by simpa using hMem.2⟩
  obtain ⟨_, hCycLtS, hCycNodup, hCheckAll⟩ := validCycleIds_iff.mp hValid
  have hSubNodup : sub.Nodup := (hCycNodup.filter _).take
  have hSubLtS : ∀ id ∈ sub, id < S := fun id hid => hCycLtS id (hSubAll id hid).1
  let u : Fin 11 → Fin N := fun i =>
    Classical.choose (hOcc sub[i.1] (hSubAll sub[i.1] (List.getElem_mem (by omega))).2)
  have huSpec (m : Fin 11) : pt.get [] sub[m.1] = prof (u m) :=
    Classical.choose_spec (hOcc sub[m.1] (hSubAll sub[m.1] (List.getElem_mem (by omega))).2)
  have hSubTriples : ∀ {i j k : Fin 11}, i < j → j < k →
      checkTriple (pt.get [] sub[i.1]) (pt.get [] sub[j.1]) (pt.get [] sub[k.1]) = true := by
    have hSublist : List.Sublist sub cyc := (List.take_sublist _ _).trans (List.filter_sublist)
    have hCheckSub : checkAllTriples pt sub = true := by
      rw [checkAllTriples, hCheckTri_eq] at hCheckAll ⊢
      have hPres : ∀ {p₁ p₂ : List (List ℕ)}, List.Sublist p₁ p₂ →
          checkAllTriplesProfsSpec p₂ = true → checkAllTriplesProfsSpec p₁ = true := by
        intro p₁ p₂ hSub h2
        induction hSub with
        | slnil => rfl
        | cons a _ ih =>
          simp only [checkAllTriplesProfsSpec, Bool.and_eq_true] at h2
          exact ih h2.2
        | cons_cons a h ih =>
          simp only [checkAllTriplesProfsSpec, Bool.and_eq_true] at h2 ⊢
          rcases h2 with ⟨hPairs, hRest⟩
          refine ⟨?_, ih hRest⟩
          clear ih hRest
          induction h with
          | slnil => simp [checkPairsProfsSpec]
          | cons b _ ih' =>
            simp only [checkPairsProfsSpec, Bool.and_eq_true] at hPairs
            exact ih' hPairs.2
          | cons_cons b h' ih' =>
            simp only [checkPairsProfsSpec, Bool.and_eq_true, List.all_eq_true] at hPairs ⊢
            exact ⟨fun z hz => hPairs.1 z (h'.subset hz), ih' hPairs.2⟩
      exact hPres (hSublist.map (pt.get [])) hCheckAll
    intro i j k hij hjk
    exact checkAllTriples_sound pt sub hCheckSub (by omega) (by omega) (by omega) hij hjk
  have hCCW : ∀ i j k : Fin 11, i < j → j < k →
      0 < orient (cfg.pts (u i)) (cfg.pts (u j)) (cfg.pts (u k)) := by
    intro i j k hij hjk
    have hTri := hSubTriples hij hjk
    have huEq (m : Fin 11) : pt.get [] sub[m.1] = prof (u m) := huSpec m
    rw [huEq i, huEq j, huEq k] at hTri
    have hNe {m₁ m₂ : Fin 11} (hm : m₁ ≠ m₂) : u m₁ ≠ u m₂ := by
      intro hEq
      have hProfEq : pt.get [] sub[m₁.1] = pt.get [] sub[m₂.1] := by
        rw [huEq m₁, huEq m₂, hEq]
      have hIdEq := hPtInj
        (hSubLtS _ (List.getElem_mem (by omega)))
        (hSubLtS _ (List.getElem_mem (by omega)))
        hProfEq
      have hIdxEq : m₁.1 = m₂.1 :=
        congrArg (Fin.val : Fin sub.length → ℕ)
          ((List.nodup_iff_injective_getElem.mp hSubNodup)
            (a₁ := ⟨m₁.1, by omega⟩) (a₂ := ⟨m₂.1, by omega⟩) hIdEq)
      exact hm (Fin.ext hIdxEq)
    exact checkTriple_orient_pos cfg aLab bLab hProps prof hProfLen hStepDiff
      (hNe (ne_of_lt hij)) (hNe (ne_of_lt hjk)) (hNe (ne_of_lt (lt_trans hij hjk))) hTri
  have ⟨hInjF, hConv⟩ := cyclic_ccw_inConvexPosition (by decide : 3 ≤ 11) (fun j => cfg.pts (u j)) hCCW
  exact hAvoid (fun j => cfg.pts (u j))
    (fun j => Finset.mem_image.mpr ⟨u j, Finset.mem_univ _, rfl⟩)
    hConv (by rw [Finset.card_image_of_injective _ hInjF, Finset.card_fin])

/-! ## 5. Dual-LP Load Accumulator & Block Threshold Verification -/

def addLoadIds (m : ℕ) (t : Trie4 ℕ) (ids : List ℕ) : Trie4 ℕ :=
  ids.foldl (fun acc id => acc.modify 0 id (· + m)) t

def accCycleLoads (cycles : List (ℕ × List ℕ)) (t : Trie4 ℕ) : Trie4 ℕ :=
  cycles.foldl (fun acc p => addLoadIds p.1 acc p.2) t

def allLeAux (M : ℕ) : ℕ → Trie4 ℕ → Bool
  | 0, .leaf v => Nat.ble v M
  | 0, _ => true
  | s + 1, .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 =>
    allLeAux M s t0 && allLeAux M s t1 && allLeAux M s t2 && allLeAux M s t3 &&
    allLeAux M s t4 && allLeAux M s t5 && allLeAux M s t6 && allLeAux M s t7 &&
    allLeAux M s t8 && allLeAux M s t9 && allLeAux M s t10 && allLeAux M s t11 &&
    allLeAux M s t12 && allLeAux M s t13 && allLeAux M s t14 && allLeAux M s t15
  | _ + 1, _ => true

lemma allLeAux_sound (M : ℕ) :
    ∀ (s k : ℕ) (t : Trie4 ℕ), allLeAux M s t = true → Trie4.getAux 0 s k t ≤ M
  | 0, _, .leaf v, h => by simpa [allLeAux, Trie4.getAux, Nat.ble_eq] using h
  | 0, _, .empty, _ => Nat.zero_le M
  | 0, _, .node .., _ => Nat.zero_le M
  | _ + 1, _, .empty, _ => Nat.zero_le M
  | _ + 1, _, .leaf _, _ => Nat.zero_le M
  | s + 1, k, .node t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15, h => by
    simp only [allLeAux, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    simp only [Trie4.getAux]
    apply allLeAux_sound M s (k / 16)
    have _hMod : k % 16 < 16 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 16 = 0 ∨ k % 16 = 1 ∨ k % 16 = 2 ∨ k % 16 = 3 ∨
      k % 16 = 4 ∨ k % 16 = 5 ∨ k % 16 = 6 ∨ k % 16 = 7 ∨
      k % 16 = 8 ∨ k % 16 = 9 ∨ k % 16 = 10 ∨ k % 16 = 11 ∨
      k % 16 = 12 ∨ k % 16 = 13 ∨ k % 16 = 14 ∨ k % 16 = 15) with
      hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq |
      hEq | hEq | hEq | hEq | hEq | hEq | hEq | hEq <;>
    simp [Trie4.getChild, hEq, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

def checkLoadsLe (M _S : ℕ) (t : Trie4 ℕ) : Bool :=
  allLeAux M 4 t

lemma checkLoadsLe_sound {M S : ℕ} {t : Trie4 ℕ} (h : checkLoadsLe M S t = true) (id : ℕ) :
    t.get 0 id ≤ M :=
  allLeAux_sound M 4 id t h

def listNatEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listNatEq as bs
  | _, _ => false

lemma listNatEq_iff : ∀ (a b : List ℕ), listNatEq a b = true ↔ a = b
  | [], [] => by simp [listNatEq]
  | [], _ :: _ => by simp [listNatEq]
  | _ :: _, [] => by simp [listNatEq]
  | a :: as, b :: bs => by
    simp [listNatEq, Bool.and_eq_true, Nat.beq_eq, listNatEq_iff as bs]

def checkTrieFast (pt : Trie4 (List ℕ)) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | idx, x :: xs => listNatEq (pt.get [] idx) x && checkTrieFast pt (idx + 1) xs

lemma checkTrieFast_sound (pt : Trie4 (List ℕ)) :
    ∀ (idx : ℕ) (xs : List (List ℕ)), checkTrieFast pt idx xs = true →
      ∀ (k : ℕ) (hk : k < xs.length), pt.get [] (idx + k) = xs[k]
  | _, [], _, _, hk => by simp at hk
  | idx, _ :: _, h, 0, _ => by
    simp only [checkTrieFast, Bool.and_eq_true, listNatEq_iff] at h
    simpa using h.1
  | idx, _ :: xs, h, k + 1, hk => by
    simp only [checkTrieFast, Bool.and_eq_true, listNatEq_iff] at h
    have ih := checkTrieFast_sound pt (idx + 1) xs h.2 k (by simp at hk; omega)
    have hAdd : idx + (k + 1) = (idx + 1) + k := by omega
    rw [hAdd, ih]
    simp

lemma get_empty_zero (k : ℕ) : Trie4.get 0 (Trie4.empty : Trie4 ℕ) k = 0 :=
  Trie4.getAux_empty 0 4 k

private lemma sum_addLoadIds {m S : ℕ} (hS : S ≤ 65536) (missing : Finset ℕ)
    (hMiss : missing ⊆ Finset.range S) (t : Trie4 ℕ) (ids : List ℕ)
    (hNodup : ids.Nodup) (hIdsLt : ∀ id ∈ ids, id < S) :
    ∑ id ∈ missing, (addLoadIds m t ids).get 0 id =
      (∑ id ∈ missing, t.get 0 id) + m * (ids.filter (· ∈ missing)).length := by
  have hPoint : ∀ id ∈ missing, (addLoadIds m t ids).get 0 id =
      t.get 0 id + (if id ∈ ids then m else 0) := by
    intro id hid
    have hidLt : id < 65536 := lt_of_lt_of_le (Finset.mem_range.mp (hMiss hid)) hS
    clear hid hMiss missing
    induction ids generalizing t with
    | nil => simp [addLoadIds]
    | cons a as ih =>
      simp only [addLoadIds, List.foldl_cons] at ih ⊢
      have hNodup' : as.Nodup := (List.nodup_cons.mp hNodup).2
      have haNot : a ∉ as := (List.nodup_cons.mp hNodup).1
      have hAsLt : ∀ x ∈ as, x < S := fun x hx => hIdsLt x (by simp [hx])
      have haLt : a < 65536 := lt_of_lt_of_le (hIdsLt a (by simp)) hS
      rw [ih (t.modify 0 a (· + m)) hNodup' hAsLt]
      rw [Trie4.get_modify 0 t haLt hidLt]
      by_cases hEq : a = id
      · subst hEq
        simp [haNot, Nat.add_comm]
      · have hNe : id ≠ a := Ne.symm hEq
        simp [hNe, List.mem_cons]
  rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib]
  congr 1
  have hFilterEq : (ids.filter (· ∈ missing)).toFinset = missing.filter (· ∈ ids) := by
    ext id
    simp [Finset.mem_filter, and_comm]
  have hCardLen : (ids.filter (· ∈ missing)).toFinset.card = (ids.filter (· ∈ missing)).length :=
    List.toFinset_card_of_nodup (hNodup.filter _)
  rw [← hCardLen, hFilterEq, ← Finset.sum_filter]
  simp [Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_accCycleLoads {S : ℕ} (hS : S ≤ 65536) (missing : Finset ℕ)
    (hMiss : missing ⊆ Finset.range S) (cycles : List (ℕ × List ℕ)) (t : Trie4 ℕ)
    (hNodup : ∀ p ∈ cycles, p.2.Nodup) (hIdsLt : ∀ p ∈ cycles, ∀ id ∈ p.2, id < S) :
    ∑ id ∈ missing, (accCycleLoads cycles t).get 0 id =
      (∑ id ∈ missing, t.get 0 id) +
      (cycles.map (fun p => p.1 * (p.2.filter (· ∈ missing)).length)).sum := by
  unfold accCycleLoads
  induction cycles generalizing t with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (addLoadIds p.1 t p.2) (fun q hq => hNodup q (by simp [hq]))
      (fun q hq => hIdsLt q (by simp [hq]))]
    rw [sum_addLoadIds hS missing hMiss t p.2 (hNodup p (by simp)) (hIdsLt p (by simp))]
    omega

private lemma filter_mem_add_not_mem_length (occ : Finset ℕ) :
    ∀ (l : List ℕ), (l.filter (· ∈ occ)).length + (l.filter (· ∉ occ)).length = l.length
  | [] => rfl
  | a :: as => by
    by_cases ha : a ∈ occ
    · rw [List.filter_cons_of_pos (by simpa using ha),
          List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.length_cons]
      have := filter_mem_add_not_mem_length occ as
      omega
    · rw [List.filter_cons_of_neg (by simpa using ha),
          List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.length_cons]
      have := filter_mem_add_not_mem_length occ as
      omega

lemma cycle_missing_ge {N H : ℕ} (cfg : OrderedPlanarConfig N)
    (hAvoid : ∀ f : Fin 11 → Point,
      (∀ j : Fin 11, f j ∈ Finset.univ.image cfg.pts) →
      InConvexPosition (Finset.univ.image f) →
      (Finset.univ.image f).card = 11 → False)
    (aLab bLab : Fin N → Fin N → ℕ)
    (hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLab u v ∧ 1 ≤ bLab u v ∧ bLab u v ≤ H) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLab t u < aLab u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab t u < bLab u v))
    (prof : Fin N → List ℕ)
    (hProfLen : ∀ v : Fin N, (prof v).length = H)
    (hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) < aLab u v ∧
      aLab u v ≤ (prof v)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega))
    (S : ℕ) (pt : Trie4 (List ℕ))
    (hPtInj : ∀ {id₁ id₂ : ℕ}, id₁ < S → id₂ < S → pt.get [] id₁ = pt.get [] id₂ → id₁ = id₂)
    (cyc : List ℕ)
    (hValid : validCycleIds S pt cyc = true)
    (occ : Finset ℕ)
    (hOcc : ∀ id ∈ occ, ∃ v : Fin N, pt.get [] id = prof v) :
    cyc.length - 10 ≤ (cyc.filter (· ∉ occ)).length := by
  have hLe10 := hereditary_cycle_occ_le_10 cfg hAvoid aLab bLab hProps prof hProfLen hStepDiff
    S pt hPtInj cyc hValid occ hOcc
  have hSplit := filter_mem_add_not_mem_length occ cyc
  omega

private lemma sum_map_le_sum_map {α : Type} {f g : α → ℕ} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (sum_map_le_sum_map xs (fun y hy => h y (by simp [hy])))

theorem dual_lp_cycles_bound {N H S M K : ℕ} (hS : S ≤ 65536) (hM : 0 < M)
    (cfg : OrderedPlanarConfig N)
    (hAvoid : ∀ f : Fin 11 → Point,
      (∀ j : Fin 11, f j ∈ Finset.univ.image cfg.pts) →
      InConvexPosition (Finset.univ.image f) →
      (Finset.univ.image f).card = 11 → False)
    (aLab bLab : Fin N → Fin N → ℕ)
    (hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLab u v ∧ 1 ≤ bLab u v ∧ bLab u v ≤ H) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLab t u < aLab u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab t u < bLab u v))
    (prof : Fin N → List ℕ)
    (hProfLen : ∀ v : Fin N, (prof v).length = H)
    (hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) < aLab u v ∧
      aLab u v ≤ (prof v)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega))
    (pt : Trie4 (List ℕ))
    (hPtInj : ∀ {id₁ id₂ : ℕ}, id₁ < S → id₂ < S → pt.get [] id₁ = pt.get [] id₂ → id₁ = id₂)
    (occ : Finset ℕ) (hOccSub : occ ⊆ Finset.range S)
    (hOcc : ∀ id ∈ occ, ∃ v : Fin N, pt.get [] id = prof v)
    (cycles : List (ℕ × List ℕ))
    (hCyclesValid : cycles.all (fun p => validCycleIds S pt p.2) = true)
    (hLoads : checkLoadsLe M S (accCycleLoads cycles Trie4.empty) = true)
    (hSavings : M * K ≤ (cycles.map (fun p => p.1 * (p.2.length - 10))).sum) :
    occ.card ≤ S - K := by
  let missing := Finset.range S \ occ
  have hMissSub : missing ⊆ Finset.range S := Finset.sdiff_subset
  have hValidOf : ∀ p ∈ cycles, validCycleIds S pt p.2 = true :=
    fun p hp => (List.all_eq_true.mp hCyclesValid) p hp
  have hNodup : ∀ p ∈ cycles, p.2.Nodup := fun p hp => (validCycleIds_iff.mp (hValidOf p hp)).2.2.1
  have hIdsLt : ∀ p ∈ cycles, ∀ id ∈ p.2, id < S := fun p hp => (validCycleIds_iff.mp (hValidOf p hp)).2.1
  have hSumEq := sum_accCycleLoads hS missing hMissSub cycles Trie4.empty hNodup hIdsLt
  have hEmptyZero : ∑ id ∈ missing, (Trie4.empty : Trie4 ℕ).get 0 id = 0 := by
    simp [get_empty_zero]
  rw [hEmptyZero, zero_add] at hSumEq
  have hUpper : ∑ id ∈ missing, (accCycleLoads cycles Trie4.empty).get 0 id ≤ M * missing.card := by
    calc ∑ id ∈ missing, (accCycleLoads cycles Trie4.empty).get 0 id
        ≤ ∑ _id ∈ missing, M := by
          refine Finset.sum_le_sum fun id _hid => checkLoadsLe_sound hLoads id
      _ = M * missing.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hLower : (cycles.map (fun p => p.1 * (p.2.length - 10))).sum ≤
      (cycles.map (fun p => p.1 * (p.2.filter (· ∈ missing)).length)).sum := by
    refine sum_map_le_sum_map cycles fun p hp => ?_
    refine Nat.mul_le_mul_left p.1 ?_
    have hGe := cycle_missing_ge cfg hAvoid aLab bLab hProps prof hProfLen hStepDiff
      S pt hPtInj p.2 (hValidOf p hp) occ hOcc
    have hFiltEq : p.2.filter (· ∈ missing) = p.2.filter (· ∉ occ) := by
      refine List.filter_congr fun id hid => ?_
      have hidLt : id < S := hIdsLt p hp id hid
      simp [missing, Finset.mem_sdiff, Finset.mem_range, hidLt]
    rw [hFiltEq]
    exact hGe
  have hKMiss : M * K ≤ M * missing.card := by
    calc M * K ≤ (cycles.map (fun p => p.1 * (p.2.length - 10))).sum := hSavings
      _ ≤ (cycles.map (fun p => p.1 * (p.2.filter (· ∈ missing)).length)).sum := hLower
      _ = ∑ id ∈ missing, (accCycleLoads cycles Trie4.empty).get 0 id := hSumEq.symm
      _ ≤ M * missing.card := hUpper
  have hMissGe : K ≤ missing.card := Nat.le_of_mul_le_mul_left hKMiss hM
  have hSplit : occ.card + missing.card = S := by
    have h := Finset.card_sdiff_add_card_inter (Finset.range S) occ
    have hInter : Finset.range S ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    rw [hInter, Finset.card_range] at h
    dsimp [missing]
    omega
  omega

/-! ## 6. `4`-Cap Block Support for Residual Class `D_11` -/

def validBlockRow11 (r : List ℕ) : Bool :=
  match r with
  | [a, b, c] => decide (a < b ∧ b < c ∧ c ≤ 7)
  | _ => false

def validBlockRows11 (rows : List (List ℕ)) : Bool :=
  (rows.length == 9) &&
  rows.all validBlockRow11 &&
  (match rows[8]? with
   | some [a, b, c] => decide (a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1)
   | _ => false) &&
  ((List.range 8).all fun i =>
    match rows[i]?, rows[i + 1]? with
    | some [a0, a1, a2], some [b0, b1, b2] =>
      decide (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 ∧ b1 ≤ a0 + 1 ∧ b2 ≤ a1 + 1)
    | _, _ => false)

private lemma validBlockRows11_row {rows : List (List ℕ)} (hV : validBlockRows11 rows = true)
    (i : ℕ) (hi : i < 9) :
    ∃ a b c, rows[i]? = some [a, b, c] ∧ a < b ∧ b < c ∧ c ≤ 7 := by
  simp only [validBlockRows11, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
  have hLen : rows.length = 9 := hV.1.1.1
  have hMem : rows[i] ∈ rows := List.getElem_mem (by omega)
  have hRow := hV.1.1.2 rows[i] hMem
  rcases hR : rows[i] with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
  · simp [validBlockRow11, hR] at hRow
  · simp [validBlockRow11, hR] at hRow
  · simp [validBlockRow11, hR] at hRow
  · simp only [validBlockRow11, hR, decide_eq_true_eq] at hRow
    exact ⟨a, b, c, by simp [List.getElem?_eq_getElem (by omega : i < rows.length), hR], hRow⟩
  · simp [validBlockRow11, hR] at hRow

private lemma validBlockRows11_step {rows : List (List ℕ)} (hV : validBlockRows11 rows = true)
    (i : ℕ) (hi : i < 8) :
    ∀ c < 3, (rows[i + 1]?.getD []).getD c 0 ≤ (rows[i]?.getD []).getD c 0 ∧
      (rows[i + 1]?.getD []).getD 1 0 ≤ (rows[i]?.getD []).getD 0 0 + 1 ∧
      (rows[i + 1]?.getD []).getD 2 0 ≤ (rows[i]?.getD []).getD 1 0 + 1 := by
  have hV' := hV
  simp only [validBlockRows11, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hV'
  have hStep := hV'.2 i hi
  rcases validBlockRows11_row hV i (by omega) with ⟨a0, a1, a2, ha, _⟩
  rcases validBlockRows11_row hV (i + 1) (by omega) with ⟨b0, b1, b2, hb, _⟩
  rw [ha, hb] at hStep
  simp only [decide_eq_true_eq] at hStep
  intro c hc
  rw [ha, hb]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> simp <;> omega

def toValidBlock11 (rows : List (List ℕ)) (hV : validBlockRows11 rows = true) :
    ValidBlockThresholdMap 11 where
  val r c := (rows[r.1]?.getD []).getD c.1 0
  strict_row r := by
    rcases validBlockRows11_row hV r.1 r.2 with ⟨a, b, c, hr, hab, hbc, hc7⟩
    simp [hr, hab, hbc, hc7]
  top_ne_one r c hr := by
    have hV' := hV
    simp only [validBlockRows11, Bool.and_eq_true, beq_iff_eq] at hV'
    have hr8 : r.1 = 8 := by simpa using hr
    rcases validBlockRows11_row hV 8 (by omega) with ⟨a, b, d, h8, _⟩
    have hTop := hV'.1.2
    rw [h8] at hTop
    simp only [decide_eq_true_eq] at hTop
    rw [hr8, h8]
    rcases (by omega : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2) with hc | hc | hc <;>
      simp [hc] <;> omega
  antitone_row r₁ r₂ c hr := by
    have hStep : ∀ k, r₁.1 ≤ k → k < 9 →
        (rows[k]?.getD []).getD c.1 0 ≤ (rows[r₁.1]?.getD []).getD c.1 0 := by
      intro k hk1 hk9
      induction k, hk1 using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have ihm := ih (by omega)
        have hs := (validBlockRows11_step hV m (by omega) c.1 c.2).1
        exact le_trans hs ihm
    exact hStep r₂.1 hr r₂.2
  cross_step r₁ r₂ hr := by
    have hAnti : ∀ k₁ k₂ c', k₁ ≤ k₂ → k₂ < 9 → c' < 3 →
        (rows[k₂]?.getD []).getD c' 0 ≤ (rows[k₁]?.getD []).getD c' 0 := by
      intro k₁ k₂ c' hk1 hk2 hc'
      induction k₂, hk1 using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        exact le_trans (validBlockRows11_step hV m (by omega) c' hc').1 (ih (by omega))
    have hAdj := validBlockRows11_step hV r₁.1 (by have := r₂.2; exact lt_of_lt_of_le hr (by omega)) 0 (by omega)
    have h1 := hAnti (r₁.1 + 1) r₂.1 1 hr r₂.2 (by omega)
    have h2 := hAnti (r₁.1 + 1) r₂.1 2 hr r₂.2 (by omega)
    exact ⟨le_trans h1 hAdj.2.1, le_trans h2 hAdj.2.2⟩

def applyBlockRows (rows : List (List ℕ)) (u : List ℕ) : List ℕ :=
  List.zipWith (fun row c => row.getD c 0) rows u

def genBlockProfiles11 (rows : List (List ℕ)) : List (List ℕ) :=
  (genAntitoneAux 2 9).map (applyBlockRows rows)

private lemma applyBlockRows_eq_listOfProfile {rows : List (List ℕ)}
    (hV : validBlockRows11 rows = true) {u : Fin 9 → Fin 3} :
    applyBlockRows rows (listOfProfile u) =
      listOfProfile (genBlockProfileMap (toValidBlock11 rows hV) u) := by
  have hLen : rows.length = 9 := by
    simp only [validBlockRows11, Bool.and_eq_true, beq_iff_eq] at hV
    exact hV.1.1.1
  refine List.ext_getElem (by simp [applyBlockRows, listOfProfile, hLen]) ?_
  intro i hi1 hi2
  have hi9 : i < 9 := by simpa [listOfProfile] using hi2
  simp [applyBlockRows, listOfProfile, genBlockProfileMap, toValidBlock11,
    List.getElem?_eq_getElem (by omega : i < rows.length)]

private lemma mem_of_mem_genAntitoneAux :
    ∀ {H mx : ℕ} {l : List ℕ}, l ∈ genAntitoneAux mx H →
      l.length = H ∧ ∀ x ∈ l, x ≤ mx
  | 0, _, l, hl => by
    simp only [genAntitoneAux, List.mem_singleton] at hl
    subst hl; simp
  | H + 1, mx, l, hl => by
    simp only [genAntitoneAux, List.mem_flatMap, List.mem_map, List.mem_reverse,
      List.mem_range] at hl
    rcases hl with ⟨v, hv, vs, hvs, rfl⟩
    have ih := mem_of_mem_genAntitoneAux hvs
    refine ⟨by simp [ih.1], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact le_trans (ih.2 x hx') (by omega)

private lemma nodup_genBlockProfiles11 {rows : List (List ℕ)}
    (hV : validBlockRows11 rows = true) :
    (genBlockProfiles11 rows).Nodup := by
  refine List.Nodup.map_on ?_ (nodup_genAntitoneAux 9 2)
  intro u₁ hu₁ u₂ hu₂ hEq
  have h1 := mem_of_mem_genAntitoneAux hu₁
  have h2 := mem_of_mem_genAntitoneAux hu₂
  let p₁ : Fin 9 → Fin 3 := fun r =>
    ⟨u₁[r.1]'(by rw [h1.1]; exact r.2),
      by have := h1.2 _ (List.getElem_mem (by rw [h1.1]; exact r.2)); omega⟩
  let p₂ : Fin 9 → Fin 3 := fun r =>
    ⟨u₂[r.1]'(by rw [h2.1]; exact r.2),
      by have := h2.2 _ (List.getElem_mem (by rw [h2.1]; exact r.2)); omega⟩
  have hp1 : listOfProfile p₁ = u₁ := List.ext_getElem (by simp [listOfProfile, h1.1]) (by intro i _ _; simp [listOfProfile, p₁])
  have hp2 : listOfProfile p₂ = u₂ := List.ext_getElem (by simp [listOfProfile, h2.1]) (by intro i _ _; simp [listOfProfile, p₂])
  rw [← hp1, ← hp2, applyBlockRows_eq_listOfProfile hV, applyBlockRows_eq_listOfProfile hV] at hEq
  have hInj := genBlockProfileMap_injective (toValidBlock11 rows hV) (listOfProfile_inj hEq)
  rw [← hp1, ← hp2, hInj]

def listListNatEq : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | a :: as, b :: bs => listNatEq a b && listListNatEq as bs
  | _, _ => false

private lemma listListNatEq_iff : ∀ (a b : List (List ℕ)), listListNatEq a b = true ↔ a = b
  | [], [] => by simp [listListNatEq]
  | [], _ :: _ => by simp [listListNatEq]
  | _ :: _, [] => by simp [listListNatEq]
  | a :: as, b :: bs => by
    simp [listListNatEq, Bool.and_eq_true, listNatEq_iff, listListNatEq_iff as bs]

def validBlockEntry11 (S : ℕ) (pt : Trie4 (List ℕ)) (b : ℕ × List (List ℕ) × List ℕ) : Bool :=
  validBlockRows11 b.2.1 && b.2.2.all (fun id => Nat.ble (id + 1) S) &&
    listListNatEq (b.2.2.map (pt.get [])) (genBlockProfiles11 b.2.1)

def accBlockLoads : List (ℕ × List (List ℕ) × List ℕ) → Trie4 ℕ → Trie4 ℕ
  | [], t => t
  | (m, _, ids) :: bs, t => accBlockLoads bs (addLoadIds m t ids)

lemma sum_accBlockLoads {S : ℕ} (hS : S ≤ 65536) (missing : Finset ℕ) (hMiss : missing ⊆ Finset.range S) :
    ∀ (blocks : List (ℕ × List (List ℕ) × List ℕ)) (t : Trie4 ℕ),
      (∀ b ∈ blocks, b.2.2.Nodup) →
      (∀ b ∈ blocks, ∀ id ∈ b.2.2, id < S) →
      ∑ id ∈ missing, (accBlockLoads blocks t).get 0 id =
        (∑ id ∈ missing, t.get 0 id) +
        (blocks.map (fun b => b.1 * (b.2.2.filter (· ∈ missing)).length)).sum
  | [], t, _, _ => by simp [accBlockLoads]
  | (m, rows, ids) :: bs, t, hNodup, hIds => by
    simp only [accBlockLoads, List.map_cons, List.sum_cons]
    have hRest := sum_accBlockLoads hS missing hMiss bs (addLoadIds m t ids)
      (fun b hb => hNodup b (by simp [hb]))
      (fun b hb id hid => hIds b (by simp [hb]) id hid)
    rw [hRest, sum_addLoadIds hS missing hMiss t ids
      (hNodup (m, rows, ids) (by simp)) (fun id hid => hIds (m, rows, ids) (by simp) id hid)]
    ring

private lemma card_le_of_inj_image {α : Type} (s : Finset α) (ids : List ℕ) (occ : Finset ℕ)
    (pt : Trie4 (List ℕ)) (f : α → List ℕ) (hf : Function.Injective f)
    (hInIds : ∀ w ∈ s, ∃ id ∈ ids, id ∉ occ ∧ pt.get [] id = f w) :
    s.card ≤ (ids.filter (· ∉ occ)).length := by
  classical
  let filt := (ids.filter (· ∉ occ)).toFinset
  have hCardLe : filt.card ≤ (ids.filter (· ∉ occ)).length := List.toFinset_card_le _
  let g : α → ℕ := fun w => if h : w ∈ s then (hInIds w h).choose else 0
  have hS : s.card ≤ filt.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro w hw
      have hw' : w ∈ s := hw
      have hg : g w = (hInIds w hw').choose := dite_eq_left hw'
      change g w ∈ filt
      rw [hg]
      have hSpec := (hInIds w hw').choose_spec
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hSpec.1, by simpa using hSpec.2.1⟩)
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hw₁' : w₁ ∈ s := hw₁
      have hw₂' : w₂ ∈ s := hw₂
      have hg₁ : g w₁ = (hInIds w₁ hw₁').choose := dite_eq_left hw₁'
      have hg₂ : g w₂ = (hInIds w₂ hw₂').choose := dite_eq_left hw₂'
      rw [hg₁, hg₂] at hEq
      have h1 := (hInIds w₁ hw₁').choose_spec.2.2
      have h2 := (hInIds w₂ hw₂').choose_spec.2.2
      rw [hEq] at h1
      exact hf (h1.symm.trans h2)
  omega

set_option linter.constructorNameAsVariable false in
private lemma block_missing_ge {N S : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction 11 cfg)
    (pt : Trie4 (List ℕ))
    (b : ℕ × List (List ℕ) × List ℕ)
    (hValid : validBlockEntry11 S pt b = true)
    (occ : Finset ℕ)
    (hOcc : ∀ id ∈ occ, ∃ v : Fin N, pt.get [] id = listOfProfile (residualProfile cfg (by omega) hAvoid v)) :
    9 ≤ (b.2.2.filter (· ∉ occ)).length := by
  rcases b with ⟨m, rows, ids⟩
  simp only [validBlockEntry11, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq,
    listListNatEq_iff] at hValid
  rcases hValid with ⟨⟨hV, _hIds⟩, hMap⟩
  let T := toValidBlock11 rows hV
  let prof := residualProfile cfg (by omega) hAvoid
  let missProf := (allowedResidualProfiles 11 \ Finset.univ.image prof) ∩ genBlockImage T
  have hMissGe : 9 ≤ missProf.card := by
    simpa [missProf] using missing_in_genBlock_ge (n := 11) (by omega) hAvoid T
  have hInIds : ∀ w ∈ missProf, ∃ id ∈ ids, id ∉ occ ∧ pt.get [] id = listOfProfile w := by
    intro w hw
    simp only [missProf, Finset.mem_inter, Finset.mem_sdiff] at hw
    rcases hw with ⟨⟨_, hwNotOcc⟩, hwIm⟩
    rcases Finset.mem_image.mp hwIm with ⟨u, hu, rfl⟩
    have hMemGen : listOfProfile u ∈ genAntitoneAux 2 (11 - 2) :=
      listOfProfile_mem_genAntitoneAux hu
    have hGenEq : genAntitoneAux 2 (11 - 2) = genAntitoneAux 2 9 :=
      congrArg (genAntitoneAux 2) (by decide)
    rw [hGenEq] at hMemGen
    have hMemProf : applyBlockRows rows (listOfProfile u) ∈ genBlockProfiles11 rows := by
      dsimp [genBlockProfiles11]
      exact List.mem_map.mpr ⟨listOfProfile u, hMemGen, rfl⟩
    rw [applyBlockRows_eq_listOfProfile hV] at hMemProf
    rw [← hMap] at hMemProf
    rcases List.mem_map.mp hMemProf with ⟨id, hidMem, hidEq⟩
    refine ⟨id, hidMem, ?_, hidEq⟩
    intro hidOcc
    rcases hOcc id hidOcc with ⟨v, hv⟩
    rw [hv] at hidEq
    exact hwNotOcc (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, listOfProfile_inj hidEq⟩)
  have hMissLe := card_le_of_inj_image missProf ids occ pt listOfProfile listOfProfile_inj hInIds
  dsimp only
  omega

theorem dual_lp_cycles_and_blocks_bound {N S M K : ℕ} (hS : S ≤ 65536) (hM : 0 < M)
    (cfg : OrderedPlanarConfig N)
    (hAvoid : AvoidsResidualJunction 11 cfg)
    (aLab bLab : Fin N → Fin N → ℕ)
    (hProps : (∀ {u v : Fin N}, u < v →
        1 ≤ aLab u v ∧ 1 ≤ bLab u v ∧ bLab u v ≤ 9) ∧
      (∀ {t u v : Fin N}, cfg.CapTriple t u v → aLab t u < aLab u v) ∧
      (∀ {t u v : Fin N}, cfg.CupTriple t u v → bLab t u < bLab u v))
    (prof : Fin N → List ℕ)
    (hProfEq : prof = fun v => listOfProfile (residualProfile cfg (by omega) hAvoid v))
    (hProfLen : ∀ v : Fin N, (prof v).length = 9)
    (hStepDiff : ∀ {u v : Fin N} (huv : u < v),
      (prof u)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen u]; omega) < aLab u v ∧
      aLab u v ≤ (prof v)[bLab u v - 1]'(by have := (hProps.1 huv).2; rw [hProfLen v]; omega))
    (pt : Trie4 (List ℕ))
    (hPtInj : ∀ {id₁ id₂ : ℕ}, id₁ < S → id₂ < S → pt.get [] id₁ = pt.get [] id₂ → id₁ = id₂)
    (occ : Finset ℕ) (hOccSub : occ ⊆ Finset.range S)
    (hOcc : ∀ id ∈ occ, ∃ v : Fin N, pt.get [] id = prof v)
    (cycles : List (ℕ × List ℕ))
    (blocks : List (ℕ × List (List ℕ) × List ℕ))
    (hCyclesValid : cycles.all (fun p => validCycleIds S pt p.2) = true)
    (hBlocksValid : blocks.all (validBlockEntry11 S pt) = true)
    (hLoads : checkLoadsLe M S (accBlockLoads blocks (accCycleLoads cycles Trie4.empty)) = true)
    (hSavings : M * K ≤ (cycles.map (fun p => p.1 * (p.2.length - 10))).sum +
      (blocks.map (fun b => b.1 * 9)).sum) :
    occ.card ≤ S - K := by
  let missing := Finset.range S \ occ
  have hMissSub : missing ⊆ Finset.range S := Finset.sdiff_subset
  have hCycValidOf : ∀ p ∈ cycles, validCycleIds S pt p.2 = true :=
    fun p hp => (List.all_eq_true.mp hCyclesValid) p hp
  have hCycNodup : ∀ p ∈ cycles, p.2.Nodup := fun p hp => (validCycleIds_iff.mp (hCycValidOf p hp)).2.2.1
  have hCycIdsLt : ∀ p ∈ cycles, ∀ id ∈ p.2, id < S := fun p hp => (validCycleIds_iff.mp (hCycValidOf p hp)).2.1
  have hBlkValidOf : ∀ b ∈ blocks, validBlockEntry11 S pt b = true :=
    fun b hb => (List.all_eq_true.mp hBlocksValid) b hb
  have hBlkNodup : ∀ b ∈ blocks, b.2.2.Nodup := fun b hb => by
    have hv := hBlkValidOf b hb
    simp only [validBlockEntry11, Bool.and_eq_true, listListNatEq_iff] at hv
    have hNd : (b.2.2.map (pt.get [])).Nodup := by
      rw [hv.2]
      exact nodup_genBlockProfiles11 hv.1.1
    exact List.Nodup.of_map _ hNd
  have hBlkIdsLt : ∀ b ∈ blocks, ∀ id ∈ b.2.2, id < S := fun b hb id hid => by
    have hv := hBlkValidOf b hb
    simp only [validBlockEntry11, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hv
    have := hv.1.2 id hid
    omega
  have hSumCyc := sum_accCycleLoads hS missing hMissSub cycles Trie4.empty hCycNodup hCycIdsLt
  have hEmptyZero : ∑ id ∈ missing, (Trie4.empty : Trie4 ℕ).get 0 id = 0 := by
    simp [get_empty_zero]
  rw [hEmptyZero, zero_add] at hSumCyc
  have hSumBlk := sum_accBlockLoads hS missing hMissSub blocks (accCycleLoads cycles Trie4.empty)
    hBlkNodup hBlkIdsLt
  rw [hSumCyc] at hSumBlk
  have hUpper : ∑ id ∈ missing,
      (accBlockLoads blocks (accCycleLoads cycles Trie4.empty)).get 0 id ≤ M * missing.card := by
    calc ∑ id ∈ missing, (accBlockLoads blocks (accCycleLoads cycles Trie4.empty)).get 0 id
        ≤ ∑ _id ∈ missing, M := by
          refine Finset.sum_le_sum fun id _hid => checkLoadsLe_sound hLoads id
      _ = M * missing.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hAvoid11 : ∀ f : Fin 11 → Point,
      (∀ j : Fin 11, f j ∈ Finset.univ.image cfg.pts) →
      InConvexPosition (Finset.univ.image f) →
      (Finset.univ.image f).card = 11 → False := by
    intro f hf hConv hCard
    exact hAvoid.2.1 ⟨Finset.univ.image f, by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      simpa [OrderedPlanarConfig.pointFinset] using hf j, hCard, hConv⟩
  have hOccRes : ∀ id ∈ occ, ∃ v : Fin N,
      pt.get [] id = listOfProfile (residualProfile cfg (by omega) hAvoid v) := by
    intro id hid
    rcases hOcc id hid with ⟨v, hv⟩
    exact ⟨v, by simpa [hProfEq] using hv⟩
  have hLowerCyc : (cycles.map (fun p => p.1 * (p.2.length - 10))).sum ≤
      (cycles.map (fun p => p.1 * (p.2.filter (· ∈ missing)).length)).sum := by
    refine sum_map_le_sum_map cycles fun p hp => ?_
    refine Nat.mul_le_mul_left p.1 ?_
    have hGe := cycle_missing_ge cfg hAvoid11 aLab bLab hProps prof hProfLen hStepDiff
      S pt hPtInj p.2 (hCycValidOf p hp) occ hOcc
    have hFiltEq : p.2.filter (· ∈ missing) = p.2.filter (· ∉ occ) := by
      refine List.filter_congr fun id hid => ?_
      have hidLt : id < S := hCycIdsLt p hp id hid
      simp [missing, Finset.mem_sdiff, Finset.mem_range, hidLt]
    rw [hFiltEq]
    exact hGe
  have hLowerBlk : (blocks.map (fun b => b.1 * 9)).sum ≤
      (blocks.map (fun b => b.1 * (b.2.2.filter (· ∈ missing)).length)).sum := by
    refine sum_map_le_sum_map blocks fun b hb => ?_
    refine Nat.mul_le_mul_left b.1 ?_
    have hGe := block_missing_ge hAvoid pt b (hBlkValidOf b hb) occ hOccRes
    have hFiltEq : b.2.2.filter (· ∈ missing) = b.2.2.filter (· ∉ occ) := by
      refine List.filter_congr fun id hid => ?_
      have hidLt : id < S := hBlkIdsLt b hb id hid
      simp [missing, Finset.mem_sdiff, Finset.mem_range, hidLt]
    rw [hFiltEq]
    exact hGe
  have hKMiss : M * K ≤ M * missing.card := by
    calc M * K ≤ (cycles.map (fun p => p.1 * (p.2.length - 10))).sum +
          (blocks.map (fun b => b.1 * 9)).sum := hSavings
      _ ≤ (cycles.map (fun p => p.1 * (p.2.filter (· ∈ missing)).length)).sum +
          (blocks.map (fun b => b.1 * (b.2.2.filter (· ∈ missing)).length)).sum :=
        Nat.add_le_add hLowerCyc hLowerBlk
      _ = ∑ id ∈ missing,
          (accBlockLoads blocks (accCycleLoads cycles Trie4.empty)).get 0 id := hSumBlk.symm
      _ ≤ M * missing.card := hUpper
  have hMissGe : K ≤ missing.card := Nat.le_of_mul_le_mul_left hKMiss hM
  have hSplit : occ.card + missing.card = S := by
    have h := Finset.card_sdiff_add_card_inter (Finset.range S) occ
    have hInter : Finset.range S ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    rw [hInter, Finset.card_range] at h
    dsimp [missing]
    omega
  omega

end TruthMines.Results.PlanarHappyEndingProblem
