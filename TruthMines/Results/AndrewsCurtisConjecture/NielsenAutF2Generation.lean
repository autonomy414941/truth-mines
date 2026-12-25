module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TruthMines.Results.AndrewsCurtisConjecture.BaumslagSolitarTransvections

/-!
# Nielsen's Rank-2 Free-Group Automorphism Generation Theorem (`NielsenAutF2 = ⊤`)

This module gives a self-contained, elementary reduced-word descent proof of **Nielsen's 1924
Rank-2 Automorphism Generation Theorem** (`Math. Ann.` 91, 169–209):

  `theorem nielsenAutF2_eq_top : NielsenAutF2 = ⊤`

Every automorphism `φ : MulAut (FreeGroup (Fin 2))` lies in the subgroup `NielsenAutF2` generated
by `{autSwap, autInvertX, autInvertY, autTransvectionX, autTransvectionY}` together with inner
automorphisms. Consequently, every `NielsenAutF2`-invariance theorem on balanced two-generator
presentations holds for **all** `φ : MulAut (FreeGroup (Fin 2))`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.AndrewsCurtisConjecture

/-! ### Section 1: Reduced Words, Common Prefixes, and Cancellation Decomposition -/

/-- Formal letter inversion `(i, b) ↦ (i, !b)`. -/
def invLet {α : Type*} (p : α × Bool) : α × Bool :=
  (p.1, !p.2)

@[simp]
lemma invLet_invLet {α : Type*} (p : α × Bool) : invLet (invLet p) = p := by
  rcases p with ⟨i, b⟩
  cases b <;> rfl

lemma invLet_ne_self {α : Type*} (p : α × Bool) : invLet p ≠ p := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [invLet]

lemma toWord_ne_nil_of_ne_one {α : Type*} [DecidableEq α] {x : FreeGroup α} (hx : x ≠ 1) :
    x.toWord ≠ [] :=
  fun h => hx (FreeGroup.toWord_eq_nil_iff.mp h)

lemma isReduced_pair_iff {α : Type*} (a b : α × Bool) :
    (a.1 = b.1 → a.2 = b.2) ↔ b ≠ invLet a := by
  rcases a with ⟨i, sa⟩
  rcases b with ⟨j, sb⟩
  cases sa <;> cases sb <;> simp [invLet]
  · exact ⟨fun h hji => h hji.symm, fun h hij => h hij.symm⟩
  · exact ⟨fun h hji => h hji.symm, fun h hij => h hij.symm⟩

lemma isReduced_nil {α : Type*} : FreeGroup.IsReduced ([] : List (α × Bool)) :=
  List.IsChain.nil

lemma isReduced_singleton {α : Type*} (a : α × Bool) :
    FreeGroup.IsReduced [a] :=
  List.IsChain.singleton a

lemma isReduced_cons_cons {α : Type*} {a b : α × Bool} {tl : List (α × Bool)} :
    FreeGroup.IsReduced (a :: b :: tl) ↔ b ≠ invLet a ∧ FreeGroup.IsReduced (b :: tl) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_cons_cons, isReduced_pair_iff]

lemma isReduced_tail {α : Type*} {L : List (α × Bool)} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced L.tail := by
  cases L with
  | nil => exact isReduced_nil
  | cons a tl =>
    cases tl with
    | nil => exact isReduced_nil
    | cons b tl' => exact (isReduced_cons_cons.mp h).2

lemma isReduced_drop {α : Type*} :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L → ∀ k : ℕ, FreeGroup.IsReduced (L.drop k)
  | _, h, 0 => h
  | L, h, k + 1 => by
    rw [← List.drop_tail]
    exact isReduced_drop (isReduced_tail h) k

lemma isReduced_take {α : Type*} :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L → ∀ k : ℕ, FreeGroup.IsReduced (L.take k)
  | _, _, 0 => isReduced_nil
  | [], _, _ + 1 => isReduced_nil
  | [a], _, _ + 1 => by simp [FreeGroup.IsReduced]
  | a :: b :: tl, h, k + 1 => by
    cases k with
    | zero => exact isReduced_singleton a
    | succ m =>
      rcases isReduced_cons_cons.mp h with ⟨hab, htl⟩
      change FreeGroup.IsReduced (a :: b :: tl.take m)
      exact isReduced_cons_cons.mpr ⟨hab, isReduced_take htl (m + 1)⟩

lemma isReduced_append_of_boundary {α : Type*} :
    ∀ {L₁ L₂ : List (α × Bool)},
      FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      (∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, b ≠ invLet a) →
      FreeGroup.IsReduced (L₁ ++ L₂)
  | [], _, _, h₂, _ => h₂
  | [a], [], _, _, _ => isReduced_singleton a
  | [a], b :: tl₂, _, h₂, hb =>
    isReduced_cons_cons.mpr ⟨hb a rfl b rfl, h₂⟩
  | a :: a' :: tl₁, L₂, h₁, h₂, hb => by
    rcases isReduced_cons_cons.mp h₁ with ⟨haa', htl₁⟩
    change FreeGroup.IsReduced (a :: (a' :: tl₁ ++ L₂))
    have hRec := isReduced_append_of_boundary htl₁ h₂ (by
      intro x hx y hy
      exact hb x (by simpa using hx) y hy)
    cases tl₁ <;> exact isReduced_cons_cons.mpr ⟨haa', hRec⟩

lemma reduce_cons_def {α : Type*} [DecidableEq α] (hd : α × Bool) (tl : List (α × Bool)) :
    FreeGroup.reduce (hd :: tl) =
      match FreeGroup.reduce tl with
      | [] => [hd]
      | hd2 :: tl2 => if hd.1 = hd2.1 ∧ hd.2 = !hd2.2 then tl2 else hd :: hd2 :: tl2 := by
  change (List.casesOn (motive := fun _ => List (α × Bool)) (FreeGroup.reduce tl) [hd]
    (fun hd2 tl2 => if hd.1 = hd2.1 ∧ hd.2 = !hd2.2 then tl2 else hd :: hd2 :: tl2)) = _
  cases FreeGroup.reduce tl <;> rfl

/-- Every `FreeGroup.reduce L` is at most as long as `L`. -/
lemma reduce_length_le {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool), (FreeGroup.reduce L).length ≤ L.length
  | [] => le_rfl
  | hd :: tl => by
    have ih := reduce_length_le tl
    rw [reduce_cons_def]
    generalize hr : FreeGroup.reduce tl = r at ih ⊢
    cases r with
    | nil => simp
    | cons hd2 tl2 =>
      dsimp only
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

lemma toWord_mk_length_le {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    (FreeGroup.mk L).toWord.length ≤ L.length := by
  rw [FreeGroup.toWord_mk]
  exact reduce_length_le L

/-- `FreeGroup.reduce` acts as the identity on every `FreeGroup.IsReduced` word. -/
lemma reduce_eq_of_isReduced {α : Type*} [DecidableEq α] :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L → FreeGroup.reduce L = L
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: tl, h => by
    rcases isReduced_cons_cons.mp h with ⟨hab, htl⟩
    rw [reduce_cons_def, reduce_eq_of_isReduced htl]
    dsimp only
    have hnot : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := by
      rintro ⟨h1, h2⟩
      apply hab
      rcases a with ⟨ia, sa⟩
      rcases b with ⟨ib, sb⟩
      dsimp only at h1 h2
      subst h1; cases sb <;> cases sa <;> simp at h2 <;> rfl
    simp [hnot]

lemma toWord_mk_of_isReduced {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : (FreeGroup.mk L).toWord = L := by
  rw [FreeGroup.toWord_mk, reduce_eq_of_isReduced h]

lemma invRev_cons {α : Type*} (a : α × Bool) (tl : List (α × Bool)) :
    FreeGroup.invRev (a :: tl) = FreeGroup.invRev tl ++ [invLet a] := by
  simp [FreeGroup.invRev, invLet]

/-- Longest common prefix of two lists. -/
def commonPrefix {β : Type*} [DecidableEq β] : List β → List β → List β
  | a :: as, b :: bs => if a = b then a :: commonPrefix as bs else []
  | _, _ => []

lemma commonPrefix_isPrefix_left {β : Type*} [DecidableEq β] :
    ∀ (L₁ L₂ : List β), commonPrefix L₁ L₂ <+: L₁
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix
  | a :: as, b :: bs => by
    dsimp only [commonPrefix]
    split_ifs with h
    · exact List.cons_prefix_cons.mpr ⟨rfl, commonPrefix_isPrefix_left as bs⟩
    · exact List.nil_prefix

lemma commonPrefix_isPrefix_right {β : Type*} [DecidableEq β] :
    ∀ (L₁ L₂ : List β), commonPrefix L₁ L₂ <+: L₂
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix
  | a :: as, b :: bs => by
    dsimp only [commonPrefix]
    split_ifs with h
    · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, commonPrefix_isPrefix_right as bs⟩
    · exact List.nil_prefix

lemma commonPrefix_length_le_left {β : Type*} [DecidableEq β] (L₁ L₂ : List β) :
    (commonPrefix L₁ L₂).length ≤ L₁.length :=
  (commonPrefix_isPrefix_left L₁ L₂).length_le

lemma commonPrefix_length_le_right {β : Type*} [DecidableEq β] (L₁ L₂ : List β) :
    (commonPrefix L₁ L₂).length ≤ L₂.length :=
  (commonPrefix_isPrefix_right L₁ L₂).length_le

lemma prefix_append_drop {β : Type*} {P L : List β} (h : P <+: L) :
    P ++ L.drop P.length = L := by
  rcases h with ⟨t, rfl⟩
  simp

lemma commonPrefix_drop_mismatch {β : Type*} [DecidableEq β] :
    ∀ (L₁ L₂ : List β) (a b : β),
      a ∈ (L₁.drop (commonPrefix L₁ L₂).length).head? →
      b ∈ (L₂.drop (commonPrefix L₁ L₂).length).head? →
      a ≠ b
  | [], _, _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, _, hb => by simp at hb
  | x :: xs, y :: ys, a, b, ha, hb => by
    dsimp only [commonPrefix] at ha hb
    split_ifs at ha hb with hxy
    · subst hxy
      exact commonPrefix_drop_mismatch xs ys a b ha hb
    · simp only [List.length_nil, List.drop_zero, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ha hb
      subst ha; subst hb
      exact hxy

lemma commonPrefix_eq_of_take_eq {β : Type*} [DecidableEq β] :
    ∀ (X Y Z : List β),
      Z.take ((commonPrefix X Y).length + 1) = Y.take ((commonPrefix X Y).length + 1) →
      commonPrefix X Z = commonPrefix X Y
  | [], _, _, _ => rfl
  | x :: _, [], Z, h => by
    dsimp only [commonPrefix, List.length_nil] at h ⊢
    cases Z with
    | nil => rfl
    | cons z zs => simp at h
  | x :: xs, y :: ys, Z, h => by
    by_cases hxy : x = y
    · subst hxy
      have hcp : commonPrefix (x :: xs) (x :: ys) = x :: commonPrefix xs ys := by
        simp [commonPrefix]
      rw [hcp] at h ⊢
      cases Z with
      | nil => simp at h
      | cons z zs =>
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at h
        rcases h with ⟨hz, htake⟩
        subst hz
        simp [commonPrefix, commonPrefix_eq_of_take_eq xs ys zs htake]
    · have hcp : commonPrefix (x :: xs) (y :: ys) = [] := by
        simp [commonPrefix, hxy]
      rw [hcp] at h ⊢
      cases Z with
      | nil => rfl
      | cons z zs =>
        simp only [List.length_nil, List.take_succ_cons, List.take_zero, List.cons.injEq] at h
        rcases h with ⟨hz, _⟩
        subst hz
        simp [commonPrefix, hxy]

lemma getLast?_invRev {α : Type*} :
    ∀ (R : List (α × Bool)), (FreeGroup.invRev R).getLast? = R.head?.map invLet
  | [] => rfl
  | a :: tl => by
    rw [invRev_cons, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

/-- Exact reduced-word formula for multiplying two `FreeGroup` elements from their reduced words. -/
theorem toWord_mul_of_isReduced {α : Type*} [DecidableEq α]
    {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂) :
    let P := commonPrefix (FreeGroup.invRev L₁) L₂
    (FreeGroup.mk L₁ * FreeGroup.mk L₂).toWord =
      L₁.take (L₁.length - P.length) ++ L₂.drop P.length := by
  intro P
  let R₁' := (FreeGroup.invRev L₁).drop P.length
  let L₁' := FreeGroup.invRev R₁'
  let L₂' := L₂.drop P.length
  have hP₁ : P ++ R₁' = FreeGroup.invRev L₁ :=
    prefix_append_drop (commonPrefix_isPrefix_left _ _)
  have hP₂ : P ++ L₂' = L₂ :=
    prefix_append_drop (commonPrefix_isPrefix_right _ _)
  have hL₁_split : L₁' ++ FreeGroup.invRev P = L₁ := by
    have h := congrArg FreeGroup.invRev hP₁
    rwa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
  have hL₁'_eq : L₁' = L₁.take (L₁.length - P.length) := by
    have hlen : L₁.length - P.length = L₁'.length := by
      have hl := congrArg List.length hL₁_split
      have hInvP_len : (FreeGroup.invRev P).length = P.length := FreeGroup.invRev_length
      rw [List.length_append, hInvP_len] at hl
      omega
    rw [hlen, ← hL₁_split, List.take_left]
  have hRed : FreeGroup.IsReduced (L₁' ++ L₂') := by
    refine isReduced_append_of_boundary ?_ (isReduced_drop h₂ P.length) ?_
    · rw [hL₁'_eq]; exact isReduced_take h₁ _
    · intro a ha b hb
      rw [getLast?_invRev] at ha
      rcases hhead : R₁'.head? with _ | r
      · simp [hhead] at ha
      · simp only [hhead, Option.map_some, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hne : r ≠ b :=
          commonPrefix_drop_mismatch (FreeGroup.invRev L₁) L₂ r b hhead hb
        intro hEq
        apply hne
        rw [hEq, invLet_invLet]
  have hMkEq : FreeGroup.mk L₁ * FreeGroup.mk L₂ = FreeGroup.mk (L₁' ++ L₂') := by
    rw [← hL₁_split, ← hP₂, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    have hInvP : FreeGroup.mk (FreeGroup.invRev P) = (FreeGroup.mk P)⁻¹ :=
      (FreeGroup.inv_mk).symm
    rw [hInvP]
    group
  rw [hMkEq, toWord_mk_of_isReduced hRed, hL₁'_eq]

lemma toWord_mul_length {α : Type*} [DecidableEq α] (x y : FreeGroup α) :
    let k := (commonPrefix (FreeGroup.invRev x.toWord) y.toWord).length
    (x * y).toWord.length = (x.toWord.length - k) + (y.toWord.length - k) := by
  intro k
  have h := toWord_mul_of_isReduced (FreeGroup.isReduced_toWord (x := x))
    (FreeGroup.isReduced_toWord (x := y))
  rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord] at h
  have hk₁ : k ≤ x.toWord.length := by
    simpa [k, FreeGroup.invRev_length] using
      commonPrefix_length_le_left (FreeGroup.invRev x.toWord) y.toWord
  have hk₂ : k ≤ y.toWord.length :=
    commonPrefix_length_le_right (FreeGroup.invRev x.toWord) y.toWord
  change (x * y).toWord =
    x.toWord.take (x.toWord.length - k) ++ y.toWord.drop k at h
  rw [h, List.length_append, List.length_take, List.length_drop]
  omega

/-! ### Section 2: Strict Self-Cancellation Bound and Triple-Cancellation Obstructions -/

/-- No non-empty reduced word equals its own formal inverse `invRev`. -/
lemma ne_invRev_of_isReduced {α : Type*} :
    ∀ (n : ℕ) {M : List (α × Bool)},
      M.length = n → M ≠ [] → FreeGroup.IsReduced M → M ≠ FreeGroup.invRev M
  | 0, M, hlen, hne, _ => absurd (List.length_eq_zero_iff.mp hlen) hne
  | 1, M, hlen, _, _ => by
    rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
    intro hEq
    change [a] = [invLet a] at hEq
    have ha : a = invLet a := List.singleton_inj.mp hEq
    exact invLet_ne_self a ha.symm
  | n + 2, M, hlen, _, hRed => by
    cases M with
    | nil => simp at hlen
    | cons a rest =>
      revert hlen hRed
      induction rest using List.reverseRecOn with
      | nil =>
        intro hlen; simp at hlen
      | append_singleton mid z _ =>
        intro hlen hRed hEq
        have hInv : FreeGroup.invRev (a :: (mid ++ [z])) =
            invLet z :: (FreeGroup.invRev mid ++ [invLet a]) := by
          rw [invRev_cons, FreeGroup.invRev_append]
          rfl
        rw [hInv] at hEq
        simp only [List.cons.injEq] at hEq
        rcases hEq with ⟨haz, htail⟩
        have hMid : mid = FreeGroup.invRev mid :=
          List.append_inj_left' htail (by simp)
        cases mid with
        | nil =>
          simp only [List.nil_append] at hRed
          rcases isReduced_cons_cons.mp hRed with ⟨hza, _⟩
          apply hza
          rw [haz, invLet_invLet]
        | cons m ms =>
          have hMidLen : (m :: ms).length = n := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
            omega
          have hMidRed : FreeGroup.IsReduced (m :: ms) := by
            have h1 : FreeGroup.IsReduced ((m :: ms) ++ [z]) := isReduced_tail hRed
            have h2 := isReduced_take h1 (m :: ms).length
            rwa [List.take_left] at h2
          exact ne_invRev_of_isReduced n hMidLen (by simp) hMidRed hMid

/-- No word `P ++ invRev P` with `P ≠ []` is reduced. -/
lemma not_isReduced_append_invRev {α : Type*} {P : List (α × Bool)} (hP : P ≠ []) :
    ¬ FreeGroup.IsReduced (P ++ FreeGroup.invRev P) := by
  induction P using List.reverseRecOn with
  | nil => exact absurd rfl hP
  | append_singleton Q x _ =>
    have hEq : (Q ++ [x]) ++ FreeGroup.invRev (Q ++ [x]) =
        Q ++ (x :: invLet x :: FreeGroup.invRev Q) := by
      rw [FreeGroup.invRev_append]
      change (Q ++ [x]) ++ ([invLet x] ++ FreeGroup.invRev Q) = _
      simp [List.append_assoc]
    rw [hEq]
    intro hRed
    have hDrop : FreeGroup.IsReduced (x :: invLet x :: FreeGroup.invRev Q) := by
      have hd := isReduced_drop hRed Q.length
      rwa [List.drop_left] at hd
    exact (isReduced_cons_cons.mp hDrop).1 rfl

/-- For every non-empty reduced word `B`, `2 * |commonPrefix (invRev B) B| < |B|`. -/
theorem two_mul_self_cancel_lt {α : Type*} [DecidableEq α]
    {B : List (α × Bool)} (hRed : FreeGroup.IsReduced B) (hNe : B ≠ []) :
    2 * (commonPrefix (FreeGroup.invRev B) B).length < B.length := by
  set P := commonPrefix (FreeGroup.invRev B) B
  by_contra hGe
  push Not at hGe
  have hP_ne : P ≠ [] := by
    intro hnil
    have hlen0 : P.length = 0 := by simp [hnil]
    have hB0 : B.length = 0 := by omega
    exact hNe (List.length_eq_zero_iff.mp hB0)
  have hP₁ : P ++ (FreeGroup.invRev B).drop P.length = FreeGroup.invRev B :=
    prefix_append_drop (commonPrefix_isPrefix_left _ _)
  have hP₂ : P ++ B.drop P.length = B :=
    prefix_append_drop (commonPrefix_isPrefix_right _ _)
  let B_pref := FreeGroup.invRev ((FreeGroup.invRev B).drop P.length)
  have hB_suff : B_pref ++ FreeGroup.invRev P = B := by
    have h := congrArg FreeGroup.invRev hP₁
    rwa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
  have hB_pref_len : B_pref.length + P.length = B.length := by
    have hl := congrArg List.length hB_suff
    have hInvP_len : (FreeGroup.invRev P).length = P.length := FreeGroup.invRev_length
    rwa [List.length_append, hInvP_len] at hl
  by_cases hEq : 2 * P.length = B.length
  · have hLenEq : B_pref.length = P.length := by omega
    have hPrefEq : B_pref = P := by
      have hBoth : B_pref ++ FreeGroup.invRev P = P ++ B.drop P.length :=
        hB_suff.trans hP₂.symm
      exact (List.append_inj hBoth hLenEq).1
    rw [hPrefEq] at hB_suff
    rw [← hB_suff] at hRed
    exact not_isReduced_append_invRev hP_ne hRed
  · have hGt : B_pref.length < P.length := by omega
    let M := P.drop B_pref.length
    have hB_in_P : B_pref <+: P := by
      have h1 : B_pref = B.take B_pref.length := by
        rw [← hB_suff, List.take_left]
      have h2 : B.take B_pref.length = P.take B_pref.length := by
        rw [← hP₂, List.take_append_of_le_length (Nat.le_of_lt hGt)]
      rw [h1, h2]
      exact List.take_prefix _ _
    have hP_split : B_pref ++ M = P := prefix_append_drop hB_in_P
    have hM_ne : M ≠ [] := by
      intro hnil
      have hl := congrArg List.length hP_split
      simp [hnil] at hl
      omega
    have hBoth : B_pref ++ (M ++ B.drop P.length) =
        B_pref ++ (FreeGroup.invRev M ++ FreeGroup.invRev B_pref) := by
      calc
        B_pref ++ (M ++ B.drop P.length) = (B_pref ++ M) ++ B.drop P.length := by
          rw [List.append_assoc]
        _ = B := by rw [hP_split, hP₂]
        _ = B_pref ++ FreeGroup.invRev P := hB_suff.symm
        _ = B_pref ++ (FreeGroup.invRev M ++ FreeGroup.invRev B_pref) := by
          rw [← hP_split, FreeGroup.invRev_append]
    have hTail : M ++ B.drop P.length = FreeGroup.invRev M ++ FreeGroup.invRev B_pref :=
      List.append_cancel_left hBoth
    have hM_inv : M = FreeGroup.invRev M :=
      (List.append_inj hTail (FreeGroup.invRev_length.symm)).1
    have hM_red : FreeGroup.IsReduced M := by
      have hP_red : FreeGroup.IsReduced P := by
        rw [← hP₂] at hRed
        have ht := isReduced_take hRed P.length
        rwa [List.take_left] at ht
      exact isReduced_drop hP_red B_pref.length
    exact ne_invRev_of_isReduced M.length rfl hM_ne hM_red hM_inv

/-- Half-cancellation on both sides of `b` by `a` and `a⁻¹` is impossible (`B = P₁ ++ invRev P₁`). -/
lemma impossible_half_cancel_inv {α : Type*} [DecidableEq α]
    (a b : FreeGroup α) (hb : b ≠ 1)
    (h1 : 2 * (commonPrefix (FreeGroup.invRev a.toWord) b.toWord).length = b.toWord.length)
    (h2 : 2 * (commonPrefix (FreeGroup.invRev b.toWord) (a⁻¹).toWord).length = b.toWord.length) :
    False := by
  rw [FreeGroup.toWord_inv] at h2
  set A := a.toWord
  set B := b.toWord
  set P₁ := commonPrefix (FreeGroup.invRev A) B
  set P₂ := commonPrefix (FreeGroup.invRev B) (FreeGroup.invRev A)
  have hB_ne : B ≠ [] := toWord_ne_nil_of_ne_one hb
  have hP₁_ne : P₁ ≠ [] := by
    intro hnil
    have h0 : P₁.length = 0 := by simp [hnil]
    have hB0 : B.length = 0 := by omega
    exact hB_ne (List.length_eq_zero_iff.mp hB0)
  have hPref1 : P₁ <+: FreeGroup.invRev A := commonPrefix_isPrefix_left _ _
  have hPref2 : P₂ <+: FreeGroup.invRev A := commonPrefix_isPrefix_right _ _
  have hLen12 : P₁.length = P₂.length := by omega
  have hEqP : P₁ = P₂ := by
    have ht1 : (FreeGroup.invRev A).take P₁.length = P₁ := by
      rcases hPref1 with ⟨t, h⟩; rw [← h, List.take_left]
    have ht2 : (FreeGroup.invRev A).take P₂.length = P₂ := by
      rcases hPref2 with ⟨t, h⟩; rw [← h, List.take_left]
    rw [← ht1, hLen12, ht2]
  have hB_left : P₁ ++ B.drop P₁.length = B :=
    prefix_append_drop (commonPrefix_isPrefix_right _ _)
  have hB_inv : P₂ ++ (FreeGroup.invRev B).drop P₂.length = FreeGroup.invRev B :=
    prefix_append_drop (commonPrefix_isPrefix_left _ _)
  let B_pref := FreeGroup.invRev ((FreeGroup.invRev B).drop P₂.length)
  have hB_right : B_pref ++ FreeGroup.invRev P₂ = B := by
    have h := congrArg FreeGroup.invRev hB_inv
    rwa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
  have hB_pref_len : B_pref.length = P₁.length := by
    have hl := congrArg List.length hB_right
    have hInvP2 : (FreeGroup.invRev P₂).length = P₂.length := FreeGroup.invRev_length
    rw [List.length_append, hInvP2] at hl
    omega
  have hBoth : B_pref ++ FreeGroup.invRev P₂ = P₁ ++ B.drop P₁.length :=
    hB_right.trans hB_left.symm
  have hBpEq : B_pref = P₁ := (List.append_inj hBoth hB_pref_len).1
  rw [hBpEq, ← hEqP] at hB_right
  have hRedB : FreeGroup.IsReduced B := FreeGroup.isReduced_toWord
  rw [← hB_right] at hRedB
  exact not_isReduced_append_invRev hP₁_ne hRedB

/-- Half-cancellation on both sides of `b` by the same element `a` yields a conjugate `p₂⁻¹` that
strictly reduces `|(p₂⁻¹ * (a * b) * p₂).toWord| + |(p₂⁻¹ * b * p₂).toWord|`. -/
lemma exists_conj_drop_of_half_cancel_same {α : Type*} [DecidableEq α]
    (a b : FreeGroup α) (hb : b ≠ 1)
    (h1 : 2 * (commonPrefix (FreeGroup.invRev a.toWord) b.toWord).length = b.toWord.length)
    (h2 : 2 * (commonPrefix (FreeGroup.invRev b.toWord) a.toWord).length = b.toWord.length)
    (hLe : b.toWord.length ≤ a.toWord.length) :
    ∃ c : FreeGroup α,
      (c * (a * b) * c⁻¹).toWord.length + (c * b * c⁻¹).toWord.length <
        a.toWord.length + b.toWord.length := by
  set A := a.toWord
  set B := b.toWord
  set P₁ := commonPrefix (FreeGroup.invRev A) B
  set P₂ := commonPrefix (FreeGroup.invRev B) A
  have hB_ne : B ≠ [] := toWord_ne_nil_of_ne_one hb
  have hk_pos : 0 < P₁.length := by
    by_contra hk0
    have h0 : P₁.length = 0 := by omega
    have hB0 : B.length = 0 := by omega
    exact hB_ne (List.length_eq_zero_iff.mp hB0)
  have hk₂ : P₂.length = P₁.length := by omega
  -- `B = P₁ ++ invRev P₂`
  have hB_left : P₁ ++ B.drop P₁.length = B :=
    prefix_append_drop (commonPrefix_isPrefix_right _ _)
  have hB_inv : P₂ ++ (FreeGroup.invRev B).drop P₂.length = FreeGroup.invRev B :=
    prefix_append_drop (commonPrefix_isPrefix_left _ _)
  let B_pref := FreeGroup.invRev ((FreeGroup.invRev B).drop P₂.length)
  have hB_right : B_pref ++ FreeGroup.invRev P₂ = B := by
    have h := congrArg FreeGroup.invRev hB_inv
    rwa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
  have hB_pref_len : B_pref.length = P₁.length := by
    have hl := congrArg List.length hB_right
    have hInvP2 : (FreeGroup.invRev P₂).length = P₂.length := FreeGroup.invRev_length
    rw [List.length_append, hInvP2] at hl
    omega
  have hBpEq : B_pref = P₁ :=
    (List.append_inj (hB_right.trans hB_left.symm) hB_pref_len).1
  rw [hBpEq] at hB_right
  -- `A = P₂ ++ M ++ invRev P₁`
  have hA_inv : P₁ ++ (FreeGroup.invRev A).drop P₁.length = FreeGroup.invRev A :=
    prefix_append_drop (commonPrefix_isPrefix_left _ _)
  let A₁ := FreeGroup.invRev ((FreeGroup.invRev A).drop P₁.length)
  have hA_suff : A₁ ++ FreeGroup.invRev P₁ = A := by
    have h := congrArg FreeGroup.invRev hA_inv
    rwa [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
  have hA₁_len : A₁.length + P₁.length = A.length := by
    have hl := congrArg List.length hA_suff
    have hInvP1 : (FreeGroup.invRev P₁).length = P₁.length := FreeGroup.invRev_length
    rwa [List.length_append, hInvP1] at hl
  have hk_le_A₁ : P₂.length ≤ A₁.length := by omega
  have hA_pref : P₂ ++ A.drop P₂.length = A :=
    prefix_append_drop (commonPrefix_isPrefix_right _ _)
  have hP₂_in_A₁ : P₂ <+: A₁ := by
    have h1 : P₂ = A.take P₂.length := by
      rw [← hA_pref, List.take_left]
    have h2 : A.take P₂.length = A₁.take P₂.length := by
      rw [← hA_suff, List.take_append_of_le_length hk_le_A₁]
    rw [h1, h2]
    exact List.take_prefix _ _
  let M := A₁.drop P₂.length
  have hA₁_split : P₂ ++ M = A₁ := prefix_append_drop hP₂_in_A₁
  have hA_full : P₂ ++ M ++ FreeGroup.invRev P₁ = A := by
    rw [hA₁_split, hA_suff]
  have hM_len : M.length + 2 * P₁.length = A.length := by
    have hl := congrArg List.length hA_full
    have hInvP1 : (FreeGroup.invRev P₁).length = P₁.length := FreeGroup.invRev_length
    rw [List.length_append, List.length_append, hInvP1] at hl
    omega
  let p₁ := FreeGroup.mk P₁
  let p₂ := FreeGroup.mk P₂
  let m := FreeGroup.mk M
  have ha_eq : a = p₂ * m * p₁⁻¹ := by
    have hmk : FreeGroup.mk A = a := FreeGroup.mk_toWord
    rw [← hmk, ← hA_full, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    have hInv : FreeGroup.mk (FreeGroup.invRev P₁) = p₁⁻¹ := (FreeGroup.inv_mk).symm
    rw [hInv]
  have hb_eq : b = p₁ * p₂⁻¹ := by
    have hmk : FreeGroup.mk B = b := FreeGroup.mk_toWord
    rw [← hmk, ← hB_right, ← FreeGroup.mul_mk]
    have hInv : FreeGroup.mk (FreeGroup.invRev P₂) = p₂⁻¹ := (FreeGroup.inv_mk).symm
    rw [hInv]
  refine ⟨p₂⁻¹, ?_⟩
  have hConjAB : p₂⁻¹ * (a * b) * (p₂⁻¹)⁻¹ = m := by
    rw [ha_eq, hb_eq]; group
  have hConjB : p₂⁻¹ * b * (p₂⁻¹)⁻¹ = FreeGroup.mk (FreeGroup.invRev P₂ ++ P₁) := by
    have hRHS : FreeGroup.mk (FreeGroup.invRev P₂ ++ P₁) = p₂⁻¹ * p₁ := by
      rw [← FreeGroup.mul_mk]
      have hInv : FreeGroup.mk (FreeGroup.invRev P₂) = p₂⁻¹ := (FreeGroup.inv_mk).symm
      rw [hInv]
    rw [hRHS, hb_eq]; group
  have hLen1 : (p₂⁻¹ * (a * b) * (p₂⁻¹)⁻¹).toWord.length ≤ M.length := by
    rw [hConjAB]
    exact toWord_mk_length_le M
  have hLen2 : (p₂⁻¹ * b * (p₂⁻¹)⁻¹).toWord.length ≤ B.length := by
    rw [hConjB]
    have hle := toWord_mk_length_le (FreeGroup.invRev P₂ ++ P₁)
    have hInvP2 : (FreeGroup.invRev P₂).length = P₂.length := FreeGroup.invRev_length
    rw [List.length_append, hInvP2] at hle
    omega
  omega

/-! ### Section 3: Nielsen-Reduced Bases in `FreeGroup (Fin 2)` Have Length `(1, 1)` -/

/-- Image of a signed generator `t = (i, b)` under `φ : MulAut (FreeGroup (Fin 2))`. -/
def evalTok (φ : MulAut (FreeGroup (Fin 2))) (t : Fin 2 × Bool) : FreeGroup (Fin 2) :=
  φ (signedGen t.1 t.2)

lemma signedGen_eq_mk_singleton {r : ℕ} (t : Fin r × Bool) :
    signedGen t.1 t.2 = FreeGroup.mk [t] := by
  rcases t with ⟨i, b⟩
  cases b <;> rfl

lemma map_mk_eq_prod_evalTok (φ : MulAut (FreeGroup (Fin 2))) :
    ∀ L : List (Fin 2 × Bool), φ (FreeGroup.mk L) = (L.map (evalTok φ)).prod
  | [] => by
    have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := FreeGroup.one_eq_mk.symm
    rw [h1, map_one]; rfl
  | t :: tl => by
    have hcons : FreeGroup.mk (t :: tl) = signedGen t.1 t.2 * FreeGroup.mk tl := by
      rw [signedGen_eq_mk_singleton t, FreeGroup.mul_mk]; rfl
    rw [hcons, map_mul, map_mk_eq_prod_evalTok φ tl]
    rfl

@[simp]
lemma evalTok_invLet (φ : MulAut (FreeGroup (Fin 2))) (t : Fin 2 × Bool) :
    evalTok φ (invLet t) = (evalTok φ t)⁻¹ := by
  rcases t with ⟨i, b⟩
  dsimp only [evalTok, invLet]
  rw [← signedGen_inv, map_inv]

lemma evalTok_ne_one (φ : MulAut (FreeGroup (Fin 2))) (t : Fin 2 × Bool) :
    evalTok φ t ≠ 1 := by
  intro h1
  have hsg : signedGen t.1 t.2 = 1 := φ.injective (h1.trans (map_one φ).symm)
  have hw := congrArg FreeGroup.toWord hsg
  rw [signedGen_eq_mk_singleton, toWord_mk_of_isReduced (isReduced_singleton t),
    FreeGroup.toWord_one] at hw
  simp at hw

lemma evalTok_toWord_length_pos (φ : MulAut (FreeGroup (Fin 2))) (t : Fin 2 × Bool) :
    1 ≤ (evalTok φ t).toWord.length := by
  have hne : (evalTok φ t).toWord ≠ [] :=
    toWord_ne_nil_of_ne_one (evalTok_ne_one φ t)
  cases h : (evalTok φ t).toWord with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- Cancellation length between consecutive token images. -/
def tokCancel (φ : MulAut (FreeGroup (Fin 2))) (t₁ t₂ : Fin 2 × Bool) : ℕ :=
  (commonPrefix (FreeGroup.invRev (evalTok φ t₁).toWord) (evalTok φ t₂).toWord).length

/-- Right boundary cancellation of `t` against the head of `rest`. -/
def rightTokCancel (φ : MulAut (FreeGroup (Fin 2))) (t : Fin 2 × Bool) :
    List (Fin 2 × Bool) → ℕ
  | [] => 0
  | t₂ :: _ => tokCancel φ t t₂

/-- A `MulAut (FreeGroup (Fin 2))` is Nielsen-reduced when its four signed generator images satisfy
both pairwise half-cancellation bounds and strict triple-cancellation bounds. -/
def IsNielsenReducedAut (φ : MulAut (FreeGroup (Fin 2))) : Prop :=
  (∀ t₁ t₂ : Fin 2 × Bool, t₂ ≠ invLet t₁ →
    2 * tokCancel φ t₁ t₂ ≤ (evalTok φ t₁).toWord.length ∧
    2 * tokCancel φ t₁ t₂ ≤ (evalTok φ t₂).toWord.length) ∧
  (∀ t₁ t₂ t₃ : Fin 2 × Bool, t₂ ≠ invLet t₁ → t₃ ≠ invLet t₂ →
    tokCancel φ t₁ t₂ + tokCancel φ t₂ t₃ < (evalTok φ t₂).toWord.length)

/-- Inductive prefix and length invariant on reduced words over a Nielsen-reduced basis. -/
lemma nielsenReduced_prod_invariant {φ : MulAut (FreeGroup (Fin 2))}
    (hNR : IsNielsenReducedAut φ) :
    ∀ (t : Fin 2 × Bool) (rest : List (Fin 2 × Bool)),
      FreeGroup.IsReduced (t :: rest) →
      let W := (((t :: rest).map (evalTok φ)).prod).toWord
      (evalTok φ t).toWord.take ((evalTok φ t).toWord.length - rightTokCancel φ t rest) <+: W ∧
      (if rest = [] then W.length = (evalTok φ t).toWord.length else 2 ≤ W.length)
  | t, [], _ => by
    dsimp only [List.map, List.prod_cons, List.prod_nil, mul_one, rightTokCancel]
    simp
  | t₁, t₂ :: tl, hRed => by
    rcases isReduced_cons_cons.mp hRed with ⟨ht₁₂, hRed₂⟩
    have ih := nielsenReduced_prod_invariant hNR t₂ tl hRed₂
    let R := ((t₂ :: tl).map (evalTok φ)).prod
    have hProdEq : ((t₁ :: t₂ :: tl).map (evalTok φ)).prod = evalTok φ t₁ * R := rfl
    dsimp only at ih
    rcases ih with ⟨hPrefR, hLenR⟩
    set k := tokCancel φ t₁ t₂
    set r₂ := rightTokCancel φ t₂ tl
    have hC2 := hNR.1 t₁ t₂ ht₁₂
    have hk_lt_rem : k + 1 ≤ (evalTok φ t₂).toWord.length - r₂ := by
      cases tl with
      | nil =>
        have hr0 : r₂ = 0 := rfl
        have hpos := evalTok_toWord_length_pos φ t₂
        omega
      | cons t₃ tl' =>
        rcases isReduced_cons_cons.mp hRed₂ with ⟨ht₂₃, _⟩
        have hC3 := hNR.2 t₁ t₂ t₃ ht₁₂ ht₂₃
        have hr3 : r₂ = tokCancel φ t₂ t₃ := rfl
        omega
    have hk1_le_t2 : k + 1 ≤ (evalTok φ t₂).toWord.length := by omega
    have hTakeEq : R.toWord.take (k + 1) = (evalTok φ t₂).toWord.take (k + 1) := by
      rcases hPrefR with ⟨suff, hR_eq⟩
      have hsub : k + 1 ≤ ((evalTok φ t₂).toWord.take ((evalTok φ t₂).toWord.length - r₂)).length := by
        rw [List.length_take]
        omega
      rw [← hR_eq, List.take_append_of_le_length hsub, List.take_take,
        Nat.min_eq_left hk_lt_rem]
    have hCPEq :
        commonPrefix (FreeGroup.invRev (evalTok φ t₁).toWord) R.toWord =
          commonPrefix (FreeGroup.invRev (evalTok φ t₁).toWord) (evalTok φ t₂).toWord :=
      commonPrefix_eq_of_take_eq _ _ _ hTakeEq
    have hMulWord :
        (evalTok φ t₁ * R).toWord =
          (evalTok φ t₁).toWord.take ((evalTok φ t₁).toWord.length - k) ++ R.toWord.drop k := by
      have hm := toWord_mul_of_isReduced
        (FreeGroup.isReduced_toWord (x := evalTok φ t₁))
        (FreeGroup.isReduced_toWord (x := R))
      rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord] at hm
      dsimp only at hm
      rw [hCPEq] at hm
      exact hm
    change (evalTok φ t₁).toWord.take ((evalTok φ t₁).toWord.length - k) <+:
        (((t₁ :: t₂ :: tl).map (evalTok φ)).prod).toWord ∧ _
    rw [hProdEq, hMulWord]
    refine ⟨List.prefix_append _ _, ?_⟩
    simp only [List.cons_ne_nil, ↓reduceIte, List.length_append, List.length_take, List.length_drop]
    have hpos₁ := evalTok_toWord_length_pos φ t₁
    have hk_le_R : k + 1 ≤ R.toWord.length := by
      have hl := congrArg List.length hTakeEq
      rw [List.length_take, List.length_take, Nat.min_eq_left hk1_le_t2] at hl
      omega
    cases tl with
    | nil =>
      simp only [↓reduceIte] at hLenR
      omega
    | cons _ _ =>
      simp only [List.cons_ne_nil, ↓reduceIte] at hLenR
      omega

lemma genX_toWord : genX.toWord = [((0 : Fin 2), true)] :=
  FreeGroup.toWord_of 0

lemma genY_toWord : genY.toWord = [((1 : Fin 2), true)] :=
  FreeGroup.toWord_of 1

lemma genY_inv_toWord : (genY⁻¹).toWord = [((1 : Fin 2), false)] := by
  rw [FreeGroup.toWord_inv, genY_toWord]; rfl

lemma genX_ne_genY : genX ≠ genY := by
  intro h
  have hw := congrArg FreeGroup.toWord h
  rw [genX_toWord, genY_toWord] at hw
  simp at hw

lemma genX_ne_genY_inv : genX ≠ genY⁻¹ := by
  intro h
  have hw := congrArg FreeGroup.toWord h
  rw [genX_toWord, genY_inv_toWord] at hw
  simp at hw

/-- Every Nielsen-reduced automorphism of `FreeGroup (Fin 2)` sends both `genX` and `genY` to
words of reduced length `1`. -/
lemma nielsenReduced_lengths_eq_one {φ : MulAut (FreeGroup (Fin 2))}
    (hNR : IsNielsenReducedAut φ) :
    (φ genX).toWord.length = 1 ∧ (φ genY).toWord.length = 1 := by
  have hSingleton : ∀ g : FreeGroup (Fin 2), g.toWord.length = 1 →
      ∃ t : Fin 2 × Bool, (φ.symm g).toWord = [t] ∧ (evalTok φ t).toWord.length = 1 := by
    intro g hg
    let L := (φ.symm g).toWord
    have hRedL : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
    have hProd : (L.map (evalTok φ)).prod = g := by
      rw [← map_mk_eq_prod_evalTok φ L, FreeGroup.mk_toWord, MulEquiv.apply_symm_apply]
    cases hL : L with
    | nil =>
      rw [hL] at hProd
      have hw := congrArg (fun x => x.toWord.length) hProd
      simp [FreeGroup.toWord_one, hg] at hw
    | cons t rest =>
      rw [hL] at hRedL hProd
      have hInv := (nielsenReduced_prod_invariant hNR t rest hRedL).2
      rw [hProd, hg] at hInv
      cases rest with
      | nil =>
        simp only [↓reduceIte] at hInv
        exact ⟨t, hL, hInv.symm⟩
      | cons _ _ =>
        simp only [List.cons_ne_nil, ↓reduceIte] at hInv
        omega
  rcases hSingleton genX (by rw [genX_toWord]; rfl) with ⟨tx, htx_word, htx_len⟩
  rcases hSingleton genY (by rw [genY_toWord]; rfl) with ⟨ty, hty_word, hty_len⟩
  have hDiffIdx : tx.1 ≠ ty.1 := by
    intro hIdx
    have hmk_x : φ.symm genX = signedGen tx.1 tx.2 := by
      rw [← FreeGroup.mk_toWord (x := φ.symm genX), htx_word, ← signedGen_eq_mk_singleton]
    have hmk_y : φ.symm genY = signedGen ty.1 ty.2 := by
      rw [← FreeGroup.mk_toWord (x := φ.symm genY), hty_word, ← signedGen_eq_mk_singleton]
    by_cases hBool : tx.2 = ty.2
    · have hEq : tx = ty := Prod.ext hIdx hBool
      have hxy : φ.symm genX = φ.symm genY := by rw [hmk_x, hmk_y, hEq]
      exact genX_ne_genY (φ.symm.injective hxy)
    · have hNot : tx.2 = !ty.2 := by
        rcases tx with ⟨_, bx⟩; rcases ty with ⟨_, by_⟩
        cases bx <;> cases by_ <;> simp at hBool ⊢
      have hxy : φ.symm genX = φ.symm (genY⁻¹) := by
        rw [map_inv, hmk_x, hmk_y, hIdx, hNot, signedGen_inv]
      exact genX_ne_genY_inv (φ.symm.injective hxy)
  have hTokLen : ∀ t : Fin 2 × Bool,
      (evalTok φ t).toWord.length =
        if t.1 = 0 then (φ genX).toWord.length else (φ genY).toWord.length := by
    rintro ⟨i, b⟩
    fin_cases i <;> cases b <;>
      simp [evalTok, signedGen, genX, genY, FreeGroup.toWord_inv, FreeGroup.invRev_length]
  rw [hTokLen tx] at htx_len
  rw [hTokLen ty] at hty_len
  rcases tx with ⟨ix, _⟩; rcases ty with ⟨iy, _⟩
  fin_cases ix <;> fin_cases iy
  · exact absurd rfl hDiffIdx
  · exact ⟨htx_len, hty_len⟩
  · exact ⟨hty_len, htx_len⟩
  · exact absurd rfl hDiffIdx

/-! ### Section 4: Nielsen Generator Membership, Descent Step, and `NielsenAutF2 = ⊤` -/

lemma autSwap_mem_nielsenAutF2 : autSwap ∈ NielsenAutF2 :=
  Subgroup.subset_closure (Or.inl (by simp))

lemma autInvertX_mem_nielsenAutF2 : autInvertX ∈ NielsenAutF2 :=
  Subgroup.subset_closure (Or.inl (by simp))

lemma autInvertY_mem_nielsenAutF2 : autInvertY ∈ NielsenAutF2 :=
  Subgroup.subset_closure (Or.inl (by simp))

lemma autTransvectionX_mem_nielsenAutF2 : autTransvectionX ∈ NielsenAutF2 :=
  Subgroup.subset_closure (Or.inl (by simp))

lemma innerAut_mem_nielsenAutF2 (c : FreeGroup (Fin 2)) : innerAut c ∈ NielsenAutF2 :=
  Subgroup.subset_closure (Or.inr ⟨c, rfl⟩)

/-- Every automorphism with `|(φ genX).toWord| = 1` and `|(φ genY).toWord| = 1` is one of the
eight signed permutations, hence belongs to `NielsenAutF2`. -/
lemma mem_nielsenAutF2_of_lengths_eq_one {φ : MulAut (FreeGroup (Fin 2))}
    (hx : (φ genX).toWord.length = 1) (hy : (φ genY).toWord.length = 1) :
    φ ∈ NielsenAutF2 := by
  rcases List.length_eq_one_iff.mp hx with ⟨tx, htx⟩
  rcases List.length_eq_one_iff.mp hy with ⟨ty, hty⟩
  have hφx : φ genX = signedGen tx.1 tx.2 := by
    rw [← FreeGroup.mk_toWord (x := φ genX), htx, ← signedGen_eq_mk_singleton]
  have hφy : φ genY = signedGen ty.1 ty.2 := by
    rw [← FreeGroup.mk_toWord (x := φ genY), hty, ← signedGen_eq_mk_singleton]
  rcases tx with ⟨ix, bx⟩
  rcases ty with ⟨iy, by_⟩
  dsimp only at hφx hφy
  have hDiff : ix ≠ iy := by
    intro hEq; subst hEq
    cases bx <;> cases by_
    · exact genX_ne_genY (φ.injective (hφx.trans hφy.symm))
    · have hinv : φ genX = φ (genY⁻¹) := by
        rw [map_inv, hφx, hφy]; simp [signedGen]
      exact genX_ne_genY_inv (φ.injective hinv)
    · have hinv : φ genX = φ (genY⁻¹) := by
        rw [map_inv, hφx, hφy]; simp [signedGen]
      exact genX_ne_genY_inv (φ.injective hinv)
    · exact genX_ne_genY (φ.injective (hφx.trans hφy.symm))
  fin_cases ix <;> fin_cases iy
  · exact absurd rfl hDiff
  · cases bx <;> cases by_
    · have hEq : φ = autInvertX * autInvertY := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [MulAut.mul_apply, autInvertY_genX, autInvertX_genX]; rfl
        · rw [hφy]; simp only [MulAut.mul_apply, autInvertY_genY, map_inv, autInvertX_genY]; rfl
      rw [hEq]
      exact Subgroup.mul_mem _ autInvertX_mem_nielsenAutF2 autInvertY_mem_nielsenAutF2
    · have hEq : φ = autInvertX := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [autInvertX_genX]; rfl
        · rw [hφy]; simp only [autInvertX_genY]; rfl
      rw [hEq]; exact autInvertX_mem_nielsenAutF2
    · have hEq : φ = autInvertY := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [autInvertY_genX]; rfl
        · rw [hφy]; simp only [autInvertY_genY]; rfl
      rw [hEq]; exact autInvertY_mem_nielsenAutF2
    · have hEq : φ = 1 := by
        apply mulAut_f2_ext
        · rw [hφx]; rfl
        · rw [hφy]; rfl
      rw [hEq]; exact Subgroup.one_mem _
  · cases bx <;> cases by_
    · have hEq : φ = autSwap * (autInvertX * autInvertY) := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [MulAut.mul_apply, autInvertY_genX, autInvertX_genX, map_inv, autSwap_genX]; rfl
        · rw [hφy]; simp only [MulAut.mul_apply, autInvertY_genY, map_inv, autInvertX_genY, autSwap_genY]; rfl
      rw [hEq]
      exact Subgroup.mul_mem _ autSwap_mem_nielsenAutF2
        (Subgroup.mul_mem _ autInvertX_mem_nielsenAutF2 autInvertY_mem_nielsenAutF2)
    · have hEq : φ = autSwap * autInvertX := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [MulAut.mul_apply, autInvertX_genX, map_inv, autSwap_genX]; rfl
        · rw [hφy]; simp only [MulAut.mul_apply, autInvertX_genY, autSwap_genY]; rfl
      rw [hEq]
      exact Subgroup.mul_mem _ autSwap_mem_nielsenAutF2 autInvertX_mem_nielsenAutF2
    · have hEq : φ = autSwap * autInvertY := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [MulAut.mul_apply, autInvertY_genX, autSwap_genX]; rfl
        · rw [hφy]; simp only [MulAut.mul_apply, autInvertY_genY, map_inv, autSwap_genY]; rfl
      rw [hEq]
      exact Subgroup.mul_mem _ autSwap_mem_nielsenAutF2 autInvertY_mem_nielsenAutF2
    · have hEq : φ = autSwap := by
        apply mulAut_f2_ext
        · rw [hφx]; simp only [autSwap_genX]; rfl
        · rw [hφy]; simp only [autSwap_genY]; rfl
      rw [hEq]; exact autSwap_mem_nielsenAutF2
  · exact absurd rfl hDiff

/-- Signed-permutation reorientation sending `(genX, genY)` to `(signedGen i sa, signedGen j sb)`
for `i ≠ j`. -/
lemma exists_signedPerm_in_nielsenAutF2 (t₁ t₂ : Fin 2 × Bool) (hij : t₁.1 ≠ t₂.1) :
    ∃ σ ∈ NielsenAutF2, ∀ φ : MulAut (FreeGroup (Fin 2)),
      (φ * σ) genX = evalTok φ t₁ ∧ (φ * σ) genY = evalTok φ t₂ := by
  rcases t₁ with ⟨i, sa⟩
  rcases t₂ with ⟨j, sb⟩
  dsimp only at hij
  let sX : MulAut (FreeGroup (Fin 2)) := if sa then 1 else autInvertX
  let sY : MulAut (FreeGroup (Fin 2)) := if sb then 1 else autInvertY
  have hsX : sX ∈ NielsenAutF2 := by
    dsimp only [sX]; split_ifs
    · exact Subgroup.one_mem _
    · exact autInvertX_mem_nielsenAutF2
  have hsY : sY ∈ NielsenAutF2 := by
    dsimp only [sY]; split_ifs
    · exact Subgroup.one_mem _
    · exact autInvertY_mem_nielsenAutF2
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨sX * sY, Subgroup.mul_mem _ hsX hsY, fun φ => ?_⟩
    cases sa <;> cases sb <;>
      · dsimp only [sX, sY, evalTok, signedGen]
        simp only [↓reduceIte, Bool.false_eq_true, MulAut.mul_apply, MulAut.one_apply,
          autInvertY_genX, autInvertY_genY, autInvertX_genX, autInvertX_genY, map_inv]
        exact ⟨rfl, rfl⟩
  · refine ⟨autSwap * (sX * sY),
      Subgroup.mul_mem _ autSwap_mem_nielsenAutF2 (Subgroup.mul_mem _ hsX hsY), fun φ => ?_⟩
    cases sa <;> cases sb <;>
      · dsimp only [sX, sY, evalTok, signedGen]
        simp only [↓reduceIte, Bool.false_eq_true, MulAut.mul_apply, MulAut.one_apply,
          autSwap_genX, autSwap_genY, autInvertY_genX, autInvertY_genY,
          autInvertX_genX, autInvertX_genY, map_inv]
        exact ⟨rfl, rfl⟩
  · exact absurd rfl hij

/-- Total reduced word norm `|(φ genX).toWord| + |(φ genY).toWord|` on `MulAut (FreeGroup (Fin 2))`. -/
def autWordNorm (φ : MulAut (FreeGroup (Fin 2))) : ℕ :=
  (φ genX).toWord.length + (φ genY).toWord.length

lemma evalTok_norm_sum {φ : MulAut (FreeGroup (Fin 2))} {t₁ t₂ : Fin 2 × Bool}
    (hij : t₁.1 ≠ t₂.1) :
    (evalTok φ t₁).toWord.length + (evalTok φ t₂).toWord.length = autWordNorm φ := by
  rcases t₁ with ⟨i, sa⟩
  rcases t₂ with ⟨j, sb⟩
  dsimp only at hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · cases sa <;> cases sb <;>
      simp [autWordNorm, evalTok, signedGen, genX, genY, FreeGroup.toWord_inv,
        FreeGroup.invRev_length]
  · cases sa <;> cases sb <;>
      simp [autWordNorm, evalTok, signedGen, genX, genY, FreeGroup.toWord_inv,
        FreeGroup.invRev_length, Nat.add_comm]
  · exact absurd rfl hij

/-- Core descent dichotomy: every `φ : MulAut (FreeGroup (Fin 2))` is either Nielsen-reduced or
can be transformed via left-multiplication by an `innerAut c ∈ NielsenAutF2` and right-multiplication
by `ψ ∈ NielsenAutF2` into an automorphism of strictly smaller `autWordNorm`. -/
lemma nielsenReduced_or_norm_lt (φ : MulAut (FreeGroup (Fin 2))) :
    IsNielsenReducedAut φ ∨
      ∃ (χ ψ : MulAut (FreeGroup (Fin 2))),
        χ ∈ NielsenAutF2 ∧ ψ ∈ NielsenAutF2 ∧ autWordNorm (χ * φ * ψ) < autWordNorm φ := by
  classical
  by_cases hC2 : ∀ t₁ t₂ : Fin 2 × Bool, t₂ ≠ invLet t₁ →
      2 * tokCancel φ t₁ t₂ ≤ (evalTok φ t₁).toWord.length ∧
      2 * tokCancel φ t₁ t₂ ≤ (evalTok φ t₂).toWord.length
  · by_cases hC3 : ∀ t₁ t₂ t₃ : Fin 2 × Bool, t₂ ≠ invLet t₁ → t₃ ≠ invLet t₂ →
        tokCancel φ t₁ t₂ + tokCancel φ t₂ t₃ < (evalTok φ t₂).toWord.length
    · exact Or.inl ⟨hC2, hC3⟩
    · push Not at hC3
      rcases hC3 with ⟨t₁, t₂, t₃, ht₁₂, ht₂₃, hGe3⟩
      have h12 := hC2 t₁ t₂ ht₁₂
      have h23 := hC2 t₂ t₃ ht₂₃
      have hSelf2 : 2 * tokCancel φ t₂ t₂ < (evalTok φ t₂).toWord.length :=
        two_mul_self_cancel_lt FreeGroup.isReduced_toWord
          (toWord_ne_nil_of_ne_one (evalTok_ne_one φ t₂))
      have hEq12 : 2 * tokCancel φ t₁ t₂ = (evalTok φ t₂).toWord.length := by omega
      have hEq23 : 2 * tokCancel φ t₂ t₃ = (evalTok φ t₂).toWord.length := by omega
      have ht₁_ne_t₂ : t₁ ≠ t₂ := by
        intro hEq; subst hEq; omega
      have ht₃_ne_t₂ : t₃ ≠ t₂ := by
        intro hEq; subst hEq; omega
      have hIdx12 : t₁.1 ≠ t₂.1 := by
        rcases t₁ with ⟨i₁, b₁⟩; rcases t₂ with ⟨i₂, b₂⟩
        dsimp only
        intro hIdx; subst hIdx
        cases b₁ <;> cases b₂
        · exact ht₁_ne_t₂ rfl
        · exact ht₁₂ rfl
        · exact ht₁₂ rfl
        · exact ht₁_ne_t₂ rfl
      have hIdx32 : t₃.1 ≠ t₂.1 := by
        rcases t₃ with ⟨i₃, b₃⟩; rcases t₂ with ⟨i₂, b₂⟩
        dsimp only
        intro hIdx; subst hIdx
        cases b₃ <;> cases b₂
        · exact ht₃_ne_t₂ rfl
        · exact ht₂₃ rfl
        · exact ht₂₃ rfl
        · exact ht₃_ne_t₂ rfl
      have hIdx13 : t₁.1 = t₃.1 := by
        rcases t₁ with ⟨i₁, _⟩; rcases t₂ with ⟨i₂, _⟩; rcases t₃ with ⟨i₃, _⟩
        dsimp only at hIdx12 hIdx32 ⊢
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
          first | rfl | exact absurd rfl hIdx12 | exact absurd rfl hIdx32
      have ht₃_eq_t₁ : t₃ = t₁ := by
        by_cases hB : t₃.2 = t₁.2
        · exact Prod.ext hIdx13.symm hB
        · exfalso
          have hInv : t₃ = invLet t₁ := by
            rcases t₁ with ⟨i₁, b₁⟩; rcases t₃ with ⟨i₃, b₃⟩
            dsimp only at hIdx13 hB
            subst hIdx13
            cases b₁ <;> cases b₃ <;> simp at hB <;> rfl
          rw [hInv] at hEq23
          have hEq23' :
              2 * (commonPrefix (FreeGroup.invRev (evalTok φ t₂).toWord)
                ((evalTok φ t₁)⁻¹).toWord).length = (evalTok φ t₂).toWord.length := by
            simpa [tokCancel, evalTok_invLet] using hEq23
          exact impossible_half_cancel_inv (evalTok φ t₁) (evalTok φ t₂)
            (evalTok_ne_one φ t₂) hEq12 hEq23'
      rw [ht₃_eq_t₁] at hEq23
      have hLe21 : (evalTok φ t₂).toWord.length ≤ (evalTok φ t₁).toWord.length := by omega
      rcases exists_conj_drop_of_half_cancel_same (evalTok φ t₁) (evalTok φ t₂)
        (evalTok_ne_one φ t₂) hEq12 hEq23 hLe21 with ⟨c, hc_lt⟩
      rcases exists_signedPerm_in_nielsenAutF2 t₁ t₂ hIdx12 with ⟨σ, hσ, hσ_eval⟩
      refine Or.inr ⟨innerAut c, σ * autTransvectionX,
        innerAut_mem_nielsenAutF2 c,
        Subgroup.mul_mem _ hσ autTransvectionX_mem_nielsenAutF2, ?_⟩
      have hX : (innerAut c * φ * (σ * autTransvectionX)) genX =
          c * (evalTok φ t₁ * evalTok φ t₂) * c⁻¹ := by
        calc
          (innerAut c * φ * (σ * autTransvectionX)) genX =
              innerAut c ((φ * σ) (autTransvectionX genX)) := rfl
          _ = innerAut c ((φ * σ) (genX * genY)) := by rw [autTransvectionX_genX]
          _ = c * (evalTok φ t₁ * evalTok φ t₂) * c⁻¹ := by
            rw [map_mul, (hσ_eval φ).1, (hσ_eval φ).2, innerAut_apply]
      have hY : (innerAut c * φ * (σ * autTransvectionX)) genY =
          c * evalTok φ t₂ * c⁻¹ := by
        calc
          (innerAut c * φ * (σ * autTransvectionX)) genY =
              innerAut c ((φ * σ) (autTransvectionX genY)) := rfl
          _ = innerAut c ((φ * σ) genY) := by rw [autTransvectionX_genY]
          _ = c * evalTok φ t₂ * c⁻¹ := by
            rw [(hσ_eval φ).2, innerAut_apply]
      rw [← evalTok_norm_sum (φ := φ) hIdx12]
      dsimp only [autWordNorm]
      rw [hX, hY]
      exact hc_lt
  · push Not at hC2
    rcases hC2 with ⟨t₁, t₂, ht₁₂, hFail⟩
    have hSelf1 : 2 * tokCancel φ t₁ t₁ < (evalTok φ t₁).toWord.length :=
      two_mul_self_cancel_lt FreeGroup.isReduced_toWord
        (toWord_ne_nil_of_ne_one (evalTok_ne_one φ t₁))
    have ht₁_ne_t₂ : t₁ ≠ t₂ := by
      intro hEq; subst hEq
      have hLe : 2 * tokCancel φ t₁ t₁ ≤ (evalTok φ t₁).toWord.length := by omega
      have hGt := hFail hLe
      omega
    have hIdx12 : t₁.1 ≠ t₂.1 := by
      rcases t₁ with ⟨i₁, b₁⟩; rcases t₂ with ⟨i₂, b₂⟩
      dsimp only
      intro hIdx; subst hIdx
      cases b₁ <;> cases b₂
      · exact ht₁_ne_t₂ rfl
      · exact ht₁₂ rfl
      · exact ht₁₂ rfl
      · exact ht₁_ne_t₂ rfl
    have hMulLen := toWord_mul_length (evalTok φ t₁) (evalTok φ t₂)
    dsimp only at hMulLen
    change (evalTok φ t₁ * evalTok φ t₂).toWord.length =
      ((evalTok φ t₁).toWord.length - tokCancel φ t₁ t₂) +
      ((evalTok φ t₂).toWord.length - tokCancel φ t₁ t₂) at hMulLen
    have hk1 : tokCancel φ t₁ t₂ ≤ (evalTok φ t₁).toWord.length := by
      simpa [tokCancel, FreeGroup.invRev_length] using
        commonPrefix_length_le_left (FreeGroup.invRev (evalTok φ t₁).toWord) (evalTok φ t₂).toWord
    have hk2 : tokCancel φ t₁ t₂ ≤ (evalTok φ t₂).toWord.length :=
      commonPrefix_length_le_right _ _
    by_cases hGt1 : (evalTok φ t₁).toWord.length < 2 * tokCancel φ t₁ t₂
    · rcases exists_signedPerm_in_nielsenAutF2 (invLet t₂) (invLet t₁)
        (fun h => hIdx12 h.symm) with ⟨σ, hσ, hσ_eval⟩
      refine Or.inr ⟨1, σ * autTransvectionX, Subgroup.one_mem _,
        Subgroup.mul_mem _ hσ autTransvectionX_mem_nielsenAutF2, ?_⟩
      have hX : (1 * φ * (σ * autTransvectionX)) genX = (evalTok φ t₁ * evalTok φ t₂)⁻¹ := by
        calc
          (1 * φ * (σ * autTransvectionX)) genX = (φ * σ) (genX * genY) := by
            rw [one_mul]; change (φ * σ) (autTransvectionX genX) = _; rw [autTransvectionX_genX]
          _ = evalTok φ (invLet t₂) * evalTok φ (invLet t₁) := by
            rw [map_mul, (hσ_eval φ).1, (hσ_eval φ).2]
          _ = (evalTok φ t₁ * evalTok φ t₂)⁻¹ := by
            rw [evalTok_invLet, evalTok_invLet, mul_inv_rev]
      have hY : (1 * φ * (σ * autTransvectionX)) genY = (evalTok φ t₁)⁻¹ := by
        calc
          (1 * φ * (σ * autTransvectionX)) genY = (φ * σ) genY := by
            rw [one_mul]; change (φ * σ) (autTransvectionX genY) = _; rw [autTransvectionX_genY]
          _ = (evalTok φ t₁)⁻¹ := by rw [(hσ_eval φ).2, evalTok_invLet]
      rw [← evalTok_norm_sum (φ := φ) hIdx12]
      dsimp only [autWordNorm]
      rw [hX, hY, FreeGroup.toWord_inv, FreeGroup.invRev_length,
        FreeGroup.toWord_inv, FreeGroup.invRev_length]
      omega
    · have hLe1 : 2 * tokCancel φ t₁ t₂ ≤ (evalTok φ t₁).toWord.length := by omega
      have hGt2 : (evalTok φ t₂).toWord.length < 2 * tokCancel φ t₁ t₂ := hFail hLe1
      rcases exists_signedPerm_in_nielsenAutF2 t₁ t₂ hIdx12 with ⟨σ, hσ, hσ_eval⟩
      refine Or.inr ⟨1, σ * autTransvectionX, Subgroup.one_mem _,
        Subgroup.mul_mem _ hσ autTransvectionX_mem_nielsenAutF2, ?_⟩
      have hX : (1 * φ * (σ * autTransvectionX)) genX = evalTok φ t₁ * evalTok φ t₂ := by
        calc
          (1 * φ * (σ * autTransvectionX)) genX = (φ * σ) (genX * genY) := by
            rw [one_mul]; change (φ * σ) (autTransvectionX genX) = _; rw [autTransvectionX_genX]
          _ = evalTok φ t₁ * evalTok φ t₂ := by
            rw [map_mul, (hσ_eval φ).1, (hσ_eval φ).2]
      have hY : (1 * φ * (σ * autTransvectionX)) genY = evalTok φ t₂ := by
        calc
          (1 * φ * (σ * autTransvectionX)) genY = (φ * σ) genY := by
            rw [one_mul]; change (φ * σ) (autTransvectionX genY) = _; rw [autTransvectionX_genY]
          _ = evalTok φ t₂ := (hσ_eval φ).2
      rw [← evalTok_norm_sum (φ := φ) hIdx12]
      dsimp only [autWordNorm]
      rw [hX, hY]
      omega

/-- Strong induction on `autWordNorm φ`: every automorphism of `FreeGroup (Fin 2)` belongs to
`NielsenAutF2`. -/
theorem mem_nielsenAutF2 (φ : MulAut (FreeGroup (Fin 2))) : φ ∈ NielsenAutF2 := by
  have hBound : ∀ (n : ℕ) (ψ : MulAut (FreeGroup (Fin 2))),
      autWordNorm ψ ≤ n → ψ ∈ NielsenAutF2 := by
    intro n
    induction n with
    | zero =>
      intro ψ h0
      rcases nielsenReduced_or_norm_lt ψ with hNR | ⟨_, _, _, _, hlt⟩
      · rcases nielsenReduced_lengths_eq_one hNR with ⟨hx, hy⟩
        exact mem_nielsenAutF2_of_lengths_eq_one hx hy
      · omega
    | succ m ih =>
      intro ψ hle
      rcases nielsenReduced_or_norm_lt ψ with hNR | ⟨χ, ρ, hχ, hρ, hlt⟩
      · rcases nielsenReduced_lengths_eq_one hNR with ⟨hx, hy⟩
        exact mem_nielsenAutF2_of_lengths_eq_one hx hy
      · have hSub : χ * ψ * ρ ∈ NielsenAutF2 := ih (χ * ψ * ρ) (by omega)
        have hEq : ψ = χ⁻¹ * (χ * ψ * ρ) * ρ⁻¹ := by group
        rw [hEq]
        exact Subgroup.mul_mem _
          (Subgroup.mul_mem _ (Subgroup.inv_mem _ hχ) hSub)
          (Subgroup.inv_mem _ hρ)
  exact hBound (autWordNorm φ) φ le_rfl

/-- **Nielsen's 1924 Rank-2 Automorphism Generation Theorem**:
`NielsenAutF2` is the entire automorphism group `MulAut (FreeGroup (Fin 2))`. -/
theorem nielsenAutF2_eq_top : NielsenAutF2 = ⊤ := by
  ext φ
  exact ⟨fun _ => trivial, fun _ => mem_nielsenAutF2 φ⟩

/-- `MulAut (FreeGroup (Fin 2))`-invariance transfer from `NielsenAutF2`-invariance. -/
theorem acEquiv_autF2_of_nielsenAutF2 {P : BalancedPresentation 2}
    (h : ∀ {ψ : MulAut (FreeGroup (Fin 2))}, ψ ∈ NielsenAutF2 → ACEquiv (applyAut ψ P) P)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ P) P :=
  h (mem_nielsenAutF2 φ)

end TruthMines.Results.AndrewsCurtisConjecture

end
