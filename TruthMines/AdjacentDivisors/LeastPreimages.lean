/-!
# Least preimages of OEIS A251758 (`adjacentDivisorRatio`)

For a positive integer `n` with sorted positive divisors `d_0 < d_1 < ... < d_k`, OEIS A251758 is
`a(n) = floor(n^2 / sum_i d_i * d_{i+1})`. This module proves in pure Lean 4 (zero imports):

1. Upper bound by any divisor `d ≥ 2`: `adjacentDivisorRatio n ≤ d`.
2. Exact values at primes `p` (`a(p) = p`) and prime squares `p^2` (`a(p^2) = p - 1`).
3. Least preimages for every prime `p`, for `p - 1` when `p ≥ 5` is prime, and for `1` (`n = 4`).
4. A general smooth-reciprocal Euler-product bound showing that `m < adjacentDivisorRatio x`
   whenever `x` has few prime factors dominated by a prime prefix whose finite smooth reciprocal
   sum plus Euler tail stays below `1 / (m + 1)`.
5. Exact least preimages for all composite values in `{1..29}` (`4`, `8`, `9`, `14`, `15`,
   `20`, `21`, `24`, `25`, `26`, `27`, completing every `m ∈ {1..29}`).
-/

set_option autoImplicit false

namespace TruthMines.AdjacentDivisors

/-- Sorted list of positive divisors of `n`. -/
def divisorsList (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (· ∣ n)

/-- Sum of products of consecutive elements of a list. -/
def adjacentProductSum (ds : List Nat) : Nat :=
  ((ds.zip ds.tail).map (fun p : Nat × Nat => p.fst * p.snd)).sum

/-- OEIS A251758: `floor(n^2 / sum_i d_i * d_{i+1})` over sorted divisors `d_i` of `n`.
Definitionally equal to `OeisA251758.a` in `FormalConjectures/OEIS/251758.lean`. -/
def adjacentDivisorRatio (n : Nat) : Nat :=
  let divisorsList : List Nat := (List.range (n + 1)).filter (· ∣ n)
  let sList : List Nat :=
    (divisorsList.zip divisorsList.tail).map (fun p : Nat × Nat => p.fst * p.snd)
  let s : Nat := sList.sum
  if s = 0 then 0 else n ^ 2 / s

/-- Least element of a predicate on `Nat` (definitionally equal to Mathlib's `IsLeast {x | P x} n`). -/
def IsLeastNat (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ∀ x, P x → n ≤ x

/-- Elementary primality predicate (equivalent to Mathlib's `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! ## Elementary arithmetic and list helpers -/

private theorem nat_div_le_of_le_mul {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hmod := Nat.div_add_mod a b
  have hlt := Nat.mod_lt a hb
  by_cases hle : a / b ≤ c
  · exact hle
  · have hge : c + 1 ≤ a / b := by omega
    have hmul : b * (c + 1) ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have : b * (c + 1) = c * b + b := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega

private theorem nat_div_lt_of_lt_mul {a b c : Nat} (_hb : 0 < b) (h : a < c * b) : a / b < c := by
  have hmod := Nat.div_add_mod a b
  rcases Nat.lt_or_ge (a / b) c with hlt | hge
  · exact hlt
  · have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    rw [Nat.mul_comm b c] at hmul
    omega

private theorem nat_le_div_of_mul_le {a b c : Nat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have hmod := Nat.div_add_mod a b
  have hlt := Nat.mod_lt a hb
  by_cases hle : c ≤ a / b
  · exact hle
  · have hle' : a / b + 1 ≤ c := by omega
    have hmul : b * (a / b + 1) ≤ b * c := Nat.mul_le_mul_left b hle'
    have : b * (a / b + 1) = b * (a / b) + b := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_comm b c] at hmul
    omega

private theorem nat_div_eq_of_bounds {a b q : Nat} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  have h1 := nat_le_div_of_mul_le hb hlo
  have h2 := nat_div_lt_of_lt_mul hb hhi
  omega

private def listProd : List Nat → Nat
  | [] => 1
  | a :: as => a * listProd as

private theorem listProd_pos {l : List Nat} (h : ∀ a ∈ l, 0 < a) : 0 < listProd l := by
  induction l with
  | nil => decide
  | cons a as ih =>
    exact Nat.mul_pos (h a (List.mem_cons_self ..))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private theorem mem_divisorsList_iff {n d : Nat} (hn : 0 < n) :
    d ∈ divisorsList n ↔ d ∣ n := by
  unfold divisorsList
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  constructor
  · exact And.right
  · intro hd
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hd⟩

private theorem pairwise_divisorsList (n : Nat) : (divisorsList n).Pairwise (· < ·) := by
  unfold divisorsList
  exact (pairwise_lt_range (n + 1)).filter _

private theorem pos_of_mem_divisorsList {n d : Nat} (hn : 0 < n) (hd : d ∈ divisorsList n) :
    0 < d :=
  Nat.pos_of_dvd_of_pos ((mem_divisorsList_iff hn).mp hd) hn

private theorem le_of_mem_divisorsList {n d : Nat} (hn : 0 < n) (hd : d ∈ divisorsList n) :
    d ≤ n :=
  Nat.le_of_dvd hn ((mem_divisorsList_iff hn).mp hd)

private theorem pairwise_lt_eq_of_mem_iff {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (hmem b).mpr (List.mem_cons_self ..)
      contradiction
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List Nat) := (hmem a).mp (List.mem_cons_self ..)
      contradiction
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have hba : b < a := h₂.1 a ha'
            have hab' : a < b := h₁.1 b hb'
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        have hlt : a < x := h₁.1 x hx
        have hx' : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx' with rfl | hxb
        · omega
        · exact hxb
      · intro hx
        have hlt : a < x := h₂.1 x hx
        have hx' : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx' with rfl | hxa
        · omega
        · exact hxa

private theorem divisorsList_eq_of_pairwise {n : Nat} {L : List Nat}
    (hn : 0 < n) (hL : L.Pairwise (· < ·)) (hmem : ∀ d, d ∈ L ↔ d ∣ n) :
    divisorsList n = L :=
  pairwise_lt_eq_of_mem_iff (pairwise_divisorsList n) hL fun d =>
    (mem_divisorsList_iff hn).trans (hmem d).symm

private def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlyInc (b :: t)

private theorem pairwise_lt_of_isStrictlyInc :
    ∀ {l : List Nat}, isStrictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_iff] at h
    have ih := pairwise_lt_of_isStrictlyInc h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact Nat.lt_trans h.1 (ih.1 x hxt)

private theorem pairwise_lt_nodup {l : List Nat} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp fun hlt => Nat.ne_of_lt hlt

private theorem pairwise_lt_sublist_of_subset {l₁ l₂ : List Nat}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : List.Sublist l₁ l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons a as =>
      have : a ∈ ([] : List Nat) := hsub a (List.mem_cons_self ..)
      contradiction
  | cons b bs ih =>
    rw [List.pairwise_cons] at h₂
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a as =>
      rw [List.pairwise_cons] at h₁
      have ha : a ∈ b :: bs := hsub a (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | habs
      · apply List.Sublist.cons_cons
        apply ih h₁.2 h₂.2
        intro x hx
        have hax : a < x := h₁.1 x hx
        have hxm : x ∈ a :: bs := hsub x (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxm with rfl | hxbs
        · omega
        · exact hxbs
      · apply List.Sublist.cons
        apply ih (List.pairwise_cons.mpr h₁) h₂.2
        intro x hx
        have hba : b < a := h₂.1 a habs
        have hbx : b < x := by
          rcases List.mem_cons.mp hx with rfl | hxas
          · exact hba
          · exact Nat.lt_trans hba (h₁.1 x hxas)
        have hxm : x ∈ b :: bs := hsub x hx
        rcases List.mem_cons.mp hxm with rfl | hxbs
        · omega
        · exact hxbs

private theorem exists_append_of_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ u v, l = u ++ a :: v := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | hbs
    · exact ⟨[], bs, rfl⟩
    · rcases ih hbs with ⟨u, v, rfl⟩
      exact ⟨b :: u, v, rfl⟩

private theorem nodup_length_le_of_subset {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases exists_append_of_mem (hsub a (List.mem_cons_self ..)) with ⟨u, v, rfl⟩
    have hsub' : ∀ x ∈ as, x ∈ u ++ v := by
      intro x hx
      have hxne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hxm : x ∈ u ++ a :: v := hsub x (List.mem_cons_of_mem a hx)
      rw [List.mem_append, List.mem_cons] at hxm
      rw [List.mem_append]
      rcases hxm with hu | rfl | hv
      · exact Or.inl hu
      · exact absurd rfl hxne
      · exact Or.inr hv
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

private theorem pairwise_lt_getElem_lt {l : List Nat} (h : l.Pairwise (· < ·))
    {i j : Nat} (hij : i < j) (hj : j < l.length) :
    l[i]'(Nat.lt_trans hij hj) < l[j]'hj := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact h.1 _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih h.2 (by omega) (by simp at hj; omega)

private theorem pairwise_lt_getElem_le {l : List Nat} (h : l.Pairwise (· < ·))
    {i j : Nat} (hij : i ≤ j) (hj : j < l.length) :
    l[i]'(Nat.lt_of_le_of_lt hij hj) ≤ l[j]'hj := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (pairwise_lt_getElem_lt h hlt hj)

private theorem mem_iff_exists_getElem {α : Type} {l : List α} {x : α} :
    x ∈ l ↔ ∃ (i : Nat) (hi : i < l.length), l[i]'hi = x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | has
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · rcases ih.mp has with ⟨i, hi, rfl⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact List.getElem_mem hi

private theorem mem_take_iff_exists_getElem {α : Type} {l : List α} {k : Nat} {x : α} :
    x ∈ l.take k ↔ ∃ (i : Nat) (_ : i < k) (hi : i < l.length), l[i]'hi = x := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
        · rcases ih.mp h with ⟨i, hik, hi, rfl⟩
          exact ⟨i + 1, Nat.succ_lt_succ hik, Nat.succ_lt_succ hi, rfl⟩
      · rintro ⟨i, hik, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i' =>
          exact Or.inr (ih.mpr ⟨i', Nat.lt_of_succ_lt_succ hik, Nat.lt_of_succ_lt_succ hi, rfl⟩)

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hab ▸ hb)

private def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

private def sortList : List Nat → List Nat
  | [] => []
  | a :: as => insertSorted a (sortList as)

private theorem insertSorted_length (a : Nat) (l : List Nat) :
    (insertSorted a l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold insertSorted
    split <;> simp [ih]

private theorem sortList_length (l : List Nat) : (sortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sortList, insertSorted_length, ih]

private theorem mem_insertSorted (a x : Nat) (l : List Nat) :
    x ∈ insertSorted a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    unfold insertSorted
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortList (x : Nat) (l : List Nat) : x ∈ sortList l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons a as ih =>
    simp [sortList, mem_insertSorted, ih]

private theorem pairwise_insertSorted {a : Nat} {l : List Nat}
    (hl : l.Pairwise (· < ·)) (hnot : a ∉ l) : (insertSorted a l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hl
    have habne : a ≠ b := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hanot : a ∉ bs := fun h => hnot (List.mem_cons_of_mem b h)
    unfold insertSorted
    split
    · rename_i hle
      have hlt : a < b := by omega
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxbs
      · exact hlt
      · exact Nat.lt_trans hlt (hl.1 x hxbs)
    · rename_i hgt
      have hlt : b < a := by omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2 hanot⟩
      intro x hx
      rcases (mem_insertSorted a x bs).mp hx with rfl | hxbs
      · exact hlt
      · exact hl.1 x hxbs

private theorem pairwise_sortList {l : List Nat} (hnd : l.Nodup) :
    (sortList l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortList]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    apply pairwise_insertSorted (ih hnd.2)
    intro hmem
    exact hnd.1 ((mem_sortList a as).mp hmem)

/-! ## Elementary primality and divisibility -/

private def noProperDivisorFrom (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noProperDivisorFrom n (k + 1)

private theorem noProperDivisorFrom_iff (n m : Nat) :
    noProperDivisorFrom n m = true ↔ ∀ d, 2 ≤ d → d ≤ m → ¬ (d ∣ n) := by
  induction m with
  | zero =>
    simp [noProperDivisorFrom]
    omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [noProperDivisorFrom]
      omega
    | succ k =>
      simp only [noProperDivisorFrom, Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
      constructor
      · rintro ⟨hmod, hrest⟩ d hd2 hdle hdvd
        rcases Nat.eq_or_lt_of_le hdle with rfl | hlt
        · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · exact hrest d hd2 (by omega) hdvd
      · intro hall
        refine ⟨?_, fun d hd2 hdle => hall d hd2 (by omega)⟩
        intro hmod
        exact hall (k + 2) (by omega) (Nat.le_refl _) (Nat.dvd_iff_mod_eq_zero.mpr hmod)

/-- Decidable primality checker for small natural numbers. -/
def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && noProperDivisorFrom n (n - 1)

private theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool IsPrime
  rw [Bool.and_eq_true, decide_eq_true_iff, noProperDivisorFrom_iff]
  constructor
  · rintro ⟨hn2, hno⟩
    refine ⟨hn2, fun d hdvd => ?_⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exact absurd hdvd (hno d (by omega) (by omega))
  · rintro ⟨hn2, hall⟩
    refine ⟨hn2, fun d hd2 hdle hdvd => ?_⟩
    rcases hall d hdvd with rfl | rfl <;> omega

private def leastDivFrom (n k : Nat) : Nat :=
  if hk : k < n then
    if k ∣ n then k else leastDivFrom n (k + 1)
  else n
termination_by n - k

private theorem leastDivFrom_spec (n k : Nat) (hkn : k ≤ n) :
    k ≤ leastDivFrom n k ∧ leastDivFrom n k ≤ n ∧ leastDivFrom n k ∣ n ∧
    (∀ d, k ≤ d → d < leastDivFrom n k → ¬ (d ∣ n)) := by
  unfold leastDivFrom
  split
  · rename_i hlt
    split
    · rename_i hdvd
      refine ⟨Nat.le_refl _, hkn, hdvd, fun d h1 h2 => by omega⟩
    · rename_i hndvd
      have ih := leastDivFrom_spec n (k + 1) (by omega)
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun d hd1 hd2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hd1 with rfl | hdgt
      · exact hndvd
      · exact ih.2.2.2 d (by omega) hd2
  · rename_i hge
    have heq : k = n := by omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _, fun d h1 h2 => by omega⟩
termination_by n - k

private theorem leastDiv_prime {n : Nat} (hn : 2 ≤ n) :
    IsPrime (leastDivFrom n 2) ∧ leastDivFrom n 2 ∣ n ∧
    (∀ d, 2 ≤ d → d ∣ n → leastDivFrom n 2 ≤ d) := by
  have hspec := leastDivFrom_spec n 2 hn
  let p := leastDivFrom n 2
  have hp : IsPrime p := by
    refine ⟨hspec.1, fun d hdvd => ?_⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdvd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = p
      · exact Or.inr h2
      · exact absurd (Nat.dvd_trans hdvd hspec.2.2.1) (hspec.2.2.2 d (by omega) (by omega))
  refine ⟨hp, hspec.2.2.1, fun d hd2 hdvd => ?_⟩
  by_cases hle : p ≤ d
  · exact hle
  · exact absurd hdvd (hspec.2.2.2 d hd2 (by omega))

private theorem eq_one_of_no_prime_dvd {n : Nat} (hn : 0 < n)
    (hno : ∀ p, IsPrime p → ¬ (p ∣ n)) : n = 1 := by
  by_cases h1 : n = 1
  · exact h1
  · have h2 : 2 ≤ n := by omega
    have hp := leastDiv_prime h2
    exact absurd hp.2.1 (hno _ hp.1)

private theorem exists_prime_sq_le_of_composite {n : Nat} (hn : 2 ≤ n) (hnp : ¬ IsPrime n) :
    ∃ p, IsPrime p ∧ p < n ∧ p ∣ n ∧ p ^ 2 ≤ n := by
  have hlp := leastDiv_prime hn
  let p := leastDivFrom n 2
  have hp2 : 2 ≤ p := hlp.1.1
  have hple : p ≤ n := Nat.le_of_dvd (by omega) hlp.2.1
  have hplt : p < n := by
    rcases Nat.lt_or_ge p n with hlt | hge
    · exact hlt
    · have heq : p = n := by omega
      exact absurd (heq ▸ hlp.1) hnp
  have hq_mul : p * (n / p) = n := Nat.mul_div_cancel' hlp.2.1
  have hq_dvd : n / p ∣ n := ⟨p, by rw [Nat.mul_comm, hq_mul]⟩
  have hq2 : 2 ≤ n / p := by
    by_cases hge : 2 ≤ n / p
    · exact hge
    · have hq1 : n / p ≤ 1 := by omega
      have hle1 : n ≤ p * 1 := by rw [← hq_mul]; exact Nat.mul_le_mul_left p hq1
      omega
  have hp_le_q : p ≤ n / p := hlp.2.2 (n / p) hq2 hq_dvd
  have hsq : p ^ 2 ≤ n := by
    calc p ^ 2 = p * p := by rw [Nat.pow_two]
      _ ≤ p * (n / p) := Nat.mul_le_mul_left p hp_le_q
      _ = n := hq_mul
  exact ⟨p, hlp.1, hplt, hlp.2.1, hsq⟩

private theorem IsPrime.coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ n)) :
    Nat.Coprime p n := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p n) (Nat.gcd_dvd_left p n) with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ Nat.gcd_dvd_right p n) hnd

private theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

private theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at h
    have hle := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with hk | ha
    · exact ih hk
    · exact ha

private theorem IsPrime.not_dvd_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hne : p ≠ q) : ¬ (p ∣ q) := by
  intro hdvd
  rcases hq.2 p hdvd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

private theorem IsPrime.not_dvd_listProd {p : Nat} {ps : List Nat} (hp : IsPrime p)
    (h : ∀ q ∈ ps, IsPrime q ∧ p ≠ q) : ¬ (p ∣ listProd ps) := by
  induction ps with
  | nil =>
    intro hdvd
    simp only [listProd] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have := hp.1
    omega
  | cons q qs ih =>
    intro hdvd
    rcases hp.dvd_mul hdvd with hq | hqs
    · have hqi := h q (List.mem_cons_self ..)
      exact hp.not_dvd_of_ne hqi.1 hqi.2 hq
    · exact ih (fun r hr => h r (List.mem_cons_of_mem q hr)) hqs

private theorem listProd_dvd_of_all_prime_dvd {ps : List Nat} {x : Nat}
    (hinc : ps.Pairwise (· < ·)) (hpr : ∀ p ∈ ps, IsPrime p)
    (hdvd : ∀ p ∈ ps, p ∣ x) : listProd ps ∣ x := by
  induction ps with
  | nil => exact Nat.one_dvd x
  | cons p ps ih =>
    rw [List.pairwise_cons] at hinc
    have hp : IsPrime p := hpr p (List.mem_cons_self ..)
    have hps_dvd : listProd ps ∣ x :=
      ih hinc.2 (fun q hq => hpr q (List.mem_cons_of_mem p hq))
        (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    have hp_ndvd : ¬ (p ∣ listProd ps) :=
      hp.not_dvd_listProd fun q hq =>
        ⟨hpr q (List.mem_cons_of_mem p hq), Nat.ne_of_lt (hinc.1 q hq)⟩
    rcases hps_dvd with ⟨k, rfl⟩
    have hpk : p ∣ k :=
      (hp.coprime_of_not_dvd hp_ndvd).dvd_of_dvd_mul_left (hdvd p (List.mem_cons_self ..))
    rcases hpk with ⟨m, rfl⟩
    exact ⟨m, by simp [listProd]; ac_rfl⟩

/-! ## Properties of `adjacentProductSum` and Theorems 1–6 -/

private theorem adjacentProductSum_nil : adjacentProductSum [] = 0 := rfl

private theorem adjacentProductSum_singleton (a : Nat) : adjacentProductSum [a] = 0 := rfl

private theorem adjacentProductSum_cons_cons (a b : Nat) (t : List Nat) :
    adjacentProductSum (a :: b :: t) = a * b + adjacentProductSum (b :: t) := rfl

private theorem adjacentProductSum_append_cons (l₁ : List Nat) (a : Nat) (l₂ : List Nat) :
    adjacentProductSum (l₁ ++ a :: l₂) =
      adjacentProductSum (l₁ ++ [a]) + adjacentProductSum (a :: l₂) := by
  induction l₁ with
  | nil => simp [adjacentProductSum_singleton]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [adjacentProductSum_cons_cons, adjacentProductSum_singleton]
    | cons y ys =>
      simp only [List.cons_append, adjacentProductSum_cons_cons]
      have h1 : y :: (ys ++ a :: l₂) = (y :: ys) ++ a :: l₂ := rfl
      have h2 : y :: (ys ++ [a]) = (y :: ys) ++ [a] := rfl
      rw [h1, h2, ih, Nat.add_assoc]

private theorem adjacentProductSum_reverse (l : List Nat) :
    adjacentProductSum l.reverse = adjacentProductSum l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [List.reverse_cons, adjacentProductSum_cons_cons]
      have hrev : (b :: bs).reverse = bs.reverse ++ [b] := List.reverse_cons
      rw [hrev, List.append_assoc, List.singleton_append]
      rw [adjacentProductSum_append_cons]
      rw [← hrev, ih]
      simp only [adjacentProductSum_cons_cons, adjacentProductSum_singleton, Nat.add_zero]
      rw [Nat.mul_comm, Nat.add_comm]

private theorem adjacentProductSum_ge_of_pair {ds : List Nat} {q n : Nat}
    (hinc : ds.Pairwise (· < ·)) (hle : ∀ x ∈ ds, x ≤ n)
    (hq : q ∈ ds) (hn : n ∈ ds) (hqn : q < n) :
    q * n ≤ adjacentProductSum ds := by
  induction ds generalizing q with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hq hn
      omega
    | cons b bs =>
      rw [List.pairwise_cons] at hinc
      rw [adjacentProductSum_cons_cons]
      have hn' : n ∈ b :: bs := by
        rcases List.mem_cons.mp hn with hna | hnb
        · subst hna
          rcases List.mem_cons.mp hq with rfl | hqb
          · omega
          · have := hinc.1 q hqb; omega
        · exact hnb
      rcases List.mem_cons.mp hq with hqa | hqb
      · subst hqa
        have hab : q < b := hinc.1 b (List.mem_cons_self ..)
        have hbn : b ≤ n := hle b (List.mem_cons_of_mem q (List.mem_cons_self ..))
        rcases Nat.eq_or_lt_of_le hbn with rfl | hbn_lt
        · exact Nat.le_add_right _ _
        · have hsub := ih hinc.2 (fun x hx => hle x (List.mem_cons_of_mem q hx))
            (List.mem_cons_self ..) hn' hbn_lt
          calc q * n ≤ b * n := Nat.mul_le_mul_right n (Nat.le_of_lt hab)
            _ ≤ adjacentProductSum (b :: bs) := hsub
            _ ≤ q * b + adjacentProductSum (b :: bs) := Nat.le_add_left _ _
      · have hsub := ih hinc.2 (fun x hx => hle x (List.mem_cons_of_mem a hx)) hqb hn' hqn
        exact Nat.le_trans hsub (Nat.le_add_left _ _)

private theorem adjacentProductSum_gt_of_triple {ds : List Nat} {a q n : Nat}
    (hinc : ds.Pairwise (· < ·)) (hpos : ∀ x ∈ ds, 0 < x) (hle : ∀ x ∈ ds, x ≤ n)
    (ha : a ∈ ds) (hq : q ∈ ds) (hn : n ∈ ds) (haq : a < q) (hqn : q < n) :
    q * n < adjacentProductSum ds := by
  cases ds with
  | nil => contradiction
  | cons x t =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at ha hq
      omega
    | cons y bs =>
      rw [List.pairwise_cons] at hinc
      rw [adjacentProductSum_cons_cons]
      have hxa : x ≤ a := by
        rcases List.mem_cons.mp ha with rfl | hab
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hinc.1 a hab)
      have hq' : q ∈ y :: bs := by
        rcases List.mem_cons.mp hq with rfl | hqb
        · omega
        · exact hqb
      have hn' : n ∈ y :: bs := by
        rcases List.mem_cons.mp hn with rfl | hnb
        · omega
        · exact hnb
      have hge := adjacentProductSum_ge_of_pair hinc.2
        (fun z hz => hle z (List.mem_cons_of_mem x hz)) hq' hn' hqn
      have hxy : 0 < x * y :=
        Nat.mul_pos (hpos x (List.mem_cons_self ..))
          (hpos y (List.mem_cons_of_mem x (List.mem_cons_self ..)))
      omega

private theorem adjacentDivisorRatio_eq_div (n : Nat) :
    adjacentDivisorRatio n =
      if adjacentProductSum (divisorsList n) = 0 then 0
      else n ^ 2 / adjacentProductSum (divisorsList n) := rfl

private theorem adjacentProductSum_divisorsList_pos {n : Nat} (hn : 2 ≤ n) :
    0 < adjacentProductSum (divisorsList n) := by
  have hn0 : 0 < n := by omega
  have h1 : 1 ∈ divisorsList n := (mem_divisorsList_iff hn0).mpr (Nat.one_dvd n)
  have hnn : n ∈ divisorsList n := (mem_divisorsList_iff hn0).mpr (Nat.dvd_refl n)
  have hge := adjacentProductSum_ge_of_pair (pairwise_divisorsList n)
    (fun x hx => le_of_mem_divisorsList hn0 hx) h1 hnn (by omega)
  omega

/-- Every divisor `d ≥ 2` of `n ≥ 2` is an upper bound on `adjacentDivisorRatio n`. -/
theorem adjacentDivisorRatio_le_of_dvd {n d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) (hdvd : d ∣ n) :
    adjacentDivisorRatio n ≤ d := by
  have hn0 : 0 < n := by omega
  have hspos := adjacentProductSum_divisorsList_pos hn
  rw [adjacentDivisorRatio_eq_div, if_neg (Nat.ne_of_gt hspos)]
  let q := n / d
  have hmul : d * q = n := Nat.mul_div_cancel' hdvd
  have hqlt : q < n := by
    have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd
    omega
  have hqdvd : q ∣ n := ⟨d, by rw [Nat.mul_comm, hmul]⟩
  have hge := adjacentProductSum_ge_of_pair (pairwise_divisorsList n)
    (fun x hx => le_of_mem_divisorsList hn0 hx)
    ((mem_divisorsList_iff hn0).mpr hqdvd)
    ((mem_divisorsList_iff hn0).mpr (Nat.dvd_refl n))
    hqlt
  have hbound : n ^ 2 ≤ d * adjacentProductSum (divisorsList n) := by
    calc n ^ 2 = n * n := by rw [Nat.pow_two]
      _ = d * (q * n) := by rw [← hmul, Nat.mul_assoc]
      _ ≤ d * adjacentProductSum (divisorsList n) := Nat.mul_le_mul_left d hge
  exact nat_div_le_of_le_mul hspos hbound

private theorem adjacentDivisorRatio_lt_of_proper_dvd {n d : Nat}
    (hd : 2 ≤ d) (hdt : d < n) (hdvd : d ∣ n) :
    adjacentDivisorRatio n < d := by
  have hn : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hspos := adjacentProductSum_divisorsList_pos hn
  rw [adjacentDivisorRatio_eq_div, if_neg (Nat.ne_of_gt hspos)]
  let q := n / d
  have hmul : d * q = n := Nat.mul_div_cancel' hdvd
  have hqgt1 : 1 < q := by
    rcases Nat.lt_or_ge 1 q with hlt | hle
    · exact hlt
    · have : d * q ≤ d * 1 := Nat.mul_le_mul_left d hle
      omega
  have hqlt : q < n := by
    have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd
    omega
  have hqdvd : q ∣ n := ⟨d, by rw [Nat.mul_comm, hmul]⟩
  have hgt := adjacentProductSum_gt_of_triple (pairwise_divisorsList n)
    (fun x hx => pos_of_mem_divisorsList hn0 hx)
    (fun x hx => le_of_mem_divisorsList hn0 hx)
    ((mem_divisorsList_iff hn0).mpr (Nat.one_dvd n))
    ((mem_divisorsList_iff hn0).mpr hqdvd)
    ((mem_divisorsList_iff hn0).mpr (Nat.dvd_refl n))
    hqgt1 hqlt
  have hbound : n ^ 2 < d * adjacentProductSum (divisorsList n) := by
    calc n ^ 2 = n * n := by rw [Nat.pow_two]
      _ = d * (q * n) := by rw [← hmul, Nat.mul_assoc]
      _ < d * adjacentProductSum (divisorsList n) := Nat.mul_lt_mul_of_pos_left hgt (by omega)
  exact nat_div_lt_of_lt_mul hspos hbound

private theorem adjacentDivisorRatio_eq_of_divisors {n m : Nat} {ds : List Nat}
    (hds : divisorsList n = ds)
    (hs : 0 < adjacentProductSum ds)
    (hlo : m * adjacentProductSum ds ≤ n ^ 2)
    (hhi : n ^ 2 < (m + 1) * adjacentProductSum ds) :
    adjacentDivisorRatio n = m := by
  rw [adjacentDivisorRatio_eq_div, hds, if_neg (Nat.ne_of_gt hs)]
  exact nat_div_eq_of_bounds hs hlo hhi

/-- At any prime `p`, `adjacentDivisorRatio p = p`. -/
theorem adjacentDivisorRatio_prime {p : Nat} (hp : IsPrime p) :
    adjacentDivisorRatio p = p := by
  have hp2 := hp.1
  have hds : divisorsList p = [1, p] := by
    apply divisorsList_eq_of_pairwise (by omega)
    · simp; omega
    · intro d
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        rcases h with h1 | h2
        · rw [h1]; exact Nat.one_dvd p
        · rw [h2]; exact Nat.dvd_refl p
      · exact hp.2 d
  apply adjacentDivisorRatio_eq_of_divisors hds
  · simp [adjacentProductSum_cons_cons, adjacentProductSum_singleton]; omega
  · simp [adjacentProductSum_cons_cons, adjacentProductSum_singleton, Nat.pow_two]
  · simp [adjacentProductSum_cons_cons, adjacentProductSum_singleton, Nat.pow_two]
    have : (p + 1) * p = p * p + p := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- At the square of any prime `p`, `adjacentDivisorRatio (p ^ 2) = p - 1`. -/
theorem adjacentDivisorRatio_prime_sq {p : Nat} (hp : IsPrime p) :
    adjacentDivisorRatio (p ^ 2) = p - 1 := by
  have hp2 := hp.1
  have hp2_lt : p < p ^ 2 := by
    rw [Nat.pow_two]
    have : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
    omega
  have hds : divisorsList (p ^ 2) = [1, p, p ^ 2] := by
    apply divisorsList_eq_of_pairwise (by omega)
    · simp; omega
    · intro d
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        rcases h with h1 | h2 | h3
        · rw [h1]; exact Nat.one_dvd _
        · rw [h2, Nat.pow_two]; exact Nat.dvd_mul_right p p
        · rw [h3]; exact Nat.dvd_refl _
      · intro hdvd
        rw [Nat.pow_two] at hdvd
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨k, rfl⟩
          have hkp : k ∣ p := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd
          rcases hp.2 k hkp with rfl | rfl
          · exact Or.inr (Or.inl (Nat.mul_one p))
          · exact Or.inr (Or.inr (by rw [Nat.pow_two]))
        · have hcop : Nat.Coprime d p := by
            rw [Nat.coprime_comm]
            exact hp.coprime_of_not_dvd hpd
          have hdp : d ∣ p := hcop.dvd_of_dvd_mul_left hdvd
          rcases hp.2 d hdp with h1 | h2
          · exact Or.inl h1
          · exact absurd (h2 ▸ Nat.dvd_refl p) hpd
  have hsum : adjacentProductSum [1, p, p ^ 2] = p + p * p ^ 2 := by
    simp [adjacentProductSum_cons_cons, adjacentProductSum_singleton]
  have hsum_pos : 0 < p + p * p ^ 2 := by omega
  apply adjacentDivisorRatio_eq_of_divisors hds (by rw [hsum]; exact hsum_pos)
  · rw [hsum]
    have h1 : p - 1 + 1 = p := by omega
    have hpow4 : (p ^ 2) ^ 2 = p * (p * p ^ 2) := by
      rw [Nat.pow_two, Nat.pow_two]; ac_rfl
    have hsub : (p - 1) * (p + p * p ^ 2) + (p ^ 2 * (p - 1) + p) = (p ^ 2) ^ 2 := by
      have ha : (p - 1) * p + p = p ^ 2 := by
        calc (p - 1) * p + p = (p - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
          _ = p * p := by rw [h1]
          _ = p ^ 2 := by rw [Nat.pow_two]
      have hb : p ^ 2 * (p - 1) + p ^ 2 = p * p ^ 2 := by
        calc p ^ 2 * (p - 1) + p ^ 2 = (p - 1 + 1) * p ^ 2 := by
              rw [Nat.mul_comm (p ^ 2), Nat.add_mul, Nat.one_mul]
          _ = p * p ^ 2 := by rw [h1]
      have hc : (p - 1) * (p * p ^ 2) + p * p ^ 2 = (p ^ 2) ^ 2 := by
        calc (p - 1) * (p * p ^ 2) + p * p ^ 2 = (p - 1 + 1) * (p * p ^ 2) := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = p * (p * p ^ 2) := by rw [h1]
          _ = (p ^ 2) ^ 2 := hpow4.symm
      rw [Nat.mul_add]
      omega
    omega
  · rw [hsum]
    have h1 : p - 1 + 1 = p := by omega
    rw [h1]
    have hpow4 : (p ^ 2) ^ 2 = p * (p * p ^ 2) := by
      rw [Nat.pow_two, Nat.pow_two]; ac_rfl
    rw [hpow4, Nat.mul_add]
    have hp2_pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
    omega

/-- Every prime `p` is the least `x ≥ 2` with `adjacentDivisorRatio x = p`. -/
theorem least_preimage_prime {p : Nat} (hp : IsPrime p) :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = p) p := by
  refine ⟨⟨hp.1, adjacentDivisorRatio_prime hp⟩, ?_⟩
  rintro x ⟨hx2, hax⟩
  have := adjacentDivisorRatio_le_of_dvd hx2 hx2 (Nat.dvd_refl x)
  omega

/-- For every prime `p ≥ 5`, `p^2` is the least `x ≥ 2` with `adjacentDivisorRatio x = p - 1`. -/
theorem least_preimage_prime_pred {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = p - 1) (p ^ 2) := by
  have hp2 : 2 ≤ p ^ 2 := by
    have : 2 * 2 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_two]; omega
  refine ⟨⟨hp2, adjacentDivisorRatio_prime_sq hp⟩, ?_⟩
  rintro x ⟨hx2, hax⟩
  have hx_not_prime : ¬ IsPrime x := by
    intro hxp
    have hx_eq : x = p - 1 := by
      have := adjacentDivisorRatio_prime hxp
      omega
    have hp_odd : ¬ (2 ∣ p) := by
      intro h2p
      rcases hp.2 2 h2p with h1 | h2 <;> omega
    have h2_div : 2 ∣ p - 1 := by
      have hmod : p % 2 = 1 := by
        have hne : p % 2 ≠ 0 := fun h0 => hp_odd (Nat.dvd_iff_mod_eq_zero.mpr h0)
        omega
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    rw [← hx_eq] at h2_div
    rcases hxp.2 2 h2_div with h1 | h2 <;> omega
  rcases exists_prime_sq_le_of_composite hx2 hx_not_prime with ⟨q, hqp, hqlt, hqdvd, hqsq⟩
  have hlt : adjacentDivisorRatio x < q :=
    adjacentDivisorRatio_lt_of_proper_dvd hqp.1 hqlt hqdvd
  have hpq : p ≤ q := by omega
  calc p ^ 2 = p * p := by rw [Nat.pow_two]
    _ ≤ q * q := Nat.mul_le_mul hpq hpq
    _ = q ^ 2 := by rw [Nat.pow_two]
    _ ≤ x := hqsq

/-- `4` is the least `x ≥ 2` with `adjacentDivisorRatio x = 1`. -/
theorem least_preimage_one :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 1) 4 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro x ⟨hx2, hax⟩
  by_cases hge : 4 ≤ x
  · exact hge
  · have hcases : x = 2 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl
    · have : adjacentDivisorRatio 2 = 2 := by decide
      omega
    · have : adjacentDivisorRatio 3 = 3 := by decide
      omega

/-! ## Exact nonnegative rationals `PosQ` -/

/-- Exact nonnegative rational `num / den` with positive denominator `den`. -/
structure PosQ where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Rational equality by cross-multiplication. -/
def PosQ.eqv (a b : PosQ) : Prop :=
  a.num * b.den = b.num * a.den

/-- Rational `≤` by cross-multiplication. -/
def PosQ.le (a b : PosQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Rational `<` by cross-multiplication. -/
def PosQ.lt (a b : PosQ) : Prop :=
  a.num * b.den < b.num * a.den

/-- Rational `0`. -/
def PosQ.zero : PosQ := ⟨0, 1, by decide⟩

/-- Rational `1`. -/
def PosQ.one : PosQ := ⟨1, 1, by decide⟩

/-- Embed a natural number into `PosQ`. -/
def PosQ.ofNat (n : Nat) : PosQ := ⟨n, 1, by decide⟩

/-- Reciprocal `1 / d` when `0 < d`, or `0` when `d = 0`. -/
def PosQ.invOrZero (d : Nat) : PosQ :=
  if h : 0 < d then ⟨1, d, h⟩ else PosQ.zero

/-- Euler-product factor `q^2 / (q^2 - 1)` for `q ≥ 2`, or `1` otherwise. -/
def PosQ.eulerFactor (q : Nat) : PosQ :=
  if h : 2 ≤ q then
    ⟨q * q, q * q - 1, by
      have : 2 * 2 ≤ q * q := Nat.mul_le_mul h h
      omega⟩
  else PosQ.one

/-- Un-normalized addition in `PosQ`. -/
def PosQ.add (a b : PosQ) : PosQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Un-normalized multiplication in `PosQ`. -/
def PosQ.mul (a b : PosQ) : PosQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Reduce a `PosQ` by the GCD of its numerator and denominator. -/
def PosQ.norm (a : PosQ) : PosQ :=
  let g := Nat.gcd a.num a.den
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a.num a.den_pos
  have hden : 0 < a.den / g :=
    Nat.div_pos (Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right a.num a.den)) hg
  ⟨a.num / g, a.den / g, hden⟩

/-- GCD-normalized addition in `PosQ`, keeping bit-widths small for kernel evaluation. -/
def PosQ.addNorm (a b : PosQ) : PosQ :=
  PosQ.norm (PosQ.add a b)

/-- GCD-normalized multiplication in `PosQ`. -/
def PosQ.mulNorm (a b : PosQ) : PosQ :=
  PosQ.norm (PosQ.mul a b)

/-- Boolean test for `PosQ.lt`. -/
def PosQ.ltBool (a b : PosQ) : Bool :=
  decide (a.num * b.den < b.num * a.den)

private theorem PosQ.lt_of_ltBool {a b : PosQ} (h : PosQ.ltBool a b = true) : PosQ.lt a b := by
  unfold PosQ.ltBool at h
  unfold PosQ.lt
  exact of_decide_eq_true h

private theorem PosQ.eqv_refl (a : PosQ) : PosQ.eqv a a := rfl

private theorem PosQ.eqv_symm {a b : PosQ} (h : PosQ.eqv a b) : PosQ.eqv b a := h.symm

private theorem PosQ.eqv_trans {a b c : PosQ} (hab : PosQ.eqv a b) (hbc : PosQ.eqv b c) :
    PosQ.eqv a c := by
  unfold PosQ.eqv at hab hbc ⊢
  apply Nat.eq_of_mul_eq_mul_right b.den_pos
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by ac_rfl
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = c.num * a.den * b.den := by ac_rfl

private theorem PosQ.le_refl (a : PosQ) : PosQ.le a a := Nat.le_refl _

private theorem PosQ.le_of_eqv {a b : PosQ} (h : PosQ.eqv a b) : PosQ.le a b :=
  Nat.le_of_eq h

private theorem PosQ.le_trans {a b c : PosQ} (hab : PosQ.le a b) (hbc : PosQ.le b c) :
    PosQ.le a c := by
  unfold PosQ.le at hab hbc ⊢
  apply Nat.le_of_mul_le_mul_right _ b.den_pos
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
    _ = (b.num * c.den) * a.den := by ac_rfl
    _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
    _ = c.num * a.den * b.den := by ac_rfl

private theorem PosQ.lt_of_le_of_lt {a b c : PosQ} (hab : PosQ.le a b) (hbc : PosQ.lt b c) :
    PosQ.lt a c := by
  unfold PosQ.le at hab
  unfold PosQ.lt at hbc ⊢
  apply Nat.lt_of_mul_lt_mul_right (a := b.den)
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
    _ = (b.num * c.den) * a.den := by ac_rfl
    _ < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hbc a.den_pos
    _ = c.num * a.den * b.den := by ac_rfl

private theorem PosQ.lt_of_lt_of_le {a b c : PosQ} (hab : PosQ.lt a b) (hbc : PosQ.le b c) :
    PosQ.lt a c := by
  unfold PosQ.lt at hab ⊢
  unfold PosQ.le at hbc
  apply Nat.lt_of_mul_lt_mul_right (a := b.den)
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    _ < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right hab c.den_pos
    _ = (b.num * c.den) * a.den := by ac_rfl
    _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
    _ = c.num * a.den * b.den := by ac_rfl

private theorem PosQ.zero_le (a : PosQ) : PosQ.le PosQ.zero a := by
  simp [PosQ.le, PosQ.zero]

private theorem PosQ.add_comm (a b : PosQ) : PosQ.eqv (PosQ.add a b) (PosQ.add b a) := by
  unfold PosQ.eqv PosQ.add
  simp only [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

private theorem PosQ.add_assoc (a b c : PosQ) :
    PosQ.eqv (PosQ.add (PosQ.add a b) c) (PosQ.add a (PosQ.add b c)) := by
  unfold PosQ.eqv PosQ.add
  simp only [Nat.add_mul]
  have h1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
      a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have h2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
      b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  have h3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
      c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  omega

private theorem PosQ.zero_add (a : PosQ) : PosQ.eqv (PosQ.add PosQ.zero a) a := by
  simp [PosQ.eqv, PosQ.add, PosQ.zero]

private theorem PosQ.add_zero (a : PosQ) : PosQ.eqv (PosQ.add a PosQ.zero) a := by
  simp [PosQ.eqv, PosQ.add, PosQ.zero]

private theorem PosQ.add_le_add {a b c d : PosQ} (hab : PosQ.le a b) (hcd : PosQ.le c d) :
    PosQ.le (PosQ.add a c) (PosQ.add b d) := by
  unfold PosQ.le at hab hcd ⊢
  unfold PosQ.add
  simp only [Nat.add_mul]
  have h1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    calc a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by ac_rfl
      _ ≤ (b.num * a.den) * (c.den * d.den) := Nat.mul_le_mul_right _ hab
      _ = b.num * d.den * (a.den * c.den) := by ac_rfl
  have h2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    calc c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by ac_rfl
      _ ≤ (d.num * c.den) * (a.den * b.den) := Nat.mul_le_mul_right _ hcd
      _ = d.num * b.den * (a.den * c.den) := by ac_rfl
  exact Nat.add_le_add h1 h2

private theorem PosQ.add_eqv_add {a b c d : PosQ} (hab : PosQ.eqv a b) (hcd : PosQ.eqv c d) :
    PosQ.eqv (PosQ.add a c) (PosQ.add b d) := by
  have h1 := PosQ.add_le_add (PosQ.le_of_eqv hab) (PosQ.le_of_eqv hcd)
  have h2 := PosQ.add_le_add (PosQ.le_of_eqv hab.symm) (PosQ.le_of_eqv hcd.symm)
  exact Nat.le_antisymm h1 h2

private theorem PosQ.le_add_left (a b : PosQ) : PosQ.le b (PosQ.add a b) :=
  PosQ.le_trans (PosQ.le_of_eqv (PosQ.zero_add b).symm)
    (PosQ.add_le_add (PosQ.zero_le a) (PosQ.le_refl b))

private theorem PosQ.le_add_right (a b : PosQ) : PosQ.le a (PosQ.add a b) :=
  PosQ.le_trans (PosQ.le_of_eqv (PosQ.add_zero a).symm)
    (PosQ.add_le_add (PosQ.le_refl a) (PosQ.zero_le b))

private theorem PosQ.lt_of_add_lt_add_right {a b c : PosQ}
    (h : PosQ.lt (PosQ.add a c) (PosQ.add b c)) : PosQ.lt a b := by
  unfold PosQ.lt at h ⊢
  unfold PosQ.add at h
  simp only [Nat.add_mul] at h
  have hcommon : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by ac_rfl
  rw [hcommon] at h
  have h1 : a.num * c.den * (b.den * c.den) < b.num * c.den * (a.den * c.den) :=
    Nat.lt_of_add_lt_add_right h
  have h2 : (a.num * b.den) * (c.den * c.den) < (b.num * a.den) * (c.den * c.den) := by
    have hl : (a.num * b.den) * (c.den * c.den) = a.num * c.den * (b.den * c.den) := by ac_rfl
    have hr : (b.num * a.den) * (c.den * c.den) = b.num * c.den * (a.den * c.den) := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

private theorem PosQ.mul_comm (a b : PosQ) : PosQ.eqv (PosQ.mul a b) (PosQ.mul b a) := by
  unfold PosQ.eqv PosQ.mul
  ac_rfl

private theorem PosQ.one_mul (a : PosQ) : PosQ.eqv (PosQ.mul PosQ.one a) a := by
  simp [PosQ.eqv, PosQ.mul, PosQ.one]

private theorem PosQ.mul_zero (a : PosQ) : PosQ.eqv (PosQ.mul a PosQ.zero) PosQ.zero := by
  simp [PosQ.eqv, PosQ.mul, PosQ.zero]

private theorem PosQ.mul_add (a b c : PosQ) :
    PosQ.eqv (PosQ.mul a (PosQ.add b c)) (PosQ.add (PosQ.mul a b) (PosQ.mul a c)) := by
  unfold PosQ.eqv PosQ.mul PosQ.add
  simp only [Nat.mul_add, Nat.add_mul]
  have h1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have h2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  omega

private theorem PosQ.add_mul (a b c : PosQ) :
    PosQ.eqv (PosQ.mul (PosQ.add a b) c) (PosQ.add (PosQ.mul a c) (PosQ.mul b c)) := by
  refine PosQ.eqv_trans (PosQ.mul_comm _ _) ?_
  refine PosQ.eqv_trans (PosQ.mul_add c a b) ?_
  exact PosQ.add_eqv_add (PosQ.mul_comm c a) (PosQ.mul_comm c b)

private theorem PosQ.mul_le_mul {a b c d : PosQ} (hab : PosQ.le a b) (hcd : PosQ.le c d) :
    PosQ.le (PosQ.mul a c) (PosQ.mul b d) := by
  unfold PosQ.le at hab hcd ⊢
  unfold PosQ.mul
  calc a.num * c.num * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by ac_rfl
    _ ≤ (b.num * a.den) * (d.num * c.den) := Nat.mul_le_mul hab hcd
    _ = b.num * d.num * (a.den * c.den) := by ac_rfl

private theorem PosQ.mul_eqv_mul {a b c d : PosQ} (hab : PosQ.eqv a b) (hcd : PosQ.eqv c d) :
    PosQ.eqv (PosQ.mul a c) (PosQ.mul b d) :=
  Nat.le_antisymm
    (PosQ.mul_le_mul (PosQ.le_of_eqv hab) (PosQ.le_of_eqv hcd))
    (PosQ.mul_le_mul (PosQ.le_of_eqv hab.symm) (PosQ.le_of_eqv hcd.symm))

private theorem PosQ.norm_eqv (a : PosQ) : PosQ.eqv (PosQ.norm a) a := by
  unfold PosQ.eqv PosQ.norm
  dsimp only
  let g := Nat.gcd a.num a.den
  have h1 : g * (a.num / g) = a.num := Nat.mul_div_cancel' (Nat.gcd_dvd_left a.num a.den)
  have h2 : g * (a.den / g) = a.den := Nat.mul_div_cancel' (Nat.gcd_dvd_right a.num a.den)
  calc (a.num / g) * a.den = (a.num / g) * (g * (a.den / g)) := by rw [h2]
    _ = (g * (a.num / g)) * (a.den / g) := by ac_rfl
    _ = a.num * (a.den / g) := by rw [h1]

private theorem PosQ.addNorm_eqv (a b : PosQ) :
    PosQ.eqv (PosQ.addNorm a b) (PosQ.add a b) :=
  PosQ.norm_eqv (PosQ.add a b)

private theorem PosQ.mulNorm_eqv (a b : PosQ) :
    PosQ.eqv (PosQ.mulNorm a b) (PosQ.mul a b) :=
  PosQ.norm_eqv (PosQ.mul a b)

private theorem PosQ.invOrZero_pos {d : Nat} (hd : 0 < d) :
    PosQ.invOrZero d = ⟨1, d, hd⟩ :=
  dif_pos hd

private theorem PosQ.invOrZero_anti {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    PosQ.le (PosQ.invOrZero b) (PosQ.invOrZero a) := by
  have hb : 0 < b := Nat.lt_of_lt_of_le ha hab
  rw [PosQ.invOrZero_pos ha, PosQ.invOrZero_pos hb]
  simp [PosQ.le, hab]

private theorem PosQ.invOrZero_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    PosQ.eqv (PosQ.invOrZero (a * b)) (PosQ.mul (PosQ.invOrZero a) (PosQ.invOrZero b)) := by
  rw [PosQ.invOrZero_pos (Nat.mul_pos ha hb), PosQ.invOrZero_pos ha, PosQ.invOrZero_pos hb]
  simp [PosQ.eqv, PosQ.mul]

private theorem PosQ.ofNat_add (m n : Nat) :
    PosQ.eqv (PosQ.add (PosQ.ofNat m) (PosQ.ofNat n)) (PosQ.ofNat (m + n)) := by
  simp [PosQ.eqv, PosQ.add, PosQ.ofNat]

private theorem PosQ.ofNat_mul_inv {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    PosQ.eqv (PosQ.mul (PosQ.ofNat a) (PosQ.invOrZero (a * b))) (PosQ.invOrZero b) := by
  rw [PosQ.invOrZero_pos (Nat.mul_pos ha hb), PosQ.invOrZero_pos hb]
  simp [PosQ.eqv, PosQ.mul, PosQ.ofNat]

private theorem PosQ.le_mk_of_mul_le {a : PosQ} {m k : Nat} (hk : 0 < k)
    (h : PosQ.le (PosQ.mul (PosQ.ofNat k) a) (PosQ.ofNat m)) :
    PosQ.le a ⟨m, k, hk⟩ := by
  unfold PosQ.le PosQ.mul PosQ.ofNat at h
  unfold PosQ.le
  simp only [Nat.mul_one, Nat.one_mul] at h
  rw [Nat.mul_comm] at h
  exact h

/-! ## Reciprocal sums and Euler products -/

/-- Sum of reciprocals of consecutive products `∑ 1 / (d_i * d_{i+1})`. -/
def adjRecipSum : List Nat → PosQ
  | [] => PosQ.zero
  | [_] => PosQ.zero
  | a :: b :: t => PosQ.add (PosQ.invOrZero (a * b)) (adjRecipSum (b :: t))

/-- Sum of inverse squares `∑ 1 / d^2`. -/
def sumInvSq : List Nat → PosQ
  | [] => PosQ.zero
  | a :: t => PosQ.add (PosQ.invOrZero (a * a)) (sumInvSq t)

/-- Finite Euler product `∏_{q ∈ qs} q^2 / (q^2 - 1)`. -/
def eulerProd : List Nat → PosQ
  | [] => PosQ.one
  | q :: qs => PosQ.mul (PosQ.eulerFactor q) (eulerProd qs)

/-- GCD-normalized `adjRecipSum` for fast kernel certificates. -/
def adjRecipSumNorm : List Nat → PosQ
  | [] => PosQ.zero
  | [_] => PosQ.zero
  | a :: b :: t => PosQ.addNorm (PosQ.invOrZero (a * b)) (adjRecipSumNorm (b :: t))

/-- GCD-normalized `sumInvSq` for fast kernel certificates. -/
def sumInvSqNorm : List Nat → PosQ
  | [] => PosQ.zero
  | a :: t => PosQ.addNorm (PosQ.invOrZero (a * a)) (sumInvSqNorm t)

/-- GCD-normalized `eulerProd` for fast kernel certificates. -/
def eulerProdNorm : List Nat → PosQ
  | [] => PosQ.one
  | q :: qs => PosQ.mulNorm (PosQ.eulerFactor q) (eulerProdNorm qs)

private theorem adjRecipSumNorm_eqv : ∀ l, PosQ.eqv (adjRecipSumNorm l) (adjRecipSum l)
  | [] => PosQ.eqv_refl _
  | [_] => PosQ.eqv_refl _
  | _ :: b :: t =>
    PosQ.eqv_trans (PosQ.addNorm_eqv _ _)
      (PosQ.add_eqv_add (PosQ.eqv_refl _) (adjRecipSumNorm_eqv (b :: t)))

private theorem sumInvSqNorm_eqv : ∀ l, PosQ.eqv (sumInvSqNorm l) (sumInvSq l)
  | [] => PosQ.eqv_refl _
  | _ :: t =>
    PosQ.eqv_trans (PosQ.addNorm_eqv _ _)
      (PosQ.add_eqv_add (PosQ.eqv_refl _) (sumInvSqNorm_eqv t))

private theorem eulerProdNorm_eqv : ∀ qs, PosQ.eqv (eulerProdNorm qs) (eulerProd qs)
  | [] => PosQ.eqv_refl _
  | _ :: qs =>
    PosQ.eqv_trans (PosQ.mulNorm_eqv _ _)
      (PosQ.mul_eqv_mul (PosQ.eqv_refl _) (eulerProdNorm_eqv qs))

/-! ## Divisor reversal identity -/

private theorem divisorsList_reverse_eq_map_div {x : Nat} (hx : 0 < x) :
    (divisorsList x).reverse = (divisorsList x).map (fun d => x / d) := by
  have h : divisorsList x = ((divisorsList x).map (fun d => x / d)).reverse := by
    apply divisorsList_eq_of_pairwise hx
    · have hdec : ((divisorsList x).map (fun d => x / d)).Pairwise (fun u v => v < u) := by
        rw [List.pairwise_map]
        refine (pairwise_divisorsList x).imp_of_mem ?_
        intro a b ha hb hab
        have had : a ∣ x := (mem_divisorsList_iff hx).mp ha
        have hbd : b ∣ x := (mem_divisorsList_iff hx).mp hb
        have ha_mul : a * (x / a) = x := Nat.mul_div_cancel' had
        have hb_mul : b * (x / b) = x := Nat.mul_div_cancel' hbd
        have hapos : 0 < x / a := by
          rcases Nat.eq_zero_or_pos (x / a) with h0 | hpos
          · rw [h0, Nat.mul_zero] at ha_mul; omega
          · exact hpos
        rcases Nat.lt_or_ge (x / b) (x / a) with hlt | hle
        · exact hlt
        · have h1 : a * (x / a) < b * (x / b) :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab hapos)
              (Nat.mul_le_mul_left b hle)
          omega
      exact List.pairwise_reverse.mpr hdec
    · intro d
      rw [List.mem_reverse, List.mem_map]
      constructor
      · rintro ⟨e, he, rfl⟩
        have hed : e ∣ x := (mem_divisorsList_iff hx).mp he
        exact ⟨e, by rw [Nat.mul_comm, Nat.mul_div_cancel' hed]⟩
      · intro hd
        have hq_mul : d * (x / d) = x := Nat.mul_div_cancel' hd
        have hqd : x / d ∣ x := ⟨d, by rw [Nat.mul_comm, hq_mul]⟩
        have hqpos : 0 < x / d := Nat.pos_of_dvd_of_pos hqd hx
        refine ⟨x / d, (mem_divisorsList_iff hx).mpr hqd, ?_⟩
        have : x / (x / d) * (x / d) = d * (x / d) := by
          rw [Nat.div_mul_cancel hqd, hq_mul]
        exact Nat.eq_of_mul_eq_mul_right hqpos this
  have hrev := congrArg List.reverse h
  rwa [List.reverse_reverse] at hrev

private theorem adjProduct_map_div_eqv_adjRecipSum {x : Nat} (hx : 0 < x) :
    ∀ {L : List Nat}, (∀ d ∈ L, d ∣ x) →
      PosQ.eqv ⟨adjacentProductSum (L.map (fun d => x / d)), x ^ 2, Nat.pow_pos hx⟩
        (adjRecipSum L)
  | [], _ => by
    simp [adjacentProductSum_nil, adjRecipSum, PosQ.eqv, PosQ.zero]
  | [_], _ => by
    simp [adjacentProductSum_singleton, adjRecipSum, PosQ.eqv, PosQ.zero]
  | a :: b :: t, hdvd => by
    have ha : a ∣ x := hdvd a (List.mem_cons_self ..)
    have hb : b ∣ x := hdvd b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hx
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hx
    have hsplit :
        PosQ.eqv
          ⟨(x / a) * (x / b) + adjacentProductSum ((b :: t).map (fun d => x / d)),
            x ^ 2, Nat.pow_pos hx⟩
          (PosQ.add
            ⟨(x / a) * (x / b), x ^ 2, Nat.pow_pos hx⟩
            ⟨adjacentProductSum ((b :: t).map (fun d => x / d)), x ^ 2, Nat.pow_pos hx⟩) := by
      unfold PosQ.eqv PosQ.add
      dsimp only
      rw [Nat.add_mul, Nat.add_mul]
      have h1 : x / a * (x / b) * (x ^ 2 * x ^ 2) = x / a * (x / b) * x ^ 2 * x ^ 2 := by ac_rfl
      have h2 : adjacentProductSum (List.map (fun d => x / d) (b :: t)) * (x ^ 2 * x ^ 2) =
          adjacentProductSum (List.map (fun d => x / d) (b :: t)) * x ^ 2 * x ^ 2 := by ac_rfl
      omega
    have hhead :
        PosQ.eqv ⟨(x / a) * (x / b), x ^ 2, Nat.pow_pos hx⟩ (PosQ.invOrZero (a * b)) := by
      rw [PosQ.invOrZero_pos (Nat.mul_pos hapos hbpos)]
      unfold PosQ.eqv
      dsimp only
      rw [Nat.one_mul, Nat.pow_two]
      calc (x / a) * (x / b) * (a * b) = (a * (x / a)) * (b * (x / b)) := by ac_rfl
        _ = x * x := by rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
    have htail := adjProduct_map_div_eqv_adjRecipSum hx (L := b :: t)
      (fun d hd => hdvd d (List.mem_cons_of_mem a hd))
    simp only [List.map_cons, adjacentProductSum_cons_cons, adjRecipSum]
    exact PosQ.eqv_trans hsplit (PosQ.add_eqv_add hhead htail)

private theorem adjRecipSum_divisorsList_eqv {x : Nat} (hx : 0 < x) :
    PosQ.eqv ⟨adjacentProductSum (divisorsList x), x ^ 2, Nat.pow_pos hx⟩
      (adjRecipSum (divisorsList x)) := by
  have hrev : adjacentProductSum (divisorsList x) =
      adjacentProductSum ((divisorsList x).map (fun d => x / d)) := by
    rw [← divisorsList_reverse_eq_map_div hx, adjacentProductSum_reverse]
  have hstep1 :
      PosQ.eqv ⟨adjacentProductSum (divisorsList x), x ^ 2, Nat.pow_pos hx⟩
        ⟨adjacentProductSum ((divisorsList x).map (fun d => x / d)), x ^ 2, Nat.pow_pos hx⟩ := by
    unfold PosQ.eqv; dsimp only; rw [hrev]
  exact PosQ.eqv_trans hstep1
    (adjProduct_map_div_eqv_adjRecipSum hx (fun d hd => (mem_divisorsList_iff hx).mp hd))

/-! ## Sublist monotonicity and tail split for `adjRecipSum` -/

private theorem adjRecipSum_le_cons (a : Nat) (l : List Nat) :
    PosQ.le (adjRecipSum l) (adjRecipSum (a :: l)) := by
  cases l with
  | nil => exact PosQ.le_refl _
  | cons b t => exact PosQ.le_add_left _ _

private theorem adjRecipSum_le_of_sublist :
    ∀ {l₁ l₂ : List Nat}, List.Sublist l₁ l₂ → l₂.Pairwise (· < ·) → (∀ x ∈ l₂, 0 < x) →
      PosQ.le (adjRecipSum l₁) (adjRecipSum l₂)
  | _, _, .slnil, _, _ => PosQ.le_refl _
  | _, _ :: _, .cons b h, hinc₂, hpos₂ => by
    rw [List.pairwise_cons] at hinc₂
    exact PosQ.le_trans
      (adjRecipSum_le_of_sublist h hinc₂.2 (fun x hx => hpos₂ x (List.mem_cons_of_mem b hx)))
      (adjRecipSum_le_cons b _)
  | _ :: l₁', _ :: l₂', .cons_cons a h, hinc₂, hpos₂ => by
    rw [List.pairwise_cons] at hinc₂
    cases l₁' with
    | nil => exact PosQ.zero_le _
    | cons c t₁ =>
      cases l₂' with
      | nil =>
        have : c ∈ ([] : List Nat) := h.subset (List.mem_cons_self ..)
        contradiction
      | cons b t₂ =>
        have hpos_a : 0 < a := hpos₂ a (List.mem_cons_self ..)
        have hpos_b : 0 < b := hpos₂ b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        have hbc : b ≤ c := by
          have hc_mem : c ∈ b :: t₂ := h.subset (List.mem_cons_self ..)
          rcases List.mem_cons.mp hc_mem with rfl | hct₂
          · exact Nat.le_refl _
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hinc₂.2).1 c hct₂)
        have hhead : PosQ.le (PosQ.invOrZero (a * c)) (PosQ.invOrZero (a * b)) :=
          PosQ.invOrZero_anti (Nat.mul_pos hpos_a hpos_b) (Nat.mul_le_mul_left a hbc)
        have htail := adjRecipSum_le_of_sublist h hinc₂.2
          (fun x hx => hpos₂ x (List.mem_cons_of_mem a hx))
        exact PosQ.add_le_add hhead htail

private theorem adjRecipSum_le_sumInvSq :
    ∀ {l : List Nat}, l.Pairwise (· < ·) → (∀ x ∈ l, 0 < x) →
      PosQ.le (adjRecipSum l) (sumInvSq l)
  | [], _, _ => PosQ.le_refl _
  | [_], _, _ => PosQ.zero_le _
  | a :: b :: t, hinc, hpos => by
    rw [List.pairwise_cons] at hinc
    have hab : a < b := hinc.1 b (List.mem_cons_self ..)
    have ha : 0 < a := hpos a (List.mem_cons_self ..)
    have hhead : PosQ.le (PosQ.invOrZero (a * b)) (PosQ.invOrZero (a * a)) :=
      PosQ.invOrZero_anti (Nat.mul_pos ha ha) (Nat.mul_le_mul_left a (Nat.le_of_lt hab))
    have htail := adjRecipSum_le_sumInvSq hinc.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    exact PosQ.add_le_add hhead htail

private theorem adjRecipSum_append_eqv :
    ∀ {u : List Nat} {uLast r₀ : Nat} {rTail : List Nat},
      u.getLast? = some uLast →
      PosQ.eqv (adjRecipSum (u ++ r₀ :: rTail))
        (PosQ.add (PosQ.add (adjRecipSum u) (PosQ.invOrZero (uLast * r₀)))
          (adjRecipSum (r₀ :: rTail)))
  | [], _, _, _, h => by simp at h
  | [a], uLast, r₀, rTail, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp only [List.singleton_append, adjRecipSum]
    exact PosQ.add_eqv_add (PosQ.zero_add _).symm (PosQ.eqv_refl _)
  | _ :: b :: t, uLast, r₀, rTail, h => by
    have hlast : (b :: t).getLast? = some uLast := by
      simpa [List.getLast?_cons_cons] using h
    have ih := adjRecipSum_append_eqv (r₀ := r₀) (rTail := rTail) hlast
    simp only [List.cons_append, adjRecipSum]
    refine PosQ.eqv_trans (PosQ.add_eqv_add (PosQ.eqv_refl _) ih) ?_
    refine PosQ.eqv_trans (PosQ.add_assoc _ _ _).symm ?_
    exact PosQ.add_eqv_add (PosQ.add_assoc _ _ _).symm (PosQ.eqv_refl _)

private theorem adjRecipSum_append_bound {u r : List Nat} {uLast nextSmooth : Nat}
    (hlast : u.getLast? = some uLast)
    (huLast : 0 < uLast) (hnext : 0 < nextSmooth)
    (hr_inc : r.Pairwise (· < ·)) (hr_ge : ∀ y ∈ r, nextSmooth ≤ y) :
    PosQ.le (adjRecipSum (u ++ r))
      (PosQ.add (PosQ.add (adjRecipSum u) (PosQ.invOrZero (uLast * nextSmooth))) (sumInvSq r)) := by
  cases r with
  | nil =>
    rw [List.append_nil]
    exact PosQ.le_trans (PosQ.le_add_right _ _) (PosQ.le_add_right _ _)
  | cons r₀ rTail =>
    have heqv := adjRecipSum_append_eqv (r₀ := r₀) (rTail := rTail) hlast
    have hr0_ge : nextSmooth ≤ r₀ := hr_ge r₀ (List.mem_cons_self ..)
    have hbridge : PosQ.le (PosQ.invOrZero (uLast * r₀)) (PosQ.invOrZero (uLast * nextSmooth)) :=
      PosQ.invOrZero_anti (Nat.mul_pos huLast hnext) (Nat.mul_le_mul_left uLast hr0_ge)
    have htail : PosQ.le (adjRecipSum (r₀ :: rTail)) (sumInvSq (r₀ :: rTail)) :=
      adjRecipSum_le_sumInvSq hr_inc (fun y hy => Nat.lt_of_lt_of_le hnext (hr_ge y hy))
    exact PosQ.le_trans (PosQ.le_of_eqv heqv)
      (PosQ.add_le_add (PosQ.add_le_add (PosQ.le_refl _) hbridge) htail)

private theorem sumInvSq_append (l₁ l₂ : List Nat) :
    PosQ.eqv (sumInvSq (l₁ ++ l₂)) (PosQ.add (sumInvSq l₁) (sumInvSq l₂)) := by
  induction l₁ with
  | nil => exact (PosQ.zero_add _).symm
  | cons a as ih =>
    simp only [List.cons_append, sumInvSq]
    exact PosQ.eqv_trans (PosQ.add_eqv_add (PosQ.eqv_refl _) ih) (PosQ.add_assoc _ _ _).symm

/-! ## Smooth numbers, `padicVal`, and prime-shift dominance -/

/-- `n` is `qs`-smooth: `n > 0` and every prime divisor of `n` belongs to `qs`. -/
def IsSmooth (qs : List Nat) (n : Nat) : Prop :=
  0 < n ∧ ∀ p, IsPrime p → p ∣ n → p ∈ qs

private def padicVal (p n : Nat) : Nat :=
  if hp : 2 ≤ p then
    if hn : 0 < n then
      if p ∣ n then 1 + padicVal p (n / p) else 0
    else 0
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self hn (by omega)

private theorem padicVal_pow_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ padicVal p n ∣ n ∧ ¬ (p ∣ n / p ^ padicVal p n) := by
  unfold padicVal
  rw [dif_pos hp, dif_pos hn]
  split
  · rename_i hdvd
    have hdiv_pos : 0 < n / p := by
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
      rcases Nat.eq_zero_or_pos (n / p) with h0 | hpos
      · rw [h0, Nat.mul_zero] at hmul; omega
      · exact hpos
    have ih := padicVal_pow_dvd p (n / p) hp hdiv_pos
    have hpow : p ^ (1 + padicVal p (n / p)) = p * p ^ padicVal p (n / p) := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hdvd' : p * p ^ padicVal p (n / p) ∣ n := by
      rcases ih.1 with ⟨k, hk⟩
      exact ⟨k, by rw [Nat.mul_assoc, ← hk, Nat.mul_div_cancel' hdvd]⟩
    have hdiv_eq : n / (p * p ^ padicVal p (n / p)) = (n / p) / p ^ padicVal p (n / p) := by
      rw [Nat.div_div_eq_div_mul]
    rw [hdiv_eq]
    exact ⟨hdvd', ih.2⟩
  · rename_i hndvd
    simp [Nat.pow_zero, Nat.one_dvd, Nat.div_one, hndvd]
termination_by n
decreasing_by
  exact Nat.div_lt_self hn (by omega)

private theorem padicVal_mul_of_not_dvd {p a m : Nat}
    (hp : IsPrime p) (ha : 0 < a) (hm : 0 < m) (hnd : ¬ (p ∣ a)) :
    padicVal p (a * m) = padicVal p m := by
  unfold padicVal
  rw [dif_pos hp.1, dif_pos (Nat.mul_pos ha hm), dif_pos hp.1, dif_pos hm]
  by_cases hpm : p ∣ m
  · have hpam : p ∣ a * m := Nat.dvd_trans hpm (Nat.dvd_mul_left m a)
    rw [if_pos hpam, if_pos hpm]
    have hdiv_pos : 0 < m / p := by
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      rcases Nat.eq_zero_or_pos (m / p) with h0 | hpos
      · rw [h0, Nat.mul_zero] at hmul; omega
      · exact hpos
    have hdiv : a * m / p = a * (m / p) := by
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      calc a * m / p = a * (p * (m / p)) / p := by rw [hmul]
        _ = (p * (a * (m / p))) / p := by ac_rfl
        _ = a * (m / p) := Nat.mul_div_right _ (by have := hp.1; omega)
    rw [hdiv]
    congr 1
    exact padicVal_mul_of_not_dvd hp ha hdiv_pos hnd
  · have hnpam : ¬ (p ∣ a * m) := fun h => by
      rcases hp.dvd_mul h with h1 | h2
      · exact hnd h1
      · exact hpm h2
    rw [if_neg hnpam, if_neg hpm]
termination_by m
decreasing_by
  exact Nat.div_lt_self hm (by have := hp.1; omega)

private theorem padicVal_pow_mul_of_not_dvd {p e m : Nat}
    (hp : IsPrime p) (hm : 0 < m) (hnd : ¬ (p ∣ m)) :
    padicVal p (p ^ e * m) = e := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    unfold padicVal
    rw [dif_pos hp.1, dif_pos hm, if_neg hnd]
  | succ e ih =>
    have hpow_pos : 0 < p ^ e * m := Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm
    have heq : p ^ (e + 1) * m = p * (p ^ e * m) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [heq]
    unfold padicVal
    rw [dif_pos hp.1, dif_pos (Nat.mul_pos (by have := hp.1; omega) hpow_pos),
      if_pos (Nat.dvd_mul_right p _)]
    rw [Nat.mul_div_right _ (by have := hp.1; omega), ih, Nat.add_comm]

private def exponentsOf (ps : List Nat) (n : Nat) : List Nat :=
  ps.map (fun p => padicVal p n)

private def prodPow : List Nat → List Nat → Nat
  | [], _ => 1
  | _, [] => 1
  | p :: ps, e :: es => p ^ e * prodPow ps es

private theorem prodPow_nil_right : ∀ ps, prodPow ps [] = 1
  | [] => rfl
  | _ :: _ => rfl

private theorem prodPow_pos {ps es : List Nat} (h : ∀ p ∈ ps, 0 < p) :
    0 < prodPow ps es := by
  induction ps generalizing es with
  | nil => simp [prodPow]
  | cons p ps ih =>
    cases es with
    | nil => simp [prodPow]
    | cons e es =>
      exact Nat.mul_pos (Nat.pow_pos (h p (List.mem_cons_self ..)))
        (ih fun q hq => h q (List.mem_cons_of_mem p hq))

private theorem prodPow_smooth {qs es : List Nat} (hpr : ∀ q ∈ qs, IsPrime q) :
    IsSmooth qs (prodPow qs es) := by
  induction qs generalizing es with
  | nil =>
    refine ⟨by simp [prodPow], fun p hp hdvd => ?_⟩
    simp only [prodPow] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.1; omega
  | cons q qs ih =>
    cases es with
    | nil =>
      refine ⟨by simp [prodPow], fun p hp hdvd => ?_⟩
      simp only [prodPow] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.1; omega
    | cons e es =>
      have hq : IsPrime q := hpr q (List.mem_cons_self ..)
      have ih' := ih (es := es) (fun r hr => hpr r (List.mem_cons_of_mem q hr))
      refine ⟨Nat.mul_pos (Nat.pow_pos (by have := hq.1; omega)) ih'.1, fun p hp hdvd => ?_⟩
      rcases hp.dvd_mul hdvd with h1 | h2
      · have hpq : p ∣ q := hp.dvd_pow h1
        rcases hq.2 p hpq with h | h
        · have := hp.1; omega
        · subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (ih'.2 p hp h2)

private theorem prodPow_le_of_pointwise_le :
    ∀ {qs ps es : List Nat} (hlen : qs.length = ps.length),
      (∀ i (hi : i < ps.length), qs[i]'(by omega) ≤ ps[i]'hi) →
      prodPow qs es ≤ prodPow ps es
  | [], [], _, _, _ => Nat.le_refl _
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _ => Nat.le_refl _
  | q :: qs, p :: ps, e :: es, hlen, hle => by
    have hqp : q ≤ p := hle 0 (Nat.zero_lt_succ _)
    have hpow : q ^ e ≤ p ^ e := Nat.pow_le_pow_left hqp e
    have htail : prodPow qs es ≤ prodPow ps es :=
      prodPow_le_of_pointwise_le (by simp at hlen; exact hlen) fun i hi =>
        hle (i + 1) (Nat.succ_lt_succ hi)
    exact Nat.mul_le_mul hpow htail

private theorem not_dvd_prodPow {p : Nat} {qs es : List Nat} (hp : IsPrime p)
    (h : ∀ q ∈ qs, IsPrime q ∧ p ≠ q) : ¬ (p ∣ prodPow qs es) := by
  induction qs generalizing es with
  | nil =>
    intro hdvd
    simp only [prodPow] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.1; omega
  | cons q qs ih =>
    cases es with
    | nil =>
      intro hdvd
      simp only [prodPow] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.1; omega
    | cons e es =>
      intro hdvd
      rcases hp.dvd_mul hdvd with h1 | h2
      · have hqi := h q (List.mem_cons_self ..)
        exact hp.not_dvd_of_ne hqi.1 hqi.2 (hp.dvd_pow h1)
      · exact ih (fun r hr => h r (List.mem_cons_of_mem q hr)) h2

private theorem exponentsOf_prodPow {qs es : List Nat}
    (hinc : qs.Pairwise (· < ·)) (hpr : ∀ q ∈ qs, IsPrime q) (hlen : qs.length = es.length) :
    exponentsOf qs (prodPow qs es) = es := by
  induction qs generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons q qs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      rw [List.pairwise_cons] at hinc
      have hq : IsPrime q := hpr q (List.mem_cons_self ..)
      have hqs_pr : ∀ r ∈ qs, IsPrime r := fun r hr => hpr r (List.mem_cons_of_mem q hr)
      have htail_pos : 0 < prodPow qs es := prodPow_pos fun r hr => by have := (hqs_pr r hr).1; omega
      have hq_ndvd : ¬ (q ∣ prodPow qs es) :=
        not_dvd_prodPow hq fun r hr => ⟨hqs_pr r hr, Nat.ne_of_lt (hinc.1 r hr)⟩
      unfold exponentsOf prodPow
      rw [List.map_cons]
      congr 1
      · exact padicVal_pow_mul_of_not_dvd hq htail_pos hq_ndvd
      · have hmap : qs.map (fun r => padicVal r (q ^ e * prodPow qs es)) =
            qs.map (fun r => padicVal r (prodPow qs es)) := by
          apply List.map_congr_left
          intro r hr
          have hrp : IsPrime r := hqs_pr r hr
          have hr_ndvd : ¬ (r ∣ q ^ e) := fun h =>
            hrp.not_dvd_of_ne hq (Nat.ne_of_gt (hinc.1 r hr)) (hrp.dvd_pow h)
          exact padicVal_mul_of_not_dvd hrp (Nat.pow_pos (by have := hq.1; omega)) htail_pos hr_ndvd
        rw [hmap]
        exact ih hinc.2 hqs_pr (by simp at hlen; exact hlen)

private theorem prodPow_exponentsOf {ps : List Nat} {d : Nat}
    (hinc : ps.Pairwise (· < ·)) (hpr : ∀ p ∈ ps, IsPrime p) (hsm : IsSmooth ps d) :
    prodPow ps (exponentsOf ps d) = d := by
  induction ps generalizing d with
  | nil =>
    exact (eq_one_of_no_prime_dvd hsm.1 fun p hp hdvd => by
      have : p ∈ ([] : List Nat) := hsm.2 p hp hdvd
      contradiction).symm
  | cons p ps ih =>
    rw [List.pairwise_cons] at hinc
    have hp : IsPrime p := hpr p (List.mem_cons_self ..)
    have hps_pr : ∀ q ∈ ps, IsPrime q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    let e := padicVal p d
    have hpe := padicVal_pow_dvd p d hp.1 hsm.1
    let d' := d / p ^ e
    have hd_eq : p ^ e * d' = d := Nat.mul_div_cancel' hpe.1
    have hd'_pos : 0 < d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | hpos
      · rw [h0, Nat.mul_zero] at hd_eq
        have := hsm.1; omega
      · exact hpos
    have hd'_sm : IsSmooth ps d' := by
      refine ⟨hd'_pos, fun q hq hqd' => ?_⟩
      have hqd : q ∣ d := Nat.dvd_trans hqd' ⟨p ^ e, by rw [Nat.mul_comm, hd_eq]⟩
      rcases List.mem_cons.mp (hsm.2 q hq hqd) with rfl | hqps
      · exact absurd hqd' hpe.2
      · exact hqps
    have hexp_eq : exponentsOf ps d = exponentsOf ps d' := by
      unfold exponentsOf
      apply List.map_congr_left
      intro q hq
      have hqp : IsPrime q := hps_pr q hq
      have hq_ndvd : ¬ (q ∣ p ^ e) := fun h =>
        hqp.not_dvd_of_ne hp (Nat.ne_of_gt (hinc.1 q hq)) (hqp.dvd_pow h)
      rw [← hd_eq]
      exact padicVal_mul_of_not_dvd hqp (Nat.pow_pos (by have := hp.1; omega)) hd'_pos hq_ndvd
    unfold exponentsOf prodPow
    rw [List.map_cons]
    change p ^ e * prodPow ps (exponentsOf ps d) = d
    rw [hexp_eq, ih hinc.2 hps_pr hd'_sm, hd_eq]

private theorem pointwise_le_of_inj_le {D C : List Nat} {φ : Nat → Nat}
    (hD_inc : D.Pairwise (· < ·)) (hC_inc : C.Pairwise (· < ·))
    (hlen : C.length = D.length)
    (hinj : ∀ a ∈ D, ∀ b ∈ D, φ a = φ b → a = b)
    (hmem : ∀ d ∈ D, φ d ∈ C)
    (hle : ∀ d ∈ D, φ d ≤ d) :
    ∀ j (hj : j < D.length), C[j]'(by omega) ≤ D[j]'hj := by
  intro j hj
  by_cases hok : C[j]'(by omega) ≤ D[j]'hj
  · exact hok
  · have hlt : D[j]'hj < C[j]'(by omega) := by omega
    let L₁ := (D.take (j + 1)).map φ
    let L₂ := C.take j
    have hnd₁ : L₁.Nodup := by
      have hnd_take : (D.take (j + 1)).Nodup :=
        pairwise_lt_nodup (hD_inc.sublist (List.take_sublist _ _))
      exact nodup_map_of_inj_on hnd_take fun a ha b hb =>
        hinj a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
    have hsub : ∀ y ∈ L₁, y ∈ L₂ := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
      rcases mem_take_iff_exists_getElem.mp hd with ⟨i, hij, hi, rfl⟩
      have hdi_le : D[i]'hi ≤ D[j]'hj := pairwise_lt_getElem_le hD_inc (by omega) hj
      have hφ_lt : φ (D[i]'hi) < C[j]'(by omega) :=
        Nat.lt_of_le_of_lt (Nat.le_trans (hle _ (List.getElem_mem hi)) hdi_le) hlt
      rcases mem_iff_exists_getElem.mp (hmem _ (List.getElem_mem hi)) with ⟨k, hk, hCk⟩
      have hkj : k < j := by
        rcases Nat.lt_or_ge k j with hkl | hge
        · exact hkl
        · have := pairwise_lt_getElem_le hC_inc hge hk
          omega
      exact mem_take_iff_exists_getElem.mpr ⟨k, hkj, hk, hCk⟩
    have hlen_le := nodup_length_le_of_subset hnd₁ hsub
    have hlen₁ : L₁.length = j + 1 := by
      simp [L₁, List.length_map, List.length_take]
      omega
    have hlen₂ : L₂.length = j := by
      simp [L₂, List.length_take]
      omega
    omega

private theorem adjRecipSum_le_of_pointwise_le :
    ∀ {D C : List Nat} (hlen : C.length = D.length),
      (∀ c ∈ C, 0 < c) →
      (∀ j (hj : j < D.length), C[j]'(by omega) ≤ D[j]'hj) →
      PosQ.le (adjRecipSum D) (adjRecipSum C)
  | [], _, _, _, _ => PosQ.zero_le _
  | [_], _, _, _, _ => PosQ.zero_le _
  | a₁ :: a₂ :: t₁, C, hlen, hposC, hle => by
    cases C with
    | nil => simp at hlen
    | cons b₁ tC =>
      cases tC with
      | nil => simp at hlen
      | cons b₂ t₂ =>
        have hb1 : b₁ ≤ a₁ := hle 0 (by simp)
        have hb2 : b₂ ≤ a₂ := hle 1 (by simp)
        have hb1_pos : 0 < b₁ := hposC b₁ (List.mem_cons_self ..)
        have hb2_pos : 0 < b₂ := hposC b₂ (List.mem_cons_of_mem b₁ (List.mem_cons_self ..))
        have hhead : PosQ.le (PosQ.invOrZero (a₁ * a₂)) (PosQ.invOrZero (b₁ * b₂)) :=
          PosQ.invOrZero_anti (Nat.mul_pos hb1_pos hb2_pos) (Nat.mul_le_mul hb1 hb2)
        have htail := adjRecipSum_le_of_pointwise_le (D := a₂ :: t₁) (C := b₂ :: t₂)
          (by simp at hlen ⊢; exact hlen)
          (fun c hc => hposC c (List.mem_cons_of_mem b₁ hc))
          (fun j hj => hle (j + 1) (Nat.succ_lt_succ hj))
        exact PosQ.add_le_add hhead htail

/-! ## Finite geometric-series Euler product bound -/

private def geomPowers (q : Nat) : Nat → List Nat
  | 0 => [1]
  | k + 1 => q ^ (k + 1) :: geomPowers q k

private theorem mem_geomPowers {q e M : Nat} (hle : e ≤ M) :
    q ^ e ∈ geomPowers q M := by
  induction M with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [geomPowers]
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (by omega))

private def smoothBox : List Nat → Nat → List Nat
  | [], _ => [1]
  | q :: qs, M =>
    (geomPowers q M).flatMap (fun a => (smoothBox qs M).map (fun b => a * b))

private theorem lt_two_pow : ∀ e : Nat, e < 2 ^ e
  | 0 => by decide
  | e + 1 => by
    have ih := lt_two_pow e
    rw [Nat.pow_succ]
    omega

private theorem mem_smoothBox_of_prodPow {qs es : List Nat} {M : Nat}
    (hge2 : ∀ q ∈ qs, 2 ≤ q) (hle : prodPow qs es ≤ M) :
    prodPow qs es ∈ smoothBox qs M := by
  induction qs generalizing es with
  | nil => simp [smoothBox, prodPow]
  | cons q qs ih =>
    cases es with
    | nil =>
      simp only [smoothBox, prodPow, List.mem_flatMap, List.mem_map]
      have h1 : (1 : Nat) ∈ smoothBox qs M := by
        have hle' : prodPow qs [] ≤ M := by
          rw [prodPow_nil_right]
          simpa [prodPow] using hle
        have hmem := ih (es := []) (fun r hr => hge2 r (List.mem_cons_of_mem q hr)) hle'
        rwa [prodPow_nil_right] at hmem
      exact ⟨1, by simpa [Nat.pow_zero] using mem_geomPowers (q := q) (e := 0) (M := M) (Nat.zero_le _),
        1, h1, Nat.mul_one 1⟩
    | cons e es =>
      have hq2 : 2 ≤ q := hge2 q (List.mem_cons_self ..)
      have htail_pos : 0 < prodPow qs es :=
        prodPow_pos fun r hr => by have := hge2 r (List.mem_cons_of_mem q hr); omega
      have hqe_le : q ^ e ≤ M := by
        have : q ^ e * 1 ≤ q ^ e * prodPow qs es := Nat.mul_le_mul_left _ htail_pos
        rw [Nat.mul_one] at this
        exact Nat.le_trans this hle
      have he_le : e ≤ M := by
        have h1 : e < 2 ^ e := lt_two_pow e
        have h2 : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq2 e
        omega
      have htail_le : prodPow qs es ≤ M := by
        have hqe_pos : 0 < q ^ e := Nat.pow_pos (by omega)
        have : 1 * prodPow qs es ≤ q ^ e * prodPow qs es := Nat.mul_le_mul_right _ hqe_pos
        rw [Nat.one_mul] at this
        exact Nat.le_trans this hle
      simp only [smoothBox, prodPow, List.mem_flatMap, List.mem_map]
      exact ⟨q ^ e, mem_geomPowers he_le, prodPow qs es,
        ih (fun r hr => hge2 r (List.mem_cons_of_mem q hr)) htail_le, rfl⟩

private theorem sumInvSq_map_mul {a : Nat} (ha : 0 < a) :
    ∀ {B : List Nat}, (∀ b ∈ B, 0 < b) →
      PosQ.eqv (sumInvSq (B.map (fun b => a * b)))
        (PosQ.mul (PosQ.invOrZero (a * a)) (sumInvSq B))
  | [], _ => (PosQ.mul_zero _).symm
  | b :: bs, hB => by
    have hb : 0 < b := hB b (List.mem_cons_self ..)
    have hhead : PosQ.eqv (PosQ.invOrZero ((a * b) * (a * b)))
        (PosQ.mul (PosQ.invOrZero (a * a)) (PosQ.invOrZero (b * b))) := by
      have : (a * b) * (a * b) = (a * a) * (b * b) := by ac_rfl
      rw [this]
      exact PosQ.invOrZero_mul (Nat.mul_pos ha ha) (Nat.mul_pos hb hb)
    have htail := sumInvSq_map_mul ha (B := bs) (fun x hx => hB x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, sumInvSq]
    exact PosQ.eqv_trans (PosQ.add_eqv_add hhead htail) (PosQ.mul_add _ _ _).symm

private theorem sumInvSq_flatMap_mul {A B : List Nat}
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    PosQ.eqv (sumInvSq (A.flatMap (fun a => B.map (fun b => a * b))))
      (PosQ.mul (sumInvSq A) (sumInvSq B)) := by
  induction A with
  | nil =>
    simp [sumInvSq, PosQ.eqv, PosQ.mul, PosQ.zero]
  | cons a as ih =>
    have ha : 0 < a := hA a (List.mem_cons_self ..)
    simp only [List.flatMap_cons, sumInvSq]
    refine PosQ.eqv_trans (sumInvSq_append _ _) ?_
    refine PosQ.eqv_trans
      (PosQ.add_eqv_add (sumInvSq_map_mul ha hB)
        (ih fun x hx => hA x (List.mem_cons_of_mem a hx))) ?_
    exact (PosQ.add_mul _ _ _).symm

private theorem geomPowers_pos {q M : Nat} (hq : 0 < q) :
    ∀ a ∈ geomPowers q M, 0 < a := by
  induction M with
  | zero => simp [geomPowers]
  | succ M ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | htail
    · exact Nat.pow_pos hq
    · exact ih a htail

private theorem smoothBox_pos {qs : List Nat} {M : Nat} (hqs : ∀ q ∈ qs, 0 < q) :
    ∀ a ∈ smoothBox qs M, 0 < a := by
  induction qs with
  | nil => simp [smoothBox]
  | cons q qs ih =>
    intro a ha
    simp only [smoothBox, List.mem_flatMap, List.mem_map] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    exact Nat.mul_pos
      (geomPowers_pos (hqs q (List.mem_cons_self ..)) x hx)
      (ih (fun r hr => hqs r (List.mem_cons_of_mem q hr)) y hy)

private theorem geomPowers_telescoping {q : Nat} (hq : 2 ≤ q) (M : Nat) :
    PosQ.eqv
      (PosQ.add
        (PosQ.mul (PosQ.ofNat (q * q - 1)) (sumInvSq (geomPowers q M)))
        (PosQ.invOrZero ((q * q) ^ M)))
      (PosQ.ofNat (q * q)) := by
  have hr4 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  have hr_pos : 0 < q * q := by omega
  induction M with
  | zero =>
    simp only [geomPowers, sumInvSq, Nat.pow_zero]
    rw [PosQ.invOrZero_pos (by decide)]
    unfold PosQ.eqv PosQ.add PosQ.mul PosQ.ofNat PosQ.zero
    dsimp only
    omega
  | succ M ih =>
    simp only [geomPowers, sumInvSq]
    have hpow_eq : q ^ (M + 1) * q ^ (M + 1) = (q * q) ^ (M + 1) := by
      have haux : ∀ k, q ^ k * q ^ k = (q * q) ^ k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ik =>
          rw [Nat.pow_succ, Nat.pow_succ]
          calc q ^ k * q * (q ^ k * q) = (q ^ k * q ^ k) * (q * q) := by ac_rfl
            _ = (q * q) ^ k * (q * q) := by rw [ik]
      exact haux (M + 1)
    rw [hpow_eq]
    let t := PosQ.invOrZero ((q * q) ^ (M + 1))
    let S := sumInvSq (geomPowers q M)
    let r1 := PosQ.ofNat (q * q - 1)
    have h1 : PosQ.eqv (PosQ.add (PosQ.mul r1 (PosQ.add t S)) t)
        (PosQ.add (PosQ.mul r1 S) (PosQ.add (PosQ.mul r1 t) t)) := by
      refine PosQ.eqv_trans (PosQ.add_eqv_add (PosQ.mul_add r1 t S) (PosQ.eqv_refl t)) ?_
      refine PosQ.eqv_trans (PosQ.add_assoc _ _ _) ?_
      refine PosQ.eqv_trans (PosQ.add_comm _ _) ?_
      refine PosQ.eqv_trans (PosQ.add_assoc _ _ _) ?_
      exact PosQ.add_eqv_add (PosQ.eqv_refl _) (PosQ.add_comm _ _)
    have h2 : PosQ.eqv (PosQ.add (PosQ.mul r1 t) t) (PosQ.invOrZero ((q * q) ^ M)) := by
      have h2a : PosQ.eqv (PosQ.add (PosQ.mul r1 t) t)
          (PosQ.mul (PosQ.add r1 (PosQ.ofNat 1)) t) := by
        refine PosQ.eqv_trans
          (PosQ.add_eqv_add (PosQ.eqv_refl _) (PosQ.one_mul t).symm) ?_
        exact (PosQ.add_mul r1 PosQ.one t).symm
      have h2b : PosQ.eqv (PosQ.add r1 (PosQ.ofNat 1)) (PosQ.ofNat (q * q)) := by
        have heq : q * q - 1 + 1 = q * q := by omega
        simpa [r1, heq] using PosQ.ofNat_add (q * q - 1) 1
      have hpow_split : (q * q) ^ (M + 1) = (q * q) * (q * q) ^ M := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h2c : PosQ.eqv (PosQ.mul (PosQ.ofNat (q * q)) t) (PosQ.invOrZero ((q * q) ^ M)) := by
        simp only [t, hpow_split]
        exact PosQ.ofNat_mul_inv hr_pos (Nat.pow_pos hr_pos)
      exact PosQ.eqv_trans h2a (PosQ.eqv_trans (PosQ.mul_eqv_mul h2b (PosQ.eqv_refl t)) h2c)
    exact PosQ.eqv_trans h1 (PosQ.eqv_trans (PosQ.add_eqv_add (PosQ.eqv_refl _) h2) ih)

private theorem sumInvSq_geomPowers_le {q : Nat} (hq : 2 ≤ q) (M : Nat) :
    PosQ.le (sumInvSq (geomPowers q M)) (PosQ.eulerFactor q) := by
  have htel := geomPowers_telescoping hq M
  have hmul_le : PosQ.le (PosQ.mul (PosQ.ofNat (q * q - 1)) (sumInvSq (geomPowers q M)))
      (PosQ.ofNat (q * q)) :=
    PosQ.le_trans (PosQ.le_add_right _ _) (PosQ.le_of_eqv htel)
  unfold PosQ.eulerFactor
  rw [dif_pos hq]
  have hq4 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  exact PosQ.le_mk_of_mul_le (by omega) hmul_le

private theorem sumInvSq_smoothBox_le {qs : List Nat} (hge2 : ∀ q ∈ qs, 2 ≤ q) (M : Nat) :
    PosQ.le (sumInvSq (smoothBox qs M)) (eulerProd qs) := by
  induction qs with
  | nil =>
    simp only [smoothBox, sumInvSq, eulerProd]
    rw [PosQ.invOrZero_pos (by decide)]
    exact PosQ.le_of_eqv (PosQ.add_zero PosQ.one)
  | cons q qs ih =>
    have hq2 : 2 ≤ q := hge2 q (List.mem_cons_self ..)
    have hqs2 : ∀ r ∈ qs, 2 ≤ r := fun r hr => hge2 r (List.mem_cons_of_mem q hr)
    simp only [smoothBox, eulerProd]
    have hflat := sumInvSq_flatMap_mul
      (geomPowers_pos (q := q) (M := M) (by omega))
      (smoothBox_pos (M := M) fun r hr => by have := hqs2 r hr; omega)
    exact PosQ.le_trans (PosQ.le_of_eqv hflat)
      (PosQ.mul_le_mul (sumInvSq_geomPowers_le hq2 M) (ih hqs2))

private theorem sumInvSq_le_of_nodup_subset {U B : List Nat}
    (hnd : U.Nodup) (hsub : ∀ u ∈ U, u ∈ B) :
    PosQ.le (sumInvSq U) (sumInvSq B) := by
  induction U generalizing B with
  | nil => exact PosQ.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases exists_append_of_mem (hsub a (List.mem_cons_self ..)) with ⟨l₁, l₂, rfl⟩
    have hsub' : ∀ x ∈ as, x ∈ l₁ ++ l₂ := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hm : x ∈ l₁ ++ a :: l₂ := hsub x (List.mem_cons_of_mem a hx)
      rw [List.mem_append, List.mem_cons] at hm
      rw [List.mem_append]
      rcases hm with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h2
    have htail := ih hnd.2 hsub'
    have hB_eqv : PosQ.eqv
        (PosQ.add (PosQ.invOrZero (a * a)) (sumInvSq (l₁ ++ l₂)))
        (sumInvSq (l₁ ++ a :: l₂)) := by
      refine PosQ.eqv_trans
        (PosQ.add_eqv_add (PosQ.eqv_refl _) (sumInvSq_append l₁ l₂)) ?_
      refine PosQ.eqv_trans (PosQ.add_assoc _ _ _).symm ?_
      refine PosQ.eqv_trans
        (PosQ.add_eqv_add (PosQ.add_comm _ _) (PosQ.eqv_refl _)) ?_
      refine PosQ.eqv_trans (PosQ.add_assoc _ _ _) ?_
      exact (sumInvSq_append l₁ (a :: l₂)).symm
    exact PosQ.le_trans
      (PosQ.add_le_add (PosQ.le_refl _) htail)
      (PosQ.le_of_eqv hB_eqv)

private def listMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listMax as)

private theorem le_listMax {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ listMax l := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | hbs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hbs) (Nat.le_max_right _ _)

/-- Finite Euler-product bound: for any strictly increasing list of primes `qs` and any
duplicate-free list `U` of `qs`-smooth integers, `∑_{u ∈ U} 1/u^2 ≤ ∏_{q ∈ qs} q^2/(q^2 - 1)`. -/
theorem sumInvSq_le_eulerProd {qs U : List Nat}
    (hqs_inc : qs.Pairwise (· < ·)) (hqs_pr : ∀ q ∈ qs, IsPrime q)
    (hU_nd : U.Nodup) (hU_sm : ∀ u ∈ U, IsSmooth qs u) :
    PosQ.le (sumInvSq U) (eulerProd qs) := by
  let M := listMax U
  have hsub : ∀ u ∈ U, u ∈ smoothBox qs M := by
    intro u hu
    have hsm := hU_sm u hu
    have hrepr : prodPow qs (exponentsOf qs u) = u := prodPow_exponentsOf hqs_inc hqs_pr hsm
    rw [← hrepr]
    apply mem_smoothBox_of_prodPow (fun q hq => (hqs_pr q hq).1)
    rw [hrepr]
    exact le_listMax hu
  exact PosQ.le_trans (sumInvSq_le_of_nodup_subset hU_nd hsub)
    (sumInvSq_smoothBox_le (fun q hq => (hqs_pr q hq).1) M)

/-! ## General smooth-reciprocal lower bound theorem -/

/-- Sorted list of distinct prime divisors of `x`. -/
def primeDivisors (x : Nat) : List Nat :=
  (divisorsList x).filter isPrimeBool

private theorem pairwise_primeDivisors (x : Nat) : (primeDivisors x).Pairwise (· < ·) :=
  (pairwise_divisorsList x).filter _

private theorem mem_primeDivisors_iff {x p : Nat} (hx : 0 < x) :
    p ∈ primeDivisors x ↔ IsPrime p ∧ p ∣ x := by
  unfold primeDivisors
  rw [List.mem_filter, mem_divisorsList_iff hx, isPrimeBool_iff, and_comm]

/-- General smooth-reciprocal lower bound for `adjacentDivisorRatio`:
if `x ≥ 2` has at most `qs.length` distinct prime divisors, each dominated componentwise by the
strictly increasing prime list `qs`, `U0` is a nonempty strictly increasing prefix of `qs`-smooth
integers ending at `uLast < nextSmooth` that captures every `qs`-smooth integer below `nextSmooth`,
and `adjRecipSum U0 + 1 / (uLast * nextSmooth) + eulerProd qs < 1 / (m + 1) + sumInvSq U0`,
then `m < adjacentDivisorRatio x`. -/
theorem smooth_reciprocal_bound
    {x m uLast nextSmooth : Nat} {qs U0 : List Nat}
    (hx : 2 ≤ x)
    (hqs_inc : qs.Pairwise (· < ·))
    (hqs_pr : ∀ q ∈ qs, IsPrime q)
    (hplen : (primeDivisors x).length ≤ qs.length)
    (hpdom : ∀ i (hi : i < (primeDivisors x).length),
      qs[i]'(Nat.lt_of_lt_of_le hi hplen) ≤ (primeDivisors x)[i]'hi)
    (hU0_inc : U0.Pairwise (· < ·))
    (hU0_last : U0.getLast? = some uLast)
    (hU0_sm : ∀ u ∈ U0, IsSmooth qs u)
    (huLast_lt : uLast < nextSmooth)
    (hprefix : ∀ y, IsSmooth qs y → y < nextSmooth → y ∈ U0)
    (hcert : PosQ.lt
      (PosQ.add (PosQ.add (adjRecipSum U0) (PosQ.invOrZero (uLast * nextSmooth))) (eulerProd qs))
      (PosQ.add (PosQ.invOrZero (m + 1)) (sumInvSq U0))) :
    m < adjacentDivisorRatio x := by
  have hx0 : 0 < x := by omega
  let ps := primeDivisors x
  let D := divisorsList x
  have hps_inc : ps.Pairwise (· < ·) := pairwise_primeDivisors x
  have hps_pr : ∀ p ∈ ps, IsPrime p := fun p hp => ((mem_primeDivisors_iff hx0).mp hp).1
  let qs' := qs.take ps.length
  have hqs'_len : qs'.length = ps.length := by
    simp [qs', ps, List.length_take]; omega
  have hqs'_sub : ∀ q ∈ qs', q ∈ qs := fun q hq => List.mem_of_mem_take hq
  have hqs'_inc : qs'.Pairwise (· < ·) := hqs_inc.sublist (List.take_sublist _ _)
  have hqs'_pr : ∀ q ∈ qs', IsPrime q := fun q hq => hqs_pr q (hqs'_sub q hq)
  let φ : Nat → Nat := fun d => prodPow qs' (exponentsOf ps d)
  have hD_sm : ∀ d ∈ D, IsSmooth ps d := by
    intro d hd
    refine ⟨pos_of_mem_divisorsList hx0 hd, fun p hp hpd => ?_⟩
    exact (mem_primeDivisors_iff hx0).mpr ⟨hp, Nat.dvd_trans hpd ((mem_divisorsList_iff hx0).mp hd)⟩
  have hφ_sm : ∀ d ∈ D, IsSmooth qs (φ d) := by
    intro d _
    have hsm' := prodPow_smooth (es := exponentsOf ps d) hqs'_pr
    exact ⟨hsm'.1, fun p hp hpd => hqs'_sub p (hsm'.2 p hp hpd)⟩
  have hφ_le : ∀ d ∈ D, φ d ≤ d := by
    intro d hd
    have hrepr := prodPow_exponentsOf hps_inc hps_pr (hD_sm d hd)
    calc φ d = prodPow qs' (exponentsOf ps d) := rfl
      _ ≤ prodPow ps (exponentsOf ps d) := by
        apply prodPow_le_of_pointwise_le hqs'_len
        intro i hi
        have hget : qs'[i]'(by omega) = qs[i]'(Nat.lt_of_lt_of_le hi hplen) :=
          List.getElem_take
        rw [hget]
        exact hpdom i hi
      _ = d := hrepr
  have hφ_inj : ∀ a ∈ D, ∀ b ∈ D, φ a = φ b → a = b := by
    intro a ha b hb hfab
    have hexp_len : ∀ d, qs'.length = (exponentsOf ps d).length := by
      intro d; simp [exponentsOf, hqs'_len]
    have hea : exponentsOf qs' (φ a) = exponentsOf ps a :=
      exponentsOf_prodPow hqs'_inc hqs'_pr (hexp_len a)
    have heb : exponentsOf qs' (φ b) = exponentsOf ps b :=
      exponentsOf_prodPow hqs'_inc hqs'_pr (hexp_len b)
    have heq : exponentsOf ps a = exponentsOf ps b := by
      rw [← hea, ← heb, hfab]
    rw [← prodPow_exponentsOf hps_inc hps_pr (hD_sm a ha),
      ← prodPow_exponentsOf hps_inc hps_pr (hD_sm b hb), heq]
  let C := sortList (D.map φ)
  have hD_inc : D.Pairwise (· < ·) := pairwise_divisorsList x
  have hC_nd : (D.map φ).Nodup := nodup_map_of_inj_on (pairwise_lt_nodup hD_inc) hφ_inj
  have hC_inc : C.Pairwise (· < ·) := pairwise_sortList hC_nd
  have hC_len : C.length = D.length := by simp [C, sortList_length]
  have hC_sm : ∀ c ∈ C, IsSmooth qs c := by
    intro c hc
    rcases List.mem_map.mp ((mem_sortList c _).mp hc) with ⟨d, hd, rfl⟩
    exact hφ_sm d hd
  have hC_pos : ∀ c ∈ C, 0 < c := fun c hc => (hC_sm c hc).1
  have hstep2 : PosQ.le (adjRecipSum D) (adjRecipSum C) := by
    apply adjRecipSum_le_of_pointwise_le hC_len hC_pos
    exact pointwise_le_of_inj_le hD_inc hC_inc hC_len hφ_inj
      (fun d hd => (mem_sortList _ _).mpr (List.mem_map_of_mem hd)) hφ_le
  let R := C.filter (fun y => decide (nextSmooth ≤ y))
  have hR_inc : R.Pairwise (· < ·) := hC_inc.filter _
  have hR_ge : ∀ y ∈ R, nextSmooth ≤ y := by
    intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2
  have hR_sm : ∀ y ∈ R, IsSmooth qs y := fun y hy => hC_sm y (List.mem_filter.mp hy).1
  have huLast_mem : uLast ∈ U0 := List.mem_of_getLast? hU0_last
  have huLast_pos : 0 < uLast := (hU0_sm uLast huLast_mem).1
  have hnext_pos : 0 < nextSmooth := by omega
  have hU0_le_last : ∀ u ∈ U0, u ≤ uLast := by
    intro u hu
    rcases mem_iff_exists_getElem.mp hu with ⟨i, hi, rfl⟩
    have hne : U0 ≠ [] := by
      intro hemp; subst hemp; simp at hU0_last
    have hlen_pos : 0 < U0.length := by
      cases hU : U0 with
      | nil => exact absurd hU hne
      | cons _ _ => exact Nat.succ_pos _
    have hlast_eq : U0[U0.length - 1]'(Nat.sub_lt hlen_pos (by decide)) = uLast := by
      have h1 := List.getLast?_eq_some_getLast hne
      rw [hU0_last] at h1
      have h2 := Option.some.inj h1
      rw [h2, List.getLast_eq_getElem]
    rw [← hlast_eq]
    exact pairwise_lt_getElem_le hU0_inc (by omega) (Nat.sub_lt hlen_pos (by decide))
  have hU_inc : (U0 ++ R).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hU0_inc, hR_inc, fun u hu r hr => ?_⟩
    have h1 := hU0_le_last u hu
    have h2 := hR_ge r hr
    omega
  have hC_sub_U : List.Sublist C (U0 ++ R) := by
    apply pairwise_lt_sublist_of_subset hC_inc hU_inc
    intro c hc
    rw [List.mem_append]
    by_cases hlt : c < nextSmooth
    · exact Or.inl (hprefix c (hC_sm c hc) hlt)
    · exact Or.inr (List.mem_filter.mpr ⟨hc, decide_eq_true (by omega)⟩)
  have hU_sm : ∀ u ∈ U0 ++ R, IsSmooth qs u := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hU0_sm u h1
    · exact hR_sm u h2
  have hstep3 : PosQ.le (adjRecipSum C) (adjRecipSum (U0 ++ R)) :=
    adjRecipSum_le_of_sublist hC_sub_U hU_inc (fun u hu => (hU_sm u hu).1)
  have hstep4 := adjRecipSum_append_bound hU0_last huLast_pos hnext_pos hR_inc hR_ge
  have hstep5 : PosQ.le (PosQ.add (sumInvSq R) (sumInvSq U0)) (eulerProd qs) := by
    have heqv : PosQ.eqv (PosQ.add (sumInvSq R) (sumInvSq U0)) (sumInvSq (U0 ++ R)) :=
      PosQ.eqv_trans (PosQ.add_comm _ _) (sumInvSq_append U0 R).symm
    exact PosQ.le_trans (PosQ.le_of_eqv heqv)
      (sumInvSq_le_eulerProd hqs_inc hqs_pr (pairwise_lt_nodup hU_inc) hU_sm)
  let ratioQ : PosQ := ⟨adjacentProductSum D, x ^ 2, Nat.pow_pos hx0⟩
  have hratio_le :
      PosQ.le ratioQ
        (PosQ.add (PosQ.add (adjRecipSum U0) (PosQ.invOrZero (uLast * nextSmooth))) (sumInvSq R)) :=
    PosQ.le_trans (PosQ.le_of_eqv (adjRecipSum_divisorsList_eqv hx0))
      (PosQ.le_trans hstep2 (PosQ.le_trans hstep3 hstep4))
  have hadd_le :
      PosQ.le (PosQ.add ratioQ (sumInvSq U0))
        (PosQ.add (PosQ.add (adjRecipSum U0) (PosQ.invOrZero (uLast * nextSmooth))) (eulerProd qs)) := by
    refine PosQ.le_trans (PosQ.add_le_add hratio_le (PosQ.le_refl _)) ?_
    refine PosQ.le_trans (PosQ.le_of_eqv (PosQ.add_assoc _ _ _)) ?_
    exact PosQ.add_le_add (PosQ.le_refl _) hstep5
  have hlt_add :
      PosQ.lt (PosQ.add ratioQ (sumInvSq U0)) (PosQ.add (PosQ.invOrZero (m + 1)) (sumInvSq U0)) :=
    PosQ.lt_of_le_of_lt hadd_le hcert
  have hlt_ratio : PosQ.lt ratioQ (PosQ.invOrZero (m + 1)) :=
    PosQ.lt_of_add_lt_add_right hlt_add
  rw [PosQ.invOrZero_pos (Nat.succ_pos m)] at hlt_ratio
  unfold PosQ.lt at hlt_ratio
  dsimp only [ratioQ] at hlt_ratio
  rw [Nat.one_mul] at hlt_ratio
  have hspos := adjacentProductSum_divisorsList_pos hx
  rw [adjacentDivisorRatio_eq_div, if_neg (Nat.ne_of_gt hspos)]
  have hge_div : m + 1 ≤ x ^ 2 / adjacentProductSum (divisorsList x) :=
    nat_le_div_of_mul_le hspos (by rw [Nat.mul_comm]; exact Nat.le_of_lt hlt_ratio)
  omega

/-! ## Squarefree divisors and finite kernel certificate checkers -/

private def mergeStep (mergeTail : List Nat → List Nat) (x : Nat) : List Nat → List Nat
  | [] => x :: mergeTail []
  | y :: ys =>
    if x ≤ y then x :: mergeTail (y :: ys)
    else y :: mergeStep mergeTail x ys

private def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeStep (mergeSorted xs) x ys

private theorem mem_mergeStep {mergeTail : List Nat → List Nat} {x z : Nat} {ys : List Nat}
    (htail : ∀ ys', z ∈ mergeTail ys' ↔ z ∈ mergeTail [] ∨ z ∈ ys') :
    z ∈ mergeStep mergeTail x ys ↔ z = x ∨ z ∈ mergeTail [] ∨ z ∈ ys := by
  induction ys with
  | nil => simp [mergeStep]
  | cons y ys ih =>
    unfold mergeStep
    split
    · rw [List.mem_cons, htail]
    · rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | rfl | h | h)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (rfl | h | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr h))

private theorem mem_mergeSorted (xs ys : List Nat) (z : Nat) :
    z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeSorted]
  | cons x xs ih =>
    unfold mergeSorted
    have htail : ∀ ys', z ∈ mergeSorted xs ys' ↔ z ∈ mergeSorted xs [] ∨ z ∈ ys' := by
      intro ys'
      rw [ih ys', ih []]
      simp
    rw [mem_mergeStep htail, ih []]
    simp [List.mem_cons, or_assoc]

private def sqfreeDivisors : List Nat → List Nat
  | [] => [1]
  | p :: ps =>
    let ds := sqfreeDivisors ps
    mergeSorted ds (ds.map (p * ·))

private theorem mem_sqfreeDivisors_iff {ps : List Nat}
    (hinc : ps.Pairwise (· < ·)) (hpr : ∀ p ∈ ps, IsPrime p) (d : Nat) :
    d ∈ sqfreeDivisors ps ↔ d ∣ listProd ps := by
  induction ps generalizing d with
  | nil =>
    simp only [sqfreeDivisors, listProd, List.mem_singleton]
    exact ⟨fun h => h ▸ Nat.dvd_refl 1, Nat.eq_one_of_dvd_one⟩
  | cons p ps ih =>
    rw [List.pairwise_cons] at hinc
    have hp : IsPrime p := hpr p (List.mem_cons_self ..)
    have hps_pr : ∀ q ∈ ps, IsPrime q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    simp only [sqfreeDivisors, listProd, mem_mergeSorted, List.mem_map]
    constructor
    · rintro (hd | ⟨e, he, rfl⟩)
      · exact Nat.dvd_trans ((ih hinc.2 hps_pr d).mp hd) (Nat.dvd_mul_left _ p)
      · exact Nat.mul_dvd_mul_left p ((ih hinc.2 hps_pr e).mp he)
    · intro hdvd
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨e, rfl⟩
        have hed : e ∣ listProd ps :=
          Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) hdvd
        exact Or.inr ⟨e, (ih hinc.2 hps_pr e).mpr hed, rfl⟩
      · have hcop : Nat.Coprime d p := by
          rw [Nat.coprime_comm]
          exact hp.coprime_of_not_dvd hpd
        exact Or.inl ((ih hinc.2 hps_pr d).mpr (hcop.dvd_of_dvd_mul_left hdvd))

private def adjSumAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | [_] => acc
  | a :: b :: t => adjSumAux (acc + a * b) (b :: t)

private theorem adjSumAux_eq (acc : Nat) :
    ∀ l, adjSumAux acc l = acc + adjacentProductSum l
  | [] => by simp [adjSumAux, adjacentProductSum_nil]
  | [_] => by simp [adjSumAux, adjacentProductSum_singleton]
  | a :: b :: t => by
    rw [adjSumAux, adjacentProductSum_cons_cons, adjSumAux_eq, Nat.add_assoc]

private def allRangeFuel (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, len => len == 0 || (len == 1 && p lo)
  | d + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then p lo
    else
      let half := len / 2
      allRangeFuel p d lo half && allRangeFuel p d (lo + half) (len - half)

private theorem allRangeFuel_true (p : Nat → Bool) :
    ∀ d lo len, allRangeFuel p d lo len = true → ∀ x, lo ≤ x → x < lo + len → p x = true
  | 0, lo, len, h, x, hlo, hhi => by
    simp only [allRangeFuel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with rfl | ⟨rfl, hp⟩
    · omega
    · have : x = lo := by omega
      subst this; exact hp
  | d + 1, lo, len, h, x, hlo, hhi => by
    unfold allRangeFuel at h
    split at h
    · rename_i h0
      have : len = 0 := beq_iff_eq.mp h0
      omega
    · split at h
      · rename_i h1
        have : len = 1 := beq_iff_eq.mp h1
        have : x = lo := by omega
        subst this; exact h
      · simp only [Bool.and_eq_true] at h
        by_cases hlt : x < lo + len / 2
        · exact allRangeFuel_true p d lo (len / 2) h.1 x hlo hlt
        · exact allRangeFuel_true p d (lo + len / 2) (len - len / 2) h.2 x (by omega) (by omega)

private def stripFactorFuel : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | fuel + 1, p, n =>
    if n % p == 0 then stripFactorFuel fuel p (n / p) else n

private theorem stripFactorFuel_complete :
    ∀ fuel q n, 2 ≤ q → 0 < n → n < 2 ^ fuel →
      0 < stripFactorFuel fuel q n ∧ stripFactorFuel fuel q n ∣ n ∧
      ¬ (q ∣ stripFactorFuel fuel q n)
  | 0, _, n, _, hn, hlt => by simp at hlt; omega
  | fuel + 1, q, n, hq, hn, hlt => by
    unfold stripFactorFuel
    split
    · rename_i hmod
      have hqd : q ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp hmod)
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
      have hpos : 0 < n / q := by
        rcases Nat.eq_zero_or_pos (n / q) with h0 | hp
        · rw [h0, Nat.mul_zero] at hmul; omega
        · exact hp
      have hlt' : n / q < 2 ^ fuel := by
        have h2 : 2 * (n / q) ≤ q * (n / q) := Nat.mul_le_mul_right (n / q) hq
        rw [Nat.pow_succ] at hlt
        omega
      have ih := stripFactorFuel_complete fuel q (n / q) hq hpos hlt'
      exact ⟨ih.1, Nat.dvd_trans ih.2.1 ⟨q, by rw [Nat.mul_comm, hmul]⟩, ih.2.2⟩
    · rename_i hmod
      have hnd : ¬ (q ∣ n) := fun hd => hmod (beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd))
      exact ⟨hn, Nat.dvd_refl n, hnd⟩

private theorem stripFactorFuel_sound :
    ∀ fuel q n p, IsPrime q → IsPrime p → p ∣ n →
      p = q ∨ p ∣ stripFactorFuel fuel q n
  | 0, _, _, _, _, _, hdvd => Or.inr hdvd
  | fuel + 1, q, n, p, hq, hp, hdvd => by
    unfold stripFactorFuel
    split
    · rename_i hmod
      have hqd : q ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp hmod)
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
      rw [← hmul] at hdvd
      rcases hp.dvd_mul hdvd with h1 | h2
      · rcases hq.2 p h1 with h | h
        · have := hp.1; omega
        · exact Or.inl h
      · exact stripFactorFuel_sound fuel q (n / q) p hq hp h2
    · exact Or.inr hdvd

private def isSmoothBool (fuel : Nat) (qs : List Nat) (n : Nat) : Bool :=
  if n == 0 then false
  else (qs.foldl (fun acc q => stripFactorFuel fuel q acc) n) == 1

private theorem isSmoothBool_of_isSmooth {fuel : Nat} {qs : List Nat} {n : Nat}
    (hge2 : ∀ q ∈ qs, 2 ≤ q) (hsm : IsSmooth qs n) (hlt : n < 2 ^ fuel) :
    isSmoothBool fuel qs n = true := by
  unfold isSmoothBool
  have hne : (n == 0) = false := by
    have := hsm.1
    cases n with
    | zero => omega
    | succ _ => rfl
  rw [hne, if_neg (by decide), beq_iff_eq]
  suffices h : ∀ (qs : List Nat) (n : Nat), (∀ q ∈ qs, 2 ≤ q) → IsSmooth qs n → n < 2 ^ fuel →
      qs.foldl (fun acc q => stripFactorFuel fuel q acc) n = 1 from
    h qs n hge2 hsm hlt
  intro qs
  induction qs with
  | nil =>
    intro n _ hsm _
    exact eq_one_of_no_prime_dvd hsm.1 fun p hp hpd => by
      have : p ∈ ([] : List Nat) := hsm.2 p hp hpd
      contradiction
  | cons q qs ih =>
    intro n hge2 hsm hlt
    have hq2 : 2 ≤ q := hge2 q (List.mem_cons_self ..)
    have hst := stripFactorFuel_complete fuel q n hq2 hsm.1 hlt
    let n' := stripFactorFuel fuel q n
    have hle : n' ≤ n := Nat.le_of_dvd hsm.1 hst.2.1
    have hsm' : IsSmooth qs n' := by
      refine ⟨hst.1, fun p hp hpd => ?_⟩
      rcases List.mem_cons.mp (hsm.2 p hp (Nat.dvd_trans hpd hst.2.1)) with rfl | hqps
      · exact absurd hpd hst.2.2
      · exact hqps
    exact ih n' (fun r hr => hge2 r (List.mem_cons_of_mem q hr)) hsm' (Nat.lt_of_le_of_lt hle hlt)

private theorem isSmooth_of_isSmoothBool {fuel : Nat} {qs : List Nat} {n : Nat}
    (hpr : ∀ q ∈ qs, IsPrime q) (h : isSmoothBool fuel qs n = true) :
    IsSmooth qs n := by
  unfold isSmoothBool at h
  split at h
  · contradiction
  · rename_i hne
    have hn0 : 0 < n := by
      cases n with
      | zero => simp at hne
      | succ _ => exact Nat.succ_pos _
    have hfold : qs.foldl (fun acc q => stripFactorFuel fuel q acc) n = 1 := beq_iff_eq.mp h
    refine ⟨hn0, fun p hp hpd => ?_⟩
    suffices hs : ∀ (qs : List Nat) (n : Nat), (∀ q ∈ qs, IsPrime q) → p ∣ n →
        qs.foldl (fun acc q => stripFactorFuel fuel q acc) n = 1 → p ∈ qs from
      hs qs n hpr hpd hfold
    intro qs
    induction qs with
    | nil =>
      intro n _ hpd h1
      simp only [List.foldl_nil] at h1
      subst h1
      have := Nat.le_of_dvd (by decide) hpd
      have := hp.1; omega
    | cons q qs ih =>
      intro n hpr hpd h1
      simp only [List.foldl_cons] at h1
      rcases stripFactorFuel_sound fuel q n p (hpr q (List.mem_cons_self ..)) hp hpd with rfl | hpd'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (ih _ (fun r hr => hpr r (List.mem_cons_of_mem q hr)) hpd' h1)

private theorem index_dom_of_primes_complete {m : Nat} {qs ps : List Nat}
    (hqs_inc : qs.Pairwise (· < ·))
    (hps_inc : ps.Pairwise (· < ·))
    (hps_pr : ∀ p ∈ ps, IsPrime p)
    (hps_ge : ∀ p ∈ ps, m + 1 ≤ p)
    (hcomp : ∀ p, IsPrime p → m + 1 ≤ p → (∃ q ∈ qs, p < q) → p ∈ qs) :
    ∀ i (hi1 : i < qs.length) (hi2 : i < ps.length), qs[i]'hi1 ≤ ps[i]'hi2 := by
  intro i
  induction i with
  | zero =>
    intro hi1 hi2
    by_cases hok : qs[0]'hi1 ≤ ps[0]'hi2
    · exact hok
    · have hlt : ps[0]'hi2 < qs[0]'hi1 := by omega
      have hmem : ps[0]'hi2 ∈ qs :=
        hcomp (ps[0]'hi2) (hps_pr _ (List.getElem_mem hi2)) (hps_ge _ (List.getElem_mem hi2))
          ⟨qs[0]'hi1, List.getElem_mem hi1, hlt⟩
      rcases mem_iff_exists_getElem.mp hmem with ⟨j, hj, hqj⟩
      have h0j : qs[0]'hi1 ≤ qs[j]'hj := pairwise_lt_getElem_le hqs_inc (Nat.zero_le j) hj
      omega
  | succ i ih =>
    intro hi1 hi2
    have hprev := ih (Nat.lt_trans (Nat.lt_succ_self i) hi1) (Nat.lt_trans (Nat.lt_succ_self i) hi2)
    have hstep : ps[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi2) < ps[i + 1]'hi2 :=
      pairwise_lt_getElem_lt hps_inc (Nat.lt_succ_self i) hi2
    by_cases hok : qs[i + 1]'hi1 ≤ ps[i + 1]'hi2
    · exact hok
    · have hlt : ps[i + 1]'hi2 < qs[i + 1]'hi1 := by omega
      have hmem : ps[i + 1]'hi2 ∈ qs :=
        hcomp (ps[i + 1]'hi2) (hps_pr _ (List.getElem_mem hi2)) (hps_ge _ (List.getElem_mem hi2))
          ⟨qs[i + 1]'hi1, List.getElem_mem hi1, hlt⟩
      rcases mem_iff_exists_getElem.mp hmem with ⟨j, hj, hqj⟩
      have hij : i < j := by
        rcases Nat.lt_or_ge i j with hlt' | hge
        · exact hlt'
        · have := pairwise_lt_getElem_le hqs_inc hge (Nat.lt_trans (Nat.lt_succ_self i) hi1)
          omega
      have hjlt : j < i + 1 := by
        rcases Nat.lt_or_ge j (i + 1) with hlt' | hge
        · exact hlt'
        · have := pairwise_lt_getElem_le hqs_inc hge hj
          omega
      omega

private theorem listProd_le_of_prefix_dom {qs ps : List Nat}
    (hqs_le : qs.length ≤ ps.length)
    (hpos : ∀ p ∈ ps, 0 < p)
    (hdom : ∀ i (hi : i < qs.length), qs[i]'hi ≤ ps[i]'(Nat.lt_of_lt_of_le hi hqs_le)) :
    listProd qs ≤ listProd ps := by
  induction qs generalizing ps with
  | nil =>
    exact listProd_pos hpos
  | cons q qs ih =>
    cases ps with
    | nil => simp at hqs_le
    | cons p ps =>
      have hqp : q ≤ p := hdom 0 (Nat.zero_lt_succ _)
      have htail := ih (ps := ps) (by simp at hqs_le; exact hqs_le)
        (fun r hr => hpos r (List.mem_cons_of_mem p hr))
        (fun i hi => hdom (i + 1) (Nat.succ_lt_succ hi))
      exact Nat.mul_le_mul hqp htail

/-- Combined boolean certificate for the target `T = listProd qsFull` having ratio `m`. -/
private def checkTargetCert (qsFull : List Nat) (T m : Nat) : Bool :=
  let ds := sqfreeDivisors qsFull
  let s := adjSumAux 0 ds
  !isPrimeBool m &&
  decide (2 ≤ T) &&
  decide (listProd qsFull = T) &&
  qsFull.all isPrimeBool &&
  isStrictlyInc qsFull &&
  isStrictlyInc ds &&
  decide (0 < s) &&
  decide (m * s ≤ T ^ 2) &&
  decide (T ^ 2 < (m + 1) * s)

/-- Combined boolean certificate for prime completeness, smooth prefix, and Euler-product bound. -/
private def checkSmoothCert (m uLast nextSmooth : Nat) (qsFull qs U0 : List Nat) : Bool :=
  let maxQ := listMax qsFull
  decide (qsFull.length = qs.length + 1) &&
  decide (qsFull.take qs.length = qs) &&
  allRangeFuel (fun p => !(decide (m + 1 ≤ p) && isPrimeBool p) || qsFull.contains p) 8 0 maxQ &&
  isStrictlyInc U0 &&
  decide (U0.getLast? = some uLast) &&
  U0.all (isSmoothBool 10 qs) &&
  decide (uLast < nextSmooth) &&
  decide (nextSmooth ≤ 2 ^ 10) &&
  allRangeFuel (fun y => !isSmoothBool 10 qs y || U0.contains y) 10 0 nextSmooth &&
  PosQ.ltBool
    (PosQ.addNorm (PosQ.addNorm (adjRecipSumNorm U0) (PosQ.invOrZero (uLast * nextSmooth)))
      (eulerProdNorm qs))
    (PosQ.addNorm (PosQ.invOrZero (m + 1)) (sumInvSqNorm U0))

private theorem least_preimage_of_certs {m T uLast nextSmooth : Nat} {qsFull qs U0 : List Nat}
    (ht : checkTargetCert qsFull T m = true)
    (hs : checkSmoothCert m uLast nextSmooth qsFull qs U0 = true) :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = m) T := by
  unfold checkTargetCert at ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff, List.all_eq_true] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨hm_not_pr_b, hT2⟩, hprodT⟩, hqsFull_pr_b⟩, hqsFull_inc_b⟩,
    hds_inc_b⟩, hs_pos⟩, hlo⟩, hhi⟩
  have hm_not_pr : ¬ IsPrime m := fun h => by
    have := (isPrimeBool_iff m).mpr h
    rw [hm_not_pr_b] at this; contradiction
  have hqsFull_inc : qsFull.Pairwise (· < ·) := pairwise_lt_of_isStrictlyInc hqsFull_inc_b
  have hqsFull_pr : ∀ q ∈ qsFull, IsPrime q := fun q hq =>
    (isPrimeBool_iff q).mp (hqsFull_pr_b q hq)
  have hT_pos : 0 < T := by omega
  have hds_eq : divisorsList T = sqfreeDivisors qsFull := by
    apply divisorsList_eq_of_pairwise hT_pos (pairwise_lt_of_isStrictlyInc hds_inc_b)
    intro d
    rw [← hprodT]
    exact mem_sqfreeDivisors_iff hqsFull_inc hqsFull_pr d
  have hsum_eq : adjSumAux 0 (sqfreeDivisors qsFull) = adjacentProductSum (sqfreeDivisors qsFull) := by
    rw [adjSumAux_eq, Nat.zero_add]
  rw [hsum_eq] at hs_pos hlo hhi
  have hratio_T : adjacentDivisorRatio T = m :=
    adjacentDivisorRatio_eq_of_divisors hds_eq hs_pos hlo hhi
  unfold checkSmoothCert at hs
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen_eq, htake_eq⟩, hprime_comp_b⟩, hU0_inc_b⟩, hU0_last⟩,
    hU0_sm_b⟩, huLast_lt⟩, hnext_le⟩, hpref_b⟩, hbound_b⟩
  have hqs_inc : qs.Pairwise (· < ·) := by
    rw [← htake_eq]
    exact hqsFull_inc.sublist (List.take_sublist _ _)
  have hqs_pr : ∀ q ∈ qs, IsPrime q := by
    intro q hq
    rw [← htake_eq] at hq
    exact hqsFull_pr q (List.mem_of_mem_take hq)
  have hprime_comp_full :
      ∀ p, IsPrime p → m + 1 ≤ p → (∃ q ∈ qsFull, p < q) → p ∈ qsFull := by
    rintro p hp hpm ⟨q, hq, hpq⟩
    have hplt : p < listMax qsFull := Nat.lt_of_lt_of_le hpq (le_listMax hq)
    have hck := allRangeFuel_true _ 8 0 (listMax qsFull) hprime_comp_b p (Nat.zero_le _)
      (by simpa using hplt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      List.contains_iff_mem] at hck
    rcases hck with (h1 | h2) | hmem
    · exact absurd hpm h1
    · have := (isPrimeBool_iff p).mpr hp
      rw [h2] at this; contradiction
    · exact hmem
  have hprime_comp_qs :
      ∀ p, IsPrime p → m + 1 ≤ p → (∃ q ∈ qs, p < q) → p ∈ qs := by
    rintro p hp hpm ⟨q, hq, hpq⟩
    rw [← htake_eq] at hq ⊢
    have hq_full : q ∈ qsFull := List.mem_of_mem_take hq
    have hp_full : p ∈ qsFull := hprime_comp_full p hp hpm ⟨q, hq_full, hpq⟩
    rcases mem_take_iff_exists_getElem.mp hq with ⟨i, hi_len, hi_full, rfl⟩
    rcases mem_iff_exists_getElem.mp hp_full with ⟨j, hj_full, hqj⟩
    have hji : j < i := by
      rcases Nat.lt_or_ge j i with hlt' | hge
      · exact hlt'
      · have := pairwise_lt_getElem_le hqsFull_inc hge hj_full
        omega
    exact mem_take_iff_exists_getElem.mpr ⟨j, Nat.lt_trans hji hi_len, hj_full, hqj⟩
  have hU0_inc : U0.Pairwise (· < ·) := pairwise_lt_of_isStrictlyInc hU0_inc_b
  have hU0_sm : ∀ u ∈ U0, IsSmooth qs u := fun u hu =>
    isSmooth_of_isSmoothBool hqs_pr (hU0_sm_b u hu)
  have hprefix : ∀ y, IsSmooth qs y → y < nextSmooth → y ∈ U0 := by
    intro y hy hylt
    have hck := allRangeFuel_true _ 10 0 nextSmooth hpref_b y (Nat.zero_le _) (by simpa using hylt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hck
    rcases hck with hfalse | hmem
    · have htrue := isSmoothBool_of_isSmooth (fun q hq => (hqs_pr q hq).1) hy
        (Nat.lt_of_lt_of_le hylt hnext_le)
      rw [hfalse] at htrue; contradiction
    · exact hmem
  have hcert : PosQ.lt
      (PosQ.add (PosQ.add (adjRecipSum U0) (PosQ.invOrZero (uLast * nextSmooth))) (eulerProd qs))
      (PosQ.add (PosQ.invOrZero (m + 1)) (sumInvSq U0)) := by
    have hlt_norm := PosQ.lt_of_ltBool hbound_b
    have hlhs_eqv : PosQ.eqv
        (PosQ.add (PosQ.add (adjRecipSum U0) (PosQ.invOrZero (uLast * nextSmooth))) (eulerProd qs))
        (PosQ.addNorm (PosQ.addNorm (adjRecipSumNorm U0) (PosQ.invOrZero (uLast * nextSmooth)))
          (eulerProdNorm qs)) := by
      apply PosQ.eqv_symm
      refine PosQ.eqv_trans (PosQ.addNorm_eqv _ _) ?_
      exact PosQ.add_eqv_add
        (PosQ.eqv_trans (PosQ.addNorm_eqv _ _)
          (PosQ.add_eqv_add (adjRecipSumNorm_eqv U0) (PosQ.eqv_refl _)))
        (eulerProdNorm_eqv qs)
    have hrhs_eqv : PosQ.eqv
        (PosQ.addNorm (PosQ.invOrZero (m + 1)) (sumInvSqNorm U0))
        (PosQ.add (PosQ.invOrZero (m + 1)) (sumInvSq U0)) :=
      PosQ.eqv_trans (PosQ.addNorm_eqv _ _)
        (PosQ.add_eqv_add (PosQ.eqv_refl _) (sumInvSqNorm_eqv U0))
    exact PosQ.lt_of_lt_of_le
      (PosQ.lt_of_le_of_lt (PosQ.le_of_eqv hlhs_eqv) hlt_norm)
      (PosQ.le_of_eqv hrhs_eqv)
  refine ⟨⟨hT2, hratio_T⟩, ?_⟩
  rintro x ⟨hx2, hax⟩
  have hx0 : 0 < x := by omega
  have hx_not_pr : ¬ IsPrime x := by
    intro hxp
    have := adjacentDivisorRatio_prime hxp
    rw [hax] at this
    exact hm_not_pr (this ▸ hxp)
  let ps := primeDivisors x
  have hps_inc : ps.Pairwise (· < ·) := pairwise_primeDivisors x
  have hps_pr : ∀ p ∈ ps, IsPrime p := fun p hp => ((mem_primeDivisors_iff hx0).mp hp).1
  have hps_dvd : ∀ p ∈ ps, p ∣ x := fun p hp => ((mem_primeDivisors_iff hx0).mp hp).2
  have hps_ge : ∀ p ∈ ps, m + 1 ≤ p := by
    intro p hp
    have hpp := hps_pr p hp
    have hpd := hps_dvd p hp
    have hple : p ≤ x := Nat.le_of_dvd hx0 hpd
    have hplt : p < x := by
      rcases Nat.lt_or_ge p x with hlt' | hge
      · exact hlt'
      · have heq : p = x := by omega
        exact absurd (heq ▸ hpp) hx_not_pr
    have hlt := adjacentDivisorRatio_lt_of_proper_dvd hpp.1 hplt hpd
    omega
  by_cases hlen : ps.length ≤ qs.length
  · have hdom : ∀ i (hi : i < ps.length),
        qs[i]'(Nat.lt_of_lt_of_le hi hlen) ≤ ps[i]'hi := fun i hi =>
      index_dom_of_primes_complete hqs_inc hps_inc hps_pr hps_ge hprime_comp_qs
        i (Nat.lt_of_lt_of_le hi hlen) hi
    have hgt := smooth_reciprocal_bound hx2 hqs_inc hqs_pr hlen hdom
      hU0_inc hU0_last hU0_sm huLast_lt hprefix hcert
    omega
  · have hfull_le : qsFull.length ≤ ps.length := by omega
    have hdom_full : ∀ i (hi : i < qsFull.length),
        qsFull[i]'hi ≤ ps[i]'(Nat.lt_of_lt_of_le hi hfull_le) := fun i hi =>
      index_dom_of_primes_complete hqsFull_inc hps_inc hps_pr hps_ge hprime_comp_full
        i hi (Nat.lt_of_lt_of_le hi hfull_le)
    have hprod_le : listProd qsFull ≤ listProd ps :=
      listProd_le_of_prefix_dom hfull_le
        (fun p hp => by have := (hps_pr p hp).1; omega) hdom_full
    have hps_prod_dvd : listProd ps ∣ x :=
      listProd_dvd_of_all_prime_dvd hps_inc hps_pr hps_dvd
    calc T = listProd qsFull := hprodT.symm
      _ ≤ listProd ps := hprod_le
      _ ≤ x := Nat.le_of_dvd hx0 hps_prod_dvd

/-! ## Composite least preimages (Theorems 7–10) -/

/-- `2431 = 11 * 13 * 17` is the least `x ≥ 2` with `adjacentDivisorRatio x = 9`. -/
theorem least_preimage_nine :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 9) 2431 :=
  least_preimage_of_certs (qsFull := [11, 13, 17]) (qs := [11, 13])
    (U0 := [1, 11, 13]) (uLast := 13) (nextSmooth := 121)
    (by decide) (by decide)

/-- `7429 = 17 * 19 * 23` is the least `x ≥ 2` with `adjacentDivisorRatio x = 15`. -/
theorem least_preimage_fifteen :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 15) 7429 :=
  least_preimage_of_certs (qsFull := [17, 19, 23]) (qs := [17, 19])
    (U0 := [1, 17, 19]) (uLast := 19) (nextSmooth := 289)
    (by decide) (by decide)

/-- `6678671 = 17 * 19 * 23 * 29 * 31` is the least `x ≥ 2` with `adjacentDivisorRatio x = 14`. -/
theorem least_preimage_fourteen :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 14) 6678671 :=
  least_preimage_of_certs (qsFull := [17, 19, 23, 29, 31]) (qs := [17, 19, 23, 29])
    (U0 := [1, 17, 19, 23, 29]) (uLast := 29) (nextSmooth := 289)
    (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem target_cert_eight :
    checkTargetCert [11, 13, 17, 19, 23, 29, 31, 37] 35336848261 8 = true := by
  decide

/-- `35336848261 = 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37` is the least `x ≥ 2`
with `adjacentDivisorRatio x = 8`. -/
theorem least_preimage_eight :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 8) 35336848261 :=
  least_preimage_of_certs
    (qsFull := [11, 13, 17, 19, 23, 29, 31, 37])
    (qs := [11, 13, 17, 19, 23, 29, 31])
    (U0 := [1, 11, 13, 17, 19, 23, 29, 31, 121, 143])
    (uLast := 143) (nextSmooth := 169)
    target_cert_eight (by decide)

/-- `20677 = 23 * 29 * 31` is the least `x ≥ 2` with `adjacentDivisorRatio x = 21`. -/
theorem least_preimage_twenty_one :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 21) 20677 :=
  least_preimage_of_certs (qsFull := [23, 29, 31]) (qs := [23, 29])
    (U0 := [1, 23, 29]) (uLast := 29) (nextSmooth := 529)
    (by decide) (by decide)

/-- `31367009 = 23 * 29 * 31 * 37 * 41` is the least `x ≥ 2` with `adjacentDivisorRatio x = 20`. -/
theorem least_preimage_twenty :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 20) 31367009 :=
  least_preimage_of_certs (qsFull := [23, 29, 31, 37, 41]) (qs := [23, 29, 31, 37])
    (U0 := [1, 23, 29, 31, 37]) (uLast := 37) (nextSmooth := 529)
    (by decide) (by decide)

/-- `33263 = 29 * 31 * 37` is the least `x ≥ 2` with `adjacentDivisorRatio x = 27`. -/
theorem least_preimage_twenty_seven :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 27) 33263 :=
  least_preimage_of_certs (qsFull := [29, 31, 37]) (qs := [29, 31])
    (U0 := [1, 29, 31]) (uLast := 31) (nextSmooth := 841)
    (by decide) (by decide)

/-- `1363783 = 29 * 31 * 37 * 41` is the least `x ≥ 2` with `adjacentDivisorRatio x = 26`. -/
theorem least_preimage_twenty_six :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 26) 1363783 :=
  least_preimage_of_certs (qsFull := [29, 31, 37, 41]) (qs := [29, 31, 37])
    (U0 := [1, 29, 31, 37]) (uLast := 37) (nextSmooth := 841)
    (by decide) (by decide)

set_option maxRecDepth 2000 in
private theorem target_cert_twenty_five :
    checkTargetCert [29, 31, 37, 41, 43, 47, 53] 146078888479 25 = true := by
  decide

/-- `146078888479 = 29 * 31 * 37 * 41 * 43 * 47 * 53` is the least `x ≥ 2`
with `adjacentDivisorRatio x = 25`. -/
theorem least_preimage_twenty_five :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 25) 146078888479 :=
  least_preimage_of_certs
    (qsFull := [29, 31, 37, 41, 43, 47, 53])
    (qs := [29, 31, 37, 41, 43, 47])
    (U0 := [1, 29, 31, 37, 41, 43, 47])
    (uLast := 47) (nextSmooth := 841)
    target_cert_twenty_five (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem target_cert_twenty_four :
    checkTargetCert [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
      14422893781144475428099 24 = true := by
  decide

/-- `14422893781144475428099 = 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79`
is the least `x ≥ 2` with `adjacentDivisorRatio x = 24`. -/
theorem least_preimage_twenty_four :
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 24) 14422893781144475428099 :=
  least_preimage_of_certs
    (qsFull := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79])
    (qs := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73])
    (U0 := [1, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73])
    (uLast := 73) (nextSmooth := 841)
    target_cert_twenty_four (by decide)

end TruthMines.AdjacentDivisors
