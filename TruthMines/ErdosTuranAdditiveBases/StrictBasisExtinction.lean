import TruthMines.ErdosTuranAdditiveBases.Core

/-!
# Pure-Kernel Strict-Basis Prefix Extinction Certificates (`K ≤ 4`)

For a strict additive basis `A ⊆ ℕ` of order 2 (`∀ n, 1 ≤ repCount A n`), we necessarily
have `0 ∈ A`. If `∀ n, repCount A n ≤ K`, then the characteristic prefix
`[0 ∈ A, 1 ∈ A, ..., (L - 1) ∈ A]` must satisfy `1 ≤ (a * a)[m] ≤ K` for every `m < L`.

We formalize a linear-time tail-recursive convolution step `pairSum` and a depth-bounded
DFS verifier `dfsExtinct K fuel fwd rev`, prove its soundness with respect to `IsStrictBasis2`,
and certify via kernel reduction (`rfl`) that no strict `{0, 1}`-basis can have
`repCount A n ≤ K` for `K ∈ {1, 2, 3, 4}` (extinction depths `1, 6, 13, 56`).
-/

namespace TruthMines.ErdosTuranAdditiveBases

/-- Tail-recursive inner product `∑_{i} (a_i && b_i)`. -/
def pairSum : List Bool → List Bool → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, b :: bs, acc => pairSum as bs (if a && b then acc + 1 else acc)

lemma pairSum_eq_add (xs ys : List Bool) (acc : ℕ) :
    pairSum xs ys acc = acc + pairSum xs ys 0 := by
  induction xs generalizing ys acc with
  | nil => simp [pairSum]
  | cons a as ih =>
    cases ys with
    | nil => simp [pairSum]
    | cons b bs =>
      simp only [pairSum]
      rw [ih bs (if a && b then acc + 1 else acc), ih bs (if a && b then 1 else 0)]
      split_ifs <;> omega

/-- Convolution `(a * a)[m]` for a `List Bool` prefix `a` at index `m < a.length`. -/
def convAt (a : List Bool) (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun j =>
    a.getD j false && a.getD (m - j) false)).card

/-- Boolean prefix validity: `a` starts with `true` and `1 ≤ convAt a m ≤ k` for all `m < a.length`. -/
def validPrefix (k : ℕ) (a : List Bool) : Bool :=
  a.head? == some true &&
    (List.range a.length).all (fun m => decide (1 ≤ convAt a m ∧ convAt a m ≤ k))

lemma pairSum_eq_card_range (xs ys : List Bool) (hlen : xs.length ≤ ys.length) :
    pairSum xs ys 0 =
      ((Finset.range xs.length).filter (fun i => xs.getD i false && ys.getD i false)).card := by
  induction xs generalizing ys with
  | nil => simp [pairSum]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      simp only [pairSum]
      rw [pairSum_eq_add, ih ys' hlen]
      have hsplit : (Finset.range (xs.length + 1)).filter
          (fun i => (x :: xs).getD i false && (y :: ys').getD i false) =
          (if x && y then {0} else ∅) ∪
          ((Finset.range xs.length).filter (fun j => xs.getD j false && ys'.getD j false)).image
            Nat.succ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        cases i with
        | zero =>
          simp only [List.getD_cons_zero]
          split_ifs with hxy <;> simp [hxy]
        | succ j =>
          simp only [List.getD_cons_succ, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right]
          split_ifs with hxy
          · simp [Finset.mem_singleton]
          · simp
      rw [List.length_cons, hsplit, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ Nat.succ_injective]
      · split_ifs <;> simp
      · split_ifs <;> simp [Finset.disjoint_singleton_left]

lemma getD_append_lt {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_ge {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma getD_reverse_eq {as : List Bool} {i : ℕ} (hi : i < as.length) :
    as.reverse.getD i false = as.getD (as.length - 1 - i) false := by
  have hi_rev : i < as.reverse.length := by simpa using hi
  have h1 : as.length - 1 - i < as.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_rev,
    List.getElem?_eq_getElem h1, Option.getD_some, List.getElem_reverse]

/-- Soundness of `pairSum` against `convAt` when appending `bit` to `fwd` with `rev = fwd.reverse`. -/
lemma convAt_append_eq (fwd : List Bool) (bit : Bool)
    (hhead : fwd.head? = some true) :
    convAt (fwd ++ [bit]) fwd.length =
      (if bit then 2 else 0) + pairSum fwd.tail fwd.reverse 0 := by
  cases fwd with
  | nil => simp at hhead
  | cons a0 as =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.length_cons, List.tail_cons, List.reverse_cons]
    have hlen : as.length ≤ (as.reverse ++ [true]).length := by simp
    rw [pairSum_eq_card_range as (as.reverse ++ [true]) hlen]
    unfold convAt
    let n := as.length
    let full := (true :: as) ++ [bit]
    have h0 : full.getD 0 false = true := rfl
    have hn1 : full.getD (n + 1) false = bit := by
      have : full = (true :: as) ++ [bit] := rfl
      rw [this, getD_append_ge (true :: as) [bit] false (by simp [n])]
      simp [n]
    have hmid :
        (Finset.range (n + 2)).filter (fun j => full.getD j false && full.getD (n + 1 - j) false) =
        (if bit then {0, n + 1} else ∅) ∪
          ((Finset.range n).filter (fun i => as.getD i false && (as.reverse ++ [true]).getD i false)).image
            Nat.succ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Nat.sub_zero, h0, hn1, Bool.true_and, Nat.succ_ne_zero, and_false, exists_false,
          or_false]
        split_ifs with hbit <;> simp [hbit]
      · rcases eq_or_ne j (n + 1) with rfl | hjn1
        · simp only [Nat.sub_self, hn1, h0, Bool.and_true]
          have hnot_img : ¬ ∃ a < n, (as.getD a false && (as.reverse ++ [true]).getD a false) = true ∧
              a.succ = n + 1 := by
            rintro ⟨a, ha, _, ha_eq⟩; omega
          split_ifs with hbit
          · simp [hbit]
          · simp [hbit]
        · have hnot_ends : j ∉ (if bit then ({0, n + 1} : Finset ℕ) else ∅) := by
            split_ifs <;> simp [hj0, hjn1]
          constructor
          · intro ⟨hj_lt, hprod⟩
            right
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hm : m < n := by omega
            refine ⟨m, ⟨hm, ?_⟩, rfl⟩
            have hf1 : full.getD m.succ false = as.getD m false := by
              have hlt : m.succ < (true :: as).length := by rw [List.length_cons]; omega
              rw [show full = (true :: as) ++ [bit] from rfl, getD_append_lt _ _ _ hlt,
                List.getD_cons_succ]
            have hf2 : full.getD (n + 1 - m.succ) false = as.getD (n - 1 - m) false := by
              have hlt : n + 1 - m.succ < (true :: as).length := by rw [List.length_cons]; omega
              rw [show full = (true :: as) ++ [bit] from rfl, getD_append_lt _ _ _ hlt]
              have hpos : n + 1 - m.succ = (n - 1 - m) + 1 := by omega
              rw [hpos, List.getD_cons_succ]
            have hrev : (as.reverse ++ [true]).getD m false = as.getD (n - 1 - m) false := by
              rw [getD_append_lt _ _ _ (by simpa [n] using hm), getD_reverse_eq hm]
            rw [hf1, hf2] at hprod
            rw [hrev]
            exact hprod
          · intro hmem
            rcases hmem with h | ⟨a, ⟨ha, hprod⟩, rfl⟩
            · exact False.elim (hnot_ends h)
            · refine ⟨by omega, ?_⟩
              have hf1 : full.getD a.succ false = as.getD a false := by
                have hlt : a.succ < (true :: as).length := by rw [List.length_cons]; omega
                rw [show full = (true :: as) ++ [bit] from rfl, getD_append_lt _ _ _ hlt,
                  List.getD_cons_succ]
              have hf2 : full.getD (n + 1 - a.succ) false = as.getD (n - 1 - a) false := by
                have hlt : n + 1 - a.succ < (true :: as).length := by rw [List.length_cons]; omega
                rw [show full = (true :: as) ++ [bit] from rfl, getD_append_lt _ _ _ hlt]
                have heq : n + 1 - a.succ = (n - 1 - a).succ := by omega
                rw [heq, List.getD_cons_succ]
              have hrev : (as.reverse ++ [true]).getD a false = as.getD (n - 1 - a) false := by
                rw [getD_append_lt _ _ _ (by simpa [n] using ha), getD_reverse_eq ha]
              rw [hf1, hf2, ← hrev]
              exact hprod
    rw [hmid, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective]
    · split_ifs with hbit
      · have hpair : ({0, n + 1} : Finset ℕ).card = 2 := by
          rw [Finset.card_pair (by omega)]
        rw [hpair]
      · simp only [Finset.card_empty, zero_add]; rfl
    · split_ifs with hbit
      · rw [Finset.disjoint_left]
        intro x hx hx2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_filter, Finset.mem_range] at hx hx2
        rcases hx2 with ⟨a, ⟨ha, _⟩, rfl⟩
        rcases hx with h | h <;> omega
      · simp

/-- Depth-bounded DFS returning `true` iff no valid prefix extends by `fuel` more steps. -/
def dfsExtinct (k : ℕ) : ℕ → List Bool → List Bool → Bool
  | 0, _, _ => false
  | fuel + 1, fwd, rev =>
    let s := pairSum fwd.tail rev 0
    let branch0 := if 1 ≤ s && s ≤ k then dfsExtinct k fuel (fwd ++ [false]) (false :: rev) else true
    let branch1 := if 1 ≤ s + 2 && s + 2 ≤ k then dfsExtinct k fuel (fwd ++ [true]) (true :: rev) else true
    branch0 && branch1

/-- Soundness of `dfsExtinct`: if `dfsExtinct k fuel fwd fwd.reverse = true` and `fwd` starts
with `true`, then no `ext` of length `fuel` yields a `validPrefix k (fwd ++ ext)`. -/
theorem dfsExtinct_sound (k fuel : ℕ) (fwd : List Bool)
    (hhead : fwd.head? = some true)
    (hdfs : dfsExtinct k fuel fwd fwd.reverse = true) :
    ∀ ext : List Bool, ext.length = fuel → validPrefix k (fwd ++ ext) = false := by
  induction fuel generalizing fwd with
  | zero =>
    intro ext hext
    simp [dfsExtinct] at hdfs
  | succ f ih =>
    intro ext hext
    cases ext with
    | nil => simp at hext
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hext
      simp only [dfsExtinct, Bool.and_eq_true] at hdfs
      rcases hdfs with ⟨h0, h1⟩
      by_contra hvalid
      simp only [Bool.not_eq_false] at hvalid
      have hconv : convAt (fwd ++ [b]) fwd.length =
          (if b then 2 else 0) + pairSum fwd.tail fwd.reverse 0 :=
        convAt_append_eq fwd b hhead
      have hm_lt : fwd.length < (fwd ++ (b :: bs)).length := by simp
      have hmem_valid : 1 ≤ convAt (fwd ++ (b :: bs)) fwd.length ∧
          convAt (fwd ++ (b :: bs)) fwd.length ≤ k := by
        simp only [validPrefix, Bool.and_eq_true, List.all_eq_true, List.mem_range,
          decide_eq_true_eq] at hvalid
        exact hvalid.2 fwd.length hm_lt
      have hconv_prefix : convAt (fwd ++ (b :: bs)) fwd.length = convAt (fwd ++ [b]) fwd.length := by
        unfold convAt
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor <;> rintro ⟨hj, hget⟩ <;> refine ⟨hj, ?_⟩
        · have hj1 : j < (fwd ++ [b]).length := by simp only [List.length_append, List.length_singleton]; omega
          have hj2 : fwd.length - j < (fwd ++ [b]).length := by simp only [List.length_append, List.length_singleton]; omega
          have h1 : (fwd ++ b :: bs).getD j false = (fwd ++ [b]).getD j false := by
            rw [show fwd ++ b :: bs = (fwd ++ [b]) ++ bs by simp [List.append_assoc],
              getD_append_lt _ _ _ hj1]
          have h2 : (fwd ++ b :: bs).getD (fwd.length - j) false =
              (fwd ++ [b]).getD (fwd.length - j) false := by
            rw [show fwd ++ b :: bs = (fwd ++ [b]) ++ bs by simp [List.append_assoc],
              getD_append_lt _ _ _ hj2]
          rw [← h1, ← h2]
          exact hget
        · have hj1 : j < (fwd ++ [b]).length := by simp only [List.length_append, List.length_singleton]; omega
          have hj2 : fwd.length - j < (fwd ++ [b]).length := by simp only [List.length_append, List.length_singleton]; omega
          have h1 : (fwd ++ b :: bs).getD j false = (fwd ++ [b]).getD j false := by
            rw [show fwd ++ b :: bs = (fwd ++ [b]) ++ bs by simp [List.append_assoc],
              getD_append_lt _ _ _ hj1]
          have h2 : (fwd ++ b :: bs).getD (fwd.length - j) false =
              (fwd ++ [b]).getD (fwd.length - j) false := by
            rw [show fwd ++ b :: bs = (fwd ++ [b]) ++ bs by simp [List.append_assoc],
              getD_append_lt _ _ _ hj2]
          rw [h1, h2]
          exact hget
      rw [hconv_prefix, hconv] at hmem_valid
      have hsub_valid : validPrefix k ((fwd ++ [b]) ++ bs) = true := by
        simpa [List.append_assoc] using hvalid
      have hhead' : (fwd ++ [b]).head? = some true := by
        cases fwd with
        | nil => simp at hhead
        | cons _ _ => simpa using hhead
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hmem_valid
        split_ifs at h0 with hc
        · have := ih (fwd ++ [false]) hhead' (by simpa [List.reverse_append] using h0) bs hext
          rw [this] at hsub_valid
          exact Bool.false_ne_true hsub_valid
        · simp only [decide_eq_true_eq] at hc
          exact hc hmem_valid
      · simp only [↓reduceIte, add_comm 2] at hmem_valid
        split_ifs at h1 with hc
        · have := ih (fwd ++ [true]) hhead' (by simpa [List.reverse_append] using h1) bs hext
          rw [this] at hsub_valid
          exact Bool.false_ne_true hsub_valid
        · simp only [decide_eq_true_eq] at hc
          exact hc ⟨by omega, by omega⟩

section Bridge

open Classical

/-- Characteristic prefix of length `L` for `A : Set ℕ`. -/
noncomputable def charPrefix (A : Set ℕ) (L : ℕ) : List Bool :=
  List.ofFn (fun i : Fin L => decide (i.1 ∈ A))

lemma charPrefix_length (A : Set ℕ) (L : ℕ) : (charPrefix A L).length = L := by
  simp [charPrefix]

lemma charPrefix_getD (A : Set ℕ) (L j : ℕ) (hj : j < L) :
    (charPrefix A L).getD j false = decide (j ∈ A) := by
  have hj' : j < (charPrefix A L).length := by simpa [charPrefix] using hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  simp [charPrefix]

lemma strictBasis_validPrefix {A : Set ℕ} {k L : ℕ}
    (hStrict : IsStrictBasis2 A) (hBound : ∀ n, repCount A n ≤ k) (hL : 1 ≤ L) :
    validPrefix k (charPrefix A L) = true := by
  have h0A : 0 ∈ A := by
    have h0 := hStrict 0
    unfold repCount at h0
    rcases Finset.card_pos.mp h0 with ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have ha0 : a = 0 := by omega
    subst ha0
    exact ha.2.1
  unfold validPrefix
  rw [Bool.and_eq_true]
  constructor
  · have : (charPrefix A L).head? = some true := by
      rw [List.head?_eq_getElem?]
      have hlen : 0 < (charPrefix A L).length := by rw [charPrefix_length]; exact hL
      rw [List.getElem?_eq_getElem hlen]
      simp [charPrefix, h0A]
    simp [this]
  · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, charPrefix_length]
    intro m hm
    have hconv : convAt (charPrefix A L) m = repCount A m := by
      unfold convAt repCount
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true]
      constructor
      · rintro ⟨hj, hjA⟩
        have h1 : j < L := by omega
        have h2 : m - j < L := by omega
        rw [charPrefix_getD A L j h1, charPrefix_getD A L (m - j) h2,
          decide_eq_true_eq, decide_eq_true_eq] at hjA
        exact ⟨hj, hjA⟩
      · rintro ⟨hj, hjA⟩
        have h1 : j < L := by omega
        have h2 : m - j < L := by omega
        refine ⟨hj, ?_⟩
        rw [charPrefix_getD A L j h1, charPrefix_getD A L (m - j) h2,
          decide_eq_true_eq, decide_eq_true_eq]
        exact hjA
    rw [hconv]
    exact ⟨hStrict m, hBound m⟩

end Bridge

/-- Pure-kernel extinction certificate for `K = 1` (depth 1). -/
theorem dfsExtinct_one : dfsExtinct 1 1 [true] [true] = true := rfl

/-- Pure-kernel extinction certificate for `K = 2` (depth 6). -/
theorem dfsExtinct_two : dfsExtinct 2 6 [true] [true] = true := rfl

/-- Pure-kernel extinction certificate for `K = 3` (depth 13). -/
theorem dfsExtinct_three : dfsExtinct 3 13 [true] [true] = true := rfl

lemma dfsExtinct_split {k fuel : ℕ} {fwd rev : List Bool}
    (h0 : (1 ≤ pairSum fwd.tail rev 0 && pairSum fwd.tail rev 0 ≤ k) = true →
      dfsExtinct k fuel (fwd ++ [false]) (false :: rev) = true)
    (h1 : (1 ≤ pairSum fwd.tail rev 0 + 2 && pairSum fwd.tail rev 0 + 2 ≤ k) = true →
      dfsExtinct k fuel (fwd ++ [true]) (true :: rev) = true) :
    dfsExtinct k (fuel + 1) fwd rev = true := by
  simp only [dfsExtinct, Bool.and_eq_true]
  constructor <;> split_ifs with hc
  · exact h0 (Bool.and_eq_true _ _ |>.mpr hc)
  · rfl
  · exact h1 (Bool.and_eq_true _ _ |>.mpr hc)
  · rfl

private theorem dfsExtinct_four_leaf_0 :
    dfsExtinct 4 46 [true, true, false, true, true, false, false, false, false, true, false] [false, true, false, false, false, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_1 :
    dfsExtinct 4 46 [true, true, false, true, true, false, false, false, false, true, true] [true, true, false, false, false, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_2 :
    dfsExtinct 4 46 [true, true, false, true, true, false, false, false, true, false, true] [true, false, true, false, false, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_3 :
    dfsExtinct 4 46 [true, true, false, true, true, false, false, false, true, true, false] [false, true, true, false, false, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_4 :
    dfsExtinct 4 46 [true, true, false, true, true, false, false, false, true, true, true] [true, true, true, false, false, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_5 :
    dfsExtinct 4 46 [true, true, false, true, true, false, false, true, false, true, false] [false, true, false, true, false, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_6 :
    dfsExtinct 4 46 [true, true, false, true, true, false, true, false, false, false, false] [false, false, false, false, true, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_7 :
    dfsExtinct 4 46 [true, true, false, true, true, false, true, false, false, false, true] [true, false, false, false, true, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_8 :
    dfsExtinct 4 46 [true, true, false, true, true, false, true, false, false, true, false] [false, true, false, false, true, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_9 :
    dfsExtinct 4 46 [true, true, false, true, true, false, true, false, true, false, false] [false, false, true, false, true, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_10 :
    dfsExtinct 4 46 [true, true, false, true, true, false, true, false, true, false, true] [true, false, true, false, true, false, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_11 :
    dfsExtinct 4 46 [true, true, false, true, true, true, false, false, false, false, false] [false, false, false, false, false, true, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_12 :
    dfsExtinct 4 46 [true, true, false, true, true, true, false, false, false, false, true] [true, false, false, false, false, true, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_13 :
    dfsExtinct 4 46 [true, true, false, true, true, true, false, false, false, true, false] [false, true, false, false, false, true, true, true, false, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_14 :
    dfsExtinct 4 46 [true, true, true, false, false, true, false, false, true, false, false] [false, false, true, false, false, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_15 :
    dfsExtinct 4 46 [true, true, true, false, false, true, false, true, false, false, false] [false, false, false, true, false, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_16 :
    dfsExtinct 4 46 [true, true, true, false, false, true, false, true, false, false, true] [true, false, false, true, false, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_17 :
    dfsExtinct 4 46 [true, true, true, false, false, true, false, true, false, true, false] [false, true, false, true, false, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_18 :
    dfsExtinct 4 46 [true, true, true, false, false, true, false, true, true, false, false] [false, false, true, true, false, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_19 :
    dfsExtinct 4 46 [true, true, true, false, false, true, true, false, false, true, false] [false, true, false, false, true, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_20 :
    dfsExtinct 4 46 [true, true, true, false, false, true, true, false, true, false, false] [false, false, true, false, true, true, false, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_21 :
    dfsExtinct 4 46 [true, true, true, false, true, false, false, true, false, false, true] [true, false, false, true, false, false, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_22 :
    dfsExtinct 4 46 [true, true, true, false, true, false, false, true, false, true, false] [false, true, false, true, false, false, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_23 :
    dfsExtinct 4 46 [true, true, true, false, true, false, false, true, false, true, true] [true, true, false, true, false, false, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_24 :
    dfsExtinct 4 46 [true, true, true, false, true, false, true, false, false, true, false] [false, true, false, false, true, false, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_25 :
    dfsExtinct 4 46 [true, true, true, false, true, true, false, false, false, false, false] [false, false, false, false, false, true, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_26 :
    dfsExtinct 4 46 [true, true, true, false, true, true, false, false, false, false, true] [true, false, false, false, false, true, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_27 :
    dfsExtinct 4 46 [true, true, true, false, true, true, false, false, false, true, false] [false, true, false, false, false, true, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_28 :
    dfsExtinct 4 46 [true, true, true, false, true, true, false, false, true, false, false] [false, false, true, false, false, true, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_29 :
    dfsExtinct 4 46 [true, true, true, false, true, true, false, true, false, false, false] [false, false, false, true, false, true, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_30 :
    dfsExtinct 4 46 [true, true, true, false, true, true, false, true, false, false, true] [true, false, false, true, false, true, true, false, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_31 :
    dfsExtinct 4 46 [true, true, true, true, false, false, false, true, false, false, false] [false, false, false, true, false, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_32 :
    dfsExtinct 4 46 [true, true, true, true, false, false, false, true, false, false, true] [true, false, false, true, false, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_33 :
    dfsExtinct 4 46 [true, true, true, true, false, false, false, true, false, true, false] [false, true, false, true, false, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_34 :
    dfsExtinct 4 46 [true, true, true, true, false, false, false, true, true, false, false] [false, false, true, true, false, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_35 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, false, false, false, true] [true, false, false, false, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_36 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, false, false, true, false] [false, true, false, false, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_37 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, false, false, true, true] [true, true, false, false, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_38 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, false, true, false, false] [false, false, true, false, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_39 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, false, true, false, true] [true, false, true, false, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_40 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, true, false, false, false] [false, false, false, true, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_41 :
    dfsExtinct 4 46 [true, true, true, true, false, false, true, true, false, false, true] [true, false, false, true, true, false, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_42 :
    dfsExtinct 4 46 [true, true, true, true, false, true, false, false, false, true, false] [false, true, false, false, false, true, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_43 :
    dfsExtinct 4 46 [true, true, true, true, false, true, false, false, true, false, false] [false, false, true, false, false, true, false, true, true, true, true] = true := rfl
private theorem dfsExtinct_four_leaf_44 :
    dfsExtinct 4 46 [true, true, true, true, false, true, false, true, false, false, false] [false, false, false, true, false, true, false, true, true, true, true] = true := rfl

/-- Pure-kernel extinction certificate for `K = 4` (depth 56, 4,115 tree nodes,
split into 45 depth-10 subtrees of ≤ 463 nodes each). -/
theorem dfsExtinct_four : dfsExtinct 4 56 [true] [true] = true :=
  (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_0) (fun _ => dfsExtinct_four_leaf_1))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => dfsExtinct_four_leaf_2))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_3) (fun _ => dfsExtinct_four_leaf_4))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_5) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_6) (fun _ => dfsExtinct_four_leaf_7))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_8) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_9) (fun _ => dfsExtinct_four_leaf_10))) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_11) (fun _ => dfsExtinct_four_leaf_12))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_13) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_14) (fun hc => absurd hc (by decide)))) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_15) (fun _ => dfsExtinct_four_leaf_16))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_17) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_18) (fun hc => absurd hc (by decide)))) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_19) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_20) (fun hc => absurd hc (by decide)))) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))))) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => dfsExtinct_four_leaf_21))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_22) (fun _ => dfsExtinct_four_leaf_23))))) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_24) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_25) (fun _ => dfsExtinct_four_leaf_26))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_27) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_28) (fun hc => absurd hc (by decide)))) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_29) (fun _ => dfsExtinct_four_leaf_30))) (fun hc => absurd hc (by decide)))) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_31) (fun _ => dfsExtinct_four_leaf_32))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_33) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_34) (fun hc => absurd hc (by decide)))) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => dfsExtinct_four_leaf_35))) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_36) (fun _ => dfsExtinct_four_leaf_37))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_38) (fun _ => dfsExtinct_four_leaf_39))) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_40) (fun _ => dfsExtinct_four_leaf_41))) (fun hc => absurd hc (by decide)))) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_42) (fun hc => absurd hc (by decide)))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_43) (fun hc => absurd hc (by decide)))) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))))) (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => (dfsExtinct_split (fun _ => dfsExtinct_four_leaf_44) (fun hc => absurd hc (by decide)))) (fun _ => (dfsExtinct_split (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))) (fun hc => absurd hc (by decide)))))))))

/-- No strict additive basis of order 2 can have `repCount A n ≤ K` for `K ≤ 4`. -/
theorem no_strictBasis_le_four (A : Set ℕ) (hStrict : IsStrictBasis2 A)
    {K : ℕ} (hK : K ≤ 4) : ¬ (∀ n : ℕ, repCount A n ≤ K) := by
  intro hBound
  have hBound4 : ∀ n : ℕ, repCount A n ≤ 4 := fun n => le_trans (hBound n) hK
  let pref := charPrefix A 57
  have hvalid : validPrefix 4 pref = true := strictBasis_validPrefix hStrict hBound4 (by omega)
  have hhead_true : pref.head? = some true := by
    simp only [validPrefix, Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1
  have h0 : pref = [true] ++ pref.tail := by
    cases h : pref with
    | nil => simp [h] at hhead_true
    | cons a as =>
      rw [h] at hhead_true
      simp only [List.head?_cons, Option.some.injEq] at hhead_true
      subst hhead_true
      simp
  have htail_len : pref.tail.length = 56 := by
    have : pref.length = 57 := charPrefix_length A 57
    cases h : pref with
    | nil => simp [h] at this
    | cons a as => simp [h] at this; simp [this]
  have hfalse : validPrefix 4 ([true] ++ pref.tail) = false :=
    dfsExtinct_sound 4 56 [true] rfl dfsExtinct_four pref.tail htail_len
  rw [← h0, hvalid] at hfalse
  contradiction

end TruthMines.ErdosTuranAdditiveBases
