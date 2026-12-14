module

public import TruthMines.DeligneEulerSums.Transport
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogCoeff

/-!
# Deligne indices

Lists of positive integers are written from the largest summation
variable to the smallest. A block for the index `k` is `X^(k-1) Y`.
Lexicographic order on the encoded words with `X < Y` puts a larger
integer first at the first differing index.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman

def word (s : List ℕ) : List Bool := code s.reverse

def AllOdd (s : List ℕ) : Prop := ∀ n ∈ s, Odd n

def Positive (s : List ℕ) := ∀ n ∈ s, 0 < n

/-- Lyndon for the order `... < 3 < 2 < 1`. -/
structure LyndonList (s : List ℕ) : Prop where
  positive : Positive s
  ne : s ≠ []
  least (v : List ℕ) : v ≠ [] → v ≠ s → v <:+ s → word s < word v

/-- The subalphabet of positive odd indices for level two. -/
structure Deligne (s : List ℕ) : Prop extends LyndonList s where
  odd : AllOdd s

abbrev Index := {s : List ℕ // Deligne s}

variable {s t u v : List ℕ}

@[simp] theorem word_nil : word [] = [] := rfl
@[simp] theorem word_depth (s) : (word s).count true = s.length := by simp [word]

theorem word_append (s t) : word (s ++ t) = word s ++ word t := by
  simp [word, code_append]

theorem word_cons (i : ℕ) (s) :
    word (i::s) = List.replicate (i-1) false ++ true :: word s := by
  simp [word, code_append, code_singleton]

theorem pos_of_odd {i : ℕ} (h : Odd i) : 0 < i := by obtain ⟨k, rfl⟩ := h; omega

theorem AllOdd.positive (hs : AllOdd s) : Positive s :=
  fun i hi => pos_of_odd (hs i hi)

theorem Positive.suffix (h : Positive s) (hv : v <:+ s) : Positive v :=
  fun i hi => h i (hv.subset hi)

theorem Positive.prefix (h : Positive s) (hu : u <+: s) : Positive u :=
  fun i hi => h i (hu.subset hi)

theorem AllOdd.weight (h : AllOdd s) : (word s).length = s.sum := by
  rw [word, code_length, List.sum_reverse]
  exact fun k hk => pos_of_odd (h k (List.mem_reverse.mp hk))

theorem AllOdd.suffix (h : AllOdd s) (hv : v <:+ s) : AllOdd v :=
  fun i hi => h i (hv.subset hi)

theorem AllOdd.prefix (h : AllOdd s) (hu : u <+: s) : AllOdd u :=
  fun i hi => h i (hu.subset hi)

private theorem block_prefix {i j : ℕ} {x y : List Bool}
    (h : List.replicate i false ++ true :: x <+: List.replicate j false ++ true :: y) :
    i = j ∧ x <+: y := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ] at h ⊢; exact h
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons_prefix_cons,
        true_and] at h
      simpa using ih h

theorem prefix_word (hs : Positive s) (ht : Positive t) (h : word s <+: word t) : s <+: t := by
  induction s generalizing t with
  | nil => simp
  | cons i s ih =>
    cases t with
    | nil => simp [word_cons] at h
    | cons j t =>
      rw [word_cons, word_cons] at h
      obtain ⟨he, h'⟩ := block_prefix h
      have hi := hs i (by simp)
      have hj := ht j (by simp)
      exact List.cons_prefix_cons.mpr ⟨by omega, ih (hs.suffix (List.suffix_cons ..))
        (ht.suffix (List.suffix_cons ..)) h'⟩

theorem word_injective (hs : Positive s) (ht : Positive t) (h : word s = word t) : s = t :=
  (prefix_word hs ht (by rw [h])).eq_of_length
    (by simpa only [word_depth] using congrArg (List.count true) h)

theorem LyndonList.single {i : ℕ} (h : 0 < i) : LyndonList [i] where
  positive n hn := (List.mem_singleton.mp hn).symm ▸ h
  ne := by simp
  least v hn he hs := by
    obtain ⟨u, hu⟩ := hs
    have := congrArg List.length hu
    rw [List.length_append, List.length_singleton] at this
    have hlen := List.length_pos_iff.mpr hn
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    exact (he hu).elim

theorem LyndonList.append_lt (hv : LyndonList v) (hu : Positive u) (hne : u ≠ [])
    (lt : word u < word v) : word u ++ word v < word v := by
  by_cases hp : word u <+: word v
  · obtain ⟨q, rfl⟩ := prefix_word hu hv.positive hp
    have hq : q ≠ [] := by rintro rfl; simp at lt
    rw [word_append, lt_after_prefix]
    rw [← word_append]
    exact hv.least q hq (by simpa using hne) (List.suffix_append ..)
  exact lt_append_left_of_not_prefix lt hp _

private theorem min_tail (h : Positive s) (hn : s ≠ []) :
    ∃ v, v <:+ s ∧ LyndonList v ∧ ∀ t, t <:+ s → t ≠ [] → word v ≤ word t := by
  let S := s.tails.toFinset.erase []
  have mem (t) : t ∈ S ↔ t ≠ [] ∧ t <:+ s := by simp [S]
  obtain ⟨v, hvs, hm⟩ := S.exists_min_image word
    ⟨s, (mem s).mpr ⟨hn, List.suffix_refl s⟩⟩
  obtain ⟨hv, hv'⟩ := (mem v).mp hvs
  refine ⟨v, hv', ⟨h.suffix hv', hv, ?_⟩, fun t ht he => hm t ((mem t).mpr ⟨he, ht⟩)⟩
  intro t ht he ht'
  refine lt_of_le_of_ne (hm _ ((mem t).mpr ⟨ht, ht'.trans hv'⟩)) ?_
  exact fun e => he (word_injective (h.suffix (ht'.trans hv')) (h.suffix hv') e.symm)

/-- Split at the least nonempty proper suffix of the index list. -/
theorem LyndonList.factor (hs : LyndonList s) (hl : 2 ≤ s.length) :
    ∃ u v, s = u ++ v ∧ LyndonList u ∧ LyndonList v ∧ word u ++ word v < word v ++ word u := by
  obtain _ | ⟨i,s⟩ := s
  · simp at hl
  obtain ⟨v,hv,hv',hm⟩ := min_tail (hs.positive.suffix (List.suffix_cons _ _))
    (by rintro rfl; simp at hl)
  have lt := hs.least v hv'.ne (fun e => by
    have := hv.length_le; rw [e, List.length_cons] at this; omega)
    (hv.trans (List.suffix_cons ..))
  obtain ⟨r,rfl⟩ := hv
  let u := i::r
  change word (u ++ v) < word v at lt
  rw [word_append] at lt
  have hu : Positive u := hs.positive.prefix (List.prefix_append u v)
  refine ⟨u, v, rfl, ⟨hu, by simp [u], ?_⟩, hv', lt.trans_le (le_append ..)⟩
  intro t ht he ht'
  by_contra! h
  have htv := lt_of_le_of_lt (h.trans (le_append _ _)) lt
  have htt : t <:+ r := by
    obtain ⟨(_ | ⟨a,p⟩), h'⟩ := ht'
    · exact (he h').elim
    exact ⟨p, (List.cons.inj h').2⟩
  have hw : t ++ v <:+ r ++ v := by
    obtain ⟨p, rfl⟩ := htt
    exact ⟨p, by rw [List.append_assoc]⟩
  have h' := hm _ hw (List.append_ne_nil_of_right_ne_nil _ hv'.ne)
  rw [word_append] at h'
  exact h'.not_gt (hv'.append_lt (hu.suffix ht') ht htv)

open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Actor

/-- One displacement in each weight used in the index list suffices. -/
theorem LyndonList.test {A : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {k : Shift r}
    (gens : ∀ i ∈ u, ∃ a s, Test k (word [i]) a s)
    (h : LyndonList u) : ∃ a s, Test k (word u) a s := by
  induction u using WellFounded.induction (measure (fun v : List ℕ => v.length)).wf with
  | h u ih =>
    by_cases hl : 2 ≤ u.length
    · obtain ⟨p,q,rfl,hp,hq,hl⟩ := h.factor hl
      have lp := List.length_pos_iff.mpr hp.ne
      have lq := List.length_pos_iff.mpr hq.ne
      obtain ⟨a,s,hs⟩ := ih p (by change p.length < (p ++ q).length; rw [List.length_append]; omega) (fun i hi => gens i (List.mem_append_left _ hi)) hp
      obtain ⟨b,t,ht⟩ := ih q (by change q.length < (p ++ q).length; rw [List.length_append]; omega) (fun i hi => gens i (List.mem_append_right _ hi)) hq
      rw [word_append]
      exact ⟨_,_, hs.bracket ht hl⟩
    rcases u with _|⟨i,_|⟨j,u⟩⟩
    · exact (h.ne rfl).elim
    · exact gens i (by simp)
    · simp at hl

theorem Deligne.single {i : ℕ} (h : Odd i) : Deligne [i] where
  toLyndonList := LyndonList.single (pos_of_odd h)
  odd _ hn := (List.mem_singleton.mp hn).symm ▸ h

theorem Deligne.test {A : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {k : Shift r}
    (gens : ∀ i, Odd i → ∃ a s, Test k (word [i]) a s)
    (h : Deligne u) : ∃ a s, Test k (word u) a s :=
  h.toLyndonList.test fun i hi => gens i (h.odd i hi)

end TruthMines.DeligneEulerSums
