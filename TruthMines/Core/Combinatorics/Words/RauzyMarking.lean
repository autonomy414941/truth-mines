module

public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Short-transition overlap links and Rauzy branching markings

Combinatorial compression machinery for infinite words of low subword complexity:

* **Short-transition overlap links (`Links`)**: when a family `R i s` of transitions of length
  `s < n` shares fixed initial and terminal factors of length `m ≥ 2n`, the excess over any
  shortest transition overlaps with itself (`Links.overlap`), implying affine-cocycle commutation
  (`Links.commute_cocycle`) and radix-`b` block commutation (`Links.commute`, `Links.extend`).
* **Rauzy branching markings (`Marking`)**: marking every branching length-`m` factor, a prescribed
  starting factor, and one recurrent factor yields at most `K + 2` marked factors (`marking`).
  Consecutive marked positions (`Marking.Gap`) split every interval of length `n` (`Marking.split`),
  have gap length at most `words d m + 1` by pigeonhole (`Marking.gap_bound`), and are uniquely
  determined—both length and factor—by the initial tag and one lookahead letter
  (`Marking.gap_word`).
* **Shared compression interfaces**: tag-pair short-transition links (`Marking.tagRel`,
  `Marking.tagLinks`, `Marking.tagRel_sub`) and forced-gap lookup tables (`Marking.forced_table`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Combinatorics.Words

open Set Filter

/-! ### Short-transition overlap links -/

section OverlapLinks

variable {b n m i j p s t r : ℕ} {x : ℝ} {d : ℕ → ℤ}

/-- A family `R` of transitions of length `< n` sharing fixed initial and terminal factors of
length `m ≥ 2 * n`. -/
structure Links (d : ℕ → ℤ) (m n : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  room : 2 * n ≤ m
  short : ∀ {i s}, R i s → s < n
  first : ∀ {i s j t}, R i s → R j t → block d m i = block d m j
  last : ∀ {i s j t}, R i s → R j t → block d m (i + s) = block d m (j + t)

namespace Links

variable {R : ℕ → ℕ → Prop}

theorem overlap (h : Links d m n R) (hr : R i r) (hs : R j s) (hrs : r ≤ s)
    (ht : t < n) :
    block d t ((i + r) + (s - r)) = block d t (i + r) := by
  have hm := h.room
  have hs' := h.short hs
  rw [add_assoc, Nat.add_sub_of_le hrs]
  exact (block_shift (h.first hr hs) (by omega)).trans (block_mono (h.last hs hr) (by omega))

/-- Affine-cocycle commutation across two short transitions extending a reference
transition `hr`. -/
theorem commute_cocycle {α : Type*} [CommRing α] (h : Links d m n R)
    (eval weight : ℕ → ℕ → α)
    (heval : ∀ {u v k}, block d k u = block d k v → eval u k = eval v k)
    (hadd : ∀ u k l, eval u (k + l) = eval u k + weight u k * eval (u + k) l)
    (hr : R i r) (hs : R j s) (ht : R p t) (hrs : r ≤ s) (hrt : r ≤ t) :
    eval (i + r) (s - r) * (1 - weight (i + r) (t - r)) =
      (1 - weight (i + r) (s - r)) * eval (i + r) (t - r) := by
  have h₁ := heval (h.overlap hr hs hrs (show t - r < n by have := h.short ht; omega))
  have h₂ := heval (h.overlap hr ht hrt (show s - r < n by have := h.short hs; omega))
  have he := congrArg (eval (i + r)) (Nat.add_comm (s - r) (t - r))
  rw [hadd, hadd, h₁, h₂] at he
  linear_combination he

theorem commute (h : Links (digit b x) m n R)
    (hr : R i r) (hs : R j s) (ht : R p t) (hrs : r ≤ s) (hrt : r ≤ t) :
    ((b : ℤ) ^ (t - r) - 1) * code b x (s - r) (i + r) =
    ((b : ℤ) ^ (s - r) - 1) * code b x (t - r) (i + r) := by
  have h₁ := code_of_block (h.overlap hr hs hrs
    (show t - r < n by have := h.short ht; omega))
  have h₂ := code_of_block (h.overlap hr ht hrt
    (show s - r < n by have := h.short hs; omega))
  have he := congrArg (fun k => code b x k (i + r)) (Nat.add_comm (s - r) (t - r))
  rw [code_add, code_add, h₁, h₂] at he
  linarith

theorem extend (h : Links (digit b x) m n R)
    (hr : R i r) (hs : R j s) (hrs : r ≤ s) :
    code b x s j =
      (b : ℤ) ^ (s - r) * code b x r i + code b x (s - r) (i + r) := by
  have hm := h.room
  have hs' := h.short hs
  rw [code_of_block (block_mono (h.first hs hr) (show s ≤ m by omega)),
    ← code_add, Nat.add_sub_of_le hrs]

end Links

end OverlapLinks

/-! ### Rauzy branching markings and deterministic forced paths -/

section RauzyMarkings

variable {d : ℕ → ℤ} {m K i j n p q : ℕ}

/-- A marking of positions in `d` encoding at most `K + 2` distinct marked length-`m` factors,
with recurrent returns and deterministic right extension outside marked positions. -/
structure Marking (d : ℕ → ℤ) (m K : ℕ) where
  mark : ℕ → Prop
  tag : ℕ → Fin (K + 2)
  returns : ∀ i, ∃ j, i < j ∧ mark j
  same : ∀ {i j}, block d m i = block d m j → (mark i ↔ mark j)
  read : ∀ {i j}, mark i → mark j → tag i = tag j → block d m i = block d m j
  forced : ∀ {i j}, ¬ mark i → block d m i = block d m j →
    block d m (i + 1) = block d m (j + 1)

theorem marking (hd : (range d).Finite) (h : (branches d m).ncard ≤ K) (start : ℕ) :
    ∃ M : Marking d m K, M.mark start := by
  classical
  have hf := finite_blocks hd m
  have : Finite (range (block d m)) := hf.to_subtype
  have he : ∃ v : range (block d m), ∃ᶠ i in atTop, block d m i = v.val := by
    apply frequently_exists.mp
    exact (Eventually.of_forall fun i => ⟨⟨_, mem_range_self i⟩, rfl⟩).frequently
  obtain ⟨v, hv⟩ := he
  let S := insert (block d m start) (insert v.val (branches d m))
  have hs : S.Finite := ((hf.subset branches_subset).insert _).insert _
  have hn : S.ncard ≤ K + 2 :=
    (ncard_insert_le ..).trans (Nat.add_le_add_right
      ((ncard_insert_le ..).trans (Nat.add_le_add_right h 1)) 1)
  let _ := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hn
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin (K + 2)) by simpa using hn)
  let P (i : ℕ) := block d m i ∈ S
  let f (i : ℕ) := if hi : P i then g ⟨_, hi⟩ else 0
  refine ⟨⟨P, f, ?_, ?_, ?_, ?_⟩, mem_insert _ _⟩
  · intro i
    obtain ⟨j, hj, hj'⟩ := (hv.and_eventually (eventually_gt_atTop i)).exists
    exact ⟨j, hj', by simp [P, hj, S]⟩
  · intro i j he
    simp only [P, he]
  · intro i j hi hj he
    simp only [f, dite_eq_left hi, dite_eq_left hj] at he
    exact congrArg Subtype.val (g.injective he)
  · intro i j hi he
    by_contra hne
    exact hi (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨i, j, rfl, he.symm, hne⟩))

namespace Marking

variable (M : Marking d m K)

/-- Consecutive marked positions with no strictly intermediate mark. -/
def Gap (i j : ℕ) : Prop :=
  i < j ∧ M.mark i ∧ M.mark j ∧ ∀ k, i < k → k < j → ¬ M.mark k

theorem split (hi : M.mark i) (hn : 0 < n) :
    ∃ u v, i ≤ u ∧ u < i + n ∧ i + n ≤ v ∧ M.Gap u v := by
  classical
  let u := Nat.findGreatest M.mark (i + n - 1)
  have he : i ≤ i + n - 1 := by omega
  have h₁ : i ≤ u := Nat.le_findGreatest he hi
  have h₂ : u ≤ i + n - 1 := Nat.findGreatest_le _
  have h₃ : M.mark u := Nat.findGreatest_spec he hi
  let v := Nat.find (M.returns u)
  have hv : u < v ∧ M.mark v := Nat.find_spec (M.returns u)
  have h₄ : v ≤ i + n - 1 → v ≤ u := fun h => Nat.le_findGreatest h hv.2
  exact ⟨u, v, h₁, by omega, by omega, hv.1, h₃, hv.2, fun k hu hk hh =>
    Nat.find_min (M.returns u) hk ⟨hu, hh⟩⟩

theorem propagate {a c l : ℕ} (h : block d m a = block d m c)
    (hf : ∀ k, a ≤ k → k < a + l → ¬ M.mark k) :
    block d m (a + l) = block d m (c + l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [← add_assoc, ← add_assoc]
    exact M.forced (hf _ (by omega) (by omega)) (ih (fun k hk h' => hf k hk (by omega)))

theorem gap_bound (hd : (range d).Finite) (h : M.Gap i j) :
    j - i ≤ words d m + 1 := by
  classical
  let V := range (block d m)
  let _ := (finite_blocks hd m).fintype
  have hv : Fintype.card V = words d m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  by_contra! h'
  let g (t : Fin (words d m + 1)) : V := ⟨_, mem_range_self (i + 1 + t.val)⟩
  obtain ⟨a, c, hac, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by rw [hv, Fintype.card_fin]; omega)
  have ht (u v : Fin (words d m + 1)) (huv : u < v) (heq : g u = g v) : False := by
    let p := i + 1 + u.val
    let q := i + 1 + v.val
    have hu : i < p := by unfold p; omega
    have hq : p < q := by unfold p q; omega
    have hj : q < j := by unfold q; omega
    have he' : block d m p = block d m q := congrArg Subtype.val heq
    have hk := M.propagate (l := j - q) he' (fun k hk hl => h.2.2.2 k (by omega) (by omega))
    rw [Nat.add_sub_of_le hj.le] at hk
    exact h.2.2.2 _ (by omega) (by omega) ((M.same hk).mpr h.2.2.1)
  exact (lt_or_gt_of_ne hac).elim (fun ha => ht _ _ ha he) (fun ha => ht _ _ ha he.symm)

private theorem next_le {M : Marking d m K} (h : M.Gap i j) (h' : M.Gap p q)
    (hs : block d m (i + 1) = block d m (p + 1)) : q - p ≤ j - i := by
  have hi := h.1
  have hp := h'.1
  have he := M.propagate (l := j - (i + 1)) hs
    (fun k hk hk' => h.2.2.2 k (by omega) (by omega))
  rw [Nat.add_sub_of_le hi] at he
  by_contra! hlt
  exact h'.2.2.2 _ (by omega) (by omega) ((M.same he).mp h.2.2.1)

theorem gap_word {M : Marking d m K} (hm : 0 < m) (h : M.Gap i j) (h' : M.Gap p q)
    (ht : M.tag i = M.tag p) (he : d (i + m) = d (p + m)) :
    j - i = q - p ∧ block d (j - i) i = block d (j - i) p := by
  have h₀ := M.read h.2.1 h'.2.1 ht
  have hs := block_succ (append_digit h₀ he)
  refine ⟨le_antisymm (next_le h' h hs.symm) (next_le h h' hs), ?_⟩
  funext r
  have hh : block d m (i + r.val) = block d m (p + r.val) := by
    rcases Nat.eq_zero_or_pos r.val with hr | hr
    · simpa only [hr, add_zero] using h₀
    rw [show i + r.val = i + 1 + (r.val - 1) by omega,
      show p + r.val = p + 1 + (r.val - 1) by omega]
    exact M.propagate hs (fun k hk hk' => h.2.2.2 k (by omega) (by omega))
  simpa only [block, add_zero] using congrFun hh ⟨0, hm⟩

/-- Short transitions strictly shorter than `n` between marked positions carrying a prescribed
pair of tags. -/
def tagRel (n : ℕ) (e : Fin (K + 2) × Fin (K + 2)) (i s : ℕ) : Prop :=
  s < n ∧ M.mark i ∧ M.tag i = e.1 ∧ M.mark (i + s) ∧ M.tag (i + s) = e.2

theorem tagLinks (hm : 2 * n ≤ m) (e : Fin (K + 2) × Fin (K + 2)) :
    Links d m n (M.tagRel n e) where
  room := hm
  short h := h.1
  first h k := M.read h.2.1 k.2.1 (h.2.2.1.trans k.2.2.1.symm)
  last h k := M.read h.2.2.2.1 k.2.2.2.1 (h.2.2.2.2.trans k.2.2.2.2.symm)

theorem tagRel_sub {u : ℕ} (hi : M.mark i) (hu : M.mark u) (hle : i ≤ u) (hlt : u < i + n) :
    M.tagRel n (M.tag i, M.tag u) i (u - i) := by
  unfold tagRel
  rw [Nat.add_sub_of_le hle]
  exact ⟨by omega, hi, rfl, hu, rfl⟩

/-- Every forced gap starting from a given marked tag `tag₀` and lookahead letter `letter`
evaluates to the same bounded table entry `D` of length at most `(K + 1) * n`. -/
theorem forced_table {α : Type*} (hd : (range d).Finite)
    (hn : 0 < n) (hm : 2 * n ≤ m) (hw : words d m ≤ K * n)
    (eval : ℕ → ℕ → α)
    (heval : ∀ {u p t}, block d t u = block d t p → eval u t = eval p t)
    {bound : α → Prop} {z₀ : α} (hz₀ : bound z₀)
    (hbound : ∀ p t, t ≤ (K + 1) * n → bound (eval p t))
    (tag₀ : Fin (K + 2)) (letter : ℤ) :
    ∃ D : α, bound D ∧ ∀ u v, M.Gap u v → M.tag u = tag₀ →
      d (u + m) = letter → eval u (v - u) = D := by
  classical
  by_cases he : ∃ u v, M.Gap u v ∧ M.tag u = tag₀ ∧ d (u + m) = letter
  · obtain ⟨p, q, h, ht, hl⟩ := he
    have hgb := M.gap_bound hd h
    refine ⟨eval p (q - p), hbound p (q - p) (by rw [add_mul]; omega), fun u v h' ht' hl' => ?_⟩
    obtain ⟨hle, hbl⟩ := M.gap_word (by omega) h' h (ht'.trans ht.symm) (hl'.trans hl.symm)
    rw [heval hbl, hle]
  · exact ⟨z₀, hz₀, fun u v h ht hl => (he ⟨u, v, h, ht, hl⟩).elim⟩

end Marking

end RauzyMarkings

end TruthMines.Core.Combinatorics.Words
