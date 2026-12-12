module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

/-!
# One binary and thirteen ternary coordinates at minimum distance ten

Eleven words would attain the integral Plotkin bound. Their two binary fibres
would give ternary equidistant codes of sizes six and five, with every cross
distance nine. The separate finite certificate in `experiments/mixed-hamming-codes`
checks exactly the hypothesis `NoExtension` of `optimal_size_of_noExtension`.
The ten-word construction is unconditional.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes

open Finset

abbrev TernaryWord := Fin 13 → Fin 3
abbrev Word := Fin 2 × TernaryWord

def ternaryDistance (u v : TernaryWord) : ℕ :=
  ∑ k, if u k = v k then 0 else 1

def distance (u v : Word) : ℕ :=
  (if u.1 = v.1 then 0 else 1) + ternaryDistance u.2 v.2

/-- A positive minimum distance forces the indexing map to be injective. -/
def HasCode (m : ℕ) : Prop :=
  ∃ w : Fin m → Word, ∀ i j, i ≠ j → 10 ≤ distance (w i) (w j)

/-- The finite statement checked by the orbit and clique certificate. -/
def NoExtension : Prop :=
  ¬ ∃ (x : Fin 6 → TernaryWord) (y : Fin 5 → TernaryWord),
    (∀ i j, i ≠ j → ternaryDistance (x i) (x j) = 10) ∧
    (∀ i j, i ≠ j → ternaryDistance (y i) (y j) = 10) ∧
    (∀ i j, ternaryDistance (x i) (y j) = 9)

/-- Number of occurrences of one symbol in a column on eleven words. -/
def multiplicity {q : ℕ} (c : Fin 11 → Fin q) (a : Fin q) : ℕ :=
  (univ.filter fun i => c i = a).card

private def contribution {q : ℕ} (c : Fin 11 → Fin q) : ℕ :=
  ∑ i, ∑ j, if c i = c j then 0 else 1

private theorem sum_multiplicity {q : ℕ} (c : Fin 11 → Fin q) :
    ∑ a, multiplicity c a = 11 := by
  simpa [multiplicity] using sum_fiberwise univ c (fun _ => (1 : ℕ))

private theorem contribution_eq {q : ℕ} (c : Fin 11 → Fin q) :
    contribution c = ∑ a, multiplicity c a * (11 - multiplicity c a) := by
  unfold contribution
  rw [← sum_fiberwise univ c]
  refine sum_congr rfl fun a _ => sum_const_nat ?_
  intro i hi
  rw [(mem_filter.mp hi).2]
  have h := card_filter_add_card_filter_not (s := univ) (fun j => c j = a)
  have he : (∑ j, if a = c j then 0 else 1 : ℕ) =
      (univ.filter fun j => ¬c j = a).card := by
    rw [card_filter]
    exact sum_congr rfl fun j _ => by simp only [show (a = c j) ↔ c j = a from eq_comm, ite_not]
  rw [he]
  simp only [card_univ, Fintype.card_fin] at h
  unfold multiplicity
  omega

private theorem binary_column (c : Fin 11 → Fin 2) :
    contribution c ≤ 60 ∧ (contribution c = 60 →
      ∃ a b, a ≠ b ∧ multiplicity c a = 6 ∧ multiplicity c b = 5) := by
  have hc := sum_multiplicity c
  rw [Fin.sum_univ_two] at hc
  have check : ∀ a b : Fin 12, a.val + b.val = 11 →
      a.val * (11 - a.val) + b.val * (11 - b.val) ≤ 60 ∧
      (a.val * (11 - a.val) + b.val * (11 - b.val) = 60 →
        a.val = 6 ∨ b.val = 6) := by decide
  rw [contribution_eq, Fin.sum_univ_two]
  obtain ⟨le, eq⟩ := check ⟨multiplicity c 0, by omega⟩ ⟨multiplicity c 1, by omega⟩ hc
  refine ⟨le, fun h => ?_⟩
  rcases eq h with h0 | h1
  · exact ⟨0, 1, by decide, h0, by change multiplicity c 0 = 6 at h0; omega⟩
  · exact ⟨1, 0, by decide, h1, by change multiplicity c 1 = 6 at h1; omega⟩

private theorem ternary_column (c : Fin 11 → Fin 3) : contribution c ≤ 80 := by
  have hc := sum_multiplicity c
  rw [Fin.sum_univ_three] at hc
  have check : ∀ a b e : Fin 12, a.val + b.val + e.val = 11 →
      a.val * (11 - a.val) + b.val * (11 - b.val) + e.val * (11 - e.val) ≤ 80 := by
    decide +kernel
  rw [contribution_eq, Fin.sum_univ_three]
  exact check ⟨multiplicity c 0, by omega⟩ ⟨multiplicity c 1, by omega⟩
    ⟨multiplicity c 2, by omega⟩ hc

private theorem total_distance (w : Fin 11 → Word) :
    (∑ i, ∑ j, distance (w i) (w j)) =
      contribution (fun i => (w i).1) + ∑ k, contribution (fun i => (w i).2 k) := by
  simp only [distance, ternaryDistance, contribution, sum_add_distrib]
  refine congrArg (fun t => contribution (fun i => (w i).1) + t) ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun k i =>
    ∑ j, if (w i).2 k = (w j).2 k then (0 : ℕ) else 1)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Ordered distance sum at least 11 · 10 · 10 and at most 60 + 13 · 80.
Both are 1100, forcing equality in every pair and in the binary column. -/
theorem plotkin_equality (w : Fin 11 → Word)
    (h : ∀ i j, i ≠ j → 10 ≤ distance (w i) (w j)) :
    (∀ i j, i ≠ j → distance (w i) (w j) = 10) ∧
      ∃ a b, a ≠ b ∧ multiplicity (fun i => (w i).1) a = 6 ∧
        multiplicity (fun i => (w i).1) b = 5 := by
  let lower (i j : Fin 11) : ℕ := if i = j then 0 else 10
  have hl (i : Fin 11) : ∑ j, lower i j = 100 := by
    have hc := card_filter_add_card_filter_not (s := univ) (fun j => i = j)
    have heq : (univ.filter fun j => i = j) = {i} := by ext j; simp [eq_comm]
    rw [heq, card_singleton, card_univ, Fintype.card_fin] at hc
    have hn : (univ.filter fun j => ¬i = j).card = 10 := by omega
    unfold lower
    rw [sum_ite, sum_const_zero, zero_add, sum_const, hn]
    rfl
  have hlo : (∑ i, ∑ j, lower i j) = 1100 := by simp [hl]
  have hp (i j : Fin 11) (_ : j ∈ univ) : lower i j ≤ distance (w i) (w j) := by
    by_cases hij : i = j
    · simp [lower, hij]
    · simpa [lower, hij] using h i j hij
  have hr (i : Fin 11) (_ : i ∈ univ) := sum_le_sum (hp i)
  have hle := sum_le_sum hr
  have ht : (∑ k, contribution (fun i => (w i).2 k)) ≤ 1040 :=
    (sum_le_sum (s := univ) fun k _ => ternary_column (fun i => (w i).2 k)).trans
      (by simp)
  obtain ⟨hb, split⟩ := binary_column (fun i => (w i).1)
  have he := total_distance w
  have hs : (∑ i, ∑ j, lower i j) = ∑ i, ∑ j, distance (w i) (w j) := by omega
  refine ⟨?_, split (by omega)⟩
  intro i j hij
  have hi := (sum_eq_sum_iff_of_le hr).mp hs i (mem_univ i)
  simpa [lower, hij] using ((sum_eq_sum_iff_of_le (hp i)).mp hi j (mem_univ j)).symm

private theorem fibre {q m : ℕ} {c : Fin 11 → Fin q} {a : Fin q}
    (h : multiplicity c a = m) :
    ∃ f : Fin m → Fin 11, Function.Injective f ∧ ∀ i, c (f i) = a := by
  have hc : Fintype.card {i // c i = a} = m := (Fintype.card_subtype _).trans h
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

theorem upper_of_noExtension (hno : NoExtension) {m : ℕ} (h : HasCode m) : m ≤ 10 := by
  by_contra ht
  obtain ⟨v, hv⟩ := h
  let e : Fin 11 ↪ Fin m := Fin.castLEEmb (by omega)
  let w (i : Fin 11) := v (e i)
  obtain ⟨hd, a, b, hab, ha, hb⟩ :=
    plotkin_equality w fun i j hij => hv _ _ (e.injective.ne hij)
  obtain ⟨f, hf, hfa⟩ := fibre ha
  obtain ⟨g, hg, hgb⟩ := fibre hb
  change ∀ i, (w (f i)).1 = a at hfa
  change ∀ i, (w (g i)).1 = b at hgb
  refine hno ⟨fun i => (w (f i)).2, fun i => (w (g i)).2, ?_, ?_, ?_⟩
  · intro i j hij
    simpa [distance, hfa] using hd _ _ (hf.ne hij)
  · intro i j hij
    simpa [distance, hgb] using hd _ _ (hg.ne hij)
  · intro i j
    have hne : f i ≠ g j := fun he => hab ((hfa i).symm.trans (he ▸ hgb j))
    have hh := hd _ _ hne
    simp only [distance, hfa, hgb, ite_eq_right hab] at hh
    change ternaryDistance (w (f i)).2 (w (g j)).2 = 9
    omega

/-- Explicit lower-bound witness. -/
def construction : Fin 10 → Word := ![
  (1, ![2, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1]),
  (1, ![0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 2, 0]),
  (0, ![2, 1, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 2]),
  (0, ![0, 2, 2, 2, 0, 2, 1, 2, 0, 0, 2, 1, 2]),
  (0, ![1, 0, 0, 2, 2, 1, 0, 2, 1, 1, 0, 2, 0]),
  (1, ![1, 1, 1, 2, 0, 0, 1, 1, 0, 2, 0, 0, 0]),
  (1, ![1, 0, 2, 0, 1, 0, 0, 2, 2, 2, 1, 1, 2]),
  (0, ![2, 0, 1, 0, 1, 2, 2, 1, 1, 0, 2, 0, 0]),
  (0, ![0, 2, 1, 0, 0, 1, 2, 0, 2, 2, 0, 2, 1]),
  (1, ![0, 2, 0, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1])]

theorem ten_words : HasCode 10 := by
  refine ⟨construction, ?_⟩
  decide +kernel

/-- The upper bound uses the independently checked finite obstruction. -/
theorem optimal_size_of_noExtension (hno : NoExtension) :
    HasCode 10 ∧ ∀ m, HasCode m → m ≤ 10 :=
  ⟨ten_words, fun _ => upper_of_noExtension hno⟩

end TruthMines.MixedHammingCodes
