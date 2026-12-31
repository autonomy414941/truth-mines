/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce

/-!
# Myhill's Isomorphism Theorem and Cylinders

This module formalizes Myhill's Isomorphism Theorem (1955) and the characterization of
cylinders and padding functions on `ℕ`:

1. **Recursive isomorphism** (`RecursivelyIsomorphic`): existence of a computable bijection
   `e : α ≃ β` (`e.Computable`) preserving predicate membership.
2. **Effective back-and-forth construction** (`followChain`, `extendLeft`, `extendRight`,
   `myhillStage`): a bounded stage-by-stage computable Cantor–Schröder–Bernstein construction
   turning two computable injections `f, g : ℕ → ℕ` witnessing `OneOneEquiv p q` into a
   computable bijection `e : ℕ ≃ ℕ`.
3. **Myhill's Isomorphism Theorem** (`oneOneEquiv_iff_exists_computable_equiv`,
   `oneOneEquiv_iff_recursivelyIsomorphic`, `oneOneEquiv_iff_recursivelyIsomorphic_denumerable`):
   two predicates on `ℕ` (or on any denumerable types) are one-one equivalent if and only if
   they are recursively isomorphic.
4. **Cylinders and padding** (`cylindrification`, `IsCylinder`, `HasPaddingFunction`,
   `oneOneReducible_of_manyOneReducible_of_isCylinder`,
   `isCylinder_iff_recursivelyIsomorphic_cylindrification`,
   `isCylinder_iff_manyOneReducible_imp_oneOneReducible`,
   `isCylinder_iff_hasPaddingFunction`): Rogers–Young characterization of cylinders.

## References

- J. Myhill, *Creative sets*, Z. Math. Logik Grundlag. Math. 1 (1955), 97–108.
- H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*,
  McGraw-Hill, 1967, Chapter 7.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter III.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 2.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Computability.MyhillAndCreativeSets

open Function

/-! ### Recursive Isomorphism -/

/-- Two predicates `p : α → Prop` and `q : β → Prop` are *recursively isomorphic* if there is
a computable bijection `e : α ≃ β` such that `p x ↔ q (e x)` for all `x`. -/
def RecursivelyIsomorphic {α β : Type*} [Primcodable α] [Primcodable β]
    (p : α → Prop) (q : β → Prop) : Prop :=
  ∃ e : α ≃ β, e.Computable ∧ ∀ x, p x ↔ q (e x)

theorem recursivelyIsomorphic_refl {α : Type*} [Primcodable α] (p : α → Prop) :
    RecursivelyIsomorphic p p :=
  ⟨Equiv.refl α, ⟨Computable.id, Computable.id⟩, fun _ => Iff.rfl⟩

theorem RecursivelyIsomorphic.symm {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (h : RecursivelyIsomorphic p q) :
    RecursivelyIsomorphic q p := by
  rcases h with ⟨e, he, hpq⟩
  refine ⟨e.symm, he.symm, fun y => ?_⟩
  simpa using (hpq (e.symm y)).symm

theorem RecursivelyIsomorphic.trans {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {p : α → Prop} {q : β → Prop} {r : γ → Prop}
    (h₁ : RecursivelyIsomorphic p q) (h₂ : RecursivelyIsomorphic q r) :
    RecursivelyIsomorphic p r := by
  rcases h₁ with ⟨e₁, he₁, hpq⟩
  rcases h₂ with ⟨e₂, he₂, hqr⟩
  exact ⟨e₁.trans e₂, he₁.trans he₂, fun x => (hpq x).trans (hqr (e₁ x))⟩

theorem RecursivelyIsomorphic.to_oneOneEquiv {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (h : RecursivelyIsomorphic p q) :
    OneOneEquiv p q := by
  rcases h with ⟨e, he, hpq⟩
  have hpeq : p = q ∘ e := funext fun x => propext (hpq x)
  rw [hpeq]
  exact OneOneEquiv.of_equiv he

/-! ### Effective Back-and-Forth Construction -/

section BackAndForth

/-- Invariant for a finite partial bijection `L : List (ℕ × ℕ)` between `p` and `q`:
both coordinate projections have no duplicates and every pair preserves membership. -/
def ValidPartialBij (p q : ℕ → Prop) (L : List (ℕ × ℕ)) : Prop :=
  (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup ∧ ∀ ab ∈ L, p ab.1 ↔ q ab.2

private lemma validPartialBij_nil (p q : ℕ → Prop) : ValidPartialBij p q [] :=
  ⟨List.nodup_nil, List.nodup_nil, fun _ h => by simp at h⟩

private lemma validPartialBij_swap {p q : ℕ → Prop} {L : List (ℕ × ℕ)}
    (h : ValidPartialBij p q L) : ValidPartialBij q p (L.map Prod.swap) := by
  rcases h with ⟨hfst, hsnd, hmem⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using hsnd
  · simpa [List.map_map, Function.comp_def] using hfst
  · intro ab hab
    rcases List.mem_map.mp hab with ⟨cd, hcd, rfl⟩
    exact (hmem cd hcd).symm

private lemma eq_snd_of_nodup_fst {L : List (ℕ × ℕ)} (h : (L.map Prod.fst).Nodup)
    {a b₁ b₂ : ℕ} (h₁ : (a, b₁) ∈ L) (h₂ : (a, b₂) ∈ L) : b₁ = b₂ := by
  induction L with
  | nil => simp at h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with hEq | h₂'
      · exact (Prod.mk.inj hEq).2.symm
      · exfalso
        exact h.1 ⟨(a, b₂), h₂', rfl⟩
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exfalso
        exact h.1 ⟨(a, b₁), h₁', rfl⟩
      · exact ih h.2 h₁' h₂'

private lemma eq_fst_of_nodup_snd {L : List (ℕ × ℕ)} (h : (L.map Prod.snd).Nodup)
    {a₁ a₂ b : ℕ} (h₁ : (a₁, b) ∈ L) (h₂ : (a₂, b) ∈ L) : a₁ = a₂ := by
  have hswap : ((L.map Prod.swap).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using h
  exact eq_snd_of_nodup_fst hswap
    (List.mem_map_of_mem (f := Prod.swap) h₁)
    (List.mem_map_of_mem (f := Prod.swap) h₂)

private lemma mem_of_lookup_eq_some {L : List (ℕ × ℕ)} {x y : ℕ}
    (h : List.lookup x L = some y) : (x, y) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hxa : (x == a) = true
    · rw [hxa] at h
      simp only [Option.some.injEq] at h
      have hxaeq : x = a := beq_iff_eq.mp hxa
      subst hxaeq
      subst h
      exact List.mem_cons_self
    · have hxaf : (x == a) = false := Bool.eq_false_iff.mpr hxa
      rw [hxaf] at h
      exact List.mem_cons_of_mem _ (ih h)

private lemma lookup_eq_none_iff_not_mem_fst {L : List (ℕ × ℕ)} {x : ℕ} :
    List.lookup x L = none ↔ x ∉ L.map Prod.fst := by
  induction L with
  | nil => simp [List.lookup]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup, List.map_cons, List.mem_cons, not_or]
    by_cases hxa : (x == a) = true
    · rw [hxa]
      have hxaeq : x = a := beq_iff_eq.mp hxa
      simp [hxaeq]
    · have hxaf : (x == a) = false := Bool.eq_false_iff.mpr hxa
      rw [hxaf]
      have hxne : x ≠ a := fun h => hxa (beq_iff_eq.mpr h)
      simp [hxne, ih]

private lemma mem_of_lookup_swap_eq_some {L : List (ℕ × ℕ)} {y a : ℕ}
    (h : List.lookup y (L.map Prod.swap) = some a) : (a, y) ∈ L := by
  have hmem : (y, a) ∈ L.map Prod.swap := mem_of_lookup_eq_some h
  rcases List.mem_map.mp hmem with ⟨⟨u, v⟩, huv, heq⟩
  cases heq
  exact huv

private lemma lookup_swap_eq_none_iff {L : List (ℕ × ℕ)} {y : ℕ} :
    List.lookup y (L.map Prod.swap) = none ↔ y ∉ L.map Prod.snd := by
  rw [lookup_eq_none_iff_not_mem_fst]
  simp [List.map_map, Function.comp_def]

/-- Follow the back-and-forth chain starting at `x` under `f` and finite partial bijection `L`:
while `f cur` is already in the codomain of `L`, step to its partner in the domain of `L`. -/
def followChain (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    match List.lookup (f (followChain f L x k)) (L.map Prod.swap) with
    | none => followChain f L x k
    | some a => a

private lemma followChain_preserves {p q : ℕ → Prop} {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hL : ValidPartialBij p q L) (hf : ∀ a, p a ↔ q (f a)) :
    ∀ k, p (followChain f L x k) ↔ p x
  | 0 => Iff.rfl
  | k + 1 => by
    simp only [followChain]
    cases hlu : List.lookup (f (followChain f L x k)) (L.map Prod.swap) with
    | none => exact followChain_preserves hL hf k
    | some a =>
      have hmem : (a, f (followChain f L x k)) ∈ L := mem_of_lookup_swap_eq_some hlu
      exact (hL.2.2 _ hmem).trans ((hf _).symm.trans (followChain_preserves hL hf k))

private lemma followChain_stable {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ} {k : ℕ}
    (h : List.lookup (f (followChain f L x k)) (L.map Prod.swap) = none) :
    ∀ m, k ≤ m → followChain f L x m = followChain f L x k := by
  intro m hm
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hm
    subst hk
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hm' : followChain f L x m = followChain f L x k := ih (Nat.le_of_lt_succ hlt)
      simp only [followChain, hm', h]

private lemma followChain_injective_prefix {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hf_inj : Injective f) (hfst : (L.map Prod.fst).Nodup) (hx : x ∉ L.map Prod.fst)
    {m : ℕ} (hstep : ∀ j < m, List.lookup (f (followChain f L x j)) (L.map Prod.swap) ≠ none) :
    ∀ i j, i < j → j ≤ m → followChain f L x i ≠ followChain f L x j := by
  intro i
  induction i with
  | zero =>
    intro j hj hjm heq
    cases j with
    | zero => exact Nat.lt_irrefl 0 hj
    | succ j' =>
      have hne := hstep j' (Nat.lt_of_succ_le hjm)
      cases hlu : List.lookup (f (followChain f L x j')) (L.map Prod.swap) with
      | none => exact hne hlu
      | some a =>
        have hstep_eq : followChain f L x (j' + 1) = a := by simp [followChain, hlu]
        have hmem : (a, f (followChain f L x j')) ∈ L := mem_of_lookup_swap_eq_some hlu
        have hax : x = a := by
          rw [← hstep_eq]
          exact heq
        exact hx (List.mem_map.mpr ⟨(a, f (followChain f L x j')), hmem, hax.symm⟩)
  | succ i' ih =>
    intro j hj hjm heq
    cases j with
    | zero => exact (Nat.not_lt_zero _ hj).elim
    | succ j' =>
      have hi' : i' < m := Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self i') hj) hjm
      have hj' : j' < m := Nat.lt_of_succ_le hjm
      have hnei := hstep i' hi'
      have hnej := hstep j' hj'
      cases hlui : List.lookup (f (followChain f L x i')) (L.map Prod.swap) with
      | none => exact hnei hlui
      | some ai =>
        cases hluj : List.lookup (f (followChain f L x j')) (L.map Prod.swap) with
        | none => exact hnej hluj
        | some aj =>
          have hci : followChain f L x (i' + 1) = ai := by simp [followChain, hlui]
          have hcj : followChain f L x (j' + 1) = aj := by simp [followChain, hluj]
          have haij : ai = aj := by
            rw [← hci, ← hcj]
            exact heq
          subst haij
          have hmemi : (ai, f (followChain f L x i')) ∈ L := mem_of_lookup_swap_eq_some hlui
          have hmemj : (ai, f (followChain f L x j')) ∈ L := mem_of_lookup_swap_eq_some hluj
          have hfeq : f (followChain f L x i') = f (followChain f L x j') :=
            eq_snd_of_nodup_fst hfst hmemi hmemj
          exact ih j' (Nat.lt_of_succ_lt_succ hj) (Nat.le_of_lt hj') (hf_inj hfeq)

private lemma followChain_terminates {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hf_inj : Injective f) (hfst : (L.map Prod.fst).Nodup) (hx : x ∉ L.map Prod.fst) :
    List.lookup (f (followChain f L x L.length)) (L.map Prod.swap) = none := by
  by_contra hne
  have hall : ∀ j < L.length + 1,
      List.lookup (f (followChain f L x j)) (L.map Prod.swap) ≠ none := by
    intro j hj hnone
    have hstab := followChain_stable hnone L.length (Nat.le_of_lt_succ hj)
    rw [hstab] at hne
    exact hne hnone
  let xs : List ℕ := (List.range (L.length + 1)).map (fun j => followChain f L x (j + 1))
  have hxs_nodup : xs.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (followChain_injective_prefix hf_inj hfst hx hall (i + 1) (j + 1)
        (Nat.succ_lt_succ hlt) (Nat.succ_le_of_lt hj) hij).elim
    · rfl
    · exact (followChain_injective_prefix hf_inj hfst hx hall (j + 1) (i + 1)
        (Nat.succ_lt_succ hgt) (Nat.succ_le_of_lt hi) hij.symm).elim
  have hxs_sub : ∀ a ∈ xs, a ∈ L.map Prod.fst := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hnej := hall j hj
    cases hlu : List.lookup (f (followChain f L x j)) (L.map Prod.swap) with
    | none => exact (hnej hlu).elim
    | some b =>
      have hmem : (b, f (followChain f L x j)) ∈ L := mem_of_lookup_swap_eq_some hlu
      have hcb : followChain f L x (j + 1) = b := by simp [followChain, hlu]
      rw [hcb]
      exact List.mem_map.mpr ⟨(b, f (followChain f L x j)), hmem, rfl⟩
  have hcard : xs.toFinset.card ≤ (L.map Prod.fst).toFinset.card :=
    Finset.card_le_card fun a ha => List.mem_toFinset.mpr (hxs_sub a (List.mem_toFinset.mp ha))
  have hxs_card : xs.toFinset.card = L.length + 1 := by
    rw [List.toFinset_card_of_nodup hxs_nodup]
    simp [xs]
  have hL_card : (L.map Prod.fst).toFinset.card ≤ L.length := by
    calc (L.map Prod.fst).toFinset.card
        ≤ (L.map Prod.fst).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
  omega

/-- Extend a finite partial bijection `L` so that `x` lies in its domain. -/
def extendLeft (f : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  match List.lookup x L with
  | some _ => L
  | none => (x, f (followChain f L x L.length)) :: L

/-- Extend a finite partial bijection `L` so that `y` lies in its codomain. -/
def extendRight (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (y : ℕ) : List (ℕ × ℕ) :=
  (extendLeft g (L.map Prod.swap) y).map Prod.swap

private lemma extendLeft_valid {p q : ℕ → Prop} {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ}
    (hL : ValidPartialBij p q L) (hf_inj : Injective f) (hf : ∀ a, p a ↔ q (f a)) :
    ValidPartialBij p q (extendLeft f L x) := by
  unfold extendLeft
  cases hlu : List.lookup x L with
  | some _ => exact hL
  | none =>
    have hx : x ∉ L.map Prod.fst := lookup_eq_none_iff_not_mem_fst.mp hlu
    have hterm := followChain_terminates hf_inj hL.1 hx
    have hy : f (followChain f L x L.length) ∉ L.map Prod.snd :=
      lookup_swap_eq_none_iff.mp hterm
    refine ⟨?_, ?_, ?_⟩
    · simp [hx, hL.1]
    · simp [hy, hL.2.1]
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl | hmem
      · exact (followChain_preserves hL hf L.length).symm.trans (hf _)
      · exact hL.2.2 ab hmem

private lemma extendLeft_subset {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ} :
    ∀ ab ∈ L, ab ∈ extendLeft f L x := by
  intro ab hab
  unfold extendLeft
  cases List.lookup x L with
  | some _ => exact hab
  | none => exact List.mem_cons_of_mem _ hab

private lemma extendLeft_covers {f : ℕ → ℕ} {L : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ (extendLeft f L x).map Prod.fst := by
  unfold extendLeft
  cases hlu : List.lookup x L with
  | some b =>
    exact List.mem_map.mpr ⟨(x, b), mem_of_lookup_eq_some hlu, rfl⟩
  | none =>
    simp

private lemma extendRight_valid {p q : ℕ → Prop} {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {y : ℕ}
    (hL : ValidPartialBij p q L) (hg_inj : Injective g) (hg : ∀ b, q b ↔ p (g b)) :
    ValidPartialBij p q (extendRight g L y) :=
  validPartialBij_swap (extendLeft_valid (validPartialBij_swap hL) hg_inj hg)

private lemma extendRight_subset {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {y : ℕ} :
    ∀ ab ∈ L, ab ∈ extendRight g L y := by
  intro ab hab
  have h1 : ab.swap ∈ extendLeft g (L.map Prod.swap) y :=
    extendLeft_subset ab.swap (List.mem_map_of_mem (f := Prod.swap) hab)
  have h2 : ab.swap.swap ∈ (extendLeft g (L.map Prod.swap) y).map Prod.swap :=
    List.mem_map_of_mem (f := Prod.swap) h1
  simpa [extendRight] using h2

private lemma extendRight_covers {g : ℕ → ℕ} {L : List (ℕ × ℕ)} {y : ℕ} :
    y ∈ (extendRight g L y).map Prod.snd := by
  have h := extendLeft_covers (f := g) (L := L.map Prod.swap) (x := y)
  simpa [extendRight, List.map_map, Function.comp_def] using h

/-- Stage `n` of Myhill's back-and-forth construction: a finite partial bijection covering
every `x < n` on the left and every `y < n` on the right. -/
def myhillStage (f g : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => extendRight g (extendLeft f (myhillStage f g n) n) n

private lemma myhillStage_valid {p q : ℕ → Prop} {f g : ℕ → ℕ}
    (hf_inj : Injective f) (hf : ∀ a, p a ↔ q (f a))
    (hg_inj : Injective g) (hg : ∀ b, q b ↔ p (g b)) :
    ∀ n, ValidPartialBij p q (myhillStage f g n)
  | 0 => validPartialBij_nil p q
  | n + 1 =>
    extendRight_valid
      (extendLeft_valid (myhillStage_valid hf_inj hf hg_inj hg n) hf_inj hf)
      hg_inj hg

private lemma myhillStage_mono {f g : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    ∀ ab ∈ myhillStage f g m, ab ∈ myhillStage f g n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    exact fun _ h => h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact fun _ h => h
    · intro ab hab
      exact extendRight_subset ab (extendLeft_subset ab (ih (Nat.le_of_lt_succ hlt) ab hab))

private lemma myhillStage_covers_left {f g : ℕ → ℕ} {x n : ℕ} (hxn : x < n) :
    x ∈ (myhillStage f g n).map Prod.fst := by
  have h1 : x ∈ (extendLeft f (myhillStage f g x) x).map Prod.fst := extendLeft_covers
  rcases List.mem_map.mp h1 with ⟨ab, hab, hx⟩
  have h2 : ab ∈ myhillStage f g (x + 1) := extendRight_subset ab hab
  have h3 : ab ∈ myhillStage f g n := myhillStage_mono (Nat.succ_le_of_lt hxn) ab h2
  exact List.mem_map.mpr ⟨ab, h3, hx⟩

private lemma myhillStage_covers_right {f g : ℕ → ℕ} {y n : ℕ} (hyn : y < n) :
    y ∈ (myhillStage f g n).map Prod.snd := by
  have h1 : y ∈ (myhillStage f g (y + 1)).map Prod.snd := extendRight_covers
  rcases List.mem_map.mp h1 with ⟨ab, hab, hy⟩
  have h2 : ab ∈ myhillStage f g n := myhillStage_mono (Nat.succ_le_of_lt hyn) ab hab
  exact List.mem_map.mpr ⟨ab, h2, hy⟩

/-! ### Computability of the Back-and-Forth Construction -/

private lemma computable_natPair : Computable (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
  Primrec₂.to_comp Primrec₂.natPair

private lemma computable_listLookup :
    Computable (fun p : ℕ × List (ℕ × ℕ) => List.lookup p.1 p.2) :=
  Primrec.to_comp (Primrec.listLookup (α := ℕ) (β := ℕ))

private lemma primrec_list_swap :
    Primrec (fun L : List (ℕ × ℕ) => L.map Prod.swap) :=
  Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))

private lemma computable_followChain {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => followChain f p.1.1 p.1.2 p.2) := by
  let stepFn : ((List (ℕ × ℕ) × ℕ) × ℕ) → (ℕ × ℕ) → ℕ :=
    fun p kc =>
      Option.casesOn (List.lookup (f kc.2) (p.1.1.map Prod.swap)) kc.2 (fun a => a)
  have hq_kc : Computable (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.2) := Computable.snd
  have hq_c : Computable (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2) :=
    Computable.snd.comp hq_kc
  have hq_p : Computable (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1) := Computable.fst
  have hq_Lx : Computable (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1) :=
    Computable.fst.comp hq_p
  have hq_L : Computable (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1) :=
    Computable.fst.comp hq_Lx
  have hq_lu : Computable (fun q : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      List.lookup (f q.2.2) (q.1.1.1.map Prod.swap)) :=
    (computable_listLookup.comp
      (Computable.pair (hf.comp hq_c) (primrec_list_swap.to_comp.comp hq_L))).of_eq fun _ => rfl
  have hq_id : Computable₂ (fun (_ : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (a : ℕ) => a) :=
    Computable₂.mk Computable.snd
  have hstep : Computable₂ stepFn :=
    Computable₂.mk ((Computable.option_casesOn hq_lu hq_c hq_id).of_eq fun _ => rfl)
  have hp_Lx : Computable (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.1) := Computable.fst
  have hp_x : Computable (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Computable.snd.comp hp_Lx
  have hrec := Computable.nat_rec Computable.snd hp_x hstep
  refine hrec.of_eq fun p => ?_
  rcases p with ⟨⟨L, x⟩, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepFn ((L, x), k + 1) (k, _) = followChain f L x (k + 1)
    dsimp only [stepFn, followChain]
    rw [ih]
    cases List.lookup (f (followChain f L x k)) (L.map Prod.swap) <;> rfl

private lemma computable_extendLeft {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : List (ℕ × ℕ) × ℕ => extendLeft f p.1 p.2) := by
  have hcons : Computable (fun p : List (ℕ × ℕ) × ℕ =>
      (p.2, f (followChain f p.1 p.2 p.1.length)) :: p.1) :=
    Computable.list_cons.comp
      (Computable.pair Computable.snd
        (hf.comp ((computable_followChain hf).comp
          (Computable.pair Computable.id (Primrec.list_length.to_comp.comp Computable.fst)))))
      Computable.fst
  refine (Computable.option_casesOn
    (o := fun p : List (ℕ × ℕ) × ℕ => List.lookup p.2 p.1)
    (f := fun p : List (ℕ × ℕ) × ℕ =>
      (p.2, f (followChain f p.1 p.2 p.1.length)) :: p.1)
    (g := fun p _ => p.1)
    (computable_listLookup.comp (Computable.pair Computable.snd Computable.fst))
    hcons
    (Computable.fst.comp Computable.fst)).of_eq fun p => ?_
  rcases p with ⟨L, x⟩
  unfold extendLeft
  cases List.lookup x L <;> rfl

private lemma computable_extendRight {g : ℕ → ℕ} (hg : Computable g) :
    Computable (fun p : List (ℕ × ℕ) × ℕ => extendRight g p.1 p.2) :=
  primrec_list_swap.to_comp.comp
    ((computable_extendLeft hg).comp
      (Computable.pair (primrec_list_swap.to_comp.comp Computable.fst) Computable.snd))

private lemma computable_myhillStage {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (myhillStage f g) := by
  let stepFn : ℕ → (ℕ × List (ℕ × ℕ)) → List (ℕ × ℕ) :=
    fun _ p => extendRight g (extendLeft f p.2 p.1) p.1
  have hq2 : Computable (fun q : ℕ × (ℕ × List (ℕ × ℕ)) => q.2) := Computable.snd
  have hq_n : Computable (fun q : ℕ × (ℕ × List (ℕ × ℕ)) => q.2.1) := Computable.fst.comp hq2
  have hq_L : Computable (fun q : ℕ × (ℕ × List (ℕ × ℕ)) => q.2.2) := Computable.snd.comp hq2
  have hleft : Computable (fun q : ℕ × (ℕ × List (ℕ × ℕ)) => extendLeft f q.2.2 q.2.1) :=
    ((computable_extendLeft hf).comp (Computable.pair hq_L hq_n)).of_eq fun _ => rfl
  have hstep : Computable₂ stepFn :=
    Computable₂.mk (((computable_extendRight hg).comp (Computable.pair hleft hq_n)).of_eq fun _ => rfl)
  have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List (ℕ × ℕ))) hstep
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change stepFn (n + 1) (n, _) = myhillStage f g (n + 1)
    dsimp only [stepFn, id] at ih
    dsimp only [stepFn, myhillStage]
    rw [ih]

end BackAndForth

/-! ### Myhill's Isomorphism Theorem (1955) -/

/-- **Myhill's Isomorphism Theorem (1955)**:
Two predicates `p, q : ℕ → Prop` are one-one equivalent (`OneOneEquiv p q`) if and only if
there exists a computable bijection `e : ℕ ≃ ℕ` such that `∀ x, p x ↔ q (e x)`. -/
theorem oneOneEquiv_iff_exists_computable_equiv {p q : ℕ → Prop} :
    OneOneEquiv p q ↔ ∃ e : ℕ ≃ ℕ, e.Computable ∧ ∀ x, p x ↔ q (e x) := by
  constructor
  · rintro ⟨⟨f, hf_comp, hf_inj, hf_iff⟩, ⟨g, hg_comp, hg_inj, hg_iff⟩⟩
    let toF : ℕ → ℕ := fun x => (List.lookup x (myhillStage f g (x + 1))).getD 0
    let invF : ℕ → ℕ := fun y => (List.lookup y ((myhillStage f g (y + 1)).map Prod.swap)).getD 0
    have htoF_mem : ∀ x, (x, toF x) ∈ myhillStage f g (x + 1) := by
      intro x
      have hcov : x ∈ (myhillStage f g (x + 1)).map Prod.fst :=
        myhillStage_covers_left (Nat.lt_succ_self x)
      cases hlu : List.lookup x (myhillStage f g (x + 1)) with
      | none => exact (lookup_eq_none_iff_not_mem_fst.mp hlu hcov).elim
      | some y =>
        simpa [toF, hlu] using mem_of_lookup_eq_some hlu
    have hinvF_mem : ∀ y, (invF y, y) ∈ myhillStage f g (y + 1) := by
      intro y
      have hcov : y ∈ (myhillStage f g (y + 1)).map Prod.snd :=
        myhillStage_covers_right (Nat.lt_succ_self y)
      cases hlu : List.lookup y ((myhillStage f g (y + 1)).map Prod.swap) with
      | none => exact (lookup_swap_eq_none_iff.mp hlu hcov).elim
      | some x =>
        simpa [invF, hlu] using mem_of_lookup_swap_eq_some hlu
    have hleft : LeftInverse invF toF := by
      intro x
      set y := toF x
      set N := max (x + 1) (y + 1)
      have h1 : (x, y) ∈ myhillStage f g N :=
        myhillStage_mono (le_max_left _ _) _ (htoF_mem x)
      have h2 : (invF y, y) ∈ myhillStage f g N :=
        myhillStage_mono (le_max_right _ _) _ (hinvF_mem y)
      have hval := myhillStage_valid hf_inj hf_iff hg_inj hg_iff N
      exact eq_fst_of_nodup_snd hval.2.1 h2 h1
    have hright : RightInverse invF toF := by
      intro y
      set x := invF y
      set N := max (x + 1) (y + 1)
      have h1 : (x, toF x) ∈ myhillStage f g N :=
        myhillStage_mono (le_max_left _ _) _ (htoF_mem x)
      have h2 : (x, y) ∈ myhillStage f g N :=
        myhillStage_mono (le_max_right _ _) _ (hinvF_mem y)
      have hval := myhillStage_valid hf_inj hf_iff hg_inj hg_iff N
      exact eq_snd_of_nodup_fst hval.1 h1 h2
    have hstage := computable_myhillStage hf_comp hg_comp
    have htoF_comp : Computable toF :=
      Computable.option_getD
        (computable_listLookup.comp (Computable.pair Computable.id (hstage.comp Computable.succ)))
        (Computable.const 0)
    have hinvF_comp : Computable invF :=
      Computable.option_getD
        (computable_listLookup.comp
          (Computable.pair Computable.id
            (primrec_list_swap.to_comp.comp (hstage.comp Computable.succ))))
        (Computable.const 0)
    refine ⟨⟨toF, invF, hleft, hright⟩, ⟨htoF_comp, hinvF_comp⟩, fun x => ?_⟩
    exact (myhillStage_valid hf_inj hf_iff hg_inj hg_iff (x + 1)).2.2 (x, toF x) (htoF_mem x)
  · rintro ⟨e, he, hpq⟩
    exact RecursivelyIsomorphic.to_oneOneEquiv ⟨e, he, hpq⟩

theorem oneOneEquiv_iff_recursivelyIsomorphic {p q : ℕ → Prop} :
    OneOneEquiv p q ↔ RecursivelyIsomorphic p q :=
  oneOneEquiv_iff_exists_computable_equiv

/-- Myhill's Isomorphism Theorem lifted to arbitrary `Denumerable` types via `Denumerable.eqv`. -/
theorem oneOneEquiv_iff_recursivelyIsomorphic_denumerable
    {α β : Type*} [Denumerable α] [Denumerable β]
    {p : α → Prop} {q : β → Prop} :
    OneOneEquiv p q ↔ RecursivelyIsomorphic p q := by
  constructor
  · intro h
    let eα := Denumerable.eqv α
    let eβ := Denumerable.eqv β
    have heα : eα.Computable := Computable.eqv α
    have heβ : eβ.Computable := Computable.eqv β
    have hp : OneOneEquiv (p ∘ eα.symm) p := OneOneEquiv.of_equiv heα.symm
    have hq : OneOneEquiv (q ∘ eβ.symm) q := OneOneEquiv.of_equiv heβ.symm
    have hnat : OneOneEquiv (p ∘ eα.symm) (q ∘ eβ.symm) := (hp.trans h).trans hq.symm
    rcases oneOneEquiv_iff_recursivelyIsomorphic.mp hnat with ⟨e, he, hiff⟩
    refine ⟨(eα.trans e).trans eβ.symm, (heα.trans he).trans heβ.symm, fun a => ?_⟩
    simpa [Function.comp_apply] using hiff (eα a)
  · exact RecursivelyIsomorphic.to_oneOneEquiv

/-! ### Cylinders and Padding Functions -/

/-- The cylindrification `p × ℕ` of a predicate `p : ℕ → Prop`, encoded via `Nat.pair`/`Nat.unpair`. -/
def cylindrification (p : ℕ → Prop) : ℕ → Prop :=
  fun n => p (Nat.unpair n).1

@[simp]
theorem cylindrification_pair (p : ℕ → Prop) (x y : ℕ) :
    cylindrification p (Nat.pair x y) ↔ p x := by
  simp [cylindrification]

/-- A predicate `p : ℕ → Prop` is a *cylinder* if it is recursively isomorphic to the
cylindrification `q × ℕ` of some predicate `q : ℕ → Prop`. -/
def IsCylinder (p : ℕ → Prop) : Prop :=
  ∃ q : ℕ → Prop, RecursivelyIsomorphic p (cylindrification q)

/-- A predicate `p : ℕ → Prop` admits a *padding function* if there is a binary computable
function `g : ℕ → ℕ → ℕ`, injective in its second argument, that preserves membership in `p`. -/
def HasPaddingFunction (p : ℕ → Prop) : Prop :=
  ∃ g : ℕ → ℕ → ℕ, Computable₂ g ∧ (∀ x, Injective (g x)) ∧ ∀ x y, p x ↔ p (g x y)

theorem oneOneReducible_cylindrification (p : ℕ → Prop) : p ≤₁ cylindrification p := by
  refine ⟨fun x => Nat.pair x 0,
    computable_natPair.comp (Computable.pair Computable.id (Computable.const 0)), ?_, ?_⟩
  · intro x₁ x₂ h
    have := congrArg (fun n => (Nat.unpair n).1) h
    simpa using this
  · intro x
    simp

theorem manyOneReducible_cylindrification (p : ℕ → Prop) : cylindrification p ≤₀ p :=
  ⟨fun n => (Nat.unpair n).1, Computable.fst.comp Computable.unpair, fun _ => Iff.rfl⟩

theorem isCylinder_cylindrification (p : ℕ → Prop) : IsCylinder (cylindrification p) :=
  ⟨p, recursivelyIsomorphic_refl _⟩

theorem oneOneReducible_cylindrification_of_manyOneReducible {p q : ℕ → Prop} (h : p ≤₀ q) :
    p ≤₁ cylindrification q := by
  rcases h with ⟨f, hf, hiff⟩
  refine ⟨fun x => Nat.pair (f x) x,
    computable_natPair.comp (Computable.pair hf Computable.id), ?_, ?_⟩
  · intro x₁ x₂ hEq
    have := congrArg (fun n => (Nat.unpair n).2) hEq
    simpa using this
  · intro x
    simpa using hiff x

/-- Every predicate `p` is a cylinder iff `p` is recursively isomorphic to its own
cylindrification `p × ℕ` (encoded via `Nat.pair`). -/
theorem isCylinder_iff_recursivelyIsomorphic_cylindrification {p : ℕ → Prop} :
    IsCylinder p ↔ RecursivelyIsomorphic p (cylindrification p) := by
  constructor
  · rintro ⟨q, hq⟩
    have h₁ : p ≤₁ cylindrification p := oneOneReducible_cylindrification p
    have h₂ : cylindrification p ≤₀ q :=
      (manyOneReducible_cylindrification p).trans
        (hq.to_oneOneEquiv.1.to_many_one.trans (manyOneReducible_cylindrification q))
    have h₃ : cylindrification p ≤₁ cylindrification q :=
      oneOneReducible_cylindrification_of_manyOneReducible h₂
    have h₄ : cylindrification p ≤₁ p := h₃.trans hq.to_oneOneEquiv.2
    exact oneOneEquiv_iff_recursivelyIsomorphic.mp ⟨h₁, h₄⟩
  · intro h
    exact ⟨p, h⟩

/-- If `q` is a cylinder, every many-one reduction into `q` upgrades to a one-one reduction. -/
theorem oneOneReducible_of_manyOneReducible_of_isCylinder {p q : ℕ → Prop}
    (hpq : p ≤₀ q) (hq : IsCylinder q) : p ≤₁ q := by
  have hiso := isCylinder_iff_recursivelyIsomorphic_cylindrification.mp hq
  exact (oneOneReducible_cylindrification_of_manyOneReducible hpq).trans
    hiso.to_oneOneEquiv.2

/-- A predicate `q` is a cylinder if and only if every predicate many-one reducible to `q`
is one-one reducible to `q`. -/
theorem isCylinder_iff_manyOneReducible_imp_oneOneReducible {q : ℕ → Prop} :
    IsCylinder q ↔ ∀ p : ℕ → Prop, p ≤₀ q → p ≤₁ q := by
  constructor
  · intro hq p hpq
    exact oneOneReducible_of_manyOneReducible_of_isCylinder hpq hq
  · intro h
    have h₁ : q ≤₁ cylindrification q := oneOneReducible_cylindrification q
    have h₂ : cylindrification q ≤₁ q := h _ (manyOneReducible_cylindrification q)
    exact isCylinder_iff_recursivelyIsomorphic_cylindrification.mpr
      (oneOneEquiv_iff_recursivelyIsomorphic.mp ⟨h₁, h₂⟩)

private def padFreshAux (g : ℕ → ℕ → ℕ) (L : List ℕ) (x : ℕ) : ℕ → Option ℕ
  | 0 => if g x 0 ∈ L then none else some (g x 0)
  | k + 1 =>
    match padFreshAux g L x k with
    | some y => some y
    | none => if g x (k + 1) ∈ L then none else some (g x (k + 1))

private lemma padFreshAux_spec {g : ℕ → ℕ → ℕ} {L : List ℕ} {x : ℕ} {k y : ℕ}
    (h : padFreshAux g L x k = some y) : y ∉ L ∧ ∃ j ≤ k, y = g x j := by
  induction k with
  | zero =>
    unfold padFreshAux at h
    split_ifs at h with hmem
    cases h
    exact ⟨hmem, 0, le_rfl, rfl⟩
  | succ k ih =>
    unfold padFreshAux at h
    cases hprev : padFreshAux g L x k with
    | some z =>
      rw [hprev] at h
      cases h
      rcases ih hprev with ⟨hz, j, hj, rfl⟩
      exact ⟨hz, j, Nat.le_succ_of_le hj, rfl⟩
    | none =>
      rw [hprev] at h
      split_ifs at h with hmem
      cases h
      exact ⟨hmem, k + 1, le_rfl, rfl⟩

private lemma padFreshAux_none_of_le {g : ℕ → ℕ → ℕ} {L : List ℕ} {x : ℕ}
    {k m : ℕ} (hkm : k ≤ m) (hm : padFreshAux g L x m = none) :
    padFreshAux g L x k = none := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk
    exact hm
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact hm
    · have hm_none : padFreshAux g L x m = none := by
        cases h : padFreshAux g L x m with
        | none => rfl
        | some z =>
          simp [padFreshAux, h] at hm
      exact ih (Nat.le_of_lt_succ hlt) hm_none

private lemma padFreshAux_isSome {g : ℕ → ℕ → ℕ} {L : List ℕ} {x : ℕ}
    (hg_inj : Injective (g x)) : (padFreshAux g L x L.length).isSome := by
  by_contra hnone
  have hlen_none : padFreshAux g L x L.length = none := by
    cases h : padFreshAux g L x L.length with
    | none => rfl
    | some _ => simp [h] at hnone
  have hall : ∀ j ≤ L.length, g x j ∈ L := by
    intro j hj
    have hj_none : padFreshAux g L x j = none := padFreshAux_none_of_le hj hlen_none
    cases j with
    | zero =>
      unfold padFreshAux at hj_none
      split_ifs at hj_none with hmem
      exact hmem
    | succ j' =>
      have hj'_none : padFreshAux g L x j' = none :=
        padFreshAux_none_of_le (Nat.le_of_succ_le hj) hlen_none
      unfold padFreshAux at hj_none
      rw [hj'_none] at hj_none
      split_ifs at hj_none with hmem
      exact hmem
  let ys : List ℕ := (List.range (L.length + 1)).map (g x)
  have hys_nodup : ys.Nodup := List.Nodup.map hg_inj List.nodup_range
  have hys_sub : ∀ y ∈ ys, y ∈ L := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
    exact hall j (Nat.le_of_lt_succ (List.mem_range.mp hj))
  have hcard : ys.toFinset.card ≤ L.toFinset.card :=
    Finset.card_le_card fun y hy => List.mem_toFinset.mpr (hys_sub y (List.mem_toFinset.mp hy))
  have hys_card : ys.toFinset.card = L.length + 1 := by
    rw [List.toFinset_card_of_nodup hys_nodup]
    simp [ys]
  have hL_card : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  omega

private lemma primrec_list_mem_nat :
    Primrec (fun p : List ℕ × ℕ => decide (p.2 ∈ p.1)) := by
  have h : PrimrecRel (fun (L : List ℕ) (a : ℕ) => ∃ b ∈ L, b = a) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hdec : Primrec (fun p : List ℕ × ℕ => decide (∃ b ∈ p.1, b = p.2)) := h.decide
  exact hdec.of_eq fun p => by simp

private lemma computable_padFreshAux {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable (fun p : (List ℕ × ℕ) × ℕ => padFreshAux g p.1.1 p.1.2 p.2) := by
  have hg1 : Computable (fun q : ℕ × ℕ => g q.1 q.2) := hg
  have hmem : Computable (fun q : List ℕ × ℕ => decide (q.2 ∈ q.1)) :=
    primrec_list_mem_nat.to_comp
  have hp1 : Computable (fun p : (List ℕ × ℕ) × ℕ => p.1) := Computable.fst
  have hpL : Computable (fun p : (List ℕ × ℕ) × ℕ => p.1.1) := Computable.fst.comp hp1
  have hpx : Computable (fun p : (List ℕ × ℕ) × ℕ => p.1.2) := Computable.snd.comp hp1
  have hg0 : Computable (fun p : (List ℕ × ℕ) × ℕ => g p.1.2 0) :=
    (hg1.comp (Computable.pair hpx (Computable.const 0))).of_eq fun _ => rfl
  have hbase : Computable (fun p : (List ℕ × ℕ) × ℕ =>
      if g p.1.2 0 ∈ p.1.1 then (none : Option ℕ) else some (g p.1.2 0)) := by
    have hc : Computable (fun p : (List ℕ × ℕ) × ℕ => decide (g p.1.2 0 ∈ p.1.1)) :=
      (hmem.comp (Computable.pair hpL hg0)).of_eq fun _ => rfl
    refine (Computable.cond hc (Computable.const none) (Computable.option_some.comp hg0)).of_eq fun p => ?_
    by_cases h : g p.1.2 0 ∈ p.1.1 <;> simp [h]
  let stepFn : ((List ℕ × ℕ) × ℕ) → (ℕ × Option ℕ) → Option ℕ :=
    fun p ko =>
      Option.casesOn ko.2
        (if g p.1.2 (ko.1 + 1) ∈ p.1.1 then none else some (g p.1.2 (ko.1 + 1)))
        some
  have hq1 : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.1) := Computable.fst
  have hq11 : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.1.1) :=
    Computable.fst.comp hq1
  have hqL : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.1.1.1) :=
    Computable.fst.comp hq11
  have hqx : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.1.1.2) :=
    Computable.snd.comp hq11
  have hq2 : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.2) := Computable.snd
  have hqk : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.2.1) :=
    Computable.fst.comp hq2
  have hqo : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) => q.2.2) :=
    Computable.snd.comp hq2
  have hval : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) =>
      g q.1.1.2 (q.2.1 + 1)) :=
    (hg1.comp (Computable.pair hqx (Computable.succ.comp hqk))).of_eq fun _ => rfl
  have hc : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) =>
      decide (g q.1.1.2 (q.2.1 + 1) ∈ q.1.1.1)) :=
    (hmem.comp (Computable.pair hqL hval)).of_eq fun _ => rfl
  have hnone : Computable (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ) =>
      if g q.1.1.2 (q.2.1 + 1) ∈ q.1.1.1 then (none : Option ℕ) else some (g q.1.1.2 (q.2.1 + 1))) := by
    refine (Computable.cond hc (Computable.const none) (Computable.option_some.comp hval)).of_eq fun q => ?_
    by_cases h : g q.1.1.2 (q.2.1 + 1) ∈ q.1.1.1 <;> simp [h]
  have hsome : Computable₂ (fun (_ : ((List ℕ × ℕ) × ℕ) × (ℕ × Option ℕ)) (y : ℕ) => (some y : Option ℕ)) :=
    Computable₂.mk ((Computable.option_some.comp Computable.snd).of_eq fun _ => rfl)
  have hstep : Computable₂ stepFn :=
    Computable₂.mk ((Computable.option_casesOn hqo hnone hsome).of_eq fun _ => rfl)
  have hrec := Computable.nat_rec Computable.snd hbase hstep
  refine hrec.of_eq fun p => ?_
  rcases p with ⟨⟨L, x⟩, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepFn ((L, x), k + 1) (k, _) = padFreshAux g L x (k + 1)
    dsimp only [stepFn, padFreshAux]
    rw [ih]
    cases padFreshAux g L x k <;> rfl

private def padPrefix (g : ℕ → ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let L := padPrefix g n
    let y := (padFreshAux g L (Nat.unpair n).1 L.length).getD 0
    y :: L

/-- Rogers–Young Padding Lemma: a predicate `p : ℕ → Prop` is a cylinder if and only if
it admits a computable padding function. -/
theorem isCylinder_iff_hasPaddingFunction {p : ℕ → Prop} :
    IsCylinder p ↔ HasPaddingFunction p := by
  constructor
  · intro hp
    rcases isCylinder_iff_recursivelyIsomorphic_cylindrification.mp hp with ⟨e, he, hiff⟩
    refine ⟨fun x y => e.symm (Nat.pair (Nat.unpair (e x)).1 y), ?_, ?_, ?_⟩
    · exact he.2.comp (computable_natPair.comp (Computable.pair
        (Computable.fst.comp (Computable.unpair.comp (he.1.comp Computable.fst)))
        Computable.snd))
    · intro x y₁ y₂ hEq
      have h1 := e.symm.injective hEq
      have h2 := congrArg (fun n => (Nat.unpair n).2) h1
      simpa using h2
    · intro x y
      have h1 : p x ↔ p (Nat.unpair (e x)).1 := hiff x
      have h2 : p (e.symm (Nat.pair (Nat.unpair (e x)).1 y)) ↔ p (Nat.unpair (e x)).1 := by
        simpa [cylindrification] using hiff (e.symm (Nat.pair (Nat.unpair (e x)).1 y))
      exact h1.trans h2.symm
  · rintro ⟨g, hg_comp, hg_inj, hg_iff⟩
    let h : ℕ → ℕ := fun n =>
      (padFreshAux g (padPrefix g n) (Nat.unpair n).1 (padPrefix g n).length).getD 0
    have hmem_prefix : ∀ {m n}, m < n → h m ∈ padPrefix g n := by
      intro m n hmn
      induction n with
      | zero => exact (Nat.not_lt_zero _ hmn).elim
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with rfl | hlt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hlt)
    have hh_spec : ∀ n, h n ∉ padPrefix g n ∧ ∃ j, h n = g (Nat.unpair n).1 j := by
      intro n
      have hsome := padFreshAux_isSome (L := padPrefix g n) (hg_inj (Nat.unpair n).1)
      cases hval : padFreshAux g (padPrefix g n) (Nat.unpair n).1 (padPrefix g n).length with
      | none => simp [hval] at hsome
      | some y =>
        rcases padFreshAux_spec hval with ⟨hnot, j, _, rfl⟩
        exact ⟨by simpa [h, hval] using hnot, j, by simp [h, hval]⟩
    have hh_inj : Injective h := by
      intro m n hEq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        have hm := hmem_prefix hlt
        rw [hEq] at hm
        exact (hh_spec n).1 hm
      · rfl
      · exfalso
        have hn := hmem_prefix hgt
        rw [← hEq] at hn
        exact (hh_spec m).1 hn
    have hh_iff : ∀ n, cylindrification p n ↔ p (h n) := by
      intro n
      rcases (hh_spec n).2 with ⟨j, hj⟩
      rw [hj]
      exact hg_iff (Nat.unpair n).1 j
    have haux := computable_padFreshAux hg_comp
    have hpref_comp : Computable (padPrefix g) := by
      let stepFn : ℕ → (ℕ × List ℕ) → List ℕ :=
        fun _ q => (padFreshAux g q.2 (Nat.unpair q.1).1 q.2.length).getD 0 :: q.2
      have hq2 : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2) := Computable.snd
      have hqn : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2.1) := Computable.fst.comp hq2
      have hqL : Computable (fun r : ℕ × (ℕ × List ℕ) => r.2.2) := Computable.snd.comp hq2
      have hhead : Computable (fun r : ℕ × (ℕ × List ℕ) =>
          (padFreshAux g r.2.2 (Nat.unpair r.2.1).1 r.2.2.length).getD 0) :=
        (Computable.option_getD
          (haux.comp (Computable.pair
            (Computable.pair hqL (Computable.fst.comp (Computable.unpair.comp hqn)))
            (Primrec.list_length.to_comp.comp hqL)))
          (Computable.const 0)).of_eq fun _ => rfl
      have hstep : Computable₂ stepFn :=
        Computable₂.mk ((Computable.list_cons.comp hhead hqL).of_eq fun _ => rfl)
      have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List ℕ)) hstep
      refine hrec.of_eq fun n => ?_
      induction n with
      | zero => rfl
      | succ n ih =>
        change stepFn (n + 1) (n, _) = padPrefix g (n + 1)
        dsimp only [stepFn, id] at ih
        dsimp only [stepFn, padPrefix]
        rw [ih]
    have hh_comp : Computable h :=
      Computable.option_getD
        (haux.comp (Computable.pair
          (Computable.pair hpref_comp (Computable.fst.comp Computable.unpair))
          (Primrec.list_length.to_comp.comp hpref_comp)))
        (Computable.const 0)
    have h₁ : p ≤₁ cylindrification p := oneOneReducible_cylindrification p
    have h₂ : cylindrification p ≤₁ p := ⟨h, hh_comp, hh_inj, hh_iff⟩
    exact isCylinder_iff_recursivelyIsomorphic_cylindrification.mpr
      (oneOneEquiv_iff_recursivelyIsomorphic.mp ⟨h₁, h₂⟩)

end TruthMines.Core.Computability.MyhillAndCreativeSets
