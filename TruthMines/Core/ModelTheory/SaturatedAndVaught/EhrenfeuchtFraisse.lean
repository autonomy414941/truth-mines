/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Basic.Finite.Sigma

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.SaturatedAndVaught

open FirstOrder FirstOrder.Language

universe u v w w'

/-!
# Ehrenfeucht–Fraïssé Games and the Back-and-Forth Isomorphism Theorem

This module formalizes quantifier rank on first-order formulas, finite-length
Ehrenfeucht–Fraïssé games, the Ehrenfeucht–Fraïssé Theorem (soundness in arbitrary languages
and the full biconditional in finite relational languages via Hintikka / Scott characteristic
formulas), and the countable Back-and-Forth Isomorphism Theorem (Fraïssé 1954; Ehrenfeucht
1961; Marker §2.4; Hodges Ch. 3).

## Main Definitions

- `quantifierRank`: quantifier rank of a `FirstOrder.Language.BoundedFormula`.
- `ElemEquivRank k M N`, `TupleElemEquivRank k a b`: `k`-elementary equivalence (agreement on
  all sentences / formulas of quantifier rank at most `k`).
- `IsPartialIso a b`: two finite `n`-tuples `a : Fin n → M`, `b : Fin n → N` form a partial
  `L`-isomorphism (preserving all atomic / quantifier-free formulas, equivalently generating
  isomorphic substructures).
- `HasDuplicatorStrategyAt k a b`, `HasDuplicatorStrategy k M N`: existence of a `k`-round
  winning strategy for Duplicator in the Ehrenfeucht–Fraïssé game between `M` and `N`.
- `BackAndForthSystem L M N`: a nonempty back-and-forth system of finite partial isomorphisms
  between `M` and `N`.

## Main Results

- `elemEquivRank_of_hasDuplicatorStrategy` (and `tupleElemEquivRank_of_hasDuplicatorStrategyAt`):
  soundness of Ehrenfeucht–Fraïssé games in arbitrary first-order languages.
- `hasDuplicatorStrategy_iff_elemEquivRank` (and
  `hasDuplicatorStrategyAt_iff_tupleElemEquivRank`): the full Ehrenfeucht–Fraïssé Theorem for
  finite relational languages, proved via finite-type Hintikka / Scott rank-`k` formulas.
- `elementarilyEquivalent_of_backAndForth`: any two structures admitting a back-and-forth
  system are elementarily equivalent.
- `exists_equiv_extending_of_backAndForth`, `nonempty_equiv_of_backAndForth`: the Back-and-Forth
  Isomorphism Theorem for countable structures in arbitrary first-order languages.
-/

section QuantifierRank

variable {L : Language.{u, v}} {α : Type w}

/-- The quantifier rank (maximum nesting depth of quantifiers) of a bounded first-order
formula. -/
def quantifierRank : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

@[simp]
theorem quantifierRank_falsum {n : ℕ} :
    quantifierRank (⊥ : L.BoundedFormula α n) = 0 := rfl

@[simp]
theorem quantifierRank_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    quantifierRank (BoundedFormula.equal t₁ t₂) = 0 := rfl

@[simp]
theorem quantifierRank_rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    quantifierRank (BoundedFormula.rel R ts) = 0 := rfl

@[simp]
theorem quantifierRank_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierRank (φ.imp ψ) = max (quantifierRank φ) (quantifierRank ψ) := rfl

@[simp]
theorem quantifierRank_all {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierRank φ.all = quantifierRank φ + 1 := rfl

@[simp]
theorem quantifierRank_not {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierRank φ.not = quantifierRank φ := by
  simp [BoundedFormula.not]

@[simp]
theorem quantifierRank_top {n : ℕ} :
    quantifierRank (⊤ : L.BoundedFormula α n) = 0 := by
  change quantifierRank (BoundedFormula.not (⊥ : L.BoundedFormula α n)) = 0
  simp

@[simp]
theorem quantifierRank_sup {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierRank (φ ⊔ ψ) = max (quantifierRank φ) (quantifierRank ψ) := by
  change quantifierRank (φ.not.imp ψ) = _
  simp

@[simp]
theorem quantifierRank_inf {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierRank (φ ⊓ ψ) = max (quantifierRank φ) (quantifierRank ψ) := by
  change quantifierRank ((φ.imp ψ.not).not) = _
  simp

@[simp]
theorem quantifierRank_ex {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierRank φ.ex = quantifierRank φ + 1 := by
  simp [BoundedFormula.ex]

@[simp]
theorem quantifierRank_iff {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierRank (φ.iff ψ) = max (quantifierRank φ) (quantifierRank ψ) := by
  simp [BoundedFormula.iff, max_comm]

theorem quantifierRank_foldr_inf_le {n : ℕ} {l : List (L.BoundedFormula α n)} {k : ℕ}
    (h : ∀ φ ∈ l, quantifierRank φ ≤ k) :
    quantifierRank (l.foldr (· ⊓ ·) ⊤) ≤ k := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    simp only [List.foldr_cons, quantifierRank_inf, max_le_iff]
    exact ⟨h φ (by simp), ih (fun ψ hψ => h ψ (by simp [hψ]))⟩

theorem quantifierRank_foldr_sup_le {n : ℕ} {l : List (L.BoundedFormula α n)} {k : ℕ}
    (h : ∀ φ ∈ l, quantifierRank φ ≤ k) :
    quantifierRank (l.foldr (· ⊔ ·) ⊥) ≤ k := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    simp only [List.foldr_cons, quantifierRank_sup, max_le_iff]
    exact ⟨h φ (by simp), ih (fun ψ hψ => h ψ (by simp [hψ]))⟩

theorem quantifierRank_iInf_le {β : Type*} [Finite β] {n : ℕ}
    {f : β → L.BoundedFormula α n} {k : ℕ} (h : ∀ b, quantifierRank (f b) ≤ k) :
    quantifierRank (BoundedFormula.iInf f) ≤ k := by
  unfold BoundedFormula.iInf
  apply quantifierRank_foldr_inf_le
  intro φ hφ
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hφ
  exact h b

theorem quantifierRank_iSup_le {β : Type*} [Finite β] {n : ℕ}
    {f : β → L.BoundedFormula α n} {k : ℕ} (h : ∀ b, quantifierRank (f b) ≤ k) :
    quantifierRank (BoundedFormula.iSup f) ≤ k := by
  unfold BoundedFormula.iSup
  apply quantifierRank_foldr_sup_le
  intro φ hφ
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hφ
  exact h b

/-- A bounded formula is quantifier-free if and only if its quantifier rank is `0`. -/
theorem quantifierRank_eq_zero_iff_isQF {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierRank φ = 0 ↔ φ.IsQF := by
  induction φ with
  | falsum => exact ⟨fun _ => BoundedFormula.isQF_bot, fun _ => rfl⟩
  | equal t₁ t₂ => exact ⟨fun _ => (BoundedFormula.IsAtomic.equal t₁ t₂).isQF, fun _ => rfl⟩
  | rel R ts => exact ⟨fun _ => (BoundedFormula.IsAtomic.rel R ts).isQF, fun _ => rfl⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [quantifierRank_imp, Nat.max_eq_zero_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (ih₁.1 h₁).imp (ih₂.1 h₂)
    · intro h
      cases h with
      | of_isAtomic hA => cases hA
      | imp h₁ h₂ => exact ⟨ih₁.2 h₁, ih₂.2 h₂⟩
  | all φ _ =>
    simp only [quantifierRank_all, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
    exact BoundedFormula.not_all_isQF φ

/-- Two `L`-structures `M` and `N` are `k`-elementarily equivalent (`M ≡_k N`) when they satisfy
the same `L`-sentences of quantifier rank at most `k`. -/
def ElemEquivRank (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : L.Sentence, quantifierRank φ ≤ k → (M ⊨ φ ↔ N ⊨ φ)

/-- Two `n`-tuples `a : Fin n → M` and `b : Fin n → N` are `k`-elementarily equivalent when they
satisfy the same `L`-bounded formulas (with no extra free variables) of quantifier rank at most
`k`. -/
def TupleElemEquivRank (k : ℕ) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormula Empty n, quantifierRank φ ≤ k →
    (φ.Realize default a ↔ φ.Realize default b)

theorem elemEquivRank_iff_tupleElemEquivRank_elim0 {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ElemEquivRank (L := L) k M N ↔
      TupleElemEquivRank (L := L) k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  have hM : (Fin.elim0 : Fin 0 → M) = default := Subsingleton.elim _ _
  have hN : (Fin.elim0 : Fin 0 → N) = default := Subsingleton.elim _ _
  rw [hM, hN]
  rfl

theorem elemEquivRank_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hEq : ElemEquivRank (L := L) k₂ M N) :
    ElemEquivRank (L := L) k₁ M N :=
  fun φ hφ => hEq φ (le_trans hφ h)

theorem elementarilyEquivalent_iff_forall_elemEquivRank {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    M ≅[L] N ↔ ∀ k : ℕ, ElemEquivRank (L := L) k M N := by
  rw [elementarilyEquivalent_iff]
  exact ⟨fun h k φ _ => h φ, fun h φ => h (quantifierRank φ) φ le_rfl⟩

end QuantifierRank

/-! ### Partial Isomorphisms and Ehrenfeucht–Fraïssé Games -/

section PartialIsomorphismAndGames

variable {L : Language.{u, v}}

/-- Two `n`-tuples `a : Fin n → M` and `b : Fin n → N` form a partial `L`-isomorphism when they
satisfy the same term equalities and atomic relation statements over `Fin n` (equivalently, the
map `a i ↦ b i` extends to an `L`-isomorphism between the substructures generated by their
ranges). -/
def IsPartialIso {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  (∀ t₁ t₂ : L.Term (Fin n), t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b) ∧
  (∀ (l : ℕ) (R : L.Relations l) (ts : Fin l → L.Term (Fin n)),
    Structure.RelMap R (fun i => (ts i).realize a) ↔
    Structure.RelMap R (fun i => (ts i).realize b))

theorem isPartialIso_symm {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : IsPartialIso (L := L) a b) :
    IsPartialIso (L := L) b a :=
  ⟨fun t₁ t₂ => (h.1 t₁ t₂).symm, fun l R ts => (h.2 l R ts).symm⟩

theorem isPartialIso_comp {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {m n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : IsPartialIso (L := L) a b)
    (f : Fin m → Fin n) : IsPartialIso (L := L) (a ∘ f) (b ∘ f) := by
  constructor
  · intro t₁ t₂
    simpa only [Term.realize_relabel] using h.1 (t₁.relabel f) (t₂.relabel f)
  · intro l R ts
    simpa only [Term.realize_relabel] using h.2 l R (fun i => (ts i).relabel f)

private lemma term_realize_sumElim_empty {M : Type w} [L.Structure M] {n : ℕ}
    (t : L.Term (Empty ⊕ Fin n)) (a : Fin n → M) :
    t.realize (Sum.elim (default : Empty → M) a) =
      (t.relabel (Sum.elim Empty.elim id)).realize a := by
  rw [Term.realize_relabel]
  congr 1
  funext x
  cases x with
  | inl e => exact Empty.elim e
  | inr i => rfl

/-- `IsPartialIso a b` is equivalent to `0`-elementary equivalence (agreement on all
quantifier-free formulas). -/
theorem isPartialIso_iff_tupleElemEquivRank_zero {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    IsPartialIso (L := L) a b ↔ TupleElemEquivRank (L := L) 0 a b := by
  constructor
  · intro h φ hφ
    induction φ with
    | falsum => exact Iff.rfl
    | equal t₁ t₂ =>
      change t₁.realize (Sum.elim default a) = t₂.realize (Sum.elim default a) ↔
        t₁.realize (Sum.elim default b) = t₂.realize (Sum.elim default b)
      simp only [term_realize_sumElim_empty]
      exact h.1 _ _
    | rel R ts =>
      change Structure.RelMap R (fun i => (ts i).realize (Sum.elim default a)) ↔
        Structure.RelMap R (fun i => (ts i).realize (Sum.elim default b))
      simp only [term_realize_sumElim_empty]
      exact h.2 _ R _
    | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [quantifierRank_imp, Nat.le_zero, Nat.max_eq_zero_iff] at hφ
      simp only [BoundedFormula.realize_imp]
      rw [ih₁ a b h (Nat.le_zero.2 hφ.1), ih₂ a b h (Nat.le_zero.2 hφ.2)]
    | all φ _ =>
      simp at hφ
  · intro h
    constructor
    · intro t₁ t₂
      have hEq := h (BoundedFormula.equal (t₁.relabel Sum.inr) (t₂.relabel Sum.inr)) (by simp)
      change (t₁.relabel Sum.inr).realize (Sum.elim default a) =
        (t₂.relabel Sum.inr).realize (Sum.elim default a) ↔
        (t₁.relabel Sum.inr).realize (Sum.elim default b) =
        (t₂.relabel Sum.inr).realize (Sum.elim default b) at hEq
      simpa [Term.realize_relabel] using hEq
    · intro l R ts
      have hRel := h (BoundedFormula.rel R (fun i => (ts i).relabel Sum.inr)) (by simp)
      change Structure.RelMap R (fun i => ((ts i).relabel Sum.inr).realize (Sum.elim default a)) ↔
        Structure.RelMap R (fun i => ((ts i).relabel Sum.inr).realize (Sum.elim default b)) at hRel
      simpa [Term.realize_relabel] using hRel

/-- In a relational language (no function symbols), `IsPartialIso a b` reduces to preserving
coordinate equalities and all relation symbols on coordinate tuples. -/
theorem isPartialIso_iff_of_isRelational [hRel : L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    IsPartialIso (L := L) a b ↔
      (∀ i j : Fin n, a i = a j ↔ b i = b j) ∧
      (∀ (l : ℕ) (R : L.Relations l) (idx : Fin l → Fin n),
        Structure.RelMap R (a ∘ idx) ↔ Structure.RelMap R (b ∘ idx)) := by
  have hvar : ∀ t : L.Term (Fin n), ∃ i : Fin n, t = Term.var i := by
    intro t
    cases t with
    | var i => exact ⟨i, rfl⟩
    | func f _ => exact (hRel _).elim f
  constructor
  · intro h
    refine ⟨fun i j => h.1 (Term.var i) (Term.var j), fun l R idx => ?_⟩
    exact h.2 l R (fun r => Term.var (idx r))
  · rintro ⟨hEq, hR⟩
    constructor
    · intro t₁ t₂
      obtain ⟨i, rfl⟩ := hvar t₁
      obtain ⟨j, rfl⟩ := hvar t₂
      exact hEq i j
    · intro l R ts
      let idx : Fin l → Fin n := fun r => Classical.choose (hvar (ts r))
      have hidx : ∀ r, ts r = Term.var (idx r) := fun r => Classical.choose_spec (hvar (ts r))
      have hA : (fun r => (ts r).realize a) = a ∘ idx := by
        funext r
        rw [hidx r]
        rfl
      have hB : (fun r => (ts r).realize b) = b ∘ idx := by
        funext r
        rw [hidx r]
        rfl
      rw [hA, hB]
      exact hR l R idx

/-- Existence of a `k`-round winning strategy for Duplicator in the Ehrenfeucht–Fraïssé game
starting from the position `(a, b)` of `n`-tuples in `M` and `N`. -/
def HasDuplicatorStrategyAt {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ℕ → ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop
  | 0, _, a, b => IsPartialIso (L := L) a b
  | k + 1, _, a, b =>
      IsPartialIso (L := L) a b ∧
      (∀ x : M, ∃ y : N, HasDuplicatorStrategyAt k (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : N, ∃ x : M, HasDuplicatorStrategyAt k (Fin.snoc a x) (Fin.snoc b y))

/-- Existence of a `k`-round winning strategy for Duplicator in the Ehrenfeucht–Fraïssé game
`EF_k(M, N)` starting from empty tuples. -/
def HasDuplicatorStrategy (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    Prop :=
  HasDuplicatorStrategyAt (L := L) k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)

theorem hasDuplicatorStrategyAt_isPartialIso {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : HasDuplicatorStrategyAt (L := L) k a b) : IsPartialIso (L := L) a b := by
  cases k with
  | zero => exact h
  | succ _ => exact h.1

theorem hasDuplicatorStrategyAt_mono {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      HasDuplicatorStrategyAt (L := L) k₂ a b → HasDuplicatorStrategyAt (L := L) k₁ a b
  | 0, _, _, _, _, _, h => hasDuplicatorStrategyAt_isPartialIso h
  | _ + 1, 0, hle, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, _, _, _, ⟨hIso, hForth, hBack⟩ =>
      ⟨hIso,
        fun x => let ⟨y, hy⟩ := hForth x; ⟨y, hasDuplicatorStrategyAt_mono (Nat.le_of_succ_le_succ hle) hy⟩,
        fun y => let ⟨x, hx⟩ := hBack y; ⟨x, hasDuplicatorStrategyAt_mono (Nat.le_of_succ_le_succ hle) hx⟩⟩

theorem hasDuplicatorStrategyAt_symm {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
      HasDuplicatorStrategyAt (L := L) k a b → HasDuplicatorStrategyAt (L := L) k b a
  | 0, _, _, _, h => isPartialIso_symm h
  | _ + 1, _, _, _, ⟨hIso, hForth, hBack⟩ =>
      ⟨isPartialIso_symm hIso,
        fun y => let ⟨x, hx⟩ := hBack y; ⟨x, hasDuplicatorStrategyAt_symm hx⟩,
        fun x => let ⟨y, hy⟩ := hForth x; ⟨y, hasDuplicatorStrategyAt_symm hy⟩⟩

theorem hasDuplicatorStrategyAt_comp {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {k m n : ℕ} {a : Fin n → M} {b : Fin n → N} (f : Fin m → Fin n),
      HasDuplicatorStrategyAt (L := L) k a b →
      HasDuplicatorStrategyAt (L := L) k (a ∘ f) (b ∘ f)
  | 0, _, _, _, _, f, h => isPartialIso_comp h f
  | _ + 1, m, n, a, b, f, ⟨hIso, hForth, hBack⟩ => by
      let f' : Fin (m + 1) → Fin (n + 1) := Fin.lastCases (Fin.last n) (Fin.castSucc ∘ f)
      have hSnocA : ∀ x : M, Fin.snoc a x ∘ f' = Fin.snoc (a ∘ f) x := fun x => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [f']
        · intro j; simp [f']
      have hSnocB : ∀ y : N, Fin.snoc b y ∘ f' = Fin.snoc (b ∘ f) y := fun y => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [f']
        · intro j; simp [f']
      refine ⟨isPartialIso_comp hIso f, fun x => ?_, fun y => ?_⟩
      · obtain ⟨y, hy⟩ := hForth x
        refine ⟨y, ?_⟩
        rw [← hSnocA x, ← hSnocB y]
        exact hasDuplicatorStrategyAt_comp f' hy
      · obtain ⟨x, hx⟩ := hBack y
        refine ⟨x, ?_⟩
        rw [← hSnocA x, ← hSnocB y]
        exact hasDuplicatorStrategyAt_comp f' hx

theorem hasDuplicatorStrategy_symm {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (h : HasDuplicatorStrategy (L := L) k M N) :
    HasDuplicatorStrategy (L := L) k N M :=
  hasDuplicatorStrategyAt_symm h

/-- **Ehrenfeucht–Fraïssé Soundness (Tuple Form, arbitrary language)**: if Duplicator has a
`k`-round winning strategy from `(a, b)`, then `a` and `b` satisfy the same bounded formulas of
quantifier rank at most `k`. -/
theorem tupleElemEquivRank_of_hasDuplicatorStrategyAt {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : HasDuplicatorStrategyAt (L := L) k a b) :
    TupleElemEquivRank (L := L) k a b := by
  intro φ hφ
  induction φ generalizing k with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    have hIso := hasDuplicatorStrategyAt_isPartialIso h
    change t₁.realize (Sum.elim default a) = t₂.realize (Sum.elim default a) ↔
      t₁.realize (Sum.elim default b) = t₂.realize (Sum.elim default b)
    simp only [term_realize_sumElim_empty]
    exact hIso.1 _ _
  | rel R ts =>
    have hIso := hasDuplicatorStrategyAt_isPartialIso h
    change Structure.RelMap R (fun i => (ts i).realize (Sum.elim default a)) ↔
      Structure.RelMap R (fun i => (ts i).realize (Sum.elim default b))
    simp only [term_realize_sumElim_empty]
    exact hIso.2 _ R _
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [quantifierRank_imp, max_le_iff] at hφ
    simp only [BoundedFormula.realize_imp]
    rw [ih₁ h hφ.1, ih₂ h hφ.2]
  | all φ ih =>
    cases k with
    | zero => simp at hφ
    | succ k' =>
      simp only [quantifierRank_all, Nat.add_le_add_iff_right] at hφ
      rcases h with ⟨_, hForth, hBack⟩
      simp only [BoundedFormula.realize_all]
      constructor
      · intro hM y
        obtain ⟨x, hx⟩ := hBack y
        exact (ih hx hφ).1 (hM x)
      · intro hN x
        obtain ⟨y, hy⟩ := hForth x
        exact (ih hy hφ).2 (hN y)

/-- **Ehrenfeucht–Fraïssé Soundness (Sentence Form, arbitrary language)**: if Duplicator has a
`k`-round winning strategy in `EF_k(M, N)`, then `M` and `N` satisfy the same sentences of
quantifier rank at most `k`. -/
theorem elemEquivRank_of_hasDuplicatorStrategy {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (h : HasDuplicatorStrategy (L := L) k M N) :
    ElemEquivRank (L := L) k M N :=
  elemEquivRank_iff_tupleElemEquivRank_elim0.2
    (tupleElemEquivRank_of_hasDuplicatorStrategyAt h)

end PartialIsomorphismAndGames

/-! ### Hintikka / Scott Rank-`k` Formulas and Completeness for Finite Relational Languages -/

section HintikkaAndCompleteness

variable {L : Language.{u, v}}

/-- Rank-`0` Hintikka codes: truth tables for coordinate equalities and atomic relations. -/
abbrev HintikkaCode0 (L : Language.{u, v}) (n : ℕ) : Type v :=
  (Fin n × Fin n → Bool) ×
  (((r : Σ l, L.Relations l) × (Fin r.1 → Fin n)) → Bool)

/-- Finite combinatorial codes for rank-`k` Hintikka / Scott `n`-types in a finite relational
language `L`. Every code depends only on `L`, `k`, and `n` (not on any ambient structure). -/
abbrev HintikkaCode (L : Language.{u, v}) : ℕ → ℕ → Type v
  | 0 => HintikkaCode0 L
  | k + 1 => fun n => HintikkaCode0 L n × (HintikkaCode L k (n + 1) → Bool)

theorem finite_hintikkaCode [Finite L.Symbols] :
    ∀ (k n : ℕ), Finite (HintikkaCode L k n)
  | 0, n => by
    have _ : Finite (Σ l, L.Relations l) :=
      Finite.of_injective (Sum.inr : (Σ l, L.Relations l) → L.Symbols) Sum.inr_injective
    change Finite ((Fin n × Fin n → Bool) ×
      (((r : Σ l, L.Relations l) × (Fin r.1 → Fin n)) → Bool))
    infer_instance
  | k + 1, n => by
    have _ : Finite (HintikkaCode0 L n) := finite_hintikkaCode 0 n
    have _ : Finite (HintikkaCode L k (n + 1)) := finite_hintikkaCode k (n + 1)
    change Finite (HintikkaCode0 L n × (HintikkaCode L k (n + 1) → Bool))
    infer_instance

/-- The rank-`0` Hintikka code of a tuple `a : Fin n → M` in an `L`-structure `M`. -/
noncomputable def hintikkaCode0 {M : Type w} [L.Structure M] {n : ℕ} (a : Fin n → M) :
    HintikkaCode0 L n :=
  (fun p => @decide (a p.1 = a p.2) (Classical.propDecidable _),
   fun q => @decide (Structure.RelMap q.1.2 (a ∘ q.2)) (Classical.propDecidable _))

/-- The rank-`k` Hintikka code of a tuple `a : Fin n → M` in an `L`-structure `M`. -/
noncomputable def hintikkaCode {M : Type w} [L.Structure M] :
    ∀ (k : ℕ) {n : ℕ}, (Fin n → M) → HintikkaCode L k n
  | 0, _, a => hintikkaCode0 a
  | k + 1, _, a =>
      (hintikkaCode0 a,
       fun c => @decide (∃ x : M, hintikkaCode k (Fin.snoc a x) = c) (Classical.propDecidable _))

/-- The rank-`0` Hintikka / Scott characteristic formula associated to a code
`c : HintikkaCode0 L n` in a finite relational language `L`. -/
noncomputable def hintikkaFormula0 [Finite L.Symbols] {n : ℕ} (c : HintikkaCode0 L n) :
    L.BoundedFormula Empty n :=
  haveI : Finite (Σ l, L.Relations l) :=
    Finite.of_injective (Sum.inr : (Σ l, L.Relations l) → L.Symbols) Sum.inr_injective
  (BoundedFormula.iInf fun p : Fin n × Fin n =>
    if c.1 p then
      BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2))
    else
      (BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2))).not) ⊓
  (BoundedFormula.iInf fun q : (r : Σ l, L.Relations l) × (Fin r.1 → Fin n) =>
    if c.2 q then
      BoundedFormula.rel q.1.2 (fun i => Term.var (Sum.inr (q.2 i)))
    else
      (BoundedFormula.rel q.1.2 (fun i => Term.var (Sum.inr (q.2 i)))).not)

/-- The rank-`k` Hintikka / Scott characteristic formula associated to a code
`c : HintikkaCode L k n` in a finite relational language `L`. -/
noncomputable def hintikkaFormula [Finite L.Symbols] :
    ∀ (k : ℕ) {n : ℕ}, HintikkaCode L k n → L.BoundedFormula Empty n
  | 0, _, c => hintikkaFormula0 c
  | k + 1, n, (c₀, nextSet) =>
      haveI : Finite (HintikkaCode L k (n + 1)) := finite_hintikkaCode k (n + 1)
      hintikkaFormula0 c₀ ⊓
      (BoundedFormula.iInf fun c : HintikkaCode L k (n + 1) =>
        if nextSet c then
          (hintikkaFormula k c).ex
        else
          (hintikkaFormula k c).ex.not)

theorem quantifierRank_hintikkaFormula0_le [Finite L.Symbols] {n : ℕ} (c : HintikkaCode0 L n) :
    quantifierRank (hintikkaFormula0 c) ≤ 0 := by
  unfold hintikkaFormula0
  rw [quantifierRank_inf, max_le_iff]
  constructor
  · apply quantifierRank_iInf_le
    intro p
    split_ifs <;> simp
  · have _ : Finite (Σ l, L.Relations l) :=
      Finite.of_injective (Sum.inr : (Σ l, L.Relations l) → L.Symbols) Sum.inr_injective
    apply quantifierRank_iInf_le
    intro q
    split_ifs <;> simp

theorem quantifierRank_hintikkaFormula_le [Finite L.Symbols] :
    ∀ (k n : ℕ) (c : HintikkaCode L k n), quantifierRank (hintikkaFormula k c) ≤ k
  | 0, _, c => quantifierRank_hintikkaFormula0_le c
  | k + 1, n, (c₀, _) => by
    dsimp only [hintikkaFormula]
    rw [quantifierRank_inf, max_le_iff]
    constructor
    · exact le_trans (quantifierRank_hintikkaFormula0_le c₀) (Nat.zero_le _)
    · have _ : Finite (HintikkaCode L k (n + 1)) := finite_hintikkaCode k (n + 1)
      apply quantifierRank_iInf_le
      intro c
      have ih := quantifierRank_hintikkaFormula_le k (n + 1) c
      split_ifs <;> simp [ih]

theorem realize_hintikkaFormula0_iff [Finite L.Symbols] {M : Type w} [L.Structure M]
    {n : ℕ} (c : HintikkaCode0 L n) (a : Fin n → M) :
    (hintikkaFormula0 c).Realize default a ↔ hintikkaCode0 (L := L) a = c := by
  rcases c with ⟨eqT, relT⟩
  unfold hintikkaFormula0 hintikkaCode0
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨hEq, hRel⟩
    constructor
    · intro p
      have hp := hEq p
      cases hval : eqT p
      · simp only [hval, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not] at hp
        have hp' : a p.1 ≠ a p.2 := hp
        simp [hp']
      · simp only [hval, ↓reduceIte] at hp
        have hp' : a p.1 = a p.2 := hp
        simp [hp']
    · intro q
      have hq := hRel q
      cases hval : relT q
      · simp only [hval, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not] at hq
        have hq' : ¬ Structure.RelMap q.1.2 (a ∘ q.2) := hq
        simp [hq']
      · simp only [hval, ↓reduceIte] at hq
        have hq' : Structure.RelMap q.1.2 (a ∘ q.2) := hq
        simp [hq']
  · rintro ⟨hEq, hRel⟩
    constructor
    · intro p
      split_ifs with h
      · rw [← hEq p] at h; simp only [decide_eq_true_eq] at h
        simpa [BoundedFormula.Realize] using h
      · rw [← hEq p] at h; simp only [Bool.not_eq_true, decide_eq_false_iff_not] at h
        simpa [BoundedFormula.Realize] using h
    · intro q
      split_ifs with h
      · rw [← hRel q] at h; simp only [decide_eq_true_eq] at h
        simpa [BoundedFormula.Realize, Function.comp_def] using h
      · rw [← hRel q] at h; simp only [Bool.not_eq_true, decide_eq_false_iff_not] at h
        simpa [BoundedFormula.Realize, Function.comp_def] using h

/-- A tuple `a : Fin n → M` satisfies `hintikkaFormula k c` if and only if its rank-`k`
Hintikka code equals `c`. -/
theorem realize_hintikkaFormula_iff [Finite L.Symbols] {M : Type w} [L.Structure M] :
    ∀ (k : ℕ) {n : ℕ} (c : HintikkaCode L k n) (a : Fin n → M),
      (hintikkaFormula k c).Realize default a ↔ hintikkaCode (L := L) k a = c
  | 0, _, c, a => realize_hintikkaFormula0_iff c a
  | k + 1, _, (c₀, nextSet), a => by
    dsimp only [hintikkaFormula, hintikkaCode]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, Prod.mk.injEq]
    rw [realize_hintikkaFormula0_iff c₀ a]
    refine and_congr_right fun _ => ?_
    rw [funext_iff]
    refine forall_congr' fun c => ?_
    cases hval : nextSet c
    · simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not,
        BoundedFormula.realize_ex, realize_hintikkaFormula_iff k c, decide_eq_false_iff_not]
    · simp only [↓reduceIte, BoundedFormula.realize_ex, realize_hintikkaFormula_iff k c,
        decide_eq_true_eq]

theorem isPartialIso_iff_hintikkaCode0_eq [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    IsPartialIso (L := L) a b ↔ hintikkaCode0 (L := L) a = hintikkaCode0 (L := L) b := by
  unfold hintikkaCode0
  rw [isPartialIso_iff_of_isRelational]
  simp only [Prod.mk.injEq, funext_iff, decide_eq_decide]
  constructor
  · rintro ⟨hEq, hR⟩
    exact ⟨fun p => hEq p.1 p.2, fun q => hR q.1.1 q.1.2 q.2⟩
  · rintro ⟨hEq, hR⟩
    exact ⟨fun i j => hEq (i, j), fun l R idx => hR ⟨⟨l, R⟩, idx⟩⟩

/-- In a relational language, Duplicator has a `k`-round winning strategy from `(a, b)` if and
only if `a` and `b` have the same rank-`k` Hintikka code. -/
theorem hasDuplicatorStrategyAt_iff_hintikkaCode_eq [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N),
      HasDuplicatorStrategyAt (L := L) k a b ↔
        hintikkaCode (L := L) k a = hintikkaCode (L := L) k b
  | 0, _, a, b => isPartialIso_iff_hintikkaCode0_eq a b
  | k + 1, _, a, b => by
    dsimp only [HasDuplicatorStrategyAt, hintikkaCode]
    rw [Prod.mk.injEq, ← isPartialIso_iff_hintikkaCode0_eq a b]
    refine and_congr_right fun _ => ?_
    simp only [funext_iff, decide_eq_decide]
    constructor
    · rintro ⟨hForth, hBack⟩ c
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hForth x
        exact ⟨y, ((hasDuplicatorStrategyAt_iff_hintikkaCode_eq k _ _).1 hy).symm⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := hBack y
        exact ⟨x, (hasDuplicatorStrategyAt_iff_hintikkaCode_eq k _ _).1 hx⟩
    · intro h
      constructor
      · intro x
        obtain ⟨y, hy⟩ := (h (hintikkaCode (L := L) k (Fin.snoc a x))).1 ⟨x, rfl⟩
        exact ⟨y, (hasDuplicatorStrategyAt_iff_hintikkaCode_eq k _ _).2 hy.symm⟩
      · intro y
        obtain ⟨x, hx⟩ := (h (hintikkaCode (L := L) k (Fin.snoc b y))).2 ⟨y, rfl⟩
        exact ⟨x, (hasDuplicatorStrategyAt_iff_hintikkaCode_eq k _ _).2 hx⟩

/-- **Ehrenfeucht–Fraïssé Theorem (Tuple Form, finite relational language)**: in a finite
relational language `L`, Duplicator has a `k`-round winning strategy from `(a, b)` if and only
if `a` and `b` satisfy the same bounded formulas of quantifier rank at most `k`. -/
theorem hasDuplicatorStrategyAt_iff_tupleElemEquivRank [L.IsRelational] [Finite L.Symbols]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {k n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    HasDuplicatorStrategyAt (L := L) k a b ↔ TupleElemEquivRank (L := L) k a b := by
  refine ⟨tupleElemEquivRank_of_hasDuplicatorStrategyAt, fun h => ?_⟩
  rw [hasDuplicatorStrategyAt_iff_hintikkaCode_eq]
  have hRealA : (hintikkaFormula k (hintikkaCode (L := L) k a)).Realize default a :=
    (realize_hintikkaFormula_iff k _ a).2 rfl
  have hRealB : (hintikkaFormula k (hintikkaCode (L := L) k a)).Realize default b :=
    (h _ (quantifierRank_hintikkaFormula_le k n _)).1 hRealA
  exact ((realize_hintikkaFormula_iff k _ b).1 hRealB).symm

/-- **Ehrenfeucht–Fraïssé Theorem (Fraïssé 1954; Ehrenfeucht 1961; Marker Thm 2.4.6)**:
in a finite relational language `L`, Duplicator has a `k`-round winning strategy in `EF_k(M, N)`
if and only if `M` and `N` satisfy the same sentences of quantifier rank at most `k`. -/
theorem hasDuplicatorStrategy_iff_elemEquivRank [L.IsRelational] [Finite L.Symbols]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (k : ℕ) :
    HasDuplicatorStrategy (L := L) k M N ↔ ElemEquivRank (L := L) k M N := by
  rw [elemEquivRank_iff_tupleElemEquivRank_elim0]
  exact hasDuplicatorStrategyAt_iff_tupleElemEquivRank Fin.elim0 Fin.elim0

end HintikkaAndCompleteness

/-! ### Back-and-Forth Systems and the Back-and-Forth Isomorphism Theorem -/

section BackAndForth

variable {L : Language.{u, v}}

/-- A back-and-forth system between two `L`-structures `M` and `N` is a nonempty family of finite
partial isomorphisms closed under one-step forth and back extensions. -/
structure BackAndForthSystem (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] where
  /-- Membership of a pair of `n`-tuples `(a, b)` in the back-and-forth system. -/
  rel : ∀ {n : ℕ}, (Fin n → M) → (Fin n → N) → Prop
  /-- The system is nonempty. -/
  nonempty : ∃ (n : ℕ) (a : Fin n → M) (b : Fin n → N), rel a b
  /-- Every pair in the system is a partial `L`-isomorphism. -/
  partialIso : ∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N}, rel a b → IsPartialIso (L := L) a b
  /-- Forth property: every `x : M` can be matched by some `y : N`. -/
  forth : ∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N}, rel a b →
    ∀ x : M, ∃ y : N, rel (Fin.snoc a x) (Fin.snoc b y)
  /-- Back property: every `y : N` can be matched by some `x : M`. -/
  back : ∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N}, rel a b →
    ∀ y : N, ∃ x : M, rel (Fin.snoc a x) (Fin.snoc b y)

theorem BackAndForthSystem.hasDuplicatorStrategyAt {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (I : BackAndForthSystem L M N) :
    ∀ (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      I.rel a b → HasDuplicatorStrategyAt (L := L) k a b
  | 0, _, _, _, h => I.partialIso h
  | k + 1, _, _, _, h =>
      ⟨I.partialIso h,
        fun x => let ⟨y, hy⟩ := I.forth h x; ⟨y, I.hasDuplicatorStrategyAt k hy⟩,
        fun y => let ⟨x, hx⟩ := I.back h y; ⟨x, I.hasDuplicatorStrategyAt k hx⟩⟩

theorem BackAndForthSystem.hasDuplicatorStrategy {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (I : BackAndForthSystem L M N) (k : ℕ) :
    HasDuplicatorStrategy (L := L) k M N := by
  obtain ⟨_, a, b, hab⟩ := I.nonempty
  have h0 := hasDuplicatorStrategyAt_comp Fin.elim0 (I.hasDuplicatorStrategyAt k hab)
  have hA : a ∘ Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
  have hB : b ∘ Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
  rwa [hA, hB] at h0

/-- Any two `L`-structures (of arbitrary cardinality) admitting a back-and-forth system are
elementarily equivalent. -/
theorem elementarilyEquivalent_of_backAndForth {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (I : BackAndForthSystem L M N) :
    M ≅[L] N :=
  elementarilyEquivalent_iff_forall_elemEquivRank.2 fun k =>
    elemEquivRank_of_hasDuplicatorStrategy (I.hasDuplicatorStrategy k)

/-- **Back-and-Forth Isomorphism Theorem (Extending a Finite Position)**: given a back-and-forth
system `I` between countable `L`-structures `M` and `N`, every pair `(a₀, b₀)` in `I` extends
to a genuine `L`-isomorphism `e : M ≃[L] N` with `∀ i, e (a₀ i) = b₀ i`. -/
theorem exists_equiv_extending_of_backAndForth {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (I : BackAndForthSystem L M N) {n₀ : ℕ} {a₀ : Fin n₀ → M} {b₀ : Fin n₀ → N}
    (h₀ : I.rel a₀ b₀) :
    ∃ e : M ≃[L] N, ∀ i : Fin n₀, e (a₀ i) = b₀ i := by
  by_cases hM : Nonempty M
  · have hN : Nonempty N := by
      obtain ⟨x⟩ := hM
      obtain ⟨y, _⟩ := I.forth h₀ x
      exact ⟨y⟩
    obtain ⟨eM, heM⟩ := exists_surjective_nat M
    obtain ⟨eN, heN⟩ := exists_surjective_nat N
    let State (k : ℕ) :=
      { ab : (Fin (n₀ + k) → M) × (Fin (n₀ + k) → N) // I.rel ab.1 ab.2 }
    let next : ∀ (k : ℕ), State k → State (k + 1) := fun k s =>
      if k % 2 = 0 then
        let hex := I.forth s.2 (eM (k / 2))
        ⟨(Fin.snoc s.1.1 (eM (k / 2)), Fin.snoc s.1.2 (Classical.choose hex)),
          Classical.choose_spec hex⟩
      else
        let hex := I.back s.2 (eN (k / 2))
        ⟨(Fin.snoc s.1.1 (Classical.choose hex), Fin.snoc s.1.2 (eN (k / 2))),
          Classical.choose_spec hex⟩
    let seq : ∀ k : ℕ, State k := fun k =>
      Nat.rec ⟨(a₀, b₀), h₀⟩ (fun k ih => next k ih) k
    let seqA : ℕ → M := fun m =>
      if hm : m < n₀ then a₀ ⟨m, hm⟩
      else (seq (m - n₀ + 1)).1.1 (Fin.last (n₀ + (m - n₀)))
    let seqB : ℕ → N := fun m =>
      if hm : m < n₀ then b₀ ⟨m, hm⟩
      else (seq (m - n₀ + 1)).1.2 (Fin.last (n₀ + (m - n₀)))
    have hSeqA_add : ∀ k : ℕ, seqA (n₀ + k) = (seq (k + 1)).1.1 (Fin.last (n₀ + k)) := by
      intro k
      have hnot : ¬ (n₀ + k) < n₀ := by omega
      dsimp only [seqA]
      rw [dite_eq_right hnot]
      have hsub : n₀ + k - n₀ = k := Nat.add_sub_cancel_left n₀ k
      generalize n₀ + k - n₀ = r at hsub ⊢
      subst hsub
      rfl
    have hSeqB_add : ∀ k : ℕ, seqB (n₀ + k) = (seq (k + 1)).1.2 (Fin.last (n₀ + k)) := by
      intro k
      have hnot : ¬ (n₀ + k) < n₀ := by omega
      dsimp only [seqB]
      rw [dite_eq_right hnot]
      have hsub : n₀ + k - n₀ = k := Nat.add_sub_cancel_left n₀ k
      generalize n₀ + k - n₀ = r at hsub ⊢
      subst hsub
      rfl
    have hPrefixA : ∀ (k : ℕ) (i : Fin (n₀ + k)), (seq k).1.1 i = seqA i.1 := by
      intro k
      induction k with
      | zero =>
        intro i
        have hi : i.1 < n₀ := i.2
        simp only [seq, seqA, hi, ↓reduceDIte]
        rfl
      | succ k ih =>
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact (hSeqA_add k).symm
        · intro j
          change (next k (seq k)).1.1 (Fin.castSucc j) = seqA j.1
          dsimp only [next]
          split_ifs <;> simp [ih j]
    have hPrefixB : ∀ (k : ℕ) (i : Fin (n₀ + k)), (seq k).1.2 i = seqB i.1 := by
      intro k
      induction k with
      | zero =>
        intro i
        have hi : i.1 < n₀ := i.2
        simp only [seq, seqB, hi, ↓reduceDIte]
        rfl
      | succ k ih =>
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact (hSeqB_add k).symm
        · intro j
          change (next k (seq k)).1.2 (Fin.castSucc j) = seqB j.1
          dsimp only [next]
          split_ifs <;> simp [ih j]
    have hIso : ∀ k : ℕ,
        IsPartialIso (L := L) (fun i : Fin (n₀ + k) => seqA i.1)
          (fun i : Fin (n₀ + k) => seqB i.1) := by
      intro k
      have hA : (fun i : Fin (n₀ + k) => seqA i.1) = (seq k).1.1 :=
        funext fun i => (hPrefixA k i).symm
      have hB : (fun i : Fin (n₀ + k) => seqB i.1) = (seq k).1.2 :=
        funext fun i => (hPrefixB k i).symm
      rw [hA, hB]
      exact I.partialIso (seq k).2
    have hSurjA : Function.Surjective seqA := by
      intro x
      obtain ⟨m, rfl⟩ := heM x
      refine ⟨n₀ + 2 * m, ?_⟩
      rw [hSeqA_add (2 * m)]
      change (next (2 * m) (seq (2 * m))).1.1 (Fin.last (n₀ + 2 * m)) = eM m
      dsimp only [next]
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [hmod, hdiv]
    have hSurjB : Function.Surjective seqB := by
      intro y
      obtain ⟨m, rfl⟩ := heN y
      refine ⟨n₀ + (2 * m + 1), ?_⟩
      rw [hSeqB_add (2 * m + 1)]
      change (next (2 * m + 1) (seq (2 * m + 1))).1.2 (Fin.last (n₀ + (2 * m + 1))) = eN m
      dsimp only [next]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [hdiv]
    have hEq_iff : ∀ r s : ℕ, seqA r = seqA s ↔ seqB r = seqB s := by
      intro r s
      let K : ℕ := max r s + 1
      have hr : r < n₀ + K := by omega
      have hs : s < n₀ + K := by omega
      exact (hIso K).1 (Term.var ⟨r, hr⟩) (Term.var ⟨s, hs⟩)
    let f : M → N := fun x => seqB (Classical.choose (hSurjA x))
    have hf_seq : ∀ m : ℕ, f (seqA m) = seqB m := by
      intro m
      exact (hEq_iff _ m).1 (Classical.choose_spec (hSurjA (seqA m)))
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ h
      obtain ⟨m₁, rfl⟩ := hSurjA x₁
      obtain ⟨m₂, rfl⟩ := hSurjA x₂
      rw [hf_seq, hf_seq] at h
      exact (hEq_iff m₁ m₂).2 h
    have hf_surj : Function.Surjective f := by
      intro y
      obtain ⟨m, rfl⟩ := hSurjB y
      exact ⟨seqA m, hf_seq m⟩
    let e : M ≃ N := _root_.Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    refine ⟨⟨e, fun {l} g x => ?_, fun {l} R x => ?_⟩, fun i => ?_⟩
    · let idx : Fin l → ℕ := fun r => Classical.choose (hSurjA (x r))
      have hidx : ∀ r, seqA (idx r) = x r := fun r => Classical.choose_spec (hSurjA (x r))
      obtain ⟨m₀, hm₀⟩ := hSurjA (Structure.funMap g x)
      let K : ℕ := max m₀ (Finset.univ.sup idx) + 1
      let t₁ : L.Term (Fin (n₀ + K)) :=
        Term.func g fun r => Term.var ⟨idx r, by
          have := Finset.le_sup (f := idx) (Finset.mem_univ r)
          omega⟩
      let t₂ : L.Term (Fin (n₀ + K)) := Term.var ⟨m₀, by omega⟩
      have hA_eq : t₁.realize (fun i : Fin (n₀ + K) => seqA i.1) =
          t₂.realize (fun i : Fin (n₀ + K) => seqA i.1) := by
        simp only [t₁, t₂, Term.realize_func, Term.realize_var]
        rw [hm₀]
        congr 1
        funext r
        exact hidx r
      have hB_eq := (hIso K).1 t₁ t₂ |>.1 hA_eq
      simp only [t₁, t₂, Term.realize_func, Term.realize_var] at hB_eq
      change f (Structure.funMap g x) = Structure.funMap g (f ∘ x)
      rw [← hm₀, hf_seq m₀, ← hB_eq]
      rfl
    · let idx : Fin l → ℕ := fun r => Classical.choose (hSurjA (x r))
      have hidx : ∀ r, seqA (idx r) = x r := fun r => Classical.choose_spec (hSurjA (x r))
      let K : ℕ := Finset.univ.sup idx + 1
      let ts : Fin l → L.Term (Fin (n₀ + K)) := fun r => Term.var ⟨idx r, by
        have := Finset.le_sup (f := idx) (Finset.mem_univ r)
        omega⟩
      have hRel := (hIso K).2 l R ts
      have hA : (fun r => (ts r).realize (fun i : Fin (n₀ + K) => seqA i.1)) = x :=
        funext hidx
      have hB : (fun r => (ts r).realize (fun i : Fin (n₀ + K) => seqB i.1)) = f ∘ x := by
        funext r
        change seqB (idx r) = f (x r)
        rw [← hidx r, hf_seq]
      rw [hA, hB] at hRel
      exact hRel.symm
    · change f (a₀ i) = b₀ i
      have hA : seqA i.1 = a₀ i := by simp [seqA, i.2]
      have hB : seqB i.1 = b₀ i := by simp [seqB, i.2]
      rw [← hA, hf_seq, hB]
  · have hEmptyM : IsEmpty M := not_nonempty_iff.1 hM
    have hEmptyN : IsEmpty N := by
      refine ⟨fun y => ?_⟩
      obtain ⟨x, _⟩ := I.back h₀ y
      exact hEmptyM.elim x
    let e : M ≃ N := _root_.Equiv.equivOfIsEmpty M N
    refine ⟨⟨e, fun {l} g x => hEmptyM.elim (Structure.funMap g x),
      fun {l} R x => ?_⟩, fun i => hEmptyM.elim (a₀ i)⟩
    cases l with
    | zero =>
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      have hfx : (e.toFun ∘ Fin.elim0 : Fin 0 → N) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx, hfx]
      have hR := (I.partialIso h₀).2 0 R Fin.elim0
      have hA : (fun i : Fin 0 => Term.realize (L := L) a₀ (Fin.elim0 i)) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      have hB : (fun i : Fin 0 => Term.realize (L := L) b₀ (Fin.elim0 i)) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [hA, hB] at hR
      exact hR.symm
    | succ _ => exact hEmptyM.elim (x 0)

/-- **Back-and-Forth Isomorphism Theorem (Cantor / Fraïssé; Marker Prop 2.4.5)**:
any two countable `L`-structures admitting a back-and-forth system are `L`-isomorphic. -/
theorem nonempty_equiv_of_backAndForth {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (I : BackAndForthSystem L M N) : Nonempty (M ≃[L] N) := by
  obtain ⟨_, _, _, h₀⟩ := I.nonempty
  obtain ⟨e, _⟩ := exists_equiv_extending_of_backAndForth I h₀
  exact ⟨e⟩

end BackAndForth

end TruthMines.Core.ModelTheory.SaturatedAndVaught
