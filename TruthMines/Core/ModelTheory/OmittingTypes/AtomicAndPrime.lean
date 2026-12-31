/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.ModelTheory.Skolem
public import TruthMines.Core.ModelTheory.OmittingTypes.OmittingTypes
import TruthMines.Core.ModelTheory.CraigInterpolation.LanguageSum

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.ModelTheory.OmittingTypes

open FirstOrder FirstOrder.Language Set TopologicalSpace

universe u v w w' w₁

/-!
# Countable Atomic and Prime Models (Vaught 1961)

This module formalizes atomic models, prime models, and Vaught's characterization, uniqueness, and
existence theorems for countable atomic and prime models of complete theories in countable
languages (Vaught 1961; Marker §4.2; Hodges §7.2; Chang & Keisler §2.3).

## Main Definitions

- `IsAtomicModel T M`: every finite tuple `a : Fin n → M` realizes an isolated complete `n`-type
  over `T`.
- `IsPrimeModel T M`: `M ⊨ T` elementarily embeds into every model `N : Theory.ModelType T`
  (and hence, by `IsPrimeModel.nonempty_elementaryEmbedding`, into every nonempty model `N ⊨ T`
  in any universe).

## Main Results

- `nonempty_elementaryEmbedding_of_isAtomicModel`, `isPrimeModel_of_isAtomicModel`: every
  countable atomic model of a complete theory `T` is prime (Forth construction).
- `nonempty_equiv_of_isAtomicModel`: any two countable atomic models of a complete theory `T`
  are `L`-isomorphic (Back-and-Forth construction).
- `countable_of_isPrimeModel`, `isAtomicModel_of_isPrimeModel`: in a countable language `L`, every
  prime model is countable and atomic (via the Omitting Types Theorem).
- `isPrimeModel_iff_countable_and_isAtomicModel`, `nonempty_equiv_of_isPrimeModel`: Vaught's
  characterization and uniqueness of prime models.
- `exists_primeModel_iff_dense_isolated`, `exists_countable_atomicModel_iff_dense_isolated`:
  Vaught's Prime Model Existence Theorem—a complete theory `T` in a countable language admits a
  prime (equivalently countable atomic) model iff isolated types are dense in
  `CompleteType T (Fin n)` for every `n : ℕ`.
-/

section Definitions

variable {L : Language.{u, v}} (T : L.Theory)

/-- A model `M ⊨ T` is atomic over `T` when every finite tuple `a : Fin n → M` realizes an
isolated complete `n`-type over `T`. -/
def IsAtomicModel (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), IsIsolatedCompleteType T (T.typeOf a)

/-- A model `M ⊨ T` is prime over `T` when it admits an elementary embedding into every model
`N : Theory.ModelType.{u, v, max u v} T` (equivalently, into every nonempty model `N ⊨ T` in any
universe; see `IsPrimeModel.nonempty_elementaryEmbedding`). -/
def IsPrimeModel (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] : Prop :=
  ∀ N : Theory.ModelType.{u, v, max u v} T, Nonempty (M ↪ₑ[L] N)

variable {T}

theorem IsAtomicModel.of_elementaryEmbedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (f : M ↪ₑ[L] N) (hN : IsAtomicModel T N) : IsAtomicModel T M := by
  intro n a
  rw [← typeOf_comp_elementaryEmbedding f a]
  exact hN n (f ∘ a)

theorem isAtomicModel_iff_of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (e : M ≃[L] N) : IsAtomicModel T M ↔ IsAtomicModel T N :=
  ⟨IsAtomicModel.of_elementaryEmbedding e.symm.toElementaryEmbedding,
    IsAtomicModel.of_elementaryEmbedding e.toElementaryEmbedding⟩

/-- A prime model elementarily embeds into every nonempty model `N ⊨ T` in an arbitrary
universe `w'`. -/
theorem IsPrimeModel.nonempty_elementaryEmbedding {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] (hPrime : IsPrimeModel T M)
    (N : Type w') [L.Structure N] [Nonempty N] [N ⊨ T] :
    Nonempty (M ↪ₑ[L] N) := by
  let N_mod : Theory.ModelType.{u, v, w'} T := Theory.ModelType.of T N
  obtain ⟨S, hSmall⟩ := exists_small_elementarySubstructure L N_mod
  have _ : Small.{max u v} S := hSmall
  let S_mod : Theory.ModelType.{u, v, w'} T := S.toModel T
  have _ : Small.{max u v} S_mod := hSmall
  let S_small : Theory.ModelType.{u, v, max u v} T := S_mod.shrink
  obtain ⟨f⟩ := hPrime S_small
  let _ : L.Structure (Shrink.{max u v} S_mod) := S_small.struc
  let e : S_small ≃[L] S := (_root_.Equiv.inducedStructureEquiv (L := L) (equivShrink S_mod)).symm
  exact ⟨S.subtype.comp (e.toElementaryEmbedding.comp f)⟩

/-- If a theory admits a prime model, then the theory is complete. -/
theorem IsPrimeModel.isComplete {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hPrime : IsPrimeModel T M) : T.IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨Theory.Model.isSatisfiable M, fun N₁ N₂ => ?_⟩
  obtain ⟨f₁⟩ := hPrime N₁
  obtain ⟨f₂⟩ := hPrime N₂
  exact f₁.elementarilyEquivalent.symm.trans f₂.elementarilyEquivalent

theorem IsPrimeModel.of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (e : M ≃[L] N) (hM : IsPrimeModel T M) : IsPrimeModel T N := fun P =>
  let ⟨f⟩ := hM P
  ⟨f.comp e.symm.toElementaryEmbedding⟩

theorem isPrimeModel_iff_of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (e : M ≃[L] N) : IsPrimeModel T M ↔ IsPrimeModel T N :=
  ⟨IsPrimeModel.of_equiv e, IsPrimeModel.of_equiv e.symm⟩

end Definitions

/-! ### Forth and Back-and-Forth Constructions for Countable Atomic Models -/

section ForthAndBackForth

variable {L : Language.{u, v}} {T : L.Theory}

/-- Relabeling `Fin (n + 1) → Fin n ⊕ Fin 1` sending `Fin.last n` to `Sum.inr 0` and
`Fin.castSucc i` to `Sum.inl i`. -/
private def snocToSum (n : ℕ) : Fin (n + 1) → Fin n ⊕ Fin 1 :=
  Fin.lastCases (Sum.inr 0) Sum.inl

/-- Existentially quantify the last coordinate of an `(n + 1)`-ary formula to produce an `n`-ary
formula. -/
private def exLast {n : ℕ} (θ : L.Formula (Fin (n + 1))) : L.Formula (Fin n) :=
  (BoundedFormula.relabel (snocToSum n) θ).ex

private lemma realize_exLast {M : Type w} [L.Structure M] {n : ℕ}
    (θ : L.Formula (Fin (n + 1))) (v : Fin n → M) :
    (exLast θ).Realize v ↔ ∃ x : M, θ.Realize (Fin.snoc v x) := by
  simp only [exLast, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_relabel]
  refine exists_congr fun x => ?_
  have h0 : (Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
    Subsingleton.elim _ _
  rw [h0]
  have hfun : (Sum.elim v (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘ snocToSum n) =
      Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [snocToSum, Fin.lastCases_last, Function.comp_apply, Sum.elim_inr,
        Fin.castAdd_zero, Fin.snoc_last]
      exact Fin.snoc_last (α := fun _ => M) x (default : Fin 0 → M)
    · intro j
      simp [snocToSum]
  rw [hfun]

/-- Base case: in any two models of a complete theory `T`, the empty tuple has the same complete
`0`-type. -/
theorem typeOf_elim0_eq_of_isComplete (hT : T.IsComplete)
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] :
    T.typeOf (Fin.elim0 : Fin 0 → M) = T.typeOf (Fin.elim0 : Fin 0 → N) := by
  refine SetLike.ext fun ψ => ?_
  simp only [Theory.CompleteType.mem_typeOf]
  let σ : L.Sentence := (LEquiv.addEmptyConstants L (Fin 0)).symm.onSentence ψ
  have hM : (Formula.equivSentence.symm ψ).Realize (Fin.elim0 : Fin 0 → M) ↔ M ⊨ σ := by
    rw [Formula.realize_equivSentence_symm M ψ Fin.elim0]
    let _ : (constantsOn (Fin 0)).Structure M := constantsOn.structure Fin.elim0
    have _ : (LEquiv.addEmptyConstants L (Fin 0)).symm.toLHom.IsExpansionOn M := by
      constructor
      · intro n f xs
        cases f with
        | inl f => rfl
        | inr c =>
          cases n with
          | zero => exact Fin.elim0 c
          | succ _ => exact c.elim
      · intro n r xs
        cases r with
        | inl r => rfl
        | inr c => exact c.elim
    exact (LHom.realize_onSentence M (LEquiv.addEmptyConstants L (Fin 0)).symm.toLHom ψ).symm
  have hN : (Formula.equivSentence.symm ψ).Realize (Fin.elim0 : Fin 0 → N) ↔ N ⊨ σ := by
    rw [Formula.realize_equivSentence_symm N ψ Fin.elim0]
    let _ : (constantsOn (Fin 0)).Structure N := constantsOn.structure Fin.elim0
    have _ : (LEquiv.addEmptyConstants L (Fin 0)).symm.toLHom.IsExpansionOn N := by
      constructor
      · intro n f xs
        cases f with
        | inl f => rfl
        | inr c =>
          cases n with
          | zero => exact Fin.elim0 c
          | succ _ => exact c.elim
      · intro n r xs
        cases r with
        | inl r => rfl
        | inr c => exact c.elim
    exact (LHom.realize_onSentence N (LEquiv.addEmptyConstants L (Fin 0)).symm.toLHom ψ).symm
  rw [hM, hN]
  exact (elementarilyEquivalent_iff.1 (hT.models_elementarily_equivalent M N)) σ

/-- **One-Step Extension (Forth) Lemma for Atomic Models**: if `M` is an atomic model of `T`,
`a : Fin n → M` and `b : Fin n → N` have the same complete `n`-type over `T`, and `c : M`, then
there exists `d : N` such that `Fin.snoc a c` and `Fin.snoc b d` have the same complete
`(n + 1)`-type over `T`. -/
theorem exists_snoc_typeOf_eq_of_isAtomic {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (hAt : IsAtomicModel T M) {n : ℕ} (a : Fin n → M) (b : Fin n → N)
    (htype : T.typeOf a = T.typeOf b) (c : M) :
    ∃ d : N, T.typeOf (Fin.snoc a c) = T.typeOf (Fin.snoc b d) := by
  obtain ⟨θ, hθ⟩ := hAt (n + 1) (Fin.snoc a c)
  have hθ_ac : θ.Realize (Fin.snoc a c) :=
    Theory.CompleteType.formula_mem_typeOf.1 hθ.mem_completeType
  have hex_a : (exLast θ).Realize a := (realize_exLast θ a).2 ⟨c, hθ_ac⟩
  have hex_b : (exLast θ).Realize b := by
    have hmem : Formula.equivSentence (exLast θ) ∈ T.typeOf a :=
      Theory.CompleteType.formula_mem_typeOf.2 hex_a
    rw [htype] at hmem
    exact Theory.CompleteType.formula_mem_typeOf.1 hmem
  obtain ⟨d, hd⟩ := (realize_exLast θ b).1 hex_b
  exact ⟨d, (hθ.typeOf_eq_of_realize hd).symm⟩

/-- Build an elementary embedding from two `ℕ`-indexed sequences with matching finite prefixes
whenever the source sequence is surjective. -/
private noncomputable def elementaryEmbeddingOfSeq {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (seqA : ℕ → M) (seqB : ℕ → N) (hSurjA : Function.Surjective seqA)
    (hMatch : ∀ k : ℕ, T.typeOf (fun i : Fin k => seqA i) = T.typeOf (fun i : Fin k => seqB i)) :
    M ↪ₑ[L] N where
  toFun x := seqB (Classical.choose (hSurjA x))
  map_formula' := by
    intro n φ x
    let idx : Fin n → ℕ := fun i => Classical.choose (hSurjA (x i))
    have hidx : ∀ i, seqA (idx i) = x i := fun i => Classical.choose_spec (hSurjA (x i))
    let K : ℕ := Finset.univ.sup idx + 1
    let j : Fin n → Fin K := fun i =>
      ⟨idx i, Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ i))⟩
    have hxA : x = (fun r : Fin K => seqA r) ∘ j := by
      funext i
      exact (hidx i).symm
    have hxB : (fun y => seqB (Classical.choose (hSurjA y))) ∘ x =
        (fun r : Fin K => seqB r) ∘ j := by
      funext i
      rfl
    rw [hxB, hxA, ← Formula.realize_relabel, ← Formula.realize_relabel]
    have hmem : Formula.equivSentence (φ.relabel j) ∈ T.typeOf (fun r : Fin K => seqA r) ↔
        Formula.equivSentence (φ.relabel j) ∈ T.typeOf (fun r : Fin K => seqB r) := by
      rw [hMatch K]
    simp only [Theory.CompleteType.formula_mem_typeOf] at hmem
    exact hmem.symm

/-- **Vaught's Forth Theorem (1961)**: every countable atomic model of a complete theory `T`
admits an elementary embedding into every nonempty model `N ⊨ T` (in any universe `w'`). -/
theorem nonempty_elementaryEmbedding_of_isAtomicModel (hT : T.IsComplete)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (hCount : Countable M) (hAt : IsAtomicModel T M) :
    Nonempty (M ↪ₑ[L] N) := by
  obtain ⟨eM, heM⟩ := exists_surjective_nat M
  let State (k : ℕ) :=
    { b : Fin k → N // T.typeOf (fun i : Fin k => eM i) = T.typeOf b }
  let next : ∀ {k : ℕ}, State k → State (k + 1) := fun {k} s =>
    let hex := exists_snoc_typeOf_eq_of_isAtomic hAt (fun i : Fin k => eM i) s.1 s.2 (eM k)
    let d := Classical.choose hex
    ⟨Fin.snoc s.1 d, by
      have hsnoc : (fun i : Fin (k + 1) => eM i) = Fin.snoc (fun i : Fin k => eM i) (eM k) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [hsnoc]
      exact Classical.choose_spec hex⟩
  let seq : ∀ k : ℕ, State k := fun k =>
    Nat.rec ⟨Fin.elim0, by
      have h0 : (fun i : Fin 0 => eM i) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [h0]
      exact typeOf_elim0_eq_of_isComplete hT M N⟩ (fun _ ih => next ih) k
  let seqB : ℕ → N := fun m => (seq (m + 1)).1 (Fin.last m)
  have hPrefix : ∀ (k : ℕ) (i : Fin k), (seq k).1 i = seqB i := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rfl
      · intro j
        change Fin.snoc (α := fun _ => N) (seq k).1 _ (Fin.castSucc j) = seqB j
        rw [Fin.snoc_castSucc]
        exact ih j
  have hMatch : ∀ k : ℕ,
      T.typeOf (fun i : Fin k => eM i) = T.typeOf (fun i : Fin k => seqB i) := by
    intro k
    have hEq : (fun i : Fin k => seqB i) = (seq k).1 := funext fun i => (hPrefix k i).symm
    rw [hEq]
    exact (seq k).2
  exact ⟨elementaryEmbeddingOfSeq eM seqB heM hMatch⟩

/-- Every countable atomic model of a complete theory `T` is prime. -/
theorem isPrimeModel_of_isAtomicModel (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (hCount : Countable M) (hAt : IsAtomicModel T M) :
    IsPrimeModel T M := fun _ =>
  nonempty_elementaryEmbedding_of_isAtomicModel hT hCount hAt

/-- **Vaught's Back-and-Forth Theorem (1961)**: any two countable atomic models of a complete
theory `T` are `L`-isomorphic. -/
theorem nonempty_equiv_of_isAtomicModel (hT : T.IsComplete)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (hCountM : Countable M) (hCountN : Countable N)
    (hAtM : IsAtomicModel T M) (hAtN : IsAtomicModel T N) :
    Nonempty (M ≃[L] N) := by
  obtain ⟨eM, heM⟩ := exists_surjective_nat M
  obtain ⟨eN, heN⟩ := exists_surjective_nat N
  let State (k : ℕ) :=
    { ab : (Fin k → M) × (Fin k → N) // T.typeOf ab.1 = T.typeOf ab.2 }
  let next : ∀ (k : ℕ), State k → State (k + 1) := fun k s =>
    if k % 2 = 0 then
      let hex := exists_snoc_typeOf_eq_of_isAtomic hAtM s.1.1 s.1.2 s.2 (eM (k / 2))
      ⟨(Fin.snoc s.1.1 (eM (k / 2)), Fin.snoc s.1.2 (Classical.choose hex)),
        Classical.choose_spec hex⟩
    else
      let hex := exists_snoc_typeOf_eq_of_isAtomic hAtN s.1.2 s.1.1 s.2.symm (eN (k / 2))
      ⟨(Fin.snoc s.1.1 (Classical.choose hex), Fin.snoc s.1.2 (eN (k / 2))),
        (Classical.choose_spec hex).symm⟩
  let seq : ∀ k : ℕ, State k := fun k =>
    Nat.rec ⟨(Fin.elim0, Fin.elim0), typeOf_elim0_eq_of_isComplete hT M N⟩
      (fun k ih => next k ih) k
  let seqA : ℕ → M := fun m => (seq (m + 1)).1.1 (Fin.last m)
  let seqB : ℕ → N := fun m => (seq (m + 1)).1.2 (Fin.last m)
  have hPrefixA : ∀ (k : ℕ) (i : Fin k), (seq k).1.1 i = seqA i := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rfl
      · intro j
        change (next k (seq k)).1.1 (Fin.castSucc j) = seqA j
        dsimp only [next]
        split_ifs <;> simp [ih j]
  have hPrefixB : ∀ (k : ℕ) (i : Fin k), (seq k).1.2 i = seqB i := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rfl
      · intro j
        change (next k (seq k)).1.2 (Fin.castSucc j) = seqB j
        dsimp only [next]
        split_ifs <;> simp [ih j]
  have hMatch : ∀ k : ℕ,
      T.typeOf (fun i : Fin k => seqA i) = T.typeOf (fun i : Fin k => seqB i) := by
    intro k
    have hA : (fun i : Fin k => seqA i) = (seq k).1.1 := funext fun i => (hPrefixA k i).symm
    have hB : (fun i : Fin k => seqB i) = (seq k).1.2 := funext fun i => (hPrefixB k i).symm
    rw [hA, hB]
    exact (seq k).2
  have hSurjA : Function.Surjective seqA := by
    intro x
    obtain ⟨m, rfl⟩ := heM x
    refine ⟨2 * m, ?_⟩
    change (next (2 * m) (seq (2 * m))).1.1 (Fin.last (2 * m)) = eM m
    dsimp only [next]
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp [hmod, hdiv]
  have hSurjB : Function.Surjective seqB := by
    intro y
    obtain ⟨m, rfl⟩ := heN y
    refine ⟨2 * m + 1, ?_⟩
    change (next (2 * m + 1) (seq (2 * m + 1))).1.2 (Fin.last (2 * m + 1)) = eN m
    dsimp only [next]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [hdiv]
  let f : M ↪ₑ[L] N := elementaryEmbeddingOfSeq seqA seqB hSurjA hMatch
  have hSurj_f : Function.Surjective f := by
    intro y
    obtain ⟨m, rfl⟩ := hSurjB y
    refine ⟨seqA m, ?_⟩
    let m' : ℕ := Classical.choose (hSurjA (seqA m))
    have hm' : seqA m' = seqA m := Classical.choose_spec (hSurjA (seqA m))
    let K : ℕ := max m m' + 1
    let im : Fin K := ⟨m, Nat.lt_succ_of_le (le_max_left m m')⟩
    let im' : Fin K := ⟨m', Nat.lt_succ_of_le (le_max_right m m')⟩
    let eqF : L.Formula (Fin K) := (Term.var im').equal (Term.var im)
    have hA_eq : eqF.Realize (fun i : Fin K => seqA i) := by
      simpa [eqF, Formula.realize_equal, im, im'] using hm'
    have hB_eq : eqF.Realize (fun i : Fin K => seqB i) := by
      have hmem : Formula.equivSentence eqF ∈ T.typeOf (fun i : Fin K => seqA i) :=
        Theory.CompleteType.formula_mem_typeOf.2 hA_eq
      rw [hMatch K] at hmem
      exact Theory.CompleteType.formula_mem_typeOf.1 hmem
    simp only [eqF, Formula.realize_equal, Term.realize_var, im, im'] at hB_eq
    exact hB_eq
  let e : M ≃ N := _root_.Equiv.ofBijective f ⟨f.injective, hSurj_f⟩
  refine ⟨⟨e, fun {n} g x => ?_, fun {n} r x => ?_⟩⟩
  · exact f.map_fun g x
  · exact f.map_rel r x

end ForthAndBackForth

/-! ### Vaught's Characterization and Existence Theorem for Prime Models -/

section VaughtCharacterization

variable {L : Language.{u, v}} {T : L.Theory}

/-- In a countable language, every prime model is countable. -/
theorem countable_of_isPrimeModel [Countable L.Symbols] {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] (hPrime : IsPrimeModel T M) :
    Countable M := by
  obtain ⟨N, hCountN⟩ :=
    exists_countable_model_of_isSatisfiable.{u, v, max u v} (Theory.Model.isSatisfiable (T := T) M)
  obtain ⟨f⟩ := hPrime N
  exact Function.Injective.countable f.injective

/-- In a countable language, every prime model is atomic (via the Omitting Types Theorem). -/
theorem isAtomicModel_of_isPrimeModel [Countable L.Symbols] {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ T] (hPrime : IsPrimeModel T M) :
    IsAtomicModel T M := by
  intro n a
  by_contra hnot
  obtain ⟨N, _, hOmit⟩ :=
    exists_countable_model_omitting_completeType.{u, v, max u v}
      (Theory.Model.isSatisfiable M) hnot
  obtain ⟨f⟩ := hPrime N
  apply hOmit
  exact ⟨f ∘ a, typeOf_comp_elementaryEmbedding f a⟩

/-- **Vaught's Characterization of Prime Models (1961)**: for a complete theory `T` in a countable
language `L`, a model `M ⊨ T` is prime if and only if it is countable and atomic. -/
theorem isPrimeModel_iff_countable_and_isAtomicModel [Countable L.Symbols] (hT : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] :
    IsPrimeModel T M ↔ Countable M ∧ IsAtomicModel T M :=
  ⟨fun h => ⟨countable_of_isPrimeModel h, isAtomicModel_of_isPrimeModel h⟩,
    fun ⟨hCount, hAt⟩ => isPrimeModel_of_isAtomicModel hT hCount hAt⟩

/-- **Uniqueness of Prime Models (Vaught 1961)**: any two prime models of a theory `T` in a
countable language `L` are `L`-isomorphic. -/
theorem nonempty_equiv_of_isPrimeModel [Countable L.Symbols]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (hM : IsPrimeModel T M) (hN : IsPrimeModel T N) :
    Nonempty (M ≃[L] N) :=
  nonempty_equiv_of_isAtomicModel hM.isComplete
    (countable_of_isPrimeModel hM) (countable_of_isPrimeModel hN)
    (isAtomicModel_of_isPrimeModel hM) (isAtomicModel_of_isPrimeModel hN)

/-- Density of isolated complete `n`-types in `CompleteType T (Fin n)` is equivalent to every
consistent `n`-ary formula belonging to some isolated complete `n`-type. -/
theorem dense_isolated_iff_forall_consistent_formula (n : ℕ) :
    Dense {p : T.CompleteType (Fin n) | IsIsolatedCompleteType T p} ↔
      ∀ θ : L.Formula (Fin n), IsConsistentFormula T θ →
        ∃ p : T.CompleteType (Fin n), IsIsolatedCompleteType T p ∧
          Formula.equivSentence θ ∈ p := by
  constructor
  · intro hDense θ hCons
    have hNonempty : (T.typesWith (Formula.equivSentence θ)).Nonempty :=
      (isConsistentFormula_iff_typesWith_nonempty θ).1 hCons
    have hOpen : IsOpen (T.typesWith (Formula.equivSentence θ)) :=
      CompleteType.isOpen_typesWith _
    obtain ⟨p, hpU, hpIso⟩ := hDense.inter_open_nonempty _ hOpen hNonempty
    exact ⟨p, hpIso, hpU⟩
  · intro hForall
    rw [CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
    rintro U ⟨φ, rfl⟩ hU
    have hCons : IsConsistentFormula T (Formula.equivSentence.symm φ) := by
      rw [isConsistentFormula_iff_typesWith_nonempty, Equiv.apply_symm_apply]
      exact hU
    obtain ⟨p, hpIso, hpMem⟩ := hForall (Formula.equivSentence.symm φ) hCons
    rw [Equiv.apply_symm_apply] at hpMem
    exact ⟨p, hpMem, hpIso⟩

/-- **Vaught's Prime Model Existence Theorem (1961)**: a complete theory `T` in a countable
language `L` admits a countable atomic model (in any target universe `w`) if and only if isolated
types are dense in `CompleteType T (Fin n)` for every `n : ℕ`. -/
theorem exists_countable_atomicModel_iff_dense_isolated [Countable L.Symbols] (hT : T.IsComplete) :
    (∃ M : Theory.ModelType.{u, v, w} T, Countable M ∧ IsAtomicModel T M) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) | IsIsolatedCompleteType T p} := by
  constructor
  · rintro ⟨M, _, hAt⟩ n
    rw [dense_isolated_iff_forall_consistent_formula]
    intro θ hCons
    obtain ⟨N, b, hb⟩ := (isConsistentFormula_iff_exists_model θ).1 hCons
    have hEx_N : N ⊨ θ.exClosure :=
      (CraigInterpolation.realize_exClosure_iff θ).2 ⟨b, hb⟩
    have hEx_M : M ⊨ θ.exClosure :=
      (elementarilyEquivalent_iff.1 (hT.models_elementarily_equivalent N M) _).1 hEx_N
    obtain ⟨a', ha'⟩ := (CraigInterpolation.realize_exClosure_iff θ).1 hEx_M
    exact ⟨T.typeOf a', hAt n a', Theory.CompleteType.formula_mem_typeOf.2 ha'⟩
  · intro hDense
    let nonIsoType : (n : ℕ) → Set (L.Formula (Fin n)) := fun n =>
      {φ | ∃ (θ : L.Formula (Fin n)) (q : T.CompleteType (Fin n)),
        IsolatesType T θ (completeTypeFormulaSet q) ∧ φ = θ.not}
    have hNotIso : ∀ n : ℕ, ¬ IsIsolatedType T (nonIsoType n) := by
      rintro n ⟨ψ, hψ_cons, hψ_imp⟩
      obtain ⟨q, ⟨θ, hθ_iso⟩, hψ_q⟩ :=
        (dense_isolated_iff_forall_consistent_formula n).1 (hDense n) ψ hψ_cons
      have hθ_not_mem : θ.not ∈ nonIsoType n := ⟨θ, q, hθ_iso, rfl⟩
      have himp : T ⊨ᵇ ψ.imp θ.not := hψ_imp θ.not hθ_not_mem
      have himp_sent : (L.lhomWithConstants (Fin n)).onTheory T ⊨ᵇ
          (Formula.equivSentence ψ).imp (Formula.equivSentence θ).not := by
        have h1 := (Theory.models_formula_iff_onTheory_models_equivSentence).1 himp
        exact h1
      have hq_imp : (Formula.equivSentence ψ).imp (Formula.equivSentence θ).not ∈ q :=
        q.mem_of_models himp_sent
      have hq_θ : Formula.equivSentence θ ∈ q := hθ_iso.mem_completeType
      obtain ⟨M⟩ := q.isMaximal.1
      have h1 : M ⊨ (Formula.equivSentence ψ).imp (Formula.equivSentence θ).not :=
        Theory.realize_sentence_of_mem (q : L[[Fin n]].Theory) hq_imp
      have h2 : M ⊨ Formula.equivSentence ψ :=
        Theory.realize_sentence_of_mem (q : L[[Fin n]].Theory) hψ_q
      have h3 : M ⊨ Formula.equivSentence θ :=
        Theory.realize_sentence_of_mem (q : L[[Fin n]].Theory) hq_θ
      exact (Sentence.realize_not M).1 (((Sentence.realize_imp M).1 h1) h2) h3
    obtain ⟨M, hCountM, hOmit⟩ :=
      exists_countable_model_omitting_types.{u, v, w} hT.1
        (fun n => ⟨n, nonIsoType n⟩) hNotIso
    refine ⟨M, hCountM, fun n a => ?_⟩
    have hnot_real : ¬ RealizesType M (nonIsoType n) a := hOmit n a
    simp only [RealizesType, not_forall] at hnot_real
    obtain ⟨φ, ⟨θ, q, hθ_iso, rfl⟩, hnot_nθ⟩ := hnot_real
    rw [Formula.realize_not, not_not] at hnot_nθ
    rw [hθ_iso.typeOf_eq_of_realize hnot_nθ]
    exact ⟨θ, hθ_iso⟩

/-- **Vaught's Prime Model Existence Theorem (1961)**: a complete theory `T` in a countable
language `L` admits a prime model (in any target universe `w`) if and only if isolated types are
dense in `CompleteType T (Fin n)` for every `n : ℕ`. -/
theorem exists_primeModel_iff_dense_isolated [Countable L.Symbols] (hT : T.IsComplete) :
    (∃ M : Theory.ModelType.{u, v, w} T, IsPrimeModel T M) ↔
      ∀ n : ℕ, Dense {p : T.CompleteType (Fin n) | IsIsolatedCompleteType T p} := by
  rw [← exists_countable_atomicModel_iff_dense_isolated.{u, v, w} hT]
  refine exists_congr fun M => ?_
  exact isPrimeModel_iff_countable_and_isAtomicModel hT

end VaughtCharacterization

end TruthMines.Core.ModelTheory.OmittingTypes
