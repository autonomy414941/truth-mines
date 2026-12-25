module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from independent draws to the exact slice

As long as k² ≤ N, counting only bad words with distinct coordinates
and dividing by N^k costs at most a factor two in the failure bound.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset

variable {N k : ℕ} [NeZero N]

omit [NeZero N] in
private lemma falling_bound (hk : k ≤ N) :
    (2 * (N : ℝ) - (k : ℝ) ^ 2) * (N : ℝ) ^ k ≤
      2 * N * (N.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.le_of_succ_le hk
    have h' : (k : ℝ) ≤ N := by exact_mod_cast h
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, Nat.cast_succ, pow_succ (N : ℝ) k]
    have hmul := mul_le_mul_of_nonneg_right (ih h) (sub_nonneg.mpr h')
    linarith only [hmul, show (0 : ℝ) ≤ ((k : ℝ) ^ 3 + N) * (N : ℝ) ^ k by positivity]

private lemma slice_mass (hk : k ^ 2 ≤ N) :
    (N : ℝ) ^ k ≤ 2 * k.factorial * (N.choose k : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hk' : (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hk
  have hf := falling_bound ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans hk)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hf
  apply (mul_le_mul_iff_right₀ hn).mp
  have h := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 2 * N - (k : ℝ) ^ 2 by
    linarith) (show (0 : ℝ) ≤ (N : ℝ) ^ k by positivity)
  linarith

/-- Bad words in the product sample space. We impose distinctness inside
the event and use the full size N^k of the sample space for normalization. -/
noncomputable def distinctFailures (k : ℕ) (P : Finset (ZMod N) → Prop) :
    Finset (Fin k → ZMod N) := by
  classical
  exact univ.filter fun a => Function.Injective a ∧ ¬ P (univ.image a)

private lemma bad_orderings (P : Finset (ZMod N) → Prop)
    (S : Finset (Finset (ZMod N))) (hS : ∀ A ∈ S, A.card = k ∧ ¬ P A) :
    k.factorial * S.card ≤ (distinctFailures k P).card := by
  classical
  let enum (A : S) : Fin k ≃ ↥(A.val) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hS _ A.prop).1)).symm
  let word (A : S) (π : Equiv.Perm (Fin k)) (i : Fin k) : ZMod N := (enum A (π i)).val
  have hset (A : S) (π : Equiv.Perm (Fin k)) : univ.image (word A π) = A.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (enum A (π i)).prop
    · intro hx
      obtain ⟨i, hi⟩ := (π.trans (enum A)).surjective ⟨x, hx⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have hmem (A : S) (π : Equiv.Perm (Fin k)) : word A π ∈ distinctFailures k P := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, Subtype.val_injective.comp ((enum A).injective.comp π.injective), ?_⟩
    rw [hset]
    exact (hS _ A.prop).2
  let f (z : Equiv.Perm (Fin k) × S) : distinctFailures k P :=
    ⟨word z.2 z.1, hmem _ _⟩
  have hinj : Function.Injective f := by
    rintro ⟨π, A⟩ ⟨σ, B⟩ he
    have hw : word A π = word B σ := congrArg Subtype.val he
    have hab : A = B := Subtype.ext (by rw [← hset A π, hw, hset])
    subst B
    have hπ : π = σ := Equiv.ext fun i => (enum A).injective (Subtype.ext (congrFun hw i))
    rw [hπ]
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- A high probability estimate on words, conditional only at the end on
injectivity, controls the exact uniform distribution on subsets. -/
theorem exact_slice (P : Finset (ZMod N) → Prop) {h : ℝ} (hh : 0 < h) (hk : k ^ 2 ≤ N)
    (hbad : 2 * h * (distinctFailures k P).card ≤ (N : ℝ) ^ k) :
    let Ω := (univ : Finset (ZMod N)).powersetCard k
    open scoped Classical in
    1 - 1 / h ≤ ((Ω.filter P).card : ℝ) / Ω.card := by
  classical
  intro Ω
  have hc : Ω.card = N.choose k := by simp [Ω, ZMod.card]
  have hΩ : (0 : ℝ) < Ω.card := by
    rw [hc]
    exact_mod_cast Nat.choose_pos ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans hk)
  let S := Ω.filter fun A => ¬ P A
  have hb : (k.factorial : ℝ) * S.card ≤ (distinctFailures k P).card := by
    exact_mod_cast bad_orderings P S (fun A hA =>
      ⟨(mem_powersetCard.mp (mem_filter.mp hA).1).2, (mem_filter.mp hA).2⟩)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have hs : h * S.card ≤ (Ω.card : ℝ) := by
    have hu := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * h)).trans
      (hbad.trans (slice_mass hk))
    rw [hc]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (k.factorial : ℝ))).mp
    linarith only [hu]
  have ht : ((Ω.filter P).card : ℝ) + S.card = Ω.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := Ω) P)
  rw [le_div_iff₀ hΩ, sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith only [ht, (le_div_iff₀ hh).mpr (show (S.card : ℝ) * h ≤ Ω.card by
    rw [mul_comm]; exact hs)]

end TruthMines.Results.RandomTranslateCoverage
