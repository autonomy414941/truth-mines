/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UniformBombieriLangBarriers.GeneralTypeObstructions
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Computability.Ackermann
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Quantitative `Lang → Uniform` Reduction, Unconditional `N ≤ 1` Settlement, and `𝔸¹`-Curve Sharpness for `UniformBombieriLang`

Pure-kernel Lean 4 analysis of `UniformPoints.PointBounds` (`Uniformly`, `Uniform`, `Lang`,
`Count`, and top-level `Statement`) from Levent Alpöge's `UniformBombieriLang.lean`
(December 7, 2026 41-file statement release):

1. **Quantitative `Lang → Uniform (B^2)` Reduction and Ackermann Level-22 Collapse
   (`langPred_implies_uniformPred_sq`, `ack_twenty_two_sq_le_ack_twenty_three`,
   `lang_level_twenty_two_implies_uniform`)**:
   - Any witness `Dominates e X` forces the vanishing ideal of `X` to be realized in a field `L`,
     so whenever `Lang` covers `points K X` by at most `B` proper subvarieties each cut out in
     weight `B`, multiplying one non-identically-vanishing defining equation per component produces
     a single hypersurface of total degree `≤ B ^ 2` vanishing on `points K X` without vanishing
     on `X`.
   - Proves `(ack 22 (σ + 1)) ^ 2 ≤ ack 23 (σ + 1)` for all `σ : ℕ`, so `Lang` at Ackermann level
     `22` unconditionally implies Alpöge's `Uniform` at Ackermann level `23`.
2. **Complete Unconditional Settlement of `Uniform`, `Lang`, and `Count` in Dimensions `N = 0` and
   `N = 1` (`uniform_lang_count_dim_zero`, `uniform_lang_count_dim_one`,
   `uniformBombieriLang_settled_le_dim_one`)**:
   - At `N = 0`, every subset `X ⊆ (Fin 0 → k)` is finite (`encard ≤ 1 ≤ ack 23 (σ + 1)`),
     settling `Uniform`, `Lang`, and `Count` unconditionally over every field `k`.
   - At `N = 1` (`𝔸¹_k`), combines degree-`≤ σ` root counting on proper closed subsets
     (`X ≠ Set.univ`) with the all-characteristic Lüroth and differential-form obstructions
     (`not_dominates_univ_fin_one`, `not_generalType_ratFunc`) on `X = Set.univ` to settle all
     three conjuncts `Uniform`, `Lang`, and `Count` unconditionally on the affine line.
3. **`𝔸¹`-Curve Sharpness and General-Type Premise Necessity in Arbitrary Dimension `N`
   (`a1_curve_count_dichotomy`)**:
   - For any characteristic-`0` field `k`, subfield `K ⊆ k`, and variety `X ⊆ 𝔸^N_k` containing a
     non-constant polynomial curve `γ : Fin N → K[X]`, `CountPred B (K : Set k) X` holds
     unconditionally (via `not_generalType_adjoin_polynomial_curve` refuting its general-type
     premise), while `(points (K : Set k) X).Infinite` (`(points (K : Set k) X).encard = ⊤ > B`
     for every `B : ℕ`), proving that the general-type hypothesis in `Count` is indispensable in
     every dimension `N ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.UniformBombieriLangBarriers

open MvPolynomial IntermediateField Set

/-! ## 1. Verbatim `UniformPoints.PointBounds` predicates from `UniformBombieriLang.lean` -/

/-- Parameterized counterpart of `UniformPoints.PointBounds.Uniformly` at an arbitrary bound
function `F : ℕ → ℕ`. -/
def UniformlyWith (F : ℕ → ℕ)
    (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
    ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (F σ) (K : Set k) X

/-- Alpöge's `UniformPoints.PointBounds.Uniformly` (`UniformBombieriLang.lean` line 79). -/
def Uniformly
    (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
    ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

/-- Pointwise inner predicate of `Uniform`. -/
def UniformPred {k : Type} [Field k] {N : ℕ} (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  (∃ e, Dominates e X) →
    ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

/-- Pointwise inner predicate of `Lang`. -/
def LangPred {k : Type} [Field k] {N : ℕ} (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
    ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

/-- Pointwise inner predicate of `Count`. -/
def CountPred {k : Type} [Field k] {N : ℕ} (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
    (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) →
      GeneralType k (adjoin k (range ξ))) →
    (points K X).encard ≤ B

/-- Alpöge's `UniformPoints.PointBounds.Uniform` (`UniformBombieriLang.lean` line 83). -/
def Uniform : Prop :=
  Uniformly fun B K X =>
    (∃ e, Dominates e X) →
      ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

/-- Alpöge's `UniformPoints.PointBounds.Lang` (`UniformBombieriLang.lean` line 85). -/
def Lang : Prop :=
  Uniformly fun B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

/-- Alpöge's `UniformPoints.PointBounds.Count` (`UniformBombieriLang.lean` line 87). -/
def Count : Prop :=
  Uniformly fun {k _ N} B K X =>
    (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
      (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) →
        GeneralType k (adjoin k (range ξ))) →
      (points K X).encard ≤ B

/-- Alpöge's top-level `UniformBombieriLang.Statement` (`UniformBombieriLang.lean` line 93). -/
def UniformBombieriLangStatement : Prop :=
  Uniform ∧ Lang ∧ Count

/-! ## 2. Quantitative `Lang → Uniform (B^2)` reduction and Ackermann level-22 collapse -/

theorem uniformPred_mono {k : Type} [Field k] {N B₁ B₂ : ℕ} {K : Set k} {X : Set (Fin N → k)}
    (hB : B₁ ≤ B₂) (h : UniformPred B₁ K X) : UniformPred B₂ K X := by
  intro hdom
  obtain ⟨P, hdeg, hnz, hvan⟩ := h hdom
  exact ⟨P, le_trans hdeg hB, hnz, hvan⟩

private theorem totalDegree_finset_prod_le {R σ : Type*} [CommSemiring R] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- **Pointwise Quantitative `Lang → Uniform (B^2)` Reduction**:
for every field `k`, ambient dimension `N`, bound `B`, subset `K ⊆ k`, and variety
`X : Set (Fin N → k)`, `LangPred B K X → UniformPred (B ^ 2) K X`. -/
theorem langPred_implies_uniformPred_sq {k : Type} [Field k] {N B : ℕ} {K : Set k}
    {X : Set (Fin N → k)} (hL : LangPred B K X) : UniformPred (B ^ 2) K X := by
  classical
  rintro ⟨e₀, hDom⟩
  obtain ⟨𝒵, hcard, hcov, hZ⟩ := hL
  rcases hDom with ⟨L, hFieldL, hAlgL, ξ, a, b, W, hξ, hdom_rest⟩
  let _ : Field L := hFieldL
  let _ : Algebra k L := hAlgL
  have hDom' : Dominates e₀ X := ⟨L, hFieldL, hAlgL, ξ, a, b, W, hξ, hdom_rest⟩
  have hex_poly : ∀ Z : 𝒵, ∃ P : MvPolynomial (Fin N) k,
      P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ x ∈ Z.1, eval x P = 0 := by
    intro ⟨Z, hZ_mem⟩
    obtain ⟨⟨⟨T_cl, hZ_cl⟩, _, _⟩, ⟨T_wt, hT_deg, hZ_wt⟩, hZ_ndom⟩ := hZ Z hZ_mem
    have hZ_sub : Z ⊆ X := by
      intro x hx
      rw [hZ_cl] at hx
      exact hx.1
    have hZ_ne : Z ≠ X := by
      intro heq
      rw [heq] at hZ_ndom
      exact hZ_ndom e₀ hDom'
    have hex_diff : ∃ x₀ ∈ X, x₀ ∉ Z := by
      by_contra hall
      push Not at hall
      exact hZ_ne (Set.Subset.antisymm hZ_sub hall)
    obtain ⟨x₀, hx₀X, hx₀Z⟩ := hex_diff
    rw [hZ_wt] at hx₀Z
    change ¬ (∀ A ∈ T_wt, eval x₀ A = 0) at hx₀Z
    push Not at hx₀Z
    obtain ⟨P, hPT, hPx₀⟩ := hx₀Z
    refine ⟨P, hT_deg P hPT, ?_, ?_⟩
    · intro haeval0
      exact hPx₀ ((hξ P).mp haeval0 x₀ hx₀X)
    · intro x hx
      change x ∈ Z at hx
      rw [hZ_wt] at hx
      exact hx P hPT
  choose P_of hP_deg hP_aeval hP_van using hex_poly
  have hfin : 𝒵.Finite := Set.finite_of_encard_le_coe hcard
  let s : Finset (Set (Fin N → k)) := hfin.toFinset
  have hs_card : s.card ≤ B := by
    have henc : 𝒵.encard = (s.card : ℕ∞) := hfin.encard_eq_coe_toFinset_card
    rw [henc] at hcard
    exact Nat.cast_le.mp hcard
  let Q : Set (Fin N → k) → MvPolynomial (Fin N) k := fun Z =>
    if h : Z ∈ 𝒵 then P_of ⟨Z, h⟩ else 1
  let P_prod : MvPolynomial (Fin N) k := ∏ Z ∈ s, Q Z
  refine ⟨P_prod, ?_, ?_, ?_⟩
  · calc P_prod.totalDegree
        ≤ ∑ Z ∈ s, (Q Z).totalDegree := totalDegree_finset_prod_le s Q
      _ ≤ ∑ _Z ∈ s, B := by
          refine Finset.sum_le_sum fun Z hZs => ?_
          have hZ_mem : Z ∈ 𝒵 := hfin.mem_toFinset.mp hZs
          simpa [Q, hZ_mem] using hP_deg ⟨Z, hZ_mem⟩
      _ = s.card * B := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ B * B := Nat.mul_le_mul_right B hs_card
      _ = B ^ 2 := (sq B).symm
  · have haeval_nz : aeval ξ P_prod ≠ 0 := by
      dsimp [P_prod]
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun Z hZs => ?_
      have hZ_mem : Z ∈ 𝒵 := hfin.mem_toFinset.mp hZs
      simpa [Q, hZ_mem] using hP_aeval ⟨Z, hZ_mem⟩
    by_contra hall0
    push Not at hall0
    exact haeval_nz ((hξ P_prod).mpr hall0)
  · intro x hx
    obtain ⟨Z₀, hZ₀_mem, hxZ₀⟩ := Set.mem_sUnion.mp (hcov hx)
    have hZ₀s : Z₀ ∈ s := hfin.mem_toFinset.mpr hZ₀_mem
    dsimp [P_prod]
    rw [map_prod]
    refine Finset.prod_eq_zero hZ₀s ?_
    simpa [Q, hZ₀_mem] using hP_van ⟨Z₀, hZ₀_mem⟩ x hxZ₀

/-- Global quantitative reduction: `UniformlyWith B LangPred` implies
`UniformlyWith (fun σ => B σ ^ 2) UniformPred`. -/
theorem langWith_implies_uniformWith_sq (B : ℕ → ℕ)
    (hL : UniformlyWith B LangPred) : UniformlyWith (fun σ => B σ ^ 2) UniformPred := by
  intro k _ _ _ σ N hNσ t ht K hK X hX
  exact langPred_implies_uniformPred_sq (hL k σ N hNσ t ht K hK X hX)

private theorem ack_le_ack_succ_left (m : ℕ) : ∀ n : ℕ, ack m n ≤ ack (m + 1) n
  | 0 => by
      rw [ack_succ_zero]
      exact ack_mono_right m (Nat.zero_le 1)
  | n + 1 => by
      rw [ack_succ_succ]
      apply ack_mono_right m
      have hlt := add_lt_ack (m + 1) n
      omega

private theorem ack_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (n : ℕ) : ack m₁ n ≤ ack m₂ n := by
  induction hm with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (ack_le_ack_succ_left m n)

private theorem sq_le_ack_three (M : ℕ) : M ^ 2 ≤ ack 3 M := by
  rw [ack_three]
  have haux : ∀ m : ℕ, m ^ 2 + 3 ≤ 2 ^ (m + 3) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        cases m with
        | zero => decide
        | succ m =>
            rw [Nat.pow_succ 2 (m + 1 + 3)]
            nlinarith
  have h := haux M
  omega

/-- For every `σ : ℕ`, `(ack 22 (σ + 1)) ^ 2 ≤ ack 23 (σ + 1)`. -/
theorem ack_twenty_two_sq_le_ack_twenty_three (σ : ℕ) :
    (ack 22 (σ + 1)) ^ 2 ≤ ack 23 (σ + 1) := by
  have hM_le_R : ack 22 (σ + 1) ≤ ack 23 σ := by
    cases σ with
    | zero => exact (ack_succ_zero 22).symm.le
    | succ k =>
        rw [show ack 23 (k + 1) = ack 22 (ack 23 k) from ack_succ_succ 22 k]
        apply ack_mono_right 22
        have hlt := add_lt_ack 23 k
        omega
  calc (ack 22 (σ + 1)) ^ 2
      ≤ ack 3 (ack 22 (σ + 1)) := sq_le_ack_three _
    _ ≤ ack 22 (ack 22 (σ + 1)) := ack_mono_left (by decide : 3 ≤ 22) _
    _ ≤ ack 22 (ack 23 σ) := ack_mono_right 22 hM_le_R
    _ = ack 23 (σ + 1) := (ack_succ_succ 22 σ).symm

/-- **Ackermann Level-22 Collapse (`Lang₂₂ → Uniform`)**:
if `Lang` holds one Ackermann level lower (`ack 22 (σ + 1)`), then Alpöge's `Uniform` at level
`ack 23 (σ + 1)` follows unconditionally. -/
theorem lang_level_twenty_two_implies_uniform
    (hL : UniformlyWith (fun σ => ack 22 (σ + 1)) LangPred) : Uniform := by
  intro k _ _ _ σ N hNσ t ht K hK X hX
  exact uniformPred_mono (ack_twenty_two_sq_le_ack_twenty_three σ)
    (langPred_implies_uniformPred_sq (hL k σ N hNσ t ht K hK X hX))

/-! ## 3. Complete unconditional settlement of `Uniform`, `Lang`, and `Count` for `N = 0` and `N = 1` -/

/-- **Unconditional Ambient-Dimension `N = 0` Theorem**:
over **every** field `k`, all three conjuncts `UniformPred`, `LangPred`, and `CountPred` hold at
`B = ack 23 (σ + 1)` for every `σ : ℕ`, `K : Set k`, and `X : Set (Fin 0 → k)`. -/
theorem uniform_lang_count_dim_zero (k : Type) [Field k] (σ : ℕ) (K : Set k)
    (X : Set (Fin 0 → k)) :
    UniformPred (ack 23 (σ + 1)) K X ∧
    LangPred (ack 23 (σ + 1)) K X ∧
    CountPred (ack 23 (σ + 1)) K X := by
  let x₀ : Fin 0 → k := Fin.elim0
  have huniv : (Set.univ : Set (Fin 0 → k)) = {x₀} := by
    ext x
    simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    ext i
    exact i.elim0
  have hX_fin : X.Finite := (Set.finite_singleton x₀).subset (by rw [← huniv]; exact Set.subset_univ X)
  have h1_le_ack : 1 ≤ ack 23 (σ + 1) := by
    have := add_lt_ack 23 (σ + 1)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨e, hdom⟩
    exact False.elim (not_dominates_of_finite hX_fin e hdom)
  · by_cases hpts : (points K X).Nonempty
    · obtain ⟨y, hy⟩ := hpts
      have hy_eq : y = x₀ := by ext i; exact i.elim0
      subst hy_eq
      have hx₀X : x₀ ∈ X := hy.1
      have hX_eq : X = {x₀} :=
        Set.Subset.antisymm (by rw [← huniv]; exact Set.subset_univ X)
          (Set.singleton_subset_iff.mpr hx₀X)
      refine ⟨{{x₀}}, ?_, ?_, ?_⟩
      · rw [Set.encard_singleton]
        exact_mod_cast h1_le_ack
      · intro x hx
        have hx_eq : x = x₀ := by ext i; exact i.elim0
        subst hx_eq
        simp
      · intro Z hZ
        rw [Set.mem_singleton_iff] at hZ
        subst hZ
        refine ⟨⟨?_, ⟨x₀, rfl⟩, ?_⟩, ?_, fun e => not_dominates_singleton x₀ e⟩
        · refine ⟨∅, ?_⟩
          rw [hX_eq]
          simp
        · intro A B hAB
          have h0 : eval x₀ A * eval x₀ B = 0 := by
            simpa [map_mul] using hAB x₀ (Set.mem_singleton x₀)
          rcases mul_eq_zero.mp h0 with hA | hB
          · left; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hA
          · right; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hB
        · refine ⟨∅, fun _ h => False.elim h, ?_⟩
          rw [← huniv]
          simp
    · rw [Set.not_nonempty_iff_eq_empty] at hpts
      refine ⟨∅, by simp, by simp [hpts], fun _ h => False.elim h⟩
  · intro _
    have hsub : points K X ⊆ {x₀} := by
      intro x _
      rw [Set.mem_singleton_iff]
      ext i; exact i.elim0
    calc (points K X).encard
        ≤ ({x₀} : Set (Fin 0 → k)).encard := Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton x₀
      _ ≤ (ack 23 (σ + 1) : ℕ∞) := by exact_mod_cast h1_le_ack

/-- Bridge isomorphism `MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k` preserving degree and evaluation. -/
private noncomputable def mvPolyFinOneEquiv (k : Type*) [Field k] :
    MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
  MvPolynomial.uniqueAlgEquiv k (Fin 1)

private theorem mvPolyFinOneEquiv_eval {k : Type*} [Field k] (A : MvPolynomial (Fin 1) k)
    (x : Fin 1 → k) :
    (mvPolyFinOneEquiv k A).eval (x 0) = MvPolynomial.eval x A := by
  induction A using MvPolynomial.induction_on with
  | C c => simp [mvPolyFinOneEquiv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [Fin.eq_zero i, map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_X]
      congr 1
      simp [mvPolyFinOneEquiv]

private theorem mvPolyFinOneEquiv_natDegree_le {k : Type*} [Field k]
    (A : MvPolynomial (Fin 1) k) :
    (mvPolyFinOneEquiv k A).natDegree ≤ A.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  have h : A = ∑ d ∈ A.support, MvPolynomial.monomial d (A.coeff d) := A.as_sum
  have hmap : mvPolyFinOneEquiv k A =
      ∑ d ∈ A.support, Polynomial.C (A.coeff d) * Polynomial.X ^ (d 0) := by
    conv_lhs => rw [h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    let c : k := A.coeff d
    let n : ℕ := d 0
    have hd_eq : d = Finsupp.single 0 n :=
      Finsupp.ext fun i => by rw [Fin.eq_zero i]; simp [n]
    have hmono : MvPolynomial.monomial d c =
        MvPolynomial.C c *
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ n := by
      rw [hd_eq]
      exact (MvPolynomial.C_mul_X_pow_eq_monomial (R := k) (s := (0 : Fin 1))).symm
    change mvPolyFinOneEquiv k (MvPolynomial.monomial d c) =
      Polynomial.C c * Polynomial.X ^ n
    rw [hmono, map_mul, map_pow]
    simp [mvPolyFinOneEquiv]
  rw [hmap]
  refine le_trans (Polynomial.natDegree_sum_le A.support _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
  refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (A.coeff d) (d 0)) ?_
  have hd_sum : d 0 ≤ d.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp
  exact le_trans hd_sum (Finset.le_sup (f := fun s : Fin 1 →₀ ℕ => s.sum fun _ e => e) hd)

/-- **Unconditional Ambient-Dimension `N = 1` Theorem (Affine Line `𝔸¹_k`)**:
over **every** infinite field `k` (arbitrary characteristic), all three conjuncts `UniformPred`,
`LangPred`, and `CountPred` hold unconditionally at `B = ack 23 (σ + 1)` for every `σ : ℕ`,
`K : Set k`, and `X : Set (Fin 1 → k)` satisfying `CutOutInWeight σ X`. -/
theorem uniform_lang_count_dim_one (k : Type) [Field k] [Infinite k] (σ : ℕ) (K : Set k)
    (X : Set (Fin 1 → k)) (hX : CutOutInWeight σ X) :
    UniformPred (ack 23 (σ + 1)) K X ∧
    LangPred (ack 23 (σ + 1)) K X ∧
    CountPred (ack 23 (σ + 1)) K X := by
  classical
  have h1_le_ack : 1 ≤ ack 23 (σ + 1) := by
    have := add_lt_ack 23 (σ + 1)
    omega
  have hσ_le_ack : σ ≤ ack 23 (σ + 1) := by
    have := add_lt_ack 23 (σ + 1)
    omega
  by_cases huniv : X = Set.univ
  · subst huniv
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨e, hdom⟩
      exact False.elim (not_dominates_univ_fin_one e hdom)
    · refine ⟨{Set.univ}, ?_, ?_, ?_⟩
      · rw [Set.encard_singleton]
        exact_mod_cast h1_le_ack
      · intro x _; simp
      · intro Z hZ
        rw [Set.mem_singleton_iff] at hZ
        subst hZ
        refine ⟨⟨⟨∅, by simp⟩, ⟨fun _ => 0, trivial⟩, ?_⟩,
          ⟨∅, fun _ h => False.elim h, by simp⟩,
          fun e => not_dominates_univ_fin_one e⟩
        intro A B hAB
        have hpAB : mvPolyFinOneEquiv k (A * B) = 0 := by
          apply polynomial_eq_zero_of_forall_eval_zero
          intro c
          rw [mvPolyFinOneEquiv_eval (A * B) (fun _ => c)]
          exact hAB (fun _ => c) trivial
        rw [map_mul] at hpAB
        rcases mul_eq_zero.mp hpAB with hpA | hpB
        · left
          intro x _
          rw [← mvPolyFinOneEquiv_eval A x, hpA, Polynomial.eval_zero]
        · right
          intro x _
          rw [← mvPolyFinOneEquiv_eval B x, hpB, Polynomial.eval_zero]
    · intro hgt
      let ξ : Fin 1 → RatFunc k := fun _ => RatFunc.X
      have hvan : ∀ P : MvPolynomial (Fin 1) k,
          (∀ x ∈ (Set.univ : Set (Fin 1 → k)), eval x P = 0) → aeval ξ P = 0 := by
        intro P hP
        have hp0 : mvPolyFinOneEquiv k P = 0 := by
          apply polynomial_eq_zero_of_forall_eval_zero
          intro c
          rw [mvPolyFinOneEquiv_eval P (fun _ => c)]
          exact hP (fun _ => c) trivial
        have hP0 : P = 0 := (mvPolyFinOneEquiv k).injective (by simpa using hp0)
        simp [hP0]
      have hgt_X := hgt (RatFunc k) ξ hvan
      have hrange : Set.range ξ = ({RatFunc.X} : Set (RatFunc k)) := by
        ext r
        simp [ξ]
      rw [hrange] at hgt_X
      have htop : IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k)) = ⊤ :=
        RatFunc.adjoin_X
      let e_top : IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k)) ≃ₐ[k] RatFunc k :=
        (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
      exact False.elim (not_generalType_ratFunc k (generalType_of_algEquiv e_top hgt_X))
  · obtain ⟨T, hT_deg, hX_eq⟩ := hX
    have hex_out : ∃ x₁ : Fin 1 → k, x₁ ∉ X := by
      by_contra hall
      push Not at hall
      exact huniv (Set.eq_univ_of_forall hall)
    obtain ⟨x₁, hx₁⟩ := hex_out
    have hx₁' : ¬ (∀ A ∈ T, eval x₁ A = 0) := by
      intro hall
      apply hx₁
      rw [hX_eq]
      exact hall
    push Not at hx₁'
    obtain ⟨A₀, hA₀T, hA₀_nz⟩ := hx₁'
    let p₀ : Polynomial k := mvPolyFinOneEquiv k A₀
    have hp₀_nz : p₀ ≠ 0 := by
      intro h0
      apply hA₀_nz
      rw [← mvPolyFinOneEquiv_eval A₀ x₁]
      change p₀.eval (x₁ 0) = 0
      simp [h0]
    have hp₀_deg : p₀.natDegree ≤ σ :=
      le_trans (mvPolyFinOneEquiv_natDegree_le A₀) (hT_deg A₀ hA₀T)
    let R_fin : Finset (Fin 1 → k) :=
      p₀.roots.toFinset.image (fun c : k => (fun _ : Fin 1 => c))
    have hX_sub_R : X ⊆ (R_fin : Set (Fin 1 → k)) := by
      intro x hx
      have hxA₀ : eval x A₀ = 0 := by
        rw [hX_eq] at hx
        exact hx A₀ hA₀T
      have hroot : x 0 ∈ p₀.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₀_nz]
        change (mvPolyFinOneEquiv k A₀).eval (x 0) = 0
        rw [mvPolyFinOneEquiv_eval]
        exact hxA₀
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨x 0, hroot, ?_⟩
      ext i; rw [Fin.eq_zero i]
    have hR_card : R_fin.card ≤ σ := by
      calc R_fin.card
          ≤ p₀.roots.toFinset.card := Finset.card_image_le
        _ ≤ p₀.roots.card := Multiset.toFinset_card_le _
        _ ≤ p₀.natDegree := Polynomial.card_roots' p₀
        _ ≤ σ := hp₀_deg
    have hX_fin : X.Finite := R_fin.finite_toSet.subset hX_sub_R
    have hX_encard : X.encard ≤ (σ : ℕ∞) := by
      calc X.encard
          ≤ (R_fin : Set (Fin 1 → k)).encard := Set.encard_le_encard hX_sub_R
        _ = (R_fin.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard R_fin
        _ ≤ (σ : ℕ∞) := by exact_mod_cast hR_card
    have hpts_sub_X : points K X ⊆ X := fun _ hx => hx.1
    have hpts_encard : (points K X).encard ≤ (ack 23 (σ + 1) : ℕ∞) := by
      calc (points K X).encard
          ≤ X.encard := Set.encard_le_encard hpts_sub_X
        _ ≤ (σ : ℕ∞) := hX_encard
        _ ≤ (ack 23 (σ + 1) : ℕ∞) := by exact_mod_cast hσ_le_ack
    refine ⟨?_, ?_, fun _ => hpts_encard⟩
    · intro ⟨e, hdom⟩
      exact False.elim (not_dominates_of_finite hX_fin e hdom)
    · let 𝒵 : Set (Set (Fin 1 → k)) := (fun x => ({x} : Set (Fin 1 → k))) '' points K X
      refine ⟨𝒵, ?_, ?_, ?_⟩
      · calc 𝒵.encard
            ≤ (points K X).encard := Set.encard_image_le _ _
          _ ≤ (ack 23 (σ + 1) : ℕ∞) := hpts_encard
      · intro x hx
        exact Set.mem_sUnion.mpr ⟨{x}, ⟨x, hx, rfl⟩, Set.mem_singleton x⟩
      · rintro Z ⟨x, hx, rfl⟩
        have hxX : x ∈ X := hx.1
        let L_x : MvPolynomial (Fin 1) k := MvPolynomial.X 0 - MvPolynomial.C (x 0)
        have hL_deg : L_x.totalDegree ≤ 1 := by
          dsimp [L_x]
          refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
          simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
        have hL_zero_iff : ∀ y : Fin 1 → k, eval y L_x = 0 ↔ y = x := by
          intro y
          dsimp [L_x]
          simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
          constructor
          · intro hy
            ext i; rw [Fin.eq_zero i]; exact hy
          · rintro rfl; rfl
        refine ⟨⟨?_, ⟨x, rfl⟩, ?_⟩, ?_, fun e => not_dominates_singleton x e⟩
        · refine ⟨{L_x}, ?_⟩
          ext y
          constructor
          · intro hy
            rw [Set.mem_singleton_iff.mp hy]
            exact ⟨hxX, fun A hA => by
              rw [Set.mem_singleton_iff.mp hA]
              exact (hL_zero_iff x).mpr rfl⟩
          · intro hy
            rw [Set.mem_singleton_iff]
            exact (hL_zero_iff y).mp (hy.2 L_x (Set.mem_singleton L_x))
        · intro A B hAB
          have h0 : eval x A * eval x B = 0 := by
            simpa [map_mul] using hAB x (Set.mem_singleton x)
          rcases mul_eq_zero.mp h0 with hA | hB
          · left; intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hA
          · right; intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hB
        · refine ⟨{L_x}, ?_, ?_⟩
          · intro A hA
            rw [Set.mem_singleton_iff.mp hA]
            exact le_trans hL_deg h1_le_ack
          · ext y
            constructor
            · intro hy A hA
              rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hA]
              exact (hL_zero_iff x).mpr rfl
            · intro hy
              rw [Set.mem_singleton_iff]
              exact (hL_zero_iff y).mp (hy L_x (Set.mem_singleton L_x))

/-- Combined low-dimensional settlement: in Alpöge's exact `Uniformly` setting, all three
conjuncts `UniformPred`, `LangPred`, and `CountPred` hold unconditionally whenever `N ≤ 1`. -/
theorem uniformBombieriLang_settled_le_dim_one
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (_hNσ : N ≤ σ) (hN1 : N ≤ 1)
    (t : Set k) (_ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (adjoin ℚ t) k) (_hK : Module.rank (adjoin ℚ t) K ≤ σ)
    (X : Set (Fin N → k)) (hX : CutOutInWeight σ X) :
    UniformPred (ack 23 (σ + 1)) (K : Set k) X ∧
    LangPred (ack 23 (σ + 1)) (K : Set k) X ∧
    CountPred (ack 23 (σ + 1)) (K : Set k) X := by
  interval_cases N
  · exact uniform_lang_count_dim_zero k σ (K : Set k) X
  · exact uniform_lang_count_dim_one k σ (K : Set k) X hX

/-! ## 4. `𝔸¹`-curve sharpness and necessity of the general-type premise in `Count` -/

/-- **`𝔸¹`-Curve Sharpness & General-Type Premise Necessity in Arbitrary Dimension `N`**:
for any characteristic-`0` field `k`, subfield `K : Subfield k`, bound `B : ℕ`, variety
`X : Set (Fin N → k)`, and non-constant polynomial curve `γ : Fin N → Polynomial K`
(`∃ i, 0 < (γ i).natDegree`) whose `k`-points lie inside `X`
(`∀ t : k, (fun i => ((γ i).map (algebraMap K k)).eval t) ∈ X`):
1. `CountPred B (K : Set k) X` holds **unconditionally** (because `not_generalType_adjoin_polynomial_curve`
   refutes its general-type premise on `L = RatFunc k`), while
2. `(points (K : Set k) X).Infinite` (hence `¬ (points (K : Set k) X).encard ≤ (B : ℕ∞)`),
   certifying that `Count` would be false in every dimension `N ≥ 1` without its general-type
   hypothesis. -/
theorem a1_curve_count_dichotomy {k : Type} [Field k] [CharZero k] {N : ℕ}
    (B : ℕ) (K : Subfield k) (X : Set (Fin N → k))
    (γ : Fin N → Polynomial K) (hγ_nc : ∃ i : Fin N, 0 < (γ i).natDegree)
    (hγ_in : ∀ t : k, (fun i => ((γ i).map (algebraMap K k)).eval t) ∈ X) :
    CountPred B (K : Set k) X ∧
    (points (K : Set k) X).Infinite ∧
    ¬ (points (K : Set k) X).encard ≤ (B : ℕ∞) := by
  classical
  let γk : Fin N → Polynomial k := fun i => (γ i).map (algebraMap K k)
  obtain ⟨i₀, hi₀⟩ := hγ_nc
  have hγk_nc : ∃ i : Fin N, 0 < (γk i).natDegree := by
    refine ⟨i₀, ?_⟩
    dsimp [γk]
    rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap K k))]
  have hcount : CountPred B (K : Set k) X := by
    intro hgt
    obtain ⟨hvan, hngt⟩ := not_generalType_adjoin_polynomial_curve γk hγ_in hγk_nc
    exact False.elim (hngt (hgt (RatFunc k) _ hvan))
  have _ : CharZero K :=
    ⟨fun a b hab => Nat.cast_injective (R := k) (by
      have := congrArg (algebraMap K k) hab
      simpa using this)⟩
  have _ : Infinite K := inferInstance
  have hpts_inf : (points (K : Set k) X).Infinite := by
    let p : Polynomial K := γ i₀
    have hp_pos : 0 < p.natDegree := hi₀
    have hrange_inf : (Set.range fun t : K => p.eval t).Infinite := by
      intro hfin
      let S : Finset K := hfin.toFinset
      have huniv_fin : (Set.univ : Set K).Finite := by
        refine (S.biUnion (fun v : K => (p - Polynomial.C v).roots.toFinset)).finite_toSet.subset ?_
        intro t _
        rw [Finset.mem_coe, Finset.mem_biUnion]
        have hmemS : p.eval t ∈ S := hfin.mem_toFinset.mpr ⟨t, rfl⟩
        refine ⟨p.eval t, hmemS, ?_⟩
        have hne0 : p - Polynomial.C (p.eval t) ≠ 0 := by
          intro h0
          have hpeq : p = Polynomial.C (p.eval t) := sub_eq_zero.mp h0
          rw [hpeq, Polynomial.natDegree_C] at hp_pos
          omega
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]
        simp
      exact Set.infinite_univ huniv_fin
    have hinj_val : Function.Injective (algebraMap K k) := RingHom.injective (algebraMap K k)
    have himg_inf : ((algebraMap K k) '' Set.range (fun t : K => p.eval t)).Infinite :=
      hrange_inf.image hinj_val.injOn
    have hsub_proj :
        (algebraMap K k) '' Set.range (fun t : K => p.eval t) ⊆
          (fun x : Fin N → k => x i₀) '' points (K : Set k) X := by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      let x_t : Fin N → k := fun i => algebraMap K k ((γ i).eval t)
      refine ⟨x_t, ?_, rfl⟩
      refine ⟨?_, ?_⟩
      · have hx_eq : x_t = fun i => ((γ i).map (algebraMap K k)).eval (algebraMap K k t) := by
          ext i
          dsimp [x_t]
          rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
            Polynomial.coe_aeval_eq_eval]
        rw [hx_eq]
        exact hγ_in (algebraMap K k t)
      · intro i
        dsimp [x_t]
        exact ((γ i).eval t).2
    intro hpts_fin
    exact (himg_inf.mono hsub_proj) (hpts_fin.image _)
  refine ⟨hcount, hpts_inf, ?_⟩
  intro hle
  exact hpts_inf (Set.finite_of_encard_le_coe hle)

end TruthMines.UniformBombieriLangBarriers

