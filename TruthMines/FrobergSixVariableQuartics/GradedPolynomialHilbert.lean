import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded Hilbert Functions, Macaulay Maps, and the Two-Step Koszul Fröberg Bound in Six Variables

This module develops the graded Hilbert-function framework on the six-variable polynomial ring
`MvPolynomial (Fin 6) K` over an arbitrary field `K` and establishes:

1. **Stars-and-bars dimension formula**: `Module.finrank K (HomogSpace K j) = (j + 5).choose 5`.
2. **Graded ideal decomposition via Macaulay multiplication maps**: for homogeneous forms
   `F : Fin r → MvPolynomial (Fin 6) K` of degree `4`, the degree-`j` piece of `Ideal.span (range F)`
   vanishes for `j < 4` and equals `LinearMap.range (macaulayMap F hF j hj)` for `j ≥ 4`.
3. **Upward surjectivity and downward injectivity propagation**: surjectivity at `q + 1` forces
   `quotientHilbertFunc F j = 0` for all `j ≥ q + 1`, while injectivity at `q` forces injectivity at
   all `4 ≤ j ≤ q` and across every generator prefix.
4. **Formal power-series identity and unconditional Fröberg lexicographic lower bound**: for all
   `r ≥ 7` and every field `K` of arbitrary characteristic `char(K) ≥ 0`, every `r`-tuple of
   homogeneous quartics satisfies `H_{S/I} ⪰_lex H^{Fr}_{6, 4, r}` via triangular injectivity of the
   two-step Koszul syzygy differential in degrees `j ≤ 10 < 12 = 3 · 4` (since `H^{Fr}_{6, 4, 7}`
   already vanishes at degree `11 < 12`).
-/

set_option autoImplicit false

namespace TruthMines.FrobergSixVariableQuartics

open MvPolynomial Module
open scoped BigOperators

/-! ## Computable Fröberg Power-Series Coefficients and Truncated Hilbert Function -/

/-- The `j`-th coefficient of `(1 - t^d)^r / (1 - t)^n` (`d ≥ 1, n ≥ 1`). -/
def frobergUntruncatedCoeff (n d r j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j / d + 1),
    (-1 : ℤ) ^ i * (Nat.choose r i : ℤ) * (Nat.choose (j - i * d + (n - 1)) (n - 1) : ℤ)

/-- Fröberg's predicted Hilbert function `[(1 - t^d)^r / (1 - t)^n]_+`: equals the `j`-th
coefficient of `(1 - t^d)^r / (1 - t)^n` while all coefficients up to degree `j` are strictly
positive, and `0` from the first non-positive coefficient onward. -/
def frobergPredictedHilbert (n d r j : ℕ) : ℕ :=
  if ∀ m ≤ j, 0 < frobergUntruncatedCoeff n d r m then
    (frobergUntruncatedCoeff n d r j).toNat
  else 0

theorem frobergPredictedHilbert_of_lt_four (r : ℕ) {j : ℕ} (hj : j < 4) :
    frobergPredictedHilbert 6 4 r j = Nat.choose (j + 5) 5 := by
  have hcoeff : ∀ m < 4, frobergUntruncatedCoeff 6 4 r m = (Nat.choose (m + 5) 5 : ℤ) := by
    intro m hm
    unfold frobergUntruncatedCoeff
    have hdiv : m / 4 = 0 := Nat.div_eq_of_lt hm
    rw [hdiv]
    simp
  unfold frobergPredictedHilbert
  have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m := by
    intro m hm
    rw [hcoeff m (by omega)]
    exact_mod_cast Nat.choose_pos (by omega)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall), hcoeff j hj]
  simp

private def checkNonposAtOrBefore11 : Bool :=
  (List.range' 7 119).all fun r =>
    (List.range 12).any fun m => decide (frobergUntruncatedCoeff 6 4 r m ≤ 0)

private theorem checkNonposAtOrBefore11_ok : checkNonposAtOrBefore11 = true := by decide

/-- For every `r ≥ 7` and every `j ≥ 11`, `frobergPredictedHilbert 6 4 r j = 0`. -/
theorem frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 {r j : ℕ}
    (hr : 7 ≤ r) (hj : 11 ≤ j) :
    frobergPredictedHilbert 6 4 r j = 0 := by
  unfold frobergPredictedHilbert
  split_ifs with hall
  · exfalso
    by_cases hbig : 126 ≤ r
    · have h4 := hall 4 (by omega)
      have hc4 : frobergUntruncatedCoeff 6 4 r 4 = 126 - (r : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : 4 / 4 = 1 := rfl
        have hc9 : Nat.choose 9 5 = 126 := by decide
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.choose_one_right, hc9]
        ring
      omega
    · have hmem : r ∈ List.range' 7 119 := by
        rw [List.mem_range']
        exact ⟨r - 7, by omega, by omega⟩
      have hany :
          ((List.range 12).any fun m => decide (frobergUntruncatedCoeff 6 4 r m ≤ 0)) = true :=
        (List.all_eq_true.mp checkNonposAtOrBefore11_ok) r hmem
      rw [List.any_eq_true] at hany
      rcases hany with ⟨m, hm_mem, hm_le⟩
      rw [List.mem_range] at hm_mem
      have hm_nonpos : frobergUntruncatedCoeff 6 4 r m ≤ 0 := of_decide_eq_true hm_le
      have hm_pos := hall m (by omega)
      omega
  · rfl

/-- Formal power-series verification in `PowerSeries ℤ`: `(1 - X^d)^r * ∑_{k ≥ 0} C(k+n-1, n-1) X^k`
has `j`-th coefficient `frobergUntruncatedCoeff n d r j` for all `d ≥ 1`. -/
theorem coeff_powerSeries_eq_frobergUntruncatedCoeff (n d r j : ℕ) (hd : 1 ≤ d) :
    PowerSeries.coeff j
      ((1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ r *
        PowerSeries.mk (fun k => (Nat.choose (k + (n - 1)) (n - 1) : ℤ))) =
      frobergUntruncatedCoeff n d r j := by
  have hbinom :
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ d) ^ r =
        ∑ i ∈ Finset.range (r + 1),
          PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            ((PowerSeries.X : PowerSeries ℤ) ^ (i * d)) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm d i]
    have hcast : ((Nat.choose r i : ℕ) : PowerSeries ℤ) = PowerSeries.C (Nat.choose r i : ℤ) := by
      simp
    have hsign : ((-1 : PowerSeries ℤ) ^ i) = PowerSeries.C ((-1 : ℤ) ^ i) := by
      simp [map_pow, map_neg, map_one]
    rw [hcast, hsign, map_mul]
    ring
  rw [hbinom, Finset.sum_mul, map_sum]
  have hterm : ∀ i : ℕ,
      PowerSeries.coeff j
        ((PowerSeries.C ((-1 : ℤ) ^ i * (Nat.choose r i : ℤ)) *
            ((PowerSeries.X : PowerSeries ℤ) ^ (i * d))) *
          PowerSeries.mk (fun k => (Nat.choose (k + (n - 1)) (n - 1) : ℤ))) =
        if i ≤ j / d then
          (-1 : ℤ) ^ i * (Nat.choose r i : ℤ) * (Nat.choose (j - i * d + (n - 1)) (n - 1) : ℤ)
        else 0 := by
    intro i
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hiff : i * d ≤ j ↔ i ≤ j / d := by
      rw [mul_comm, Nat.le_div_iff_mul_le (by omega), mul_comm]
    by_cases hij : i * d ≤ j
    · have hij' : i ≤ j / d := hiff.mp hij
      rw [ite_eq_left_of_eq_true _ _ (eq_true hij), ite_eq_left_of_eq_true _ _ (eq_true hij')]
      simp [mul_assoc]
    · have hij' : ¬ i ≤ j / d := fun h => hij (hiff.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hij), ite_eq_right_of_eq_false _ _ (eq_false hij')]
      simp
  simp_rw [hterm]
  unfold frobergUntruncatedCoeff
  by_cases hrj : j / d ≤ r
  · rw [← Finset.sum_filter]
    have hfilt : (Finset.range (r + 1)).filter (fun i => i ≤ j / d) = Finset.range (j / d + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  · have hleft :
        (∑ x ∈ Finset.range (r + 1),
          if x ≤ j / d then
            (-1 : ℤ) ^ x * (Nat.choose r x : ℤ) * (Nat.choose (j - x * d + (n - 1)) (n - 1) : ℤ)
          else 0) =
        ∑ x ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ x * (Nat.choose r x : ℤ) * (Nat.choose (j - x * d + (n - 1)) (n - 1) : ℤ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hxle : x ≤ j / d := by omega
      exact ite_eq_left_of_eq_true _ _ (eq_true hxle)
    rw [hleft]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun x hx hnx => ?_
    rw [Finset.mem_range] at hx hnx
    have hgt : r < x := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-! ## Finite Enumeration and Cardinality of Homogeneous Exponent Tuples -/

/-- Prepend embedding `(Fin m → ℕ) ↪ (Fin (m + 1) → ℕ)` with fixed head `a`. -/
def consNatEmb (m a : ℕ) : (Fin m → ℕ) ↪ (Fin (m + 1) → ℕ) where
  toFun t := Fin.cons (α := fun _ => ℕ) a t
  inj' t₁ t₂ h := by
    funext i
    have := congrFun h i.succ
    simpa using this

@[simp]
theorem consNatEmb_apply (m a : ℕ) (t : Fin m → ℕ) :
    consNatEmb m a t = Fin.cons (α := fun _ => ℕ) a t := rfl

/-- Set of multi-indices `(d : Fin m → ℕ)` summing to `j`, constructed recursively as a `Finset`. -/
def tupleSumFinset : (m j : ℕ) → Finset (Fin m → ℕ)
  | 0, 0 => {Fin.elim0}
  | 0, _ + 1 => ∅
  | m + 1, j =>
    (Finset.range (j + 1)).biUnion fun a =>
      (tupleSumFinset m (j - a)).map (consNatEmb m a)

theorem mem_tupleSumFinset {m j : ℕ} (v : Fin m → ℕ) :
    v ∈ tupleSumFinset m j ↔ ∑ i : Fin m, v i = j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp only [tupleSumFinset, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
        iff_true]
      funext i
      exact i.elim0
    | succ j =>
      simp [tupleSumFinset]
  | succ m ih =>
    simp only [tupleSumFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rw [ih] at ht
      rw [Fin.sum_univ_succ]
      simp only [consNatEmb_apply, Fin.cons_zero, Fin.cons_succ, ht]
      omega
    · intro hsum
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨v 0, by omega, fun i => v i.succ, ?_, ?_⟩
      · rw [ih]
        omega
      · funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro k
          simp

private theorem sum_range_choose_sub (m j : ℕ) :
    ∑ a ∈ Finset.range (j + 1), Nat.choose (j - a + m) m = Nat.choose (j + (m + 1)) (m + 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hshift :
        (∑ k ∈ Finset.range (j + 1), Nat.choose (j + 1 - (k + 1) + m) m) =
          ∑ k ∈ Finset.range (j + 1), Nat.choose (j - k + m) m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      omega
    rw [hshift, ih, add_comm]
    have h1 : j + 1 + m = j + m + 1 := by omega
    have h2 : j + (m + 1) = j + m + 1 := by omega
    have h3 : j + 1 + (m + 1) = (j + m + 1) + 1 := by omega
    rw [h1, h2, h3]
    exact Nat.choose_succ_succ (j + m + 1) m

theorem card_tupleSumFinset (m j : ℕ) :
    (tupleSumFinset (m + 1) j).card = Nat.choose (j + m) m := by
  induction m generalizing j with
  | zero =>
    simp only [tupleSumFinset, Nat.add_zero, Nat.choose_zero_right]
    rw [Finset.card_biUnion]
    · have hterm : ∀ a ∈ Finset.range (j + 1),
          ((tupleSumFinset 0 (j - a)).map (consNatEmb 0 a)).card = if a = j then 1 else 0 := by
        intro a ha
        rw [Finset.mem_range] at ha
        rw [Finset.card_map]
        by_cases haj : a = j
        · subst haj
          simp [tupleSumFinset]
        · obtain ⟨k, hk⟩ : ∃ k, j - a = k + 1 := ⟨j - a - 1, by omega⟩
          rw [hk]
          simp [tupleSumFinset, haj]
      rw [Finset.sum_congr rfl hterm]
      simp
    · intro a _ b _ hab
      change Disjoint ((tupleSumFinset 0 (j - a)).map (consNatEmb 0 a))
        ((tupleSumFinset 0 (j - b)).map (consNatEmb 0 b))
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [Finset.mem_map] at hva hvb
      rcases hva with ⟨ta, _, rfl⟩
      rcases hvb with ⟨tb, _, hcons⟩
      have := congrFun hcons 0
      simp only [consNatEmb_apply, Fin.cons_zero] at this
      exact hab this.symm
  | succ m ih =>
    have hcard :
        (tupleSumFinset (m + 2) j).card =
          ∑ a ∈ Finset.range (j + 1), (tupleSumFinset (m + 1) (j - a)).card := by
      unfold tupleSumFinset
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
      · intro a _ b _ hab
        change Disjoint ((tupleSumFinset (m + 1) (j - a)).map (consNatEmb (m + 1) a))
          ((tupleSumFinset (m + 1) (j - b)).map (consNatEmb (m + 1) b))
        rw [Finset.disjoint_left]
        intro v hva hvb
        simp only [Finset.mem_map] at hva hvb
        rcases hva with ⟨ta, _, rfl⟩
        rcases hvb with ⟨tb, _, hcons⟩
        have := congrFun hcons 0
        simp only [consNatEmb_apply, Fin.cons_zero] at this
        exact hab this.symm
    rw [hcard]
    simp_rw [ih]
    exact sum_range_choose_sub m j

noncomputable section

/-- Canonical equivalence `(Fin m →₀ ℕ) ≃ (Fin m → ℕ)`. -/
def finsuppEquivFun (m : ℕ) : (Fin m →₀ ℕ) ≃ (Fin m → ℕ) :=
  Finsupp.equivFunOnFinite

/-- `Finset` of exponent multi-indices in `Fin 6 →₀ ℕ` of total degree `j`. -/
def homogExponents6 (j : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  (tupleSumFinset 6 j).map (finsuppEquivFun 6).symm.toEmbedding

theorem mem_homogExponents6 {j : ℕ} (d : Fin 6 →₀ ℕ) :
    d ∈ homogExponents6 j ↔ d.degree = j := by
  simp only [homogExponents6, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_tupleSumFinset] at hv
    rw [Finsupp.degree_eq_sum]
    simpa [finsuppEquivFun] using hv
  · intro hd
    refine ⟨finsuppEquivFun 6 d, ?_, (finsuppEquivFun 6).symm_apply_apply d⟩
    rw [mem_tupleSumFinset, ← hd, Finsupp.degree_eq_sum]
    rfl

theorem card_homogExponents6 (j : ℕ) :
    (homogExponents6 j).card = Nat.choose (j + 5) 5 := by
  rw [homogExponents6, Finset.card_map]
  exact card_tupleSumFinset 5 j

instance instFintypeDegSet6 (j : ℕ) : Fintype {d : Fin 6 →₀ ℕ | d.degree = j} :=
  Fintype.ofFinset (homogExponents6 j) fun d => mem_homogExponents6 d

theorem card_degSet6 (j : ℕ) :
    Fintype.card {d : Fin 6 →₀ ℕ | d.degree = j} = Nat.choose (j + 5) 5 := by
  change @Fintype.card {d : Fin 6 →₀ ℕ // d ∈ {d | d.degree = j}} (instFintypeDegSet6 j) = _
  rw [instFintypeDegSet6, Fintype.card_ofFinset]
  exact card_homogExponents6 j

/-! ## Homogeneous Subspaces, Basis, and Dimension -/

/-- The `K`-vector space of homogeneous polynomials of degree `j` in `6` variables. -/
abbrev HomogSpace (K : Type*) [CommSemiring K] (j : ℕ) : Type _ :=
  ↥(MvPolynomial.homogeneousSubmodule (Fin 6) K j)

theorem homogeneousSubmodule_eq_restrictSupport6 (K : Type*) [CommSemiring K] (j : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 6) K j =
      MvPolynomial.restrictSupport K {d : Fin 6 →₀ ℕ | d.degree = j} :=
  MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin 6) K j

/-- Linear equivalence between `HomogSpace K j` and `restrictSupport K {d | d.degree = j}`. -/
def homogSpaceEquivRestrict (K : Type*) [CommSemiring K] (j : ℕ) :
    HomogSpace K j ≃ₗ[K] ↥(MvPolynomial.restrictSupport K {d : Fin 6 →₀ ℕ | d.degree = j}) :=
  LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_restrictSupport6 K j)

/-- Monomial basis of `HomogSpace K j` indexed by `{d : Fin 6 →₀ ℕ | d.degree = j}`. -/
def homogSpaceBasis (K : Type*) [CommSemiring K] (j : ℕ) :
    Basis {d : Fin 6 →₀ ℕ | d.degree = j} K (HomogSpace K j) :=
  (MvPolynomial.basisRestrictSupport K {d : Fin 6 →₀ ℕ | d.degree = j}).map
    (homogSpaceEquivRestrict K j).symm

instance instModuleFiniteHomogSpace (K : Type*) [Field K] (j : ℕ) :
    Module.Finite K (HomogSpace K j) :=
  Module.Finite.of_basis (homogSpaceBasis K j)

theorem finrank_homogSpace (K : Type*) [Field K] (j : ℕ) :
    Module.finrank K (HomogSpace K j) = Nat.choose (j + 5) 5 := by
  rw [Module.finrank_eq_card_basis (homogSpaceBasis K j), card_degSet6]

/-! ## Graded Quotient Hilbert Function and Macaulay Multiplication Linear Map -/

/-- Degree-`j` homogeneous subspace of `Ideal.span (Set.range F)` pulled back to `HomogSpace K j`. -/
def idealHomogSubmodule {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) : Submodule K (HomogSpace K j) :=
  ((Ideal.span (Set.range F)).restrictScalars K).comap
    (MvPolynomial.homogeneousSubmodule (Fin 6) K j).subtype

theorem mem_idealHomogSubmodule {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) (p : HomogSpace K j) :
    p ∈ idealHomogSubmodule F j ↔ (p : MvPolynomial (Fin 6) K) ∈ Ideal.span (Set.range F) :=
  Iff.rfl

/-- The Hilbert function `j ↦ dim_K (S / (F_1, ..., F_r))_j` of the homogeneous ideal generated by
`F : Fin r → MvPolynomial (Fin 6) K`. -/
def quotientHilbertFunc {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) : ℕ :=
  Module.finrank K (HomogSpace K j ⧸ idealHomogSubmodule F j)

theorem quotientHilbertFunc_add_finrank {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) :
    quotientHilbertFunc F j + Module.finrank K (idealHomogSubmodule F j) =
      Nat.choose (j + 5) 5 := by
  unfold quotientHilbertFunc
  rw [Submodule.finrank_quotient_add_finrank, finrank_homogSpace]

/-- The degree-`j` Macaulay multiplication linear map `(g_0, ..., g_{r-1}) ↦ ∑_i g_i * F_i` for
degree-`4` homogeneous forms `F_i`. -/
def macaulayMap {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (j : ℕ) (hj : 4 ≤ j) :
    (Fin r → HomogSpace K (j - 4)) →ₗ[K] HomogSpace K j where
  toFun g :=
    ⟨∑ i : Fin r, (g i : MvPolynomial (Fin 6) K) * F i, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have hsum_hom : (∑ i : Fin r, (g i : MvPolynomial (Fin 6) K) * F i).IsHomogeneous ((j - 4) + 4) :=
        MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ =>
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (g i).2).mul (hF i)
      simpa [show (j - 4) + 4 = j by omega] using hsum_hom⟩
  map_add' g₁ g₂ := by
    ext1
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    ext1
    simp [Algebra.smul_mul_assoc, Finset.smul_sum]

private theorem homogeneousComponent_mul_homog_four {K : Type*} [CommRing K]
    (h F : MvPolynomial (Fin 6) K) (hF : F.IsHomogeneous 4) (j : ℕ) :
    MvPolynomial.homogeneousComponent j (h * F) =
      if 4 ≤ j then MvPolynomial.homogeneousComponent (j - 4) h * F else 0 := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent h]
  rw [Finset.sum_mul, map_sum]
  split_ifs with hj
  · have hterm : ∀ k ∈ Finset.range (h.totalDegree + 1),
        MvPolynomial.homogeneousComponent j (MvPolynomial.homogeneousComponent k h * F) =
          if k = j - 4 then MvPolynomial.homogeneousComponent k h * F else 0 := by
      intro k _
      have hkF : (MvPolynomial.homogeneousComponent k h * F).IsHomogeneous (k + 4) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous k h).mul hF
      rw [MvPolynomial.homogeneousComponent_of_mem hkF]
      split_ifs with hjk hkj
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_ite_eq' (Finset.range (h.totalDegree + 1)) (j - 4)
      (fun k => MvPolynomial.homogeneousComponent k h * F)]
    by_cases hle : j - 4 < h.totalDegree + 1
    · have hmem : j - 4 ∈ Finset.range (h.totalDegree + 1) := Finset.mem_range.mpr hle
      exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
    · have hnmem : j - 4 ∉ Finset.range (h.totalDegree + 1) := by
        rw [Finset.mem_range]; exact hle
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnmem)]
      have hzero : MvPolynomial.homogeneousComponent (j - 4) h = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero (j - 4) h (by omega)
      rw [hzero, zero_mul]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hkF : (MvPolynomial.homogeneousComponent k h * F).IsHomogeneous (k + 4) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous k h).mul hF
    rw [MvPolynomial.homogeneousComponent_of_mem hkF]
    have hne : j ≠ k + 4 := by omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

theorem idealHomogSubmodule_eq_bot_of_lt_four {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    {j : ℕ} (hj : j < 4) :
    idealHomogSubmodule F j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [mem_idealHomogSubmodule, Ideal.mem_span_range_iff_exists_fun] at hp
  rcases hp with ⟨c, hc⟩
  ext1
  have hp_hom : (p : MvPolynomial (Fin 6) K).IsHomogeneous j := p.2
  rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [homogeneousComponent_mul_homog_four (c i) (F i) (hF i) j]
  have hnot : ¬ 4 ≤ j := by omega
  exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

theorem quotientHilbertFunc_of_lt_four {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    {j : ℕ} (hj : j < 4) :
    quotientHilbertFunc F j = Nat.choose (j + 5) 5 := by
  have h := quotientHilbertFunc_add_finrank F j
  rw [idealHomogSubmodule_eq_bot_of_lt_four F hF hj, finrank_bot, add_zero] at h
  exact h

theorem idealHomogSubmodule_eq_range_macaulayMap {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (j : ℕ) (hj : 4 ≤ j) :
    idealHomogSubmodule F j = LinearMap.range (macaulayMap F hF j hj) := by
  ext p
  simp only [mem_idealHomogSubmodule, LinearMap.mem_range]
  constructor
  · intro hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hp
    rcases hp with ⟨c, hc⟩
    refine ⟨fun i => ⟨MvPolynomial.homogeneousComponent (j - 4) (c i),
      MvPolynomial.homogeneousComponent_mem (j - 4) (c i)⟩, ?_⟩
    ext1
    have hp_hom : (p : MvPolynomial (Fin 6) K).IsHomogeneous j := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, ← hc, map_sum]
    simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homogeneousComponent_mul_homog_four (c i) (F i) (hF i) j,
      ite_eq_left_of_eq_true _ _ (eq_true hj)]
  · rintro ⟨g, rfl⟩
    simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem finrank_pi_homogSpace (K : Type*) [Field K] (r k : ℕ) :
    Module.finrank K (Fin r → HomogSpace K k) = r * Nat.choose (k + 5) 5 := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_homogSpace]

theorem macaulayMap_injective_iff_quotientHilbertFunc_eq {K : Type*} [Field K] {r j : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hj : 4 ≤ j) (hcap : r * Nat.choose (j - 4 + 5) 5 ≤ Nat.choose (j + 5) 5) :
    Function.Injective (macaulayMap F hF j hj) ↔
      quotientHilbertFunc F j = Nat.choose (j + 5) 5 - r * Nat.choose (j - 4 + 5) 5 := by
  have hq := quotientHilbertFunc_add_finrank F j
  rw [idealHomogSubmodule_eq_range_macaulayMap F hF j hj] at hq
  have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj)
  rw [finrank_pi_homogSpace] at hrn
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-! ## Upward Surjectivity and Downward Injectivity Endpoint Propagation -/

/-- If `(S / I)_q = 0`, then `(S / I)_{q + 1} = 0` by degree-`1` variable multiplication. -/
theorem quotientHilbertFunc_succ_eq_zero {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) {q : ℕ}
    (hq : quotientHilbertFunc F q = 0) :
    quotientHilbertFunc F (q + 1) = 0 := by
  have hfin : Module.finrank K (idealHomogSubmodule F q) = Nat.choose (q + 5) 5 := by
    have := quotientHilbertFunc_add_finrank F q
    omega
  have htop_q : idealHomogSubmodule F q = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfin, finrank_homogSpace])
  suffices htop : idealHomogSubmodule F (q + 1) = ⊤ by
    have hsum := quotientHilbertFunc_add_finrank F (q + 1)
    rw [htop, finrank_top, finrank_homogSpace] at hsum
    omega
  rw [Submodule.eq_top_iff']
  intro p
  rw [mem_idealHomogSubmodule]
  have hp_hom : (p : MvPolynomial (Fin 6) K).IsHomogeneous (q + 1) := p.2
  rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
  refine Ideal.sum_mem _ fun d hd => ?_
  simp only [Finset.mem_filter] at hd
  have hsum : ∑ i : Fin 6, d i = q + 1 := by
    rw [← Finsupp.degree_eq_sum]
    exact hd.2
  obtain ⟨k, hk_pos⟩ : ∃ k : Fin 6, 0 < d k := by
    by_contra h
    have hall0 : ∀ i : Fin 6, d i = 0 := fun i => by
      by_contra hne
      exact h ⟨i, Nat.pos_of_ne_zero hne⟩
    have : ∑ i : Fin 6, d i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    omega
  let d' : Fin 6 →₀ ℕ := d - Finsupp.single k 1
  have hd'_add : d' + Finsupp.single k 1 = d := by
    ext i
    simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hik : k = i
    · subst hik; simp; omega
    · simp [hik]
  have hd'_deg : d'.degree = q := by
    have := congrArg Finsupp.degree hd'_add
    rw [map_add, Finsupp.degree_single, hd.2] at this
    omega
  have hmon_mem : MvPolynomial.monomial d' (1 : K) ∈ Ideal.span (Set.range F) := by
    let p' : HomogSpace K q := ⟨MvPolynomial.monomial d' 1,
      MvPolynomial.isHomogeneous_monomial 1 hd'_deg⟩
    have : p' ∈ idealHomogSubmodule F q := by rw [htop_q]; trivial
    exact this
  have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin 6) K).coeff d) =
      (MvPolynomial.C ((p : MvPolynomial (Fin 6) K).coeff d) * MvPolynomial.X k) *
        MvPolynomial.monomial d' 1 := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm (Finsupp.single k 1) d', hd'_add]
  rw [hfac]
  exact Ideal.mul_mem_left _ _ hmon_mem

theorem quotientHilbertFunc_eq_zero_of_ge {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) {q₀ j : ℕ}
    (hq₀ : quotientHilbertFunc F q₀ = 0) (hj : q₀ ≤ j) :
    quotientHilbertFunc F j = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction t with
  | zero => simpa using hq₀
  | succ t ih =>
    rw [← add_assoc]
    exact quotientHilbertFunc_succ_eq_zero F ih

/-- Extending a tuple of generators can only decrease `quotientHilbertFunc`. -/
theorem quotientHilbertFunc_prefix_ge {K : Type*} [Field K] {r₀ r : ℕ} (hr : r₀ ≤ r)
    (F : Fin r → MvPolynomial (Fin 6) K) (j : ℕ) :
    quotientHilbertFunc F j ≤ quotientHilbertFunc (fun i : Fin r₀ => F (Fin.castLE hr i)) j := by
  have hle : idealHomogSubmodule (fun i : Fin r₀ => F (Fin.castLE hr i)) j ≤
      idealHomogSubmodule F j := by
    intro p hp
    rw [mem_idealHomogSubmodule] at hp ⊢
    refine Ideal.span_mono ?_ hp
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hr i, rfl⟩
  have hfin := Submodule.finrank_mono hle
  have h₁ := quotientHilbertFunc_add_finrank F j
  have h₂ := quotientHilbertFunc_add_finrank (fun i : Fin r₀ => F (Fin.castLE hr i)) j
  omega

/-- Downward and prefix propagation of Macaulay injectivity from `(r, q)` to `(r', j)` for
`r' ≤ r` and `4 ≤ j ≤ q`. -/
theorem macaulayMap_injective_propagate {K : Type*} [Field K] {r' r j q : ℕ}
    (hr : r' ≤ r) (hj4 : 4 ≤ j) (hjq : j ≤ q)
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hinj : Function.Injective (macaulayMap F hF q (by omega))) :
    Function.Injective
      (macaulayMap (fun i : Fin r' => F (Fin.castLE hr i))
        (fun i => hF (Fin.castLE hr i)) j hj4) := by
  intro g₁ g₂ hEq
  have hsub :
      (∑ i : Fin r', (((g₁ - g₂) i : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K) *
        F (Fin.castLE hr i)) = 0 := by
    have hm : macaulayMap (fun i : Fin r' => F (Fin.castLE hr i))
        (fun i => hF (Fin.castLE hr i)) j hj4 (g₁ - g₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    exact congrArg Subtype.val hm
  let xpow : MvPolynomial (Fin 6) K := (MvPolynomial.X (0 : Fin 6)) ^ (q - j)
  have hxpow_hom : xpow.IsHomogeneous (q - j) := MvPolynomial.isHomogeneous_X_pow 0 (q - j)
  have hxpow_ne : xpow ≠ 0 := pow_ne_zero (q - j) (MvPolynomial.X_ne_zero 0)
  let gPad : Fin r → HomogSpace K (q - 4) := fun i =>
    if hlt : i.1 < r' then
      ⟨xpow * (((g₁ - g₂) ⟨i.1, hlt⟩ : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K), by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hhom :
            (xpow * (((g₁ - g₂) ⟨i.1, hlt⟩ : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K)).IsHomogeneous
              ((q - j) + (j - 4)) :=
          hxpow_hom.mul (((g₁ - g₂) ⟨i.1, hlt⟩).2)
        simpa [show (q - j) + (j - 4) = q - 4 by omega] using hhom⟩
    else 0
  have hPadZero : macaulayMap F hF q (by omega) gPad = 0 := by
    ext1
    simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]
    let emb : Fin r' ↪ Fin r :=
      ⟨Fin.castLE hr, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
    have hsub_set :
        (∑ i : Fin r, (gPad i : MvPolynomial (Fin 6) K) * F i) =
          ∑ i ∈ (Finset.univ : Finset (Fin r')).map emb,
            (gPad i : MvPolynomial (Fin 6) K) * F i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hb
      have hge : ¬ b.1 < r' := fun hlt => hb ⟨⟨b.1, hlt⟩, Fin.ext rfl⟩
      simp [gPad, hge]
    rw [hsub_set, Finset.sum_map]
    have hpull :
        (∑ i : Fin r', (gPad (emb i) : MvPolynomial (Fin 6) K) * F (emb i)) =
          xpow * ∑ i : Fin r',
            (((g₁ - g₂) i : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K) *
              F (Fin.castLE hr i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpad_i : (gPad (emb i) : MvPolynomial (Fin 6) K) =
          xpow * (((g₁ - g₂) i : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K) := by
        change (gPad (Fin.castLE hr i) : MvPolynomial (Fin 6) K) = _
        have hlt : (Fin.castLE hr i).1 < r' := i.isLt
        simp only [gPad, hlt, ↓reduceDIte]
        rfl
      rw [hpad_i]
      change (xpow * _) * F (Fin.castLE hr i) = _
      rw [mul_assoc]
    rw [hpull, hsub, mul_zero]
  have hgPad : gPad = 0 := hinj (by rw [hPadZero, map_zero])
  funext i
  have hi := congrFun hgPad (Fin.castLE hr i)
  have hlt : (Fin.castLE hr i).1 < r' := i.isLt
  simp only [gPad, hlt, ↓reduceDIte, Pi.zero_apply] at hi
  have hval : xpow * (((g₁ - g₂) i : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K) = 0 :=
    congrArg Subtype.val hi
  have hdiff_zero : (((g₁ - g₂) i : HomogSpace K (j - 4)) : MvPolynomial (Fin 6) K) = 0 :=
    (mul_eq_zero.mp hval).resolve_left hxpow_ne
  have hsub_i : (g₁ - g₂) i = 0 := Subtype.ext hdiff_zero
  exact sub_eq_zero.mp hsub_i

/-! ## Two-Step Koszul Syzygy Map and Unconditional Lexicographic Lower Bound (`r ≥ 7`) -/

/-- Strictly ordered index pairs `(a, b) ∈ Fin r × Fin r` with `a < b`. -/
def koszulPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  (Finset.univ : Finset (Fin r × Fin r)).filter fun p => p.1 < p.2

theorem card_koszulPairs (r : ℕ) : (koszulPairs r).card = Nat.choose r 2 := by
  induction r with
  | zero =>
    simp [koszulPairs]
  | succ r ih =>
    have hpart :
        (koszulPairs (r + 1)).card =
          ((koszulPairs (r + 1)).filter (fun p => p.2 ≠ Fin.last r)).card +
            ((koszulPairs (r + 1)).filter (fun p => p.2 = Fin.last r)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
    have h1 : ((koszulPairs (r + 1)).filter (fun p => p.2 ≠ Fin.last r)).card =
        (koszulPairs r).card := by
      symm
      refine Finset.card_bij (fun (p : Fin r × Fin r) _ => (p.1.castSucc, p.2.castSucc))
        (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_) (fun q hq => ?_)
      · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hp, ?_⟩
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      · cases p₁; cases p₂
        have h1' := congrArg (fun x => x.1.1) h
        have h2' := congrArg (fun x => x.2.1) h
        ext
        · exact h1'
        · exact h2'
      · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hlt2 : q.2.1 < r := by
          have := q.2.isLt
          have hne : q.2.1 ≠ r := fun h => hq.2 (Fin.ext h)
          omega
        have hq12 : q.1.1 < q.2.1 := hq.1
        have hlt1 : q.1.1 < r := lt_trans hq12 hlt2
        refine ⟨(⟨q.1.1, hlt1⟩, ⟨q.2.1, hlt2⟩), ?_, ?_⟩
        · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hq12
        · ext <;> rfl
    have h2 : ((koszulPairs (r + 1)).filter (fun p => p.2 = Fin.last r)).card = r := by
      refine Eq.trans ?_ (Finset.card_fin r)
      symm
      refine Finset.card_bij (fun (a : Fin r) _ => (a.castSucc, Fin.last r))
        (fun a _ => ?_) (fun a₁ _ a₂ _ h => ?_) (fun q hq => ?_)
      · simp [koszulPairs, Fin.castSucc_lt_last a]
      · exact Fin.ext (congrArg (fun x => x.1.1) h)
      · simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hlt1 : q.1.1 < r := by
          have hq12 : q.1.1 < q.2.1 := hq.1
          have hq2 : q.2.1 = r := congrArg Fin.val hq.2
          omega
        exact ⟨⟨q.1.1, hlt1⟩, Finset.mem_univ _, Prod.ext (Fin.ext rfl) hq.2.symm⟩
    rw [hpart, h1, h2, ih]
    have hchoose1 : r = Nat.choose r 1 := (Nat.choose_one_right r).symm
    nth_rw 2 [hchoose1]
    rw [add_comm (Nat.choose r 2) (Nat.choose r 1)]
    exact (Nat.choose_succ_succ r 1).symm

/-- The second Koszul differential `∂_2 : (koszulPairs r → S_{j-8}) →ₗ[K] (Fin r → S_{j-4})`,
sending `g` to `b ↦ ∑_{a < b} g(a, b) F_a - ∑_{b < c} g(b, c) F_c`. -/
def koszulSecondMap {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (j : ℕ) (hj : 8 ≤ j) :
    (↥(koszulPairs r) → HomogSpace K (j - 8)) →ₗ[K] (Fin r → HomogSpace K (j - 4)) where
  toFun g b :=
    ⟨(∑ p : ↥(koszulPairs r),
        if p.1.2 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 else 0) -
      (∑ p : ↥(koszulPairs r),
        if p.1.1 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.2 else 0), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have h1 :
          (∑ p : ↥(koszulPairs r),
            if p.1.2 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 else 0).IsHomogeneous
              ((j - 8) + 4) := by
        refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun p _ => ?_
        split_ifs
        · exact ((g p).2).mul (hF p.1.1)
        · exact MvPolynomial.isHomogeneous_zero (σ := Fin 6) (R := K) _
      have h2 :
          (∑ p : ↥(koszulPairs r),
            if p.1.1 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.2 else 0).IsHomogeneous
              ((j - 8) + 4) := by
        refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun p _ => ?_
        split_ifs
        · exact ((g p).2).mul (hF p.1.2)
        · exact MvPolynomial.isHomogeneous_zero (σ := Fin 6) (R := K) _
      simpa [show (j - 8) + 4 = j - 4 by omega] using h1.sub h2⟩
  map_add' g₁ g₂ := by
    funext b
    ext1
    change
      (∑ p : ↥(koszulPairs r),
          if p.1.2 = b then (((g₁ p : MvPolynomial (Fin 6) K) + (g₂ p : MvPolynomial (Fin 6) K)) * F p.1.1) else 0) -
        (∑ p : ↥(koszulPairs r),
          if p.1.1 = b then (((g₁ p : MvPolynomial (Fin 6) K) + (g₂ p : MvPolynomial (Fin 6) K)) * F p.1.2) else 0) =
      ((∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₁ p : MvPolynomial (Fin 6) K) * F p.1.1 else 0) -
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₁ p : MvPolynomial (Fin 6) K) * F p.1.2 else 0)) +
      ((∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₂ p : MvPolynomial (Fin 6) K) * F p.1.1 else 0) -
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₂ p : MvPolynomial (Fin 6) K) * F p.1.2 else 0))
    have hs1 :
        (∑ p : ↥(koszulPairs r),
          if p.1.2 = b then (((g₁ p : MvPolynomial (Fin 6) K) + (g₂ p : MvPolynomial (Fin 6) K)) * F p.1.1) else 0) =
        (∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₁ p : MvPolynomial (Fin 6) K) * F p.1.1 else 0) +
        (∑ p : ↥(koszulPairs r), if p.1.2 = b then (g₂ p : MvPolynomial (Fin 6) K) * F p.1.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    have hs2 :
        (∑ p : ↥(koszulPairs r),
          if p.1.1 = b then (((g₁ p : MvPolynomial (Fin 6) K) + (g₂ p : MvPolynomial (Fin 6) K)) * F p.1.2) else 0) =
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₁ p : MvPolynomial (Fin 6) K) * F p.1.2 else 0) +
        (∑ p : ↥(koszulPairs r), if p.1.1 = b then (g₂ p : MvPolynomial (Fin 6) K) * F p.1.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hs1, hs2]
    ring
  map_smul' c g := by
    funext b
    ext1
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_ <;> split_ifs <;>
      simp [Algebra.smul_mul_assoc]

theorem macaulayMap_comp_koszulSecondMap {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (j : ℕ) (hj : 8 ≤ j)
    (g : ↥(koszulPairs r) → HomogSpace K (j - 8)) :
    macaulayMap F hF j (by omega) (koszulSecondMap F hF j hj g) = 0 := by
  ext1
  simp only [macaulayMap, koszulSecondMap, LinearMap.coe_mk, AddHom.coe_mk,
    ZeroMemClass.coe_zero, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      (∑ b : Fin r,
        (∑ p : ↥(koszulPairs r),
          if p.1.2 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 else 0) * F b) =
      ∑ p : ↥(koszulPairs r), ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 * F p.1.2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∀ b : Fin r,
        (if p.1.2 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 else 0) * F b =
          if p.1.2 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 * F p.1.2 else 0 := by
      intro b
      split_ifs with hb
      · rw [hb]
      · simp
    simp_rw [this]
    simp
  have h2 :
      (∑ b : Fin r,
        (∑ p : ↥(koszulPairs r),
          if p.1.1 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.2 else 0) * F b) =
      ∑ p : ↥(koszulPairs r), ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 * F p.1.2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∀ b : Fin r,
        (if p.1.1 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.2 else 0) * F b =
          if p.1.1 = b then ((g p : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F p.1.1 * F p.1.2 else 0 := by
      intro b
      split_ifs with hb
      · rw [← hb]; ring
      · simp
    simp_rw [this]
    simp
  rw [h1, h2, sub_self]

/-- If `macaulayMap F hF (j - 4)` is injective, then `koszulSecondMap F hF j` is injective. -/
theorem koszulSecondMap_injective {K : Type*} [Field K] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (j : ℕ) (hj : 8 ≤ j)
    (hinj : Function.Injective (macaulayMap F hF (j - 4) (by omega))) :
    Function.Injective (koszulSecondMap F hF j hj) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  suffices hstep : ∀ k : ℕ, ∀ p : ↥(koszulPairs r), r - k ≤ p.1.2.1 → g p = 0 by
    funext p
    exact hstep r p (by simp)
  intro k
  induction k with
  | zero =>
    intro p hp
    exfalso
    have := p.1.2.isLt
    omega
  | succ k ih =>
    intro p hp
    by_cases hprev : r - k ≤ p.1.2.1
    · exact ih p hprev
    · let b : Fin r := p.1.2
      have hgb : (koszulSecondMap F hF j hj g b : MvPolynomial (Fin 6) K) = 0 := by
        rw [hg]; rfl
      simp only [koszulSecondMap, LinearMap.coe_mk, AddHom.coe_mk] at hgb
      have hright_zero :
          (∑ q : ↥(koszulPairs r),
            if q.1.1 = b then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F q.1.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with hqb
        · have hlt : b < q.1.2 := by
            have hmem := q.2
            simp only [koszulPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rwa [hqb] at hmem
          have hge : r - k ≤ q.1.2.1 := by
            have : b.1 < q.1.2.1 := hlt
            change p.1.2.1 < q.1.2.1 at this
            omega
          rw [ih q hge]
          simp
        · rfl
      rw [hright_zero, sub_zero] at hgb
      let vec : Fin r → HomogSpace K (j - 8) := fun a =>
        if hmem : (a, b) ∈ koszulPairs r then g ⟨(a, b), hmem⟩ else 0
      have hvec_zero : macaulayMap F hF (j - 4) (by omega) vec = 0 := by
        ext1
        simp only [macaulayMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]
        have hsum_eq :
            (∑ a : Fin r, (vec a : MvPolynomial (Fin 6) K) * F a) =
              ∑ q : ↥(koszulPairs r),
                if q.1.2 = b then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F q.1.1 else 0 := by
          have hexpand : ∀ q : ↥(koszulPairs r),
              (if q.1.2 = b then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F q.1.1 else 0) =
                ∑ a : Fin r,
                  if q.1 = (a, b) then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F a else 0 := by
            intro q
            have hterm_a : ∀ a : Fin r,
                (if q.1 = (a, b) then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F a else 0) =
                  if a = q.1.1 then
                    (if q.1.2 = b then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F q.1.1 else 0)
                  else 0 := by
              intro a
              rcases q with ⟨⟨q1, q2⟩, _⟩
              by_cases ha : q1 = a
              · subst ha
                by_cases hb : q2 = b
                · subst hb; simp
                · simp [hb]
              · have hna : a ≠ q1 := fun h => ha h.symm
                simp [ha, hna]
            simp_rw [hterm_a]
            simp
          simp_rw [hexpand]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hmem : (a, b) ∈ koszulPairs r
          · have hq_ite : ∀ q : ↥(koszulPairs r),
                (if q.1 = (a, b) then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F a else 0) =
                  if q = ⟨(a, b), hmem⟩ then
                    ((g ⟨(a, b), hmem⟩ : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F a
                  else 0 := by
              intro q
              by_cases hq : q = ⟨(a, b), hmem⟩
              · subst hq; simp
              · have hne : q.1 ≠ (a, b) := fun h => hq (Subtype.ext h)
                simp [hq, hne]
            simp_rw [hq_ite]
            simp [vec, hmem]
          · have hzero :
                (∑ q : ↥(koszulPairs r),
                  if q.1 = (a, b) then ((g q : HomogSpace K (j - 8)) : MvPolynomial (Fin 6) K) * F a else 0) = 0 := by
              refine Finset.sum_eq_zero fun q _ => ?_
              have hne : q.1 ≠ (a, b) := fun h => hmem (h ▸ q.2)
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [hzero]
            simp [vec, hmem]
        rw [hsum_eq, hgb]
      have hvec : vec = 0 := hinj (by rw [hvec_zero, map_zero])
      have hp_pair : (p.1.1, b) ∈ koszulPairs r := p.2
      have hpa := congrFun hvec p.1.1
      simp only [vec, hp_pair, ↓reduceDIte, Pi.zero_apply] at hpa
      have hpeq : (⟨(p.1.1, b), hp_pair⟩ : ↥(koszulPairs r)) = p := Subtype.ext (Prod.ext rfl rfl)
      rwa [hpeq] at hpa

/-- **Unconditional Fröberg Lexicographic Lower Bound for Quartics in Six Variables (`r ≥ 7`)**:
over any field `K` of arbitrary characteristic `char(K) ≥ 0`, for every `r ≥ 7` and every `r`-tuple
`F` of homogeneous degree-`4` forms in `K[X_0, ..., X_5]`, if `quotientHilbertFunc F m` matches
`frobergPredictedHilbert 6 4 r m` for all `m < j`, then
`frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j`. -/
theorem froberg_lex_lower_bound_six_quartics {K : Type*} [Field K] {r : ℕ} (hr : 7 ≤ r)
    (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    {j : ℕ} (hprev : ∀ m < j, quotientHilbertFunc F m = frobergPredictedHilbert 6 4 r m) :
    frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j := by
  by_cases hj4 : j < 4
  · rw [quotientHilbertFunc_of_lt_four F hF hj4, frobergPredictedHilbert_of_lt_four r hj4]
  have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
  by_cases hj11 : 11 ≤ j
  · rw [frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 hr hj11]
    exact Nat.zero_le _
  have hj11' : j < 11 := Nat.not_le.mp hj11
  by_cases hpos : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m
  · have hpred : frobergPredictedHilbert 6 4 r j = (frobergUntruncatedCoeff 6 4 r j).toNat :=
      ite_eq_left_of_eq_true _ _ (eq_true hpos)
    rw [hpred]
    by_cases hj8 : j < 8
    · have hc : frobergUntruncatedCoeff 6 4 r j =
          (Nat.choose (j + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : j / 4 = 1 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        simp [Nat.choose_one_right]
        ring
      have hq := quotientHilbertFunc_add_finrank F j
      rw [idealHomogSubmodule_eq_range_macaulayMap F hF j hj4'] at hq
      have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj4')
      rw [finrank_pi_homogSpace] at hrn
      have hjpos := hpos j (le_refl j)
      rw [hc] at hjpos ⊢
      omega
    · have hj8' : 8 ≤ j := Nat.not_lt.mp hj8
      have hc : frobergUntruncatedCoeff 6 4 r j =
          (Nat.choose (j + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 4 + 5) 5 : ℤ) +
            (Nat.choose r 2 : ℤ) * (Nat.choose (j - 8 + 5) 5 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : j / 4 = 2 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hmul2 : 2 * 4 = 8 := rfl
        simp [Nat.choose_one_right, hmul2]
        ring
      have hjm4_ge : 4 ≤ j - 4 := by omega
      have hc_prev : frobergUntruncatedCoeff 6 4 r (j - 4) =
          (Nat.choose (j - 4 + 5) 5 : ℤ) - (r : ℤ) * (Nat.choose (j - 8 + 5) 5 : ℤ) := by
        unfold frobergUntruncatedCoeff
        have hdiv : (j - 4) / 4 = 1 := by omega
        rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
        have hsub : j - 4 - 1 * 4 = j - 8 := by omega
        simp [Nat.choose_one_right, hsub]
        ring
      have hprev_pos : ∀ m ≤ j - 4, 0 < frobergUntruncatedCoeff 6 4 r m :=
        fun m hm => hpos m (by omega)
      have hprev_eq := hprev (j - 4) (by omega)
      have hfp_prev : frobergPredictedHilbert 6 4 r (j - 4) =
          (frobergUntruncatedCoeff 6 4 r (j - 4)).toNat :=
        ite_eq_left_of_eq_true _ _ (eq_true hprev_pos)
      rw [hfp_prev, hc_prev] at hprev_eq
      have hp4 := hpos (j - 4) (by omega)
      rw [hc_prev] at hp4
      have hcap : r * Nat.choose (j - 4 - 4 + 5) 5 ≤ Nat.choose (j - 4 + 5) 5 := by
        have hsub : j - 4 - 4 = j - 8 := by omega
        rw [hsub]
        omega
      have hinj_prev : Function.Injective (macaulayMap F hF (j - 4) hjm4_ge) := by
        rw [macaulayMap_injective_iff_quotientHilbertFunc_eq F hF hjm4_ge hcap]
        have hsub : j - 4 - 4 = j - 8 := by omega
        rw [hsub]
        omega
      have hkosz_inj : Function.Injective (koszulSecondMap F hF j hj8') :=
        koszulSecondMap_injective F hF j hj8' hinj_prev
      have hrange_le :
          LinearMap.range (koszulSecondMap F hF j hj8') ≤
            LinearMap.ker (macaulayMap F hF j hj4') := by
        rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        exact macaulayMap_comp_koszulSecondMap F hF j hj8' g
      have hker_ge :
          Nat.choose r 2 * Nat.choose (j - 8 + 5) 5 ≤
            Module.finrank K (LinearMap.ker (macaulayMap F hF j hj4')) := by
        have hdom :
            Module.finrank K (↥(koszulPairs r) → HomogSpace K (j - 8)) =
              Nat.choose r 2 * Nat.choose (j - 8 + 5) 5 := by
          rw [Module.finrank_pi_fintype]
          simp [finrank_homogSpace, card_koszulPairs]
        have hrn_k := LinearMap.finrank_range_add_finrank_ker (koszulSecondMap F hF j hj8')
        have hker0 : Module.finrank K (LinearMap.ker (koszulSecondMap F hF j hj8')) = 0 :=
          Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hkosz_inj)
        rw [hker0, add_zero, hdom] at hrn_k
        have hmono := Submodule.finrank_mono hrange_le
        omega
      have hq := quotientHilbertFunc_add_finrank F j
      rw [idealHomogSubmodule_eq_range_macaulayMap F hF j hj4'] at hq
      have hrn := LinearMap.finrank_range_add_finrank_ker (macaulayMap F hF j hj4')
      rw [finrank_pi_homogSpace] at hrn
      have hjpos := hpos j (le_refl j)
      rw [hc] at hjpos ⊢
      omega
  · have hpred : frobergPredictedHilbert 6 4 r j = 0 :=
      ite_eq_right_of_eq_false _ _ (eq_false hpos)
    rw [hpred]
    exact Nat.zero_le _

/-- **Upper-Bound-to-Exact-Equality Criterion (`r ≥ 7`)**: if `quotientHilbertFunc F j` is bounded
above by `frobergPredictedHilbert 6 4 r j` on `4 ≤ j ≤ q` and vanishes at `q + 1` where
`frobergUntruncatedCoeff 6 4 r (q + 1) ≤ 0`, then `quotientHilbertFunc F` equals
`frobergPredictedHilbert 6 4 r` in **every** degree `j : ℕ`. -/
theorem quotientHilbertFunc_eq_froberg_of_upper_bounds {K : Type*} [Field K] {r q : ℕ}
    (hr : 7 ≤ r) (F : Fin r → MvPolynomial (Fin 6) K) (hF : ∀ i, (F i).IsHomogeneous 4)
    (hnonpos : frobergUntruncatedCoeff 6 4 r (q + 1) ≤ 0)
    (hvanish : quotientHilbertFunc F (q + 1) = 0)
    (hub : ∀ j, 4 ≤ j → j ≤ q → quotientHilbertFunc F j ≤ frobergPredictedHilbert 6 4 r j) :
    ∀ j : ℕ, quotientHilbertFunc F j = frobergPredictedHilbert 6 4 r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hlb : frobergPredictedHilbert 6 4 r j ≤ quotientHilbertFunc F j :=
      froberg_lex_lower_bound_six_quartics hr F hF ih
    by_cases hj4 : j < 4
    · rw [quotientHilbertFunc_of_lt_four F hF hj4, frobergPredictedHilbert_of_lt_four r hj4]
    have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
    by_cases hjq : j ≤ q
    · exact le_antisymm (hub j hj4' hjq) hlb
    · have hjq' : q + 1 ≤ j := by omega
      have hz1 : quotientHilbertFunc F j = 0 :=
        quotientHilbertFunc_eq_zero_of_ge F hvanish hjq'
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m) := fun hall => by
        have := hall (q + 1) hjq'
        omega
      have hz2 : frobergPredictedHilbert 6 4 r j = 0 :=
        ite_eq_right_of_eq_false _ _ (eq_false hnot)
      rw [hz1, hz2]

end

end TruthMines.FrobergSixVariableQuartics
