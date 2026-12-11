import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Floor
import TruthMines.NumberFieldSubexponentialAbc.AdelicDeterminantBound

/-!
# Multi-Center CRT Hasse–Schmidt Jet Independence and Additive Taylor-Cone Row-Budget Theorem

This module proves that on the full multi-center monomial grid
`MCGrid k m q = Fin (k * (m + 1)) × (Fin m → Fin (paramD m q))`, any shared polynomial/binomial
base row block `rowA : ιA → Grid → K` spanning the Hasse–Schmidt Taylor-cone jet rows across `k`
distinct evaluation centers `z : Fin k → K` (`Function.Injective z`) along an embedding
`emb : MCGrid k m q → Grid` must have row count at least the **sum** of the `k` individual
Taylor-cone cardinalities, yielding an unconditional full-grid proof of the additive exponential
row-budget inequality from `multicenter_coprime_jet_dvd` (together with the order-zero slice bound
`zeroOrderTaylorCone_card_ge` used for direct `gridS` column-rank estimates in
`MultiCenterPadeDeterminantObstruction.lean`):

1. **Characteristic-Free Hasse–Schmidt Taylor Divisibility & Multi-Center CRT Jet Independence**:
   - `pow_X_sub_C_dvd_iff_hasseDeriv_eval_eq_zero`: over **any** commutative ring `R`,
     `(X - C z₀) ^ M ∣ P ↔ ∀ r < M, (Polynomial.hasseDeriv r P).eval z₀ = 0`.
   - `multicenter_coprime_jet_dvd`: over any field `K`, if `z : Fin k → K` is injective and
     `(X - C (z j)) ^ (M j) ∣ P` for every `j : Fin k`, then
     `(∏ j : Fin k, (X - C (z j)) ^ (M j)) ∣ P` and `P ≠ 0 → ∑ j : Fin k, M j ≤ P.natDegree`.
   - `multicenter_hasseJet_linearIndependent`: over **any** field `K` (arbitrary characteristic),
     for any injective `z : Fin k → K` and uniform jet order `M : ℕ`, the `k * M` Hasse–Schmidt
     jet evaluation vectors `(j, r) ↦ (fun t : Fin (k * M) => (t.1.choose r.1 : K) * (z j) ^ (t.1 - r.1))`
     are `K`-linearly independent.

2. **Multi-Center Multivariable Taylor-Cone Linear Independence**:
   - `multicenter_taylorCone_rows_linearIndependent`: over any field `K`, for any injective
     `z : Fin k → K`, `1 ≤ q`, and `Bset : Fin k → Finset (Fin m → ℕ)`, the disjoint union of all
     multi-center Hasse–Schmidt Taylor-cone rows `(j, p) ↦ mcJetRow k m q (z j) p` indexed by
     `Σ j : Fin k, {p // p ∈ minimalTaylorCone m q (Bset j)}` is `K`-linearly independent on
     `MCGrid k m q = Fin (k * (m + 1)) × (Fin m → Fin (paramD m q))`.
   - `multicenter_rowSpan_card_ge_sum_cones`: any base row family `rowA : ιA → Grid → K` spanning
     all multi-center Taylor-cone jets along `emb : MCGrid k m q → Grid` satisfies
     `∑ j : Fin k, (minimalTaylorCone m q (Bset j)).card ≤ Fintype.card ιA`.

3. **Unconditional Additive Multi-Center Exponential Row-Budget Theorem**:
   - `minimalTaylorCone_card_ratio_ge` and `multicenter_rowReduction_additive_row_budget`:
     for `1 ≤ m`, `2 ≤ q`, injective `z : Fin k → K`, and each `Bset j` of cardinality `N₁ ≥ 1`
     (`∀ β ∈ Bset j, ∑ i, β i < paramD m q`), any base row family `rowA : ιA → Grid → K` spanning
     the multi-center Taylor-cone jets satisfies
     `∑ j : Fin k, (avgValuationGain m q (Bset j) / 4) *
       Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3) ≤
         (Fintype.card ιA : ℝ) / (N₁ : ℝ)`.
-/

set_option autoImplicit false

namespace TruthMines.MultiCenterPadeDeterminantBarriers

open scoped Classical Finset BigOperators Polynomial Matrix
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Hasse–Schmidt Taylor Divisibility and Multi-Center CRT Jet Independence -/

/-- Characteristic-free Hasse–Schmidt Taylor divisibility criterion: over any commutative ring `R`,
`(X - C z₀) ^ M ∣ P` holds if and only if the first `M` Hasse–Schmidt derivatives of `P` vanish
at `z₀`. -/
theorem pow_X_sub_C_dvd_iff_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    (z₀ : R) (M : ℕ) (P : R[X]) :
    (Polynomial.X - Polynomial.C z₀) ^ M ∣ P ↔
      ∀ r < M, (Polynomial.hasseDeriv r P).eval z₀ = 0 := by
  have hDvdIff : (Polynomial.X - Polynomial.C z₀) ^ M ∣ P ↔
      Polynomial.X ^ M ∣ Polynomial.taylor z₀ P := by
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨Polynomial.taylor z₀ Q, ?_⟩
      rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_apply,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rintro ⟨Q, hQ⟩
      refine ⟨Polynomial.taylor (-z₀) Q, ?_⟩
      have hInv : Polynomial.taylor (-z₀) (Polynomial.taylor z₀ P) = P := by
        rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
      rw [← hInv, hQ, Polynomial.taylor_mul, Polynomial.taylor_pow,
        Polynomial.taylor_apply (-z₀) Polynomial.X, Polynomial.X_comp, Polynomial.C_neg, sub_eq_add_neg]
  rw [hDvdIff, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.taylor_coeff]

/-- **Chinese-Remainder Multi-Center Jet Divisibility and Degree Additivity**:
Over any field `K`, if `z : Fin k → K` is injective and `(X - C (z j)) ^ (M j) ∣ P` at every center
`j : Fin k`, then `∏ j : Fin k, (X - C (z j)) ^ (M j) ∣ P`, and any nonzero `P` satisfies
`∑ j : Fin k, M j ≤ P.natDegree`. -/
theorem multicenter_coprime_jet_dvd {K : Type*} [Field K] {k : ℕ}
    {z : Fin k → K} (hz : Function.Injective z) (M : Fin k → ℕ)
    {P : K[X]} (hdvd : ∀ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (M j) ∣ P) :
    (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (M j)) ∣ P ∧
      (P ≠ 0 → ∑ j : Fin k, M j ≤ P.natDegree) := by
  have hcop :
      Set.Pairwise (↑(Finset.univ : Finset (Fin k))) fun i j =>
        IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ (M i))
                  ((Polynomial.X - Polynomial.C (z j)) ^ (M j)) := by
    intro i _ j _ hij
    have hne : z i ≠ z j := fun h => hij (hz h)
    have hsub_ne : z j - z i ≠ 0 := sub_ne_zero.mpr hne.symm
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (z i))
                          (Polynomial.X - Polynomial.C (z j)) := by
      refine ⟨Polynomial.C ((z j - z i)⁻¹), -Polynomial.C ((z j - z i)⁻¹), ?_⟩
      have hid :
          Polynomial.C ((z j - z i)⁻¹) * (Polynomial.X - Polynomial.C (z i)) +
            -Polynomial.C ((z j - z i)⁻¹) * (Polynomial.X - Polynomial.C (z j)) =
          Polynomial.C ((z j - z i)⁻¹) * (Polynomial.C (z j) - Polynomial.C (z i)) := by
        ring
      rw [hid, ← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hsub_ne, Polynomial.C_1]
    exact hlin.pow
  have hprod_dvd :
      (∏ j ∈ (Finset.univ : Finset (Fin k)), (Polynomial.X - Polynomial.C (z j)) ^ (M j)) ∣ P :=
    Finset.prod_dvd_of_coprime hcop fun j _ => hdvd j
  refine ⟨hprod_dvd, fun hP => ?_⟩
  have hdeg_prod :
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ (M j)).natDegree = ∑ j : Fin k, M j := by
    rw [Polynomial.natDegree_prod _ _ fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hprod_dvd hP

/-- Exact evaluation of the `r`-th Hasse–Schmidt derivative of `X ^ t` at `z₀`. -/
theorem hasseDeriv_X_pow_eval {R : Type*} [CommSemiring R] (r t : ℕ) (z₀ : R) :
    (Polynomial.hasseDeriv r (Polynomial.X ^ t)).eval z₀ = (t.choose r : R) * z₀ ^ (t - r) := by
  have hmon : (Polynomial.X : R[X]) ^ t = Polynomial.monomial t 1 := by
    rw [Polynomial.monomial_one_right_eq_X_pow]
  rw [hmon, Polynomial.hasseDeriv_monomial, mul_one, Polynomial.eval_monomial]

/-- The `(k * M) × (k * M)` multi-center Hasse–Schmidt jet evaluation matrix over `K`. -/
def hasseJetMatrix {K : Type*} [Field K] {k : ℕ} (z : Fin k → K) (M : ℕ) :
    Matrix (Fin k × Fin M) (Fin (k * M)) K :=
  Matrix.of fun jr t => (t.1.choose jr.2.1 : K) * (z jr.1) ^ (t.1 - jr.2.1)

/-- Right-kernel vanishing for `hasseJetMatrix` via `multicenter_coprime_jet_dvd`. -/
theorem hasseJetMatrix_mulVec_eq_zero {K : Type*} [Field K] {k : ℕ}
    {z : Fin k → K} (hz : Function.Injective z) (M : ℕ)
    {a : Fin (k * M) → K} (ha : (hasseJetMatrix z M).mulVec a = 0) :
    a = 0 := by
  rcases Nat.eq_zero_or_pos (k * M) with hzero | hpos
  · ext t
    exact Fin.elim0 (Fin.cast hzero t)
  · let P : K[X] := ∑ t : Fin (k * M), Polynomial.C (a t) * Polynomial.X ^ t.1
    have hCoeff : ∀ t₀ : Fin (k * M), P.coeff t₀.1 = a t₀ := by
      intro t₀
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hRewrite :
          (∑ t : Fin (k * M), if t₀.1 = t.1 then a t else 0) =
            ∑ t : Fin (k * M), if t = t₀ then a t else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hEq : t = t₀
        · subst hEq; simp
        · have hValNe : t₀.1 ≠ t.1 := fun hv => hEq (Fin.ext hv.symm)
          simp [hEq, hValNe]
      rw [hRewrite]
      simp
    have hDvd : ∀ j : Fin k, (Polynomial.X - Polynomial.C (z j)) ^ M ∣ P := by
      intro j
      rw [pow_X_sub_C_dvd_iff_hasseDeriv_eval_eq_zero]
      intro r hr
      have hRow := congrFun ha (j, ⟨r, hr⟩)
      dsimp only [hasseJetMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hRow
      dsimp only [P]
      rw [map_sum, Polynomial.eval_finsetSum]
      have hEvalEq :
          (∑ t : Fin (k * M),
              (Polynomial.hasseDeriv r (Polynomial.C (a t) * Polynomial.X ^ t.1)).eval (z j)) =
            ∑ t : Fin (k * M), ((t.1.choose r : K) * (z j) ^ (t.1 - r)) * a t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hSmul : Polynomial.C (a t) * (Polynomial.X : K[X]) ^ t.1 =
            a t • (Polynomial.X : K[X]) ^ t.1 := by
          rw [Polynomial.smul_eq_C_mul]
        rw [hSmul, LinearMap.map_smul, Polynomial.eval_smul, smul_eq_mul,
          hasseDeriv_X_pow_eval, mul_comm]
      rw [hEvalEq]
      exact hRow
    have hP0 : P = 0 := by
      by_contra hPne
      have hDegGe : (∑ _ : Fin k, M) ≤ P.natDegree :=
        (multicenter_coprime_jet_dvd hz (fun _ => M) hDvd).2 hPne
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hDegGe
      have hDegLe : P.natDegree ≤ k * M - 1 := by
        dsimp only [P]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (a t) t.1) (by omega)
      omega
    ext t₀
    rw [Pi.zero_apply, ← hCoeff t₀, hP0, Polynomial.coeff_zero]

/-- **Characteristic-Free Multi-Center Hasse–Schmidt Jet Row Independence**:
Over **every** field `K` and for any injective centers `z : Fin k → K` and jet order `M : ℕ`, the
`k * M` rows of `hasseJetMatrix z M` are `K`-linearly independent. -/
theorem multicenter_hasseJet_linearIndependent {K : Type*} [Field K] {k : ℕ}
    {z : Fin k → K} (hz : Function.Injective z) (M : ℕ) :
    LinearIndependent K (fun jr : Fin k × Fin M => hasseJetMatrix z M jr) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let H_sq : Matrix (Fin (k * M)) (Fin (k * M)) K :=
    (hasseJetMatrix z M).submatrix finProdFinEquiv.symm id
  have hInj : Function.Injective H_sq.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine hasseJetMatrix_mulVec_eq_zero hz M ?_
    ext jr
    have hAt := congrFun ha (finProdFinEquiv jr)
    simpa [H_sq, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hAt
  have hSurj : Function.Surjective H_sq.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hInj
  let c' : Fin (k * M) → K := c ∘ finProdFinEquiv.symm
  have hVecZero : H_sq.vecMul c' = 0 := by
    ext t
    dsimp only [H_sq, c', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
      Function.comp_apply, Pi.zero_apply]
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun jr => c jr * hasseJetMatrix z M jr t)]
    exact congrFun (funext fun t' => by simpa [Pi.smul_apply] using congrFun hc t') t
  intro jr
  obtain ⟨a, ha⟩ := hSurj (Pi.single (finProdFinEquiv jr) 1)
  have hDot : c' (finProdFinEquiv jr) = 0 := by
    have h1 : c' ⬝ᵥ (Pi.single (finProdFinEquiv jr) (1 : K)) = c' (finProdFinEquiv jr) := by
      simp
    rw [← h1, ← ha, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hVecZero, zero_dotProduct]
  simpa [c'] using hDot

/-! ## Section 2: Multi-Center Multivariable Taylor-Cone Linear Independence -/

/-- Minimal Taylor-annihilating cone associated to an auxiliary multi-index set `Bset ⊆ ℕ^m`
at weighted degree threshold `paramD m q = (m + 1) * q`. -/
def minimalTaylorCone (m q : ℕ) (Bset : Finset (Fin m → ℕ)) :
    Finset (ℕ × (Fin m → ℕ)) :=
  Bset.biUnion fun β => (AIndex m q).filter fun p => ∀ i : Fin m, β i ≤ p.2 i

lemma mem_minimalTaylorCone_iff {m q : ℕ} {Bset : Finset (Fin m → ℕ)}
    {p : ℕ × (Fin m → ℕ)} :
    p ∈ minimalTaylorCone m q Bset ↔
      p ∈ AIndex m q ∧ ∃ β ∈ Bset, ∀ i : Fin m, β i ≤ p.2 i := by
  simp only [minimalTaylorCone, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨β, hβ, hpA, hle⟩
    exact ⟨hpA, β, hβ, hle⟩
  · rintro ⟨hpA, β, hβ, hle⟩
    exact ⟨β, hβ, hpA, hle⟩

/-- Evaluation grid `Fin (k * (m + 1)) × (Fin m → Fin (paramD m q))` separating all `k`-center
Hasse–Schmidt Taylor cones simultaneously. -/
abbrev MCGrid (k m q : ℕ) : Type :=
  Fin (k * (m + 1)) × (Fin m → Fin (paramD m q))

/-- Multi-center Hasse–Schmidt multivariable binomial jet row at center `z₀ ∈ K` and index
`p = (r, ν)` on `MCGrid k m q`. -/
def mcJetRow {K : Type*} [Field K] (k m q : ℕ) (z₀ : K)
    (p : ℕ × (Fin m → ℕ)) (s : MCGrid k m q) : K :=
  (s.1.1.choose p.1 : K) * z₀ ^ (s.1.1 - p.1) *
    ∏ i : Fin m, ((s.2 i).1.choose (p.2 i) : K)

/-- **Multi-Center Multivariable Taylor-Cone Row Linear Independence**:
Over any field `K`, for any injective `z : Fin k → K`, `1 ≤ q`, and per-center shift families
`Bset : Fin k → Finset (Fin m → ℕ)`, the disjoint union of all multi-center Hasse–Schmidt Taylor
cone rows `(j, p) ↦ mcJetRow k m q (z j) p` is `K`-linearly independent on `MCGrid k m q`. -/
theorem multicenter_taylorCone_rows_linearIndependent {K : Type*} [Field K]
    {k m q : ℕ} (hq : 1 ≤ q) {z : Fin k → K} (hz : Function.Injective z)
    (Bset : Fin k → Finset (Fin m → ℕ)) :
    LinearIndependent K
      (fun idx : (j : Fin k) × {p // p ∈ minimalTaylorCone m q (Bset j)} =>
        mcJetRow k m q (z idx.1) idx.2.1) := by
  let Idx := (j : Fin k) × {p // p ∈ minimalTaylorCone m q (Bset j)}
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hNotAllZero
  have hSuppNe : ((Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0)).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hNotAllZero
    intro idx
    by_contra hNe
    have hMem : idx ∈ (Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hNe⟩
    rw [hEmp] at hMem
    exact Finset.notMem_empty idx hMem
  let S_act := (Finset.univ : Finset Idx).filter (fun idx => c idx ≠ 0)
  obtain ⟨idx_min, hIdxMinMem, hMinLe⟩ :=
    Finset.exists_min_image S_act (fun idx : Idx => ∑ i : Fin m, idx.2.1.2 i) hSuppNe
  have hcMinNe : c idx_min ≠ 0 := (Finset.mem_filter.mp hIdxMinMem).2
  rcases idx_min with ⟨j_m, ⟨⟨r_m, ν_star⟩, hp_m⟩⟩
  have hpMinA : (r_m, ν_star) ∈ AIndex m q :=
    (mem_minimalTaylorCone_iff.mp hp_m).1
  have hν_lt : ∀ i : Fin m, ν_star i < paramD m q := by
    intro i
    have hwt := (mem_AIndex_iff hq).mp hpMinA
    have hi : ν_star i ≤ ∑ i' : Fin m, ν_star i' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let y_star : Fin m → Fin (paramD m q) := fun i => ⟨ν_star i, hν_lt i⟩
  let c_jet : Fin k × Fin (m + 1) → K := fun jr =>
    if hMem : (jr.2.1, ν_star) ∈ minimalTaylorCone m q (Bset jr.1) then
      c ⟨jr.1, ⟨(jr.2.1, ν_star), hMem⟩⟩
    else 0
  have hJetRel :
      ∑ jr : Fin k × Fin (m + 1), c_jet jr • hasseJetMatrix z (m + 1) jr = 0 := by
    ext t
    have hEvalAt := congrFun hc (t, y_star)
    rw [Finset.sum_apply, Pi.zero_apply] at hEvalAt
    simp only [Pi.smul_apply, smul_eq_mul] at hEvalAt
    change (∑ jr : Fin k × Fin (m + 1), c_jet jr • (fun t' => hasseJetMatrix z (m + 1) jr t')) t = 0
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hCollapse :
        (∑ idx : Idx, c idx * mcJetRow k m q (z idx.1) idx.2.1 (t, y_star)) =
          ∑ jr : Fin k × Fin (m + 1), c_jet jr * hasseJetMatrix z (m + 1) jr t := by
      have hFilter :
          (∑ idx : Idx, c idx * mcJetRow k m q (z idx.1) idx.2.1 (t, y_star)) =
            ∑ idx ∈ (Finset.univ : Finset Idx).filter (fun idx => idx.2.1.2 = ν_star),
              c idx * ((t.1.choose idx.2.1.1 : K) * (z idx.1) ^ (t.1 - idx.2.1.1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hci : c idx = 0
        · simp [hci]
        · have hIdxInAct : idx ∈ S_act :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hci⟩
          have hSumGe : (∑ i : Fin m, ν_star i) ≤ ∑ i : Fin m, idx.2.1.2 i :=
            hMinLe idx hIdxInAct
          by_cases hEqNu : idx.2.1.2 = ν_star
          · simp only [hEqNu, ↓reduceIte, mcJetRow, y_star]
            have hOne : (∏ i : Fin m, ((ν_star i).choose (ν_star i) : K)) = 1 :=
              Finset.prod_eq_one fun i _ => by simp
            rw [hOne, mul_one]
          · simp only [hEqNu, ↓reduceIte]
            have hGt : ∃ i₀ : Fin m, ν_star i₀ < idx.2.1.2 i₀ := by
              by_contra hAllLe
              apply hEqNu
              ext i
              have hiLe : idx.2.1.2 i ≤ ν_star i := by
                by_contra hNotLe
                exact hAllLe ⟨i, Nat.lt_of_not_le hNotLe⟩
              have hAllLe' : ∀ i' : Fin m, idx.2.1.2 i' ≤ ν_star i' := fun i' => by
                by_contra hNotLe'
                exact hAllLe ⟨i', Nat.lt_of_not_le hNotLe'⟩
              have hSumEq : (∑ i', idx.2.1.2 i') = ∑ i', ν_star i' :=
                le_antisymm (Finset.sum_le_sum fun i' _ => hAllLe' i') hSumGe
              have hSub : (∑ i', (ν_star i' - idx.2.1.2 i')) = 0 := by
                rw [Finset.sum_tsub_distrib _ fun i' _ => hAllLe' i', hSumEq, Nat.sub_self]
              have hiSub0 : ν_star i - idx.2.1.2 i = 0 :=
                Nat.eq_zero_of_le_zero
                  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
                    hSub.le)
              omega
            obtain ⟨i₀, hi₀⟩ := hGt
            have hProdZero :
                (∏ i : Fin m, ((y_star i).1.choose (idx.2.1.2 i) : K)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀)
                (by simp [y_star, Nat.choose_eq_zero_of_lt hi₀])
            simp [mcJetRow, hProdZero]
      rw [hFilter]
      have hrLt : ∀ idx : Idx, idx.2.1.1 < m + 1 := by
        rintro ⟨j_i, ⟨⟨r_i, ν_i⟩, hp_i⟩⟩
        have hwt := (mem_AIndex_iff hq).mp (mem_minimalTaylorCone_iff.mp hp_i).1
        dsimp only [paramD] at hwt ⊢
        have hmul : q * r_i < q * (m + 1) := by
          rw [mul_comm q (m + 1)]
          omega
        exact (Nat.mul_lt_mul_left hq).mp hmul
      symm
      rw [show (∑ jr : Fin k × Fin (m + 1), c_jet jr * hasseJetMatrix z (m + 1) jr t) =
            ∑ jr ∈ (Finset.univ : Finset (Fin k × Fin (m + 1))).filter
              (fun jr => (jr.2.1, ν_star) ∈ minimalTaylorCone m q (Bset jr.1)),
              c_jet jr * hasseJetMatrix z (m + 1) jr t by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun jr _ => ?_
            by_cases hMem : (jr.2.1, ν_star) ∈ minimalTaylorCone m q (Bset jr.1)
            · simp [hMem]
            · simp [c_jet, hMem]]
      refine Finset.sum_bij
        (fun jr hjr =>
          (⟨jr.1, ⟨(jr.2.1, ν_star), (Finset.mem_filter.mp hjr).2⟩⟩ : Idx))
        (fun jr _ => by simp)
        (fun jr₁ _ jr₂ _ hEq => by
          have h1 : jr₁.1 = jr₂.1 := congrArg Sigma.fst hEq
          have h2 : jr₁.2.1 = jr₂.2.1 := congrArg (fun x : Idx => x.2.1.1) hEq
          exact Prod.ext h1 (Fin.ext h2))
        (fun idx hIdx => by
          have hNu : idx.2.1.2 = ν_star := (Finset.mem_filter.mp hIdx).2
          have hPairEq : (idx.2.1.1, ν_star) = idx.2.1 := by
            rw [← hNu]
          have hMemCone : (idx.2.1.1, ν_star) ∈ minimalTaylorCone m q (Bset idx.1) := by
            rw [hPairEq]
            exact idx.2.2
          refine ⟨(idx.1, ⟨idx.2.1.1, hrLt idx⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMemCone⟩, ?_⟩
          rcases idx with ⟨j, ⟨⟨r, ν⟩, hp⟩⟩
          dsimp only at hNu ⊢
          subst hNu
          rfl)
        (fun jr hjr => by
          have hMem := (Finset.mem_filter.mp hjr).2
          simp [c_jet, hMem, hasseJetMatrix])
    rwa [← hCollapse]
  have hZeroAll :=
    Fintype.linearIndependent_iff.mp (multicenter_hasseJet_linearIndependent hz (m + 1))
      c_jet hJetRel
  have hrMinLt : r_m < m + 1 := by
    have hwt := (mem_AIndex_iff hq).mp hpMinA
    dsimp only [paramD] at hwt
    have hmul : q * r_m < q * (m + 1) := by
      rw [mul_comm q (m + 1)]
      omega
    exact (Nat.mul_lt_mul_left hq).mp hmul
  have hAtMin := hZeroAll (j_m, ⟨r_m, hrMinLt⟩)
  simp only [c_jet, hp_m, ↓reduceDIte] at hAtMin
  exact hcMinNe hAtMin

/-- **Additive Multi-Center Taylor-Cone Row-Span Lower Bound**:
Over any field `K`, if `z : Fin k → K` is injective (`1 ≤ q`) and a finite base row family
`rowA : ιA → Grid → K` spans all multi-center Hasse–Schmidt Taylor-cone rows along an embedding
`emb : MCGrid k m q → Grid`, then `Fintype.card ιA` is at least the **sum** of the `k` individual
Taylor-cone cardinalities. -/
theorem multicenter_rowSpan_card_ge_sum_cones {K : Type*} [Field K]
    {k m q : ℕ} (hq : 1 ≤ q) {z : Fin k → K} (hz : Function.Injective z)
    (Bset : Fin k → Finset (Fin m → ℕ))
    {Grid ιA : Type*} [Fintype ιA]
    (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K)
    (hSpan : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∃ c : ιA → K, ∀ s : MCGrid k m q,
        ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s) :
    (∑ j : Fin k, (minimalTaylorCone m q (Bset j)).card) ≤ Fintype.card ιA := by
  let Idx := (j : Fin k) × {p // p ∈ minimalTaylorCone m q (Bset j)}
  let pullRowA : ιA → (MCGrid k m q → K) := fun a s => rowA a (emb s)
  let V : Submodule K (MCGrid k m q → K) := Submodule.span K (Set.range pullRowA)
  have hMemV : ∀ idx : Idx, mcJetRow k m q (z idx.1) idx.2.1 ∈ V := by
    intro idx
    obtain ⟨c, hc⟩ := hSpan idx.1 idx.2.1 idx.2.2
    have hEq :
        mcJetRow k m q (z idx.1) idx.2.1 = ∑ a : ιA, c a • pullRowA a := by
      ext s
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, pullRowA]
      exact (hc s).symm
    rw [hEq]
    exact Submodule.sum_mem V fun a _ =>
      Submodule.smul_mem V (c a) (Submodule.subset_span ⟨a, rfl⟩)
  let vSub : Idx → V := fun idx => ⟨mcJetRow k m q (z idx.1) idx.2.1, hMemV idx⟩
  have hLinSub : LinearIndependent K vSub := by
    have hComp : V.subtype ∘ vSub = fun idx : Idx => mcJetRow k m q (z idx.1) idx.2.1 := rfl
    exact LinearIndependent.of_comp V.subtype
      (hComp ▸ multicenter_taylorCone_rows_linearIndependent hq hz Bset)
  have hCardLeFinrank : Fintype.card Idx ≤ Module.finrank K V :=
    hLinSub.fintype_card_le_finrank
  have hFinrankLe : Module.finrank K V ≤ Fintype.card ιA :=
    finrank_range_le_card pullRowA
  have hCardSigma :
      Fintype.card Idx = ∑ j : Fin k, (minimalTaylorCone m q (Bset j)).card := by
    simp [Idx]
  rw [← hCardSigma]
  exact le_trans hCardLeFinrank hFinrankLe

/-! ## Section 3: Simplicial Expansion and Additive Exponential Multi-Center Row Budget -/

private def simplexLe (m B : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)).filter fun y => ∑ i, y i ≤ B

private lemma mem_simplexLe {m B : ℕ} {y : Fin m → ℕ} :
    y ∈ simplexLe m B ↔ ∑ i, y i ≤ B := by
  simp only [simplexLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : y i ≤ ∑ j, y j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma zero_mem_simplexLe (m B : ℕ) : (0 : Fin m → ℕ) ∈ simplexLe m B := by
  rw [mem_simplexLe]
  simp

private def multiIndexAdd {m : ℕ} (F G : Finset (Fin m → ℕ)) : Finset (Fin m → ℕ) :=
  (F ×ˢ G).image fun p => p.1 + p.2

private lemma mem_multiIndexAdd {m : ℕ} {F G : Finset (Fin m → ℕ)} {z : Fin m → ℕ} :
    z ∈ multiIndexAdd F G ↔ ∃ x ∈ F, ∃ y ∈ G, x + y = z := by
  simp only [multiIndexAdd, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, y, ⟨hx, hy⟩, hxy⟩

private lemma subset_multiIndexAdd_of_zero_mem {m : ℕ} {F G : Finset (Fin m → ℕ)}
    (h0 : (0 : Fin m → ℕ) ∈ G) :
    F ⊆ multiIndexAdd F G := fun x hx =>
  mem_multiIndexAdd.mpr ⟨x, hx, 0, h0, add_zero x⟩

private lemma multiIndexAdd_assoc {m : ℕ} (F G H : Finset (Fin m → ℕ)) :
    multiIndexAdd (multiIndexAdd F G) H = multiIndexAdd F (multiIndexAdd G H) := by
  ext z
  simp only [mem_multiIndexAdd]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, w, hw, rfl⟩
    exact ⟨x, hx, y + w, ⟨y, hy, w, hw, rfl⟩, (add_assoc x y w).symm⟩
  · rintro ⟨x, hx, v, ⟨y, hy, w, hw, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, w, hw, add_assoc x y w⟩

private lemma multiIndexAdd_subset_simplexLe {m B L : ℕ} {F G : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) (hG : G ⊆ simplexLe m L) :
    multiIndexAdd F G ⊆ simplexLe m (B + L) := by
  intro z hz
  rcases mem_multiIndexAdd.mp hz with ⟨x, hx, y, hy, rfl⟩
  have hxB := mem_simplexLe.mp (hF hx)
  have hyL := mem_simplexLe.mp (hG hy)
  rw [mem_simplexLe]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

private lemma multiIndexAdd_simplexLe_one (m L : ℕ) :
    multiIndexAdd (simplexLe m L) (simplexLe m 1) = simplexLe m (L + 1) := by
  apply Finset.Subset.antisymm
  · exact multiIndexAdd_subset_simplexLe Finset.Subset.rfl Finset.Subset.rfl
  · intro z hz
    rw [mem_simplexLe] at hz
    rw [mem_multiIndexAdd]
    by_cases hle : ∑ i, z i ≤ L
    · exact ⟨z, mem_simplexLe.mpr hle, 0, zero_mem_simplexLe m 1, add_zero z⟩
    · have hpos : 0 < ∑ i, z i := by omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      let x : Fin m → ℕ := Function.update z i₀ (z i₀ - 1)
      let y : Fin m → ℕ := Pi.single i₀ 1
      have hxy : x + y = z := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have hi₀_pos : 0 < z j := Nat.pos_of_ne_zero hi₀
          simp only [x, y, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [x, y, hj]
      have hy1 : y ∈ simplexLe m 1 := by
        rw [mem_simplexLe]; simp [y]
      have hxL : x ∈ simplexLe m L := by
        rw [mem_simplexLe]
        have hsum_eq : ∑ i, x i + ∑ i, y i = ∑ i, z i := by
          rw [← Finset.sum_add_distrib, ← Pi.add_def, hxy]
        have hsum_y : ∑ i, y i = 1 := by simp [y]
        omega
      exact ⟨x, hxL, y, hy1, hxy⟩

private def slice0 {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (k : ℕ) : Finset (Fin m → ℕ) :=
  (S.filter fun y => y 0 = k).image Fin.tail

private lemma mem_slice0 {m : ℕ} {S : Finset (Fin (m + 1) → ℕ)} {k : ℕ} {u : Fin m → ℕ} :
    u ∈ slice0 S k ↔ Fin.cons k u ∈ S := by
  simp only [slice0, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨hyS, hy0⟩, rfl⟩
    have hcons : Fin.cons k (Fin.tail y) = y := by
      rw [← hy0]; exact Fin.cons_self_tail y
    rwa [hcons]
  · intro hcons
    refine ⟨Fin.cons k u, ⟨hcons, by simp⟩, ?_⟩
    ext i; simp [Fin.tail]

private lemma card_eq_sum_card_slice0 {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (M : ℕ)
    (hM : ∀ y ∈ S, y 0 ≤ M) :
    S.card = ∑ k ∈ Finset.range (M + 1), (slice0 S k).card := by
  have hmaps : ∀ y ∈ S, y 0 ∈ Finset.range (M + 1) := fun y hy =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hM y hy))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [slice0]
  symm
  refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ htail => ?_
  rw [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
  rw [← Fin.cons_self_tail y₁, ← Fin.cons_self_tail y₂, hy₁.2, hy₂.2, htail]

private lemma card_multiIndexAdd_one_ge {m B : ℕ} {F : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) :
    (B + m + 1) * F.card ≤ (B + 1) * (multiIndexAdd F (simplexLe m 1)).card := by
  revert F; revert B
  induction m with
  | zero =>
    intro B F _
    by_cases hne : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hcard_F : F.card ≤ 1 := by
        have h1 : F.card ≤ (Finset.univ : Finset (Fin 0 → ℕ)).card := Finset.card_le_univ F
        simpa using h1
      have hcard_G : 1 ≤ (multiIndexAdd F (simplexLe 0 1)).card :=
        Finset.card_pos.mpr ⟨x₀, subset_multiIndexAdd_of_zero_mem (zero_mem_simplexLe 0 1) hx₀⟩
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  | succ m ih =>
    intro B F hF
    let G := multiIndexAdd F (simplexLe (m + 1) 1)
    have hG_sub : G ⊆ simplexLe (m + 1) (B + 1) :=
      multiIndexAdd_subset_simplexLe hF Finset.Subset.rfl
    have hF_y0 : ∀ y ∈ F, y 0 ≤ B := fun y hy => by
      have hsum := mem_simplexLe.mp (hF hy)
      rw [Fin.sum_univ_succ] at hsum; omega
    have hG_z0 : ∀ z ∈ G, z 0 ≤ B + 1 := fun z hz => by
      have hsum := mem_simplexLe.mp (hG_sub hz)
      rw [Fin.sum_univ_succ] at hsum; omega
    have hslice_sub : ∀ k ≤ B, slice0 F k ⊆ simplexLe m (B - k) := fun k _ u hu => by
      have hsum := mem_simplexLe.mp (hF (mem_slice0.mp hu))
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      rw [mem_simplexLe]; omega
    have hslice_stay :
        ∀ k ≤ B, multiIndexAdd (slice0 F k) (simplexLe m 1) ⊆ slice0 G k := by
      intro k _ w hw
      rcases mem_multiIndexAdd.mp hw with ⟨u, hu, v, hv, rfl⟩
      rw [mem_slice0] at hu ⊢
      rw [mem_multiIndexAdd]
      refine ⟨Fin.cons k u, hu, Fin.cons 0 v, ?_, ?_⟩
      · rw [mem_simplexLe, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
        exact mem_simplexLe.mp hv
      · ext j; refine Fin.cases (by simp) (fun _ => by simp) j
    have hslice_up : ∀ k ≤ B, slice0 F k ⊆ slice0 G (k + 1) := by
      intro k _ u hu
      rw [mem_slice0] at hu ⊢
      rw [mem_multiIndexAdd]
      refine ⟨Fin.cons k u, hu, Fin.cons 1 0, ?_, ?_⟩
      · rw [mem_simplexLe, Fin.sum_univ_succ]; simp
      · ext j; refine Fin.cases (by simp) (fun _ => by simp) j
    have hG_sum :
        (B + 1) * G.card =
          (∑ j ∈ Finset.range (B + 2), (B + 1 - j) * (slice0 G j).card) +
            ∑ j ∈ Finset.range (B + 2), j * (slice0 G j).card := by
      rw [card_eq_sum_card_slice0 G (B + 1) hG_z0, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ B + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hsplit : (B + 1 - j) + j = B + 1 := Nat.sub_add_cancel hj_le
      nlinarith
    have hpart1 :
        ∑ k ∈ Finset.range (B + 1), (B - k + m + 1) * (slice0 F k).card ≤
          ∑ j ∈ Finset.range (B + 2), (B + 1 - j) * (slice0 G j).card := by
      rw [Finset.sum_range_succ _ (B + 1)]
      simp only [Nat.sub_self, zero_mul, add_zero]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [show B + 1 - k = (B - k) + 1 by omega]
      exact (ih (hslice_sub k hk_le)).trans
        (Nat.mul_le_mul_left _ (Finset.card_le_card (hslice_stay k hk_le)))
    have hpart2 :
        ∑ k ∈ Finset.range (B + 1), (k + 1) * (slice0 F k).card ≤
          ∑ j ∈ Finset.range (B + 2), j * (slice0 G j).card := by
      rw [show B + 2 = (B + 1) + 1 by omega,
        Finset.sum_range_succ' (fun j => j * (slice0 G j).card) (B + 1), zero_mul, add_zero]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Nat.mul_le_mul_left (k + 1) (Finset.card_le_card (hslice_up k hk_le))
    have hF_sum :
        (B + (m + 1) + 1) * F.card =
          (∑ k ∈ Finset.range (B + 1), (B - k + m + 1) * (slice0 F k).card) +
            ∑ k ∈ Finset.range (B + 1), (k + 1) * (slice0 F k).card := by
      rw [card_eq_sum_card_slice0 F B hF_y0, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hcoef : (B - k + m + 1) + (k + 1) = B + (m + 1) + 1 := by omega
      nlinarith
    rw [hF_sum, hG_sum]
    exact Nat.add_le_add hpart1 hpart2

private lemma succ_mul_choose_add_eq (k m : ℕ) :
    (k + 1) * Nat.choose (k + 1 + m) m = (k + m + 1) * Nat.choose (k + m) m := by
  have h1 : Nat.choose (k + 1 + m) m = Nat.choose (k + m + 1) (k + 1) := by
    rw [show k + 1 + m = m + (k + 1) by omega, Nat.choose_symm_add]
    congr 1; omega
  have h2 : Nat.choose (k + m) m = Nat.choose (k + m) k := by
    rw [add_comm k m, Nat.choose_symm_add, add_comm m k]
  rw [h1, h2, Nat.add_one_mul_choose_eq, mul_comm]

private lemma card_add_simplex_mul_choose_ge {m B L : ℕ} {F : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) :
    F.card * Nat.choose (B + L + m) m ≤
      (multiIndexAdd F (simplexLe m L)).card * Nat.choose (B + m) m := by
  induction L with
  | zero =>
    simp only [Nat.add_zero]
    exact Nat.mul_le_mul_right _
      (Finset.card_le_card (subset_multiIndexAdd_of_zero_mem (zero_mem_simplexLe m 0)))
  | succ L ih =>
    let FL := multiIndexAdd F (simplexLe m L)
    have hFL_sub : FL ⊆ simplexLe m (B + L) :=
      multiIndexAdd_subset_simplexLe hF Finset.Subset.rfl
    have hstep := card_multiIndexAdd_one_ge hFL_sub
    have hassoc :
        multiIndexAdd FL (simplexLe m 1) = multiIndexAdd F (simplexLe m (L + 1)) := by
      dsimp only [FL]
      rw [multiIndexAdd_assoc, multiIndexAdd_simplexLe_one]
    rw [hassoc] at hstep
    have habs := succ_mul_choose_add_eq (B + L) m
    rw [show B + (L + 1) + m = (B + L) + 1 + m by omega]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (B + L))
    calc
      (B + L + 1) * (F.card * Nat.choose (B + L + 1 + m) m)
        = F.card * ((B + L + 1) * Nat.choose (B + L + 1 + m) m) := by ring
      _ = F.card * ((B + L + m + 1) * Nat.choose (B + L + m) m) := by rw [habs]
      _ = (B + L + m + 1) * (F.card * Nat.choose (B + L + m) m) := by ring
      _ ≤ (B + L + m + 1) * (FL.card * Nat.choose (B + m) m) := Nat.mul_le_mul_left _ ih
      _ = ((B + L + m + 1) * FL.card) * Nat.choose (B + m) m := by ring
      _ ≤ ((B + L + 1) * (multiIndexAdd F (simplexLe m (L + 1))).card) * Nat.choose (B + m) m :=
          Nat.mul_le_mul_right _ hstep
      _ = (B + L + 1) * ((multiIndexAdd F (simplexLe m (L + 1))).card * Nat.choose (B + m) m) := by
          ring

private lemma choose_mul_pow_le {m B L M : ℕ} (hM : B + m ≤ M) :
    Nat.choose (B + m) m * (M + L) ^ m ≤ Nat.choose (B + L + m) m * M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih (by omega : B + m ≤ M)
    have h1 : (m + 1) * Nat.choose (B + (m + 1)) (m + 1) =
        (B + m + 1) * Nat.choose (B + m) m := by
      rw [show B + (m + 1) = (B + m) + 1 by omega, mul_comm (m + 1), ← Nat.add_one_mul_choose_eq]
    have h2 : (m + 1) * Nat.choose (B + L + (m + 1)) (m + 1) =
        (B + L + m + 1) * Nat.choose (B + L + m) m := by
      rw [show B + L + (m + 1) = (B + L + m) + 1 by omega, mul_comm (m + 1),
        ← Nat.add_one_mul_choose_eq]
    have hlin : (B + m + 1) * (M + L) ≤ (B + L + m + 1) * M := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    calc
      (m + 1) * (Nat.choose (B + (m + 1)) (m + 1) * (M + L) ^ (m + 1))
        = ((m + 1) * Nat.choose (B + (m + 1)) (m + 1)) * (M + L) ^ m * (M + L) := by
          rw [pow_succ]; ring
      _ = (B + m + 1) * (Nat.choose (B + m) m * (M + L) ^ m) * (M + L) := by
          rw [h1]; ring
      _ ≤ (B + m + 1) * (Nat.choose (B + L + m) m * M ^ m) * (M + L) :=
          Nat.mul_le_mul_right (M + L) (Nat.mul_le_mul_left (B + m + 1) hih)
      _ = ((B + m + 1) * (M + L)) * (Nat.choose (B + L + m) m * M ^ m) := by ring
      _ ≤ ((B + L + m + 1) * M) * (Nat.choose (B + L + m) m * M ^ m) :=
          Nat.mul_le_mul_right _ hlin
      _ = ((B + L + m + 1) * Nat.choose (B + L + m) m) * M ^ (m + 1) := by
          rw [pow_succ]; ring
      _ = (m + 1) * (Nat.choose (B + L + (m + 1)) (m + 1) * M ^ (m + 1)) := by
          rw [← h2]; ring

private lemma card_add_simplex_mul_pow_ge {m B L : ℕ} {F : Finset (Fin m → ℕ)}
    (hF : F ⊆ simplexLe m B) :
    F.card * (B + L + m) ^ m ≤ (multiIndexAdd F (simplexLe m L)).card * (B + m) ^ m := by
  have h1 := card_add_simplex_mul_choose_ge (L := L) hF
  have h2 := choose_mul_pow_le (m := m) (B := B) (L := L) (M := B + m) le_rfl
  have hpos : 0 < Nat.choose (B + L + m) m := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    Nat.choose (B + L + m) m * (F.card * (B + L + m) ^ m)
      = (F.card * Nat.choose (B + L + m) m) * (B + L + m) ^ m := by ring
    _ ≤ ((multiIndexAdd F (simplexLe m L)).card * Nat.choose (B + m) m) * (B + L + m) ^ m :=
        Nat.mul_le_mul_right _ h1
    _ = (multiIndexAdd F (simplexLe m L)).card * (Nat.choose (B + m) m * (B + m + L) ^ m) := by
        rw [show B + L + m = B + m + L by omega]; ring
    _ ≤ (multiIndexAdd F (simplexLe m L)).card * (Nat.choose (B + L + m) m * (B + m) ^ m) :=
        Nat.mul_le_mul_left _ h2
    _ = Nat.choose (B + L + m) m * ((multiIndexAdd F (simplexLe m L)).card * (B + m) ^ m) := by
        ring

/-- Normalized average `Q`-adic valuation gain
`avgValuationGain m q Bset = (∑_{β ∈ Bset} (D - ∑_i β_i)) / (D * #Bset) ∈ (0, 1]`
per auxiliary row of `Bset` (`D = paramD m q = (m + 1) * q`). -/
noncomputable def avgValuationGain (m q : ℕ) (Bset : Finset (Fin m → ℕ)) : ℝ :=
  (∑ β ∈ Bset, ((paramD m q : ℝ) - ∑ i : Fin m, (β i : ℝ))) /
    ((paramD m q : ℝ) * (Bset.card : ℝ))

theorem avgValuationGain_bounds {m q : ℕ} (hq : 1 ≤ q)
    {Bset : Finset (Fin m → ℕ)} (hB_ne : Bset.Nonempty)
    (hB_lt : ∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q) :
    0 < avgValuationGain m q Bset ∧ avgValuationGain m q Bset ≤ 1 := by
  set D := paramD m q
  have hD_pos : 0 < D := by
    dsimp only [D, paramD]; exact Nat.mul_pos (Nat.succ_pos m) hq
  have hDr_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hcard_pos : (0 : ℝ) < (Bset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB_ne
  unfold avgValuationGain
  constructor
  · refine div_pos (Finset.sum_pos (fun β hβ => ?_) hB_ne) (mul_pos hDr_pos hcard_pos)
    have hlt : (∑ i : Fin m, (β i : ℝ)) < (D : ℝ) := by
      have : ((∑ i : Fin m, β i : ℕ) : ℝ) < (D : ℝ) := by exact_mod_cast hB_lt β hβ
      simpa using this
    linarith
  · rw [div_le_one (mul_pos hDr_pos hcard_pos)]
    calc
      ∑ β ∈ Bset, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))
        ≤ ∑ _β ∈ Bset, (D : ℝ) := Finset.sum_le_sum fun β _ => by
          have hnn : (0 : ℝ) ≤ ∑ i : Fin m, (β i : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      _ = (D : ℝ) * (Bset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Order-zero (`r = 0`) slice `{ν ∈ ℕ^m : (0, ν) ∈ minimalTaylorCone m q Bset}` of a center's
Taylor cone. -/
def zeroOrderTaylorCone (m q : ℕ) (Bset : Finset (Fin m → ℕ)) : Finset (Fin m → ℕ) :=
  (multiIndicesLe m (paramD m q)).filter fun ν => ((0 : ℕ), ν) ∈ minimalTaylorCone m q Bset

lemma mem_zeroOrderTaylorCone_iff {m q : ℕ} (hq : 1 ≤ q) {Bset : Finset (Fin m → ℕ)}
    {ν : Fin m → ℕ} :
    ν ∈ zeroOrderTaylorCone m q Bset ↔ ((0 : ℕ), ν) ∈ minimalTaylorCone m q Bset := by
  simp only [zeroOrderTaylorCone, Finset.mem_filter, mem_multiIndicesLe]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hpA := (mem_minimalTaylorCone_iff.mp h).1
  have hwt := (mem_AIndex_iff hq).mp hpA
  omega

lemma card_zeroOrderTaylorCone_le {m q : ℕ} (Bset : Finset (Fin m → ℕ)) :
    (zeroOrderTaylorCone m q Bset).card ≤ (minimalTaylorCone m q Bset).card := by
  refine Finset.card_le_card_of_injOn (fun ν => ((0 : ℕ), ν))
    (fun ν hν => ?_) (fun _ _ _ _ heq => (Prod.mk.inj heq).2)
  rw [Finset.mem_coe] at hν ⊢
  exact (Finset.mem_filter.mp hν).2

/-- Exponential lower bound on the cardinality of a single center's order-zero (`r = 0`)
Taylor-cone slice `zeroOrderTaylorCone m q Bset`. -/
theorem zeroOrderTaylorCone_card_ge {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {Bset : Finset (Fin m → ℕ)} (hB_ne : Bset.Nonempty)
    (hB_lt : ∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q) :
    let α := avgValuationGain m q Bset
    (α / 4) * Real.exp (α * (m : ℝ) / 3) * (Bset.card : ℝ) ≤
      ((zeroOrderTaylorCone m q Bset).card : ℝ) := by
  intro α
  have hq1 : 1 ≤ q := by omega
  obtain ⟨hα_pos, hα_le1⟩ := avgValuationGain_bounds hq1 hB_ne hB_lt
  set D := paramD m q
  have hD_ge4 : 4 ≤ D := by dsimp only [D, paramD]; nlinarith
  have hDr_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hBcard_pos : (0 : ℝ) < (Bset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB_ne
  let Bhigh : Finset (Fin m → ℕ) :=
    Bset.filter fun β => (α / 2) * (D : ℝ) ≤ (D : ℝ) - ∑ i : Fin m, (β i : ℝ)
  let Blow : Finset (Fin m → ℕ) :=
    Bset.filter fun β => ¬ ((α / 2) * (D : ℝ) ≤ (D : ℝ) - ∑ i : Fin m, (β i : ℝ))
  have hmarkov : (α / 2) * (Bset.card : ℝ) ≤ (Bhigh.card : ℝ) := by
    have hsum_eq :
        (∑ β ∈ Bset, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) =
          α * ((D : ℝ) * (Bset.card : ℝ)) := by
      dsimp only [α, avgValuationGain]
      exact (div_mul_cancel₀ _ (mul_pos hDr_pos hBcard_pos).ne').symm
    have hsplit :
        (∑ β ∈ Bset, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) =
          (∑ β ∈ Bhigh, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) +
            (∑ β ∈ Blow, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not Bset _ _).symm
    have hhigh_le :
        (∑ β ∈ Bhigh, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) ≤ (Bhigh.card : ℝ) * (D : ℝ) := by
      calc
        (∑ β ∈ Bhigh, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ)))
          ≤ ∑ _β ∈ Bhigh, (D : ℝ) := Finset.sum_le_sum fun β _ => by
              have : (0 : ℝ) ≤ ∑ i : Fin m, (β i : ℝ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
        _ = (Bhigh.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlow_le :
        (∑ β ∈ Blow, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) ≤
          (Bset.card : ℝ) * ((α / 2) * (D : ℝ)) := by
      calc
        (∑ β ∈ Blow, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ)))
          ≤ ∑ _β ∈ Blow, ((α / 2) * (D : ℝ)) := Finset.sum_le_sum fun β hβ => by
              have hnot := (Finset.mem_filter.mp hβ).2
              linarith
        _ = (Blow.card : ℝ) * ((α / 2) * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Bset.card : ℝ) * ((α / 2) * (D : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Bset)
    have hcomb : (α / 2) * (Bset.card : ℝ) * (D : ℝ) ≤ (Bhigh.card : ℝ) * (D : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hcomb hDr_pos
  let C_ceil : ℕ := Nat.ceil ((α / 2) * (D : ℝ))
  have hC_pos : 1 ≤ C_ceil :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hC_le : C_ceil ≤ D - 1 := by
    have hhalf : (α / 2) * (D : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by
      have hD4_r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge4
      have hsub_cast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub_cast]; nlinarith
    exact Nat.ceil_le.mpr hhalf
  let L : ℕ := C_ceil - 1
  let B_cap : ℕ := D - 1 - L
  have hBL_eq : B_cap + L = D - 1 := by dsimp only [B_cap, L]; omega
  have hBhigh_sub : Bhigh ⊆ simplexLe m B_cap := by
    intro β hβ
    have hfilt := (Finset.mem_filter.mp hβ).2
    have hβ_lt : ∑ i : Fin m, β i < D := hB_lt β (Finset.mem_filter.mp hβ).1
    have hdiff_cast :
        ((D - ∑ i : Fin m, β i : ℕ) : ℝ) = (D : ℝ) - ∑ i : Fin m, (β i : ℝ) := by
      rw [Nat.cast_sub hβ_lt.le, Nat.cast_sum]
    have hceil_le : C_ceil ≤ D - ∑ i : Fin m, β i :=
      Nat.ceil_le.mpr (hdiff_cast ▸ hfilt)
    rw [mem_simplexLe]; dsimp only [B_cap, L]; omega
  have hinj_cone :
      (multiIndexAdd Bhigh (simplexLe m L)).card ≤ (zeroOrderTaylorCone m q Bset).card := by
    refine Finset.card_le_card fun ν hν => ?_
    rw [mem_zeroOrderTaylorCone_iff hq1]
    rcases mem_multiIndexAdd.mp hν with ⟨β, hβ_high, η, hη, rfl⟩
    rw [mem_minimalTaylorCone_iff]
    refine ⟨?_, β, (Finset.mem_filter.mp hβ_high).1, fun i => Nat.le_add_right (β i) (η i)⟩
    rw [mem_AIndex_iff hq1]
    have hβ_le := mem_simplexLe.mp (hBhigh_sub hβ_high)
    have hη_le := mem_simplexLe.mp hη
    simp only [mul_zero, zero_add, Pi.add_apply, Finset.sum_add_distrib]
    omega
  have hexp_nat := card_add_simplex_mul_pow_ge (L := L) hBhigh_sub
  rw [hBL_eq] at hexp_nat
  have hexp_real :
      (Bhigh.card : ℝ) * ((D - 1 + m : ℕ) : ℝ) ^ m ≤
        ((zeroOrderTaylorCone m q Bset).card : ℝ) * ((B_cap + m : ℕ) : ℝ) ^ m := by
    have h1 : (Bhigh.card : ℝ) * ((D - 1 + m : ℕ) : ℝ) ^ m ≤
        ((multiIndexAdd Bhigh (simplexLe m L)).card : ℝ) * ((B_cap + m : ℕ) : ℝ) ^ m := by
      exact_mod_cast hexp_nat
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hinj_cone) (by positivity))
  have hDm_pos : (0 : ℝ) < ((D - 1 + m : ℕ) : ℝ) := by
    have : 0 < D - 1 + m := by omega
    exact_mod_cast this
  let u : ℝ := (L : ℝ) / ((D - 1 + m : ℕ) : ℝ)
  have h1_sub_u : 1 - u = ((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ) := by
    dsimp only [u]
    rw [sub_div' hDm_pos.ne', one_mul]
    congr 1
    have hnat : B_cap + m + L = D - 1 + m := by omega
    have hcast : ((B_cap + m : ℕ) : ℝ) + (L : ℝ) = ((D - 1 + m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hratio_le_exp :
      (((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * u) := by
    have hle : ((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ) ≤ Real.exp (-u) := by
      rw [← h1_sub_u]
      linarith [Real.add_one_le_exp (-u)]
    calc
      (((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ)) ^ m
        ≤ (Real.exp (-u)) ^ m := pow_le_pow_left₀ (by positivity) hle m
      _ = Real.exp (-(m : ℝ) * u) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_mu_le :
      Real.exp ((m : ℝ) * u) * (Bhigh.card : ℝ) ≤ ((zeroOrderTaylorCone m q Bset).card : ℝ) := by
    have hdiv :
        (Bhigh.card : ℝ) ≤
          ((zeroOrderTaylorCone m q Bset).card : ℝ) *
            (((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ)) ^ m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hDm_pos m)]
      exact hexp_real
    have h1 := hdiv.trans (mul_le_mul_of_nonneg_left hratio_le_exp (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((m : ℝ) * u)).le
    have hexp1 : Real.exp ((m : ℝ) * u) * Real.exp (-(m : ℝ) * u) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hcancel :
        Real.exp ((m : ℝ) * u) *
            (((zeroOrderTaylorCone m q Bset).card : ℝ) * Real.exp (-(m : ℝ) * u)) =
          ((zeroOrderTaylorCone m q Bset).card : ℝ) := by
      rw [show Real.exp ((m : ℝ) * u) *
          (((zeroOrderTaylorCone m q Bset).card : ℝ) * Real.exp (-(m : ℝ) * u)) =
        ((zeroOrderTaylorCone m q Bset).card : ℝ) *
          (Real.exp ((m : ℝ) * u) * Real.exp (-(m : ℝ) * u)) by ring,
        hexp1, mul_one]
    rwa [hcancel] at hmul
  have hmu_ge : α * (m : ℝ) / 3 - 1 / 2 ≤ (m : ℝ) * u := by
    have hL_ge : (α / 2) * (D : ℝ) - 1 ≤ (L : ℝ) := by
      have hC_ge : (α / 2) * (D : ℝ) ≤ (C_ceil : ℝ) := Nat.le_ceil _
      have hL_cast : (L : ℝ) = (C_ceil : ℝ) - 1 := by
        dsimp only [L]; rw [Nat.cast_sub hC_pos, Nat.cast_one]
      linarith
    have hD_ge_2m : 2 * (m + 1) ≤ D := by dsimp only [D, paramD]; nlinarith
    have hDm_le : ((D - 1 + m : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (D : ℝ) := by
      have hnat : 2 * (D - 1 + m) ≤ 3 * D := by omega
      have hcast : (2 : ℝ) * ((D - 1 + m : ℕ) : ℝ) ≤ 3 * (D : ℝ) := by exact_mod_cast hnat
      linarith
    have hm_div_le : (m : ℝ) / ((D - 1 + m : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hDm_pos]
      have hnat : 2 * m ≤ D - 1 + m := by omega
      have hcast : (2 : ℝ) * (m : ℝ) ≤ ((D - 1 + m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hmain_div :
        α * (m : ℝ) / 3 ≤ (m : ℝ) * ((α / 2) * (D : ℝ)) / ((D - 1 + m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDm_pos]
      have h1 := mul_le_mul_of_nonneg_left hDm_le (by positivity : 0 ≤ α * (m : ℝ) / 3)
      linarith
    dsimp only [u]
    have hrw :
        (m : ℝ) * (((α / 2) * (D : ℝ) - 1) / ((D - 1 + m : ℕ) : ℝ)) ≤
          (m : ℝ) * ((L : ℝ) / ((D - 1 + m : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_ge hDm_pos.le) (Nat.cast_nonneg m)
    have hsplit_rhs :
        (m : ℝ) * (((α / 2) * (D : ℝ) - 1) / ((D - 1 + m : ℕ) : ℝ)) =
          (m : ℝ) * ((α / 2) * (D : ℝ)) / ((D - 1 + m : ℕ) : ℝ) -
            (m : ℝ) / ((D - 1 + m : ℕ) : ℝ) := by ring
    linarith
  have hexp_half : (1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3) ≤ Real.exp ((m : ℝ) * u) := by
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    calc
      (1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3)
        ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hhalf_le (Real.exp_pos _).le
      _ = Real.exp (α * (m : ℝ) / 3 - 1 / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((m : ℝ) * u) := Real.exp_le_exp.mpr hmu_ge
  calc
    (α / 4) * Real.exp (α * (m : ℝ) / 3) * (Bset.card : ℝ)
      = ((1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3)) * ((α / 2) * (Bset.card : ℝ)) := by ring
    _ ≤ Real.exp ((m : ℝ) * u) * (Bhigh.card : ℝ) :=
        mul_le_mul hexp_half hmarkov (by positivity) (Real.exp_pos _).le
    _ ≤ ((zeroOrderTaylorCone m q Bset).card : ℝ) := hexp_mu_le

/-- Exponential lower bound on the cardinality of a single center's `minimalTaylorCone`. -/
theorem minimalTaylorCone_card_ge {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {Bset : Finset (Fin m → ℕ)} (hB_ne : Bset.Nonempty)
    (hB_lt : ∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q) :
    let α := avgValuationGain m q Bset
    (α / 4) * Real.exp (α * (m : ℝ) / 3) * (Bset.card : ℝ) ≤
      ((minimalTaylorCone m q Bset).card : ℝ) := by
  intro α
  exact (zeroOrderTaylorCone_card_ge hm hq hB_ne hB_lt).trans
    (by exact_mod_cast card_zeroOrderTaylorCone_le Bset)

/-- **Unconditional Additive Multi-Center Exponential Row-Budget Theorem**:
For `1 ≤ m`, `2 ≤ q`, injective centers `z : Fin k → K`, per-center shift families
`Bset : Fin k → Finset (Fin m → ℕ)` each of cardinality `N₁ ≥ 1` (`∀ β ∈ Bset j, ∑ i, β i < paramD m q`),
and any base row family `rowA : ιA → Grid → K` spanning all multi-center Taylor-cone jets along
`emb : MCGrid k m q → Grid`, `multicenter_coprime_jet_dvd` forces the additive row-ratio lower bound
`∑ j : Fin k, (avgValuationGain m q (Bset j) / 4) *
  Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3) ≤
    (Fintype.card ιA : ℝ) / (N₁ : ℝ)`. -/
theorem multicenter_rowReduction_additive_row_budget {K : Type*} [Field K]
    {k m q N₁ : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {z : Fin k → K} (hz : Function.Injective z)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    {Grid ιA : Type*} [Fintype ιA]
    (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K)
    (hSpan : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∃ c : ιA → K, ∀ s : MCGrid k m q,
        ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s) :
    (∑ j : Fin k,
        (avgValuationGain m q (Bset j) / 4) *
          Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3)) ≤
      (Fintype.card ιA : ℝ) / (N₁ : ℝ) := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN₁)
  have hConeSumNat :
      (∑ j : Fin k, (minimalTaylorCone m q (Bset j)).card) ≤ Fintype.card ιA :=
    multicenter_rowSpan_card_ge_sum_cones (by omega : 1 ≤ q) hz Bset emb rowA hSpan
  have hConeSumReal :
      (∑ j : Fin k, ((minimalTaylorCone m q (Bset j)).card : ℝ)) ≤ (Fintype.card ιA : ℝ) := by
    exact_mod_cast hConeSumNat
  rw [le_div_iff₀ hN₁_pos, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hConeSumReal
  have hNe : (Bset j).Nonempty := Finset.card_pos.mp (by rw [hB_card j]; omega)
  have hCardJ := minimalTaylorCone_card_ge hm hq hNe (hB_lt j)
  dsimp only at hCardJ
  rwa [hB_card j] at hCardJ

end TruthMines.MultiCenterPadeDeterminantBarriers
