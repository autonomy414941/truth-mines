-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.ColonChildFiber
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.QBinomIdentities

/-!
# Two-State `: ϖ` Markov Generating-Function Recurrence and All-Rank Formal Power Series

Aggregates the `: ϖ` child fiber counts `childFiberCard_jump_and_flat` across all finite-colength
polynomial ideals `J ◁ R[X]` to evaluate the weighted generating series
`S_d(e) = ∑_{m = 0}^e mk (weightedPolyIdealSum R d · m)` in `PowerSeries ℂ`, and combines this
evaluation with `averagedReducedIdealSeries_eq`, `averagedIdealSeries_eq`, and Pascal's `q`-binomial
recurrence `qBinom_succ_succ` to prove the exact all-rank formal power-series identity:

`(∏_{j = 2}^n (1 - X^j)) * mk (averagedLocalReducedIdealCoeff R n c rep) =
  ↑((∏_{r = 1}^{n - 1} (1 - C(q⁻¹) X^r)) * qBinomPoly e (n - 1))`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open scoped BigOperators Classical Polynomial

/-! ### 1. Polynomial Lift of `qBinom` and Numerator Polynomial `localReducedIdealNumPoly` -/

/-- The Gaussian `q`-binomial polynomial `[e + m choose m]_X ∈ ℂ[X]`. -/
def qBinomPoly (e m : ℕ) : ℂ[X] :=
  ∑ d ∈ simplexFinset e m, (Polynomial.X : ℂ[X]) ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)

@[simp]
theorem eval_qBinomPoly (e m : ℕ) (x : ℂ) :
    (qBinomPoly e m).eval x = qBinom e m x := by
  unfold qBinomPoly
  rw [qBinom_eq_sum_simplex, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X]

@[simp]
theorem qBinomPoly_zero_left (m : ℕ) : qBinomPoly 0 m = 1 := by
  apply Polynomial.funext
  intro x
  rw [eval_qBinomPoly, qBinom_zero_left, Polynomial.eval_one]

@[simp]
theorem qBinomPoly_zero_right (e : ℕ) : qBinomPoly e 0 = 1 := by
  apply Polynomial.funext
  intro x
  rw [eval_qBinomPoly, qBinom_zero_right, Polynomial.eval_one]

theorem qBinomPoly_succ_succ (e m : ℕ) :
    qBinomPoly (e + 1) (m + 1) =
      qBinomPoly (e + 1) m + (Polynomial.X : ℂ[X]) ^ (m + 1) * qBinomPoly e (m + 1) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_qBinomPoly]
  exact qBinom_succ_succ e m x

/-- Numerator polynomial `(∏_{r = 1}^m (1 - q⁻¹ X^r)) * [e + m choose m]_X ∈ ℂ[X]` of the
all-rank local averaged reduced ideal generating series (with `m = n - 1`). -/
def localReducedIdealNumPoly (q e m : ℕ) : ℂ[X] :=
  (∏ r ∈ Finset.Icc 1 m, (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)) *
    qBinomPoly e m

theorem eval_localReducedIdealNumPoly (q e m : ℕ) (x : ℂ) :
    (localReducedIdealNumPoly q e m).eval x =
      (∏ r ∈ Finset.Icc 1 m, (1 - (q : ℂ)⁻¹ * x ^ r)) * qBinom e m x := by
  unfold localReducedIdealNumPoly
  rw [Polynomial.eval_mul, eval_qBinomPoly, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-! ### 2. Base Case `d = 0` of `weightedPolyIdealSum` -/

theorem weightedPolyIdealSum_zero (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (k m : ℕ) :
    weightedPolyIdealSum R 0 k m = if k = 0 ∧ m = 0 then 1 else 0 := by
  unfold weightedPolyIdealSum
  let q := residueCard R
  have hq1 : 1 < q := by unfold q residueCard; exact Finite.one_lt_card
  have hcard_top : Nat.card (R[X] ⧸ (⊤ : Ideal R[X])) = q ^ 0 := by
    have : Subsingleton (R[X] ⧸ (⊤ : Ideal R[X])) := Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [pow_zero]
    exact Nat.card_unique
  have hdeg_top : monicDeg (⊤ : Ideal R[X]) = 0 :=
    (monicDeg_eq_zero_iff_eq_top hcard_top).mpr rfl
  have hcv_top : constVal (⊤ : Ideal R[X]) = 0 := by
    refine constVal_eq_of_evalZeroIdeal_eq hcard_top ?_
    rw [pow_zero, Ideal.one_eq_top, Ideal.eq_top_iff_one]
    exact mem_evalZeroIdeal_iff.mpr ⟨1, Submodule.mem_top, Polynomial.eval_one⟩
  by_cases hkm : k = 0 ∧ m = 0
  · rcases hkm with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, CharP.cast_eq_zero, sub_self, zpow_zero, mul_one]
    have hcard1 :
        Nat.card {J : Ideal R[X] //
          Nat.card (R[X] ⧸ J) = q ^ 0 ∧ monicDeg J ≤ 0 ∧ constVal J = 0} = 1 := by
      have heq_unit :
          {J : Ideal R[X] //
            Nat.card (R[X] ⧸ J) = q ^ 0 ∧ monicDeg J ≤ 0 ∧ constVal J = 0} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨⊤, ⟨hcard_top, le_of_eq hdeg_top, hcv_top⟩⟩
          left_inv := fun J => by
            apply Subtype.ext
            have hd0 : monicDeg J.1 = 0 := Nat.eq_zero_of_le_zero J.2.2.1
            exact ((monicDeg_eq_zero_iff_eq_top J.2.1).mp hd0).symm
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq_unit, Nat.card_unique]
    dsimp only [q] at hcard1
    rw [hcard1, Nat.cast_one]
  · simp only [hkm, ↓reduceIte]
    have hempty :
        IsEmpty {J : Ideal R[X] //
          Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ 0 ∧ constVal J = m} := by
      refine ⟨fun J => hkm ?_⟩
      have hd0 : monicDeg J.1 = 0 := Nat.eq_zero_of_le_zero J.2.2.1
      have hJtop : J.1 = ⊤ := (monicDeg_eq_zero_iff_eq_top J.2.1).mp hd0
      have hk0 : k = 0 := by
        have hc := J.2.1
        rw [hJtop, hcard_top] at hc
        by_contra hkne
        have hgt : q ^ 0 < (residueCard R) ^ k := Nat.pow_lt_pow_right hq1 (by omega)
        dsimp only [q] at hgt hc
        omega
      have hm0 : m = 0 := by
        have hm_eq := J.2.2.2
        rw [hJtop, hcv_top] at hm_eq
        exact hm_eq.symm
      exact ⟨hk0, hm0⟩
    rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zero_mul]

/-- Cumulative weighted polynomial-ideal generating series
`S_d(e) = ∑_{m = 0}^e mk (weightedPolyIdealSum R d · m) ∈ PowerSeries ℂ`. -/
def weightedSumSeries (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (d e : ℕ) : PowerSeries ℂ :=
  ∑ m ∈ Finset.range (e + 1),
    PowerSeries.mk (fun k => weightedPolyIdealSum R d k m)

theorem weightedSumSeries_zero (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (e : ℕ) :
    weightedSumSeries R 0 e = 1 := by
  ext k
  unfold weightedSumSeries
  rw [map_sum]
  simp only [PowerSeries.coeff_mk, weightedPolyIdealSum_zero]
  by_cases hk : k = 0
  · subst hk
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one,
      Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      simp [hm0]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ e))).elim
  · rw [PowerSeries.coeff_one]
    simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp

/-! ### 3. Two-State `: ϖ` Markov Recurrence for `weightedPolyIdealSum` -/

/-- Canonical ring embedding `ℂ[X] →+* PowerSeries ℂ` sending `X ↦ PowerSeries.X`. -/
def polyToPowerSeries : ℂ[X] →+* PowerSeries ℂ :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

@[simp]
theorem polyToPowerSeries_X : polyToPowerSeries (Polynomial.X : ℂ[X]) = PowerSeries.X :=
  Polynomial.eval₂_X _ _

@[simp]
theorem polyToPowerSeries_C (c : ℂ) : polyToPowerSeries (Polynomial.C c) = PowerSeries.C c :=
  Polynomial.eval₂_C _ _

@[simp]
theorem coeff_polyToPowerSeries (p : ℂ[X]) (k : ℕ) :
    PowerSeries.coeff k (polyToPowerSeries p) = p.coeff k := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
  rw [map_sum, map_sum]
  simp only [map_mul, map_pow, polyToPowerSeries_C, polyToPowerSeries_X,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      have hne : k ≠ m := hmk.symm
      simp [hne]
    · intro hnot; exact (hnot hk).elim
  · rw [Finset.sum_eq_zero]
    · symm
      exact Polynomial.notMem_support_iff.mp hk
    · intro m hm
      have hne : k ≠ m := fun h => hk (h ▸ hm)
      simp [hne]

private lemma coeff_X_pow_mul_series (D : ℕ) (g : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℂ) ^ D * g) =
      if D ≤ k then PowerSeries.coeff (k - D) g else 0 := by
  induction D generalizing k with
  | zero => simp
  | succ D ih =>
    rw [pow_succ', mul_assoc]
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, ih k]
      by_cases hDk : D ≤ k
      · have h1 : D + 1 ≤ k + 1 := by omega
        simp only [hDk, h1, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
      · have h1 : ¬ D + 1 ≤ k + 1 := by omega
        simp only [hDk, h1, ↓reduceIte]

private def allCount (R : Type*) [CommRing R] [IsLocalRing R] (d k m : ℕ) : ℕ :=
  Nat.card {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ d ∧ constVal J = m}

private def jumpCount {R : Type*} [CommRing R] [IsLocalRing R] (ϖ : R) (D k m : ℕ) : ℕ :=
  Nat.card {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = D ∧ constVal J = m ∧
      constVal J = constVal (colonUniformizer ϖ J) + 1}

private def flatCount {R : Type*} [CommRing R] [IsLocalRing R] (ϖ : R) (D k m : ℕ) : ℕ :=
  Nat.card {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = D ∧ constVal J = m ∧
      constVal J = constVal (colonUniformizer ϖ J)}

private lemma allCount_succ_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) (d k m : ℕ) :
    allCount R (d + 1) k m =
      allCount R d k m + jumpCount ϖ (d + 1) k m + flatCount ϖ (d + 1) k m := by
  let q := residueCard R
  have : Finite {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ d + 1} :=
    finite_polyIdeals_of_card_monicDeg k (d + 1)
  let All1 := {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ d + 1 ∧ constVal J = m}
  let All0 := {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ d ∧ constVal J = m}
  let Jump := {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J = d + 1 ∧ constVal J = m ∧
      constVal J = constVal (colonUniformizer ϖ J) + 1}
  let Flat := {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J = d + 1 ∧ constVal J = m ∧
      constVal J = constVal (colonUniformizer ϖ J)}
  have : Finite All1 := Finite.of_injective
    (fun J : All1 => (⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩ :
      {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ d + 1}))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have : Finite All0 := Finite.of_injective
    (fun J : All0 => (⟨J.1, ⟨J.2.1, Nat.le_succ_of_le J.2.2.1, J.2.2.2⟩⟩ : All1))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have : Finite Jump := Finite.of_injective
    (fun J : Jump => (⟨J.1, ⟨J.2.1, le_of_eq J.2.2.1, J.2.2.2.1⟩⟩ : All1))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have : Finite Flat := Finite.of_injective
    (fun J : Flat => (⟨J.1, ⟨J.2.1, le_of_eq J.2.2.1, J.2.2.2.1⟩⟩ : All1))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have hequiv : All1 ≃ ((All0 ⊕ Jump) ⊕ Flat) :=
    { toFun := fun J =>
        if hle : monicDeg J.1 ≤ d then
          Sum.inl (Sum.inl ⟨J.1, ⟨J.2.1, hle, J.2.2.2⟩⟩)
        else if hjump : constVal J.1 = constVal (colonUniformizer ϖ J.1) + 1 then
          Sum.inl (Sum.inr ⟨J.1, ⟨J.2.1, by have := J.2.2.1; omega, J.2.2.2, hjump⟩⟩)
        else
          Sum.inr ⟨J.1, ⟨J.2.1, by have := J.2.2.1; omega, J.2.2.2, by
            have hp := colonUniformizer_props_of_card hϖ J.2.1
            have h1 := hp.2.2.2.1
            have h2 := hp.2.2.2.2
            omega⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl (Sum.inl J) => ⟨J.1, ⟨J.2.1, Nat.le_succ_of_le J.2.2.1, J.2.2.2⟩⟩
        | Sum.inl (Sum.inr J) => ⟨J.1, ⟨J.2.1, le_of_eq J.2.2.1, J.2.2.2.1⟩⟩
        | Sum.inr J => ⟨J.1, ⟨J.2.1, le_of_eq J.2.2.1, J.2.2.2.1⟩⟩
      left_inv := fun J => by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with (J | J) | J
        · dsimp only
          have hle := J.2.2.1
          simp [hle]
        · dsimp only
          have hnot_le : ¬ monicDeg J.1 ≤ d := by have := J.2.2.1; omega
          have hjump := J.2.2.2.2
          simp [hnot_le, hjump]
        · dsimp only
          have hnot_le : ¬ monicDeg J.1 ≤ d := by have := J.2.2.1; omega
          have hnot_jump : ¬ constVal J.1 = constVal (colonUniformizer ϖ J.1) + 1 := by
            have := J.2.2.2.2; omega
          simp [hnot_le, hnot_jump] }
  unfold allCount jumpCount flatCount
  have hc := Nat.card_congr hequiv
  rw [Nat.card_sum, Nat.card_sum] at hc
  exact hc

private lemma jumpCount_zero_right {R : Type*} [CommRing R] [IsLocalRing R]
    (ϖ : R) (D k : ℕ) : jumpCount ϖ D k 0 = 0 := by
  unfold jumpCount
  have hempty : IsEmpty {J : Ideal R[X] //
      Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = D ∧ constVal J = 0 ∧
        constVal J = constVal (colonUniformizer ϖ J) + 1} :=
    ⟨fun J => by have h1 := J.2.2.2.1; have h2 := J.2.2.2.2; omega⟩
  exact @Nat.card_of_isEmpty _ hempty

private lemma jump_and_flat_of_lt {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {D k : ℕ} (hlt : k < D) (m : ℕ) :
    jumpCount ϖ D k m = 0 ∧ flatCount ϖ D k m = 0 := by
  refine ⟨?_, ?_⟩
  · unfold jumpCount
    have hempty : IsEmpty {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = D ∧ constVal J = m ∧
          constVal J = constVal (colonUniformizer ϖ J) + 1} :=
      ⟨fun J => by
        have hle := (colonUniformizer_props_of_card hϖ J.2.1).1
        have hd := J.2.2.1
        omega⟩
    exact @Nat.card_of_isEmpty _ hempty
  · unfold flatCount
    have hempty : IsEmpty {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = D ∧ constVal J = m ∧
          constVal J = constVal (colonUniformizer ϖ J)} :=
      ⟨fun J => by
        have hle := (colonUniformizer_props_of_card hϖ J.2.1).1
        have hd := J.2.2.1
        omega⟩
    exact @Nat.card_of_isEmpty _ hempty

private lemma jump_and_flat_of_le {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) (d : ℕ) {k : ℕ} (hle : d + 1 ≤ k) (m : ℕ) :
    jumpCount ϖ (d + 1) k (m + 1) =
        (residueCard R) ^ d *
          (allCount R d (k - (d + 1)) m + jumpCount ϖ (d + 1) (k - (d + 1)) m) ∧
      flatCount ϖ (d + 1) k m =
        ((residueCard R - 1) * (residueCard R) ^ d) *
          (allCount R d (k - (d + 1)) m + jumpCount ϖ (d + 1) (k - (d + 1)) m) +
          (residueCard R) ^ (d + 1) * flatCount ϖ (d + 1) (k - (d + 1)) m := by
  let q := residueCard R
  let D := d + 1
  let k' := k - D
  have hk_eq : k' + D = k := Nat.sub_add_cancel hle
  -- Finite parent set `Parents := {J' // card = q ^ k' ∧ monicDeg J' ≤ D ∧ constVal J' = m}`
  have : Finite {J' : Ideal R[X] // Nat.card (R[X] ⧸ J') = q ^ k' ∧ monicDeg J' ≤ D} :=
    finite_polyIdeals_of_card_monicDeg k' D
  let Parents := {J' : Ideal R[X] //
    Nat.card (R[X] ⧸ J') = q ^ k' ∧ monicDeg J' ≤ D ∧ constVal J' = m}
  have : Finite Parents := Finite.of_injective
    (fun J' : Parents => (⟨J'.1, ⟨J'.2.1, J'.2.2.1⟩⟩ :
      {J' : Ideal R[X] // Nat.card (R[X] ⧸ J') = q ^ k' ∧ monicDeg J' ≤ D}))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  let _ : Fintype Parents := Fintype.ofFinite Parents
  -- Finite child sets at colength `k`
  have : Finite {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ D} :=
    finite_polyIdeals_of_card_monicDeg k D
  let JumpSet := {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J = D ∧ constVal J = m + 1 ∧
      constVal J = constVal (colonUniformizer ϖ J) + 1}
  let FlatSet := {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J = D ∧ constVal J = m ∧
      constVal J = constVal (colonUniformizer ϖ J)}
  have : Finite JumpSet := Finite.of_injective
    (fun J : JumpSet => (⟨J.1, ⟨J.2.1, le_of_eq J.2.2.1⟩⟩ :
      {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ D}))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have : Finite FlatSet := Finite.of_injective
    (fun J : FlatSet => (⟨J.1, ⟨J.2.1, le_of_eq J.2.2.1⟩⟩ :
      {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ D}))
    (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  let FibJump (J' : Parents) := {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧ monicDeg J = D ∧
      colonUniformizer ϖ J = J'.1 ∧ constVal J = constVal J'.1 + 1}
  let FibFlat (J' : Parents) := {J : Ideal R[X] //
    Nat.card (R[X] ⧸ J) = q ^ (k' + D) ∧ monicDeg J = D ∧
      colonUniformizer ϖ J = J'.1 ∧ constVal J = constVal J'.1}
  have hfin_FJ : ∀ J' : Parents, Finite (FibJump J') := fun J' =>
    Finite.of_injective
      (fun J : FibJump J' => (⟨J.1, ⟨hk_eq ▸ J.2.1, J.2.2.1,
        by rw [J.2.2.2.2, J'.2.2.2], by rw [J.2.2.2.2, J.2.2.2.1]⟩⟩ : JumpSet))
      (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  have hfin_FF : ∀ J' : Parents, Finite (FibFlat J') := fun J' =>
    Finite.of_injective
      (fun J : FibFlat J' => (⟨J.1, ⟨hk_eq ▸ J.2.1, J.2.2.1,
        by rw [J.2.2.2.2, J'.2.2.2], by rw [J.2.2.2.2, J.2.2.2.1]⟩⟩ : FlatSet))
      (fun x y h => by have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  let _ : ∀ J' : Parents, Fintype (FibJump J') := fun J' => Fintype.ofFinite _
  let _ : ∀ J' : Parents, Fintype (FibFlat J') := fun J' => Fintype.ofFinite _
  have heqJump : JumpSet ≃ Σ J' : Parents, FibJump J' :=
    { toFun := fun J =>
        let hp := colonUniformizer_props_of_card hϖ J.2.1
        ⟨⟨colonUniformizer ϖ J.1,
          ⟨by rw [J.2.2.1] at hp; exact hp.2.1,
           by rw [J.2.2.1] at hp; exact hp.2.2.1,
           by have h1 := J.2.2.2.1; have h2 := J.2.2.2.2; omega⟩⟩,
         ⟨J.1, ⟨hk_eq.symm ▸ J.2.1, J.2.2.1, rfl, J.2.2.2.2⟩⟩⟩
      invFun := fun p =>
        ⟨p.2.1, ⟨hk_eq ▸ p.2.2.1, p.2.2.2.1,
          by rw [p.2.2.2.2.2, p.1.2.2.2],
          by rw [p.2.2.2.2.2, p.2.2.2.2.1]⟩⟩
      left_inv := fun _ => by apply Subtype.ext; rfl
      right_inv := fun p => by
        rcases p with ⟨⟨J', hJ'p⟩, ⟨J, hJp⟩⟩
        dsimp only at hJp ⊢
        have hEq : colonUniformizer ϖ J = J' := hJp.2.2.1
        subst hEq
        rfl }
  have heqFlat : FlatSet ≃ Σ J' : Parents, FibFlat J' :=
    { toFun := fun J =>
        let hp := colonUniformizer_props_of_card hϖ J.2.1
        ⟨⟨colonUniformizer ϖ J.1,
          ⟨by rw [J.2.2.1] at hp; exact hp.2.1,
           by rw [J.2.2.1] at hp; exact hp.2.2.1,
           by have h1 := J.2.2.2.1; have h2 := J.2.2.2.2; omega⟩⟩,
         ⟨J.1, ⟨hk_eq.symm ▸ J.2.1, J.2.2.1, rfl, J.2.2.2.2⟩⟩⟩
      invFun := fun p =>
        ⟨p.2.1, ⟨hk_eq ▸ p.2.2.1, p.2.2.2.1,
          by rw [p.2.2.2.2.2, p.1.2.2.2],
          by rw [p.2.2.2.2.2, p.2.2.2.2.1]⟩⟩
      left_inv := fun _ => by apply Subtype.ext; rfl
      right_inv := fun p => by
        rcases p with ⟨⟨J', hJ'p⟩, ⟨J, hJp⟩⟩
        dsimp only at hJp ⊢
        have hEq : colonUniformizer ϖ J = J' := hJp.2.2.1
        subst hEq
        rfl }
  -- Count active (`constVal J' = constVal (J' : ϖ) + 1 ∨ monicDeg J' < D`) vs flat-top parents
  let predAct (J' : Parents) : Prop :=
    constVal J'.1 = constVal (colonUniformizer ϖ J'.1) + 1 ∨ monicDeg J'.1 < D
  have hnotAct_iff : ∀ J' : Parents, ¬ predAct J' ↔
      monicDeg J'.1 = D ∧ constVal J'.1 = constVal (colonUniformizer ϖ J'.1) := by
    intro J'
    dsimp only [predAct]
    have hdeg_le : monicDeg J'.1 ≤ D := J'.2.2.1
    have hp := colonUniformizer_props_of_card hϖ J'.2.1
    have hc1 := hp.2.2.2.1
    have hc2 := hp.2.2.2.2
    omega
  have hcard_notAct :
      (Finset.univ.filter (fun J' : Parents => ¬ predAct J')).card =
        flatCount ϖ (d + 1) k' m := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    unfold flatCount
    refine Nat.card_congr
      { toFun := fun J' =>
          have hn := (hnotAct_iff J'.1).mp (Finset.mem_filter.mp J'.2).2
          ⟨J'.1.1, ⟨J'.1.2.1, hn.1, J'.1.2.2.2, hn.2⟩⟩
        invFun := fun J' =>
          ⟨⟨J'.1, ⟨J'.2.1, le_of_eq J'.2.2.1, J'.2.2.2.1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hnotAct_iff ⟨J'.1, ⟨J'.2.1, le_of_eq J'.2.2.1, J'.2.2.2.1⟩⟩).mpr
                ⟨J'.2.2.1, J'.2.2.2.2⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have htot_parents : Fintype.card Parents =
      allCount R d k' m + jumpCount ϖ (d + 1) k' m + flatCount ϖ (d + 1) k' m := by
    rw [← Nat.card_eq_fintype_card]
    exact allCount_succ_eq hϖ d k' m
  have hcard_Act :
      (Finset.univ.filter (fun J' : Parents => predAct J')).card =
        allCount R d k' m + jumpCount ϖ (d + 1) k' m := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset Parents) predAct (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsplit
    rw [htot_parents, hcard_notAct] at hsplit
    omega
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  refine ⟨?_, ?_⟩
  · change Nat.card JumpSet = _
    rw [Nat.card_congr heqJump, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum_eq :
        (∑ J' : Parents, Fintype.card (FibJump J')) =
        ∑ J' : Parents, if predAct J' then q ^ d else 0 := by
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [← Nat.card_eq_fintype_card]
      have hfib := (childFiberCard_jump_and_flat hϖ hD1 J'.2.1 J'.2.2.1).1
      simpa [FibJump, predAct, D, q] using hfib
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard_Act, mul_comm]
  · change Nat.card FlatSet = _
    rw [Nat.card_congr heqFlat, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum_eq :
        (∑ J' : Parents, Fintype.card (FibFlat J')) =
        ∑ J' : Parents, if predAct J' then (q - 1) * q ^ d else q ^ (d + 1) := by
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [← Nat.card_eq_fintype_card]
      have hfib := (childFiberCard_jump_and_flat hϖ hD1 J'.2.1 J'.2.2.1).2
      simpa [FibFlat, predAct, D, q] using hfib
    rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ predAct]
    have hs1 :
        (∑ J' ∈ Finset.univ.filter predAct,
          if predAct J' then (q - 1) * q ^ d else q ^ (d + 1)) =
        ((q - 1) * q ^ d) * (allCount R d k' m + jumpCount ϖ (d + 1) k' m) := by
      calc
        (∑ J' ∈ Finset.univ.filter predAct,
          if predAct J' then (q - 1) * q ^ d else q ^ (d + 1))
          = ∑ _J' ∈ Finset.univ.filter predAct, (q - 1) * q ^ d :=
              Finset.sum_congr rfl fun J' hJ' => by
                have hp := (Finset.mem_filter.mp hJ').2; simp [hp]
        _ = ((q - 1) * q ^ d) * (allCount R d k' m + jumpCount ϖ (d + 1) k' m) := by
              rw [Finset.sum_const, smul_eq_mul, hcard_Act, mul_comm]
    have hs2 :
        (∑ J' ∈ Finset.univ.filter (fun J' => ¬ predAct J'),
          if predAct J' then (q - 1) * q ^ d else q ^ (d + 1)) =
        q ^ (d + 1) * flatCount ϖ (d + 1) k' m := by
      calc
        (∑ J' ∈ Finset.univ.filter (fun J' => ¬ predAct J'),
          if predAct J' then (q - 1) * q ^ d else q ^ (d + 1))
          = ∑ _J' ∈ Finset.univ.filter (fun J' => ¬ predAct J'), q ^ (d + 1) :=
              Finset.sum_congr rfl fun J' hJ' => by
                have hp := (Finset.mem_filter.mp hJ').2; simp [hp]
        _ = q ^ (d + 1) * flatCount ϖ (d + 1) k' m := by
              rw [Finset.sum_const, smul_eq_mul, hcard_notAct, mul_comm]
    rw [hs1, hs2]

/-! ### 4. Master All-Rank Formal Power-Series Identity -/

private lemma prod_Icc_one_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (d : ℕ) :
    (∏ j ∈ Finset.Icc 1 (d + 1), f j) = (∏ j ∈ Finset.Icc 1 d, f j) * f (d + 1) := by
  have hset : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : d + 1 ∉ Finset.Icc 1 d := by
    simp only [Finset.mem_Icc]
    omega
  rw [hset, Finset.prod_insert hnot, mul_comm]

private lemma prod_Icc_two_n {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ} (hn : 2 ≤ n) :
    (∏ j ∈ Finset.Icc 2 n, f j) * f 1 = (∏ j ∈ Finset.Icc 1 (n - 1), f j) * f n := by
  have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hn1 : 1 ∉ Finset.Icc 2 (n - 1) := by simp only [Finset.mem_Icc]; omega
  have h2 : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hn2 : n ∉ Finset.Icc 2 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.prod_insert hn1, h2, Finset.prod_insert hn2]
  ac_rfl

/-- All-rank inductive evaluation of `weightedSumSeries R d e` in `PowerSeries ℂ`. -/
theorem prod_mul_weightedSumSeries_eq (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (d e : ℕ) :
    ((∏ j ∈ Finset.Icc 1 d, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
      weightedSumSeries R d e) =
    polyToPowerSeries (localReducedIdealNumPoly (residueCard R) e d) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let q := residueCard R
  have hq1 : 1 < q := by unfold q residueCard; exact Finite.one_lt_card
  have hq_ge1 : 1 ≤ q := by omega
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  induction d generalizing e with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by ext x; simp
    unfold localReducedIdealNumPoly
    rw [hempty, Finset.prod_empty, one_mul, weightedSumSeries_zero, qBinomPoly_zero_right,
      mul_one, Finset.prod_empty, map_one]
  | succ d ih =>
    let P (d' m : ℕ) : PowerSeries ℂ :=
      PowerSeries.mk (fun k => weightedPolyIdealSum R d' k m)
    let PJ (m : ℕ) : PowerSeries ℂ :=
      PowerSeries.mk (fun k =>
        (jumpCount ϖ (d + 1) k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)))
    let PF (m : ℕ) : PowerSeries ℂ :=
      PowerSeries.mk (fun k =>
        (flatCount ϖ (d + 1) k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)))
    have hP_split : ∀ m : ℕ, P (d + 1) m = P d m + PJ m + PF m := by
      intro m
      ext k
      simp only [P, PJ, PF, weightedPolyIdealSum, map_add, PowerSeries.coeff_mk]
      change (allCount R (d + 1) k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)) =
        (allCount R d k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)) +
          (jumpCount ϖ (d + 1) k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)) +
          (flatCount ϖ (d + 1) k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ))
      rw [allCount_succ_eq hϖ d k m]
      push_cast
      ring
    have hPJ_zero : PJ 0 = 0 := by
      ext k
      simp [PJ, jumpCount_zero_right]
    have hPJ_succ : ∀ m : ℕ,
        PJ (m + 1) = (PowerSeries.X : PowerSeries ℂ) ^ (d + 1) * (P d m + PJ m) := by
      intro m
      ext k
      rw [coeff_X_pow_mul_series]
      by_cases hle : d + 1 ≤ k
      · simp only [hle, ↓reduceIte, PJ, P, weightedPolyIdealSum, map_add, PowerSeries.coeff_mk]
        change (jumpCount ϖ (d + 1) k (m + 1) : ℂ) * (q : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (k : ℤ)) =
          ((allCount R d (k - (d + 1)) m : ℂ) * (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) +
           (jumpCount ϖ (d + 1) (k - (d + 1)) m : ℂ) *
             (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)))
        rw [(jump_and_flat_of_le hϖ d hle m).1]
        push_cast
        have hq_exp : (q : ℂ) ^ d * (q : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (k : ℤ)) =
            (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) := by
          rw [← zpow_natCast (q : ℂ) d, ← zpow_add₀ hq_ne]
          congr 1
          omega
        dsimp only [q] at hq_exp ⊢
        calc
          ((residueCard R : ℂ) ^ d *
              ((allCount R d (k - (d + 1)) m : ℂ) +
                (jumpCount ϖ (d + 1) (k - (d + 1)) m : ℂ))) *
              (residueCard R : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (k : ℤ))
            = ((allCount R d (k - (d + 1)) m : ℂ) +
                (jumpCount ϖ (d + 1) (k - (d + 1)) m : ℂ)) *
              ((residueCard R : ℂ) ^ d *
                (residueCard R : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (k : ℤ))) := by ring
          _ = ((allCount R d (k - (d + 1)) m : ℂ) +
                (jumpCount ϖ (d + 1) (k - (d + 1)) m : ℂ)) *
              (residueCard R : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) := by rw [hq_exp]
          _ = _ := by ring
      · simp only [hle, ↓reduceIte, PJ, PowerSeries.coeff_mk]
        rw [(jump_and_flat_of_lt hϖ (by omega) (m + 1)).1, Nat.cast_zero, zero_mul]
    have hPF_rec : ∀ m : ℕ,
        PF m =
          PowerSeries.C (1 - (q : ℂ)⁻¹) *
            ((PowerSeries.X : PowerSeries ℂ) ^ (d + 1) * (P d m + PJ m)) +
          (PowerSeries.X : PowerSeries ℂ) ^ (d + 1) * PF m := by
      intro m
      ext k
      rw [map_add, PowerSeries.coeff_C_mul, coeff_X_pow_mul_series, coeff_X_pow_mul_series]
      by_cases hle : d + 1 ≤ k
      · simp only [hle, ↓reduceIte, PF, P, PJ, weightedPolyIdealSum, map_add,
          PowerSeries.coeff_mk]
        change (flatCount ϖ (d + 1) k m : ℂ) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)) =
          (1 - (q : ℂ)⁻¹) *
            ((allCount R d (k - (d + 1)) m : ℂ) *
              (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) +
             (jumpCount ϖ (d + 1) (k - (d + 1)) m : ℂ) *
              (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ))) +
          (flatCount ϖ (d + 1) (k - (d + 1)) m : ℂ) *
            (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ))
        rw [(jump_and_flat_of_le hϖ d hle m).2]
        push_cast
        rw [Nat.cast_sub hq_ge1, Nat.cast_one]
        have hq_exp1 : (q : ℂ) ^ (d + 1) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)) =
            (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) := by
          rw [← zpow_natCast (q : ℂ) (d + 1), ← zpow_add₀ hq_ne]
          congr 1
          omega
        have hq_sub : (((q : ℂ) - 1) * (q : ℂ) ^ d) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ)) =
            (1 - (q : ℂ)⁻¹) * (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) := by
          have h1 : (q : ℂ) - 1 = (1 - (q : ℂ)⁻¹) * (q : ℂ) := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hq_ne]
          calc
            (((q : ℂ) - 1) * (q : ℂ) ^ d) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ))
              = (1 - (q : ℂ)⁻¹) * (((q : ℂ) * (q : ℂ) ^ d) * (q : ℂ) ^ ((m : ℤ) - (k : ℤ))) := by
                  rw [h1]; ring
            _ = (1 - (q : ℂ)⁻¹) * (q : ℂ) ^ ((m : ℤ) - ((k - (d + 1) : ℕ) : ℤ)) := by
                  rw [← pow_succ', hq_exp1]
        dsimp only [q] at hq_exp1 hq_sub ⊢
        linear_combination
          ((allCount R d (k - (d + 1)) m : ℂ) +
            (jumpCount ϖ (d + 1) (k - (d + 1)) m : ℂ)) * hq_sub +
          (flatCount ϖ (d + 1) (k - (d + 1)) m : ℂ) * hq_exp1
      · simp only [hle, ↓reduceIte, mul_zero, add_zero, PF, PowerSeries.coeff_mk]
        rw [(jump_and_flat_of_lt hϖ (by omega) m).2, Nat.cast_zero, zero_mul]
    have hP_step : ∀ m : ℕ,
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ (d + 1)) * P (d + 1) m =
          (1 - PowerSeries.C ((q : ℂ)⁻¹) * (PowerSeries.X : PowerSeries ℂ) ^ (d + 1)) *
            (P d m + PJ m) := by
      intro m
      have hPF_sub : (1 - (PowerSeries.X : PowerSeries ℂ) ^ (d + 1)) * PF m =
          (1 - PowerSeries.C ((q : ℂ)⁻¹)) *
            ((PowerSeries.X : PowerSeries ℂ) ^ (d + 1) * (P d m + PJ m)) := by
        have hC : PowerSeries.C (1 - (q : ℂ)⁻¹) = 1 - PowerSeries.C ((q : ℂ)⁻¹) := by
          rw [map_sub, map_one]
        conv_lhs => rw [sub_mul, one_mul]
        conv_lhs => arg 1; rw [hPF_rec m]
        rw [hC]
        ring
      rw [hP_split m, mul_add, hPF_sub]
      ring
    -- Define `T e' := ∑ m ∈ range (e' + 1), (P d m + PJ m)`
    let T (e' : ℕ) : PowerSeries ℂ :=
      ∑ m ∈ Finset.range (e' + 1), (P d m + PJ m)
    have hS_step : ∀ e' : ℕ,
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ (d + 1)) * weightedSumSeries R (d + 1) e' =
          (1 - PowerSeries.C ((q : ℂ)⁻¹) * (PowerSeries.X : PowerSeries ℂ) ^ (d + 1)) * T e' := by
      intro e'
      unfold weightedSumSeries
      dsimp only [T]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => hP_step m
    have hT_zero : T 0 = weightedSumSeries R d 0 := by
      dsimp only [T, weightedSumSeries]
      rw [Finset.sum_range_one, Finset.sum_range_one, hPJ_zero, add_zero]
    have hT_succ : ∀ e' : ℕ,
        T (e' + 1) =
          weightedSumSeries R d (e' + 1) +
            (PowerSeries.X : PowerSeries ℂ) ^ (d + 1) * T e' := by
      intro e'
      dsimp only [T, weightedSumSeries]
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => arg 1; rw [Finset.sum_range_succ']
      rw [hPJ_zero, add_zero, Finset.mul_sum]
      have hsum_succ :
          (∑ k ∈ Finset.range (e' + 1), (P d (k + 1) + PJ (k + 1))) =
            (∑ k ∈ Finset.range (e' + 1), P d (k + 1)) +
              ∑ k ∈ Finset.range (e' + 1),
                (PowerSeries.X : PowerSeries ℂ) ^ (d + 1) * (P d k + PJ k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hPJ_succ k]
      rw [hsum_succ]
      ring
    -- Prove by induction on `e'` that `(∏_{j=1}^d (1 - X^j)) * T e' = polyToPowerSeries (B_d * qBinomPoly e' (d + 1))`
    let Bd : ℂ[X] :=
      ∏ r ∈ Finset.Icc 1 d, (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)
    have hAd_T : ∀ e' : ℕ,
        (∏ j ∈ Finset.Icc 1 d, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) * T e' =
          polyToPowerSeries (Bd * qBinomPoly e' (d + 1)) := by
      intro e'
      induction e' with
      | zero =>
        rw [hT_zero, ih 0]
        unfold localReducedIdealNumPoly
        dsimp only [Bd, q]
        rw [qBinomPoly_zero_left, qBinomPoly_zero_left]
      | succ e' ihe =>
        rw [hT_succ e', mul_add, ih (e' + 1), ← mul_assoc,
          mul_comm _ ((PowerSeries.X : PowerSeries ℂ) ^ (d + 1)), mul_assoc, ihe]
        unfold localReducedIdealNumPoly
        rw [qBinomPoly_succ_succ e' d, mul_add, map_add]
        congr 1
        have hmap_rhs :
            polyToPowerSeries (Bd * ((Polynomial.X : ℂ[X]) ^ (d + 1) * qBinomPoly e' (d + 1))) =
              polyToPowerSeries Bd * ((PowerSeries.X : PowerSeries ℂ) ^ (d + 1) *
                polyToPowerSeries (qBinomPoly e' (d + 1))) := by
          rw [map_mul, map_mul, map_pow, polyToPowerSeries_X]
        have hmap_lhs :
            polyToPowerSeries (Bd * qBinomPoly e' (d + 1)) =
              polyToPowerSeries Bd * polyToPowerSeries (qBinomPoly e' (d + 1)) :=
          map_mul polyToPowerSeries _ _
        rw [hmap_lhs, hmap_rhs]
        ring
    -- Multiply by `(1 - X^(d + 1))` to conclude for `d + 1`!
    rw [prod_Icc_one_succ, mul_assoc, hS_step e, ← mul_assoc,
      mul_comm _ (1 - PowerSeries.C ((q : ℂ)⁻¹) * (PowerSeries.X : PowerSeries ℂ) ^ (d + 1)),
      mul_assoc, hAd_T e]
    unfold localReducedIdealNumPoly
    rw [prod_Icc_one_succ]
    have hmap_bd :
        polyToPowerSeries (Bd * qBinomPoly e (d + 1)) =
          polyToPowerSeries Bd * polyToPowerSeries (qBinomPoly e (d + 1)) :=
      map_mul polyToPowerSeries _ _
    have hmap_full :
        polyToPowerSeries
          ((Bd * (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ (d + 1))) *
            qBinomPoly e (d + 1)) =
          (polyToPowerSeries Bd *
            (1 - PowerSeries.C ((q : ℂ)⁻¹) * (PowerSeries.X : PowerSeries ℂ) ^ (d + 1))) *
            polyToPowerSeries (qBinomPoly e (d + 1)) := by
      rw [map_mul, map_mul, map_sub, map_one, map_mul, map_pow, polyToPowerSeries_C,
        polyToPowerSeries_X]
    rw [hmap_bd]
    dsimp only [Bd, q] at hmap_full ⊢
    rw [hmap_full]
    ring

/-- **Master All-Rank Local Formal Power-Series Identity**:
`(∏_{j = 2}^n (1 - X^j)) * mk (averagedLocalReducedIdealCoeff R n c rep) =
  polyToPowerSeries (localReducedIdealNumPoly (residueCard R) e (n - 1))`. -/
theorem prod_mul_averagedReducedIdealSeries_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    ((∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
      PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)) =
    polyToPowerSeries
      (localReducedIdealNumPoly (residueCard R)
        (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1)) := by
  rw [← averagedReducedIdealSeries_eq n c rep hrep]
  calc
    (∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
        ((1 - PowerSeries.X) * PowerSeries.mk (averagedLocalIdealCount R n c rep))
      = ((∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
          (1 - (PowerSeries.X : PowerSeries ℂ) ^ 1)) *
          PowerSeries.mk (averagedLocalIdealCount R n c rep) := by
          rw [pow_one, mul_assoc]
    _ = ((∏ j ∈ Finset.Icc 1 (n - 1), (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
          (1 - (PowerSeries.X : PowerSeries ℂ) ^ n)) *
          PowerSeries.mk (averagedLocalIdealCount R n c rep) := by
          rw [prod_Icc_two_n (fun j => 1 - (PowerSeries.X : PowerSeries ℂ) ^ j) hn]
    _ = (∏ j ∈ Finset.Icc 1 (n - 1), (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
          weightedSumSeries R (n - 1)
            (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) := by
          rw [mul_assoc, averagedIdealSeries_eq hn hc rep hrep]
          rfl
    _ = polyToPowerSeries
          (localReducedIdealNumPoly (residueCard R)
            (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1)) :=
          prod_mul_weightedSumSeries_eq R (n - 1) _

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
