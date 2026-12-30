-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.NakayamaPeriodicity

/-!
# Finite-Colength Polynomial Ideals over Discrete Valuation Rings

Develops the Hermite-normal-form-free structural invariants of finite-quotient ideals `J ◁ R[X]`
over an arbitrary discrete valuation ring `R` with finite residue field `κ = R ⧸ 𝔪_R` of size
`q = residueCard R`:

1. `dvr_multiplicity_maxIdeal_span_singleton` and `card_quot_maxIdeal_pow`: valuation and
   quotient-cardinality identities `|R ⧸ 𝔪_R ^ k| = q ^ k`.
2. `card_quot_monic_span`: cardinality via the existing AdjoinRoot power basis and additive equivalence `(A[X] ⧸ (g)) ≃+ (Fin g.natDegree → A)` for any monic
   polynomial `g` over a commutative ring `A`.
3. `resIdeal`, `monicDeg`, and `exists_monic_mem_of_monicDeg`: mod-`𝔪_R` monic degree `d(J)` and
   Newton-division lifting of a monic degree-`d(J)` polynomial inside `J`.
4. `colonUniformizer` and the Lagrange colon-colength identity
   `|R[X] ⧸ J| = q ^ d(J) · |R[X] ⧸ (J : ϖ)|`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open scoped BigOperators Classical Polynomial

/-! ### 1. DVR Uniformizer Valuation, Maximal-Ideal Powers & Quotient Cardinalities -/

private theorem dvr_maxIdeal_pow_strictAnti {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    StrictAnti (fun m : ℕ => (IsLocalRing.maximalIdeal R) ^ m) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    rw [hϖ.maximalIdeal_eq]
    exact Ideal.span_singleton_eq_bot.not.mpr hϖ.ne_zero
  exact (IsLocalRing.maximalIdeal R).pow_right_strictAnti hmax_ne_bot
    (IsLocalRing.maximalIdeal.isMaximal R).isPrime.ne_top

/-- Maximal-ideal powers in a DVR reverse the order of exponents. -/
theorem maxIdeal_pow_le_iff {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {a b : ℕ} :
    (IsLocalRing.maximalIdeal R) ^ a ≤ (IsLocalRing.maximalIdeal R) ^ b ↔ b ≤ a := by
  constructor
  · intro hle
    by_contra hn
    exact (not_le_of_gt (dvr_maxIdeal_pow_strictAnti (R := R) (show a < b by omega))) hle
  · exact Ideal.pow_le_pow_right

/-- Over a DVR `R` with uniformizer `ϖ`, any nonzero `c ∈ R` has `Ideal.span {c} = 𝔪_R ^ e`
where `e = multiplicity 𝔪_R (Ideal.span {c})`, and `c ∈ 𝔪_R ^ m ↔ m ≤ e`. -/
theorem dvr_multiplicity_maxIdeal_span_singleton {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {c : R} (hc : c ≠ 0) :
    Ideal.span {c} =
        (IsLocalRing.maximalIdeal R) ^
          multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c}) ∧
      (∀ m : ℕ,
        c ∈ (IsLocalRing.maximalIdeal R) ^ m ↔
          m ≤ multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) := by
  obtain ⟨e₀, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have hspan_eq : Ideal.span {(u : R) * ϖ ^ e₀} = (IsLocalRing.maximalIdeal R) ^ e₀ := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u, mul_comm _ _⟩)
  have hdvd : (IsLocalRing.maximalIdeal R) ^ e₀ ∣ Ideal.span {(u : R) * ϖ ^ e₀} := by
    rw [hspan_eq]
  have hstrict := dvr_maxIdeal_pow_strictAnti (R := R)
  have hnot_le_succ : ¬ (IsLocalRing.maximalIdeal R) ^ e₀ ≤ (IsLocalRing.maximalIdeal R) ^ (e₀ + 1) :=
    not_le_of_gt (hstrict (Nat.lt_succ_self e₀))
  have hnot_dvd : ¬ (IsLocalRing.maximalIdeal R) ^ (e₀ + 1) ∣ Ideal.span {(u : R) * ϖ ^ e₀} := by
    rw [hspan_eq]
    rintro ⟨I, hI⟩
    apply hnot_le_succ
    rw [hI]
    exact Ideal.mul_le_left
  have he : multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {(u : R) * ϖ ^ e₀}) = e₀ :=
    multiplicity_eq_of_dvd_of_not_dvd hdvd hnot_dvd
  refine ⟨by rw [he, hspan_eq], fun m => ?_⟩
  rw [he, ← Ideal.span_singleton_le_iff_mem, hspan_eq]
  constructor
  · intro hle
    by_contra hgt
    have hm_ge : e₀ + 1 ≤ m := by omega
    exact hnot_le_succ (hle.trans (Ideal.pow_le_pow_right hm_ge))
  · exact Ideal.pow_le_pow_right

/-- Every nonzero ideal `I` of a DVR `R` equals `𝔪_R ^ m` for a unique `m : ℕ`. -/
theorem dvr_ideal_eq_maxIdeal_pow_unique {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {I : Ideal R} (hI : I ≠ ⊥) :
    ∃! m : ℕ, I = (IsLocalRing.maximalIdeal R) ^ m := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  refine ⟨m, ?_, fun m' hm' => ?_⟩
  · dsimp only
    rw [hm, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  · have heq : (IsLocalRing.maximalIdeal R) ^ m' = (IsLocalRing.maximalIdeal R) ^ m := by
      rw [← hm', hm, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact (dvr_maxIdeal_pow_strictAnti (R := R)).injective heq

/-- Over a DVR `R` with finite residue field of size `q`, `|R ⧸ 𝔪_R ^ k| = q ^ k`. -/
theorem card_quot_maxIdeal_pow (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (k : ℕ) :
    Nat.card (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) = (residueCard R) ^ k := by
  let P := IsLocalRing.maximalIdeal R
  have hP : P ≠ ⊥ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    change IsLocalRing.maximalIdeal R ≠ ⊥
    rw [hϖ.maximalIdeal_eq]
    exact Ideal.span_singleton_eq_bot.not.mpr hϖ.ne_zero
  let : P.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  change Nat.card (R ⧸ P ^ k) = Nat.card (R ⧸ P) ^ k
  simpa only [Submodule.cardQuot_apply] using
    (cardQuot_pow_of_prime (P := P) hP (i := k))

instance finite_quot_maxIdeal_pow (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (k : ℕ) :
    Finite (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quot_maxIdeal_pow]
  exact (pow_pos (residueCard_pos R) k).ne'

/-! ### 2. Monic Polynomial Quotient Additive Equivalence -/

theorem card_quot_monic_span {A : Type*} [CommRing A] [Finite A] {g : A[X]} (hg : g.Monic) :
    Nat.card (A[X] ⧸ Ideal.span {g}) = (Nat.card A) ^ g.natDegree := by
  change Nat.card (AdjoinRoot g) = _
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv]
  simp [Nat.card_pi]

/-! ### 3. Residue Reduction, Minimum Monic Degree `monicDeg` & Newton-Division Monic Lifting -/

/-- Coefficientwise reduction modulo `𝔪_R`: `R[X] →+* (ResidueField R)[X]`. -/
def resPolyHom (R : Type*) [CommRing R] [IsLocalRing R] :
    R[X] →+* (IsLocalRing.ResidueField R)[X] :=
  Polynomial.mapRingHom (IsLocalRing.residue R)

theorem resPolyHom_surjective (R : Type*) [CommRing R] [IsLocalRing R] :
    Function.Surjective (resPolyHom R) :=
  Polynomial.map_surjective (IsLocalRing.residue R) Ideal.Quotient.mk_surjective

theorem ker_resPolyHom_eq_span_C {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) :
    RingHom.ker (resPolyHom R) = Ideal.span {C ϖ} := by
  rw [resPolyHom, Polynomial.ker_mapRingHom, IsLocalRing.ker_residue,
    hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]

/-- Image of `J ◁ R[X]` in `(ResidueField R)[X]`. -/
def resIdeal {R : Type*} [CommRing R] [IsLocalRing R] (J : Ideal R[X]) :
    Ideal (IsLocalRing.ResidueField R)[X] :=
  Ideal.map (resPolyHom R) J

/-- Canonical ring isomorphism `(R[X] ⧸ (J ⊔ (C ϖ))) ≃+* ((ResidueField R)[X] ⧸ resIdeal J)`. -/
def quotSupUniformizerEquivResQuot {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    (J : Ideal R[X]) :
    (R[X] ⧸ (J ⊔ Ideal.span {C ϖ})) ≃+* ((IsLocalRing.ResidueField R)[X] ⧸ resIdeal J) := by
  let φ : R[X] →+* ((IsLocalRing.ResidueField R)[X] ⧸ resIdeal J) :=
    (Ideal.Quotient.mk (resIdeal J)).comp (resPolyHom R)
  have hφ_surj : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp (resPolyHom_surjective R)
  have hker : RingHom.ker φ = J ⊔ Ideal.span {C ϖ} := by
    ext f
    change Ideal.Quotient.mk (resIdeal J) (resPolyHom R f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change f ∈ Ideal.comap (resPolyHom R) (Ideal.map (resPolyHom R) J) ↔ _
    rw [Ideal.comap_map_of_surjective _ (resPolyHom_surjective R),
      ← RingHom.ker_eq_comap_bot, ker_resPolyHom_eq_span_C hϖ]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)

/-- Minimum monic degree `d(J)` of `J ◁ R[X]`, defined as `natDegree` of the principal generator of
`resIdeal J` in `(ResidueField R)[X]`. -/
def monicDeg {R : Type*} [CommRing R] [IsLocalRing R] (J : Ideal R[X]) : ℕ :=
  (Submodule.IsPrincipal.generator (resIdeal J)).natDegree

/-- Any finite-quotient ideal `J ◁ R[X]` over a DVR `R` has `resIdeal J ≠ ⊥` and a unique monic
generator `gbar ∈ (ResidueField R)[X]` of degree `monicDeg J`. -/
theorem exists_monic_resIdeal_gen {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {J : Ideal R[X]} (hfin : Finite (R[X] ⧸ J)) :
    resIdeal J ≠ ⊥ ∧
      ∃ gbar : (IsLocalRing.ResidueField R)[X],
        gbar.Monic ∧ gbar.natDegree = monicDeg J ∧ resIdeal J = Ideal.span {gbar} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hquot_fin : Finite ((IsLocalRing.ResidueField R)[X] ⧸ resIdeal J) := by
    have h1 : Finite (R[X] ⧸ (J ⊔ Ideal.span {C ϖ})) := by
      let π : (R[X] ⧸ J) → (R[X] ⧸ (J ⊔ Ideal.span {C ϖ})) :=
        Ideal.Quotient.factor le_sup_left
      exact Finite.of_surjective π (Ideal.Quotient.factor_surjective le_sup_left)
    exact Finite.of_equiv _ (quotSupUniformizerEquivResQuot hϖ J).toEquiv
  have hne_bot : resIdeal J ≠ ⊥ := by
    intro hbot
    rw [hbot] at hquot_fin
    let emb : ℕ →
        ((IsLocalRing.ResidueField R)[X] ⧸ (⊥ : Ideal (IsLocalRing.ResidueField R)[X])) :=
      fun m => Ideal.Quotient.mk ⊥ (X ^ m)
    have hemb_inj : Function.Injective emb := by
      intro a b hab
      have hmem : (X ^ a - X ^ b : (IsLocalRing.ResidueField R)[X]) ∈
          (⊥ : Ideal (IsLocalRing.ResidueField R)[X]) :=
        Ideal.Quotient.eq.mp hab
      rw [Submodule.mem_bot, sub_eq_zero] at hmem
      have hdeg := congrArg Polynomial.natDegree hmem
      simpa using hdeg
    have : Infinite ((IsLocalRing.ResidueField R)[X] ⧸ (⊥ : Ideal (IsLocalRing.ResidueField R)[X])) :=
      Infinite.of_injective emb hemb_inj
    exact not_finite ((IsLocalRing.ResidueField R)[X] ⧸ (⊥ : Ideal (IsLocalRing.ResidueField R)[X]))
  let g₀ := Submodule.IsPrincipal.generator (resIdeal J)
  have hspan₀ : Ideal.span {g₀} = resIdeal J :=
    Ideal.span_singleton_generator (resIdeal J)
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    apply hne_bot
    rw [← hspan₀, h0, Ideal.span_singleton_eq_bot]
  let c₀ := g₀.leadingCoeff
  have hc₀_ne : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne
  let gbar := C (c₀⁻¹) * g₀
  have hgbar_deg : gbar.natDegree = monicDeg J := by
    dsimp only [gbar, monicDeg, g₀]
    exact Polynomial.natDegree_C_mul (inv_ne_zero hc₀_ne)
  have hgbar_monic : gbar.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff]
    dsimp only [gbar]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc₀_ne), Polynomial.coeff_C_mul,
      ← Polynomial.leadingCoeff, inv_mul_cancel₀ hc₀_ne]
  have hgbar_span : resIdeal J = Ideal.span {gbar} := by
    rw [← hspan₀]
    symm
    refine Ideal.span_singleton_eq_span_singleton.mpr ?_
    let uC : (IsLocalRing.ResidueField R)[X]ˣ :=
      { val := C c₀
        inv := C (c₀⁻¹)
        val_inv := by rw [← C_mul, mul_inv_cancel₀ hc₀_ne, C_1]
        inv_val := by rw [← C_mul, inv_mul_cancel₀ hc₀_ne, C_1] }
    refine ⟨uC, ?_⟩
    dsimp only [gbar, uC]
    rw [mul_comm _ (C c₀), ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc₀_ne, C_1, one_mul]
  exact ⟨hne_bot, gbar, hgbar_monic, hgbar_deg, hgbar_span⟩

theorem card_resQuot_eq_pow_monicDeg {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {J : Ideal R[X]} (hfin : Finite (R[X] ⧸ J)) :
    Nat.card ((IsLocalRing.ResidueField R)[X] ⧸ resIdeal J) = (residueCard R) ^ monicDeg J := by
  obtain ⟨_, gbar, hmon, hdeg, hspan⟩ := exists_monic_resIdeal_gen hfin
  rw [hspan, card_quot_monic_span hmon, hdeg]
  rfl

theorem monicDeg_le_of_monic_mem {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {J : Ideal R[X]} (hfin : Finite (R[X] ⧸ J)) {P : R[X]} (hPJ : P ∈ J) (hP : P.Monic) :
    monicDeg J ≤ P.natDegree := by
  obtain ⟨_, gbar, hmon, hdeg, hspan⟩ := exists_monic_resIdeal_gen hfin
  have hmap_mon : (resPolyHom R P).Monic := hP.map (IsLocalRing.residue R)
  have hmap_deg : (resPolyHom R P).natDegree = P.natDegree :=
    hP.natDegree_map (IsLocalRing.residue R)
  have hmem : resPolyHom R P ∈ Ideal.span {gbar} := by
    rw [← hspan]
    exact Ideal.mem_map_of_mem (resPolyHom R) hPJ
  rw [Ideal.mem_span_singleton] at hmem
  rw [← hdeg, ← hmap_deg]
  exact Polynomial.natDegree_le_of_dvd hmem hmap_mon.ne_zero

/-- Newton-division monic lifting: every finite-quotient ideal `J ◁ R[X]` of cardinality `q ^ k`
contains a monic polynomial `g ∈ J` of exact degree `monicDeg J`. -/
theorem exists_monic_mem_of_monicDeg {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {J : Ideal R[X]} {k : ℕ} (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k) :
    ∃ g ∈ J, g.Monic ∧ g.natDegree = monicDeg J := by
  have hfin : Finite (R[X] ⧸ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos (residueCard_pos R) k).ne')
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖk_mem : C (ϖ ^ k) ∈ J := by
    have hle := dvr_maxIdeal_pow_le_of_quotient_card (R := R) (S := R[X]) le_rfl hcard
    apply hle
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.mem_map_of_mem (algebraMap R R[X]) (Ideal.subset_span rfl)
  obtain ⟨_, gbar, hmon, hdeg, hspan⟩ := exists_monic_resIdeal_gen hfin
  have hgbar_mem : gbar ∈ resIdeal J := by rw [hspan]; exact Ideal.subset_span rfl
  -- Lift the residue generator to J using surjectivity of the residue homomorphism.
  have himg : ∃ f₀ ∈ J, resPolyHom R f₀ = gbar :=
    (Ideal.mem_map_iff_of_surjective (resPolyHom R) (resPolyHom_surjective R)).mp hgbar_mem
  rcases himg with ⟨f₀, hf₀J, hf₀_map⟩
  -- Build a monic preimage `g₀ ∈ R[X]` of `gbar` of exact degree `r = monicDeg J`
  let r := monicDeg J
  obtain ⟨coeff_lift, hcoeff_lift⟩ : ∃ cl : Fin r → R,
      ∀ i : Fin r, IsLocalRing.residue R (cl i) = gbar.coeff (i : ℕ) := by
    have hex : ∀ i : Fin r, ∃ c : R, IsLocalRing.residue R c = gbar.coeff (i : ℕ) :=
      fun i => Ideal.Quotient.mk_surjective _
    choose cl hcl using hex
    exact ⟨cl, hcl⟩
  let g₀ : R[X] := X ^ r + ∑ i : Fin r, C (coeff_lift i) * X ^ (i : ℕ)
  have hg₀_lower_deg : (∑ i : Fin r, C (coeff_lift i) * X ^ (i : ℕ)).degree < (r : WithBot ℕ) := by
    by_cases hr0 : r = 0
    · have hempty : (Finset.univ : Finset (Fin r)) = ∅ := by ext i; exact Fin.elim0 (hr0 ▸ i)
      rw [hempty, Finset.sum_empty, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr ?_
      intro i _
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact Nat.cast_lt.mpr i.isLt
  have hg₀_monic : g₀.Monic := by
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow r) ?_
    rw [Polynomial.degree_X_pow]
    exact hg₀_lower_deg
  have hg₀_deg : g₀.natDegree = r := by
    dsimp only [g₀]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact Polynomial.natDegree_X_pow r
    · rw [Polynomial.degree_X_pow]; exact hg₀_lower_deg
  have hg₀_map : resPolyHom R g₀ = gbar := by
    ext m
    unfold resPolyHom
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    dsimp only [g₀]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm_lt : m < r
    · have hne : m ≠ r := by omega
      simp only [hne, ↓reduceIte, zero_add, map_sum]
      rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
      · simp [hcoeff_lift]
      · intro j _ hj
        have hjne : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [hjne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hzero_sum : (∑ x : Fin r, if m = (x : ℕ) then coeff_lift x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : m ≠ (x : ℕ) := by have := x.isLt; omega
        simp [hne]
      rw [hzero_sum, add_zero]
      by_cases hmr : m = r
      · subst hmr
        simp only [↓reduceIte, map_one]
        dsimp only [r]
        rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
      · simp only [hmr, ↓reduceIte, map_zero]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hdiff_ker : f₀ - g₀ ∈ RingHom.ker (resPolyHom R) := by
    rw [RingHom.mem_ker, map_sub, hf₀_map, hg₀_map, sub_self]
  rw [ker_resPolyHom_eq_span_C hϖ, Ideal.mem_span_singleton] at hdiff_ker
  rcases hdiff_ker with ⟨h₀, hh₀⟩
  -- So `g₀ + C ϖ * h₀ = f₀ ∈ J`! Iterate `t → t + 1` from `t = 1` to `t = k + 1`:
  have hstep : ∀ t : ℕ, 1 ≤ t →
      ∃ gt : R[X], gt.Monic ∧ gt.natDegree = r ∧ ∃ ht : R[X], gt + C (ϖ ^ t) * ht ∈ J := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨g₀, hg₀_monic, hg₀_deg, h₀, ?_⟩
        have heq_f : g₀ + C (ϖ ^ 1) * h₀ = f₀ := by
          rw [pow_one]
          linear_combination -hh₀
        rw [heq_f]
        exact hf₀J
      · obtain ⟨gt, hgt_mon, hgt_deg, ht_poly, hmem_t⟩ := ih (by omega)
        let Qt := ht_poly /ₘ gt
        let Rt := ht_poly %ₘ gt
        let gt1 := gt + C (ϖ ^ t) * Rt
        have hRt_lt : (C (ϖ ^ t) * Rt).degree < gt.degree := by
          have hmul_le : (C (ϖ ^ t) * Rt).degree ≤ Rt.degree := by
            calc
              (C (ϖ ^ t) * Rt).degree ≤ (C (ϖ ^ t)).degree + Rt.degree :=
                Polynomial.degree_mul_le _ _
              _ ≤ 0 + Rt.degree := add_le_add_left Polynomial.degree_C_le _
              _ = Rt.degree := zero_add _
          exact lt_of_le_of_lt hmul_le (Polynomial.degree_modByMonic_lt ht_poly hgt_mon)
        have hgt1_mon : gt1.Monic := hgt_mon.add_of_left hRt_lt
        have hgt1_deg : gt1.natDegree = r := by
          dsimp only [gt1]
          rw [Polynomial.natDegree_add_eq_left_of_degree_lt hRt_lt, hgt_deg]
        have hprod_mem : (1 - C (ϖ ^ t) * Qt) * (gt + C (ϖ ^ t) * ht_poly) ∈ J :=
          J.mul_mem_left _ hmem_t
        have hdiv := Polynomial.modByMonic_add_div ht_poly gt
        refine ⟨gt1, hgt1_mon, hgt1_deg, -(C (ϖ ^ (t - 1)) * Qt * ht_poly), ?_⟩
        have hpow2 : C (ϖ ^ (t + 1)) * (-(C (ϖ ^ (t - 1)) * Qt * ht_poly)) =
            -(C (ϖ ^ t) * C (ϖ ^ t) * Qt * ht_poly) := by
          have hexp : (t + 1) + (t - 1) = t + t := by omega
          rw [mul_neg, ← mul_assoc, ← mul_assoc, ← map_mul, ← pow_add, hexp, pow_add, map_mul]
        have hexpand :
            gt1 + C (ϖ ^ (t + 1)) * (-(C (ϖ ^ (t - 1)) * Qt * ht_poly)) =
              (1 - C (ϖ ^ t) * Qt) * (gt + C (ϖ ^ t) * ht_poly) := by
          rw [hpow2]
          dsimp only [gt1, Rt, Qt]
          have hRt : ht_poly %ₘ gt = ht_poly - gt * (ht_poly /ₘ gt) := by
            linear_combination hdiv
          rw [hRt]
          ring
        rw [hexpand]
        exact hprod_mem
  obtain ⟨gk, hgk_mon, hgk_deg, hk_poly, hmem_k⟩ := hstep (k + 1) (by omega)
  refine ⟨gk, ?_, hgk_mon, hgk_deg⟩
  have hϖk1_mem : C (ϖ ^ (k + 1)) * hk_poly ∈ J := by
    rw [pow_succ, map_mul, mul_assoc]
    exact J.mul_mem_right _ hϖk_mem
  have hsub := J.sub_mem hmem_k hϖk1_mem
  simpa using hsub

/-- Finiteness of the set of polynomial ideals `J ◁ R[X]` of given quotient cardinality `q ^ k`
and bounded monic degree `monicDeg J ≤ d`. -/
theorem finite_polyIdeals_of_card_monicDeg {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (k d : ℕ) :
    Finite {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ d} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let Ik : Ideal R := (IsLocalRing.maximalIdeal R) ^ k
  let coeffSet (J : Ideal R[X]) : Set (Fin (d + 1) → (R ⧸ Ik)) :=
    {v | ∃ p ∈ J, p.natDegree ≤ d ∧ ∀ i : Fin (d + 1), Ideal.Quotient.mk Ik (p.coeff (i : ℕ)) = v i}
  refine Finite.of_injective
    (fun J : {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ d} =>
      coeffSet J.1) ?_
  intro J₁ J₂ hEq
  apply Subtype.ext
  have hsub : ∀ A B : {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ d},
      coeffSet A.1 = coeffSet B.1 → A.1 ≤ B.1 := by
    intro A B hAB
    have hIk_le_B : Ideal.map (algebraMap R R[X]) Ik ≤ B.1 :=
      dvr_maxIdeal_pow_le_of_quotient_card (R := R) (S := R[X]) le_rfl B.2.1
    have hdeg_le_B : ∀ p ∈ A.1, p.natDegree ≤ d → p ∈ B.1 := by
      intro p hpA hp_deg
      have hv_mem : (fun i : Fin (d + 1) => Ideal.Quotient.mk Ik (p.coeff (i : ℕ))) ∈ coeffSet B.1 := by
        rw [← hAB]
        exact ⟨p, hpA, hp_deg, fun _ => rfl⟩
      rcases hv_mem with ⟨p₂, hp₂B, hp₂_deg, hp₂_eq⟩
      have hdiff_mem : p - p₂ ∈ B.1 := by
        rw [Polynomial.as_sum_support_C_mul_X_pow (p - p₂)]
        refine Submodule.sum_mem B.1 fun m hm => ?_
        refine B.1.mul_mem_right (X ^ m) ?_
        have hle_m : m ≤ d := by
          have h1 : (p - p₂).natDegree ≤ d :=
            (Polynomial.natDegree_sub_le p p₂).trans (max_le hp_deg hp₂_deg)
          exact (Polynomial.le_natDegree_of_mem_supp m hm).trans h1
        have hmk_eq := hp₂_eq ⟨m, by omega⟩
        dsimp only at hmk_eq
        have hcoeff_Ik : (p - p₂).coeff m ∈ Ik := by
          rw [Polynomial.coeff_sub, ← Ideal.Quotient.eq]
          exact hmk_eq.symm
        exact hIk_le_B (Ideal.mem_map_of_mem (algebraMap R R[X]) hcoeff_Ik)
      simpa using B.1.add_mem hdiff_mem hp₂B
    obtain ⟨g, hgA, hg_mon, hg_deg⟩ := exists_monic_mem_of_monicDeg A.2.1
    let G : R[X] := X ^ (d - monicDeg A.1) * g
    have hG_mon : G.Monic := (Polynomial.monic_X_pow _).mul hg_mon
    have hG_deg : G.natDegree = d := by
      dsimp only [G]
      rw [(Polynomial.monic_X_pow (d - monicDeg A.1)).natDegree_mul hg_mon,
        Polynomial.natDegree_X_pow, hg_deg, Nat.sub_add_cancel A.2.2]
    have hG_A : G ∈ A.1 := A.1.mul_mem_left _ hgA
    have hG_B : G ∈ B.1 := hdeg_le_B G hG_A (le_of_eq hG_deg)
    intro f hfA
    have hdiv := Polynomial.modByMonic_add_div f G
    have hrem_A : f %ₘ G ∈ A.1 := by
      have heq_rem : f %ₘ G = f - G * (f /ₘ G) := by linear_combination hdiv
      rw [heq_rem]
      exact A.1.sub_mem hfA (A.1.mul_mem_right _ hG_A)
    have hrem_deg : (f %ₘ G).natDegree ≤ d := by
      by_cases hrem0 : f %ₘ G = 0
      · simp [hrem0]
      · have hlt := Polynomial.degree_modByMonic_lt f hG_mon
        rw [Polynomial.degree_eq_natDegree hrem0, Polynomial.degree_eq_natDegree hG_mon.ne_zero,
          hG_deg] at hlt
        exact le_of_lt (Nat.cast_lt.mp hlt)
    have hrem_B : f %ₘ G ∈ B.1 := hdeg_le_B (f %ₘ G) hrem_A hrem_deg
    rw [← hdiv]
    exact B.1.add_mem hrem_B (B.1.mul_mem_right _ hG_B)
  exact le_antisymm (hsub J₁ J₂ hEq) (hsub J₂ J₁ hEq.symm)

/-- The colon ideal `(J : ϖ) = {f ∈ R[X] | C ϖ * f ∈ J}`. -/
def colonUniformizer {R : Type*} [CommRing R] (ϖ : R) (J : Ideal R[X]) : Ideal R[X] :=
  J.colon {C ϖ}

@[simp]
theorem mem_colonUniformizer_iff {R : Type*} [CommRing R] {ϖ : R} {J : Ideal R[X]} {f : R[X]} :
    f ∈ colonUniformizer ϖ J ↔ C ϖ * f ∈ J := by
  rw [colonUniformizer, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

theorem le_colonUniformizer {R : Type*} [CommRing R] (ϖ : R) (J : Ideal R[X]) :
    J ≤ colonUniformizer ϖ J := Ideal.le_colon

/-- Multiplication by the uniformizer identifies the colon quotient with its image in
the polynomial quotient, as an equivalence of underlying types. -/
def colonUniformizerQuotEquivImage {R : Type*} [CommRing R] (ϖ : R) (J : Ideal R[X]) :
    (R[X] ⧸ colonUniformizer ϖ J) ≃
      (Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {C ϖ}) : Ideal (R[X] ⧸ J)) := by
  let W : Ideal (R[X] ⧸ J) := Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {C ϖ})
  let ψ_raw : R[X] →+ W :=
    { toFun := fun f =>
        ⟨Ideal.Quotient.mk J (C ϖ * f),
          Ideal.mem_map_of_mem _ (Submodule.mem_sup_right
            (Ideal.mem_span_singleton.mpr ⟨f, rfl⟩))⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext
        change Ideal.Quotient.mk J (C ϖ * (f₁ + f₂)) =
          Ideal.Quotient.mk J (C ϖ * f₁) + Ideal.Quotient.mk J (C ϖ * f₂)
        rw [mul_add, map_add] }
  have hker : ∀ f : R[X], ψ_raw f = 0 ↔ f ∈ colonUniformizer ϖ J := by
    intro f
    rw [Subtype.ext_iff]
    change Ideal.Quotient.mk J (C ϖ * f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_colonUniformizer_iff]
  let ψ : (R[X] ⧸ colonUniformizer ϖ J) → W :=
    QuotientAddGroup.lift (colonUniformizer ϖ J).toAddSubgroup ψ_raw
      (fun f hf => (hker f).mpr hf)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨fb, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]
      refine (hker (fa - fb)).mp ?_
      rw [map_sub, sub_eq_zero]
      exact hab
    · rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hg_comap : g ∈ Ideal.comap (Ideal.Quotient.mk J) W := hy
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (le_sup_left : J ≤ J ⊔ Ideal.span {C ϖ}),
        Submodule.mem_sup] at hg_comap
      rcases hg_comap with ⟨j, hjJ, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hz
      rcases hz with ⟨f, rfl⟩
      refine ⟨Ideal.Quotient.mk (colonUniformizer ϖ J) f, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk J (C ϖ * f) = Ideal.Quotient.mk J (j + C ϖ * f)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hjJ, zero_add]
  exact Equiv.ofBijective ψ hψ_bij

/-- Lagrange colon-colength identity: for any finite-quotient ideal `J ◁ R[X]` over a DVR `R`
with uniformizer `ϖ`, `|R[X] ⧸ J| = q ^ monicDeg J * |R[X] ⧸ (J : ϖ)|`. -/
theorem card_quot_eq_pow_monicDeg_mul_colon {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {J : Ideal R[X]} (hfin : Finite (R[X] ⧸ J)) :
    Nat.card (R[X] ⧸ J) =
      (residueCard R) ^ monicDeg J * Nat.card (R[X] ⧸ colonUniformizer ϖ J) := by
  let M := R[X] ⧸ J
  let W : Ideal M := Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {C ϖ})
  have hle : J ≤ J ⊔ Ideal.span {C ϖ} := le_sup_left
  have hquot_card : Nat.card (M ⧸ W) = (residueCard R) ^ monicDeg J := by
    have heq1 := DoubleQuot.quotQuotEquivQuotOfLE hle
    have heq2 := quotSupUniformizerEquivResQuot hϖ J
    exact (Nat.card_congr (heq1.trans heq2).toEquiv).trans (card_resQuot_eq_pow_monicDeg hfin)
  have hW_card : Nat.card W = Nat.card (R[X] ⧸ colonUniformizer ϖ J) :=
    Nat.card_congr (colonUniformizerQuotEquivImage ϖ J).symm
  have hlagrange : Nat.card M = Nat.card (M ⧸ W.toAddSubgroup) * Nat.card W :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
  have hquot_eq : Nat.card (M ⧸ W.toAddSubgroup) = Nat.card (M ⧸ W) := rfl
  rw [hlagrange, hquot_eq, hquot_card, hW_card]

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
