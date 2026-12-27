-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.NakayamaPeriodicity

/-!
# Finite-Colength Polynomial Ideals over Discrete Valuation Rings

Develops the Hermite-normal-form-free structural invariants of finite-quotient ideals `J ◁ R[X]`
over an arbitrary discrete valuation ring `R` with finite residue field `κ = R ⧸ 𝔪_R` of size
`q = residueCard R`:

1. `dvr_multiplicity_maxIdeal_span_singleton` and `card_quot_maxIdeal_pow`: valuation and
   quotient-cardinality identities `|R ⧸ 𝔪_R ^ k| = q ^ k`.
2. `quotMonicAddEquiv`: additive equivalence `(A[X] ⧸ (g)) ≃+ (Fin g.natDegree → A)` for any monic
   polynomial `g` over a commutative ring `A`.
3. `resIdeal`, `monicDeg`, and `exists_monic_mem_of_monicDeg`: mod-`𝔪_R` monic degree `d(J)` and
   Newton-division lifting of a monic degree-`d(J)` polynomial inside `J`, yielding finiteness of
   `{J ◁ R[X] : |R[X] ⧸ J| = q ^ k ∧ monicDeg J ≤ d}`.
4. `constVal` and `colonUniformizer`: constant-term valuation `μ(J)` (`ev₀(J) = 𝔪_R ^ μ(J)`) and
   the Lagrange colon-colength identity `|R[X] ⧸ J| = q ^ d(J) · |R[X] ⧸ (J : ϖ)|`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open scoped BigOperators Classical Polynomial

/-! ### 1. DVR Uniformizer Valuation, Maximal-Ideal Powers & Quotient Cardinalities -/

private lemma isUnit_of_mul_eq_one_right {R : Type*} [CommSemiring R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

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
  have hnot_le_succ : ¬ (IsLocalRing.maximalIdeal R) ^ e₀ ≤ (IsLocalRing.maximalIdeal R) ^ (e₀ + 1) := by
    intro hle
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton] at hle
    rcases hle with ⟨r, hr⟩
    have hϖ_ne : ϖ ^ e₀ ≠ 0 := pow_ne_zero e₀ hϖ.ne_zero
    have h1 : (1 : R) = ϖ * r := by
      apply mul_left_cancel₀ hϖ_ne
      calc
        ϖ ^ e₀ * 1 = ϖ ^ e₀ := mul_one _
        _ = ϖ ^ (e₀ + 1) * r := hr
        _ = ϖ ^ e₀ * (ϖ * r) := by rw [pow_succ, mul_assoc]
    exact hϖ.not_isUnit (isUnit_of_mul_eq_one_right ϖ r h1.symm)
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
    have hmem_iff :=
      (dvr_multiplicity_maxIdeal_span_singleton hϖ (pow_ne_zero m hϖ.ne_zero)).2
    have hspan_m : Ideal.span {ϖ ^ m} = (IsLocalRing.maximalIdeal R) ^ m := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    have hmult_m : multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ ^ m}) = m := by
      have h1 := (hmem_iff m).mp (by rw [← hspan_m]; exact Ideal.subset_span rfl)
      have h2 : ¬ m + 1 ≤ multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ ^ m}) := by
        intro hle
        have hmem := (hmem_iff (m + 1)).mpr hle
        rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
        rcases hmem with ⟨r, hr⟩
        have h1' : (1 : R) = ϖ * r := by
          apply mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero)
          calc
            ϖ ^ m * 1 = ϖ ^ m := mul_one _
            _ = ϖ ^ (m + 1) * r := hr
            _ = ϖ ^ m * (ϖ * r) := by rw [pow_succ, mul_assoc]
        exact hϖ.not_isUnit (isUnit_of_mul_eq_one_right ϖ r h1'.symm)
      omega
    rw [hmult_m] at hmem_iff
    have hm'_le : m' ≤ m := (hmem_iff m').mp (by
      rw [heq, ← hspan_m]
      exact Ideal.subset_span rfl)
    by_contra hne
    have hm'_lt : m' + 1 ≤ m := by omega
    have hsub : (IsLocalRing.maximalIdeal R) ^ m' ≤ (IsLocalRing.maximalIdeal R) ^ (m' + 1) := by
      calc
        (IsLocalRing.maximalIdeal R) ^ m' = (IsLocalRing.maximalIdeal R) ^ m := heq
        _ ≤ (IsLocalRing.maximalIdeal R) ^ (m' + 1) := Ideal.pow_le_pow_right hm'_lt
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton] at hsub
    rcases hsub with ⟨r, hr⟩
    have h1' : (1 : R) = ϖ * r := by
      apply mul_left_cancel₀ (pow_ne_zero m' hϖ.ne_zero)
      calc
        ϖ ^ m' * 1 = ϖ ^ m' := mul_one _
        _ = ϖ ^ (m' + 1) * r := hr
        _ = ϖ ^ m' * (ϖ * r) := by rw [pow_succ, mul_assoc]
    exact hϖ.not_isUnit (isUnit_of_mul_eq_one_right ϖ r h1'.symm)

/-- Over a DVR `R` with finite residue field of size `q`, `|R ⧸ 𝔪_R ^ k| = q ^ k`. -/
theorem card_quot_maxIdeal_pow (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (k : ℕ) :
    Nat.card (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) = (residueCard R) ^ k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, pow_zero]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Nat.card_unique
  | succ k ih =>
    let Ik : Ideal R := (IsLocalRing.maximalIdeal R) ^ k
    let Ik1 : Ideal R := (IsLocalRing.maximalIdeal R) ^ (k + 1)
    have hle : Ik1 ≤ Ik := Ideal.pow_le_pow_right (Nat.le_succ k)
    let K : Ideal (R ⧸ Ik1) := Ideal.map (Ideal.Quotient.mk Ik1) Ik
    have hquot_card : Nat.card ((R ⧸ Ik1) ⧸ K) = (residueCard R) ^ k := by
      have heq := DoubleQuot.quotQuotEquivQuotOfLE hle
      exact (Nat.card_congr heq.toEquiv).trans ih
    -- Identify `K` with `R ⧸ 𝔪_R` via multiplication by `ϖ ^ k`
    have hIk_eq : Ik = Ideal.span {ϖ ^ k} := by
      dsimp only [Ik]; rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    have hIk1_eq : Ik1 = Ideal.span {ϖ ^ (k + 1)} := by
      dsimp only [Ik1]; rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    let φ_raw : R →+ K :=
      { toFun := fun r =>
          ⟨Ideal.Quotient.mk Ik1 (r * ϖ ^ k),
            Ideal.mem_map_of_mem _ (by
              rw [hIk_eq, Ideal.mem_span_singleton]
              exact ⟨r, mul_comm _ _⟩)⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun r s => by
          apply Subtype.ext
          change Ideal.Quotient.mk Ik1 ((r + s) * ϖ ^ k) =
            Ideal.Quotient.mk Ik1 (r * ϖ ^ k) + Ideal.Quotient.mk Ik1 (s * ϖ ^ k)
          rw [add_mul, map_add] }
    have hker : ∀ r : R, φ_raw r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R := by
      intro r
      change (⟨Ideal.Quotient.mk Ik1 (r * ϖ ^ k), _⟩ : K) = 0 ↔ _
      rw [Subtype.ext_iff]
      change Ideal.Quotient.mk Ik1 (r * ϖ ^ k) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, hIk1_eq, hϖ.maximalIdeal_eq,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_right_cancel₀ (pow_ne_zero k hϖ.ne_zero)
        calc
          r * ϖ ^ k = ϖ ^ (k + 1) * t := ht
          _ = (ϖ * t) * ϖ ^ k := by rw [pow_succ']; ring
      · rintro ⟨t, rfl⟩
        refine ⟨t, ?_⟩
        rw [pow_succ']; ring
    let φ : (R ⧸ IsLocalRing.maximalIdeal R) → K :=
      QuotientAddGroup.lift (IsLocalRing.maximalIdeal R).toAddSubgroup φ_raw
        (fun r hr => (hker r).mpr hr)
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.eq]
        refine (hker (ra - rb)).mp ?_
        rw [map_sub, sub_eq_zero]
        exact hab
      · rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx_comap : x ∈ Ideal.comap (Ideal.Quotient.mk Ik1) K := hy
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle,
          hIk_eq, Ideal.mem_span_singleton] at hx_comap
        rcases hx_comap with ⟨r, rfl⟩
        refine ⟨Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r, ?_⟩
        apply Subtype.ext
        change Ideal.Quotient.mk Ik1 (r * ϖ ^ k) = Ideal.Quotient.mk Ik1 (ϖ ^ k * r)
        rw [mul_comm]
    have hK_card : Nat.card K = residueCard R :=
      (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
    have hlagrange : Nat.card (R ⧸ Ik1) = Nat.card ((R ⧸ Ik1) ⧸ K.toAddSubgroup) * Nat.card K :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K.toAddSubgroup
    have hquot_eq : Nat.card ((R ⧸ Ik1) ⧸ K.toAddSubgroup) = Nat.card ((R ⧸ Ik1) ⧸ K) := rfl
    rw [hlagrange, hquot_eq, hquot_card, hK_card, pow_succ]

instance finite_quot_maxIdeal_pow (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (k : ℕ) :
    Finite (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quot_maxIdeal_pow]
  exact (pow_pos (residueCard_pos R) k).ne'

/-! ### 2. Monic Polynomial Quotient Additive Equivalence -/

/-- For any commutative ring `A` and monic polynomial `g ∈ A[X]`, `A[X] ⧸ (g)` is additively
equivalent to `(Fin g.natDegree → A)` via `p ↦ (i ↦ (p %ₘ g).coeff i)`. -/
def quotMonicAddEquiv {A : Type*} [CommRing A] {g : A[X]} (hg : g.Monic) :
    (A[X] ⧸ Ideal.span {g}) ≃+ (Fin g.natDegree → A) := by
  by_cases hsub : Subsingleton A
  · have : Subsingleton A[X] := inferInstance
    have : Subsingleton (A[X] ⧸ Ideal.span {g}) := Ideal.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    have : Subsingleton (Fin g.natDegree → A) := inferInstance
    exact
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    have hg_deg : g.degree = (g.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hg.ne_zero
    let fwd_raw : A[X] →+ (Fin g.natDegree → A) :=
      { toFun := fun p i => (p %ₘ g).coeff (i : ℕ)
        map_zero' := by ext i; simp [Polynomial.zero_modByMonic]
        map_add' := fun p₁ p₂ => by
          ext i
          simp [Polynomial.add_modByMonic] }
    have hker : ∀ p ∈ Ideal.span {g}, fwd_raw p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      have hmod : p %ₘ g = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hp
      ext i
      change (p %ₘ g).coeff (i : ℕ) = 0
      rw [hmod, Polynomial.coeff_zero]
    let fwd : (A[X] ⧸ Ideal.span {g}) →+ (Fin g.natDegree → A) :=
      QuotientAddGroup.lift (Ideal.span {g}).toAddSubgroup fwd_raw hker
    let bwd : (Fin g.natDegree → A) → (A[X] ⧸ Ideal.span {g}) :=
      fun v => Ideal.Quotient.mk (Ideal.span {g})
        (∑ i : Fin g.natDegree, C (v i) * X ^ (i : ℕ))
    have hbwd_deg : ∀ v : Fin g.natDegree → A,
        (∑ i : Fin g.natDegree, C (v i) * X ^ (i : ℕ)).degree < g.degree := by
      intro v
      rw [hg_deg]
      by_cases hd0 : g.natDegree = 0
      · have hempty : (Finset.univ : Finset (Fin g.natDegree)) = ∅ := by
          ext i; exact Fin.elim0 (hd0 ▸ i)
        rw [hempty, Finset.sum_empty, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe g.natDegree)).mpr ?_
        intro i _
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
        exact Nat.cast_lt.mpr i.isLt
    have hpoly_sum_eq : ∀ r : A[X], r.degree < g.degree →
        (∑ i : Fin g.natDegree, C (r.coeff (i : ℕ)) * X ^ (i : ℕ)) = r := by
      intro r hr
      rw [hg_deg] at hr
      ext m
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hm : m < g.natDegree
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hj
          have hne : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
          simp [hne.symm]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · have hzero_sum :
            (∑ x : Fin g.natDegree, if m = (x : ℕ) then r.coeff (x : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : m ≠ (x : ℕ) := by have := x.isLt; omega
          simp [hne]
        rw [hzero_sum]
        symm
        refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr ?_)
        exact Nat.cast_le.mpr (by omega)
    have hleft : Function.LeftInverse bwd fwd := by
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span {g})
          (∑ i : Fin g.natDegree, C ((p %ₘ g).coeff (i : ℕ)) * X ^ (i : ℕ)) =
        Ideal.Quotient.mk (Ideal.span {g}) p
      rw [hpoly_sum_eq (p %ₘ g) (Polynomial.degree_modByMonic_lt p hg)]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(p /ₘ g), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div p g
      linear_combination hdiv
    have hright : Function.RightInverse bwd fwd := by
      intro v
      ext i
      let r : A[X] := ∑ j : Fin g.natDegree, C (v j) * X ^ (j : ℕ)
      change (r %ₘ g).coeff (i : ℕ) = v i
      have hmod : r %ₘ g = r := (Polynomial.modByMonic_eq_self_iff hg).mpr (hbwd_deg v)
      rw [hmod]
      dsimp only [r]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    exact
      { toFun := fwd
        invFun := bwd
        left_inv := hleft
        right_inv := hright
        map_add' := fwd.map_add' }

theorem card_quot_monic_span {A : Type*} [CommRing A] [Finite A] {g : A[X]} (hg : g.Monic) :
    Nat.card (A[X] ⧸ Ideal.span {g}) = (Nat.card A) ^ g.natDegree := by
  rw [Nat.card_congr (quotMonicAddEquiv hg).toEquiv]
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
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    have hcoeff : ∀ m : ℕ, ∃ r : R, f.coeff m = ϖ * r := by
      intro m
      have hm : (resPolyHom R f).coeff m = 0 := by rw [hf, Polynomial.coeff_zero]
      unfold resPolyHom at hm
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hm
      have hmem : f.coeff m ∈ IsLocalRing.maximalIdeal R :=
        Ideal.Quotient.eq_zero_iff_mem.mp hm
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      exact hmem
    choose g hg using hcoeff
    refine ⟨∑ m ∈ f.support, C (g m) * X ^ m, ?_⟩
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hg m, map_mul, mul_assoc]
  · rintro ⟨g, rfl⟩
    rw [map_mul]
    have h0 : resPolyHom R (C ϖ) = 0 := by
      unfold resPolyHom
      rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
      have hmem : ϖ ∈ IsLocalRing.maximalIdeal R := by
        rw [hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl
      have hres0 : IsLocalRing.residue R ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [hres0, map_zero]
    rw [h0, zero_mul]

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
  -- Lift `gbar` to `f₀ ∈ J` via surjectivity of `resPolyHom R`? Wait: `resIdeal J = Ideal.map (resPolyHom R) J`
  -- Since `resPolyHom R` is a RingHom, `Ideal.map (resPolyHom R) J` is STILL just the image of `J` because `resPolyHom R` is SURJECTIVE!
  have himg : ∃ f₀ ∈ J, resPolyHom R f₀ = gbar := by
    obtain ⟨f_raw, hf_raw⟩ := resPolyHom_surjective R gbar
    have hcomap : f_raw ∈ Ideal.comap (resPolyHom R) (resIdeal J) := by
      change resPolyHom R f_raw ∈ resIdeal J
      rw [hf_raw]; exact hgbar_mem
    rw [resIdeal, Ideal.comap_map_of_surjective _ (resPolyHom_surjective R),
      Submodule.mem_sup] at hcomap
    rcases hcomap with ⟨f₀, hf₀J, z, hz_ker, rfl⟩
    refine ⟨f₀, hf₀J, ?_⟩
    have hz0 : resPolyHom R z = 0 := hz_ker
    rw [map_add, hz0, add_zero] at hf_raw
    exact hf_raw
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

theorem monicDeg_eq_zero_iff_eq_top {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {J : Ideal R[X]} {k : ℕ} (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k) :
    monicDeg J = 0 ↔ J = ⊤ := by
  constructor
  · intro h0
    obtain ⟨g, hgJ, hg_mon, hg_deg⟩ := exists_monic_mem_of_monicDeg hcard
    rw [h0] at hg_deg
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hg_deg
    rw [hg1] at hgJ
    exact (Ideal.eq_top_iff_one J).mpr hgJ
  · rintro rfl
    have hfin : Finite (R[X] ⧸ (⊤ : Ideal R[X])) := by
      have : Subsingleton (R[X] ⧸ (⊤ : Ideal R[X])) := Ideal.Quotient.subsingleton_iff.mpr rfl
      infer_instance
    simpa using monicDeg_le_of_monic_mem hfin Submodule.mem_top Polynomial.monic_one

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

/-! ### 4. Constant-Term Valuation `constVal` and `: ϖ` Colon-Colength Identity -/

/-- Image of `J ◁ R[X]` under evaluation at `X = 0`. -/
def evalZeroIdeal {R : Type*} [CommRing R] (J : Ideal R[X]) : Ideal R :=
  Ideal.map (Polynomial.evalRingHom 0) J

/-- Constant-term valuation `μ(J) = v_R(ev₀(J))` of `J ◁ R[X]`. -/
def constVal {R : Type*} [CommRing R] [IsLocalRing R] (J : Ideal R[X]) : ℕ :=
  multiplicity (IsLocalRing.maximalIdeal R) (evalZeroIdeal J)

theorem evalZeroIdeal_eq_maxIdeal_pow {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {J : Ideal R[X]} {k : ℕ} (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k) :
    evalZeroIdeal J = (IsLocalRing.maximalIdeal R) ^ constVal J ∧ constVal J ≤ k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖk_J : C (ϖ ^ k) ∈ J := by
    have hle := dvr_maxIdeal_pow_le_of_quotient_card (R := R) (S := R[X]) le_rfl hcard
    apply hle
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.mem_map_of_mem (algebraMap R R[X]) (Ideal.subset_span rfl)
  have hϖk_ev : ϖ ^ k ∈ evalZeroIdeal J := by
    unfold evalZeroIdeal
    simpa using Ideal.mem_map_of_mem (Polynomial.evalRingHom 0) hϖk_J
  have hne : evalZeroIdeal J ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hϖk_ev
    exact pow_ne_zero k hϖ.ne_zero hϖk_ev
  obtain ⟨m, hm_eq⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  have hmult := dvr_multiplicity_maxIdeal_span_singleton hϖ (pow_ne_zero m hϖ.ne_zero)
  have hspan_pow : Ideal.span {ϖ ^ m} = (IsLocalRing.maximalIdeal R) ^ m := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hm_val : constVal J = m := by
    unfold constVal
    rw [hm_eq]
    have h1 := (hmult.2 m).mp (by rw [← hspan_pow]; exact Ideal.subset_span rfl)
    have h2 : ¬ m + 1 ≤ multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ ^ m}) := by
      intro hle
      have hmem := (hmult.2 (m + 1)).mpr hle
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨r, hr⟩
      have h1' : (1 : R) = ϖ * r := by
        apply mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero)
        calc
          ϖ ^ m * 1 = ϖ ^ m := mul_one _
          _ = ϖ ^ (m + 1) * r := hr
          _ = ϖ ^ m * (ϖ * r) := by rw [pow_succ, mul_assoc]
      exact hϖ.not_isUnit (isUnit_of_mul_eq_one_right ϖ r h1'.symm)
    omega
  have hev_eq : evalZeroIdeal J = (IsLocalRing.maximalIdeal R) ^ constVal J := by
    rw [hm_val, hm_eq, hspan_pow]
  refine ⟨hev_eq, ?_⟩
  rw [hm_val]
  rw [hev_eq, hm_val] at hϖk_ev
  have hk_mult2 := dvr_multiplicity_maxIdeal_span_singleton hϖ (pow_ne_zero k hϖ.ne_zero)
  have hspan_k : Ideal.span {ϖ ^ k} = (IsLocalRing.maximalIdeal R) ^ k := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hk_eq : multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ ^ k}) = k := by
    have h1 := (hk_mult2.2 k).mp (by rw [← hspan_k]; exact Ideal.subset_span rfl)
    have h2 : ¬ k + 1 ≤ multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {ϖ ^ k}) := by
      intro hle
      have hmem := (hk_mult2.2 (k + 1)).mpr hle
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨r, hr⟩
      have h1' : (1 : R) = ϖ * r := by
        apply mul_left_cancel₀ (pow_ne_zero k hϖ.ne_zero)
        calc
          ϖ ^ k * 1 = ϖ ^ k := mul_one _
          _ = ϖ ^ (k + 1) * r := hr
          _ = ϖ ^ k * (ϖ * r) := by rw [pow_succ, mul_assoc]
      exact hϖ.not_isUnit (isUnit_of_mul_eq_one_right ϖ r h1'.symm)
    omega
  have hle_mk := (hk_mult2.2 m).mp hϖk_ev
  omega

/-- Canonical isomorphism `(R[X] ⧸ (J ⊔ (X))) ≃+* (R ⧸ evalZeroIdeal J)`. -/
def quotSupXEquivEvalZeroQuot {R : Type*} [CommRing R] (J : Ideal R[X]) :
    (R[X] ⧸ (J ⊔ Ideal.span {X})) ≃+* (R ⧸ evalZeroIdeal J) := by
  let φ : R[X] →+* (R ⧸ evalZeroIdeal J) :=
    (Ideal.Quotient.mk (evalZeroIdeal J)).comp (Polynomial.evalRingHom 0)
  have hev_surj : Function.Surjective (Polynomial.evalRingHom (0 : R)) := fun r =>
    ⟨C r, by
      change Polynomial.eval (0 : R) (C r) = r
      exact Polynomial.eval_C⟩
  have hφ_surj : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp hev_surj
  have hker_ev : RingHom.ker (Polynomial.evalRingHom (0 : R)) = Ideal.span {X} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
    change Polynomial.eval (0 : R) f = 0 ↔ f.coeff 0 = 0
    rw [Polynomial.coeff_zero_eq_eval_zero]
  have hker : RingHom.ker φ = J ⊔ Ideal.span {X} := by
    ext f
    change Ideal.Quotient.mk (evalZeroIdeal J) (Polynomial.evalRingHom 0 f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change f ∈ Ideal.comap (Polynomial.evalRingHom 0) (Ideal.map (Polynomial.evalRingHom 0) J) ↔ _
    rw [Ideal.comap_map_of_surjective _ hev_surj, ← RingHom.ker_eq_comap_bot, hker_ev]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)

/-- The colon ideal `(J : ϖ) = {f ∈ R[X] | C ϖ * f ∈ J}`. -/
def colonUniformizer {R : Type*} [CommRing R] (ϖ : R) (J : Ideal R[X]) : Ideal R[X] where
  carrier := {f : R[X] | C ϖ * f ∈ J}
  add_mem' {a b} ha hb := by
    change C ϖ * (a + b) ∈ J
    rw [mul_add]
    exact J.add_mem ha hb
  zero_mem' := by
    change C ϖ * 0 ∈ J
    rw [mul_zero]
    exact J.zero_mem
  smul_mem' p {f} hf := by
    change C ϖ * (p * f) ∈ J
    rw [← mul_assoc, mul_comm (C ϖ) p, mul_assoc]
    exact J.mul_mem_left p hf

@[simp]
theorem mem_colonUniformizer_iff {R : Type*} [CommRing R] {ϖ : R} {J : Ideal R[X]} {f : R[X]} :
    f ∈ colonUniformizer ϖ J ↔ C ϖ * f ∈ J :=
  Iff.rfl

theorem le_colonUniformizer {R : Type*} [CommRing R] (ϖ : R) (J : Ideal R[X]) :
    J ≤ colonUniformizer ϖ J := fun _ hf => J.mul_mem_left (C ϖ) hf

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
  -- Identify `W` additively with `R[X] ⧸ colonUniformizer ϖ J` via `f ↦ mk J (C ϖ * f)`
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
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle,
        Submodule.mem_sup] at hg_comap
      rcases hg_comap with ⟨j, hjJ, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hz
      rcases hz with ⟨f, rfl⟩
      refine ⟨Ideal.Quotient.mk (colonUniformizer ϖ J) f, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk J (C ϖ * f) = Ideal.Quotient.mk J (j + C ϖ * f)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hjJ, zero_add]
  have hW_card : Nat.card W = Nat.card (R[X] ⧸ colonUniformizer ϖ J) :=
    Nat.card_congr (Equiv.ofBijective ψ hψ_bij).symm
  have hlagrange : Nat.card M = Nat.card (M ⧸ W.toAddSubgroup) * Nat.card W :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
  have hquot_eq : Nat.card (M ⧸ W.toAddSubgroup) = Nat.card (M ⧸ W) := rfl
  rw [hlagrange, hquot_eq, hquot_card, hW_card]

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
