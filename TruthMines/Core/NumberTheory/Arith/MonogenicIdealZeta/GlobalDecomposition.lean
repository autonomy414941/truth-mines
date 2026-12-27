-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalIdealZeta
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Finiteness

/-! # Global ideal decomposition through the actual prime localizations -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

/-- The ordinary prime localization of the ring of integers. No completion is needed
to count its finite residue-ring ideals. -/
abbrev PrimeDVR (v : FinPlace K) := Localization.AtPrime v.asIdeal

instance (v : FinPlace K) : IsDiscreteValuationRing (PrimeDVR v) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.ne_bot _

instance (v : FinPlace K) : Finite (IsLocalRing.ResidueField (PrimeDVR v)) :=
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (PrimeDVR v)).toEquiv

theorem primeDVR_residueCard (v : FinPlace K) :
    residueCard (PrimeDVR v) = v.asIdeal.absNorm := by
  exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (PrimeDVR v)).toEquiv.symm)

theorem placeIdeal_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective (fun v : FinPlace K => v.asIdeal) := fun _ _ h =>
  HeightOneSpectrum.ext h

/-- Mathlib's ideal factorization, reindexed onto the finite-place Finsupp space used by
CRT residue tuples and the Dedekind Euler product. This is a coordinate adapter, not a
second ideal factorization construction. -/
noncomputable def idealExponents (m : Ideal (𝓞 K)) : FinPlace K →₀ ℕ :=
  Finsupp.comapDomain (fun v : FinPlace K => v.asIdeal) (factorization m)
    (placeIdeal_injective K).injOn

theorem idealExponents_apply {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (v : FinPlace K) :
    idealExponents m v = multiplicity v.asIdeal m := by
  change factorization m v.asIdeal = _
  rw [factorization_eq_count, multiplicity_eq_count_normalizedFactors v.prime.irreducible hm,
    normalize_eq]

/-- The inverse coordinate adapter uses Mathlib's finite prime-power product. -/
noncomputable def idealFromExponents (e : FinPlace K →₀ ℕ) : Ideal (𝓞 K) :=
  e.prod fun v k => v.asIdeal ^ k

omit [NumberField K] in
theorem idealFromExponents_ne_bot (e : FinPlace K →₀ ℕ) :
    idealFromExponents e ≠ ⊥ := by
  exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot

omit [NumberField K] in
theorem idealFromExponents_add (e f : FinPlace K →₀ ℕ) :
    idealFromExponents (e + f) = idealFromExponents e * idealFromExponents f := by
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

omit [NumberField K] in
@[simp] theorem idealFromExponents_zero :
    idealFromExponents (0 : FinPlace K →₀ ℕ) = ⊤ := by simp [idealFromExponents, Ideal.one_eq_top]

omit [NumberField K] in
@[simp] theorem idealFromExponents_single (v : FinPlace K) (k : ℕ) :
    idealFromExponents (Finsupp.single v k) = v.asIdeal ^ k :=
  Finsupp.prod_single_index (pow_zero _)

theorem idealExponents_mul {m d : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hd : d ≠ ⊥) :
    idealExponents (m * d) = idealExponents m + idealExponents d := by
  ext v
  change factorization (m * d) v.asIdeal =
    factorization m v.asIdeal + factorization d v.asIdeal
  rw [factorization_mul hm hd, Finsupp.add_apply]

@[simp] theorem idealExponents_top :
    idealExponents (⊤ : Ideal (𝓞 K)) = 0 := by
  ext v
  change factorization (⊤ : Ideal (𝓞 K)) v.asIdeal = (0 : FinPlace K →₀ ℕ) v
  rw [← Ideal.one_eq_top, factorization_one]
  simp

theorem idealExponents_prime_pow (v : FinPlace K) (k : ℕ) :
    idealExponents (v.asIdeal ^ k) = Finsupp.single v k := by
  ext w
  change factorization (v.asIdeal ^ k) w.asIdeal = _
  rw [factorization_eq_count, normalizedFactors_of_irreducible_pow v.prime.irreducible,
    normalize_eq]
  by_cases h : v = w
  · subst w; simp
  · have hn : w.asIdeal ≠ v.asIdeal :=
      fun h' => h ((placeIdeal_injective K h').symm)
    rw [Multiset.count_replicate, Finsupp.single_eq_of_ne (Ne.symm h)]
    split_ifs with h'
    · exact (Ne.symm hn h').elim
    · rfl

theorem idealExponents_from (e : FinPlace K →₀ ℕ) :
    idealExponents (idealFromExponents e) = e := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add v k e hv hk ih =>
    rw [idealFromExponents_add, idealFromExponents_single,
      idealExponents_mul (pow_ne_zero _ v.ne_bot) (idealFromExponents_ne_bot _),
      idealExponents_prime_pow, ih]

theorem idealFromExponents_exponents {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    idealFromExponents (idealExponents m) = m := by
  have hbij : Set.BijOn (fun v : FinPlace K => v.asIdeal)
      ((fun v : FinPlace K => v.asIdeal) ⁻¹' ↑(factorization m).support)
      ↑(factorization m).support := by
    refine ⟨fun _ h => h, (placeIdeal_injective K).injOn, ?_⟩
    intro p hp
    have hmem : p ∈ normalizedFactors m := by
      have h' : p ∈ (factorization m).support := hp
      rw [support_factorization] at h'
      exact Multiset.mem_toFinset.mp h'
    obtain ⟨hp', hle⟩ := (Ideal.mem_normalizedFactors_iff hm).mp hmem
    exact ⟨⟨p, hp', ne_bot_of_le_ne_bot hm hle⟩, hp, rfl⟩
  unfold idealFromExponents idealExponents
  change (Finsupp.comapDomain (fun v : FinPlace K => v.asIdeal) (factorization m)
    hbij.injOn).prod ((fun p k => p ^ k) ∘ fun v => v.asIdeal) = m
  rw [Finsupp.prod_comapDomain _ _ _ hbij]
  simp only [Finsupp.prod, support_factorization, factorization_eq_count]
  exact (Finset.prod_multiset_map_count (normalizedFactors m) id).symm.trans
    (by rw [Multiset.map_id, Ideal.prod_normalizedFactors_eq_self hm])

theorem idealExponents_injective {m d : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hd : d ≠ ⊥)
    (h : idealExponents m = idealExponents d) : m = d := by
  rw [← idealFromExponents_exponents hm, ← idealFromExponents_exponents hd, h]

/-- The exact modulus power comparison on the monogenic quotient. -/
def monogenicLocalizationEquiv (v : FinPlace K) (b n : ℕ)
    (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) :
    (MonogenicOrder (𝓞 K) n a c ⧸ Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) (v.asIdeal ^ b))
      ≃+*
    (MonogenicOrder (PrimeDVR v) n
      (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) ⧸
        Ideal.map (algebraMap (PrimeDVR v) (MonogenicOrder (PrimeDVR v) n
          (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
          (algebraMap (𝓞 K) (PrimeDVR v) c))) (IsLocalRing.maximalIdeal (PrimeDVR v) ^ b)) := by
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow v.asIdeal (PrimeDVR v) b).toRingEquiv
  refine (monogenicQuotBaseChangeEquiv (v.asIdeal ^ b) n a c).trans
    ((AdjoinRoot.mapRingEquiv e _ _ ?_).trans
      (monogenicQuotBaseChangeEquiv (IsLocalRing.maximalIdeal (PrimeDVR v) ^ b) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
        (algebraMap (𝓞 K) (PrimeDVR v) c)).symm)
  rw [steinbergCharPoly_map]
  apply Associated.of_eq
  congr 1

/-! ## Finite DVR module lengths and primary indices -/

/-- A finite module over a DVR has order a power of the residue-field cardinality. -/
theorem finiteDVR_card_pow {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    [AddCommGroup M] [Module R M] [Finite M] :
    ∃ k : ℕ, Nat.card M = residueCard R ^ k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hfinite : ∃ b, ∀ x : M, (π ^ b) • x = 0 :=
    ⟨Nat.log (residueCard R) (Nat.card M),
      dvr_uniformizer_pow_smul_eq_zero_of_card_lt hπ
        (Nat.lt_pow_succ_log_self (residueCard_one_lt R) (Nat.card M))⟩
  have hlength : ∀ b (N : Submodule R M), (∀ x ∈ N, (π ^ b) • x = 0) →
      ∃ k : ℕ, Nat.card N = residueCard R ^ k := by
    intro b
    induction b with
    | zero =>
      intro N hN
      have hbot : N = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro x hx
        simpa using hN x hx
      subst N
      exact ⟨0, by simp⟩
    | succ b ih =>
      intro N hN
      let P := N.map (LinearMap.lsmul R M π)
      have hPN : P ≤ N := by
        rintro _ ⟨x, hx, rfl⟩
        exact N.smul_mem _ hx
      have hP : ∀ y ∈ P, (π ^ b) • y = 0 := by
        rintro _ ⟨x, hx, rfl⟩
        change (π ^ b) • (π • x) = 0
        rw [smul_smul, ← pow_succ]
        exact hN x hx
      obtain ⟨e, he⟩ := ih P hP
      let Q := P.comap N.subtype
      have hQc : Nat.card Q = Nat.card P := Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hPN x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have htor : Module.IsTorsionBySet R (N ⧸ Q) (IsLocalRing.maximalIdeal R : Set R) := by
        rw [Module.isTorsionBySet_iff_subset_annihilator]
        intro r hr
        change r ∈ Module.annihilator R (N ⧸ Q)
        rw [Module.mem_annihilator]
        intro z
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Q z
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change r • x.1 ∈ P
        change r ∈ IsLocalRing.maximalIdeal R at hr
        rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hr
        obtain ⟨s, rfl⟩ := hr
        refine ⟨s • x.1, N.smul_mem s x.2, ?_⟩
        rw [LinearMap.lsmul_apply, smul_smul]
      let : Module (IsLocalRing.ResidueField R) (N ⧸ Q) := htor.module
      let : Finite (N ⧸ Q) := Finite.of_surjective (Submodule.Quotient.mk (p := Q))
        (Submodule.Quotient.mk_surjective Q)
      have hcard := Module.natCard_eq_pow_finrank
        (K := IsLocalRing.ResidueField R) (V := N ⧸ Q)
      refine ⟨Module.finrank (IsLocalRing.ResidueField R) (N ⧸ Q) + e, ?_⟩
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Q.toAddSubgroup]
      change Nat.card (N ⧸ Q) * Nat.card Q = _
      rw [hQc, he, hcard, pow_add]
      rfl
  obtain ⟨b, hb⟩ := hfinite
  obtain ⟨k, hk⟩ := hlength b ⊤ (fun x _ => hb x)
  exact ⟨k, (Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).toEquiv).symm.trans hk⟩

/-- A finite primary quotient has a residue-length index which itself annihilates the quotient. -/
theorem primary_index_length {S : Type*} [CommRing S] [Algebra (𝓞 K) S]
    (v : FinPlace K) (b : ℕ) (I : Ideal S) [Finite (S ⧸ I)]
    (hI : Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ b) ≤ I) :
    ∃ e : ℕ, Nat.card (S ⧸ I) = v.asIdeal.absNorm ^ e ∧
      Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ e) ≤ I := by
  let g : 𝓞 K →+* S ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap (𝓞 K) S)
  let f : (𝓞 K ⧸ v.asIdeal ^ b) →+* S ⧸ I :=
    Ideal.Quotient.lift _ g (fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI (Ideal.mem_map_of_mem _ hx)))
  have hu : ∀ y : v.asIdeal.primeCompl, IsUnit (g y) := by
    intro y
    exact (Ideal.Quotient.isUnit_mk_pow_of_notMem (n := b) v.asIdeal y.2).map f
  let g' : PrimeDVR v →+* S ⧸ I :=
    IsLocalization.lift (M := v.asIdeal.primeCompl) hu
  let : Algebra (PrimeDVR v) (S ⧸ I) := g'.toAlgebra
  obtain ⟨e, he⟩ := finiteDVR_card_pow (R := PrimeDVR v) (M := S ⧸ I)
  refine ⟨e, he.trans (by rw [primeDVR_residueCard]), ?_⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (PrimeDVR v)
  have hq := residueCard_one_lt (PrimeDVR v)
  have hann : (π ^ e) • (1 : S ⧸ I) = 0 :=
    dvr_uniformizer_pow_smul_eq_zero_of_card_lt hπ
      (he ▸ Nat.pow_lt_pow_right hq (Nat.lt_succ_self e)) 1
  have hz : g' (π ^ e) = 0 := by
    rwa [Algebra.smul_def, mul_one] at hann
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hx' : algebraMap (𝓞 K) (PrimeDVR v) x ∈
      IsLocalRing.maximalIdeal (PrimeDVR v) ^ e := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx'
  obtain ⟨s, hs⟩ := hx'
  have hzero : g' (algebraMap (𝓞 K) (PrimeDVR v) x) = 0 := by rw [hs, map_mul, hz, zero_mul]
  rw [IsLocalization.lift_eq (S := PrimeDVR v) hu] at hzero
  change Ideal.Quotient.mk I (algebraMap (𝓞 K) S x) = 0 at hzero
  change algebraMap (𝓞 K) S x ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

/-! ## Products of pairwise coprime primary ideals -/

private theorem sup_product_ge {S ι : Type*} [CommRing S] (I : Ideal S)
    (A : ι → Ideal S) (s : Finset ι) :
    (∏ v ∈ s, (I ⊔ A v)) ≤ I ⊔ ∏ v ∈ s, A v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    refine (Ideal.mul_mono_right (I := I ⊔ A v) ih).trans ?_
    rw [Ideal.mul_sup]
    apply sup_le
    · exact Ideal.mul_le_right.trans le_sup_left
    · rw [Ideal.sup_mul]
      exact sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right

theorem primary_product_eq {S ι : Type*} [CommRing S] (I : Ideal S)
    (A : ι → Ideal S) (s : Finset ι)
    (hc : (s : Set ι).Pairwise (IsCoprime on A))
    (hI : (∏ v ∈ s, A v) ≤ I) : (∏ v ∈ s, (I ⊔ A v)) = I := by
  apply le_antisymm
  · simpa [sup_eq_left.mpr hI] using sup_product_ge I A s
  · rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf fun v => le_iInf fun _ => le_sup_left
    · intro v hv w hw hne
      change IsCoprime (I ⊔ A v) (I ⊔ A w)
      rw [Ideal.isCoprime_iff_sup_eq]
      have h := (hc hv hw hne).sup_eq
      exact top_unique (h ▸ sup_le (le_sup_right.trans le_sup_left)
        (le_sup_right.trans le_sup_right))

theorem primary_product_sup {S ι : Type*} [CommRing S] (s : Finset ι)
    (A J : ι → Ideal S) (hc : (s : Set ι).Pairwise (IsCoprime on A))
    (hJ : ∀ v ∈ s, A v ≤ J v) {v : ι} (hv : v ∈ s) :
    (∏ w ∈ s, J w) ⊔ A v = J v := by
  classical
  rw [← Finset.mul_prod_erase s J hv]
  have hcop : A v ⊔ ∏ w ∈ s.erase v, J w = ⊤ := by
    apply Ideal.sup_prod_eq_top
    intro w hw
    have h := (hc hv (Finset.mem_of_mem_erase hw) (Ne.symm (Finset.ne_of_mem_erase hw))).sup_eq
    exact top_unique (h ▸ sup_le le_sup_left ((hJ w (Finset.mem_of_mem_erase hw)).trans le_sup_right))
  rw [Ideal.mul_sup_eq_of_coprime_right (by simpa only [sup_comm] using hcop)]
  exact sup_eq_left.mpr (hJ v hv)

/-! ## Ideal-indexed primary products -/

theorem absNorm_prime_gt_one (v : FinPlace K) : 1 < v.asIdeal.absNorm := by
  rw [← primeDVR_residueCard v]
  exact residueCard_one_lt _

theorem idealFromExponents_norm (e : FinPlace K →₀ ℕ) :
    (idealFromExponents e).absNorm = ∏ v ∈ e.support, v.asIdeal.absNorm ^ e v := by
  simp [idealFromExponents, Finsupp.prod, map_prod, map_pow]

section Primary

variable {S : Type*} [CommRing S] [Algebra (𝓞 K) S]

abbrev primaryIdeal (e : FinPlace K →₀ ℕ) (v : FinPlace K) : Ideal S :=
  Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ e v)

omit [NumberField K] in
theorem map_idealFromExponents (e : FinPlace K →₀ ℕ) :
    Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) =
      ∏ v ∈ e.support, primaryIdeal (S := S) e v := by
  exact map_prod (Ideal.mapHom (algebraMap (𝓞 K) S)) _ _

theorem primaryIdeal_pairwise (e : FinPlace K →₀ ℕ) :
    Pairwise (IsCoprime on primaryIdeal (S := S) e) := by
  intro v w hvw
  change IsCoprime (primaryIdeal (S := S) e v) (primaryIdeal e w)
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
    (HeightOneSpectrum.isCoprime_pow_of_ne v w hvw _ _).sup_eq, Ideal.map_top]

omit [NumberField K] in
theorem map_idealFromExponents_le_primary (e : FinPlace K →₀ ℕ) (v : FinPlace K) :
    Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) ≤ primaryIdeal (S := S) e v := by
  by_cases hv : v ∈ e.support
  · rw [map_idealFromExponents]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hv)
  · simp [primaryIdeal, Finsupp.notMem_support_iff.mp hv, Ideal.map_top]

/-- Once the index modulus annihilates the quotient, all sufficiently high primary
truncations of the quotient agree with the index truncation. -/
theorem sup_map_prime_pow_stable (I : Ideal S) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h : Ideal.map (algebraMap (𝓞 K) S) m ≤ I) (v : FinPlace K) {b : ℕ}
    (hb : idealExponents m v ≤ b) :
    I ⊔ Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ b) =
      I ⊔ primaryIdeal (S := S) (idealExponents m) v := by
  calc
    _ = I ⊔ (Ideal.map (algebraMap (𝓞 K) S) m ⊔
        Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ b)) := by
          rw [← sup_assoc, sup_eq_left.mpr h]
    _ = _ := by
      rw [← Ideal.map_sup, sup_comm m, Ideal.irreducible_pow_sup hm v.prime.irreducible]
      change (I ⊔ Ideal.map (algebraMap (𝓞 K) S)
        (v.asIdeal ^ min (idealExponents m v) b)) = _
      rw [min_eq_left hb]

theorem card_quotient_primary_product {ι : Type*} (s : Finset ι) (J : ι → Ideal S)
    (hc : (s : Set ι).Pairwise (IsCoprime on J)) :
    Nat.card (S ⧸ ∏ v ∈ s, J v) = ∏ v ∈ s, Nat.card (S ⧸ J v) := by
  have hc' : Pairwise (IsCoprime on (fun v : s => J v)) :=
    fun v w hn => hc v.2 w.2 (Subtype.coe_injective.ne hn)
  have hi : (∏ v ∈ s, J v) = ⨅ v : s, J v := by
    rw [← Finset.prod_coe_sort s J, Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun v : s => J v) (by simpa using hc'.set_pairwise Set.univ)]
    simp
  rw [Nat.card_congr ((Ideal.quotEquivOfEq hi).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun v : s => J v) hc')).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort s (fun v => Nat.card (S ⧸ J v))

end Primary

/-! ## The genuine global index ideal -/

theorem hasIndexIdeal_card {n : ℕ} {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) {m : Ideal (𝓞 K)}
    (h : HasIndexIdeal I m) : Nat.card (_ ⧸ I) = m.absNorm := by
  obtain ⟨hm, hI, hcard⟩ := h
  let e := idealExponents m
  let A := primaryIdeal (S := MonogenicOrder (𝓞 K) n a c) e
  have hs : (∏ v ∈ e.support, A v) ≤ I := by
    rw [← map_idealFromExponents, idealFromExponents_exponents hm]
    exact hI
  have hp := primary_product_eq I A e.support ((primaryIdeal_pairwise (S := MonogenicOrder (𝓞 K) n a c) e).set_pairwise _) hs
  have hc : (e.support : Set (FinPlace K)).Pairwise (IsCoprime on fun v => I ⊔ A v) := by
    intro v hv w hw hn
    change IsCoprime (I ⊔ A v) (I ⊔ A w)
    rw [Ideal.isCoprime_iff_sup_eq]
    have htop := (primaryIdeal_pairwise (S := MonogenicOrder (𝓞 K) n a c) e hn).sup_eq
    exact top_unique (htop ▸ sup_le (le_sup_right.trans le_sup_left)
      (le_sup_right.trans le_sup_right))
  rw [← hp, card_quotient_primary_product e.support _ hc,
    ← idealFromExponents_exponents hm, idealFromExponents_norm]
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only [A, e, primaryIdeal]
  rw [idealExponents_apply hm]
  exact hcard v

theorem hasIndexIdeal_unique {n : ℕ} {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) {m d : Ideal (𝓞 K)}
    (hm : HasIndexIdeal I m) (hd : HasIndexIdeal I d) : m = d := by
  apply idealExponents_injective hm.1 hd.1
  ext v
  let b := max (idealExponents m v) (idealExponents d v)
  have hsup := (sup_map_prime_pow_stable I hm.1 hm.2.1 v (le_max_left _ _)).symm.trans
    (sup_map_prime_pow_stable I hd.1 hd.2.1 v (le_max_right _ _))
  have hmc := hm.2.2 v
  have hdc := hd.2.2 v
  rw [← idealExponents_apply hm.1] at hmc
  rw [← idealExponents_apply hd.1] at hdc
  change Nat.card (_ ⧸ (I ⊔ primaryIdeal (idealExponents m) v)) = _ at hmc
  change Nat.card (_ ⧸ (I ⊔ primaryIdeal (idealExponents d) v)) = _ at hdc
  rw [hsup, hdc] at hmc
  exact (Nat.pow_right_injective (absNorm_prime_gt_one v)) hmc.symm

theorem hasIndexIdeal_exists {n : ℕ} {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) (hcard : 0 < Nat.card (_ ⧸ I)) :
    ∃ m : Ideal (𝓞 K), HasIndexIdeal I m := by
  let S := MonogenicOrder (𝓞 K) n a c
  let N := Nat.card (S ⧸ I)
  let m₀ : Ideal (𝓞 K) := Ideal.span {(N : 𝓞 K)}
  have hm₀ : m₀ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hcard.ne')
  have hI₀ : Ideal.map (algebraMap (𝓞 K) S) m₀ ≤ I := by
    dsimp only [m₀]
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_natCast]
    exact (nsmul_one (A := S ⧸ I) N).symm.trans (card_nsmul_eq_zero' (x := (1 : S ⧸ I)))
  let b := idealExponents m₀
  let A := primaryIdeal (S := S) b
  have hs : (∏ v ∈ b.support, A v) ≤ I := by
    rw [← map_idealFromExponents, idealFromExponents_exponents hm₀]
    exact hI₀
  have hp := primary_product_eq I A b.support ((primaryIdeal_pairwise (S := S) b).set_pairwise _) hs
  let : Finite (S ⧸ I) := Nat.finite_of_card_ne_zero hcard.ne'
  have hex (v : FinPlace K) :
      ∃ k : ℕ, Nat.card (S ⧸ (I ⊔ A v)) = v.asIdeal.absNorm ^ k ∧
        Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ k) ≤ I ⊔ A v := by
    let : Finite (S ⧸ (I ⊔ A v)) := Finite.of_surjective
      (Ideal.Quotient.factor le_sup_left) (Ideal.Quotient.factor_surjective le_sup_left)
    exact primary_index_length v (b v) _ le_sup_right
  choose f hf using hex
  have hzero (v : FinPlace K) (hv : v ∉ b.support) : f v = 0 := by
    have hz : b v = 0 := Finsupp.notMem_support_iff.mp hv
    have h := (hf v).1
    simp [A, primaryIdeal, hz, Ideal.map_top] at h
    exact Nat.pow_right_injective (absNorm_prime_gt_one v) (h.symm.trans (pow_zero _).symm)
  let e : FinPlace K →₀ ℕ := Finsupp.onFinset b.support f
    (fun v hv => by_contra fun hn => hv (hzero v hn))
  have he (v : FinPlace K) : e v = f v := Finsupp.onFinset_apply
  let m := idealFromExponents e
  have hm : m ≠ ⊥ := idealFromExponents_ne_bot e
  have hem : idealExponents m = e := idealExponents_from e
  have hIm : Ideal.map (algebraMap (𝓞 K) S) m ≤ I := by
    rw [← hp, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · refine le_iInf fun v => le_iInf fun _ => ?_
      exact (map_idealFromExponents_le_primary e v).trans (by simpa only [primaryIdeal, he] using (hf v).2)
    · intro v hv w hw hn
      change IsCoprime (I ⊔ A v) (I ⊔ A w)
      rw [Ideal.isCoprime_iff_sup_eq]
      have hc := (primaryIdeal_pairwise (S := S) b hn).sup_eq
      exact top_unique (hc ▸ sup_le (le_sup_right.trans le_sup_left)
        (le_sup_right.trans le_sup_right))
  refine ⟨m, hm, hIm, ?_⟩
  intro v
  have hsup := (sup_map_prime_pow_stable I hm hIm v
    (le_max_left (idealExponents m v) (idealExponents m₀ v))).symm.trans
    (sup_map_prime_pow_stable I hm₀ hI₀ v (le_max_right _ _))
  rw [← idealExponents_apply hm]
  change Nat.card (S ⧸ (I ⊔ primaryIdeal (idealExponents m) v)) =
    v.asIdeal.absNorm ^ idealExponents m v
  rw [hsup, hem, he]
  exact (hf v).1

theorem global_index_exists_unique {n : ℕ} {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) (hI : 0 < Nat.card (_ ⧸ I)) :
    ∃! m : Ideal (𝓞 K), HasIndexIdeal I m ∧ Nat.card (_ ⧸ I) = m.absNorm := by
  obtain ⟨m, hm⟩ := hasIndexIdeal_exists I hI
  exact ⟨m, ⟨hm, hasIndexIdeal_card I hm⟩, fun d hd => hasIndexIdeal_unique I hd.1 hm⟩

/-! ## Exact primary factorization of ideal counts -/

theorem localIdealCount_zero {R : Type*} [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    localIdealCount R n a c 0 = 1 := by
  unfold localIdealCount
  simp only [pow_zero]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⊤, by simp⟩, ?_⟩
  intro J
  apply Subtype.ext
  let : Subsingleton (MonogenicOrder R n a c ⧸ J.1) :=
    (Nat.card_eq_one_iff_unique.mp J.2).1
  exact (Ideal.eq_top_iff_one _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _))

theorem primaryIdeal_count_eq_local (v : FinPlace K) (k n : ℕ)
    (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) :
    Nat.card {I : Ideal (MonogenicOrder (𝓞 K) n a c) //
      Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) (v.asIdeal ^ k) ≤ I ∧
      Nat.card (_ ⧸ I) = v.asIdeal.absNorm ^ k} =
    localIdealCount (PrimeDVR v) n
      (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) k := by
  rw [← primeDVR_residueCard v]
  let R := PrimeDVR v
  let S := MonogenicOrder R n (fun i => algebraMap (𝓞 K) R (a i)) (algebraMap (𝓞 K) R c)
  let A := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R ^ k)
  refine Nat.card_congr ((idealAboveCardEquivQuotIdeal _ _).trans
    ((idealCardSubtypeEquivOfRingEquiv (monogenicLocalizationEquiv v k n a c) _).trans
      ((idealAboveCardEquivQuotIdeal A _).symm.trans ?_)))
  exact
    { toFun := fun J => ⟨J.1, J.2.2⟩
      invFun := fun J => ⟨J.1, dvr_maxIdeal_pow_le_of_quotient_card le_rfl J.2, J.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The primary factorization on ideals, independent of the monogenic presentation. -/
def primaryIndexEquiv {S : Type*} [CommRing S] [Algebra (𝓞 K) S]
    (e : FinPlace K →₀ ℕ) :
    {I : Ideal S // Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) ≤ I ∧
      ∀ v : FinPlace K, Nat.card (S ⧸ (I ⊔ primaryIdeal e v)) = v.asIdeal.absNorm ^ e v}
    ≃ (∀ v : e.support, {J : Ideal S // primaryIdeal e v.1 ≤ J ∧
      Nat.card (S ⧸ J) = v.1.asIdeal.absNorm ^ e v.1}) := by
  let A := primaryIdeal (S := S) e
  let T (v : e.support) := {J : Ideal S // A v.1 ≤ J ∧ Nat.card (S ⧸ J) = v.1.asIdeal.absNorm ^ e v.1}
  let U := {I : Ideal S // Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) ≤ I ∧
      ∀ v : FinPlace K, Nat.card (S ⧸ (I ⊔ A v)) = v.asIdeal.absNorm ^ e v}
  have hc : Pairwise (IsCoprime on fun v : e.support => A v.1) :=
    fun v w h => primaryIdeal_pairwise e (Subtype.coe_injective.ne h)
  have hmap : Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) = ∏ v : e.support, A v.1 := by
    rw [Finset.prod_coe_sort e.support A, ← map_idealFromExponents]
  let f : U → ∀ v : e.support, T v :=
    fun I v => ⟨I.1 ⊔ A v.1, le_sup_right, I.2.2 v.1⟩
  let g : (∀ v : e.support, T v) → U :=
    fun J => ⟨∏ v, (J v).1, hmap ▸ Finset.prod_le_prod (fun v _ => (J v).2.1), by
      intro v
      by_cases hv : v ∈ e.support
      · let w : e.support := ⟨v, hv⟩
        change Nat.card (S ⧸ ((∏ w, (J w).1) ⊔ A w.1)) = _
        rw [primary_product_sup Finset.univ (fun u : e.support => A u.1)
          (fun u => (J u).1) (hc.set_pairwise _) (fun u _ => (J u).2.1)
          (v := w) (Finset.mem_univ _)]
        exact (J w).2.2
      · have hz : e v = 0 := Finsupp.notMem_support_iff.mp hv
        simp [A, primaryIdeal, hz, Ideal.map_top]⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun I => Subtype.ext
        (primary_product_eq I.1 (fun v : e.support => A v.1) Finset.univ
          (hc.set_pairwise _) (hmap ▸ I.2.1))
      right_inv := fun J => by
        funext v
        apply Subtype.ext
        exact primary_product_sup Finset.univ (fun v : e.support => A v.1)
          (fun v => (J v).1) (hc.set_pairwise _) (fun v _ => (J v).2.1)
          (Finset.mem_univ v) }

theorem globalIdealCount_eq_prod (n : ℕ) (a : Fin (n - 1) → 𝓞 K)
    (c : 𝓞 K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    globalIdealCount K n a c m =
      ∏ v ∈ (idealExponents m).support,
        localIdealCount (PrimeDVR v) n
          (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
          (algebraMap (𝓞 K) (PrimeDVR v) c) (idealExponents m v) := by
  let S := MonogenicOrder (𝓞 K) n a c
  let e := idealExponents m
  let A := primaryIdeal (S := S) e
  have H : {I : Ideal S // HasIndexIdeal I m} ≃
      {I : Ideal S // Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) ≤ I ∧
        ∀ v : FinPlace K, Nat.card (S ⧸ (I ⊔ A v)) = v.asIdeal.absNorm ^ e v} :=
    Equiv.subtypeEquivRight fun I => by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · change Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents (idealExponents m)) ≤ I
          rw [idealFromExponents_exponents hm]
          exact h.2.1
        · intro v
          have hv := h.2.2 v
          rw [← idealExponents_apply hm] at hv
          exact hv
      · intro h
        refine ⟨hm, ?_, ?_⟩
        · have hI := h.1
          change Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents (idealExponents m)) ≤ I at hI
          rw [idealFromExponents_exponents hm] at hI
          exact hI
        · intro v
          have hv := h.2 v
          change Nat.card (S ⧸ (I ⊔ Ideal.map (algebraMap (𝓞 K) S) (v.asIdeal ^ idealExponents m v))) =
            v.asIdeal.absNorm ^ idealExponents m v at hv
          rw [idealExponents_apply hm] at hv
          exact hv
  unfold globalIdealCount
  rw [Nat.card_congr (H.trans (primaryIndexEquiv (S := S) e)), Nat.card_pi]
  rw [← Finset.prod_coe_sort e.support (fun v : FinPlace K =>
    localIdealCount (PrimeDVR v) n (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) (e v))]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact primaryIdeal_count_eq_local v.1 (e v.1) n a c

theorem globalIdealCount_eq_prod_of_subset (n : ℕ) (a : Fin (n - 1) → 𝓞 K)
    (c : 𝓞 K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (s : Finset (FinPlace K))
    (hs : (idealExponents m).support ⊆ s) :
    globalIdealCount K n a c m =
      ∏ v ∈ s, localIdealCount (PrimeDVR v) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
        (algebraMap (𝓞 K) (PrimeDVR v) c) (idealExponents m v) := by
  rw [globalIdealCount_eq_prod n a c hm]
  refine Finset.prod_subset hs fun v _ hv => ?_
  rw [Finsupp.notMem_support_iff.mp hv, localIdealCount_zero]

/-! ## Möbius deconvolution in prime-exponent coordinates -/

theorem prime_pow_dvd_iff_exponent (v : FinPlace K) (k : ℕ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    v.asIdeal ^ k ∣ m ↔ k ≤ idealExponents m v := by
  constructor
  · rintro ⟨d, rfl⟩
    have hd : d ≠ ⊥ := fun h => hm (by rw [h, ← Ideal.zero_eq_bot, mul_zero])
    rw [idealExponents_mul (pow_ne_zero _ v.ne_bot) hd, idealExponents_prime_pow,
      Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · intro hk
    let f := idealExponents m - Finsupp.single v k
    have hsum : Finsupp.single v k + f = idealExponents m := by
      rw [add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hk)]
    refine ⟨idealFromExponents f, ?_⟩
    rw [← idealFromExponents_single v k, ← idealFromExponents_add, hsum,
      idealFromExponents_exponents hm]

/-- The single prime-power Möbius function. -/
def primeMoebius (k : ℕ) : ℤ := if k ≤ 1 then (-1) ^ k else 0

@[simp] theorem primeMoebius_zero : primeMoebius 0 = 1 := by decide
@[simp] theorem primeMoebius_one : primeMoebius 1 = -1 := by decide

theorem idealMoebius_eq_prod {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    idealMoebius m = ∏ v ∈ (idealExponents m).support, primeMoebius (idealExponents m v) := by
  unfold idealMoebius
  simp only [hm, ↓reduceIte]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    have he := (prime_pow_dvd_iff_exponent v 2 hm).mp hv
    have hs : v ∈ (idealExponents m).support := Finsupp.mem_support_iff.mpr (by omega)
    symm
    exact Finset.prod_eq_zero hs (by simp [primeMoebius, show ¬ idealExponents m v ≤ 1 by omega])
  · let e := idealExponents m
    have hc : Nat.card {v : FinPlace K // v.asIdeal ∣ m} = e.support.card := by
      let H : {v : FinPlace K // v.asIdeal ∣ m} ≃ e.support :=
        Equiv.subtypeEquivRight fun v => by
          change v.asIdeal ∣ m ↔ v ∈ (idealExponents m).support
          rw [← pow_one v.asIdeal, prime_pow_dvd_iff_exponent v 1 hm, Finsupp.mem_support_iff]
          omega
      rw [Nat.card_congr H, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hc]
    have h1 (v : FinPlace K) (hv : v ∈ e.support) : e v = 1 := by
      have hb : ¬ 2 ≤ e v := fun hh => h ⟨v, (prime_pow_dvd_iff_exponent v 2 hm).mpr hh⟩
      have hn := Finsupp.mem_support_iff.mp hv
      omega
    change (-1 : ℤ) ^ e.support.card = ∏ v ∈ e.support, primeMoebius (e v)
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun v hv => by rw [h1 v hv, primeMoebius_one])

theorem idealMoebius_eq_prod_of_subset {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (s : Finset (FinPlace K)) (hs : (idealExponents m).support ⊆ s) :
    idealMoebius m = ∏ v ∈ s, primeMoebius (idealExponents m v) := by
  rw [idealMoebius_eq_prod hm]
  exact Finset.prod_subset hs fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, primeMoebius_zero]

/-- A box of subexponents supported on the prescribed ideal's prime factors. -/
def exponentBox (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) : FinPlace K →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm (fun v : e.support => (b v : ℕ))).embDomain
    (Function.Embedding.subtype (fun v => v ∈ e.support))

omit [NumberField K] in
@[simp] theorem exponentBox_apply (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) (v : e.support) :
    exponentBox e b v = (b v : ℕ) := by
  exact Finsupp.embDomain_apply_self _ _ v

omit [NumberField K] in
theorem exponentBox_eq_zero (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) (v : FinPlace K) (hv : v ∉ e.support) :
    exponentBox e b v = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ v (by
    rintro ⟨w, rfl⟩
    exact hv w.2)

omit [NumberField K] in
theorem exponentBox_le (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) : exponentBox e b ≤ e := by
  intro v
  by_cases hv : v ∈ e.support
  · exact (exponentBox_apply e b ⟨v,hv⟩).symm ▸ Nat.le_of_lt_succ (b ⟨v,hv⟩).isLt
  · rw [exponentBox_eq_zero e b v hv]
    exact Nat.zero_le _

/-- Ordered factor pairs of an ideal are precisely choices of the first
factor's exponent at each prime of its support. -/
def factorPairEquiv {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m}
      ≃ (∀ v : (idealExponents m).support, Fin (idealExponents m v + 1)) := by
  let e := idealExponents m
  have hs (p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) //
        p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m}) :
        idealExponents p.1.1 + idealExponents p.1.2 = e := by
    rw [← idealExponents_mul p.2.1 p.2.2.1, p.2.2.2]
  let f (p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) //
        p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m})
      (v : e.support) : Fin (e v + 1) :=
    ⟨idealExponents p.1.1 v, by
      have h := DFunLike.congr_fun (hs p) (v : FinPlace K)
      simp only [Finsupp.add_apply] at h
      omega⟩
  let g (b : ∀ v : e.support, Fin (e v + 1)) :
      {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m} :=
    ⟨(idealFromExponents (exponentBox e b), idealFromExponents (e - exponentBox e b)),
      idealFromExponents_ne_bot _, idealFromExponents_ne_bot _, by
        rw [← idealFromExponents_add, add_comm, tsub_add_cancel_of_le (exponentBox_le e b),
          idealFromExponents_exponents hm]⟩
  have hf (p) : exponentBox e (f p) = idealExponents p.1.1 := by
    ext v
    by_cases hv : v ∈ e.support
    · exact exponentBox_apply e (f p) ⟨v,hv⟩
    · have he := Finsupp.notMem_support_iff.mp hv
      have h := DFunLike.congr_fun (hs p) v
      simp only [Finsupp.add_apply, he] at h
      have hz : idealExponents p.1.1 v = 0 := by omega
      rw [exponentBox_eq_zero e (f p) v hv, hz]
  refine ⟨f, g, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · change idealFromExponents (exponentBox e (f p)) = p.1.1
      rw [hf, idealFromExponents_exponents p.2.1]
    · change idealFromExponents (e - exponentBox e (f p)) = p.1.2
      rw [hf, ← hs p, add_comm, add_tsub_cancel_right, idealFromExponents_exponents p.2.2.1]
  · intro b
    funext v
    apply Fin.ext
    change idealExponents (idealFromExponents (exponentBox e b)) v = _
    rw [idealExponents_from, exponentBox_apply]

theorem factorPair_first_exponent {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (b : ∀ v : (idealExponents m).support, Fin (idealExponents m v + 1))
    (v : (idealExponents m).support) :
    idealExponents ((factorPairEquiv hm).symm b).1.1 v = (b v : ℕ) := by
  change idealExponents (idealFromExponents (exponentBox (idealExponents m) b)) v = _
  rw [idealExponents_from, exponentBox_apply]

theorem factorPair_second_exponent {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (b : ∀ v : (idealExponents m).support, Fin (idealExponents m v + 1))
    (v : (idealExponents m).support) :
    idealExponents ((factorPairEquiv hm).symm b).1.2 v = idealExponents m v - (b v : ℕ) := by
  change idealExponents (idealFromExponents (idealExponents m - exponentBox (idealExponents m) b)) v = _
  rw [idealExponents_from, Finsupp.tsub_apply, exponentBox_apply]

theorem localMoebius_sum (N : ℕ → ℕ) (k : ℕ) :
    (∑ j : Fin (k + 1), primeMoebius j * (N (k - j) : ℤ)) =
      match k with
      | 0 => N 0
      | k + 1 => (N (k + 1) : ℤ) - N k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : (∑ i : Fin k, primeMoebius (i.succ.succ : ℕ) *
        (N (k + 1 - (i.succ.succ : ℕ)) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [primeMoebius]
    rw [hrest]
    simp [sub_eq_add_neg]

theorem globalReducedIdealCoeff_eq_prod (n : ℕ) (a : Fin (n - 1) → 𝓞 K)
    (c : 𝓞 K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    globalReducedIdealCoeff K n a c m =
      ∏ v ∈ (idealExponents m).support,
        localReducedIdealCoeff (PrimeDVR v) n
          (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
          (algebraMap (𝓞 K) (PrimeDVR v) c) (idealExponents m v) := by
  let e := idealExponents m
  let E := factorPairEquiv hm
  let N (v : e.support) (k : ℕ) :=
    localIdealCount (PrimeDVR v.1) n (fun i => algebraMap (𝓞 K) (PrimeDVR v.1) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v.1) c) k
  unfold globalReducedIdealCoeff
  rw [← E.symm.tsum_eq, tsum_fintype, ← Finset.prod_coe_sort _ (fun v : FinPlace K =>
    localReducedIdealCoeff (PrimeDVR v) n (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) (e v))]
  calc
    _ = ∑ b : ∀ v : e.support, Fin (e v + 1),
        ∏ v : e.support, primeMoebius (b v) * (N v (e v - b v) : ℤ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      let p := E.symm b
      have hp : idealExponents p.1.1 + idealExponents p.1.2 = e := by
        rw [← idealExponents_mul p.2.1 p.2.2.1, p.2.2.2]
      have h₁ : (idealExponents p.1.1).support ⊆ e.support :=
        Finsupp.support_mono (hp ▸ le_self_add)
      have h₂ : (idealExponents p.1.2).support ⊆ e.support :=
        Finsupp.support_mono (hp ▸ le_add_self)
      change idealMoebius p.1.1 * (globalIdealCount K n a c p.1.2 : ℤ) = _
      rw [idealMoebius_eq_prod_of_subset p.2.1 _ h₁,
        globalIdealCount_eq_prod_of_subset n a c p.2.2.1 _ h₂,
        Nat.cast_prod, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [factorPair_first_exponent hm b v, factorPair_second_exponent hm b v]
    _ = ∏ v : e.support, ∑ j : Fin (e v + 1), primeMoebius j * (N v (e v - j) : ℤ) :=
      (Fintype.prod_sum fun (v : e.support) (j : Fin (e v + 1)) => primeMoebius j * (N v (e v - j) : ℤ)).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [localMoebius_sum]
      cases h : e v <;> rfl

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
