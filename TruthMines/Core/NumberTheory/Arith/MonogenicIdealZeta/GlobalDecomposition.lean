-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.PrimaryCount
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalIndexDefinitions
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.Finiteness

/-! # Global ideal decomposition through the actual prime localizations -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open TruthMines.Core.NumberTheory.Arith.Local

open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

/-! ## Finite DVR module lengths and primary indices -/

/-- A finite module over a DVR has order a power of the residue-field cardinality. -/
private theorem finiteDVR_card_pow {R M : Type*} [CommRing R] [IsDomain R]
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
      have hQc : Nat.card Q = Nat.card P :=
        Nat.card_congr (Submodule.comapSubtypeEquivOfLe hPN).toEquiv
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
private theorem primary_index_length {S : Type*} [CommRing S] [Algebra (𝓞 K) S]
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
  have hcard0 : Nat.card ((S ⧸ I) ⧸ (⊥ : Ideal (S ⧸ I))) =
      residueCard (PrimeDVR v) ^ e :=
    (Nat.card_congr (RingEquiv.quotientBot (S ⧸ I)).toEquiv).trans he
  have hann : Ideal.map (algebraMap (PrimeDVR v) (S ⧸ I))
      (IsLocalRing.maximalIdeal (PrimeDVR v) ^ e) ≤ ⊥ :=
    dvr_maxIdeal_pow_le_of_quotient_card (R := PrimeDVR v) (S := S ⧸ I)
      (I := ⊥) (k := e) (K := e) le_rfl hcard0
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hx' : algebraMap (𝓞 K) (PrimeDVR v) x ∈
      IsLocalRing.maximalIdeal (PrimeDVR v) ^ e := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  have hzero : g' (algebraMap (𝓞 K) (PrimeDVR v) x) = 0 := by
    change algebraMap (PrimeDVR v) (S ⧸ I) (algebraMap (𝓞 K) (PrimeDVR v) x) = 0
    exact Ideal.mem_bot.mp (hann (Ideal.mem_map_of_mem _ hx'))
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

private theorem primary_product_eq {S ι : Type*} [CommRing S] (I : Ideal S)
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

private theorem primary_product_sup {S ι : Type*} [CommRing S] (s : Finset ι)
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

section Primary

variable {S : Type*} [CommRing S] [Algebra (𝓞 K) S]

private theorem primaryIdeal_pairwise (e : FinPlace K →₀ ℕ) :
    Pairwise (IsCoprime on primaryIdeal (S := S) e) := by
  intro v w hvw
  change IsCoprime (primaryIdeal (S := S) e v) (primaryIdeal e w)
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
    (HeightOneSpectrum.isCoprime_pow_of_ne v w hvw _ _).sup_eq, Ideal.map_top]

omit [NumberField K] in
private theorem map_idealFromExponents_le_primary (e : FinPlace K →₀ ℕ) (v : FinPlace K) :
    Ideal.map (algebraMap (𝓞 K) S) (idealFromExponents e) ≤ primaryIdeal (S := S) e v := by
  by_cases hv : v ∈ e.support
  · rw [map_idealFromExponents]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hv)
  · simp [primaryIdeal, Finsupp.notMem_support_iff.mp hv, Ideal.map_top]

/-- Once the index modulus annihilates the quotient, all sufficiently high primary
truncations of the quotient agree with the index truncation. -/
private theorem sup_map_prime_pow_stable (I : Ideal S) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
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

private theorem card_quotient_primary_product {ι : Type*} (s : Finset ι) (J : ι → Ideal S)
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

private theorem hasIndexIdeal_unique {n : ℕ} {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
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
  exact (Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm v)) hmc.symm

private theorem hasIndexIdeal_exists {n : ℕ} {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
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
    exact Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm v) (h.symm.trans (pow_zero _).symm)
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

/-- The primary factorization on ideals, independent of the monogenic presentation. -/
private def primaryIndexEquiv {S : Type*} [CommRing S] [Algebra (𝓞 K) S]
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

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
