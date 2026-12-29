-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Local.ResidueCard
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.FieldTheory.Finiteness

/-! Finite-place prime-localization and exponent coordinates for number-field ideals, with the residue-ring Chinese remainder equivalence. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith.Local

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

/-- The ideal factorization of a nonzero ideal, reindexed onto the finite-place Finsupp space used by
CRT residue tuples and the Dedekind Euler product. This is a coordinate adapter, not a
second ideal factorization construction. -/
noncomputable def idealExponents (m : Ideal (𝓞 K)) : FinPlace K →₀ ℕ :=
  Finsupp.comapDomain (fun v : FinPlace K => v.asIdeal) (factorization m)
    (HeightOneSpectrum.asIdeal_injective (R := 𝓞 K)).injOn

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
      fun h' => h ((HeightOneSpectrum.asIdeal_injective h').symm)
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
    refine ⟨fun _ h => h, (HeightOneSpectrum.asIdeal_injective (R := 𝓞 K)).injOn, ?_⟩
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

end Primary

theorem primeDVR_map_ne (v w : FinPlace K) (h : w ≠ v) :
    Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) w.asIdeal = ⊤ := by
  have hn : ¬ w.asIdeal ≤ v.asIdeal := fun hle =>
    h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hle))
  obtain ⟨x, hx, hnx⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  exact (Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) w.asIdeal).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem _ hx)
    ((IsLocalization.AtPrime.isUnit_to_map_iff (PrimeDVR v) v.asIdeal x).mpr hnx)

theorem primeDVR_map_ideal {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (v : FinPlace K) :
    Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) m =
    IsLocalRing.maximalIdeal (PrimeDVR v) ^ idealExponents m v := by
  let e := idealExponents m
  calc
    _ = Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) (idealFromExponents e) := by
      rw [idealFromExponents_exponents hm]
    _ = ∏ w ∈ e.support, Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) (w.asIdeal ^ e w) :=
      map_idealFromExponents e
    _ = _ := by
      rw [Finset.prod_eq_single v]
      · rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal]
      · intro w _ hw
        rw [Ideal.map_pow, primeDVR_map_ne v w hw, ← Ideal.one_eq_top, one_pow]
      · intro hv
        simp [Finsupp.notMem_support_iff.mp hv, Ideal.one_eq_top, Ideal.map_top]

theorem primeDVR_det_multiplicity (v : FinPlace K) {c : 𝓞 K} (hc : c ≠ 0) :
    multiplicity (IsLocalRing.maximalIdeal (PrimeDVR v))
      (Ideal.span {algebraMap (𝓞 K) (PrimeDVR v) c}) =
      multiplicity v.asIdeal (Ideal.span {c}) := by
  let P := IsLocalRing.maximalIdeal (PrimeDVR v)
  have hne : P ≠ ⊥ := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (PrimeDVR v)
    change IsLocalRing.maximalIdeal (PrimeDVR v) ≠ ⊥
    rw [hπ.maximalIdeal_eq]
    exact Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero
  have hp : Irreducible P := (Ideal.prime_of_isPrime hne ((IsLocalRing.maximalIdeal.isMaximal _).isPrime)).irreducible
  have h := primeDVR_map_ideal (Ideal.span_singleton_eq_bot.not.mpr hc) v
  rw [Ideal.map_span, Set.image_singleton, idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc)] at h
  rw [h, multiplicity_eq_count_normalizedFactors hp (pow_ne_zero _ hne),
    normalizedFactors_of_irreducible_pow hp, normalize_eq, Multiset.count_replicate_self]

/-- Chinese remainder theorem at the actual residue rings of the prime localizations. -/
def residueCRT {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    (𝓞 K ⧸ m) ≃+*
      ∀ v : (idealExponents m).support,
        PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ idealExponents m v.1 := by
  let e := idealExponents m
  let p (v : e.support) := v.1.asIdeal ^ e v.1
  have hc : Pairwise (IsCoprime on p) := fun v w h =>
    HeightOneSpectrum.isCoprime_pow_of_ne v.1 w.1 (Subtype.coe_injective.ne h) _ _
  have hprod : m = ∏ v : e.support, p v := by
    rw [← idealFromExponents_exponents hm]
    exact (Finset.prod_coe_sort e.support (fun v => v.asIdeal ^ e v)).symm
  have hi : m = ⨅ v : e.support, p v := by
    rw [hprod, Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (hc.set_pairwise _)]
    simp
  exact (Ideal.quotEquivOfEq hi).trans ((Ideal.quotientInfRingEquivPiQuotient p hc).trans
    (RingEquiv.piCongrRight fun v =>
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow v.1.asIdeal (PrimeDVR v.1) (e v.1)).toRingEquiv))

theorem residueCRT_mk {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (x : 𝓞 K)
    (v : (idealExponents m).support) :
    residueCRT hm (Ideal.Quotient.mk m x) v =
      Ideal.Quotient.mk _ (algebraMap (𝓞 K) (PrimeDVR v.1) x) := by
  rfl

/-- Independent coefficient choices become independent local coefficient choices,
with no constraint on sections or residue characteristic. -/
def residueTupleEquiv {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (d : ℕ) :
    (Fin d → (𝓞 K ⧸ m)) ≃
      (∀ v : (idealExponents m).support, Fin d →
        (PrimeDVR v.1 ⧸ IsLocalRing.maximalIdeal (PrimeDVR v.1) ^ idealExponents m v.1)) where
  toFun := fun a v i => residueCRT hm (a i) v
  invFun := fun b i => (residueCRT hm).symm (fun v => b v i)
  left_inv a := by funext i; exact (residueCRT hm).symm_apply_apply (a i)
  right_inv b := by funext v i; exact congrFun ((residueCRT hm).apply_symm_apply (fun w => b w i)) v

/-- A chosen representative of a class in the finite prime-power residue ring. -/
def primeRep (v : FinPlace K) (k : ℕ)
    (x : PrimeDVR v ⧸ IsLocalRing.maximalIdeal (PrimeDVR v) ^ k) : PrimeDVR v :=
  Classical.choose (Ideal.Quotient.mk_surjective x)

omit [NumberField K] in
@[simp] theorem primeRep_mk (v : FinPlace K) (k : ℕ)
    (x : PrimeDVR v ⧸ IsLocalRing.maximalIdeal (PrimeDVR v) ^ k) :
    Ideal.Quotient.mk _ (primeRep v k x) = x :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective x)

end TruthMines.Core.NumberTheory.Arith
