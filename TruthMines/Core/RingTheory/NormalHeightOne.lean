module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Intersection of the height-one localizations of a normal Noetherian domain
The denominator ideal of a rational element not in the domain has a
maximal proper member among its multiples. Such a denominator ideal is
prime. After localization, if multiplication by the rational element
preserved the nonzero maximal ideal, the determinant trick would make
the element integral. Otherwise a product with an element of the
maximal ideal is a unit, making that maximal ideal principal. Krull's
principal ideal theorem therefore detects non-regularity in a
height-one localization.

Reference: Stacks Project, Lemma 10.157.6.
-/
@[expose] public section
open Set
noncomputable section
namespace TruthMines.Core.RingTheory.NormalHeightOne
universe u v
variable (R : Type u) [CommRing R] [IsDomain R] (K : Type v) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Multipliers making a rational element regular. -/
def denomIdeal (q : K) : Ideal R := (1 : Submodule R K).comap (LinearMap.toSpanSingleton R K q)

theorem mem_denomIdeal (q : K) (a : R) :
    a ∈ denomIdeal R K q ↔ ∃ b : R, algebraMap R K b = algebraMap R K a * q := by
  change (∃ b : R, b • (1 : K) = a • q) ↔ _
  simp [Algebra.smul_def]

theorem denomIdeal_ne_top_iff (q : K) :
    denomIdeal R K q ≠ ⊤ ↔ q ∉ Set.range (algebraMap R K) := by
  rw [ne_eq, Ideal.eq_top_iff_one, mem_denomIdeal]
  simp

theorem denomIdeal_smul (a : R) (q : K) (b : R) :
    b ∈ denomIdeal R K (algebraMap R K a * q) ↔ b*a ∈ denomIdeal R K q := by
  simp only [mem_denomIdeal, map_mul, mul_assoc]

theorem denomIdeal_ne_bot (q : K) : denomIdeal R K q ≠ ⊥ := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A := R) q
  intro H
  have hm : b ∈ denomIdeal R K q := by
    apply (mem_denomIdeal R K q b).2
    refine ⟨a,?_⟩
    rw [← h]
    have hb' : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    field_simp
  rw [H, Ideal.mem_bot] at hm
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) hm

variable [IsNoetherianRing R]
theorem exists_prime_denom_mul (q : K) (hq : q ∉ Set.range (algebraMap R K)) :
    ∃ a : R, (denomIdeal R K (algebraMap R K a * q)).IsPrime := by
  let S : Set (Ideal R) := { I | ∃ a : R, I = denomIdeal R K (algebraMap R K a * q) ∧ I ≠ ⊤ }
  have hS : S.Nonempty := ⟨denomIdeal R K q, 1, by simp, (denomIdeal_ne_top_iff R K q).2 hq⟩
  obtain ⟨P,hP,hmax⟩ := wellFounded_gt.has_min S hS
  obtain ⟨a,rfl,ha⟩ := hP
  let z := algebraMap R K a * q
  refine ⟨a, ?_⟩
  change (denomIdeal R K z).IsPrime
  refine ⟨ha, ?_⟩
  intro b c hbc
  by_cases hc : c ∈ denomIdeal R K z
  · exact Or.inr hc
  · left
    let Q := denomIdeal R K (algebraMap R K c * z)
    have hle : denomIdeal R K z ≤ Q := by
      intro d hd
      apply (denomIdeal_smul R K c z d).2
      exact Ideal.mul_mem_right _ _ hd
    have hcQ : Q ≠ ⊤ := by
      intro he
      have h1 : (1 : R) ∈ Q := by rw [he]; trivial
      have := (denomIdeal_smul R K c z 1).1 h1
      rw [one_mul] at this
      exact hc this
    have hQS : Q ∈ S := ⟨c*a, by simp [Q,z,mul_assoc], hcQ⟩
    have he : Q = denomIdeal R K z := hle.antisymm' (by
      by_contra hn
      exact hmax Q hQS (lt_of_le_not_ge hle hn))
    have hbQ : b ∈ Q := (denomIdeal_smul R K c z b).2 hbc
    exact he ▸ hbQ


section Local
open IsLocalRing
variable [IsLocalRing R] [IsIntegrallyClosed R]

theorem local_height_one_of_maximal_denom (z : K)
    (h : denomIdeal R K z = maximalIdeal R) : (maximalIdeal R).height = 1 := by
  have hz : z ∉ Set.range (algebraMap R K) :=
    (denomIdeal_ne_top_iff R K z).1 (by rw [h]; exact (maximalIdeal.isMaximal R).ne_top)
  have hz0 : z ≠ 0 := fun e => hz ⟨0,(map_zero _).trans e.symm⟩
  let J : Submodule R K := Submodule.map (Algebra.linearMap R K) (maximalIdeal R)
  have hJ : J ≠ ⊥ := by
    intro e
    have hne : maximalIdeal R ≠ ⊥ := h ▸ denomIdeal_ne_bot R K z
    apply hne
    apply le_antisymm _ bot_le
    intro a ha
    have hMem : algebraMap R K a ∈ J := ⟨a,ha,rfl⟩
    rw [e, Submodule.mem_bot] at hMem
    exact Ideal.mem_bot.mpr ((IsFractionRing.injective R K) (hMem.trans (map_zero _).symm))
  have hfg : J.FG := (IsNoetherian.noetherian (maximalIdeal R)).map (Algebra.linearMap R K)
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ maximalIdeal R, ∃ b ∉ maximalIdeal R,
      algebraMap R K b = algebraMap R K a * z := by
    by_contra H
    have stable : ∀ t ∈ J, z • t ∈ J := by
      rintro _ ⟨a,ha,rfl⟩
      obtain ⟨b,hb⟩ := (mem_denomIdeal R K z a).1 (h ▸ ha)
      have hb' : b ∈ maximalIdeal R := by
        by_contra hb'
        exact H ⟨a,ha,b,hb',hb⟩
      refine ⟨b,hb',?_⟩
      change algebraMap R K b = z * algebraMap R K a
      exact hb.trans (mul_comm _ _)
    exact hz (IsIntegrallyClosed.algebraMap_eq_of_integral
      (isIntegral_of_smul_mem_submodule J hJ hfg z stable))
  obtain ⟨u,hu⟩ := (IsLocalRing.notMem_maximalIdeal.mp hb)
  have hu' : algebraMap R K u.val = algebraMap R K a * z := hu ▸ hab
  have ha0 : a ≠ 0 := by
    intro e
    have H : algebraMap R K u.val = 0 := by simp [hu',e]
    exact (u.ne_zero) ((IsFractionRing.injective R K) (H.trans (map_zero _).symm))
  have he : maximalIdeal R = Ideal.span {a} := by
    apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
    intro c hc
    obtain ⟨d,hd⟩ := (mem_denomIdeal R K z c).1 (h ▸ hc)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨d*u.inv, ?_⟩
    apply (IsFractionRing.injective R K)
    apply mul_right_cancel₀ hz0
    rw [map_mul,map_mul]
    calc
      algebraMap R K c * z = algebraMap R K d := hd.symm
      _ = (algebraMap R K a * z) * (algebraMap R K d * algebraMap R K u.inv) :=
        by rw [← hu']; rw [mul_left_comm,← map_mul, u.val_inv, map_one,mul_one]
      _ = _ := by ring
  rw [he]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha0) (fun hu => (IsLocalRing.notMem_maximalIdeal.mpr hu) ha)
end Local


section Prime
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open IsLocalRing
variable (P : Ideal R) [P.IsPrime]

abbrev atPrimeSubalgebra : Subalgebra R K :=
  Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors

theorem mem_atPrime_iff_denominator (q : K) :
    q ∈ atPrimeSubalgebra R K P ↔ ∃ s ∉ P, s ∈ denomIdeal R K q := by
  unfold atPrimeSubalgebra Localization.subalgebra.ofField
  rw [Subalgebra.copy_eq, Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField]
  constructor
  · rintro ⟨a,s,hs,hq⟩
    refine ⟨s,hs,(mem_denomIdeal R K q s).2 ⟨a,?_⟩⟩
    have hs0 : algebraMap R K s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (mem_nonZeroDivisors_iff_ne_zero.mp
        (P.primeCompl_le_nonZeroDivisors hs))
    rw [hq]
    field_simp
  · rintro ⟨s,hs,h⟩
    obtain ⟨a,ha⟩ := (mem_denomIdeal R K q s).1 h
    refine ⟨a,s,hs,?_⟩
    have hs0 : algebraMap R K s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (mem_nonZeroDivisors_iff_ne_zero.mp
        (P.primeCompl_le_nonZeroDivisors hs))
    rw [ha]
    field_simp

theorem prime_denom_height_one [IsIntegrallyClosed R] (z : K) (h : denomIdeal R K z = P) :
    P.height = 1 := by
  let A := atPrimeSubalgebra R K P
  letI : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A P
  letI : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
  letI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  have hz : z ∉ A := by
    intro hz
    obtain ⟨s,hs,hd⟩ := (mem_atPrime_iff_denominator R K P z).1 hz
    exact hs (h ▸ hd)
  have he : denomIdeal A K z = maximalIdeal A := by
    apply le_antisymm
    · intro t ht
      by_contra hn
      have hu := IsLocalRing.notMem_maximalIdeal.mp hn
      have ht' := Ideal.eq_top_of_isUnit_mem _ ht hu
      exact ((denomIdeal_ne_top_iff A K z).2 (by
        rintro ⟨b,rfl⟩
        exact hz b.prop)) ht'
    · intro t ht
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A] at ht
      obtain ⟨⟨r,s⟩,hrs⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).1 ht
      obtain ⟨b,hb⟩ := (mem_denomIdeal R K z r.val).1 (h.symm ▸ r.prop)
      apply (mem_denomIdeal A K z t).2
      refine ⟨⟨(t : K)*z, ?_⟩, rfl⟩
      apply (mem_atPrime_iff_denominator R K P ((t : K)*z)).2
      refine ⟨s,s.prop,(mem_denomIdeal R K _ s).2 ⟨b,?_⟩⟩
      have H : (t : K) * algebraMap R K s = algebraMap R K r.val :=
        congrArg Subtype.val hrs
      rw [hb, ← H]
      ring
  have hh := local_height_one_of_maximal_denom A K z he
  have hh' := IsLocalization.height_under P.primeCompl (maximalIdeal A)
  rw [IsLocalization.AtPrime.under_maximalIdeal A P] at hh'
  exact hh'.trans hh
end Prime

/-- A normal noetherian domain is the intersection of its height-one localizations
inside its fraction field. -/
theorem mem_range_iff_height_one [IsIntegrallyClosed R] (q : K) :
    q ∈ Set.range (algebraMap R K) ↔
      ∀ P : PrimeSpectrum R, P.asIdeal.height = 1 → q ∈ atPrimeSubalgebra R K P.asIdeal := by
  constructor
  · rintro ⟨r,rfl⟩ P _
    exact (atPrimeSubalgebra R K P.asIdeal).algebraMap_mem r
  · intro H
    by_contra hq
    obtain ⟨a,ha⟩ := exists_prime_denom_mul R K q hq
    let P : PrimeSpectrum R := ⟨_,ha⟩
    have hP : P.asIdeal.height = 1 := prime_denom_height_one R K P.asIdeal _ rfl
    have hz := (atPrimeSubalgebra R K P.asIdeal).mul_mem
      ((atPrimeSubalgebra R K P.asIdeal).algebraMap_mem a) (H P hP)
    obtain ⟨s,hs,hd⟩ := (mem_atPrime_iff_denominator R K P.asIdeal _).1 hz
    exact hs hd

end TruthMines.Core.RingTheory.NormalHeightOne
