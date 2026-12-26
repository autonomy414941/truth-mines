module

public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.IsPrincipal

/-! # Spreading a principal ideal from a localization at a prime
A generator of the localized ideal can be represented by an element
of the ideal after multiplication by a unit denominator. Finitely
many generators of the original ideal admit a common denominator;
inverting it makes the same element a generator. The result applies
to every realization of the corresponding basic-open localization. -/
@[expose] public section
open Set
noncomputable section
universe u v w
namespace TruthMines.Core.RingTheory.LocalPrincipalIdeal

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable (I P : Ideal R) [P.IsPrime]
variable (A : Type v) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A P]

theorem exists_principal_basicOpen (h : (I.map (algebraMap R A)).IsPrincipal) :
    ∃ a ∈ I, ∃ s ∉ P, ∀ (B : Type w) [CommRing B] [Algebra R B]
      [IsLocalization.Away s B], I.map (algebraMap R B) = Ideal.span {algebraMap R B a} := by
  classical
  obtain ⟨g,hg⟩ := h.principal
  have hmem : g ∈ I.map (algebraMap R A) := by
    rw [show I.map (algebraMap R A) = Ideal.span {g} from hg]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨⟨⟨a,ha⟩,t⟩,hat⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).1 hmem
  have he : I.map (algebraMap R A) = Ideal.span {algebraMap R A a} := by
    rw [← hat, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units A t),hg]
  have hden (b : R) (hb : b∈I) : ∃ s ∉ P, s*b ∈ Ideal.span {a} := by
    have H := Ideal.mem_map_of_mem (algebraMap R A) hb
    have hmap : (Ideal.span {a}).map (algebraMap R A) = Ideal.span {algebraMap R A a} := by
      rw [Ideal.map_span,Set.image_singleton]
    rw [he, ← hmap] at H
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A _ _).1 H
  obtain ⟨G,hG⟩ := IsNoetherian.noetherian I
  have hG' (b : G) : b.val ∈ I := hG ▸ Submodule.subset_span b.prop
  choose s hs hsb using (fun b : G => hden b.val (hG' b))
  let t' := ∏ b : G, s b
  have htP : t' ∈ P.primeCompl := P.primeCompl.prod_mem (fun b _ => hs b)
  refine ⟨a,ha,t',htP,?_⟩
  intro B _ _ _
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.2
    rw [← hG]
    apply Ideal.span_le.2
    intro b hb
    let c : G := ⟨b,hb⟩
    have hd : s c ∣ t' := Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    obtain ⟨z,hz⟩ := hd
    have hm : t'*b ∈ Ideal.span {a} := by
      rw [hz,mul_comm (s c) z,mul_assoc]
      exact Ideal.mul_mem_left _ _ (hsb c)
    have hu : IsUnit (algebraMap R B t') :=
      IsLocalization.map_units (M := Submonoid.powers t') B ⟨t',⟨1, pow_one t'⟩⟩
    have hm' := Ideal.mem_map_of_mem (algebraMap R B) hm
    rw [Ideal.map_span,Set.image_singleton,map_mul,Ideal.unit_mul_mem_iff_mem _ hu] at hm'
    exact hm'
  · exact Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.mem_map_of_mem _ ha))

end TruthMines.Core.RingTheory.LocalPrincipalIdeal
