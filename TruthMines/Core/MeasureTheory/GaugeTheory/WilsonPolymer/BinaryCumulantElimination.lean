module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryNullityBounds

/-! # Nullity elimination at the actual Wilson cumulant

The structural hypotheses of the numerical nullity elimination are
now proved for the native lattice parity kernel. The numerical
conclusions here explicitly receive the independent, stronger
all-nullity Haar coefficient bound; they do not assert that estimate.
-/

@[expose] public section

noncomputable section
open Finset Module
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]
variable (A : Finset (Plaquette4D L))

/-- Union of the faces belonging to a selected family of actual
binary components. -/
def componentUnion (hA : (1 : A → F₂) ∈ binaryKernel A)
    (J : Finset (MatroidComponents A hA)) : Finset (Plaquette4D L) :=
  J.biUnion (matroidPart A hA)

/-- Every proper nonempty union of components of a nonzero fundamental
cumulant has a cut of at least four links, not just singleton cuts. -/
theorem componentUnion_cut_card_ge_four (hL : ∀ i,4 ≤ L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) (β : ℝ)
    (hne : fundamentalCumulant β A ≠ 0) (J : Finset (MatroidComponents A hA))
    (hJ : J.Nonempty) (hproper : J ≠ univ) :
    4 ≤ (occupiedLinks (componentUnion A hA J) ∩
      occupiedLinks (A \ componentUnion A hA J)).card := by
  classical
  have hsub : componentUnion A hA J ⊆ A := by
    intro p hp
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hp
    exact matroidPart_subset A hA c hc
  obtain ⟨c,hc⟩ := hJ
  obtain ⟨p,hp⟩ := matroidPart_nonempty A hA c
  have hS : (componentUnion A hA J).Nonempty := ⟨p,mem_biUnion.mpr ⟨c,hc,hp⟩⟩
  have hex : ∃ d : MatroidComponents A hA,d ∉ J := by
    by_contra hn
    push Not at hn
    exact hproper (eq_univ_iff_forall.mpr hn)
  obtain ⟨d,hd⟩ := hex
  obtain ⟨q,hq⟩ := matroidPart_nonempty A hA d
  have hq' : q ∉ componentUnion A hA J := by
    intro h
    obtain ⟨b,hb,hqb⟩ := mem_biUnion.mp h
    have hn : d≠b := fun he => hd (he ▸ hb)
    exact disjoint_left.mp (matroidPart_disjoint A hA hn) hq hqb
  have hT : (A \ componentUnion A hA J).Nonempty :=
    ⟨q,mem_sdiff.mpr ⟨matroidPart_subset A hA d hq,hq'⟩⟩
  have hu : componentUnion A hA J ∪ (A \ componentUnion A hA J)=A := by
    ext p
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hh => hsub hh) And.left,fun h => by
      by_cases hh : p ∈ componentUnion A hA J
      · exact Or.inl hh
      · exact Or.inr ⟨h,hh⟩⟩
  exact fundamentalCumulant_cut_card_ge_four hL β _ _ hS hT
    (by rw [disjoint_left]; intro p hp hq; exact (mem_sdiff.mp hq).2 hp) (by rwa [hu])

open SU2WilsonBessel

variable (hA : (1 : A → F₂) ∈ binaryKernel A) (hL : ∀ i,4 ≤ L i) (hAn : A.Nonempty)
variable (β : ℝ) (hne : fundamentalCumulant β A ≠ 0)

local notation "κRank" => finrank F₂ (binaryKernel A)
local notation "κComp" => Fintype.card (MatroidComponents A hA)
local notation "Δ" => singularitySurplus A
local notation "qFund" => wilsonNormalizedCoeff 1 β
local notation "cNorm" => ‖fundamentalCumulant β A‖

include hL hAn hne in
/-- The zero-surplus conclusion, conditional only on the indicated
independent Haar coefficient estimate. -/
theorem fundamental_zero_surplus_of_all_nullity_bound (hΔ : Δ=0)
    {r x : ℝ} (hInput : cNorm ≤ (2:ℝ)^(κRank+1)*r^(κRank-κComp)*x^Δ*qFund^A.card) :
    cNorm ≤ 4*qFund^A.card := by
  obtain ⟨hc,hkc,hcut,hinside,hde⟩ := actual_nullity_parameters A hL hA hAn β hne
  have hz : internalSurplus A hA+interComponentSurplus A hA=0 := hde.symm.trans hΔ
  rw [hde] at hInput
  have hh := zero_surplus_coefficient_bound hc hkc hcut hinside hz
    (C:=cNorm) (Q:=qFund) (m:=A.card) (r:=r) (x:=x) (by rwa [abs_of_nonneg (norm_nonneg _)])
  simpa only [abs_of_nonneg (norm_nonneg _)] using hh

include hL hAn hne in
/-- General surplus-only estimate after supplying the all-nullity
Haar estimate for the same native Wilson coefficient and support. -/
theorem fundamental_pure_surplus_of_all_nullity_bound (hβ : 0<β) (hΔ : 4≤Δ)
    (hInput : cNorm ≤ (2:ℝ)^(κRank+1)*(1+Real.sqrt 2)^(κRank-κComp)*
      (Real.sqrt (Real.sqrt 5))^Δ*qFund^A.card) :
    cNorm ≤ (3-2*Real.sqrt 2)*(2*(1+Real.sqrt 2)*Real.sqrt (Real.sqrt 5))^Δ*qFund^A.card := by
  obtain ⟨hc,hkc,hcut,hinside,hde⟩ := actual_nullity_parameters A hL hA hAn β hne
  rw [hde] at hΔ hInput ⊢
  have hh := fundamental_pure_surplus_bound hc hkc hcut hinside hΔ
    (Q:=qFund) (C:=cNorm) (m:=A.card) (wilsonNormalizedCoeff_pos 1 hβ).le
    (by rwa [abs_of_nonneg (norm_nonneg _)])
  simpa only [abs_of_nonneg (norm_nonneg _)] using hh

include hL hne in
/-- Sharper equal-nullity estimate after supplying the corresponding
all-nullity Haar coefficient estimate. -/
theorem fundamental_equal_nullity_surplus_of_bound (hβ : 0<β)
    (hk : κRank=κComp) (hc : 2≤κComp)
    (hInput : cNorm ≤ (2:ℝ)^(κRank+1)*(Real.sqrt (Real.sqrt 5))^Δ*qFund^A.card) :
    cNorm ≤ 2*(Real.sqrt (Real.sqrt 20))^Δ*qFund^A.card := by
  have hcut := interComponentSurplus_ge_two_components A hA hL β hc hne
  have hde := singularitySurplus_eq_components A hA hL
  have hcΔ : 2*κComp≤Δ := by omega
  rw [hk] at hInput
  have hh := equal_nullity_surplus_bound hcΔ (Q:=qFund) (C:=cNorm) (m:=A.card)
    (wilsonNormalizedCoeff_pos 1 hβ).le (by rwa [abs_of_nonneg (norm_nonneg _)])
  simpa only [abs_of_nonneg (norm_nonneg _)] using hh

include hL hAn hne in
/-- Sharper numerical no-sixfold case, when the separate improved
all-nullity Haar estimate has been established. -/
theorem fundamental_no_sixfold_surplus_of_bound (hβ : 0<β) (hΔ : 4≤Δ)
    (hInput : cNorm ≤ (2:ℝ)^(κRank+1)*((3+Real.sqrt 17)/4)^(κRank-κComp)*(363/250:ℝ)^Δ*qFund^A.card) :
    cNorm ≤ (((3+Real.sqrt 17)/4)⁻¹)^2*(2*((3+Real.sqrt 17)/4)*(363/250:ℝ))^Δ*qFund^A.card := by
  obtain ⟨hc,hkc,hcut,hinside,hde⟩ := actual_nullity_parameters A hL hA hAn β hne
  rw [hde] at hΔ hInput ⊢
  have hh := no_sixfold_pure_surplus_bound hc hkc hcut hinside hΔ
    (Q:=qFund) (C:=cNorm) (m:=A.card) (wilsonNormalizedCoeff_pos 1 hβ).le
    (by rwa [abs_of_nonneg (norm_nonneg _)])
  simpa only [abs_of_nonneg (norm_nonneg _)] using hh

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
