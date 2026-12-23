module

public import TruthMines.HodgeChernLifting.ValuationSlice
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# A branch dominating the entire local base

Over a domain B, a nonzero element of the base in the radical would
cut the number of parameters needed to isolate the closed point by
at least one. Applied to the projected equations, this contradicts
the height bound on the slice A.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {B A ι δ : Type*} [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B]
variable [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable [Fintype ι] [Fintype δ]

private theorem cut_by_one {b : B} (hb : b ≠ 0) (hm : b ∈ maximalIdeal B) :
    ∃ s : Finset B, maximalIdeal B ∈ (Ideal.span {b} ⊔ Ideal.span (s : Set B)).minimalPrimes ∧
      (s.card : ℕ∞) + 1 ≤ (maximalIdeal B).height := by
  classical
  let J := Ideal.span ({b} : Set B)
  have hJ : J ≤ maximalIdeal B := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  let M := (maximalIdeal B).map (Ideal.Quotient.mk J)
  have hM : M.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJ
  obtain ⟨s, hmin, hs⟩ := M.exists_finset_card_eq_height_of_isNoetherianRing
  have hsurj : Set.SurjOn (Ideal.Quotient.mk J) (maximalIdeal B) s := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, (Ideal.mem_quotient_iff_mem hJ).mp (hmin.le (Ideal.subset_span hx)), rfl⟩
  obtain ⟨o, _, hinj, he⟩ := s.exists_subset_injOn_image_eq_of_surjOn ((maximalIdeal B) : Set B) hsurj
  refine ⟨o, Ideal.mem_minimalPrimes_sup hJ ?_, ?_⟩
  · rw [Ideal.map_span, ← Finset.coe_image, he]
    exact hmin
  · rw [← he, Finset.card_image_of_injOn hinj] at hs
    rw [hs]
    have hdim : (M.height : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ J) :=
      (ringKrullDim_le_iff_height_le _).mp le_rfl hM
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, WithBot.coe_one, maximalIdeal_height_eq_ringKrullDim]
    exact (add_le_add_left hdim 1).trans
      (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hb))

/-- Subject to the closed-fibre dimension test, a projection producing
the correct radical suffices for dominance over an arbitrary Noetherian
local domain. In particular the conclusion is simultaneous in all
parameters of the base. -/
theorem dominant_prime_of_projection (φ : B →+* A) [IsLocalHom φ]
    (a : ι → A) (p : δ → ι → A)
    (hred : (equations a).radical = (equations (project p a)).radical)
    (hiso : (equations a ⊔ (maximalIdeal B).map φ).radical = maximalIdeal A)
    (hdim : (Fintype.card δ : ℕ∞) + (maximalIdeal B).height ≤ (maximalIdeal A).height) :
    ∃ P : Ideal A, P.IsPrime ∧ equations a ≤ P ∧ P.comap φ = ⊥ := by
  classical
  let S := (nonZeroDivisors B).map φ
  have ha : equations a ≤ maximalIdeal A :=
    le_sup_left.trans (Ideal.le_radical.trans_eq hiso)
  have hdis : Disjoint (equations a : Set A) S := by
    rw [Set.disjoint_left]
    intro x hx hxS
    obtain ⟨b, hb, rfl⟩ := Submonoid.mem_map.mp hxS
    have hm : b ∈ maximalIdeal B := by
      rw [← maximalIdeal_comap φ]
      exact ha hx
    obtain ⟨s, hs, hcard⟩ := cut_by_one (nonZeroDivisors.ne_zero hb) hm
    let t := Finset.univ.image (project p a) ∪ s.image φ
    have he : Ideal.span (t : Set A) =
        equations (project p a) ⊔ (Ideal.span (s : Set B)).map φ := by
      simp [t, Ideal.map_span, equations]
    have hmin : maximalIdeal A ∈ (Ideal.span (t : Set A)).minimalPrimes := by
      rw [he]
      refine ⟨⟨inferInstance, sup_le ((project_le p a).trans ha) ?_⟩, ?_⟩
      · exact (Ideal.map_mono (le_sup_right.trans hs.le)).trans (map_maximalIdeal_le φ)
      · rintro P ⟨hP, hp⟩ _
        have hI : equations a ≤ P := by
          have hh := Ideal.radical_mono (le_sup_left.trans hp)
          rw [← hred, hP.radical] at hh
          exact Ideal.le_radical.trans hh
        have hB : maximalIdeal B ≤ P.comap φ := by
          refine hs.2 ⟨Ideal.IsPrime.comap φ, sup_le ?_
            (Ideal.map_le_iff_le_comap.mp (le_sup_right.trans hp))⟩
            (le_maximalIdeal (Ideal.IsPrime.comap φ).ne_top)
          exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hI hx))
        exact hiso.symm.le.trans ((Ideal.radical_mono
          (sup_le hI (Ideal.map_le_iff_le_comap.mpr hB))).trans_eq hP.radical)
    have hn : t.card ≤ Fintype.card δ + s.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hj : ((Fintype.card δ : ℕ∞) + (s.card : ℕ∞)) + 1 ≤
        (Fintype.card δ : ℕ∞) + (s.card : ℕ∞) := by
      rw [add_assoc]
      exact (add_le_add_right hcard _).trans (hdim.trans
        ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
          (by exact_mod_cast hn)))
    have hj' : Fintype.card δ + s.card + 1 ≤ Fintype.card δ + s.card := by exact_mod_cast hj
    omega
  obtain ⟨P, hp, hP, hd⟩ := Ideal.exists_le_prime_disjoint (equations a) S hdis
  refine ⟨P, hp, hP, bot_unique fun b hb => ?_⟩
  change b = 0
  by_contra hn
  exact Set.disjoint_left.mp hd hb
    (Submonoid.mem_map.mpr ⟨b, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩)

end TruthMines.HodgeChernLifting
