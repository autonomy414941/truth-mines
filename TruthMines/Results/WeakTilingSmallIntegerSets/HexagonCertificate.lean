module

public import TruthMines.Results.WeakTilingSmallIntegerSets.VanishingBlocks

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.WeakTilingSmallIntegerSets

open scoped BigOperators Classical
open Polynomial

/-! ## 15. Section 5: Proof of Theorem 1 for `|A| ≤ 6` -/

/-- If `|A| ≥ 2` and `A` weakly tiles `ZMod N`, then `S_N(A)` is nonempty. -/
lemma cyclotomicDivisors_nonempty_of_card_ge_2 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) (hge2 : 2 ≤ A.card) :
    (cyclotomicDivisors N A).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hvalid : IsValidFibreSet N ∅ := by simp [IsValidFibreSet]
  have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ (∅ : Finset (ℕ × ℕ)) := by
    rw [hempty]; simp
  have hle := fibre_cover_card_le hw hvalid hcov
  simp at hle
  omega

/-- If `|A| = p` is prime and `p ^ e ∈ S_N(A)` (`e ≥ 1`), then `A` properly tiles `ZMod N`. -/
lemma tiles_of_prime_card_and_prime_pow_mem_S {N p e : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hp : p.Prime) (he : 1 ≤ e) (hcard : A.card = p)
    (hmem : p ^ e ∈ cyclotomicDivisors N A) :
    Tiles N A := by
  have hpp_pe : IsPrimePow (p ^ e) := hp.isPrimePow.pow (by omega)
  have hmem_pp : p ^ e ∈ primePowerDivisors N A :=
    Finset.mem_filter.mpr ⟨hmem, hpp_pe⟩
  have hminFac_pe : (p ^ e).minFac = p := hp.pow_minFac (by omega)
  have hdvd_prod := primePowerDivisors_prod_dvd_card A
  rw [hcard] at hdvd_prod
  have hp_dvd_prod : p ∣ ∏ s ∈ primePowerDivisors N A, s.minFac := by
    rw [← hminFac_pe]
    exact Finset.dvd_prod_of_mem _ hmem_pp
  have hprod_pos : 0 < ∏ s ∈ primePowerDivisors N A, s.minFac :=
    Nat.pos_of_dvd_of_pos hdvd_prod hp.pos
  have hprod_eq_p : (∏ s ∈ primePowerDivisors N A, s.minFac) = p :=
    le_antisymm (Nat.le_of_dvd hp.pos hdvd_prod) (Nat.le_of_dvd hprod_pos hp_dvd_prod)
  have hT1 : SatisfiesT1 N A := by
    unfold SatisfiesT1
    rw [hcard, hprod_eq_p]
  -- Moreover `primePowerDivisors N A = {p ^ e}` (cannot have another element `t` since `t.minFac ≥ 2`)!
  have hpp_eq_singleton : primePowerDivisors N A = {p ^ e} := by
    ext t
    simp only [Finset.mem_singleton]
    constructor
    · intro ht
      by_contra hne
      have hsub : ({p ^ e, t} : Finset ℕ) ⊆ primePowerDivisors N A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmem_pp
        · rw [Finset.mem_singleton.mp hx']; exact ht
      have hpair_dvd : (∏ s ∈ ({p ^ e, t} : Finset ℕ), s.minFac) ∣
          ∏ s ∈ primePowerDivisors N A, s.minFac :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [Finset.prod_pair (Ne.symm hne), hminFac_pe, hprod_eq_p] at hpair_dvd
      have ht_pp : IsPrimePow t := (Finset.mem_filter.mp ht).2
      have ht_ge2 : 2 ≤ t.minFac := (minFac_prime_of_isPrimePow ht_pp).two_le
      have hle := Nat.le_of_dvd hp.pos hpair_dvd
      nlinarith
    · rintro rfl; exact hmem_pp
  have hT2 : SatisfiesT2 N A := by
    intro T hT_sub hT_ge2 _
    have hle1 : T.card ≤ 1 := by
      have h1 := Finset.card_le_card hT_sub
      rwa [hpp_eq_singleton, Finset.card_singleton] at h1
    omega
  exact tiles_of_satisfies_coven_meyerowitz hT1 hT2

/-- Helper extracting a classified minimal block partition of `A` (`|A| ≤ 7`) at `s ∈ S_N(A)`. -/
lemma exists_classified_partition_le_7 {N s : ℕ} {A : Finset (ZMod N)}
    (hcard : A.card ≤ 7) (hs : s ∈ cyclotomicDivisors N A) :
    ∃ P : Finset (Finset (ZMod N)),
      (P : Set (Finset (ZMod N))).PairwiseDisjoint id ∧
      P.biUnion id = A ∧
      (∑ B ∈ P, B.card = A.card) ∧
      ∀ B ∈ P,
        IsRpBlock 2 s ZMod.val B ∨
        IsRpBlock 3 s ZMod.val B ∨
        IsRpBlock 5 s ZMod.val B ∨
        IsRpBlock 7 s ZMod.val B ∨
        IsTemplate30Block templateR53 s ZMod.val B ∨
        IsTemplate30Block templateZ1 s ZMod.val B ∨
        IsTemplate30Block templateZ2 s ZMod.val B := by
  rcases Finset.mem_filter.mp hs with ⟨_, hs_gt1, hs_cyc⟩
  have hs_rat : cyclotomic s ℚ ∣ ∑ a ∈ A, (X : ℚ[X]) ^ a.val := by
    have h := cyclotomic_int_dvd_iff_rat.mp hs_cyc
    simpa [maskPoly, Polynomial.map_sum] using h
  obtain ⟨P, hP_min, hP_disj, hP_union0⟩ := exists_minVanishing_partition s ZMod.val A hs_rat
  have hP_union : P.biUnion id = A := by
    rw [← hP_union0]
    ext x
    simp only [Finset.mem_biUnion]
  have hsum_card : ∑ B ∈ P, B.card = A.card := by
    rw [← hP_union, Finset.card_biUnion hP_disj]
    rfl
  refine ⟨P, hP_disj, hP_union, hsum_card, fun B hB => ?_⟩
  have hB_sub : B ⊆ A := by
    intro x hx
    rw [← hP_union]
    exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
  exact classify_minVanishing_le_7 hs_gt1 ((Finset.card_le_card hB_sub).trans hcard) (hP_min B hB)

/-- Cardinality of any classified minimal block (`2, 3, 5, 6, or 7`). -/
lemma classified_block_card {N s : ℕ} {B : Finset (ZMod N)}
    (h : IsRpBlock 2 s ZMod.val B ∨ IsRpBlock 3 s ZMod.val B ∨
         IsRpBlock 5 s ZMod.val B ∨ IsRpBlock 7 s ZMod.val B ∨
         IsTemplate30Block templateR53 s ZMod.val B ∨
         IsTemplate30Block templateZ1 s ZMod.val B ∨
         IsTemplate30Block templateZ2 s ZMod.val B) :
    B.card = 2 ∨ B.card = 3 ∨ B.card = 5 ∨ B.card = 6 ∨ B.card = 7 := by
  rcases h with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
  · exact Or.inl h2.2.2.1
  · exact Or.inr (Or.inl h3.2.2.1)
  · exact Or.inr (Or.inr (Or.inl h5.2.2.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h7.2.2.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h53.2.1.trans (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hz1.2.1.trans (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hz2.2.1.trans (by decide)))))

/-- Helper: apply `cyclotomicDivisors_of_all_rp_blocks` directly at `s' = p ^ (s.factorization p)`! -/
lemma prime_pow_mem_cyclotomicDivisors_of_rp_blocks {N s p : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hs : s ∈ cyclotomicDivisors N A) (P : Finset (Finset (ZMod N)))
    (hdisj : (P : Set (Finset (ZMod N))).PairwiseDisjoint id)
    (hunion : P.biUnion id = A)
    (hA_ne : A.Nonempty)
    (hall : ∀ B ∈ P, IsRpBlock p s ZMod.val B) :
    p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A := by
  have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd (NeZero.pos N)
  have hP_ne : P.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.biUnion_empty] at hunion
    exact hA_ne.ne_empty hunion.symm
  rcases hP_ne with ⟨B₀, hB₀⟩
  have hp : p.Prime := (hall B₀ hB₀).1
  have hp_s : p ∣ s := (hall B₀ hB₀).2.1
  have he_ge1 : 1 ≤ s.factorization p :=
    (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hp_s)
  have hpe_dvd : p ^ (s.factorization p) ∣ s := Nat.ordProj_dvd s p
  have hpe_gt1 : 1 < p ^ (s.factorization p) := by
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (s.factorization p) := Nat.pow_le_pow_right hp.pos he_ge1
  have hvp : (p ^ (s.factorization p)).factorization p = s.factorization p := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  exact ⟨hp, hp_s, cyclotomicDivisors_of_all_rp_blocks hs_dvd P hdisj hunion hall hpe_dvd hpe_gt1 hvp⟩

/-- **Cases `2 ≤ |A| ≤ 4`**: Every `s ∈ S_N(A)` is anchored by Lemma 4.1, and `|A|` is a prime power. -/
lemma tiles_of_weaklyTiles_card_2_to_4 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) (h2 : 2 ≤ A.card) (h4 : A.card ≤ 4) :
    Tiles N A := by
  have hA_ne : A.Nonempty := weaklyTiles_nonempty hw
  have hanc : ∀ s ∈ cyclotomicDivisors N A,
      ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ (s.factorization p) ∈ cyclotomicDivisors N A := by
    intro s hs
    obtain ⟨P, hdisj, hunion, hsum_card, hcls⟩ :=
      exists_classified_partition_le_7 (by omega) hs
    have hB_leA : ∀ B ∈ P, B.card ≤ A.card := fun B hB =>
      Finset.card_le_card (fun x hx => by rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩)
    have hcases : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    rcases hcases with hA2 | hA3 | hA4
    · refine ⟨2, prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne (fun B hB => ?_)⟩
      have hle : B.card ≤ 2 := (hB_leA B hB).trans_eq hA2
      rcases hcls B hB with hB2 | hB3 | hB5 | hB7 | h53 | hz1 | hz2
      · exact hB2
      · have := hB3.2.2.1; omega
      · have := hB5.2.2.1; omega
      · have := hB7.2.2.1; omega
      · have : B.card = 6 := h53.2.1.trans (by decide); omega
      · have : B.card = 7 := hz1.2.1.trans (by decide); omega
      · have : B.card = 7 := hz2.2.1.trans (by decide); omega
    · refine ⟨3, prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne (fun B hB => ?_)⟩
      have hle : B.card ≤ 3 := (hB_leA B hB).trans_eq hA3
      have hB_card3 : B.card = 3 := by
        have hbc := classified_block_card (hcls B hB)
        by_contra hne3
        have hB2 : B.card = 2 := by omega
        have hrest : ∑ C ∈ P.erase B, C.card + B.card = 3 := by
          rw [Finset.sum_erase_add _ _ hB, hsum_card, hA3]
        have hrest1 : ∑ C ∈ P.erase B, C.card = 1 := by omega
        have hne_er : (P.erase B).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hrest1; omega
        rcases hne_er with ⟨C, hC⟩
        have hC_ge2 : 2 ≤ C.card := by
          have := classified_block_card (hcls C (Finset.mem_of_mem_erase hC)); omega
        have hC_le1 : C.card ≤ ∑ D ∈ P.erase B, D.card :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
        omega
      rcases hcls B hB with hB2 | hB3 | hB5 | hB7 | h53 | hz1 | hz2
      · have := hB2.2.2.1; omega
      · exact hB3
      · have := hB5.2.2.1; omega
      · have := hB7.2.2.1; omega
      · have : B.card = 6 := h53.2.1.trans (by decide); omega
      · have : B.card = 7 := hz1.2.1.trans (by decide); omega
      · have : B.card = 7 := hz2.2.1.trans (by decide); omega
    · refine ⟨2, prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne (fun B hB => ?_)⟩
      have hle : B.card ≤ 4 := (hB_leA B hB).trans_eq hA4
      have hB_card2 : B.card = 2 := by
        have hbc := classified_block_card (hcls B hB)
        by_contra hne2
        have hrest : ∑ C ∈ P.erase B, C.card + B.card = 4 := by
          rw [Finset.sum_erase_add _ _ hB, hsum_card, hA4]
        have hB3 : B.card = 3 := by omega
        have hrest1 : ∑ C ∈ P.erase B, C.card = 1 := by omega
        have hne_er : (P.erase B).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hrest1; omega
        rcases hne_er with ⟨C, hC⟩
        have hC_ge2 : 2 ≤ C.card := by
          have := classified_block_card (hcls C (Finset.mem_of_mem_erase hC)); omega
        have hC_le1 : C.card ≤ ∑ D ∈ P.erase B, D.card :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
        omega
      rcases hcls B hB with hB2 | hB3 | hB5 | hB7 | h53 | hz1 | hz2
      · exact hB2
      · have := hB3.2.2.1; omega
      · have := hB5.2.2.1; omega
      · have := hB7.2.2.1; omega
      · have : B.card = 6 := h53.2.1.trans (by decide); omega
      · have : B.card = 7 := hz1.2.1.trans (by decide); omega
      · have : B.card = 7 := hz2.2.1.trans (by decide); omega
  have hpp : ∃ p k : ℕ, p.Prime ∧ A.card = p ^ k := by
    have : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    rcases this with hA2 | hA3 | hA4
    · exact ⟨2, 1, by decide, by omega⟩
    · exact ⟨3, 1, by decide, by omega⟩
    · exact ⟨2, 2, by decide, by omega⟩
  exact tiles_of_anchored_divisors_and_prime_pow_card hw hanc hpp

/-- **Case `|A| = 5`**: Either an `R_5` divisor anchors `5^e ∈ S_N(A)`, or all divisors split as
`R_2 + R_3` with a common `3`-adic valuation `j`, contradicted by fibre cover `J = {(3, j)}`. -/
lemma tiles_of_weaklyTiles_card_5 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) (hA5 : A.card = 5) :
    Tiles N A := by
  have hA_ne : A.Nonempty := weaklyTiles_nonempty hw
  -- Classify every `s ∈ S_N(A)` into `R_5` or `R_2 + R_3`!
  have hsplit5 : ∀ s ∈ cyclotomicDivisors N A,
      IsRpBlock 5 s ZMod.val A ∨
      (∃ P2 T3 : Finset (ZMod N),
        Disjoint P2 T3 ∧ P2 ∪ T3 = A ∧
        IsRpBlock 2 s ZMod.val P2 ∧ IsRpBlock 3 s ZMod.val T3) := by
    intro s hs
    obtain ⟨P, hdisj, hunion, hsum_card, hcls⟩ :=
      exists_classified_partition_le_7 (by omega) hs
    have hB_subA : ∀ B ∈ P, B ⊆ A := fun B hB x hx => by
      rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
    by_cases hex5 : ∃ B ∈ P, B.card = 5
    · left
      rcases hex5 with ⟨B, hBP, hB5⟩
      have hBA : B = A := Finset.eq_of_subset_of_card_le (hB_subA B hBP) (by omega)
      rw [← hBA]
      rcases hcls B hBP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
      · have := h2.2.2.1; omega
      · have := h3.2.2.1; omega
      · exact h5
      · have := h7.2.2.1; omega
      · have : B.card = 6 := h53.2.1.trans (by decide); omega
      · have : B.card = 7 := hz1.2.1.trans (by decide); omega
      · have : B.card = 7 := hz2.2.1.trans (by decide); omega
    · right
      push Not at hex5
      have hB_23 : ∀ B ∈ P, B.card = 2 ∨ B.card = 3 := by
        intro B hB
        have hbc := classified_block_card (hcls B hB)
        have hle5 : B.card ≤ 5 := (Finset.card_le_card (hB_subA B hB)).trans_eq hA5
        have := hex5 B hB
        omega
      have hP_card2 : P.card = 2 := by
        have hge2 : ∀ B ∈ P, 2 ≤ B.card := fun B hB => by rcases hB_23 B hB with h | h <;> omega
        have hle3 : ∀ B ∈ P, B.card ≤ 3 := fun B hB => by rcases hB_23 B hB with h | h <;> omega
        have hlo : 2 * P.card ≤ ∑ B ∈ P, B.card := by
          calc 2 * P.card = ∑ _B ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum hge2
        have hhi : ∑ B ∈ P, B.card ≤ 3 * P.card := by
          calc ∑ B ∈ P, B.card ≤ ∑ _B ∈ P, 3 := Finset.sum_le_sum hle3
            _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      rcases Finset.card_eq_two.mp hP_card2 with ⟨B₁, B₂, hB12_ne, hP_eq⟩
      have hB₁P : B₁ ∈ P := by rw [hP_eq]; simp
      have hB₂P : B₂ ∈ P := by rw [hP_eq]; simp
      have hdisj12 : Disjoint B₁ B₂ := hdisj hB₁P hB₂P hB12_ne
      have hunion12 : B₁ ∪ B₂ = A := by
        ext x
        rw [← hunion, hP_eq]
        simp
      have hsum12 : B₁.card + B₂.card = 5 := by
        rw [← Finset.card_union_of_disjoint hdisj12, hunion12, hA5]
      have extract2 : ∀ C ∈ P, C.card = 2 → IsRpBlock 2 s ZMod.val C := by
        intro C hCP hc2
        rcases hcls C hCP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
        · exact h2
        · have := h3.2.2.1; omega
        · have := h5.2.2.1; omega
        · have := h7.2.2.1; omega
        · have : C.card = 6 := h53.2.1.trans (by decide); omega
        · have : C.card = 7 := hz1.2.1.trans (by decide); omega
        · have : C.card = 7 := hz2.2.1.trans (by decide); omega
      have extract3 : ∀ C ∈ P, C.card = 3 → IsRpBlock 3 s ZMod.val C := by
        intro C hCP hc3
        rcases hcls C hCP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
        · have := h2.2.2.1; omega
        · exact h3
        · have := h5.2.2.1; omega
        · have := h7.2.2.1; omega
        · have : C.card = 6 := h53.2.1.trans (by decide); omega
        · have : C.card = 7 := hz1.2.1.trans (by decide); omega
        · have : C.card = 7 := hz2.2.1.trans (by decide); omega
      rcases hB_23 B₁ hB₁P with hc1_2 | hc1_3
      · have hc2_3 : B₂.card = 3 := by omega
        exact ⟨B₁, B₂, hdisj12, hunion12, extract2 B₁ hB₁P hc1_2, extract3 B₂ hB₂P hc2_3⟩
      · have hc2_2 : B₂.card = 2 := by omega
        exact ⟨B₂, B₁, hdisj12.symm, Finset.union_comm B₂ B₁ ▸ hunion12,
          extract2 B₂ hB₂P hc2_2, extract3 B₁ hB₁P hc1_3⟩
  by_cases hex_r5 : ∃ s ∈ cyclotomicDivisors N A, IsRpBlock 5 s ZMod.val A
  · rcases hex_r5 with ⟨s, hs, hR5⟩
    have hanc5 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs {A} (by simp) (by simp) hA_ne
      (fun B hB => by rw [Finset.mem_singleton.mp hB]; exact hR5)
    have hs_pos : 0 < s :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 (NeZero.pos N)
    have he1 : 1 ≤ s.factorization 5 :=
      ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc5.2.1)
    exact tiles_of_prime_card_and_prime_pow_mem_S (by decide) he1 hA5 hanc5.2.2
  · push Not at hex_r5
    have hall_23 : ∀ s ∈ cyclotomicDivisors N A,
        ∃ P2 T3 : Finset (ZMod N),
          Disjoint P2 T3 ∧ P2 ∪ T3 = A ∧
          IsRpBlock 2 s ZMod.val P2 ∧ IsRpBlock 3 s ZMod.val T3 := by
      intro s hs
      rcases hsplit5 s hs with hr5 | h23
      · exact False.elim (hex_r5 s hs hr5)
      · exact h23
    have hv3_not_lt : ∀ s ∈ cyclotomicDivisors N A, ∀ s' ∈ cyclotomicDivisors N A,
        ¬ (s.factorization 3 < s'.factorization 3) := by
      intro s hs s' hs' hlt
      have hs_gt1 : 1 < s := (Finset.mem_filter.mp hs).2.1
      have hs'_gt1 : 1 < s' := (Finset.mem_filter.mp hs').2.1
      obtain ⟨P_s, T_s, -, hPT_s, -, hT_s⟩ := hall_23 s hs
      obtain ⟨P_s', T_s', _, hPT_s', hP_s', hT_s'⟩ := hall_23 s' hs'
      let j := s.factorization 3
      let j' := s'.factorization 3
      obtain ⟨_, -, hTs_disagree, -⟩ := rp_block_prime_pow_congruences hs_gt1 hT_s
      obtain ⟨-, hTs'_agree, -, -⟩ := rp_block_prime_pow_congruences hs'_gt1 hT_s'
      obtain ⟨-, -, -, hPs'_other⟩ := rp_block_prime_pow_congruences hs'_gt1 hP_s'
      have hTs'_modj : ∀ a ∈ T_s', ∀ b ∈ T_s', a.val % 3 ^ j = b.val % 3 ^ j :=
        fun a ha b hb => mod_pow_eq_of_le (by dsimp [j, j']; omega) (hTs'_agree a ha b hb)
      have hPs'_modj : ∀ a ∈ P_s', ∀ b ∈ P_s', a.val % 3 ^ j = b.val % 3 ^ j :=
        fun a ha b hb => mod_pow_eq_of_le (by dsimp [j, j']; omega)
          (hPs'_other 3 (by decide) (by decide) a ha b hb)
      have hint_le1 : (T_s ∩ T_s').card ≤ 1 := by
        by_contra hgt1
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_s ∩ T_s').card)
        rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
        rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
        exact hTs_disagree a ha1 b hb1 hab (hTs'_modj a ha2 b hb2)
      have hsdiff_ge2 : 2 ≤ (T_s \ T_s').card := by
        have h1 : (T_s \ T_s').card + (T_s ∩ T_s').card = T_s.card :=
          Finset.card_sdiff_add_card_inter T_s T_s'
        have hT3 : T_s.card = 3 := hT_s.2.2.1
        omega
      have hsdiff_sub_Ps' : T_s \ T_s' ⊆ P_s' := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxT, hx_notT'⟩
        have hxA : x ∈ P_s' ∪ T_s' := by
          rw [hPT_s', ← hPT_s]; exact Finset.mem_union_right _ hxT
        rcases Finset.mem_union.mp hxA with hxP' | hxT'
        · exact hxP'
        · exact False.elim (hx_notT' hxT')
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_s \ T_s').card)
      have haT : a ∈ T_s := (Finset.mem_sdiff.mp ha).1
      have hbT : b ∈ T_s := (Finset.mem_sdiff.mp hb).1
      exact hTs_disagree a haT b hbT hab (hPs'_modj a (hsdiff_sub_Ps' ha) b (hsdiff_sub_Ps' hb))
    rcases cyclotomicDivisors_nonempty_of_card_ge_2 hw (by omega) with ⟨s₀, hs₀⟩
    let j₀ := s₀.factorization 3
    obtain ⟨_, T₀, -, -, -, hT₀⟩ := hall_23 s₀ hs₀
    have hs₀_dvd : s₀ ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs₀).1).1
    have hs₀_pos : 0 < s₀ := Nat.pos_of_dvd_of_pos hs₀_dvd (NeZero.pos N)
    have hj₀_ge1 : 1 ≤ j₀ :=
      ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hs₀_pos.ne').mp
        (by simpa using hT₀.2.1)
    have hj₀_leN : j₀ ≤ N.factorization 3 :=
      (Nat.factorization_le_iff_dvd hs₀_pos.ne' (NeZero.ne N)).mpr hs₀_dvd 3
    have hJ_valid : IsValidFibreSet N {(3, j₀)} := by
      intro pe hpe
      rw [Finset.mem_singleton.mp hpe]
      exact ⟨by dsimp; decide, hj₀_ge1, hj₀_leN⟩
    have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ ({(3, j₀)} : Finset (ℕ × ℕ)) := by
      intro s hs
      have h1 := hv3_not_lt s hs s₀ hs₀
      have h2 := hv3_not_lt s₀ hs₀ s hs
      have heq : s.factorization 3 = j₀ := by dsimp [j₀] at *; omega
      exact ⟨3, by simp [heq]⟩
    have hbound := fibre_cover_card_le hw hJ_valid hcov
    rw [hA5, Finset.prod_singleton] at hbound
    omega
/-! ## 16. Section 5: Case `|A| = 6` and the Hexagon Certificate -/

/-- Hexagon weights `(4, 3, 1, 0, 1, 3)`. -/
def hexW : ℕ → ℝ
  | 0 => 4
  | 1 => 3
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 3
  | _ => 0

/-- **Hexagon Certificate Contradiction**:
If `6 * K = N` (`0 < K`), `A.card = 6`, `A` weakly tiles `ZMod N`, and every `s ∈ S_N(A)` either
divides `2 * K` without dividing `K` or divides `3 * K` without dividing `K`, we derive `24 ≤ 12`
from Lemma 2.1 (`delsarte_linear_programming_bound`). -/
lemma hexagon_certificate_contradiction {N K : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hw : WeaklyTiles N A) (hA6 : A.card = 6) (hK_pos : 0 < K) (h6K : 6 * K = N)
    (hS_shape : ∀ s ∈ cyclotomicDivisors N A,
      (s ∣ 2 * K ∧ ¬ (s ∣ K)) ∨ (s ∣ 3 * K ∧ ¬ (s ∣ K))) :
    False := by
  let g : ZMod N → ℝ := fun x =>
    ∑ h ∈ Finset.range 6, if x = ((h * K : ℕ) : ZMod N) then hexW h else 0
  have hg_nn : ∀ x : ZMod N, 0 ≤ g x := by
    intro x
    refine Finset.sum_nonneg (fun h hh => ?_)
    have hlt : h < 6 := Finset.mem_range.mp hh
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
    split_ifs
    · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hexW]
    · norm_num
  have hg0 : g 0 = 4 := by
    dsimp [g]
    rw [Finset.sum_eq_single 0]
    · simp [hexW]
    · intro h hh hne0
      have hlt : h < 6 := Finset.mem_range.mp hh
      have hpos_hK : 0 < h * K := Nat.mul_pos (by omega) hK_pos
      have hlt_hK : h * K < N := by nlinarith
      have hne_z : (0 : ZMod N) ≠ ((h * K : ℕ) : ZMod N) := by
        intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt_hK] at hv
        omega
      simp only [hne_z, ↓reduceIte]
    · simp
  have hg_sum : ∑ x : ZMod N, g x = 12 := by
    dsimp [g]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range 6,
        (∑ x : ZMod N, if x = ((h * K : ℕ) : ZMod N) then hexW h else 0) = hexW h := by
      intro h _; simp
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.sum_range_succ, hexW]
    norm_num
  -- Compute `polyOfFun (fun x => g (-x))` explicitly!
  let W_rat : ℚ[X] :=
    C 4 + C 3 * (X : ℚ[X]) ^ K + (X : ℚ[X]) ^ (2 * K) +
    (X : ℚ[X]) ^ (4 * K) + C 3 * (X : ℚ[X]) ^ (5 * K)
  have hneg_hK : ∀ h : ℕ, 1 ≤ h → h ≤ 5 →
      (- (((h * K : ℕ) : ZMod N))).val = (6 - h) * K := by
    intro h h1 h5
    have hsumN : h * K + (6 - h) * K = N := by
      have : h + (6 - h) = 6 := by omega
      nlinarith
    have hadd0 : (((h * K : ℕ) : ZMod N)) + ((((6 - h) * K : ℕ) : ZMod N)) = 0 := by
      rw [← Nat.cast_add, hsumN, ZMod.natCast_self]
    have hneg_eq : - (((h * K : ℕ) : ZMod N)) = ((((6 - h) * K : ℕ) : ZMod N)) :=
      neg_eq_of_add_eq_zero_right hadd0
    have hlt_N : (6 - h) * K < N := by nlinarith
    rw [hneg_eq, ZMod.val_natCast_of_lt hlt_N]
  have hpoly_g : polyOfFun (fun x => g (-x)) = W_rat.map (Rat.castHom ℝ) := by
    unfold polyOfFun
    dsimp [g]
    have hpush : ∀ x : ZMod N,
        C (∑ h ∈ Finset.range 6, if -x = ((h * K : ℕ) : ZMod N) then hexW h else 0) *
          (X : ℝ[X]) ^ x.val =
        ∑ h ∈ Finset.range 6,
          if x = - ((h * K : ℕ) : ZMod N) then C (hexW h) * (X : ℝ[X]) ^ x.val else 0 := by
      intro x
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      have hiff : (-x = ((h * K : ℕ) : ZMod N)) ↔ (x = - ((h * K : ℕ) : ZMod N)) :=
        neg_eq_iff_eq_neg
      simp only [hiff]
      by_cases hx : x = - ((h * K : ℕ) : ZMod N)
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte, map_zero, zero_mul]
    simp_rw [hpush]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range 6,
        (∑ x : ZMod N,
          if x = - ((h * K : ℕ) : ZMod N) then C (hexW h) * (X : ℝ[X]) ^ x.val else 0) =
        C (hexW h) * (X : ℝ[X]) ^ ((- ((h * K : ℕ) : ZMod N)).val) := by
      intro h _; simp
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Nat.zero_mul, Nat.cast_zero, neg_zero, ZMod.val_zero, pow_zero,
        hneg_hK 1 (by decide) (by decide),
        hneg_hK 2 (by decide) (by decide),
        hneg_hK 3 (by decide) (by decide),
        hneg_hK 4 (by decide) (by decide),
        hneg_hK 5 (by decide) (by decide)]
    dsimp [W_rat, hexW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, map_ofNat]
    norm_num
    ring
  -- Factor `W_rat` in `ℚ[X]` as `((X^K + 1) * (1 + X^K + X^(2*K))) * (3*X^(2*K) - 5*X^K + 4)`!
  have hW_fac : W_rat =
      ((X : ℚ[X]) ^ K + 1) * (1 + (X : ℚ[X]) ^ K + (X : ℚ[X]) ^ (2 * K)) *
        (C 3 * (X : ℚ[X]) ^ (2 * K) - C 5 * (X : ℚ[X]) ^ K + C 4) := by
    dsimp [W_rat]
    have hp2 : (X : ℚ[X]) ^ (2 * K) = ((X : ℚ[X]) ^ K) ^ 2 := by rw [← pow_mul, mul_comm]
    have hp4 : (X : ℚ[X]) ^ (4 * K) = ((X : ℚ[X]) ^ K) ^ 4 := by rw [← pow_mul, mul_comm]
    have hp5 : (X : ℚ[X]) ^ (5 * K) = ((X : ℚ[X]) ^ K) ^ 5 := by rw [← pow_mul, mul_comm]
    rw [hp2, hp4, hp5]
    simp only [map_ofNat]
    ring
  -- Show `cyclotomic s ℝ ∣ polyOfFun (fun x => g (-x))` for every `s ∈ S_N(A)`!
  have hdvd_S : ∀ s ∈ cyclotomicDivisors N A,
      cyclotomic s ℝ ∣ polyOfFun (fun x => g (-x)) := by
    intro s hs
    have hs_gt1 : 1 < s := (Finset.mem_filter.mp hs).2.1
    have hs_pos : 0 < s := by omega
    rw [hpoly_g, ← cyclotomic_rat_dvd_iff_real]
    have hcop_K : ¬ (s ∣ K) → IsCoprime (cyclotomic s ℚ) ((X : ℚ[X]) ^ K - 1) := by
      intro hnot_K
      rw [← prod_cyclotomic_eq_X_pow_sub_one hK_pos ℚ]
      refine IsCoprime.prod_right (fun d hd => ?_)
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hne : s ≠ d := fun h => hnot_K (h ▸ (Nat.mem_divisors.mp hd).1)
      exact isCoprime_cyclotomic_rat hs_pos hd_pos hne
    rcases hS_shape s hs with ⟨hs_2K, hnot_K⟩ | ⟨hs_3K, hnot_K⟩
    · have h2K_pos : 0 < 2 * K := by omega
      have hdvd_2K : cyclotomic s ℚ ∣ ((X : ℚ[X]) ^ (2 * K) - 1) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one h2K_pos ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs_2K, h2K_pos.ne'⟩)
      have hfac2 : ((X : ℚ[X]) ^ (2 * K) - 1) = ((X : ℚ[X]) ^ K - 1) * ((X : ℚ[X]) ^ K + 1) := by
        have : (X : ℚ[X]) ^ (2 * K) = ((X : ℚ[X]) ^ K) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [this]; ring
      rw [hfac2] at hdvd_2K
      have hdvd_plus : cyclotomic s ℚ ∣ ((X : ℚ[X]) ^ K + 1) :=
        (hcop_K hnot_K).dvd_of_dvd_mul_left hdvd_2K
      rw [hW_fac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_plus _) _
    · have h3K_pos : 0 < 3 * K := by omega
      have hdvd_3K : cyclotomic s ℚ ∣ ((X : ℚ[X]) ^ (3 * K) - 1) := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one h3K_pos ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs_3K, h3K_pos.ne'⟩)
      have hfac3 : ((X : ℚ[X]) ^ (3 * K) - 1) =
          ((X : ℚ[X]) ^ K - 1) * (1 + (X : ℚ[X]) ^ K + (X : ℚ[X]) ^ (2 * K)) := by
        have h2 : (X : ℚ[X]) ^ (2 * K) = ((X : ℚ[X]) ^ K) ^ 2 := by rw [← pow_mul, mul_comm]
        have h3 : (X : ℚ[X]) ^ (3 * K) = ((X : ℚ[X]) ^ K) ^ 3 := by rw [← pow_mul, mul_comm]
        rw [h2, h3]; ring
      rw [hfac3] at hdvd_3K
      have hdvd_tri : cyclotomic s ℚ ∣ (1 + (X : ℚ[X]) ^ K + (X : ℚ[X]) ^ (2 * K)) :=
        (hcop_K hnot_K).dvd_of_dvd_mul_left hdvd_3K
      rw [hW_fac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_tri _) _
  have hdels := delsarte_linear_programming_bound hw hg_nn hdvd_S
  rw [hA6, hg0, hg_sum] at hdels
  norm_num at hdels

/-- **Case `|A| = 6` (reduced modulus `N = lcm S_N(A)`)**: Complete proof via Claims A & B,
fibre covers for `(T1)`, and the Hexagon Certificate for `(T2)`. -/
lemma tiles_of_weaklyTiles_card_6_lcm {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hN_pos : 0 < N) (hw : WeaklyTiles N A) (hA6 : A.card = 6)
    (hN_lcm : (cyclotomicDivisors N A).lcm id = N) :
    Tiles N A := by
  have hA_ne : A.Nonempty := weaklyTiles_nonempty hw
  -- Every `s ∈ S_N(A)` has Type α (`all R_2`), Type β (`all R_3`), or Type γ (`R_{5:3}`)!
  have htype6 : ∀ s ∈ cyclotomicDivisors N A,
      (∃ P : Finset (Finset (ZMod N)),
        (P : Set (Finset (ZMod N))).PairwiseDisjoint id ∧ P.biUnion id = A ∧
        ∀ B ∈ P, IsRpBlock 2 s ZMod.val B) ∨
      (∃ P : Finset (Finset (ZMod N)),
        (P : Set (Finset (ZMod N))).PairwiseDisjoint id ∧ P.biUnion id = A ∧
        ∀ B ∈ P, IsRpBlock 3 s ZMod.val B) ∨
      IsTemplate30Block templateR53 s ZMod.val A := by
    intro s hs
    obtain ⟨P, hdisj, hunion, hsum_card, hcls⟩ :=
      exists_classified_partition_le_7 (by omega) hs
    by_cases hex6 : ∃ B ∈ P, B.card = 6
    · right; right
      rcases hex6 with ⟨B, hBP, hB6⟩
      have hsub : B ⊆ A := by rw [← hunion]; exact Finset.subset_biUnion_of_mem id hBP
      have hBA : B = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [← hBA]
      rcases hcls B hBP with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
      · have := h2.2.2.1; omega
      · have := h3.2.2.1; omega
      · have := h5.2.2.1; omega
      · have := h7.2.2.1; omega
      · exact h53
      · have : B.card = 7 := hz1.2.1.trans (by decide); omega
      · have : B.card = 7 := hz2.2.1.trans (by decide); omega
    · push Not at hex6
      -- Every `B ∈ P` has `B.card ∈ {2, 3}` (cannot be 5 since `6 - 5 = 1`, cannot be 7 since `≤ 6`)!
      have hB_23 : ∀ B ∈ P, B.card = 2 ∨ B.card = 3 := by
        intro B hB
        have hbc := classified_block_card (hcls B hB)
        have hle6 : B.card ≤ 6 := by
          have hsub : B ⊆ A := by rw [← hunion]; exact Finset.subset_biUnion_of_mem id hB
          exact (Finset.card_le_card hsub).trans_eq hA6
        have hne6 := hex6 B hB
        by_cases hB5 : B.card = 5
        · have hrest : ∑ C ∈ P.erase B, C.card + B.card = 6 := by
            rw [Finset.sum_erase_add _ _ hB, hsum_card, hA6]
          have hrest1 : ∑ C ∈ P.erase B, C.card = 1 := by omega
          have hne_er : (P.erase B).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hrest1; omega
          rcases hne_er with ⟨C, hC⟩
          have hC_ge2 : 2 ≤ C.card := by
            have := classified_block_card (hcls C (Finset.mem_of_mem_erase hC)); omega
          have hC_le1 := Finset.single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hC
          omega
        · omega
      by_cases hex3 : ∃ B ∈ P, B.card = 3
      · -- All blocks in `P` must have `B.card = 3` (since `6 - 3 = 3` cannot be a sum of `2`s or `3 + 2`)!
        right; left
        refine ⟨P, hdisj, hunion, fun B hB => ?_⟩
        have hB3 : B.card = 3 := by
          rcases hex3 with ⟨B₃, hB₃P, hB₃_c⟩
          by_cases hBB : B = B₃
          · rw [hBB, hB₃_c]
          · have hrest : ∑ C ∈ P.erase B₃, C.card = 3 := by
              have := Finset.sum_erase_add P Finset.card hB₃P
              omega
            have hB_er : B ∈ P.erase B₃ := Finset.mem_erase.mpr ⟨hBB, hB⟩
            by_contra hne3
            have hB2 : B.card = 2 := by rcases hB_23 B hB with h | h <;> omega
            have hrest2 : ∑ C ∈ (P.erase B₃).erase B, C.card = 1 := by
              have := Finset.sum_erase_add (P.erase B₃) Finset.card hB_er
              omega
            have hne_er2 : ((P.erase B₃).erase B).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, Finset.sum_empty] at hrest2; omega
            rcases hne_er2 with ⟨C, hC⟩
            have hCP : C ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
            have hC_ge2 : 2 ≤ C.card := by rcases hB_23 C hCP with h | h <;> omega
            have hC_le1 := Finset.single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hC
            omega
        rcases hcls B hB with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
        · have := h2.2.2.1; omega
        · exact h3
        · have := h5.2.2.1; omega
        · have := h7.2.2.1; omega
        · have : B.card = 6 := h53.2.1.trans (by decide); omega
        · have : B.card = 7 := hz1.2.1.trans (by decide); omega
        · have : B.card = 7 := hz2.2.1.trans (by decide); omega
      · -- No block has `card = 3`, so all blocks have `card = 2` (Type α)!
        left
        push Not at hex3
        refine ⟨P, hdisj, hunion, fun B hB => ?_⟩
        have hB2 : B.card = 2 := by
          rcases hB_23 B hB with h | h
          · exact h
          · exact False.elim (hex3 B hB h)
        rcases hcls B hB with h2 | h3 | h5 | h7 | h53 | hz1 | hz2
        · exact h2
        · have := h3.2.2.1; omega
        · have := h5.2.2.1; omega
        · have := h7.2.2.1; omega
        · have : B.card = 6 := h53.2.1.trans (by decide); omega
        · have : B.card = 7 := hz1.2.1.trans (by decide); omega
        · have : B.card = 7 := hz2.2.1.trans (by decide); omega
  -- By (F1), `primePowerDivisors N A` contains at most one power of 2, at most one power of 3, and no other primes!
  have hpp_unique_pow : ∀ p e₁ e₂ : ℕ, p.Prime → 1 ≤ e₁ → 1 ≤ e₂ →
      p ^ e₁ ∈ cyclotomicDivisors N A → p ^ e₂ ∈ cyclotomicDivisors N A → e₁ = e₂ := by
    intro p e₁ e₂ hp he₁ he₂ hm₁ hm₂
    by_contra hne
    have hne_pow : p ^ e₁ ≠ p ^ e₂ := fun h => hne (Nat.pow_right_injective hp.two_le h)
    have ht₁ : p ^ e₁ ∈ primePowerDivisors N A :=
      Finset.mem_filter.mpr ⟨hm₁, hp.isPrimePow.pow (by omega)⟩
    have ht₂ : p ^ e₂ ∈ primePowerDivisors N A :=
      Finset.mem_filter.mpr ⟨hm₂, hp.isPrimePow.pow (by omega)⟩
    have hsub : ({p ^ e₁, p ^ e₂} : Finset ℕ) ⊆ primePowerDivisors N A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ht₁
      · rw [Finset.mem_singleton.mp hx']; exact ht₂
    have hdvd6 : (∏ s ∈ ({p ^ e₁, p ^ e₂} : Finset ℕ), s.minFac) ∣ 6 := by
      rw [← hA6]
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
        (primePowerDivisors_prod_dvd_card A)
    rw [Finset.prod_pair hne_pow, hp.pow_minFac (by omega), hp.pow_minFac (by omega)] at hdvd6
    have hp_dvd6 : p ∣ 6 := dvd_trans (dvd_mul_left p p) hdvd6
    have hp_le6 : p ≤ 6 := Nat.le_of_dvd (by decide) hp_dvd6
    have hp_235 : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h0 := hp.ne_zero; have h1 := hp.ne_one
      have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      have h6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
      omega
    rcases hp_235 with rfl | rfl | rfl <;> omega
  -- Establish `∃ i ≥ 1, 2 ^ i ∈ S_N(A)`!
  have hex_pow2 : ∃ i : ℕ, 1 ≤ i ∧ 2 ^ i ∈ cyclotomicDivisors N A := by
    by_contra hno2
    push Not at hno2
    -- Then NO `s ∈ S_N(A)` has Type α!
    have hno_alpha : ∀ s ∈ cyclotomicDivisors N A,
        ¬ (∃ P : Finset (Finset (ZMod N)),
          (P : Set (Finset (ZMod N))).PairwiseDisjoint id ∧ P.biUnion id = A ∧
          ∀ B ∈ P, IsRpBlock 2 s ZMod.val B) := by
      rintro s hs ⟨P, hdisj, hunion, hall2⟩
      have hanc2 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall2
      have hs_pos : 0 < s :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hN_pos
      have he1 : 1 ≤ s.factorization 2 :=
        ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc2.2.1)
      exact hno2 (s.factorization 2) he1 hanc2.2.2
    by_cases hex_pow3 : ∃ j : ℕ, 1 ≤ j ∧ 3 ^ j ∈ cyclotomicDivisors N A
    · -- Only `3 ^ j ∈ S`: Claim A rules out Type γ, so all `s ∈ S` have Type β with `v_3(s) = j`!
      rcases hex_pow3 with ⟨j, hj_ge1, hj_inS⟩
      have hj_leN : j ≤ N.factorization 3 := by
        have hdvdN : 3 ^ j ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hj_inS).1).1
        exact ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN_pos.ne').mp hdvdN
      have hJ_valid : IsValidFibreSet N {(3, j)} := by
        intro pe hpe; rw [Finset.mem_singleton.mp hpe]; exact ⟨by dsimp; decide, hj_ge1, hj_leN⟩
      have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ ({(3, j)} : Finset (ℕ × ℕ)) := by
        intro s hs
        rcases htype6 s hs with hα | ⟨P, hdisj, hunion, hall3⟩ | hγ
        · exact False.elim (hno_alpha s hs hα)
        · have hanc3 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall3
          have hs_pos : 0 < s :=
            Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hN_pos
          have he1 : 1 ≤ s.factorization 3 :=
            ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc3.2.1)
          have heq_j : s.factorization 3 = j :=
            hpp_unique_pow 3 (s.factorization 3) j (by decide) he1 hj_ge1 hanc3.2.2 hj_inS
          exact ⟨3, by simp [heq_j]⟩
        · exact False.elim (pow_3_not_mem_cyclotomicDivisors_of_templateR53 hγ hj_inS)
      have hbound := fibre_cover_card_le hw hJ_valid hcov
      rw [hA6, Finset.prod_singleton] at hbound; dsimp at hbound; omega
    · -- Neither `2^i` nor `3^j` in `S`: all `s ∈ S` have Type γ, sharing `v_5(s)` -> `6 ≤ 5`!
      push Not at hex_pow3
      rcases cyclotomicDivisors_nonempty_of_card_ge_2 hw (by omega) with ⟨s₀, hs₀⟩
      have hall_gamma : ∀ s ∈ cyclotomicDivisors N A, IsTemplate30Block templateR53 s ZMod.val A := by
        intro s hs
        rcases htype6 s hs with hα | ⟨P, hdisj, hunion, hall3⟩ | hγ
        · exact False.elim (hno_alpha s hs hα)
        · have hanc3 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall3
          have hs_pos : 0 < s :=
            Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hN_pos
          have he1 : 1 ≤ s.factorization 3 :=
            ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc3.2.1)
          exact False.elim (hex_pow3 (s.factorization 3) he1 hanc3.2.2)
        · exact hγ
      let e₅ := s₀.factorization 5
      have hs₀_dvd : s₀ ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs₀).1).1
      have hs₀_pos : 0 < s₀ := Nat.pos_of_dvd_of_pos hs₀_dvd hN_pos
      have he₅_ge1 : 1 ≤ e₅ :=
        (template30_block_prime_pow_congruences (hall_gamma s₀ hs₀) (by simp)).1
      have he₅_leN : e₅ ≤ N.factorization 5 :=
        (Nat.factorization_le_iff_dvd hs₀_pos.ne' hN_pos.ne').mpr hs₀_dvd 5
      have hJ_valid : IsValidFibreSet N {(5, e₅)} := by
        intro pe hpe; rw [Finset.mem_singleton.mp hpe]; exact ⟨by dsimp; decide, he₅_ge1, he₅_leN⟩
      have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ ({(5, e₅)} : Finset (ℕ × ℕ)) := by
        intro s hs
        have heq := template30_unique_factorization (hall_gamma s hs) (hall_gamma s₀ hs₀)
          (Or.inl rfl) (Or.inl rfl) (by simp : 5 ∈ ({2, 3, 5} : Finset ℕ))
        exact ⟨5, by simp [e₅, heq]⟩
      have hbound := fibre_cover_card_le hw hJ_valid hcov
      rw [hA6, Finset.prod_singleton] at hbound; dsimp at hbound; omega
  -- Establish `∃ j ≥ 1, 3 ^ j ∈ S_N(A)`!
  rcases hex_pow2 with ⟨i, hi_ge1, hi_inS⟩
  have hex_pow3 : ∃ j : ℕ, 1 ≤ j ∧ 3 ^ j ∈ cyclotomicDivisors N A := by
    by_contra hno3
    push Not at hno3
    have hno_beta : ∀ s ∈ cyclotomicDivisors N A,
        ¬ (∃ P : Finset (Finset (ZMod N)),
          (P : Set (Finset (ZMod N))).PairwiseDisjoint id ∧ P.biUnion id = A ∧
          ∀ B ∈ P, IsRpBlock 3 s ZMod.val B) := by
      rintro s hs ⟨P, hdisj, hunion, hall3⟩
      have hanc3 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall3
      have hs_pos : 0 < s :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hN_pos
      have he1 : 1 ≤ s.factorization 3 :=
        ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc3.2.1)
      exact hno3 (s.factorization 3) he1 hanc3.2.2
    have hi_leN : i ≤ N.factorization 2 := by
      have hdvdN : 2 ^ i ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hi_inS).1).1
      exact ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hN_pos.ne').mp hdvdN
    by_cases hex_gamma : ∃ s_g ∈ cyclotomicDivisors N A, IsTemplate30Block templateR53 s_g ZMod.val A
    · rcases hex_gamma with ⟨s_g, hs_g, hγ_g⟩
      let e₂ := s_g.factorization 2
      have hsg_dvd : s_g ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs_g).1).1
      have hsg_pos : 0 < s_g := Nat.pos_of_dvd_of_pos hsg_dvd hN_pos
      have he₂_ge1 : 1 ≤ e₂ := (template30_block_prime_pow_congruences hγ_g (by simp)).1
      have he₂_leN : e₂ ≤ N.factorization 2 :=
        (Nat.factorization_le_iff_dvd hsg_pos.ne' hN_pos.ne').mpr hsg_dvd 2
      let J : Finset (ℕ × ℕ) := {(2, i), (2, e₂)}
      have hJ_valid : IsValidFibreSet N J := by
        intro pe hpe
        rcases Finset.mem_insert.mp hpe with rfl | hpe'
        · exact ⟨by dsimp; decide, hi_ge1, hi_leN⟩
        · rw [Finset.mem_singleton.mp hpe']; exact ⟨by dsimp; decide, he₂_ge1, he₂_leN⟩
      have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ J := by
        intro s hs
        rcases htype6 s hs with ⟨P, hdisj, hunion, hall2⟩ | hβ | hγ
        · have hanc2 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall2
          have hs_pos : 0 < s :=
            Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hN_pos
          have he1 : 1 ≤ s.factorization 2 :=
            ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc2.2.1)
          have heq_i : s.factorization 2 = i :=
            hpp_unique_pow 2 (s.factorization 2) i (by decide) he1 hi_ge1 hanc2.2.2 hi_inS
          exact ⟨2, by simp [J, heq_i]⟩
        · exact False.elim (hno_beta s hs hβ)
        · have heq_e₂ := template30_unique_factorization hγ hγ_g
            (Or.inl rfl) (Or.inl rfl) (by simp : 2 ∈ ({2, 3, 5} : Finset ℕ))
          exact ⟨2, by simp [J, e₂, heq_e₂]⟩
      have hbound := fibre_cover_card_le hw hJ_valid hcov
      have hprod_le4 : (∏ pe ∈ J, pe.1) ≤ 4 := by
        dsimp [J]
        by_cases hie : (2, i) = (2, e₂)
        · rw [hie]; norm_num
        · rw [Finset.prod_pair hie]; norm_num
      omega
    · push Not at hex_gamma
      let J : Finset (ℕ × ℕ) := {(2, i)}
      have hJ_valid : IsValidFibreSet N J := by
        intro pe hpe; rw [Finset.mem_singleton.mp hpe]; exact ⟨by dsimp; decide, hi_ge1, hi_leN⟩
      have hcov : ∀ s ∈ cyclotomicDivisors N A, ∃ p : ℕ, (p, s.factorization p) ∈ J := by
        intro s hs
        rcases htype6 s hs with ⟨P, hdisj, hunion, hall2⟩ | hβ | hγ
        · have hanc2 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall2
          have hs_pos : 0 < s :=
            Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hN_pos
          have he1 : 1 ≤ s.factorization 2 :=
            ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc2.2.1)
          have heq_i : s.factorization 2 = i :=
            hpp_unique_pow 2 (s.factorization 2) i (by decide) he1 hi_ge1 hanc2.2.2 hi_inS
          exact ⟨2, by simp [J, heq_i]⟩
        · exact False.elim (hno_beta s hs hβ)
        · exact False.elim (hex_gamma s hs hγ)
      have hbound := fibre_cover_card_le hw hJ_valid hcov
      rw [hA6, Finset.prod_singleton] at hbound; dsimp at hbound; omega
  rcases hex_pow3 with ⟨j, hj_ge1, hj_inS⟩
  -- Hence `primePowerDivisors N A = {2 ^ i, 3 ^ j}` and `(T1)` holds!
  have h23_ne : 2 ^ i ≠ 3 ^ j := by
    intro heq
    have h2_dvd : 2 ∣ 3 ^ j := ⟨2 ^ (i - 1), by
      have : 2 ^ i = 2 * 2 ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      linarith⟩
    have := (by decide : Nat.Prime 2).dvd_of_dvd_pow h2_dvd
    omega
  have hpp_eq : primePowerDivisors N A = {2 ^ i, 3 ^ j} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      rcases Finset.mem_filter.mp ht with ⟨ht_S, ht_pp⟩
      have hp : t.minFac.Prime := minFac_prime_of_isPrimePow ht_pp
      have hpow := ht_pp.minFac_pow_factorization_eq
      have hp_dvd6 : t.minFac ∣ 6 := by
        rw [← hA6]
        exact dvd_trans (Finset.dvd_prod_of_mem _ ht) (primePowerDivisors_prod_dvd_card A)
      have hp_le6 : t.minFac ≤ 6 := Nat.le_of_dvd (by decide) hp_dvd6
      have hp_23 : t.minFac = 2 ∨ t.minFac = 3 := by
        have h0 := hp.ne_zero; have h1 := hp.ne_one
        have h4 : t.minFac ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
        have h5 : t.minFac ≠ 5 := fun h => by rw [h] at hp_dvd6; omega
        have h6 : t.minFac ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
        omega
      let e := t.factorization t.minFac
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        dsimp [e] at he0
        rw [he0, pow_zero] at hpow
        exact ht_pp.ne_one hpow.symm
      rcases hp_23 with hp2 | hp3
      · left
        have ht_eq : 2 ^ e = t := by dsimp [e]; rw [← hp2]; exact hpow
        have hei : e = i := hpp_unique_pow 2 e i (by decide) he1 hi_ge1 (ht_eq.symm ▸ ht_S) hi_inS
        rw [← ht_eq, hei]
      · right
        have ht_eq : 3 ^ e = t := by dsimp [e]; rw [← hp3]; exact hpow
        have hej : e = j := hpp_unique_pow 3 e j (by decide) he1 hj_ge1 (ht_eq.symm ▸ ht_S) hj_inS
        rw [← ht_eq, hej]
    · rintro (rfl | rfl)
      · exact Finset.mem_filter.mpr ⟨hi_inS, (by decide : Nat.Prime 2).isPrimePow.pow (by omega)⟩
      · exact Finset.mem_filter.mpr ⟨hj_inS, (by decide : Nat.Prime 3).isPrimePow.pow (by omega)⟩
  have hT1 : SatisfiesT1 N A := by
    unfold SatisfiesT1
    rw [hA6, hpp_eq, Finset.prod_pair h23_ne,
        (by decide : Nat.Prime 2).pow_minFac (by omega),
        (by decide : Nat.Prime 3).pow_minFac (by omega)]
    norm_num
  -- Prove `2 ^ i * 3 ^ j ∈ cyclotomicDivisors N A` using the Hexagon Certificate!
  have h23_inS : 2 ^ i * 3 ^ j ∈ cyclotomicDivisors N A := by
    by_contra hnot_23
    -- Show every `s ∈ S_N(A)` satisfies `(v_2(s) = i ∧ v_3(s) < j) ∨ (v_3(s) = j ∧ v_2(s) < i)`!
    have hval_shape : ∀ s ∈ cyclotomicDivisors N A,
        (s.factorization 2 = i ∧ s.factorization 3 < j) ∨
        (s.factorization 3 = j ∧ s.factorization 2 < i) := by
      intro s hs
      have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
      have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd hN_pos
      rcases htype6 s hs with ⟨P, hdisj, hunion, hall2⟩ | ⟨P, hdisj, hunion, hall3⟩ | hγ
      · left
        have hanc2 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall2
        have he1 : 1 ≤ s.factorization 2 :=
          ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc2.2.1)
        have hv2 : s.factorization 2 = i :=
          hpp_unique_pow 2 (s.factorization 2) i (by decide) he1 hi_ge1 hanc2.2.2 hi_inS
        refine ⟨hv2, ?_⟩
        by_contra hge_j
        have hj_le_s : j ≤ s.factorization 3 := by omega
        have h2i_s : 2 ^ i ∣ s := by rw [← hv2]; exact Nat.ordProj_dvd s 2
        have h3j_s : 3 ^ j ∣ s :=
          dvd_trans (Nat.pow_dvd_pow 3 hj_le_s) (Nat.ordProj_dvd s 3)
        have hcop23 : Nat.Coprime (2 ^ i) (3 ^ j) :=
          ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
        have hs'_dvd : 2 ^ i * 3 ^ j ∣ s := hcop23.mul_dvd_of_dvd_of_dvd h2i_s h3j_s
        have hs'_gt1 : 1 < 2 ^ i * 3 ^ j := by
          have : 2 ≤ 2 ^ i := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hi_ge1)
          have : 3 ≤ 3 ^ j := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hj_ge1)
          nlinarith
        have hvp2 : (2 ^ i * 3 ^ j).factorization 2 = s.factorization 2 := by
          rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
              Finsupp.add_apply,
              (by decide : Nat.Prime 2).factorization_pow, Finsupp.single_eq_same,
              (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide),
              add_zero, hv2]
        exact hnot_23 (cyclotomicDivisors_of_all_rp_blocks hs_dvd P hdisj hunion hall2 hs'_dvd hs'_gt1 hvp2)
      · right
        have hanc3 := prime_pow_mem_cyclotomicDivisors_of_rp_blocks hs P hdisj hunion hA_ne hall3
        have he1 : 1 ≤ s.factorization 3 :=
          ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hs_pos.ne').mp (by simpa using hanc3.2.1)
        have hv3 : s.factorization 3 = j :=
          hpp_unique_pow 3 (s.factorization 3) j (by decide) he1 hj_ge1 hanc3.2.2 hj_inS
        refine ⟨hv3, ?_⟩
        by_contra hge_i
        have hi_le_s : i ≤ s.factorization 2 := by omega
        have h2i_s : 2 ^ i ∣ s :=
          dvd_trans (Nat.pow_dvd_pow 2 hi_le_s) (Nat.ordProj_dvd s 2)
        have h3j_s : 3 ^ j ∣ s := by rw [← hv3]; exact Nat.ordProj_dvd s 3
        have hcop23 : Nat.Coprime (2 ^ i) (3 ^ j) :=
          ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
        have hs'_dvd : 2 ^ i * 3 ^ j ∣ s := hcop23.mul_dvd_of_dvd_of_dvd h2i_s h3j_s
        have hs'_gt1 : 1 < 2 ^ i * 3 ^ j := by
          have : 2 ≤ 2 ^ i := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hi_ge1)
          have : 3 ≤ 3 ^ j := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hj_ge1)
          nlinarith
        have hvp3 : (2 ^ i * 3 ^ j).factorization 3 = s.factorization 3 := by
          rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
              Finsupp.add_apply,
              (by decide : Nat.Prime 2).factorization_pow, Finsupp.single_eq_of_ne (by decide),
              (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
              zero_add, hv3]
        exact hnot_23 (cyclotomicDivisors_of_all_rp_blocks hs_dvd P hdisj hunion hall3 hs'_dvd hs'_gt1 hvp3)
      · exact False.elim (pow_3_not_mem_cyclotomicDivisors_of_templateR53 hγ hj_inS)
    -- Deduce `N.factorization 2 = i` and `N.factorization 3 = j` from `N = S.lcm id`!
    have hN_v2 : N.factorization 2 = i := by
      have hi_le : i ≤ N.factorization 2 :=
        ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hN_pos.ne').mp
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hi_inS).1).1
      by_contra hne
      have hgt : i + 1 ≤ N.factorization 2 := by omega
      have h2_N : 2 ∣ N :=
        dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ N.factorization 2)) (Nat.ordProj_dvd N 2)
      let M := N / 2
      have h2M : 2 * M = N := Nat.mul_div_cancel' h2_N
      have hM_pos : 0 < M := by omega
      have hfac2M : N.factorization = (2 : ℕ).factorization + M.factorization := by
        rw [← h2M, Nat.factorization_mul (by decide) hM_pos.ne']
      have hall_dvd_M : ∀ s ∈ cyclotomicDivisors N A, s ∣ M := by
        intro s hs
        have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
        have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd hN_pos
        rw [← Nat.factorization_le_iff_dvd hs_pos.ne' hM_pos.ne']
        intro q
        have hqN : s.factorization q ≤ N.factorization q :=
          (Nat.factorization_le_iff_dvd hs_pos.ne' hN_pos.ne').mpr hs_dvd q
        have hfac_q := congrArg (fun F => F q) hfac2M
        dsimp at hfac_q
        by_cases hq2 : q = 2
        · subst hq2
          rw [Nat.Prime.factorization_self (by decide)] at hfac_q
          rcases hval_shape s hs with ⟨hv2, -⟩ | ⟨-, hv2⟩ <;> omega
        · rw [(by decide : (2 : ℕ) = 2 ^ 1), (by decide : Nat.Prime 2).factorization_pow,
              Finsupp.single_eq_of_ne hq2] at hfac_q
          omega
      have hN_dvd_M : N ∣ M := by
        rw [← hN_lcm]
        exact Finset.lcm_dvd hall_dvd_M
      have := Nat.le_of_dvd hM_pos hN_dvd_M
      omega
    have hN_v3 : N.factorization 3 = j := by
      have hj_le : j ≤ N.factorization 3 :=
        ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN_pos.ne').mp
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hj_inS).1).1
      by_contra hne
      have hgt : j + 1 ≤ N.factorization 3 := by omega
      have h3_N : 3 ∣ N :=
        dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ N.factorization 3)) (Nat.ordProj_dvd N 3)
      let M := N / 3
      have h3M : 3 * M = N := Nat.mul_div_cancel' h3_N
      have hM_pos : 0 < M := by omega
      have hfac3M : N.factorization = (3 : ℕ).factorization + M.factorization := by
        rw [← h3M, Nat.factorization_mul (by decide) hM_pos.ne']
      have hall_dvd_M : ∀ s ∈ cyclotomicDivisors N A, s ∣ M := by
        intro s hs
        have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
        have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd hN_pos
        rw [← Nat.factorization_le_iff_dvd hs_pos.ne' hM_pos.ne']
        intro q
        have hqN : s.factorization q ≤ N.factorization q :=
          (Nat.factorization_le_iff_dvd hs_pos.ne' hN_pos.ne').mpr hs_dvd q
        have hfac_q := congrArg (fun F => F q) hfac3M
        dsimp at hfac_q
        by_cases hq3 : q = 3
        · subst hq3
          rw [Nat.Prime.factorization_self (by decide)] at hfac_q
          rcases hval_shape s hs with ⟨-, hv3⟩ | ⟨hv3, -⟩ <;> omega
        · rw [(by decide : (3 : ℕ) = 3 ^ 1), (by decide : Nat.Prime 3).factorization_pow,
              Finsupp.single_eq_of_ne hq3] at hfac_q
          omega
      have hN_dvd_M : N ∣ M := by
        rw [← hN_lcm]
        exact Finset.lcm_dvd hall_dvd_M
      have := Nat.le_of_dvd hM_pos hN_dvd_M
      omega
    -- Now `6 ∣ N`; let `K = N / 6`!
    have h2_N : 2 ∣ N :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ N.factorization 2)) (Nat.ordProj_dvd N 2)
    have h3_N : 3 ∣ N :=
      dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ N.factorization 3)) (Nat.ordProj_dvd N 3)
    have h6_N : 6 ∣ N := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_N h3_N
    let K := N / 6
    have h6K : 6 * K = N := Nat.mul_div_cancel' h6_N
    have hK_pos : 0 < K := by omega
    have hfac6K : N.factorization = (2 : ℕ).factorization + (3 : ℕ).factorization + K.factorization := by
      have h1 : 6 * K = 2 * (3 * K) := by ring
      rw [← h6K, h1, Nat.factorization_mul (by decide) (by omega),
          Nat.factorization_mul (by decide) hK_pos.ne', add_assoc]
    have hK_v2 : K.factorization 2 = i - 1 := by
      have h := congrArg (fun F => F 2) hfac6K
      dsimp at h
      rw [hN_v2, Nat.Prime.factorization_self (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)] at h
      omega
    have hK_v3 : K.factorization 3 = j - 1 := by
      have h := congrArg (fun F => F 3) hfac6K
      dsimp at h
      rw [hN_v3, Nat.Prime.factorization_self (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)] at h
      omega
    have hK_vq : ∀ q : ℕ, q ≠ 2 → q ≠ 3 → K.factorization q = N.factorization q := by
      intro q hq2 hq3
      have h := congrArg (fun F => F q) hfac6K
      dsimp at h
      have h02 : (2 : ℕ).factorization q = 0 := by
        rw [(by decide : (2 : ℕ) = 2 ^ 1), (by decide : Nat.Prime 2).factorization_pow,
            Finsupp.single_eq_of_ne hq2]
      have h03 : (3 : ℕ).factorization q = 0 := by
        rw [(by decide : (3 : ℕ) = 3 ^ 1), (by decide : Nat.Prime 3).factorization_pow,
            Finsupp.single_eq_of_ne hq3]
      omega
    have hS_shape : ∀ s ∈ cyclotomicDivisors N A,
        (s ∣ 2 * K ∧ ¬ (s ∣ K)) ∨ (s ∣ 3 * K ∧ ¬ (s ∣ K)) := by
      intro s hs
      have hs_dvd : s ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
      have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd hN_pos
      rcases hval_shape s hs with ⟨hv2, hv3⟩ | ⟨hv3, hv2⟩
      · left
        refine ⟨?_, ?_⟩
        · rw [← Nat.factorization_le_iff_dvd hs_pos.ne' (by omega : 2 * K ≠ 0)]
          intro q
          have hfac2K := congrArg (fun F => F q)
            (Nat.factorization_mul (by decide : 2 ≠ 0) hK_pos.ne')
          dsimp at hfac2K
          by_cases hq2 : q = 2
          · subst hq2; rw [hfac2K, Nat.Prime.factorization_self (by decide), hK_v2]; omega
          · by_cases hq3 : q = 3
            · subst hq3
              rw [hfac2K, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), hK_v3]; omega
            · have h02 : (2 : ℕ).factorization q = 0 := by
                rw [(by decide : (2 : ℕ) = 2 ^ 1), (by decide : Nat.Prime 2).factorization_pow,
                    Finsupp.single_eq_of_ne hq2]
              have hqN := (Nat.factorization_le_iff_dvd hs_pos.ne' hN_pos.ne').mpr hs_dvd q
              rw [hfac2K, h02, hK_vq q hq2 hq3]; omega
        · intro hs_K
          have hle := (Nat.factorization_le_iff_dvd hs_pos.ne' hK_pos.ne').mpr hs_K 2
          omega
      · right
        refine ⟨?_, ?_⟩
        · rw [← Nat.factorization_le_iff_dvd hs_pos.ne' (by omega : 3 * K ≠ 0)]
          intro q
          have hfac3K := congrArg (fun F => F q)
            (Nat.factorization_mul (by decide : 3 ≠ 0) hK_pos.ne')
          dsimp at hfac3K
          by_cases hq3 : q = 3
          · subst hq3; rw [hfac3K, Nat.Prime.factorization_self (by decide), hK_v3]; omega
          · by_cases hq2 : q = 2
            · subst hq2
              rw [hfac3K, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), hK_v2]; omega
            · have h03 : (3 : ℕ).factorization q = 0 := by
                rw [(by decide : (3 : ℕ) = 3 ^ 1), (by decide : Nat.Prime 3).factorization_pow,
                    Finsupp.single_eq_of_ne hq3]
              have hqN := (Nat.factorization_le_iff_dvd hs_pos.ne' hN_pos.ne').mpr hs_dvd q
              rw [hfac3K, h03, hK_vq q hq2 hq3]; omega
        · intro hs_K
          have hle := (Nat.factorization_le_iff_dvd hs_pos.ne' hK_pos.ne').mpr hs_K 3
          omega
    exact hexagon_certificate_contradiction hw hA6 hK_pos h6K hS_shape
  -- Finally verify `SatisfiesT2 N A` and apply `tiles_of_satisfies_coven_meyerowitz`!
  have hT2 : SatisfiesT2 N A := by
    intro T hT_sub hT_ge2 _
    rw [hpp_eq] at hT_sub
    have hT_le2 : T.card ≤ 2 :=
      (Finset.card_le_card hT_sub).trans_eq (Finset.card_pair h23_ne)
    have hT_eq : T = {2 ^ i, 3 ^ j} :=
      Finset.eq_of_subset_of_card_le hT_sub (by rw [Finset.card_pair h23_ne]; omega)
    rw [hT_eq, Finset.prod_pair h23_ne]
    exact h23_inS
  exact tiles_of_satisfies_coven_meyerowitz hT1 hT2

/-- **Case `|A| = 6`**: Complete proof via `(F5)` descent and `tiles_of_weaklyTiles_card_6_lcm`. -/
lemma tiles_of_weaklyTiles_card_6 {N₀ : ℕ} [NeZero N₀] {A₀ : Finset (ZMod N₀)}
    (hw₀ : WeaklyTiles N₀ A₀) (hA₀6 : A₀.card = 6) :
    Tiles N₀ A₀ := by
  obtain ⟨hN_dvd, hN_pos, hinj_π, hw, hS_eq, hlift⟩ := weaklyTiles_descent_lcm hw₀
  apply hlift
  have hA6 : (A₀.image (ZMod.castHom hN_dvd (ZMod ((cyclotomicDivisors N₀ A₀).lcm id)))).card = 6 := by
    rw [Finset.card_image_of_injOn hinj_π, hA₀6]
  exact @tiles_of_weaklyTiles_card_6_lcm ((cyclotomicDivisors N₀ A₀).lcm id) ⟨hN_pos.ne'⟩ _
    hN_pos hw hA6 (congrArg (fun S => S.lcm id) hS_eq)

end TruthMines.Results.WeakTilingSmallIntegerSets
