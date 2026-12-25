module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TruthMines.Results.TripleCoverings13Blocks.SupportCompression

set_option autoImplicit false

/-!
# Continuous weight reduction for thirteen blocks

For a positive weighting of mass `M ≥ 2k - 1` with label capacity
`12 ≤ k ≤ 27/2`, each support has degree at least six. A support of weight
above one is heavy and has degree at least seven. If two weights sum to
more than one, the corresponding supports share at least three labels.

Among degree-seven heavy supports, a single weight is at most `(k + 3) / 4`,
two sum to at most `(k + 1) / 2` and five sum to at most `(23 * k + 39) / 20`.
With `13 ≤ k`, at most thirteen supports and `13k + 6 < 7M`, these bounds force seven
degree-six lights and six degree-seven heavies (`force_mass_split`).

At the original normalization `M = 26` and `k = 27/2`, the additional
intersection constraints give `ValidSevenSixProfile` for the DAG proof.
-/

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

open Finset

/-- The combinatorial configuration of seven `6`-element light supports `L` and six `6`-element
heavy complements `C` on `Fin 13` forced at density `52 / 27`. -/
structure ValidSevenSixProfile (L C : Finset (Finset (Fin 13))) : Prop where
  card_L : L.card = 7
  card_mem_L : ∀ l ∈ L, l.card = 6
  card_C : C.card = 6
  card_mem_C : ∀ c ∈ C, c.card = 6
  threeWise_L : IsThreeWiseIntersecting L
  pair_meets_comp : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ c ∈ C, ((l₁ ∩ l₂) ∩ (univ \ c)).Nonempty
  light_comp_inter : ∀ l ∈ L, ∀ c ∈ C, (l ∩ c).card = 3
  light_pair_dichotomy :
    ∃ l₀ ∈ L, ∃ l₁ ∈ L, l₀ ≠ l₁ ∧
      ((l₀ ∩ l₁).card = 3 ∨ (l₀ ∩ l₁).card = 4) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ({a, b} : Finset (Finset (Fin 13))) ≠ {l₀, l₁} → (a ∩ b).card = 3
  column_demand :
    ∀ i : Fin 13,
      let a := (L.filter (i ∈ ·)).card
      2 + (if 2 ≤ a then 1 else 0) + (if 6 ≤ a then 1 else 0) ≤ (C.filter (i ∈ ·)).card

/-- Double-counting identity swapping label-sum and support-sum over `T`. -/
lemma sum_labels_filter_eq_sum_inter (s : Finset (Fin 13))
    (T : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) :
    (∑ i ∈ s, ∑ t ∈ T.filter (i ∈ ·), w t) = ∑ t ∈ T, ((s ∩ t).card : ℝ) * w t := by
  calc
    (∑ i ∈ s, ∑ t ∈ T.filter (i ∈ ·), w t) =
        ∑ i ∈ s, ∑ t ∈ T, if i ∈ t then w t else 0 := by
      congr 1; ext i; rw [sum_filter]
    _ = ∑ t ∈ T, ∑ i ∈ s, if i ∈ t then w t else 0 := sum_comm
    _ = ∑ t ∈ T, ((s ∩ t).card : ℝ) * w t := by
      congr 1; ext t
      rw [← sum_filter]
      have hflt : s.filter (· ∈ t) = s ∩ t := by
        ext i; simp [mem_inter]
      rw [hflt, sum_const, nsmul_eq_mul]

variable {M k : ℝ}

/-- Residual capacity bound on `S.erase s` at any label `i ∈ s`. -/
lemma sum_erase_filter_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s : Finset (Fin 13)} (hs : s ∈ S) {i : Fin 13} (hi : i ∈ s) :
    (∑ t ∈ (S.erase s).filter (i ∈ ·), w t) ≤ k - w s := by
  have hload := hnorm.load_le i
  dsimp [labelLoad] at hload
  have hmem : s ∈ S.filter (i ∈ ·) := mem_filter.mpr ⟨hs, hi⟩
  have herase : (S.filter (i ∈ ·)).erase s = (S.erase s).filter (i ∈ ·) := by
    ext t; simp [mem_erase, mem_filter, and_assoc]
  have hsplit : w s + ∑ t ∈ (S.erase s).filter (i ∈ ·), w t = ∑ t ∈ S.filter (i ∈ ·), w t := by
    rw [← herase, add_comm, sum_erase_add _ _ hmem]
  linarith

/-- Total weight on `S.erase s` is `M - w s`. -/
lemma sum_erase_eq {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s : Finset (Fin 13)} (hs : s ∈ S) :
    (∑ t ∈ S.erase s, w t) = M - w s := by
  have h := sum_erase_add S w hs
  rw [hnorm.sum_eq] at h
  linarith

lemma full_cover_one_label_impossible {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) (a : Fin 13) (hcov : ∀ u ∈ S, a ∈ u) : False := by
  have hflt : S.filter (a ∈ ·) = S := filter_eq_self.mpr (fun u hu => hcov u hu)
  have hload := hnorm.load_le a
  dsimp [labelLoad] at hload
  rw [hflt, hnorm.sum_eq] at hload
  linarith [hnorm.mass, hnorm.lower]

lemma full_cover_two_labels_bound {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {a b : Fin 13}
    (hcov : ∀ u ∈ S, a ∈ u ∨ b ∈ u) :
    M + ∑ u ∈ S.filter (fun u => a ∈ u ∧ b ∈ u), w u ≤ labelLoad S w a + labelLoad S w b := by
  have hsum :
      labelLoad S w a + labelLoad S w b =
        ∑ u ∈ S, ((if a ∈ u then (1 : ℝ) else 0) + (if b ∈ u then 1 else 0)) * w u := by
    dsimp [labelLoad]
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    congr 1; ext u; split_ifs <;> ring
  have hsplit :
      M + ∑ u ∈ S.filter (fun u => a ∈ u ∧ b ∈ u), w u =
        ∑ u ∈ S, (1 + if a ∈ u ∧ b ∈ u then (1 : ℝ) else 0) * w u := by
    rw [← hnorm.sum_eq, sum_filter, ← sum_add_distrib]
    congr 1; ext u; split_ifs <;> ring
  rw [hsum, hsplit]
  apply sum_le_sum
  intro u hu
  have hpos : 0 ≤ w u := le_of_lt (hnorm.pos u hu)
  apply mul_le_mul_of_nonneg_right _ hpos
  rcases hcov u hu with ha | hb
  · by_cases hb' : b ∈ u <;> simp [ha, hb']
  · by_cases ha' : a ∈ u <;> simp [ha', hb]

/-- **Degree Floor**: Every support in a `WeightingAt` has cardinality at least `6`. -/
theorem six_le_card_of_mem {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s : Finset (Fin 13)} (hs : s ∈ S) :
    6 ≤ s.card := by
  have hk := hnorm.lower
  have hm := hnorm.mass
  by_contra hlt
  have hd_le : s.card ≤ 5 := by omega
  have hws_pos : 0 < w s := hnorm.pos s hs
  have hws_le : w s ≤ k := by
    rcases mem_nonempty_of_threeWise hnorm.threeWise hs with ⟨i₀, hi₀⟩
    have hsingle : w s ≤ labelLoad S w i₀ := by
      dsimp [labelLoad]
      exact single_le_sum (fun u hu => le_of_lt (hnorm.pos u (mem_filter.mp hu).1))
        (mem_filter.mpr ⟨hs, hi₀⟩)
    exact hsingle.trans (hnorm.load_le i₀)
  have hex_t : ∃ t ∈ S.erase s, (s ∩ t).card ≤ 2 := by
    by_contra hall
    have hge3 : ∀ t ∈ S.erase s, (3 : ℝ) * w t ≤ ((s ∩ t).card : ℝ) * w t := by
      intro t ht
      have hc3 : 3 ≤ (s ∩ t).card := by
        by_contra hc
        exact hall ⟨t, ht, by omega⟩
      have hpos : 0 ≤ w t := le_of_lt (hnorm.pos t (mem_erase.mp ht).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc3) hpos
    have hsum_low : 3 * (M - w s) ≤ ∑ t ∈ S.erase s, ((s ∩ t).card : ℝ) * w t := by
      rw [← sum_erase_eq hnorm hs, mul_sum]
      exact sum_le_sum hge3
    have hsum_up : ∑ t ∈ S.erase s, ((s ∩ t).card : ℝ) * w t ≤ 5 * (k - w s) := by
      rw [← sum_labels_filter_eq_sum_inter]
      have h1 : (∑ i ∈ s, ∑ t ∈ (S.erase s).filter (i ∈ ·), w t) ≤ ∑ _i ∈ s, (k - w s) :=
        sum_le_sum (fun i hi => sum_erase_filter_le hnorm hs hi)
      rw [sum_const, nsmul_eq_mul] at h1
      have hd_real : (s.card : ℝ) ≤ 5 := by exact_mod_cast hd_le
      have hrem_nonneg : 0 ≤ k - w s := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hd_real hrem_nonneg)
    linarith
  rcases hex_t with ⟨t, ht_er, hst_le2⟩
  have htS : t ∈ S := (mem_erase.mp ht_er).2
  have hst_ne : (s ∩ t).Nonempty := inter_nonempty_of_threeWise hnorm.threeWise hs htS
  have hst_cov : ∀ u ∈ S, ((s ∩ t) ∩ u).Nonempty := by
    intro u hu
    simpa [inter_assoc] using hnorm.threeWise s hs t htS u hu
  have hst_card2 : (s ∩ t).card = 2 := by
    have hge1 : 1 ≤ (s ∩ t).card := card_pos.mpr hst_ne
    by_cases h1 : (s ∩ t).card = 1
    · rcases card_eq_one.mp h1 with ⟨a, ha⟩
      exfalso
      apply full_cover_one_label_impossible hnorm a
      intro u hu
      rcases hst_cov u hu with ⟨x, hx⟩
      rw [ha, mem_inter, mem_singleton] at hx
      exact hx.1 ▸ hx.2
    · omega
  rcases card_eq_two.mp hst_card2 with ⟨a, b, _hab, hab_eq⟩
  have hcov_ab : ∀ u ∈ S, a ∈ u ∨ b ∈ u := by
    intro u hu
    rcases hst_cov u hu with ⟨x, hx⟩
    rw [hab_eq, mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.1 with rfl | rfl
    · exact Or.inl hx.2
    · exact Or.inr hx.2
  let Ua : Finset (Finset (Fin 13)) := S.filter fun u => a ∈ u ∧ b ∉ u
  let Ub : Finset (Finset (Fin 13)) := S.filter fun u => b ∈ u ∧ a ∉ u
  have hUa_mass : k - 1 ≤ ∑ u ∈ Ua, w u := by
    have hpart : S = Ua ∪ S.filter (b ∈ ·) := by
      ext u
      simp only [Ua, mem_union, mem_filter]
      constructor
      · intro hu
        by_cases hb : b ∈ u
        · exact Or.inr ⟨hu, hb⟩
        · rcases hcov_ab u hu with ha | hb'
          · exact Or.inl ⟨hu, ha, hb⟩
          · exact False.elim (hb hb')
      · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
    have hdisj : Disjoint Ua (S.filter (b ∈ ·)) :=
      disjoint_filter.mpr (fun _ _ h1 h2 => h1.2 h2)
    have hpartition : M = (∑ u ∈ Ua, w u) + labelLoad S w b := by
      rw [← hnorm.sum_eq]
      conv_lhs => rw [hpart]
      rw [sum_union hdisj]; rfl
    have hlb := hnorm.load_le b
    linarith
  have hUb_mass : k - 1 ≤ ∑ v ∈ Ub, w v := by
    have hpart : S = Ub ∪ S.filter (a ∈ ·) := by
      ext u
      simp only [Ub, mem_union, mem_filter]
      constructor
      · intro hu
        by_cases ha : a ∈ u
        · exact Or.inr ⟨hu, ha⟩
        · rcases hcov_ab u hu with ha' | hb
          · exact False.elim (ha ha')
          · exact Or.inl ⟨hu, hb, ha⟩
      · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
    have hdisj : Disjoint Ub (S.filter (a ∈ ·)) :=
      disjoint_filter.mpr (fun _ _ h1 h2 => h1.2 h2)
    have hpartition : M = (∑ v ∈ Ub, w v) + labelLoad S w a := by
      rw [← hnorm.sum_eq]
      conv_lhs => rw [hpart]
      rw [sum_union hdisj]; rfl
    have hla := hnorm.load_le a
    linarith
  let R : Finset (Fin 13) := s \ (s ∩ t)
  have hR_card : R.card ≤ 3 := by
    dsimp [R]
    have hsub : s ∩ t ⊆ s := inter_subset_left
    have hsum_c : (s \ (s ∩ t)).card + (s ∩ t).card = s.card := card_sdiff_add_card_eq_card hsub
    omega
  have hcross_le :
      (∑ u ∈ Ua, w u) * (∑ v ∈ Ub, w v) ≤
        ∑ c ∈ R, (∑ u ∈ Ua.filter (c ∈ ·), w u) * (∑ v ∈ Ub.filter (c ∈ ·), w v) := by
    have hlhs : (∑ u ∈ Ua, w u) * (∑ v ∈ Ub, w v) = ∑ p ∈ Ua ×ˢ Ub, w p.1 * w p.2 := by
      rw [sum_mul_sum, ← sum_product']
    have hrhs :
        (∑ c ∈ R, (∑ u ∈ Ua.filter (c ∈ ·), w u) * (∑ v ∈ Ub.filter (c ∈ ·), w v)) =
          ∑ p ∈ Ua ×ˢ Ub, ((R.filter fun c => c ∈ p.1 ∧ c ∈ p.2).card : ℝ) * (w p.1 * w p.2) := by
      calc
        (∑ c ∈ R, (∑ u ∈ Ua.filter (c ∈ ·), w u) * (∑ v ∈ Ub.filter (c ∈ ·), w v)) =
            ∑ c ∈ R, ∑ p ∈ Ua ×ˢ Ub, if c ∈ p.1 ∧ c ∈ p.2 then w p.1 * w p.2 else 0 := by
          congr 1; ext c
          have hfa : ∑ u ∈ Ua.filter (c ∈ ·), w u = ∑ u ∈ Ua, if c ∈ u then w u else 0 :=
            sum_filter (p := (c ∈ ·)) (f := w)
          have hfb : ∑ v ∈ Ub.filter (c ∈ ·), w v = ∑ v ∈ Ub, if c ∈ v then w v else 0 :=
            sum_filter (p := (c ∈ ·)) (f := w)
          rw [hfa, hfb, sum_mul_sum, ← sum_product']
          congr 1; ext p
          by_cases h1 : c ∈ p.1 <;> by_cases h2 : c ∈ p.2 <;> simp [h1, h2]
        _ = ∑ p ∈ Ua ×ˢ Ub, ∑ c ∈ R, if c ∈ p.1 ∧ c ∈ p.2 then w p.1 * w p.2 else 0 := sum_comm
        _ = ∑ p ∈ Ua ×ˢ Ub, ((R.filter fun c => c ∈ p.1 ∧ c ∈ p.2).card : ℝ) * (w p.1 * w p.2) := by
          congr 1; ext p
          rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hlhs, hrhs]
    apply sum_le_sum
    intro p hp
    rcases mem_product.mp hp with ⟨hu, hv⟩
    have huS : p.1 ∈ S := (mem_filter.mp hu).1
    have hvS : p.2 ∈ S := (mem_filter.mp hv).1
    have hnb : b ∉ p.1 := (mem_filter.mp hu).2.2
    have hna : a ∉ p.2 := (mem_filter.mp hv).2.2
    rcases hnorm.threeWise s hs p.1 huS p.2 hvS with ⟨c, hc⟩
    have hcs : c ∈ s := (mem_inter.mp (mem_inter.mp hc).1).1
    have hcu : c ∈ p.1 := (mem_inter.mp (mem_inter.mp hc).1).2
    have hcv : c ∈ p.2 := (mem_inter.mp hc).2
    have hcnot : c ∉ s ∩ t := by
      rw [hab_eq, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hna hcv
      · exact hnb hcu
    have hcR : c ∈ R.filter (fun c => c ∈ p.1 ∧ c ∈ p.2) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcs, hcnot⟩, hcu, hcv⟩
    have hcard1 : (1 : ℝ) ≤ ((R.filter fun c => c ∈ p.1 ∧ c ∈ p.2).card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨c, hcR⟩)
    have hprod_pos : 0 ≤ w p.1 * w p.2 :=
      mul_nonneg (le_of_lt (hnorm.pos p.1 huS)) (le_of_lt (hnorm.pos p.2 hvS))
    simpa using mul_le_mul_of_nonneg_right hcard1 hprod_pos
  have h_amgm :
      ∀ c ∈ R,
        (∑ u ∈ Ua.filter (c ∈ ·), w u) * (∑ v ∈ Ub.filter (c ∈ ·), w v) ≤ (k / 2) ^ 2 := by
    intro c _
    let X : ℝ := ∑ u ∈ Ua.filter (c ∈ ·), w u
    let Y : ℝ := ∑ v ∈ Ub.filter (c ∈ ·), w v
    have hdisj : Disjoint (Ua.filter (c ∈ ·)) (Ub.filter (c ∈ ·)) := by
      refine disjoint_iff_ne.mpr ?_
      intro u hu v hv hEq
      subst hEq
      exact (mem_filter.mp (mem_filter.mp hu).1).2.2 (mem_filter.mp (mem_filter.mp hv).1).2.1
    have hsub : Ua.filter (c ∈ ·) ∪ Ub.filter (c ∈ ·) ⊆ S.filter (c ∈ ·) := by
      intro u hu
      rcases mem_union.mp hu with h1 | h2
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h2).1).1, (mem_filter.mp h2).2⟩
    have hXY_le : X + Y ≤ k := by
      have h1 : X + Y = ∑ u ∈ Ua.filter (c ∈ ·) ∪ Ub.filter (c ∈ ·), w u :=
        (sum_union hdisj).symm
      have h2 : (∑ u ∈ Ua.filter (c ∈ ·) ∪ Ub.filter (c ∈ ·), w u) ≤ labelLoad S w c :=
        sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => le_of_lt (hnorm.pos u (mem_filter.mp hu).1))
      exact (h1.trans_le h2).trans (hnorm.load_le c)
    have hX_nn : 0 ≤ X := sum_nonneg (fun u hu => le_of_lt (hnorm.pos u (mem_filter.mp (mem_filter.mp hu).1).1))
    have hY_nn : 0 ≤ Y := sum_nonneg (fun v hv => le_of_lt (hnorm.pos v (mem_filter.mp (mem_filter.mp hv).1).1))
    nlinarith only [sq_nonneg (X - Y), pow_le_pow_left₀ (add_nonneg hX_nn hY_nn) hXY_le 2]
  have hR_sum :
      (∑ c ∈ R, (∑ u ∈ Ua.filter (c ∈ ·), w u) * (∑ v ∈ Ub.filter (c ∈ ·), w v)) ≤
        3 * (k / 2) ^ 2 := by
    have h1 :
        (∑ c ∈ R, (∑ u ∈ Ua.filter (c ∈ ·), w u) * (∑ v ∈ Ub.filter (c ∈ ·), w v)) ≤
          ∑ _c ∈ R, (k / 2) ^ 2 := sum_le_sum h_amgm
    rw [sum_const, nsmul_eq_mul] at h1
    have hRc : (R.card : ℝ) ≤ 3 := by exact_mod_cast hR_card
    exact h1.trans (mul_le_mul_of_nonneg_right hRc (by positivity))
  have hprod_low : (k - 1) * (k - 1) ≤ (∑ u ∈ Ua, w u) * (∑ v ∈ Ub, w v) :=
    mul_le_mul hUa_mass hUb_mass (by linarith) (by linarith)
  nlinarith only [hprod_low, hcross_le, hR_sum, hk, sq_nonneg (k - 12)]

/-- Any two distinct supports whose weights sum to strictly more than `1` share at least `3` labels. -/
theorem three_le_inter_of_one_lt_add {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s t : Finset (Fin 13)}
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (hsum : 1 < w s + w t) :
    3 ≤ (s ∩ t).card := by
  by_contra hlt
  have hne : (s ∩ t).Nonempty := inter_nonempty_of_threeWise hnorm.threeWise hs ht
  have hcov : ∀ u ∈ S, ((s ∩ t) ∩ u).Nonempty := by
    intro u hu
    simpa [inter_assoc] using hnorm.threeWise s hs t ht u hu
  have hc2 : (s ∩ t).card = 2 := by
    have hge1 : 1 ≤ (s ∩ t).card := card_pos.mpr hne
    by_cases h1 : (s ∩ t).card = 1
    · rcases card_eq_one.mp h1 with ⟨a, ha⟩
      exfalso
      apply full_cover_one_label_impossible hnorm a
      intro u hu
      rcases hcov u hu with ⟨x, hx⟩
      rw [ha, mem_inter, mem_singleton] at hx
      exact hx.1 ▸ hx.2
    · omega
  rcases card_eq_two.mp hc2 with ⟨a, b, _hab, hab_eq⟩
  have hcov_ab : ∀ u ∈ S, a ∈ u ∨ b ∈ u := by
    intro u hu
    rcases hcov u hu with ⟨x, hx⟩
    rw [hab_eq, mem_inter, mem_insert, mem_singleton] at hx
    rcases hx.1 with rfl | rfl
    · exact Or.inl hx.2
    · exact Or.inr hx.2
  have hbound := full_cover_two_labels_bound hnorm hcov_ab
  have hab_in_st : a ∈ s ∩ t ∧ b ∈ s ∩ t := by
    rw [hab_eq]; simp
  have hsub_pair : ({s, t} : Finset (Finset (Fin 13))) ⊆ S.filter (fun u => a ∈ u ∧ b ∈ u) := by
    intro u hu
    rw [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_filter.mpr ⟨hs, (mem_inter.mp hab_in_st.1).1, (mem_inter.mp hab_in_st.2).1⟩
    · exact mem_filter.mpr ⟨ht, (mem_inter.mp hab_in_st.1).2, (mem_inter.mp hab_in_st.2).2⟩
  have hst_sum : w s + w t ≤ ∑ u ∈ S.filter (fun u => a ∈ u ∧ b ∈ u), w u := by
    rw [← sum_pair hst]
    exact sum_le_sum_of_subset_of_nonneg hsub_pair
      (fun u hu _ => le_of_lt (hnorm.pos u (mem_filter.mp hu).1))
  have hla := hnorm.load_le a
  have hlb := hnorm.load_le b
  linarith [hnorm.mass]

/-- Sum of `((s ∩ t).card - 3) * w t` over `t ∈ S.erase s` is bounded by `s.card * (k - w s) - 3 * (M - w s)`. -/
lemma sum_excess_three_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s : Finset (Fin 13)} (hs : s ∈ S) :
    (∑ t ∈ S.erase s, (((s ∩ t).card : ℝ) - 3) * w t) ≤
      (s.card : ℝ) * (k - w s) - 3 * (M - w s) := by
  have hsplit :
      (∑ t ∈ S.erase s, (((s ∩ t).card : ℝ) - 3) * w t) =
        (∑ t ∈ S.erase s, ((s ∩ t).card : ℝ) * w t) - 3 * (∑ t ∈ S.erase s, w t) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [hsplit, sum_erase_eq hnorm hs, ← sum_labels_filter_eq_sum_inter]
  have hup : (∑ i ∈ s, ∑ t ∈ (S.erase s).filter (i ∈ ·), w t) ≤ (s.card : ℝ) * (k - w s) := by
    have h1 := sum_le_sum (fun i (hi : i ∈ s) => sum_erase_filter_le hnorm hs hi)
    rw [sum_const, nsmul_eq_mul] at h1
    exact h1
  linarith

/-- **Heavy Degree Floor**: Every heavy type (`1 < w s`) has cardinality at least `7`. -/
theorem seven_le_card_of_heavy {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s : Finset (Fin 13)} (hs : s ∈ S) (hh : 1 < w s) :
    7 ≤ s.card := by
  by_contra hlt
  have hge6 := six_le_card_of_mem hnorm hs
  have hcard6 : s.card = 6 := by omega
  have hnonneg : 0 ≤ ∑ t ∈ S.erase s, (((s ∩ t).card : ℝ) - 3) * w t := by
    apply sum_nonneg
    intro t ht
    rcases mem_erase.mp ht with ⟨hts, htS⟩
    have hwt : 0 < w t := hnorm.pos t htS
    have hc3 : 3 ≤ (s ∩ t).card :=
      three_le_inter_of_one_lt_add hnorm hs htS hts.symm (by linarith)
    have hc3_real : (3 : ℝ) ≤ ((s ∩ t).card : ℝ) := by exact_mod_cast hc3
    exact mul_nonneg (by linarith) (le_of_lt hwt)
  have hup := sum_excess_three_le hnorm hs
  rw [hcard6] at hup
  norm_num at hup
  linarith [hnorm.mass]

/-- Every degree-`7` heavy type satisfies `w s ≤ (k + 3) / 4`. -/
theorem weight_le_of_heavy_card_seven {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {s : Finset (Fin 13)}
    (hs : s ∈ S) (hh : 1 < w s) (hc7 : s.card = 7) :
    w s ≤ (k + 3) / 4 := by
  have hnonneg : 0 ≤ ∑ t ∈ S.erase s, (((s ∩ t).card : ℝ) - 3) * w t := by
    apply sum_nonneg
    intro t ht
    rcases mem_erase.mp ht with ⟨hts, htS⟩
    have hwt : 0 < w t := hnorm.pos t htS
    have hc3 : 3 ≤ (s ∩ t).card :=
      three_le_inter_of_one_lt_add hnorm hs htS hts.symm (by linarith)
    have hc3_real : (3 : ℝ) ≤ ((s ∩ t).card : ℝ) := by exact_mod_cast hc3
    exact mul_nonneg (by linarith) (le_of_lt hwt)
  have hup := sum_excess_three_le hnorm hs
  rw [hc7] at hup
  norm_num at hup
  linarith [hnorm.mass]

/-- Two distinct degree-`7` heavy types sharing at least `4` labels satisfy `w a + w b ≤ 2 * (k + 3) / 5`. -/
lemma pair_weight_le_of_inter_ge_four {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {a b : Finset (Fin 13)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hha : 1 < w a) (hhb : 1 < w b) (hca : a.card = 7) (hcb : b.card = 7)
    (hinter : 4 ≤ (a ∩ b).card) :
    w a + w b ≤ 2 * (k + 3) / 5 := by
  have h_one : ∀ x y : Finset (Fin 13), x ∈ S → y ∈ S → x ≠ y → 1 < w x → x.card = 7 →
      4 ≤ (x ∩ y).card → 4 * w x + w y ≤ k + 3 := by
    intro x y hx hy hxy hhx hcx hxy4
    have hy_er : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have hterm : w y ≤ (((x ∩ y).card : ℝ) - 3) * w y := by
      have hc4 : (4 : ℝ) ≤ ((x ∩ y).card : ℝ) := by exact_mod_cast hxy4
      have hwy : 0 ≤ w y := le_of_lt (hnorm.pos y hy)
      nlinarith
    have hsingle : (((x ∩ y).card : ℝ) - 3) * w y ≤ ∑ t ∈ S.erase x, (((x ∩ t).card : ℝ) - 3) * w t := by
      apply single_le_sum _ hy_er
      intro t ht
      rcases mem_erase.mp ht with ⟨htx, htS⟩
      have hwt : 0 < w t := hnorm.pos t htS
      have hc3 : 3 ≤ (x ∩ t).card :=
        three_le_inter_of_one_lt_add hnorm hx htS htx.symm (by linarith)
      have hc3_r : (3 : ℝ) ≤ ((x ∩ t).card : ℝ) := by exact_mod_cast hc3
      exact mul_nonneg (by linarith) (le_of_lt hwt)
    have hup := sum_excess_three_le hnorm hx
    rw [hcx] at hup
    norm_num at hup
    linarith [hnorm.mass]
  have h1 := h_one a b ha hb hab hha hca hinter
  have h2 := h_one b a hb ha hab.symm hhb hcb (by simpa [inter_comm] using hinter)
  linarith

/-- Two distinct supports sharing `3` labels have total weight at most `(k + 1) / 2`. -/
lemma pair_weight_le_of_inter_eq_three {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {a b : Finset (Fin 13)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hinter : (a ∩ b).card = 3) :
    w a + w b ≤ (k + 1) / 2 := by
  have hsum_loads : ∑ i ∈ a ∩ b, labelLoad S w i ≤ 3 * k := by
    have h1 := sum_le_sum (fun i (_ : i ∈ a ∩ b) => hnorm.load_le i)
    rw [sum_const, hinter, nsmul_eq_mul] at h1
    norm_num at h1 ⊢
    exact h1
  have hswap : (∑ i ∈ a ∩ b, labelLoad S w i) = ∑ u ∈ S, (((a ∩ b) ∩ u).card : ℝ) * w u :=
    sum_labels_filter_eq_sum_inter (a ∩ b) S w
  have hlow : M + 2 * (w a + w b) ≤ ∑ u ∈ S, (((a ∩ b) ∩ u).card : ℝ) * w u := by
    have hsplit :
        M + 2 * (w a + w b) =
          ∑ u ∈ S, (1 + if u = a ∨ u = b then (2 : ℝ) else 0) * w u := by
      have hpair : ∑ u ∈ S, (if u = a ∨ u = b then (2 : ℝ) else 0) * w u = 2 * (w a + w b) := by
        have hflt : S.filter (fun u => u = a ∨ u = b) = {a, b} := by
          ext u; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        calc
          (∑ u ∈ S, (if u = a ∨ u = b then (2 : ℝ) else 0) * w u) =
              ∑ u ∈ S.filter (fun u => u = a ∨ u = b), 2 * w u := by
            rw [sum_filter]; congr 1; ext u; split_ifs <;> ring
          _ = ∑ u ∈ ({a, b} : Finset (Finset (Fin 13))), 2 * w u := by rw [hflt]
          _ = 2 * (w a + w b) := by rw [sum_pair hab]; ring
      rw [← hnorm.sum_eq, ← hpair, ← sum_add_distrib]
      congr 1; ext u; ring
    rw [hsplit]
    apply sum_le_sum
    intro u hu
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (hnorm.pos u hu))
    by_cases hua : u = a
    · subst hua
      have heq : (u ∩ b) ∩ u = u ∩ b := by ext x; simp [mem_inter]; tauto
      rw [heq, hinter]; norm_num
    · by_cases hub : u = b
      · subst hub
        have heq : (a ∩ u) ∩ u = a ∩ u := by ext x; simp [mem_inter]
        rw [heq, hinter]; norm_num
      · have hne : ((a ∩ b) ∩ u).Nonempty := hnorm.threeWise a ha b hb u hu
        have hc1 : (1 : ℝ) ≤ (((a ∩ b) ∩ u).card : ℝ) := by exact_mod_cast (card_pos.mpr hne)
        have hif : (1 : ℝ) + (if u = a ∨ u = b then 2 else 0) = 1 := by simp [hua, hub]
        linarith
  linarith [hnorm.mass]

/-- Any two distinct degree-`7` heavy types have total weight at most `(k + 1) / 2`. -/
theorem pair_weight_le_of_card_seven {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {a b : Finset (Fin 13)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hha : 1 < w a) (hhb : 1 < w b) (hca : a.card = 7) (hcb : b.card = 7) :
    w a + w b ≤ (k + 1) / 2 := by
  have hc3 : 3 ≤ (a ∩ b).card := three_le_inter_of_one_lt_add hnorm ha hb hab (by linarith)
  by_cases hc4 : 4 ≤ (a ∩ b).card
  · have h := pair_weight_le_of_inter_ge_four hnorm ha hb hab hha hhb hca hcb hc4
    linarith [hnorm.lower]
  · have heq3 : (a ∩ b).card = 3 := by omega
    exact pair_weight_le_of_inter_eq_three hnorm ha hb hab heq3

/-- Ordered-pair double count on a `5`-element family of subsets of `Fin 13` with pairwise
intersection `3`. -/
lemma five_sets_ordered_pairs_sum {T : Finset (Finset (Fin 13))}
    (hT_card : T.card = 5)
    (h_pair_eq3 : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card = 3) :
    ∑ i : Fin 13, (T.filter (i ∈ ·)).card * ((T.filter (i ∈ ·)).card - 1) = 60 := by
  let OP : Finset (Finset (Fin 13) × Finset (Fin 13)) := (T ×ˢ T).filter (fun p => p.1 ≠ p.2)
  have hcard_offdiag : ∀ U : Finset (Finset (Fin 13)),
      ((U ×ˢ U).filter (fun p => p.1 ≠ p.2)).card = U.card * (U.card - 1) := by
    intro U
    let D_U := U.image (fun x => (x, x))
    have hD_card : D_U.card = U.card :=
      card_image_of_injective U (fun _ _ h => (Prod.mk.inj h).1)
    have hsub : D_U ⊆ U ×ˢ U := by
      intro p hp; rcases mem_image.mp hp with ⟨x, hx, rfl⟩; exact mem_product.mpr ⟨hx, hx⟩
    have heq : (U ×ˢ U) \ D_U = (U ×ˢ U).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨x, y⟩
      simp only [D_U, mem_sdiff, mem_product, mem_image, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hnot⟩
        exact ⟨⟨hx, hy⟩, fun hxy => hnot ⟨x, hx, rfl, hxy⟩⟩
      · rintro ⟨⟨hx, hy⟩, hne⟩
        exact ⟨⟨hx, hy⟩, fun ⟨z, _, hzx, hzy⟩ => hne (hzx.symm.trans hzy)⟩
    have hadd := card_sdiff_add_card_eq_card hsub
    rw [heq, hD_card, card_product] at hadd
    have hmul : U.card * (U.card - 1) + U.card = U.card * U.card := by
      cases U.card with
      | zero => simp
      | succ n => simp [Nat.mul_add, Nat.add_mul]
    omega
  have hOP_card : OP.card = 20 := by
    dsimp [OP]; rw [hcard_offdiag T, hT_card]
  have h_each : ∀ i : Fin 13,
      (T.filter (i ∈ ·)).card * ((T.filter (i ∈ ·)).card - 1) =
        (OP.filter (fun p => i ∈ p.1 ∧ i ∈ p.2)).card := by
    intro i
    let Ti := T.filter (i ∈ ·)
    have heq : OP.filter (fun p => i ∈ p.1 ∧ i ∈ p.2) = (Ti ×ˢ Ti).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨x, y⟩
      simp only [Ti, OP, mem_filter, mem_product]
      exact ⟨fun ⟨⟨⟨hx, hy⟩, hne⟩, hix, hiy⟩ => ⟨⟨⟨hx, hix⟩, ⟨hy, hiy⟩⟩, hne⟩,
        fun ⟨⟨⟨hx, hix⟩, ⟨hy, hiy⟩⟩, hne⟩ => ⟨⟨⟨hx, hy⟩, hne⟩, hix, hiy⟩⟩
    rw [heq]; exact (hcard_offdiag Ti).symm
  calc
    (∑ i : Fin 13, (T.filter (i ∈ ·)).card * ((T.filter (i ∈ ·)).card - 1)) =
        ∑ i : Fin 13, (OP.filter (fun p => i ∈ p.1 ∧ i ∈ p.2)).card := by
      congr 1; ext i; exact h_each i
    _ = ∑ p ∈ OP, (p.1 ∩ p.2).card := by
      calc
        (∑ i : Fin 13, (OP.filter (fun p => i ∈ p.1 ∧ i ∈ p.2)).card) =
            ∑ i : Fin 13, ∑ p ∈ OP, if i ∈ p.1 ∧ i ∈ p.2 then 1 else 0 := by
          congr 1; ext i; rw [card_filter]
        _ = ∑ p ∈ OP, ∑ i : Fin 13, if i ∈ p.1 ∧ i ∈ p.2 then 1 else 0 := sum_comm
        _ = ∑ p ∈ OP, (p.1 ∩ p.2).card := by
          congr 1; ext p; rw [← card_filter]; congr 1; ext i; simp [mem_inter]
    _ = ∑ _p ∈ OP, 3 := by
      apply sum_congr rfl
      intro p hp
      rcases mem_filter.mp hp with ⟨hprod, hne⟩
      rcases mem_product.mp hprod with ⟨h1, h2⟩
      exact h_pair_eq3 p.1 h1 p.2 h2 hne
    _ = 60 := by rw [sum_const, hOP_card]; rfl

/-- Combinatorial contradiction for five `7`-subsets of `Fin 13` that are three-wise intersecting,
have all pairwise intersections equal to `3`, and never put `4` sets on one label (`33 < 35`). -/
lemma five_deg7_incidence_contradiction {T : Finset (Finset (Fin 13))}
    (hT_card : T.card = 5)
    (hT_3wise : IsThreeWiseIntersecting T)
    (hT_deg7 : ∀ s ∈ T, s.card = 7)
    (h_pair_eq3 : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card = 3)
    (h_no_four : ∀ i : Fin 13, (T.filter (i ∈ ·)).card ≤ 3) : False := by
  let deg : Fin 13 → ℕ := fun i => (T.filter (i ∈ ·)).card
  have h_sum_deg : ∑ i : Fin 13, deg i = 35 := by
    have hswap : (∑ i : Fin 13, deg i) = ∑ s ∈ T, s.card := by
      dsimp [deg]
      calc
        (∑ i : Fin 13, (T.filter (i ∈ ·)).card) =
            ∑ i : Fin 13, ∑ s ∈ T, if i ∈ s then 1 else 0 := by
          congr 1; ext i; rw [card_filter]
        _ = ∑ s ∈ T, ∑ i : Fin 13, if i ∈ s then 1 else 0 := sum_comm
        _ = ∑ s ∈ T, s.card := by
          congr 1; ext s; rw [← card_filter]; congr 1; ext i; simp
    rw [hswap]
    have h7 : ∑ s ∈ T, s.card = ∑ _s ∈ T, 7 := sum_congr rfl (fun s hs => hT_deg7 s hs)
    rw [h7, sum_const, hT_card]; rfl
  have h_sum_pairs : ∑ i : Fin 13, deg i * (deg i - 1) = 60 :=
    five_sets_ordered_pairs_sum hT_card h_pair_eq3
  let Tr : Finset (Finset (Finset (Fin 13))) := T.powersetCard 3
  have hTr_card : Tr.card = 10 := by rw [card_powersetCard, hT_card]; rfl
  let B3 : Finset (Fin 13) := univ.filter (fun i : Fin 13 => deg i = 3)
  have h_inj_img : Tr ⊆ B3.image (fun i => T.filter (i ∈ ·)) := by
    intro U hU
    rcases mem_powersetCard.mp hU with ⟨hUT, hU3⟩
    rcases card_eq_three.mp hU3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    rcases hT_3wise a (hUT (by simp)) b (hUT (by simp)) c (hUT (by simp)) with ⟨i, hi⟩
    have hia : i ∈ a := (mem_inter.mp (mem_inter.mp hi).1).1
    have hib : i ∈ b := (mem_inter.mp (mem_inter.mp hi).1).2
    have hic : i ∈ c := (mem_inter.mp hi).2
    have hsub : ({a, b, c} : Finset _) ⊆ T.filter (i ∈ ·) := by
      intro x hx
      have hxT := hUT hx
      rw [mem_insert, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hxT, hia⟩
      · exact mem_filter.mpr ⟨hxT, hib⟩
      · exact mem_filter.mpr ⟨hxT, hic⟩
    have hle3 : (T.filter (i ∈ ·)).card ≤ 3 := h_no_four i
    have h3eq : ({a, b, c} : Finset _).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    have heq : T.filter (i ∈ ·) = {a, b, c} :=
      (eq_of_subset_of_card_le hsub (by omega)).symm
    have hiB3 : i ∈ B3 := by
      simp only [B3, mem_filter, mem_univ, true_and, deg]
      rw [heq, h3eq]
    exact mem_image.mpr ⟨i, hiB3, heq⟩
  have hB3_ge10 : 10 ≤ B3.card := by
    have h1 := card_le_card h_inj_img
    rw [hTr_card] at h1
    exact h1.trans card_image_le
  have hB3_le13 : B3.card ≤ 13 := (card_le_univ B3).trans (by simp)
  have h_split_pairs :
      (∑ i ∈ B3, deg i * (deg i - 1)) + (∑ i ∈ univ \ B3, deg i * (deg i - 1)) = 60 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ B3), h_sum_pairs]
  have hB3_pairs : 6 * B3.card = ∑ i ∈ B3, deg i * (deg i - 1) := by
    have h6 : ∑ i ∈ B3, deg i * (deg i - 1) = ∑ _i ∈ B3, 6 := by
      apply sum_congr rfl
      intro i hi
      have hd3 : deg i = 3 := (mem_filter.mp hi).2
      rw [hd3]
    rw [h6, sum_const, smul_eq_mul, mul_comm]
  have hB3_eq10 : B3.card = 10 := by omega
  have hrest_pairs_zero : ∑ i ∈ univ \ B3, deg i * (deg i - 1) = 0 := by omega
  have hrest_deg_le1 : ∀ i ∈ univ \ B3, deg i ≤ 1 := by
    intro i hi
    have hzero : deg i * (deg i - 1) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest_pairs_zero i hi
    rcases Nat.mul_eq_zero.mp hzero with h0 | h1 <;> omega
  have h_split_deg : (∑ i ∈ B3, deg i) + (∑ i ∈ univ \ B3, deg i) = 35 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ B3), h_sum_deg]
  have hB3_deg : ∑ i ∈ B3, deg i = 30 := by
    have h3 : ∑ i ∈ B3, deg i = ∑ _i ∈ B3, 3 :=
      sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
    rw [h3, sum_const, hB3_eq10]; rfl
  have hrest_card : (univ \ B3).card = 3 := by
    have hadd := card_sdiff_add_card_eq_card (subset_univ B3)
    rw [hB3_eq10] at hadd
    simpa using hadd
  have hrest_deg_le3 : ∑ i ∈ univ \ B3, deg i ≤ 3 := by
    have h1 := sum_le_sum hrest_deg_le1
    rw [sum_const, hrest_card] at h1
    exact h1
  omega

/-- Any three distinct degree-`7` heavy types have total weight at most `3 * (k + 1) / 4`. -/
lemma three_heavy_weight_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {Q : Finset (Finset (Fin 13))}
    (hQS : Q ⊆ S) (hQ3 : Q.card = 3)
    (hQ_heavy : ∀ s ∈ Q, 1 < w s) (hQ_deg7 : ∀ s ∈ Q, s.card = 7) :
    ∑ s ∈ Q, w s ≤ 3 * (k + 1) / 4 := by
  rcases card_eq_three.mp hQ3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hxQ : x ∈ ({x, y, z} : Finset _) := by simp
  have hyQ : y ∈ ({x, y, z} : Finset _) := by simp
  have hzQ : z ∈ ({x, y, z} : Finset _) := by simp
  have h1 := pair_weight_le_of_card_seven hnorm (hQS hxQ) (hQS hyQ) hxy
    (hQ_heavy x hxQ) (hQ_heavy y hyQ) (hQ_deg7 x hxQ) (hQ_deg7 y hyQ)
  have h2 := pair_weight_le_of_card_seven hnorm (hQS hxQ) (hQS hzQ) hxz
    (hQ_heavy x hxQ) (hQ_heavy z hzQ) (hQ_deg7 x hxQ) (hQ_deg7 z hzQ)
  have h3 := pair_weight_le_of_card_seven hnorm (hQS hyQ) (hQS hzQ) hyz
    (hQ_heavy y hyQ) (hQ_heavy z hzQ) (hQ_deg7 y hyQ) (hQ_deg7 z hzQ)
  rw [sum_insert (by simp [hxy, hxz]), sum_pair hyz]
  linarith

/-- Any four distinct degree-`7` heavy types have total weight at most `k + 1`. -/
lemma four_heavy_weight_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {Q : Finset (Finset (Fin 13))}
    (hQS : Q ⊆ S) (hQ4 : Q.card = 4)
    (hQ_heavy : ∀ s ∈ Q, 1 < w s) (hQ_deg7 : ∀ s ∈ Q, s.card = 7) :
    ∑ s ∈ Q, w s ≤ k + 1 := by
  rcases card_eq_four.mp hQ4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  have haQ : a ∈ ({a, b, c, d} : Finset _) := by simp
  have hbQ : b ∈ ({a, b, c, d} : Finset _) := by simp
  have hcQ : c ∈ ({a, b, c, d} : Finset _) := by simp
  have hdQ : d ∈ ({a, b, c, d} : Finset _) := by simp
  have h1 := pair_weight_le_of_card_seven hnorm (hQS haQ) (hQS hbQ) hab
    (hQ_heavy a haQ) (hQ_heavy b hbQ) (hQ_deg7 a haQ) (hQ_deg7 b hbQ)
  have h2 := pair_weight_le_of_card_seven hnorm (hQS hcQ) (hQS hdQ) hcd
    (hQ_heavy c hcQ) (hQ_heavy d hdQ) (hQ_deg7 c hcQ) (hQ_deg7 d hdQ)
  rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]
  linarith

/-- **Five-Heavy Bound**: Any five distinct degree-`7` heavy types have total weight at most `(23 * k + 39) / 20`. -/
theorem five_heavy_weight_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) {T : Finset (Finset (Fin 13))}
    (hTS : T ⊆ S) (hT_card : T.card = 5)
    (hT_heavy : ∀ s ∈ T, 1 < w s) (hT_deg7 : ∀ s ∈ T, s.card = 7) :
    ∑ s ∈ T, w s ≤ (23 * k + 39) / 20 := by
  have hk := hnorm.lower
  have hk' := hnorm.upper
  by_contra hgt
  have hB : (23 * k + 39) / 20 < ∑ s ∈ T, w s := lt_of_not_ge hgt
  have h_pair_eq3 : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card = 3 := by
    intro a ha b hb hab
    have hsub : ({a, b} : Finset _) ⊆ T := by
      intro u hu; rw [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
    have hrem_card : (T \ {a, b}).card = 3 := by
      have hadd := card_sdiff_add_card_eq_card hsub
      rw [card_pair hab, hT_card] at hadd; omega
    have hrem_le := three_heavy_weight_le hnorm (sdiff_subset.trans hTS) hrem_card
      (fun s hs => hT_heavy s (sdiff_subset hs)) (fun s hs => hT_deg7 s (sdiff_subset hs))
    have hsplit : ∑ s ∈ T, w s = (w a + w b) + ∑ s ∈ T \ {a, b}, w s := by
      rw [← sum_pair hab, ← sum_union disjoint_sdiff, union_sdiff_of_subset hsub]
    have hab_gt : 2 * (k + 3) / 5 < w a + w b := by linarith
    have hc3 : 3 ≤ (a ∩ b).card :=
      three_le_inter_of_one_lt_add hnorm (hTS ha) (hTS hb) hab
        (by linarith [hT_heavy a ha, hT_heavy b hb])
    by_contra hne3
    have hc4 : 4 ≤ (a ∩ b).card := by omega
    have hle := pair_weight_le_of_inter_ge_four hnorm (hTS ha) (hTS hb) hab
      (hT_heavy a ha) (hT_heavy b hb) (hT_deg7 a ha) (hT_deg7 b hb) hc4
    linarith
  have h_no_four : ∀ i : Fin 13, (T.filter (i ∈ ·)).card ≤ 3 := by
    intro i
    by_contra hgt3
    have hge4 : 4 ≤ (T.filter (i ∈ ·)).card := by omega
    have hneT : T.Nonempty := card_pos.mp (by omega)
    rcases exists_max_image T w hneT with ⟨s_max, hs_max, hmax⟩
    have hmax_bound : ∑ s ∈ T, w s ≤ w s_max + 4 * ((k + 1) / 2 - w s_max) := by
      have hsplit := (sum_erase_add T w hs_max).symm
      rw [hsplit]
      have her_card : (T.erase s_max).card = 4 := by rw [card_erase_of_mem hs_max, hT_card]
      have hle_each : ∀ x ∈ T.erase s_max, w x ≤ (k + 1) / 2 - w s_max := by
        intro x hx
        rcases mem_erase.mp hx with ⟨hxs, hxT⟩
        have hp := pair_weight_le_of_card_seven hnorm (hTS hs_max) (hTS hxT) hxs.symm
          (hT_heavy s_max hs_max) (hT_heavy x hxT) (hT_deg7 s_max hs_max) (hT_deg7 x hxT)
        linarith
      have hsum4 : ∑ x ∈ T.erase s_max, w x ≤ 4 * ((k + 1) / 2 - w s_max) := by
        have h1 := sum_le_sum hle_each
        rw [sum_const, her_card, nsmul_eq_mul] at h1
        exact h1
      linarith
    rcases exists_subset_card_eq hge4 with ⟨Q, hQ_sub, hQ4⟩
    have hQT : Q ⊆ T := hQ_sub.trans (filter_subset _ _)
    have hcomp_le1 : (T \ Q).card = 1 := by
      have hadd := card_sdiff_add_card_eq_card hQT
      rw [hQ4, hT_card] at hadd; omega
    rcases card_eq_one.mp hcomp_le1 with ⟨u, hu_eq⟩
    have huT : u ∈ T := by
      have : u ∈ T \ Q := by rw [hu_eq]; simp
      exact (mem_sdiff.mp this).1
    have hwu_le : w u ≤ w s_max := hmax u huT
    have hQ_sum : ∑ s ∈ T, w s - w u = ∑ s ∈ Q, w s := by
      have hunion : Q ∪ (T \ Q) = T := union_sdiff_of_subset hQT
      have h1 : ∑ s ∈ Q, w s + ∑ s ∈ T \ Q, w s = ∑ s ∈ T, w s := by
        rw [← sum_union disjoint_sdiff, hunion]
      rw [hu_eq, sum_singleton] at h1
      linarith
    have hQ_le_load : ∑ s ∈ Q, w s ≤ k := by
      have hQ_flt : Q ⊆ S.filter (i ∈ ·) := by
        intro x hx
        have hxf := hQ_sub hx
        exact mem_filter.mpr ⟨hTS (mem_filter.mp hxf).1, (mem_filter.mp hxf).2⟩
      have h1 : ∑ s ∈ Q, w s ≤ labelLoad S w i :=
        sum_le_sum_of_subset_of_nonneg hQ_flt
          (fun x hx _ => le_of_lt (hnorm.pos x (mem_filter.mp hx).1))
      exact h1.trans (hnorm.load_le i)
    linarith
  exact five_deg7_incidence_contradiction hT_card (subset_threeWise hTS hnorm.threeWise)
    hT_deg7 h_pair_eq3 h_no_four

/-- Total weighted degree identity: `∑ s ∈ S, s.card * w s ≤ 13 * k`. -/
lemma sum_card_mul_weight_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) :
    (∑ s ∈ S, (s.card : ℝ) * w s) ≤ 13 * k := by
  have h1 : (∑ i : Fin 13, labelLoad S w i) ≤ ∑ _i : Fin 13, (k : ℝ) :=
    sum_le_sum (fun i _ => hnorm.load_le i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hswap : (∑ i : Fin 13, labelLoad S w i) = ∑ s ∈ S, (s.card : ℝ) * w s := by
    have h := sum_labels_filter_eq_sum_inter (univ : Finset (Fin 13)) S w
    simpa [labelLoad] using h
  rw [← hswap]
  simpa using h1

/-- Structure packaging the exact counts, degrees, and weight margins forced on the light and heavy
subfamilies `L = S.filter (w · ≤ 1)` and `Hset = S.filter (1 < w ·)`. -/
structure ForcedSixHeavySplit (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) : Prop where
  card_H : (S.filter fun s => 1 < w s).card = 6
  deg_H : ∀ s ∈ S.filter (fun s => 1 < w s), s.card = 7
  min_weight_H : ∀ s ∈ S.filter (fun s => 1 < w s), 61 / 40 ≤ w s
  card_L : (S.filter fun s => w s ≤ 1).card = 7
  deg_L : ∀ l ∈ S.filter (fun s => w s ≤ 1), l.card = 6
  deficit_eq : (∑ l ∈ S.filter (fun s => w s ≤ 1), (1 - w l)) =
    (∑ h ∈ S.filter (fun s => 1 < w s), w h) - 19
  deficit_le_half : (∑ l ∈ S.filter (fun s => w s ≤ 1), (1 - w l)) ≤ 1 / 2


/-- Sharper form keeping track of the actual light deficit and its contribution
to the minimum heavy weight. -/
structure MassSplit (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ)
    (M k : ℝ) : Prop where
  card_H : (S.filter fun s => 1 < w s).card = 6
  deg_H : ∀ s ∈ S.filter (fun s => 1 < w s), s.card = 7
  min_weight_H : ∀ s ∈ S.filter (fun s => 1 < w s),
    (∑ h ∈ S.filter (fun s => 1 < w s), w h) - (23 * k + 39) / 20 ≤ w s
  card_L : (S.filter fun s => w s ≤ 1).card = 7
  deg_L : ∀ l ∈ S.filter (fun s => w s ≤ 1), l.card = 6
  deficit_eq : (∑ l ∈ S.filter (fun s => w s ≤ 1), (1 - w l)) =
    (∑ h ∈ S.filter (fun s => 1 < w s), w h) - (M - 7)
  deficit_le : (∑ l ∈ S.filter (fun s => w s ≤ 1), (1 - w l)) ≤ 13 * k + 7 - 7 * M

/-- The same seven light and six heavy degrees are forced until
the light deficit budget reaches one. -/
lemma force_mass_split {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) (hS_le13 : S.card ≤ 13) (hgap : 13 * k + 6 < 7 * M)
    (hlo : 13 ≤ k) :
    MassSplit S w M k := by
  have hhi := hnorm.upper
  have hm := hnorm.mass
  let Hset : Finset (Finset (Fin 13)) := S.filter fun s => 1 < w s
  let L : Finset (Finset (Fin 13)) := S.filter fun s => w s ≤ 1
  have hdisj_HL : Disjoint Hset L :=
    disjoint_filter.mpr (fun _ _ h1 h2 => not_le.mpr h1 h2)
  have hunion_HL : Hset ∪ L = S := by
    ext s; simp only [Hset, L, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hs => (lt_or_ge 1 (w s)).imp (⟨hs, ·⟩) (⟨hs, ·⟩)⟩
  have hcard_HL : Hset.card + L.card = S.card := by
    rw [← card_union_of_disjoint hdisj_HL, hunion_HL]
  let H : ℝ := ∑ s ∈ Hset, w s
  have hsum_HL : H + ∑ s ∈ L, w s = M := by
    dsimp [H]; rw [← sum_union hdisj_HL, hunion_HL, hnorm.sum_eq]
  have hL_sum_le_card : ∑ s ∈ L, w s ≤ (L.card : ℝ) := by
    have h1 := sum_le_sum (fun s (hs : s ∈ L) => (mem_filter.mp hs).2)
    simpa [sum_const, nsmul_eq_mul] using h1
  have hH_lower : M - 13 + (Hset.card : ℝ) ≤ H := by
    have hc : (Hset.card : ℝ) + (L.card : ℝ) ≤ 13 := by exact_mod_cast (hcard_HL.trans_le hS_le13)
    linarith
  let EL : ℝ := ∑ s ∈ L, ((s.card : ℝ) - 6) * w s
  let EH : ℝ := ∑ s ∈ Hset, ((s.card : ℝ) - 7) * w s
  have hEL_nn : 0 ≤ EL := by
    apply sum_nonneg; intro s hs
    have hc6 : (6 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast (six_le_card_of_mem hnorm (mem_filter.mp hs).1)
    exact mul_nonneg (by linarith) (le_of_lt (hnorm.pos s (mem_filter.mp hs).1))
  have hEH_nn : 0 ≤ EH := by
    apply sum_nonneg; intro s hs
    have hc7 : (7 : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast (seven_le_card_of_heavy hnorm (mem_filter.mp hs).1 (mem_filter.mp hs).2)
    exact mul_nonneg (by linarith) (le_of_lt (hnorm.pos s (mem_filter.mp hs).1))
  have hE_budget : EL + EH ≤ 13 * k - 6 * M - H := by
    have hdeg := sum_card_mul_weight_le hnorm
    have h1 : (∑ s ∈ S, (s.card : ℝ) * w s) =
        (∑ s ∈ Hset, (s.card : ℝ) * w s) + (∑ s ∈ L, (s.card : ℝ) * w s) := by
      conv_lhs => rw [← hunion_HL]
      exact sum_union hdisj_HL
    have h2 : (∑ s ∈ Hset, (s.card : ℝ) * w s) = 7 * H + EH := by
      dsimp [H, EH]; rw [mul_sum, ← sum_add_distrib]; congr 1; ext s; ring
    have h3 : (∑ s ∈ L, (s.card : ℝ) * w s) = 6 * (∑ s ∈ L, w s) + EL := by
      dsimp [EL]; rw [mul_sum, ← sum_add_distrib]; congr 1; ext s; ring
    linarith
  have hh_le6 : Hset.card ≤ 6 := by
    have hn : (Hset.card : ℝ) < 7 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hn)
  let H7 : Finset (Finset (Fin 13)) := Hset.filter fun s => s.card = 7
  let H8 : Finset (Finset (Fin 13)) := Hset.filter fun s => 8 ≤ s.card
  have hdisj_78 : Disjoint H7 H8 := disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hunion_78 : H7 ∪ H8 = Hset := by
    ext s; simp only [H7, H8, mem_union, mem_filter]
    constructor
    · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
    · intro hs
      have hc7 := seven_le_card_of_heavy hnorm (mem_filter.mp hs).1 (mem_filter.mp hs).2
      by_cases h7 : s.card = 7
      · exact Or.inl ⟨hs, h7⟩
      · exact Or.inr ⟨hs, by omega⟩
  have hcard_78 : H7.card + H8.card = Hset.card := by
    rw [← card_union_of_disjoint hdisj_78, hunion_78]
  have hH_78 : (∑ s ∈ H7, w s) + (∑ s ∈ H8, w s) = H := by
    dsimp [H]; rw [← sum_union hdisj_78, hunion_78]
  have hH8_le_EH : ∑ s ∈ H8, w s ≤ EH := by
    have hsub : H8 ⊆ Hset := filter_subset _ _
    have h1 : ∑ s ∈ H8, w s ≤ ∑ s ∈ H8, ((s.card : ℝ) - 7) * w s := by
      apply sum_le_sum; intro s hs
      have hc8 : (8 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast (mem_filter.mp hs).2
      have hws : 0 ≤ w s := le_of_lt (hnorm.pos s (mem_filter.mp (hsub hs)).1)
      nlinarith
    have h2 : ∑ s ∈ H8, ((s.card : ℝ) - 7) * w s ≤ EH := by
      dsimp [EH]; apply sum_le_sum_of_subset_of_nonneg hsub
      intro s hs _
      have hc7 : (7 : ℝ) ≤ (s.card : ℝ) := by
        exact_mod_cast (seven_le_card_of_heavy hnorm (mem_filter.mp hs).1 (mem_filter.mp hs).2)
      exact mul_nonneg (by linarith) (le_of_lt (hnorm.pos s (mem_filter.mp hs).1))
    exact h1.trans h2
  have hH7_trivial_bound : ∑ s ∈ H7, w s ≤ (H7.card : ℝ) * (33 / 8) := by
    have h1 : ∑ s ∈ H7, w s ≤ ∑ _s ∈ H7, (33 / 8 : ℝ) := by
      apply sum_le_sum; intro s hs
      rcases mem_filter.mp hs with ⟨hsH, hc7⟩
      linarith [weight_le_of_heavy_card_seven hnorm (mem_filter.mp hsH).1 (mem_filter.mp hsH).2 hc7]
    simpa [sum_const, nsmul_eq_mul] using h1
  have hh_eq6 : Hset.card = 6 := by
    by_contra hne6
    have hh_le5 : Hset.card ≤ 5 := by omega
    by_cases hh_le4 : Hset.card ≤ 4
    · by_cases hH8_emp : H8.card = 0
      · have h7eq : H7.card = Hset.card := by omega
        have hH8_sum0 : ∑ s ∈ H8, w s = 0 := by rw [card_eq_zero.mp hH8_emp, sum_empty]
        by_cases h4 : Hset.card = 4
        · have hb := four_heavy_weight_le hnorm (Q := H7) ((filter_subset _ _).trans (filter_subset _ _))
            (by rw [h7eq, h4])
            (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).2)
            (fun s hs => (mem_filter.mp hs).2)
          rw [h4] at hH_lower
          norm_num at hH_lower
          linarith
        · have hhc : (Hset.card : ℝ) ≤ 3 := by exact_mod_cast (show Hset.card ≤ 3 by omega)
          rw [h7eq] at hH7_trivial_bound
          linarith
      · have h7r : (H7.card : ℝ) ≤ (Hset.card : ℝ) - 1 := by
          have : (H7.card : ℝ) + 1 ≤ (Hset.card : ℝ) := by
            have : H7.card + 1 ≤ Hset.card := by omega
            exact_mod_cast this
          linarith
        have hhc : (Hset.card : ℝ) ≤ 4 := by exact_mod_cast hh_le4
        have hH7_b : ∑ s ∈ H7, w s ≤ ((Hset.card : ℝ) - 1) * (33 / 8) :=
          hH7_trivial_bound.trans (mul_le_mul_of_nonneg_right h7r (by norm_num))
        linarith
    · have hh5 : Hset.card = 5 := by omega
      have hH_ge : M - 8 ≤ H := by rw [hh5] at hH_lower; norm_num at hH_lower; linarith
      by_cases hH8_emp : H8.card = 0
      · have hH7_eq : H7 = Hset := by rw [← hunion_78, card_eq_zero.mp hH8_emp, union_empty]
        have h5 := five_heavy_weight_le hnorm (T := H7)
          ((filter_subset _ _).trans (filter_subset _ _))
          (by rw [hH7_eq, hh5])
          (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).2)
          (fun s hs => (mem_filter.mp hs).2)
        rw [hH7_eq] at h5
        dsimp [H] at hH_ge
        linarith
      · have h7le4 : H7.card ≤ 4 := by omega
        have hH7_le : ∑ s ∈ H7, w s ≤ 29 / 2 := by
          by_cases h7eq4 : H7.card = 4
          · have h4 := four_heavy_weight_le hnorm (Q := H7) ((filter_subset _ _).trans (filter_subset _ _)) h7eq4
              (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).2)
              (fun s hs => (mem_filter.mp hs).2)
            linarith
          · have h7le3 : (H7.card : ℝ) ≤ 3 := by
              have : H7.card ≤ 3 := by omega
              exact_mod_cast this
            linarith [mul_le_mul_of_nonneg_right h7le3 (by norm_num : (0 : ℝ) ≤ 33 / 8)]
        linarith
  have hH_min : M - 7 ≤ H := by rw [hh_eq6] at hH_lower; norm_num at hH_lower; linarith
  have hE_lt : EL + EH < 1 := by linarith
  have hH_deg7 : ∀ s ∈ Hset, s.card = 7 := by
    intro s hs
    have hc7 := seven_le_card_of_heavy hnorm (mem_filter.mp hs).1 (mem_filter.mp hs).2
    by_contra hne7
    have hc8 : (8 : ℝ) ≤ (s.card : ℝ) := by
      have : 8 ≤ s.card := by omega
      exact_mod_cast this
    have hws_gt1 : 1 < w s := (mem_filter.mp hs).2
    have hsingle : ((s.card : ℝ) - 7) * w s ≤ EH := by
      dsimp [EH]; apply single_le_sum _ hs; intro t ht
      have h7t : (7 : ℝ) ≤ (t.card : ℝ) := by
        exact_mod_cast (seven_le_card_of_heavy hnorm (mem_filter.mp ht).1 (mem_filter.mp ht).2)
      exact mul_nonneg (by linarith) (le_of_lt (hnorm.pos t (mem_filter.mp ht).1))
    nlinarith
  have hH_min_weight : ∀ s ∈ Hset, H - (23 * k + 39) / 20 ≤ w s := by
    intro s hs
    have her_card : (Hset.erase s).card = 5 := by rw [card_erase_of_mem hs, hh_eq6]
    have h5 := five_heavy_weight_le hnorm ((erase_subset _ _).trans (filter_subset _ _)) her_card
      (fun t ht => (mem_filter.mp (mem_erase.mp ht).2).2)
      (fun t ht => hH_deg7 t (mem_erase.mp ht).2)
    have hsplit : w s + ∑ t ∈ Hset.erase s, w t = H := add_sum_erase Hset w hs
    linarith
  have hL_card7 : L.card = 7 := by
    have hle7 : L.card ≤ 7 := by omega
    have hgt6r : (6 : ℝ) < (L.card : ℝ) := by linarith
    have hgt6n : 6 < L.card := by exact_mod_cast hgt6r
    omega
  let D : ℝ := ∑ l ∈ L, (1 - w l)
  have hD_eq : D = H - (M - 7) := by
    dsimp [D]; rw [sum_sub_distrib, sum_const, hL_card7]; norm_num; linarith
  have hD_le : D ≤ 13 * k + 7 - 7 * M := by linarith
  have hEL_le : EL < 1 - D := by linarith
  have hδ_le_D : ∀ l ∈ L, 1 - w l ≤ D :=
    fun l hl => single_le_sum (fun u hu => sub_nonneg.mpr (mem_filter.mp hu).2) hl
  have hL_deg6 : ∀ l ∈ L, l.card = 6 := by
    intro l hl
    have hc6 := six_le_card_of_mem hnorm (mem_filter.mp hl).1
    by_contra hne6
    have hc7 : (7 : ℝ) ≤ (l.card : ℝ) := by
      have : 7 ≤ l.card := by omega
      exact_mod_cast this
    have hwl_pos : 0 < w l := hnorm.pos l (mem_filter.mp hl).1
    have hsingle : ((l.card : ℝ) - 6) * w l ≤ EL := by
      dsimp [EL]; apply single_le_sum _ hl; intro u hu
      have hc6u : (6 : ℝ) ≤ (u.card : ℝ) := by
        exact_mod_cast (six_le_card_of_mem hnorm (mem_filter.mp hu).1)
      exact mul_nonneg (by linarith) (le_of_lt (hnorm.pos u (mem_filter.mp hu).1))
    have hwl_le_EL : w l ≤ EL := by nlinarith
    have hδ := hδ_le_D l hl
    linarith
  exact ⟨hh_eq6, hH_deg7, hH_min_weight, hL_card7, hL_deg6, hD_eq, hD_le⟩

/-- Specialization to the original threshold. -/
lemma forced_six_heavy_split {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : NormalizedWeighting S w) (hS_le13 : S.card ≤ 13) :
    ForcedSixHeavySplit S w := by
  have h := force_mass_split hnorm hS_le13 (by norm_num) (by norm_num)
  refine ⟨h.card_H, h.deg_H, ?_, h.card_L, h.deg_L, ?_, ?_⟩
  · intro s hs
    have hn : 0 ≤ ∑ l ∈ S.filter (fun s => w s ≤ 1), (1 - w l) :=
      sum_nonneg (fun _ hl => sub_nonneg.mpr (mem_filter.mp hl).2)
    linarith [h.min_weight_H s hs, h.deficit_eq]
  · linarith [h.deficit_eq]
  · linarith [h.deficit_le]

/-- Intersection pattern on `L` and `Hset` given `ForcedSixHeavySplit S w`. -/
lemma forced_intersection_pattern {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : NormalizedWeighting S w) (hsplit : ForcedSixHeavySplit S w) :
    let Hset := S.filter fun s => 1 < w s
    let L := S.filter fun s => w s ≤ 1
    (∀ l ∈ L, ∀ h ∈ Hset, (l ∩ h).card = 3) ∧
    (∃ l₀ ∈ L, ∃ l₁ ∈ L, l₀ ≠ l₁ ∧
      ((l₀ ∩ l₁).card = 3 ∨ (l₀ ∩ l₁).card = 4) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ({a, b} : Finset (Finset (Fin 13))) ≠ {l₀, l₁} → (a ∩ b).card = 3) := by
  let Hset : Finset (Finset (Fin 13)) := S.filter fun s => 1 < w s
  let L : Finset (Finset (Fin 13)) := S.filter fun s => w s ≤ 1
  let D : ℝ := ∑ l ∈ L, (1 - w l)
  have hD_le_half : D ≤ 1 / 2 := hsplit.deficit_le_half
  have hδ_le_D : ∀ l ∈ L, 1 - w l ≤ D :=
    fun l hl => single_le_sum (fun u hu => sub_nonneg.mpr (mem_filter.mp hu).2) hl
  have hL_pair_sum_gt1 : ∀ l ∈ L, ∀ t ∈ S, l ≠ t → 1 < w l + w t := by
    intro l hl t htS hlt
    by_cases htH : 1 < w t
    · have hwl : 0 < w l := hnorm.pos l (mem_filter.mp hl).1
      linarith
    · have htL : t ∈ L := mem_filter.mpr ⟨htS, le_of_not_gt htH⟩
      have hpair_sub : ({l, t} : Finset _) ⊆ L := by
        intro u hu; rw [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      have hpair_D : (1 - w l) + (1 - w t) ≤ D := by
        dsimp [D]
        have hp := sum_pair (f := fun u => 1 - w u) hlt
        rw [← hp]
        exact sum_le_sum_of_subset_of_nonneg hpair_sub
          (fun u hu _ => sub_nonneg.mpr (mem_filter.mp hu).2)
      linarith
  have hL_inter_ge3 : ∀ l ∈ L, ∀ t ∈ S, l ≠ t → 3 ≤ (l ∩ t).card :=
    fun l hl t htS hlt =>
      three_le_inter_of_one_lt_add hnorm (mem_filter.mp hl).1 htS hlt (hL_pair_sum_gt1 l hl t htS hlt)
  have hL_excess : ∀ l ∈ L,
      (∑ t ∈ S.erase l, (((l ∩ t).card : ℝ) - 3) * w t) ≤ 3 * (1 - w l) := by
    intro l hl
    have hup := sum_excess_three_le hnorm (mem_filter.mp hl).1
    rw [hsplit.deg_L l hl] at hup
    linarith
  have hL_excess_term_nn : ∀ l ∈ L, ∀ t ∈ S.erase l, 0 ≤ (((l ∩ t).card : ℝ) - 3) * w t := by
    intro l hl t ht
    rcases mem_erase.mp ht with ⟨htl, htS⟩
    have hc3 : (3 : ℝ) ≤ ((l ∩ t).card : ℝ) := by
      exact_mod_cast (hL_inter_ge3 l hl t htS htl.symm)
    exact mul_nonneg (by linarith) (le_of_lt (hnorm.pos t htS))
  have hLH_inter3 : ∀ l ∈ L, ∀ h ∈ Hset, (l ∩ h).card = 3 := by
    intro l hl h hh
    have hlh_ne : l ≠ h := by
      intro heq; subst heq
      exact not_le.mpr (mem_filter.mp hh).2 (mem_filter.mp hl).2
    have hc3 : 3 ≤ (l ∩ h).card := hL_inter_ge3 l hl h (mem_filter.mp hh).1 hlh_ne
    by_contra hne3
    have hc4 : (4 : ℝ) ≤ ((l ∩ h).card : ℝ) := by
      have : 4 ≤ (l ∩ h).card := by omega
      exact_mod_cast this
    have hh_er : h ∈ S.erase l := mem_erase.mpr ⟨hlh_ne.symm, (mem_filter.mp hh).1⟩
    have hsingle : (((l ∩ h).card : ℝ) - 3) * w h ≤ 3 * (1 - w l) :=
      (single_le_sum (hL_excess_term_nn l hl) hh_er).trans (hL_excess l hl)
    have hwh : 61 / 40 ≤ w h := hsplit.min_weight_H h hh
    have hδ : 1 - w l ≤ 1 / 2 := (hδ_le_D l hl).trans hD_le_half
    nlinarith
  have hLL_ge4_deficit : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → 4 ≤ (a ∩ b).card →
      1 - w a = 1 / 4 ∧ 1 - w b = 1 / 4 ∧ (a ∩ b).card = 4 ∧
      (∀ u ∈ L, u ≠ a → u ≠ b → w u = 1) := by
    intro a ha b hb hab hc4
    have hc4r : (4 : ℝ) ≤ ((a ∩ b).card : ℝ) := by exact_mod_cast hc4
    have hb_er : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, (mem_filter.mp hb).1⟩
    have ha_er : a ∈ S.erase b := mem_erase.mpr ⟨hab, (mem_filter.mp ha).1⟩
    have h1 : (((a ∩ b).card : ℝ) - 3) * w b ≤ 3 * (1 - w a) :=
      (single_le_sum (hL_excess_term_nn a ha) hb_er).trans (hL_excess a ha)
    have h2 : (((b ∩ a).card : ℝ) - 3) * w a ≤ 3 * (1 - w b) :=
      (single_le_sum (hL_excess_term_nn b hb) ha_er).trans (hL_excess b hb)
    rw [inter_comm b a] at h2
    have hwa_pos : 0 < w a := hnorm.pos a (mem_filter.mp ha).1
    have hwb_pos : 0 < w b := hnorm.pos b (mem_filter.mp hb).1
    have h1' : w b ≤ 3 * (1 - w a) := by nlinarith
    have h2' : w a ≤ 3 * (1 - w b) := by nlinarith
    have hpair_sub : ({a, b} : Finset _) ⊆ L := by
      intro u hu; rw [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
    have hpair_D : (1 - w a) + (1 - w b) ≤ D := by
      dsimp [D]
      have hp := sum_pair (f := fun u => 1 - w u) hab
      rw [← hp]
      exact sum_le_sum_of_subset_of_nonneg hpair_sub
        (fun u hu _ => sub_nonneg.mpr (mem_filter.mp hu).2)
    have hda : 1 - w a = 1 / 4 := by linarith
    have hdb : 1 - w b = 1 / 4 := by linarith
    have hDeq : D = 1 / 2 := by linarith
    have hc_eq4 : (a ∩ b).card = 4 := by
      have hcr : ((a ∩ b).card : ℝ) ≤ 4 := by nlinarith
      have hcn : (a ∩ b).card ≤ 4 := by exact_mod_cast hcr
      omega
    have hrest_one : ∀ u ∈ L, u ≠ a → u ≠ b → w u = 1 := by
      intro u hu hua hub
      have hp := sum_pair (f := fun x => 1 - w x) hab
      have hsplit_D : D = ((1 - w a) + (1 - w b)) + ∑ x ∈ L \ {a, b}, (1 - w x) := by
        dsimp [D]
        rw [← hp, ← sum_union disjoint_sdiff, union_sdiff_of_subset hpair_sub]
      have hrest0 : ∑ x ∈ L \ {a, b}, (1 - w x) = 0 := by linarith
      have hu_mem : u ∈ L \ {a, b} := by simp [mem_sdiff, hu, hua, hub]
      have hu0 : 1 - w u = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun x hx => sub_nonneg.mpr (mem_filter.mp (sdiff_subset hx)).2)).mp
          hrest0 u hu_mem
      linarith
    exact ⟨hda, hdb, hc_eq4, hrest_one⟩
  refine ⟨hLH_inter3, ?_⟩
  by_cases hex : ∃ l₀ ∈ L, ∃ l₁ ∈ L, l₀ ≠ l₁ ∧ 4 ≤ (l₀ ∩ l₁).card
  · rcases hex with ⟨l₀, hl₀, l₁, hl₁, hne01, hc4⟩
    rcases hLL_ge4_deficit l₀ hl₀ l₁ hl₁ hne01 hc4 with ⟨hd0, hd1, heq4, hrest1⟩
    refine ⟨l₀, hl₀, l₁, hl₁, hne01, Or.inr heq4, ?_⟩
    intro a ha b hb hab hpair_ne
    have hc3 : 3 ≤ (a ∩ b).card := hL_inter_ge3 a ha b (mem_filter.mp hb).1 hab
    by_contra hne3
    have hab4 : 4 ≤ (a ∩ b).card := by omega
    rcases hLL_ge4_deficit a ha b hb hab hab4 with ⟨hda, hdb, _, _⟩
    have hnot_both : ¬ (a ∈ ({l₀, l₁} : Finset _) ∧ b ∈ ({l₀, l₁} : Finset _)) := by
      rintro ⟨ha01, hb01⟩
      apply hpair_ne
      apply eq_of_subset_of_card_le
      · intro u hu; rw [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      · rw [card_pair hne01, card_pair hab]
    by_cases ha01 : a ∈ ({l₀, l₁} : Finset _)
    · have hb_out : b ≠ l₀ ∧ b ≠ l₁ := by
        have : b ∉ ({l₀, l₁} : Finset _) := fun hb01 => hnot_both ⟨ha01, hb01⟩
        simpa [mem_insert, mem_singleton, not_or] using this
      have hwb1 := hrest1 b hb hb_out.1 hb_out.2
      linarith
    · have ha_out : a ≠ l₀ ∧ a ≠ l₁ := by
        simpa [mem_insert, mem_singleton, not_or] using ha01
      have hwa1 := hrest1 a ha ha_out.1 ha_out.2
      linarith
  · have h2le : 2 ≤ L.card := by
      have hLc : L.card = 7 := hsplit.card_L
      omega
    rcases exists_subset_card_eq h2le with ⟨P, hPL, hP2⟩
    rcases card_eq_two.mp hP2 with ⟨l₀, l₁, hne01, rfl⟩
    have hl₀ : l₀ ∈ L := hPL (by simp)
    have hl₁ : l₁ ∈ L := hPL (by simp)
    have hall3 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card = 3 := by
      intro a ha b hb hab
      have hc3 : 3 ≤ (a ∩ b).card := hL_inter_ge3 a ha b (mem_filter.mp hb).1 hab
      by_contra hne3
      exact hex ⟨a, ha, b, hb, hab, by omega⟩
    exact ⟨l₀, hl₀, l₁, hl₁, hne01, Or.inl (hall3 l₀ hl₀ l₁ hl₁ hne01),
      fun a ha b hb hab _ => hall3 a ha b hb hab⟩

/-- **Main Continuous Reduction**: Any `NormalizedWeighting S w` with `S.card ≤ 13` induces a
`ValidSevenSixProfile L C` on `Fin 13`. -/
theorem seven_light_six_heavy_reduction {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : NormalizedWeighting S w) (hS_le13 : S.card ≤ 13) :
    ∃ L C : Finset (Finset (Fin 13)), ValidSevenSixProfile L C := by
  have hsplit := forced_six_heavy_split hnorm hS_le13
  rcases forced_intersection_pattern hnorm hsplit with ⟨hLH_inter3, hLL_dichotomy⟩
  let Hset : Finset (Finset (Fin 13)) := S.filter fun s => 1 < w s
  let L : Finset (Finset (Fin 13)) := S.filter fun s => w s ≤ 1
  let C : Finset (Finset (Fin 13)) := Hset.image (fun h => univ \ h)
  have hcomp_inj : Set.InjOn (fun h : Finset (Fin 13) => univ \ h) (Hset : Set (Finset (Fin 13))) := by
    intro h₁ _ h₂ _ heq
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [mem_sdiff, mem_univ, true_and] at hx
    tauto
  have hC_card : C.card = 6 := by
    rw [card_image_of_injOn hcomp_inj, hsplit.card_H]
  have hC_mem_card : ∀ c ∈ C, c.card = 6 := by
    intro c hc
    rcases mem_image.mp hc with ⟨h, hh, rfl⟩
    have hadd := card_sdiff_add_card_eq_card (subset_univ h)
    rw [hsplit.deg_H h hh] at hadd
    simpa using hadd
  refine ⟨L, C, hsplit.card_L, hsplit.deg_L, hC_card, hC_mem_card,
    subset_threeWise (filter_subset _ _) hnorm.threeWise, ?_, ?_, hLL_dichotomy, ?_⟩
  · intro l₁ hl₁ l₂ hl₂ c hc
    rcases mem_image.mp hc with ⟨h, hh, rfl⟩
    have hinv : univ \ (univ \ h) = h := by ext x; simp
    rw [hinv]
    exact hnorm.threeWise l₁ (mem_filter.mp hl₁).1 l₂ (mem_filter.mp hl₂).1 h (mem_filter.mp hh).1
  · intro l hl c hc
    rcases mem_image.mp hc with ⟨h, hh, rfl⟩
    have heq : l ∩ (univ \ h) = l \ (l ∩ h) := by ext x; simp [mem_inter, mem_sdiff]
    rw [heq]
    have hadd := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := l) (s₂ := h))
    rw [hLH_inter3 l hl h hh, hsplit.deg_L l hl] at hadd
    omega
  · intro i
    dsimp only
    let a : ℕ := (L.filter (i ∈ ·)).card
    let Homit : Finset (Finset (Fin 13)) := Hset.filter (i ∉ ·)
    have hC_flt_card : (C.filter (i ∈ ·)).card = Homit.card := by
      have heq : C.filter (i ∈ ·) = Homit.image (fun h => univ \ h) := by
        ext c
        simp only [C, Homit, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨h, hh, rfl⟩, hic⟩
          exact ⟨h, ⟨hh, (mem_sdiff.mp hic).2⟩, rfl⟩
        · rintro ⟨h, ⟨hh, hnih⟩, rfl⟩
          exact ⟨⟨h, hh, rfl⟩, mem_sdiff.mpr ⟨mem_univ i, hnih⟩⟩
      rw [heq, card_image_of_injOn (hcomp_inj.mono (filter_subset _ _))]
    rw [hC_flt_card]
    change 2 + (if 2 ≤ a then 1 else 0) + (if 6 ≤ a then 1 else 0) ≤ Homit.card
    let D : ℝ := ∑ l ∈ L, (1 - w l)
    let H : ℝ := ∑ h ∈ Hset, w h
    have hD_eq : D = H - 19 := hsplit.deficit_eq
    have hL_i_mass : (a : ℝ) - D ≤ ∑ l ∈ L.filter (i ∈ ·), w l := by
      have h1 : (a : ℝ) - ∑ l ∈ L.filter (i ∈ ·), w l = ∑ l ∈ L.filter (i ∈ ·), (1 - w l) := by
        dsimp [a]
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ l ∈ L.filter (i ∈ ·), (1 - w l) ≤ D := by
        dsimp [D]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun l hl _ => sub_nonneg.mpr (mem_filter.mp hl).2)
      linarith
    have hdisj_HL : Disjoint Hset L :=
      disjoint_filter.mpr (fun _ _ h1 h2 => not_le.mpr h1 h2)
    have hunion_HL : Hset ∪ L = S := by
      ext s; simp only [Hset, L, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hs => (lt_or_ge 1 (w s)).imp (⟨hs, ·⟩) (⟨hs, ·⟩)⟩
    have hload_split :
        (∑ l ∈ L.filter (i ∈ ·), w l) + (∑ h ∈ Hset.filter (i ∈ ·), w h) ≤ 27 / 2 := by
      have hload := hnorm.load_le i
      dsimp [labelLoad] at hload
      have hpart : S.filter (i ∈ ·) = L.filter (i ∈ ·) ∪ Hset.filter (i ∈ ·) := by
        ext s; simp only [mem_union, mem_filter]
        constructor
        · rintro ⟨hs, his⟩
          have : s ∈ Hset ∪ L := by rw [hunion_HL]; exact hs
          rcases mem_union.mp this with hH | hL
          · exact Or.inr ⟨hH, his⟩
          · exact Or.inl ⟨hL, his⟩
        · rintro (⟨hL, his⟩ | ⟨hH, his⟩)
          · exact ⟨(mem_filter.mp hL).1, his⟩
          · exact ⟨(mem_filter.mp hH).1, his⟩
      have hdisj_i : Disjoint (L.filter (i ∈ ·)) (Hset.filter (i ∈ ·)) :=
        disjoint_iff_ne.mpr (fun u hu v hv huv =>
          disjoint_iff_ne.mp hdisj_HL v (mem_filter.mp hv).1 u (mem_filter.mp hu).1 huv.symm)
      rw [hpart, sum_union hdisj_i] at hload
      exact hload
    have hH_split : (∑ h ∈ Hset.filter (i ∈ ·), w h) + (∑ h ∈ Homit, w h) = H := by
      dsimp [Homit, H]
      exact sum_filter_add_sum_filter_not Hset (i ∈ ·) w
    have hHomit_mass : 11 / 2 + (a : ℝ) ≤ ∑ h ∈ Homit, w h := by linarith
    have hHomit_ge2 : 2 ≤ Homit.card := by
      by_contra hlt2
      have hle1 : Homit.card ≤ 1 := by omega
      have hup : ∑ h ∈ Homit, w h ≤ 33 / 8 := by
        have h1 : ∑ h ∈ Homit, w h ≤ ∑ _h ∈ Homit, (33 / 8 : ℝ) := by
          apply sum_le_sum; intro h hh
          have hhH : h ∈ Hset := (mem_filter.mp hh).1
          have hsingle := weight_le_of_heavy_card_seven hnorm (mem_filter.mp hhH).1 (mem_filter.mp hhH).2 (hsplit.deg_H h hhH)
          linarith
        rw [sum_const, nsmul_eq_mul] at h1
        have hc1 : (Homit.card : ℝ) ≤ 1 := by exact_mod_cast hle1
        exact h1.trans (by linarith)
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      linarith
    by_cases ha2 : 2 ≤ a
    · have hHomit_ge3 : 3 ≤ Homit.card := by
        by_contra hlt3
        have heq2 : Homit.card = 2 := by omega
        rcases card_eq_two.mp heq2 with ⟨h₁, h₂, hne12, h12_eq⟩
        have hh₁ : h₁ ∈ Hset := (mem_filter.mp (by rw [h12_eq]; simp : h₁ ∈ Homit)).1
        have hh₂ : h₂ ∈ Hset := (mem_filter.mp (by rw [h12_eq]; simp : h₂ ∈ Homit)).1
        have hup : ∑ h ∈ Homit, w h ≤ 29 / 4 := by
          rw [h12_eq, sum_pair hne12]
          have hpair := pair_weight_le_of_card_seven hnorm (mem_filter.mp hh₁).1 (mem_filter.mp hh₂).1 hne12
            (mem_filter.mp hh₁).2 (mem_filter.mp hh₂).2 (hsplit.deg_H h₁ hh₁) (hsplit.deg_H h₂ hh₂)
          linarith
        have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        linarith
      by_cases ha6 : 6 ≤ a
      · have hHomit_ge4 : 4 ≤ Homit.card := by
          by_contra hlt4
          have heq3 : Homit.card = 3 := by omega
          have hup :=
            three_heavy_weight_le hnorm ((filter_subset _ _).trans (filter_subset _ _)) heq3
              (fun h hh => (mem_filter.mp (mem_filter.mp hh).1).2)
              (fun h hh => hsplit.deg_H h (mem_filter.mp hh).1)
          have ha6r : (6 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha6
          linarith
        simp [ha2, ha6]; omega
      · simp [ha2, ha6]; omega
    · have hnot6 : ¬ 6 ≤ a := by omega
      simp [ha2, hnot6]; omega

end TruthMines.Results.TripleCoverings13Blocks
