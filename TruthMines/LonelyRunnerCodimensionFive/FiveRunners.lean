import TruthMines.LonelyRunnerCodimensionFive.FiveRunnersBase

set_option autoImplicit false

/-!
# Renault Sections 4–6 (`LRC(5)`) and Codimension-`≤ 4` Subtorus Loneliness Bound

Completes the self-contained proof of the five-runner Lonely Runner Theorem (`LRC(5)`, threshold
`1 / 6`, following Jérôme Renault, *Discrete Mathematics* 287 (2004), 93–101, Sections 4–6) from
`FiveRunnersBase.lean` (Sections 1–3), and derives the sharp codimension-`≤ 4` subtorus bound
`1 / 6 ≤ subtorusMaxLoneliness U` (`subtorusCenterDist U ≤ 1 / 3`) together with global
extremality of `g2Subtorus`.
-/

namespace TruthMines.LonelyRunnerCodimensionFive

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open TruthMines.LonelyRunnerCodimensionFour

/-! ### Section 4: At Least Three Even Speeds (Renault Proposition 4.1) -/

/-- Renault Argument 3: if `6 ∣ v 0` (so `3 ∣ v 0`), `v 0` is safe at `t`, `¬ 3 ∣ v i` for
`i ∈ {1, 2, 3, 4}`, and at least `3` of `{1, 2, 3, 4}` are unsafe at `t`, then some `t + ℓ / 3`
(`ℓ : Fin 3`) is `1 / 6`-safe for all `5` runners. -/
private lemma renault_arg3 {v : Fin 5 → ℕ}
    (h30 : 3 ∣ v 0)
    (hn : ∀ j : Fin 4, ¬ 3 ∣ v j.succ)
    {t : ℝ} (hs0 : 1 / 6 ≤ distInt (t * (v 0 : ℝ)))
    {d : Fin 4}
    (hunsafe : ∀ j : Fin 4, j ≠ d → distInt (t * (v j.succ : ℝ)) < 1 / 6) :
    ∃ t' : ℝ, Safe6 v t' := by
  have hsafe12 : ∀ j : Fin 4, j ≠ d → ∀ ℓ : Fin 3, ℓ ≠ 0 →
      1 / 6 ≤ distInt (t * (v j.succ : ℝ) + ((ℓ.val : ℝ) / 3) * (v j.succ : ℝ)) := by
    intro j hjd ℓ hℓ0
    by_contra hlt; push Not at hlt
    have hcard := card_bad_mod3_le_one (t * (v j.succ : ℝ)) (hn j)
    have h0mem : (0 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v j.succ : ℝ) + ((m.val : ℝ) / 3) * (v j.succ : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hunsafe j hjd⟩
    have hℓmem : ℓ ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v j.succ : ℝ) + ((m.val : ℝ) / 3) * (v j.succ : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hlt⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v j.succ : ℝ) + ((m.val : ℝ) / 3) * (v j.succ : ℝ)) < 1 / 6)).card :=
      Finset.one_lt_card.mpr ⟨0, h0mem, ℓ, hℓmem, hℓ0.symm⟩
    omega
  have hex_ℓ : ∃ ℓ : Fin 3, ℓ ≠ 0 ∧
      1 / 6 ≤ distInt (t * (v d.succ : ℝ) + ((ℓ.val : ℝ) / 3) * (v d.succ : ℝ)) := by
    by_contra hall; push Not at hall
    have hcard := card_bad_mod3_le_one (t * (v d.succ : ℝ)) (hn d)
    have h1 : (1 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v d.succ : ℝ) + ((m.val : ℝ) / 3) * (v d.succ : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hall 1 (by decide)⟩
    have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v d.succ : ℝ) + ((m.val : ℝ) / 3) * (v d.succ : ℝ)) < 1 / 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hall 2 (by decide)⟩
    have hge2 : 2 ≤ (Finset.univ.filter (fun m : Fin 3 ↦
        distInt (t * (v d.succ : ℝ) + ((m.val : ℝ) / 3) * (v d.succ : ℝ)) < 1 / 6)).card :=
      Finset.one_lt_card.mpr ⟨1, h1, 2, h2, by decide⟩
    omega
  rcases hex_ℓ with ⟨ℓ, hℓ0, hℓd⟩
  refine ⟨t + (ℓ.val : ℝ) / 3, fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h := distInt_add_rat_int_mul t (by norm_num : (3 : ℕ) ≠ 0) h30 (ℓ.val : ℤ)
    norm_num at h; rw [h]; exact hs0
  · have hmul : (t + (ℓ.val : ℝ) / 3) * (v j.succ : ℝ) =
        t * (v j.succ : ℝ) + ((ℓ.val : ℝ) / 3) * (v j.succ : ℝ) := by ring
    rw [hmul]
    by_cases hjd : j = d
    · rw [hjd]; exact hℓd
    · exact hsafe12 j hjd ℓ hℓ0

private lemma distInt_odd_add_half (t : ℝ) {u : ℕ} (ho : ¬ 2 ∣ u) :
    distInt ((t + 1 / 2) * (u : ℝ)) = distInt (t * (u : ℝ) + 1 / 2) := by
  have heq : (t + 1 / 2) * (u : ℝ) =
      (t * (u : ℝ) + 1 / 2) + (((u / 2 : ℕ) : ℤ) : ℝ) := by
    have hdiv : u = 2 * (u / 2) + 1 := by omega
    have hdivR : (u : ℝ) = 2 * ((u / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    rw [Int.cast_natCast]; linarith
  rw [heq, distInt_add_int]

/-- In Renault Section 4 (`6 ∣ v 0`, `v 1, v 2` even non-multiples of `3`, `v 3, v 4` coprime to `6`),
whenever `Int.fract (t * v 3) = 0` and `1 / 6 ≤ distInt (t * v 0)`, runner `4` must lie in the
middle third `1 / 3 < Int.fract (t * v 4) ∧ Int.fract (t * v 4) < 2 / 3`. -/
private lemma renault_prop_4_1_mid_third {v : Fin 5 → ℕ}
    (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h60 : 6 ∣ v 0) (hn1 : ¬ 3 ∣ v 1) (hn2 : ¬ 3 ∣ v 2) (hn3 : ¬ 3 ∣ v 3)
    (h21 : 2 ∣ v 1) (h22 : 2 ∣ v 2) (ho3 : ¬ 2 ∣ v 3) (ho4 : ¬ 2 ∣ v 4)
    {t : ℝ} (hs0 : 1 / 6 ≤ distInt (t * (v 0 : ℝ)))
    (hfr3 : Int.fract (t * (v 3 : ℝ)) = 0) :
    1 / 3 < Int.fract (t * (v 4 : ℝ)) ∧ Int.fract (t * (v 4 : ℝ)) < 2 / 3 := by
  -- First show that for `(a, b) = (1, 2)` or `(2, 1)`, `1 / 6 < distInt (t * v a)`.
  have h12_gt : ∀ (a b : Fin 5), (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) →
      1 / 6 < distInt (t * (v a : ℝ)) := by
    intro a b hab
    have hna : ¬ 3 ∣ v a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnb : ¬ 3 ∣ v b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h2a : 2 ∣ v a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h2b : 2 ∣ v b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    by_contra hle; push Not at hle
    rcases h2a with ⟨ua, hua⟩
    rcases h2b with ⟨ub, hub⟩
    have hn_ua : ¬ 3 ∣ ua := fun h ↦ hna (hua ▸ dvd_mul_of_dvd_right h 2)
    have hn_ub : ¬ 3 ∣ ub := fun h ↦ hnb (hub ▸ dvd_mul_of_dvd_right h 2)
    -- Choose `r ∈ {1, 2}` such that `t * v b + (r / 3) * ub` is `1 / 6`-safe.
    have hex_r : ∃ r : ℕ, (r = 1 ∨ r = 2) ∧
        1 / 6 ≤ distInt (t * (v b : ℝ) + ((r : ℝ) / 3) * (ub : ℝ)) := by
      by_contra hall; push Not at hall
      have hcard := card_bad_mod3_le_one (t * (v b : ℝ)) hn_ub
      have h1 : (1 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
          distInt (t * (v b : ℝ) + ((m.val : ℝ) / 3) * (ub : ℝ)) < 1 / 6) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hall 1 (Or.inl rfl)⟩
      have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun m : Fin 3 ↦
          distInt (t * (v b : ℝ) + ((m.val : ℝ) / 3) * (ub : ℝ)) < 1 / 6) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hall 2 (Or.inr rfl)⟩
      have hge2 : 2 ≤ (Finset.univ.filter (fun m : Fin 3 ↦
          distInt (t * (v b : ℝ) + ((m.val : ℝ) / 3) * (ub : ℝ)) < 1 / 6)).card :=
        Finset.one_lt_card.mpr ⟨1, h1, 2, h2, by decide⟩
      omega
    rcases hex_r with ⟨r, hr12, hrb⟩
    -- Between `ℓ = r` and `ℓ = r + 3`, at least one makes `v 4` safe!
    have hex_ℓ : ∃ ℓ : ℕ, (ℓ = r ∨ ℓ = r + 3) ∧
        1 / 6 ≤ distInt ((t + (ℓ : ℝ) / 6) * (v 4 : ℝ)) := by
      by_cases h4r : 1 / 6 ≤ distInt ((t + (r : ℝ) / 6) * (v 4 : ℝ))
      · exact ⟨r, Or.inl rfl, h4r⟩
      · push Not at h4r
        refine ⟨r + 3, Or.inr rfl, ?_⟩
        have hsh : t + ((r + 3 : ℕ) : ℝ) / 6 = (t + (r : ℝ) / 6) + 1 / 2 := by push_cast; ring
        rw [hsh, distInt_odd_add_half _ ho4]
        exact distInt_shift_half_of_lt h4r
    rcases hex_ℓ with ⟨ℓ, hℓ_eq, hℓ4⟩
    have hℓ_not3 : ¬ 3 ∣ ℓ := by rcases hr12 with rfl | rfl <;> rcases hℓ_eq with rfl | rfl <;> omega
    -- Show `t + ℓ / 6` is safe for `v a`, `v b`, `v 3`, `v 0`, `v 4`!
    have hℓa : 1 / 6 ≤ distInt ((t + (ℓ : ℝ) / 6) * (v a : ℝ)) := by
      have hm_ne : (ℓ * ua) % 3 = 1 ∨ (ℓ * ua) % 3 = 2 := by
        have h1 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by
          have : ℓ % 3 ≠ 0 := fun h ↦ hℓ_not3 (Nat.dvd_of_mod_eq_zero h)
          omega
        have h2 : ua % 3 = 1 ∨ ua % 3 = 2 := by
          have : ua % 3 ≠ 0 := fun h ↦ hn_ua (Nat.dvd_of_mod_eq_zero h)
          omega
        rw [Nat.mul_mod]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
      set ya := Int.fract (t * (v a : ℝ))
      have hya_le : ya ≤ 1 / 6 ∨ 5 / 6 ≤ ya := by
        unfold distInt at hle
        rcases min_choice ya (1 - ya) with hm | hm
        · left; linarith
        · right; linarith
      have heq : (t + (ℓ : ℝ) / 6) * (v a : ℝ) =
          (ya + (((ℓ * ua) % 3 : ℕ) : ℝ) / 3) +
          ((⌊t * (v a : ℝ)⌋ + (((ℓ * ua) / 3 : ℕ) : ℤ) : ℤ) : ℝ) := by
        have hfl := Int.floor_add_fract (t * (v a : ℝ))
        change (⌊t * (v a : ℝ)⌋ : ℝ) + ya = t * (v a : ℝ) at hfl
        have hdiv : ℓ * ua = 3 * ((ℓ * ua) / 3) + (ℓ * ua) % 3 := (Nat.div_add_mod _ _).symm
        have hdivR : (ℓ : ℝ) * (ua : ℝ) =
            3 * (((ℓ * ua) / 3 : ℕ) : ℝ) + (((ℓ * ua) % 3 : ℕ) : ℝ) := by exact_mod_cast hdiv
        have hvaR : (v a : ℝ) = 2 * (ua : ℝ) := by exact_mod_cast hua
        rw [Int.cast_add, Int.cast_natCast]
        calc (t + (ℓ : ℝ) / 6) * (v a : ℝ)
            = t * (v a : ℝ) + ((ℓ : ℝ) * (ua : ℝ)) / 3 := by rw [hvaR]; ring
          _ = _ := by rw [hdivR]; linarith
      rw [heq, distInt_add_int]
      have hya0 : 0 ≤ ya := Int.fract_nonneg _
      have hya1 : ya < 1 := Int.fract_lt_one _
      rcases hya_le with hlo | hhi <;> rcases hm_ne with hm1 | hm2
      · rw [hm1]; exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      · rw [hm2]; exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      · rw [hm1]; exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      · rw [hm2]; exact distInt_ge_of_mem_Icc_shift _ 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have hℓb : 1 / 6 ≤ distInt ((t + (ℓ : ℝ) / 6) * (v b : ℝ)) := by
      have hvbR : (v b : ℝ) = 2 * (ub : ℝ) := by exact_mod_cast hub
      rcases hℓ_eq with hℓr | hℓr3
      · rw [hℓr]
        have : (t + (r : ℝ) / 6) * (v b : ℝ) = t * (v b : ℝ) + ((r : ℝ) / 3) * (ub : ℝ) := by
          rw [hvbR]; ring
        rw [this]; exact hrb
      · rw [hℓr3]
        have : (t + ((r + 3 : ℕ) : ℝ) / 6) * (v b : ℝ) =
            (t * (v b : ℝ) + ((r : ℝ) / 3) * (ub : ℝ)) + ((ub : ℤ) : ℝ) := by
          rw [hvbR]; push_cast; ring
        rw [this, distInt_add_int]; exact hrb
    have hℓ3 : 1 / 6 ≤ distInt ((t + (ℓ : ℝ) / 6) * (v 3 : ℝ)) := by
      have hnd6 : ¬ 6 ∣ ℓ * v 3 := by
        intro hd6
        have h3d : 3 ∣ ℓ * v 3 := dvd_trans (by norm_num) hd6
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3d with h | h
        · exact hℓ_not3 h
        · exact hn3 h
      have heq : (t + (ℓ : ℝ) / 6) * (v 3 : ℝ) =
          ((ℓ * v 3 : ℕ) : ℝ) / (6 : ℕ) + (⌊t * (v 3 : ℝ)⌋ : ℝ) := by
        have hfl := Int.floor_add_fract (t * (v 3 : ℝ))
        rw [hfr3, add_zero] at hfl
        push_cast; linarith
      rw [heq, distInt_add_int]
      have hdiv6 := distInt_div_nat_ge (l := 6) (by norm_num) hnd6
      have hrew : ((1 : ℝ) / (6 : ℕ)) * ((ℓ * v 3 : ℕ) : ℝ) = ((ℓ * v 3 : ℕ) : ℝ) / (6 : ℕ) := by ring
      rw [← hrew]; simpa using hdiv6
    apply hempty (t + (ℓ : ℝ) / 6); intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · have h := distInt_add_rat_int_mul t (by norm_num : (6 : ℕ) ≠ 0) h60 (ℓ : ℤ)
      simp only [Nat.cast_ofNat, Int.cast_natCast] at h; rw [h]; exact hs0
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · exact hℓ3
    · exact hℓ4
  have hs1 : 1 / 6 ≤ distInt (t * (v 1 : ℝ)) := le_of_lt (h12_gt 1 2 (Or.inl ⟨rfl, rfl⟩))
  have hs2 : 1 / 6 ≤ distInt (t * (v 2 : ℝ)) := le_of_lt (h12_gt 2 1 (Or.inr ⟨rfl, rfl⟩))
  -- Now shift by `1 / 2`: `v 0, v 1, v 2, v 3` are all `1 / 6`-safe, so `v 4` must be `< 1 / 6`!
  have h4_half_lt : distInt (t * (v 4 : ℝ) + 1 / 2) < 1 / 6 := by
    by_contra hge; push Not at hge
    apply hempty (t + 1 / 2); intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · have h := distInt_add_rat_int_mul t (by norm_num : (2 : ℕ) ≠ 0) (dvd_trans (by norm_num) h60) 1
      norm_num at h; rw [h]; exact hs0
    · have h := distInt_add_rat_int_mul t (by norm_num : (2 : ℕ) ≠ 0) h21 1
      norm_num at h; rw [h]; exact hs1
    · have h := distInt_add_rat_int_mul t (by norm_num : (2 : ℕ) ≠ 0) h22 1
      norm_num at h; rw [h]; exact hs2
    · rw [distInt_odd_add_half t ho3]
      have heq : t * (v 3 : ℝ) + 1 / 2 = (1 : ℝ) / 2 + (⌊t * (v 3 : ℝ)⌋ : ℝ) := by
        have hfl := Int.floor_add_fract (t * (v 3 : ℝ))
        rw [hfr3, add_zero] at hfl; linarith
      rw [heq, distInt_add_int]
      exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
    · rwa [distInt_odd_add_half t ho4]
  set y4 := Int.fract (t * (v 4 : ℝ))
  have hy4_0 : 0 ≤ y4 := Int.fract_nonneg _
  have hy4_1 : y4 < 1 := Int.fract_lt_one _
  have hsh4 : distInt (y4 + 1 / 2) < 1 / 6 := by
    have heq : t * (v 4 : ℝ) + 1 / 2 = (y4 + 1 / 2) + (⌊t * (v 4 : ℝ)⌋ : ℝ) := by
      have hfl := Int.floor_add_fract (t * (v 4 : ℝ))
      change (⌊t * (v 4 : ℝ)⌋ : ℝ) + y4 = t * (v 4 : ℝ) at hfl
      linarith
    rwa [heq, distInt_add_int] at h4_half_lt
  constructor
  · by_contra hle; push Not at hle
    have := distInt_ge_of_mem_Icc_shift (y4 + 1 / 2) 0 (r := 1 / 6)
      (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    linarith
  · by_contra hge; push Not at hge
    have := distInt_ge_of_mem_Icc_shift (y4 + 1 / 2) 1 (r := 1 / 6)
      (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    linarith

/-- **Renault Proposition 4.1**: The case `6 ∣ v 0`, `¬ 3 ∣ v 1..4`, `2 ∣ v 1, v 2`, `¬ 2 ∣ v 3, v 4`
cannot have `∀ t, ¬ Safe6 v t`. -/
lemma renault_prop_4_1 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h60 : 6 ∣ v 0) (hn1 : ¬ 3 ∣ v 1) (hn2 : ¬ 3 ∣ v 2) (hn3 : ¬ 3 ∣ v 3) (hn4 : ¬ 3 ∣ v 4)
    (h21 : 2 ∣ v 1) (h22 : 2 ∣ v 2) (ho3 : ¬ 2 ∣ v 3) (ho4 : ¬ 2 ∣ v 4) : False := by
  -- First prove `v 3 ∣ v 0` (and by symmetry `v 4 ∣ v 0`).
  have hdvd_odd : ∀ (v' : Fin 5 → ℕ), (∀ i, 0 < v' i) → (∀ t : ℝ, ¬ Safe6 v' t) →
      6 ∣ v' 0 → ¬ 3 ∣ v' 1 → ¬ 3 ∣ v' 2 → ¬ 3 ∣ v' 3 →
      2 ∣ v' 1 → 2 ∣ v' 2 → ¬ 2 ∣ v' 3 → ¬ 2 ∣ v' 4 → v' 3 ∣ v' 0 := by
    intro w hw hw_emp hw60 hwn1 hwn2 hwn3 hw21 hw22 hwo3 hwo4
    by_contra hndvd
    let g : ℕ := Nat.gcd (w 0) (w 3)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (hw 0)
    obtain ⟨a, ha_def⟩ : ∃ a : ℕ, w 0 / g = a := ⟨w 0 / g, rfl⟩
    obtain ⟨d, hd_def⟩ : ∃ d : ℕ, w 3 / g = d := ⟨w 3 / g, rfl⟩
    have hw0_eq : w 0 = a * g := by rw [← ha_def]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hw3_eq : w 3 = d * g := by rw [← hd_def]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have hcop : Nat.Coprime a d := by rw [← ha_def, ← hd_def]; exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hd_gt1 : 1 < d := by
      by_cases hd0 : d = 0
      · exfalso; rw [hd0, zero_mul] at hw3_eq; exact ne_of_gt (hw 3) hw3_eq
      · by_cases hd1 : d = 1
        · exfalso; apply hndvd; rw [hw0_eq, hw3_eq, hd1, one_mul]; exact dvd_mul_left g a
        · omega
    have hd_odd : ¬ 2 ∣ d := fun h ↦ hwo3 (hw3_eq ▸ dvd_mul_of_dvd_left h g)
    have hd_not3 : ¬ 3 ∣ d := fun h ↦ hwn3 (hw3_eq ▸ dvd_mul_of_dvd_left h g)
    have hd_cases : d = 5 ∨ 7 ≤ d := by
      have hne2 : d ≠ 2 := fun h ↦ hd_odd ⟨1, by rw [h]⟩
      have hne3 : d ≠ 3 := fun h ↦ hd_not3 ⟨1, by rw [h]⟩
      have hne4 : d ≠ 4 := fun h ↦ hd_odd ⟨2, by rw [h]⟩
      have hne6 : d ≠ 6 := fun h ↦ hd_odd ⟨3, by rw [h]⟩
      omega
    have : NeZero d := ⟨by omega⟩
    let kZ : ZMod d := ((ZMod.unitOfCoprime a hcop)⁻¹ : (ZMod d)ˣ)
    have hka_mod : (kZ.val * a) % d = 1 := by
      have h1 : ((kZ.val * a : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        change (((ZMod.unitOfCoprime a hcop)⁻¹ : (ZMod d)ˣ) : ZMod d) *
          ((ZMod.unitOfCoprime a hcop : (ZMod d)ˣ) : ZMod d) = 1
        exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime a hcop)
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hd_gt1] at h2
      exact h2
    let r : ℕ := if d = 5 then 1 else d / 12 + 1
    let k : ℕ := r * kZ.val
    let s : ℝ := (k : ℝ) / (w 3 : ℝ)
    have hw3R : (0 : ℝ) < (w 3 : ℝ) := Nat.cast_pos.mpr (hw 3)
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    -- Both `m = 2` and `m = 4` make `(m * s) * w 0` `1 / 6`-safe!
    have hs_w0 : ∀ m : ℕ, (m = 2 ∨ m = 4) → 1 / 6 ≤ distInt (((m : ℝ) * s) * (w 0 : ℝ)) := by
      intro m hm
      have hka_div : kZ.val * a = d * ((kZ.val * a) / d) + 1 := by
        rw [← hka_mod]; exact (Nat.div_add_mod _ _).symm
      obtain ⟨qNat, hqNat⟩ : ∃ qNat : ℕ, m * r * ((kZ.val * a) / d) = qNat := ⟨_, rfl⟩
      have hmul_eq : ((m : ℝ) * s) * (w 0 : ℝ) =
          ((m * r : ℕ) : ℝ) / (d : ℝ) + ((qNat : ℤ) : ℝ) := by
        have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
        have h0R : (w 0 : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast hw0_eq
        have h3R : (w 3 : ℝ) = (d : ℝ) * (g : ℝ) := by exact_mod_cast hw3_eq
        have hkaR : (kZ.val : ℝ) * (a : ℝ) = (d : ℝ) * (((kZ.val * a) / d : ℕ) : ℝ) + 1 := by
          exact_mod_cast hka_div
        have hkR : (k : ℝ) = (r : ℝ) * (kZ.val : ℝ) := by dsimp [k]; push_cast; ring
        have hcastZ : ((qNat : ℤ) : ℝ) = (m : ℝ) * (r : ℝ) * (((kZ.val * a) / d : ℕ) : ℝ) := by
          rw [Int.cast_natCast, ← hqNat, Nat.cast_mul, Nat.cast_mul]
        have hcastMR : ((m * r : ℕ) : ℝ) = (m : ℝ) * (r : ℝ) := Nat.cast_mul m r
        dsimp [s]
        rw [hcastZ, hcastMR, h0R, h3R, hkR]
        field_simp [ne_of_gt hdR, ne_of_gt hgR]
        nlinarith [hkaR]
      rw [hmul_eq, distInt_add_int]
      rcases hd_cases with hd5 | hd7
      · have hr1 : r = 1 := by simp [r, hd5]
        rw [hr1, hd5]
        rcases hm with rfl | rfl <;>
          exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
      · have hr_eq : r = d / 12 + 1 := by simp [r, show d ≠ 5 by omega]
        have hd_mod12 : d % 12 ≥ 1 := by
          have : d % 2 ≠ 0 := fun h ↦ hd_odd (Nat.dvd_of_mod_eq_zero h)
          omega
        have h12_gt : d < 12 * r := by rw [hr_eq]; omega
        have h6_le : 6 * r ≤ d := by
          rw [hr_eq]
          by_cases hlt12 : d < 12
          · omega
          · omega
        have h12R : (d : ℝ) < 12 * (r : ℝ) := by exact_mod_cast h12_gt
        have h6R : 6 * (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast h6_le
        rcases hm with rfl | rfl
        · apply distInt_ge_of_mem_Icc_shift _ 0 (r := 1 / 6) _ _ (by norm_num)
          · push_cast; rw [zero_add, div_le_div_iff₀ (by norm_num) hdR]; linarith
          · push_cast; rw [show (0 : ℝ) + 1 - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ hdR (by norm_num)]; linarith
        · apply distInt_ge_of_mem_Icc_shift _ 0 (r := 1 / 6) _ _ (by norm_num)
          · push_cast; rw [zero_add, div_le_div_iff₀ (by norm_num) hdR]; linarith
          · push_cast; rw [show (0 : ℝ) + 1 - 1 / 6 = 5 / 6 by norm_num, div_le_div_iff₀ hdR (by norm_num)]; linarith
    have hfr3_2 : Int.fract (((2 : ℝ) * s) * (w 3 : ℝ)) = 0 := by
      have : ((2 : ℝ) * s) * (w 3 : ℝ) = ((2 * k : ℕ) : ℤ) := by
        dsimp [s]; field_simp [ne_of_gt hw3R]; push_cast; ring
      rw [this, Int.fract_intCast]
    have hfr3_4 : Int.fract (((4 : ℝ) * s) * (w 3 : ℝ)) = 0 := by
      have : ((4 : ℝ) * s) * (w 3 : ℝ) = ((4 * k : ℕ) : ℤ) := by
        dsimp [s]; field_simp [ne_of_gt hw3R]; push_cast; ring
      rw [this, Int.fract_intCast]
    have hmid2 := renault_prop_4_1_mid_third hw_emp hw60 hwn1 hwn2 hwn3 hw21 hw22 hwo3 hwo4
      (hs_w0 2 (Or.inl rfl)) hfr3_2
    have hmid4 := renault_prop_4_1_mid_third hw_emp hw60 hwn1 hwn2 hwn3 hw21 hw22 hwo3 hwo4
      (hs_w0 4 (Or.inr rfl)) hfr3_4
    norm_num at hmid2 hmid4
    set z := Int.fract (2 * s * (w 4 : ℝ))
    have h4z : Int.fract (4 * s * (w 4 : ℝ)) = Int.fract (2 * z) := by
      have heq : 4 * s * (w 4 : ℝ) =
          2 * z + ((2 * ⌊2 * s * (w 4 : ℝ)⌋ : ℤ) : ℝ) := by
        have hfl := Int.floor_add_fract (2 * s * (w 4 : ℝ))
        change (⌊2 * s * (w 4 : ℝ)⌋ : ℝ) + z = 2 * s * (w 4 : ℝ) at hfl
        push_cast; linarith
      rw [heq, Int.fract_add_intCast]
    rw [h4z] at hmid4
    by_cases hz_lt : 2 * z < 1
    · have hfl : ⌊2 * z⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hmid2.1], by push_cast; linarith⟩
      rw [Int.fract, hfl] at hmid4; push_cast at hmid4; linarith [hmid2.1, hmid4.2]
    · have hfl : ⌊2 * z⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hmid2.2]⟩
      rw [Int.fract, hfl] at hmid4; push_cast at hmid4; linarith [hmid2.2, hmid4.1]
  have hd3 : v 3 ∣ v 0 := hdvd_odd v hv hempty h60 hn1 hn2 hn3 h21 h22 ho3 ho4
  have hd4 : v 4 ∣ v 0 := by
    let p := Equiv.swap (3 : Fin 5) (4 : Fin 5)
    let v' : Fin 5 → ℕ := v ∘ p
    have hv' : ∀ i, 0 < v' i := fun i ↦ hv (p i)
    have hv'_emp : ∀ t : ℝ, ¬ Safe6 v' t := fun t ht ↦ hempty t (fun i ↦ by simpa [v'] using ht (p.symm i))
    have h0 : v' 0 = v 0 := by simp [v', p, Equiv.swap_apply_of_ne_of_ne]
    have h1 : v' 1 = v 1 := by simp [v', p, Equiv.swap_apply_of_ne_of_ne]
    have h2 : v' 2 = v 2 := by simp [v', p, Equiv.swap_apply_of_ne_of_ne]
    have h3 : v' 3 = v 4 := by simp [v', p]
    have h4 : v' 4 = v 3 := by simp [v', p]
    have res := hdvd_odd v' hv' hv'_emp (h0 ▸ h60) (h1 ▸ hn1) (h2 ▸ hn2) (h3 ▸ hn4)
      (h1 ▸ h21) (h2 ▸ h22) (h3 ▸ ho4) (h4 ▸ ho3)
    rwa [h0, h3] at res
  have hcop63 : Nat.Coprime 6 (v 3) := by
    have hc2 : Nat.Coprime 2 (v 3) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ho3
    have hc3 : Nat.Coprime 3 (v 3) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3
    simpa using hc2.mul_left hc3
  have hcop64 : Nat.Coprime 6 (v 4) := by
    have hc2 : Nat.Coprime 2 (v 4) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ho4
    have hc3 : Nat.Coprime 3 (v 4) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn4
    simpa using hc2.mul_left hc3
  have h63_le : 6 * v 3 ≤ v 0 := Nat.le_of_dvd (hv 0) (hcop63.mul_dvd_of_dvd_of_dvd h60 hd3)
  have h64_le : 6 * v 4 ≤ v 0 := Nat.le_of_dvd (hv 0) (hcop64.mul_dvd_of_dvd_of_dvd h60 hd4)
  -- Evaluate at `m * t1` for `t1 = 1 / (6 * v 0)` and `m ∈ {1, 2, 3, 4, 5}`!
  have hv0R : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv 0)
  have hv3R : (0 : ℝ) < (v 3 : ℝ) := Nat.cast_pos.mpr (hv 3)
  have hv4R : (0 : ℝ) < (v 4 : ℝ) := Nat.cast_pos.mpr (hv 4)
  let t1 : ℝ := 1 / (6 * (v 0 : ℝ))
  have hm_v1_safe : ∀ m : ℕ, 1 ≤ m → m ≤ 5 → 1 / 6 ≤ distInt ((m : ℝ) * (t1 * (v 1 : ℝ))) := by
    intro m hm1 hm5
    by_contra hlt; push Not at hlt
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hs0 : 1 / 6 ≤ distInt (((m : ℝ) * t1) * (v 0 : ℝ)) := by
      have : ((m : ℝ) * t1) * (v 0 : ℝ) = (m : ℝ) / 6 := by
        dsimp [t1]; field_simp [ne_of_gt hv0R]
      rw [this]
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm5R : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
      exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have hu3 : distInt (((m : ℝ) * t1) * (v 3 : ℝ)) < 1 / 6 := by
      have hpos : 0 < ((m : ℝ) * t1) * (v 3 : ℝ) := by dsimp [t1]; positivity
      have hle : ((m : ℝ) * t1) * (v 3 : ℝ) ≤ 5 / 36 := by
        dsimp [t1]
        have h1 : 6 * (v 3 : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast h63_le
        have hm5R : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
        rw [show (m : ℝ) * (1 / (6 * (v 0 : ℝ))) * (v 3 : ℝ) = ((m : ℝ) * (v 3 : ℝ)) / (6 * (v 0 : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36)]
        nlinarith
      exact distInt_lt_of_abs_sub_int _ 0 (abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
    have hu4 : distInt (((m : ℝ) * t1) * (v 4 : ℝ)) < 1 / 6 := by
      have hpos : 0 < ((m : ℝ) * t1) * (v 4 : ℝ) := by dsimp [t1]; positivity
      have hle : ((m : ℝ) * t1) * (v 4 : ℝ) ≤ 5 / 36 := by
        dsimp [t1]
        have h1 : 6 * (v 4 : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast h64_le
        have hm5R : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
        rw [show (m : ℝ) * (1 / (6 * (v 0 : ℝ))) * (v 4 : ℝ) = ((m : ℝ) * (v 4 : ℝ)) / (6 * (v 0 : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 36)]
        nlinarith
      exact distInt_lt_of_abs_sub_int _ 0 (abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
    have hn_all : ∀ j : Fin 4, ¬ 3 ∣ v j.succ := by
      intro j; fin_cases j <;> assumption
    have hunsafe : ∀ j : Fin 4, j ≠ 1 → distInt (((m : ℝ) * t1) * (v j.succ : ℝ)) < 1 / 6 := by
      intro j hj1
      fin_cases j
      · change distInt (((m : ℝ) * t1) * (v 1 : ℝ)) < 1 / 6
        rwa [mul_assoc]
      · exact absurd rfl hj1
      · exact hu3
      · exact hu4
    rcases renault_arg3 (dvd_trans (by norm_num) h60) hn_all hs0 hunsafe with ⟨t', ht'⟩
    exact hempty t' ht'
  -- Moreover `distInt (t1 * v 1) ≠ 1 / 6` because `3 ∣ v 0` and `¬ 3 ∣ v 1`!
  have hv1_ne_sixth : distInt (t1 * (v 1 : ℝ)) ≠ 1 / 6 := by
    intro heq
    rcases distInt_eq_abs_sub_nearest (t1 * (v 1 : ℝ)) with ⟨z, hz⟩
    rw [heq] at hz
    have hpm : t1 * (v 1 : ℝ) - (z : ℝ) = 1 / 6 ∨ t1 * (v 1 : ℝ) - (z : ℝ) = -(1 / 6) :=
      eq_or_eq_neg_of_abs_eq hz.symm
    have hZ : (v 1 : ℤ) = (6 * z + 1) * (v 0 : ℤ) ∨ (v 1 : ℤ) = (6 * z - 1) * (v 0 : ℤ) := by
      rcases hpm with h | h
      · left
        have hR : (v 1 : ℝ) = ((6 * z + 1 : ℤ) : ℝ) * (v 0 : ℝ) := by
          dsimp [t1] at h; field_simp [ne_of_gt hv0R] at h; push_cast; linarith
        exact_mod_cast hR
      · right
        have hR : (v 1 : ℝ) = ((6 * z - 1 : ℤ) : ℝ) * (v 0 : ℝ) := by
          dsimp [t1] at h; field_simp [ne_of_gt hv0R] at h; push_cast; linarith
        exact_mod_cast hR
    have h30Z : (3 : ℤ) ∣ (v 0 : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans (by norm_num) h60)
    have h31Z : (3 : ℤ) ∣ (v 1 : ℤ) := by
      rcases hZ with h | h <;> rw [h] <;> exact dvd_mul_of_dvd_right h30Z _
    exact hn1 (Int.natCast_dvd_natCast.mp h31Z)
  have hv1_gt : 1 / 6 < distInt (t1 * (v 1 : ℝ)) :=
    lt_of_le_of_ne (by simpa using hm_v1_safe 1 (by omega) (by omega)) hv1_ne_sixth.symm
  rcases renault_claim_2_4 (t1 * (v 1 : ℝ)) hv1_gt with ⟨m, hm2, hm5, hmlt⟩
  exact not_lt_of_ge (hm_v1_safe m (by omega) hm5) hmlt


/-! ### Section 5A: Universal 36-Cell Pure-`Nat` Kernel Certificate for Renault Lemmas 5.2–6.5 -/

private def buildCells : List ℕ → List (ℕ × ℕ × Bool)
  | [] => []
  | [a] => [(a, a, false), (a, 360, true)]
  | a :: b :: rest => (a, a, false) :: (a, b, true) :: buildCells (b :: rest)

private def renaultNums : List ℕ :=
  [0, 60, 80, 96, 100, 120, 140, 160, 168, 180, 195, 200, 220, 240, 260, 270, 280, 300]

private def renaultCells : List (ℕ × ℕ × Bool) := buildCells renaultNums

private def renaultMidCells : List (ℕ × ℕ × Bool) :=
  renaultCells.filter (fun c ↦ Nat.ble 60 c.1 && Nat.ble c.2.1 300)

private def InCell (c : ℕ × ℕ × Bool) (z : ℝ) : Prop :=
  if c.2.2 then (c.1 : ℝ) < z ∧ z < (c.2.1 : ℝ) else c.1 = c.2.1 ∧ z = (c.1 : ℝ)

private lemma exists_mem_buildCells :
    ∀ (rest : List ℕ) (a : ℕ) (z : ℝ), (a : ℝ) ≤ z → z < 360 →
      ∃ c ∈ buildCells (a :: rest), InCell c z
  | [], a, z, ha, hz => by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact ⟨(a, a, false), List.mem_cons_self, ⟨rfl, rfl⟩⟩
    · exact ⟨(a, 360, true), List.mem_cons_of_mem _ List.mem_cons_self, ⟨hlt, by simpa using hz⟩⟩
  | b :: tail, a, z, ha, hz => by
    by_cases hzb : z < (b : ℝ)
    · rcases eq_or_lt_of_le ha with rfl | hlt
      · exact ⟨(a, a, false), List.mem_cons_self, ⟨rfl, rfl⟩⟩
      · exact ⟨(a, b, true), List.mem_cons_of_mem _ List.mem_cons_self, ⟨hlt, hzb⟩⟩
    · push Not at hzb
      rcases exists_mem_buildCells tail b z hzb hz with ⟨c, hc_mem, hc_in⟩
      exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc_mem), hc_in⟩

private lemma exists_mem_renaultCells (x : ℝ) :
    ∃ c ∈ renaultCells, InCell c (360 * Int.fract x) :=
  exists_mem_buildCells
    [60, 80, 96, 100, 120, 140, 160, 168, 180, 195, 200, 220, 240, 260, 270, 280, 300]
    0 (360 * Int.fract x)
    (by push_cast; linarith [Int.fract_nonneg x])
    (by linarith [Int.fract_lt_one x])

private lemma renaultCells_split_60_300 :
    (renaultCells.all fun c ↦
      (c.2.2 && Nat.ble c.2.1 60) ||
      (!c.2.2 && Nat.blt c.1 60) ||
      (Nat.ble 60 c.1 && Nat.ble c.2.1 300) ||
      (c.2.2 && Nat.ble 300 c.1) ||
      (!c.2.2 && Nat.blt 300 c.1)) = true := by decide

private lemma exists_mem_renaultMidCells (x : ℝ) (hx : 1 / 6 ≤ distInt x) :
    ∃ c ∈ renaultMidCells, InCell c (360 * Int.fract x) := by
  rcases exists_mem_renaultCells x with ⟨c, hc_mem, hc_in⟩
  have hfr := (distInt_ge_iff x (1 / 6)).mp hx
  have hlo : (60 : ℝ) ≤ 360 * Int.fract x := by linarith [hfr.1]
  have hhi : 360 * Int.fract x ≤ 300 := by linarith [hfr.2]
  have hsplit := List.all_eq_true.mp renaultCells_split_60_300 c hc_mem
  have hmid : (Nat.ble 60 c.1 && Nat.ble c.2.1 300) = true := by
    by_cases hm : (Nat.ble 60 c.1 && Nat.ble c.2.1 300) = true
    · exact hm
    · exfalso
      rcases c with ⟨a, b, isOpen⟩
      cases isOpen <;> dsimp at hc_in hm hsplit
      · by_cases h1 : Nat.blt a 60 = true
        · have ha : (a : ℝ) < 60 := by exact_mod_cast Nat.blt_eq.mp h1
          linarith [hc_in.2]
        · by_cases h2 : Nat.blt 300 a = true
          · have ha : (300 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.blt_eq.mp h2
            linarith [hc_in.2]
          · simp [hm, h1, h2] at hsplit
      · by_cases h1 : Nat.ble b 60 = true
        · have hb : (b : ℝ) ≤ 60 := by exact_mod_cast Nat.ble_eq.mp h1
          linarith [hc_in.2]
        · by_cases h2 : Nat.ble 300 a = true
          · have ha : (300 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.ble_eq.mp h2
            linarith [hc_in.1]
          · simp [hm, h1, h2] at hsplit
  exact ⟨c, List.mem_filter.mpr ⟨hc_mem, hmid⟩, hc_in⟩

-- Pure `Nat` arithmetic with `+ 3600` offset (`360 * 10 = 3600`), so every op is an O(1) kernel primitive!
private def shiftOffsetNat (eNeg : Bool) (eAbs l : ℕ) : ℕ :=
  if eNeg then 3600 - 60 * eAbs * l else 3600 + 60 * eAbs * l

private def cellOkNat (c : ℕ × ℕ × Bool) (m : ℕ) (eNeg : Bool) (eAbs l : ℕ) (strict : Bool) : Bool :=
  let sh := shiftOffsetNat eNeg eAbs l
  let L : ℕ := m * c.1 + sh
  let R : ℕ := m * c.2.1 + sh
  let k : ℕ := L / 360
  if strict && !c.2.2 then
    Nat.blt (360 * k + 60) L && Nat.blt R (360 * k + 300)
  else
    Nat.ble (360 * k + 60) L && Nat.ble R (360 * k + 300)

private lemma shiftOffsetNat_cast (e : ℤ) (eNeg : Bool) (eAbs : ℕ)
    (he : e = if eNeg then -(eAbs : ℤ) else (eAbs : ℤ))
    (heAbs : eAbs ≤ 2) {l : ℕ} (hl : l ≤ 5) :
    (shiftOffsetNat eNeg eAbs l : ℝ) = 3600 + 60 * ((e * (l : ℤ) : ℤ) : ℝ) := by
  have hle : 60 * eAbs * l ≤ 3600 := by nlinarith
  unfold shiftOffsetNat
  cases eNeg
  · dsimp at he ⊢; rw [he]; push_cast; ring
  · dsimp at he ⊢; rw [he, Nat.cast_sub hle]; push_cast; ring

private lemma distInt_of_cellOkNat {c : ℕ × ℕ × Bool} {x : ℝ}
    (hin : InCell c (360 * Int.fract x))
    {m : ℕ} (hm : 1 ≤ m) {e : ℤ} {eNeg : Bool} {eAbs : ℕ}
    (he : e = if eNeg then -(eAbs : ℤ) else (eAbs : ℤ)) (heAbs : eAbs ≤ 2)
    {l : ℕ} (hl : l ≤ 5) (strict : Bool)
    (hok : cellOkNat c m eNeg eAbs l strict = true) :
    if strict then 1 / 6 < distInt ((m : ℝ) * x + ((e * (l : ℤ) : ℤ) : ℝ) / 6)
    else 1 / 6 ≤ distInt ((m : ℝ) * x + ((e * (l : ℤ) : ℤ) : ℝ) / 6) := by
  set y := Int.fract x
  set shift6 : ℤ := e * (l : ℤ)
  set z : ℝ := (m : ℝ) * y + (shift6 : ℝ) / 6
  have hz_dist : distInt ((m : ℝ) * x + (shift6 : ℝ) / 6) = distInt z := by
    have heq : (m : ℝ) * x + (shift6 : ℝ) / 6 = z + (((m : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract x
      change (⌊x⌋ : ℝ) + y = x at hfl
      dsimp [z]; push_cast; nlinarith
    rw [heq, distInt_add_int]
  rw [hz_dist]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hshR := shiftOffsetNat_cast e eNeg eAbs he heAbs hl
  set sh := shiftOffsetNat eNeg eAbs l
  set L : ℕ := m * c.1 + sh
  set R : ℕ := m * c.2.1 + sh
  set kNat : ℕ := L / 360
  let k : ℤ := (kNat : ℤ) - 10
  have h360z : 360 * z + 3600 = (m : ℝ) * (360 * y) + (sh : ℝ) := by
    dsimp [z, sh]; rw [hshR]; dsimp [shift6]; ring
  unfold cellOkNat at hok
  unfold InCell at hin
  rcases c with ⟨a, b, isOpen⟩
  cases isOpen
  · dsimp at hin hok
    have hLR : L = R := by dsimp [L, R]; rw [hin.1]
    have hzL : 360 * z + 3600 = (L : ℝ) := by
      dsimp [L]; push_cast; rw [← hin.2]; linarith [h360z]
    cases strict
    · dsimp at hok ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      have h1 : (360 * kNat + 60 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hok.1
      have h2 : (L : ℝ) ≤ (360 * kNat + 300 : ℝ) := by rw [hLR]; exact_mod_cast hok.2
      exact distInt_ge_of_mem_Icc_shift z k (by dsimp [k]; push_cast; linarith) (by dsimp [k]; push_cast; linarith) (by norm_num)
    · dsimp at hok ⊢
      simp only [Bool.and_eq_true, Nat.blt_eq] at hok
      have h1 : (360 * kNat + 60 : ℝ) < (L : ℝ) := by exact_mod_cast hok.1
      have h2 : (L : ℝ) < (360 * kNat + 300 : ℝ) := by rw [hLR]; exact_mod_cast hok.2
      exact distInt_gt_of_mem_Ioo_shift z k (by dsimp [k]; push_cast; linarith) (by dsimp [k]; push_cast; linarith) (by norm_num)
  · dsimp at hin hok
    have hok' : (Nat.ble (360 * kNat + 60) L && Nat.ble R (360 * kNat + 300)) = true := by
      cases strict <;> simpa using hok
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok'
    have h1 : (360 * kNat + 60 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hok'.1
    have h2 : (R : ℝ) ≤ (360 * kNat + 300 : ℝ) := by exact_mod_cast hok'.2
    have hzL : (L : ℝ) < 360 * z + 3600 := by
      dsimp [L]; push_cast; rw [h360z]; nlinarith [hin.1, hmR]
    have hzR : 360 * z + 3600 < (R : ℝ) := by
      dsimp [R]; push_cast; rw [h360z]; nlinarith [hin.2, hmR]
    have hgt : 1 / 6 < distInt z :=
      distInt_gt_of_mem_Ioo_shift z k (by dsimp [k]; push_cast; linarith) (by dsimp [k]; push_cast; linarith) (by norm_num)
    cases strict <;> dsimp
    · exact le_of_lt hgt
    · exact hgt

-- Pure `Nat` bitmask compression (O(1) `Nat.land` and `Nat.beq` in the kernel!)
private def candBitMask {α : Type} (p : α → Bool) : List α → ℕ
  | [] => 0
  | c :: cs => (if p c then 1 else 0) + 2 * candBitMask p cs

private lemma testBit_candBitMask {α : Type} (p : α → Bool) :
    ∀ (cs : List α) (i : ℕ),
      (candBitMask p cs).testBit i = true →
      ∃ c ∈ cs, p c = true
  | [], _, h => by simp [candBitMask] at h
  | c :: cs, 0, h => by
    unfold candBitMask at h
    cases hp : p c
    · exfalso
      have : (0 + 2 * candBitMask p cs).testBit 0 = false := by
        simp [Nat.testBit_zero]
      rw [hp] at h; dsimp at h; rw [this] at h; contradiction
    · exact ⟨c, List.mem_cons_self, hp⟩
  | c :: cs, i + 1, h => by
    unfold candBitMask at h
    have hsh : ((if p c then 1 else 0) + 2 * candBitMask p cs) / 2 = candBitMask p cs := by
      cases p c <;> dsimp <;> omega
    have hi : (candBitMask p cs).testBit i = true := by
      rw [Nat.testBit_succ, hsh] at h; exact h
    rcases testBit_candBitMask p cs i hi with ⟨c', hm, hp'⟩
    exact ⟨c', List.mem_cons_of_mem _ hm, hp'⟩

-- Wait: we need the SAME candidate `c` for all 3 masks! Prove `getElem?` version:
private lemma get_of_testBit_candBitMask {α : Type} (p : α → Bool) :
    ∀ (cs : List α) (i : ℕ),
      (candBitMask p cs).testBit i = true →
      ∃ c, cs[i]? = some c ∧ p c = true
  | [], _, h => by simp [candBitMask] at h
  | c :: cs, 0, h => by
    unfold candBitMask at h
    cases hp : p c
    · exfalso
      have : (0 + 2 * candBitMask p cs).testBit 0 = false := by simp [Nat.testBit_zero]
      rw [hp] at h; dsimp at h; rw [this] at h; contradiction
    · exact ⟨c, rfl, hp⟩
  | c :: cs, i + 1, h => by
    unfold candBitMask at h
    have hsh : ((if p c then 1 else 0) + 2 * candBitMask p cs) / 2 = candBitMask p cs := by
      cases p c <;> dsimp <;> omega
    rw [Nat.testBit_succ, hsh] at h
    exact get_of_testBit_candBitMask p cs i h

private def insertUniqNat (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | w :: ws => if Nat.beq v w then w :: ws else w :: insertUniqNat v ws

private lemma mem_insertUniqNat_self (v : ℕ) :
    ∀ ws : List ℕ, v ∈ insertUniqNat v ws
  | [] => List.mem_cons_self
  | w :: ws => by
    unfold insertUniqNat
    split_ifs with h
    · rw [Nat.beq_eq.mp h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_insertUniqNat_self v ws)

private lemma mem_insertUniqNat_of_mem {u : ℕ} (v : ℕ) :
    ∀ {ws : List ℕ}, u ∈ ws → u ∈ insertUniqNat v ws
  | [], h => nomatch h
  | w :: ws, h => by
    unfold insertUniqNat
    split_ifs with hvw
    · exact h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_insertUniqNat_of_mem v h')

private def dedupNats : List ℕ → List ℕ
  | [] => []
  | v :: vs => insertUniqNat v (dedupNats vs)

private lemma mem_dedupNats {v : ℕ} :
    ∀ {vs : List ℕ}, v ∈ vs → v ∈ dedupNats vs
  | [], h => nomatch h
  | w :: ws, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact mem_insertUniqNat_self v (dedupNats ws)
    · exact mem_insertUniqNat_of_mem w (mem_dedupNats h')

private def cellBitMasks (cells : List (ℕ × ℕ × Bool)) (cands : List (ℕ × ℕ × Bool))
    (eNeg : Bool) (eAbs : ℕ) : List ℕ :=
  dedupNats (cells.map fun c ↦ candBitMask (fun cand ↦ cellOkNat c cand.1 eNeg eAbs cand.2.1 cand.2.2) cands)

private lemma exists_testBit_of_ne_zero (m : ℕ) (hm : m ≠ 0) :
    ∃ i : ℕ, m.testBit i = true := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h0 : m % 2 = 1
    · refine ⟨0, ?_⟩
      rw [Nat.testBit_zero]; exact decide_eq_true h0
    · have hdiv_pos : m / 2 ≠ 0 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by norm_num)
      rcases ih (m / 2) hdiv_lt hdiv_pos with ⟨i, hi⟩
      refine ⟨i + 1, ?_⟩
      rwa [Nat.testBit_succ]

private def checkTripleMasks (ms1 ms2 ms3 : List ℕ) : Bool :=
  ms1.all fun b1 ↦ ms2.all fun b2 ↦
    let b12 := b1 &&& b2
    !Nat.beq b12 0 && ms3.all fun b3 ↦ !Nat.beq (b12 &&& b3) 0

private lemma checkTripleMasks_sound (cells : List (ℕ × ℕ × Bool))
    (cands : List (ℕ × ℕ × Bool))
    (neg1 : Bool) (abs1 : ℕ) (neg2 : Bool) (abs2 : ℕ) (neg3 : Bool) (abs3 : ℕ)
    (ms1 ms2 ms3 : List ℕ)
    (hms1 : ms1 = cellBitMasks cells cands neg1 abs1)
    (hms2 : ms2 = cellBitMasks cells cands neg2 abs2)
    (hms3 : ms3 = cellBitMasks cells cands neg3 abs3)
    (hok : checkTripleMasks ms1 ms2 ms3 = true)
    {c1 c2 c3 : ℕ × ℕ × Bool} (h1 : c1 ∈ cells) (h2 : c2 ∈ cells) (h3 : c3 ∈ cells) :
    ∃ cand ∈ cands,
      cellOkNat c1 cand.1 neg1 abs1 cand.2.1 cand.2.2 = true ∧
      cellOkNat c2 cand.1 neg2 abs2 cand.2.1 cand.2.2 = true ∧
      cellOkNat c3 cand.1 neg3 abs3 cand.2.1 cand.2.2 = true := by
  let p1 : ℕ × ℕ × Bool → Bool := fun cand ↦ cellOkNat c1 cand.1 neg1 abs1 cand.2.1 cand.2.2
  let p2 : ℕ × ℕ × Bool → Bool := fun cand ↦ cellOkNat c2 cand.1 neg2 abs2 cand.2.1 cand.2.2
  let p3 : ℕ × ℕ × Bool → Bool := fun cand ↦ cellOkNat c3 cand.1 neg3 abs3 cand.2.1 cand.2.2
  have hm1 : candBitMask p1 cands ∈ ms1 := hms1 ▸ mem_dedupNats (List.mem_map.mpr ⟨c1, h1, rfl⟩)
  have hm2 : candBitMask p2 cands ∈ ms2 := hms2 ▸ mem_dedupNats (List.mem_map.mpr ⟨c2, h2, rfl⟩)
  have hm3 : candBitMask p3 cands ∈ ms3 := hms3 ▸ mem_dedupNats (List.mem_map.mpr ⟨c3, h3, rfl⟩)
  unfold checkTripleMasks at hok
  have ha1 := List.all_eq_true.mp hok _ hm1
  have ha2 := List.all_eq_true.mp ha1 _ hm2
  simp only [Bool.and_eq_true] at ha2
  have ha3 := List.all_eq_true.mp ha2.2 _ hm3
  have hne0 : ((candBitMask p1 cands &&& candBitMask p2 cands) &&& candBitMask p3 cands) ≠ 0 := by
    intro hzero; rw [hzero] at ha3; simp at ha3
  rcases exists_testBit_of_ne_zero _ hne0 with ⟨i, hi⟩
  rw [Nat.testBit_and, Nat.testBit_and] at hi
  simp only [Bool.and_eq_true] at hi
  rcases get_of_testBit_candBitMask p1 cands i hi.1.1 with ⟨cand1, hg1, hp1⟩
  rcases get_of_testBit_candBitMask p2 cands i hi.1.2 with ⟨cand2, hg2, hp2⟩
  rcases get_of_testBit_candBitMask p3 cands i hi.2 with ⟨cand3, hg3, hp3⟩
  have h12 : cand1 = cand2 := Option.some.inj (hg1.symm.trans hg2)
  have h13 : cand1 = cand3 := Option.some.inj (hg1.symm.trans hg3)
  subst h12; subst h13
  exact ⟨cand1, List.mem_of_getElem? hg1, hp1, hp2, hp3⟩

private def cands5 (e1Neg : Bool) : List (ℕ × ℕ × Bool) :=
  (List.flatMap (fun m : ℕ ↦ ([1, 2, 3, 4, 5] : List ℕ).map fun l ↦ (m, l, false)) [2, 3, 4, 5]) ++
  ((if !e1Neg then ([1, 2, 4] : List ℕ) else [2, 4, 5]).map fun l ↦ (1, l, true))

private def cands6a (e2Neg : Bool) : List (ℕ × ℕ × Bool) :=
  (List.flatMap (fun m : ℕ ↦ ([1, 2, 3, 4, 5] : List ℕ).map fun l ↦ (m, l, false)) [2, 3, 4, 5]) ++
  ((if !e2Neg then ([1, 2, 3, 4] : List ℕ) else [2, 3, 4, 5]).map fun l ↦ (1, l, true))

private def cands6b (e1Neg : Bool) : List (ℕ × ℕ × Bool) :=
  [(2, 0, false)] ++
  (List.flatMap (fun m : ℕ ↦
    (([0, 1, 2, 3, 4, 5] : List ℕ).filter fun l ↦
      !Nat.beq ((5 * m + (if e1Neg then 4 else 2) * l) % 6) 0).map
      fun l ↦ (m, l, false)) [3, 5]) ++
  ([(1, 1, true), (1, 5, true)])

private def checkOne5 (n1 n2 n3 n4 : Bool) : Bool :=
  checkTripleMasks (cellBitMasks renaultCells (cands5 n1) n2 1)
    (cellBitMasks renaultCells (cands5 n1) n3 1)
    (cellBitMasks renaultCells (cands5 n1) n4 1)

private def checkOne6a (n2 n1 n3 n4 : Bool) : Bool :=
  checkTripleMasks (cellBitMasks renaultCells (cands6a n2) n1 2)
    (cellBitMasks renaultCells (cands6a n2) n3 1)
    (cellBitMasks renaultCells (cands6a n2) n4 1)

private def checkOne6b (n1 n2 n3 n4 : Bool) : Bool :=
  checkTripleMasks (cellBitMasks renaultMidCells (cands6b n1) n2 1)
    (cellBitMasks renaultMidCells (cands6b n1) n3 1)
    (cellBitMasks renaultMidCells (cands6b n1) n4 1)

private lemma cert_5_0000 : checkOne5 false false false false = true := by decide
private lemma cert_5_0001 : checkOne5 false false false true = true := by decide
private lemma cert_5_0010 : checkOne5 false false true false = true := by decide
private lemma cert_5_0011 : checkOne5 false false true true = true := by decide
private lemma cert_5_0100 : checkOne5 false true false false = true := by decide
private lemma cert_5_0101 : checkOne5 false true false true = true := by decide
private lemma cert_5_0110 : checkOne5 false true true false = true := by decide
private lemma cert_5_0111 : checkOne5 false true true true = true := by decide
private lemma cert_5_1000 : checkOne5 true false false false = true := by decide
private lemma cert_5_1001 : checkOne5 true false false true = true := by decide
private lemma cert_5_1010 : checkOne5 true false true false = true := by decide
private lemma cert_5_1011 : checkOne5 true false true true = true := by decide
private lemma cert_5_1100 : checkOne5 true true false false = true := by decide
private lemma cert_5_1101 : checkOne5 true true false true = true := by decide
private lemma cert_5_1110 : checkOne5 true true true false = true := by decide
private lemma cert_5_1111 : checkOne5 true true true true = true := by decide
private lemma cert_5_all (a b c d : Bool) : checkOne5 a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact cert_5_0000
  · exact cert_5_0001
  · exact cert_5_0010
  · exact cert_5_0011
  · exact cert_5_0100
  · exact cert_5_0101
  · exact cert_5_0110
  · exact cert_5_0111
  · exact cert_5_1000
  · exact cert_5_1001
  · exact cert_5_1010
  · exact cert_5_1011
  · exact cert_5_1100
  · exact cert_5_1101
  · exact cert_5_1110
  · exact cert_5_1111

private lemma cert_6a_0000 : checkOne6a false false false false = true := by decide
private lemma cert_6a_0001 : checkOne6a false false false true = true := by decide
private lemma cert_6a_0010 : checkOne6a false false true false = true := by decide
private lemma cert_6a_0011 : checkOne6a false false true true = true := by decide
private lemma cert_6a_0100 : checkOne6a false true false false = true := by decide
private lemma cert_6a_0101 : checkOne6a false true false true = true := by decide
private lemma cert_6a_0110 : checkOne6a false true true false = true := by decide
private lemma cert_6a_0111 : checkOne6a false true true true = true := by decide
private lemma cert_6a_1000 : checkOne6a true false false false = true := by decide
private lemma cert_6a_1001 : checkOne6a true false false true = true := by decide
private lemma cert_6a_1010 : checkOne6a true false true false = true := by decide
private lemma cert_6a_1011 : checkOne6a true false true true = true := by decide
private lemma cert_6a_1100 : checkOne6a true true false false = true := by decide
private lemma cert_6a_1101 : checkOne6a true true false true = true := by decide
private lemma cert_6a_1110 : checkOne6a true true true false = true := by decide
private lemma cert_6a_1111 : checkOne6a true true true true = true := by decide
private lemma cert_6a_all (a b c d : Bool) : checkOne6a a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact cert_6a_0000
  · exact cert_6a_0001
  · exact cert_6a_0010
  · exact cert_6a_0011
  · exact cert_6a_0100
  · exact cert_6a_0101
  · exact cert_6a_0110
  · exact cert_6a_0111
  · exact cert_6a_1000
  · exact cert_6a_1001
  · exact cert_6a_1010
  · exact cert_6a_1011
  · exact cert_6a_1100
  · exact cert_6a_1101
  · exact cert_6a_1110
  · exact cert_6a_1111

private lemma cert_6b_0000 : checkOne6b false false false false = true := by decide
private lemma cert_6b_0001 : checkOne6b false false false true = true := by decide
private lemma cert_6b_0010 : checkOne6b false false true false = true := by decide
private lemma cert_6b_0011 : checkOne6b false false true true = true := by decide
private lemma cert_6b_0100 : checkOne6b false true false false = true := by decide
private lemma cert_6b_0101 : checkOne6b false true false true = true := by decide
private lemma cert_6b_0110 : checkOne6b false true true false = true := by decide
private lemma cert_6b_0111 : checkOne6b false true true true = true := by decide
private lemma cert_6b_1000 : checkOne6b true false false false = true := by decide
private lemma cert_6b_1001 : checkOne6b true false false true = true := by decide
private lemma cert_6b_1010 : checkOne6b true false true false = true := by decide
private lemma cert_6b_1011 : checkOne6b true false true true = true := by decide
private lemma cert_6b_1100 : checkOne6b true true false false = true := by decide
private lemma cert_6b_1101 : checkOne6b true true false true = true := by decide
private lemma cert_6b_1110 : checkOne6b true true true false = true := by decide
private lemma cert_6b_1111 : checkOne6b true true true true = true := by decide
private lemma cert_6b_all (a b c d : Bool) : checkOne6b a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact cert_6b_0000
  · exact cert_6b_0001
  · exact cert_6b_0010
  · exact cert_6b_0011
  · exact cert_6b_0100
  · exact cert_6b_0101
  · exact cert_6b_0110
  · exact cert_6b_0111
  · exact cert_6b_1000
  · exact cert_6b_1001
  · exact cert_6b_1010
  · exact cert_6b_1011
  · exact cert_6b_1100
  · exact cert_6b_1101
  · exact cert_6b_1110
  · exact cert_6b_1111

private lemma sign1_repr {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ neg : Bool, neg ∈ ([false, true] : List Bool) ∧ e = if neg then -(1 : ℤ) else (1 : ℤ) := by
  rcases he with rfl | rfl
  · exact ⟨false, by decide, rfl⟩
  · exact ⟨true, by decide, rfl⟩

private lemma sign2_repr {e : ℤ} (he : e = 2 ∨ e = -2) :
    ∃ neg : Bool, neg ∈ ([false, true] : List Bool) ∧ e = if neg then -(2 : ℤ) else (2 : ℤ) := by
  rcases he with rfl | rfl
  · exact ⟨false, by decide, rfl⟩
  · exact ⟨true, by decide, rfl⟩

private lemma cands5_bounds (neg : Bool) :
    ((cands5 neg).all fun c ↦ Nat.ble 1 c.1 && Nat.ble c.2.1 5) = true := by
  cases neg <;> decide

private lemma cands6a_bounds (neg : Bool) :
    ((cands6a neg).all fun c ↦ Nat.ble 1 c.1 && Nat.ble c.2.1 5) = true := by
  cases neg <;> decide

private lemma cands6b_bounds (neg : Bool) :
    ((cands6b neg).all fun c ↦ Nat.ble 1 c.1 && Nat.ble c.2.1 5) = true := by
  cases neg <;> decide

private lemma cands5_false_props (neg : Bool) :
    ((cands5 neg).all fun c ↦ c.2.2 || (Nat.ble 2 c.1 && Nat.ble c.1 5 && Nat.ble 1 c.2.1 && Nat.ble c.2.1 5)) = true := by
  cases neg <;> decide

private lemma cands5_true_props (neg : Bool) :
    ((cands5 neg).all fun c ↦ !c.2.2 || (Nat.beq c.1 1 &&
      Nat.ble 1 (((if neg then 5 else 1) * c.2.1) % 6) &&
      Nat.ble (((if neg then 5 else 1) * c.2.1) % 6) 4)) = true := by
  cases neg <;> decide

private lemma cands6a_false_props (neg : Bool) :
    ((cands6a neg).all fun c ↦ c.2.2 || (Nat.ble 2 c.1 && Nat.ble c.1 5 && Nat.ble 1 c.2.1 && Nat.ble c.2.1 5)) = true := by
  cases neg <;> decide

private lemma cands6a_true_props (neg : Bool) :
    ((cands6a neg).all fun c ↦ !c.2.2 || (Nat.beq c.1 1 &&
      Nat.ble 1 (((if neg then 5 else 1) * c.2.1) % 6) &&
      Nat.ble (((if neg then 5 else 1) * c.2.1) % 6) 4)) = true := by
  cases neg <;> decide

private lemma cands6b_false_props (neg : Bool) :
    ((cands6b neg).all fun c ↦ c.2.2 || (Nat.ble 2 c.1 && Nat.ble c.1 5 &&
      !Nat.beq ((5 * c.1 + (if neg then 4 else 2) * c.2.1) % 6) 0)) = true := by
  cases neg <;> decide

private lemma cands6b_true_props (neg : Bool) :
    ((cands6b neg).all fun c ↦ !c.2.2 || (Nat.beq c.1 1 &&
      Nat.ble 1 ((5 + (if neg then 4 else 2) * c.2.1) % 6) &&
      Nat.ble ((5 + (if neg then 4 else 2) * c.2.1) % 6) 4)) = true := by
  cases neg <;> decide

/-- **Renault Lemmas 5.2 & 5.3** (unified): for any `e1, e2, e3, e4 ∈ {1, -1}` and `x2, x3, x4 : ℝ`,
there exists `(m, l, strict)` simultaneously making `m * x_j + e_j * l / 6` safe. -/
private lemma renault_lemma_5_2_3 {e1 e2 e3 e4 : ℤ}
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (he3 : e3 = 1 ∨ e3 = -1) (he4 : e4 = 1 ∨ e4 = -1)
    (x2 x3 x4 : ℝ) :
    ∃ (m l : ℕ) (strict : Bool),
      (if strict then
        m = 1 ∧ (1 ≤ (e1 * (l : ℤ)) % 6 ∧ (e1 * (l : ℤ)) % 6 ≤ 4) ∧
        1 / 6 < distInt ((m : ℝ) * x2 + ((e2 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 < distInt ((m : ℝ) * x3 + ((e3 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 < distInt ((m : ℝ) * x4 + ((e4 * (l : ℤ) : ℤ) : ℝ) / 6)
      else
        (2 ≤ m ∧ m ≤ 5) ∧ (1 ≤ l ∧ l ≤ 5) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x2 + ((e2 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x3 + ((e3 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x4 + ((e4 * (l : ℤ) : ℤ) : ℝ) / 6)) := by
  rcases exists_mem_renaultCells x2 with ⟨c2, hc2, hin2⟩
  rcases exists_mem_renaultCells x3 with ⟨c3, hc3, hin3⟩
  rcases exists_mem_renaultCells x4 with ⟨c4, hc4, hin4⟩
  rcases sign1_repr he1 with ⟨n1, _, hn1⟩
  rcases sign1_repr he2 with ⟨n2, _, hn2⟩
  rcases sign1_repr he3 with ⟨n3, _, hn3⟩
  rcases sign1_repr he4 with ⟨n4, _, hn4⟩
  rcases checkTripleMasks_sound renaultCells (cands5 n1) n2 1 n3 1 n4 1 _ _ _
      rfl rfl rfl (cert_5_all n1 n2 n3 n4) hc2 hc3 hc4 with ⟨cand, hcmem, ho2, ho3, ho4⟩
  have hbnd := List.all_eq_true.mp (cands5_bounds n1) cand hcmem
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbnd
  have hd2 := distInt_of_cellOkNat (eAbs := 1) hin2 hbnd.1 hn2 (by decide) hbnd.2 cand.2.2 ho2
  have hd3 := distInt_of_cellOkNat (eAbs := 1) hin3 hbnd.1 hn3 (by decide) hbnd.2 cand.2.2 ho3
  have hd4 := distInt_of_cellOkNat (eAbs := 1) hin4 hbnd.1 hn4 (by decide) hbnd.2 cand.2.2 ho4
  refine ⟨cand.1, cand.2.1, cand.2.2, ?_⟩
  cases hst : cand.2.2
  · simp only [hst] at hd2 hd3 hd4 ⊢
    have hfp := List.all_eq_true.mp (cands5_false_props n1) cand hcmem
    simp [hst, Nat.ble_eq] at hfp
    exact ⟨⟨hfp.1.1.1, hfp.1.1.2⟩, ⟨hfp.1.2, hfp.2⟩, hd2, hd3, hd4⟩
  · simp only [hst] at hd2 hd3 hd4 ⊢
    cases n1
    · have htp := List.all_eq_true.mp (cands5_true_props false) cand hcmem
      simp [hst, Nat.beq_eq, Nat.ble_eq] at htp
      dsimp at hn1; rw [hn1]
      have hmod : ((1 : ℤ) * (cand.2.1 : ℤ)) % 6 = ((cand.2.1 % 6 : ℕ) : ℤ) := by omega
      rw [hmod]
      exact ⟨htp.1.1, ⟨by exact_mod_cast htp.1.2, by exact_mod_cast htp.2⟩, hd2, hd3, hd4⟩
    · have htp := List.all_eq_true.mp (cands5_true_props true) cand hcmem
      simp [hst, Nat.beq_eq, Nat.ble_eq] at htp
      dsimp at hn1; rw [hn1]
      have hmod : (-(1 : ℤ) * (cand.2.1 : ℤ)) % 6 = (((5 * cand.2.1) % 6 : ℕ) : ℤ) := by omega
      rw [hmod]
      exact ⟨htp.1.1, ⟨by exact_mod_cast htp.1.2, by exact_mod_cast htp.2⟩, hd2, hd3, hd4⟩

/-- **Renault Lemmas 6.2 & 6.3** (unified): for `e2 ∈ {1, -1}`, `e1 ∈ {2, -2}`, `e3, e4 ∈ {1, -1}`,
and any `x1, x3, x4 : ℝ`, there exists `(m, l, strict)` simultaneously making all three safe. -/
private lemma renault_lemma_6_2_3 {e2 e1 e3 e4 : ℤ}
    (he2 : e2 = 1 ∨ e2 = -1) (he1 : e1 = 2 ∨ e1 = -2)
    (he3 : e3 = 1 ∨ e3 = -1) (he4 : e4 = 1 ∨ e4 = -1)
    (x1 x3 x4 : ℝ) :
    ∃ (m l : ℕ) (strict : Bool),
      (if strict then
        m = 1 ∧ (1 ≤ (e2 * (l : ℤ)) % 6 ∧ (e2 * (l : ℤ)) % 6 ≤ 4) ∧
        1 / 6 < distInt ((m : ℝ) * x1 + ((e1 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 < distInt ((m : ℝ) * x3 + ((e3 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 < distInt ((m : ℝ) * x4 + ((e4 * (l : ℤ) : ℤ) : ℝ) / 6)
      else
        (2 ≤ m ∧ m ≤ 5) ∧ (1 ≤ l ∧ l ≤ 5) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x1 + ((e1 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x3 + ((e3 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x4 + ((e4 * (l : ℤ) : ℤ) : ℝ) / 6)) := by
  rcases exists_mem_renaultCells x1 with ⟨c1, hc1, hin1⟩
  rcases exists_mem_renaultCells x3 with ⟨c3, hc3, hin3⟩
  rcases exists_mem_renaultCells x4 with ⟨c4, hc4, hin4⟩
  rcases sign1_repr he2 with ⟨n2, _, hn2⟩
  rcases sign2_repr he1 with ⟨n1, _, hn1⟩
  rcases sign1_repr he3 with ⟨n3, _, hn3⟩
  rcases sign1_repr he4 with ⟨n4, _, hn4⟩
  rcases checkTripleMasks_sound renaultCells (cands6a n2) n1 2 n3 1 n4 1 _ _ _
      rfl rfl rfl (cert_6a_all n2 n1 n3 n4) hc1 hc3 hc4 with ⟨cand, hcmem, ho1, ho3, ho4⟩
  have hbnd := List.all_eq_true.mp (cands6a_bounds n2) cand hcmem
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbnd
  have hd1 := distInt_of_cellOkNat (eAbs := 2) hin1 hbnd.1 hn1 (by decide) hbnd.2 cand.2.2 ho1
  have hd3 := distInt_of_cellOkNat (eAbs := 1) hin3 hbnd.1 hn3 (by decide) hbnd.2 cand.2.2 ho3
  have hd4 := distInt_of_cellOkNat (eAbs := 1) hin4 hbnd.1 hn4 (by decide) hbnd.2 cand.2.2 ho4
  refine ⟨cand.1, cand.2.1, cand.2.2, ?_⟩
  cases hst : cand.2.2
  · simp only [hst] at hd1 hd3 hd4 ⊢
    have hfp := List.all_eq_true.mp (cands6a_false_props n2) cand hcmem
    simp [hst, Nat.ble_eq] at hfp
    exact ⟨⟨hfp.1.1.1, hfp.1.1.2⟩, ⟨hfp.1.2, hfp.2⟩, hd1, hd3, hd4⟩
  · simp only [hst] at hd1 hd3 hd4 ⊢
    cases n2
    · have htp := List.all_eq_true.mp (cands6a_true_props false) cand hcmem
      simp [hst, Nat.beq_eq, Nat.ble_eq] at htp
      dsimp at hn2; rw [hn2]
      have hmod : ((1 : ℤ) * (cand.2.1 : ℤ)) % 6 = ((cand.2.1 % 6 : ℕ) : ℤ) := by omega
      rw [hmod]
      exact ⟨htp.1.1, ⟨by exact_mod_cast htp.1.2, by exact_mod_cast htp.2⟩, hd1, hd3, hd4⟩
    · have htp := List.all_eq_true.mp (cands6a_true_props true) cand hcmem
      simp [hst, Nat.beq_eq, Nat.ble_eq] at htp
      dsimp at hn2; rw [hn2]
      have hmod : (-(1 : ℤ) * (cand.2.1 : ℤ)) % 6 = (((5 * cand.2.1) % 6 : ℕ) : ℤ) := by omega
      rw [hmod]
      exact ⟨htp.1.1, ⟨by exact_mod_cast htp.1.2, by exact_mod_cast htp.2⟩, hd1, hd3, hd4⟩

/-- **Renault Lemma 6.5**: for `e1 ∈ {2, -2}`, `e2, e3, e4 ∈ {1, -1}`, and `x2, x3, x4 : ℝ` with
`1 / 6 ≤ distInt x_j`, there exists `(m, l, strict)` making all three shifted multiples safe. -/
private lemma renault_lemma_6_5 {e1 e2 e3 e4 : ℤ}
    (he1 : e1 = 2 ∨ e1 = -2) (he2 : e2 = 1 ∨ e2 = -1)
    (he3 : e3 = 1 ∨ e3 = -1) (he4 : e4 = 1 ∨ e4 = -1)
    {x2 x3 x4 : ℝ} (hx2 : 1 / 6 ≤ distInt x2) (hx3 : 1 / 6 ≤ distInt x3) (hx4 : 1 / 6 ≤ distInt x4) :
    ∃ (m l : ℕ) (strict : Bool),
      (if strict then
        m = 1 ∧ (1 ≤ (5 + e1 * (l : ℤ)) % 6 ∧ (5 + e1 * (l : ℤ)) % 6 ≤ 4) ∧
        1 / 6 < distInt ((m : ℝ) * x2 + ((e2 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 < distInt ((m : ℝ) * x3 + ((e3 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 < distInt ((m : ℝ) * x4 + ((e4 * (l : ℤ) : ℤ) : ℝ) / 6)
      else
        (2 ≤ m ∧ m ≤ 5) ∧ (5 * (m : ℤ) + e1 * (l : ℤ)) % 6 ≠ 0 ∧
        1 / 6 ≤ distInt ((m : ℝ) * x2 + ((e2 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x3 + ((e3 * (l : ℤ) : ℤ) : ℝ) / 6) ∧
        1 / 6 ≤ distInt ((m : ℝ) * x4 + ((e4 * (l : ℤ) : ℤ) : ℝ) / 6)) := by
  rcases exists_mem_renaultMidCells x2 hx2 with ⟨c2, hc2, hin2⟩
  rcases exists_mem_renaultMidCells x3 hx3 with ⟨c3, hc3, hin3⟩
  rcases exists_mem_renaultMidCells x4 hx4 with ⟨c4, hc4, hin4⟩
  rcases sign2_repr he1 with ⟨n1, _, hn1⟩
  rcases sign1_repr he2 with ⟨n2, _, hn2⟩
  rcases sign1_repr he3 with ⟨n3, _, hn3⟩
  rcases sign1_repr he4 with ⟨n4, _, hn4⟩
  rcases checkTripleMasks_sound renaultMidCells (cands6b n1) n2 1 n3 1 n4 1 _ _ _
      rfl rfl rfl (cert_6b_all n1 n2 n3 n4) hc2 hc3 hc4 with ⟨cand, hcmem, ho2, ho3, ho4⟩
  have hbnd := List.all_eq_true.mp (cands6b_bounds n1) cand hcmem
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbnd
  have hd2 := distInt_of_cellOkNat (eAbs := 1) hin2 hbnd.1 hn2 (by decide) hbnd.2 cand.2.2 ho2
  have hd3 := distInt_of_cellOkNat (eAbs := 1) hin3 hbnd.1 hn3 (by decide) hbnd.2 cand.2.2 ho3
  have hd4 := distInt_of_cellOkNat (eAbs := 1) hin4 hbnd.1 hn4 (by decide) hbnd.2 cand.2.2 ho4
  refine ⟨cand.1, cand.2.1, cand.2.2, ?_⟩
  cases hst : cand.2.2
  · simp only [hst] at hd2 hd3 hd4 ⊢
    cases n1
    · have hfp := List.all_eq_true.mp (cands6b_false_props false) cand hcmem
      simp [hst, Nat.ble_eq] at hfp
      dsimp at hn1; rw [hn1]
      have hne0 : (5 * (cand.1 : ℤ) + (2 : ℤ) * (cand.2.1 : ℤ)) % 6 ≠ 0 := by
        have hnat : (5 * cand.1 + 2 * cand.2.1) % 6 ≠ 0 := fun hz ↦ by simp [hz] at hfp
        omega
      exact ⟨⟨hfp.1.1, hfp.1.2⟩, hne0, hd2, hd3, hd4⟩
    · have hfp := List.all_eq_true.mp (cands6b_false_props true) cand hcmem
      simp [hst, Nat.ble_eq] at hfp
      dsimp at hn1; rw [hn1]
      have hne0 : (5 * (cand.1 : ℤ) + -(2 : ℤ) * (cand.2.1 : ℤ)) % 6 ≠ 0 := by
        have hnat : (5 * cand.1 + 4 * cand.2.1) % 6 ≠ 0 := fun hz ↦ by simp [hz] at hfp
        omega
      exact ⟨⟨hfp.1.1, hfp.1.2⟩, hne0, hd2, hd3, hd4⟩
  · simp only [hst] at hd2 hd3 hd4 ⊢
    cases n1
    · have htp := List.all_eq_true.mp (cands6b_true_props false) cand hcmem
      simp [hst, Nat.beq_eq, Nat.ble_eq] at htp
      dsimp at hn1; rw [hn1]
      have hmod : (5 + (2 : ℤ) * (cand.2.1 : ℤ)) % 6 = (((5 + 2 * cand.2.1) % 6 : ℕ) : ℤ) := by omega
      rw [hmod]
      exact ⟨htp.1.1, ⟨by exact_mod_cast htp.1.2, by exact_mod_cast htp.2⟩, hd2, hd3, hd4⟩
    · have htp := List.all_eq_true.mp (cands6b_true_props true) cand hcmem
      simp [hst, Nat.beq_eq, Nat.ble_eq] at htp
      dsimp at hn1; rw [hn1]
      have hmod : (5 + -(2 : ℤ) * (cand.2.1 : ℤ)) % 6 = (((5 + 4 * cand.2.1) % 6 : ℕ) : ℤ) := by omega
      rw [hmod]
      exact ⟨htp.1.1, ⟨by exact_mod_cast htp.1.2, by exact_mod_cast htp.2⟩, hd2, hd3, hd4⟩

/-! ### Section 5B: Compact Maximizer Infrastructure & Renault Propositions 5.4 and 6.6 -/

private def SafeTail (v : Fin 5 → ℕ) (t : ℝ) : Prop :=
  ∀ j : Fin 4, 1 / 6 ≤ distInt (t * (v j.succ : ℝ))

private lemma exists_active_five_sixths_of_max {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    {s : ℝ} (hs_tail : SafeTail v s)
    (hmax : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (s * (v 0 : ℝ)))
    (hs0_pos : 0 < Int.fract (s * (v 0 : ℝ)))
    (hs0_lt : Int.fract (s * (v 0 : ℝ)) < 1 / 6) :
    ∃ j : Fin 4, Int.fract (s * (v j.succ : ℝ)) = 5 / 6 := by
  by_contra hnone; push Not at hnone
  have hlt56 : ∀ j : Fin 4, 1 / 6 ≤ Int.fract (s * (v j.succ : ℝ)) ∧
      Int.fract (s * (v j.succ : ℝ)) < 5 / 6 := by
    intro j
    have hfr := (distInt_ge_iff (s * (v j.succ : ℝ)) (1 / 6)).mp (hs_tail j)
    exact ⟨hfr.1, lt_of_le_of_ne (by linarith [hfr.2]) (hnone j)⟩
  -- Pick `δ > 0` small enough that `(s + δ) * v 0` stays `< 1 / 6` and every `(s + δ) * v j.succ` stays `≤ 5 / 6`!
  let δ0 : ℝ := (1 / 6 - Int.fract (s * (v 0 : ℝ))) / (2 * (v 0 : ℝ))
  let δj : Fin 4 → ℝ := fun j ↦ (5 / 6 - Int.fract (s * (v j.succ : ℝ))) / (2 * (v j.succ : ℝ))
  let δ : ℝ := min δ0 (min (min (δj 0) (δj 1)) (min (δj 2) (δj 3)))
  have hvR : ∀ i, (0 : ℝ) < (v i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hv i)
  have hδ0_pos : 0 < δ0 := div_pos (by linarith) (by linarith [hvR 0])
  have hδj_pos : ∀ j : Fin 4, 0 < δj j := fun j ↦ div_pos (by linarith [(hlt56 j).2]) (by linarith [hvR j.succ])
  have hδ_pos : 0 < δ :=
    lt_min hδ0_pos (lt_min (lt_min (hδj_pos 0) (hδj_pos 1)) (lt_min (hδj_pos 2) (hδj_pos 3)))
  have hδ_le0 : δ ≤ δ0 := min_le_left _ _
  have hδ_lej : ∀ j : Fin 4, δ ≤ δj j := by
    intro j
    have hR : δ ≤ min (min (δj 0) (δj 1)) (min (δj 2) (δj 3)) := min_le_right _ _
    fin_cases j
    · exact le_trans hR (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans hR (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans hR (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans hR (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsδ_tail : SafeTail v (s + δ) := by
    intro j
    have hvj_pos := hvR j.succ
    have hmul_le : δ * (v j.succ : ℝ) ≤ (5 / 6 - Int.fract (s * (v j.succ : ℝ))) / 2 := by
      have h := mul_le_mul_of_nonneg_right (hδ_lej j) (le_of_lt hvj_pos)
      dsimp [δj] at h
      have hrew : (5 / 6 - Int.fract (s * (v j.succ : ℝ))) / (2 * (v j.succ : ℝ)) * (v j.succ : ℝ) =
          (5 / 6 - Int.fract (s * (v j.succ : ℝ))) / 2 := by field_simp [ne_of_gt hvj_pos]
      rwa [hrew] at h
    have hmul_pos : 0 < δ * (v j.succ : ℝ) := mul_pos hδ_pos hvj_pos
    have heq : (s + δ) * (v j.succ : ℝ) =
        (Int.fract (s * (v j.succ : ℝ)) + δ * (v j.succ : ℝ)) + (⌊s * (v j.succ : ℝ)⌋ : ℝ) := by
      linarith [Int.floor_add_fract (s * (v j.succ : ℝ)), add_mul s δ (v j.succ : ℝ)]
    rw [heq, distInt_add_int]
    exact distInt_ge_of_mem_Icc_shift _ 0
      (by push_cast; linarith [(hlt56 j).1])
      (by push_cast; linarith [(hlt56 j).2])
      (by norm_num)
  have hsδ_gt : distInt (s * (v 0 : ℝ)) < distInt ((s + δ) * (v 0 : ℝ)) := by
    have hv0_pos := hvR 0
    have hmul_le : δ * (v 0 : ℝ) ≤ (1 / 6 - Int.fract (s * (v 0 : ℝ))) / 2 := by
      have h := mul_le_mul_of_nonneg_right hδ_le0 (le_of_lt hv0_pos)
      dsimp [δ0] at h
      have hrew : (1 / 6 - Int.fract (s * (v 0 : ℝ))) / (2 * (v 0 : ℝ)) * (v 0 : ℝ) =
          (1 / 6 - Int.fract (s * (v 0 : ℝ))) / 2 := by field_simp [ne_of_gt hv0_pos]
      rwa [hrew] at h
    have hmul_pos : 0 < δ * (v 0 : ℝ) := mul_pos hδ_pos hv0_pos
    have hd_s : distInt (s * (v 0 : ℝ)) = Int.fract (s * (v 0 : ℝ)) :=
      min_eq_left (by linarith)
    have heq : (s + δ) * (v 0 : ℝ) =
        (Int.fract (s * (v 0 : ℝ)) + δ * (v 0 : ℝ)) + (⌊s * (v 0 : ℝ)⌋ : ℝ) := by
      linarith [Int.floor_add_fract (s * (v 0 : ℝ)), add_mul s δ (v 0 : ℝ)]
    rw [heq, distInt_add_int, hd_s]
    set u0 := Int.fract (s * (v 0 : ℝ)) + δ * (v 0 : ℝ)
    have hfl : ⌊u0⌋ = 0 := Int.floor_eq_iff.mpr ⟨by dsimp [u0]; push_cast; linarith, by dsimp [u0]; push_cast; linarith⟩
    have hfu0 : Int.fract u0 = u0 := by rw [Int.fract, hfl]; simp
    change Int.fract (s * (v 0 : ℝ)) < min (Int.fract u0) (1 - Int.fract u0)
    rw [hfu0]
    exact lt_min (by dsimp [u0]; linarith) (by dsimp [u0]; linarith)
  exact not_lt_of_ge (hmax (s + δ) hsδ_tail) hsδ_gt

private lemma exists_renault_maximizer {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hempty : ∀ t : ℝ, ¬ Safe6 v t) :
    ∃ (t₀ : ℝ) (j₀ : Fin 4),
      SafeTail v t₀ ∧
      (∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (t₀ * (v 0 : ℝ))) ∧
      0 < Int.fract (t₀ * (v 0 : ℝ)) ∧
      Int.fract (t₀ * (v 0 : ℝ)) < 1 / 6 ∧
      Int.fract (t₀ * (v j₀.succ : ℝ)) = 5 / 6 := by
  let T : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | SafeTail v t}
  -- `SafeTail v` is invariant under `Int.fract` and negation.
  have hper : ∀ t : ℝ, SafeTail v t → SafeTail v (Int.fract t) := by
    intro t ht j
    have heq : t * (v j.succ : ℝ) =
        Int.fract t * (v j.succ : ℝ) + ((⌊t⌋ * (v j.succ : ℤ) : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract t
      push_cast; nlinarith
    have hj := ht j
    rwa [heq, distInt_add_int] at hj
  have hper0 : ∀ t : ℝ, distInt (Int.fract t * (v 0 : ℝ)) = distInt (t * (v 0 : ℝ)) := by
    intro t
    have heq : t * (v 0 : ℝ) = Int.fract t * (v 0 : ℝ) + ((⌊t⌋ * (v 0 : ℤ) : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract t
      push_cast; nlinarith
    rw [heq, distInt_add_int]
  -- By `lonely_runner_four_fin`, find `t₁` with `1 / 5 ≤ distInt (t₁ * v j.succ)`, then perturb if `t₁ * v 0 ∈ ℤ`.
  rcases lonely_runner_four_fin (fun j ↦ v j.succ) (fun j ↦ hv j.succ) with ⟨t₁, ht₁⟩
  have hex_pos : ∃ t₂ : ℝ, SafeTail v t₂ ∧ 0 < distInt (t₂ * (v 0 : ℝ)) := by
    by_cases hp : 0 < distInt (t₁ * (v 0 : ℝ))
    · exact ⟨t₁, fun j ↦ le_trans (by norm_num) (ht₁ j), hp⟩
    · have hd0 : distInt (t₁ * (v 0 : ℝ)) = 0 := le_antisymm (le_of_not_gt hp) (distInt_nonneg _)
      have hfr0 : Int.fract (t₁ * (v 0 : ℝ)) = 0 := (distInt_eq_zero_iff_fract _).mp hd0
      let M : ℝ := 1 + (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) + (v 4 : ℝ)
      have hM_pos : 0 < M := by dsimp [M]; positivity
      let δ : ℝ := 1 / (60 * M)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      refine ⟨t₁ + δ, fun j ↦ ?_, ?_⟩
      · have hle_M : (v j.succ : ℝ) ≤ M := by
          dsimp [M]
          have : ∀ i, (0 : ℝ) ≤ (v i : ℝ) := fun i ↦ Nat.cast_nonneg _
          have hs0 : (v (Fin.succ 0) : ℝ) = (v 1 : ℝ) := rfl
          have hs1 : (v (Fin.succ 1) : ℝ) = (v 2 : ℝ) := rfl
          have hs2 : (v (Fin.succ 2) : ℝ) = (v 3 : ℝ) := rfl
          have hs3 : (v (Fin.succ 3) : ℝ) = (v 4 : ℝ) := rfl
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl <;>
            linarith [hs0, hs1, hs2, hs3, this 0, this 1, this 2, this 3, this 4]
        have hdiff : δ * (v j.succ : ℝ) ≤ 1 / 60 := by
          dsimp [δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 60)]
          linarith
        have hlip := distInt_sub_le_abs (t₁ * (v j.succ : ℝ)) ((t₁ + δ) * (v j.succ : ℝ))
        have habs : |t₁ * (v j.succ : ℝ) - (t₁ + δ) * (v j.succ : ℝ)| = δ * (v j.succ : ℝ) := by
          rw [show t₁ * (v j.succ : ℝ) - (t₁ + δ) * (v j.succ : ℝ) = -(δ * (v j.succ : ℝ)) by ring,
              abs_neg, abs_of_pos (mul_pos hδ_pos (Nat.cast_pos.mpr (hv j.succ)))]
        linarith [ht₁ j]
      · have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv 0)
        have hv0_le : (v 0 : ℝ) ≤ M := by
          dsimp [M]
          have : ∀ i, (0 : ℝ) ≤ (v i : ℝ) := fun i ↦ Nat.cast_nonneg _
          linarith [this 1, this 2, this 3, this 4]
        have hmul_pos : 0 < δ * (v 0 : ℝ) := mul_pos hδ_pos hv0_pos
        have hmul_le : δ * (v 0 : ℝ) ≤ 1 / 60 := by
          dsimp [δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 60)]
          linarith
        have heq : (t₁ + δ) * (v 0 : ℝ) = δ * (v 0 : ℝ) + (⌊t₁ * (v 0 : ℝ)⌋ : ℝ) := by
          have hfl := Int.floor_add_fract (t₁ * (v 0 : ℝ))
          rw [hfr0, add_zero] at hfl
          linarith [add_mul t₁ δ (v 0 : ℝ)]
        rw [heq, distInt_add_int]
        have hfl : ⌊δ * (v 0 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_zero, sub_zero]
        exact lt_min hmul_pos (by linarith)
  rcases hex_pos with ⟨t₂, ht₂_tail, ht₂_pos⟩
  have hT_ne : T.Nonempty :=
    ⟨Int.fract t₂, ⟨Int.fract_nonneg t₂, le_of_lt (Int.fract_lt_one t₂)⟩, hper t₂ ht₂_tail⟩
  have hT_closed : IsClosed T := by
    refine isClosed_Icc.inter ?_
    have heq : {t : ℝ | SafeTail v t} = ⋂ j : Fin 4, {t : ℝ | 1 / 6 ≤ distInt (t * (v j.succ : ℝ))} := by
      ext t; simp [SafeTail]
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_distInt.comp (continuous_id.mul continuous_const))
  have hT_compact : IsCompact T := isCompact_Icc.of_isClosed_subset hT_closed Set.inter_subset_left
  have hf_cont : ContinuousOn (fun t : ℝ ↦ distInt (t * (v 0 : ℝ))) T :=
    (continuous_distInt.comp (continuous_id.mul continuous_const)).continuousOn
  rcases hT_compact.exists_isMaxOn hT_ne hf_cont with ⟨t_m, htm_mem, htm_max⟩
  have hmax_all : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (t_m * (v 0 : ℝ)) := by
    intro t ht
    have hmem : Int.fract t ∈ T :=
      ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩, hper t ht⟩
    have hle : distInt (Int.fract t * (v 0 : ℝ)) ≤ distInt (t_m * (v 0 : ℝ)) := htm_max hmem
    rwa [hper0 t] at hle
  have htm_pos : 0 < distInt (t_m * (v 0 : ℝ)) :=
    lt_of_lt_of_le ht₂_pos (hmax_all t₂ ht₂_tail)
  have htm_lt : distInt (t_m * (v 0 : ℝ)) < 1 / 6 := by
    by_contra hge; push Not at hge
    apply hempty t_m; intro i
    refine Fin.cases hge (fun j ↦ htm_mem.2 j) i
  -- Replace `t_m` by `-t_m` if `Int.fract (t_m * v 0) > 5 / 6` so `Int.fract (t₀ * v 0) ∈ (0, 1 / 6)`.
  let t₀ : ℝ := if Int.fract (t_m * (v 0 : ℝ)) < 1 / 6 then t_m else -t_m
  have ht₀_tail : SafeTail v t₀ := by
    intro j; dsimp [t₀]; split_ifs
    · exact htm_mem.2 j
    · rw [show (-t_m) * (v j.succ : ℝ) = -(t_m * (v j.succ : ℝ)) by ring, distInt_neg]
      exact htm_mem.2 j
  have ht₀_eq0 : distInt (t₀ * (v 0 : ℝ)) = distInt (t_m * (v 0 : ℝ)) := by
    dsimp [t₀]; split_ifs
    · rfl
    · rw [show (-t_m) * (v 0 : ℝ) = -(t_m * (v 0 : ℝ)) by ring, distInt_neg]
  have ht₀_max : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (t₀ * (v 0 : ℝ)) := by
    intro t ht; rw [ht₀_eq0]; exact hmax_all t ht
  have ht₀_fr : 0 < Int.fract (t₀ * (v 0 : ℝ)) ∧ Int.fract (t₀ * (v 0 : ℝ)) < 1 / 6 := by
    have hfr_nz : Int.fract (t_m * (v 0 : ℝ)) ≠ 0 := (distInt_pos_iff_fract _).mp htm_pos
    dsimp [t₀]
    split_ifs with hlt
    · exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) hfr_nz.symm, hlt⟩
    · rcases (distInt_lt_iff (t_m * (v 0 : ℝ)) (1 / 6)).mp htm_lt with h1 | h2
      · exact absurd h1 hlt
      · change 1 - 1 / 6 < Int.fract (t_m * (v 0 : ℝ)) at h2
        have hneg : Int.fract ((-t_m) * (v 0 : ℝ)) = 1 - Int.fract (t_m * (v 0 : ℝ)) := by
          rw [show (-t_m) * (v 0 : ℝ) = -(t_m * (v 0 : ℝ)) by ring, Int.fract_neg hfr_nz]
        rw [hneg]
        exact ⟨by linarith [Int.fract_lt_one (t_m * (v 0 : ℝ))], by linarith⟩
  rcases exists_active_five_sixths_of_max hv ht₀_tail ht₀_max ht₀_fr.1 ht₀_fr.2 with ⟨j₀, hj₀⟩
  exact ⟨t₀, j₀, ht₀_tail, ht₀_max, ht₀_fr.1, ht₀_fr.2, hj₀⟩

private lemma maximizer_contra_mul {v : Fin 5 → ℕ}
    (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    {t₀ : ℝ}
    (hmax : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (t₀ * (v 0 : ℝ)))
    (ht₀_pos : 0 < Int.fract (t₀ * (v 0 : ℝ)))
    (ht₀_lt : Int.fract (t₀ * (v 0 : ℝ)) < 1 / 6)
    {s : ℝ} (hs_tail : SafeTail v s)
    {m : ℕ} (hm2 : 2 ≤ m) (hm5 : m ≤ 5)
    (hs0_eq : distInt (s * (v 0 : ℝ)) = distInt ((m : ℝ) * (t₀ * (v 0 : ℝ)))) : False := by
  set y0 := Int.fract (t₀ * (v 0 : ℝ))
  have hd0 : distInt (t₀ * (v 0 : ℝ)) = y0 := min_eq_left (by linarith)
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm5R : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
  have hmy_pos : 0 < (m : ℝ) * y0 := by nlinarith
  have hmy_lt : (m : ℝ) * y0 < 5 / 6 := by nlinarith
  have hds : distInt (s * (v 0 : ℝ)) = distInt ((m : ℝ) * y0) := by
    rw [hs0_eq, distInt_mul_nat_eq_mul_fract]
  by_cases hge : 1 / 6 ≤ (m : ℝ) * y0
  · have hs0_safe : 1 / 6 ≤ distInt (s * (v 0 : ℝ)) := by
      rw [hds]; exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    apply hempty s; intro i
    exact Fin.cases hs0_safe (fun j ↦ hs_tail j) i
  · push Not at hge
    have hs0_val : distInt (s * (v 0 : ℝ)) = (m : ℝ) * y0 := by
      rw [hds]
      have hfl : ⌊(m : ℝ) * y0⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      unfold distInt; rw [Int.fract, hfl]; simp only [Int.cast_zero, sub_zero]
      exact min_eq_left (by linarith)
    have hle := hmax s hs_tail
    rw [hs0_val, hd0] at hle
    nlinarith

private lemma maximizer_contra_shift {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (h60 : 6 ∣ v 0)
    {t₀ : ℝ}
    (hmax : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (t₀ * (v 0 : ℝ)))
    (ht₀_pos : 0 < Int.fract (t₀ * (v 0 : ℝ)))
    (ht₀_lt : Int.fract (t₀ * (v 0 : ℝ)) < 1 / 6)
    {q : ℤ} {j₀ : Fin 4}
    (hj₀_lo : 1 / 6 ≤ Int.fract ((t₀ + (q : ℝ) / 6) * (v j₀.succ : ℝ)))
    (hj₀_hi : Int.fract ((t₀ + (q : ℝ) / 6) * (v j₀.succ : ℝ)) < 5 / 6)
    (hothers : ∀ j : Fin 4, j ≠ j₀ → 1 / 6 < distInt ((t₀ + (q : ℝ) / 6) * (v j.succ : ℝ))) :
    False := by
  set s := t₀ + (q : ℝ) / 6
  have hs0_fr : Int.fract (s * (v 0 : ℝ)) = Int.fract (t₀ * (v 0 : ℝ)) := by
    rcases h60 with ⟨k, hk⟩
    have heq : s * (v 0 : ℝ) = t₀ * (v 0 : ℝ) + ((q * (k : ℤ) : ℤ) : ℝ) := by
      dsimp [s]; rw [hk]; push_cast; ring
    rw [heq, Int.fract_add_intCast]
  have hs0_dist : distInt (s * (v 0 : ℝ)) = distInt (t₀ * (v 0 : ℝ)) := by
    unfold distInt; rw [hs0_fr]
  have hs_tail : SafeTail v s := by
    intro j
    by_cases hjj : j = j₀
    · rw [hjj]; rw [distInt_ge_iff]; exact ⟨hj₀_lo, by linarith⟩
    · exact le_of_lt (hothers j hjj)
  have hs_max : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (s * (v 0 : ℝ)) := by
    intro t ht; rw [hs0_dist]; exact hmax t ht
  rcases exists_active_five_sixths_of_max hv hs_tail hs_max
      (by rwa [hs0_fr]) (by rwa [hs0_fr]) with ⟨j, hj⟩
  by_cases hjj : j = j₀
  · rw [hjj] at hj; linarith
  · have hgt := (distInt_gt_iff (s * (v j.succ : ℝ)) (1 / 6)).mp (hothers j hjj)
    linarith [hgt.2]

private lemma mod6_sign_of_odd {u : ℕ} (hn3 : ¬ 3 ∣ u) (ho : ¬ 2 ∣ u) :
    ∃ (q e : ℤ), (e = 1 ∨ e = -1) ∧ (u : ℤ) = 6 * q + e := by
  have h1 : u % 3 ≠ 0 := fun h ↦ hn3 (Nat.dvd_of_mod_eq_zero h)
  have h2 : u % 2 ≠ 0 := fun h ↦ ho (Nat.dvd_of_mod_eq_zero h)
  have hm : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases hm with h | h
  · exact ⟨(u / 6 : ℕ), 1, Or.inl rfl, by omega⟩
  · exact ⟨(u / 6 : ℕ) + 1, -1, Or.inr rfl, by omega⟩

private lemma mod6_sign_of_even {u : ℕ} (hn3 : ¬ 3 ∣ u) (he : 2 ∣ u) :
    ∃ (q e : ℤ), (e = 2 ∨ e = -2) ∧ (u : ℤ) = 6 * q + e := by
  have h1 : u % 3 ≠ 0 := fun h ↦ hn3 (Nat.dvd_of_mod_eq_zero h)
  have h2 : u % 2 = 0 := Nat.mod_eq_zero_of_dvd he
  have hm : u % 6 = 2 ∨ u % 6 = 4 := by omega
  rcases hm with h | h
  · exact ⟨(u / 6 : ℕ), 2, Or.inl rfl, by omega⟩
  · exact ⟨(u / 6 : ℕ) + 1, -2, Or.inr rfl, by omega⟩

private lemma distInt_mul_add_div6 (t : ℝ) (m : ℕ) (l q e : ℤ) {u : ℕ}
    (hu : (u : ℤ) = 6 * q + e) :
    distInt (((m : ℝ) * t + (l : ℝ) / 6) * (u : ℝ)) =
      distInt ((m : ℝ) * (t * (u : ℝ)) + ((e * l : ℤ) : ℝ) / 6) := by
  have huR : (u : ℝ) = 6 * (q : ℝ) + (e : ℝ) := by exact_mod_cast hu
  have heq : ((m : ℝ) * t + (l : ℝ) / 6) * (u : ℝ) =
      ((m : ℝ) * (t * (u : ℝ)) + ((e * l : ℤ) : ℝ) / 6) + ((q * l : ℤ) : ℝ) := by
    rw [huR]; push_cast; ring
  rw [heq, distInt_add_int]

/-- **Renault Proposition 5.4**: Unique even speed (`6 ∣ v 0`, `¬ 3 ∣ v 1..4`, `¬ 2 ∣ v 1..4`)
cannot have `∀ t, ¬ Safe6 v t`. -/
lemma renault_prop_5_4 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h60 : 6 ∣ v 0) (hn : ∀ j : Fin 4, ¬ 3 ∣ v j.succ) (ho : ∀ j : Fin 4, ¬ 2 ∣ v j.succ) :
    False := by
  rcases exists_renault_maximizer hv hempty with
    ⟨t₀, j₀, _, hmax, ht₀_pos, ht₀_lt, hj₀_56⟩
  let p4 : Fin 4 ≃ Fin 4 := Equiv.swap 0 j₀
  let σ : Fin 5 → Fin 5 := Fin.cases 0 (fun j ↦ (p4 j).succ)
  have hσ_idem : ∀ i : Fin 5, σ (σ i) = i := by
    intro i; refine Fin.cases rfl (fun j ↦ ?_) i
    dsimp [σ]; rw [Equiv.swap_apply_self]
  let e5 : Fin 5 ≃ Fin 5 := ⟨σ, σ, hσ_idem, hσ_idem⟩
  let w : Fin 5 → ℕ := v ∘ e5
  have hw : ∀ i, 0 < w i := fun i ↦ hv (e5 i)
  have hw_emp : ∀ t : ℝ, ¬ Safe6 w t := fun t ht ↦ hempty t (fun i ↦ by simpa [w] using ht (e5.symm i))
  have hw0 : w 0 = v 0 := rfl
  have hw60 : 6 ∣ w 0 := hw0 ▸ h60
  have hwn : ∀ j : Fin 4, ¬ 3 ∣ w j.succ := fun j ↦ hn (p4 j)
  have hwo : ∀ j : Fin 4, ¬ 2 ∣ w j.succ := fun j ↦ ho (p4 j)
  have hw_max : ∀ t : ℝ, SafeTail w t → distInt (t * (w 0 : ℝ)) ≤ distInt (t₀ * (w 0 : ℝ)) := by
    intro t ht; rw [hw0]
    exact hmax t (fun j ↦ by simpa [w, e5, σ, p4] using ht (p4 j))
  have hw1_56 : Int.fract (t₀ * (w 1 : ℝ)) = 5 / 6 := by
    have : w 1 = v j₀.succ := by
      change v (Fin.cases 0 (fun j ↦ (p4 j).succ) (Fin.succ 0)) = v j₀.succ
      rw [Fin.cases_succ]; dsimp [p4]; rw [Equiv.swap_apply_left]
    rw [this]; exact hj₀_56
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 1 from hwn 0) (show ¬ 2 ∣ w 1 from hwo 0) with ⟨q1, e1, he1, hq1⟩
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 2 from hwn 1) (show ¬ 2 ∣ w 2 from hwo 1) with ⟨q2, e2, he2, hq2⟩
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 3 from hwn 2) (show ¬ 2 ∣ w 3 from hwo 2) with ⟨q3, e3, he3, hq3⟩
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 4 from hwn 3) (show ¬ 2 ∣ w 4 from hwo 3) with ⟨q4, e4, he4, hq4⟩
  set t₁ : ℝ := t₀ + (e1 : ℝ) / 6
  have ht₁_w1_int : ∃ z1 : ℤ, t₁ * (w 1 : ℝ) = (z1 : ℝ) := by
    refine ⟨⌊t₀ * (w 1 : ℝ)⌋ + e1 * q1 + 1, ?_⟩
    have hfl := Int.floor_add_fract (t₀ * (w 1 : ℝ))
    rw [hw1_56] at hfl
    have hw1R : (w 1 : ℝ) = 6 * (q1 : ℝ) + (e1 : ℝ) := by exact_mod_cast hq1
    have he1_sq : (e1 : ℝ) * (e1 : ℝ) = 1 := by rcases he1 with rfl | rfl <;> norm_num
    have hmul1 : ((e1 : ℝ) / 6) * (w 1 : ℝ) = (e1 : ℝ) * (q1 : ℝ) + 1 / 6 := by rw [hw1R]; nlinarith [he1_sq]
    dsimp [t₁]; rw [add_mul, hmul1]; push_cast; linarith
  rcases ht₁_w1_int with ⟨z1, hz1⟩
  rcases renault_lemma_5_2_3 he1 he2 he3 he4
      (t₁ * (w 2 : ℝ)) (t₁ * (w 3 : ℝ)) (t₁ * (w 4 : ℝ)) with ⟨m, lNat, strict, hcand⟩
  set l : ℤ := (lNat : ℤ)
  set s : ℝ := (m : ℝ) * t₁ + (l : ℝ) / 6
  cases strict
  · dsimp at hcand
    rcases hcand with ⟨⟨hm2, hm5⟩, ⟨hl1, hl5⟩, hc2, hc3, hc4⟩
    have hs1 : 1 / 6 ≤ distInt (s * (w 1 : ℝ)) := by
      rw [distInt_mul_add_div6 t₁ m l q1 e1 hq1, hz1]
      have heq : (m : ℝ) * (z1 : ℝ) + ((e1 * l : ℤ) : ℝ) / 6 =
          ((e1 * l : ℤ) : ℝ) / 6 + (((m : ℤ) * z1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq, distInt_add_int]
      have hl1R : (1 : ℝ) ≤ (l : ℝ) := by dsimp [l]; exact_mod_cast hl1
      have hl5R : (l : ℝ) ≤ 5 := by dsimp [l]; exact_mod_cast hl5
      rcases he1 with rfl | rfl
      · push_cast; exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      · push_cast; exact distInt_ge_of_mem_Icc_shift _ (-1) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have hs2 : 1 / 6 ≤ distInt (s * (w 2 : ℝ)) := by rw [distInt_mul_add_div6 t₁ m l q2 e2 hq2]; exact hc2
    have hs3 : 1 / 6 ≤ distInt (s * (w 3 : ℝ)) := by rw [distInt_mul_add_div6 t₁ m l q3 e3 hq3]; exact hc3
    have hs4 : 1 / 6 ≤ distInt (s * (w 4 : ℝ)) := by rw [distInt_mul_add_div6 t₁ m l q4 e4 hq4]; exact hc4
    have hs_tail : SafeTail w s := by intro j; fin_cases j <;> assumption
    have hs0_eq : distInt (s * (w 0 : ℝ)) = distInt ((m : ℝ) * (t₀ * (w 0 : ℝ))) := by
      rcases hw60 with ⟨k0, hk0⟩
      have heq : s * (w 0 : ℝ) =
          (m : ℝ) * (t₀ * (w 0 : ℝ)) + ((((m : ℤ) * e1 + l) * (k0 : ℤ) : ℤ) : ℝ) := by
        dsimp [s, t₁]; rw [hk0]; push_cast; ring
      rw [heq, distInt_add_int]
    exact maximizer_contra_mul hw_emp hw_max (hw0 ▸ ht₀_pos) (hw0 ▸ ht₀_lt) hs_tail hm2 hm5 hs0_eq
  · dsimp at hcand
    rcases hcand with ⟨hm1, ⟨hr_lo, hr_hi⟩, hc2, hc3, hc4⟩
    have hs_eq : s = t₀ + ((e1 + l : ℤ) : ℝ) / 6 := by dsimp [s, t₁]; rw [hm1]; push_cast; ring
    have hw1_fr : 1 / 6 ≤ Int.fract ((t₀ + ((e1 + l : ℤ) : ℝ) / 6) * (w 1 : ℝ)) ∧
        Int.fract ((t₀ + ((e1 + l : ℤ) : ℝ) / 6) * (w 1 : ℝ)) < 5 / 6 := by
      rw [← hs_eq]
      let r6 : ℤ := (e1 * l) % 6
      have hr6_lo : (1 : ℝ) ≤ (r6 : ℝ) := by exact_mod_cast hr_lo
      have hr6_hi : (r6 : ℝ) ≤ 4 := by exact_mod_cast hr_hi
      have hdiv6 : e1 * l = 6 * ((e1 * l) / 6) + r6 := (Int.mul_ediv_add_emod _ _).symm
      have hdiv6R : ((e1 * l : ℤ) : ℝ) = 6 * (((e1 * l) / 6 : ℤ) : ℝ) + (r6 : ℝ) := by exact_mod_cast hdiv6
      have heq : s * (w 1 : ℝ) = (r6 : ℝ) / 6 + ((z1 + q1 * l + (e1 * l) / 6 : ℤ) : ℝ) := by
        have hw1R : (w 1 : ℝ) = 6 * (q1 : ℝ) + (e1 : ℝ) := by exact_mod_cast hq1
        have h1 : s * (w 1 : ℝ) = t₁ * (w 1 : ℝ) + (l : ℝ) / 6 * (w 1 : ℝ) := by
          dsimp [s]; rw [hm1]; ring
        rw [h1, hz1]; conv_lhs => rw [hw1R]
        push_cast at hdiv6R ⊢; linarith
      rw [heq, Int.fract_add_intCast]
      have hfl : ⌊(r6 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [Int.fract, hfl]; push_cast; exact ⟨by linarith, by linarith⟩
    have hothers : ∀ j : Fin 4, j ≠ 0 → 1 / 6 < distInt ((t₀ + ((e1 + l : ℤ) : ℝ) / 6) * (w j.succ : ℝ)) := by
      intro j hj0; rw [← hs_eq]
      fin_cases j
      · exact absurd rfl hj0
      · change 1 / 6 < distInt (s * (w 2 : ℝ)); rw [distInt_mul_add_div6 t₁ m l q2 e2 hq2]; exact hc2
      · change 1 / 6 < distInt (s * (w 3 : ℝ)); rw [distInt_mul_add_div6 t₁ m l q3 e3 hq3]; exact hc3
      · change 1 / 6 < distInt (s * (w 4 : ℝ)); rw [distInt_mul_add_div6 t₁ m l q4 e4 hq4]; exact hc4
    exact maximizer_contra_shift (j₀ := 0) hw hw60 hw_max (hw0 ▸ ht₀_pos) (hw0 ▸ ht₀_lt) hw1_fr.1 hw1_fr.2 hothers

private lemma renault_prop_6_6_case2 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h60 : 6 ∣ v 0) (hn : ∀ j : Fin 4, ¬ 3 ∣ v j.succ)
    (ho2 : ¬ 2 ∣ v 2) (ho3 : ¬ 2 ∣ v 3) (ho4 : ¬ 2 ∣ v 4)
    {t₀ : ℝ} {j₀ : Fin 4} (hj₀_zero : j₀ ≠ 0)
    (hmax : ∀ t : ℝ, SafeTail v t → distInt (t * (v 0 : ℝ)) ≤ distInt (t₀ * (v 0 : ℝ)))
    (ht₀_pos : 0 < Int.fract (t₀ * (v 0 : ℝ)))
    (ht₀_lt : Int.fract (t₀ * (v 0 : ℝ)) < 1 / 6)
    (hj₀_56 : Int.fract (t₀ * (v j₀.succ : ℝ)) = 5 / 6)
    {q1 e1 : ℤ} (he1 : e1 = 2 ∨ e1 = -2) (hq1 : (v 1 : ℤ) = 6 * q1 + e1) : False := by
  let p4 : Fin 4 ≃ Fin 4 := Equiv.swap 1 j₀
  have hp4_0 : p4 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj₀_zero)
  let σ : Fin 5 → Fin 5 := Fin.cases 0 (fun j ↦ (p4 j).succ)
  have hσ_idem : ∀ i : Fin 5, σ (σ i) = i := by
    intro i; refine Fin.cases rfl (fun j ↦ ?_) i
    dsimp [σ]; rw [Equiv.swap_apply_self]
  let e5 : Fin 5 ≃ Fin 5 := ⟨σ, σ, hσ_idem, hσ_idem⟩
  let w : Fin 5 → ℕ := v ∘ e5
  have hw : ∀ i, 0 < w i := fun i ↦ hv (e5 i)
  have hw_emp : ∀ t : ℝ, ¬ Safe6 w t := fun t ht ↦ hempty t (fun i ↦ by simpa [w] using ht (e5.symm i))
  have hw0 : w 0 = v 0 := rfl
  have hw1 : w 1 = v 1 := by
    change v (Fin.cases 0 (fun j ↦ (p4 j).succ) (Fin.succ 0)) = v 1
    rw [Fin.cases_succ, hp4_0]; rfl
  have hw60 : 6 ∣ w 0 := hw0 ▸ h60
  have hwn : ∀ j : Fin 4, ¬ 3 ∣ w j.succ := fun j ↦ hn (p4 j)
  have ho_all : ∀ j : Fin 4, j ≠ 0 → ¬ 2 ∣ v j.succ := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · exact ho2
    · exact ho3
    · exact ho4
  have hwo2 : ¬ 2 ∣ w 2 := ho_all (p4 1) (by dsimp [p4]; rw [Equiv.swap_apply_left]; exact hj₀_zero)
  have hwo3 : ¬ 2 ∣ w 3 := ho_all (p4 2) (by
    intro h; have := p4.injective (h.trans hp4_0.symm); exact absurd this (by decide))
  have hwo4 : ¬ 2 ∣ w 4 := ho_all (p4 3) (by
    intro h; have := p4.injective (h.trans hp4_0.symm); exact absurd this (by decide))
  have hw_max : ∀ t : ℝ, SafeTail w t → distInt (t * (w 0 : ℝ)) ≤ distInt (t₀ * (w 0 : ℝ)) := by
    intro t ht; rw [hw0]
    exact hmax t (fun j ↦ by simpa [w, e5, σ, p4] using ht (p4 j))
  have hw2_56 : Int.fract (t₀ * (w 2 : ℝ)) = 5 / 6 := by
    have : w 2 = v j₀.succ := by
      change v (Fin.cases 0 (fun j ↦ (p4 j).succ) (Fin.succ 1)) = v j₀.succ
      rw [Fin.cases_succ]; dsimp [p4]; rw [Equiv.swap_apply_left]
    rw [this]; exact hj₀_56
  have hq1w : (w 1 : ℤ) = 6 * q1 + e1 := hw1 ▸ hq1
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 2 from hwn 1) hwo2 with ⟨q2, e2, he2, hq2⟩
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 3 from hwn 2) hwo3 with ⟨q3, e3, he3, hq3⟩
  rcases mod6_sign_of_odd (show ¬ 3 ∣ w 4 from hwn 3) hwo4 with ⟨q4, e4, he4, hq4⟩
  set t₁ : ℝ := t₀ + (e2 : ℝ) / 6
  have ht₁_w2_int : ∃ z2 : ℤ, t₁ * (w 2 : ℝ) = (z2 : ℝ) := by
    refine ⟨⌊t₀ * (w 2 : ℝ)⌋ + e2 * q2 + 1, ?_⟩
    have hfl := Int.floor_add_fract (t₀ * (w 2 : ℝ))
    rw [hw2_56] at hfl
    have hw2R : (w 2 : ℝ) = 6 * (q2 : ℝ) + (e2 : ℝ) := by exact_mod_cast hq2
    have he2_sq : (e2 : ℝ) * (e2 : ℝ) = 1 := by rcases he2 with rfl | rfl <;> norm_num
    have hmul2 : ((e2 : ℝ) / 6) * (w 2 : ℝ) = (e2 : ℝ) * (q2 : ℝ) + 1 / 6 := by rw [hw2R]; nlinarith [he2_sq]
    dsimp [t₁]; rw [add_mul, hmul2]; push_cast; linarith
  rcases ht₁_w2_int with ⟨z2, hz2⟩
  rcases renault_lemma_6_2_3 he2 he1 he3 he4
      (t₁ * (w 1 : ℝ)) (t₁ * (w 3 : ℝ)) (t₁ * (w 4 : ℝ)) with ⟨m, lNat, strict, hcand⟩
  set l : ℤ := (lNat : ℤ)
  set s : ℝ := (m : ℝ) * t₁ + (l : ℝ) / 6
  cases strict
  · dsimp at hcand
    rcases hcand with ⟨⟨hm2, hm5⟩, ⟨hl1, hl5⟩, hc1, hc3, hc4⟩
    have hs2 : 1 / 6 ≤ distInt (s * (w 2 : ℝ)) := by
      rw [distInt_mul_add_div6 t₁ m l q2 e2 hq2, hz2]
      have heq : (m : ℝ) * (z2 : ℝ) + ((e2 * l : ℤ) : ℝ) / 6 =
          ((e2 * l : ℤ) : ℝ) / 6 + (((m : ℤ) * z2 : ℤ) : ℝ) := by push_cast; ring
      rw [heq, distInt_add_int]
      have hl1R : (1 : ℝ) ≤ (l : ℝ) := by dsimp [l]; exact_mod_cast hl1
      have hl5R : (l : ℝ) ≤ 5 := by dsimp [l]; exact_mod_cast hl5
      rcases he2 with rfl | rfl
      · push_cast; exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      · push_cast; exact distInt_ge_of_mem_Icc_shift _ (-1) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
    have hs1 : 1 / 6 ≤ distInt (s * (w 1 : ℝ)) := by rw [distInt_mul_add_div6 t₁ m l q1 e1 hq1w]; exact hc1
    have hs3 : 1 / 6 ≤ distInt (s * (w 3 : ℝ)) := by rw [distInt_mul_add_div6 t₁ m l q3 e3 hq3]; exact hc3
    have hs4 : 1 / 6 ≤ distInt (s * (w 4 : ℝ)) := by rw [distInt_mul_add_div6 t₁ m l q4 e4 hq4]; exact hc4
    have hs_tail : SafeTail w s := by intro j; fin_cases j <;> assumption
    have hs0_eq : distInt (s * (w 0 : ℝ)) = distInt ((m : ℝ) * (t₀ * (w 0 : ℝ))) := by
      rcases hw60 with ⟨k0, hk0⟩
      have heq : s * (w 0 : ℝ) =
          (m : ℝ) * (t₀ * (w 0 : ℝ)) + ((((m : ℤ) * e2 + l) * (k0 : ℤ) : ℤ) : ℝ) := by
        dsimp [s, t₁]; rw [hk0]; push_cast; ring
      rw [heq, distInt_add_int]
    exact maximizer_contra_mul hw_emp hw_max (hw0 ▸ ht₀_pos) (hw0 ▸ ht₀_lt) hs_tail hm2 hm5 hs0_eq
  · dsimp at hcand
    rcases hcand with ⟨hm1, ⟨hr_lo, hr_hi⟩, hc1, hc3, hc4⟩
    have hs_eq : s = t₀ + ((e2 + l : ℤ) : ℝ) / 6 := by dsimp [s, t₁]; rw [hm1]; push_cast; ring
    have hw2_fr : 1 / 6 ≤ Int.fract ((t₀ + ((e2 + l : ℤ) : ℝ) / 6) * (w 2 : ℝ)) ∧
        Int.fract ((t₀ + ((e2 + l : ℤ) : ℝ) / 6) * (w 2 : ℝ)) < 5 / 6 := by
      rw [← hs_eq]
      let r6 : ℤ := (e2 * l) % 6
      have hr6_lo : (1 : ℝ) ≤ (r6 : ℝ) := by exact_mod_cast hr_lo
      have hr6_hi : (r6 : ℝ) ≤ 4 := by exact_mod_cast hr_hi
      have hdiv6 : e2 * l = 6 * ((e2 * l) / 6) + r6 := (Int.mul_ediv_add_emod _ _).symm
      have hdiv6R : ((e2 * l : ℤ) : ℝ) = 6 * (((e2 * l) / 6 : ℤ) : ℝ) + (r6 : ℝ) := by exact_mod_cast hdiv6
      have heq : s * (w 2 : ℝ) = (r6 : ℝ) / 6 + ((z2 + q2 * l + (e2 * l) / 6 : ℤ) : ℝ) := by
        have hw2R : (w 2 : ℝ) = 6 * (q2 : ℝ) + (e2 : ℝ) := by exact_mod_cast hq2
        have h1 : s * (w 2 : ℝ) = t₁ * (w 2 : ℝ) + (l : ℝ) / 6 * (w 2 : ℝ) := by
          dsimp [s]; rw [hm1]; ring
        rw [h1, hz2]; conv_lhs => rw [hw2R]
        push_cast at hdiv6R ⊢; linarith
      rw [heq, Int.fract_add_intCast]
      have hfl : ⌊(r6 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [Int.fract, hfl]; push_cast; exact ⟨by linarith, by linarith⟩
    have hothers : ∀ j : Fin 4, j ≠ 1 → 1 / 6 < distInt ((t₀ + ((e2 + l : ℤ) : ℝ) / 6) * (w j.succ : ℝ)) := by
      intro j hj1; rw [← hs_eq]
      fin_cases j
      · change 1 / 6 < distInt (s * (w 1 : ℝ)); rw [distInt_mul_add_div6 t₁ m l q1 e1 hq1w]; exact hc1
      · exact absurd rfl hj1
      · change 1 / 6 < distInt (s * (w 3 : ℝ)); rw [distInt_mul_add_div6 t₁ m l q3 e3 hq3]; exact hc3
      · change 1 / 6 < distInt (s * (w 4 : ℝ)); rw [distInt_mul_add_div6 t₁ m l q4 e4 hq4]; exact hc4
    exact maximizer_contra_shift (j₀ := 1) hw hw60 hw_max (hw0 ▸ ht₀_pos) (hw0 ▸ ht₀_lt) hw2_fr.1 hw2_fr.2 hothers

/-- **Renault Proposition 6.6**: Exactly two even speeds (`6 ∣ v 0`, `¬ 3 ∣ v 1..4`, `2 ∣ v 1`,
`¬ 2 ∣ v 2..4`) cannot have `∀ t, ¬ Safe6 v t`. -/
lemma renault_prop_6_6 {v : Fin 5 → ℕ} (hv : ∀ i, 0 < v i)
    (hempty : ∀ t : ℝ, ¬ Safe6 v t)
    (h60 : 6 ∣ v 0) (hn : ∀ j : Fin 4, ¬ 3 ∣ v j.succ)
    (h21 : 2 ∣ v 1) (ho2 : ¬ 2 ∣ v 2) (ho3 : ¬ 2 ∣ v 3) (ho4 : ¬ 2 ∣ v 4) :
    False := by
  rcases exists_renault_maximizer hv hempty with
    ⟨t₀, j₀, ht₀_tail, hmax, ht₀_pos, ht₀_lt, hj₀_56⟩
  rcases mod6_sign_of_even (show ¬ 3 ∣ v 1 from hn 0) h21 with ⟨q1, e1, he1, hq1⟩
  by_cases hj₀_zero : j₀ = 0
  · subst hj₀_zero
    change Int.fract (t₀ * (v 1 : ℝ)) = 5 / 6 at hj₀_56
    rcases mod6_sign_of_odd (show ¬ 3 ∣ v 2 from hn 1) ho2 with ⟨q2, e2, he2, hq2⟩
    rcases mod6_sign_of_odd (show ¬ 3 ∣ v 3 from hn 2) ho3 with ⟨q3, e3, he3, hq3⟩
    rcases mod6_sign_of_odd (show ¬ 3 ∣ v 4 from hn 3) ho4 with ⟨q4, e4, he4, hq4⟩
    rcases renault_lemma_6_5 he1 he2 he3 he4
        (ht₀_tail 1) (ht₀_tail 2) (ht₀_tail 3) with ⟨m, lNat, strict, hcand⟩
    set l : ℤ := (lNat : ℤ)
    set s : ℝ := (m : ℝ) * t₀ + (l : ℝ) / 6
    cases strict
    · dsimp at hcand
      rcases hcand with ⟨⟨hm2, hm5⟩, hne0, hc2, hc3, hc4⟩
      have hs1 : 1 / 6 ≤ distInt (s * (v 1 : ℝ)) := by
        rw [distInt_mul_add_div6 t₀ m l q1 e1 hq1]
        let r6 : ℤ := (5 * (m : ℤ) + e1 * l) % 6
        have hr6_lo : (1 : ℝ) ≤ (r6 : ℝ) := by
          have : 1 ≤ r6 := by
            have hnn : 0 ≤ r6 := Int.emod_nonneg _ (by norm_num)
            omega
          exact_mod_cast this
        have hr6_hi : (r6 : ℝ) ≤ 5 := by
          have : r6 ≤ 5 := by have := Int.emod_lt_of_pos (5 * (m : ℤ) + e1 * l) (by norm_num : (0 : ℤ) < 6); omega
          exact_mod_cast this
        have hdiv6 : 5 * (m : ℤ) + e1 * l = 6 * ((5 * (m : ℤ) + e1 * l) / 6) + r6 :=
          (Int.mul_ediv_add_emod _ _).symm
        have hdiv6R : 5 * (m : ℝ) + ((e1 * l : ℤ) : ℝ) =
            6 * (((5 * (m : ℤ) + e1 * l) / 6 : ℤ) : ℝ) + (r6 : ℝ) := by exact_mod_cast hdiv6
        have heq : (m : ℝ) * (t₀ * (v 1 : ℝ)) + ((e1 * l : ℤ) : ℝ) / 6 =
            (r6 : ℝ) / 6 + (((m : ℤ) * ⌊t₀ * (v 1 : ℝ)⌋ + (5 * (m : ℤ) + e1 * l) / 6 : ℤ) : ℝ) := by
          have hfl := Int.floor_add_fract (t₀ * (v 1 : ℝ))
          rw [hj₀_56] at hfl
          have hmfl : (m : ℝ) * (t₀ * (v 1 : ℝ)) = (m : ℝ) * (⌊t₀ * (v 1 : ℝ)⌋ : ℝ) + 5 * (m : ℝ) / 6 := by
            nlinarith
          rw [hmfl]; push_cast at hdiv6R ⊢; linarith
        rw [heq, distInt_add_int]
        exact distInt_ge_of_mem_Icc_shift _ 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
      have hs2 : 1 / 6 ≤ distInt (s * (v 2 : ℝ)) := by rw [distInt_mul_add_div6 t₀ m l q2 e2 hq2]; exact hc2
      have hs3 : 1 / 6 ≤ distInt (s * (v 3 : ℝ)) := by rw [distInt_mul_add_div6 t₀ m l q3 e3 hq3]; exact hc3
      have hs4 : 1 / 6 ≤ distInt (s * (v 4 : ℝ)) := by rw [distInt_mul_add_div6 t₀ m l q4 e4 hq4]; exact hc4
      have hs_tail : SafeTail v s := by intro j; fin_cases j <;> assumption
      have hs0_eq : distInt (s * (v 0 : ℝ)) = distInt ((m : ℝ) * (t₀ * (v 0 : ℝ))) := by
        rcases h60 with ⟨k0, hk0⟩
        have heq : s * (v 0 : ℝ) = (m : ℝ) * (t₀ * (v 0 : ℝ)) + ((l * (k0 : ℤ) : ℤ) : ℝ) := by
          dsimp [s]; rw [hk0]; push_cast; ring
        rw [heq, distInt_add_int]
      exact maximizer_contra_mul hempty hmax ht₀_pos ht₀_lt hs_tail hm2 hm5 hs0_eq
    · dsimp at hcand
      rcases hcand with ⟨hm1, ⟨hr_lo, hr_hi⟩, hc2, hc3, hc4⟩
      have hs_eq : s = t₀ + (l : ℝ) / 6 := by dsimp [s]; rw [hm1]; ring
      have hv1_fr : 1 / 6 ≤ Int.fract ((t₀ + (l : ℝ) / 6) * (v 1 : ℝ)) ∧
          Int.fract ((t₀ + (l : ℝ) / 6) * (v 1 : ℝ)) < 5 / 6 := by
        let r6 : ℤ := (5 + e1 * l) % 6
        have hr6_lo : (1 : ℝ) ≤ (r6 : ℝ) := by exact_mod_cast hr_lo
        have hr6_hi : (r6 : ℝ) ≤ 4 := by exact_mod_cast hr_hi
        have hdiv6 : 5 + e1 * l = 6 * ((5 + e1 * l) / 6) + r6 := (Int.mul_ediv_add_emod _ _).symm
        have hdiv6R : 5 + ((e1 * l : ℤ) : ℝ) = 6 * (((5 + e1 * l) / 6 : ℤ) : ℝ) + (r6 : ℝ) := by exact_mod_cast hdiv6
        have heq : (t₀ + (l : ℝ) / 6) * (v 1 : ℝ) = (r6 : ℝ) / 6 +
            ((⌊t₀ * (v 1 : ℝ)⌋ + q1 * l + (5 + e1 * l) / 6 : ℤ) : ℝ) := by
          have hfl := Int.floor_add_fract (t₀ * (v 1 : ℝ))
          rw [hj₀_56] at hfl
          have hv1R : (v 1 : ℝ) = 6 * (q1 : ℝ) + (e1 : ℝ) := by exact_mod_cast hq1
          rw [add_mul]; conv_lhs => arg 2; rw [hv1R]
          push_cast at hdiv6R ⊢; linarith
        rw [heq, Int.fract_add_intCast]
        have hfl : ⌊(r6 : ℝ) / 6⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [Int.fract, hfl]; push_cast; exact ⟨by linarith, by linarith⟩
      have hothers : ∀ j : Fin 4, j ≠ 0 → 1 / 6 < distInt ((t₀ + (l : ℝ) / 6) * (v j.succ : ℝ)) := by
        intro j hj0; rw [← hs_eq]
        fin_cases j
        · exact absurd rfl hj0
        · change 1 / 6 < distInt (s * (v 2 : ℝ)); rw [distInt_mul_add_div6 t₀ m l q2 e2 hq2]; exact hc2
        · change 1 / 6 < distInt (s * (v 3 : ℝ)); rw [distInt_mul_add_div6 t₀ m l q3 e3 hq3]; exact hc3
        · change 1 / 6 < distInt (s * (v 4 : ℝ)); rw [distInt_mul_add_div6 t₀ m l q4 e4 hq4]; exact hc4
      exact maximizer_contra_shift (j₀ := 0) hv h60 hmax ht₀_pos ht₀_lt hv1_fr.1 hv1_fr.2 hothers
  · exact renault_prop_6_6_case2 hv hempty h60 hn ho2 ho3 ho4 hj₀_zero hmax ht₀_pos ht₀_lt hj₀_56 he1 hq1

/-! ### Section 7: `LRC(5)`, Coalescing Reduction, and Codimension-`≤ 4` Subtorus Loneliness Bound -/

/-- **Five-Runner Lonely Runner Theorem (`LRC(5)`, Bohman–Holzman–Kleitman 2001 / Renault 2004)**:
for any five positive natural numbers `v : Fin 5 → ℕ`, there exists `t : ℝ` such that
`1 / 6 ≤ distInt (t * v i)` for all `i : Fin 5`. -/
theorem lonely_runner_five_nat (v : Fin 5 → ℕ) (hv : ∀ i : Fin 5, 0 < v i) :
    ∃ t : ℝ, ∀ i : Fin 5, 1 / 6 ≤ distInt (t * (v i : ℝ)) := by
  -- Reduce to `Finset.univ.gcd w = 1` by dividing by `g = Finset.univ.gcd v`.
  let g : ℕ := Finset.univ.gcd v
  have hg_dvd : ∀ i : Fin 5, g ∣ v i := fun i ↦ Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (hg_dvd 0) (hv 0)
  let w : Fin 5 → ℕ := fun i ↦ v i / g
  have hw_eq : ∀ i, v i = w i * g := fun i ↦ (Nat.div_mul_cancel (hg_dvd i)).symm
  have hw_pos : ∀ i, 0 < w i := by
    intro i; by_contra h0
    have : w i = 0 := by omega
    have hvi : v i = 0 := by rw [hw_eq i, this, zero_mul]
    exact ne_of_gt (hv i) hvi
  have hw_gcd : Finset.univ.gcd w = 1 := by
    let d := Finset.univ.gcd w
    have hd_g : d * g ∣ g := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      rw [hw_eq i]
      exact Nat.mul_dvd_mul_right (Finset.gcd_dvd (Finset.mem_univ i)) g
    have hd1 : d ∣ 1 := by
      rcases hd_g with ⟨k, hk⟩
      have : g * 1 = g * (d * k) := by linarith
      exact ⟨k, (Nat.mul_right_inj (ne_of_gt hg_pos)).mp this⟩
    exact Nat.dvd_one.mp hd1
  suffices hex_w : ∃ t : ℝ, Safe6 w t by
    rcases hex_w with ⟨t, ht⟩
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    refine ⟨t / (g : ℝ), fun i ↦ ?_⟩
    have : (t / (g : ℝ)) * (v i : ℝ) = t * (w i : ℝ) := by
      rw [hw_eq i]; push_cast; field_simp [ne_of_gt hgR]
    rw [this]; exact ht i
  by_cases h3_ge2 : 2 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ 3 ∣ w i)).card
  · exact renault_prop_3_1 hw_pos hw_gcd h3_ge2
  · by_contra hempty; push Not at hempty
    -- Unique multiple of `6` (and unique multiple of `3`)!
    have h6_ge1 := (renault_lemma_2_1 hw_pos hw_gcd hempty (l := 6) (by norm_num) (by norm_num)).1
    rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h6_ge1) with ⟨i₀, hi₀_mem⟩
    have h6_i₀ : 6 ∣ w i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have h3_i₀ : 3 ∣ w i₀ := dvd_trans (by norm_num) h6_i₀
    have hn3_ne : ∀ i : Fin 5, i ≠ i₀ → ¬ 3 ∣ w i := by
      intro i hi h3i
      have hge2 : 2 ≤ (Finset.univ.filter (fun j : Fin 5 ↦ 3 ∣ w j)).card :=
        Finset.one_lt_card.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3i⟩,
           i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h3_i₀⟩, hi⟩
      exact h3_ge2 hge2
    -- Swap `0` and `i₀` so `6 ∣ u 0` and `¬ 3 ∣ u j.succ` for all `j : Fin 4`!
    let p0 := Equiv.swap (0 : Fin 5) i₀
    let u : Fin 5 → ℕ := w ∘ p0
    have hu_pos : ∀ i, 0 < u i := fun i ↦ hw_pos (p0 i)
    have hu_gcd : Finset.univ.gcd u = 1 := by
      apply Nat.dvd_one.mp; rw [← hw_gcd]
      refine Finset.dvd_gcd fun i _ ↦ ?_
      simpa [u] using Finset.gcd_dvd (f := u) (Finset.mem_univ (p0.symm i))
    have hu_emp : ∀ t : ℝ, ¬ Safe6 u t := fun t ht ↦ hempty t (fun i ↦ by simpa [u] using ht (p0.symm i))
    have hu60 : 6 ∣ u 0 := by simpa [u, p0] using h6_i₀
    have hun : ∀ j : Fin 4, ¬ 3 ∣ u j.succ := by
      intro j
      have hne : p0 j.succ ≠ i₀ := by
        intro h; have := p0.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm)
        exact Fin.succ_ne_zero j this
      exact hn3_ne (p0 j.succ) hne
    -- Count even speeds among `u 1, u 2, u 3, u 4` (`E ⊆ Fin 4`): `E.card ≤ 2` by Lemma 2.1 (`l = 2`)!
    let E : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 ↦ 2 ∣ u j.succ)
    let O : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 ↦ ¬ 2 ∣ u j.succ)
    have hEO_sum : E.card + O.card = 4 := by
      simpa [E, O] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (p := fun j : Fin 4 ↦ 2 ∣ u j.succ)
    have hE_le2 : E.card ≤ 2 := by
      have h2_le3 := (renault_lemma_2_1 hu_pos hu_gcd hu_emp (l := 2) (by norm_num) (by norm_num)).2
      let f : Fin 4 ↪ Fin 5 := ⟨Fin.succ, Fin.succ_injective 4⟩
      have hsub : insert (0 : Fin 5) (E.map f) ⊆ Finset.univ.filter (fun i : Fin 5 ↦ 2 ∣ u i) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmem
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ 0, dvd_trans (by norm_num) hu60⟩
        · rcases Finset.mem_map.mp hmem with ⟨j, hjE, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j.succ, (Finset.mem_filter.mp hjE).2⟩
      have h0_not : (0 : Fin 5) ∉ E.map f := by
        intro hmem; rcases Finset.mem_map.mp hmem with ⟨j, _, hj0⟩
        exact Fin.succ_ne_zero j hj0
      have hcard_ins : (insert (0 : Fin 5) (E.map f)).card = 1 + E.card := by
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]; omega
      have hle := Finset.card_le_card hsub
      omega
    -- Permute `Fin 4` so `E` comes first (`0..E.card-1`) and `O` comes after (`E.card..3`)!
    let eE := E.equivFin
    let eO := O.equivFin
    let τ : Fin 4 → Fin 4 := fun k ↦
      if h : k.val < E.card then (eE.symm ⟨k.val, h⟩).val
      else (eO.symm ⟨k.val - E.card, by omega⟩).val
    have hτ_inj : Function.Injective τ := by
      intro a b hab; dsimp [τ] at hab
      split_ifs at hab with ha hb hb
      · have h1 : eE.symm ⟨a.val, ha⟩ = eE.symm ⟨b.val, hb⟩ := Subtype.ext hab
        exact Fin.ext (congrArg (fun x : Fin E.card ↦ x.val) (eE.symm.injective h1))
      · have h1 := (Finset.mem_filter.mp (show (eE.symm ⟨a.val, ha⟩).val ∈ E from (eE.symm ⟨a.val, ha⟩).2)).2
        have h2 := (Finset.mem_filter.mp (show (eO.symm ⟨b.val - E.card, by omega⟩).val ∈ O from (eO.symm ⟨b.val - E.card, by omega⟩).2)).2
        rw [hab] at h1; exact absurd h1 h2
      · have h1 := (Finset.mem_filter.mp (show (eO.symm ⟨a.val - E.card, by omega⟩).val ∈ O from (eO.symm ⟨a.val - E.card, by omega⟩).2)).2
        have h2 := (Finset.mem_filter.mp (show (eE.symm ⟨b.val, hb⟩).val ∈ E from (eE.symm ⟨b.val, hb⟩).2)).2
        rw [hab] at h1; exact absurd h2 h1
      · have h1 : eO.symm ⟨a.val - E.card, by omega⟩ = eO.symm ⟨b.val - E.card, by omega⟩ := Subtype.ext hab
        have h3 := congrArg (fun x : Fin O.card ↦ x.val) (eO.symm.injective h1)
        dsimp at h3; exact Fin.ext (by omega)
    let e4 : Fin 4 ≃ Fin 4 := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
    let σ5 : Fin 5 → Fin 5 := Fin.cases 0 (fun j ↦ (e4 j).succ)
    have hσ5_inj : Function.Injective σ5 := by
      intro a b
      refine Fin.cases ?_ (fun ja ↦ ?_) a <;> refine Fin.cases ?_ (fun jb ↦ ?_) b
      · intro _; rfl
      · intro h; dsimp [σ5] at h; exact absurd h.symm (Fin.succ_ne_zero _)
      · intro h; dsimp [σ5] at h; exact absurd h (Fin.succ_ne_zero _)
      · intro h; dsimp [σ5] at h; exact congrArg Fin.succ (e4.injective (Fin.succ_inj.mp h))
    let p5 : Fin 5 ≃ Fin 5 := Equiv.ofBijective σ5 (Finite.injective_iff_bijective.mp hσ5_inj)
    let z : Fin 5 → ℕ := u ∘ p5
    have hz_pos : ∀ i, 0 < z i := fun i ↦ hu_pos (p5 i)
    have hz_emp : ∀ t : ℝ, ¬ Safe6 z t := fun t ht ↦ hu_emp t (fun i ↦ by simpa [z] using ht (p5.symm i))
    have hz60 : 6 ∣ z 0 := hu60
    have hzn : ∀ j : Fin 4, ¬ 3 ∣ z j.succ := fun j ↦ hun (e4 j)
    have hz_even : ∀ (j : Fin 4) (h : j.val < E.card), 2 ∣ z j.succ := by
      intro j h
      have hval : e4 j = (eE.symm ⟨j.val, h⟩).val := by show τ j = _; unfold τ; simp [h]
      change 2 ∣ u (e4 j).succ
      rw [hval]
      exact (Finset.mem_filter.mp (eE.symm ⟨j.val, h⟩).2).2
    have hz_odd : ∀ (j : Fin 4) (h : ¬ j.val < E.card), ¬ 2 ∣ z j.succ := by
      intro j h
      have hval : e4 j = (eO.symm ⟨j.val - E.card, by omega⟩).val := by show τ j = _; unfold τ; simp [h]
      change ¬ 2 ∣ u (e4 j).succ
      rw [hval]
      exact (Finset.mem_filter.mp (eO.symm ⟨j.val - E.card, by omega⟩).2).2
    have hE_cases : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
    rcases hE_cases with hc0 | hc1 | hc2
    · exact renault_prop_5_4 hz_pos hz_emp hz60 hzn (fun j ↦ hz_odd j (by omega))
    · exact renault_prop_6_6 hz_pos hz_emp hz60 hzn
        (hz_even 0 (by omega)) (hz_odd 1 (by omega)) (hz_odd 2 (by omega)) (hz_odd 3 (by omega))
    · exact renault_prop_4_1 hz_pos hz_emp hz60 (hzn 0) (hzn 1) (hzn 2) (hzn 3)
        (hz_even 0 (by omega)) (hz_even 1 (by omega)) (hz_odd 2 (by omega)) (hz_odd 3 (by omega))

/-- **Signed / Repeated-Speed Five-Runner Theorem**:
for every `m : ℕ` and every tuple `v : Fin m → ℤ` of nonzero integers taking at most `5` distinct
absolute values, there exists `t : ℝ` such that `1 / 6 ≤ distInt (t * v i)` for all `i : Fin m`. -/
theorem lonely_runner_le_five_distinct_abs {m : ℕ} (v : Fin m → ℤ)
    (hnz : ∀ i : Fin m, v i ≠ 0)
    (hcard : (Finset.univ.image (fun i : Fin m ↦ (v i).natAbs)).card ≤ 5) :
    ∃ t : ℝ, ∀ i : Fin m, 1 / 6 ≤ distInt (t * (v i : ℝ)) := by
  let S : Finset ℕ := Finset.univ.image (fun i : Fin m ↦ (v i).natAbs)
  have hS_pos : ∀ a ∈ S, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact Int.natAbs_pos.mpr (hnz i)
  let eS := S.equivFin
  let u : Fin 5 → ℕ := fun k ↦
    if hk : k.val < S.card then (eS.symm ⟨k.val, hk⟩).val else 1
  have hu_pos : ∀ k : Fin 5, 0 < u k := by
    intro k; dsimp [u]; split_ifs with hk
    · exact hS_pos _ (eS.symm ⟨k.val, hk⟩).2
    · exact Nat.zero_lt_one
  rcases lonely_runner_five_nat u hu_pos with ⟨t, ht⟩
  refine ⟨t, fun i ↦ ?_⟩
  have hmem : (v i).natAbs ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let idx : Fin S.card := eS ⟨(v i).natAbs, hmem⟩
  have hidx_lt : idx.val < 5 := lt_of_lt_of_le idx.2 hcard
  let k : Fin 5 := ⟨idx.val, hidx_lt⟩
  have huk : u k = (v i).natAbs := by
    dsimp only [u, k]
    split_ifs with hk
    · have : eS.symm ⟨idx.val, hk⟩ = ⟨(v i).natAbs, hmem⟩ := eS.symm_apply_apply _
      exact congrArg Subtype.val this
    · exact absurd idx.2 hk
  have htk := ht k
  rw [huk] at htk
  rcases Int.natAbs_eq (v i) with hpos | hneg
  · have hcast : (v i : ℝ) = ((v i).natAbs : ℝ) := by conv_lhs => rw [hpos]; exact Int.cast_natCast _
    rwa [hcast]
  · have hcast : (v i : ℝ) = -((v i).natAbs : ℝ) := by conv_lhs => rw [hneg]; rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast, show t * -((v i).natAbs : ℝ) = -(t * ((v i).natAbs : ℝ)) by ring, distInt_neg]
    exact htk

/-- **Codimension-`≤ 4` Subtorus Loneliness Bound (`ML(U) ≥ 1 / 6`, `D(U) ≤ 1 / 3`)**:
every proper `k`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` with `0 < n ≤ k + 4` satisfies
`1 / 6 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 3`. -/
theorem codim_le_four_loneliness_ge_sixth {k n : ℕ} (hn : 0 < n) (hnk : n ≤ k + 4)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim k n U) (hprop : IsProperSubtorus U) :
    1 / 6 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 3 := by
  have hex : ∃ x ∈ U, ∀ j : Fin n, 1 / 6 ≤ distInt (x j) := by
    rcases hU with ⟨u, hli, rfl⟩
    have hcol : ∀ j : Fin n, ∃ r : Fin k, u r j ≠ 0 :=
      (isProperSubtorus_subtorusFromGenerators_iff u).mp hprop
    have hliQ : LinearIndependent ℚ (fun r : Fin k ↦ fun j : Fin n ↦ (u r j : ℚ)) := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro q hq r
      have hR : ∑ s : Fin k, (q s : ℝ) • (fun j : Fin n ↦ (u s j : ℝ)) = 0 := by
        ext j
        have hj := congrArg (fun f ↦ f j) hq
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      exact Rat.cast_eq_zero.mp (hli (fun s ↦ (q s : ℝ)) hR r)
    rcases codim_le_d_coalescing 4 n k u hnk hliQ hcol with ⟨c, hc_nz, hc_card⟩
    rcases lonely_runner_le_five_distinct_abs (fun j : Fin n ↦ ∑ r : Fin k, c r * u r j)
        hc_nz hc_card with ⟨t, ht⟩
    refine ⟨fun j ↦ t * ((∑ r : Fin k, c r * u r j : ℤ) : ℝ), ?_, ht⟩
    refine ⟨fun r ↦ t * (c r : ℝ), 0, fun j ↦ ?_⟩
    push_cast
    simp [Finset.mul_sum, mul_assoc]
  have hml : 1 / 6 ≤ subtorusMaxLoneliness U :=
    (le_subtorusMaxLoneliness_iff_exists hn hU).mpr hex
  have hd : subtorusCenterDist U ≤ 1 / 3 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU]
    linarith
  exact ⟨hml, hd⟩

/-- **Global Extremality of `g2Subtorus` Across All Proper Subtori of Codimension `≤ 4`**:
`g2Subtorus ⊆ (ℝ/ℤ)^6` attains the exact global minimum `1 / 6` of `subtorusMaxLoneliness`
(and exact global maximum `1 / 3` of `subtorusCenterDist`) over every proper connected subtorus
of codimension `≤ 4` in every dimension `n ≥ 1`. -/
theorem g2_globally_extremal_codim_four :
    IsSubtorusOfDim 2 6 g2Subtorus ∧
    IsProperSubtorus g2Subtorus ∧
    ¬ HasFreeCoordinate g2Subtorus ∧
    subtorusMaxLoneliness g2Subtorus = 1 / 6 ∧
    subtorusCenterDist g2Subtorus = 1 / 3 ∧
    (∀ (k n : ℕ), 0 < n → n ≤ k + 4 → ∀ U : Set (Fin n → ℝ),
      IsSubtorusOfDim k n U → IsProperSubtorus U →
        subtorusMaxLoneliness g2Subtorus ≤ subtorusMaxLoneliness U ∧
        subtorusCenterDist U ≤ subtorusCenterDist g2Subtorus) := by
  rcases subtorusMaxLoneliness_g2Subtorus with ⟨hml, hd⟩
  refine ⟨isSubtorusOfDim_g2Subtorus, isProperSubtorus_g2Subtorus, not_hasFreeCoordinate_g2Subtorus,
    hml, hd, fun k n hn hnk U hU hprop ↦ ?_⟩
  rw [hml, hd]
  exact codim_le_four_loneliness_ge_sixth hn hnk hU hprop

end TruthMines.LonelyRunnerCodimensionFive
