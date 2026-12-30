module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerMixedThresholds.Defs

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Negative Resolution of Finite Determination for Mixed Loneliness Parameter Spaces (`k ≥ 3`)

Machine-checked negative resolution of Question 4 of Alathea Jensen, *Mixed thresholds in the
Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), Section 5, p. 21:

* **Question 4 (Jensen, 2026)**: *"For fixed `k`, is `MLPS_k` determined by finitely many speed
  sets?"* (In dimension `k = 2`, Jensen's Theorem A showed that `MLPS_2` is completely determined
  by the two ordered speed pairs `(1, 2)` and `(2, 1)`.)
* **`mlps_not_finitely_determined`**: For every dimension `k ≥ 3` and every finite collection `F`
  of `k`-tuples of speeds, there exists a valid threshold vector `d ∈ (0, 1 / 2]^k` that admits a
  simultaneous lonely time for every distinct-speed tuple `s ∈ F` yet satisfies
  `d ∉ mixedLonelinessParamSpace k`. Hence `MLPS_k` is not determined by finitely many speed tuples
  for any `k ≥ 3`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerMixedThresholds

open scoped BigOperators


private lemma nondiv_mul_of_lt {M s : ℕ} (hM : 1 ≤ M) (hs_pos : 0 < s) (hs_le : s ≤ M) :
    ¬ ((2 * M + 1) ∣ s * M) := by
  have hcop : Nat.Coprime (2 * M + 1) M := by
    have h1 : Nat.Coprime (1 + 2 * M) M := (Nat.coprime_add_mul_right_left 1 M 2).mpr
      (Nat.coprime_one_left M)
    rwa [Nat.add_comm 1 (2 * M)] at h1
  intro hdvd
  have hdvd_s : (2 * M + 1) ∣ s := hcop.dvd_of_dvd_mul_right hdvd
  have hle : 2 * M + 1 ≤ s := Nat.le_of_dvd hs_pos hdvd_s
  omega

private lemma distInt_rat_ge_inv {a q : ℕ} (hq : 0 < q) (hndvd : ¬ (q ∣ a)) :
    (1 : ℝ) / (q : ℝ) ≤ distInt ((a : ℝ) / (q : ℝ)) := by
  rw [le_distInt_iff_forall_int]
  intro z
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hne : (a : ℤ) - z * (q : ℤ) ≠ 0 := by
    intro heq
    have hz_nonneg : 0 ≤ z := by
      by_contra hneg
      push Not at hneg
      have : (a : ℤ) - z * (q : ℤ) > 0 := by nlinarith
      omega
    lift z to ℕ using hz_nonneg
    have ha : a = q * z := by
      have : (a : ℤ) = (q : ℤ) * (z : ℤ) := by linarith
      exact_mod_cast this
    exact hndvd ⟨z, ha⟩
  have hone : (1 : ℝ) ≤ |((a : ℤ) - z * (q : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(a : ℤ) - z * (q : ℤ)| := Int.one_le_abs hne
    exact_mod_cast h1
  have hrew : |(a : ℝ) / (q : ℝ) - (z : ℝ)| = |((a : ℤ) - z * (q : ℤ) : ℝ)| / (q : ℝ) := by
    have hsub : (a : ℝ) / (q : ℝ) - (z : ℝ) = ((a : ℝ) - (z : ℝ) * (q : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [hsub, abs_div, abs_of_pos hq_pos]
    push_cast
    rfl
  rw [hrew]
  exact div_le_div_of_nonneg_right hone hq_pos.le

private lemma refutation_on_1_2_2Mp1 {k M : ℕ} (hk : 3 ≤ k) (hM : 3 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    let d : Fin k → ℝ := fun i =>
      if i.1 = 0 then (M : ℝ) / (2 * (M : ℝ) + 1)
      else if i.1 = 1 then 1 / (2 * (M : ℝ) + 1)
      else ε
    ¬ HoldsMixedLRC d := by
  intro d hholds
  let s : Fin k → ℕ := fun i =>
    if i.1 = 0 then 1
    else if i.1 = 1 then 2
    else 2 * M + 1 + (i.1 - 2)
  have hs : IsDistinctPosSpeeds s := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · dsimp [s]
      split_ifs <;> omega
    · apply Fin.ext
      dsimp [s] at hij
      split_ifs at hij <;> omega
  rcases hholds s hs with ⟨t, ht⟩
  have h0 : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ distInt ((1 : ℝ) * t) := by
    simpa [d, s] using ht ⟨0, by omega⟩
  have h1 : 1 / (2 * (M : ℝ) + 1) ≤ distInt ((2 : ℝ) * t) := by
    simpa [d, s] using ht ⟨1, by omega⟩
  have h2 : ε ≤ distInt (((2 * M + 1 : ℕ) : ℝ) * t) := by
    have h2' := ht ⟨2, by omega⟩
    simpa [d, s] using h2'
  have hq_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  let n : ℤ := ⌊t⌋
  let f : ℝ := Int.fract t
  have htf : t = (n : ℝ) + f := (Int.floor_add_fract t).symm
  have hf_lo : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ f := by
    have hdist0 : distInt t ≤ f := by
      rw [distInt_eq_fract]
      exact min_le_left _ _
    rw [one_mul] at h0
    exact le_trans h0 hdist0
  have hf_hi : f ≤ ((M : ℝ) + 1) / (2 * (M : ℝ) + 1) := by
    rw [one_mul] at h0
    have hdist0 : distInt t ≤ 1 - f := by
      rw [distInt_eq_fract]
      exact min_le_right _ _
    have : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 - f := le_trans h0 hdist0
    have hsum : 1 - (M : ℝ) / (2 * (M : ℝ) + 1) = ((M : ℝ) + 1) / (2 * (M : ℝ) + 1) := by
      field_simp [hq_pos.ne']
      ring
    linarith
  have h2_mid : 1 / (2 * (M : ℝ) + 1) ≤ |(2 : ℝ) * t - ((2 * n + 1 : ℤ) : ℝ)| :=
    (le_distInt_iff_forall_int.mp h1) (2 * n + 1)
  have h2f : |(2 : ℝ) * t - ((2 * n + 1 : ℤ) : ℝ)| = |2 * f - 1| := by
    push_cast
    rw [htf]
    ring_nf
  rw [h2f] at h2_mid
  have hf_cases : f = (M : ℝ) / (2 * (M : ℝ) + 1) ∨ f = ((M : ℝ) + 1) / (2 * (M : ℝ) + 1) := by
    rcases le_or_gt (2 * f - 1) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at h2_mid
      left
      have h2_mid' : 1 / (2 * (M : ℝ) + 1) ≤ 1 - 2 * f := by linarith
      have hup : f ≤ (M : ℝ) / (2 * (M : ℝ) + 1) := by
        rw [le_div_iff₀ hq_pos]
        have : 1 / (2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 1) ≤ (1 - 2 * f) * (2 * (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2_mid' hq_pos.le
        rw [one_div_mul_cancel hq_pos.ne'] at this
        nlinarith
      linarith
    · rw [abs_of_pos hpos] at h2_mid
      right
      have hdn : ((M : ℝ) + 1) / (2 * (M : ℝ) + 1) ≤ f := by
        rw [div_le_iff₀ hq_pos]
        have : 1 / (2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 1) ≤ (2 * f - 1) * (2 * (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2_mid hq_pos.le
        rw [one_div_mul_cancel hq_pos.ne'] at this
        nlinarith
      linarith
  have hzero : distInt (((2 * M + 1 : ℕ) : ℝ) * t) = 0 := by
    have hex_int : ∃ z : ℤ, ((2 * M + 1 : ℕ) : ℝ) * t = (z : ℝ) := by
      rcases hf_cases with hf1 | hf2
      · refine ⟨(2 * (M : ℤ) + 1) * n + (M : ℤ), ?_⟩
        rw [htf, hf1]
        push_cast
        field_simp [hq_pos.ne']
      · refine ⟨(2 * (M : ℤ) + 1) * n + (M : ℤ) + 1, ?_⟩
        rw [htf, hf2]
        push_cast
        field_simp [hq_pos.ne']
        ring
    rcases hex_int with ⟨z, hz⟩
    have hle0 : distInt (((2 * M + 1 : ℕ) : ℝ) * t) ≤ 0 := by
      have h1z := distInt_le_abs_sub_int (((2 * M + 1 : ℕ) : ℝ) * t) z
      rw [hz] at h1z ⊢
      rw [sub_self, abs_zero] at h1z
      exact h1z
    exact le_antisymm hle0 (distInt_nonneg _)
  linarith

private lemma bezout_safe_interval_of_ne_two_mul {M s0 s1 : ℕ}
    (hM : 3 ≤ M) (hs0 : 0 < s0) (hs1 : 0 < s1)
    (hs0_le : s0 ≤ M) (hs1_le : s1 ≤ M) (hne : s0 ≠ s1) (hne2 : s1 ≠ 2 * s0) :
    ∃ u v : ℝ,
      1 / (2 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)) ≤ v - u ∧
      ∀ t ∈ Set.Icc u v,
        (M : ℝ) / (2 * (M : ℝ) + 1) ≤ distInt ((s0 : ℝ) * t) ∧
        1 / (2 * (M : ℝ) + 1) ≤ distInt ((s1 : ℝ) * t) := by
  let g : ℕ := Nat.gcd s0 s1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s1 hs0
  let a : ℕ := s0 / g
  let b : ℕ := s1 / g
  have hs0_eq : g * a = s0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s0 s1)
  have hs1_eq : g * b = s1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s0 s1)
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with ha0 | hap
    · exfalso
      have : s0 = 0 := by rw [← hs0_eq, ha0, mul_zero]
      omega
    · exact hap
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hbp
    · exfalso
      have : s1 = 0 := by rw [← hs1_eq, hb0, mul_zero]
      omega
    · exact hbp
  have hab_ne : a ≠ b := by
    intro hab
    apply hne
    rw [← hs0_eq, ← hs1_eq, hab]
  have hab_ne2 : ¬ (a = 1 ∧ b = 2) := by
    rintro ⟨ha1, hb2⟩
    apply hne2
    rw [← hs0_eq, ← hs1_eq, ha1, hb2]
    ring
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hnum_margin : 3 ≤ (a - 1) * (2 * M - 1) + b := by
    by_cases ha1 : a = 1
    · have hb3 : 3 ≤ b := by omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have h1 : 2 * M - 1 ≤ (a - 1) * (2 * M - 1) :=
        Nat.le_mul_of_pos_left (2 * M - 1) (by omega)
      omega
  let q : ℤ := 2 * (M : ℤ) + 1
  have hq_pos_z : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_z
  let num : ℤ := (b : ℤ) * ((M : ℤ) + 1) - (a : ℤ) - 1
  let k : ℤ := num / q
  have hk_hi : k * q ≤ num := Int.ediv_mul_le num hq_pos_z.ne'
  have hk_lo : num - q + 1 ≤ k * q := by
    have hmod : num % q < q := Int.emod_lt_of_pos num hq_pos_z
    have hdiv : q * (num / q) + num % q = num := Int.mul_ediv_add_emod num q
    have hmul : k * q = q * (num / q) := mul_comm _ _
    omega
  let lo_z : ℤ := max ((b : ℤ) * (M : ℤ)) (k * q + (a : ℤ))
  let hi_z : ℤ := min ((b : ℤ) * ((M : ℤ) + 1)) (k * q + 2 * (a : ℤ) * (M : ℤ))
  have hgap_z : 1 ≤ hi_z - lo_z := by
    have h11 : 1 ≤ (b : ℤ) * ((M : ℤ) + 1) - (b : ℤ) * (M : ℤ) := by
      have : (b : ℤ) * ((M : ℤ) + 1) - (b : ℤ) * (M : ℤ) = (b : ℤ) := by ring
      rw [this]
      exact_mod_cast hb_pos
    have h12 : 1 ≤ (b : ℤ) * ((M : ℤ) + 1) - (k * q + (a : ℤ)) := by
      dsimp [num] at hk_hi
      omega
    have h21 : 1 ≤ (k * q + 2 * (a : ℤ) * (M : ℤ)) - (b : ℤ) * (M : ℤ) := by
      have hnm : (3 : ℤ) ≤ ((a : ℤ) - 1) * (2 * (M : ℤ) - 1) + (b : ℤ) := by
        have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
        have hM3 : (3 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
        have hcast : (((a - 1) * (2 * M - 1) + b : ℕ) : ℤ) =
            ((a : ℤ) - 1) * (2 * (M : ℤ) - 1) + (b : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha_pos, Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [← hcast]
        exact_mod_cast hnum_margin
      dsimp [num, q] at hk_lo
      linarith
    have h22 : 1 ≤ (k * q + 2 * (a : ℤ) * (M : ℤ)) - (k * q + (a : ℤ)) := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
      have hM3 : (3 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      nlinarith
    dsimp [lo_z, hi_z]
    omega
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at h
    simpa using h.symm
  let m0 : ℤ := -k * Nat.gcdB a b
  let m1 : ℤ := k * Nat.gcdA a b
  have hm_rel : (a : ℤ) * m1 - (b : ℤ) * m0 = k := by
    dsimp [m0, m1]
    calc
      (a : ℤ) * (k * Nat.gcdA a b) - (b : ℤ) * (-k * Nat.gcdB a b)
          = k * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
      _ = k * 1 := by rw [hbez]
      _ = k := mul_one k
  let denom : ℝ := (b : ℝ) * (s0 : ℝ) * (q : ℝ)
  have hs0_pos_r : (0 : ℝ) < (s0 : ℝ) := by exact_mod_cast hs0
  have hs1_pos_r : (0 : ℝ) < (s1 : ℝ) := by exact_mod_cast hs1
  have ha_pos_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hdenom_pos : 0 < denom := by positivity
  let u : ℝ := ((lo_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ)) / (s0 : ℝ)
  let v : ℝ := ((hi_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ)) / (s0 : ℝ)
  refine ⟨u, v, ?_, ?_⟩
  · have hv_sub_u : v - u = ((hi_z : ℝ) - (lo_z : ℝ)) / ((b : ℝ) * (s0 : ℝ) * (q : ℝ)) := by
      dsimp [u, v]
      field_simp [hb_pos_r.ne', hq_pos.ne', hs0_pos_r.ne']
      ring
    rw [hv_sub_u]
    have hnum_ge : (1 : ℝ) ≤ (hi_z : ℝ) - (lo_z : ℝ) := by exact_mod_cast hgap_z
    have hb_le_M : (b : ℝ) ≤ (M : ℝ) := by
      have : b ≤ s1 := by
        rw [← hs1_eq]
        exact Nat.le_mul_of_pos_left b hg_pos
      exact_mod_cast le_trans this hs1_le
    have hs0_le_M : (s0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs0_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hden_le : (b : ℝ) * (s0 : ℝ) * (q : ℝ) ≤ 2 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1) := by
      have hq_eq : (q : ℝ) = 2 * (M : ℝ) + 1 := by
        dsimp [q]
        push_cast
        ring
      rw [hq_eq]
      have hbs : (b : ℝ) * (s0 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      1 / (2 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))
          ≤ 1 / ((b : ℝ) * (s0 : ℝ) * (q : ℝ)) :=
            one_div_le_one_div_of_le hdenom_pos hden_le
      _ ≤ ((hi_z : ℝ) - (lo_z : ℝ)) / ((b : ℝ) * (s0 : ℝ) * (q : ℝ)) :=
            div_le_div_of_nonneg_right hnum_ge hdenom_pos.le
  · intro t ht
    rcases ht with ⟨htu, htv⟩
    have hq_eq : (q : ℝ) = 2 * (M : ℝ) + 1 := by
      dsimp [q]
      push_cast
      ring
    have hs0_lo : (m0 : ℝ) + (M : ℝ) / (2 * (M : ℝ) + 1) ≤ (s0 : ℝ) * t := by
      have h1 : (s0 : ℝ) * u ≤ (s0 : ℝ) * t := mul_le_mul_of_nonneg_left htu hs0_pos_r.le
      have hsu : (s0 : ℝ) * u = (lo_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ) := by
        dsimp [u]
        field_simp [hs0_pos_r.ne']
      have hlo_ge : ((b : ℤ) * (M : ℤ) : ℝ) ≤ (lo_z : ℝ) := by
        have : (b : ℤ) * (M : ℤ) ≤ lo_z := le_max_left _ _
        exact_mod_cast this
      have hdiv_ge : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ (lo_z : ℝ) / ((b : ℝ) * (q : ℝ)) := by
        rw [← hq_eq]
        have : (M : ℝ) / (q : ℝ) = ((b : ℝ) * (M : ℝ)) / ((b : ℝ) * (q : ℝ)) := by
          field_simp [hb_pos_r.ne', hq_pos.ne']
        rw [this]
        exact div_le_div_of_nonneg_right (by simpa using hlo_ge) (by positivity)
      linarith
    have hs0_hi : (s0 : ℝ) * t ≤ (m0 : ℝ) + 1 - (M : ℝ) / (2 * (M : ℝ) + 1) := by
      have h1 : (s0 : ℝ) * t ≤ (s0 : ℝ) * v := mul_le_mul_of_nonneg_left htv hs0_pos_r.le
      have hsv : (s0 : ℝ) * v = (hi_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ) := by
        dsimp [v]
        field_simp [hs0_pos_r.ne']
      have hhi_le : (hi_z : ℝ) ≤ ((b : ℤ) * ((M : ℤ) + 1) : ℝ) := by
        have : hi_z ≤ (b : ℤ) * ((M : ℤ) + 1) := min_le_left _ _
        exact_mod_cast this
      have hdiv_le : (hi_z : ℝ) / ((b : ℝ) * (q : ℝ)) ≤ 1 - (M : ℝ) / (2 * (M : ℝ) + 1) := by
        rw [← hq_eq]
        have hrew : 1 - (M : ℝ) / (q : ℝ) = ((b : ℝ) * ((M : ℝ) + 1)) / ((b : ℝ) * (q : ℝ)) := by
          rw [hq_eq]
          field_simp [hb_pos_r.ne', hq_pos.ne']
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by push_cast at hhi_le; linarith) (by positivity)
      linarith
    have hm_rel_q : (b : ℝ) * (q : ℝ) * (m0 : ℝ) = -(k : ℝ) * (q : ℝ) + (a : ℝ) * (q : ℝ) * (m1 : ℝ) := by
      have hm_rel_r : (a : ℝ) * (m1 : ℝ) - (b : ℝ) * (m0 : ℝ) = (k : ℝ) := by exact_mod_cast hm_rel
      have hq_mul : (a : ℝ) * (q : ℝ) * (m1 : ℝ) - (b : ℝ) * (q : ℝ) * (m0 : ℝ) = (k : ℝ) * (q : ℝ) := by
        calc
          (a : ℝ) * (q : ℝ) * (m1 : ℝ) - (b : ℝ) * (q : ℝ) * (m0 : ℝ)
              = ((a : ℝ) * (m1 : ℝ) - (b : ℝ) * (m0 : ℝ)) * (q : ℝ) := by ring
          _ = (k : ℝ) * (q : ℝ) := by rw [hm_rel_r]
      linarith
    have hs1_rel : (s1 : ℝ) * (u : ℝ) = ((lo_z : ℝ) - (k : ℝ) * (q : ℝ)) / ((a : ℝ) * (q : ℝ)) + (m1 : ℝ) := by
      have hs_ratio : (s1 : ℝ) / (s0 : ℝ) = (b : ℝ) / (a : ℝ) := by
        have h0c : (s0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hs0_eq.symm
        have h1c : (s1 : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hs1_eq.symm
        rw [h0c, h1c]
        field_simp [hg_pos_r.ne', ha_pos_r.ne']
      dsimp [u]
      have : (s1 : ℝ) * (((lo_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ)) / (s0 : ℝ)) =
          ((s1 : ℝ) / (s0 : ℝ)) * ((lo_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ)) := by ring
      rw [this, hs_ratio]
      field_simp [ha_pos_r.ne', hb_pos_r.ne', hq_pos.ne']
      linarith
    have hs1_rel_v : (s1 : ℝ) * (v : ℝ) = ((hi_z : ℝ) - (k : ℝ) * (q : ℝ)) / ((a : ℝ) * (q : ℝ)) + (m1 : ℝ) := by
      have hs_ratio : (s1 : ℝ) / (s0 : ℝ) = (b : ℝ) / (a : ℝ) := by
        have h0c : (s0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hs0_eq.symm
        have h1c : (s1 : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hs1_eq.symm
        rw [h0c, h1c]
        field_simp [hg_pos_r.ne', ha_pos_r.ne']
      dsimp [v]
      have : (s1 : ℝ) * (((hi_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ)) / (s0 : ℝ)) =
          ((s1 : ℝ) / (s0 : ℝ)) * ((hi_z : ℝ) / ((b : ℝ) * (q : ℝ)) + (m0 : ℝ)) := by ring
      rw [this, hs_ratio]
      field_simp [ha_pos_r.ne', hb_pos_r.ne', hq_pos.ne']
      linarith
    have hs1_lo : (m1 : ℝ) + 1 / (2 * (M : ℝ) + 1) ≤ (s1 : ℝ) * t := by
      have h1 : (s1 : ℝ) * u ≤ (s1 : ℝ) * t := mul_le_mul_of_nonneg_left htu hs1_pos_r.le
      have hlo_ge : (k : ℝ) * (q : ℝ) + (a : ℝ) ≤ (lo_z : ℝ) := by
        have : k * q + (a : ℤ) ≤ lo_z := le_max_right _ _
        exact_mod_cast this
      have hdiv_ge : 1 / (2 * (M : ℝ) + 1) ≤ ((lo_z : ℝ) - (k : ℝ) * (q : ℝ)) / ((a : ℝ) * (q : ℝ)) := by
        rw [← hq_eq]
        have : 1 / (q : ℝ) = (a : ℝ) / ((a : ℝ) * (q : ℝ)) := by
          field_simp [ha_pos_r.ne', hq_pos.ne']
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hs1_hi : (s1 : ℝ) * t ≤ (m1 : ℝ) + 1 - 1 / (2 * (M : ℝ) + 1) := by
      have h1 : (s1 : ℝ) * t ≤ (s1 : ℝ) * v := mul_le_mul_of_nonneg_left htv hs1_pos_r.le
      have hhi_le : (hi_z : ℝ) ≤ (k : ℝ) * (q : ℝ) + 2 * (a : ℝ) * (M : ℝ) := by
        have : hi_z ≤ k * q + 2 * (a : ℤ) * (M : ℤ) := min_le_right _ _
        exact_mod_cast this
      have hdiv_le : ((hi_z : ℝ) - (k : ℝ) * (q : ℝ)) / ((a : ℝ) * (q : ℝ)) ≤
          1 - 1 / (2 * (M : ℝ) + 1) := by
        rw [← hq_eq]
        have hrew : 1 - 1 / (q : ℝ) = (2 * (a : ℝ) * (M : ℝ)) / ((a : ℝ) * (q : ℝ)) := by
          rw [hq_eq]
          field_simp [ha_pos_r.ne', hq_pos.ne']
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact ⟨distInt_ge_of_Icc m0 hs0_lo hs0_hi, distInt_ge_of_Icc m1 hs1_lo hs1_hi⟩

private lemma at_most_one_bad_sample {k M s : ℕ} (hk : 3 ≤ k) (hM : 3 ≤ M)
    (hs_pos : 0 < s) (hs_le : s ≤ M) (u : ℝ) :
    let Δ : ℝ := 1 / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))
    let ε : ℝ := 1 / (8 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))
    ∀ r1 r2 : Fin k,
      distInt ((s : ℝ) * (u + (r1.1 : ℝ) * Δ)) < ε →
      distInt ((s : ℝ) * (u + (r2.1 : ℝ) * Δ)) < ε →
      r1 = r2 := by
  intro Δ ε r1 r2 h1 h2
  by_contra hne
  wlog hlt : r1.1 < r2.1 generalizing r1 r2
  · have hgt : r2.1 < r1.1 := by
      have : r1.1 ≠ r2.1 := fun h => hne (Fin.ext h)
      omega
    exact this r2 r1 h2 h1 (Ne.symm hne) hgt
  rcases exists_abs_sub_int_eq_distInt ((s : ℝ) * (u + (r1.1 : ℝ) * Δ)) with ⟨z1, hz1⟩
  rcases exists_abs_sub_int_eq_distInt ((s : ℝ) * (u + (r2.1 : ℝ) * Δ)) with ⟨z2, hz2⟩
  rw [← hz1] at h1
  rw [← hz2] at h2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hΔ_eq : Δ = 2 * ε := by
    dsimp [Δ, ε]
    field_simp [hk_pos.ne', hM_pos.ne', hq_pos.ne']
    ring
  have hε_pos : 0 < ε := by positivity
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hs_le_M : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs_le
  have hr_diff_ge : (1 : ℝ) ≤ (r2.1 : ℝ) - (r1.1 : ℝ) := by
    have : r1.1 + 1 ≤ r2.1 := hlt
    have hcast : ((r1.1 + 1 : ℕ) : ℝ) ≤ (r2.1 : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hr_diff_lt : (r2.1 : ℝ) - (r1.1 : ℝ) < (k : ℝ) := by
    have hr2 : (r2.1 : ℝ) < (k : ℝ) := by exact_mod_cast r2.2
    have hr1 : (0 : ℝ) ≤ (r1.1 : ℝ) := by positivity
    linarith
  let diff_x : ℝ := (s : ℝ) * ((r2.1 : ℝ) - (r1.1 : ℝ)) * Δ
  have hdiff_eq : (s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (s : ℝ) * (u + (r1.1 : ℝ) * Δ) = diff_x := by
    dsimp [diff_x]
    ring
  have hdiff_ge : 2 * ε ≤ diff_x := by
    dsimp [diff_x]
    rw [hΔ_eq]
    have h1 : 1 * (2 * ε) ≤ ((s : ℝ) * ((r2.1 : ℝ) - (r1.1 : ℝ))) * (2 * ε) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have hdiff_lt : diff_x < 1 / 2 := by
    dsimp [diff_x, Δ]
    have hnum : (s : ℝ) * ((r2.1 : ℝ) - (r1.1 : ℝ)) ≤ (M : ℝ) * (k : ℝ) := by
      have : (r2.1 : ℝ) - (r1.1 : ℝ) ≤ (k : ℝ) := le_of_lt hr_diff_lt
      exact mul_le_mul hs_le_M this (by linarith) hM_pos.le
    have hden_pos : (0 : ℝ) < 4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1) := by positivity
    calc
      (s : ℝ) * ((r2.1 : ℝ) - (r1.1 : ℝ)) * (1 / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)))
          ≤ ((M : ℝ) * (k : ℝ)) / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)) := by
            simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 1 / (4 * (M : ℝ) * (2 * (M : ℝ) + 1)) := by
            field_simp [hk_pos.ne', hM_pos.ne', hq_pos.ne']
      _ < 1 / 2 := by
            have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  by_cases hz : z1 = z2
  · subst hz
    have htri : diff_x ≤ |(s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z1 : ℝ)| +
        |(s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)| := by
      have hrew : diff_x = ((s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z1 : ℝ)) -
          ((s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)) := by
        rw [← hdiff_eq]
        ring
      have h0 : 0 ≤ diff_x := by linarith
      rw [← abs_of_nonneg h0, hrew]
      exact abs_sub _ _
    linarith
  · have hz_ge1 : (1 : ℝ) ≤ |(z2 : ℝ) - (z1 : ℝ)| := by
      have hne_z : z2 - z1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have h1z : (1 : ℤ) ≤ |z2 - z1| := Int.one_le_abs hne_z
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|z2 - z1| : ℤ) : ℝ) := by exact_mod_cast h1z
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    have htri : |(z2 : ℝ) - (z1 : ℝ)| ≤ diff_x +
        |(s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z2 : ℝ)| +
        |(s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)| := by
      have hrew : (z2 : ℝ) - (z1 : ℝ) =
          diff_x - ((s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z2 : ℝ)) +
          ((s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)) := by
        rw [← hdiff_eq]
        ring
      rw [hrew]
      calc
        |diff_x - ((s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z2 : ℝ)) +
            ((s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ))|
            ≤ |diff_x - ((s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z2 : ℝ))| +
              |(s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)| := abs_add_le _ _
        _ ≤ |diff_x| + |(s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z2 : ℝ)| +
              |(s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)| := by
              gcongr
              exact abs_sub _ _
        _ = diff_x + |(s : ℝ) * (u + (r2.1 : ℝ) * Δ) - (z2 : ℝ)| +
              |(s : ℝ) * (u + (r1.1 : ℝ) * Δ) - (z1 : ℝ)| := by
              rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Negative Resolution of Finite Determination (`MLPS_k`, `k ≥ 3`)**
(Alathea Jensen, `arXiv:2605.27941v1`, May 2026, Section 5, Question 4, p. 21):
For every dimension `k ≥ 3` and every finite collection `F` of `k`-tuples of speeds, there exists a
valid threshold vector `d ∈ (0, 1 / 2]^k` that admits a simultaneous lonely time for every
distinct-speed tuple `s ∈ F` yet satisfies `d ∉ mixedLonelinessParamSpace k`. In sharp contrast to
dimension `k = 2` (where `MLPS_2` is cut out by the two ordered pairs `(1, 2)` and `(2, 1)`),
`MLPS_k` is not determined by finitely many speed tuples for any `k ≥ 3`. -/
theorem mlps_not_finitely_determined {k : ℕ} (hk : 3 ≤ k)
    (F : Finset (Fin k → ℕ)) :
    ∃ d : Fin k → ℝ, IsValidThresholdVec d ∧
      (∀ s ∈ F, IsDistinctPosSpeeds s →
        ∃ t : ℝ, ∀ i : Fin k, d i ≤ distInt ((s i : ℝ) * t)) ∧
      d ∉ mixedLonelinessParamSpace k := by
  classical
  let M : ℕ := max 3 (F.sup fun s => Finset.univ.sup s)
  have hM : 3 ≤ M := le_max_left 3 _
  have hs_le_M : ∀ s ∈ F, ∀ i : Fin k, s i ≤ M := by
    intro s hs i
    have h1 : s i ≤ Finset.univ.sup s := Finset.le_sup (Finset.mem_univ i)
    have h2 : Finset.univ.sup s ≤ F.sup fun s' => Finset.univ.sup s' := Finset.le_sup hs
    exact le_trans (le_trans h1 h2) (le_max_right 3 _)
  let ε : ℝ := 1 / (8 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  let d : Fin k → ℝ := fun i =>
    if i.1 = 0 then (M : ℝ) / (2 * (M : ℝ) + 1)
    else if i.1 = 1 then 1 / (2 * (M : ℝ) + 1)
    else ε
  have hd_valid : IsValidThresholdVec d := by
    intro i
    dsimp [d]
    split_ifs with h0 h1
    · refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      linarith
    · refine ⟨by positivity, ?_⟩
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      linarith
    · refine ⟨hε_pos, ?_⟩
      dsimp [ε]
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hM2 : (9 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have hkm : (27 : ℝ) ≤ (k : ℝ) * (M : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  refine ⟨d, hd_valid, ?_, ?_⟩
  · intro s hsF hs_dist
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have hi01_ne : i0 ≠ i1 := by
      intro heq
      have hval : i0.1 = i1.1 := congrArg Fin.val heq
      dsimp [i0, i1] at hval
      omega
    have hs0_pos : 0 < s i0 := hs_dist.1 i0
    have hs1_pos : 0 < s i1 := hs_dist.1 i1
    have hs0_le : s i0 ≤ M := hs_le_M s hsF i0
    have hs1_le : s i1 ≤ M := hs_le_M s hsF i1
    have hs01_ne : s i0 ≠ s i1 := fun h => hi01_ne (hs_dist.2 h)
    by_cases hdouble : s i1 = 2 * s i0
    · let t : ℝ := (M : ℝ) / ((s i0 : ℝ) * (2 * (M : ℝ) + 1))
      refine ⟨t, fun i => ?_⟩
      have hs0_r : (0 : ℝ) < (s i0 : ℝ) := by exact_mod_cast hs0_pos
      dsimp [d]
      split_ifs with hi0 hi1
      · have hieq : i = i0 := Fin.ext hi0
        rw [hieq]
        have hmul : (s i0 : ℝ) * t = (M : ℝ) / (2 * (M : ℝ) + 1) := by
          dsimp [t]
          field_simp [hs0_r.ne', hq_pos.ne']
        rw [hmul]
        apply distInt_ge_of_Icc 0
        · simp
        · rw [Int.cast_zero, zero_add]
          rw [le_sub_iff_add_le]
          have : (M : ℝ) / (2 * (M : ℝ) + 1) + (M : ℝ) / (2 * (M : ℝ) + 1) =
              (2 * (M : ℝ)) / (2 * (M : ℝ) + 1) := by ring
          rw [this, div_le_one hq_pos]
          linarith
      · have hieq : i = i1 := Fin.ext hi1
        rw [hieq, hdouble]
        push_cast
        have hmul : 2 * (s i0 : ℝ) * t = (2 * (M : ℝ)) / (2 * (M : ℝ) + 1) := by
          dsimp [t]
          field_simp [hs0_r.ne', hq_pos.ne']
        rw [hmul]
        apply distInt_ge_of_Icc 0
        · rw [Int.cast_zero, zero_add, div_le_div_iff₀ hq_pos hq_pos]
          have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          nlinarith
        · rw [Int.cast_zero, zero_add]
          have : 1 - 1 / (2 * (M : ℝ) + 1) = (2 * (M : ℝ)) / (2 * (M : ℝ) + 1) := by
            field_simp [hq_pos.ne']
            ring
          linarith
      · have hsi_pos : 0 < s i := hs_dist.1 i
        have hsi_le : s i ≤ M := hs_le_M s hsF i
        have hnd1 : ¬ ((2 * M + 1) ∣ s i * M) :=
          nondiv_mul_of_lt (by omega) hsi_pos hsi_le
        have hnd2 : ¬ ((s i0 * (2 * M + 1)) ∣ s i * M) := by
          intro hdvd
          exact hnd1 (dvd_trans (dvd_mul_left (2 * M + 1) (s i0)) hdvd)
        have hq2_pos : 0 < s i0 * (2 * M + 1) := Nat.mul_pos hs0_pos (by omega)
        have hrat : (s i : ℝ) * t =
            (((s i * M : ℕ) : ℝ) / (((s i0 * (2 * M + 1) : ℕ) : ℝ))) := by
          dsimp [t]
          push_cast
          ring
        rw [hrat]
        have hge := distInt_rat_ge_inv hq2_pos hnd2
        refine le_trans ?_ hge
        dsimp [ε]
        push_cast
        have hs0_le_r : (s i0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs0_le
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hM2 : (9 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        have h8km : (s i0 : ℝ) ≤ 8 * (k : ℝ) * (M : ℝ) ^ 2 := by nlinarith
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right h8km hq_pos.le
    · rcases bezout_safe_interval_of_ne_two_mul hM hs0_pos hs1_pos hs0_le hs1_le hs01_ne hdouble
        with ⟨u, v, hw, huv_safe⟩
      let Δ : ℝ := 1 / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))
      let tailIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k => 2 ≤ j.1
      have hcard_tail : tailIdx.card = k - 2 := by
        have hpart : tailIdx = (Finset.univ \ {i0, i1}) := by
          ext j
          simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change 2 ≤ j.1 ↔ ¬ (j.1 = 0 ∨ j.1 = 1)
          omega
        rw [hpart, Finset.card_sdiff]
        have hpair_sub : ({i0, i1} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hpair_inter : ({i0, i1} : Finset (Fin k)) ∩ Finset.univ = {i0, i1} :=
          Finset.inter_eq_left.mpr hpair_sub
        rw [hpair_inter, Finset.card_univ, Fintype.card_fin, Finset.card_pair hi01_ne]
      let badSamples (j : Fin k) : Finset (Fin k) :=
        Finset.univ.filter fun r : Fin k => distInt ((s j : ℝ) * (u + (r.1 : ℝ) * Δ)) < ε
      have hbad_le_one : ∀ j ∈ tailIdx, (badSamples j).card ≤ 1 := by
        intro j _
        rw [Finset.card_le_one]
        intro r1 hr1 r2 hr2
        simp only [badSamples, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        exact at_most_one_bad_sample hk hM (hs_dist.1 j) (hs_le_M s hsF j) u r1 r2 hr1 hr2
      have htotal_bad : (tailIdx.biUnion badSamples).card < (Finset.univ : Finset (Fin k)).card := by
        calc
          (tailIdx.biUnion badSamples).card
              ≤ ∑ j ∈ tailIdx, (badSamples j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ tailIdx, 1 := Finset.sum_le_sum hbad_le_one
          _ = tailIdx.card := by simp
          _ = k - 2 := hcard_tail
          _ < k := by omega
          _ = (Finset.univ : Finset (Fin k)).card := by simp
      have hex_good : ∃ r : Fin k, r ∉ tailIdx.biUnion badSamples := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin k)) ⊆ tailIdx.biUnion badSamples := fun r _ => hall r
        exact absurd (Finset.card_le_card hsub) (not_le.mpr htotal_bad)
      rcases hex_good with ⟨r, hr_good⟩
      let t : ℝ := u + (r.1 : ℝ) * Δ
      have ht_mem : t ∈ Set.Icc u v := by
        refine ⟨?_, ?_⟩
        · dsimp [t]
          have : (0 : ℝ) ≤ (r.1 : ℝ) * Δ := by positivity
          linarith
        · dsimp [t, Δ]
          have hr_lt : (r.1 : ℝ) ≤ (k : ℝ) := le_of_lt (by exact_mod_cast r.2)
          have hstep : (r.1 : ℝ) * (1 / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))) ≤
              1 / (4 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)) := by
            calc
              (r.1 : ℝ) * (1 / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)))
                  ≤ (k : ℝ) * (1 / (4 * (k : ℝ) * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_right hr_lt (by positivity)
              _ = 1 / (4 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)) := by
                    field_simp [hk_pos.ne', hM_pos.ne', hq_pos.ne']
          have hhalf : 1 / (4 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)) ≤
              1 / (2 * (M : ℝ) ^ 2 * (2 * (M : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          linarith
      rcases huv_safe t ht_mem with ⟨ht0, ht1⟩
      refine ⟨t, fun i => ?_⟩
      dsimp [d]
      split_ifs with hi0 hi1
      · have hieq : i = i0 := Fin.ext hi0
        simpa [hieq] using ht0
      · have hieq : i = i1 := Fin.ext hi1
        simpa [hieq] using ht1
      · have hi_tail : i ∈ tailIdx := by
          simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hnot_bad : i ∈ tailIdx → r ∉ badSamples i := by
          intro hi hrb
          exact hr_good (Finset.mem_biUnion.mpr ⟨i, hi, hrb⟩)
        have hge := hnot_bad hi_tail
        simp only [badSamples, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hge
        exact hge
  · intro hmem
    exact refutation_on_1_2_2Mp1 hk hM hε_pos hmem.2

end TruthMines.LonelyRunnerMixedThresholds
