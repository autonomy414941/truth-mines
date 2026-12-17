import TruthMines.AdditiveEFX.OneZeroWalk

namespace TruthMines.AdditiveEFX

/-!
# General `m 0 = 1`, `|A| = 2` Dichotomies and `M₁ ≥ 4` Existence

This file proves:
1. `bal_top_s0A_parity_shift`: the 1-unit `b_max → ap` parity shift for balanced `s₀ ∈ A`
   (`1 ≤ d₃ = d₂ ≤ d₁ ≤ d₃ + 1`) when `(c b₁ + c b₂) % 2 = 1`.
2. `b2_bal3_sharp_dichotomy`: the unified balanced-3-slot sharp dichotomy (`1 ≤ d₃ = d₂ ≤ d₁ ≤ d₃ + 1`),
   using a single `exists_b2_alpha_prio_base` call for both `s₀ ∈ B` and `s₀ ∈ A`.
3. `exists_one_zero_cardA2_of_M1_eq_four`: complete `IsTypeCountEFX0` existence for `M₁ = 4, ∀ M₂ ≥ 4`.
-/

/-- **1-Unit `b_max → ap` Parity Shift for Balanced `s₀ ∈ A` (`d₂ = d₃`)**:
When `1 ≤ d₃ = d₂ ≤ d₁ ≤ d₃ + 1` and `(c b₁ + c b₂) % 2 = 1`, setting `m := min (c b₁) (c b₂)` and
shifting 1 copy of type 2 from the larger `B`-agent to `ap` (`c' ap = c ap + 1`, `c' b₁ = c' b₂ = m`,
`c' s₀ = c s₀`) either yields a complete `IsTypeCountEFX0` allocation or forces one of the linear
obstructions. -/
lemma bal_top_s0A_parity_shift
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ d₁ d₂ d₃ : ℕ} (_hd3_pos : 1 ≤ d₃) (hd23 : d₂ = d₃) (hd21 : d₂ ≤ d₁)
    (hd13 : d₁ ≤ d₃ + 1) (hd_sum : d₁ + d₂ + d₃ = M₁)
    {s₀ ap b₁ b₂ : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_A : s₀ = 0 ∨ s₀ = 1) (hap : ap = if s₀ = 0 then 1 else 0)
    (hb_pair : (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2))
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hc_sum : c s₀ + c ap + c b₁ + c b₂ = M₂)
    (hPb2 : P b₂ = (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)))
    (hPb1 : P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) *
      (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hPs0_ge_αb2 : w b₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤ P s₀)
    (hPs0_ub_b1 : P s₀ ≤ P b₁ +
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) -
      (d₂ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)))
    (hPap_ub_b1 : P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) *
      (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)))
    (hPap_ub_s0 : P ap ≤ P s₀ + (d₁ : ℤ) *
      (w ap 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2)) -
      w ap 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap, w l 2))
    (hwal_b1_s0 : w b₁ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2) - P s₀ ≤
      (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) - P b₁)
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤
        P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
    (hodd : (c b₁ + c b₂) % 2 = 1) :
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    ((c b₁ = c b₂ + 1 ∨ c b₂ = c b₁ + 1) ∧
     (min (c b₁) (c b₂) ≤ c ap ∨
      w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < (d₁ : ℤ) * w s₀ 1 + (c ap : ℤ) * w s₀ 2 ∨
      (1 ≤ c s₀ ∧
        ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + ((min (c b₁) (c b₂) : ℕ) : ℤ) * w b₁ 2 <
            (c s₀ : ℤ) * w b₁ 2) ∨
         (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + ((min (c b₁) (c b₂) : ℕ) : ℤ) * w b₂ 2 <
            (c s₀ : ℤ) * w b₂ 2))))) := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hs0_21 : w s₀ 2 < w s₀ 1 := by rcases hs0_A with rfl | rfl <;> assumption
  have hap_21 : w ap 2 < w ap 1 := by
    rcases hs0_A with rfl | rfl <;> (rw [hap]; simp [h0A, h1A])
  have hb1_12 : w b₁ 1 < w b₁ 2 := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hb2_12 : w b₂ 1 < w b₂ 2 := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hPb1_eq : P b₁ = P b₂ := by rw [hPb1, hd23]; ring
  have hcb_diff : c b₁ = c b₂ + 1 ∨ c b₂ = c b₁ + 1 := by
    have h12 : c b₁ ≤ c b₂ + 1 := by
      by_cases h : 1 ≤ c b₁
      · have hw := hc_water b₂ b₁ h
        change P b₁ + ((c b₁ - 1 : ℕ) : ℤ) * D ≤ P b₂ + (c b₂ : ℤ) * D at hw
        rw [hPb1_eq] at hw
        have hle : ((c b₁ - 1 : ℕ) : ℤ) * D ≤ (c b₂ : ℤ) * D := by linarith
        have hle' := le_of_mul_le_mul_right hle hD_pos
        omega
      · omega
    have h21 : c b₂ ≤ c b₁ + 1 := by
      by_cases h : 1 ≤ c b₂
      · have hw := hc_water b₁ b₂ h
        change P b₂ + ((c b₂ - 1 : ℕ) : ℤ) * D ≤ P b₁ + (c b₁ : ℤ) * D at hw
        rw [hPb1_eq] at hw
        have hle : ((c b₂ - 1 : ℕ) : ℤ) * D ≤ (c b₁ : ℤ) * D := by linarith
        have hle' := le_of_mul_le_mul_right hle hD_pos
        omega
      · omega
    omega
  set m : ℕ := min (c b₁) (c b₂)
  by_cases hfail :
      m ≤ c ap ∨
      w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < (d₁ : ℤ) * w s₀ 1 + (c ap : ℤ) * w s₀ 2 ∨
      (1 ≤ c s₀ ∧
        ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (m : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
         (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + (m : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2)))
  · exact Or.inr ⟨hcb_diff, hfail⟩
  push Not at hfail
  rcases hfail with ⟨hcap_lt_m, hs0_ap_ok, hbs_ok⟩
  have hm_pos : 1 ≤ m := by omega
  have hm_sum : 2 * m + 1 = c b₁ + c b₂ := by omega
  have hbm_exists : ∃ bm : Fin 4, (bm = b₁ ∨ bm = b₂) ∧ c bm = m ∧ P bm = P b₂ := by
    by_cases hle : c b₁ ≤ c b₂
    · exact ⟨b₁, Or.inl rfl, by simp [m, hle], hPb1_eq⟩
    · exact ⟨b₂, Or.inr rfl, by simp [m, le_of_not_ge hle], rfl⟩
  rcases hbm_exists with ⟨bm, hbm_mem, hcbm, hPbm⟩
  have hne : s₀ ≠ ap ∧ s₀ ≠ b₁ ∧ s₀ ≠ b₂ ∧ ap ≠ b₁ ∧ ap ≠ b₂ ∧ b₁ ≠ b₂ := by
    rcases hs0_A with rfl | rfl <;> rw [hap] <;> rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcov : ∀ i : Fin 4, i = s₀ ∨ i = ap ∨ i = b₁ ∨ i = b₂ := by
    intro i; rcases hs0_A with rfl | rfl <;> rw [hap] <;>
      rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = s₀ then (if k = 0 then 1 else if k = 2 then c s₀ else 0)
    else if i = ap then (if k = 1 then d₁ else if k = 2 then c ap + 1 else 0)
    else (if k = 1 then d₃ else if k = 2 then m else 0)
  left
  refine ⟨x, ?_, ?_⟩
  · intro k
    have hsum_all : ∀ f : Fin 4 → ℕ, (∑ i : Fin 4, f i) = f s₀ + f ap + f b₁ + f b₂ := by
      intro f; rcases hs0_A with rfl | rfl <;> rw [hap] <;>
        rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [Fin.sum_univ_four]; simp; try omega)
    rw [hsum_all]
    fin_cases k
    · simp [x, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm]
    · simp [x, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm]; omega
    · simp [x, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm]; omega
  · have hv_s0 : ∀ i : Fin 4, typeVal (w i) (x s₀) = w i 0 + (c s₀ : ℤ) * w i 2 := by
      intro i; rw [typeVal_fin3]; simp [x]
    have hv_ap : ∀ i : Fin 4, typeVal (w i) (x ap) = (d₁ : ℤ) * w i 1 + ((c ap + 1 : ℕ) : ℤ) * w i 2 := by
      intro i; rw [typeVal_fin3]; simp [x, hne.1.symm]
    have hv_b1 : ∀ i : Fin 4, typeVal (w i) (x b₁) = (d₃ : ℤ) * w i 1 + (m : ℤ) * w i 2 := by
      intro i; rw [typeVal_fin3]; simp [x, hne.2.1.symm, hne.2.2.2.1.symm]
    have hv_b2 : ∀ i : Fin 4, typeVal (w i) (x b₂) = (d₃ : ℤ) * w i 1 + (m : ℤ) * w i 2 := by
      intro i; rw [typeVal_fin3]; simp [x, hne.2.2.1.symm, hne.2.2.2.2.1.symm]
    have unscale : ∀ (i : Fin 4) (a b : ℤ), a * σ i ≤ b * σ i → a ≤ b := fun i a b h =>
      le_of_mul_le_mul_right h (hσ_pos i)
    intro i j k hjk
    by_cases hij : i = j
    · subst hij; have := hpos i k; linarith
    have hA_no_env_B : ∀ (a : Fin 4), (a = s₀ ∨ a = ap) →
        (d₃ : ℤ) * w a 1 + ((m - 1 : ℕ) : ℤ) * w a 2 ≤ typeVal (w a) (x a) := by
      intro a ha
      have hw := hc_water a bm (by omega)
      change P bm + ((c bm - 1 : ℕ) : ℤ) * D ≤ P a + (c a : ℤ) * D at hw
      rw [hcbm, hPbm] at hw
      apply unscale a
      rcases ha with ha | ha <;> rw [ha] at hw ⊢
      · rw [hv_s0 s₀]
        have h1 : ((d₃ : ℤ) * w s₀ 1 + ((m - 1 : ℕ) : ℤ) * w s₀ 2) * σ s₀ =
            (d₃ : ℤ) * (w s₀ 1 * σ s₀) + ((m - 1 : ℕ) : ℤ) * D := by
          calc _ = (d₃ : ℤ) * (w s₀ 1 * σ s₀) + ((m - 1 : ℕ) : ℤ) * (w s₀ 2 * σ s₀) := by ring
            _ = _ := by rw [hσD s₀]
        have h2 : (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2) * σ s₀ = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * D := by
          calc _ = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * (w s₀ 2 * σ s₀) := by ring
            _ = _ := by rw [hσD s₀]
        rw [h1, h2]
        have hPs0' : P s₀ ≤ P b₂ + w s₀ 0 * σ s₀ - (d₃ : ℤ) * (w s₀ 1 * σ s₀) := by
          rw [← hPb1_eq, ← hd23]; exact hPs0_ub_b1
        linarith
      · rw [hv_ap ap]
        have h1 : ((d₃ : ℤ) * w ap 1 + ((m - 1 : ℕ) : ℤ) * w ap 2) * σ ap =
            (d₃ : ℤ) * (w ap 1 * σ ap) + ((m - 1 : ℕ) : ℤ) * D := by
          calc _ = (d₃ : ℤ) * (w ap 1 * σ ap) + ((m - 1 : ℕ) : ℤ) * (w ap 2 * σ ap) := by ring
            _ = _ := by rw [hσD ap]
        have h2 : ((d₁ : ℤ) * w ap 1 + ((c ap + 1 : ℕ) : ℤ) * w ap 2) * σ ap =
            (d₁ : ℤ) * (w ap 1 * σ ap) + ((c ap + 1 : ℕ) : ℤ) * D := by
          calc _ = (d₁ : ℤ) * (w ap 1 * σ ap) + ((c ap + 1 : ℕ) : ℤ) * (w ap 2 * σ ap) := by ring
            _ = _ := by rw [hσD ap]
        rw [h1, h2]
        have hPap' : P ap ≤ P b₂ + ((d₁ : ℤ) - (d₃ : ℤ)) * (w ap 1 * σ ap) := by
          rw [← hPb1_eq, ← hd23]; exact hPap_ub_b1
        have hcap_le : (c ap : ℤ) * D ≤ ((c ap + 1 : ℕ) : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    have hB_no_env_s0_k2 : ∀ (b : Fin 4), (b = b₁ ∨ b = b₂) → 1 ≤ c s₀ →
        w b 0 + ((c s₀ - 1 : ℕ) : ℤ) * w b 2 ≤ (d₃ : ℤ) * w b 1 + (m : ℤ) * w b 2 := by
      intro b hb hcs0
      have hw := hc_water bm s₀ hcs0
      change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P bm + (c bm : ℤ) * D at hw
      rw [hcbm, hPbm] at hw
      apply unscale b
      have h1 : (w b 0 + ((c s₀ - 1 : ℕ) : ℤ) * w b 2) * σ b = w b 0 * σ b + ((c s₀ - 1 : ℕ) : ℤ) * D := by
        calc _ = w b 0 * σ b + ((c s₀ - 1 : ℕ) : ℤ) * (w b 2 * σ b) := by ring
          _ = _ := by rw [hσD b]
      have h2 : ((d₃ : ℤ) * w b 1 + (m : ℤ) * w b 2) * σ b = (d₃ : ℤ) * (w b 1 * σ b) + (m : ℤ) * D := by
        calc _ = (d₃ : ℤ) * (w b 1 * σ b) + (m : ℤ) * (w b 2 * σ b) := by ring
          _ = _ := by rw [hσD b]
      rw [h1, h2]
      rcases hb with hb | hb <;> rw [hb]
      · have hwb : w b₁ 0 * σ b₁ - P s₀ ≤ (d₃ : ℤ) * (w b₁ 1 * σ b₁) - P b₂ := by
          rw [← hPb1_eq, ← hd23]; exact hwal_b1_s0
        linarith
      · linarith [hPs0_ge_αb2, hPb2]
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hcov i with hi | hi | hi | hi <;> rcases hcov j with hj | hj | hj | hj <;>
      (rw [hi] at hij ⊢; rw [hj] at hjk hij ⊢)
    · exact absurd rfl hij
    · rw [hv_s0 s₀, hv_ap s₀]
      have h1 : x ap k = (if k = 1 then d₁ else if k = 2 then c ap + 1 else 0) := by simp [x, hne.1.symm]
      rw [h1] at hjk
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · push_cast; linarith
      · push_cast; linarith
    · have hA := hA_no_env_B s₀ (Or.inl rfl)
      rw [hv_b1 s₀]
      have h1 : x b₁ k = (if k = 1 then d₃ else if k = 2 then m else 0) := by
        simp [x, hne.2.1.symm, hne.2.2.2.1.symm]
      rw [h1] at hjk
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hm_cast] at hA
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · linarith
      · linarith
    · have hA := hA_no_env_B s₀ (Or.inl rfl)
      rw [hv_b2 s₀]
      have h1 : x b₂ k = (if k = 1 then d₃ else if k = 2 then m else 0) := by
        simp [x, hne.2.2.1.symm, hne.2.2.2.2.1.symm]
      rw [h1] at hjk
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hm_cast] at hA
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · linarith
      · linarith
    · rw [hv_ap ap, hv_s0 ap]
      have h1 : x s₀ k = (if k = 0 then 1 else if k = 2 then c s₀ else 0) := by simp [x]
      rw [h1] at hjk
      rcases hk3 with rfl | rfl | rfl
      · by_cases hcs0 : 1 ≤ c s₀
        · have hw := hc_water ap s₀ hcs0
          change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P ap + (c ap : ℤ) * D at hw
          apply unscale ap
          have hl : (w ap 0 + (c s₀ : ℤ) * w ap 2 - w ap 0) * σ ap = (c s₀ : ℤ) * D := by
            calc _ = (c s₀ : ℤ) * (w ap 2 * σ ap) := by ring
              _ = _ := by rw [hσD ap]
          have hr : ((d₁ : ℤ) * w ap 1 + ((c ap + 1 : ℕ) : ℤ) * w ap 2) * σ ap =
              (d₁ : ℤ) * (w ap 1 * σ ap) + ((c ap + 1 : ℕ) : ℤ) * D := by
            calc _ = (d₁ : ℤ) * (w ap 1 * σ ap) + ((c ap + 1 : ℕ) : ℤ) * (w ap 2 * σ ap) := by ring
              _ = _ := by rw [hσD ap]
          rw [hl, hr]
          have hcs0_cast : ((c s₀ - 1 : ℕ) : ℤ) * D + D = (c s₀ : ℤ) * D := by
            have : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
            rw [this]; ring
          have hcap_cast : ((c ap + 1 : ℕ) : ℤ) * D = (c ap : ℤ) * D + D := by push_cast; ring
          have hαap_pos : 0 < w ap 0 * σ ap := mul_pos (hpos ap 0) (hσ_pos ap)
          linarith [hPap_ub_s0]
        · have hcs0_0 : c s₀ = 0 := by omega
          rw [hcs0_0]
          have h0 : ((0 : ℕ) : ℤ) * w ap 2 = 0 := by simp
          have hnn1 : 0 ≤ (d₁ : ℤ) * w ap 1 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos ap 1))
          have hnn2 : 0 ≤ ((c ap + 1 : ℕ) : ℤ) * w ap 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos ap 2))
          linarith
      · simp at hjk
      · simp at hjk
        have hw := hc_water ap s₀ hjk
        change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P ap + (c ap : ℤ) * D at hw
        apply unscale ap
        have hl : (w ap 0 + (c s₀ : ℤ) * w ap 2 - w ap 2) * σ ap =
            w ap 0 * σ ap + ((c s₀ - 1 : ℕ) : ℤ) * D := by
          have : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
          rw [this]; calc _ = w ap 0 * σ ap + ((c s₀ : ℤ) - 1) * (w ap 2 * σ ap) := by ring
            _ = _ := by rw [hσD ap]
        have hr : ((d₁ : ℤ) * w ap 1 + ((c ap + 1 : ℕ) : ℤ) * w ap 2) * σ ap =
            (d₁ : ℤ) * (w ap 1 * σ ap) + ((c ap + 1 : ℕ) : ℤ) * D := by
          calc _ = (d₁ : ℤ) * (w ap 1 * σ ap) + ((c ap + 1 : ℕ) : ℤ) * (w ap 2 * σ ap) := by ring
            _ = _ := by rw [hσD ap]
        rw [hl, hr]
        have hcap_le : (c ap : ℤ) * D ≤ ((c ap + 1 : ℕ) : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith [hPap_ub_s0]
    · exact absurd rfl hij
    · have hA := hA_no_env_B ap (Or.inr rfl)
      rw [hv_b1 ap]
      have h1 : x b₁ k = (if k = 1 then d₃ else if k = 2 then m else 0) := by
        simp [x, hne.2.1.symm, hne.2.2.2.1.symm]
      rw [h1] at hjk
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hm_cast] at hA
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · linarith
      · linarith
    · have hA := hA_no_env_B ap (Or.inr rfl)
      rw [hv_b2 ap]
      have h1 : x b₂ k = (if k = 1 then d₃ else if k = 2 then m else 0) := by
        simp [x, hne.2.2.1.symm, hne.2.2.2.2.1.symm]
      rw [h1] at hjk
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hm_cast] at hA
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · linarith
      · linarith
    · rw [hv_b1 b₁, hv_s0 b₁]
      have h1 : x s₀ k = (if k = 0 then 1 else if k = 2 then c s₀ else 0) := by simp [x]
      rw [h1] at hjk
      rcases hk3 with rfl | rfl | rfl
      · by_cases hcs0 : 1 ≤ c s₀
        · by_cases hα : w b₁ 0 < w b₁ 2
          · have hok := (hbs_ok hcs0).1 hα; rw [hd23] at hok; linarith
          · have hk2 := hB_no_env_s0_k2 b₁ (Or.inl rfl) hcs0
            have hcs0_cast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
            rw [hcs0_cast] at hk2; linarith
        · have hcs0_0 : c s₀ = 0 := by omega
          rw [hcs0_0]; simp
          have hnn1 : 0 ≤ (d₃ : ℤ) * w b₁ 1 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₁ 1))
          have hnn2 : 0 ≤ (m : ℤ) * w b₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₁ 2))
          linarith
      · simp at hjk
      · simp at hjk
        have hk2 := hB_no_env_s0_k2 b₁ (Or.inl rfl) hjk
        have hcs0_cast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
        rw [hcs0_cast] at hk2; linarith
    · rw [hv_b1 b₁, hv_ap b₁]
      have h1 : x ap k = (if k = 1 then d₁ else if k = 2 then c ap + 1 else 0) := by simp [x, hne.1.symm]
      rw [h1] at hjk
      have hd1_le : (d₁ : ℤ) - 1 ≤ (d₃ : ℤ) := by omega
      have hcap_le : ((c ap + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by omega
      have hβ_le : ((d₁ : ℤ) - 1) * w b₁ 1 ≤ (d₃ : ℤ) * w b₁ 1 :=
        mul_le_mul_of_nonneg_right hd1_le (le_of_lt (hpos b₁ 1))
      have h2_le : ((c ap + 1 : ℕ) : ℤ) * w b₁ 2 ≤ (m : ℤ) * w b₁ 2 :=
        mul_le_mul_of_nonneg_right hcap_le (le_of_lt (hpos b₁ 2))
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · linarith
      · linarith
    · exact absurd rfl hij
    · rw [hv_b1 b₁, hv_b2 b₁]; have := hpos b₁ k; linarith
    · rw [hv_b2 b₂, hv_s0 b₂]
      have h1 : x s₀ k = (if k = 0 then 1 else if k = 2 then c s₀ else 0) := by simp [x]
      rw [h1] at hjk
      rcases hk3 with rfl | rfl | rfl
      · by_cases hcs0 : 1 ≤ c s₀
        · by_cases hα : w b₂ 0 < w b₂ 2
          · have hok := (hbs_ok hcs0).2 hα; linarith
          · have hk2 := hB_no_env_s0_k2 b₂ (Or.inr rfl) hcs0
            have hcs0_cast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
            rw [hcs0_cast] at hk2; linarith
        · have hcs0_0 : c s₀ = 0 := by omega
          rw [hcs0_0]; simp
          have hnn1 : 0 ≤ (d₃ : ℤ) * w b₂ 1 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₂ 1))
          have hnn2 : 0 ≤ (m : ℤ) * w b₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₂ 2))
          linarith
      · simp at hjk
      · simp at hjk
        have hk2 := hB_no_env_s0_k2 b₂ (Or.inr rfl) hjk
        have hcs0_cast : ((c s₀ - 1 : ℕ) : ℤ) = (c s₀ : ℤ) - 1 := by omega
        rw [hcs0_cast] at hk2; linarith
    · rw [hv_b2 b₂, hv_ap b₂]
      have h1 : x ap k = (if k = 1 then d₁ else if k = 2 then c ap + 1 else 0) := by simp [x, hne.1.symm]
      rw [h1] at hjk
      have hd1_le : (d₁ : ℤ) - 1 ≤ (d₃ : ℤ) := by omega
      have hcap_le : ((c ap + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by omega
      have hβ_le : ((d₁ : ℤ) - 1) * w b₂ 1 ≤ (d₃ : ℤ) * w b₂ 1 :=
        mul_le_mul_of_nonneg_right hd1_le (le_of_lt (hpos b₂ 1))
      have h2_le : ((c ap + 1 : ℕ) : ℤ) * w b₂ 2 ≤ (m : ℤ) * w b₂ 2 :=
        mul_le_mul_of_nonneg_right hcap_le (le_of_lt (hpos b₂ 2))
      rcases hk3 with rfl | rfl | rfl
      · simp at hjk
      · linarith
      · linarith
    · rw [hv_b2 b₂, hv_b1 b₂]; have := hpos b₂ k; linarith
    · exact absurd rfl hij

/-- **Unified Balanced-3-Slot Sharp Dichotomy (`1 ≤ d₃ = d₂ ≤ d₁ ≤ d₃ + 1`)**:
For any `β`-sorted `|A| = 2` profile with `1 < |N₀|`, `d₁ + d₂ + d₃ = M₁`, `1 ≤ d₃ = d₂ ≤ d₁ ≤ d₃ + 1`,
and `d₃ ≤ M₂`, either a complete `IsTypeCountEFX0` allocation exists, or:
1. `s₀ ∈ B` with direct Walrasian/surplus/reserve/waterfill/B-priority/alpha-priority bounds and
   `s0B_bal_efx0_or_obs` obstruction; or
2. `s₀ ∈ A` with `s0A_pstar_walrasian` + `bal_top_s0A_no_obs_cap0` + `bal_top_s0A_parity_shift`. -/
theorem b2_bal3_sharp_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ d₁ d₂ d₃ : ℕ} (hd3_pos : 1 ≤ d₃) (hd23 : d₂ = d₃) (hd21 : d₂ ≤ d₁)
    (hd13 : d₁ ≤ d₃ + 1) (hd_sum : d₁ + d₂ + d₃ = M₁) {M₂ : ℕ} (hM2 : d₃ ≤ M₂) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (s₀ u₁ u₂ u₃ : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 2 ∨ s₀ = 3) ∧
      u₃ = (if s₀ = 2 then 3 else 2) ∧
      ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
      (∀ a : Fin 4, (a = 0 ∨ a = 1) →
        w a 0 * σ a + (d₁ : ℤ) * (w (if a = 0 then 1 else 0) 1 * σ (if a = 0 then 1 else 0)) +
          (d₂ : ℤ) * (w 2 1 * σ 2) + (d₃ : ℤ) * (w 3 1 * σ 3) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w 0 1 * σ 0) + (d₂ : ℤ) * (w 1 1 * σ 1) +
          (d₃ : ℤ) * (w u₃ 1 * σ u₃)) ∧
      w u₃ 0 * σ u₃ + (d₃ : ℤ) * (w s₀ 1 * σ s₀) ≤
        w s₀ 0 * σ s₀ + (d₃ : ℤ) * (w u₃ 1 * σ u₃) ∧
      ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
      c s₀ + c u₁ + c u₂ + c u₃ = M₂ ∧
      P u₂ = P u₃ ∧
      (d₃ : ℤ) * (w 3 1 * σ 3) ≤ P u₃ ∧
      P u₃ ≤ (d₃ : ℤ) * (w u₃ 1 * σ u₃) ∧
      P s₀ ≤ w s₀ 0 * σ s₀ ∧
      P s₀ ≤ P u₃ + w s₀ 0 * σ s₀ - (d₃ : ℤ) * (w s₀ 1 * σ s₀) ∧
      P u₃ ≤ P s₀ + (d₃ : ℤ) * (w u₃ 1 * σ u₃) - w u₃ 0 * σ u₃ ∧
      P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ P u₁ ∧
      P u₁ ≤ P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
      P u₁ ≤ (d₁ : ℤ) * (w u₁ 1 * σ u₁) ∧
      P u₁ ≤ P s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ ∧
      P u₂ ≤ P s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ ∧
      P s₀ + (d₂ : ℤ) * (w s₀ 1 * σ s₀) - w s₀ 0 * σ s₀ ≤ P u₂ ∧
      P s₀ + (d₁ : ℤ) * (w s₀ 1 * σ s₀) - w s₀ 0 * σ s₀ ≤ P u₁ ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4,
        ((w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 ≤ w i 1 ∧ w j 2 ≤ w j 1)) →
        w j 0 * σ j < w i 0 * σ i → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      c u₁ ≤ c u₃ ∧ c u₂ ≤ c u₃ ∧ c u₃ ≤ c u₂ + 1 ∧
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₁ : ℤ) * w s₀ 2) ∨
       (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₂ : ℤ) * w s₀ 2) ∨
       (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₃ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₃ : ℤ) * w s₀ 2) ∨
       (1 ≤ c s₀ ∧
        ((w u₁ 0 < w u₁ 2 ∧ (d₁ : ℤ) * w u₁ 1 + (c u₁ : ℤ) * w u₁ 2 < (c s₀ : ℤ) * w u₁ 2) ∨
         (w u₂ 0 < w u₂ 2 ∧ (d₂ : ℤ) * w u₂ 1 + (c u₂ : ℤ) * w u₂ 2 < (c s₀ : ℤ) * w u₂ 2) ∨
         (w u₃ 0 < w u₃ 2 ∧ (d₃ : ℤ) * w u₃ 1 + (c u₃ : ℤ) * w u₃ 2 < (c s₀ : ℤ) * w u₃ 2))))) ∨
    (∃ (s₀ ap b₁ b₂ : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 0 ∨ s₀ = 1) ∧
      ap = (if s₀ = 0 then 1 else 0) ∧
      ((b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2)) ∧
      w b₂ 1 * σ b₂ ≤ w b₁ 1 * σ b₁ ∧
      c s₀ + c ap + c b₁ + c b₂ = M₂ ∧
      P b₂ = (d₃ : ℤ) * (w b₂ 1 * σ b₂) ∧
      P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * σ b₁) ∧
      ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ ∧
      min (P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀))
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀ ∧
      P s₀ ≤ w s₀ 0 * σ s₀ ∧
      w b₂ 0 * σ b₂ ≤ P s₀ ∧
      P s₀ ≤ P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀) ∧
      P s₀ ≤ P b₂ + w s₀ 0 * σ s₀ - (d₃ : ℤ) * (w s₀ 1 * σ s₀) ∧
      P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) ∧
      P ap ≤ P s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) - w ap 0 * σ ap ∧
      w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) ∧
      (∀ b : Fin 4, (b = 2 ∨ b = 3) →
        w b 0 * σ b + (d₁ : ℤ) * (w 0 1 * σ 0) + (d₂ : ℤ) * (w 1 1 * σ 1) +
          (d₃ : ℤ) * (w (if b = 2 then 3 else 2) 1 * σ (if b = 2 then 3 else 2)) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) +
          (d₂ : ℤ) * (w b₁ 1 * σ b₁) + (d₃ : ℤ) * (w b₂ 1 * σ b₂)) ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      ((1 ≤ c s₀ ∧
        ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
         (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
       ((c b₁ = c b₂ + 1 ∨ c b₂ = c b₁ + 1) ∧
        (min (c b₁) (c b₂) ≤ c ap ∨
         w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < (d₁ : ℤ) * w s₀ 1 + (c ap : ℤ) * w s₀ 2 ∨
         (1 ≤ c s₀ ∧
          ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + ((min (c b₁) (c b₂) : ℕ) : ℤ) * w b₁ 2 <
              (c s₀ : ℤ) * w b₁ 2) ∨
           (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + ((min (c b₁) (c b₂) : ℕ) : ℤ) * w b₂ 2 <
              (c s₀ : ℤ) * w b₂ 2))))))) := by
  intro σ D
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  have hfin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by intro i; fin_cases i <;> simp
  have hβ3_min : ∀ i : Fin 4, β 3 ≤ β i := by
    intro i; rcases hfin4 i with rfl | rfl | rfl | rfl <;> linarith [hβ0, hβ1, hβ2, hβ3, hβ10, hβ32]
  rcases exists_b2_alpha_prio_base hpos M₁ M₂ 0 d₁ d₂ d₃ (by omega) with
    ⟨π, P, c, hx_alloc, hc_sum, hy_s0_raw, hy_other, hy_ord, hv_max, hwal, hsurp, hres, hwalk_nz,
      hc_water, hc_prio, hc_alpha, _, hefx_mk⟩
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then d₁ else 0)
    else if r = 2 then (if k = 1 then d₂ else 0)
    else (if k = 1 then d₃ else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 4, s = π.symm 0 := ⟨_, rfl⟩
  have hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0 := by
    ext k; fin_cases k <;> simp [y, y₀, hs₀]
  have hy_other' : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0 := fun i hi =>
    hy_other i (by rwa [← hs₀])
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3, hy_s0]; simp [α]
  have hval_non0 : ∀ i r : Fin 4, i ≠ s₀ → typeVal (w r) (y i) * σ r = (y i 1 : ℤ) * β r := by
    intro i r hi
    rcases hy_other' i hi with ⟨h0, h2⟩
    rw [typeVal_fin3, h0, h2]; simp [β]; ring
  have hπ_ne0 : ∀ i : Fin 4, i ≠ s₀ → π i ≠ 0 := fun i hi h =>
    hi (by rw [hs₀]; exact (π.symm_apply_eq.mpr h.symm).symm)
  have hπ_vals : ∀ i : Fin 4, i ≠ s₀ → y i 1 = d₁ ∨ y i 1 = d₃ := by
    intro i hi
    have hne0 := hπ_ne0 i hi
    have hcases : π i = 1 ∨ π i = 2 ∨ π i = 3 := by omega
    rcases hcases with h | h | h <;> simp [y, y₀, h, hd23]
  have hy_sum1 : ∑ i : Fin 4, y i 1 = d₁ + d₂ + d₃ := by
    have h1 := Equiv.sum_comp π (fun r : Fin 4 => y₀ r 1)
    change (∑ i : Fin 4, y i 1) = ∑ r : Fin 4, y₀ r 1 at h1
    rw [h1, Fin.sum_univ_four]; simp [y₀]
  by_cases hs0_B : s₀ = 2 ∨ s₀ = 3
  · -- Branch 1: `s₀ ∈ B`
    right; left
    obtain ⟨u₃, hu₃⟩ : ∃ u : Fin 4, u = (if s₀ = 2 then 3 else 2) := ⟨_, rfl⟩
    have hu3_B : u₃ = 2 ∨ u₃ = 3 := by rcases hs0_B with h | h <;> rw [hu₃, h] <;> simp
    have hs0_ne_u3 : s₀ ≠ u₃ := by rcases hs0_B with h | h <;> rw [hu₃, h] <;> decide
    have hu3_12 : w u₃ 1 < w u₃ 2 := by rcases hu3_B with rfl | rfl <;> assumption
    have hβu3_lt : β u₃ < D := by rcases hu3_B with rfl | rfl <;> assumption
    have hu3_ne0 : u₃ ≠ 0 := by rcases hu3_B with rfl | rfl <;> decide
    have hu3_ne1 : u₃ ≠ 1 := by rcases hu3_B with rfl | rfl <;> decide
    have hs0_ne0 : s₀ ≠ 0 := by rcases hs0_B with h | h <;> rw [h] <;> decide
    have hs0_ne1 : s₀ ≠ 1 := by rcases hs0_B with h | h <;> rw [h] <;> decide
    have hy_u3_le0 : y u₃ 1 ≤ y 0 1 :=
      hy_ord 0 u₃ (by rw [← hs₀]; exact hs0_ne0.symm)
        (by rw [← hs₀]; exact hs0_ne_u3.symm) (by linarith)
    have hy_u3_le1 : y u₃ 1 ≤ y 1 1 :=
      hy_ord 1 u₃ (by rw [← hs₀]; exact hs0_ne1.symm)
        (by rw [← hs₀]; exact hs0_ne_u3.symm) (by linarith)
    have hy_s0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
    have hy_sum_013 : y 0 1 + y 1 1 + y u₃ 1 = d₁ + d₂ + d₃ := by
      have hsum4 : ∑ i : Fin 4, y i 1 = y 0 1 + y 1 1 + y s₀ 1 + y u₃ 1 := by
        rcases hs0_B with h | h <;> rw [hu₃, h] <;> (rw [Fin.sum_univ_four]; simp; try omega)
      omega
    have hyu3_1 : y u₃ 1 = d₃ := by
      rcases hπ_vals u₃ hs0_ne_u3.symm with h | h
      · rcases hπ_vals 0 hs0_ne0.symm with h0 | h0 <;> rcases hπ_vals 1 hs0_ne1.symm with h1 | h1 <;> omega
      · exact h
    have hy_u3 : y u₃ = fun k => if k = 1 then d₃ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' u₃ hs0_ne_u3.symm).1
      · exact hyu3_1
      · exact (hy_other' u₃ hs0_ne_u3.symm).2
    have hu12_ex : ∃ u₁ u₂ : Fin 4,
        ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
        y u₁ 1 = d₁ ∧ y u₂ 1 = d₂ ∧
        ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ := by
      by_cases h0_d1 : y 0 1 = d₁
      · refine ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0_d1, by omega, ?_⟩
        exact mul_le_mul_of_nonneg_left hβ10 (by omega)
      · rcases hπ_vals 0 hs0_ne0.symm with h0 | h0
        · exact absurd h0 h0_d1
        · have h1_d1 : y 1 1 = d₁ := by omega
          have hβ0_le1 : β 0 ≤ β 1 := by
            by_contra hlt; push Not at hlt
            have hle : y 1 1 ≤ y 0 1 := hy_ord 0 1 (by rw [← hs₀]; exact hs0_ne0.symm)
              (by rw [← hs₀]; exact hs0_ne1.symm) hlt
            omega
          refine ⟨1, 0, Or.inr ⟨rfl, rfl⟩, h1_d1, by omega, ?_⟩
          exact mul_le_mul_of_nonneg_left hβ0_le1 (by omega)
    rcases hu12_ex with ⟨u₁, u₂, hu12_pair, hyu1_1, hyu2_1, hβ_u21⟩
    have hu1_ne_s0 : u₁ ≠ s₀ := by rcases hu12_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hs0_ne0.symm; exact hs0_ne1.symm]
    have hu2_ne_s0 : u₂ ≠ s₀ := by rcases hu12_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hs0_ne1.symm; exact hs0_ne0.symm]
    have hu1_21 : w u₁ 2 < w u₁ 1 := by rcases hu12_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hu2_21 : w u₂ 2 < w u₂ 1 := by rcases hu12_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hy_u1 : y u₁ = fun k => if k = 1 then d₁ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' u₁ hu1_ne_s0).1
      · exact hyu1_1
      · exact (hy_other' u₁ hu1_ne_s0).2
    have hy_u2 : y u₂ = fun k => if k = 1 then d₂ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' u₂ hu2_ne_s0).1
      · exact hyu2_1
      · exact (hy_other' u₂ hu2_ne_s0).2
    have hv_u1 : ∀ r : Fin 4, typeVal (w r) (y u₁) * σ r = (d₁ : ℤ) * β r := fun r => by
      rw [hval_non0 u₁ r hu1_ne_s0, hyu1_1]
    have hv_u2 : ∀ r : Fin 4, typeVal (w r) (y u₂) * σ r = (d₂ : ℤ) * β r := fun r => by
      rw [hval_non0 u₂ r hu2_ne_s0, hyu2_1]
    have hv_u3 : ∀ r : Fin 4, typeVal (w r) (y u₃) * σ r = (d₃ : ℤ) * β r := fun r => by
      rw [hval_non0 u₃ r hs0_ne_u3.symm, hyu3_1]
    have hcov_B : ∀ i : Fin 4, i = u₁ ∨ i = u₂ ∨ i = s₀ ∨ i = u₃ := by
      intro i; rcases hu12_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs0_B with h | h <;>
        rw [hu₃, h] <;> fin_cases i <;> simp
    have hsum_B : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f s₀ + f u₁ + f u₂ + f u₃ := by
      intro f; rcases hu12_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs0_B with h | h <;>
        rw [hu₃, h] <;> (rw [Fin.sum_univ_four]; simp; ring)
    have hc_sum4 : c s₀ + c u₁ + c u₂ + c u₃ = M₂ := by
      have h := hsum_B (fun i => (c i : ℤ))
      have hcz : (∑ i : Fin 4, (c i : ℤ)) = (M₂ : ℤ) := by exact_mod_cast hc_sum
      rw [hcz] at h; omega
    have hW_A_le : ∀ a : Fin 4, (a = 0 ∨ a = 1) →
        α a + (d₁ : ℤ) * β (if a = 0 then 1 else 0) + (d₂ : ℤ) * β 2 + (d₃ : ℤ) * β 3 ≤
        α s₀ + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 + (d₃ : ℤ) * β u₃ := by
      intro a ha
      have hbase_eq : (d₁ : ℤ) * β u₁ + (d₂ : ℤ) * β u₂ = (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 := by
        rcases hu12_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · ring
        · have hβ01 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 := hβ_u21
          have hβ10' : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
            mul_le_mul_of_nonneg_left hβ10 (by omega)
          linarith
      -- Compare `y` against the permutation `τ` giving `a` the `s₀`-slot, `a'` the `u₁`-slot, `s₀` the `u₂`-slot, `u₃` the `u₃`-slot:
      let ap : Fin 4 := if a = 0 then 1 else 0
      have hτ_ex : ∃ τ : Equiv.Perm (Fin 4),
          τ a = s₀ ∧ τ ap = u₁ ∧ τ s₀ = u₂ ∧ τ u₃ = u₃ := by
        rcases ha with rfl | rfl <;> rcases hu12_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hs0_B with hs | hs
        · refine ⟨Equiv.swap 0 2 |>.trans (Equiv.swap 0 1), ?_, ?_, ?_, ?_⟩ <;>
            (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 0 3 |>.trans (Equiv.swap 0 1), ?_, ?_, ?_, ?_⟩ <;>
            (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 0 2, ?_, ?_, ?_, ?_⟩ <;> (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 0 3, ?_, ?_, ?_, ?_⟩ <;> (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_, ?_⟩ <;> (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 1 3, ?_, ?_, ?_, ?_⟩ <;> (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 1 2 |>.trans (Equiv.swap 0 1), ?_, ?_, ?_, ?_⟩ <;>
            (simp only [hu₃, hs, ap]; decide)
        · refine ⟨Equiv.swap 1 3 |>.trans (Equiv.swap 0 1), ?_, ?_, ?_, ?_⟩ <;>
            (simp only [hu₃, hs, ap]; decide)
      rcases hτ_ex with ⟨τ, hτa, hτap, hτs0, hτu3⟩
      have hm := hv_max τ
      have hsum_lhs : ∑ i : Fin 4, typeVal (w i) (y (τ i)) * σ i =
          α a + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β s₀ + (d₃ : ℤ) * β u₃ := by
        have h4 : ∑ i : Fin 4, typeVal (w i) (y (τ i)) * σ i =
            typeVal (w a) (y (τ a)) * σ a + typeVal (w ap) (y (τ ap)) * σ ap +
              typeVal (w s₀) (y (τ s₀)) * σ s₀ + typeVal (w u₃) (y (τ u₃)) * σ u₃ := by
          rcases ha with rfl | rfl <;> rcases hs0_B with hs | hs <;>
            simp [ap, hu₃, hs, Fin.sum_univ_four] <;> ring
        rw [h4, hτa, hτap, hτs0, hτu3, hv_s0 a, hv_u1 ap, hv_u2 s₀, hv_u3 u₃]
      have hsum_rhs : ∑ i : Fin 4, typeVal (w i) (y i) * σ i =
          α s₀ + (d₁ : ℤ) * β u₁ + (d₂ : ℤ) * β u₂ + (d₃ : ℤ) * β u₃ := by
        rw [hsum_B, hv_s0 s₀, hv_u1 u₁, hv_u2 u₂, hv_u3 u₃]
      rw [hsum_lhs, hsum_rhs] at hm
      have hB_swap : (d₂ : ℤ) * β 2 + (d₃ : ℤ) * β 3 = (d₂ : ℤ) * β s₀ + (d₃ : ℤ) * β u₃ := by
        rcases hs0_B with hs | hs <;> rw [hu₃, hs] <;> (simp [hd23]; try ring)
      linarith
    have hW_u3_le : α u₃ + (d₃ : ℤ) * β s₀ ≤ α s₀ + (d₃ : ℤ) * β u₃ := by
      have hm := hv_max (Equiv.swap s₀ u₃)
      rw [hsum_B, hsum_B] at hm
      have hu1_ne_u3 : u₁ ≠ u₃ := by rcases hu12_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hu3_ne0.symm; exact hu3_ne1.symm]
      have hu2_ne_u3 : u₂ ≠ u₃ := by rcases hu12_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hu3_ne1.symm; exact hu3_ne0.symm]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hu1_ne_s0 hu1_ne_u3,
        Equiv.swap_apply_of_ne_of_ne hu2_ne_s0 hu2_ne_u3] at hm
      rw [hv_u3 s₀, hv_u1 u₁, hv_u2 u₂, hv_s0 u₃, hv_s0 s₀, hv_u3 u₃] at hm
      linarith
    have hPu2_eq_u3 : P u₂ = P u₃ := by
      have h1 := hwal u₂ u₃; rw [hv_u3 u₂, hv_u2 u₂, hd23] at h1
      have h2 := hwal u₃ u₂; rw [hv_u2 u₃, hv_u3 u₃, hd23] at h2
      linarith
    have hPu3_lb : (d₃ : ℤ) * β 3 ≤ P u₃ := by
      rcases hres u₃ with ⟨j₀, hj₀⟩
      rw [hv_u3 j₀] at hj₀
      have := mul_le_mul_of_nonneg_left (hβ3_min j₀) (Nat.cast_nonneg d₃)
      linarith
    have hPu3_ub : P u₃ ≤ (d₃ : ℤ) * β u₃ := by have h := hsurp u₃; rwa [hv_u3 u₃] at h
    have hPs0_ub : P s₀ ≤ α s₀ := by have h := hsurp s₀; rwa [hv_s0 s₀] at h
    have hPs0_ub_u3 : P s₀ ≤ P u₃ + α s₀ - (d₃ : ℤ) * β s₀ := by
      have h := hwal s₀ u₃; rw [hv_u3 s₀, hv_s0 s₀] at h; linarith
    have hPu3_ub_s0 : P u₃ ≤ P s₀ + (d₃ : ℤ) * β u₃ - α u₃ := by
      have h := hwal u₃ s₀; rw [hv_s0 u₃, hv_u3 u₃] at h; linarith
    have hPu1_lb_u2 : P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ P u₁ := by
      have h := hwal u₂ u₁; rw [hv_u1 u₂, hv_u2 u₂] at h; linarith
    have hPu1_ub_u2 : P u₁ ≤ P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ := by
      have h := hwal u₁ u₂; rw [hv_u2 u₁, hv_u1 u₁] at h; linarith
    have hPu1_ub : P u₁ ≤ (d₁ : ℤ) * β u₁ := by have h := hsurp u₁; rwa [hv_u1 u₁] at h
    have hPu1_ub_s0 : P u₁ ≤ P s₀ + (d₁ : ℤ) * β u₁ - α u₁ := by
      have h := hwal u₁ s₀; rw [hv_s0 u₁, hv_u1 u₁] at h; linarith
    have hPu2_ub_s0 : P u₂ ≤ P s₀ + (d₂ : ℤ) * β u₂ - α u₂ := by
      have h := hwal u₂ s₀; rw [hv_s0 u₂, hv_u2 u₂] at h; linarith
    have hPu2_lb_s0 : P s₀ + (d₂ : ℤ) * β s₀ - α s₀ ≤ P u₂ := by
      have h := hwal s₀ u₂; rw [hv_u2 s₀, hv_s0 s₀] at h; linarith
    have hPu1_lb_s0 : P s₀ + (d₁ : ℤ) * β s₀ - α s₀ ≤ P u₁ := by
      have h := hwal s₀ u₁; rw [hv_u1 s₀, hv_s0 s₀] at h; linarith
    rcases s0B_bal_efx0_or_obs hpos hd3_pos (le_of_eq hd23.symm) hd21 hd13
        hcov_B hu1_21 hu2_21 hu3_12 hy_s0 hy_u1 hy_u2 hy_u3 hwal hc_water hc_prio hefx_mk hefx with
      ⟨hcu1_le, _, hcu2_le, hcu3_le, hobs_B⟩
    exact ⟨s₀, u₁, u₂, u₃, P, c, hs0_B, hu₃, hu12_pair, hW_A_le, hW_u3_le, hβ_u21, hc_sum4,
      hPu2_eq_u3, hPu3_lb, hPu3_ub, hPs0_ub, hPs0_ub_u3, hPu3_ub_s0, hPu1_lb_u2, hPu1_ub_u2,
      hPu1_ub, hPu1_ub_s0, hPu2_ub_s0, hPu2_lb_s0, hPu1_lb_s0, hc_water, hc_prio, hc_alpha,
      hcu1_le, hcu2_le, hcu3_le hd23, hobs_B⟩
  · -- Branch 2: `s₀ ∈ A`
    have hs0_A : s₀ = 0 ∨ s₀ = 1 := by
      rcases hfin4 s₀ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (Or.inl h) hs0_B
      · exact absurd (Or.inr h) hs0_B
    obtain ⟨ap, hap⟩ : ∃ a : Fin 4, a = (if s₀ = 0 then 1 else 0) := ⟨_, rfl⟩
    let b₁ : Fin 4 := 2
    let b₂ : Fin 4 := 3
    have hs0_ap : s₀ ≠ ap := by rcases hs0_A with h | h <;> rw [hap, h] <;> decide
    have hs0_b1 : s₀ ≠ b₁ := by rcases hs0_A with h | h <;> rw [h] <;> decide
    have hs0_b2 : s₀ ≠ b₂ := by rcases hs0_A with h | h <;> rw [h] <;> decide
    have hap_b1 : ap ≠ b₁ := by rcases hs0_A with h | h <;> rw [hap, h] <;> decide
    have hap_b2 : ap ≠ b₂ := by rcases hs0_A with h | h <;> rw [hap, h] <;> decide
    have hb1_b2 : b₁ ≠ b₂ := by decide
    have hcov_A : ∀ i : Fin 4, i = s₀ ∨ i = ap ∨ i = b₁ ∨ i = b₂ := by
      intro i; rcases hs0_A with h | h <;> rw [hap, h] <;> fin_cases i <;> simp [b₁, b₂]
    have hs0_21 : w s₀ 2 < w s₀ 1 := by rcases hs0_A with rfl | rfl <;> assumption
    have hap_21 : w ap 2 < w ap 1 := by rcases hs0_A with h | h <;> rw [hap, h] <;> simp [h0A, h1A]
    have hβ_s0 : D < β s₀ := by rcases hs0_A with rfl | rfl <;> assumption
    have hβ_ap : D < β ap := by rcases hs0_A with h | h <;> rw [hap, h] <;> simp [hβ0, hβ1]
    have hy_b1_le : y b₁ 1 ≤ y ap 1 :=
      hy_ord ap b₁ (by rw [← hs₀]; exact hs0_ap.symm)
        (by rw [← hs₀]; exact hs0_b1.symm) (by linarith)
    have hy_b2_le : y b₂ 1 ≤ y ap 1 :=
      hy_ord ap b₂ (by rw [← hs₀]; exact hs0_ap.symm)
        (by rw [← hs₀]; exact hs0_b2.symm) (by linarith)
    have hy_s0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
    have hy_sum_A : y ap 1 + y b₁ 1 + y b₂ 1 = d₁ + d₂ + d₃ := by
      have h4 : ∑ i : Fin 4, y i 1 = y s₀ 1 + y ap 1 + y b₁ 1 + y b₂ 1 := by
        rcases hs0_A with h | h <;> rw [hap, h] <;> (rw [Fin.sum_univ_four]; simp [b₁, b₂]; try omega)
      omega
    have hy_ap_1 : y ap 1 = d₁ := by
      rcases hπ_vals ap hs0_ap.symm with h | h
      · exact h
      · rcases hπ_vals b₁ hs0_b1.symm with h1 | h1 <;> rcases hπ_vals b₂ hs0_b2.symm with h2 | h2 <;> omega
    have hy_b1_1 : y b₁ 1 = d₂ := by
      rcases hπ_vals b₁ hs0_b1.symm with h1 | h1 <;> rcases hπ_vals b₂ hs0_b2.symm with h2 | h2 <;> omega
    have hy_b2_1 : y b₂ 1 = d₃ := by omega
    have hy_ap : y ap = fun k => if k = 1 then d₁ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' ap hs0_ap.symm).1
      · exact hy_ap_1
      · exact (hy_other' ap hs0_ap.symm).2
    have hy_b1 : y b₁ = fun k => if k = 1 then d₂ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' b₁ hs0_b1.symm).1
      · exact hy_b1_1
      · exact (hy_other' b₁ hs0_b1.symm).2
    have hy_b2 : y b₂ = fun k => if k = 1 then d₃ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' b₂ hs0_b2.symm).1
      · exact hy_b2_1
      · exact (hy_other' b₂ hs0_b2.symm).2
    have hv_ap : ∀ r : Fin 4, typeVal (w r) (y ap) * σ r = (d₁ : ℤ) * β r := fun r => by
      rw [hval_non0 ap r hs0_ap.symm, hy_ap_1]
    have hv_b1 : ∀ r : Fin 4, typeVal (w r) (y b₁) * σ r = (d₂ : ℤ) * β r := fun r => by
      rw [hval_non0 b₁ r hs0_b1.symm, hy_b1_1]
    have hv_b2 : ∀ r : Fin 4, typeVal (w r) (y b₂) * σ r = (d₃ : ℤ) * β r := fun r => by
      rw [hval_non0 b₂ r hs0_b2.symm, hy_b2_1]
    have hsum4 : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f s₀ + f ap + f b₁ + f b₂ := by
      intro f; rcases hs0_A with h | h <;> rw [hap, h] <;> (rw [Fin.sum_univ_four]; simp [b₁, b₂]; try ring)
    have hw_tau : ∀ τ : Equiv.Perm (Fin 4),
        typeVal (w s₀) (y (τ s₀)) * σ s₀ + typeVal (w ap) (y (τ ap)) * σ ap +
          typeVal (w b₁) (y (τ b₁)) * σ b₁ + typeVal (w b₂) (y (τ b₂)) * σ b₂ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      intro τ
      have hm := hv_max τ
      rw [hsum4 (fun i => typeVal (w i) (y (τ i)) * σ i),
          hsum4 (fun i => typeVal (w i) (y i) * σ i),
          hv_s0 s₀, hv_ap ap, hv_b1 b₁, hv_b2 b₂] at hm
      exact hm
    have hw_s0_ap : α ap + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β ap := by
      have h := hw_tau (Equiv.swap s₀ ap)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
        hv_ap s₀, hv_s0 ap, hv_b1 b₁, hv_b2 b₂] at h
      linarith
    have hw_s0_b1 : α b₁ + (d₂ : ℤ) * β s₀ ≤ α s₀ + (d₂ : ℤ) * β b₁ := by
      have h := hw_tau (Equiv.swap s₀ b₁)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2),
        hv_b1 s₀, hv_ap ap, hv_s0 b₁, hv_b2 b₂] at h
      linarith
    have hw_cyc_b1 : α b₁ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ ap).trans (Equiv.swap s₀ b₁)
      have h := hw_tau τ
      have h1 : τ s₀ = ap := by simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1]
      have h2 : τ ap = b₁ := by simp [τ]
      have h3 : τ b₁ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h4 : τ b₂ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_ap s₀, hv_b1 ap, hv_s0 b₁, hv_b2 b₂] at h
      linarith
    have hw_cyc_b2 : α b₂ + (d₂ : ℤ) * β s₀ + (d₃ : ℤ) * β b₁ ≤
        α s₀ + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ b₁).trans (Equiv.swap s₀ b₂)
      have h := hw_tau τ
      have h1 : τ s₀ = b₁ := by simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) hb1_b2]
      have h2 : τ ap = ap := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b2]
      have h3 : τ b₁ = b₂ := by simp [τ]
      have h4 : τ b₂ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_b1 s₀, hv_ap ap, hv_b2 b₁, hv_s0 b₂] at h
      linarith
    have hw_4cyc_b2 : α b₂ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap + (d₃ : ℤ) * β b₁ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      let τ : Equiv.Perm (Fin 4) :=
        ((Equiv.swap s₀ ap).trans (Equiv.swap s₀ b₁)).trans (Equiv.swap s₀ b₂)
      have h := hw_tau τ
      have h1 : τ s₀ = ap := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b2]
      have h2 : τ ap = b₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) hb1_b2]
      have h3 : τ b₁ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h4 : τ b₂ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_ap s₀, hv_b1 ap, hv_b2 b₁, hv_s0 b₂] at h
      linarith
    have hw_cyc_ap : α ap + (d₂ : ℤ) * β s₀ + (d₁ : ℤ) * β b₁ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ b₁).trans (Equiv.swap s₀ ap)
      have h := hw_tau τ
      have h1 : τ s₀ = b₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h2 : τ ap = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1]
      have h3 : τ b₁ = ap := by simp [τ]
      have h4 : τ b₂ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2)]
      rw [h1, h2, h3, h4, hv_b1 s₀, hv_s0 ap, hv_ap b₁, hv_b2 b₂] at h
      linarith
    have hpstar := s0A_pstar_walrasian (le_of_eq hd23.symm) hd21 hs0_ap hs0_b1 hs0_b2 hap_b1 hap_b2
      hb1_b2 hcov_A hβ_s0 hβ_ap hβ2 hβ3 hβ32 hv_s0 hv_ap hv_b1 hv_b2
      hw_s0_ap hw_s0_b1 hw_cyc_b1 hw_cyc_b2 hw_4cyc_b2 hw_cyc_ap
    let pb2 : ℤ := (d₃ : ℤ) * β b₂
    let pb1 : ℤ := pb2 + ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁
    let ps0 : ℤ := min (pb1 + α s₀ - (d₂ : ℤ) * β s₀)
      (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀)
    let pap : ℤ := min (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap) (ps0 + (d₁ : ℤ) * β ap - α ap)
    let Pstar : Fin 4 → ℤ := fun i =>
      if i = s₀ then ps0 else if i = ap then pap else if i = b₁ then pb1 else pb2
    have hPstar_le : ∀ i : Fin 4, Pstar i ≤ P i := by
      intro i
      rcases hwalk_nz i with ⟨ys, _, _, _, hcost⟩
      exact (le_sellerOptWalkCost_of_walrasian hpstar.1 hpstar.2.1 ys i).trans hcost
    have hPb2_eq : P b₂ = pb2 := by
      have h1 := hPstar_le b₂
      simp only [Pstar, Ne.symm hs0_b2, Ne.symm hap_b2, Ne.symm hb1_b2, ↓reduceIte] at h1
      have h2 := hsurp b₂; rw [hv_b2 b₂] at h2; dsimp [pb2] at h1; linarith
    have hPb1_eq : P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * β b₁ := by
      have h1 := hPstar_le b₁
      simp only [Pstar, Ne.symm hs0_b1, Ne.symm hap_b1, ↓reduceIte] at h1
      have hw12 := hwal b₁ b₂
      rw [hv_b2 b₁, hv_b1 b₁, hPb2_eq] at hw12
      dsimp [pb1] at h1; rw [hPb2_eq]; linarith
    have hPap_gap : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ := by
      have h1 := hPstar_le ap
      simp only [Pstar, Ne.symm hs0_ap, ↓reduceIte] at h1
      have hg : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ pap - pb1 := hpstar.2.2
      have hb1_pb1 : P b₁ = pb1 := by rw [hPb1_eq, hPb2_eq]
      linarith
    have hPs0_lb : min (P b₁ + α s₀ - (d₂ : ℤ) * β s₀)
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀) ≤ P s₀ := by
      have h1 := hPstar_le s₀; simp only [Pstar, ↓reduceIte] at h1
      have hb1_pb1 : pb1 = P b₁ := by dsimp [pb1]; rw [← hPb2_eq, hPb1_eq]
      dsimp [ps0] at h1; rwa [hb1_pb1] at h1
    have hPs0_ub : P s₀ ≤ α s₀ := by have h := hsurp s₀; rwa [hv_s0 s₀] at h
    have hPs0_ge_αb2 : α b₂ ≤ P s₀ := by
      have h := hwal b₂ s₀; rw [hv_s0 b₂, hv_b2 b₂, hPb2_eq] at h; dsimp [pb2] at h; linarith
    have hPs0_ub_b1 : P s₀ ≤ P b₁ + α s₀ - (d₂ : ℤ) * β s₀ := by
      have h := hwal s₀ b₁; rw [hv_b1 s₀, hv_s0 s₀] at h; linarith
    have hPs0_ub_b2 : P s₀ ≤ P b₂ + α s₀ - (d₃ : ℤ) * β s₀ := by
      have h := hwal s₀ b₂; rw [hv_b2 s₀, hv_s0 s₀] at h; linarith
    have hPap_ub : P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by
      have h := hwal ap b₁; rw [hv_b1 ap, hv_ap ap] at h; linarith
    have hPap_ub_s0 : P ap ≤ P s₀ + (d₁ : ℤ) * β ap - α ap := by
      have h := hwal ap s₀; rw [hv_s0 ap, hv_ap ap] at h; linarith
    have hwal_b1_s0 : α b₁ - P s₀ ≤ (d₂ : ℤ) * β b₁ - P b₁ := by
      have h := hwal b₁ s₀; rw [hv_s0 b₁, hv_b1 b₁] at h; exact h
    have hW_B_le : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
        α b + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 +
          (d₃ : ℤ) * β (if b = 2 then 3 else 2) ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + (d₃ : ℤ) * β b₂ := by
      intro b hb
      rcases hs0_A with hs | hs <;> rcases hb with rfl | rfl
      · have hap1 : ap = 1 := by rw [hap, hs]; rfl
        have h := hw_cyc_b1; rw [hs, hap1] at h ⊢; dsimp [b₁, b₂] at h ⊢; linarith
      · have hap1 : ap = 1 := by rw [hap, hs]; rfl
        have h := hw_4cyc_b2; rw [hs, hap1] at h ⊢; dsimp [b₁, b₂] at h ⊢; linarith
      · have hap0 : ap = 0 := by rw [hap, hs]; decide
        have h := hw_s0_b1; rw [hs] at h; rw [hs, hap0]; dsimp [b₁, b₂] at h ⊢; linarith
      · have hap0 : ap = 0 := by rw [hap, hs]; decide
        have h := hw_cyc_b2; rw [hs] at h; rw [hs, hap0]; dsimp [b₁, b₂] at h ⊢; linarith
    have hc_sum4 : c s₀ + c ap + c b₁ + c b₂ = M₂ := by
      have h := hsum4 (fun i => (c i : ℤ))
      have hcz : (∑ i : Fin 4, (c i : ℤ)) = (M₂ : ℤ) := by exact_mod_cast hc_sum
      rw [hcz] at h; omega
    have hno_cap0 := bal_top_s0A_no_obs_cap0 hpos hd3_pos (le_of_eq hd23.symm) hd21 hd13 hM2
      h3B hc_sum4 hPb2_eq hPb1_eq hPs0_ge_αb2 hPs0_ub_b2 hc_water
    have hobs_or :
        (1 ≤ c s₀ ∧
          ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
           (w b₂ 0 < w b₂ 2 ∧ (d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
        (1 ≤ d₃ ∧ (c b₁ + c b₂) % 2 = 1) := by
      by_contra hnone
      have hPb2_raw : P b₂ = (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)) := hPb2_eq
      have hPb1_raw : P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)) := hPb1_eq
      have hPap_raw : ((d₁ : ℤ) - (d₂ : ℤ)) * (∏ l : Fin 4, w l 2) ≤ P ap - P b₁ := hPap_gap
      exact hefx (s0A_efx0_of_no_obs hpos hN₀ (le_of_eq hd23.symm) hd21 (by omega)
        (Or.inr (by omega)) hs0_b1 hcov_A hs0_21 hap_21 h2B h3B hy_s0 hy_ap hy_b1 hy_b2
        hy_other' hsurp hwal hc_water hc_prio hefx_mk hPb2_raw hPb1_raw hPap_raw
        (fun h => hnone (Or.inl h)) hno_cap0
        (fun h => by
          rcases h with ⟨hd3_0, _⟩ | ⟨hd3_p, hodd, _⟩
          · omega
          · exact hnone (Or.inr ⟨hd3_p, hodd⟩)))
    rcases hobs_or with h1 | ⟨_, hodd⟩
    · exact Or.inr (Or.inr ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, Or.inl ⟨rfl, rfl⟩, hβ32, hc_sum4, hPb2_eq, hPb1_eq,
        hPap_gap, hPs0_lb, hPs0_ub, hPs0_ge_αb2, hPs0_ub_b1, hPs0_ub_b2, hPap_ub, hPap_ub_s0,
        hw_s0_ap, hW_B_le, hc_water, hc_prio, Or.inl h1⟩)
    · rcases bal_top_s0A_parity_shift hpos hd3_pos hd23 hd21 hd13 hd_sum hs0_A hap
          (Or.inl ⟨rfl, rfl⟩) h0A h1A h2B h3B hc_sum4 hPb2_eq hPb1_eq hPs0_ge_αb2 hPs0_ub_b1
          hPap_ub hPap_ub_s0 hwal_b1_s0 hc_water hodd with hx | hshift
      · exact Or.inl hx
      · exact Or.inr (Or.inr ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, Or.inl ⟨rfl, rfl⟩, hβ32, hc_sum4, hPb2_eq,
          hPb1_eq, hPap_gap, hPs0_lb, hPs0_ub, hPs0_ge_αb2, hPs0_ub_b1, hPs0_ub_b2, hPap_ub,
          hPap_ub_s0, hw_s0_ap, hW_B_le, hc_water, hc_prio, Or.inr hshift⟩)

/-! ## `ℚ`-Normalized Water-Filling & `M₁ = 4` Existence -/

private def NatGap (x y : ℚ) : Prop := x = y ∨ x + 1 ≤ y ∨ y + 1 ≤ x

private lemma nat_gap (x y : ℕ) : NatGap (x : ℚ) (y : ℚ) := by
  rcases lt_trichotomy x y with h | rfl | h
  · right; left; exact_mod_cast h
  · left; rfl
  · right; right; exact_mod_cast h

/-- Quantifier-free `ℚ`-normalized water-filling + `B`-priority constraints (without `α`-priority). -/
private def WFNoAlpha (p0 p1 p2 p3 : ℚ) (c0 c1 c2 c3 M2 : ℚ) : Prop :=
  c0 + c1 + c2 + c3 = M2 ∧
  (c0 = 0 ∨ 1 ≤ c0) ∧ (c1 = 0 ∨ 1 ≤ c1) ∧ (c2 = 0 ∨ 1 ≤ c2) ∧ (c3 = 0 ∨ 1 ≤ c3) ∧
  (1 ≤ c0 → p0 + c0 - 1 ≤ p1 + c1 ∧ p0 + c0 - 1 < p2 + c2 ∧ p0 + c0 - 1 < p3 + c3) ∧
  (1 ≤ c1 → p1 + c1 - 1 ≤ p0 + c0 ∧ p1 + c1 - 1 < p2 + c2 ∧ p1 + c1 - 1 < p3 + c3) ∧
  (1 ≤ c2 → p2 + c2 - 1 ≤ p0 + c0 ∧ p2 + c2 - 1 ≤ p1 + c1 ∧ p2 + c2 - 1 ≤ p3 + c3) ∧
  (1 ≤ c3 → p3 + c3 - 1 ≤ p0 + c0 ∧ p3 + c3 - 1 ≤ p1 + c1 ∧ p3 + c3 - 1 ≤ p2 + c2)

/-- Quantifier-free `ℚ`-normalized water-filling + `B`-priority + same-group `α`-priority constraints. -/
private def WFAlpha (a0 a1 a2 a3 p0 p1 p2 p3 : ℚ) (c0 c1 c2 c3 M2 : ℚ) : Prop :=
  WFNoAlpha p0 p1 p2 p3 c0 c1 c2 c3 M2 ∧
  (a0 < a1 → 1 ≤ c0 → p0 + c0 - 1 < p1 + c1) ∧
  (a1 < a0 → 1 ≤ c1 → p1 + c1 - 1 < p0 + c0) ∧
  (a2 < a3 → 1 ≤ c2 → p2 + c2 - 1 < p3 + c3) ∧
  (a3 < a2 → 1 ≤ c3 → p3 + c3 - 1 < p2 + c2)

private lemma nat_le1_or_ge2 (x : ℕ) : (x : ℚ) = 0 ∨ (x : ℚ) = 1 ∨ 2 ≤ (x : ℚ) := by
  rcases eq_or_ne x 0 with rfl | h0
  · left; simp
  · rcases eq_or_ne x 1 with rfl | h1
    · right; left; simp
    · right; right; exact_mod_cast (by omega : 2 ≤ x)

/-- `M₁ = 4`, `ts` in `s₀ ∈ A` with `b₁ = 2` envying `s₀` (`a2 < 1 ∧ 2*b2 + ct_2 < ct_s0`)
contradicts `wA1` (`d = 1`) alone (no `bt0` or `wA0` needed). -/
private lemma m4_contra_tsA_env2
    {a0 a1 a2 a3 b0 b1 b2 b3 M2 : ℚ}
    (hM2 : 4 ≤ M2)
    (hb : b1 ≤ b0 ∧ 1 < b1 ∧ b2 < 1 ∧ b3 ≤ b2 ∧ 0 < b3)
    (ha_pos : 0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3)
    (hN0 : (b0 < a0 ∧ b1 < a1) ∨ (b0 < a0 ∧ 1 < a2) ∨ (b0 < a0 ∧ 1 < a3) ∨
           (b1 < a1 ∧ 1 < a2) ∨ (b1 < a1 ∧ 1 < a3) ∨ (1 < a2 ∧ 1 < a3))
    (hpair : (b0 < a0 ∧ 1 < a0 ∧ 2 * (b0 - 1) + a2 < a0 ∧ 2 * (b0 - 1) + a3 < a0) ∨
             (b1 < a1 ∧ 1 < a1 ∧ 2 * (b1 - 1) + a2 < a1 ∧ 2 * (b1 - 1) + a3 < a1))
    {p1_0 p1_1 p1_2 p1_3 : ℚ} {c1_0 c1_1 c1_2 c1_3 : ℕ}
    (hwf1 : WFAlpha a0 a1 a2 a3 p1_0 p1_1 p1_2 p1_3 c1_0 c1_1 c1_2 c1_3 M2)
    (hwA1 :
      (a1 - 2 * b1 ≤ a0 - 2 * b0 ∧
       p1_0 = min (a0 + b0) (3 * b1 + a0 - 2 * b0) ∧
       p1_1 = min (3 * b1) (a0 + b0 + 3 * b1 - (a1 + b1)) ∧
       p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_0 ∧ 3 ≤ p1_1 ∧
       (((c1_1 : ℚ) = 0 ∧ a0 + b0 + (c1_0 : ℚ) < 2 * b0) ∨
        ((c1_0 : ℚ) = 0 ∧ 3 * b1 + (c1_1 : ℚ) < b1) ∨
        ((c1_0 : ℚ) = 0 ∧ 3 * b1 + (c1_1 : ℚ) < a1) ∨
        (1 ≤ (c1_0 : ℚ) ∧ a1 < 1 ∧ 3 * b1 + (c1_1 : ℚ) < b1 + (c1_0 : ℚ)) ∨
        (((c1_1 : ℚ) = 0 ∧ (c1_2 : ℚ) < 2 * b2) ∨ (c1_2 : ℚ) < b2 + (c1_0 : ℚ) ∨
         (c1_2 : ℚ) < a2 + (c1_0 : ℚ) ∨ (1 ≤ (c1_0 : ℚ) ∧ (c1_2 : ℚ) < a2 + b2 + (c1_0 : ℚ) - 1)) ∨
        (((c1_1 : ℚ) = 0 ∧ (c1_3 : ℚ) < 2 * b3) ∨ (c1_3 : ℚ) < b3 + (c1_0 : ℚ) ∨
         (c1_3 : ℚ) < a3 + (c1_0 : ℚ) ∨ (1 ≤ (c1_0 : ℚ) ∧ (c1_3 : ℚ) < a3 + b3 + (c1_0 : ℚ) - 1)))) ∨
      (a0 - 2 * b0 ≤ a1 - 2 * b1 ∧
       p1_1 = min (a1 + b1) (3 * b0 + a1 - 2 * b1) ∧
       p1_0 = min (3 * b0) (a1 + b1 + 3 * b0 - (a0 + b0)) ∧
       p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_1 ∧ 3 ≤ p1_0 ∧
       (((c1_0 : ℚ) = 0 ∧ a1 + b1 + (c1_1 : ℚ) < 2 * b1) ∨
        ((c1_1 : ℚ) = 0 ∧ 3 * b0 + (c1_0 : ℚ) < b0) ∨
        ((c1_1 : ℚ) = 0 ∧ 3 * b0 + (c1_0 : ℚ) < a0) ∨
        (1 ≤ (c1_1 : ℚ) ∧ a0 < 1 ∧ 3 * b0 + (c1_0 : ℚ) < b0 + (c1_1 : ℚ)) ∨
        (((c1_0 : ℚ) = 0 ∧ (c1_2 : ℚ) < 2 * b2) ∨ (c1_2 : ℚ) < b2 + (c1_1 : ℚ) ∨
         (c1_2 : ℚ) < a2 + (c1_1 : ℚ) ∨ (1 ≤ (c1_1 : ℚ) ∧ (c1_2 : ℚ) < a2 + b2 + (c1_1 : ℚ) - 1)) ∨
        (((c1_0 : ℚ) = 0 ∧ (c1_3 : ℚ) < 2 * b3) ∨ (c1_3 : ℚ) < b3 + (c1_1 : ℚ) ∨
         (c1_3 : ℚ) < a3 + (c1_1 : ℚ) ∨ (1 ≤ (c1_1 : ℚ) ∧ (c1_3 : ℚ) < a3 + b3 + (c1_1 : ℚ) - 1)))))
    {pt_0 pt_1 pt_2 pt_3 : ℚ} {ct_0 ct_1 ct_2 ct_3 : ℕ}
    (hwft : WFNoAlpha pt_0 pt_1 pt_2 pt_3 ct_0 ct_1 ct_2 ct_3 M2)
    (htsA_e2 :
      (pt_3 = 0 ∧ pt_2 = 2 * b2 ∧ pt_2 ≤ pt_1 ∧ pt_2 + a0 - 2 * b0 = pt_0 ∧
       pt_0 ≤ a0 ∧ a3 ≤ pt_0 ∧ pt_1 ≤ pt_2 ∧ pt_1 ≤ pt_0 + 2 * b1 - a1 ∧
       a1 + 2 * b0 ≤ a0 + 2 * b1 ∧ a2 + 2 * b0 + 2 * b1 ≤ a0 + 2 * b1 + 2 * b2 ∧
       a3 + 2 * b0 + 2 * b1 ≤ a0 + 2 * b1 + 2 * b2 ∧
       1 ≤ (ct_0 : ℚ) ∧ a2 < 1 ∧ 2 * b2 + (ct_2 : ℚ) < (ct_0 : ℚ)) ∨
      (pt_3 = 0 ∧ pt_2 = 2 * b2 ∧ pt_2 ≤ pt_0 ∧ pt_2 + a1 - 2 * b1 = pt_1 ∧
       pt_1 ≤ a1 ∧ a3 ≤ pt_1 ∧ pt_0 ≤ pt_2 ∧ pt_0 ≤ pt_1 + 2 * b0 - a0 ∧
       a0 + 2 * b1 ≤ a1 + 2 * b0 ∧ a2 + 2 * b0 + 2 * b1 ≤ a1 + 2 * b0 + 2 * b2 ∧
       a3 + 2 * b0 + 2 * b1 ≤ a1 + 2 * b0 + 2 * b2 ∧
       1 ≤ (ct_1 : ℚ) ∧ a2 < 1 ∧ 2 * b2 + (ct_2 : ℚ) < (ct_1 : ℚ))) : False := by
  unfold WFAlpha at hwf1
  unfold WFNoAlpha at hwf1 hwft
  have h12 := nat_le1_or_ge2 c1_2
  have h13 := nat_le1_or_ge2 c1_3
  rcases htsA_e2 with hts0 | hts1
  · have ha2 : a2 < 1 := by grind
    have ha3 : a3 < 1 := by grind
    have hA : b0 < a0 ∧ b1 < a1 := by grind
    have hdiff0 : a0 - 2 * b0 < 1 - 2 * b2 := by grind
    have hdiff1 : a1 - 2 * b1 ≤ a0 - 2 * b0 := by grind
    clear hwft hts0
    rcases hwA1 with ⟨w1, w2, w3, w4, w5, w6, w7, hwobs⟩ | ⟨w1, w2, w3, w4, w5, w6, w7, hwobs⟩ <;>
    rcases hwobs with o1 | o2 | o3 | o4 | (o5 | o6 | o7 | o8) | (o9 | o10 | o11 | o12) <;>
    grind (splits := 14)
  · have ha2 : a2 < 1 := by grind
    have ha3 : a3 < 1 := by grind
    have hA : b0 < a0 ∧ b1 < a1 := by grind
    have hdiff1 : a1 - 2 * b1 < 1 - 2 * b2 := by grind
    have hdiff0 : a0 - 2 * b0 ≤ a1 - 2 * b1 := by grind
    clear hwft hts1
    rcases hwA1 with ⟨w1, w2, w3, w4, w5, w6, w7, hwobs⟩ | ⟨w1, w2, w3, w4, w5, w6, w7, hwobs⟩ <;>
    rcases hwobs with o1 | o2 | o3 | o4 | (o5 | o6 | o7 | o8) | (o9 | o10 | o11 | o12) <;>
    grind (splits := 14)

/-- Helper: `M₁ = 4`, `ts` in `s₀ ∈ A` and `bt0` in `s₀ ∈ B` contradicts `wA1` (`d = 1`). -/
private lemma m4_contra_tsA_bt0B
    {a0 a1 a2 a3 b0 b1 b2 b3 M2 : ℚ}
    (hM2 : 4 ≤ M2)
    (hb : b1 ≤ b0 ∧ 1 < b1 ∧ b2 < 1 ∧ b3 ≤ b2 ∧ 0 < b3)
    (ha_pos : 0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3)
    (hN0 : (b0 < a0 ∧ b1 < a1) ∨ (b0 < a0 ∧ 1 < a2) ∨ (b0 < a0 ∧ 1 < a3) ∨
           (b1 < a1 ∧ 1 < a2) ∨ (b1 < a1 ∧ 1 < a3) ∨ (1 < a2 ∧ 1 < a3))
    (hpair : (b0 < a0 ∧ 1 < a0 ∧ 2 * (b0 - 1) + a2 < a0 ∧ 2 * (b0 - 1) + a3 < a0) ∨
             (b1 < a1 ∧ 1 < a1 ∧ 2 * (b1 - 1) + a2 < a1 ∧ 2 * (b1 - 1) + a3 < a1))
    -- wA1 (d = 1, M1 - d = 3)
    {p1_0 p1_1 p1_2 p1_3 : ℚ} {c1_0 c1_1 c1_2 c1_3 : ℕ}
    (hwf1 : WFAlpha a0 a1 a2 a3 p1_0 p1_1 p1_2 p1_3 c1_0 c1_1 c1_2 c1_3 M2)
    (hwA1 :
      (a1 - 2 * b1 ≤ a0 - 2 * b0 ∧
       p1_0 = min (a0 + b0) (3 * b1 + a0 - 2 * b0) ∧
       p1_1 = min (3 * b1) (a0 + b0 + 3 * b1 - (a1 + b1)) ∧
       p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_0 ∧ 3 ≤ p1_1 ∧
       (((c1_1 : ℚ) = 0 ∧ a0 + b0 + (c1_0 : ℚ) < 2 * b0) ∨
        ((c1_0 : ℚ) = 0 ∧ 3 * b1 + (c1_1 : ℚ) < b1) ∨
        ((c1_0 : ℚ) = 0 ∧ 3 * b1 + (c1_1 : ℚ) < a1) ∨
        (1 ≤ (c1_0 : ℚ) ∧ a1 < 1 ∧ 3 * b1 + (c1_1 : ℚ) < b1 + (c1_0 : ℚ)) ∨
        (((c1_1 : ℚ) = 0 ∧ (c1_2 : ℚ) < 2 * b2) ∨ (c1_2 : ℚ) < b2 + (c1_0 : ℚ) ∨
         (c1_2 : ℚ) < a2 + (c1_0 : ℚ) ∨ (1 ≤ (c1_0 : ℚ) ∧ (c1_2 : ℚ) < a2 + b2 + (c1_0 : ℚ) - 1)) ∨
        (((c1_1 : ℚ) = 0 ∧ (c1_3 : ℚ) < 2 * b3) ∨ (c1_3 : ℚ) < b3 + (c1_0 : ℚ) ∨
         (c1_3 : ℚ) < a3 + (c1_0 : ℚ) ∨ (1 ≤ (c1_0 : ℚ) ∧ (c1_3 : ℚ) < a3 + b3 + (c1_0 : ℚ) - 1)))) ∨
      (a0 - 2 * b0 ≤ a1 - 2 * b1 ∧
       p1_1 = min (a1 + b1) (3 * b0 + a1 - 2 * b1) ∧
       p1_0 = min (3 * b0) (a1 + b1 + 3 * b0 - (a0 + b0)) ∧
       p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_1 ∧ 3 ≤ p1_0 ∧
       (((c1_0 : ℚ) = 0 ∧ a1 + b1 + (c1_1 : ℚ) < 2 * b1) ∨
        ((c1_1 : ℚ) = 0 ∧ 3 * b0 + (c1_0 : ℚ) < b0) ∨
        ((c1_1 : ℚ) = 0 ∧ 3 * b0 + (c1_0 : ℚ) < a0) ∨
        (1 ≤ (c1_1 : ℚ) ∧ a0 < 1 ∧ 3 * b0 + (c1_0 : ℚ) < b0 + (c1_1 : ℚ)) ∨
        (((c1_0 : ℚ) = 0 ∧ (c1_2 : ℚ) < 2 * b2) ∨ (c1_2 : ℚ) < b2 + (c1_1 : ℚ) ∨
         (c1_2 : ℚ) < a2 + (c1_1 : ℚ) ∨ (1 ≤ (c1_1 : ℚ) ∧ (c1_2 : ℚ) < a2 + b2 + (c1_1 : ℚ) - 1)) ∨
        (((c1_0 : ℚ) = 0 ∧ (c1_3 : ℚ) < 2 * b3) ∨ (c1_3 : ℚ) < b3 + (c1_1 : ℚ) ∨
         (c1_3 : ℚ) < a3 + (c1_1 : ℚ) ∨ (1 ≤ (c1_1 : ℚ) ∧ (c1_3 : ℚ) < a3 + b3 + (c1_1 : ℚ) - 1)))))
    -- ts s₀ ∈ A (d1 = 2, d2 = 2)
    {pt_0 pt_1 pt_2 pt_3 : ℚ} {ct_0 ct_1 ct_2 ct_3 : ℕ}
    (hwft : WFNoAlpha pt_0 pt_1 pt_2 pt_3 ct_0 ct_1 ct_2 ct_3 M2)
    (htsA :
      (pt_3 = 0 ∧ pt_2 = 2 * b2 ∧ pt_2 ≤ pt_1 ∧ pt_2 + a0 - 2 * b0 = pt_0 ∧
       pt_0 ≤ a0 ∧ a3 ≤ pt_0 ∧ pt_1 ≤ pt_2 ∧ pt_1 ≤ pt_0 + 2 * b1 - a1 ∧
       a1 + 2 * b0 ≤ a0 + 2 * b1 ∧ a2 + 2 * b0 + 2 * b1 ≤ a0 + 2 * b1 + 2 * b2 ∧
       a3 + 2 * b0 + 2 * b1 ≤ a0 + 2 * b1 + 2 * b2 ∧
       ((1 ≤ (ct_0 : ℚ) ∧ ((a2 < 1 ∧ 2 * b2 + (ct_2 : ℚ) < (ct_0 : ℚ)) ∨ (a3 < 1 ∧ (ct_3 : ℚ) < (ct_0 : ℚ)))) ∨
        ((ct_1 : ℚ) = 0 ∧ (a0 + (ct_0 : ℚ) < b0 ∨ 2 * b2 + (ct_2 : ℚ) < b2 ∨ (ct_3 : ℚ) < b3)) ∨
        (ct_3 : ℚ) < b3 + (ct_2 : ℚ))) ∨
      (pt_3 = 0 ∧ pt_2 = 2 * b2 ∧ pt_2 ≤ pt_0 ∧ pt_2 + a1 - 2 * b1 = pt_1 ∧
       pt_1 ≤ a1 ∧ a3 ≤ pt_1 ∧ pt_0 ≤ pt_2 ∧ pt_0 ≤ pt_1 + 2 * b0 - a0 ∧
       a0 + 2 * b1 ≤ a1 + 2 * b0 ∧ a2 + 2 * b0 + 2 * b1 ≤ a1 + 2 * b0 + 2 * b2 ∧
       a3 + 2 * b0 + 2 * b1 ≤ a1 + 2 * b0 + 2 * b2 ∧
       ((1 ≤ (ct_1 : ℚ) ∧ ((a2 < 1 ∧ 2 * b2 + (ct_2 : ℚ) < (ct_1 : ℚ)) ∨ (a3 < 1 ∧ (ct_3 : ℚ) < (ct_1 : ℚ)))) ∨
        ((ct_0 : ℚ) = 0 ∧ (a1 + (ct_1 : ℚ) < b1 ∨ 2 * b2 + (ct_2 : ℚ) < b2 ∨ (ct_3 : ℚ) < b3)) ∨
        (ct_3 : ℚ) < b3 + (ct_2 : ℚ))))
    -- bt0 s₀ ∈ B (d1 = 2, d2 = 1, d3 = 1)
    {pb_0 pb_1 pb_2 pb_3 : ℚ} {cb_0 cb_1 cb_2 cb_3 : ℕ}
    (hwfb : WFAlpha a0 a1 a2 a3 pb_0 pb_1 pb_2 pb_3 cb_0 cb_1 cb_2 cb_3 M2)
    (hbtB :
      -- s₀ = 2, u₃ = 3, (u₁, u₂) = (0, 1)
      (a0 + 2 * b1 + b2 + b3 ≤ a2 + 2 * b0 + b1 + b3 ∧
       a1 + 2 * b0 + b2 + b3 ≤ a2 + 2 * b0 + b1 + b3 ∧
       a3 + b2 ≤ a2 + b3 ∧
       pb_1 = pb_3 ∧ b3 ≤ pb_3 ∧ pb_3 ≤ b3 ∧
       pb_2 ≤ a2 ∧ pb_2 ≤ pb_3 + a2 - b2 ∧ pb_3 ≤ pb_2 + b3 - a3 ∧
       pb_1 + b1 ≤ pb_0 ∧ pb_0 ≤ pb_1 + b0 ∧ pb_0 ≤ 2 * b0 ∧
       pb_0 ≤ pb_2 + 2 * b0 - a0 ∧ pb_1 ≤ pb_2 + b1 - a1 ∧
       pb_2 + b2 - a2 ≤ pb_1 ∧ pb_2 + 2 * b2 - a2 ≤ pb_0 ∧
       (cb_0 : ℚ) ≤ cb_3 ∧ (cb_1 : ℚ) ≤ cb_3 ∧ (cb_3 : ℚ) ≤ cb_1 + 1 ∧
       (a2 + (cb_2 : ℚ) < b2 + (cb_0 : ℚ) ∨ a2 + (cb_2 : ℚ) < (cb_1 : ℚ) ∨
        a2 + (cb_2 : ℚ) < (cb_3 : ℚ) ∨
        (1 ≤ (cb_2 : ℚ) ∧ ((a0 < 1 ∧ 2 * b0 + (cb_0 : ℚ) < (cb_2 : ℚ)) ∨
                     (a1 < 1 ∧ b1 + (cb_1 : ℚ) < (cb_2 : ℚ)) ∨
                     (a3 < 1 ∧ b3 + (cb_3 : ℚ) < (cb_2 : ℚ)))))) ∨
      -- s₀ = 3, u₃ = 2, (u₁, u₂) = (0, 1)
      (a0 + 2 * b1 + b2 + b3 ≤ a3 + 2 * b0 + b1 + b2 ∧
       a1 + 2 * b0 + b2 + b3 ≤ a3 + 2 * b0 + b1 + b2 ∧
       a2 + b3 ≤ a3 + b2 ∧
       pb_1 = pb_2 ∧ b3 ≤ pb_2 ∧ pb_2 ≤ b2 ∧
       pb_3 ≤ a3 ∧ pb_3 ≤ pb_2 + a3 - b3 ∧ pb_2 ≤ pb_3 + b2 - a2 ∧
       pb_1 + b1 ≤ pb_0 ∧ pb_0 ≤ pb_1 + b0 ∧ pb_0 ≤ 2 * b0 ∧
       pb_0 ≤ pb_3 + 2 * b0 - a0 ∧ pb_1 ≤ pb_3 + b1 - a1 ∧
       pb_3 + b3 - a3 ≤ pb_1 ∧ pb_3 + 2 * b3 - a3 ≤ pb_0 ∧
       (cb_0 : ℚ) ≤ cb_2 ∧ (cb_1 : ℚ) ≤ cb_2 ∧ (cb_2 : ℚ) ≤ cb_1 + 1 ∧
       (a3 + (cb_3 : ℚ) < b3 + (cb_0 : ℚ) ∨ a3 + (cb_3 : ℚ) < (cb_1 : ℚ) ∨
        a3 + (cb_3 : ℚ) < (cb_2 : ℚ) ∨
        (1 ≤ (cb_3 : ℚ) ∧ ((a0 < 1 ∧ 2 * b0 + (cb_0 : ℚ) < (cb_3 : ℚ)) ∨
                     (a1 < 1 ∧ b1 + (cb_1 : ℚ) < (cb_3 : ℚ)) ∨
                     (a2 < 1 ∧ b2 + (cb_2 : ℚ) < (cb_3 : ℚ))))))) : False := by
  rcases htsA with hts0 | hts1
  · rcases hts0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hobs_t⟩
    rcases hobs_t with ⟨hc0, h_e2 | h_e3⟩ | h_ap0 | h_32
    · exact m4_contra_tsA_env2 hM2 hb ha_pos hN0 hpair hwf1 hwA1 hwft
        (Or.inl ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc0, h_e2.1, h_e2.2⟩)
    · have hlt : (ct_3 : ℚ) + 1 ≤ (ct_0 : ℚ) := by
        have hlt_nat : ct_3 < ct_0 := by exact_mod_cast h_e3.2
        exact_mod_cast hlt_nat
      clear hwf1 hwA1 hwfb hbtB
      unfold WFNoAlpha at hwft; grind
    · clear hwf1 hwA1 hwfb hbtB
      unfold WFNoAlpha at hwft; grind
    · clear hwf1 hwA1
      unfold WFAlpha at hwfb; unfold WFNoAlpha at hwft hwfb
      rcases hbtB with hbt2 | hbt3 <;> grind
  · rcases hts1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hobs_t⟩
    rcases hobs_t with ⟨hc1, h_e2 | h_e3⟩ | h_ap0 | h_32
    · exact m4_contra_tsA_env2 hM2 hb ha_pos hN0 hpair hwf1 hwA1 hwft
        (Or.inr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc1, h_e2.1, h_e2.2⟩)
    · have hlt : (ct_3 : ℚ) + 1 ≤ (ct_1 : ℚ) := by
        have hlt_nat : ct_3 < ct_1 := by exact_mod_cast h_e3.2
        exact_mod_cast hlt_nat
      clear hwf1 hwA1 hwfb hbtB
      unfold WFNoAlpha at hwft; grind
    · clear hwf1 hwA1 hwfb hbtB
      unfold WFNoAlpha at hwft; grind
    · clear hwf1 hwA1
      unfold WFAlpha at hwfb; unfold WFNoAlpha at hwft hwfb
      rcases hbtB with hbt2 | hbt3 <;> grind

end TruthMines.AdditiveEFX
