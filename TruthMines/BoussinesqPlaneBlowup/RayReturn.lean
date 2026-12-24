import TruthMines.BoussinesqPlaneBlowup.RaySigns

/-!
# Ray analysis of one stage

Given the background of a stage, a small tilt `δ` and a target `ε`, there is a size `G` of the layer such
that every wave on every flow close to `E (1 + c p̂^⊥ ⊗ p̂)` returns: its flux vanishes at a time at which
the next layer has a positive tilt of size `√ε δ`. Up to that time the wave has grown by an
exponentially large factor, and it only decreases the pressure Hessian.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- The behaviour of a wave with amplitude `w` on the flow `H` up to and after the time `s` at which its
flux vanishes. Here `(k₁, k₂) = cof(H) e₁` is the covector of the wave, `√δ / (10 δ √G)` is the time
at which the growth starts and `23 / (5 δ √G)` is the end of the stage. -/
structure Returns (δ Ω G ε β : ℝ) (H H' H'' : MatPath) (w w' : ℝ → ℝ) (s : ℝ) : Prop where
  /-- the time of return -/
  mem : s ∈ Icc (3 / (δ * √G)) (91 / 20 / (δ * √G))
  /-- the flux vanishes -/
  flux : w' s = 0
  k₁_neg : k₁ H s < 0
  k₂_neg : k₂ H s < 0
  /-- the tilt of the next layer -/
  tilt : -k₁ H s / √(k₁ H s ^ 2 + k₂ H s ^ 2) ∈ Icc (√ε * δ / 40) (6 * √ε * δ)
  /-- the rotation `(H' H⁻¹) 1 0` of the next stage -/
  rotation : H' s 1 0 * H s 1 1 - H' s 1 1 * H s 1 0 ∈ Icc (Ω / 4) Ω
  /-- the wave is exponentially small at early times -/
  growth : ∀ t ∈ Icc 0 (1 / (10 * √δ * √G)), w t ≤ Real.exp (-(1 / (5 * √δ))) * w s
  /-- the wave is never much larger than at the return -/
  bounded : ∀ t ∈ Icc 0 (23 / 5 / (δ * √G)), w t ≤ 2 * w s
  slope_le : ∀ t ∈ Icc 0 (23 / 5 / (δ * √G)), |w' t| ≤ 50 * √G / δ * w s
  /-- the wave only decreases the pressure Hessian, up to its exponentially small start -/
  pressure : ∀ t ∈ Icc (1 / (10 * √δ * √G)) (23 / 5 / (δ * √G)), k₂ H t < 0 ∧
    β * w t * k₂ H t + 2 * w' t * (k₁ H t * k₂ H' t - k₂ H t * k₁ H' t) ≤
      -(G / 4) * (w t * |k₂ H t|)
  /-- the angular velocity of the covector -/
  angular : ∀ t ∈ Icc 0 (23 / 5 / (δ * √G)), |k₁ H t * k₂ H' t - k₂ H t * k₁ H' t| ≤ 10 * √G
  k₂_large : ∀ t ∈ Icc s (23 / 5 / (δ * √G)), 3 / δ ≤ |k₂ H t|
  size_le : ∀ t ∈ Icc 0 (23 / 5 / (δ * √G)), √(k₁ H t ^ 2 + k₂ H t ^ 2) ≤ 10 / δ
  le_size : 3 / δ ≤ √(k₁ H s ^ 2 + k₂ H s ^ 2)
  /-- after the return the wave stays comparable to its value there -/
  stable : ∀ t ∈ Icc s (23 / 5 / (δ * √G)), w s / 2 ≤ w t ∧ w t ≤ 2 * w s
  /-- convexity of the length of the covector at early times -/
  convex : ∀ t ∈ Icc 0 (1 / (√δ * √G)), G / 3 * (k₁ H t ^ 2 + k₂ H t ^ 2) ≤
    k₁ H t * k₁ H'' t + k₂ H t * k₂ H'' t + β * k₁ H t

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
  (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100)) {c c' c'' : ℝ → ℝ}
  (hc : IsAmplitude δ (size δ Ω κ) σ₀ (κ * δ / Ω * (23 / 5)) E c c' c'')
include h hκ hc

/-- Bounds for the amplitude of the layer. -/
theorem amplitude_bounds {γ : ℝ} (hγ : γ ∈ J) :
    |c (κ * δ / Ω * γ)| ≤ 8 / δ ∧ |c' (κ * δ / Ω * γ)| ≤ 6 * √(size δ Ω κ) ∧
      |c'' (κ * δ / Ω * γ)| ≤ 2 * δ * size δ Ω κ := by
  have hδ := h.hδ
  have ht := h.tick_pos hκ
  have hl := h.layer_of hκ hc
  have hG := h.size_pos hκ
  have hr := (h.frame hκ).range hγ
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hl.k_near hγ
    have h2 := abs_sub_abs_le_abs_sub (kOf δ Ω κ c γ) (accShear κ γ)
    rw [abs_of_nonneg hr.accShear_nonneg] at h2
    have h3 := (h.frame hκ).e1
    have h4 := (h.frame hκ).e0
    have h5 : γ ^ 2 ≤ (23 / 5) ^ 2 := pow_le_pow_left₀ hγ.1 hγ.2 2
    have h6 : |kOf δ Ω κ c γ| ≤ 8 := by
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity :
        0 ≤ 300 * (30 * (Λ ^ 3 * δ)))
      norm_num at h3
      linarith [hr.accShear_le']
    rw [kOf, abs_mul, abs_neg, abs_of_pos hδ] at h6
    rw [le_div_iff₀ hδ]; linarith
  · have h1 := hl.abs_k'_le hγ
    rw [h.flux_div hκ hγ, abs_mul, abs_neg, abs_of_pos (mul_pos hδ ht)] at h1
    have h2 := h.sqrt_size_mul hκ
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (by linarith [hγ.2] : 11 / 10 * γ ≤ 6))
      (Real.sqrt_nonneg (size δ Ω κ))
    calc |c' (κ * δ / Ω * γ)| = √(size δ Ω κ) * (δ * (κ * δ / Ω)) * |c' (κ * δ / Ω * γ)| := by
          rw [h2, one_mul]
      _ ≤ _ := by linarith
  · have h1 := hl.abs_k''_le hγ
    rw [h.model_k'' hκ hc hγ, abs_mul, abs_neg, abs_of_pos (mul_pos hδ ht), abs_mul,
      abs_of_pos ht] at h1
    have h2 := h.size_mul hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos hδ hG).le
    calc |c'' (κ * δ / Ω * γ)| =
          size δ Ω κ * (δ ^ 2 * (κ * δ / Ω) ^ 2) * |c'' (κ * δ / Ω * γ)| := by rw [h2, one_mul]
      _ ≤ _ := by linarith

variable {H H' H'' : MatPath} {η ε β : ℝ} {w w' u₀ v₀ : ℝ → ℝ}

/-- The return of a wave on an exact flow, in terms of the parameter `κ`. -/
theorem returns (hH : IsNear δ η (κ * δ / Ω * (23 / 5)) E E' E'' c c' c'' H H' H'')
    (hT : Tuned ε ((h.frame hκ).a (kOf δ Ω κ c)) (fun γ => buoy δ Ω β₀ κ /
      sqn δ ((h.frame hκ).a (kOf δ Ω κ c)) ((h.frame hκ).l (kOf δ Ω κ c)) γ) u₀ v₀)
    (hβ : |β - (√(1 - δ ^ 2) * size δ Ω κ + β₀)| ≤ η) (hη : η ≤ δ ^ 7 * ε)
    (hε1 : Real.exp (-(1 / (10 * √δ))) ≤ ε) (hε : ε ≤ 1 / 10 ^ 10)
    (hw : IsWave β (κ * δ / Ω * (23 / 5)) H H' w w') :
    ∃ s, Returns δ Ω (size δ Ω κ) ε β H H' H'' w w' s := by
  have hδ := h.hδ
  have hδ1 := h.δ_small
  have ht := h.tick_pos hκ
  have hG := h.size_pos hκ
  have hη0 := h.eta_nonneg hκ hH
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε1
  have hε2 : ε ≤ 1 := hε.trans (by norm_num)
  have hη7 : η ≤ δ ^ 7 := hη.trans (mul_le_of_le_one_right (by positivity) hε2)
  have hηδ : η ≤ δ := hη7.trans
    (pow_le_of_le_one hδ.le (hδ1.trans (by norm_num)) (by norm_num))
  have hcov := h.exact_cov hκ hc hH hηδ
  have hmod := h.model_cov hκ hc
  have hβn := h.beta_near hκ hβ
  have hbn := h.buoy_near (β₀ := β₀) hκ
  have hηs : η ≤ 1 / (2 * 10 ^ 6) := hηδ.trans (hδ1.trans (by norm_num))
  have hβ1 : |β / size δ Ω κ - 1| ≤ 1 / 10 ^ 6 := by
    have := abs_sub_le (β / size δ Ω κ) (buoy δ Ω β₀ κ) 1
    norm_num at hbn hηs ⊢
    linarith
  have hβ2 : |β / size δ Ω κ - 1| ≤ 1 / 100 := hβ1.trans (by norm_num)
  have hβ0 : 0 < β := by
    have h1 : 0 < β / size δ Ω κ := by linarith [(abs_le.mp hβ1).1]
    exact (div_pos_iff_of_pos_right hG).mp h1
  -- the wave in rescaled time
  have hS := h.wave_sys hκ hβ0 (fun γ hγ => hcov.sqn_pos hγ) hw
  have hu : ∀ γ ∈ Ioc (0 : ℝ) (23 / 5), 0 < w (κ * δ / Ω * γ) := fun γ hγ =>
    hw.pos _ ⟨mul_pos ht hγ.1, mul_le_mul_of_nonneg_left hγ.2 ht.le⟩
  have hu0 : 0 ≤ w (κ * δ / Ω * 0) := by rw [mul_zero]; exact hw.zero
  have huJ : ∀ γ ∈ J, 0 ≤ w (κ * δ / Ω * γ) := fun γ hγ => by
    rcases eq_or_lt_of_le hγ.1 with he | hl
    · rw [← he]; exact hu0
    · exact (hu γ ⟨hl, hγ.2⟩).le
  have hmono := h.wave_mono hκ hH hw
  have hC := hcov.toCoef hβ1
  have hC₀ := hmod.toCoef (hbn.trans (by norm_num : (1 : ℝ) / (2 * 10 ^ 6) ≤ 1 / 10 ^ 6))
  have hηε : η ≤ δ ^ 2 * ε := by
    refine hη.trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    exact pow_le_pow_of_le_one hδ.le (hδ1.trans (by norm_num)) (by norm_num)
  obtain ⟨g, hg, hvg, hag1, hag2, hvn, hug, hv9, hgrow⟩ := wave_return hC hC₀ hS hT
    (fun x hx => (h.near_a hκ hH hx).trans hηε)
    (fun x hx => h.coef_near hκ hc hH hβ hη hε2 hx) hu0 hu (h.wave_start hκ hc hH hβ1 hηδ hw)
    (hcov.amp_le huJ hmono) hε hε1 le_rfl
  have hs := hcov.sqrt_le
  have hs0 : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hg1 := hg.1
  have hg2 := hg.2
  have hgJ : g ∈ J := ⟨by linarith, by linarith⟩
  have hgL : g ∈ Icc (3 : ℝ) (23 / 5) := ⟨hg1, by linarith⟩
  have hugp := hu g ⟨by linarith, by linarith⟩
  have hsε : 0 < √ε := Real.sqrt_pos.mpr hε0
  have hsε1 : √ε ≤ 1 / 10 ^ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; exact hε.trans_eq (by norm_num)
  -- the amplitude is bounded by twice its value at the return
  have hgrowth : ∀ γ ∈ Icc 0 (√δ / 10), w (κ * δ / Ω * γ) ≤ 6 / 5 * w (κ * δ / Ω * (√δ / 10)) :=
    fun γ hγ => hcov.amp_le_inner huJ hmono γ ⟨hγ.1, by linarith [hγ.2]⟩ (√δ / 10)
      ⟨by linarith, by linarith⟩ hγ.2
  have hmid : ∀ γ ∈ Icc (√δ / 10) g, w (κ * δ / Ω * γ) ≤ w (κ * δ / Ω * g) := fun γ hγ =>
    amp_mono hC hS (by linarith : 0 ≤ √δ / 10) hgJ.2 hvn γ hγ g
      ⟨by linarith, le_rfl⟩ hγ.2
  have hub : ∀ γ ∈ J, w (κ * δ / Ω * γ) ≤ 2 * w (κ * δ / Ω * g) := fun γ hγ => by
    rcases le_total γ g with hle | hge
    · rcases le_total γ (√δ / 10) with h1 | h1
      · have h2 := hgrowth γ ⟨hγ.1, h1⟩
        have h3 := hmid (√δ / 10) ⟨le_rfl, by linarith⟩
        linarith
      · linarith [hmid γ ⟨h1, hle⟩]
    · exact (hug γ ⟨hge, hγ.2⟩).2
  have hvb := flux_bound hC hS huJ hgJ hvg hub
  have hG2 := h.size_mul hκ
  have hGs := h.sqrt_size_mul hκ
  have hsG : 0 < √(size δ Ω κ) := Real.sqrt_pos.mpr hG
  -- the slope of the amplitude in terms of the flux
  have hslope : ∀ γ ∈ J, κ * δ / Ω * w' (κ * δ / Ω * γ) = β / size δ Ω κ /
      sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ * vOf δ Ω κ β H w' γ := fun γ hγ => by
    have h1 := hcov.sqn_pos hγ
    rw [sqn_of] at h1 ⊢
    have h2 : 0 < k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2 :=
      pos_of_mul_pos_right h1 (sq_nonneg δ)
    obtain ⟨S, hSd⟩ : ∃ S, S = k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2 := ⟨_, rfl⟩
    obtain ⟨t, htd⟩ : ∃ t, t = κ * δ / Ω := ⟨_, rfl⟩
    rw [← hSd] at h2
    simp only [vOf]
    rw [← hSd, ← htd]
    field_simp
  -- length of the covector
  have hlen : ∀ γ ∈ J, δ * √(k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) =
      √(sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ) := fun γ _ => by
    rw [sqn_of, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hlen_le : ∀ γ ∈ J, δ * √(k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) ≤ 10 :=
    fun γ hγ => by
      rw [hlen γ hγ, Real.sqrt_le_left (by norm_num)]
      exact (hcov.sqn_le hγ).trans_eq (by norm_num)
  have hlen_ge : 3 ≤ δ * √(k₁ H (κ * δ / Ω * g) ^ 2 + k₂ H (κ * δ / Ω * g) ^ 2) := by
    rw [hlen g hgJ]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hcov.l_le_late hgL
    simp only [sqn]
    nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (aOf δ Ω κ H g))]
  have hang : ∀ γ, δ * (κ * δ / Ω) * (k₁ H (κ * δ / Ω * γ) * k₂ H' (κ * δ / Ω * γ) -
      k₂ H (κ * δ / Ω * γ) * k₁ H' (κ * δ / Ω * γ)) = aOf δ Ω κ H γ *
        (δ * (κ * δ / Ω * k₂ H' (κ * δ / Ω * γ))) - lOf δ Ω κ H γ *
          (κ * δ / Ω * k₁ H' (κ * δ / Ω * γ)) := fun γ => by
    simp only [aOf, lOf]; ring
  have hak : k₁ H (κ * δ / Ω * g) = aOf δ Ω κ H g := rfl
  refine ⟨κ * δ / Ω * g, ?_⟩
  have hak' : ∀ γ, δ * k₂ H (κ * δ / Ω * γ) = lOf δ Ω κ H γ := fun γ => rfl
  refine
    { mem := ?_, flux := ?_, k₁_neg := ?_, k₂_neg := ?_, tilt := ?_, rotation := ?_, growth := ?_,
      bounded := ?_, slope_le := ?_, pressure := ?_, angular := ?_, k₂_large := ?_, size_le := ?_,
      le_size := ?_, stable := ?_, convex := ?_ }
  · rw [h.time_eq hκ, h.time_eq hκ]
    exact ⟨mul_le_mul_of_nonneg_left hg1 ht.le, mul_le_mul_of_nonneg_left hg2 ht.le⟩
  · have h1 := hslope g hgJ
    rw [hvg, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left ht.ne'
  · rw [hak]; linarith
  · have h1 := hcov.l_le_late hgL
    rw [← hak'] at h1
    by_contra! h2
    linarith [mul_nonneg hδ.le h2]
  · have h1 := hlen_le g hgJ
    have hN : 0 < √(k₁ H (κ * δ / Ω * g) ^ 2 + k₂ H (κ * δ / Ω * g) ^ 2) := by
      by_contra! h2
      linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le h2]
    have h2 := mul_le_mul_of_nonneg_left h1 hsε.le
    have h3 := mul_le_mul_of_nonneg_left hlen_ge hsε.le
    rw [← hak] at hag1 hag2
    rw [mem_Icc, le_div_iff₀ hN, div_le_iff₀ hN]
    constructor <;> linarith
  · have h1 := abs_le.mp (h.rotation_exact hκ hc hH hη7 hgJ)
    have h2 := abs_le.mp (h.rotation_background hκ hgJ)
    have h3 := abs_le.mp ((h.layer_of hκ hc).rate_near hgJ)
    have hh : |horizontal κ g| ≤ 1 / 100 := by
      have h4 := abs_le.mp (hcov.a_near g hgJ)
      have h5 : (18 : ℝ) * √ε ≤ 1 / 1000 := by norm_num at hsε1 ⊢; linarith
      rw [abs_le]
      constructor <;> linarith
    have h4 := (hcov.range hgJ).rate_of_near hg1 hh
    rw [h.flux_div hκ hgJ] at h3
    have hκ0 : 0 < κ := by linarith [hκ.1]
    have hΩ := h.Ω0
    obtain ⟨X, hX⟩ : ∃ X, X = c' (κ * δ / Ω * g) * cov₁ δ (E (κ * δ / Ω * g)) ^ 2 := ⟨_, rfl⟩
    have e : κ * X = -Ω * (-(δ * (κ * δ / Ω)) * c' (κ * δ / Ω * g) * (h.frame hκ).f g ^ 2) := by
      rw [hX, ← h.frame_f hκ]
      have e1 : κ * δ / Ω * Ω = κ * δ := div_mul_cancel₀ _ hΩ.ne'
      linear_combination -(δ * c' (κ * δ / Ω * g) * (h.frame hκ).f g ^ 2) * e1
    rw [← hX] at h1
    have h5 : -(71 / 100 * Ω) ≤ X := by
      refine le_of_mul_le_mul_left ?_ hκ0
      rw [e]
      have h6 : -(δ * (κ * δ / Ω)) * c' (κ * δ / Ω * g) * (h.frame hκ).f g ^ 2 ≤ 71 / 100 * κ := by
        have := hκ.1
        linarith [h3.2, h4.2]
      have := mul_le_mul_of_nonneg_left h6 hΩ.le
      linarith
    have h6 : X ≤ -(19 / 100 * Ω) := by
      refine le_of_mul_le_mul_left ?_ hκ0
      rw [e]
      have h6 : 19 / 100 * κ ≤ -(δ * (κ * δ / Ω)) * c' (κ * δ / Ω * g) *
          (h.frame hκ).f g ^ 2 := by
        have := hκ.1
        linarith [h3.1, h4.1]
      have := mul_le_mul_of_nonneg_left h6 hΩ.le
      linarith
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro t htm
    rw [h.time_growth hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ htm
    have h1 := hgrowth γ hγ
    have h2 := growth_exp hδ hs
    have hA := huJ (√δ / 10) ⟨by linarith, by linarith⟩
    calc w (κ * δ / Ω * γ) ≤ 6 / 5 * w (κ * δ / Ω * (√δ / 10)) := h1
      _ ≤ Real.exp (-(1 / (5 * √δ))) * Real.exp (27 / (80 * √δ)) * w (κ * δ / Ω * (√δ / 10)) :=
          mul_le_mul_of_nonneg_right h2 hA
      _ = Real.exp (-(1 / (5 * √δ))) *
          (w (κ * δ / Ω * (√δ / 10)) * Real.exp (27 / (80 * √δ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgrow (Real.exp_nonneg _)
  · intro t htm
    rw [h.time_eq hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ htm
    exact hub γ hγ
  · intro t htm
    rw [h.time_eq hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ htm
    have h1 := hcov.sqn_pos hγ
    have h2 : |β / size δ Ω κ / sqn δ (aOf δ Ω κ H) (lOf δ Ω κ H) γ| ≤ 10 / 3 / δ ^ 2 := by
      rw [abs_div, abs_of_pos h1, div_le_div_iff₀ h1 (by positivity),
        abs_of_pos (div_pos hβ0 hG)]
      have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hβ2).2 (sq_nonneg δ)
      linarith [hcov.le_sqn hγ, sq_nonneg δ]
    have h3 := abs_mul_le h2 (hvb γ hγ)
    rw [← hslope γ hγ, abs_mul, abs_of_pos ht] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hsG hδ).le
    calc |w' (κ * δ / Ω * γ)| = √(size δ Ω κ) * (δ * (κ * δ / Ω)) * |w' (κ * δ / Ω * γ)| := by
          rw [hGs, one_mul]
      _ = √(size δ Ω κ) * δ * (κ * δ / Ω * |w' (κ * δ / Ω * γ)|) := by ring
      _ ≤ _ := h4
      _ = _ := by field_simp; ring
  · intro t htm
    rw [h.time_eq hκ, h.time_growth hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time hκ htm
    have hγJ : γ ∈ J := ⟨by linarith [hγ.1], hγ.2⟩
    have hl := hcov.l_neg hγ
    refine ⟨?_, ?_⟩
    · rw [← hak'] at hl
      by_contra! h2
      linarith [mul_nonneg hδ.le h2]
    · have key := hcov.pressure hβ2 hγ (huJ γ hγJ)
        (fun h1 => hvn γ ⟨hγ.1, by linarith⟩) (fun h1 => hv9 γ ⟨h1, hγ.2⟩)
      rw [← hslope γ hγJ, ← hang, ← hak', abs_mul, abs_of_pos hδ] at key
      refine le_of_mul_le_mul_left ?_ hδ
      have key' := mul_le_mul_of_nonneg_left key hG.le
      have e1 : size δ Ω κ * (β / size δ Ω κ * w (κ * δ / Ω * γ) * (δ * k₂ H (κ * δ / Ω * γ)) +
          2 * δ ^ 2 * (κ * δ / Ω * w' (κ * δ / Ω * γ)) * (δ * (κ * δ / Ω) *
            (k₁ H (κ * δ / Ω * γ) * k₂ H' (κ * δ / Ω * γ) -
              k₂ H (κ * δ / Ω * γ) * k₁ H' (κ * δ / Ω * γ)))) =
          δ * (β * w (κ * δ / Ω * γ) * k₂ H (κ * δ / Ω * γ) + 2 * w' (κ * δ / Ω * γ) *
            (k₁ H (κ * δ / Ω * γ) * k₂ H' (κ * δ / Ω * γ) -
              k₂ H (κ * δ / Ω * γ) * k₁ H' (κ * δ / Ω * γ))) := by
        have e2 : size δ Ω κ * (β / size δ Ω κ) = β := mul_div_cancel₀ _ hG.ne'
        linear_combination w (κ * δ / Ω * γ) * (δ * k₂ H (κ * δ / Ω * γ)) * e2 +
          2 * δ * w' (κ * δ / Ω * γ) * (k₁ H (κ * δ / Ω * γ) * k₂ H' (κ * δ / Ω * γ) -
              k₂ H (κ * δ / Ω * γ) * k₁ H' (κ * δ / Ω * γ)) * hG2
      rw [e1] at key'
      refine key'.trans (le_of_eq ?_)
      ring
  · intro t htm
    rw [h.time_eq hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ htm
    have h1 := hcov.abs_angular_le hγ
    rw [← hang, abs_mul, abs_of_pos (mul_pos hδ ht)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hsG.le
    rw [← mul_assoc, hGs, one_mul] at h2
    linarith
  · intro t htm
    rw [h.time_eq hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time hκ htm
    have h1 := hcov.l_le_late (γ := γ) ⟨by linarith [hγ.1], hγ.2⟩
    rw [← hak'] at h1
    rw [div_le_iff₀ hδ]
    have h2 := neg_abs_le (k₂ H (κ * δ / Ω * γ))
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    linarith
  · intro t htm
    rw [h.time_eq hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ htm
    rw [le_div_iff₀ hδ, mul_comm]
    exact hlen_le γ hγ
  · rw [div_le_iff₀ hδ, mul_comm]
    exact hlen_ge
  · intro t htm
    rw [h.time_eq hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time hκ htm
    exact hug γ hγ
  · intro t htm
    rw [h.time_convex hκ] at htm
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ htm
    have hγJ : γ ∈ J := ⟨hγ.1, by linarith [hγ.2]⟩
    have hl := h.layer_of hκ hc
    have ht1 : |κ * δ / Ω| ≤ 1 := by rw [abs_of_pos ht]; exact h.tick_le_one hκ
    have hδ2 : |δ| ≤ 1 := by rw [abs_of_pos hδ]; exact hδ1.trans (by norm_num)
    have hη1 : η ≤ 1 := hηδ.trans (hδ1.trans (by norm_num))
    have hp : |κ * δ / Ω * (κ * δ / Ω * k₁ H'' (κ * δ / Ω * γ))| ≤ 11 := by
      have h1 := hl.abs_a''_le hγJ
      rw [h.model_a'' hκ hc hγJ] at h1
      have h2 := abs_mul_le ht1 (abs_mul_le ht1 (hH.n2 _ (h.mem_end hγJ hκ) 1 1))
      rw [mul_sub, mul_sub] at h2
      have h3 := abs_sub_abs_le_abs_sub (κ * δ / Ω * (κ * δ / Ω * H'' (κ * δ / Ω * γ) 1 1))
        (κ * δ / Ω * (κ * δ / Ω * sheared'' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ))
          (c'' (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ)) (E' (κ * δ / Ω * γ)) (E'' (κ * δ / Ω * γ)) 1 1))
      simp only [k₁]
      linarith
    have hq : |δ * (κ * δ / Ω * (κ * δ / Ω * k₂ H'' (κ * δ / Ω * γ)))| ≤ 11 := by
      have h1 := hl.abs_l''_le hγJ
      rw [h.model_l'' hκ hc hγJ, abs_neg] at h1
      have h2 := abs_mul_le hδ2 (abs_mul_le ht1 (abs_mul_le ht1
        (hH.n2 _ (h.mem_end hγJ hκ) 0 1)))
      rw [mul_sub, mul_sub, mul_sub] at h2
      have h3 := abs_sub_abs_le_abs_sub (δ * (κ * δ / Ω * (κ * δ / Ω * H'' (κ * δ / Ω * γ) 0 1)))
        (δ * (κ * δ / Ω * (κ * δ / Ω * sheared'' δ (c (κ * δ / Ω * γ)) (c' (κ * δ / Ω * γ))
          (c'' (κ * δ / Ω * γ)) (E (κ * δ / Ω * γ)) (E' (κ * δ / Ω * γ))
            (E'' (κ * δ / Ω * γ)) 0 1)))
      have e1 : δ * (κ * δ / Ω * (κ * δ / Ω * k₂ H'' (κ * δ / Ω * γ))) =
          -(δ * (κ * δ / Ω * (κ * δ / Ω * H'' (κ * δ / Ω * γ) 0 1))) := by simp only [k₂]; ring
      rw [e1, abs_neg]
      linarith
    have key := hcov.convex hβ2 hγ hp hq
    rw [sqn_of] at key
    have key1 : 1 / 3 * (k₁ H (κ * δ / Ω * γ) ^ 2 + k₂ H (κ * δ / Ω * γ) ^ 2) ≤
        δ ^ 2 * (aOf δ Ω κ H γ * (κ * δ / Ω * (κ * δ / Ω * k₁ H'' (κ * δ / Ω * γ)))) +
          lOf δ Ω κ H γ * (δ * (κ * δ / Ω * (κ * δ / Ω * k₂ H'' (κ * δ / Ω * γ)))) +
            β / size δ Ω κ * aOf δ Ω κ H γ := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hδ 2)
      linarith
    have key2 := mul_le_mul_of_nonneg_left key1 hG.le
    refine le_trans (le_of_eq (by ring)) (key2.trans (le_of_eq ?_))
    have e2 : size δ Ω κ * (β / size δ Ω κ) = β := mul_div_cancel₀ _ hG.ne'
    simp only [aOf, lOf]
    linear_combination k₁ H (κ * δ / Ω * γ) * e2 +
      (k₁ H (κ * δ / Ω * γ) * k₁ H'' (κ * δ / Ω * γ) +
        k₂ H (κ * δ / Ω * γ) * k₂ H'' (κ * δ / Ω * γ)) * hG2

end Stage

/-- **Ray analysis of one stage.** For every small tilt `δ` and every target
`exp(-1/(10√δ)) ≤ ε ≤ 10⁻¹⁰` there is a size `G` of the layer, with `Ω / (δ² √G)` between `19/100` and
`23/100`, for which every wave returns: here the flow `H` may be any path within `η` of the background
with its layer, `η` may be a power of `δ / Λ` times `ε`, and the buoyancy `β` of the wave is
`√(1-δ²) G + β₀` up to `η`. -/
theorem exists_ray {Λ δ Ω σ₀ β₀ L ε : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'')
    (hε : Real.exp (-(1 / (10 * √δ))) ≤ ε) (hε' : ε ≤ 1 / 10 ^ 10) :
    ∃ G : ℝ, 0 < G ∧ Ω / (δ ^ 2 * √G) ∈ Icc (19 / 100 : ℝ) (23 / 100) ∧ 23 / 5 / (δ * √G) ≤ L ∧
      (∃ c c' c'' : ℝ → ℝ, IsAmplitude δ G σ₀ (23 / 5 / (δ * √G)) E c c' c'') ∧
      ∀ c c' c'' : ℝ → ℝ, IsAmplitude δ G σ₀ (23 / 5 / (δ * √G)) E c c' c'' →
        (∀ s ∈ Icc 0 (23 / 5 / (δ * √G)),
          |c s| ≤ 8 / δ ∧ |c' s| ≤ 6 * √G ∧ |c'' s| ≤ 2 * δ * G) ∧
        ∀ (η β : ℝ) (H H' H'' : MatPath) (w w' : ℝ → ℝ), Λ ^ 100 * η ≤ δ ^ 100 * ε →
          IsNear δ η (23 / 5 / (δ * √G)) E E' E'' c c' c'' H H' H'' →
          |β - (√(1 - δ ^ 2) * G + β₀)| ≤ η → IsWave β (23 / 5 / (δ * √G)) H H' w w' →
          ∃ s, Returns δ Ω G ε β H H' H'' w w' s := by
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε
  have hδ := h.hδ
  have hδ1 : δ ≤ 1 := h.δ_small.trans (by norm_num)
  obtain ⟨κ, hκ, k, y, u₀, v₀, hl, hT⟩ := h.exists_model hε0 hε'
  have ht := h.tick_pos hκ
  refine ⟨size δ Ω κ, h.size_pos hκ, by rwa [h.kappa_eq hκ],
    by rw [h.time_eq hκ]; exact h.tick_end hκ, ?_, ?_⟩
  · rw [h.time_eq hκ]
    have hsub : Icc 0 (κ * δ / Ω * (23 / 5)) ⊆ Icc 0 L := Icc_subset_Icc_right (h.tick_end hκ)
    have hE : IsPath (κ * δ / Ω * (23 / 5)) E E' E'' :=
      ⟨fun s hs i j => (h.path.d1 s (hsub hs) i j).mono hsub,
        fun s hs i j => (h.path.d2 s (hsub hs) i j).mono hsub, h.path.zero⟩
    refine exists_amplitude hE (by positivity) fun s hs => ?_
    obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ hs
    rw [← h.frame_m hκ]
    exact (h.frame hκ).m_pos hγ
  · rw [h.time_eq hκ]
    intro c c' c'' hc
    refine ⟨fun s hs => ?_, fun η β H H' H'' w w' hη hH hβ hw => ?_⟩
    · obtain ⟨γ, hγ, rfl⟩ := h.exists_time₀ hκ hs
      exact h.amplitude_bounds hκ hc hγ
    · have hu := hl.unique (h.layer_of hκ hc)
      have ha : ∀ γ ∈ J, (h.frame hκ).a k γ = (h.frame hκ).a (Stage.kOf δ Ω κ c) γ := fun γ hγ => by
        simp only [Frame.a, (hu γ hγ).1]
      have hl' : ∀ γ ∈ J, (h.frame hκ).l k γ = (h.frame hκ).l (Stage.kOf δ Ω κ c) γ := fun γ hγ => by
        simp only [Frame.l, (hu γ hγ).1]
      have hT' := hT.congr ha (b₁ := fun γ => buoy δ Ω β₀ κ / sqn δ
        ((h.frame hκ).a (Stage.kOf δ Ω κ c)) ((h.frame hκ).l (Stage.kOf δ Ω κ c)) γ) fun γ hγ => by
          simp only [sqn, ha γ hγ, hl' γ hγ]
      have hη0 := h.eta_nonneg hκ hH
      have h1 : η ≤ Λ ^ 100 * η :=
        le_mul_of_one_le_left hη0 (one_le_pow₀ (by linarith [h.hΛ]))
      have h2 : δ ^ 100 * ε ≤ δ ^ 7 * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)) hε0.le
      exact h.returns hκ hc hH hT' hβ (h1.trans (hη.trans h2)) hε hε' hw

end TruthMines.BoussinesqPlaneBlowup.Ray
