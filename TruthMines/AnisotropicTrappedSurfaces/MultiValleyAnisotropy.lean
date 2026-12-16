module

public import TruthMines.AnisotropicTrappedSurfaces.SharpSingleCapBarrier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sharp Multi-Cap `ε^{2 + 2/n}` Scaling and Multi-Valley Supersolutions

For `n ≥ 1` separated geodesic caps `B_{p_1}(ε), …, B_{p_n}(ε)` on `(S², γ₀)`, An & Han
(`arXiv:2010.12524`, Lemma 7.3) proved existence of a trapped-surface supersolution only at
exponent `ε^{2 + 2.2/n + δ}` (with constant diverging as `δ ↓ 0`).

This module proves **Headline Theorem 2a (`sharp_multi_cap_supersolution_bound`)**: for every
`n ≥ 1`, pairwise `d₀`-separated poles `p_1, …, p_n ∈ S²`, and `m > 0`, there exists a smooth
`C²(S²)` strict supersolution `Δ_{S²} Φ_sup + 1 < (1/2) M₀(ω) e^{Φ_sup(ω)}` achieving the **exact**
critical scaling `e^{Φ_sup(ω)} ≤ C_sup(n, d₀) / (m ε^{2 + 2/n})` globally on `S²` and
`e^{Φ_sup(p_i)} ≤ C_val(n, d₀) / (m ε²)` at every valley center `p_i`, with **zero** `+ δ` loss.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

open scoped BigOperators

lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

/-- Parallelogram chord-height inequality on `S²`:
`1 - ⟨a, b⟩ ≤ 2 (1 - ⟨a, c⟩) + 2 (1 - ⟨c, b⟩)` for all `a, b, c ∈ S²`. -/
lemma height_le_two_add_two (a b c : UnitSphere2) :
    1 - dot3 a.1 b.1 ≤ 2 * (1 - dot3 a.1 c.1) + 2 * (1 - dot3 c.1 b.1) := by
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hnn : 0 ≤ normSq3 (fun k => a.1 k + b.1 k - 2 * c.1 k) := normSq3_nonneg _
  simp only [normSq3, dot3] at ha hb hc hnn ⊢
  linarith

lemma sep_height_lower_bound {p₁ p₂ ω : UnitSphere2} {d₀ : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : d₀ ≤ sphereDist p₁ p₂)
    (hnear : 1 - dot3 p₁.1 ω.1 ≤ (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2) :
    (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2 ≤ 1 - dot3 p₂.1 ω.1 := by
  have h12 : 2 * Real.sin (d₀ / 2) ^ 2 ≤ 1 - dot3 p₁.1 p₂.1 := by
    rw [← one_sub_cos_eq_two_sin_half_sq]
    have hmem := dot3_unit_mem_Icc p₁ p₂
    have hanti := Real.strictAntiOn_cos.le_iff_ge
      ⟨Real.arccos_nonneg (dot3 p₁.1 p₂.1), Real.arccos_le_pi (dot3 p₁.1 p₂.1)⟩
      ⟨le_of_lt hd₀_pos, hd₀_pi⟩
    rw [Real.cos_arccos hmem.1 hmem.2] at hanti
    have : dot3 p₁.1 p₂.1 ≤ Real.cos d₀ := hanti.mpr hsep
    linarith
  have hpar := height_le_two_add_two p₁ p₂ ω
  have hcomm : dot3 ω.1 p₂.1 = dot3 p₂.1 ω.1 := dot3_comm ω.1 p₂.1
  linarith

/-- Uniform lower and upper exponential envelope bounds for `capBarrierProfile σ u_in u_out`
whenever `0 < σ ≤ 2`, `0 < u_in < u_out ≤ 1`, and `(1/2) u_out ≤ u_in`. -/
lemma exp_capBarrierProfile_envelope {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out1 : u_out ≤ 1)
    (hu_half : (1 / 2 : ℝ) * u_out ≤ u_in) :
    (∀ u ∈ Set.Icc (0 : ℝ) 2,
      (1 / 4 : ℝ) ≤ Real.exp (capBarrierProfile σ u_in u_out u)) ∧
    (∀ u ∈ Set.Icc u_out 2,
      (1 / 4 : ℝ) * (u / u_out) ^ σ ≤ Real.exp (capBarrierProfile σ u_in u_out u)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) u_out,
      Real.exp (capBarrierProfile σ u_in u_out u) ≤ 64 * Real.exp 80) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 2,
      Real.exp (capBarrierProfile σ u_in u_out u) ≤ (64 * Real.exp 80) * (2 / u_out) ^ σ) := by
  have hu_out : u_out < 2 := by linarith
  have hu_out_pos : 0 < u_out := lt_trans hu_in hu_lt
  have hL_le : u_out - u_in ≤ u_in := by linarith
  have hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2 := by
    have h1 : u_out - u_in ≤ 1 / 2 := by linarith
    have h2 : 4 + σ * u_in ≤ 6 := by
      have : σ * u_in ≤ 2 * 1 := mul_le_mul hσ2 (by linarith) (le_of_lt hu_in) (by norm_num)
      linarith
    have h3 : (4 : ℝ) ≤ 4 * (2 - u_in) ^ 2 := by
      have : 1 ^ 2 ≤ (2 - u_in) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
    have : (u_out - u_in) * (4 + σ * u_in) ≤ (1 / 2 : ℝ) * 6 :=
      mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith
  have hw_pos : 0 < capRootW σ u_in u_out := capRootW_pos hσ hu_in hu_lt hu_out
  have hw_gt_half : (1 / 2 : ℝ) < capRootW σ u_in u_out := by
    have h1 := two_mul_div_lt_capRootW hσ hu_in hu_lt hu_out
    have h2 : (1 / 2 : ℝ) ≤ 2 * (2 - u_in) / (σ + 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hlam_pos : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out
  have hlam_lt : capLambda σ u_in u_out < 2 / u_in := by
    unfold capLambda
    exact div_lt_div_of_pos_right (by linarith) hu_in
  have hramp_bds : ∀ u ∈ Set.Icc u_in u_out,
      0 ≤ capRampAntideriv σ u_in u_out u ∧ capRampAntideriv σ u_in u_out u ≤ 80 := by
    intro u hu
    have hb := capRampAntideriv_bounds hσ hu_in hu_lt hu_out hL4 hu.1 hu.2
    refine ⟨hb.1, le_trans hb.2 ?_⟩
    have h4w : 4 * (2 - u_in) / capRootW σ u_in u_out ≤ 16 := by
      rw [div_le_iff₀ hw_pos]; linarith
    have h8lw : (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in) ≤ 64 := by
      have hw_sq : (1 / 4 : ℝ) < (capRootW σ u_in u_out) ^ 2 := by
        have : (1 / 2 : ℝ) ^ 2 < (capRootW σ u_in u_out) ^ 2 :=
          sq_lt_sq' (by linarith) hw_gt_half
        linarith
      have hq1 : 8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 ≤
          8 * (2 / u_in) / (1 / 4 : ℝ) := by
        have ha : 8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 ≤
            8 * (2 / u_in) / (capRootW σ u_in u_out) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt (sq_pos_of_pos hw_pos))
        have hb' : 8 * (2 / u_in) / (capRootW σ u_in u_out) ^ 2 ≤
            8 * (2 / u_in) / (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hw_sq)
        exact le_trans ha hb'
      have hprod : (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in) ≤
          (8 * (2 / u_in) / (1 / 4 : ℝ)) * u_in :=
        mul_le_mul hq1 hL_le (by linarith) (by positivity)
      have heq : (8 * (2 / u_in) / (1 / 4 : ℝ)) * u_in = 64 := by
        field_simp [ne_of_gt hu_in]; ring
      linarith
    have hden_ge : u_in ≤ u_in * (2 - u_out) := by
      have : u_in * 1 ≤ u_in * (2 - u_out) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu_in)
      linarith
    have hnum_le : (u_out - u_in) *
        (4 * (2 - u_in) / capRootW σ u_in u_out +
          (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in)) ≤
        u_in * 80 := by
      have hsum_le : 4 * (2 - u_in) / capRootW σ u_in u_out +
          (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in) ≤ 80 := by
        linarith
      calc (u_out - u_in) * _ ≤ (u_out - u_in) * 80 :=
            mul_le_mul_of_nonneg_left hsum_le (by linarith)
        _ ≤ u_in * 80 := mul_le_mul_of_nonneg_right hL_le (by norm_num)
    calc (u_out - u_in) * _ / (u_in * (2 - u_out))
        ≤ (u_in * 80) / (u_in * (2 - u_out)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hu_in (by linarith)))
      _ ≤ (u_in * 80) / u_in :=
          div_le_div_of_nonneg_left (by positivity) hu_in hden_ge
      _ = 80 := by field_simp [ne_of_gt hu_in]
  have hleft_bds : ∀ u ∈ Set.Icc (0 : ℝ) u_in,
      (1 / 4 : ℝ) ≤ Real.exp (capBarrierProfile σ u_in u_out u) ∧
        Real.exp (capBarrierProfile σ u_in u_out u) ≤ 64 := by
    intro u hu
    rw [exp_capBarrierProfile_of_le hσ hu_in hu_lt hu_out hu.2]
    have h2u_ge1 : 1 ≤ 2 - u := by linarith [hu.2]
    have h2u_le2 : 2 - u ≤ 2 := by linarith [hu.1]
    have hrpow_ge1 : (1 : ℝ) ≤ (2 - u) ^ (σ + 2) :=
      Real.one_le_rpow h2u_ge1 (by linarith)
    have hrpow_le16 : (2 - u) ^ (σ + 2) ≤ 16 := by
      have h1 : (2 - u) ^ (σ + 2) ≤ 2 ^ (σ + 2) :=
        Real.rpow_le_rpow (by linarith) h2u_le2 (by linarith)
      have h2 : (2 : ℝ) ^ (σ + 2) ≤ 2 ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith
    have h2lu_pos : 0 < 2 - (1 + capLambda σ u_in u_out) * u :=
      two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hu.2
    have h2lu_le2 : 2 - (1 + capLambda σ u_in u_out) * u ≤ 2 := by
      have : 0 ≤ (1 + capLambda σ u_in u_out) * u := mul_nonneg (by linarith) hu.1
      linarith
    have h2lu_ge_w : capRootW σ u_in u_out ≤ 2 - (1 + capLambda σ u_in u_out) * u := by
      rw [← two_sub_one_add_capLambda_mul_eq (σ := σ) (u_out := u_out) hu_in]
      have : (1 + capLambda σ u_in u_out) * u ≤ (1 + capLambda σ u_in u_out) * u_in :=
        mul_le_mul_of_nonneg_left hu.2 (by linarith)
      linarith
    have hden_le4 : (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 ≤ 4 := by nlinarith
    have hden_ge : (1 / 4 : ℝ) ≤ (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 := by
      have : (1 / 2 : ℝ) < 2 - (1 + capLambda σ u_in u_out) * u :=
        lt_of_lt_of_le hw_gt_half h2lu_ge_w
      nlinarith
    constructor
    · calc (1 / 4 : ℝ) ≤ 1 / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos h2lu_pos) hden_le4
        _ ≤ (2 - u) ^ (σ + 2) / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 :=
          div_le_div_of_nonneg_right hrpow_ge1 (le_of_lt (sq_pos_of_pos h2lu_pos))
    · calc (2 - u) ^ (σ + 2) / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2
        ≤ 16 / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 :=
          div_le_div_of_nonneg_right hrpow_le16 (le_of_lt (sq_pos_of_pos h2lu_pos))
        _ ≤ 16 / (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 64 := by norm_num
  have hmid_bds : ∀ u ∈ Set.Icc (0 : ℝ) u_out,
      (1 / 4 : ℝ) ≤ Real.exp (capBarrierProfile σ u_in u_out u) ∧
        Real.exp (capBarrierProfile σ u_in u_out u) ≤ 64 * Real.exp 80 := by
    intro u hu
    by_cases hle : u ≤ u_in
    · have hb := hleft_bds u ⟨hu.1, hle⟩
      refine ⟨hb.1, ?_⟩
      have : (1 : ℝ) ≤ Real.exp 80 := Real.one_le_exp (by norm_num)
      nlinarith
    · have hgt : u_in < u := not_le.mp hle
      have heq : capBarrierProfile σ u_in u_out u =
          capBarrierProfile σ u_in u_out u_in + capRampAntideriv σ u_in u_out u := by
        unfold capBarrierProfile
        simp [hle, hu.2, two_sub_one_add_capLambda_mul_eq hu_in]
      rw [heq, Real.exp_add]
      have hin := hleft_bds u_in ⟨le_of_lt hu_in, le_rfl⟩
      have hr := hramp_bds u ⟨le_of_lt hgt, hu.2⟩
      constructor
      · have h1 : (1 : ℝ) ≤ Real.exp (capRampAntideriv σ u_in u_out u) := Real.one_le_exp hr.1
        nlinarith
      · exact mul_le_mul hin.2 (Real.exp_le_exp.mpr hr.2) (le_of_lt (Real.exp_pos _)) (by norm_num)
  have hout_eq : ∀ u, u_out < u →
      Real.exp (capBarrierProfile σ u_in u_out u) =
        Real.exp (capBarrierProfile σ u_in u_out u_out) * (u / u_out) ^ σ := by
    intro u hgt
    have hnot1 : ¬ u ≤ u_in := by linarith
    have hnot2 : ¬ u ≤ u_out := not_le.mpr hgt
    have hnot1_out : ¬ u_out ≤ u_in := not_le.mpr hu_lt
    have heq : capBarrierProfile σ u_in u_out u =
        capBarrierProfile σ u_in u_out u_out + σ * Real.log (u / u_out) := by
      unfold capBarrierProfile
      simp [hnot1, hnot2, hnot1_out]
    rw [heq, Real.exp_add, mul_comm σ,
      ← Real.rpow_def_of_pos (div_pos (lt_trans hu_out_pos hgt) hu_out_pos)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hle : u ≤ u_out
    · exact (hmid_bds u ⟨hu.1, hle⟩).1
    · rw [hout_eq u (not_le.mp hle)]
      have h1 := (hmid_bds u_out ⟨le_of_lt hu_out_pos, le_rfl⟩).1
      have h2 : (1 : ℝ) ≤ (u / u_out) ^ σ :=
        Real.one_le_rpow (by rw [one_le_div hu_out_pos]; linarith) (le_of_lt hσ)
      nlinarith
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with hu_eq | hgt
    · rw [← hu_eq, div_self (ne_of_gt hu_out_pos), Real.one_rpow, mul_one]
      exact (hmid_bds u_out ⟨le_of_lt hu_out_pos, le_rfl⟩).1
    · rw [hout_eq u hgt]
      exact mul_le_mul_of_nonneg_right (hmid_bds u_out ⟨le_of_lt hu_out_pos, le_rfl⟩).1
        (le_of_lt (Real.rpow_pos_of_pos (div_pos (lt_trans hu_out_pos hgt) hu_out_pos) σ))
  · intro u hu
    exact (hmid_bds u hu).2
  · intro u hu
    by_cases hle : u ≤ u_out
    · have h1 := (hmid_bds u ⟨hu.1, hle⟩).2
      have h2 : (1 : ℝ) ≤ (2 / u_out) ^ σ :=
        Real.one_le_rpow (by rw [one_le_div hu_out_pos]; linarith) (le_of_lt hσ)
      have : 0 < 64 * Real.exp 80 := by positivity
      nlinarith
    · rw [hout_eq u (not_le.mp hle)]
      have h1 := (hmid_bds u_out ⟨le_of_lt hu_out_pos, le_rfl⟩).2
      have h2 : (u / u_out) ^ σ ≤ (2 / u_out) ^ σ :=
        Real.rpow_le_rpow (le_of_lt (div_pos (lt_trans hu_out_pos (not_le.mp hle)) hu_out_pos))
          (div_le_div_of_nonneg_right hu.2 (le_of_lt hu_out_pos)) (le_of_lt hσ)
      exact mul_le_mul h1 h2
        (le_of_lt (Real.rpow_pos_of_pos (div_pos (lt_trans hu_out_pos (not_le.mp hle)) hu_out_pos) σ))
        (by positivity)

/-! ## Headline Theorem 2a: Sharp Multi-Cap `ε^{2 + 2/n}` Supersolution -/

/-- Explicit `ε`-independent global constant `C_sup(n, d₀) > 0` for the `n`-cap supersolution. -/
noncomputable def multiCapSupGlobalConst (n : ℕ) (d₀ : ℝ) : ℝ :=
  2560 * Real.pi ^ 4 * (256 * Real.exp 80) ^ n * (2 / Real.sin (d₀ / 2)) ^ (4 * n)

/-- Explicit `ε`-independent valley-center constant `C_val(n, d₀) > 0` for the `n`-cap supersolution. -/
noncomputable def multiCapSupValleyConst (n : ℕ) (d₀ : ℝ) : ℝ :=
  320 * Real.pi ^ 2 * (256 * Real.exp 80) ^ n * (2 / Real.sin (d₀ / 2)) ^ (4 * n)

/-- Parametric `n`-cap `C²(S²)` supersolution verification with abstract parameters
`(σ, δ, u_in, u_out, u_min)` to keep elaboration fast and transparent. -/
lemma multi_cap_supersolution_of_params
    {n : ℕ} (hn : 0 < n) (p : Fin n → UnitSphere2)
    {d₀ ε m σ δ u_in u_out u_min : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3) (hm_pos : 0 < m)
    (hδ_pos : 0 < δ) (hσ : 0 < σ) (hσ_le2 : σ ≤ 2)
    (hnσ : (n : ℝ) * σ = 1 + δ)
    (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out1 : u_out ≤ 1)
    (hu_half : (1 / 2 : ℝ) * u_out ≤ u_in)
    (hu_out_eq : u_out = 2 * Real.sin (ε / 4) ^ 2)
    (hu_min_eq : u_min = (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2)
    (hu_out_lt_min : u_out < u_min)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_cap : ∀ i ω, inGeodesicCap (p i) (ε / 2) ω → m ≤ M₀ ω) :
    let base_floor := (1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)
    let ec := (16 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) / (m * base_floor)
    ∃ Φ_sup : UnitSphere2 → ℝ,
      IsC2OnSphere Φ_sup ∧
      (∀ ω, sphereLaplacian Φ_sup ω + 1 < (1 / 2 : ℝ) * M₀ ω * Real.exp (Φ_sup ω)) ∧
      (∀ ω, Real.exp (Φ_sup ω) ≤
        ec * ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ n) ∧
      (∀ i, Real.exp (Φ_sup (p i)) ≤
        ec * ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1))) := by
  have hu_out_lt2 : u_out < 2 := by linarith
  have hu_out_pos : 0 < u_out := lt_trans hu_in hu_lt
  have hu_min_pos : 0 < u_min := lt_trans hu_out_pos hu_out_lt_min
  have henv := exp_capBarrierProfile_envelope hσ hσ_le2 hu_in hu_lt hu_out1 hu_half
  have hw_pos : 0 < capRootW σ u_in u_out := capRootW_pos hσ hu_in hu_lt hu_out_lt2
  have hlam_pos : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out_lt2
  have hbase_pos : 0 < (1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1) := by
    have : 0 < (u_min / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos hu_min_pos hu_out_pos) σ
    positivity
  let base_floor : ℝ := (1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)
  let ec : ℝ := (16 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) / (m * base_floor)
  have hec_pos : 0 < ec := div_pos (by positivity) (mul_pos hm_pos hbase_pos)
  have hsum_c2 : IsC2OnSphere
      (fun ω => ∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) :=
    isC2OnSphere_finset_sum Finset.univ
      (fun i => polarProfile (p i) (capBarrierProfile σ u_in u_out))
      (fun i _ => isC2OnSphere_capBarrier (p i) hσ hu_in hu_lt hu_out_lt2)
  dsimp only
  refine ⟨fun ω => Real.log ec +
      ∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω,
    isC2OnSphere_add (isC2OnSphere_const _) hsum_c2, ?_, ?_, ?_⟩
  · intro ω
    rw [sphereLaplacian_add (isC2OnSphere_const _) hsum_c2 ω,
      sphereLaplacian_const, zero_add,
      sphereLaplacian_finset_sum Finset.univ
        (fun i => polarProfile (p i) (capBarrierProfile σ u_in u_out))
        (fun i _ => isC2OnSphere_capBarrier (p i) hσ hu_in hu_lt hu_out_lt2) ω]
    by_cases hex : ∃ i : Fin n, 1 - dot3 (p i).1 ω.1 < u_out
    · rcases hex with ⟨i₀, hi₀⟩
      have hcap : inGeodesicCap (p i₀) (ε / 2) ω := by
        rw [inGeodesicCap_iff_height_lt (by linarith) (by linarith [Real.pi_pos]),
          one_sub_cos_eq_two_sin_half_sq, show ε / 2 / 2 = ε / 4 by ring, ← hu_out_eq]
        exact hi₀
      have hM_ge : m ≤ M₀ ω := hM_cap i₀ ω hcap
      have hother : ∀ j : Fin n, j ≠ i₀ → u_min ≤ 1 - dot3 (p j).1 ω.1 := by
        intro j hj
        rw [hu_min_eq]
        refine sep_height_lower_bound hd₀_pos hd₀_pi (hsep i₀ j (Ne.symm hj)) ?_
        rw [← hu_min_eq]; linarith
      have hlap_other : ∀ j ∈ Finset.univ.erase i₀,
          sphereLaplacian (polarProfile (p j) (capBarrierProfile σ u_in u_out)) ω = -σ := by
        intro j hj
        have hge_min : u_min ≤ 1 - dot3 (p j).1 ω.1 := hother j (Finset.mem_erase.mp hj).1
        rw [sphereLaplacian_capBarrier (p j) hσ hu_in hu_lt hu_out_lt2 ω]
        have hnot1 : ¬ 1 - dot3 (p j).1 ω.1 ≤ u_in := by linarith
        have hnot2 : ¬ 1 - dot3 (p j).1 ω.1 ≤ u_out := by linarith
        simp [hnot1, hnot2]
      have hlap_i₀ :
          sphereLaplacian (polarProfile (p i₀) (capBarrierProfile σ u_in u_out)) ω ≤
            8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ := by
        rw [sphereLaplacian_capBarrier (p i₀) hσ hu_in hu_lt hu_out_lt2 ω]
        by_cases hle1 : 1 - dot3 (p i₀).1 ω.1 ≤ u_in
        · simp only [hle1, ite_true]
          have h2lu_ge : capRootW σ u_in u_out ≤
              2 - (1 + capLambda σ u_in u_out) * (1 - dot3 (p i₀).1 ω.1) := by
            rw [← two_sub_one_add_capLambda_mul_eq (σ := σ) (u_out := u_out) hu_in]
            have : (1 + capLambda σ u_in u_out) * (1 - dot3 (p i₀).1 ω.1) ≤
                (1 + capLambda σ u_in u_out) * u_in :=
              mul_le_mul_of_nonneg_left hle1 (by linarith)
            linarith
          have : 8 * capLambda σ u_in u_out /
              (2 - (1 + capLambda σ u_in u_out) * (1 - dot3 (p i₀).1 ω.1)) ^ 2 ≤
              8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hw_pos) (by nlinarith)
          linarith
        · have hle2 : 1 - dot3 (p i₀).1 ω.1 ≤ u_out := le_of_lt hi₀
          simp only [hle1, hle2, ite_false, ite_true]
          have hgt1 : u_in < 1 - dot3 (p i₀).1 ω.1 := not_le.mp hle1
          have hneg : -σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) =
              -(8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) := by ring
          rw [hneg]
          have h1 : -(8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) *
              ((1 - dot3 (p i₀).1 ω.1) - u_in) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith)
          have h2 := div_nonpos_of_nonpos_of_nonneg h1 (by linarith : 0 ≤ u_out - u_in)
          linarith
      have hlap_sum :
          (∑ i : Fin n, sphereLaplacian (polarProfile (p i) (capBarrierProfile σ u_in u_out)) ω) + 1 ≤
            8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - δ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          Finset.sum_congr rfl hlap_other, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
        linarith [hlap_i₀, hnσ]
      have hprod_ge : base_floor ≤
          Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) := by
        rw [Real.exp_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hi₀_ge : (1 / 4 : ℝ) ≤
            Real.exp (polarProfile (p i₀) (capBarrierProfile σ u_in u_out) ω) := by
          have hm := dot3_unit_mem_Icc (p i₀) ω
          exact henv.1 _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
        have herase_ge : ∀ j ∈ Finset.univ.erase i₀,
            (1 / 4 : ℝ) * (u_min / u_out) ^ σ ≤
              Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) ω) := by
          intro j hj
          have hge_min := hother j (Finset.mem_erase.mp hj).1
          have hm := dot3_unit_mem_Icc (p j) ω
          have h1 := henv.2.1 _ ⟨le_trans (le_of_lt hu_out_lt_min) hge_min, by linarith [hm.1]⟩
          have h2 : (u_min / u_out) ^ σ ≤ ((1 - dot3 (p j).1 ω.1) / u_out) ^ σ :=
            Real.rpow_le_rpow (le_of_lt (div_pos hu_min_pos hu_out_pos))
              (div_le_div_of_nonneg_right hge_min (le_of_lt hu_out_pos)) (le_of_lt hσ)
          exact le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1
        have hprod_erase : ((1 / 4 : ℝ) * (u_min / u_out) ^ σ) ^ (n - 1) ≤
            ∏ j ∈ Finset.univ.erase i₀,
              Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) ω) := by
          calc ((1 / 4 : ℝ) * (u_min / u_out) ^ σ) ^ (n - 1)
              = ∏ _j ∈ Finset.univ.erase i₀, ((1 / 4 : ℝ) * (u_min / u_out) ^ σ) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j ∈ Finset.univ.erase i₀,
                Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) ω) :=
              prod_le_prod_of_nonneg (Finset.univ.erase i₀)
                (fun _ _ => by
                  have : 0 < (u_min / u_out) ^ σ :=
                    Real.rpow_pos_of_pos (div_pos hu_min_pos hu_out_pos) σ
                  positivity) (fun j hj => herase_ge j hj)
        have hbase_eq : base_floor =
            (1 / 4 : ℝ) * (((1 / 4 : ℝ) * (u_min / u_out) ^ σ) ^ (n - 1)) := by
          change (1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1) = _
          rw [mul_pow]
          have hpow : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn]
            ring
          rw [hpow]; ring
        rw [hbase_eq]
        exact mul_le_mul hi₀_ge hprod_erase (by
          have : 0 < (u_min / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos hu_min_pos hu_out_pos) σ
          positivity) (le_of_lt (Real.exp_pos _))
      have hrhs_ge : 8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 ≤
          (1 / 2 : ℝ) * M₀ ω *
            Real.exp (Real.log ec +
              ∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) := by
        rw [Real.exp_add, Real.exp_log hec_pos]
        have h1 : (1 / 2 : ℝ) * m * (ec * base_floor) =
            8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 := by
          change (1 / 2 : ℝ) * m *
            (((16 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) /
              (m * base_floor)) * base_floor) = _
          have hbf_ne : base_floor ≠ 0 := ne_of_gt hbase_pos
          field_simp [ne_of_gt hm_pos, hbf_ne]; ring
        rw [← h1]
        have h2 : ec * base_floor ≤
            ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) :=
          mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hec_pos)
        calc (1 / 2 : ℝ) * m * (ec * base_floor)
            ≤ (1 / 2 : ℝ) * m *
                (ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 / 2 : ℝ) * M₀ ω *
                (ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω)) :=
              mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) * m ≤ (1 / 2 : ℝ) * M₀ ω by linarith)
                (mul_nonneg (le_of_lt hec_pos) (le_of_lt (Real.exp_pos _)))
      linarith
    · simp only [not_exists, not_lt] at hex
      have hlap_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          sphereLaplacian (polarProfile (p i) (capBarrierProfile σ u_in u_out)) ω = -σ := by
        intro i _
        have hge := hex i
        rw [sphereLaplacian_capBarrier (p i) hσ hu_in hu_lt hu_out_lt2 ω]
        have hnot1 : ¬ 1 - dot3 (p i).1 ω.1 ≤ u_in := by linarith
        simp only [hnot1, ite_false]
        by_cases hle2 : 1 - dot3 (p i).1 ω.1 ≤ u_out
        · simp only [hle2, ite_true]
          have heq : 1 - dot3 (p i).1 ω.1 = u_out := le_antisymm hle2 hge
          rw [heq, mul_div_cancel_right₀ _ (by linarith)]; ring
        · simp [hle2]
      rw [Finset.sum_congr rfl hlap_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, hnσ]
      have hnn : 0 ≤ (1 / 2 : ℝ) * M₀ ω *
          Real.exp (Real.log ec +
            ∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) :=
        mul_nonneg (by linarith [hM_nonneg ω]) (le_of_lt (Real.exp_pos _))
      linarith
  · intro ω
    rw [Real.exp_add, Real.exp_log hec_pos, Real.exp_sum]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hec_pos)
    calc (∏ i : Fin n, Real.exp (polarProfile (p i) (capBarrierProfile σ u_in u_out) ω))
        ≤ ∏ _i : Fin n, ((64 * Real.exp 80) * (2 / u_out) ^ σ) :=
          prod_le_prod_of_nonneg Finset.univ
            (fun _ _ => le_of_lt (Real.exp_pos _)) fun i _ => by
            have hm := dot3_unit_mem_Icc (p i) ω
            exact henv.2.2.2 _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
      _ = ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ n := by simp
  · intro i
    rw [Real.exp_add, Real.exp_log hec_pos, Real.exp_sum,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hec_pos)
    have hi_le : Real.exp (polarProfile (p i) (capBarrierProfile σ u_in u_out) (p i)) ≤
        64 * Real.exp 80 := by
      have hu0 : 1 - dot3 (p i).1 (p i).1 = 0 := by
        have := (p i).2; simp only [normSq3] at this; linarith
      change Real.exp (capBarrierProfile σ u_in u_out (1 - dot3 (p i).1 (p i).1)) ≤ _
      rw [hu0]
      exact henv.2.2.1 0 ⟨le_rfl, le_of_lt hu_out_pos⟩
    have herase_le :
        (∏ j ∈ Finset.univ.erase i,
          Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) (p i))) ≤
          ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ (n - 1) := by
      calc (∏ j ∈ Finset.univ.erase i,
              Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) (p i)))
          ≤ ∏ _j ∈ Finset.univ.erase i, ((64 * Real.exp 80) * (2 / u_out) ^ σ) :=
            prod_le_prod_of_nonneg (Finset.univ.erase i)
              (fun _ _ => le_of_lt (Real.exp_pos _)) fun j _ => by
              have hm := dot3_unit_mem_Icc (p j) (p i)
              exact henv.2.2.2 _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
        _ = ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ (n - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
    have h1 := mul_le_mul hi_le herase_le
      (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
    have h2 : (64 * Real.exp 80) * (((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ (n - 1)) =
        (64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1) := by
      rw [mul_pow]
      have hpow : (64 * Real.exp 80) ^ n = (64 * Real.exp 80) * (64 * Real.exp 80) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        ring
      rw [hpow]; ring
    rwa [h2] at h1

/-- Algebraic bound reducing the parametric `n`-cap supersolution envelope to
`multiCapSupGlobalConst n d₀ / (m ε^{2 + 2/n})` and `multiCapSupValleyConst n d₀ / (m ε²)`. -/
lemma multi_cap_sup_numerical_bounds
    {n : ℕ} (hn : 0 < n) {d₀ ε m σ δ u_in u_out u_min w lam : ℝ}
    (hsin_d : 0 < Real.sin (d₀ / 2))
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3) (hm_pos : 0 < m)
    (hu_out_eq : u_out = 2 * Real.sin (ε / 4) ^ 2)
    (hu_out_pos : 0 < u_out) (hu_out_le1 : u_out ≤ 1)
    (hu_in_eq : u_in = (4 / 5 : ℝ) * u_out) (hu_in_pos : 0 < u_in)
    (hu_min_eq : u_min = (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2)
    (hu_min_pos : 0 < u_min)
    (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ 1 / 2)
    (hδ_log : δ * Real.log (2 / u_out) ≤ 1 / 2)
    (hσ_eq : σ = (1 + δ) / (n : ℝ)) (hσ : 0 < σ) (hnσ : (n : ℝ) * σ = 1 + δ)
    (hw_pos : 0 < w) (hw_gt : 2 * (2 - u_in) / (σ + 2) < w)
    (hlam_def : lam = (2 - u_in - w) / u_in) :
    let base_floor := (1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)
    let ec := (16 * lam / w ^ 2) / (m * base_floor)
    ec * ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ n ≤
        multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ))) ∧
      ec * ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)) ≤
        multiCapSupValleyConst n d₀ / (m * ε ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hσ_le2 : σ ≤ 2 := by rw [hσ_eq, div_le_iff₀ hn_pos]; linarith
  have h16lw_le : 16 * lam / w ^ 2 ≤ 160 / u_out := by
    have hw_half : (1 / 2 : ℝ) < w := by
      have : (1 / 2 : ℝ) ≤ 2 * (2 - u_in) / (σ + 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have hw_sq : (1 / 4 : ℝ) < w ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 < w ^ 2 := sq_lt_sq' (by linarith) hw_half
      linarith
    have hlam_ub : lam ≤ 2 / u_in := by
      rw [hlam_def]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hu_in_pos)
    have ha : 16 * lam / w ^ 2 ≤ 16 * (2 / u_in) / w ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (sq_pos_of_pos hw_pos))
    have hb : 16 * (2 / u_in) / w ^ 2 ≤ 16 * (2 / u_in) / (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hw_sq)
    have hc : 16 * (2 / u_in) / (1 / 4 : ℝ) = 160 / u_out := by
      rw [hu_in_eq]; field_simp [ne_of_gt hu_out_pos]; ring
    linarith
  have hratio_pow : ((2 / u_out) ^ σ) ^ (n - 1) / ((u_min / u_out) ^ σ) ^ (n - 1) =
      ((2 / u_min) ^ σ) ^ (n - 1) := by
    rw [← div_pow]
    congr 1
    rw [← Real.div_rpow (le_of_lt (div_pos two_pos hu_out_pos))
      (le_of_lt (div_pos hu_min_pos hu_out_pos))]
    congr 1
    field_simp [ne_of_gt hu_out_pos]
  have h2umin_le : ((2 / u_min) ^ σ) ^ (n - 1) ≤ (2 / Real.sin (d₀ / 2)) ^ (4 * n) := by
    have hbase_eq : 2 / u_min = (2 / Real.sin (d₀ / 2)) ^ 2 := by
      rw [hu_min_eq]; field_simp [ne_of_gt hsin_d]
    have hge1 : 1 ≤ 2 / Real.sin (d₀ / 2) := by
      rw [one_le_div hsin_d]
      have := Real.sin_le_one (d₀ / 2)
      linarith
    rw [hbase_eq, ← Real.rpow_two (2 / Real.sin (d₀ / 2)),
      ← Real.rpow_natCast _ (n - 1), ← Real.rpow_natCast (2 / Real.sin (d₀ / 2)) (4 * n),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
    have hexp_le : σ * ((n - 1 : ℕ) : ℝ) ≤ 2 := by
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc σ * ((n - 1 : ℕ) : ℝ) ≤ σ * (n : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hσ)
        _ = 1 + δ := by rw [mul_comm, hnσ]
        _ ≤ 2 := by linarith
    push_cast
    nlinarith
  have h2_uout_le : 2 / u_out ≤ 4 * Real.pi ^ 2 / ε ^ 2 := by
    have hjord : (2 / Real.pi) * (ε / 4) ≤ Real.sin (ε / 4) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsq : ((2 / Real.pi) * (ε / 4)) ^ 2 ≤ Real.sin (ε / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjord 2
    have hu_ge : 2 * ((2 / Real.pi) * (ε / 4)) ^ 2 ≤ u_out := by
      rw [hu_out_eq]; exact mul_le_mul_of_nonneg_left hsq zero_le_two
    have h1 : 2 / u_out ≤ 2 / (2 * ((2 / Real.pi) * (ε / 4)) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hu_ge
    have h2 : 2 / (2 * ((2 / Real.pi) * (ε / 4)) ^ 2) = 4 * Real.pi ^ 2 / ε ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hε0]; ring
    rwa [h2] at h1
  have h160_le : 160 / (m * u_out) ≤ (320 * Real.pi ^ 2 / ε ^ 2) / m := by
    have h1 : 160 / u_out ≤ 320 * Real.pi ^ 2 / ε ^ 2 := by
      have : 160 / u_out = 80 * (2 / u_out) := by ring
      have : 320 * Real.pi ^ 2 / ε ^ 2 = 80 * (4 * Real.pi ^ 2 / ε ^ 2) := by ring
      linarith
    have h2 : 160 / (m * u_out) = (160 / u_out) / m := by ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
  have htail_le : (2 / u_out) ^ σ ≤ (8 * Real.pi ^ 2) / ε ^ (2 / (n : ℝ)) := by
    have hsplit : σ = 1 / (n : ℝ) + δ / (n : ℝ) := by rw [hσ_eq]; ring
    have h1 : (2 / u_out) ^ σ ≤ 2 * (2 / u_out) ^ (1 / (n : ℝ)) := by
      rw [hsplit, Real.rpow_add (div_pos two_pos hu_out_pos), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (le_of_lt (Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) _))
      rw [Real.rpow_def_of_pos (div_pos two_pos hu_out_pos)]
      have hexp_arg : Real.log (2 / u_out) * (δ / (n : ℝ)) ≤ 1 / 2 := by
        have : Real.log (2 / u_out) * (δ / (n : ℝ)) = (δ * Real.log (2 / u_out)) / (n : ℝ) := by
          ring
        rw [this]
        exact le_trans (div_le_self (mul_nonneg (le_of_lt hδ_pos)
          (Real.log_nonneg (by rw [one_le_div hu_out_pos]; linarith))) hn_ge1) hδ_log
      calc Real.exp (Real.log (2 / u_out) * (δ / (n : ℝ)))
          ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hexp_arg
        _ ≤ 2 := by
          have hle := Real.add_one_le_exp (-(1 / 2 : ℝ))
          rw [Real.exp_neg] at hle
          have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          have := mul_le_mul_of_nonneg_right hle (le_of_lt hp)
          rw [inv_mul_cancel₀ (ne_of_gt hp)] at this
          linarith
    have h2 : (2 / u_out) ^ (1 / (n : ℝ)) ≤ (4 * Real.pi ^ 2) / ε ^ (2 / (n : ℝ)) := by
      have ha : (2 / u_out) ^ (1 / (n : ℝ)) ≤ (4 * Real.pi ^ 2 / ε ^ 2) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (le_of_lt (div_pos two_pos hu_out_pos)) h2_uout_le (by positivity)
      have hb : (4 * Real.pi ^ 2 / ε ^ 2) ^ (1 / (n : ℝ)) =
          (4 * Real.pi ^ 2) ^ (1 / (n : ℝ)) / ε ^ (2 / (n : ℝ)) := by
        rw [← Real.rpow_two ε,
          Real.div_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos hε0 2)),
          ← Real.rpow_mul (le_of_lt hε0), show (2 : ℝ) * (1 / (n : ℝ)) = 2 / (n : ℝ) by ring]
      have hc : (4 * Real.pi ^ 2) ^ (1 / (n : ℝ)) ≤ 4 * Real.pi ^ 2 := by
        have hge1 : 1 ≤ 4 * Real.pi ^ 2 := by
          have := Real.two_le_pi; nlinarith
        have hle1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
        simpa using Real.rpow_le_rpow_of_exponent_le hge1 hle1
      rw [hb] at ha
      exact le_trans ha (div_le_div_of_nonneg_right hc (le_of_lt (Real.rpow_pos_of_pos hε0 _)))
    calc (2 / u_out) ^ σ ≤ 2 * ((4 * Real.pi ^ 2) / ε ^ (2 / (n : ℝ))) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)
      _ = (8 * Real.pi ^ 2) / ε ^ (2 / (n : ℝ)) := by ring
  have hbf_pos : 0 < (1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1) := by
    have : 0 < (u_min / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos hu_min_pos hu_out_pos) σ
    positivity
  have hpow256 : (64 * Real.exp 80) ^ n / (1 / 4 : ℝ) ^ n = (256 * Real.exp 80) ^ n := by
    rw [← div_pow]; congr 1; ring
  have hcore_id :
      ((160 / u_out) / (m * ((1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)))) *
        ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)) =
      (160 / (m * u_out)) * (256 * Real.exp 80) ^ n * (((2 / u_min) ^ σ) ^ (n - 1)) := by
    rw [← hratio_pow, ← hpow256]
    have hne_bf : ((u_min / u_out) ^ σ) ^ (n - 1) ≠ 0 := by
      have : 0 < (u_min / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos hu_min_pos hu_out_pos) σ
      positivity
    have hne_14 : (1 / 4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [ne_of_gt hm_pos, ne_of_gt hu_out_pos, hne_bf, hne_14]
  have hval_bound :
      ((16 * lam / w ^ 2) / (m * ((1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)))) *
        ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)) ≤
      multiCapSupValleyConst n d₀ / (m * ε ^ 2) := by
    have hec_le :
        (16 * lam / w ^ 2) / (m * ((1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1))) ≤
        (160 / u_out) / (m * ((1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1))) :=
      div_le_div_of_nonneg_right h16lw_le (le_of_lt (mul_pos hm_pos hbf_pos))
    have h1 :
        ((16 * lam / w ^ 2) / (m * ((1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)))) *
          ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)) ≤
        ((160 / u_out) / (m * ((1 / 4 : ℝ) ^ n * ((u_min / u_out) ^ σ) ^ (n - 1)))) *
          ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)) := by
      refine mul_le_mul_of_nonneg_right hec_le ?_
      have : 0 < (2 / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) σ
      positivity
    rw [hcore_id] at h1
    have h2 : (160 / (m * u_out)) * (256 * Real.exp 80) ^ n * (((2 / u_min) ^ σ) ^ (n - 1)) ≤
        ((320 * Real.pi ^ 2 / ε ^ 2) / m) * (256 * Real.exp 80) ^ n *
          ((2 / Real.sin (d₀ / 2)) ^ (4 * n)) := by
      have h12 := mul_le_mul_of_nonneg_right h160_le (by positivity : 0 ≤ (256 * Real.exp 80) ^ n)
      exact mul_le_mul h12 h2umin_le (by
        have : 0 < (2 / u_min) ^ σ := Real.rpow_pos_of_pos (div_pos two_pos hu_min_pos) σ
        positivity) (by positivity)
    have h3 : ((320 * Real.pi ^ 2 / ε ^ 2) / m) * (256 * Real.exp 80) ^ n *
        ((2 / Real.sin (d₀ / 2)) ^ (4 * n)) =
        multiCapSupValleyConst n d₀ / (m * ε ^ 2) := by
      unfold multiCapSupValleyConst
      field_simp [ne_of_gt hm_pos, ne_of_gt hε0]
    linarith
  dsimp only
  refine ⟨?_, hval_bound⟩
  have hpow_split : ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ n =
      ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)) * (2 / u_out) ^ σ := by
    rw [mul_pow]
    have h1 : ((2 / u_out) ^ σ) ^ n = ((2 / u_out) ^ σ) ^ (n - 1) * (2 / u_out) ^ σ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      ring
    rw [h1]; ring
  rw [hpow_split, ← mul_assoc]
  have hprod := mul_le_mul hval_bound htail_le
    (le_of_lt (Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) σ))
    (div_nonneg (by unfold multiCapSupValleyConst; positivity) (by positivity))
  have hrhs_eq : (multiCapSupValleyConst n d₀ / (m * ε ^ 2)) *
      ((8 * Real.pi ^ 2) / ε ^ (2 / (n : ℝ))) =
      multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ))) := by
    unfold multiCapSupValleyConst multiCapSupGlobalConst
    have heps : ε ^ 2 * ε ^ (2 / (n : ℝ)) = ε ^ (2 + 2 / (n : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_add hε0]
    rw [← heps]
    field_simp [ne_of_gt hm_pos, ne_of_gt hε0,
      ne_of_gt (Real.rpow_pos_of_pos hε0 (2 / (n : ℝ)))]
    ring
  rwa [hrhs_eq] at hprod

/-- **Headline Theorem 2a (Sharp `n`-Cap `ε^{2 + 2/n}` Supersolution Without `+ δ` Loss)**:
For `n ≥ 1` pairwise `d₀`-separated poles `p_1, …, p_n ∈ S²` (`d₀ ∈ (0, π]`), shear floor `m > 0`,
and any `ε ∈ (0, min(π/3, sin(d₀/2))]`, every profile `M₀ ≥ 0` on `S²` satisfying `M₀ ≥ m` on
`⋃_{i=1}^n B_{p_i}(ε/2)` admits a smooth `C²(S²)` strict supersolution
`Δ_{S²} Φ_sup + 1 < (1/2) M₀(ω) e^{Φ_sup(ω)}` with
`e^{Φ_sup(ω)} ≤ C_sup(n, d₀) / (m ε^{2 + 2/n})` for all `ω ∈ S²` and
`e^{Φ_sup(p_i)} ≤ C_val(n, d₀) / (m ε²)` at every cap center `p_i`, improving An–Han Lemma 7.3's
`ε^{2 + 2.2/n + δ}`. -/
theorem sharp_multi_cap_supersolution_bound
    {n : ℕ} (hn : 0 < n) (p : Fin n → UnitSphere2) {d₀ ε m : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3) (hε_sep : ε ≤ Real.sin (d₀ / 2))
    (hm_pos : 0 < m)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_cap : ∀ i ω, inGeodesicCap (p i) (ε / 2) ω → m ≤ M₀ ω) :
    ∃ Φ_sup : UnitSphere2 → ℝ,
      IsC2OnSphere Φ_sup ∧
      (∀ ω, sphereLaplacian Φ_sup ω + 1 < (1 / 2 : ℝ) * M₀ ω * Real.exp (Φ_sup ω)) ∧
      (∀ ω, Real.exp (Φ_sup ω) ≤
        multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) ∧
      (∀ i, Real.exp (Φ_sup (p i)) ≤
        multiCapSupValleyConst n d₀ / (m * ε ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsin_d : 0 < Real.sin (d₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_e4 : 0 < Real.sin (ε / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let u_out : ℝ := 2 * Real.sin (ε / 4) ^ 2
  have hu_out_pos : 0 < u_out := by positivity
  let u_min : ℝ := (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2
  have hu_min_pos : 0 < u_min := by positivity
  have hu_out_lt_min : u_out < u_min := by
    have hs1 : Real.sin (ε / 4) < ε / 4 := Real.sin_lt (by linarith)
    have hs3 : Real.sin (ε / 4) < Real.sin (d₀ / 2) / 4 :=
      lt_of_lt_of_le hs1 (by linarith)
    have hsq : Real.sin (ε / 4) ^ 2 < (Real.sin (d₀ / 2) / 4) ^ 2 :=
      sq_lt_sq' (by linarith) hs3
    change 2 * Real.sin (ε / 4) ^ 2 < (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2
    linarith
  have hu_out_le1 : u_out ≤ 1 := by
    have : Real.sin (d₀ / 2) ≤ 1 := Real.sin_le_one _
    have : u_min ≤ 1 / 2 := by change (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2 ≤ _; nlinarith
    linarith
  have hu_out_lt2 : u_out < 2 := by linarith
  let u_in : ℝ := (4 / 5 : ℝ) * u_out
  have hu_in_pos : 0 < u_in := mul_pos (by norm_num) hu_out_pos
  have hu_lt : u_in < u_out := by change (4 / 5 : ℝ) * u_out < u_out; linarith
  have hu_half : (1 / 2 : ℝ) * u_out ≤ u_in := by
    change (1 / 2 : ℝ) * u_out ≤ (4 / 5 : ℝ) * u_out; linarith
  have hlog_nonneg : 0 ≤ Real.log (2 / u_out) :=
    Real.log_nonneg (by rw [one_le_div hu_out_pos]; linarith)
  let δ : ℝ := 1 / (2 * (1 + Real.log (2 / u_out)))
  have hδ_pos : 0 < δ := div_pos zero_lt_one (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
  have hδ_log : δ * Real.log (2 / u_out) ≤ 1 / 2 := by
    have hden : 0 < 1 + Real.log (2 / u_out) := by linarith
    have hrew : δ * Real.log (2 / u_out) =
        (1 / 2 : ℝ) * (Real.log (2 / u_out) / (1 + Real.log (2 / u_out))) := by
      change (1 / (2 * (1 + Real.log (2 / u_out)))) * Real.log (2 / u_out) = _
      field_simp [ne_of_gt hden]
    rw [hrew]
    have hq : Real.log (2 / u_out) / (1 + Real.log (2 / u_out)) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    linarith
  let σ : ℝ := (1 + δ) / (n : ℝ)
  have hσ : 0 < σ := div_pos (by linarith) hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hσ_le2 : σ ≤ 2 := by change (1 + δ) / (n : ℝ) ≤ 2; rw [div_le_iff₀ hn_pos]; linarith
  have hnσ : (n : ℝ) * σ = 1 + δ := mul_div_cancel₀ _ (ne_of_gt hn_pos)
  rcases multi_cap_supersolution_of_params hn p hd₀_pos hd₀_pi hsep hε0 hε_pi hm_pos
      hδ_pos hσ hσ_le2 hnσ hu_in_pos hu_lt hu_out_le1 hu_half rfl rfl hu_out_lt_min
      hM_nonneg hM_cap with
    ⟨Φ_sup, hΦ_c2, hΦ_pde, hΦ_glob, hΦ_val⟩
  have hnum := multi_cap_sup_numerical_bounds hn hsin_d hε0 hε_pi hm_pos
    rfl hu_out_pos hu_out_le1 rfl hu_in_pos rfl hu_min_pos
    hδ_pos hδ_le_half hδ_log rfl hσ hnσ
    (capRootW_pos hσ hu_in_pos hu_lt hu_out_lt2)
    (two_mul_div_lt_capRootW hσ hu_in_pos hu_lt hu_out_lt2) rfl
  exact ⟨Φ_sup, hΦ_c2, hΦ_pde, fun ω => le_trans (hΦ_glob ω) hnum.1,
    fun i => le_trans (hΦ_val i) hnum.2⟩

end TruthMines.AnisotropicTrappedSurfaces
