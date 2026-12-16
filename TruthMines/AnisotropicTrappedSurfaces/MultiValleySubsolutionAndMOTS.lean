module

public import TruthMines.AnisotropicTrappedSurfaces.MultiValleyAnisotropy

/-!
# Sharp Multi-Cap Subsolutions and the Two-Sided `n`-Valley MOTS Anisotropy Law

An & Han (`arXiv:2010.12524`, Theorem 1.6, Proposition 7.2 & Theorem 7.4) studied the prescribed
marginally outer trapped surface (MOTS) equation
`Δ_{S²} φ + 1 = (1 / 2) M₀(ω) e^{φ(ω)}`
with `n` concentrated shear valleys `B_{p_1}(ε), …, B_{p_n}(ε)`. Because their piecewise power-law
subsolution lost positivity outside the caps unless the amplitude obeyed `0 ≤ M₀ ≤ ν(n)` with
`ν(n) = μ 2^{1 + 2 μ - n μ} ~ 2 / n → 0`, they proved only a small-amplitude, one-sided bound
`φ(p_i) - inf_{S² \ ⋃ B_{p_j}(r₀)} φ ≤ (1 / (2 n)) log ε + C` (a loose `O(ε^{1 / (2 n)})` ratio).

This module constructs a globally smooth `C²(S²)` strict subsolution `Φ_sub` for **arbitrary**
`M_star > 0` (removing the `M_star ≤ ν(n)` restriction completely) with matching critical
`ε^{-2 - 2/n}` exterior and `ε^{-2}` valley-center scaling (**Headline Theorem 2b**), combines
`Φ_sub < φ < Φ_sup` via elliptic comparison to establish the **exact two-sided `n`-valley MOTS
anisotropy law** `φ(p_i) - φ(q) = (2 / n) log ε + O_{n, d₀, r₀, M_star/m}(1)` (**Headline
Theorem 3**), and constructs an explicit `C²(S²)` multi-valley profile witness
(**`multi_valley_profile_satisfiable`**) for arbitrary `0 < m ≤ M_star`.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

open scoped BigOperators

/-- Globally on `S²`, `Δ_{S²}(polarProfile p (capBarrierProfile σ u_in u_out)) + σ ≥ 0`,
and on the inner core `{1 - ⟨p, ω⟩ ≤ u_in}` it is at least `2 capLambda σ u_in u_out`. -/
lemma sphereLaplacian_capBarrier_add_sigma (p : UnitSphere2) {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (ω : UnitSphere2) :
    0 ≤ sphereLaplacian (polarProfile p (capBarrierProfile σ u_in u_out)) ω + σ ∧
      (1 - dot3 p.1 ω.1 ≤ u_in →
        2 * capLambda σ u_in u_out ≤
          sphereLaplacian (polarProfile p (capBarrierProfile σ u_in u_out)) ω + σ) := by
  have hlam_pos : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out
  have hw_pos : 0 < capRootW σ u_in u_out := capRootW_pos hσ hu_in hu_lt hu_out
  have hm := dot3_unit_mem_Icc p ω
  have hu_nn : 0 ≤ 1 - dot3 p.1 ω.1 := by linarith [hm.2]
  have hcore : 1 - dot3 p.1 ω.1 ≤ u_in →
      2 * capLambda σ u_in u_out ≤
        8 * capLambda σ u_in u_out /
          (2 - (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1)) ^ 2 := by
    intro hle1
    have hden_pos : 0 < 2 - (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1) :=
      two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hle1
    have hden_le2 : 2 - (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1) ≤ 2 := by
      have : 0 ≤ (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1) :=
        mul_nonneg (by linarith) hu_nn
      linarith
    have hsq_le4 : (2 - (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1)) ^ 2 ≤ 4 := by
      nlinarith
    calc 2 * capLambda σ u_in u_out
        = 8 * capLambda σ u_in u_out / 4 := by ring
      _ ≤ 8 * capLambda σ u_in u_out /
            (2 - (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos) hsq_le4
  rw [sphereLaplacian_capBarrier p hσ hu_in hu_lt hu_out ω]
  constructor
  · by_cases hle1 : 1 - dot3 p.1 ω.1 ≤ u_in
    · simp only [hle1, ite_true]
      linarith [hcore hle1]
    · simp only [hle1, ite_false]
      by_cases hle2 : 1 - dot3 p.1 ω.1 ≤ u_out
      · simp only [hle2, ite_true]
        have hL_pos : 0 < u_out - u_in := by linarith
        have hrew : (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) +
            (-σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ)) *
              ((1 - dot3 p.1 ω.1) - u_in) / (u_out - u_in) + σ =
            (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) *
              (u_out - (1 - dot3 p.1 ω.1)) / (u_out - u_in) := by
          field_simp [ne_of_gt hL_pos]; ring
        rw [hrew]
        have : 0 ≤ u_out - (1 - dot3 p.1 ω.1) := by linarith
        positivity
      · simp [hle2]
  · intro hle1
    simp only [hle1, ite_true]
    linarith [hcore hle1]

/-- Rational concentration lower bound `capLambda σ u_in u_out > 1 / (8 n u_in)` when
`1 / (2 n) ≤ σ ≤ 1`, `0 < u_in ≤ 1 / 2`, and `u_out = (1 + 1 / (16 n)) u_in`. -/
lemma capLambda_sub_lower_bound {n : ℕ} (hn : 0 < n) {σ u_in u_out : ℝ}
    (hσ_ge : 1 / (2 * (n : ℝ)) ≤ σ) (hσ_le1 : σ ≤ 1)
    (hu_in_pos : 0 < u_in) (hu_in_half : u_in ≤ 1 / 2)
    (hu_out_eq : u_out = (1 + 1 / (16 * (n : ℝ))) * u_in) :
    1 / (8 * (n : ℝ) * u_in) < capLambda σ u_in u_out := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ_ge
  have hL_eq : u_out - u_in = u_in / (16 * (n : ℝ)) := by
    rw [hu_out_eq]; field_simp [ne_of_gt hn_pos]; ring
  have hL_pos : 0 < u_out - u_in := by rw [hL_eq]; positivity
  have hu_lt : u_in < u_out := by linarith
  have hL_le : u_out - u_in ≤ u_in / 16 := by
    rw [hL_eq]
    exact div_le_div_of_nonneg_left (le_of_lt hu_in_pos) (by norm_num) (by linarith)
  have hu_out_lt2 : u_out < 2 := by linarith
  set b := capBHalf u_in u_out
  have hb_ge : u_in ≤ b := by
    have h1 : (3 / 2 : ℝ) * u_in ≤ u_in * (2 - u_in) := by nlinarith
    have h2 : b = u_in * (2 - u_in) - (u_out - u_in) := rfl
    linarith
  have hb_pos : 0 < b := lt_of_lt_of_le hu_in_pos hb_ge
  have hb_le : b ≤ u_in * (2 - u_in) := by
    have h2 : b = u_in * (2 - u_in) - (u_out - u_in) := rfl
    linarith
  have hw_lt := capRootW_lt_rational hσ_pos hu_in_pos hu_lt hu_out_lt2 hb_pos
  change capRootW σ u_in u_out <
    2 * b / ((σ + 2) * u_in) + (u_out - u_in) * (2 - u_in) / b at hw_lt
  have hterm1 : 2 * b / ((σ + 2) * u_in) ≤ 2 * (2 - u_in) / (σ + 2) := by
    have h1 : 2 * b / ((σ + 2) * u_in) ≤ 2 * (u_in * (2 - u_in)) / ((σ + 2) * u_in) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * (u_in * (2 - u_in)) / ((σ + 2) * u_in) = 2 * (2 - u_in) / (σ + 2) := by
      field_simp [ne_of_gt hu_in_pos, show σ + 2 ≠ 0 by linarith]
    rwa [h2] at h1
  have hterm2 : (u_out - u_in) * (2 - u_in) / b ≤ 1 / (8 * (n : ℝ)) := by
    have hnum : (u_out - u_in) * (2 - u_in) ≤ (u_in / (16 * (n : ℝ))) * 2 := by
      rw [hL_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (u_out - u_in) * (2 - u_in) / b
        ≤ ((u_in / (16 * (n : ℝ))) * 2) / b :=
          div_le_div_of_nonneg_right hnum (le_of_lt hb_pos)
      _ ≤ ((u_in / (16 * (n : ℝ))) * 2) / u_in :=
          div_le_div_of_nonneg_left (by positivity) hu_in_pos hb_ge
      _ = 1 / (8 * (n : ℝ)) := by
          field_simp [ne_of_gt hu_in_pos, ne_of_gt hn_pos]; ring
  have hgap : 1 / (4 * (n : ℝ)) ≤ (2 - u_in) - 2 * (2 - u_in) / (σ + 2) := by
    have hid : (2 - u_in) - 2 * (2 - u_in) / (σ + 2) = σ * (2 - u_in) / (σ + 2) := by
      field_simp [show σ + 2 ≠ 0 by linarith]; ring
    rw [hid, le_div_iff₀ (by linarith : 0 < σ + 2)]
    have h1 : (1 / (2 * (n : ℝ))) * (3 / 2 : ℝ) ≤ σ * (2 - u_in) :=
      mul_le_mul hσ_ge (by linarith) (by norm_num) (le_of_lt hσ_pos)
    have h2 : (1 / (4 * (n : ℝ))) * (σ + 2) ≤ (1 / (4 * (n : ℝ))) * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (1 / (4 * (n : ℝ))) * 3 = (1 / (2 * (n : ℝ))) * (3 / 2 : ℝ) := by ring
    linarith
  unfold capLambda
  rw [div_lt_div_iff₀ (by positivity) hu_in_pos]
  have h148 : 1 / (4 * (n : ℝ)) - 1 / (8 * (n : ℝ)) = 1 / (8 * (n : ℝ)) := by ring
  have hsub : 1 / (8 * (n : ℝ)) < 2 - u_in - capRootW σ u_in u_out := by linarith
  have hm := mul_lt_mul_of_pos_right hsub (show 0 < 8 * (n : ℝ) * u_in by positivity)
  have hcancel : (1 / (8 * (n : ℝ))) * (8 * (n : ℝ) * u_in) = 1 * u_in := by
    field_simp [ne_of_gt hn_pos]
  rwa [hcancel] at hm

/-! ## Headline Theorem 2b: Sharp Multi-Cap `ε^{2 + 2/n}` Subsolution Without Small-Amplitude Restriction -/

/-- Explicit `ε`-independent exterior constant `c_ext(n, r₀) > 0` for the `n`-cap subsolution. -/
noncomputable def multiCapSubExteriorConst (n : ℕ) (r₀ : ℝ) : ℝ :=
  Real.sin (r₀ / 2) ^ 2 / (2 * (n : ℝ) * (256 * Real.exp 80) ^ n)

/-- Explicit `ε`-independent valley-center constant `c_val(n, d₀) > 0` for the `n`-cap subsolution. -/
noncomputable def multiCapSubValleyConst (n : ℕ) (d₀ : ℝ) : ℝ :=
  Real.sin (d₀ / 2) ^ 2 / ((n : ℝ) * (256 * Real.exp 80) ^ n)

lemma rpow_ge_self_of_pos_of_le_one {x a : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (ha : a ≤ 1) :
    x ≤ x ^ a := by
  rw [Real.rpow_def_of_pos hx0]
  have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) hx1
  calc x = Real.exp (Real.log x * 1) := by rw [mul_one, Real.exp_log hx0]
    _ ≤ Real.exp (Real.log x * a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha hlog)

/-- Parametric `n`-cap `C²(S²)` strict subsolution verification with abstract parameters. -/
lemma multi_cap_subsolution_of_params
    {n : ℕ} (hn : 0 < n) (p : Fin n → UnitSphere2)
    {d₀ r₀ ε M_star σ δ u_in u_out u_sep u_ext : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hr₀_pos : 0 < r₀) (hr₀_pi : r₀ ≤ Real.pi)
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3) (hM_pos : 0 < M_star)
    (hδ_pos : 0 < δ) (hσ : 0 < σ) (hσ_le2 : σ ≤ 2)
    (hnσ : (n : ℝ) * σ + δ = 1)
    (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out1 : u_out ≤ 1)
    (hu_half : (1 / 2 : ℝ) * u_out ≤ u_in)
    (hu_in_eq : u_in = 2 * Real.sin (ε / 2) ^ 2)
    (hu_sep_eq : u_sep = 2 * Real.sin (d₀ / 2) ^ 2) (hu_out_le_sep : u_out ≤ u_sep)
    (hu_ext_eq : u_ext = 2 * Real.sin (r₀ / 2) ^ 2) (hu_out_le_ext : u_out ≤ u_ext)
    (hM_upper : ∀ ω, M₀ ω ≤ M_star)
    (hM_supp : ∀ ω, (∀ i, ¬ inClosedGeodesicCap (p i) ε ω) → M₀ ω = 0) :
    let top_cap := (64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)
    let ec := (4 * capLambda σ u_in u_out) / (M_star * top_cap)
    ∃ Φ_sub : UnitSphere2 → ℝ,
      IsC2OnSphere Φ_sub ∧
      (∀ ω, (1 / 2 : ℝ) * M₀ ω * Real.exp (Φ_sub ω) < sphereLaplacian Φ_sub ω + 1) ∧
      (∀ q, (∀ j, ¬ inGeodesicCap (p j) r₀ q) →
        ec * ((1 / 4 : ℝ) * (u_ext / u_out) ^ σ) ^ n ≤ Real.exp (Φ_sub q)) ∧
      (∀ i, ec * ((1 / 4 : ℝ) ^ n * ((u_sep / u_out) ^ σ) ^ (n - 1)) ≤ Real.exp (Φ_sub (p i))) := by
  have hu_out_lt2 : u_out < 2 := by linarith
  have hu_out_pos : 0 < u_out := lt_trans hu_in hu_lt
  have hu_sep_pos : 0 < u_sep := lt_of_lt_of_le hu_out_pos hu_out_le_sep
  have hu_ext_pos : 0 < u_ext := lt_of_lt_of_le hu_out_pos hu_out_le_ext
  have henv := exp_capBarrierProfile_envelope hσ hσ_le2 hu_in hu_lt hu_out1 hu_half
  have hlam_pos : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out_lt2
  have htop_pos : 0 < (64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1) := by
    have : 0 < (2 / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) σ
    positivity
  let top_cap : ℝ := (64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)
  let ec : ℝ := (4 * capLambda σ u_in u_out) / (M_star * top_cap)
  have hec_pos : 0 < ec := div_pos (by positivity) (mul_pos hM_pos htop_pos)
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
    have hadd_id :
        (∑ i : Fin n, sphereLaplacian (polarProfile (p i) (capBarrierProfile σ u_in u_out)) ω) + 1 =
          (∑ i : Fin n,
            (sphereLaplacian (polarProfile (p i) (capBarrierProfile σ u_in u_out)) ω + σ)) + δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith [hnσ]
    rw [hadd_id]
    by_cases hex : ∃ i : Fin n, inClosedGeodesicCap (p i) ε ω
    · rcases hex with ⟨i₀, hi₀⟩
      have hle_in : 1 - dot3 (p i₀).1 ω.1 ≤ u_in := by
        have h1 := (inClosedGeodesicCap_iff_height_le (le_of_lt hε0)
          (by linarith [Real.pi_pos])).mp hi₀
        rwa [one_sub_cos_eq_two_sin_half_sq, ← hu_in_eq] at h1
      have hlap_i₀ :
          2 * capLambda σ u_in u_out ≤
            sphereLaplacian (polarProfile (p i₀) (capBarrierProfile σ u_in u_out)) ω + σ :=
        (sphereLaplacian_capBarrier_add_sigma (p i₀) hσ hu_in hu_lt hu_out_lt2 ω).2 hle_in
      have hlap_rest :
          0 ≤ ∑ j ∈ Finset.univ.erase i₀,
            (sphereLaplacian (polarProfile (p j) (capBarrierProfile σ u_in u_out)) ω + σ) :=
        Finset.sum_nonneg fun j _ =>
          (sphereLaplacian_capBarrier_add_sigma (p j) hσ hu_in hu_lt hu_out_lt2 ω).1
      have hrhs_ge :
          2 * capLambda σ u_in u_out + δ ≤
            (∑ i : Fin n,
              (sphereLaplacian (polarProfile (p i) (capBarrierProfile σ u_in u_out)) ω + σ)) + δ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        linarith
      have hprod_le :
          Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) ≤ top_cap := by
        rw [Real.exp_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hi₀_le : Real.exp (polarProfile (p i₀) (capBarrierProfile σ u_in u_out) ω) ≤
            64 * Real.exp 80 := by
          have hm := dot3_unit_mem_Icc (p i₀) ω
          exact henv.2.2.1 _ ⟨by linarith [hm.2], le_trans hle_in (le_of_lt hu_lt)⟩
        have herase_le :
            (∏ j ∈ Finset.univ.erase i₀,
              Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) ω)) ≤
              ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ (n - 1) := by
          calc (∏ j ∈ Finset.univ.erase i₀,
                  Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) ω))
              ≤ ∏ _j ∈ Finset.univ.erase i₀, ((64 * Real.exp 80) * (2 / u_out) ^ σ) :=
                prod_le_prod_of_nonneg (Finset.univ.erase i₀)
                  (fun _ _ => le_of_lt (Real.exp_pos _)) fun j _ => by
                  have hm := dot3_unit_mem_Icc (p j) ω
                  exact henv.2.2.2 _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
            _ = ((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ (n - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin]
        have h1 := mul_le_mul hi₀_le herase_le
          (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
        have h2 : (64 * Real.exp 80) * (((64 * Real.exp 80) * (2 / u_out) ^ σ) ^ (n - 1)) =
            top_cap := by
          change _ = (64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)
          rw [mul_pow]
          have hpow : (64 * Real.exp 80) ^ n = (64 * Real.exp 80) * (64 * Real.exp 80) ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn]
            ring
          rw [hpow]; ring
        rwa [h2] at h1
      have hlhs_le :
          (1 / 2 : ℝ) * M₀ ω *
            Real.exp (Real.log ec +
              ∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) ≤
          2 * capLambda σ u_in u_out := by
        rw [Real.exp_add, Real.exp_log hec_pos]
        have h1 : ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω) ≤
            ec * top_cap := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hec_pos)
        have h2 : (1 / 2 : ℝ) * M₀ ω *
            (ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω)) ≤
            (1 / 2 : ℝ) * M_star * (ec * top_cap) := by
          calc (1 / 2 : ℝ) * M₀ ω *
                (ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω))
              ≤ (1 / 2 : ℝ) * M_star *
                  (ec * Real.exp (∑ i : Fin n, polarProfile (p i) (capBarrierProfile σ u_in u_out) ω)) :=
                mul_le_mul_of_nonneg_right (by linarith [hM_upper ω])
                  (mul_nonneg (le_of_lt hec_pos) (le_of_lt (Real.exp_pos _)))
            _ ≤ (1 / 2 : ℝ) * M_star * (ec * top_cap) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : (1 / 2 : ℝ) * M_star * (ec * top_cap) = 2 * capLambda σ u_in u_out := by
          change (1 / 2 : ℝ) * M_star *
            (((4 * capLambda σ u_in u_out) / (M_star * top_cap)) * top_cap) = _
          have htop_ne : top_cap ≠ 0 := ne_of_gt htop_pos
          field_simp [ne_of_gt hM_pos, htop_ne]; ring
        rwa [h3] at h2
      linarith
    · simp only [not_exists] at hex
      rw [hM_supp ω hex]
      have hsum_nn : 0 ≤ ∑ i : Fin n,
          (sphereLaplacian (polarProfile (p i) (capBarrierProfile σ u_in u_out)) ω + σ) :=
        Finset.sum_nonneg fun i _ =>
          (sphereLaplacian_capBarrier_add_sigma (p i) hσ hu_in hu_lt hu_out_lt2 ω).1
      linarith
  · intro q hq
    rw [Real.exp_add, Real.exp_log hec_pos, Real.exp_sum]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hec_pos)
    have hterm_ge : ∀ j : Fin n,
        (1 / 4 : ℝ) * (u_ext / u_out) ^ σ ≤
          Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) q) := by
      intro j
      have hnot := hq j
      rw [inGeodesicCap_iff_height_lt (le_of_lt hr₀_pos) hr₀_pi, not_lt,
        one_sub_cos_eq_two_sin_half_sq, ← hu_ext_eq] at hnot
      have hm := dot3_unit_mem_Icc (p j) q
      have h1 := henv.2.1 _ ⟨le_trans hu_out_le_ext hnot, by linarith [hm.1]⟩
      have h2 : (u_ext / u_out) ^ σ ≤ ((1 - dot3 (p j).1 q.1) / u_out) ^ σ :=
        Real.rpow_le_rpow (le_of_lt (div_pos hu_ext_pos hu_out_pos))
          (div_le_div_of_nonneg_right hnot (le_of_lt hu_out_pos)) (le_of_lt hσ)
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1
    calc ((1 / 4 : ℝ) * (u_ext / u_out) ^ σ) ^ n
        = ∏ _j : Fin n, ((1 / 4 : ℝ) * (u_ext / u_out) ^ σ) := by simp
      _ ≤ ∏ j : Fin n, Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) q) :=
          prod_le_prod_of_nonneg Finset.univ
            (fun _ _ => by
              have : 0 < (u_ext / u_out) ^ σ :=
                Real.rpow_pos_of_pos (div_pos hu_ext_pos hu_out_pos) σ
              positivity) (fun j _ => hterm_ge j)
  · intro i
    rw [Real.exp_add, Real.exp_log hec_pos, Real.exp_sum,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hec_pos)
    have hi_ge : (1 / 4 : ℝ) ≤
        Real.exp (polarProfile (p i) (capBarrierProfile σ u_in u_out) (p i)) := by
      have hm := dot3_unit_mem_Icc (p i) (p i)
      exact henv.1 _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have herase_ge : ∀ j ∈ Finset.univ.erase i,
        (1 / 4 : ℝ) * (u_sep / u_out) ^ σ ≤
          Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) (p i)) := by
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hdist : d₀ ≤ sphereDist (p j) (p i) := hsep j i hne
      have hge_sep : u_sep ≤ 1 - dot3 (p j).1 (p i).1 := by
        rw [hu_sep_eq, ← one_sub_cos_eq_two_sin_half_sq]
        have hmem := dot3_unit_mem_Icc (p j) (p i)
        have hanti := Real.strictAntiOn_cos.le_iff_ge
          ⟨Real.arccos_nonneg (dot3 (p j).1 (p i).1), Real.arccos_le_pi (dot3 (p j).1 (p i).1)⟩
          ⟨le_of_lt hd₀_pos, hd₀_pi⟩
        rw [Real.cos_arccos hmem.1 hmem.2] at hanti
        have := hanti.mpr hdist
        linarith
      have hm := dot3_unit_mem_Icc (p j) (p i)
      have h1 := henv.2.1 _ ⟨le_trans hu_out_le_sep hge_sep, by linarith [hm.1]⟩
      have h2 : (u_sep / u_out) ^ σ ≤ ((1 - dot3 (p j).1 (p i).1) / u_out) ^ σ :=
        Real.rpow_le_rpow (le_of_lt (div_pos hu_sep_pos hu_out_pos))
          (div_le_div_of_nonneg_right hge_sep (le_of_lt hu_out_pos)) (le_of_lt hσ)
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1
    have hprod_erase : ((1 / 4 : ℝ) * (u_sep / u_out) ^ σ) ^ (n - 1) ≤
        ∏ j ∈ Finset.univ.erase i,
          Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) (p i)) := by
      calc ((1 / 4 : ℝ) * (u_sep / u_out) ^ σ) ^ (n - 1)
          = ∏ _j ∈ Finset.univ.erase i, ((1 / 4 : ℝ) * (u_sep / u_out) ^ σ) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ j ∈ Finset.univ.erase i,
            Real.exp (polarProfile (p j) (capBarrierProfile σ u_in u_out) (p i)) :=
          prod_le_prod_of_nonneg (Finset.univ.erase i)
            (fun _ _ => by
              have : 0 < (u_sep / u_out) ^ σ :=
                Real.rpow_pos_of_pos (div_pos hu_sep_pos hu_out_pos) σ
              positivity) (fun j hj => herase_ge j hj)
    have h1 := mul_le_mul hi_ge hprod_erase (by
      have : 0 < (u_sep / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos hu_sep_pos hu_out_pos) σ
      positivity) (le_of_lt (Real.exp_pos _))
    have h2 : (1 / 4 : ℝ) * (((1 / 4 : ℝ) * (u_sep / u_out) ^ σ) ^ (n - 1)) =
        (1 / 4 : ℝ) ^ n * ((u_sep / u_out) ^ σ) ^ (n - 1) := by
      rw [mul_pow]
      have hpow : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        ring
      rw [hpow]; ring
    rwa [← h2]

/-- Algebraic reduction from the parametric `n`-cap subsolution bounds to
`multiCapSubExteriorConst n r₀ / (M_star ε^{2 + 2/n})` and
`multiCapSubValleyConst n d₀ / (M_star ε²)`. -/
lemma multi_cap_sub_numerical_bounds
    {n : ℕ} (hn : 0 < n) {d₀ r₀ ε M_star σ δ u_in u_out u_sep u_ext lam : ℝ}
    (hsin_d : 0 < Real.sin (d₀ / 2)) (hsin_r : 0 < Real.sin (r₀ / 2))
    (hε0 : 0 < ε) (hM_pos : 0 < M_star)
    (hu_in_pos : 0 < u_in) (hu_in_le : u_in ≤ ε ^ 2 / 2)
    (hu_out_pos : 0 < u_out) (hu_out_le1 : u_out ≤ 1) (hu_out_le_eps : u_out ≤ ε ^ 2)
    (hu_sep_eq : u_sep = 2 * Real.sin (d₀ / 2) ^ 2) (hu_sep_pos : 0 < u_sep)
    (hu_ext_eq : u_ext = 2 * Real.sin (r₀ / 2) ^ 2) (hu_ext_pos : 0 < u_ext)
    (hδ_pos : 0 < δ) (hδ_log : δ * Real.log (2 / u_out) ≤ 1 / 2)
    (hσ_eq : σ = (1 - δ) / (n : ℝ)) (hσ : 0 < σ) (hnσ : (n : ℝ) * σ + δ = 1)
    (hlam_gt : 1 / (8 * (n : ℝ) * u_in) < lam) :
    let top_cap := (64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)
    let ec := (4 * lam) / (M_star * top_cap)
    multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ))) ≤
        ec * ((1 / 4 : ℝ) * (u_ext / u_out) ^ σ) ^ n ∧
      multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) ≤
        ec * ((1 / 4 : ℝ) ^ n * ((u_sep / u_out) ^ σ) ^ (n - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam_gt
  have h4lam_ge : 1 / ((n : ℝ) * ε ^ 2) ≤ 4 * lam := by
    have h1 : 8 * (n : ℝ) * u_in ≤ 4 * (n : ℝ) * ε ^ 2 := by
      have : 2 * u_in ≤ ε ^ 2 := by linarith
      nlinarith
    have h2 : 1 / (4 * (n : ℝ) * ε ^ 2) ≤ 1 / (8 * (n : ℝ) * u_in) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) h1
    have h3 : 1 / (4 * (n : ℝ) * ε ^ 2) ≤ lam := le_trans h2 (le_of_lt hlam_gt)
    have h4 : 1 / ((n : ℝ) * ε ^ 2) = 4 * (1 / (4 * (n : ℝ) * ε ^ 2)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hε0]
    linarith
  have husep_ge : Real.sin (d₀ / 2) ^ 2 ≤ ((u_sep / 2) ^ σ) ^ (n - 1) := by
    have hdiv : u_sep / 2 = Real.sin (d₀ / 2) ^ 2 := by rw [hu_sep_eq]; ring
    rw [hdiv, ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul (by positivity)]
    refine rpow_ge_self_of_pos_of_le_one (sq_pos_of_pos hsin_d) ?_ ?_
    · have hle1 := Real.sin_le_one (d₀ / 2)
      nlinarith
    · have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc σ * ((n - 1 : ℕ) : ℝ) ≤ σ * (n : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hσ)
        _ = 1 - δ := by linarith [hnσ]
        _ ≤ 1 := by linarith
  have huext_ge : Real.sin (r₀ / 2) ^ 2 ≤ ((u_ext / 2) ^ σ) ^ n := by
    have hdiv : u_ext / 2 = Real.sin (r₀ / 2) ^ 2 := by rw [hu_ext_eq]; ring
    rw [hdiv, ← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity)]
    refine rpow_ge_self_of_pos_of_le_one (sq_pos_of_pos hsin_r) ?_ ?_
    · have hle1 := Real.sin_le_one (r₀ / 2)
      nlinarith
    · linarith [hnσ]
  have htail_ge : 1 / (2 * ε ^ (2 / (n : ℝ))) ≤ (2 / u_out) ^ σ := by
    have hsplit : 1 / (n : ℝ) = σ + δ / (n : ℝ) := by rw [hσ_eq]; ring
    have hdelta_pow : (2 / u_out) ^ (δ / (n : ℝ)) ≤ 2 := by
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
    have h2u_ge : 1 / ε ^ 2 ≤ 2 / u_out := by
      have h1 : u_out ≤ 2 * ε ^ 2 := by nlinarith [sq_nonneg ε]
      calc 1 / ε ^ 2 = 2 / (2 * ε ^ 2) := by field_simp [ne_of_gt hε0]
        _ ≤ 2 / u_out := div_le_div_of_nonneg_left zero_le_two hu_out_pos h1
    have hpow_1n : 1 / ε ^ (2 / (n : ℝ)) ≤ (2 / u_out) ^ (1 / (n : ℝ)) := by
      have ha : (1 / ε ^ 2) ^ (1 / (n : ℝ)) ≤ (2 / u_out) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h2u_ge (by positivity)
      have hb : (1 / ε ^ 2) ^ (1 / (n : ℝ)) = 1 / ε ^ (2 / (n : ℝ)) := by
        rw [← Real.rpow_two ε,
          Real.div_rpow zero_le_one (le_of_lt (Real.rpow_pos_of_pos hε0 2)),
          Real.one_rpow, ← Real.rpow_mul (le_of_lt hε0),
          show (2 : ℝ) * (1 / (n : ℝ)) = 2 / (n : ℝ) by ring]
      rwa [hb] at ha
    have hmul_2 : (2 / u_out) ^ (1 / (n : ℝ)) ≤ 2 * (2 / u_out) ^ σ := by
      rw [hsplit, Real.rpow_add (div_pos two_pos hu_out_pos), mul_comm]
      exact mul_le_mul_of_nonneg_right hdelta_pow
        (le_of_lt (Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) σ))
    have hcomb : 1 / ε ^ (2 / (n : ℝ)) ≤ 2 * (2 / u_out) ^ σ := le_trans hpow_1n hmul_2
    have hdiv2 : (1 / ε ^ (2 / (n : ℝ))) / 2 ≤ (2 * (2 / u_out) ^ σ) / 2 :=
      div_le_div_of_nonneg_right hcomb zero_le_two
    have hlhs : (1 / ε ^ (2 / (n : ℝ))) / 2 = 1 / (2 * ε ^ (2 / (n : ℝ))) := by ring
    have hrhs : (2 * (2 / u_out) ^ σ) / 2 = (2 / u_out) ^ σ := by ring
    rwa [hlhs, hrhs] at hdiv2
  have hval_id :
      ((4 * lam) / (M_star * ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)))) *
        ((1 / 4 : ℝ) ^ n * ((u_sep / u_out) ^ σ) ^ (n - 1)) =
      (4 * lam / (M_star * (256 * Real.exp 80) ^ n)) * (((u_sep / 2) ^ σ) ^ (n - 1)) := by
    have hratio : ((u_sep / u_out) ^ σ) ^ (n - 1) / ((2 / u_out) ^ σ) ^ (n - 1) =
        ((u_sep / 2) ^ σ) ^ (n - 1) := by
      rw [← div_pow]
      congr 1
      rw [← Real.div_rpow (le_of_lt (div_pos hu_sep_pos hu_out_pos))
        (le_of_lt (div_pos two_pos hu_out_pos))]
      congr 1
      field_simp [ne_of_gt hu_out_pos]
    rw [← hratio]
    have hne_2u : ((2 / u_out) ^ σ) ^ (n - 1) ≠ 0 := by
      have : 0 < (2 / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) σ
      positivity
    have hne_64 : (64 * Real.exp 80) ^ n ≠ 0 := by positivity
    have hne_256 : (256 * Real.exp 80) ^ n ≠ 0 := by positivity
    field_simp [ne_of_gt hM_pos, hne_2u, hne_64, hne_256]
    rw [← mul_pow]; congr 1; ring
  have hval_bound :
      multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) ≤
      ((4 * lam) / (M_star * ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)))) *
        ((1 / 4 : ℝ) ^ n * ((u_sep / u_out) ^ σ) ^ (n - 1)) := by
    rw [hval_id]
    have h1 : (1 / ((n : ℝ) * ε ^ 2)) / (M_star * (256 * Real.exp 80) ^ n) ≤
        4 * lam / (M_star * (256 * Real.exp 80) ^ n) :=
      div_le_div_of_nonneg_right h4lam_ge (by positivity)
    have h2 := mul_le_mul h1 husep_ge (by positivity) (by positivity)
    have h3 : ((1 / ((n : ℝ) * ε ^ 2)) / (M_star * (256 * Real.exp 80) ^ n)) *
        Real.sin (d₀ / 2) ^ 2 =
        multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) := by
      unfold multiCapSubValleyConst
      field_simp [ne_of_gt hn_pos, ne_of_gt hε0, ne_of_gt hM_pos]
    rwa [h3] at h2
  dsimp only
  refine ⟨?_, hval_bound⟩
  have hext_id :
      ((4 * lam) / (M_star * ((64 * Real.exp 80) ^ n * ((2 / u_out) ^ σ) ^ (n - 1)))) *
        ((1 / 4 : ℝ) * (u_ext / u_out) ^ σ) ^ n =
      (4 * lam / (M_star * (256 * Real.exp 80) ^ n)) *
        (((u_ext / 2) ^ σ) ^ n) * (2 / u_out) ^ σ := by
    have hsplit_num : ((1 / 4 : ℝ) * (u_ext / u_out) ^ σ) ^ n =
        (1 / 4 : ℝ) ^ n * (((u_ext / u_out) ^ σ) ^ (n - 1) * (u_ext / u_out) ^ σ) := by
      rw [mul_pow]
      have h1 : ((u_ext / u_out) ^ σ) ^ n =
          ((u_ext / u_out) ^ σ) ^ (n - 1) * (u_ext / u_out) ^ σ := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        ring
      rw [h1]
    have hsplit_ext : ((u_ext / 2) ^ σ) ^ n =
        ((u_ext / 2) ^ σ) ^ (n - 1) * (u_ext / 2) ^ σ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      ring
    have hfactor : (u_ext / u_out) ^ σ = (u_ext / 2) ^ σ * (2 / u_out) ^ σ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [ne_of_gt hu_out_pos]
    have hratio : ((u_ext / u_out) ^ σ) ^ (n - 1) =
        ((u_ext / 2) ^ σ) ^ (n - 1) * ((2 / u_out) ^ σ) ^ (n - 1) := by
      rw [hfactor, mul_pow]
    have h64_eq : (1 / 4 : ℝ) ^ n * (256 * Real.exp 80) ^ n = (64 * Real.exp 80) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [hsplit_num, hsplit_ext, hratio, hfactor]
    have hne_2u : ((2 / u_out) ^ σ) ^ (n - 1) ≠ 0 := by
      have : 0 < (2 / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos two_pos hu_out_pos) σ
      positivity
    have hne_64 : (64 * Real.exp 80) ^ n ≠ 0 := by positivity
    have hne_256 : (256 * Real.exp 80) ^ n ≠ 0 := by positivity
    field_simp [ne_of_gt hM_pos, hne_2u, hne_64, hne_256]
    rw [← h64_eq]; ring
  rw [hext_id]
  have h1 : (1 / ((n : ℝ) * ε ^ 2)) / (M_star * (256 * Real.exp 80) ^ n) ≤
      4 * lam / (M_star * (256 * Real.exp 80) ^ n) :=
    div_le_div_of_nonneg_right h4lam_ge (by positivity)
  have h12 := mul_le_mul h1 huext_ge (by positivity) (by positivity)
  have h123 := mul_le_mul h12 htail_ge (by positivity) (by positivity)
  have h3 : ((1 / ((n : ℝ) * ε ^ 2)) / (M_star * (256 * Real.exp 80) ^ n)) *
      Real.sin (r₀ / 2) ^ 2 * (1 / (2 * ε ^ (2 / (n : ℝ)))) =
      multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ))) := by
    unfold multiCapSubExteriorConst
    have heps : ε ^ 2 * ε ^ (2 / (n : ℝ)) = ε ^ (2 + 2 / (n : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_add hε0]
    rw [← heps]
    field_simp [ne_of_gt hn_pos, ne_of_gt hε0, ne_of_gt hM_pos,
      ne_of_gt (Real.rpow_pos_of_pos hε0 (2 / (n : ℝ)))]
  rwa [h3] at h123

/-- **Headline Theorem 2b (Sharp `n`-Cap `ε^{2 + 2/n}` Subsolution for Arbitrary `M_star > 0`)**:
For `n ≥ 1` pairwise `d₀`-separated poles `p_1, …, p_n ∈ S²`, exterior radius `r₀ ∈ (0, π]`,
**arbitrary** amplitude `M_star > 0` (removing An–Han Proposition 7.2's `M_star ≤ ν(n) ~ 2 / n → 0`
smallness condition), and any `ε ∈ (0, min(π/3, sin(d₀/2), sin(r₀/2))]`, every profile
`M₀ ≤ M_star` supported in `⋃_{i=1}^n B̄_{p_i}(ε)` admits a smooth `C²(S²)` strict subsolution
`(1/2) M₀(ω) e^{Φ_sub(ω)} < Δ_{S²} Φ_sub + 1` satisfying
`e^{Φ_sub(q)} ≥ c_ext(n, r₀) / (M_star ε^{2 + 2/n})` on `S² \ ⋃_{j=1}^n B_{p_j}(r₀)` and
`e^{Φ_sub(p_i)} ≥ c_val(n, d₀) / (M_star ε²)` at every valley center `p_i`. -/
theorem sharp_multi_cap_subsolution_bound
    {n : ℕ} (hn : 0 < n) (p : Fin n → UnitSphere2) {d₀ r₀ ε M_star : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hr₀_pos : 0 < r₀) (hr₀_pi : r₀ ≤ Real.pi)
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3)
    (hε_sep : ε ≤ Real.sin (d₀ / 2)) (hε_ext : ε ≤ Real.sin (r₀ / 2))
    (hM_pos : 0 < M_star)
    (hM_upper : ∀ ω, M₀ ω ≤ M_star)
    (hM_supp : ∀ ω, (∀ i, ¬ inClosedGeodesicCap (p i) ε ω) → M₀ ω = 0) :
    ∃ Φ_sub : UnitSphere2 → ℝ,
      IsC2OnSphere Φ_sub ∧
      (∀ ω, (1 / 2 : ℝ) * M₀ ω * Real.exp (Φ_sub ω) < sphereLaplacian Φ_sub ω + 1) ∧
      (∀ q, (∀ j, ¬ inGeodesicCap (p j) r₀ q) →
        multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ))) ≤ Real.exp (Φ_sub q)) ∧
      (∀ i, multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) ≤ Real.exp (Φ_sub (p i))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsin_d : 0 < Real.sin (d₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_r : 0 < Real.sin (r₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_e2 : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let u_in : ℝ := 2 * Real.sin (ε / 2) ^ 2
  have hu_in_pos : 0 < u_in := by positivity
  have hu_in_half : u_in ≤ 1 / 2 := by
    change 2 * Real.sin (ε / 2) ^ 2 ≤ 1 / 2
    rw [← one_sub_cos_eq_two_sin_half_sq]
    have hcos : Real.cos (Real.pi / 3) ≤ Real.cos ε :=
      Real.strictAntiOn_cos.le_iff_ge
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hε0, by linarith [Real.pi_pos]⟩ |>.mpr hε_pi
    rw [Real.cos_pi_div_three] at hcos
    linarith
  have hu_in_le_eps : u_in ≤ ε ^ 2 / 2 := by
    have hs : Real.sin (ε / 2) < ε / 2 := Real.sin_lt (by linarith)
    have hsq : Real.sin (ε / 2) ^ 2 ≤ (ε / 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hsin_e2) (le_of_lt hs) 2
    change 2 * Real.sin (ε / 2) ^ 2 ≤ ε ^ 2 / 2
    linarith
  let u_out : ℝ := (1 + 1 / (16 * (n : ℝ))) * u_in
  have hu_lt : u_in < u_out := by
    have : 0 < (1 / (16 * (n : ℝ))) * u_in := by positivity
    change u_in < (1 + 1 / (16 * (n : ℝ))) * u_in
    linarith
  have hu_out_pos : 0 < u_out := lt_trans hu_in_pos hu_lt
  have hu_out_le_2uin : u_out ≤ 2 * u_in := by
    have h1 : 1 / (16 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    change (1 + 1 / (16 * (n : ℝ))) * u_in ≤ 2 * u_in
    nlinarith
  have hu_out_le1 : u_out ≤ 1 := by linarith
  have hu_out_lt2 : u_out < 2 := by linarith
  have hu_half : (1 / 2 : ℝ) * u_out ≤ u_in := by linarith
  have hu_out_le_eps : u_out ≤ ε ^ 2 := by linarith
  let u_sep : ℝ := 2 * Real.sin (d₀ / 2) ^ 2
  have hu_sep_pos : 0 < u_sep := by positivity
  have hu_out_le_sep : u_out ≤ u_sep := by
    have hsq : ε ^ 2 ≤ Real.sin (d₀ / 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hε0) hε_sep 2
    change u_out ≤ 2 * Real.sin (d₀ / 2) ^ 2
    linarith
  let u_ext : ℝ := 2 * Real.sin (r₀ / 2) ^ 2
  have hu_ext_pos : 0 < u_ext := by positivity
  have hu_out_le_ext : u_out ≤ u_ext := by
    have hsq : ε ^ 2 ≤ Real.sin (r₀ / 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hε0) hε_ext 2
    change u_out ≤ 2 * Real.sin (r₀ / 2) ^ 2
    linarith
  let δ : ℝ := 1 / (2 * (1 + Real.log (2 / u_out)))
  have hlog_nonneg : 0 ≤ Real.log (2 / u_out) :=
    Real.log_nonneg (by rw [one_le_div hu_out_pos]; linarith)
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
  let σ : ℝ := (1 - δ) / (n : ℝ)
  have hσ : 0 < σ := div_pos (by linarith) hn_pos
  have hσ_ge : 1 / (2 * (n : ℝ)) ≤ σ := by
    change 1 / (2 * (n : ℝ)) ≤ (1 - δ) / (n : ℝ)
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hσ_le1 : σ ≤ 1 := by
    change (1 - δ) / (n : ℝ) ≤ 1
    rw [div_le_iff₀ hn_pos]; linarith
  have hσ_le2 : σ ≤ 2 := by linarith
  have hnσ : (n : ℝ) * σ + δ = 1 := by
    have : (n : ℝ) * σ = 1 - δ := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    linarith
  have hlam_gt : 1 / (8 * (n : ℝ) * u_in) < capLambda σ u_in u_out :=
    capLambda_sub_lower_bound hn hσ_ge hσ_le1 hu_in_pos hu_in_half rfl
  rcases multi_cap_subsolution_of_params hn p hd₀_pos hd₀_pi hsep hr₀_pos hr₀_pi
      hε0 hε_pi hM_pos hδ_pos hσ hσ_le2 hnσ hu_in_pos hu_lt hu_out_le1 hu_half
      rfl rfl hu_out_le_sep rfl hu_out_le_ext hM_upper hM_supp with
    ⟨Φ_sub, hΦ_c2, hΦ_pde, hΦ_ext, hΦ_val⟩
  have hnum := multi_cap_sub_numerical_bounds hn hsin_d hsin_r hε0 hM_pos
    hu_in_pos hu_in_le_eps hu_out_pos hu_out_le1 hu_out_le_eps
    rfl hu_sep_pos rfl hu_ext_pos hδ_pos hδ_log rfl hσ hnσ hlam_gt
  exact ⟨Φ_sub, hΦ_c2, hΦ_pde,
    fun q hq => le_trans hnum.1 (hΦ_ext q hq),
    fun i => le_trans hnum.2 (hΦ_val i)⟩

/-! ## Headline Theorem 3: Exact Two-Sided `n`-Valley MOTS Anisotropy Law -/

/-- Explicit `ε`-independent logarithmic constant `C_aniso(n, d₀, r₀) ≥ 0` in the two-sided
`n`-valley MOTS anisotropy law. -/
noncomputable def multiValleyLogAnisotropyConst (n : ℕ) (d₀ r₀ : ℝ) : ℝ :=
  max (|Real.log (multiCapSupValleyConst n d₀ / multiCapSubExteriorConst n r₀)|)
    (|Real.log (multiCapSupGlobalConst n d₀ / multiCapSubValleyConst n d₀)|)

/-- **Headline Theorem 3 (Exact Two-Sided `n`-Valley MOTS Anisotropy Law)**:
For `n ≥ 1` pairwise `d₀`-separated poles `p_1, …, p_n ∈ S²`, exterior radius `r₀ ∈ (0, π]`,
**arbitrary** amplitudes `0 < m ≤ M_star` (with no `M_star ≤ ν(n)` smallness restriction), and any
`ε ∈ (0, min(π/3, sin(d₀/2), sin(r₀/2))]`, let `M₀ : S² → ℝ` satisfy `0 ≤ M₀ ≤ M_star` on `S²`,
`M₀ ≥ m` on `⋃_{i=1}^n B_{p_i}(ε/2)`, and `M₀ = 0` outside `⋃_{i=1}^n B̄_{p_i}(ε)`. Then **every**
`C²(S²)` solution `φ` of the prescribed marginally outer trapped surface equation
`Δ_{S²} φ + 1 = (1/2) M₀(ω) e^{φ(ω)}` satisfies, for all `i ∈ {1, …, n}` and all
`q ∈ S² \ ⋃_{j=1}^n B_{p_j}(r₀)`:
1. two-sided `ε^{-2}` valley-center concentration
   `c_val(n, d₀) / (M_star ε²) < e^{φ(p_i)} < C_val(n, d₀) / (m ε²)`;
2. two-sided `ε^{-2 - 2/n}` exterior concentration
   `c_ext(n, r₀) / (M_star ε^{2 + 2/n}) < e^{φ(q)} < C_sup(n, d₀) / (m ε^{2 + 2/n})`; and
3. the **exact two-sided `(2 / n) log ε` anisotropy law**
   `|(φ(p_i) - φ(q)) - (2 / n) log ε| < log(M_star / m) + C_aniso(n, d₀, r₀)`,
   upgrading An–Han Theorem 1.6 / Theorem 7.4 from a small-amplitude one-sided `(1 / (2 n)) log ε`
   bound to the exact two-sided `(2 / n) log ε` law at arbitrary amplitude. -/
theorem two_sided_multi_valley_mots_anisotropy
    {n : ℕ} (hn : 0 < n) (p : Fin n → UnitSphere2)
    {d₀ r₀ ε m M_star : ℝ} {M₀ φ : UnitSphere2 → ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hr₀_pos : 0 < r₀) (hr₀_pi : r₀ ≤ Real.pi)
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3)
    (hε_sep : ε ≤ Real.sin (d₀ / 2)) (hε_ext : ε ≤ Real.sin (r₀ / 2))
    (hm_pos : 0 < m) (hmM : m ≤ M_star)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_upper : ∀ ω, M₀ ω ≤ M_star)
    (hM_cap : ∀ i ω, inGeodesicCap (p i) (ε / 2) ω → m ≤ M₀ ω)
    (hM_supp : ∀ ω, (∀ i, ¬ inClosedGeodesicCap (p i) ε ω) → M₀ ω = 0)
    (hφ_c2 : IsC2OnSphere φ)
    (hφ_mots : ∀ ω, sphereLaplacian φ ω + 1 = (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) :
    ∀ (i : Fin n) (q : UnitSphere2), (∀ j, ¬ inGeodesicCap (p j) r₀ q) →
      (multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) < Real.exp (φ (p i)) ∧
        Real.exp (φ (p i)) < multiCapSupValleyConst n d₀ / (m * ε ^ 2)) ∧
      (multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ))) < Real.exp (φ q) ∧
        Real.exp (φ q) < multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) ∧
      ((2 / (n : ℝ)) * Real.log ε - Real.log (M_star / m) -
          multiValleyLogAnisotropyConst n d₀ r₀ < φ (p i) - φ q ∧
        φ (p i) - φ q <
          (2 / (n : ℝ)) * Real.log ε + Real.log (M_star / m) +
            multiValleyLogAnisotropyConst n d₀ r₀) := by
  have hM_pos : 0 < M_star := lt_of_lt_of_le hm_pos hmM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsin_d : 0 < Real.sin (d₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_r : 0 < Real.sin (r₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases sharp_multi_cap_supersolution_bound hn p hd₀_pos hd₀_pi hsep
      hε0 hε_pi hε_sep hm_pos hM_nonneg hM_cap with
    ⟨Φ_sup, hsup_c2, hsup_pde, hsup_glob, hsup_val⟩
  rcases sharp_multi_cap_subsolution_bound hn p hd₀_pos hd₀_pi hsep hr₀_pos hr₀_pi
      hε0 hε_pi hε_sep hε_ext hM_pos hM_upper hM_supp with
    ⟨Φ_sub, hsub_c2, hsub_pde, hsub_ext, hsub_val⟩
  have hlt_sup : ∀ ω, φ ω < Φ_sup ω :=
    liouville_lt_sup_of_strict hφ_c2 hsup_c2 hM_nonneg
      (fun ω => le_of_eq (hφ_mots ω).symm) hsup_pde
  have hgt_sub : ∀ ω, Φ_sub ω < φ ω :=
    liouville_sub_lt_of_strict hsub_c2 hφ_c2 hM_nonneg
      hsub_pde (fun ω => le_of_eq (hφ_mots ω))
  have hC_sup_val_pos : 0 < multiCapSupValleyConst n d₀ := by
    unfold multiCapSupValleyConst; positivity
  have hC_sup_glob_pos : 0 < multiCapSupGlobalConst n d₀ := by
    unfold multiCapSupGlobalConst; positivity
  have hc_sub_val_pos : 0 < multiCapSubValleyConst n d₀ := by
    unfold multiCapSubValleyConst; positivity
  have hc_sub_ext_pos : 0 < multiCapSubExteriorConst n r₀ := by
    unfold multiCapSubExteriorConst; positivity
  intro i q hq
  have hval_lo : multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) < Real.exp (φ (p i)) :=
    lt_of_le_of_lt (hsub_val i) (Real.exp_lt_exp.mpr (hgt_sub (p i)))
  have hval_hi : Real.exp (φ (p i)) < multiCapSupValleyConst n d₀ / (m * ε ^ 2) :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (hlt_sup (p i))) (hsup_val i)
  have hext_lo :
      multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ))) < Real.exp (φ q) :=
    lt_of_le_of_lt (hsub_ext q hq) (Real.exp_lt_exp.mpr (hgt_sub q))
  have hext_hi :
      Real.exp (φ q) < multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ))) :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (hlt_sup q)) (hsup_glob q)
  refine ⟨⟨hval_lo, hval_hi⟩, ⟨hext_lo, hext_hi⟩, ?_, ?_⟩
  · have hratio_lo :
        (multiCapSubValleyConst n d₀ / multiCapSupGlobalConst n d₀) *
          (m / M_star) * ε ^ (2 / (n : ℝ)) <
          Real.exp (φ (p i) - φ q) := by
      rw [Real.exp_sub]
      have hdiv_lt :
          (multiCapSubValleyConst n d₀ / (M_star * ε ^ 2)) /
            (multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) <
            Real.exp (φ (p i)) / Real.exp (φ q) := by
        have h1 : multiCapSubValleyConst n d₀ / (M_star * ε ^ 2) /
            (multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) <
            Real.exp (φ (p i)) /
              (multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) :=
          div_lt_div_of_pos_right hval_lo (by positivity)
        have h2 : Real.exp (φ (p i)) /
            (multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) <
            Real.exp (φ (p i)) / Real.exp (φ q) :=
          div_lt_div_of_pos_left (Real.exp_pos _) (Real.exp_pos _) hext_hi
        exact lt_trans h1 h2
      have hsimp :
          (multiCapSubValleyConst n d₀ / (M_star * ε ^ 2)) /
            (multiCapSupGlobalConst n d₀ / (m * ε ^ (2 + 2 / (n : ℝ)))) =
            (multiCapSubValleyConst n d₀ / multiCapSupGlobalConst n d₀) *
              (m / M_star) * ε ^ (2 / (n : ℝ)) := by
        have heps : ε ^ (2 + 2 / (n : ℝ)) = ε ^ 2 * ε ^ (2 / (n : ℝ)) := by
          rw [Real.rpow_add hε0, Real.rpow_two]
        rw [heps]
        field_simp [ne_of_gt hM_pos, ne_of_gt hm_pos, ne_of_gt hε0,
          ne_of_gt hC_sup_glob_pos,
          ne_of_gt (Real.rpow_pos_of_pos hε0 (2 / (n : ℝ)))]
      rwa [hsimp] at hdiv_lt
    have hlog_lt := Real.log_lt_log (by positivity) hratio_lo
    rw [Real.log_exp] at hlog_lt
    have hlog_lhs :
        Real.log ((multiCapSubValleyConst n d₀ / multiCapSupGlobalConst n d₀) *
          (m / M_star) * ε ^ (2 / (n : ℝ))) =
          -Real.log (multiCapSupGlobalConst n d₀ / multiCapSubValleyConst n d₀) -
            Real.log (M_star / m) + (2 / (n : ℝ)) * Real.log ε := by
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hε0 _)),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hε0,
        Real.log_div (ne_of_gt hc_sub_val_pos) (ne_of_gt hC_sup_glob_pos),
        Real.log_div (ne_of_gt hC_sup_glob_pos) (ne_of_gt hc_sub_val_pos),
        Real.log_div (ne_of_gt hm_pos) (ne_of_gt hM_pos),
        Real.log_div (ne_of_gt hM_pos) (ne_of_gt hm_pos)]
      ring
    rw [hlog_lhs] at hlog_lt
    have hconst_le :
        Real.log (multiCapSupGlobalConst n d₀ / multiCapSubValleyConst n d₀) ≤
          multiValleyLogAnisotropyConst n d₀ r₀ :=
      le_trans (le_abs_self _) (le_max_right _ _)
    linarith
  · have hratio_hi :
        Real.exp (φ (p i) - φ q) <
          (multiCapSupValleyConst n d₀ / multiCapSubExteriorConst n r₀) *
            (M_star / m) * ε ^ (2 / (n : ℝ)) := by
      rw [Real.exp_sub]
      have hdiv_lt :
          Real.exp (φ (p i)) / Real.exp (φ q) <
            (multiCapSupValleyConst n d₀ / (m * ε ^ 2)) /
              (multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ)))) := by
        have h1 : Real.exp (φ (p i)) / Real.exp (φ q) <
            (multiCapSupValleyConst n d₀ / (m * ε ^ 2)) / Real.exp (φ q) :=
          div_lt_div_of_pos_right hval_hi (Real.exp_pos _)
        have h2 : (multiCapSupValleyConst n d₀ / (m * ε ^ 2)) / Real.exp (φ q) <
            (multiCapSupValleyConst n d₀ / (m * ε ^ 2)) /
              (multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ)))) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hext_lo
        exact lt_trans h1 h2
      have hsimp :
          (multiCapSupValleyConst n d₀ / (m * ε ^ 2)) /
            (multiCapSubExteriorConst n r₀ / (M_star * ε ^ (2 + 2 / (n : ℝ)))) =
            (multiCapSupValleyConst n d₀ / multiCapSubExteriorConst n r₀) *
              (M_star / m) * ε ^ (2 / (n : ℝ)) := by
        have heps : ε ^ (2 + 2 / (n : ℝ)) = ε ^ 2 * ε ^ (2 / (n : ℝ)) := by
          rw [Real.rpow_add hε0, Real.rpow_two]
        rw [heps]
        field_simp [ne_of_gt hM_pos, ne_of_gt hm_pos, ne_of_gt hε0,
          ne_of_gt hc_sub_ext_pos,
          ne_of_gt (Real.rpow_pos_of_pos hε0 (2 / (n : ℝ)))]
      rwa [hsimp] at hdiv_lt
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) hratio_hi
    rw [Real.log_exp] at hlog_lt
    have hlog_rhs :
        Real.log ((multiCapSupValleyConst n d₀ / multiCapSubExteriorConst n r₀) *
          (M_star / m) * ε ^ (2 / (n : ℝ))) =
          Real.log (multiCapSupValleyConst n d₀ / multiCapSubExteriorConst n r₀) +
            Real.log (M_star / m) + (2 / (n : ℝ)) * Real.log ε := by
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hε0 _)),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hε0]
    rw [hlog_rhs] at hlog_lt
    have hconst_le :
        Real.log (multiCapSupValleyConst n d₀ / multiCapSubExteriorConst n r₀) ≤
          multiValleyLogAnisotropyConst n d₀ r₀ :=
      le_trans (le_abs_self _) (le_max_left _ _)
    linarith

/-- Incoming-null-cone KLR radius formulation of **Headline Theorem 3**: for any positive radius
profile `R ∈ C²(S²)` solving the KLR marginally outer trapped surface equation
`klrRadiusOp R ω = (1/2) r_cone M₀(ω)` (`r_cone > 0`), the exterior-to-valley horizon radius ratio
`R(q) / R(p_i)` obeys the exact two-sided `ε^{2 / n}` scaling law. -/
theorem two_sided_multi_valley_klr_radius_anisotropy
    {n : ℕ} (hn : 0 < n) (p : Fin n → UnitSphere2)
    {d₀ r₀ ε m M_star r_cone : ℝ} {M₀ R : UnitSphere2 → ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hr₀_pos : 0 < r₀) (hr₀_pi : r₀ ≤ Real.pi)
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3)
    (hε_sep : ε ≤ Real.sin (d₀ / 2)) (hε_ext : ε ≤ Real.sin (r₀ / 2))
    (hm_pos : 0 < m) (hmM : m ≤ M_star) (hr_cone : 0 < r_cone)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_upper : ∀ ω, M₀ ω ≤ M_star)
    (hM_cap : ∀ i ω, inGeodesicCap (p i) (ε / 2) ω → m ≤ M₀ ω)
    (hM_supp : ∀ ω, (∀ i, ¬ inClosedGeodesicCap (p i) ε ω) → M₀ ω = 0)
    (hR_c2 : IsC2OnSphere R) (hR_pos : ∀ ω, 0 < R ω)
    (hR_mots : ∀ ω, klrRadiusOp R ω = (1 / 2 : ℝ) * r_cone * M₀ ω) :
    ∀ (i : Fin n) (q : UnitSphere2), (∀ j, ¬ inGeodesicCap (p j) r₀ q) →
      (2 / (n : ℝ)) * Real.log ε - Real.log (M_star / m) -
          multiValleyLogAnisotropyConst n d₀ r₀ < Real.log (R q / R (p i)) ∧
        Real.log (R q / R (p i)) <
          (2 / (n : ℝ)) * Real.log ε + Real.log (M_star / m) +
            multiValleyLogAnisotropyConst n d₀ r₀ := by
  let φ : UnitSphere2 → ℝ := fun ω => -Real.log (R ω / r_cone)
  have hφ_c2 : IsC2OnSphere φ := isC2OnSphere_phiOfRadius hr_cone hR_c2 hR_pos
  have hR_eq : (fun q => r_cone * Real.exp (-φ q)) = R := by
    funext q
    change r_cone * Real.exp (-(-Real.log (R q / r_cone))) = R q
    rw [neg_neg, Real.exp_log (div_pos (hR_pos q) hr_cone)]
    field_simp [ne_of_gt hr_cone]
  have hφ_mots : ∀ ω, sphereLaplacian φ ω + 1 = (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω) := by
    intro ω
    have hklr := klrRadiusOp_radiusOfPhi r_cone (ne_of_gt hr_cone) hφ_c2 ω
    have hRω : r_cone * Real.exp (-φ ω) = R ω := congrFun hR_eq ω
    rw [hR_eq, hRω] at hklr
    have hexp_φ : Real.exp (φ ω) = r_cone / R ω := by
      change Real.exp (-Real.log (R ω / r_cone)) = _
      rw [Real.exp_neg, Real.exp_log (div_pos (hR_pos ω) hr_cone), inv_div]
    rw [hexp_φ]
    have hR_ne : R ω ≠ 0 := ne_of_gt (hR_pos ω)
    have hid : R ω * (sphereLaplacian φ ω + 1) = (1 / 2 : ℝ) * r_cone * M₀ ω := by
      rw [← hklr, hR_mots ω]
    have hdiv : (R ω * (sphereLaplacian φ ω + 1)) / R ω =
        ((1 / 2 : ℝ) * r_cone * M₀ ω) / R ω :=
      congrArg (fun x => x / R ω) hid
    rw [mul_div_cancel_left₀ _ hR_ne] at hdiv
    rw [hdiv]
    field_simp [hR_ne]
  intro i q hq
  have hmots := (two_sided_multi_valley_mots_anisotropy hn p hd₀_pos hd₀_pi hsep hr₀_pos hr₀_pi
    hε0 hε_pi hε_sep hε_ext hm_pos hmM hM_nonneg hM_upper hM_cap hM_supp hφ_c2 hφ_mots i q hq).2.2
  have hdiff_eq : φ (p i) - φ q = Real.log (R q / R (p i)) := by
    change -Real.log (R (p i) / r_cone) - (-Real.log (R q / r_cone)) = _
    rw [Real.log_div (ne_of_gt (hR_pos (p i))) (ne_of_gt hr_cone),
      Real.log_div (ne_of_gt (hR_pos q)) (ne_of_gt hr_cone),
      Real.log_div (ne_of_gt (hR_pos q)) (ne_of_gt (hR_pos (p i)))]
    ring
  rwa [hdiff_eq] at hmots

/-! ## Smooth `C²(S²)` Satisfiability Witness for Multi-Valley Shear Profiles -/

/-- Globally `C²(ℝ)` quintic Hermite step function equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
noncomputable def quinticStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if t ≤ 1 then (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) else 0

noncomputable def quinticStepDeriv1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -30 * t ^ 2 * (1 - t) ^ 2 else 0

noncomputable def quinticStepDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -60 * t * (1 - 3 * t + 2 * t ^ 2) else 0

lemma quinticStep_bounds (t : ℝ) : 0 ≤ quinticStep t ∧ quinticStep t ≤ 1 := by
  unfold quinticStep
  by_cases h0 : t ≤ 0
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases h1 : t ≤ 1
    · simp only [h1, ite_true]
      have ht_pos : 0 < t := not_le.mp h0
      constructor
      · have : 0 ≤ 1 - t := by linarith
        have : 0 ≤ 1 + 3 * t + 6 * t ^ 2 := by positivity
        positivity
      · have hid : 1 - (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) =
            t ^ 3 * (6 * (t - 5 / 4) ^ 2 + 5 / 8) := by ring
        have hpos : 0 ≤ t ^ 3 * (6 * (t - 5 / 4) ^ 2 + 5 / 8) := by positivity
        linarith
    · simp [h1]

lemma hasDerivAt_quinticStep (t : ℝ) : HasDerivAt quinticStep (quinticStepDeriv1 t) t := by
  have hpoly : ∀ s : ℝ, HasDerivAt (fun u => (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2))
      (-30 * s ^ 2 * (1 - s) ^ 2) s := by
    intro s
    have heq : (fun u : ℝ => (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2)) =
        fun u => 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5 := by
      funext u; ring
    rw [heq]
    have hd1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
    have hd2 : HasDerivAt (fun u : ℝ => 10 * u ^ 3) (10 * (3 * s ^ (3 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 3).const_mul 10
    have hd3 : HasDerivAt (fun u : ℝ => 15 * u ^ 4) (15 * (4 * s ^ (4 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 4).const_mul 15
    have hd4 : HasDerivAt (fun u : ℝ => 6 * u ^ 5) (6 * (5 * s ^ (5 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 5).const_mul 6
    exact (((hd1.sub hd2).add hd3).sub hd4).congr_deriv (by ring)
  have hinner : ∀ s : ℝ, HasDerivAt
      (fun u => if u ≤ 1 then (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) else 0)
      (if s ≤ 1 then -30 * s ^ 2 * (1 - s) ^ 2 else 0) s := fun s =>
    hasDerivAt_if_le_glue
      (fun u : ℝ => (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2))
      (fun _ : ℝ => (0 : ℝ))
      (fun u : ℝ => -30 * u ^ 2 * (1 - u) ^ 2)
      (fun _ : ℝ => (0 : ℝ))
      (by norm_num) (by norm_num)
      (fun _ => hpoly s) (fun _ => hasDerivAt_const s 0)
  exact hasDerivAt_if_le_glue
    (fun _ : ℝ => (1 : ℝ))
    (fun u : ℝ => if u ≤ 1 then (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) else 0)
    (fun _ : ℝ => (0 : ℝ))
    (fun u : ℝ => if u ≤ 1 then -30 * u ^ 2 * (1 - u) ^ 2 else 0)
    (by norm_num) (by norm_num)
    (fun _ => hasDerivAt_const t 1) (fun _ => hinner t)

lemma hasDerivAt_quinticStepDeriv1 (t : ℝ) :
    HasDerivAt quinticStepDeriv1 (quinticStepDeriv2 t) t := by
  have hpoly : ∀ s : ℝ, HasDerivAt (fun u => -30 * u ^ 2 * (1 - u) ^ 2)
      (-60 * s * (1 - 3 * s + 2 * s ^ 2)) s := by
    intro s
    have heq : (fun u : ℝ => -30 * u ^ 2 * (1 - u) ^ 2) =
        fun u => -30 * u ^ 2 + 60 * u ^ 3 - 30 * u ^ 4 := by
      funext u; ring
    rw [heq]
    have hd1 : HasDerivAt (fun u : ℝ => -30 * u ^ 2) (-30 * (2 * s ^ (2 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 2).const_mul (-30)
    have hd2 : HasDerivAt (fun u : ℝ => 60 * u ^ 3) (60 * (3 * s ^ (3 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 3).const_mul 60
    have hd3 : HasDerivAt (fun u : ℝ => 30 * u ^ 4) (30 * (4 * s ^ (4 - 1) * 1)) s :=
      ((hasDerivAt_id s).pow 4).const_mul 30
    exact ((hd1.add hd2).sub hd3).congr_deriv (by ring)
  have hinner : ∀ s : ℝ, HasDerivAt
      (fun u => if u ≤ 1 then -30 * u ^ 2 * (1 - u) ^ 2 else 0)
      (if s ≤ 1 then -60 * s * (1 - 3 * s + 2 * s ^ 2) else 0) s := fun s =>
    hasDerivAt_if_le_glue
      (fun u : ℝ => -30 * u ^ 2 * (1 - u) ^ 2)
      (fun _ : ℝ => (0 : ℝ))
      (fun u : ℝ => -60 * u * (1 - 3 * u + 2 * u ^ 2))
      (fun _ : ℝ => (0 : ℝ))
      (by norm_num) (by norm_num)
      (fun _ => hpoly s) (fun _ => hasDerivAt_const s 0)
  exact hasDerivAt_if_le_glue
    (fun _ : ℝ => (0 : ℝ))
    (fun u : ℝ => if u ≤ 1 then -30 * u ^ 2 * (1 - u) ^ 2 else 0)
    (fun _ : ℝ => (0 : ℝ))
    (fun u : ℝ => if u ≤ 1 then -60 * u * (1 - 3 * u + 2 * u ^ 2) else 0)
    (by norm_num) (by norm_num)
    (fun _ => hasDerivAt_const t 0) (fun _ => hinner t)

lemma continuous_quinticStepDeriv2 : Continuous quinticStepDeriv2 := by
  rw [continuous_iff_continuousAt]
  intro t
  have hpoly : Continuous (fun u : ℝ => -60 * u * (1 - 3 * u + 2 * u ^ 2)) := by
    fun_prop
  have hinner : ∀ s : ℝ, ContinuousAt
      (fun u => if u ≤ 1 then -60 * u * (1 - 3 * u + 2 * u ^ 2) else 0) s := fun s =>
    continuousAt_if_le_glue (by norm_num)
      (fun _ => hpoly.continuousAt) (fun _ => continuousAt_const)
  exact continuousAt_if_le_glue (by norm_num)
    (fun _ => continuousAt_const) (fun _ => hinner t)

open scoped ContDiff in
lemma contDiff_quinticStep : ContDiff ℝ 2 quinticStep := by
  have hd1 : Differentiable ℝ quinticStep := fun t => (hasDerivAt_quinticStep t).differentiableAt
  have hderiv1 : deriv quinticStep = quinticStepDeriv1 :=
    funext fun t => (hasDerivAt_quinticStep t).deriv
  have hd2 : Differentiable ℝ quinticStepDeriv1 :=
    fun t => (hasDerivAt_quinticStepDeriv1 t).differentiableAt
  have hderiv2 : deriv quinticStepDeriv1 = quinticStepDeriv2 :=
    funext fun t => (hasDerivAt_quinticStepDeriv1 t).deriv
  have hc1 : ContDiff ℝ 1 quinticStepDeriv1 := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hd2, by simp, hderiv2 ▸ contDiff_zero.mpr continuous_quinticStepDeriv2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd1, by simp, hderiv1 ▸ hc1⟩

/-- Non-vacuity / satisfiability witness: for any `n ≥ 1`, pairwise `d₀`-separated poles
`p : Fin n → S²`, `ε ∈ (0, min(π/3, sin(d₀/2))]`, and `0 < m ≤ M_star`, there exists an explicit
globally smooth `C²(S²)` profile `M₀` satisfying all hypotheses of **Headline Theorems 2a, 2b,
and 3** simultaneously. -/
theorem multi_valley_profile_satisfiable
    {n : ℕ} (p : Fin n → UnitSphere2) {d₀ ε m M_star : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_pi : d₀ ≤ Real.pi)
    (hsep : ∀ i j, i ≠ j → d₀ ≤ sphereDist (p i) (p j))
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 3) (hε_sep : ε ≤ Real.sin (d₀ / 2))
    (hm_pos : 0 < m) (hmM : m ≤ M_star) :
    ∃ M₀ : UnitSphere2 → ℝ,
      IsC2OnSphere M₀ ∧
      (∀ ω, 0 ≤ M₀ ω) ∧
      (∀ ω, M₀ ω ≤ M_star) ∧
      (∀ i ω, inGeodesicCap (p i) (ε / 2) ω → m ≤ M₀ ω) ∧
      (∀ ω, (∀ i, ¬ inClosedGeodesicCap (p i) ε ω) → M₀ ω = 0) := by
  let u₁ : ℝ := 2 * Real.sin (ε / 4) ^ 2
  let u₂ : ℝ := 2 * Real.sin (ε / 2) ^ 2
  have hsin_e4 : 0 < Real.sin (ε / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu_lt : u₁ < u₂ := by
    have hcos : Real.cos ε < Real.cos (ε / 2) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h1 := one_sub_cos_eq_two_sin_half_sq (ε / 2)
    have h2 := one_sub_cos_eq_two_sin_half_sq ε
    rw [show ε / 2 / 2 = ε / 4 by ring] at h1
    change 2 * Real.sin (ε / 4) ^ 2 < 2 * Real.sin (ε / 2) ^ 2
    linarith
  have hu₂_lt_sep : u₂ < (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2 := by
    have hsin_e2 : 0 < Real.sin (ε / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs : Real.sin (ε / 2) < ε / 2 := Real.sin_lt (by linarith)
    have hs2 : Real.sin (ε / 2) < Real.sin (d₀ / 2) / 2 := lt_of_lt_of_le hs (by linarith)
    have hsq : Real.sin (ε / 2) ^ 2 < (Real.sin (d₀ / 2) / 2) ^ 2 :=
      pow_lt_pow_left₀ hs2 (le_of_lt hsin_e2) (by norm_num)
    change 2 * Real.sin (ε / 2) ^ 2 < (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2
    linarith
  let bump : ℝ → ℝ := fun u => m * quinticStep ((u - u₁) / (u₂ - u₁))
  have hbump_c2 : ContDiffOn ℝ 2 bump (Set.Ioo (-1 / 2 : ℝ) (5 / 2)) := by
    have haff : ContDiff ℝ 2 (fun u : ℝ => (u - u₁) / (u₂ - u₁)) :=
      (contDiff_id.sub contDiff_const).div_const (u₂ - u₁)
    exact (contDiff_const.mul (contDiff_quinticStep.comp haff)).contDiffOn
  let M₀ : UnitSphere2 → ℝ := fun ω => ∑ i : Fin n, polarProfile (p i) bump ω
  refine ⟨M₀,
    isC2OnSphere_finset_sum Finset.univ (fun i => polarProfile (p i) bump)
      (fun i _ => isC2OnSphere_polarProfile (p i) hbump_c2),
    ?_, ?_, ?_, ?_⟩
  · intro ω
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt hm_pos) (quinticStep_bounds _).1
  · intro ω
    by_cases hex : ∃ i : Fin n, 1 - dot3 (p i).1 ω.1 < u₂
    · rcases hex with ⟨i₀, hi₀⟩
      have hother_zero : ∀ j ∈ Finset.univ.erase i₀, polarProfile (p j) bump ω = 0 := by
        intro j hj
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hge : (1 / 2 : ℝ) * Real.sin (d₀ / 2) ^ 2 ≤ 1 - dot3 (p j).1 ω.1 :=
          sep_height_lower_bound hd₀_pos hd₀_pi (hsep i₀ j (Ne.symm hne)) (le_of_lt (lt_trans hi₀ hu₂_lt_sep))
        have hgt1 : 1 < ((1 - dot3 (p j).1 ω.1) - u₁) / (u₂ - u₁) := by
          rw [one_lt_div (by linarith)]
          linarith
        change m * quinticStep (((1 - dot3 (p j).1 ω.1) - u₁) / (u₂ - u₁)) = 0
        unfold quinticStep
        have hnot0 : ¬ ((1 - dot3 (p j).1 ω.1) - u₁) / (u₂ - u₁) ≤ 0 := by linarith
        have hnot1 : ¬ ((1 - dot3 (p j).1 ω.1) - u₁) / (u₂ - u₁) ≤ 1 := by linarith
        simp [hnot0, hnot1]
      change ∑ i : Fin n, polarProfile (p i) bump ω ≤ M_star
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        Finset.sum_congr rfl hother_zero, Finset.sum_const_zero, add_zero]
      have hle_m : polarProfile (p i₀) bump ω ≤ m := by
        change m * quinticStep _ ≤ m
        calc m * quinticStep _ ≤ m * 1 :=
              mul_le_mul_of_nonneg_left (quinticStep_bounds _).2 (le_of_lt hm_pos)
          _ = m := mul_one m
      exact le_trans hle_m hmM
    · simp only [not_exists, not_lt] at hex
      have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), polarProfile (p i) bump ω = 0 := by
        intro i _
        have hge : u₂ ≤ 1 - dot3 (p i).1 ω.1 := hex i
        have hge1 : 1 ≤ ((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁) := by
          rw [one_le_div (by linarith)]; linarith
        change m * quinticStep (((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁)) = 0
        unfold quinticStep
        have hnot0 : ¬ ((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁) ≤ 0 := by linarith
        rcases eq_or_lt_of_le hge1 with heq1 | hgt1
        · simp [← heq1]
        · have hnot1 : ¬ ((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁) ≤ 1 := not_le.mpr hgt1
          simp [hnot0, hnot1]
      change ∑ i : Fin n, polarProfile (p i) bump ω ≤ M_star
      rw [Finset.sum_congr rfl hall_zero, Finset.sum_const_zero]
      linarith
  · intro i₀ ω hcap
    have hlt_u1 : 1 - dot3 (p i₀).1 ω.1 < u₁ := by
      have h1 := (inGeodesicCap_iff_height_lt (by linarith) (by linarith [Real.pi_pos])).mp hcap
      rwa [one_sub_cos_eq_two_sin_half_sq, show ε / 2 / 2 = ε / 4 by ring] at h1
    have hle0 : ((1 - dot3 (p i₀).1 ω.1) - u₁) / (u₂ - u₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hterm_eq : polarProfile (p i₀) bump ω = m := by
      change m * quinticStep (((1 - dot3 (p i₀).1 ω.1) - u₁) / (u₂ - u₁)) = m
      unfold quinticStep
      simp [hle0]
    have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, polarProfile (p j) bump ω :=
      Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt hm_pos) (quinticStep_bounds _).1
    change m ≤ ∑ i : Fin n, polarProfile (p i) bump ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hterm_eq]
    linarith
  · intro ω hout
    have hall_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), polarProfile (p i) bump ω = 0 := by
      intro i _
      have hnot := hout i
      rw [inClosedGeodesicCap_iff_height_le (le_of_lt hε0) (by linarith [Real.pi_pos]),
        not_le, one_sub_cos_eq_two_sin_half_sq] at hnot
      have hgt1 : 1 < ((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁) := by
        rw [one_lt_div (by linarith)]; linarith
      change m * quinticStep (((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁)) = 0
      unfold quinticStep
      have hnot0 : ¬ ((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁) ≤ 0 := by linarith
      have hnot1 : ¬ ((1 - dot3 (p i).1 ω.1) - u₁) / (u₂ - u₁) ≤ 1 := not_le.mpr hgt1
      simp [hnot0, hnot1]
    change ∑ i : Fin n, polarProfile (p i) bump ω = 0
    rw [Finset.sum_congr rfl hall_zero, Finset.sum_const_zero]

end TruthMines.AnisotropicTrappedSurfaces
