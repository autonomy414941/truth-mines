module

public import TruthMines.AnisotropicTrappedSurfaces.CapBarrierProfile

/-!
# Sharp Critical `ε⁴` Scaling and Optimal Constant `3` for Single-Cap Trapped Surfaces

Klainerman, Luk & Rodnianski (`Invent. Math.` 198 (2014), 1–26, Theorem 5 & Proposition 4)
established anisotropic trapped-surface formation along an incoming vacuum null cone when the
integrated shear energy `M₀(ω)` satisfies `M₀ ≥ M_star > 0` on a geodesic cap `B_p(ε)` of radius `ε`,
obtaining `max_{S²} e^φ ≤ C / (M_star ε⁵)` (`r_* ≳ M_star ε⁵`). An & Han (`arXiv:2010.12524`,
Lemma 3.7) and An (`Ann. of Math.` 201 (2025), 775–908, §9 eq. (9.12)) improved the exponent to
`ε^{4.2+}` / `ε^{4 + δ}` (`δ > 0`) with a constant diverging as `δ ↓ 0`.

This module proves **Headline Theorem 1**: for every `p ∈ S²`, `ε ∈ (0, π/2]`, `M_star > 0`, `η > 0`,
and `M₀ : S² → ℝ` with `M₀ ≥ 0` on `S²` and `M₀ ≥ M_star` on `B_p(ε)`, there exists a smooth
`φ ∈ C²(S²)` solving `Δ_{S²} φ + 1 < (1/2) M₀(ω) e^{φ(ω)}` everywhere on `S²` (equivalently
`R = r₀ e^{-φ} ∈ C²(S²)` solving `klrRadiusOp R < (1/2) M₀`) such that
`∀ ω ∈ S², e^{φ(ω)} ≤ e^{φ(-p)} ≤ (3 + η) / (M_star sin⁴(ε/2) cos²(ε/2))`.
Combined with our universal non-axisymmetric Pohozaev lower bound
`e^{φ(-p)} > 3 cos²(ε/2) / (M_star sin⁴(ε/2))` in `SymmetrizationAndFiniteSlabObstruction.lean`,
both the critical exponent `ε⁴` (zero `+ δ` loss) and the leading constant `3` (asymptotic `48`)
are sharp to `1 + o(1)`.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

lemma sin_half_pos_of_mem_hemisphere {ε : ℝ} (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) :
    0 < Real.sin (ε / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma cos_half_pos_of_mem_hemisphere {ε : ℝ} (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) :
    0 < Real.cos (ε / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma two_sin_half_sq_le_one {ε : ℝ} (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) :
    2 * Real.sin (ε / 2) ^ 2 ≤ 1 := by
  rw [← one_sub_cos_eq_two_sin_half_sq]
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε_pi⟩
  linarith

/-- Parametric single-cap `C²(S²)` supersolution verification for arbitrary `(σ, u_in, u_out)` with
`1 < σ` and `u_out = 2 sin²(ε/2) ≤ 1`. Keeping `(σ, u_in, u_out)` abstract avoids unfolding nested
logarithmic parameter definitions during algebraic steps. -/
lemma single_cap_supersolution_of_params
    (p : UnitSphere2) {ε M_star σ u_in u_out : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) (hM_pos : 0 < M_star)
    (hσ1 : 1 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out1 : u_out ≤ 1)
    (hu_out_eq : u_out = 2 * Real.sin (ε / 2) ^ 2)
    (hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_cap : ∀ ω, inGeodesicCap p ε ω → M_star ≤ M₀ ω) :
    ∃ φ : UnitSphere2 → ℝ,
      IsC2OnSphere φ ∧
      (∀ ω, sphereLaplacian φ ω + 1 < (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) ∧
      (∀ ω, Real.exp (φ ω) ≤ Real.exp (φ (antipode2 p))) ∧
      Real.exp (φ (antipode2 p)) =
        (16 * capLambda σ u_in u_out / (M_star * (capRootW σ u_in u_out) ^ 2)) *
          Real.exp (capRampAntideriv σ u_in u_out u_out) * (2 / u_out) ^ σ := by
  have hσ : 0 < σ := by linarith
  have hu_out_lt2 : u_out < 2 := by linarith
  have hu_out_pos : 0 < u_out := lt_trans hu_in hu_lt
  have h2uin_pos : 0 < 2 - u_in := by linarith
  have hrpow_pos : 0 < (2 - u_in) ^ (σ + 2) := Real.rpow_pos_of_pos h2uin_pos (σ + 2)
  have hw_pos : 0 < capRootW σ u_in u_out := capRootW_pos hσ hu_in hu_lt hu_out_lt2
  have hlam_pos : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out_lt2
  have hec_pos : 0 < 16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2)) := by
    positivity
  let c : ℝ := Real.log (16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2)))
  let φ : UnitSphere2 → ℝ := fun ω => c + polarProfile p (capBarrierProfile σ u_in u_out) ω
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · exact isC2OnSphere_add (isC2OnSphere_const c)
      (isC2OnSphere_capBarrier p hσ hu_in hu_lt hu_out_lt2)
  · intro ω
    change sphereLaplacian (fun q => c + polarProfile p (capBarrierProfile σ u_in u_out) q) ω + 1 <
      (1 / 2 : ℝ) * M₀ ω * Real.exp (c + polarProfile p (capBarrierProfile σ u_in u_out) ω)
    rw [sphereLaplacian_add (isC2OnSphere_const c)
      (isC2OnSphere_capBarrier p hσ hu_in hu_lt hu_out_lt2) ω,
      sphereLaplacian_const, zero_add,
      sphereLaplacian_capBarrier p hσ hu_in hu_lt hu_out_lt2 ω]
    have hexp_c : Real.exp (c + polarProfile p (capBarrierProfile σ u_in u_out) ω) =
        (16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2))) *
          Real.exp (capBarrierProfile σ u_in u_out (1 - dot3 p.1 ω.1)) := by
      rw [Real.exp_add, Real.exp_log hec_pos]; rfl
    rw [hexp_c]
    generalize hu_def : 1 - dot3 p.1 ω.1 = u
    by_cases hlt_out : u < u_out
    · have hcap : inGeodesicCap p ε ω := by
        rw [inGeodesicCap_iff_height_lt (le_of_lt hε0) (by linarith [Real.pi_pos]),
          one_sub_cos_eq_two_sin_half_sq, hu_def, ← hu_out_eq]
        exact hlt_out
      have hM_ge : M_star ≤ M₀ ω := hM_cap ω hcap
      have hexp_pos : 0 < (16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2))) *
          Real.exp (capBarrierProfile σ u_in u_out u) :=
        mul_pos hec_pos (Real.exp_pos _)
      have hM_mul : (1 / 2 : ℝ) * M_star *
          ((16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2))) *
            Real.exp (capBarrierProfile σ u_in u_out u)) ≤
          (1 / 2 : ℝ) * M₀ ω *
            ((16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2))) *
              Real.exp (capBarrierProfile σ u_in u_out u)) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hexp_pos)
      have hcancel : (1 / 2 : ℝ) * M_star *
          ((16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2))) *
            Real.exp (capBarrierProfile σ u_in u_out u)) =
          (8 * capLambda σ u_in u_out / (2 - u_in) ^ (σ + 2)) *
            Real.exp (capBarrierProfile σ u_in u_out u) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hrpow_pos]; ring
      suffices hstrict :
          (if u ≤ u_in then
            8 * capLambda σ u_in u_out / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 - σ
          else if u ≤ u_out then
            (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) +
              (-σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ)) *
                (u - u_in) / (u_out - u_in)
          else -σ) + 1 <
          (8 * capLambda σ u_in u_out / (2 - u_in) ^ (σ + 2)) *
            Real.exp (capBarrierProfile σ u_in u_out u) by linarith
      by_cases hle_in : u ≤ u_in
      · simp only [hle_in, ite_true]
        rw [exp_capBarrierProfile_of_le hσ hu_in hu_lt hu_out_lt2 hle_in]
        have h2u_ge : 2 - u_in ≤ 2 - u := by linarith
        have hrpow_le : (2 - u_in) ^ (σ + 2) ≤ (2 - u) ^ (σ + 2) :=
          Real.rpow_le_rpow (le_of_lt h2uin_pos) h2u_ge (by positivity)
        have hratio_ge1 : 1 ≤ (2 - u) ^ (σ + 2) / (2 - u_in) ^ (σ + 2) :=
          (one_le_div hrpow_pos).mpr hrpow_le
        have h2lu : 0 < 2 - (1 + capLambda σ u_in u_out) * u :=
          two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out_lt2 hle_in
        have hrew : (8 * capLambda σ u_in u_out / (2 - u_in) ^ (σ + 2)) *
            ((2 - u) ^ (σ + 2) / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2) =
            (8 * capLambda σ u_in u_out / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2) *
              ((2 - u) ^ (σ + 2) / (2 - u_in) ^ (σ + 2)) := by ring
        rw [hrew]
        have hpos_q : 0 < 8 * capLambda σ u_in u_out /
            (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 := by positivity
        nlinarith
      · have hle_out : u ≤ u_out := le_of_lt hlt_out
        simp only [hle_in, hle_out, ite_false, ite_true]
        have hu_gt_in : u_in < u := not_le.mp hle_in
        have hlin_le : (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) +
            (-σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ)) *
              (u - u_in) / (u_out - u_in) ≤
            8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ := by
          have hneg : -σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) =
              -(8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) := by ring
          rw [hneg]
          have h1 : -(8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) *
              (u - u_in) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith)
          have h2 : -(8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) *
              (u - u_in) / (u_out - u_in) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg h1 (by linarith)
          linarith
        have hh_ge : capBarrierProfile σ u_in u_out u_in ≤ capBarrierProfile σ u_in u_out u := by
          have heq_mid : capBarrierProfile σ u_in u_out u =
              capBarrierProfile σ u_in u_out u_in + capRampAntideriv σ u_in u_out u := by
            unfold capBarrierProfile
            simp [hle_in, hle_out, two_sub_one_add_capLambda_mul_eq hu_in]
          have hr_nonneg := (capRampAntideriv_bounds hσ hu_in hu_lt hu_out_lt2 hL4
            (le_of_lt hu_gt_in) hle_out).1
          linarith
        have hexp_ge : (2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2 ≤
            Real.exp (capBarrierProfile σ u_in u_out u) := by
          have hexp_in := exp_capBarrierProfile_of_le hσ hu_in hu_lt hu_out_lt2 le_rfl
          rw [two_sub_one_add_capLambda_mul_eq hu_in] at hexp_in
          rw [← hexp_in]
          exact Real.exp_le_exp.mpr hh_ge
        have hprod_ge : 8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 ≤
            (8 * capLambda σ u_in u_out / (2 - u_in) ^ (σ + 2)) *
              Real.exp (capBarrierProfile σ u_in u_out u) := by
          have h1 : 8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 =
              (8 * capLambda σ u_in u_out / (2 - u_in) ^ (σ + 2)) *
                ((2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2) := by
            field_simp [ne_of_gt hrpow_pos, ne_of_gt hw_pos]
          rw [h1]
          exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        linarith
    · have hge_out : u_out ≤ u := not_lt.mp hlt_out
      have hnot_in : ¬ u ≤ u_in := by linarith
      simp only [hnot_in, ite_false]
      have hlap_val : (if u ≤ u_out then
          (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) +
            (-σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ)) *
              (u - u_in) / (u_out - u_in)
          else -σ) = -σ := by
        by_cases h_eq : u ≤ u_out
        · simp only [h_eq, ite_true]
          have hu_eq : u = u_out := le_antisymm h_eq hge_out
          rw [hu_eq, mul_div_cancel_right₀ _ (by linarith)]; ring
        · simp [h_eq]
      rw [hlap_val]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * M₀ ω *
          ((16 * capLambda σ u_in u_out / (M_star * (2 - u_in) ^ (σ + 2))) *
            Real.exp (capBarrierProfile σ u_in u_out u)) :=
        mul_nonneg (by linarith [hM_nonneg ω])
          (le_of_lt (mul_pos hec_pos (Real.exp_pos _)))
      linarith
  · intro ω
    refine Real.exp_le_exp.mpr ?_
    have hanti_u : 1 - dot3 p.1 (antipode2 p).1 = 2 := by
      unfold antipode2
      have hp := p.2
      simp only [normSq3, dot3, Pi.neg_apply] at hp ⊢
      linarith
    change c + capBarrierProfile σ u_in u_out (1 - dot3 p.1 ω.1) ≤
      c + capBarrierProfile σ u_in u_out (1 - dot3 p.1 (antipode2 p).1)
    rw [hanti_u]
    have hm := dot3_unit_mem_Icc p ω
    have hle := capBarrierProfile_le_at_two (u := 1 - dot3 p.1 ω.1)
      (le_of_lt hσ1) hu_in hu_lt hu_out1 hL4
      (by linarith [hm.2]) (by linarith [hm.1])
    linarith
  · have hanti_u : 1 - dot3 p.1 (antipode2 p).1 = 2 := by
      unfold antipode2
      have hp := p.2
      simp only [normSq3, dot3, Pi.neg_apply] at hp ⊢
      linarith
    change Real.exp (c + capBarrierProfile σ u_in u_out (1 - dot3 p.1 (antipode2 p).1)) = _
    rw [hanti_u, Real.exp_add, Real.exp_log hec_pos]
    have hh2 : capBarrierProfile σ u_in u_out 2 =
        ((σ + 2) * Real.log (2 - u_in) - 2 * Real.log (capRootW σ u_in u_out)) +
          capRampAntideriv σ u_in u_out u_out + σ * Real.log (2 / u_out) := by
      unfold capBarrierProfile
      have h1 : ¬ (2 : ℝ) ≤ u_in := by linarith
      have h2 : ¬ (2 : ℝ) ≤ u_out := by linarith
      simp [h1, h2]
    rw [hh2, Real.exp_add, Real.exp_add]
    have hexp_in : Real.exp ((σ + 2) * Real.log (2 - u_in) -
        2 * Real.log (capRootW σ u_in u_out)) =
        (2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2 := by
      rw [Real.exp_sub, mul_comm (σ + 2), ← Real.rpow_def_of_pos h2uin_pos,
        show 2 * Real.log (capRootW σ u_in u_out) =
          Real.log ((capRootW σ u_in u_out) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (sq_pos_of_pos hw_pos)]
    have hexp_tail : Real.exp (σ * Real.log (2 / u_out)) = (2 / u_out) ^ σ := by
      rw [mul_comm σ, ← Real.rpow_def_of_pos (div_pos two_pos hu_out_pos)]
    rw [hexp_in, hexp_tail]
    field_simp [ne_of_gt hM_pos, ne_of_gt hrpow_pos, ne_of_gt hw_pos]

lemma single_cap_numerical_bound
    {ε M_star η u_out θ τ u_in δ σ w lam Iramp : ℝ}
    (hsin : 0 < Real.sin (ε / 2)) (hcos : 0 < Real.cos (ε / 2))
    (hM_pos : 0 < M_star)
    (hu_out_eq : u_out = 2 * Real.sin (ε / 2) ^ 2)
    (hu_out_pos : 0 < u_out) (hu_out_le1 : u_out ≤ 1)
    (h2_sub_uout : 2 - u_out = 2 * Real.cos (ε / 2) ^ 2)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 100) (hθ_η : 100 * θ ≤ η)
    (hτ_eq : τ = θ / 100) (hτ_pos : 0 < τ)
    (hu_in_eq : u_in = (1 - τ) * u_out) (hu_in_pos : 0 < u_in) (hu_lt : u_in < u_out)
    (hL_eq : u_out - u_in = τ * u_out)
    (hδ_log : δ * Real.log (2 / u_out) ≤ θ / 10)
    (hσ1 : 1 < σ) (hσ_le2 : σ ≤ 2) (hσ_ub : σ ≤ 1 + θ / 10)
    (hw_pos : 0 < w)
    (hw_gt : 2 * (2 - u_in) / (σ + 2) < w)
    (hlam_def : lam = (2 - u_in - w) / u_in)
    (hrb : Iramp ≤ (u_out - u_in) * (4 * (2 - u_in) / w + (8 * lam / w ^ 2) * (u_out - u_in)) /
      (u_in * (2 - u_out))) :
    (16 * lam / (M_star * w ^ 2)) * Real.exp Iramp *
      ((2 / u_out) * Real.exp (δ * Real.log (2 / u_out))) ≤
      (3 + η) / (M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2) := by
  have h2uin_pos : 0 < 2 - u_in := by linarith
  have hlam_lt : lam < σ * (2 - u_in) / ((σ + 2) * u_in) := by
    rw [hlam_def]
    have h1 : 2 - u_in - w < 2 - u_in - 2 * (2 - u_in) / (σ + 2) := by linarith
    have h2 : 2 - u_in - 2 * (2 - u_in) / (σ + 2) = σ * (2 - u_in) / (σ + 2) := by
      have : σ + 2 ≠ 0 := by linarith
      field_simp [this]; ring
    rw [h2] at h1
    have := div_lt_div_of_pos_right h1 hu_in_pos
    rwa [div_div] at this
  have hw_sq_gt : (2 * (2 - u_in) / (σ + 2)) ^ 2 < w ^ 2 :=
    sq_lt_sq' (by linarith [div_pos (mul_pos two_pos h2uin_pos) (show 0 < σ + 2 by linarith)]) hw_gt
  have h16lam_lt : 16 * lam / w ^ 2 < 4 * σ * (σ + 2) / (u_in * (2 - u_in)) := by
    have h1 : 16 * lam / w ^ 2 < 16 * (σ * (2 - u_in) / ((σ + 2) * u_in)) / w ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hw_pos)
    have h2 : 16 * (σ * (2 - u_in) / ((σ + 2) * u_in)) / w ^ 2 <
        16 * (σ * (2 - u_in) / ((σ + 2) * u_in)) / ((2 * (2 - u_in) / (σ + 2)) ^ 2) :=
      div_lt_div_of_pos_left (by positivity)
        (sq_pos_of_pos (div_pos (mul_pos two_pos h2uin_pos) (by linarith))) hw_sq_gt
    have h3 : 16 * (σ * (2 - u_in) / ((σ + 2) * u_in)) / ((2 * (2 - u_in) / (σ + 2)) ^ 2) =
        4 * σ * (σ + 2) / (u_in * (2 - u_in)) := by
      have hs2 : σ + 2 ≠ 0 := by linarith
      field_simp [ne_of_gt hu_in_pos, ne_of_gt h2uin_pos, hs2]; ring
    linarith
  have hramp_le : Iramp ≤ 22 * τ := by
    have h4w : 4 * (2 - u_in) / w < 2 * (σ + 2) := by
      have := div_lt_div_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 4) h2uin_pos)
        (div_pos (mul_pos two_pos h2uin_pos) (by linarith)) hw_gt
      have heq : 4 * (2 - u_in) / (2 * (2 - u_in) / (σ + 2)) = 2 * (σ + 2) := by
        have hs2 : σ + 2 ≠ 0 := by linarith
        field_simp [ne_of_gt h2uin_pos, hs2]; ring
      linarith
    have h8lw : (8 * lam / w ^ 2) * (u_out - u_in) ≤ 8 := by
      have h8_lt : 8 * lam / w ^ 2 < 2 * σ * (σ + 2) / (u_in * (2 - u_in)) := by
        have ha : 16 * lam / w ^ 2 = 2 * (8 * lam / w ^ 2) := by ring
        have hb : 4 * σ * (σ + 2) / (u_in * (2 - u_in)) =
            2 * (2 * σ * (σ + 2) / (u_in * (2 - u_in))) := by ring
        linarith
      have hnum_le : 2 * σ * (σ + 2) ≤ 16 := by
        have : σ * (σ + 2) ≤ 2 * 4 := mul_le_mul hσ_le2 (by linarith) (by linarith) (by norm_num)
        linarith
      have hden_ge : (3 / 4 : ℝ) * u_out ≤ u_in * (2 - u_in) := by
        have h1 : (3 / 4 : ℝ) * u_out ≤ u_in := by
          rw [hu_in_eq]
          exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu_out_pos)
        have h2 : u_in * 1 ≤ u_in * (2 - u_in) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu_in_pos)
        linarith
      have hq : 2 * σ * (σ + 2) / (u_in * (2 - u_in)) ≤ 16 / ((3 / 4 : ℝ) * u_out) := by
        have : 2 * σ * (σ + 2) / (u_in * (2 - u_in)) ≤ 16 / (u_in * (2 - u_in)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hu_in_pos h2uin_pos))
        exact le_trans this (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge)
      have hprod : (8 * lam / w ^ 2) * (u_out - u_in) ≤
          (16 / ((3 / 4 : ℝ) * u_out)) * (τ * u_out) := by
        rw [← hL_eq]
        exact mul_le_mul (le_trans (le_of_lt h8_lt) hq) le_rfl (by linarith) (by positivity)
      have hsimp : (16 / ((3 / 4 : ℝ) * u_out)) * (τ * u_out) = (64 / 3 : ℝ) * τ := by
        field_simp [ne_of_gt hu_out_pos]; ring
      linarith
    have hM_le : 4 * (2 - u_in) / w + (8 * lam / w ^ 2) * (u_out - u_in) ≤ 16 := by linarith
    have hden_ge : (3 / 4 : ℝ) * u_out ≤ u_in * (2 - u_out) := by
      have h1 : (3 / 4 : ℝ) * u_out ≤ u_in := by
        rw [hu_in_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu_out_pos)
      have h2 : u_in * 1 ≤ u_in * (2 - u_out) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu_in_pos)
      linarith
    have h1 : (u_out - u_in) * (4 * (2 - u_in) / w + (8 * lam / w ^ 2) * (u_out - u_in)) ≤
        (τ * u_out) * 16 := by
      calc (u_out - u_in) * (4 * (2 - u_in) / w + (8 * lam / w ^ 2) * (u_out - u_in))
          ≤ (u_out - u_in) * 16 := mul_le_mul_of_nonneg_left hM_le (by linarith)
        _ = (τ * u_out) * 16 := by rw [hL_eq]
    have h2 : (u_out - u_in) * (4 * (2 - u_in) / w + (8 * lam / w ^ 2) * (u_out - u_in)) /
        (u_in * (2 - u_out)) ≤ ((τ * u_out) * 16) / (u_in * (2 - u_out)) :=
      div_le_div_of_nonneg_right h1 (le_of_lt (mul_pos hu_in_pos (by linarith)))
    have h3 := le_trans h2 (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    have hsimp : ((τ * u_out) * 16) / ((3 / 4 : ℝ) * u_out) = (64 / 3 : ℝ) * τ := by
      field_simp [ne_of_gt hu_out_pos]; ring
    linarith
  have hexp_err : Real.exp Iramp * Real.exp (δ * Real.log (2 / u_out)) ≤
      1 / (1 - (32 / 100 : ℝ) * θ) := by
    rw [← Real.exp_add]
    have hsum_le : Iramp + δ * Real.log (2 / u_out) ≤ (32 / 100 : ℝ) * θ := by
      linarith [hτ_eq]
    have hexp1 := Real.exp_le_exp.mpr hsum_le
    have h1sub : 0 < 1 - (32 / 100 : ℝ) * θ := by linarith
    have hexp_inv : Real.exp ((32 / 100 : ℝ) * θ) ≤ 1 / (1 - (32 / 100 : ℝ) * θ) := by
      have hle := Real.add_one_le_exp (-((32 / 100 : ℝ) * θ))
      rw [Real.exp_neg] at hle
      have hpos_e : 0 < Real.exp ((32 / 100 : ℝ) * θ) := Real.exp_pos _
      rw [le_div_iff₀ h1sub]
      have := mul_le_mul_of_nonneg_right hle (le_of_lt hpos_e)
      rw [inv_mul_cancel₀ (ne_of_gt hpos_e)] at this
      linarith
    exact le_trans hexp1 hexp_inv
  have hbase_id : 8 / (M_star * u_out ^ 2 * (2 - u_out)) =
      1 / (M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2) := by
    rw [h2_sub_uout, hu_out_eq]
    field_simp [ne_of_gt hM_pos, ne_of_gt hsin, ne_of_gt hcos]; ring
  have hmain_coeff : (16 * lam / (M_star * w ^ 2)) * Real.exp Iramp *
      ((2 / u_out) * Real.exp (δ * Real.log (2 / u_out))) ≤
      ((4 * σ * (σ + 2)) / ((1 - τ) * (1 - (32 / 100 : ℝ) * θ))) *
        (2 / (M_star * u_out ^ 2 * (2 - u_out))) := by
    have h1 : 16 * lam / (M_star * w ^ 2) ≤
        4 * σ * (σ + 2) / (M_star * (1 - τ) * u_out * (2 - u_out)) := by
      have ha : 16 * lam / (M_star * w ^ 2) = (16 * lam / w ^ 2) / M_star := by ring
      rw [ha]
      have hb : (16 * lam / w ^ 2) / M_star ≤ (4 * σ * (σ + 2) / (u_in * (2 - u_in))) / M_star :=
        div_le_div_of_nonneg_right (le_of_lt h16lam_lt) (le_of_lt hM_pos)
      have hc : u_in * (2 - u_out) ≤ u_in * (2 - u_in) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hu_in_pos)
      have hd : (4 * σ * (σ + 2) / (u_in * (2 - u_in))) / M_star ≤
          (4 * σ * (σ + 2) / (u_in * (2 - u_out))) / M_star :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity)
            (mul_pos hu_in_pos (by linarith)) hc) (le_of_lt hM_pos)
      have he : (4 * σ * (σ + 2) / (u_in * (2 - u_out))) / M_star =
          4 * σ * (σ + 2) / (M_star * (1 - τ) * u_out * (2 - u_out)) := by
        rw [div_div, hu_in_eq]; ring
      linarith
    have hrew_lhs : (16 * lam / (M_star * w ^ 2)) * Real.exp Iramp *
        ((2 / u_out) * Real.exp (δ * Real.log (2 / u_out))) =
        ((16 * lam / (M_star * w ^ 2)) * (2 / u_out)) *
          (Real.exp Iramp * Real.exp (δ * Real.log (2 / u_out))) := by ring
    rw [hrew_lhs]
    have hexp_prod_nonneg : 0 ≤ Real.exp Iramp * Real.exp (δ * Real.log (2 / u_out)) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    have h1_rhs_nonneg : 0 ≤ 4 * σ * (σ + 2) / (M_star * (1 - τ) * u_out * (2 - u_out)) *
        (2 / u_out) := by
      have : 0 < 1 - τ := by linarith
      have : 0 < 2 - u_out := by linarith
      positivity
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos two_pos hu_out_pos)))
      hexp_err hexp_prod_nonneg h1_rhs_nonneg
    have hrew_rhs : (4 * σ * (σ + 2) / (M_star * (1 - τ) * u_out * (2 - u_out)) * (2 / u_out)) *
        (1 / (1 - (32 / 100 : ℝ) * θ)) =
        ((4 * σ * (σ + 2)) / ((1 - τ) * (1 - (32 / 100 : ℝ) * θ))) *
          (2 / (M_star * u_out ^ 2 * (2 - u_out))) := by
      have h1t : 1 - τ ≠ 0 := by linarith
      have h1th : 1 - (32 / 100 : ℝ) * θ ≠ 0 := by linarith
      have h2uo : 2 - u_out ≠ 0 := by linarith
      field_simp [ne_of_gt hM_pos, h1t, h1th, ne_of_gt hu_out_pos, h2uo]
    linarith
  have hcoeff_eta : (4 * σ * (σ + 2)) / ((1 - τ) * (1 - (32 / 100 : ℝ) * θ)) ≤
      4 * (3 + η) := by
    have hden_pos : 0 < (1 - τ) * (1 - (32 / 100 : ℝ) * θ) :=
      mul_pos (by linarith) (by linarith)
    rw [div_le_iff₀ hden_pos, hτ_eq]
    have hsq : θ ^ 2 ≤ (1 / 100 : ℝ) * θ := by
      have := mul_le_mul_of_nonneg_right hθ_le (le_of_lt hθ_pos)
      linarith [show θ * θ = θ ^ 2 by ring]
    have hlhs : 4 * σ * (σ + 2) ≤ 12 + 2 * θ := by
      have h1 : 4 * σ * (σ + 2) ≤ 4 * (1 + θ / 10) * (3 + θ / 10) := by
        have hstep1 : 4 * σ * (σ + 2) ≤ 4 * σ * (3 + θ / 10) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hstep2 : 4 * σ * (3 + θ / 10) ≤ 4 * (1 + θ / 10) * (3 + θ / 10) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        exact le_trans hstep1 hstep2
      have h2 : 4 * (1 + θ / 10) * (3 + θ / 10) ≤ 12 + 2 * θ := by linarith
      exact le_trans h1 h2
    have hrhs : 12 + 2 * θ ≤ 4 * (3 + η) * ((1 - θ / 100) * (1 - (32 / 100 : ℝ) * θ)) := by
      have hprod_ge : 1 - (33 / 100 : ℝ) * θ ≤ (1 - θ / 100) * (1 - (32 / 100 : ℝ) * θ) := by
        have : 0 ≤ θ ^ 2 := sq_nonneg θ
        linarith
      have hstep1 : 4 * (3 + 100 * θ) * (1 - (33 / 100 : ℝ) * θ) ≤
          4 * (3 + η) * ((1 - θ / 100) * (1 - (32 / 100 : ℝ) * θ)) :=
        mul_le_mul (by linarith) hprod_ge (by linarith) (by linarith)
      have hstep2 : 12 + 2 * θ ≤ 4 * (3 + 100 * θ) * (1 - (33 / 100 : ℝ) * θ) := by linarith
      exact le_trans hstep2 hstep1
    exact le_trans hlhs hrhs
  have hpos_tail : 0 < 2 / (M_star * u_out ^ 2 * (2 - u_out)) := by
    have : 0 < 2 - u_out := by linarith
    positivity
  calc (16 * lam / (M_star * w ^ 2)) * Real.exp Iramp *
        ((2 / u_out) * Real.exp (δ * Real.log (2 / u_out)))
      ≤ ((4 * σ * (σ + 2)) / ((1 - τ) * (1 - (32 / 100 : ℝ) * θ))) *
          (2 / (M_star * u_out ^ 2 * (2 - u_out))) := hmain_coeff
    _ ≤ (4 * (3 + η)) * (2 / (M_star * u_out ^ 2 * (2 - u_out))) :=
        mul_le_mul_of_nonneg_right hcoeff_eta (le_of_lt hpos_tail)
    _ = (3 + η) * (8 / (M_star * u_out ^ 2 * (2 - u_out))) := by ring
    _ = (3 + η) / (M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2) := by
        rw [hbase_id]; ring

/-- **Headline Theorem 1 (Sharp Single-Cap `ε⁴` Supersolution with Optimal Constant `3`)**:
For every pole `p ∈ S²`, cap radius `ε ∈ (0, π/2]`, shear floor `M_star > 0`, precision `η > 0`,
and profile `M₀ : S² → ℝ` with `M₀ ≥ 0` on `S²` and `M₀ ≥ M_star` on `B_p(ε)`, there exists a
smooth `φ ∈ C²(S²)` satisfying `Δ_{S²} φ(ω) + 1 < (1/2) M₀(ω) e^{φ(ω)}` everywhere on `S²` and
`e^{φ(ω)} ≤ e^{φ(-p)} ≤ (3 + η) / (M_star sin⁴(ε/2) cos²(ε/2))` for all `ω ∈ S²`. -/
theorem sharp_single_cap_barrier_upper_bound
    (p : UnitSphere2) {ε M_star η : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2)
    (hM_pos : 0 < M_star) (hη : 0 < η)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_cap : ∀ ω, inGeodesicCap p ε ω → M_star ≤ M₀ ω) :
    ∃ φ : UnitSphere2 → ℝ,
      IsC2OnSphere φ ∧
      (∀ ω, sphereLaplacian φ ω + 1 < (1 / 2 : ℝ) * M₀ ω * Real.exp (φ ω)) ∧
      (∀ ω, Real.exp (φ ω) ≤ Real.exp (φ (antipode2 p))) ∧
      Real.exp (φ (antipode2 p)) ≤
        (3 + η) / (M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2) := by
  have hsin : 0 < Real.sin (ε / 2) := sin_half_pos_of_mem_hemisphere hε0 hε_pi
  have hcos : 0 < Real.cos (ε / 2) := cos_half_pos_of_mem_hemisphere hε0 hε_pi
  let u_out : ℝ := 2 * Real.sin (ε / 2) ^ 2
  have hu_out_pos : 0 < u_out := by positivity
  have hu_out_le1 : u_out ≤ 1 := two_sin_half_sq_le_one hε0 hε_pi
  have hu_out_lt2 : u_out < 2 := by linarith
  have h2_sub_uout : 2 - u_out = 2 * Real.cos (ε / 2) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (ε / 2)
    change 2 - 2 * Real.sin (ε / 2) ^ 2 = _; linarith
  let θ : ℝ := min (1 / 100 : ℝ) (η / 100)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 100 := min_le_left _ _
  have hθ_η : 100 * θ ≤ η := by
    have : θ ≤ η / 100 := min_le_right _ _
    linarith
  let τ : ℝ := θ / 100
  have hτ_pos : 0 < τ := div_pos hθ_pos (by norm_num)
  have hτ_le : τ ≤ 1 / 10000 := by change θ / 100 ≤ _; linarith
  let u_in : ℝ := (1 - τ) * u_out
  have hu_in_pos : 0 < u_in := mul_pos (by linarith) hu_out_pos
  have hu_lt : u_in < u_out := by
    have : 0 < τ * u_out := mul_pos hτ_pos hu_out_pos
    change (1 - τ) * u_out < u_out; linarith
  have hL_eq : u_out - u_in = τ * u_out := by change u_out - (1 - τ) * u_out = _; ring
  have hlog_nonneg : 0 ≤ Real.log (2 / u_out) :=
    Real.log_nonneg (by rw [one_le_div hu_out_pos]; linarith)
  have hden_log : 0 < 1 + Real.log (2 / u_out) := by linarith
  let δ : ℝ := θ / (10 * (1 + Real.log (2 / u_out)))
  have hδ_pos : 0 < δ := div_pos hθ_pos (by positivity)
  have hδ_le : δ ≤ θ / 10 :=
    div_le_div_of_nonneg_left (le_of_lt hθ_pos) (by norm_num) (by linarith)
  have hδ_log : δ * Real.log (2 / u_out) ≤ θ / 10 := by
    have hrew : δ * Real.log (2 / u_out) =
        (θ / 10) * (Real.log (2 / u_out) / (1 + Real.log (2 / u_out))) := by
      change (θ / (10 * (1 + Real.log (2 / u_out)))) * Real.log (2 / u_out) = _
      field_simp [ne_of_gt hden_log]
    rw [hrew]
    have hq : Real.log (2 / u_out) / (1 + Real.log (2 / u_out)) ≤ 1 :=
      (div_le_one hden_log).mpr (by linarith)
    exact le_trans (mul_le_of_le_one_right (by positivity) hq) le_rfl
  let σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by change 1 < 1 + δ; linarith
  have hσ : 0 < σ := by linarith
  have hσ_le2 : σ ≤ 2 := by change 1 + δ ≤ 2; linarith
  have hσ_ub : σ ≤ 1 + θ / 10 := by change 1 + δ ≤ _; linarith
  have hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2 := by
    have h1 : u_out - u_in ≤ 1 / 10000 := by
      rw [hL_eq]
      exact le_trans (mul_le_of_le_one_right (le_of_lt hτ_pos) hu_out_le1) hτ_le
    have h2 : 4 + σ * u_in ≤ 6 := by
      have : σ * u_in ≤ 2 * 1 := mul_le_mul hσ_le2 (by linarith) (le_of_lt hu_in_pos) (by norm_num)
      linarith
    have h3 : (4 : ℝ) ≤ 4 * (2 - u_in) ^ 2 := by
      have : 1 ^ 2 ≤ (2 - u_in) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
    have : (u_out - u_in) * (4 + σ * u_in) ≤ (1 / 10000 : ℝ) * 6 :=
      mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith
  rcases single_cap_supersolution_of_params p hε0 hε_pi hM_pos hσ1 hu_in_pos hu_lt hu_out_le1
      rfl hL4 hM_nonneg hM_cap with
    ⟨φ, hφ_c2, hφ_pde, hφ_max, hφ_anti⟩
  refine ⟨φ, hφ_c2, hφ_pde, hφ_max, ?_⟩
  rw [hφ_anti]
  have hrpow_tail : (2 / u_out) ^ σ =
      (2 / u_out) * Real.exp (δ * Real.log (2 / u_out)) := by
    change (2 / u_out) ^ (1 + δ) = _
    rw [Real.rpow_add (div_pos two_pos hu_out_pos), Real.rpow_one,
      Real.rpow_def_of_pos (div_pos two_pos hu_out_pos), mul_comm (Real.log _)]
  rw [hrpow_tail]
  exact single_cap_numerical_bound hsin hcos hM_pos rfl hu_out_pos hu_out_le1 h2_sub_uout
    hθ_pos hθ_le hθ_η rfl hτ_pos rfl hu_in_pos hu_lt hL_eq hδ_log
    hσ1 hσ_le2 hσ_ub
    (capRootW_pos hσ hu_in_pos hu_lt hu_out_lt2)
    (two_mul_div_lt_capRootW hσ hu_in_pos hu_lt hu_out_lt2)
    rfl
    (capRampAntideriv_bounds hσ hu_in_pos hu_lt hu_out_lt2 hL4 (le_of_lt hu_lt) le_rfl).2

/-- **Radius-Form Corollary of Headline Theorem 1 (`klrRadiusOp R < (1/2) M₀`)**:
For any initial sphere radius `r₀ > 0`, pole `p ∈ S²`, cap radius `ε ∈ (0, π/2]`, `M_star > 0`,
`η > 0`, and `M₀ ≥ 0` with `M₀ ≥ M_star` on `B_p(ε)`, there exists a smooth trapped graph cut
`R ∈ C²(S²)` solving `klrRadiusOp R (ω) < (1/2) M₀(ω)` everywhere on `S²` with
`(M_star sin⁴(ε/2) cos²(ε/2)) / (3 + η) ≤ R(-p) ≤ R(ω)`. -/
theorem sharp_single_cap_trapped_radius_existence
    (p : UnitSphere2) {r₀ ε M_star η : ℝ} {M₀ : UnitSphere2 → ℝ}
    (hr₀ : 0 < r₀) (hε0 : 0 < ε) (hε_pi : ε ≤ Real.pi / 2)
    (hM_pos : 0 < M_star) (hη : 0 < η)
    (hM_nonneg : ∀ ω, 0 ≤ M₀ ω)
    (hM_cap : ∀ ω, inGeodesicCap p ε ω → M_star ≤ M₀ ω) :
    ∃ R : UnitSphere2 → ℝ,
      IsC2OnSphere R ∧
      (∀ ω, 0 < R ω) ∧
      (∀ ω, klrRadiusOp R ω < (1 / 2 : ℝ) * M₀ ω) ∧
      (∀ ω, R (antipode2 p) ≤ R ω) ∧
      M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2 / (3 + η) ≤ R (antipode2 p) := by
  have hM'_pos : 0 < M_star / r₀ := div_pos hM_pos hr₀
  rcases sharp_single_cap_barrier_upper_bound p hε0 hε_pi hM'_pos hη
      (M₀ := fun ω => M₀ ω / r₀)
      (fun ω => div_nonneg (hM_nonneg ω) (le_of_lt hr₀))
      (fun ω hcap => div_le_div_of_nonneg_right (hM_cap ω hcap) (le_of_lt hr₀)) with
    ⟨φ, hφ_c2, hφ_pde, hφ_max, hφ_ub⟩
  refine ⟨fun ω => r₀ * Real.exp (-φ ω), isC2OnSphere_radiusOfPhi r₀ hφ_c2,
    fun ω => mul_pos hr₀ (Real.exp_pos _), ?_, ?_, ?_⟩
  · intro ω
    rw [klrRadiusOp_radiusOfPhi r₀ (ne_of_gt hr₀) hφ_c2 ω]
    have h1 := hφ_pde ω
    have hexp_pos : 0 < r₀ * Real.exp (-φ ω) := mul_pos hr₀ (Real.exp_pos _)
    have hmul := mul_lt_mul_of_pos_left h1 hexp_pos
    have hexp_inv : Real.exp (-φ ω) * Real.exp (φ ω) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hrhs : (r₀ * Real.exp (-φ ω)) * ((1 / 2 : ℝ) * (M₀ ω / r₀) * Real.exp (φ ω)) =
        (1 / 2 : ℝ) * M₀ ω := by
      have : (r₀ * Real.exp (-φ ω)) * ((1 / 2 : ℝ) * (M₀ ω / r₀) * Real.exp (φ ω)) =
          (1 / 2 : ℝ) * (r₀ / r₀) * M₀ ω * (Real.exp (-φ ω) * Real.exp (φ ω)) := by ring
      rw [this, div_self (ne_of_gt hr₀), hexp_inv]; ring
    linarith
  · intro ω
    have hle : Real.exp (φ ω) ≤ Real.exp (φ (antipode2 p)) := hφ_max ω
    have hφ_le : φ ω ≤ φ (antipode2 p) := Real.exp_le_exp.mp hle
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hφ_le)) (le_of_lt hr₀)
  · have hsin : 0 < Real.sin (ε / 2) := sin_half_pos_of_mem_hemisphere hε0 hε_pi
    have hcos : 0 < Real.cos (ε / 2) := cos_half_pos_of_mem_hemisphere hε0 hε_pi
    have hrew : (3 + η) / ((M_star / r₀) * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2) =
        r₀ * (3 + η) / (M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2) := by
      field_simp [ne_of_gt hr₀, ne_of_gt hM_pos, ne_of_gt hsin, ne_of_gt hcos]
    rw [hrew] at hφ_ub
    have hinv := one_div_le_one_div_of_le (Real.exp_pos (φ (antipode2 p))) hφ_ub
    rw [one_div_div, show 1 / Real.exp (φ (antipode2 p)) = Real.exp (-φ (antipode2 p)) by
      rw [Real.exp_neg, one_div]] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hr₀)
    have hlhs : r₀ * (M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2 / (r₀ * (3 + η))) =
        M_star * Real.sin (ε / 2) ^ 4 * Real.cos (ε / 2) ^ 2 / (3 + η) := by
      field_simp [ne_of_gt hr₀, show (3 + η) ≠ 0 by linarith]
    linarith

end TruthMines.AnisotropicTrappedSurfaces
