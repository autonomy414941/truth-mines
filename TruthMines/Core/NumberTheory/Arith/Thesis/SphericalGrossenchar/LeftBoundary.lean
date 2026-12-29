module

public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Continuation

/-!
# Spherical Größencharakter left boundary

Uniform left-half-plane gamma-ratio and finite-conductor bounds used in the original zero-Stirling convexity argument.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology ComplexConjugate FourierTransform

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory

namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

private lemma finite_standard_fin_of_ker_ge
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (w : FinPlace F) :
    {g : (Place.fin w).Completion → ℂ |
      ∃ ψ : SphericalGrossenchar F, H₀ ≤ ψ.toHom.ker ∧ ψ.standard (.fin w) = g}.Finite := by
  let Kw : Subgroup (Place.fin w).Completionˣ := (Place.fin w).subgroup
  have hKw_comp : IsCompact (Kw : Set (Place.fin w).Completionˣ) :=
    (Place.fin w).isCompact_subgroup (Place.not_isInf_fin w)
  have : CompactSpace Kw := isCompact_iff_compactSpace.mp hKw_comp
  let Nw : Subgroup Kw := (H₀.comap (Idele.single (.fin w))).subgroupOf Kw
  have hNw_open : IsOpen (Nw : Set Kw) := (hOpen w).preimage continuous_subtype_val
  have hdisc : DiscreteTopology (Kw ⧸ Nw) :=
    discreteTopology_iff_isOpen_singleton.mpr fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change IsOpen (QuotientGroup.mk ⁻¹' {(QuotientGroup.mk x : Kw ⧸ Nw)})
      have heq : QuotientGroup.mk ⁻¹' {(QuotientGroup.mk x : Kw ⧸ Nw)} =
          (fun y : Kw => x⁻¹ * y) ⁻¹' (Nw : Set Kw) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
        exact ⟨fun h => by simpa using Nw.inv_mem h, fun h => by simpa using Nw.inv_mem h⟩
      rw [heq]
      exact hNw_open.preimage (continuous_const.mul continuous_id)
  have : CompactSpace (Kw ⧸ Nw) := Quotient.compactSpace
  have hfinQ : Finite (Kw ⧸ Nw) := @finite_of_compact_of_discrete _ _ ‹CompactSpace _› hdisc
  let _ : Fintype (Kw ⧸ Nw) := Fintype.ofFinite (Kw ⧸ Nw)
  let m : ℕ := Fintype.card (Kw ⧸ Nw)
  have hm : 0 < m := Fintype.card_pos
  have hroots : {z : ℂ | z ^ m = 1}.Finite := by
    have hpoly_ne : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 := by
      simpa using Polynomial.X_pow_sub_C_ne_zero hm (1 : ℂ)
    refine (Finset.finite_toSet ((Polynomial.X ^ m - 1 : Polynomial ℂ).roots.toFinset)).subset ?_
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hz
  have hmaps : {f : (Kw ⧸ Nw) → ℂ | ∀ q : Kw ⧸ Nw, f q ∈ {z : ℂ | z ^ m = 1}}.Finite :=
    Set.Finite.pi' fun _ => hroots
  let mkStd : ((Kw ⧸ Nw) → ℂ) → ((Place.fin w).Completion → ℂ) := fun φ =>
    if (∀ q : Kw ⧸ Nw, φ q = 1) then (Place.fin w).basic
    else fun y =>
      if hy : ‖y‖ = 1 then
        (φ (QuotientGroup.mk ⟨Thesis.unitOf y,
          (Place.mem_subgroup_fin w _).mpr (by
            have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
            simpa [Thesis.unitOf, hy0] using hy)⟩))⁻¹
      else 0
  refine (hmaps.image mkStd).subset ?_
  rintro _ ⟨ψ, hker, rfl⟩
  let φ : (Kw ⧸ Nw) →* ℂ :=
    QuotientGroup.lift Nw ((ψ.finComp w).comp Kw.subtype) fun k hk => hker hk
  refine ⟨φ, ?_, ?_⟩
  · intro q
    change (φ q) ^ m = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  · have hunr_iff : (∀ q : Kw ⧸ Nw, φ q = 1) ↔ ψ.Unramified w := by
      constructor
      · intro h x hx
        exact h (QuotientGroup.mk ⟨x, hx⟩)
      · intro h q
        obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
        exact h x hx
    dsimp only [mkStd, standard]
    by_cases hunr : ψ.Unramified w
    · rw [ite_eq_left (hunr_iff.mpr hunr), ite_eq_left hunr]
    · rw [ite_eq_right (mt hunr_iff.mp hunr), ite_eq_right hunr]
      funext y
      dsimp only [unitTestFin]
      by_cases hy : ‖y‖ = 1
      · rw [dite_eq_left hy, ite_eq_left hy]; rfl
      · rw [dite_eq_right hy, ite_eq_right hy]

private lemma gammaℝ_ne_zero_neg_half (τ : ℝ) :
    Complex.Gammaℝ ((-1 / 2 : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
  rw [Ne, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  have hre := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_self, add_zero,
    Complex.neg_re] at hre
  have hre' : (-1 / 2 : ℝ) = -(2 * (n : ℝ)) := by simpa using hre
  rcases n with _ | n
  · norm_num at hre'
  · push_cast at hre'; linarith

private lemma norm_gamma_ratio_neg_half (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    {z : ℂ} (hz : z.re = -1 / 2) :
    ‖(ψ⁻¹).gammaFactor w (1 - z) * (ψ.gammaFactor w z)⁻¹‖ ≤
      (2 + |z.im| + ψ.archNorm) ^ (Place.inf w).deg := by
  let τ : ℝ := z.im + ψ.archFreq w
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + Complex.I * (τ : ℂ)
  have hs_eq : z + Complex.I * (ψ.archFreq w : ℂ) = s := by
    apply Complex.ext
    · simp [s, hz]
    · simp [s, τ]
  have hdual_eq : (1 - z) + Complex.I * ((ψ⁻¹).archFreq w : ℂ) = conj (s + 2) := by
    apply Complex.ext
    · simp [s, hz, map_ofNat]; norm_num
    · simp [s, τ, map_ofNat]; ring
  have hs_ne : s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [s] at hre
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [s] at hre
  have hGs_ne : Complex.Gammaℝ s ≠ 0 := by
    simpa [s] using gammaℝ_ne_zero_neg_half τ
  have hnorm_s : ‖s‖ ≤ 2 + |z.im| + ψ.archNorm := by
    have hs_cast : s = (-1 / 2 : ℂ) + Complex.I * (τ : ℂ) := by dsimp [s]; norm_num
    rw [hs_cast]
    have h1 : ‖(-1 / 2 : ℂ) + Complex.I * (τ : ℂ)‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ :=
      norm_add_le _ _
    have h2 : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have h3 : ‖Complex.I * (τ : ℂ)‖ = |τ| := by simp
    have h4 : |τ| ≤ |z.im| + ψ.archNorm :=
      (abs_add_le _ _).trans (add_le_add_right (ψ.abs_archFreq_le_archNorm w) _)
    linarith
  have hnorm_s1 : ‖s + 1‖ ≤ 2 + |z.im| + ψ.archNorm := by
    have h1eq : s + 1 = (1 / 2 : ℂ) + Complex.I * (τ : ℂ) := by
      dsimp only [s]; push_cast; ring
    rw [h1eq]
    have h1 : ‖(1 / 2 : ℂ) + Complex.I * (τ : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ :=
      norm_add_le _ _
    have h2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have h3 : ‖Complex.I * (τ : ℂ)‖ = |τ| := by simp
    have h4 : |τ| ≤ |z.im| + ψ.archNorm :=
      (abs_add_le _ _).trans (add_le_add_right (ψ.abs_archFreq_le_archNorm w) _)
    linarith
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbase_nonneg : 0 ≤ 2 + |z.im| + ψ.archNorm := by
    linarith [abs_nonneg z.im, ψ.archNorm_nonneg]
  unfold gammaFactor CFT.Hecke.gammaFactor
  rw [hs_eq, hdual_eq]
  rcases w.isReal_or_isComplex with hw | hw
  · have hdeg : (Place.inf w).deg = 1 := by
      rw [Place.deg_inf]; exact InfinitePlace.mult_isReal ⟨w, hw⟩
    rw [ite_eq_left hw, ite_eq_left hw, CFT.Hecke.parityBit_one, Nat.cast_zero, add_zero, add_zero,
      Complex.Gammaℝ_conj, Complex.Gammaℝ_add_two hs_ne, hdeg, pow_one,
      norm_mul, Complex.norm_conj, norm_inv]
    have hcalc : ‖Complex.Gammaℝ s * s / 2 / (Real.pi : ℂ)‖ * ‖Complex.Gammaℝ s‖⁻¹ =
        ‖s‖ / (2 * Real.pi) := by
      rw [div_div, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le,
        div_mul_eq_mul_div, mul_right_comm _ _ ‖Complex.Gammaℝ s‖⁻¹,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hGs_ne), one_mul]
    rw [hcalc]
    exact (div_le_self (norm_nonneg s) h2pi_ge).trans hnorm_s
  · have hnotR : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
    have hdeg : (Place.inf w).deg = 2 := by
      rw [Place.deg_inf]; exact InfinitePlace.mult_isComplex ⟨w, hw⟩
    have hGs1_ne : Complex.Gammaℝ (s + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s]; norm_num)
    have hGC_ne : Complex.Gammaℂ s ≠ 0 := by
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero hGs_ne hGs1_ne
    have hs2 : s + 2 = (s + 1) + 1 := by ring
    rw [ite_eq_right hnotR, ite_eq_right hnotR, Complex.Gammaℂ_conj, hs2,
      Complex.Gammaℂ_add_one hs1_ne, Complex.Gammaℂ_add_one hs_ne, hdeg, sq,
      norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_conj,
      Complex.norm_of_nonneg Real.pi_pos.le]
    have hpi_ne : ‖(Real.pi : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast Real.pi_ne_zero)
    have hGC_norm_ne : ‖Complex.Gammaℂ s‖ ≠ 0 := norm_ne_zero_iff.mpr hGC_ne
    have hcalc : (Real.pi * ‖Complex.Gammaℂ s * s / 2 / (Real.pi : ℂ) * (s + 1) / 2 / (Real.pi : ℂ)‖) *
        (Real.pi * ‖Complex.Gammaℂ s‖)⁻¹ = (‖s‖ / (2 * Real.pi)) * (‖s + 1‖ / (2 * Real.pi)) := by
      simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hcalc]
    exact mul_le_mul ((div_le_self (norm_nonneg s) h2pi_ge).trans hnorm_s)
      ((div_le_self (norm_nonneg (s + 1)) h2pi_ge).trans hnorm_s1)
      (div_nonneg (norm_nonneg _) (by positivity)) hbase_nonneg

set_option maxHeartbeats 800000 in
/-- Uniform left-boundary bound on `Re(z) = -1/2` over all characters `ψ` (including `ψ = 1`)
trivial on an open-at-finite-places subgroup `H₀ ≤ Idele F` containing almost all unit groups. -/
lemma exists_norm_L_neg_half_le
    {H₀ : Subgroup (Idele F)}
    (hOpen : ∀ w : FinPlace F,
      IsOpen ((H₀.comap (Idele.single (.fin w)) : Set (Place.fin w).Completionˣ)))
    (hCof : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w))) :
    ∃ C_left : ℝ, 0 < C_left ∧
      ∀ (ψ : SphericalGrossenchar F), H₀ ≤ ψ.toHom.ker →
        ∀ {z : ℂ}, z.re = -1 / 2 →
          ‖ψ.L z‖ ≤ C_left * (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) := by
  have hev_hat : ∀ᶠ w : FinPlace F in cofinite,
      (Place.fin w).fourier (Place.fin w).basic = (Place.fin w).basic := by
    have h := Place.eventually_iff_fin.mp (1 : CFT.Hecke F).test_standard.hat.basic
    refine h.mono fun w hw => ?_
    simpa [CFT.Hecke.standard, CFT.Hecke.unramified_one, Thesis.hat] using hw
  obtain ⟨S_bad, hS_bad⟩ := Thesis.outside_finset (hCof.and hev_hat)
  have hex_Cw : ∀ w : FinPlace F, ∃ Cw : ℝ, 1 ≤ Cw ∧
      ∀ (ψ : SphericalGrossenchar F), H₀ ≤ ψ.toHom.ker →
        ∀ {z : ℂ}, z.re = -1 / 2 →
          ‖(ψ⁻¹).localZeta (.fin w) ((Thesis.hat ψ.standard) (.fin w)) (1 - z)‖ ≤ Cw := by
    intro w
    have hfin := finite_standard_fin_of_ker_ge hOpen w
    let T : Finset ((Place.fin w).Completion → ℂ) := hfin.toFinset
    let boundOf (g : (Place.fin w).Completion → ℂ) : ℝ :=
      ∫ x : (Place.fin w).Completionˣ,
        ‖(Place.fin w).fourier g x‖ * (Place.fin w).moduleCharacter x ^ (3 / 2 : ℝ)
        ∂(Place.fin w).dmul
    refine ⟨1 + ∑ g ∈ T, |boundOf g|, by
      linarith [sum_nonneg fun (g : (Place.fin w).Completion → ℂ) (_ : g ∈ T) => abs_nonneg (boundOf g)],
      fun ψ hker z hz => ?_⟩
    have hmem : ψ.standard (.fin w) ∈ T :=
      hfin.mem_toFinset.mpr ⟨ψ, hker, rfl⟩
    have hre32 : (1 - z).re = (3 / 2 : ℝ) := by simp [hz]; norm_num
    have hint : Integrable
        (fun x : (Place.fin w).Completionˣ =>
          ‖(Place.fin w).fourier (ψ.standard (.fin w)) x‖ *
            (Place.fin w).moduleCharacter x ^ (3 / 2 : ℝ))
        (Place.fin w).dmul := by
      have ht : (Place.fin w).Test ((Place.fin w).fourier (ψ.standard (.fin w))) :=
        (ψ.test_standard.hat.each (.fin w))
      have h1 := ht.integrable_mul_power (by norm_num : (0 : ℝ) < 3 / 2)
      exact h1
    have hle1 : ‖(ψ⁻¹).localZeta (.fin w) ((Thesis.hat ψ.standard) (.fin w)) (1 - z)‖ ≤
        boundOf (ψ.standard (.fin w)) := by
      unfold localZeta boundOf
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae ((ψ⁻¹).localZeta_integrable
        (ψ.test_standard.hat.each (.fin w)) (by rw [hre32]; norm_num)).norm hint
        (Eventually.of_forall fun x => ?_)
      dsimp only [Thesis.hat]
      rw [norm_mul, (ψ⁻¹).norm_localTwist, hre32]
    have hle2 : boundOf (ψ.standard (.fin w)) ≤ ∑ g ∈ T, |boundOf g| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun g => |boundOf g|) (fun _ _ => abs_nonneg _) hmem)
    linarith
  choose Cw hCw1 hCw_bound using hex_Cw
  let L32 : ℝ := ((1 : SphericalGrossenchar F).L ((3 / 2 : ℝ) : ℂ)).re
  have hL32_pos : 0 < L32 := (L_one_real_pos (F := F) (by norm_num : (1 : ℝ) < 3 / 2)).2
  let C_left : ℝ := (∏ w ∈ S_bad, Cw w) * L32
  have hC_pos : 0 < C_left :=
    mul_pos (prod_pos fun w _ => zero_lt_one.trans_le (hCw1 w)) hL32_pos
  refine ⟨C_left, hC_pos, fun ψ hker z hz => ?_⟩
  obtain ⟨a₀, ha₀⟩ := Thesis.Tate.exists_mc_ne F
  have hz_ne : ψ = 1 → z ≠ 0 ∧ z ≠ 1 := fun _ =>
    ⟨fun h0 => by have := congrArg Complex.re h0; norm_num [hz] at this,
     fun h1 => by have := congrArg Complex.re h1; norm_num [hz] at this⟩
  have hden_ne : ψ.denom a₀ z ≠ 0 :=
    denom_ne_of_re ha₀ (by linarith) (by linarith)
  have hre1z : 1 < (1 - z).re := by simp [hz]; norm_num
  have hfe : zetaCentered ψ.standard ψ a₀ z / ψ.denom a₀ z =
      ∫ t, Thesis.thetaStar (Thesis.hat ψ.standard) t * (ψ⁻¹).zetaTwist (1 - z) t
        ∂Idele.classSlice F := by
    rw [zetaCentered_fe ψ.test_standard ψ a₀ z,
      zetaCentered_eq_unfolded ψ.test_standard.hat (ψ⁻¹) a₀⁻¹ hre1z,
      denom_dual, mul_div_cancel_left₀ _ hden_ne]
  have hL_eq : ψ.L z =
      ψ.invArch z * ∫ t, Thesis.thetaStar (Thesis.hat ψ.standard) t *
        (ψ⁻¹).zetaTwist (1 - z) t ∂Idele.classSlice F := by
    rw [L_eq_zetaCentered ha₀ hz_ne hden_ne, hfe]
  have hunf := ((ψ⁻¹).unfolded_test ψ.test_standard.hat hre1z).2
  let f_fin : FinPlace F → ℂ := fun w =>
    (ψ⁻¹).localZeta (.fin w) ((Thesis.hat ψ.standard) (.fin w)) (1 - z)
  have hfin_hasProd_exists : ∃ l_fin : ℂ, HasProd f_fin l_fin := by
    obtain ⟨l₁, _, hl₁⟩ := (ψ⁻¹).euler_hasProd_exists hre1z
    let corr : FinPlace F → ℂ := fun w =>
      if w ∈ S_bad then f_fin w * (ψ⁻¹).eulerDen w (1 - z) else 1
    have hcorr : HasProd corr (∏ w ∈ S_bad, (f_fin w * (ψ⁻¹).eulerDen w (1 - z))) := by
      have heq_prod : (∏ w ∈ S_bad, corr w) =
          ∏ w ∈ S_bad, (f_fin w * (ψ⁻¹).eulerDen w (1 - z)) :=
        prod_congr rfl fun w hw => ite_eq_left hw
      rw [← heq_prod]
      exact hasProd_prod_of_ne_finset_one fun w hw => ite_eq_right hw
    refine ⟨l₁ * ∏ w ∈ S_bad, (f_fin w * (ψ⁻¹).eulerDen w (1 - z)), ?_⟩
    convert hl₁.mul hcorr using 1
    funext w
    dsimp only [corr]
    by_cases hw : w ∈ S_bad
    · rw [ite_eq_left hw, mul_comm (f_fin w), ← mul_assoc,
        inv_mul_cancel₀ ((ψ⁻¹).eulerDen_ne_zero w (by linarith)), one_mul]
    · rw [ite_eq_right hw, mul_one]
      obtain ⟨hker_w, hfour_w⟩ := hS_bad w hw
      have hunr_w : ψ.Unramified w := unramified_of_subgroup_le_ker hker hker_w
      have hunr_inv : (ψ⁻¹).Unramified w := (ψ.unramified_inv w).mpr hunr_w
      have hhat_eq : (Thesis.hat ψ.standard) (.fin w) = (Place.fin w).basic := by
        change (Place.fin w).fourier (if ψ.Unramified w then (Place.fin w).basic else _) = _
        rw [ite_eq_left hunr_w, hfour_w]
      dsimp only [f_fin]
      rw [hhat_eq, (ψ⁻¹).localZeta_basic w hunr_inv (zero_lt_one.trans hre1z)]
  obtain ⟨l_fin, hl_fin⟩ := hfin_hasProd_exists
  have hprod_split :
      (∫ t, Thesis.thetaStar (Thesis.hat ψ.standard) t *
        (ψ⁻¹).zetaTwist (1 - z) t ∂Idele.classSlice F) =
      (∏ w : InfinitePlace F, (ψ⁻¹).gammaFactor w (1 - z)) * l_fin := by
    have hp2 := Thesis.hasProd_places
      (fun v : Place F => (ψ⁻¹).localZeta v ((Thesis.hat ψ.standard) v) (1 - z)) hl_fin
    have hinf_eq : ∀ w : InfinitePlace F,
        (ψ⁻¹).localZeta (.inf w) ((Thesis.hat ψ.standard) (.inf w)) (1 - z) =
          (ψ⁻¹).gammaFactor w (1 - z) := by
      intro w
      rw [hat_standard_inf]
      change (ψ⁻¹).localZeta (.inf w) ((ψ⁻¹).standard (.inf w)) (1 - z) = _
      exact (ψ⁻¹).localZeta_standard_inf w (zero_lt_one.trans hre1z)
    simpa only [hinf_eq] using hunf.unique hp2
  rw [hL_eq, hprod_split, ← mul_assoc, invArch, ← prod_mul_distrib, norm_mul, norm_prod]
  have harch_bound :
      (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹ * (ψ⁻¹).gammaFactor w (1 - z)‖) ≤
        (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) := by
    have h1 : (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹ * (ψ⁻¹).gammaFactor w (1 - z)‖) ≤
        ∏ w : InfinitePlace F, (2 + |z.im| + ψ.archNorm) ^ (Place.inf w).deg := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
      rw [mul_comm]
      exact norm_gamma_ratio_neg_half ψ w hz
    have hsum_deg : ∑ w : InfinitePlace F, (Place.inf w).deg = Module.finrank ℚ F := by
      simp_rw [Place.deg_inf]
      exact NumberField.InfinitePlace.sum_mult_eq
    rwa [prod_pow_eq_pow_sum, hsum_deg] at h1
  have hfin_bound : ‖l_fin‖ ≤ C_left := by
    have hp_norm := (continuous_norm.tendsto _).comp hl_fin
    have hp_L32 := (Complex.continuous_re.tendsto _).comp
      ((1 : SphericalGrossenchar F).L_hasProd (by norm_num : 1 < (((3 / 2 : ℝ) : ℂ)).re))
    have hp_rhs : Tendsto
        (fun S : Finset (FinPlace F) =>
          (∏ w ∈ S_bad, Cw w) *
            (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹).re)
        atTop (𝓝 C_left) :=
      tendsto_const_nhds.mul hp_L32
    refine le_of_tendsto_of_tendsto hp_norm hp_rhs (Eventually.of_forall fun S => ?_)
    dsimp only [Function.comp_def]
    have h1_prod : (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹).re =
        ∏ w ∈ S, (1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ := by
      have hfac : ∀ w : FinPlace F,
          ((1 : SphericalGrossenchar F).eulerDen w ((3 / 2 : ℝ) : ℂ))⁻¹ =
            (((1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ : ℝ) : ℂ) := by
        intro w
        have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w))
        rw [eulerDen, euler_one, one_mul, Complex.ofReal_inv, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_cpow hq.le, Complex.ofReal_natCast,
          Complex.ofReal_neg]
      simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
    rw [h1_prod, norm_prod]
    let g_good (w : FinPlace F) : ℝ := (1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹
    have hg_good_ge1 : ∀ w : FinPlace F, 1 ≤ g_good w := fun w => by
      have hq : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
      exact one_le_inv_iff₀.mpr ⟨sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)),
        sub_le_self _ (by positivity)⟩
    calc
      (∏ w ∈ S, ‖f_fin w‖) ≤ ∏ w ∈ S, ((if w ∈ S_bad then Cw w else 1) * g_good w) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
        by_cases hw : w ∈ S_bad
        · rw [ite_eq_left hw]
          exact (hCw_bound w ψ hker hz).trans
            (le_mul_of_one_le_right (zero_le_one.trans (hCw1 w)) (hg_good_ge1 w))
        · rw [ite_eq_right hw, one_mul]
          obtain ⟨hker_w, hfour_w⟩ := hS_bad w hw
          have hunr_w : ψ.Unramified w := unramified_of_subgroup_le_ker hker hker_w
          have hunr_inv : (ψ⁻¹).Unramified w := (ψ.unramified_inv w).mpr hunr_w
          have hhat_eq : (Thesis.hat ψ.standard) (.fin w) = (Place.fin w).basic := by
            change (Place.fin w).fourier (if ψ.Unramified w then (Place.fin w).basic else _) = _
            rw [ite_eq_left hunr_w, hfour_w]
          dsimp only [f_fin]
          rw [hhat_eq, (ψ⁻¹).localZeta_basic w hunr_inv (zero_lt_one.trans hre1z), norm_inv]
          have hq : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
          have hre32 : -(1 - z).re = -(3 / 2 : ℝ) := by simp [hz]; norm_num
          have hpos : 0 < 1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) :=
            sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num))
          refine inv_anti₀ hpos ?_
          have htri := norm_sub_norm_le (1 : ℂ) ((ψ⁻¹).euler w * (w.asIdeal.absNorm : ℂ) ^ (-(1 - z)))
          rw [norm_one] at htri
          have hterm := (ψ⁻¹).norm_euler_term_le w (1 - z)
          rw [hre32] at hterm
          simpa [eulerDen] using (by linarith : 1 - (w.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            ‖1 - (ψ⁻¹).euler w * (w.asIdeal.absNorm : ℂ) ^ (-(1 - z))‖)
      _ = (∏ w ∈ S, if w ∈ S_bad then Cw w else 1) * (∏ w ∈ S, g_good w) := prod_mul_distrib
      _ ≤ (∏ w ∈ S_bad, Cw w) * (∏ w ∈ S, g_good w) := by
        refine mul_le_mul_of_nonneg_right ?_
          (prod_nonneg fun w _ => zero_le_one.trans (hg_good_ge1 w))
        rw [← prod_filter (fun w => w ∈ S_bad)]
        let T_sub : Finset (FinPlace F) := S.filter (fun w => w ∈ S_bad)
        have hsub : T_sub ⊆ S_bad := fun w hw => (Finset.mem_filter.mp hw).2
        have hsplit : ∏ w ∈ S_bad, Cw w = (∏ w ∈ T_sub, Cw w) * (∏ w ∈ S_bad \ T_sub, Cw w) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        rw [hsplit]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg (s := T_sub) fun w _ => zero_le_one.trans (hCw1 w))
          (by
            simpa only [Finset.prod_const_one] using
              (Finset.prod_le_prod₀ (s := S_bad \ T_sub) (f := fun _ => (1 : ℝ)) (g := Cw)
                (fun _ _ => zero_le_one) (fun w _ => hCw1 w)))
  calc
    (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹ * (ψ⁻¹).gammaFactor w (1 - z)‖) * ‖l_fin‖
      ≤ ((2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F)) * C_left :=
      mul_le_mul harch_bound hfin_bound (norm_nonneg _)
        (pow_nonneg (by linarith [abs_nonneg z.im, ψ.archNorm_nonneg]) _)
    _ = C_left * (2 + |z.im| + ψ.archNorm) ^ (Module.finrank ℚ F) := mul_comm _ _

end SphericalGrossenchar

end TruthMines.Core.NumberTheory.Arith
