module

public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Local

/-!
# Spherical Größencharakter Tate continuation

Centered difference integrals and their functional equation, Euler product, entireness of nontrivial characters and the positive residue of the trivial character.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology ComplexConjugate FourierTransform

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory

namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

lemma analyticAt_denom (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    AnalyticAt ℂ (ψ.denom a) u := by
  have hmc : (Idele.moduleCharacter a⁻¹ : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos a⁻¹).ne'
  unfold denom
  simp_rw [zetaTwist_apply, Complex.cpow_def_of_ne_zero hmc]
  fun_prop

lemma denom_dual (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    (ψ⁻¹).denom a⁻¹ (1 - u) = ψ.denom a u := by
  have hmc : (Idele.moduleCharacter a : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos a).ne'
  have hshift : ∀ (φ : SphericalGrossenchar F) (b : Idele F) (s : ℂ),
      1 - φ.zetaTwist (s - 1) b⁻¹ =
        1 - (Idele.moduleCharacter b : ℂ) * φ.zetaTwist s b⁻¹ := by
    intro φ b s
    have hb : (Idele.moduleCharacter b⁻¹ : ℂ) ≠ 0 :=
      by exact_mod_cast (Idele.moduleCharacter_pos b⁻¹).ne'
    rw [zetaTwist_apply, zetaTwist_apply, Complex.cpow_sub _ _ hb, Complex.cpow_one,
      map_inv Idele.moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
    ring
  rw [denom, denom, hshift, hshift]
  have hinv := ψ.zetaTwist_invert u a⁻¹
  rw [inv_inv] at hinv ⊢
  rw [hinv, map_inv Idele.moduleCharacter, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ hmc, mul_comm]

lemma denom_ne_of_re {ψ : SphericalGrossenchar F} {a : Idele F}
    (ha : Idele.moduleCharacter a ≠ 1) {u : ℂ} (hu0 : u.re ≠ 0) (hu1 : u.re ≠ 1) :
    ψ.denom a u ≠ 0 := by
  have hfac : ∀ s : ℂ, s.re ≠ 0 → 1 - ψ.zetaTwist s a⁻¹ ≠ 0 := by
    intro s hs he
    rw [map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    have hlog := congrArg (fun z => Real.log ‖z‖) he
    rw [ψ.norm_zetaTwist, Real.log_rpow (Idele.moduleCharacter_pos a),
      norm_one, Real.log_one] at hlog
    exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (Idele.moduleCharacter_pos a) ha) hlog
  exact mul_ne_zero (hfac u hu0) (hfac (u - 1) (by simp [sub_ne_zero.mpr hu1]))

lemma exists_denom_ne (ψ : SphericalGrossenchar F) (u : ℂ)
    (hu : ψ = 1 → u ≠ 0 ∧ u ≠ 1) :
    ∃ a : Idele F, Idele.moduleCharacter a ≠ 1 ∧ ψ.denom a u ≠ 0 := by
  have hex_delta : ∀ s : ℂ, (ψ = 1 → s ≠ 0) →
      ∃ a : Idele F, Idele.moduleCharacter a ≠ 1 ∧ 1 - ψ.zetaTwist s a⁻¹ ≠ 0 := by
    intro s hs
    by_contra! h
    have hd : ∀ a : Idele F, Idele.moduleCharacter a ≠ 1 → ψ.zetaTwist s a = 1 := by
      intro a ha
      have he := h a ha
      rwa [map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    have hall : ∀ a : Idele F, ψ.zetaTwist s a = 1 := by
      intro a
      by_cases ha : Idele.moduleCharacter a = 1
      · obtain ⟨b, hb⟩ := Thesis.Tate.exists_mc_ne F
        have e := hd (a * b) (by simpa [ha])
        simpa [hd b hb] using e
      · exact hd a ha
    have hw_zero : ∀ w : InfinitePlace F, s + Complex.I * (ψ.archFreq w : ℂ) = 0 := by
      intro w
      have hexp : (fun x : ℝ =>
          Complex.exp ((x : ℂ) * (s + Complex.I * (ψ.archFreq w : ℂ)))) = fun _ => 1 := by
        funext x
        obtain ⟨z, hz⟩ := exists_moduleCharacter_eq_exp w x
        have h1 := hall (Idele.single (.inf w) z)
        rw [zetaTwist_apply, ψ.apply_single_inf', Idele.moduleCharacter_single] at h1
        have hmc_ne : ((Place.inf w).moduleCharacter z : ℂ) ≠ 0 :=
          by rw [hz]; exact_mod_cast (Real.exp_pos x).ne'
        rw [← Complex.cpow_add _ _ hmc_ne, Complex.cpow_def_of_ne_zero hmc_ne,
          ← Complex.ofReal_log ((Place.inf w).moduleCharacter_pos z).le,
          hz, Real.log_exp, add_comm] at h1
        exact h1
      have hder := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const
        (s + Complex.I * (ψ.archFreq w : ℂ))).cexp)
      rw [hexp] at hder
      simpa using hder.unique (hasDerivAt_const _ _)
    have hsum_deg : (∑ w : InfinitePlace F, ((Place.inf w).deg : ℂ)) * s = 0 := by
      have h1 : ∑ w : InfinitePlace F,
          ((Place.inf w).deg : ℂ) * (s + Complex.I * (ψ.archFreq w : ℂ)) = 0 :=
        sum_eq_zero fun w _ => by rw [hw_zero w, mul_zero]
      have h2 : ∑ w : InfinitePlace F,
          ((Place.inf w).deg : ℂ) * (Complex.I * (ψ.archFreq w : ℂ)) = 0 := by
        have := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) ψ.sum_deg_archFreq
        simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_natCast, mul_sum] at this
        refine (sum_congr rfl fun w _ => ?_).trans this
        ring
      simp only [mul_add, sum_add_distrib, h2, add_zero, ← sum_mul] at h1
      exact h1
    have hdeg_pos : 0 < ∑ w : InfinitePlace F, (Place.inf w).deg :=
      sum_pos (fun w _ => (Place.inf w).deg_pos) univ_nonempty
    have hdeg_ne : (∑ w : InfinitePlace F, ((Place.inf w).deg : ℂ)) ≠ 0 := by
      rw [← Nat.cast_sum]; exact_mod_cast hdeg_pos.ne'
    have hs0 : s = 0 := (mul_eq_zero.mp hsum_deg).resolve_left hdeg_ne
    subst hs0
    refine hs (ext fun a => ?_) rfl
    simpa [zetaTwist_apply] using hall a
  have hfac_ne : ∀ (a : Idele F) (s : ℂ),
      Idele.moduleCharacter a ≠ 1 → s.re ≠ 0 → 1 - ψ.zetaTwist s a⁻¹ ≠ 0 := by
    intro a s ha hs he
    rw [map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    have hlog := congrArg (fun z => Real.log ‖z‖) he
    rw [ψ.norm_zetaTwist, Real.log_rpow (Idele.moduleCharacter_pos a),
      norm_one, Real.log_one] at hlog
    exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (Idele.moduleCharacter_pos a) ha) hlog
  by_cases hre0 : u.re = 0
  · obtain ⟨a, ha, hsa⟩ := hex_delta u (fun h1 => (hu h1).1)
    exact ⟨a, ha, mul_ne_zero hsa (hfac_ne a (u - 1) ha (by simp [hre0]))⟩
  · obtain ⟨a, ha, hsa⟩ := hex_delta (u - 1) (fun h1 => sub_ne_zero.mpr (hu h1).2)
    exact ⟨a, ha, mul_ne_zero (hfac_ne a u ha hre0) hsa⟩


lemma periodic_centered_twist (f : Thesis.Tests F) (ψ : SphericalGrossenchar F)
    (a : Idele F) (u : ℂ) :
    Idele.Periodic (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) := by
  intro t x
  dsimp only [Thesis.Tate.centered, Thesis.Tate.diff]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
    Thesis.periodic_thetaStar f t x,
    Thesis.periodic_thetaStar f (a * t) x,
    Thesis.periodic_thetaStar f (a * a * t) x,
    map_mul (ψ.zetaTwist u), ψ.zetaTwist_diag, mul_one]

lemma integrable_zetaCentered {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    Integrable (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t)
      (Idele.classSlice F) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |u.re|)
  have hr1 : 1 < r := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have int_pos : ∀ (g : Thesis.Tests F), Thesis.Test g →
      ∀ (φ : SphericalGrossenchar F) (b : Idele F) {s : ℂ}, 1 < s.re →
        Integrable (fun t => Thesis.Tate.centered (Thesis.thetaStar g) b t * φ.zetaTwist s t)
          (Idele.classSlice F) := by
    intro g hg φ b s hs
    have hi0 := (φ.unfolded_test hg hs).1
    have hp0 : Idele.Periodic (fun t => Thesis.thetaStar g t * φ.zetaTwist s t) := by
      intro t x
      dsimp only
      rw [Thesis.periodic_thetaStar, map_mul, φ.zetaTwist_diag, mul_one]
    have hi1 : Integrable (fun t => Thesis.thetaStar g (b * t) * φ.zetaTwist s t)
        (Idele.classSlice F) := by
      have hsh := (hp0.shift b).1.mpr hi0
      have heq : (fun t => Thesis.thetaStar g (b * t) * φ.zetaTwist s t) =
          fun t => (φ.zetaTwist s b⁻¹) * (Thesis.thetaStar g (b * t) * φ.zetaTwist s (b * t)) := by
        funext t
        rw [map_mul (φ.zetaTwist s) b t, mul_left_comm (Thesis.thetaStar g (b * t)),
          ← mul_assoc (φ.zetaTwist s b⁻¹), ← map_mul (φ.zetaTwist s),
          inv_mul_cancel, map_one, one_mul]
      rw [heq]
      exact hsh.const_mul _
    have hi2 : Integrable (fun t => Thesis.thetaStar g (b * (b * t)) * φ.zetaTwist s t)
        (Idele.classSlice F) := by
      have hsh := (hp0.shift (b * b)).1.mpr hi0
      have heq : (fun t => Thesis.thetaStar g (b * (b * t)) * φ.zetaTwist s t) =
          fun t => (φ.zetaTwist s (b * b)⁻¹) *
            (Thesis.thetaStar g ((b * b) * t) * φ.zetaTwist s ((b * b) * t)) := by
        funext t
        rw [← mul_assoc b b t, map_mul (φ.zetaTwist s) (b * b) t,
          mul_left_comm (Thesis.thetaStar g (b * b * t)),
          ← mul_assoc (φ.zetaTwist s (b * b)⁻¹), ← map_mul (φ.zetaTwist s),
          inv_mul_cancel, map_one, one_mul]
      rw [heq]
      exact hsh.const_mul _
    have hexpand : (fun t => Thesis.Tate.centered (Thesis.thetaStar g) b t * φ.zetaTwist s t) =
        fun t => (Thesis.thetaStar g t * φ.zetaTwist s t -
          Thesis.thetaStar g (b * t) * φ.zetaTwist s t) -
          (Idele.moduleCharacter b : ℂ) *
            (Thesis.thetaStar g (b * t) * φ.zetaTwist s t -
              Thesis.thetaStar g (b * (b * t)) * φ.zetaTwist s t) := by
      funext t
      dsimp only [Thesis.Tate.centered, Thesis.Tate.diff]
      ring
    rw [hexpand]
    exact (hi0.sub hi1).sub ((hi1.sub hi2).const_mul _)
  have i₁ := int_pos f hf ψ a (s := (r : ℂ)) (by simpa using hr1)
  have hpair := (hf.thetaStar_pair).centered a
  have hcenter_twist : ∀ s : ℂ,
      (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist s t) =
      (fun t => Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) a⁻¹ t⁻¹ *
        (ψ⁻¹).zetaTwist (1 - s) t⁻¹) := by
    intro s; funext t
    have hp := hpair t
    simp only [add_zero] at hp
    rw [ψ.zetaTwist_invert s t, hp]
    ring
  have i₂ : Integrable
      (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist (-r : ℂ) t)
      (Idele.classSlice F) := by
    rw [hcenter_twist (-r : ℂ),
      (periodic_centered_twist (Thesis.hat f) (ψ⁻¹) a⁻¹ (1 - (-r : ℂ))).invert.1]
    exact int_pos (Thesis.hat f) hf.hat (ψ⁻¹) a⁻¹ (by simp; linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) =
        fun t => ((Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist (r : ℂ) t) *
          ψ.zetaTwist (r : ℂ) t⁻¹) * ψ.zetaTwist u t := by
      funext t
      rw [mul_assoc (Thesis.Tate.centered (Thesis.thetaStar f) a t),
        ← map_mul (ψ.zetaTwist (r : ℂ)), mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist u).aestronglyMeasurable
  · simp only [Pi.add_apply, norm_mul, ψ.norm_zetaTwist, Complex.neg_re, Complex.ofReal_re,
      ← mul_add]
    have ht := Idele.moduleCharacter_pos t
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total 1 (Idele.moduleCharacter t) with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)

lemma analyticAt_zetaCentered {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    AnalyticAt ℂ (zetaCentered f ψ a) u := by
  unfold zetaCentered
  simp_rw [zetaTwist_apply, ← mul_assoc]
  refine Thesis.analyticAt_power_integral _ Idele.continuous_moduleCharacter.measurable
    Idele.moduleCharacter_pos (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ t)
    (fun s => ?_) u
  simp_rw [mul_assoc, ← zetaTwist_apply]
  exact integrable_zetaCentered hf ψ a s

lemma zetaCentered_fe {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) (u : ℂ) :
    zetaCentered f ψ a u = zetaCentered (Thesis.hat f) (ψ⁻¹) a⁻¹ (1 - u) := by
  have hpair := (hf.thetaStar_pair).centered a
  have htwist :
      (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) =
      (fun t => Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) a⁻¹ t⁻¹ *
        (ψ⁻¹).zetaTwist (1 - u) t⁻¹) := by
    funext t
    have hp := hpair t
    simp only [add_zero] at hp
    rw [ψ.zetaTwist_invert u t, hp]
    ring
  unfold zetaCentered
  rw [htwist]
  exact (periodic_centered_twist (Thesis.hat f) (ψ⁻¹) a⁻¹ (1 - u)).invert.2

lemma zetaCentered_eq_unfolded {f : Thesis.Tests F} (hf : Thesis.Test f)
    (ψ : SphericalGrossenchar F) (a : Idele F) {u : ℂ} (hu : 1 < u.re) :
    zetaCentered f ψ a u =
      ψ.denom a u * ∫ t, Thesis.thetaStar f t * ψ.zetaTwist u t ∂Idele.classSlice F := by
  have hi0 := (ψ.unfolded_test hf hu).1
  have hp0 : Idele.Periodic (fun t => Thesis.thetaStar f t * ψ.zetaTwist u t) := by
    intro t x
    dsimp only
    rw [Thesis.periodic_thetaStar, map_mul, ψ.zetaTwist_diag, mul_one]
  have hshift_eq : ∀ b : Idele F,
      Integrable (fun t => Thesis.thetaStar f (b * t) * ψ.zetaTwist u t) (Idele.classSlice F) ∧
      (∫ t, Thesis.thetaStar f (b * t) * ψ.zetaTwist u t ∂Idele.classSlice F) =
        ψ.zetaTwist u b⁻¹ * ∫ t, Thesis.thetaStar f t * ψ.zetaTwist u t ∂Idele.classSlice F := by
    intro b
    have hsh := hp0.shift b
    have heq : (fun t => Thesis.thetaStar f (b * t) * ψ.zetaTwist u t) =
        fun t => (ψ.zetaTwist u b⁻¹) * (Thesis.thetaStar f (b * t) * ψ.zetaTwist u (b * t)) := by
      funext t
      rw [map_mul (ψ.zetaTwist u) b t, mul_left_comm (Thesis.thetaStar f (b * t)),
        ← mul_assoc (ψ.zetaTwist u b⁻¹), ← map_mul (ψ.zetaTwist u),
        inv_mul_cancel, map_one, one_mul]
    rw [heq]
    exact ⟨(hsh.1.mpr hi0).const_mul _, (integral_const_mul _ _).trans (by rw [hsh.2])⟩
  obtain ⟨hi1, he1⟩ := hshift_eq a
  obtain ⟨hi2, he2⟩ := hshift_eq (a * a)
  let g0 : Idele F → ℂ := fun t => Thesis.thetaStar f t * ψ.zetaTwist u t
  let g1 : Idele F → ℂ := fun t => Thesis.thetaStar f (a * t) * ψ.zetaTwist u t
  let g2 : Idele F → ℂ := fun t => Thesis.thetaStar f ((a * a) * t) * ψ.zetaTwist u t
  have hi01 : Integrable (fun t => g0 t - g1 t) (Idele.classSlice F) := hi0.sub hi1
  have hi12 : Integrable (fun t => g1 t - g2 t) (Idele.classSlice F) := hi1.sub hi2
  have hexpand : (fun t => Thesis.Tate.centered (Thesis.thetaStar f) a t * ψ.zetaTwist u t) =
      fun t => (g0 t - g1 t) - (Idele.moduleCharacter a : ℂ) * (g1 t - g2 t) := by
    funext t
    dsimp only [Thesis.Tate.centered, Thesis.Tate.diff, g0, g1, g2]
    rw [mul_assoc a a t]
    ring
  unfold zetaCentered
  rw [hexpand, integral_sub hi01 (hi12.const_mul _),
    integral_const_mul, integral_sub hi0 hi1, integral_sub hi1 hi2, he1, he2]
  have hmc : (Idele.moduleCharacter a⁻¹ : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos a⁻¹).ne'
  have hshift_u1 : 1 - ψ.zetaTwist (u - 1) a⁻¹ =
      1 - (Idele.moduleCharacter a : ℂ) * ψ.zetaTwist u a⁻¹ := by
    rw [zetaTwist_apply, zetaTwist_apply, Complex.cpow_sub _ _ hmc, Complex.cpow_one,
      map_inv Idele.moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
    ring
  rw [denom, hshift_u1, mul_inv, map_mul (ψ.zetaTwist u)]
  ring

lemma completedZ_nf (ψ : SphericalGrossenchar F) : MeromorphicNFOn ψ.completedZ univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma rawZ_mero (ψ : SphericalGrossenchar F) (a : Idele F) : MeromorphicOn (ψ.rawZ a) univ :=
  fun u _ => (analyticAt_zetaCentered ψ.test_standard ψ a u).meromorphicAt.div
    (ψ.analyticAt_denom a u).meromorphicAt

lemma rawZ_eq_unfolded (ψ : SphericalGrossenchar F) {a : Idele F}
    (ha : Idele.moduleCharacter a ≠ 1) {u : ℂ} (hu : 1 < u.re) :
    ψ.rawZ a u =
      ∫ t, Thesis.thetaStar ψ.standard t * ψ.zetaTwist u t ∂Idele.classSlice F := by
  rw [rawZ, zetaCentered_eq_unfolded ψ.test_standard ψ a hu,
    mul_div_cancel_left₀ _ (denom_ne_of_re ha (by linarith) (by linarith))]

lemma completedZ_eq_rawZ (ψ : SphericalGrossenchar F) {a : Idele F}
    (ha : Idele.moduleCharacter a ≠ 1) (u : ℂ) :
    ψ.completedZ =ᶠ[𝓝[≠] u] ψ.rawZ a := by
  let b := (Thesis.Tate.exists_mc_ne F).choose
  have hb : Idele.moduleCharacter b ≠ 1 := (Thesis.Tate.exists_mc_ne F).choose_spec
  refine ((ψ.rawZ_mero b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ u)).trans
    (Thesis.mero_eq (x := 2) (ψ.rawZ_mero b) (ψ.rawZ_mero a) ?_ u)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num)))] with s hs
  exact (ψ.rawZ_eq_unfolded hb hs).trans (ψ.rawZ_eq_unfolded ha hs).symm

lemma completedZ_analyticAt (ψ : SphericalGrossenchar F) (u : ℂ)
    (hu : ψ = 1 → u ≠ 0 ∧ u ≠ 1) :
    AnalyticAt ℂ ψ.completedZ u := by
  obtain ⟨a, ha, hn⟩ := ψ.exists_denom_ne u hu
  exact Thesis.mero_analytic (ψ.completedZ_nf (mem_univ u))
    ((analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u) hn)
    (ψ.completedZ_eq_rawZ ha u)

lemma L_meromorphicNFOn (ψ : SphericalGrossenchar F) : MeromorphicNFOn ψ.L univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma L_eq_nhdsNE (ψ : SphericalGrossenchar F) (u : ℂ) :
    ψ.L =ᶠ[𝓝[≠] u] fun s => ψ.invArch s * ψ.completedZ s :=
  (MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (fun s _ => (ψ.analyticAt_invArch s).meromorphicAt.mul
      (ψ.completedZ_nf (mem_univ s)).meromorphicAt) (mem_univ u))

lemma L_hasProd (ψ : SphericalGrossenchar F) {u : ℂ} (hu : 1 < u.re) :
    HasProd (fun w : FinPlace F => (ψ.eulerDen w u)⁻¹) (ψ.L u) := by
  obtain ⟨l, _, hl⟩ := ψ.euler_hasProd_exists hu
  obtain ⟨a, ha⟩ := Thesis.Tate.exists_mc_ne F
  have hu0 : 0 < u.re := zero_lt_one.trans hu
  have hZ_eq : ψ.completedZ u =
      ∫ t, Thesis.thetaStar ψ.standard t * ψ.zetaTwist u t ∂Idele.classSlice F := by
    have hn : MeromorphicNFAt (ψ.rawZ a) u :=
      ((analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u)
        (denom_ne_of_re ha (by linarith) (by linarith))).meromorphicNFAt
    exact (Thesis.mero_eval (ψ.completedZ_nf (mem_univ u)) hn
      (ψ.completedZ_eq_rawZ ha u)).trans (ψ.rawZ_eq_unfolded ha hu)
  have hprod_Z : HasProd (fun v : Place F => ψ.localZeta v (ψ.standard v) u) (ψ.completedZ u) := by
    rw [hZ_eq]
    exact (ψ.unfolded_test ψ.test_standard hu).2
  have hprod_fin : HasProd (fun w : FinPlace F => ψ.localZeta (.fin w) (ψ.standard (.fin w)) u) l := by
    simpa only [ψ.localZeta_standard_fin _ hu0] using hl
  have hZ_val : ψ.completedZ u =
      (∏ w : InfinitePlace F, ψ.gammaFactor w u) * l := by
    simpa only [ψ.localZeta_standard_inf _ hu0] using
      hprod_Z.unique (Thesis.hasProd_places _ hprod_fin)
  have hL_eval : ψ.L u = ψ.invArch u * ψ.completedZ u :=
    Thesis.mero_eval (ψ.L_meromorphicNFOn (mem_univ u))
      ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch u) (ψ.invArch_ne_zero hu0)).mpr
        (ψ.completedZ_nf (mem_univ u))) (ψ.L_eq_nhdsNE u)
  have hl_eq : ψ.L u = l := by
    rw [hL_eval, hZ_val, ← mul_assoc, invArch, ← prod_mul_distrib]
    have h1 : ∏ w : InfinitePlace F, (ψ.gammaFactor w u)⁻¹ * ψ.gammaFactor w u = 1 :=
      prod_eq_one fun w _ => inv_mul_cancel₀ (ψ.gammaFactor_ne_zero w hu0)
    rw [h1, one_mul]
  rwa [hl_eq]

/-- For the trivial character `ψ = 1`, `ψ.L` agrees identically on `ℂ` with `(1 : CFT.Hecke F).L ∅`. -/
lemma L_one_eq : (1 : SphericalGrossenchar F).L = (1 : CFT.Hecke F).L ∅ := by
  have hIsL : (1 : CFT.Hecke F).IsL ∅ (1 : SphericalGrossenchar F).L := by
    refine ⟨(1 : SphericalGrossenchar F).L_meromorphicNFOn, fun u hu => ?_⟩
    simpa only [Finset.notMem_empty, ↓reduceIte, eulerDen_one] using
      (1 : SphericalGrossenchar F).L_hasProd hu
  exact hIsL.canonical.symm

/-- Every nontrivial normalized spherical Grossencharacter `ψ ≠ 1` has an entire `L`-function on
all of `ℂ`, while `ψ = 1` is analytic away from `u = 1`. -/
lemma L_analyticAt (ψ : SphericalGrossenchar F) (u : ℂ) (hu : ψ = 1 → u ≠ 1) :
    AnalyticAt ℂ ψ.L u := by
  by_cases h1 : ψ = 1
  · subst h1
    rw [L_one_eq]
    exact (1 : CFT.Hecke F).L_analytic_proof ∅ u (fun _ => hu rfl)
  · have hZ := ψ.completedZ_analyticAt u (fun h => (h1 h).elim)
    exact Thesis.mero_analytic (ψ.L_meromorphicNFOn (mem_univ u))
      ((ψ.analyticAt_invArch u).mul hZ) (ψ.L_eq_nhdsNE u)

lemma differentiable_L_of_ne_one {ψ : SphericalGrossenchar F} (hψ : ψ ≠ 1) :
    Differentiable ℂ ψ.L :=
  fun u => (ψ.L_analyticAt u (fun h => (hψ h).elim)).differentiableAt

lemma L_eq_zetaCentered {ψ : SphericalGrossenchar F}
    {a : Idele F} (ha : Idele.moduleCharacter a ≠ 1)
    {u : ℂ} (hu : ψ = 1 → u ≠ 0 ∧ u ≠ 1) (hd : ψ.denom a u ≠ 0) :
    ψ.L u = ψ.invArch u * (zetaCentered ψ.standard ψ a u / ψ.denom a u) := by
  have hraw : AnalyticAt ℂ (ψ.rawZ a) u :=
    (analyticAt_zetaCentered ψ.test_standard ψ a u).div (ψ.analyticAt_denom a u) hd
  have hZ : ψ.completedZ u = ψ.rawZ a u :=
    Thesis.mero_eval (ψ.completedZ_nf (mem_univ u)) hraw.meromorphicNFAt
      (ψ.completedZ_eq_rawZ ha u)
  have hL : ψ.L u = ψ.invArch u * ψ.completedZ u :=
    Thesis.mero_eval (ψ.L_meromorphicNFOn (mem_univ u))
      (((ψ.analyticAt_invArch u).mul (ψ.completedZ_analyticAt u hu)).meromorphicNFAt)
      (ψ.L_eq_nhdsNE u)
  rw [hL, hZ, rawZ]

/-! ### Pole-removed trivial `L`-function, positive residue, and right-half-plane bounds -/

lemma poleRemovedL1_meromorphicNFOn : MeromorphicNFOn (poleRemovedL1 F) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

private lemma rawPoleRemovedL1_meromorphicOn :
    MeromorphicOn (fun u : ℂ => (u - 1) * (1 : SphericalGrossenchar F).L u) univ :=
  fun u _ => ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul
    (((1 : SphericalGrossenchar F).L_meromorphicNFOn (mem_univ u)).meromorphicAt)

private lemma meromorphicOrderAt_L_one :
    meromorphicOrderAt ((1 : SphericalGrossenchar F).L) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [L_one_eq, CFT.Hecke.L_order_proof (1 : CFT.Hecke F) ∅, ite_eq_left rfl]

private lemma meromorphicOrderAt_poleRemovedL1_one :
    meromorphicOrderAt (poleRemovedL1 F) 1 = 0 := by
  have ha : AnalyticAt ℂ (fun u : ℂ => u - 1) 1 := analyticAt_id.sub analyticAt_const
  have hmL : MeromorphicAt ((1 : SphericalGrossenchar F).L) 1 :=
    ((1 : SphericalGrossenchar F).L_meromorphicNFOn (mem_univ 1)).meromorphicAt
  rw [poleRemovedL1, meromorphicOrderAt_toMeromorphicNFOn rawPoleRemovedL1_meromorphicOn (mem_univ 1),
    show (fun u : ℂ => (u - 1) * (1 : SphericalGrossenchar F).L u) =
      (fun u : ℂ => u - 1) * (1 : SphericalGrossenchar F).L from rfl,
    meromorphicOrderAt_mul ha.meromorphicAt hmL,
    meromorphicOrderAt_id_sub_const, meromorphicOrderAt_L_one]
  norm_num

lemma differentiable_poleRemovedL1 : Differentiable ℂ (poleRemovedL1 F) := by
  intro u
  refine ((poleRemovedL1_meromorphicNFOn (F := F) (mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
  by_cases hu : u = 1
  · rw [hu, meromorphicOrderAt_poleRemovedL1_one]
  · rw [poleRemovedL1, meromorphicOrderAt_toMeromorphicNFOn rawPoleRemovedL1_meromorphicOn (mem_univ u)]
    have ha : AnalyticAt ℂ (fun s : ℂ => (s - 1) * (1 : SphericalGrossenchar F).L s) u :=
      (analyticAt_id.sub analyticAt_const).mul ((1 : SphericalGrossenchar F).L_analyticAt u (fun _ => hu))
    exact ha.meromorphicOrderAt_nonneg

lemma poleRemovedL1_one_ne_zero : poleRemovedL1 F 1 ≠ 0 :=
  (poleRemovedL1_meromorphicNFOn (F := F) (mem_univ 1)).meromorphicOrderAt_eq_zero_iff.mp
    meromorphicOrderAt_poleRemovedL1_one

lemma poleRemovedL1_eq_of_ne_one {u : ℂ} (hu : u ≠ 1) :
    poleRemovedL1 F u = (u - 1) * (1 : SphericalGrossenchar F).L u := by
  have ha : AnalyticAt ℂ (fun s : ℂ => (s - 1) * (1 : SphericalGrossenchar F).L s) u :=
    (analyticAt_id.sub analyticAt_const).mul ((1 : SphericalGrossenchar F).L_analyticAt u (fun _ => hu))
  rw [poleRemovedL1, toMeromorphicNFOn_eq_toMeromorphicNFAt rawPoleRemovedL1_meromorphicOn (mem_univ u),
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]

lemma L_one_real_pos {x : ℝ} (hx : 1 < x) :
    ((1 : SphericalGrossenchar F).L (x : ℂ)).im = 0 ∧
      0 < ((1 : SphericalGrossenchar F).L (x : ℂ)).re := by
  have hre : 1 < (x : ℂ).re := by simpa using hx
  have hp := (1 : SphericalGrossenchar F).L_hasProd hre
  have hfac : ∀ w : FinPlace F,
      ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹ =
        (((1 - (w.asIdeal.absNorm : ℝ) ^ (-x))⁻¹ : ℝ) : ℂ) := by
    intro w
    have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w))
    rw [eulerDen, euler_one, one_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hq.le, Complex.ofReal_natCast, Complex.ofReal_neg]
  have hfac_pos : ∀ w : FinPlace F, 0 < (1 - (w.asIdeal.absNorm : ℝ) ^ (-x))⁻¹ := by
    intro w
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)))
  have him_zero : ∀ S : Finset (FinPlace F),
      (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹).im = 0 := by
    intro S
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_im]
  have hre_nonneg : ∀ S : Finset (FinPlace F),
      0 ≤ (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹).re := by
    intro S
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
    exact prod_nonneg fun w _ => (hfac_pos w).le
  have him : ((1 : SphericalGrossenchar F).L (x : ℂ)).im = 0 := by
    have ht : Tendsto (fun S : Finset (FinPlace F) =>
        (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (x : ℂ))⁻¹).im) atTop
        (𝓝 (((1 : SphericalGrossenchar F).L (x : ℂ)).im)) :=
      (Complex.continuous_im.tendsto _).comp hp
    simp_rw [him_zero] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  have hre_ge : 0 ≤ ((1 : SphericalGrossenchar F).L (x : ℂ)).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hp) (Eventually.of_forall hre_nonneg)
  have hne : (1 : SphericalGrossenchar F).L (x : ℂ) ≠ 0 := by
    rw [L_one_eq]
    exact CFT.Hecke.L_ne_proof (1 : CFT.Hecke F) ∅ (x : ℂ) hre
  refine ⟨him, lt_of_le_of_ne hre_ge fun h0 => hne ?_⟩
  exact Complex.ext h0.symm him


lemma poleRemovedL1_one : poleRemovedL1 F 1 = (residueL1 F : ℂ) := by
  let xn : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have hxn_gt : ∀ n : ℕ, 1 < xn n := fun n => by
    dsimp [xn]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hxn_tendsto : Tendsto (fun n : ℕ => (xn n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto xn atTop (𝓝 (1 : ℝ)) := by
      simpa [xn] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
  have hval_tendsto : Tendsto (fun n : ℕ => poleRemovedL1 F (xn n : ℂ)) atTop
      (𝓝 (poleRemovedL1 F 1)) :=
    ((differentiable_poleRemovedL1 (F := F)).continuous.tendsto 1).comp hxn_tendsto
  have him_n : ∀ n : ℕ, (poleRemovedL1 F (xn n : ℂ)).im = 0 := by
    intro n
    have hne : (xn n : ℂ) ≠ 1 := by exact_mod_cast (hxn_gt n).ne'
    rw [poleRemovedL1_eq_of_ne_one hne]
    have hL := L_one_real_pos (F := F) (hxn_gt n)
    have hsub : ((xn n : ℂ) - 1).im = 0 := by simp
    rw [Complex.mul_im, hL.1, hsub, mul_zero, zero_mul, add_zero]
  have him1 : (poleRemovedL1 F 1).im = 0 := by
    have ht : Tendsto (fun n : ℕ => (poleRemovedL1 F (xn n : ℂ)).im) atTop
        (𝓝 (poleRemovedL1 F 1).im) :=
      (Complex.continuous_im.tendsto _).comp hval_tendsto
    simp_rw [him_n] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact Complex.ext rfl him1

lemma residueL1_pos : 0 < residueL1 F := by
  let xn : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  have hxn_gt : ∀ n : ℕ, 1 < xn n := fun n => by
    dsimp [xn]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hxn_tendsto : Tendsto (fun n : ℕ => (xn n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto xn atTop (𝓝 (1 : ℝ)) := by
      simpa [xn] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
  have hval_tendsto : Tendsto (fun n : ℕ => (poleRemovedL1 F (xn n : ℂ)).re) atTop
      (𝓝 (residueL1 F)) :=
    (Complex.continuous_re.tendsto _).comp
      (((differentiable_poleRemovedL1 (F := F)).continuous.tendsto 1).comp hxn_tendsto)
  have hre_nonneg : ∀ n : ℕ, 0 ≤ (poleRemovedL1 F (xn n : ℂ)).re := by
    intro n
    have hne : (xn n : ℂ) ≠ 1 := by exact_mod_cast (hxn_gt n).ne'
    rw [poleRemovedL1_eq_of_ne_one hne]
    have hL := L_one_real_pos (F := F) (hxn_gt n)
    rw [Complex.mul_re, hL.1, mul_zero, sub_zero]
    have hsub : 0 < ((xn n : ℂ) - 1).re := by
      simpa using sub_pos.mpr (hxn_gt n)
    exact mul_nonneg hsub.le hL.2.le
  have hge : 0 ≤ residueL1 F := ge_of_tendsto hval_tendsto (Eventually.of_forall hre_nonneg)
  refine lt_of_le_of_ne hge fun h0 => poleRemovedL1_one_ne_zero (F := F) ?_
  rw [poleRemovedL1_one, ← h0, Complex.ofReal_zero]

/-- Uniform Euler-product bound on `Re(u) ≥ σ > 1`: `‖ψ.L u‖ ≤ L(1_F, σ).re` for all `ψ`. -/
lemma norm_L_le_of_re_ge (ψ : SphericalGrossenchar F) {σ : ℝ} (hσ : 1 < σ)
    {u : ℂ} (hu : σ ≤ u.re) :
    ‖ψ.L u‖ ≤ ((1 : SphericalGrossenchar F).L (σ : ℂ)).re := by
  have hu1 : 1 < u.re := lt_of_lt_of_le hσ hu
  have hp_ψ := (continuous_norm.tendsto _).comp (ψ.L_hasProd hu1)
  have hp_1 := (Complex.continuous_re.tendsto _).comp
    ((1 : SphericalGrossenchar F).L_hasProd (by simpa using hσ : 1 < (σ : ℂ).re))
  refine le_of_tendsto_of_tendsto hp_ψ hp_1 (Eventually.of_forall fun S => ?_)
  dsimp only [Function.comp_def]
  have h1_prod : (∏ w ∈ S, ((1 : SphericalGrossenchar F).eulerDen w (σ : ℂ))⁻¹).re =
      ∏ w ∈ S, (1 - (w.asIdeal.absNorm : ℝ) ^ (-σ))⁻¹ := by
    have hfac : ∀ w : FinPlace F,
        ((1 : SphericalGrossenchar F).eulerDen w (σ : ℂ))⁻¹ =
          (((1 - (w.asIdeal.absNorm : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      intro w
      have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w))
      rw [eulerDen, euler_one, one_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_cpow hq.le, Complex.ofReal_natCast, Complex.ofReal_neg]
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [h1_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
  rw [norm_inv]
  have hq1 : 1 < (w.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
  have hpow_le : (w.asIdeal.absNorm : ℝ) ^ (-u.re) ≤ (w.asIdeal.absNorm : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le (neg_le_neg hu)
  have hpow_lt : (w.asIdeal.absNorm : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have hpos : 0 < 1 - (w.asIdeal.absNorm : ℝ) ^ (-σ) := sub_pos.mpr hpow_lt
  refine inv_anti₀ hpos ?_
  have htri : 1 - ‖ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)‖ ≤ ‖ψ.eulerDen w u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u))
    simpa [eulerDen] using this
  linarith [ψ.norm_euler_term_le w u]

end SphericalGrossenchar

end TruthMines.Core.NumberTheory.Arith
