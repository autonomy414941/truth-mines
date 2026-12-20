/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TruthMines.SquarefreeSmallConductorConverse.MellinConverse

/-!
# Dirichlet Character-Sum Twists and Orthogonality Recovery of Small-Denominator Slash Equations

For any modulus `q ≥ 1` and Dirichlet character `χ` modulo `q`, we define the Gauss-sum Fourier
weight `charTwistWeight q χ n = gaussSum χ (ZMod.stdAddChar.mulShift n)` and prove:

1. `fourierCuspSeries_charTwist_eq`: `fourierCuspSeries (fun n => charTwistWeight q χ n * A n)`
   equals the finite character-weighted translation average
   `∑ u : ZMod q, χ u • (fourierCuspSeries A ∣[k] transGL (u.val / q))`.
2. `charTwistWeight_primitive`: for primitive `χ`, `charTwistWeight q χ n = τ(χ) * χ⁻¹(n)`.
3. `smallDenomElem_slash_of_charTwist_fricke`: if every character-sum twist modulo `q` satisfies
   the Fricke slash relation at reduced conductor `M_q = (N / gcd(N, q)) * q²` with root-number
   factor `μ * χ⁻¹(-(N / gcd(N, q)))`, then Dirichlet character orthogonality
   (`DirichletCharacter.sum_char_inv_mul_char_eq`) recovers
   `fourierCuspSeries A ∣[k] smallDenomElem N hN q hq a b = μ • fourierCuspSeries A`
   for every pair `(a, b)` with `(N / gcd(N, q)) * a * b ≡ -1 (mod q)`, without requiring
   `gcd(q, N) = 1`.
4. `charTwist_fricke_of_smallDenomElem_slash`: the exact converse (forward necessity) for
   squarefree levels `N`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset UpperHalfPlane ModularForm
open scoped ModularForm

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Character-sum Fourier weight `c_χ(n) = ∑_{u ∈ ZMod q} χ(u) e^{2π i u n / q}` packaged via
`gaussSum` and `ZMod.stdAddChar.mulShift`. -/
def charTwistWeight (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))

lemma stdAddChar_mulShift_nat_eq_exp (q : ℕ) [NeZero q] (u : ZMod q) (n : ℕ) :
    (ZMod.stdAddChar.mulShift (n : ZMod q)) u =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma charTwistWeight_eq_sum (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    charTwistWeight q χ n =
      ∑ u : ZMod q, χ u * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  dsimp [charTwistWeight, gaussSum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have h := stdAddChar_mulShift_nat_eq_exp q u n
  rw [AddChar.mulShift_apply] at h
  rw [h]

/-- For a primitive Dirichlet character `χ` mod `q`, `c_χ(n) = τ(χ) * χ⁻¹(n)`. -/
lemma charTwistWeight_primitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    charTwistWeight q χ n = gaussSum χ ZMod.stdAddChar * χ⁻¹ (n : ZMod q) := by
  dsimp [charTwistWeight]
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ, mul_comm]

/-- Uniform norm bound `‖c_χ(n)‖ ≤ q` for every Dirichlet character `χ` mod `q`. -/
lemma norm_charTwistWeight_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖charTwistWeight q χ n‖ ≤ (q : ℝ) := by
  rw [charTwistWeight_eq_sum]
  calc ‖∑ u : ZMod q, χ u * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ))‖
    _ ≤ ∑ u : ZMod q, ‖χ u * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _u : ZMod q, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        rw [norm_mul, Complex.norm_exp]
        have hre : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero, mul_one]
        by_cases hu : IsUnit u
        · have hpow : (χ u) ^ Fintype.card (ZMod q)ˣ = 1 := by
            obtain ⟨u', rfl⟩ := hu
            rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
          have hnorm_pow : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
            rw [← norm_pow, hpow, norm_one]
          exact le_of_eq (pow_eq_one_iff_of_nonneg (norm_nonneg _)
            Fintype.card_pos.ne' |>.mp hnorm_pow)
        · rw [MulChar.map_nonunit χ hu, norm_zero]
          exact zero_le_one
    _ = (q : ℝ) := by simp [ZMod.card]

lemma HasPolyGrowth.charTwist {A : ℕ → ℂ} (hA : HasPolyGrowth A)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    HasPolyGrowth (fun n => charTwistWeight q χ n * A n) :=
  hA.mul_bounded ⟨(q : ℝ), Nat.cast_nonneg q, norm_charTwistWeight_le q χ⟩

/-- Periodicity of `fourierCuspSeries A ∣[k] transGL (a / q)` with respect to `a mod q`. -/
lemma fourierCuspSeries_slash_transGL_zmod_eq (A : ℕ → ℂ) (k : ℤ)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    fourierCuspSeries A ∣[k] transGL ((a : ℝ) / (q : ℝ)) =
      fourierCuspSeries A ∣[k] transGL ((((a : ZMod q).val : ℝ)) / (q : ℝ)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdvd : (q : ℤ) ∣ (a - ((a : ZMod q).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨m, hm⟩ := hdvd
  have hsplit : (a : ℝ) / (q : ℝ) = (m : ℝ) + ((a : ZMod q).val : ℝ) / (q : ℝ) := by
    have haR : (a : ℝ) = (q : ℝ) * (m : ℝ) + ((a : ZMod q).val : ℝ) := by
      have haZ : a = (q : ℤ) * m + ((a : ZMod q).val : ℤ) := by linarith
      exact_mod_cast haZ
    rw [haR, add_div, mul_div_cancel_left₀ _ hqR_ne]
  rw [hsplit, transGL_add, SlashAction.slash_mul, fourierCuspSeries_slash_transGL]

/-- Expansion of the character-twisted Fourier series as a finite `ZMod q` translation sum. -/
lemma fourierCuspSeries_charTwist_eq {A : ℕ → ℂ} (hA : HasPolyGrowth A) (k : ℤ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    fourierCuspSeries (fun n => charTwistWeight q χ n * A n) =
      ∑ u : ZMod q, χ u • (fourierCuspSeries A ∣[k] transGL ((u.val : ℝ) / (q : ℝ))) := by
  ext τ
  rw [Finset.sum_apply]
  have hterm_slash : ∀ u : ZMod q,
      (fourierCuspSeries A ∣[k] transGL ((u.val : ℝ) / (q : ℝ))) τ =
        ∑' n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * fourierCuspTerm A n (τ : ℂ) := by
    intro u
    rw [slash_apply_of_det_eq_one (transGL_det _)]
    have hpos : 0 < (transGL ((u.val : ℝ) / (q : ℝ))).det.val := by
      rw [transGL_det]; exact zero_lt_one
    have hdenom : denom (transGL ((u.val : ℝ) / (q : ℝ))) τ = 1 := by
      dsimp [denom]
      change (((transGL ((u.val : ℝ) / (q : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) *
        (τ : ℂ) + (((transGL ((u.val : ℝ) / (q : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ) = 1
      simp
    have hsmul : ((transGL ((u.val : ℝ) / (q : ℝ)) • τ : ℍ) : ℂ) =
        (τ : ℂ) + (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
      rw [coe_smul_of_det_pos hpos, hdenom, div_one]
      dsimp [num]
      change (((transGL ((u.val : ℝ) / (q : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) *
        (τ : ℂ) + (((transGL ((u.val : ℝ) / (q : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) =
        (τ : ℂ) + (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)
      simp
    rw [hdenom, one_zpow, mul_one]
    dsimp [fourierCuspSeries, fourierCuspTerm]
    congr 1
    ext n
    rw [hsmul]
    have hex : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        ((τ : ℂ) + (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (τ : ℂ) := by ring
    rw [hex, Complex.exp_add]
    ring
  have hsummable_u : ∀ u : ZMod q,
      Summable (fun n : ℕ => χ u * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * fourierCuspTerm A n (τ : ℂ))) := by
    intro u
    have hbase := fourierCuspTerm_summable hA τ.im_pos
    refine Summable.of_norm_bounded (hbase.norm.mul_left ‖χ u‖) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, one_mul]
  have h_rhs : (∑ u : ZMod q, (χ u • (fourierCuspSeries A ∣[k] transGL ((u.val : ℝ) / (q : ℝ)))) τ) =
      ∑' n : ℕ, ∑ u : ZMod q, χ u * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * fourierCuspTerm A n (τ : ℂ)) := by
    calc (∑ u : ZMod q, (χ u • (fourierCuspSeries A ∣[k] transGL ((u.val : ℝ) / (q : ℝ)))) τ)
      _ = ∑ u : ZMod q, ∑' n : ℕ, χ u * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * fourierCuspTerm A n (τ : ℂ)) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Pi.smul_apply, smul_eq_mul, hterm_slash u, ← tsum_mul_left]
      _ = ∑' n : ℕ, ∑ u : ZMod q, χ u * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * fourierCuspTerm A n (τ : ℂ)) :=
          (Summable.tsum_finsetSum (fun u _ => hsummable_u u)).symm
  rw [h_rhs]
  dsimp [fourierCuspSeries]
  congr 1
  ext n
  dsimp [fourierCuspTerm]
  rw [charTwistWeight_eq_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => by ring)

/-- For squarefree `N`, `N₁ = N / gcd(N, q)` is always coprime to `q`. -/
lemma coprime_div_gcd_of_squarefree {N : ℕ} (hsf : Squarefree N) (q : ℕ) :
    Nat.Coprime (N / Nat.gcd N q) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h_ne
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd h_ne
  have hp_N₁ : p ∣ N / Nat.gcd N q := hp_dvd.trans (Nat.gcd_dvd_left _ _)
  have hp_q : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right _ _)
  have hN_split : (N / Nat.gcd N q) * Nat.gcd N q = N :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left N q)
  have hp_N : p ∣ N := by
    rw [← hN_split]; exact dvd_mul_of_dvd_left hp_N₁ _
  have hp_N₂ : p ∣ Nat.gcd N q := Nat.dvd_gcd hp_N hp_q
  have hp_sq : p * p ∣ N := by
    rw [← hN_split]; exact mul_dvd_mul hp_N₁ hp_N₂
  exact hp_prime.not_isUnit (hsf p hp_sq)

lemma smul_slash_of_det_pos {k : ℤ} {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (c : ℂ) (f : ℍ → ℂ) :
    (c • f) ∣[k] g = c • (f ∣[k] g) := by
  rw [ModularForm.smul_slash]
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hg
  simp [σ, hg]

/-- **Dirichlet Character Orthogonality Recovery**: if every character-sum twist modulo `q`
(`q ≥ 1`) transforms under `frickeGL ((N / gcd(N, q)) * q²)` to `(μ * χ⁻¹(-(N / gcd(N, q))))`
times the inverse-character twist, then `fourierCuspSeries A` transforms under every
`smallDenomElem N hN q hq a b` (`(N / gcd(N, q)) * a * b ≡ -1 (mod q)`) with eigenvalue `μ`. -/
theorem smallDenomElem_slash_of_charTwist_fricke
    {N : ℕ} (hN : 0 < N) {A : ℕ → ℂ} (hA : HasPolyGrowth A) {k : ℤ}
    {q : ℕ} (hq : 0 < q) {μ : ℂ}
    (hfricke :
      letI : NeZero q := ⟨hq.ne'⟩
      let N₁ := N / Nat.gcd N q
      have hN₁_pos : 0 < N₁ :=
        Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
      have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq hq)
      ∀ χ : DirichletCharacter ℂ q,
        fourierCuspSeries (fun n => charTwistWeight q χ n * A n) ∣[k] frickeGL (N₁ * (q * q)) hM_pos =
          (μ * χ⁻¹ (-(N₁ : ZMod q))) •
            fourierCuspSeries (fun n => charTwistWeight q χ⁻¹ n * A n))
    (a b : ℤ) (hcong : (q : ℤ) ∣ (-1 - ((N / Nat.gcd N q : ℕ) : ℤ) * a * b)) :
    fourierCuspSeries A ∣[k] smallDenomElem N hN q hq a b = μ • fourierCuspSeries A := by
  let _hq_nz : NeZero q := ⟨hq.ne'⟩
  have _hexp_nz : NeZero ((Monoid.exponent (ZMod q)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  set N₁ : ℕ := N / Nat.gcd N q
  have hN₁_pos : 0 < N₁ :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
  have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq hq)
  set wM : GL (Fin 2) ℝ := frickeGL (N₁ * (q * q)) hM_pos
  have hwM_det : 0 < wM.det.val := by dsimp [wM]; rw [frickeGL_det]; exact zero_lt_one
  set u₀ : ZMod q := (a : ZMod q)
  set v₀ : ZMod q := (b : ZMod q)
  -- Congruence `N₁ * a * b ≡ -1 (mod q)` in `ZMod q`
  have hmod_zero : ((-1 - (N₁ : ℤ) * a * b : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hcong
  have hprod_one : (-(N₁ : ZMod q) * v₀) * u₀ = 1 := by
    have h1 : (-1 : ZMod q) - (N₁ : ZMod q) * u₀ * v₀ = 0 := by
      dsimp [u₀, v₀]; simpa using hmod_zero
    linear_combination h1
  have hu₀_unit : IsUnit u₀ :=
    IsUnit.of_mul_eq_one (-(N₁ : ZMod q) * v₀) (by linear_combination hprod_one)
  have hv₀_unit : IsUnit v₀ :=
    IsUnit.of_mul_eq_one (-(N₁ : ZMod q) * u₀) (by linear_combination hprod_one)
  have hN₁_neg_unit : IsUnit (-(N₁ : ZMod q)) :=
    IsUnit.of_mul_eq_one (v₀ * u₀) (by linear_combination hprod_one)
  have hu₀_inv : u₀⁻¹ = -(N₁ : ZMod q) * v₀ := by
    have h1 := congr_arg (· * u₀⁻¹) hprod_one
    have hu₀_mul_inv : u₀ * u₀⁻¹ = 1 := by
      rw [mul_comm]; exact (ZMod.inv_mul_eq_one_of_isUnit hu₀_unit u₀).mpr rfl
    rw [mul_assoc, hu₀_mul_inv, mul_one, one_mul] at h1
    exact h1.symm
  -- Average the Fricke slash identity against `χ(u₀⁻¹)` over all `χ : DirichletCharacter ℂ q`
  have havg :
      ∑ χ : DirichletCharacter ℂ q,
        (χ u₀⁻¹) • (fourierCuspSeries (fun n => charTwistWeight q χ n * A n) ∣[k] wM) =
      ∑ χ : DirichletCharacter ℂ q,
        (χ u₀⁻¹ * (μ * χ⁻¹ (-(N₁ : ZMod q)))) •
          fourierCuspSeries (fun n => charTwistWeight q χ⁻¹ n * A n) := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    dsimp [wM, N₁]
    rw [hfricke χ, smul_smul]
  have horth_sum : ∀ (w : ZMod q), IsUnit w →
      (∑ χ : DirichletCharacter ℂ q,
        (χ w⁻¹) • fourierCuspSeries (fun n => charTwistWeight q χ n * A n)) =
      (q.totient : ℂ) • (fourierCuspSeries A ∣[k] transGL ((w.val : ℝ) / (q : ℝ))) := by
    intro w hw
    simp_rw [fourierCuspSeries_charTwist_eq hA k q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hw]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Evaluate LHS by swapping finite sums and applying `horth_sum`
  have hLHS :
      (∑ χ : DirichletCharacter ℂ q,
        (χ u₀⁻¹) • (fourierCuspSeries (fun n => charTwistWeight q χ n * A n) ∣[k] wM)) =
      (q.totient : ℂ) • ((fourierCuspSeries A ∣[k] transGL ((u₀.val : ℝ) / (q : ℝ))) ∣[k] wM) := by
    have h1 :
        (∑ χ : DirichletCharacter ℂ q,
          (χ u₀⁻¹) • (fourierCuspSeries (fun n => charTwistWeight q χ n * A n) ∣[k] wM)) =
        (∑ χ : DirichletCharacter ℂ q,
          (χ u₀⁻¹) • fourierCuspSeries (fun n => charTwistWeight q χ n * A n)) ∣[k] wM := by
      rw [SlashAction.sum_slash]
      refine Finset.sum_congr rfl (fun χ _ => (smul_slash_of_det_pos hwM_det _ _).symm)
    rw [h1, horth_sum u₀ hu₀_unit, smul_slash_of_det_pos hwM_det]
  -- Evaluate RHS by simplifying `χ(u₀⁻¹) * χ⁻¹(-N₁) = (χ⁻¹)(v₀⁻¹)` and reindexing `χ ↦ χ⁻¹`
  have hchar_id : ∀ χ : DirichletCharacter ℂ q,
      χ u₀⁻¹ * (μ * χ⁻¹ (-(N₁ : ZMod q))) = μ * (χ⁻¹) v₀⁻¹ := by
    intro χ
    rw [hu₀_inv, map_mul]
    have hcancel : χ (-(N₁ : ZMod q)) * χ⁻¹ (-(N₁ : ZMod q)) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hN₁_neg_unit]
    have hv_inv : χ v₀ = (χ⁻¹) v₀⁻¹ := by
      have hprod_v : (χ⁻¹) v₀⁻¹ * (χ⁻¹) v₀ = 1 := by
        rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hv₀_unit v₀).mpr rfl, map_one]
      have hprod_v' : χ v₀ * (χ⁻¹) v₀ = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hv₀_unit]
      have h_ne : (χ⁻¹) v₀ ≠ 0 := fun h0 => by simp [h0] at hprod_v'
      exact mul_right_cancel₀ h_ne (hprod_v'.trans hprod_v.symm)
    calc (χ (-(N₁ : ZMod q)) * χ v₀) * (μ * χ⁻¹ (-(N₁ : ZMod q)))
      _ = μ * (χ (-(N₁ : ZMod q)) * χ⁻¹ (-(N₁ : ZMod q))) * χ v₀ := by ring
      _ = μ * χ v₀ := by rw [hcancel, mul_one]
      _ = μ * (χ⁻¹) v₀⁻¹ := by rw [hv_inv]
  have hRHS :
      (∑ χ : DirichletCharacter ℂ q,
        (χ u₀⁻¹ * (μ * χ⁻¹ (-(N₁ : ZMod q)))) •
          fourierCuspSeries (fun n => charTwistWeight q χ⁻¹ n * A n)) =
      ((q.totient : ℂ) * μ) • (fourierCuspSeries A ∣[k] transGL ((v₀.val : ℝ) / (q : ℝ))) := by
    simp_rw [hchar_id, ← smul_smul]
    rw [← Finset.smul_sum]
    have hbij :
        (∑ χ : DirichletCharacter ℂ q,
          ((χ⁻¹) v₀⁻¹) • fourierCuspSeries (fun n => charTwistWeight q χ⁻¹ n * A n)) =
        (∑ ψ : DirichletCharacter ℂ q,
          (ψ v₀⁻¹) • fourierCuspSeries (fun n => charTwistWeight q ψ n * A n)) :=
      Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ q)) _ _ (fun _ => rfl)
    rw [hbij, horth_sum v₀ hv₀_unit, smul_smul, mul_comm, smul_smul]
  rw [hLHS, hRHS] at havg
  -- Cancel `q.totient ≠ 0` and apply `transGL (-(b / q))` on the right
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hslash_eq :
      (fourierCuspSeries A ∣[k] transGL ((u₀.val : ℝ) / (q : ℝ))) ∣[k] wM =
        μ • (fourierCuspSeries A ∣[k] transGL ((v₀.val : ℝ) / (q : ℝ))) := by
    ext τ
    have hτ := congr_fun havg τ
    simp only [Pi.smul_apply, smul_eq_mul] at hτ ⊢
    exact mul_left_cancel₀ htot_ne (by linear_combination hτ)
  dsimp [u₀, v₀] at hslash_eq
  rw [← fourierCuspSeries_slash_transGL_zmod_eq A k hq a,
    ← fourierCuspSeries_slash_transGL_zmod_eq A k hq b] at hslash_eq
  have htrans_det : 0 < (transGL (-(b : ℝ) / (q : ℝ))).det.val := by
    rw [transGL_det]; exact zero_lt_one
  have hfinal := congr_arg (fun f : ℍ → ℂ => f ∣[k] transGL (-(b : ℝ) / (q : ℝ))) hslash_eq
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
    smul_slash_of_det_pos htrans_det, ← SlashAction.slash_mul, ← transGL_add] at hfinal
  have hzero : (b : ℝ) / (q : ℝ) + -(b : ℝ) / (q : ℝ) = 0 := by ring
  have htrans0 : transGL (0 : ℝ) = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [transGL]
  rw [hzero, htrans0, SlashAction.slash_one, ← mul_assoc] at hfinal
  exact hfinal

/-- **Forward Necessity of Character-Twist Fricke Slash**: for squarefree `N`, if
`fourierCuspSeries A ∣[k] smallDenomElem N hN q hq a b = μ • fourierCuspSeries A` holds whenever
`(N / gcd(N, q)) * a * b ≡ -1 (mod q)`, then every character-sum twist modulo `q` satisfies the
Fricke slash relation at reduced conductor `(N / gcd(N, q)) * q²`. -/
theorem charTwist_fricke_of_smallDenomElem_slash
    {N : ℕ} (hN : 0 < N) (hsf : Squarefree N)
    {A : ℕ → ℂ} (hA : HasPolyGrowth A) {k : ℤ}
    {q : ℕ} (hq : 0 < q) [NeZero q] {μ : ℂ}
    (hsmall : ∀ a b : ℤ,
      (q : ℤ) ∣ (-1 - ((N / Nat.gcd N q : ℕ) : ℤ) * a * b) →
      fourierCuspSeries A ∣[k] smallDenomElem N hN q hq a b = μ • fourierCuspSeries A)
    (χ : DirichletCharacter ℂ q) :
    let N₁ := N / Nat.gcd N q
    have hN₁_pos : 0 < N₁ :=
      Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
    have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq hq)
    fourierCuspSeries (fun n => charTwistWeight q χ n * A n) ∣[k] frickeGL (N₁ * (q * q)) hM_pos =
      (μ * χ⁻¹ (-(N₁ : ZMod q))) •
        fourierCuspSeries (fun n => charTwistWeight q χ⁻¹ n * A n) := by
  dsimp only
  set N₁ : ℕ := N / Nat.gcd N q
  have hN₁_pos : 0 < N₁ :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
  have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq hq)
  set wM : GL (Fin 2) ℝ := frickeGL (N₁ * (q * q)) hM_pos
  have hwM_det : 0 < wM.det.val := by dsimp [wM]; rw [frickeGL_det]; exact zero_lt_one
  have hcop : Nat.Coprime N₁ q := coprime_div_gcd_of_squarefree hsf q
  have hN₁_unit : IsUnit (N₁ : ZMod q) := (ZMod.isUnit_iff_coprime N₁ q).mpr hcop
  have hnegN₁_unit : IsUnit (-(N₁ : ZMod q)) := hN₁_unit.neg
  obtain ⟨uN, huN⟩ := hnegN₁_unit
  -- Restrict any character-weighted `ZMod q` sum to the unit group `(ZMod q)ˣ`
  have hsum_units : ∀ (ψ : DirichletCharacter ℂ q) (G : ZMod q → (ℍ → ℂ)),
      (∑ u : ZMod q, ψ u • G u) = ∑ u : (ZMod q)ˣ, ψ (u : ZMod q) • G (u : ZMod q) := by
    intro ψ G
    rw [← Finset.sum_image (f := fun x : ZMod q => ψ x • G x)
      (s := (Finset.univ : Finset (ZMod q)ˣ)) (g := Units.val)
      (fun _ _ _ _ h => Units.ext h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
    have hnot : ¬ IsUnit x := by
      intro hx_u
      rcases hx_u with ⟨u, rfl⟩
      exact hx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    simp [MulChar.map_nonunit ψ hnot]
  let φ : (ZMod q)ˣ ≃ (ZMod q)ˣ :=
    (Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft uN⁻¹)
  have hφ_val : ∀ u : (ZMod q)ˣ,
      ((φ u : (ZMod q)ˣ) : ZMod q) = ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) :=
    fun _ => rfl
  rw [fourierCuspSeries_charTwist_eq hA k q χ,
    fourierCuspSeries_charTwist_eq hA k q χ⁻¹,
    hsum_units χ, hsum_units χ⁻¹,
    SlashAction.sum_slash, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [smul_slash_of_det_pos hwM_det]
  set u_z : ZMod q := (u : ZMod q)
  set v_z : ZMod q := ((φ u : (ZMod q)ˣ) : ZMod q)
  have hprod_mod : (N₁ : ZMod q) * u_z * v_z = -1 := by
    have huN_inv : (-(N₁ : ZMod q)) * ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← huN, Units.mul_inv]
    have hu_inv : u_z * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv u
    calc (N₁ : ZMod q) * u_z * v_z
      _ = -((-(N₁ : ZMod q)) * ((uN⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            (u_z * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
          dsimp [v_z]; rw [hφ_val]; ring
      _ = -1 := by rw [huN_inv, hu_inv, mul_one]
  have hcong : (q : ℤ) ∣ (-1 - (N₁ : ℤ) * (u_z.val : ℤ) * (v_z.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination -hprod_mod
  have hstep := hsmall (u_z.val : ℤ) (v_z.val : ℤ) hcong
  have htrans_det : 0 < (transGL ((v_z.val : ℝ) / (q : ℝ))).det.val := by
    rw [transGL_det]; exact zero_lt_one
  have hstep' := congr_arg (fun f : ℍ → ℂ => f ∣[k] transGL ((v_z.val : ℝ) / (q : ℝ))) hstep
  dsimp only [smallDenomElem] at hstep'
  rw [SlashAction.slash_mul, SlashAction.slash_mul, ← SlashAction.slash_mul,
    ← transGL_add, smul_slash_of_det_pos htrans_det] at hstep'
  have hzero : -((v_z.val : ℤ) : ℝ) / (q : ℝ) + (v_z.val : ℝ) / (q : ℝ) = 0 := by
    push_cast; ring
  have htrans0 : transGL (0 : ℝ) = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [transGL]
  rw [hzero, htrans0, SlashAction.slash_one] at hstep'
  have hu_cast : (((u_z.val : ℤ) : ℝ) / (q : ℝ)) = (u_z.val : ℝ) / (q : ℝ) := by
    push_cast; rfl
  rw [hu_cast] at hstep'
  change χ u_z • ((fourierCuspSeries A ∣[k] transGL ((u_z.val : ℝ) / (q : ℝ))) ∣[k] wM) =
    (μ * χ⁻¹ (-(N₁ : ZMod q))) • (χ⁻¹ v_z •
      (fourierCuspSeries A ∣[k] transGL ((v_z.val : ℝ) / (q : ℝ))))
  rw [hstep', smul_smul, smul_smul]
  congr 1
  dsimp [v_z]
  rw [hφ_val, map_mul]
  have h_chi_uN : χ⁻¹ (-(N₁ : ZMod q)) * χ⁻¹ ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← huN, ← map_mul, Units.mul_inv, map_one]
  have h_chi_u : χ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = χ u_z := by
    have h1 : χ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * χ⁻¹ u_z = 1 := by
      dsimp [u_z]; rw [← map_mul, Units.inv_mul, map_one]
    have h2 : χ u_z * χ⁻¹ u_z = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Units.isUnit u)]
    have h_ne : χ⁻¹ u_z ≠ 0 := fun h0 => by simp [h0] at h2
    exact mul_right_cancel₀ h_ne (h1.trans h2.symm)
  calc χ u_z * μ
    _ = μ * (χ⁻¹ (-(N₁ : ZMod q)) * χ⁻¹ ((uN⁻¹ : (ZMod q)ˣ) : ZMod q)) * χ u_z := by
        rw [h_chi_uN, mul_one, mul_comm]
    _ = μ * χ⁻¹ (-(N₁ : ZMod q)) *
          (χ⁻¹ ((uN⁻¹ : (ZMod q)ˣ) : ZMod q) * χ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
        rw [h_chi_u]; ring

end TruthMines.SquarefreeSmallConductorConverse
