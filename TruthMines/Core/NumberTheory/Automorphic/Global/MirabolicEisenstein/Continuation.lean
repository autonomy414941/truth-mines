/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Mellin

/-! # Analytic continuation and the entire centered numerator -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global
/-- Constant-free Poisson symmetry of the double-difference Mirabolic theta series:
`(mirabolicCentered n Θ(Φ, g) a)(t) = (|t|^n |det g|)⁻¹ (mirabolicCentered n Θ(Φ̂, (g⁻¹)ᵀ) a⁻¹)(t⁻¹)`. -/
theorem mirabolicCentered_poisson {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (a t : Idele K) :
    mirabolicCentered n (mirabolicTheta Φ g) a t =
      (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
        mirabolicCentered n (mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g))
          a⁻¹ t⁻¹ := by
  let F := mirabolicTheta Φ g
  let G := mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)
  let u₀ := Φ 0
  let v₀ := vecFourier (Fin n) K Φ 0
  let D : ℂ := (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹
  let A : ℂ := (((Idele.moduleCharacter a) ^ n : ℝ) : ℂ)
  let T : ℂ := (((Idele.moduleCharacter t) ^ n : ℝ) : ℂ)
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (Idele.moduleCharacter_pos a) n).ne'
  have hT_ne : T ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (Idele.moduleCharacter_pos t) n).ne'
  have hp : ∀ w : Idele K,
      F w = (((Idele.moduleCharacter w) ^ n : ℝ) : ℂ)⁻¹ * D * (G w⁻¹ + v₀) - u₀ := by
    intro w
    have h1 := mirabolicTheta_poisson hΦ g w
    have h2 : (((Idele.moduleCharacter w) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
        (((Idele.moduleCharacter w) ^ n : ℝ) : ℂ)⁻¹ * D := by
      rw [Complex.ofReal_mul, mul_inv]
    rw [h2] at h1
    exact eq_sub_of_add_eq h1
  have hmc_at : (((Idele.moduleCharacter (a * t)) ^ n : ℝ) : ℂ) = A * T := by
    rw [map_mul, mul_pow, Complex.ofReal_mul]
  have hmc_a2t : (((Idele.moduleCharacter (a * (a * t))) ^ n : ℝ) : ℂ) = A * (A * T) := by
    rw [map_mul, map_mul, mul_pow, mul_pow, Complex.ofReal_mul, Complex.ofReal_mul]
  have hmc_ainv : (((Idele.moduleCharacter a⁻¹) ^ n : ℝ) : ℂ) = A⁻¹ := by
    rw [map_inv, inv_pow, Complex.ofReal_inv]
  have hinv1 : (a * t)⁻¹ = a⁻¹ * t⁻¹ := by
    rw [_root_.mul_inv_rev, mul_comm]
  have hinv2 : (a * (a * t))⁻¹ = a⁻¹ * (a⁻¹ * t⁻¹) := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, mul_comm (t⁻¹ * a⁻¹) a⁻¹,
      mul_comm t⁻¹ a⁻¹]
  change (F t - 1 * F (a * t)) - A * (F (a * t) - 1 * F (a * (a * t))) =
    (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ *
      ((G t⁻¹ - 1 * G (a⁻¹ * t⁻¹)) -
        (((Idele.moduleCharacter a⁻¹) ^ n : ℝ) : ℂ) *
          (G (a⁻¹ * t⁻¹) - 1 * G (a⁻¹ * (a⁻¹ * t⁻¹))))
  have hfac : (((Idele.moduleCharacter t) ^ n * (Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ = T⁻¹ * D := by
    rw [Complex.ofReal_mul, mul_inv]
  rw [hfac, hmc_ainv, hp t, hp (a * t), hp (a * (a * t)), hmc_at, hmc_a2t, hinv1, hinv2]
  dsimp only [T] at hT_ne ⊢
  field_simp [hA_ne, hT_ne]
  ring
/-- The centered mirabolic theta functions are a genuine instance of
the same idelic Mellin pair used for scalar Tate integrals, now at rank weight. -/
theorem mirabolicTatePair {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (g : AdelicGL n K) (a : Idele K) :
    Thesis.Tate.CenteredPair n (mirabolicCentered n (mirabolicTheta Φ g) a)
      (fun t => (determinantModulus n K g : ℂ)⁻¹ *
        mirabolicCentered n (mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹ t) := by
  intro t
  rw [mirabolicCentered_poisson hΦ, Complex.ofReal_mul, Complex.ofReal_pow, mul_inv, mul_assoc]

theorem integrable_mirabolicCentered_twist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    Integrable (Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
      χ ((n : ℂ) * s)) (Idele.classSlice K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty {x : Fin 0 → K // x ≠ 0} := ⟨fun x => x.property (Subsingleton.elim _ _)⟩
    have hzero : mirabolicTheta Φ g = 0 := by funext t; simp [mirabolicTheta]
    have hz : mirabolicCentered 0 (mirabolicTheta Φ g) a = 0 := by
      rw [hzero]
      funext t
      simp [mirabolicCentered, Thesis.Tate.centeredWeight, Thesis.Tate.diff]
    rw [hz]
    have hz' : Thesis.Tate.twist (0 : Idele K → ℂ) χ ((0 : ℂ) * s) = 0 := by
      funext t
      simp [Thesis.Tate.twist]
    simpa only [Nat.cast_zero, hz'] using (integrable_zero (Idele K) ℂ (Idele.classSlice K))
  · let D : ℂ := (determinantModulus n K g : ℂ)⁻¹
    let G := mirabolicCentered n (mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹
    have hperG := periodic_mirabolicCentered (n := n)
      (mirabolicTheta_periodic (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹
    apply (mirabolicTatePair hΦ g a).integrable χ
    · intro t x
      exact congrArg (D * ·) (hperG t x)
    · exact mirabolicCentered_halfPlane hn hΦ χ g a
    · intro z hz
      have hi := mirabolicCentered_halfPlane hn (vecFourier_mem hΦ) χ⁻¹ (Gn.tinv g) a⁻¹ z hz
      change Integrable (fun t => (D * G t) * χ⁻¹.zetaTwist z t) (Idele.classSlice K)
      change Integrable (fun t => G t * χ⁻¹.zetaTwist z t) (Idele.classSlice K) at hi
      simpa only [mul_assoc] using hi.const_mul D

theorem analyticAt_mirabolicCentered_zeta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ) s := by
  let m (t : Idele K) : ℝ := (Idele.moduleCharacter t) ^ n
  have hm_meas : Measurable m := (Idele.continuous_moduleCharacter.pow n).measurable
  have hm_pos : ∀ t : Idele K, 0 < m t := fun t => pow_pos (Idele.moduleCharacter_pos t) n
  let f (t : Idele K) : ℂ :=
    mirabolicCentered n (mirabolicTheta Φ g) a t * ↑(χ t)
  have htw_eq : ∀ z : ℂ,
      Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a) χ ((n : ℂ) * z) =
        fun t => f t * ((m t : ℝ) : ℂ) ^ z := by
    intro z
    funext t
    unfold Thesis.Tate.twist
    rw [CFT.Hecke.zetaTwist_apply]
    have hpow : ((Idele.moduleCharacter t : ℝ) : ℂ) ^ ((n : ℂ) * z) = ((m t : ℝ) : ℂ) ^ z := by
      simpa [m, Real.rpow_natCast] using
        Complex.cpow_mul_ofReal_nonneg (Idele.moduleCharacter_pos t).le (n : ℝ) z
    rw [hpow]
    dsimp only [f]
    ring
  have hint : ∀ z : ℂ, Integrable (fun t => f t * ((m t : ℝ) : ℂ) ^ z) (Idele.classSlice K) := by
    intro z
    rw [← htw_eq z]
    exact integrable_mirabolicCentered_twist hΦ χ g a z
  have hfn_eq : mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) χ =
      fun z => ∫ t, f t * ((m t : ℝ) : ℂ) ^ z ∂Idele.classSlice K := by
    funext z
    unfold mirabolicZeta Thesis.Tate.zeta
    rw [htw_eq z]
  rw [hfn_eq]
  exact Thesis.analyticAt_power_integral m hm_meas hm_pos f hint s

theorem analyticAt_mirabolicCompletedNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (mirabolicCompletedNum Φ χ g a) s := by
  unfold mirabolicCompletedNum
  have hdet_ne : (((Global.determinantModulus _ _) g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (determinantModulus_pos g).ne'
  have hcpow : AnalyticAt ℂ (fun z : ℂ => (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ z) s := by
    have heq : (fun z : ℂ => (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ z) =
        fun z => Complex.exp (Complex.log (((Global.determinantModulus _ _) g : ℝ) : ℂ) * z) := by
      funext z
      exact Complex.cpow_def_of_ne_zero hdet_ne z
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  exact hcpow.mul (analyticAt_mirabolicCentered_zeta hΦ χ g a s)

/-- Exact global functional equation of the entire numerator `mirabolicCompletedNum`:
`mirabolicCompletedNum Φ χ g a s = mirabolicCompletedNum Φ̂ χ⁻¹ (g⁻¹)ᵀ a⁻¹ (1 - s)`
for every `s ∈ ℂ`. -/
theorem mirabolicCompletedNum_functional_equation {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) (s : ℂ) :
    mirabolicCompletedNum Φ χ g a s =
      mirabolicCompletedNum (vecFourier (Fin n) K Φ) χ⁻¹ (Gn.tinv g) a⁻¹ (1 - s) := by
  let D : ℂ := (determinantModulus n K g : ℂ)⁻¹
  let G := mirabolicCentered n (mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹
  have per := periodic_mirabolicCentered (n := n)
    (mirabolicTheta_periodic (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹
  have hp : Idele.Periodic (fun t => D * G t) := fun t x => congrArg (D * ·) (per t x)
  have hz := (mirabolicTatePair hΦ g a).zeta_eq χ hp ((n : ℂ) * s)
  have hscalar (z : ℂ) : Thesis.Tate.zeta (fun t => D * G t) χ⁻¹ z =
      D * Thesis.Tate.zeta G χ⁻¹ z := by
    simp only [Thesis.Tate.zeta, Thesis.Tate.twist, mul_assoc, integral_const_mul]
  change _ = Thesis.Tate.zeta (fun t => D * G t) _ _ at hz
  rw [hscalar,show (n : ℂ)-(n : ℂ)*s = (n : ℂ)*(1-s) by ring] at hz
  have hdet_pos : 0 < (Global.determinantModulus _ _) g := determinantModulus_pos g
  have hdet_mod : (Global.determinantModulus _ _) (Gn.tinv g) = ((Global.determinantModulus _ _) g)⁻¹ := by
    exact determinantModulus_tinv g
  have hdet_cpow : (((Global.determinantModulus _ _) (Gn.tinv g) : ℝ) : ℂ) ^ (1 - s) =
      (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s * (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ := by
    rw [hdet_mod, mirabolicReal_cpow_eq_exp (inv_pos.mpr hdet_pos),
      mirabolicReal_cpow_eq_exp hdet_pos, Real.log_inv, Complex.ofReal_neg]
    have hexp_inv : (((Global.determinantModulus _ _) g : ℝ) : ℂ)⁻¹ =
        Complex.exp (-(Real.log ((Global.determinantModulus _ _) g) : ℂ)) := by
      rw [← Complex.ofReal_inv, ← Real.exp_log (inv_pos.mpr hdet_pos),
        Real.log_inv, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hexp_inv, ← Complex.exp_add]
    congr 1
    ring
  unfold mirabolicCompletedNum mirabolicZeta
  rw [hz,hdet_cpow]
  change _ * (D * _) = _ * D * _
  ring

end TruthMines.Core.NumberTheory.Automorphic.Global
