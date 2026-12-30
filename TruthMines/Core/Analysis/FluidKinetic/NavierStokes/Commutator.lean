module

public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.Galerkin
public import TruthMines.Core.Analysis.FluidKinetic.NavierStokes.VorticityBKM

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Gagliardo–Nirenberg Interpolation and `L^∞` Kato–Ponce Commutator Estimates

This module proves the integer-order periodic Kato–Ponce / commutator estimate on `𝕋³`
controlled by the exact velocity gradient supremum `‖∇ u‖_{L^∞}` (rather than the Wiener algebra
norm `‖∇ u‖_{ℱL¹}`), together with the resulting higher-order Galerkin energy differential
inequality, exponential Grönwall bound, and explicit uniform local lifespan lower bound for
3D periodic incompressible Navier–Stokes in `H^m(𝕋³)³` (`m ≥ 3`).

Main results:
* `norm_sq_hm_eq_multinomial`: exact multinomial decomposition of `‖f‖_{H^m}²` into `L²` norms
  of coordinate partial derivatives `∂^α f` (`|α| ≤ m`).
* `periodic_gagliardo_nirenberg`: for any smooth real periodic function `h` on `𝕋³`, `r ≥ 2`,
  `1 ≤ a ≤ r - 1`, and multi-index `μ` with `|μ| = a`,
  `‖∂^μ h‖_{L^{2r/a}} ≤ (2r - 1)^{a(r-a)/2} ‖h‖_{L^∞}^{1-a/r} (max_{|ν|=r} ‖∂^ν h‖_{L²})^{a/r}`,
  proved unconditionally via 1D periodic integration by parts and discrete log-convexity.
* `commutator_bound_galerkin`: for `m ≥ 3` and any `u ∈ GalerkinSpace N` lifted to
  `v = galerkinLift N u ∈ H^m(𝕋³)³`,
  `|Re ⟨galerkinLift N (galerkinConvCLM N u u), v⟩_{H^m}| ≤ commutatorConst m * gradInfNorm _ v * ‖v‖²`.
* `galerkin_hm_energy_ineq`, `galerkin_hm_gronwall`, `strongLifespan`, `galerkin_hm_local_bound`:
  uniform `N`- and `ν`-independent local `H^m` bound and `L²([0, T₀]; H^{m+1})` dissipation bound.
* `lerayConvHm` and `norm_inclusionVec_interp`: bounded bilinear convective operator
  `H^m × H^m → H^{m-1}` (`m ≥ 3`) and Fourier–Hölder Sobolev interpolation.

References:
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*,
  Comm. Pure Appl. Math. 41 (1988), 891–907.
* J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D
  Euler equations*, Comm. Math. Phys. 94 (1984), 61–66.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Ch. 3, §3.2.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic.NavierStokes

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace
open TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Filter Topology


private theorem memℓp_of_ne_finset_zero {r : ℝ} {s : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc : ∀ k, k ∉ s → c k = 0) :
    Memℓp (fun k => (sobolevWeight r k : ℂ) * c k) 2 :=
  (PeriodicSobolev.memℓp_weighted_iff r c).mpr <|
    summable_of_ne_finset_zero (s := s) fun k hk => by simp [hc k hk]

private theorem holder_continuous_torus3 {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : UnitAddTorus (Fin 3) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x : UnitAddTorus (Fin 3), f x * g x ≤
      (∫ x : UnitAddTorus (Fin 3), f x ^ p) ^ (1 / p) *
        (∫ x : UnitAddTorus (Fin 3), g x ^ q) ^ (1 / q) := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hfp_c : Continuous fun x => f x ^ p := hf.rpow_const fun _ => Or.inr hp.le
  have hgq_c : Continuous fun x => g x ^ q := hg.rpow_const fun _ => Or.inr hq.le
  have hfg_i : Integrable (fun x => f x * g x) volume :=
    integrableOn_univ.mp ((hf.mul hg).continuousOn.integrableOn_compact isCompact_univ)
  have hfp_i : Integrable (fun x => f x ^ p) volume :=
    integrableOn_univ.mp (hfp_c.continuousOn.integrableOn_compact isCompact_univ)
  have hgq_i : Integrable (fun x => g x ^ q) volume :=
    integrableOn_univ.mp (hgq_c.continuousOn.integrableOn_compact isCompact_univ)
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable
  have hL : ∫⁻ x : UnitAddTorus (Fin 3), ENNReal.ofReal (f x) * ENNReal.ofReal (g x) =
      ENNReal.ofReal (∫ x : UnitAddTorus (Fin 3), f x * g x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg_i (ae_of_all _ fun x => mul_nonneg (hf0 x) (hg0 x))]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (hf0 x)).symm
  have hR1 : (∫⁻ x : UnitAddTorus (Fin 3), ENNReal.ofReal (f x) ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∫ x : UnitAddTorus (Fin 3), f x ^ p) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p) (by positivity),
        ofReal_integral_eq_lintegral_ofReal hfp_i (ae_of_all _ fun x => Real.rpow_nonneg (hf0 x) p)]
    congr 1; exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hf0 x) hp.le
  have hR2 : (∫⁻ x : UnitAddTorus (Fin 3), ENNReal.ofReal (g x) ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∫ x : UnitAddTorus (Fin 3), g x ^ q) ^ (1 / q)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hg0 x) q) (by positivity),
        ofReal_integral_eq_lintegral_ofReal hgq_i (ae_of_all _ fun x => Real.rpow_nonneg (hg0 x) q)]
    congr 1; exact lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hg0 x) hq.le
  simp only [Pi.mul_apply] at hh
  rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p) _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf0 x) p) _)
    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hg0 x) q) _))).mp hh

/-! ## Multi-Indices, Multinomial `H^m` Norm Identity, and Gradient Seminorm -/

/-- Order `|α| = α 0 + α 1 + α 2` of a 3D multi-index. -/
def multiOrder (α : Fin 3 → ℕ) : ℕ := α 0 + α 1 + α 2

/-- Finite set of all 3D multi-indices `α` with `|α| ≤ m`. -/
def multiIdxFinset (m : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.range (m + 1)).filter fun α => multiOrder α ≤ m

theorem mem_multiIdxFinset {m : ℕ} {α : Fin 3 → ℕ} :
    α ∈ multiIdxFinset m ↔ multiOrder α ≤ m := by
  simp only [multiIdxFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  unfold multiOrder at h
  fin_cases i
  · change α 0 < m + 1; omega
  · change α 1 < m + 1; omega
  · change α 2 < m + 1; omega

/-- Finite set of all 3D multi-indices `α` with `|α| = r`. -/
def multiIdxEq (r : ℕ) : Finset (Fin 3 → ℕ) :=
  (multiIdxFinset r).filter fun α => multiOrder α = r

theorem mem_multiIdxEq {r : ℕ} {α : Fin 3 → ℕ} :
    α ∈ multiIdxEq r ↔ multiOrder α = r := by
  simp only [multiIdxEq, Finset.mem_filter, mem_multiIdxFinset]
  omega

/-- Multinomial coefficient `m! / (α₀! α₁! α₂! (m - |α|)!)` in `(1 + ξ₀² + ξ₁² + ξ₂²)^m`. -/
def multCoeff (m : ℕ) (α : Fin 3 → ℕ) : ℕ :=
  m.choose (multiOrder α) * (multiOrder α).choose (α 0) * (α 1 + α 2).choose (α 1)

theorem multCoeff_pos {m : ℕ} {α : Fin 3 → ℕ} (hα : multiOrder α ≤ m) :
    0 < multCoeff m α := by
  dsimp only [multiOrder] at hα
  unfold multCoeff multiOrder
  refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_
  · exact Nat.choose_pos hα
  · exact Nat.choose_pos (by omega)
  · exact Nat.choose_pos (by omega)

theorem sum_multCoeff_pow (m : ℕ) (a b c : ℝ) :
    (1 + (a ^ 2 + b ^ 2 + c ^ 2)) ^ m =
      ∑ α ∈ multiIdxFinset m,
        (multCoeff m α : ℝ) * (a ^ (2 * α 0) * b ^ (2 * α 1) * c ^ (2 * α 2)) := by
  have hinner : ∀ r : ℕ,
      (a ^ 2 + b ^ 2 + c ^ 2) ^ r =
        ∑ α ∈ multiIdxEq r,
          ((r.choose (α 0) * (α 1 + α 2).choose (α 1) : ℕ) : ℝ) *
            (a ^ (2 * α 0) * b ^ (2 * α 1) * c ^ (2 * α 2)) := by
    intro r
    rw [show a ^ 2 + b ^ 2 + c ^ 2 = a ^ 2 + (b ^ 2 + c ^ 2) by ring, add_pow]
    calc ∑ k ∈ Finset.range (r + 1), (a ^ 2) ^ k * (b ^ 2 + c ^ 2) ^ (r - k) * (r.choose k : ℝ)
        = ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r - k + 1),
            ((r.choose k * (r - k).choose l : ℕ) : ℝ) *
              (a ^ (2 * k) * b ^ (2 * l) * c ^ (2 * (r - k - l))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [add_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [← pow_mul, Nat.cast_mul]; ring
      _ = ∑ α ∈ multiIdxEq r,
            ((r.choose (α 0) * (α 1 + α 2).choose (α 1) : ℕ) : ℝ) *
              (a ^ (2 * α 0) * b ^ (2 * α 1) * c ^ (2 * α 2)) := by
          have hsig : ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r - k + 1),
                ((r.choose k * (r - k).choose l : ℕ) : ℝ) *
                  (a ^ (2 * k) * b ^ (2 * l) * c ^ (2 * (r - k - l))) =
              ∑ p ∈ (Finset.range (r + 1)).sigma (fun k => Finset.range (r - k + 1)),
                ((r.choose p.1 * (r - p.1).choose p.2 : ℕ) : ℝ) *
                  (a ^ (2 * p.1) * b ^ (2 * p.2) * c ^ (2 * (r - p.1 - p.2))) :=
            (Finset.sum_sigma (Finset.range (r + 1)) (fun k => Finset.range (r - k + 1))
              (fun p => ((r.choose p.1 * (r - p.1).choose p.2 : ℕ) : ℝ) *
                (a ^ (2 * p.1) * b ^ (2 * p.2) * c ^ (2 * (r - p.1 - p.2))))).symm
          rw [hsig]
          let φ : (Σ k : ℕ, ℕ) → (Fin 3 → ℕ) := fun p => ![p.1, p.2, r - p.1 - p.2]
          refine Finset.sum_nbij' φ (fun α => ⟨α 0, α 1⟩) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            rw [mem_multiIdxEq]; dsimp only [multiOrder, φ]; simp; omega
          · intro α hα
            rw [mem_multiIdxEq] at hα; unfold multiOrder at hα
            simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · intro p _
            cases p; simp [φ]
          · intro α hα
            rw [mem_multiIdxEq] at hα; unfold multiOrder at hα
            funext i; fin_cases i <;> (simp [φ]; try omega)
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            dsimp only [φ]
            have hadd : p.2 + (r - p.1 - p.2) = r - p.1 := by omega
            simp [hadd]
  rw [add_comm 1, add_pow]
  calc ∑ r ∈ Finset.range (m + 1), (a ^ 2 + b ^ 2 + c ^ 2) ^ r * 1 ^ (m - r) * (m.choose r : ℝ)
      = ∑ r ∈ Finset.range (m + 1), ∑ α ∈ multiIdxEq r,
          (multCoeff m α : ℝ) * (a ^ (2 * α 0) * b ^ (2 * α 1) * c ^ (2 * α 2)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [one_pow, mul_one, mul_comm, hinner r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [mem_multiIdxEq] at hα
        simp only [multCoeff, hα, Nat.cast_mul]; ring
    _ = ∑ α ∈ multiIdxFinset m,
          (multCoeff m α : ℝ) * (a ^ (2 * α 0) * b ^ (2 * α 1) * c ^ (2 * α 2)) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext α
          simp only [Finset.mem_biUnion, Finset.mem_range, mem_multiIdxEq, mem_multiIdxFinset]
          exact ⟨fun ⟨r, hr, hα⟩ => by omega, fun h => ⟨multiOrder α, by omega, rfl⟩⟩
        · intro r₁ _ r₂ _ hne
          change Disjoint (multiIdxEq r₁) (multiIdxEq r₂)
          rw [Finset.disjoint_left]
          intro α h1 h2
          rw [mem_multiIdxEq] at h1 h2
          exact hne (h1.symm.trans h2)

/-- Frequency symbol `(i ξ_k)^α` of the iterated partial derivative `∂^α`. -/
def multiSymbol (α : Fin 3 → ℕ) (k : Fin 3 → ℤ) : ℂ :=
  ∏ j : Fin 3, (Complex.I * (torusFreq k j : ℂ)) ^ (α j)

theorem norm_multiSymbol_sq (α : Fin 3 → ℕ) (k : Fin 3 → ℤ) :
    ‖multiSymbol α k‖ ^ 2 =
      (torusFreq k 0) ^ (2 * α 0) * (torusFreq k 1) ^ (2 * α 1) * (torusFreq k 2) ^ (2 * α 2) := by
  unfold multiSymbol
  rw [Fin.prod_univ_three, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have h1 : ∀ j : Fin 3, ‖Complex.I * (torusFreq k j : ℂ)‖ = |torusFreq k j| := fun j => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [h1, mul_pow, ← pow_mul, mul_comm (α _) 2, pow_mul, sq_abs]

theorem multiSymbol_zero (k : Fin 3 → ℤ) : multiSymbol 0 k = 1 := by
  simp [multiSymbol]

theorem multiSymbol_add (α β : Fin 3 → ℕ) (k : Fin 3 → ℤ) :
    multiSymbol (α + β) k = multiSymbol α k * multiSymbol β k := by
  simp only [multiSymbol, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem multiSymbol_single (j : Fin 3) (k : Fin 3 → ℤ) :
    multiSymbol (Pi.single j 1) k = Complex.I * (torusFreq k j : ℂ) := by
  unfold multiSymbol
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem conj_multiSymbol (α : Fin 3 → ℕ) (k : Fin 3 → ℤ) :
    conj (multiSymbol α k) = multiSymbol α (-k) := by
  unfold multiSymbol
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, torusFreq_neg, PiLp.neg_apply,
      Complex.ofReal_neg, neg_mul, mul_neg]

theorem norm_multiSymbol_le_sobolevWeight (α : Fin 3 → ℕ) (k : Fin 3 → ℤ) :
    ‖multiSymbol α k‖ ≤ sobolevWeight (multiOrder α) k := by
  have hsq : ‖multiSymbol α k‖ ^ 2 ≤ sobolevWeight (multiOrder α) k ^ 2 := by
    rw [norm_multiSymbol_sq, sobolevWeight_sq, Real.rpow_natCast]
    have hsum := sum_multCoeff_pow (multiOrder α) (torusFreq k 0) (torusFreq k 1) (torusFreq k 2)
    have hnorm : ‖torusFreq k‖ ^ 2 = (torusFreq k 0) ^ 2 + (torusFreq k 1) ^ 2 + (torusFreq k 2) ^ 2 := by
      rw [norm_torusFreq_sq, Fin.sum_univ_three]; simp [torusFreq_apply]
    rw [hnorm, hsum]
    have hmem : α ∈ multiIdxFinset (multiOrder α) := mem_multiIdxFinset.mpr le_rfl
    have hterm := Finset.single_le_sum
      (f := fun β => (multCoeff (multiOrder α) β : ℝ) *
        ((torusFreq k 0) ^ (2 * β 0) * (torusFreq k 1) ^ (2 * β 1) * (torusFreq k 2) ^ (2 * β 2)))
      (fun β _ => by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hev : ∀ x : ℝ, ∀ n : ℕ, 0 ≤ x ^ (2 * n) := fun x n => by rw [pow_mul]; positivity
        exact mul_nonneg (mul_nonneg (hev _ _) (hev _ _)) (hev _ _))
      hmem
    have hpos : (1 : ℝ) ≤ (multCoeff (multiOrder α) α : ℝ) := by
      exact_mod_cast multCoeff_pos le_rfl
    have hnn : 0 ≤ (torusFreq k 0) ^ (2 * α 0) * (torusFreq k 1) ^ (2 * α 1) * (torusFreq k 2) ^ (2 * α 2) := by
      have hev : ∀ x : ℝ, ∀ n : ℕ, 0 ≤ x ^ (2 * n) := fun x n => by rw [pow_mul]; positivity
      exact mul_nonneg (mul_nonneg (hev _ _) (hev _ _)) (hev _ _)
    calc _ ≤ (multCoeff (multiOrder α) α : ℝ) * _ := le_mul_of_one_le_left hnn hpos
      _ ≤ _ := hterm
  exact le_of_sq_le_sq hsq (sobolevWeight_nonneg _ _)

/-- Iterated spectral partial derivative `∂^α : H^s(𝕋³) →L[ℂ] H^t(𝕋³)` whenever
`t + |α| ≤ s`. -/
def iterPartialCLM {s t : ℝ} (α : Fin 3 → ℕ) (hst : t + (multiOrder α : ℝ) ≤ s) :
    PeriodicSobolev 3 s →L[ℂ] PeriodicSobolev 3 t :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        PeriodicSobolev.ofCoeff t (fun k => multiSymbol α k * f.coeff k) <| by
          rw [PeriodicSobolev.memℓp_weighted_iff]
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
            (PeriodicSobolev.summable_norm_sq f)
          rw [norm_mul, mul_pow]
          have hw : (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2 ≤
              (1 + ‖torusFreq k‖ ^ 2) ^ s := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_multiSymbol_le_sobolevWeight α k) 2
            rw [sobolevWeight_sq] at h1
            calc (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2
                ≤ (1 + ‖torusFreq k‖ ^ 2) ^ t * (1 + ‖torusFreq k‖ ^ 2) ^ (multiOrder α : ℝ) :=
                  mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _)
              _ = (1 + ‖torusFreq k‖ ^ 2) ^ (t + (multiOrder α : ℝ)) :=
                  (Real.rpow_add (one_add_norm_torusFreq_sq_pos k) t _).symm
              _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) hst
          exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
      map_add' := fun f g => PeriodicSobolev.ext_coeff fun k => by simp [mul_add]
      map_smul' := fun c f => PeriodicSobolev.ext_coeff fun k => by simp; ring }
    1
    (fun f => by
      rw [one_mul]
      have hsq : ‖PeriodicSobolev.ofCoeff t (fun k => multiSymbol α k * f.coeff k) (by
          rw [PeriodicSobolev.memℓp_weighted_iff]
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
            (PeriodicSobolev.summable_norm_sq f)
          rw [norm_mul, mul_pow]
          have hw : (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2 ≤
              (1 + ‖torusFreq k‖ ^ 2) ^ s := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_multiSymbol_le_sobolevWeight α k) 2
            rw [sobolevWeight_sq] at h1
            calc (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2
                ≤ (1 + ‖torusFreq k‖ ^ 2) ^ t * (1 + ‖torusFreq k‖ ^ 2) ^ (multiOrder α : ℝ) :=
                  mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _)
              _ = (1 + ‖torusFreq k‖ ^ 2) ^ (t + (multiOrder α : ℝ)) :=
                  (Real.rpow_add (one_add_norm_torusFreq_sq_pos k) t _).symm
              _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) hst
          exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hw (sq_nonneg _)))‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun k => ?_) (PeriodicSobolev.summable_norm_sq _)
          (PeriodicSobolev.summable_norm_sq f)
        rw [PeriodicSobolev.coeff_ofCoeff, norm_mul, mul_pow]
        have hw : (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2 ≤
            (1 + ‖torusFreq k‖ ^ 2) ^ s := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_multiSymbol_le_sobolevWeight α k) 2
          rw [sobolevWeight_sq] at h1
          calc (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2
              ≤ (1 + ‖torusFreq k‖ ^ 2) ^ t * (1 + ‖torusFreq k‖ ^ 2) ^ (multiOrder α : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _)
            _ = (1 + ‖torusFreq k‖ ^ 2) ^ (t + (multiOrder α : ℝ)) :=
                (Real.rpow_add (one_add_norm_torusFreq_sq_pos k) t _).symm
            _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s :=
                Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) hst
        exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
      exact le_of_sq_le_sq hsq (norm_nonneg f))

@[simp]
theorem coeff_iterPartialCLM {s t : ℝ} (α : Fin 3 → ℕ) (hst : t + (multiOrder α : ℝ) ≤ s)
    (f : PeriodicSobolev 3 s) (k : Fin 3 → ℤ) :
    (iterPartialCLM α hst f).coeff k = multiSymbol α k * f.coeff k :=
  PeriodicSobolev.coeff_ofCoeff _ _ _ k

theorem norm_iterPartialCLM_le {s t : ℝ} (α : Fin 3 → ℕ) (hst : t + (multiOrder α : ℝ) ≤ s)
    (f : PeriodicSobolev 3 s) :
    ‖iterPartialCLM α hst f‖ ≤ ‖f‖ := by
  have hsq : ‖iterPartialCLM α hst f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun k => ?_) (PeriodicSobolev.summable_norm_sq _)
      (PeriodicSobolev.summable_norm_sq f)
    rw [coeff_iterPartialCLM, norm_mul, mul_pow]
    have hw : (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2 ≤
        (1 + ‖torusFreq k‖ ^ 2) ^ s := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_multiSymbol_le_sobolevWeight α k) 2
      rw [sobolevWeight_sq] at h1
      calc (1 + ‖torusFreq k‖ ^ 2) ^ t * ‖multiSymbol α k‖ ^ 2
          ≤ (1 + ‖torusFreq k‖ ^ 2) ^ t * (1 + ‖torusFreq k‖ ^ 2) ^ (multiOrder α : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le _)
        _ = (1 + ‖torusFreq k‖ ^ 2) ^ (t + (multiOrder α : ℝ)) :=
            (Real.rpow_add (one_add_norm_torusFreq_sq_pos k) t _).symm
        _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s :=
            Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) hst
    exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  exact le_of_sq_le_sq hsq (norm_nonneg f)

theorem isRealValued_iterPartialCLM {s t : ℝ} (α : Fin 3 → ℕ) (hst : t + (multiOrder α : ℝ) ≤ s)
    {f : PeriodicSobolev 3 s} (hf : PeriodicSobolev.IsRealValued f) :
    PeriodicSobolev.IsRealValued (iterPartialCLM α hst f) := fun k => by
  rw [coeff_iterPartialCLM, coeff_iterPartialCLM, map_mul, conj_multiSymbol, hf k]

/-- Total wrapper for `∂^α : H^m(𝕋³) →L[ℂ] H^0(𝕋³)` (returning `0` when `|α| > m`). -/
def iterPartialHm (m : ℕ) (α : Fin 3 → ℕ) :
    PeriodicSobolev 3 m →L[ℂ] PeriodicSobolev 3 0 :=
  if h : multiOrder α ≤ m then
    iterPartialCLM (s := m) (t := 0) α (by rw [zero_add]; exact_mod_cast h)
  else 0

theorem coeff_iterPartialHm_of_le {m : ℕ} {α : Fin 3 → ℕ} (hα : multiOrder α ≤ m)
    (f : PeriodicSobolev 3 m) (k : Fin 3 → ℤ) :
    (iterPartialHm m α f).coeff k = multiSymbol α k * f.coeff k := by
  unfold iterPartialHm; rw [dite_eq_left hα, coeff_iterPartialCLM]

theorem norm_iterPartialHm_le (m : ℕ) (α : Fin 3 → ℕ) (f : PeriodicSobolev 3 m) :
    ‖iterPartialHm m α f‖ ≤ ‖f‖ := by
  unfold iterPartialHm
  split_ifs with h
  · exact norm_iterPartialCLM_le _ _ f
  · simp [norm_nonneg]

/-- Exact multinomial decomposition of the `H^m(𝕋³)` norm squared for `m : ℕ`. -/
theorem norm_sq_hm_eq_multinomial (m : ℕ) (f : PeriodicSobolev 3 m) :
    ‖f‖ ^ 2 = ∑ α ∈ multiIdxFinset m,
      (multCoeff m α : ℝ) * ‖iterPartialHm m α f‖ ^ 2 := by
  have hhas : ∀ α ∈ multiIdxFinset m,
      HasSum (fun k : Fin 3 → ℤ =>
        (multCoeff m α : ℝ) *
          ((torusFreq k 0) ^ (2 * α 0) * (torusFreq k 1) ^ (2 * α 1) * (torusFreq k 2) ^ (2 * α 2)) *
          ‖f.coeff k‖ ^ 2)
      ((multCoeff m α : ℝ) * ‖iterPartialHm m α f‖ ^ 2) := fun α hα => by
    have h := (PeriodicSobolev.hasSum_norm_sq_eq (iterPartialHm m α f)).mul_left (multCoeff m α : ℝ)
    refine h.congr_fun fun k => ?_
    rw [Real.rpow_zero, one_mul, coeff_iterPartialHm_of_le (mem_multiIdxFinset.mp hα),
        norm_mul, mul_pow, norm_multiSymbol_sq]
    ring
  have htot := hasSum_sum hhas
  rw [← htot.tsum_eq, PeriodicSobolev.norm_sq_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [Real.rpow_natCast, norm_torusFreq_sq, Fin.sum_univ_three]
  simp only [torusFreq_apply]
  rw [sum_multCoeff_pow m (2 * Real.pi * k 0) (2 * Real.pi * k 1) (2 * Real.pi * k 2),
      Finset.sum_mul]

/-- Exact multinomial decomposition of the `H^m(𝕋³)` Hermitian inner product. -/
theorem re_inner_hm_eq_multinomial (m : ℕ) (f g : PeriodicSobolev 3 m) :
    (⟪f, g⟫_ℂ).re = ∑ α ∈ multiIdxFinset m,
      (multCoeff m α : ℝ) * (⟪iterPartialHm m α f, iterPartialHm m α g⟫_ℂ).re := by
  have hhas : ∀ α ∈ multiIdxFinset m,
      HasSum (fun k : Fin 3 → ℤ =>
        (((multCoeff m α : ℝ) *
          ((torusFreq k 0) ^ (2 * α 0) * (torusFreq k 1) ^ (2 * α 1) * (torusFreq k 2) ^ (2 * α 2)) : ℝ) : ℂ) *
          conj (f.coeff k) * g.coeff k)
      ((multCoeff m α : ℂ) * ⟪iterPartialHm m α f, iterPartialHm m α g⟫_ℂ) := fun α hα => by
    have h := (PeriodicSobolev.hasSum_inner_eq (iterPartialHm m α f) (iterPartialHm m α g)).mul_left
      (multCoeff m α : ℂ)
    refine h.congr_fun fun k => ?_
    rw [Real.rpow_zero, Complex.ofReal_one, one_mul,
        coeff_iterPartialHm_of_le (mem_multiIdxFinset.mp hα),
        coeff_iterPartialHm_of_le (mem_multiIdxFinset.mp hα), map_mul]
    have hsq : conj (multiSymbol α k) * multiSymbol α k =
        (((torusFreq k 0) ^ (2 * α 0) * (torusFreq k 1) ^ (2 * α 1) * (torusFreq k 2) ^ (2 * α 2) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_multiSymbol_sq]
    calc (((multCoeff m α : ℝ) *
              ((torusFreq k 0) ^ (2 * α 0) * (torusFreq k 1) ^ (2 * α 1) * (torusFreq k 2) ^ (2 * α 2)) : ℝ) : ℂ) *
            conj (f.coeff k) * g.coeff k
        = (multCoeff m α : ℂ) * (conj (multiSymbol α k) * multiSymbol α k) *
            conj (f.coeff k) * g.coeff k := by rw [hsq]; push_cast; ring
      _ = (multCoeff m α : ℂ) *
            (conj (multiSymbol α k) * conj (f.coeff k) * (multiSymbol α k * g.coeff k)) := by ring
  have htot := hasSum_sum hhas
  have hceq : ⟪f, g⟫_ℂ = ∑ α ∈ multiIdxFinset m,
      (multCoeff m α : ℂ) * ⟪iterPartialHm m α f, iterPartialHm m α g⟫_ℂ := by
    rw [PeriodicSobolev.inner_eq_tsum, ← htot.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [Real.rpow_natCast, norm_torusFreq_sq, Fin.sum_univ_three]
    simp only [torusFreq_apply]
    rw [sum_multCoeff_pow m (2 * Real.pi * k 0) (2 * Real.pi * k 1) (2 * Real.pi * k 2),
        Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hceq, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

/-- Squared `H^{m+1}` gradient seminorm `‖∇ u‖_{H^m}² = ∑' k, ‖2π k‖² (1 + ‖2π k‖²)^m ∑_i |û_i(k)|²`. -/
def gradNormSqHm (m : ℕ) (u : PeriodicSobolevVec 3 m) : ℝ :=
  ∑' k : Fin 3 → ℤ,
    ‖torusFreq k‖ ^ 2 * (1 + ‖torusFreq k‖ ^ 2) ^ m * ∑ i : Fin 3, ‖(u i).coeff k‖ ^ 2

theorem gradNormSqHm_nonneg (m : ℕ) (u : PeriodicSobolevVec 3 m) : 0 ≤ gradNormSqHm m u :=
  tsum_nonneg fun _ => by positivity

theorem re_inner_galerkinStokesCLM_hm_self (m : ℕ) (N : ℕ)
    {u : PeriodicSobolevVec 3 0} (_hu : u ∈ GalerkinSpace N) :
    (⟪galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N u),
        galerkinLift N (s := 0) (t := m) u⟫_ℂ).re =
      gradNormSqHm m (galerkinLift N (s := 0) (t := m) u) := by
  let v := galerkinLift N (s := 0) (t := m) u
  have hhas : HasSum (fun k : Fin 3 → ℤ =>
      ∑ i : Fin 3, ‖torusFreq k‖ ^ 2 * (1 + ‖torusFreq k‖ ^ 2) ^ m * ‖(v i).coeff k‖ ^ 2)
      (⟪galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N u), v⟫_ℂ).re := by
    have hcomp : ∀ i : Fin 3, HasSum (fun k : Fin 3 → ℤ =>
        ‖torusFreq k‖ ^ 2 * (1 + ‖torusFreq k‖ ^ 2) ^ m * ‖(v i).coeff k‖ ^ 2)
        (⟪galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N u) i, v i⟫_ℂ).re := fun i => by
      have hc := (PeriodicSobolev.hasSum_inner_eq
        (galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N u) i) (v i)).map
        Complex.reCLM Complex.reCLM.continuous
      refine hc.congr_fun fun k => ?_
      rw [Function.comp_apply, Complex.reCLM_apply]
      have hst : (galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N u) i).coeff k =
          ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * (v i).coeff k := by
        rw [coeff_galerkinLift, coeff_galerkinLift]
        by_cases hk : k ∈ freqCube 3 N
        · simp only [hk, ↓reduceIte]
          change leraySymbol k (fun l => ((galerkinStokesCLM N u) l).coeff k) i = _
          have hrew : (fun l => ((galerkinStokesCLM N u) l).coeff k) =
              ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) • leraySymbol k (fun l => (u l).coeff k) := by
            funext l; simp [coeff_galerkinStokesCLM, hk]
          rw [hrew, leraySymbol_smul, leraySymbol_idem]
          rfl
        · simp [hk]
      rw [hst, map_mul, Complex.conj_ofReal, Real.rpow_natCast]
      have hprod : conj ((v i).coeff k) * (v i).coeff k = ((‖(v i).coeff k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hval : (((1 + ‖torusFreq k‖ ^ 2) ^ m : ℝ) : ℂ) *
              (((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * conj ((v i).coeff k)) * (v i).coeff k =
          ((‖torusFreq k‖ ^ 2 * (1 + ‖torusFreq k‖ ^ 2) ^ m * ‖(v i).coeff k‖ ^ 2 : ℝ) : ℂ) := by
        calc _ = (((‖torusFreq k‖ ^ 2 * (1 + ‖torusFreq k‖ ^ 2) ^ m : ℝ) : ℂ) *
                (conj ((v i).coeff k) * (v i).coeff k)) := by push_cast; ring
          _ = _ := by rw [hprod]; push_cast; ring
      rw [hval, Complex.ofReal_re]
    simpa only [PiLp.inner_apply, Complex.re_sum] using hasSum_sum fun i _ => hcomp i
  refine (hhas.congr_fun fun k => ?_).tsum_eq.symm
  rw [Finset.mul_sum]

/-! ## Elementary Periodic Gagliardo–Nirenberg Interpolation on `𝕋³` -/

/-- Discrete log-convexity inequality: if `c : ℕ → ℝ` is nonnegative and `c_a² ≤ c_{a-1} c_{a+1}`
for all `1 ≤ a ≤ r - 1`, then `c_a^r ≤ c_0^{r-a} c_r^a` for all `0 ≤ a ≤ r`. -/
theorem sq_le_mul_imp_pow_le {r : ℕ} {c : ℕ → ℝ} (hc_nn : ∀ k ≤ r, 0 ≤ c k)
    (hlog : ∀ a, 1 ≤ a → a ≤ r - 1 → (c a) ^ 2 ≤ c (a - 1) * c (a + 1))
    {a : ℕ} (ha : a ≤ r) :
    (c a) ^ r ≤ (c 0) ^ (r - a) * (c r) ^ a := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases har : a = r
  · subst har; simp
  by_cases hca : c a = 0
  · rw [hca, zero_pow (by omega : r ≠ 0)]
    exact mul_nonneg (pow_nonneg (hc_nn 0 (Nat.zero_le r)) _) (pow_nonneg (hc_nn r le_rfl) _)
  · have hpos_a : 0 < c a := lt_of_le_of_ne (hc_nn a ha) (Ne.symm hca)
    have hall_pos : ∀ k ≤ r, 0 < c k := by
      have hleft : ∀ d, d ≤ a → 0 < c (a - d) := by
        intro d hd
        induction d with
        | zero => simpa using hpos_a
        | succ d ih =>
          have h1 := ih (by omega)
          have hprev := hlog (a - d) (by omega) (by omega)
          by_cases h0 : c (a - d - 1) = 0
          · rw [h0, zero_mul] at hprev; nlinarith [sq_pos_of_pos h1]
          · have heq : a - (d + 1) = a - d - 1 := by omega
            rw [heq]; exact lt_of_le_of_ne (hc_nn _ (by omega)) (Ne.symm h0)
      have hright : ∀ d, a + d ≤ r → 0 < c (a + d) := by
        intro d hd
        induction d with
        | zero => simpa using hpos_a
        | succ d ih =>
          have h1 := ih (by omega)
          by_cases hd0 : d = 0
          · subst hd0
            have hprev := hlog a (by omega) (by omega)
            by_cases h0 : c (a + 1) = 0
            · rw [h0, mul_zero] at hprev; nlinarith [sq_pos_of_pos h1]
            · exact lt_of_le_of_ne (hc_nn _ (by omega)) (Ne.symm h0)
          · have hprev := hlog (a + d) (by omega) (by omega)
            by_cases h0 : c (a + d + 1) = 0
            · rw [h0, mul_zero] at hprev; nlinarith [sq_pos_of_pos h1]
            · have heq : a + (d + 1) = a + d + 1 := by omega
              rw [heq]; exact lt_of_le_of_ne (hc_nn _ (by omega)) (Ne.symm h0)
      intro k hk
      rcases le_total k a with hle | hge
      · have heq : a - (a - k) = k := Nat.sub_sub_self hle
        rw [← heq]; exact hleft (a - k) (Nat.sub_le a k)
      · have heq : a + (k - a) = k := Nat.add_sub_cancel' hge
        rw [← heq]; exact hright (k - a) (by omega)
    let d : ℕ → ℝ := fun k => Real.log (c k)
    have hstep : ∀ k, k + 1 ≤ r - 1 → d (k + 1) - d k ≤ d (k + 2) - d (k + 1) := by
      intro k hk
      have h1 := hlog (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at h1
      have h2 := Real.log_le_log (sq_pos_of_pos (hall_pos (k + 1) (by omega))) h1
      rw [Real.log_pow, Real.log_mul (hall_pos k (by omega)).ne' (hall_pos (k + 2) (by omega)).ne'] at h2
      push_cast at h2; dsimp only [d]; linarith
    have hmono : ∀ i j, i ≤ j → j < r → d (i + 1) - d i ≤ d (j + 1) - d j := by
      intro i j hij hj
      induction j with
      | zero => have : i = 0 := by omega
                subst this; exact le_rfl
      | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega) (by omega)).trans (hstep j (by omega))
    have havg1 : d a - d 0 ≤ (a : ℝ) * (d (a + 1) - d a) := by
      have hsum : d a - d 0 = ∑ k ∈ Finset.range a, (d (k + 1) - d k) :=
        (Finset.sum_range_sub d a).symm
      rw [hsum]
      calc ∑ k ∈ Finset.range a, (d (k + 1) - d k)
          ≤ ∑ _k ∈ Finset.range a, (d (a + 1) - d a) :=
            Finset.sum_le_sum fun k hk => hmono k a (Finset.mem_range.mp hk).le (by omega)
        _ = (a : ℝ) * (d (a + 1) - d a) := by simp [mul_sub]
    have havg2 : ((r - a : ℕ) : ℝ) * (d (a + 1) - d a) ≤ d r - d a := by
      have hsum : d r - d a = ∑ k ∈ Finset.range (r - a), (d (a + k + 1) - d (a + k)) := by
        have := Finset.sum_range_sub (fun k => d (a + k)) (r - a)
        simpa [Nat.add_sub_cancel' ha, add_assoc] using this.symm
      rw [hsum]
      calc ((r - a : ℕ) : ℝ) * (d (a + 1) - d a)
          = ∑ _k ∈ Finset.range (r - a), (d (a + 1) - d a) := by simp [mul_sub]
        _ ≤ ∑ k ∈ Finset.range (r - a), (d (a + k + 1) - d (a + k)) :=
            Finset.sum_le_sum fun k hk =>
              hmono a (a + k) (by omega) (by have := Finset.mem_range.mp hk; omega)
    have hlin : (r : ℝ) * d a ≤ ((r - a : ℕ) : ℝ) * d 0 + (a : ℝ) * d r := by
      have hr_eq : (r : ℝ) = (a : ℝ) + ((r - a : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_cancel' ha).symm
      have h1 := mul_le_mul_of_nonneg_left havg1 (by positivity : (0 : ℝ) ≤ (r - a : ℕ))
      have h2 := mul_le_mul_of_nonneg_left havg2 (by positivity : (0 : ℝ) ≤ a)
      have h3 : ((r - a : ℕ) : ℝ) * (d a - d 0) ≤ (a : ℝ) * (d r - d a) := by linarith
      rw [hr_eq]; linarith
    have hexp := Real.exp_le_exp.mpr hlin
    have hL : Real.exp ((r : ℝ) * d a) = (c a) ^ r := by
      rw [Real.exp_nat_mul, Real.exp_log (hall_pos a ha)]
    have hR : Real.exp (((r - a : ℕ) : ℝ) * d 0 + (a : ℝ) * d r) =
        (c 0) ^ (r - a) * (c r) ^ a := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (hall_pos 0 (Nat.zero_le r)), Real.exp_log (hall_pos r le_rfl)]
    rwa [hL, hR] at hexp

/-- Helper: `t ↦ |t|^{q-2} * t` is `C¹` for `q > 2` with derivative `(q - 1) * |t|^{q-2}`. -/
private theorem hasDerivAt_abs_rpow_mul {q : ℝ} (hq : 2 < q) (t : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ (q - 2) * x) ((q - 1) * |t| ^ (q - 2)) t := by
  have hq2 : 0 < q - 2 := by linarith
  by_cases ht : 0 < t
  · have hev : (fun x : ℝ => |x| ^ (q - 2) * x) =ᶠ[𝓝 t] fun x => x ^ (q - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      rw [abs_of_pos hx, ← Real.rpow_add_one hx.ne']; congr 1; ring
    have hd : HasDerivAt (fun x : ℝ => x ^ (q - 1)) ((q - 1) * t ^ (q - 2)) t := by
      simpa [show q - 1 - 1 = q - 2 by ring] using Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne')
    rw [abs_of_pos ht]; exact hd.congr_of_eventuallyEq hev
  · by_cases htn : t < 0
    · have hev : (fun x : ℝ => |x| ^ (q - 2) * x) =ᶠ[𝓝 t] fun x => -((-x) ^ (q - 1)) := by
        filter_upwards [Iio_mem_nhds htn] with x hx
        rw [abs_of_neg hx]
        have h1 : (-x) ^ (q - 2) * (-x) = (-x) ^ (q - 1) := by
          rw [← Real.rpow_add_one (neg_pos.mpr hx).ne']; congr 1; ring
        linarith
      have hd1 : HasDerivAt (fun x : ℝ => (-x) ^ (q - 1)) ((q - 1) * (-t) ^ (q - 2) * (-1)) t := by
        have hcomp := (Real.hasDerivAt_rpow_const (x := -t) (p := q - 1) (Or.inl (neg_pos.mpr htn).ne')).comp t (hasDerivAt_neg t)
        rw [show q - 1 - 1 = q - 2 by ring] at hcomp
        exact hcomp
      have hd2 := hd1.neg
      rw [abs_of_neg htn]
      refine (hd2.congr_deriv (by simp only [mul_neg, mul_one, neg_neg])).congr_of_eventuallyEq hev
    · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) (not_lt.mp htn)
      subst ht0
      rw [abs_zero, Real.zero_rpow hq2.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hcont : Continuous (fun x : ℝ => |x| ^ (q - 2)) :=
        continuous_abs.rpow_const fun _ => Or.inr hq2.le
      refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_).trans_eq
        (by simp [Real.zero_rpow hq2.ne'])
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow hq2.ne', zero_mul, sub_zero]
      rw [mul_comm (|x| ^ (q - 2)) x, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

/-- One-dimensional periodic integration by parts on `Ioc 0 1` for `|f'|^(q-2) f' * f'`. -/
private theorem ibp_periodic_1d_rpow {q : ℝ} (hq : 2 < q) {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : ContDiff ℝ 2 f) :
    ∫ t in Ioc (0 : ℝ) 1, |deriv f t| ^ q ≤
      (q - 1) * ∫ t in Ioc (0 : ℝ) 1,
        |f t| * |deriv f t| ^ (q - 2) * |deriv (deriv f) t| := by
  have hper_d : Function.Periodic (deriv f) 1 := fun t => by
    have := congrArg deriv (funext hper)
    simpa [deriv_comp_add_const] using congrFun this t
  have hfd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hq2 : 0 < q - 2 := by linarith
  let Φ : ℝ → ℝ := fun t => f t * (|deriv f t| ^ (q - 2) * deriv f t)
  have hΦ_deriv : ∀ t : ℝ,
      HasDerivAt Φ
        (|deriv f t| ^ q + (q - 1) * (f t * |deriv f t| ^ (q - 2) * deriv (deriv f) t)) t := by
    intro t
    have h1 := ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero t).hasDerivAt
    have h2 := (hasDerivAt_abs_rpow_mul hq (deriv f t)).comp t
      ((hfd.differentiable one_ne_zero t).hasDerivAt)
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hpow : |deriv f t| ^ (q - 2) * deriv f t * deriv f t = |deriv f t| ^ q := by
      have hsq : deriv f t * deriv f t = |deriv f t| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs, sq]
      rw [mul_assoc, hsq]
      by_cases hd0 : deriv f t = 0
      · simp [hd0, Real.zero_rpow (by linarith : q ≠ 0)]
      · rw [← Real.rpow_add (abs_pos.mpr hd0)]; congr 1; ring
    dsimp only [Function.comp_def]
    have hmul : deriv f t * (|deriv f t| ^ (q - 2) * deriv f t) = |deriv f t| ^ q := by
      rw [← hpow]; ring
    linarith [hmul]
  have hcont1 : Continuous (fun t => |deriv f t| ^ q) :=
    (continuous_abs.comp (hfd.continuous)).rpow_const fun _ => Or.inr (by linarith)
  have hcont2 : Continuous (fun t => (q - 1) * (f t * |deriv f t| ^ (q - 2) * deriv (deriv f) t)) :=
    continuous_const.mul ((hf.continuous.mul
      ((continuous_abs.comp hfd.continuous).rpow_const fun _ => Or.inr hq2.le)).mul
      (hfd.continuous_deriv le_rfl))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hΦ_deriv t) ((hcont1.add hcont2).intervalIntegrable 0 1)
  have hΦ_eq : Φ 1 = Φ 0 := by
    dsimp only [Φ]; rw [show (1 : ℝ) = 0 + 1 by ring, hper 0, hper_d 0]
  rw [hΦ_eq, sub_self, intervalIntegral.integral_of_le zero_le_one,
      integral_add (hcont1.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (hcont2.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)] at hftc
  have heq : ∫ t in Ioc (0 : ℝ) 1, |deriv f t| ^ q =
      -(q - 1) * ∫ t in Ioc (0 : ℝ) 1, f t * |deriv f t| ^ (q - 2) * deriv (deriv f) t := by
    rw [integral_const_mul] at hftc; linarith
  calc ∫ t in Ioc (0 : ℝ) 1, |deriv f t| ^ q
      = |∫ t in Ioc (0 : ℝ) 1, |deriv f t| ^ q| :=
        (abs_of_nonneg (integral_nonneg fun _ => by positivity)).symm
    _ = (q - 1) * |∫ t in Ioc (0 : ℝ) 1, f t * |deriv f t| ^ (q - 2) * deriv (deriv f) t| := by
        rw [heq, abs_mul, abs_neg, abs_of_pos (by linarith)]
    _ ≤ (q - 1) * ∫ t in Ioc (0 : ℝ) 1, |f t * |deriv f t| ^ (q - 2) * deriv (deriv f) t| :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by linarith)
    _ = (q - 1) * ∫ t in Ioc (0 : ℝ) 1, |f t| * |deriv f t| ^ (q - 2) * |deriv (deriv f) t| := by
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

/-- Periodic real function associated with a real trigonometric polynomial `h ∈ H^s(𝕋³)`
(for `s > 3/2`). -/
def realValTorus {s : ℝ} (hs : 3 < 2 * s) (h : PeriodicSobolev 3 s)
    (x : UnitAddTorus (Fin 3)) : ℝ :=
  (toContinuousMapCLM hs h x).re

theorem continuous_realValTorus {s : ℝ} (hs : 3 < 2 * s) (h : PeriodicSobolev 3 s) :
    Continuous (realValTorus hs h) :=
  Complex.continuous_re.comp (toContinuousMapCLM hs h).continuous

/-- `L^p(𝕋³)` norm `((∫_{𝕋³} |h(x)|^p dx)^{1/p})` for continuous real-valued functions on `𝕋³`. -/
def torusLpNorm (p : ℝ) (f : UnitAddTorus (Fin 3) → ℝ) : ℝ :=
  (∫ x : UnitAddTorus (Fin 3), |f x| ^ p) ^ (1 / p)

theorem torusLpNorm_nonneg (p : ℝ) (f : UnitAddTorus (Fin 3) → ℝ) :
    0 ≤ torusLpNorm p f :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

theorem torusLpNorm_two_eq_sobolev {h : PeriodicSobolev 3 0}
    (hr : PeriodicSobolev.IsRealValued h) {s : ℝ} (hs : 3 < 2 * s)
    {hs0 : (0 : ℝ) ≤ s} (h' : PeriodicSobolev 3 s)
    (heq : PeriodicSobolev.inclusionCLM hs0 h' = h) :
    torusLpNorm 2 (realValTorus hs h') = ‖h‖ := by
  have hsq : ‖h‖ ^ 2 = ∫ x : UnitAddTorus (Fin 3), |realValTorus hs h' x| ^ (2 : ℝ) := by
    have hself : (⟪PeriodicSobolev.toL2Equiv 3 h, PeriodicSobolev.toL2Equiv 3 h⟫_ℂ).re = ‖h‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, (PeriodicSobolev.toL2Equiv 3).norm_map h]
      simp [← Complex.ofReal_pow]
    rw [← hself, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    have h1 := (PeriodicSobolev.isRealValued_iff_toL2_ae_real hs0 h').mp (fun k => by simpa [← heq] using hr k)
    have h2' := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM hs h')
    rw [toLp_toContinuousMapCLM hs h'] at h2'
    have h3 : PeriodicSobolev.toL2CLM hs0 h' = PeriodicSobolev.toL2Equiv 3 h := by
      simp [PeriodicSobolev.toL2CLM, heq]
    rw [h3] at h1 h2'
    filter_upwards [h1, h2'] with x him hval
    simp only [Complex.reCLM_apply, RCLike.inner_apply]
    rw [hval, realValTorus, Real.rpow_two,
        show toContinuousMapCLM hs h' x = ((toContinuousMapCLM hs h' x).re : ℂ) from
          Complex.ext rfl (by rw [← hval]; exact him),
        Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, sq_abs]
    simp only [Complex.ofReal_re]
  unfold torusLpNorm
  rw [← hsq, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_mul (norm_nonneg h)]
  norm_num

/-- Fubini swap on `UnitAddTorus (Fin 3)` placing coordinate `j` innermost. -/
private theorem integral_torus3_swap_coord (j : Fin 3)
    (F : UnitAddTorus (Fin 3) → ℝ) (hFc : Continuous F) :
    ∫ x : UnitAddTorus (Fin 3), F x =
      ∫ x₀ in Ioc (0 : ℝ) 1, ∫ x₁ in Ioc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) 1,
        F (fun i => (Function.update (match j with
          | 0 => ![0, x₀, x₁] | 1 => ![x₀, 0, x₁] | 2 => ![x₀, x₁, 0]) j t i : UnitAddCircle)) := by
  have hI_int : Integrable (fun p : ℝ × ℝ × ℝ => F (fun i => (![p.1, p.2.1, p.2.2] i : UnitAddCircle)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
    have _hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
    obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    exact (integrable_const (max MF 0)).mono'
      (hFc.comp (continuous_pi fun i => continuous_quotient_mk'.comp (by
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun _ => (hMF _ (mem_univ _)).trans (le_max_left MF 0))
  rw [integral_torus3_eq_iter (integrableOn_univ.mp (hFc.continuousOn.integrableOn_compact isCompact_univ))]
  have hI_int2 : Integrable (fun p : (ℝ × ℝ) × ℝ => F (fun i => (![p.1.1, p.1.2, p.2] i : UnitAddCircle)))
      (((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have _hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
    obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    exact (integrable_const (max MF 0)).mono'
      (hFc.comp (continuous_pi fun i => continuous_quotient_mk'.comp (by
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst
        · exact continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun _ => (hMF _ (mem_univ _)).trans (le_max_left MF 0))
  fin_cases j
  · have heq : ∀ (x₀ x₁ x₂ : ℝ),
        F (fun i => (Function.update ![0, x₀, x₁] (⟨0, by decide⟩ : Fin 3) x₂ i : UnitAddCircle)) =
        F (fun i => (![x₂, x₀, x₁] i : UnitAddCircle)) := fun x₀ x₁ x₂ => by
      congr 1; funext i; fin_cases i <;> rfl
    simp_rw [heq]
    calc ∫ x₀ in Ioc (0 : ℝ) 1, ∫ x₁ in Ioc (0 : ℝ) 1, ∫ x₂ in Ioc (0 : ℝ) 1,
            F (fun i => (![x₀, x₁, x₂] i : UnitAddCircle))
        = ∫ x₁ in Ioc (0 : ℝ) 1, ∫ x₀ in Ioc (0 : ℝ) 1, ∫ x₂ in Ioc (0 : ℝ) 1,
            F (fun i => (![x₀, x₁, x₂] i : UnitAddCircle)) := by
          have hint_pair : Integrable (fun p : ℝ × ℝ => ∫ x₂ in Ioc (0 : ℝ) 1, F (fun i => (![p.1, p.2, x₂] i : UnitAddCircle)))
              ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
            hI_int2.integral_prod_left
          exact integral_integral_swap hint_pair
      _ = ∫ x₁ in Ioc (0 : ℝ) 1, ∫ x₂ in Ioc (0 : ℝ) 1, ∫ x₀ in Ioc (0 : ℝ) 1,
            F (fun i => (![x₀, x₁, x₂] i : UnitAddCircle)) := by
          refine integral_congr_ae ?_
          have hsw : Integrable (fun p : ℝ × (ℝ × ℝ) => F (fun i => (![p.2.1, p.1, p.2.2] i : UnitAddCircle)))
              ((volume.restrict (Ioc (0 : ℝ) 1)).prod ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
            have _hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
            obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
            exact (integrable_const (max MF 0)).mono'
              (hFc.comp (continuous_pi fun i => continuous_quotient_mk'.comp (by
                fin_cases i
                · exact continuous_fst.comp continuous_snd
                · exact continuous_fst
                · exact continuous_snd.comp continuous_snd))).aestronglyMeasurable
              (ae_of_all _ fun _ => (hMF _ (mem_univ _)).trans (le_max_left MF 0))
          filter_upwards [hsw.prod_right_ae] with x₁ hx₁
          exact integral_integral_swap hx₁
  · have heq : ∀ (x₀ x₁ x₂ : ℝ),
        F (fun i => (Function.update ![x₀, 0, x₁] (⟨1, by decide⟩ : Fin 3) x₂ i : UnitAddCircle)) =
        F (fun i => (![x₀, x₂, x₁] i : UnitAddCircle)) := fun x₀ x₁ x₂ => by
      congr 1; funext i; fin_cases i <;> rfl
    simp_rw [heq]
    refine integral_congr_ae ?_
    filter_upwards [hI_int.prod_right_ae] with x₀ hx₀
    exact integral_integral_swap hx₀
  · have heq : ∀ (x₀ x₁ x₂ : ℝ),
        F (fun i => (Function.update ![x₀, x₁, 0] (⟨2, by decide⟩ : Fin 3) x₂ i : UnitAddCircle)) =
        F (fun i => (![x₀, x₁, x₂] i : UnitAddCircle)) := fun x₀ x₁ x₂ => by
      congr 1; funext i; fin_cases i <;> rfl
    simp_rw [heq]

/-- Coordinate directional derivative of a finite trigonometric polynomial `realValTorus`. -/
private theorem hasDerivAt_realValTorus_line {N : ℕ} (f : PeriodicSobolev 3 2)
    (hsupp : ∀ k, k ∉ freqCube 3 N → f.coeff k = 0) (j : Fin 3) (x : Fin 3 → ℝ) :
    let df : PeriodicSobolev 3 2 :=
      PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol (Pi.single j 1) k * f.coeff k) <|
        memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hsupp k hk]
    HasDerivAt (fun t : ℝ => realValTorus (by norm_num : (3 : ℝ) < 2 * 2) f
        (fun i => (Function.update x j t i : UnitAddCircle)))
      (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) df
        (fun i => (x i : UnitAddCircle))) (x j) := by
  intro df
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => EuclideanSpace.single k 1
  have hline : ∀ t : ℝ, (fun i => (Function.update x j t i : UnitAddCircle)) =
      torusProj (WithLp.toLp 2 x + (t - x j) • e j) := fun t => by
    funext i
    rw [torusProj_apply]
    congr 1
    simp only [e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let fC : PeriodicSobolev 3 4 :=
    PeriodicSobolev.ofCoeff 4 f.coeff <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hsupp k hk]
  let fC' : PeriodicSobolev 3 ((4 - 1 : ℝ) + 1) :=
    PeriodicSobolev.ofCoeff ((4 - 1 : ℝ) + 1) f.coeff <| by
      simpa only [sub_add_cancel] using (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hsupp k hk] :
        Memℓp (fun k => (sobolevWeight 4 k : ℂ) * f.coeff k) 2)
  have hcast_coeff : ∀ {a b : ℝ} (h : a = b) (g : PeriodicSobolev 3 b) (k : Fin 3 → ℤ),
      ((congrArg (PeriodicSobolev 3) h).mpr g).coeff k = g.coeff k := by
    rintro _ _ rfl _ _; rfl
  have hfC'_eq : (congrArg (PeriodicSobolev 3) (sub_add_cancel (4 : ℝ) 1)).mpr fC = fC' := by
    apply PeriodicSobolev.ext_coeff; intro k
    rw [hcast_coeff (sub_add_cancel (4 : ℝ) 1) fC k]; simp [fC', fC]
  have hd : HasDerivAt (fun t : ℝ => (liftReal (by norm_num : (3 : ℝ) < 2 * 4) fC
        (WithLp.toLp 2 x + t • e j)).re)
      ((liftReal (by norm_num : (3 : ℝ) < 2 * (4 - 1))
        (partialDerivCLM j (4 - 1) fC') (WithLp.toLp 2 x)).re) 0 := by
    have hdC := hasDerivAt_liftReal (by norm_num : (3 : ℝ) < 2 * 4)
      (by norm_num : (3 + 2 : ℝ) < 2 * 4) j fC (WithLp.toLp 2 x)
    rw [hfC'_eq] at hdC
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdC
  have hsub : HasDerivAt (fun t : ℝ => t - x j) 1 (x j) := (hasDerivAt_id (x j)).sub_const (x j)
  have hcomp : HasDerivAt (fun t : ℝ => (liftReal (by norm_num : (3 : ℝ) < 2 * 4) fC
        (WithLp.toLp 2 x + (t - x j) • e j)).re)
      ((liftReal (by norm_num : (3 : ℝ) < 2 * (4 - 1))
        (partialDerivCLM j (4 - 1) fC') (WithLp.toLp 2 x)).re) (x j) := by
    have hd0 : HasDerivAt (fun s : ℝ => (liftReal (by norm_num : (3 : ℝ) < 2 * 4) fC
          (WithLp.toLp 2 x + s • e j)).re)
        ((liftReal (by norm_num : (3 : ℝ) < 2 * (4 - 1))
          (partialDerivCLM j (4 - 1) fC') (WithLp.toLp 2 x)).re) (x j - x j) := by
      rwa [sub_self]
    have h0 := HasDerivAt.comp
      (h₂ := fun s : ℝ => (liftReal (by norm_num : (3 : ℝ) < 2 * 4) fC (WithLp.toLp 2 x + s • e j)).re)
      (h := fun t : ℝ => t - x j)
      (x j) hd0 hsub
    simpa only [mul_one, Function.comp_def] using h0
  have hlhs : (fun t => (liftReal (by norm_num : (3 : ℝ) < 2 * 4) fC
      (WithLp.toLp 2 x + (t - x j) • e j)).re) =
      fun t => realValTorus (by norm_num : (3 : ℝ) < 2 * 2) f
        (fun i => (Function.update x j t i : UnitAddCircle)) := by
    funext t; rw [hline t]; unfold liftReal realValTorus; congr 1
    rw [← (hasSum_toContinuousMapCLM_apply _ fC _).tsum_eq,
        ← (hasSum_toContinuousMapCLM_apply _ f _).tsum_eq]
    exact tsum_congr fun k => by simp [fC]
  have hrhs : (liftReal (by norm_num : (3 : ℝ) < 2 * (4 - 1))
      (partialDerivCLM j (4 - 1) fC') (WithLp.toLp 2 x)).re =
      realValTorus (by norm_num : (3 : ℝ) < 2 * 2) df
        (fun i => (x i : UnitAddCircle)) := by
    unfold liftReal realValTorus; congr 1
    rw [← (hasSum_toContinuousMapCLM_apply (by norm_num : (3 : ℝ) < 2 * (4 - 1)) _ _).tsum_eq,
        ← (hasSum_toContinuousMapCLM_apply (by norm_num : (3 : ℝ) < 2 * 2) df _).tsum_eq]
    refine tsum_congr fun k => ?_
    have hproj : torusProj (WithLp.toLp 2 x) = fun i => (x i : UnitAddCircle) := by
      funext i; rw [torusProj_apply]
    have hc : (partialDerivCLM j (4 - 1) fC').coeff k = df.coeff k := by
      rw [coeff_partialDerivCLM]
      have hf' : fC'.coeff k = f.coeff k := by
        simp [fC']
      rw [hf']; simp [df, multiSymbol_single]
    rw [hproj, hc]
  rw [hlhs, hrhs] at hcomp
  exact hcomp

/-- **3D Periodic Gagliardo–Nirenberg Interpolation**: for any `r ≥ 2`, `1 ≤ a ≤ r - 1`,
any real-valued trigonometric polynomial `h` (here a single component of `galerkinLift N (t := m) u`
with `r ≤ m`), and any multi-index `μ` with `|μ| = a`,
`‖∂^μ h‖_{L^{2r/a}} ≤ (2r - 1)^{a(r-a)/2} * ‖h‖_{L^∞}^{1 - a/r} * (max_{|ν|=r} ‖∂^ν h‖_{L²})^{a/r}`. -/
theorem periodic_gagliardo_nirenberg {N r : ℕ} (hr : 2 ≤ r)
    (h : PeriodicSobolev 3 r) (hreal : PeriodicSobolev.IsRealValued h)
    (hsupp : ∀ k, k ∉ freqCube 3 N → h.coeff k = 0)
    {a : ℕ} (ha1 : 1 ≤ a) (har : a ≤ r - 1)
    {μ : Fin 3 → ℕ} (hμ : multiOrder μ = a) :
    let _hs : 3 < 2 * (r + 2 : ℝ) := by exact_mod_cast (by omega : 3 < 2 * (r + 2))
    let lift (ν : Fin 3 → ℕ) : PeriodicSobolev 3 2 :=
      PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * h.coeff k) <| by
        refine (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => ?_)
        simp [hsupp k hk]
    let M0 : ℝ := ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (lift 0)‖
    let Mr : ℝ := (multiIdxEq r).sup' ⟨fun i => if i = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
      fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (lift ν)‖
    torusLpNorm (2 * (r : ℝ) / (a : ℝ))
      (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift μ)) ≤
      ((2 * r - 1 : ℝ) ^ (((a * (r - a) : ℕ) : ℝ) / 2)) *
        M0 ^ (1 - (a : ℝ) / (r : ℝ)) * Mr ^ ((a : ℝ) / (r : ℝ)) := by
  intro _hs lift M0 Mr
  have hMr_nn : 0 ≤ Mr := by
    have hmem : (fun i : Fin 3 => if i = 0 then r else 0) ∈ multiIdxEq r := by
      rw [mem_multiIdxEq]; simp [multiOrder]
    exact (norm_nonneg _).trans (Finset.le_sup' (f := fun ν =>
      ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (lift ν)‖) hmem)
  have hM0_nn : 0 ≤ M0 := norm_nonneg _
  let hne : ∀ k : ℕ, k ≤ r → (multiIdxEq k).Nonempty := fun k _ =>
    ⟨fun i => if i = 0 then k else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
  let M : ℕ → ℝ := fun k =>
    if hk : k = 0 then M0
    else if hk2 : k ≤ r then
      (multiIdxEq k).sup' (hne k hk2) fun ν =>
        torusLpNorm (2 * (r : ℝ) / (k : ℝ))
          (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν))
    else 0
  have hM_nn : ∀ k ≤ r, 0 ≤ M k := fun k hk => by
    dsimp only [M]; split_ifs with h0
    · exact hM0_nn
    · obtain ⟨ν, hν⟩ := hne k hk
      exact (torusLpNorm_nonneg _ _).trans (Finset.le_sup' (f := fun ν =>
        torusLpNorm (2 * (r : ℝ) / (k : ℝ))
          (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν))) hν)
  have hM0_eq : M 0 = M0 := by simp [M]
  -- Helper: real pullback of `lift ν` is `C^∞` and `1`-periodic, and partial derivatives match.
  have hlift_real : ∀ ν, PeriodicSobolev.IsRealValued (lift ν) := fun ν k => by
    simp only [lift, PeriodicSobolev.coeff_ofCoeff, map_mul, conj_multiSymbol, hreal k]
  have hMr_eq : M r = Mr := by
    dsimp only [M, Mr]
    rw [dite_eq_right (by omega), dite_eq_left le_rfl]
    refine Finset.sup'_congr _ rfl fun ν _ => ?_
    rw [show 2 * (r : ℝ) / (r : ℝ) = 2 by field_simp [(by positivity : (0 : ℝ) < r).ne']]
    exact torusLpNorm_two_eq_sobolev
      (fun k => by simpa only [PeriodicSobolev.coeff_inclusionCLM] using hlift_real ν k)
      (by norm_num : (3 : ℝ) < 2 * 2) (lift ν) rfl
  have hlift_eq_sum : ∀ ν x,
      realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν) x =
        (∑ k ∈ freqCube 3 N, multiSymbol ν k * h.coeff k * UnitAddTorus.mFourier k x).re := by
    intro ν x; unfold realValTorus
    congr 1
    rw [← (hasSum_toContinuousMapCLM_apply (by norm_num : (3 : ℝ) < 2 * 2) (lift ν) x).tsum_eq]
    rw [tsum_eq_sum (s := freqCube 3 N) fun k hk => by simp [lift, hsupp k hk]]
    exact Finset.sum_congr rfl fun k _ => by simp [lift]
  have hlift_deriv : ∀ ν (j : Fin 3) (x : Fin 3 → ℝ),
      HasDerivAt (fun t : ℝ => realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν)
          (fun i => (Function.update x j t i : UnitAddCircle)))
        (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift (ν + Pi.single j 1))
          (fun i => (x i : UnitAddCircle))) (x j) := by
    intro ν j x
    have hd := hasDerivAt_realValTorus_line (N := N) (lift ν)
      (fun k hk => by simp [lift, hsupp k hk]) j x
    have heq : PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol (Pi.single j 1) k * (lift ν).coeff k)
        (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [lift, hsupp k hk]) =
        lift (ν + Pi.single j 1) := by
      apply PeriodicSobolev.ext_coeff; intro k
      simp only [lift, PeriodicSobolev.coeff_ofCoeff, multiSymbol_add]; ring
    simpa only [heq] using hd
  have hlift_cd2 : ∀ ν (j : Fin 3) (x : Fin 3 → ℝ),
      ContDiff ℝ (2 : ℕ) (fun t : ℝ => realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν)
        (fun i => (Function.update x j t i : UnitAddCircle))) := by
    intro ν j x
    have heq : (fun t : ℝ => realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν)
        (fun i => (Function.update x j t i : UnitAddCircle))) =
        fun t : ℝ => (∑ k ∈ freqCube 3 N, multiSymbol ν k * h.coeff k *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 3,
            (Function.update x j t i * (k i : ℝ) : ℝ))).re := by
      funext t; rw [hlift_eq_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hmf := TruthMines.Core.Geometry.TorusSpectralDual.mFourier_torusProj_scaled (-1) k
        (WithLp.toLp 2 (Function.update x j t))
      norm_num at hmf
      change UnitAddTorus.mFourier k (torusProj (WithLp.toLp 2 (Function.update x j t))) = _
      rw [hmf]; congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, TruthMines.Core.Geometry.TorusSpectralDual.freqVec]
      norm_num; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = 2 * (Real.pi : ℂ) * Complex.I * ((Function.update x j t p : ℂ) * (k p : ℂ))
      ring
    rw [heq]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ => contDiff_const.mul ?_)
    refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
    have hupd : ∀ p : Fin 3, ContDiff ℝ (2 : ℕ) fun t : ℝ => Function.update x j t p * (k p : ℝ) := fun p => by
      refine ContDiff.mul ?_ contDiff_const
      by_cases hpj : p = j
      · subst hpj
        have : (fun t : ℝ => Function.update x p t p) = id := funext fun t => Function.update_self p t x
        rw [this]; exact contDiff_id
      · have : (fun t : ℝ => Function.update x j t p) = fun _ => x p := funext fun t => Function.update_of_ne hpj t x
        rw [this]; exact contDiff_const
    have hcd : ContDiff ℝ (2 : ℕ) fun t : ℝ =>
        Function.update x j t 0 * (k 0 : ℝ) +
          (Function.update x j t 1 * (k 1 : ℝ) + Function.update x j t 2 * (k 2 : ℝ)) :=
      (hupd 0).add ((hupd 1).add (hupd 2))
    convert hcd using 1
    funext t
    change (∑ p : Fin 3, Function.update x j t p * (k p : ℝ)) = _
    simp only [Fin.sum_univ_three, add_assoc]
  -- Discrete log-convexity: `M_b² ≤ (2r - 1) * M_{b-1} * M_{b+1}` for all `1 ≤ b ≤ r - 1`.
  have hlog_M : ∀ b : ℕ, 1 ≤ b → b ≤ r - 1 →
      (M b) ^ 2 ≤ (2 * r - 1 : ℝ) * M (b - 1) * M (b + 1) := by
    intro b hb1 hbr
    let q : ℝ := 2 * (r : ℝ) / (b : ℝ)
    have hb_pos : (0 : ℝ) < b := by positivity
    have hq_gt2 : 2 < q := by
      dsimp only [q]; rw [lt_div_iff₀ hb_pos]
      have : (b : ℝ) < r := by exact_mod_cast (by omega : b < r)
      linarith
    have hq_pos : 0 < q := by linarith
    have hsup_le : M b ≤ Real.sqrt ((2 * r - 1 : ℝ) * M (b - 1) * M (b + 1)) := by
      dsimp only [M]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      refine Finset.sup'_le _ _ fun ν hν => ?_
      rw [mem_multiIdxEq] at hν
      -- Pick a coordinate `j` with `ν j ≥ 1`.
      have hexj : ∃ j : Fin 3, 1 ≤ ν j := by
        unfold multiOrder at hν; by_contra hall; push Not at hall
        have := hall 0; have := hall 1; have := hall 2; omega
      obtain ⟨j, hj⟩ := hexj
      let ν' : Fin 3 → ℕ := Function.update ν j (ν j - 1)
      have hν'_add : ν' + Pi.single j 1 = ν := by
        funext i; by_cases hij : i = j
        · subst hij; simp [ν']; omega
        · simp [ν', Function.update_of_ne hij, Pi.single_eq_of_ne hij]
      have hν'_ord : multiOrder ν' = b - 1 := by
        unfold multiOrder at hν ⊢; fin_cases j <;> simp [ν'] at hj ⊢ <;> omega
      let ν'' : Fin 3 → ℕ := ν + Pi.single j 1
      have hν''_ord : multiOrder ν'' = b + 1 := by
        unfold multiOrder at hν ⊢; fin_cases j <;> simp [ν''] <;> omega
      let f0 := realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν')
      let f1 := realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν)
      let f2 := realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν'')
      -- 1D periodic IBP integrated over the other two coordinates via `integral_torus3_eq_iter`.
      have hibp_3d : ∫ x : UnitAddTorus (Fin 3), |f1 x| ^ q ≤
          (q - 1) * ∫ x : UnitAddTorus (Fin 3), |f0 x| * |f1 x| ^ (q - 2) * |f2 x| := by
        have hcL : Continuous (fun x => |f1 x| ^ q) :=
          (continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr hq_pos.le
        have hcR : Continuous (fun x => |f0 x| * |f1 x| ^ (q - 2) * |f2 x|) :=
          ((continuous_abs.comp (continuous_realValTorus _ _)).mul
            ((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by linarith))).mul
            (continuous_abs.comp (continuous_realValTorus _ _))
        have h1d_slice : ∀ x : Fin 3 → ℝ,
            ∫ t in Ioc (0 : ℝ) 1, |f1 (fun i => (Function.update x j t i : UnitAddCircle))| ^ q ≤
              (q - 1) * ∫ t in Ioc (0 : ℝ) 1,
                |f0 (fun i => (Function.update x j t i : UnitAddCircle))| *
                  |f1 (fun i => (Function.update x j t i : UnitAddCircle))| ^ (q - 2) *
                  |f2 (fun i => (Function.update x j t i : UnitAddCircle))| := fun x => by
          let g : ℝ → ℝ := fun t => f0 (fun i => (Function.update x j t i : UnitAddCircle))
          have hg_per : Function.Periodic g 1 := fun t => by
            dsimp only [g]; congr 1; funext i
            by_cases hij : i = j
            · subst hij; simp [Function.update_self]
            · simp [Function.update_of_ne hij]
          have hg_cd2 : ContDiff ℝ (2 : ℕ) g := hlift_cd2 ν' j x
          have hdg1 : ∀ t : ℝ, deriv g t = f1 (fun i => (Function.update x j t i : UnitAddCircle)) := fun t => by
            have h := hlift_deriv ν' j (Function.update x j t)
            have hup : Function.update (Function.update x j t) j = Function.update x j := by
              funext s; simp [Function.update_idem]
            rw [hup, Function.update_self, hν'_add] at h
            exact h.deriv
          have hdg2 : ∀ t : ℝ, deriv (deriv g) t = f2 (fun i => (Function.update x j t i : UnitAddCircle)) := fun t => by
            rw [show deriv g = fun s => f1 (fun i => (Function.update x j s i : UnitAddCircle)) from funext hdg1]
            have h := hlift_deriv ν j (Function.update x j t)
            have hup : Function.update (Function.update x j t) j = Function.update x j := by
              funext s; simp [Function.update_idem]
            rw [hup, Function.update_self] at h
            exact h.deriv
          have hibp := ibp_periodic_1d_rpow hq_gt2 hg_per hg_cd2
          simpa only [hdg1, hdg2] using hibp
        have hswap_int : ∀ (F : UnitAddTorus (Fin 3) → ℝ), Continuous F →
            ∫ x : UnitAddTorus (Fin 3), F x =
              ∫ x₀ in Ioc (0 : ℝ) 1, ∫ x₁ in Ioc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) 1,
                F (fun i => (Function.update (match j with
                  | 0 => ![0, x₀, x₁] | 1 => ![x₀, 0, x₁] | 2 => ![x₀, x₁, 0]) j t i : UnitAddCircle)) :=
          integral_torus3_swap_coord j
        rw [hswap_int _ hcL, hswap_int _ hcR, ← integral_const_mul]
        have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
        have hci : ∀ (G : UnitAddTorus (Fin 3) → ℝ), Continuous G →
            ∀ x₀ x₁ : ℝ, Integrable (fun t => G (fun i => (Function.update (match j with
              | 0 => ![0, x₀, x₁] | 1 => ![x₀, 0, x₁] | 2 => ![x₀, x₁, 0]) j t i : UnitAddCircle)))
              (volume.restrict (Ioc 0 1)) := fun G hGc x₀ x₁ => by
          obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
          exact (integrable_const (max MG 0)).mono'
            (hGc.comp (continuous_pi fun i => continuous_quotient_mk'.comp (by
              by_cases hij : i = j
              · subst hij; simp only [Function.update_self]; exact continuous_id
              · simp only [Function.update_of_ne hij]; exact continuous_const))).aestronglyMeasurable
            (ae_of_all _ fun _ => (hMG _ (mem_univ _)).trans (le_max_left MG 0))
        have hmap_cont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
            (fun i : Fin 3 => (Function.update (match j with
              | 0 => ![0, p.1.1, p.1.2] | 1 => ![p.1.1, 0, p.1.2] | 2 => ![p.1.1, p.1.2, 0]) j p.2 i : UnitAddCircle))) :=
          continuous_pi fun i => by
            let mk : ℝ → UnitAddCircle := fun r => (r : UnitAddCircle)
            have hmk : Continuous mk := continuous_quotient_mk'
            change Continuous (fun p : (ℝ × ℝ) × ℝ => mk (Function.update (match j with
              | 0 => ![0, p.1.1, p.1.2] | 1 => ![p.1.1, 0, p.1.2] | 2 => ![p.1.1, p.1.2, 0]) j p.2 i))
            fin_cases j <;> fin_cases i
            · exact hmk.comp continuous_snd
            · exact hmk.comp (continuous_fst.comp continuous_fst)
            · exact hmk.comp (continuous_snd.comp continuous_fst)
            · exact hmk.comp (continuous_fst.comp continuous_fst)
            · exact hmk.comp continuous_snd
            · exact hmk.comp (continuous_snd.comp continuous_fst)
            · exact hmk.comp (continuous_fst.comp continuous_fst)
            · exact hmk.comp (continuous_snd.comp continuous_fst)
            · exact hmk.comp continuous_snd
        have hci2 : ∀ (G : UnitAddTorus (Fin 3) → ℝ), Continuous G →
            ∀ x₀ : ℝ, Integrable (fun x₁ => ∫ t in Ioc (0 : ℝ) 1,
              G (fun i => (Function.update (match j with
                | 0 => ![0, x₀, x₁] | 1 => ![x₀, 0, x₁] | 2 => ![x₀, x₁, 0]) j t i : UnitAddCircle)))
              (volume.restrict (Ioc 0 1)) := fun G hGc x₀ => by
          obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
          refine (integrable_const (max MG 0)).mono' ?_ ?_
          · exact ((hGc.comp (hmap_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))).aestronglyMeasurable (μ := (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))).integral_prod_right'
          · refine ae_of_all _ fun x₁ => (norm_integral_le_integral_norm _).trans ?_
            calc ∫ t in Ioc (0 : ℝ) 1, ‖G _‖
                ≤ ∫ _t in Ioc (0 : ℝ) 1, max MG 0 :=
                  integral_mono (hci G hGc x₀ x₁).norm (integrable_const _) fun _ => (hMG _ (mem_univ _)).trans (le_max_left MG 0)
              _ = max MG 0 := by simp
        have hci1 : ∀ (G : UnitAddTorus (Fin 3) → ℝ), Continuous G →
            Integrable (fun x₀ => ∫ x₁ in Ioc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) 1,
              G (fun i => (Function.update (match j with
                | 0 => ![0, x₀, x₁] | 1 => ![x₀, 0, x₁] | 2 => ![x₀, x₁, 0]) j t i : UnitAddCircle)))
              (volume.restrict (Ioc 0 1)) := fun G hGc => by
          obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
          refine (integrable_const (max MG 0)).mono' ?_ ?_
          · exact (((hGc.comp hmap_cont).aestronglyMeasurable
              (μ := ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))).prod (volume.restrict (Ioc (0 : ℝ) 1)))).integral_prod_right').integral_prod_right'
          · refine ae_of_all _ fun x₀ => (norm_integral_le_integral_norm _).trans ?_
            calc ∫ x₁ in Ioc (0 : ℝ) 1, ‖∫ t in Ioc (0 : ℝ) 1, G _‖
                ≤ ∫ _x₁ in Ioc (0 : ℝ) 1, max MG 0 :=
                  integral_mono (hci2 G hGc x₀).norm (integrable_const _) fun x₁ =>
                    (norm_integral_le_integral_norm _).trans <|
                      (integral_mono (hci G hGc x₀ x₁).norm (integrable_const _) fun _ => (hMG _ (mem_univ _)).trans (le_max_left MG 0)).trans_eq (by simp)
              _ = max MG 0 := by simp
        refine integral_mono (hci1 _ hcL) ((hci1 _ hcR).const_mul (q - 1)) fun x₀ => ?_
        rw [← integral_const_mul]
        refine integral_mono (hci2 _ hcL x₀) ((hci2 _ hcR x₀).const_mul (q - 1)) fun x₁ => ?_
        exact h1d_slice _
      -- 3-factor Hölder inequality with `(p₁, p₂, p₃) = (2r/(b-1), 2r/(2r-2b), 2r/(b+1))`.
      have hI_pos : ∫ x, |f1 x| ^ q ≤ (q - 1) * M (b - 1) *
          (torusLpNorm q f1) ^ (q - 2) * M (b + 1) := by
        let I1 : ℝ := ∫ x : UnitAddTorus (Fin 3), |f1 x| ^ q
        let p2 : ℝ := (2 * (r : ℝ)) / (2 * (r : ℝ) - 2 * (b : ℝ))
        let p3 : ℝ := (2 * (r : ℝ)) / ((b : ℝ) + 1)
        have h2r_sub : 0 < 2 * (r : ℝ) - 2 * (b : ℝ) := by
          have : (b : ℝ) < r := by exact_mod_cast (by omega : b < r)
          linarith
        have hp2_gt1 : 1 < p2 := by dsimp only [p2]; rw [one_lt_div h2r_sub]; linarith
        have hp3_gt1 : 1 < p3 := by
          dsimp only [p3]; rw [one_lt_div (by positivity)]
          have : (b : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : b + 1 ≤ r)
          linarith
        have h2_norm : (∫ x, (|f2 x| ^ p3)) ^ (1 / p3) ≤ M (b + 1) := by
          have hmem : ν'' ∈ multiIdxEq (b + 1) := mem_multiIdxEq.mpr hν''_ord
          have heq_p : p3 = 2 * (r : ℝ) / ((b + 1 : ℕ) : ℝ) := by push_cast; rfl
          rw [heq_p]
          have : torusLpNorm (2 * (r : ℝ) / ((b + 1 : ℕ) : ℝ)) f2 ≤ M (b + 1) := by
            dsimp only [M]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            exact Finset.le_sup' (f := fun ν =>
              torusLpNorm (2 * (r : ℝ) / ((b + 1 : ℕ) : ℝ))
                (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν))) hmem
          exact this
        have h1_norm : (∫ x, (|f1 x| ^ (q - 2)) ^ p2) ^ (1 / p2) = (torusLpNorm q f1) ^ (q - 2) := by
          have hr_pos' : (0 : ℝ) < r := by positivity
          have hexp : (q - 2) * p2 = q := by
            dsimp only [q, p2]
            field_simp [hb_pos.ne', h2r_sub.ne', hr_pos'.ne']
            exact div_self (by linarith)
          have hfn : (fun x => (|f1 x| ^ (q - 2)) ^ p2) = fun x => |f1 x| ^ q := by
            funext x; rw [← Real.rpow_mul (abs_nonneg _), hexp]
          rw [hfn]; unfold torusLpNorm
          rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
          congr 1; dsimp only [q, p2]; field_simp [hb_pos.ne', h2r_sub.ne', hr_pos'.ne']
        have hholder : ∫ x, |f0 x| * |f1 x| ^ (q - 2) * |f2 x| ≤
            M (b - 1) * (torusLpNorm q f1) ^ (q - 2) * M (b + 1) := by
          by_cases hb_eq1 : b = 1
          · -- Case `b = 1`: `f0` is in `L^∞`, and `(p2, p3)` are Hölder conjugates!
            have hconj : p2.HolderConjugate p3 := by
              rw [Real.holderConjugate_iff]
              refine ⟨hp2_gt1, ?_⟩
              dsimp only [p2, p3]; rw [hb_eq1]; push_cast
              have hr_ne : (r : ℝ) ≠ 0 := by positivity
              have hsimp : (2 * (r : ℝ) / (2 * (r : ℝ) - 2 * 1))⁻¹ + (2 * (r : ℝ) / (1 + 1))⁻¹ = 1 := by
                rw [inv_div, inv_div]
                have h2 : (1 : ℝ) + 1 = 2 := by norm_num
                rw [h2, mul_one]
                field_simp [hr_ne]
                ring
              exact hsimp
            have h0_bd : ∀ x, |f0 x| ≤ M (b - 1) := fun x => by
              rw [hb_eq1, show (1 : ℕ) - 1 = 0 by rfl, hM0_eq]
              have hν'0 : ν' = 0 := by
                unfold multiOrder at hν'_ord; rw [hb_eq1] at hν'_ord
                funext i; fin_cases i
                · change ν' 0 = 0; omega
                · change ν' 1 = 0; omega
                · change ν' 2 = 0; omega
              have hf0_eq : f0 x = realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift 0) x := by
                dsimp only [f0]; rw [hν'0]
              rw [hf0_eq]
              exact (Complex.abs_re_le_norm _).trans ((toContinuousMapCLM _ (lift 0)).norm_coe_le_norm x)
            have hprod_le : ∫ x, |f0 x| * |f1 x| ^ (q - 2) * |f2 x| ≤
                M (b - 1) * ∫ x, |f1 x| ^ (q - 2) * |f2 x| := by
              rw [← integral_const_mul]
              refine integral_mono
                (integrableOn_univ.mp ((((continuous_abs.comp (continuous_realValTorus _ _)).mul
                  ((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by linarith))).mul
                  (continuous_abs.comp (continuous_realValTorus _ _))).continuousOn.integrableOn_compact isCompact_univ))
                (integrableOn_univ.mp (((((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by linarith)).mul
                  (continuous_abs.comp (continuous_realValTorus _ _))).const_mul _).continuousOn.integrableOn_compact isCompact_univ))
                fun x => by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_right (h0_bd x) (by positivity)
            have hh := holder_continuous_torus3 hconj
              ((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by linarith))
              (continuous_abs.comp (continuous_realValTorus _ _))
              (fun x => Real.rpow_nonneg (abs_nonneg (f1 x)) (q - 2))
              (fun x => abs_nonneg (f2 x))
            dsimp only [Function.comp_def] at hh
            rw [h1_norm] at hh
            calc ∫ x, |f0 x| * |f1 x| ^ (q - 2) * |f2 x|
                ≤ M (b - 1) * ((torusLpNorm q f1) ^ (q - 2) * (∫ x, |f2 x| ^ p3) ^ (1 / p3)) :=
                  hprod_le.trans (mul_le_mul_of_nonneg_left hh (hM_nn _ (by omega)))
              _ ≤ M (b - 1) * ((torusLpNorm q f1) ^ (q - 2) * M (b + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h2_norm (Real.rpow_nonneg (torusLpNorm_nonneg q f1) _))
                    (hM_nn _ (by omega))
              _ = M (b - 1) * (torusLpNorm q f1) ^ (q - 2) * M (b + 1) := by ring
          · -- Case `b ≥ 2`: apply Hölder twice with `(p₁, p₁')` and `(p2/p₁', p3/p₁')`.
            let p1 : ℝ := (2 * (r : ℝ)) / ((b : ℝ) - 1)
            let p1' : ℝ := (2 * (r : ℝ)) / (2 * (r : ℝ) - (b : ℝ) + 1)
            have hbm1 : 0 < (b : ℝ) - 1 := by
              have : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
              linarith
            have hden1 : 0 < 2 * (r : ℝ) - (b : ℝ) + 1 := by
              have : (b : ℝ) < r := by exact_mod_cast (by omega : b < r)
              linarith
            have hconj1 : p1.HolderConjugate p1' := by
              rw [Real.holderConjugate_iff]
              have hbr_r : (b : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_le_of_lt hbr (Nat.sub_lt (by omega) (by omega)))
              refine ⟨by dsimp only [p1]; rw [one_lt_div hbm1]; linarith, ?_⟩
              dsimp only [p1, p1']
              rw [inv_div, inv_div]
              have hr_ne : (r : ℝ) ≠ 0 := by positivity
              field_simp [hr_ne]
              ring
            let α2 : ℝ := p2 / p1'
            let α3 : ℝ := p3 / p1'
            have hconj2 : α2.HolderConjugate α3 := by
              rw [Real.holderConjugate_iff]
              have hα2 : 1 < α2 := by
                dsimp only [α2, p2, p1']
                have hr2ne : (2 * (r : ℝ)) ≠ 0 := by positivity
                have hb_pos' : (0 : ℝ) < b := by positivity
                rw [one_lt_div (by positivity : (0 : ℝ) < p1')]
                dsimp only [p2, p1']
                rw [div_lt_div_iff₀ hden1 h2r_sub]
                nlinarith
              refine ⟨hα2, ?_⟩
              dsimp only [α2, α3, p2, p3, p1']
              have hr2ne : (2 * (r : ℝ)) ≠ 0 := by positivity
              field_simp [hr2ne, hden1.ne', h2r_sub.ne', (by positivity : (0 : ℝ) < (b : ℝ) + 1).ne']
              ring
            have hh1 := holder_continuous_torus3 hconj1
              (continuous_abs.comp (continuous_realValTorus _ _))
              (((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by linarith)).mul
                (continuous_abs.comp (continuous_realValTorus _ _)))
              (fun x => abs_nonneg (f0 x))
              (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg (f1 x)) (q - 2)) (abs_nonneg (f2 x)))
            have hh2 := holder_continuous_torus3 hconj2
              (((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by linarith)).rpow_const fun _ => Or.inr (by positivity))
              ((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by positivity))
              (fun x => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg (f1 x)) (q - 2)) p1')
              (fun x => Real.rpow_nonneg (abs_nonneg (f2 x)) p1')
            have h0_bd : (∫ x, |f0 x| ^ p1) ^ (1 / p1) ≤ M (b - 1) := by
              have hmem : ν' ∈ multiIdxEq (b - 1) := mem_multiIdxEq.mpr hν'_ord
              have heq_p : p1 = 2 * (r : ℝ) / ((b - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub hb1]; push_cast; rfl
              rw [heq_p]; dsimp only [M]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              exact Finset.le_sup' (f := fun ν =>
                torusLpNorm (2 * (r : ℝ) / ((b - 1 : ℕ) : ℝ))
                  (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν))) hmem
            have hp1'_pos : 0 < p1' := by positivity
            have hrpow_id : ∀ x, (|f1 x| ^ (q - 2) * |f2 x|) ^ p1' =
                (|f1 x| ^ (q - 2)) ^ p1' * |f2 x| ^ p1' := fun x =>
              Real.mul_rpow (by positivity) (by positivity)
            have hmul_step : (∫ x, (|f1 x| ^ (q - 2) * |f2 x|) ^ p1') ^ (1 / p1') ≤
                (torusLpNorm q f1) ^ (q - 2) * (∫ x, |f2 x| ^ p3) ^ (1 / p3) := by
              simp_rw [hrpow_id]
              dsimp only [Function.comp_def] at hh2
              have hnn1 : ∀ x, 0 ≤ ((|f1 x| ^ (q - 2)) ^ p1') ^ α2 :=
                fun x => Real.rpow_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) _
              have hnn2 : ∀ x, 0 ≤ (|f2 x| ^ p1') ^ α3 :=
                fun x => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
              have hnn_lhs : 0 ≤ ∫ x, (|f1 x| ^ (q - 2)) ^ p1' * |f2 x| ^ p1' :=
                integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) (Real.rpow_nonneg (abs_nonneg _) _)
              have := Real.rpow_le_rpow hnn_lhs hh2 (by positivity : (0 : ℝ) ≤ 1 / p1')
              refine this.trans_eq ?_
              rw [Real.mul_rpow (Real.rpow_nonneg (integral_nonneg hnn1) _) (Real.rpow_nonneg (integral_nonneg hnn2) _),
                  ← Real.rpow_mul (integral_nonneg hnn1),
                  ← Real.rpow_mul (integral_nonneg hnn2)]
              have hp2_pos : 0 < p2 := by linarith
              have he1 : (1 / α2) * (1 / p1') = 1 / p2 := by dsimp only [α2]; field_simp [hp1'_pos.ne', hp2_pos.ne']
              have he2 : (1 / α3) * (1 / p1') = 1 / p3 := by dsimp only [α3]; field_simp [hp1'_pos.ne', hp3_gt1.ne']
              rw [he1, he2]
              have hrew1 : (fun x => ((|f1 x| ^ (q - 2)) ^ p1') ^ α2) = fun x => (|f1 x| ^ (q - 2)) ^ p2 := by
                funext x; rw [← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _)]; congr 1; dsimp only [α2]; field_simp [hp1'_pos.ne']
              have hrew2 : (fun x => (|f2 x| ^ p1') ^ α3) = fun x => |f2 x| ^ p3 := by
                funext x; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp only [α3]; field_simp [hp1'_pos.ne']
              rw [hrew1, hrew2, h1_norm]
            have hrew0 : (fun x => |f0 x| * |f1 x| ^ (q - 2) * |f2 x|) =
                fun x => |f0 x| * (|f1 x| ^ (q - 2) * |f2 x|) := funext fun x => mul_assoc _ _ _
            rw [hrew0]
            dsimp only [Function.comp_def] at hh1
            calc ∫ x, |f0 x| * (|f1 x| ^ (q - 2) * |f2 x|)
                ≤ (∫ x, |f0 x| ^ p1) ^ (1 / p1) * (∫ x, (|f1 x| ^ (q - 2) * |f2 x|) ^ p1') ^ (1 / p1') := hh1
              _ ≤ M (b - 1) * ((torusLpNorm q f1) ^ (q - 2) * M (b + 1)) := by
                  refine mul_le_mul h0_bd (hmul_step.trans (mul_le_mul_of_nonneg_left h2_norm (Real.rpow_nonneg (torusLpNorm_nonneg q f1) _)))
                    (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) _) _)
                    (hM_nn _ (by omega))
              _ = M (b - 1) * (torusLpNorm q f1) ^ (q - 2) * M (b + 1) := by ring
        calc ∫ x, |f1 x| ^ q
            ≤ (q - 1) * ∫ x, |f0 x| * |f1 x| ^ (q - 2) * |f2 x| := hibp_3d
          _ ≤ (q - 1) * (M (b - 1) * (torusLpNorm q f1) ^ (q - 2) * M (b + 1)) :=
              mul_le_mul_of_nonneg_left hholder (by linarith)
          _ = (q - 1) * M (b - 1) * (torusLpNorm q f1) ^ (q - 2) * M (b + 1) := by ring
      -- Divide by `(torusLpNorm q f1)^{q-2}` and note `q - 1 ≤ 2 * r - 1`.
      have hq1_le : q - 1 ≤ 2 * (r : ℝ) - 1 := by
        dsimp only [q]
        have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
        have : 2 * (r : ℝ) / (b : ℝ) ≤ 2 * (r : ℝ) := div_le_self (by positivity) this
        linarith
      have hsq : (torusLpNorm q f1) ^ 2 ≤ (2 * (r : ℝ) - 1) * M (b - 1) * M (b + 1) := by
        by_cases hz : torusLpNorm q f1 = 0
        · rw [hz, zero_pow two_ne_zero]
          have h2r1 : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          exact mul_nonneg (mul_nonneg h2r1 (hM_nn _ (by omega))) (hM_nn _ (by omega))
        · have hpos : 0 < torusLpNorm q f1 := lt_of_le_of_ne (torusLpNorm_nonneg q f1) (Ne.symm hz)
          have hpow_eq : ∫ x, |f1 x| ^ q = (torusLpNorm q f1) ^ q := by
            unfold torusLpNorm
            rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity),
                one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          rw [hpow_eq] at hI_pos
          have hsplit : (torusLpNorm q f1) ^ q = (torusLpNorm q f1) ^ (2 : ℝ) * (torusLpNorm q f1) ^ (q - 2) := by
            rw [← Real.rpow_add hpos]; congr 1; ring
          rw [hsplit, Real.rpow_two] at hI_pos
          have hle1 : (torusLpNorm q f1) ^ 2 ≤ (q - 1) * M (b - 1) * M (b + 1) :=
            le_of_mul_le_mul_right (by linarith :
              (torusLpNorm q f1) ^ 2 * (torusLpNorm q f1) ^ (q - 2) ≤
                ((q - 1) * M (b - 1) * M (b + 1)) * (torusLpNorm q f1) ^ (q - 2))
              (Real.rpow_pos_of_pos hpos (q - 2))
          exact hle1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hq1_le (hM_nn _ (by omega))) (hM_nn _ (by omega)))
      exact (Real.sqrt_sq (torusLpNorm_nonneg q f1)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hsq := pow_le_pow_left₀ (hM_nn b (by omega)) hsup_le 2
    have h2r1 : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rwa [Real.sq_sqrt (mul_nonneg (mul_nonneg h2r1 (hM_nn _ (by omega))) (hM_nn _ (by omega)))] at hsq
  -- Apply `sq_le_mul_imp_pow_le` to `c_k = K^{k²/2} M_k`.
  let K : ℝ := 2 * (r : ℝ) - 1
  have hK_pos : 0 < K := by
    dsimp only [K]
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let c : ℕ → ℝ := fun k => K ^ (((k : ℝ) ^ 2) / 2) * M k
  have hc_pow := sq_le_mul_imp_pow_le (r := r) (c := c)
    (fun k hk => mul_nonneg (by positivity) (hM_nn k hk))
    (fun b hb1 hbr => by
      have h1 := hlog_M b hb1 hbr
      have hpow_eq : (K ^ (((b : ℝ) ^ 2) / 2)) ^ 2 * K =
          K ^ ((((b - 1 : ℕ) : ℝ) ^ 2) / 2) * K ^ ((((b + 1 : ℕ) : ℝ) ^ 2) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK_pos.le,
            ← Real.rpow_add_one hK_pos.ne', ← Real.rpow_add hK_pos]
        congr 1; rw [Nat.cast_sub hb1]; push_cast; ring
      calc (c b) ^ 2 = (K ^ (((b : ℝ) ^ 2) / 2)) ^ 2 * (M b) ^ 2 := mul_pow _ _ 2
        _ ≤ (K ^ (((b : ℝ) ^ 2) / 2)) ^ 2 * (K * M (b - 1) * M (b + 1)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ((K ^ (((b : ℝ) ^ 2) / 2)) ^ 2 * K) * (M (b - 1) * M (b + 1)) := by ring
        _ = c (b - 1) * c (b + 1) := by rw [hpow_eq]; dsimp only [c]; ring)
    (a := a) (by omega)
  have hMa_le : M a ≤ K ^ (((a * (r - a) : ℕ) : ℝ) / 2) *
      M0 ^ (1 - (a : ℝ) / (r : ℝ)) * Mr ^ ((a : ℝ) / (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < r := by positivity
    have hrt := Real.rpow_le_rpow (pow_nonneg (mul_nonneg (by positivity) (hM_nn a (by omega))) r)
      hc_pow (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    have hL : ((c a) ^ r) ^ (1 / (r : ℝ)) = c a := by
      rw [← Real.rpow_natCast (c a) r, ← Real.rpow_mul (mul_nonneg (by positivity) (hM_nn a (by omega))),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    have hR : ((c 0) ^ (r - a) * (c r) ^ a) ^ (1 / (r : ℝ)) =
        (c 0) ^ (1 - (a : ℝ) / (r : ℝ)) * (c r) ^ ((a : ℝ) / (r : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg (mul_nonneg (by positivity) (hM_nn 0 (Nat.zero_le r))) _)
            (pow_nonneg (mul_nonneg (by positivity) (hM_nn r le_rfl)) _),
          ← Real.rpow_natCast (c 0) (r - a), ← Real.rpow_mul (mul_nonneg (by positivity) (hM_nn 0 (Nat.zero_le r))),
          ← Real.rpow_natCast (c r) a, ← Real.rpow_mul (mul_nonneg (by positivity) (hM_nn r le_rfl))]
      congr 2
      · rw [Nat.cast_sub (by omega)]; field_simp [hr_pos.ne']
      · field_simp [hr_pos.ne']
    rw [hL, hR] at hrt
    have hc0 : c 0 = M0 := by dsimp only [c]; simp [hM0_eq]
    have hcr : c r = K ^ (((r : ℝ) ^ 2) / 2) * Mr := by dsimp only [c]; rw [hMr_eq]
    rw [hc0, hcr, Real.mul_rpow (by positivity) hMr_nn,
        ← Real.rpow_mul hK_pos.le] at hrt
    have hdiv := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ K ^ (-(((a : ℝ) ^ 2) / 2)))
    have hKL : K ^ (-(((a : ℝ) ^ 2) / 2)) * c a = M a := by
      dsimp only [c]; rw [← mul_assoc, ← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hKR : K ^ (-(((a : ℝ) ^ 2) / 2)) *
        (M0 ^ (1 - (a : ℝ) / (r : ℝ)) * (K ^ (((r : ℝ) ^ 2) / 2 * ((a : ℝ) / (r : ℝ))) * Mr ^ ((a : ℝ) / (r : ℝ)))) =
        K ^ (((a * (r - a) : ℕ) : ℝ) / 2) *
          M0 ^ (1 - (a : ℝ) / (r : ℝ)) * Mr ^ ((a : ℝ) / (r : ℝ)) := by
      have hexp : -(((a : ℝ) ^ 2) / 2) + ((r : ℝ) ^ 2) / 2 * ((a : ℝ) / (r : ℝ)) =
          ((a * (r - a) : ℕ) : ℝ) / 2 := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; field_simp [hr_pos.ne']; ring
      calc _ = (K ^ (-(((a : ℝ) ^ 2) / 2)) * K ^ (((r : ℝ) ^ 2) / 2 * ((a : ℝ) / (r : ℝ)))) *
                M0 ^ (1 - (a : ℝ) / (r : ℝ)) * Mr ^ ((a : ℝ) / (r : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hK_pos, hexp]
    rwa [hKL, hKR] at hdiv
  have hmem : μ ∈ multiIdxEq a := mem_multiIdxEq.mpr hμ
  have hle_Ma : torusLpNorm (2 * (r : ℝ) / (a : ℝ))
      (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift μ)) ≤ M a := by
    dsimp only [M]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact Finset.le_sup' (f := fun ν =>
      torusLpNorm (2 * (r : ℝ) / (a : ℝ))
        (realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (lift ν))) hmem
  exact hle_Ma.trans hMa_le

/-! ## `L^∞` Kato–Ponce / Commutator Estimate on `GalerkinSpace N` -/

/-- Explicit commutator constant `C_KP(m)` for integer `m ≥ 3`. -/
def commutatorConst (m : ℕ) : ℝ :=
  9 * (∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
    ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ i, β i ≤ α i) ∧ β ≠ α),
      (∏ i : Fin 3, ((α i).choose (β i) : ℝ)) *
        (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4)) + 1

theorem commutatorConst_pos (m : ℕ) : 0 < commutatorConst m := by
  unfold commutatorConst
  have hnn : 0 ≤ ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
      ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ i, β i ≤ α i) ∧ β ≠ α),
        (∏ i : Fin 3, ((α i).choose (β i) : ℝ)) *
          (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) := by
    refine Finset.sum_nonneg fun α _ => mul_nonneg (Nat.cast_nonneg _) ?_
    refine Finset.sum_nonneg fun β hβ => mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) ?_
    by_cases hm : m = 0
    · subst hm
      simp only [Finset.mem_filter, mem_multiIdxFinset] at hβ
      have hα0 : multiOrder α = 0 := by
        have := mem_multiIdxFinset.mp ‹α ∈ multiIdxFinset 0›; omega
      exfalso; apply hβ.2.2; funext i
      have h0 := hβ.2.1 0; have h1 := hβ.2.1 1; have h2 := hβ.2.1 2
      unfold multiOrder at hα0
      fin_cases i
      · change β 0 = α 0; omega
      · change β 1 = α 1; omega
      · change β 2 = α 2; omega
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      exact Real.rpow_nonneg (by linarith) _
  linarith

private noncomputable abbrev commLift (N m : ℕ) (u : PeriodicSobolevVec 3 0)
    (i : Fin 3) (α : Fin 3 → ℕ) : PeriodicSobolev 3 2 :=
  PeriodicSobolev.ofCoeff 2
    (fun k => multiSymbol α k * ((galerkinLift N (s := 0) (t := m) u) i).coeff k) <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by
        simp [coeff_galerkinLift, hk]

private noncomputable abbrev commF (N m : ℕ) (u : PeriodicSobolevVec 3 0)
    (i : Fin 3) (α : Fin 3 → ℕ) : UnitAddTorus (Fin 3) → ℝ :=
  realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (commLift N m u i α)

private theorem commutator_parseval_real (f g : PeriodicSobolev 3 2)
    (hfr : PeriodicSobolev.IsRealValued f) (hgr : PeriodicSobolev.IsRealValued g) :
    (⟪PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) f,
      PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) g⟫_ℂ).re =
      ∫ x : UnitAddTorus (Fin 3),
        realValTorus (by norm_num : (3 : ℝ) < 2 * 2) f x *
          realValTorus (by norm_num : (3 : ℝ) < 2 * 2) g x := by
  have hL2 := (PeriodicSobolev.toL2Equiv 3).inner_map_map
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) f)
    (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) g)
  rw [← hL2, L2.inner_def]
  have hcf : ∀ᵐ x ∂volume, PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) f) x =
      toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) f x := by
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) f)
    rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) f] at h1
    exact h1
  have hcg : ∀ᵐ x ∂volume, PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) g) x =
      toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) g x := by
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) g)
    rw [toLp_toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) g] at h1
    exact h1
  have hrf := (PeriodicSobolev.isRealValued_iff_toL2_ae_real (by norm_num : (0 : ℝ) ≤ 2) f).mp hfr
  have hrg := (PeriodicSobolev.isRealValued_iff_toL2_ae_real (by norm_num : (0 : ℝ) ≤ 2) g).mp hgr
  have hint : Integrable (fun x =>
      ⟪PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) f) x,
        PeriodicSobolev.toL2Equiv 3 (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) g) x⟫_ℂ) volume :=
    L2.integrable_inner _ _
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae ?_
  filter_upwards [hcf, hcg, hrf, hrg] with x hfx hgx hrx hry
  simp only [Complex.reCLM_apply, RCLike.inner_apply, realValTorus]
  rw [hfx, hgx, show toContinuousMapCLM _ f x = ((toContinuousMapCLM _ f x).re : ℂ) from
        Complex.ext rfl (by rw [← hfx]; simpa [PeriodicSobolev.toL2CLM] using hrx),
      show toContinuousMapCLM _ g x = ((toContinuousMapCLM _ g x).re : ℂ) from
        Complex.ext rfl (by rw [← hgx]; simpa [PeriodicSobolev.toL2CLM] using hry),
      Complex.conj_ofReal]
  norm_cast; ring

private theorem commutator_drop_leray {m : ℕ} (hm : 3 ≤ m) (N : ℕ)
    {u : PeriodicSobolevVec 3 0} (hu : u ∈ GalerkinSpace N) :
    (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u),
        galerkinLift N (s := 0) (t := m) u⟫_ℂ).re =
      ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
        ∑ i : Fin 3, ∫ x : UnitAddTorus (Fin 3),
          (∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
            (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
              commF N m u j (α - β) x * commF N m u i (β + Pi.single j 1) x) *
          commF N m u i α x := by
  let v : PeriodicSobolevVec 3 m := galerkinLift N (s := 0) (t := m) u
  have hv_real : IsRealVec v := isRealVec_galerkinLift N hu.2
  have hv_div : IsDivFree v := isDivFree_galerkinLift N u
  have hv_supp : ∀ i k, k ∉ freqCube 3 N → (v i).coeff k = 0 := fun i k hk => by
    simp [v, coeff_galerkinLift, hk]
  let inc : PeriodicSobolevVec 3 m → PeriodicSobolevVec 3 0 := inclusionVec (by positivity)
  have hinc_v : inc v = u := by dsimp only [inc, v]; rw [inclusionVec_galerkinLift, hu.1]
  let hlift_fn : Fin 3 → (Fin 3 → ℕ) → PeriodicSobolev 3 2 := fun i α =>
    PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol α k * (v i).coeff k) <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp i k hk]
  let F : Fin 3 → (Fin 3 → ℕ) → UnitAddTorus (Fin 3) → ℝ := fun i α =>
    realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn i α)
  have hparseval_real := commutator_parseval_real
  have hconv_coeff : ∀ i k,
      (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i).coeff k =
        if k ∈ freqCube 3 N then leraySymbol k (fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k) i else 0 := by
    intro i k
    rw [coeff_galerkinLift]
    by_cases hk : k ∈ freqCube 3 N
    · simp only [hk, ↓reduceIte, galerkinConvCLM_apply, coeff_galerkinLift,
        coeff_lerayConvCLM, leraySymbol_idem]
      have hdiv_eq : (fun l => divConvectiveCoeff u u l k) =
          fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k := by
        funext l
        have hu1 : inclusionVec (by norm_num : (0 : ℝ) ≤ 1) (galerkinLift N (s := 0) (t := 1) u) = u := by
          rw [inclusionVec_galerkinLift, hu.1]
        have h := convectiveCoeff_eq_divConvectiveCoeff (isDivFree_galerkinLift N u)
          (galerkinLift N (s := 0) (t := 1) u) l k
        rw [hu1] at h; exact h.symm
      rw [hdiv_eq]
    · simp [hk]
  have hcoeff_sum : ∀ α ∈ multiIdxFinset m,
      ∑ i : Fin 3, (⟪iterPartialHm m α
          (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i),
        iterPartialHm m α (v i)⟫_ℂ).re =
      ∑ i : Fin 3, ∫ x : UnitAddTorus (Fin 3),
        (∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
          (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
            F j (α - β) x * F i (β + Pi.single j 1) x) * F i α x := by
    intro α hα
    let w := PeriodicSobolevVec 3 2
    let adv : Fin 3 → PeriodicSobolev 3 2 := fun i =>
      PeriodicSobolev.ofCoeff 2 (fun k =>
        multiSymbol α k * convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) i k) <| by
        refine memℓp_of_ne_finset_zero (s := freqCube 3 (2 * N)) fun k hk => ?_
        apply mul_eq_zero_of_right
        unfold convectiveCoeff
        refine Finset.sum_eq_zero fun j _ => ?_
        refine (tsum_congr fun l => ?_).trans tsum_zero
        by_cases hl : l ∈ freqCube 3 N
        · have hkl : k - l ∉ freqCube 3 N := fun hmem => hk (by
            rw [mem_freqCube_iff] at hl hmem ⊢; intro p
            have h1 := hl p; have h2 := hmem p
            have : k p = l p + (k - l) p := by simp
            rw [this]; have := abs_add_le (l p) ((k - l) p); omega)
          simp [coeff_partialDerivH1, coeff_galerkinLift, hkl]
        · have hu0 : (u j).coeff l = 0 := by
            have := congrArg (fun w : PeriodicSobolevVec 3 0 => (w j).coeff l) hinc_v
            simp only [inc, coeff_inclusionVec] at this
            rw [← this]; exact hv_supp j l hl
          simp [hu0]
    have hreal_adv : ∀ i, PeriodicSobolev.IsRealValued (adv i) := fun i k => by
      simp only [adv, PeriodicSobolev.coeff_ofCoeff, map_mul, conj_multiSymbol]
      congr 1; unfold convectiveCoeff; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsum := summable_mul_coeff (u j) (partialDerivH1 j (galerkinLift N (s := 0) (t := 1) u i)) k
      have hhas := hsum.hasSum.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
      have h1 : conj (∑' l : Fin 3 → ℤ, (u j).coeff l *
            (partialDerivH1 j (galerkinLift N (s := 0) (t := 1) u i)).coeff (k - l)) =
          ∑' l : Fin 3 → ℤ, conj ((u j).coeff l *
            (partialDerivH1 j (galerkinLift N (s := 0) (t := 1) u i)).coeff (k - l)) :=
        hhas.tsum_eq.symm
      rw [h1, ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
      refine tsum_congr fun l => ?_
      simp only [map_mul, Equiv.neg_apply, ← hu.2 j l]
      congr 1
      have hpr : PeriodicSobolev.IsRealValued (partialDerivH1 j (galerkinLift N (s := 0) (t := 1) u i)) :=
        isRealValued_partialDerivCLM j 0 fun q => by
          change (PeriodicSobolev.inclusionCLM _ (galerkinLift N (s := 0) (t := 1) u i)).coeff (-q) =
            conj ((PeriodicSobolev.inclusionCLM _ (galerkinLift N (s := 0) (t := 1) u i)).coeff q)
          rw [PeriodicSobolev.coeff_inclusionCLM, PeriodicSobolev.coeff_inclusionCLM]
          exact isRealVec_galerkinLift N hu.2 i q
      rw [← hpr (k - l)]; congr 2; abel
    have hinner_eq : ∑ i : Fin 3,
          (⟪iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i),
            iterPartialHm m α (v i)⟫_ℂ).re =
        ∑ i : Fin 3, (⟪PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (adv i),
          PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn i α)⟫_ℂ).re := by
      rw [← Complex.re_sum, ← Complex.re_sum]; congr 1
      have hS1 : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
          conj ((iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i)).coeff k) *
            (iterPartialHm m α (v i)).coeff k :=
        fun i => (PeriodicSobolev.hasSum_inner_eq
          (iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i))
          (iterPartialHm m α (v i))).summable.congr fun k => by simp
      have hS2 : ∀ i : Fin 3, Summable fun k : Fin 3 → ℤ =>
          conj ((adv i).coeff k) * (hlift_fn i α).coeff k :=
        fun i => (PeriodicSobolev.hasSum_inner_eq
          (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (adv i))
          (PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn i α))).summable.congr fun k => by simp
      simp_rw [PeriodicSobolev.inner_eq_tsum, Real.rpow_zero, Complex.ofReal_one, one_mul,
        PeriodicSobolev.coeff_inclusionCLM]
      rw [← Summable.tsum_finsetSum fun i _ => hS1 i, ← Summable.tsum_finsetSum fun i _ => hS2 i]
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ freqCube 3 N
      · have hsym := leraySymbol_inner_eq k
          (fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k)
          (fun l => (v l).coeff k)
        have hfix : leraySymbol k (fun l => (v l).coeff k) = fun l => (v l).coeff k := by
          funext l; rw [← coeff_lerayProjCLM m v l k, (isDivFree_iff_lerayProjCLM_eq_self v).mp hv_div]
        rw [hfix] at hsym
        have hrew : ∑ i : Fin 3,
              conj ((iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i)).coeff k) *
                (iterPartialHm m α (v i)).coeff k =
            (((‖multiSymbol α k‖ ^ 2 : ℝ) : ℂ)) *
              ∑ i : Fin 3, conj (leraySymbol k (fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k) i) *
                (v i).coeff k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [coeff_iterPartialHm_of_le (mem_multiIdxFinset.mp hα), hconv_coeff, hk, ↓reduceIte, map_mul]
          have hms : conj (multiSymbol α k) * multiSymbol α k = ((‖multiSymbol α k‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc conj (multiSymbol α k) * conj (leraySymbol k (fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k) i) *
                  (multiSymbol α k * (v i).coeff k)
              = (conj (multiSymbol α k) * multiSymbol α k) *
                  (conj (leraySymbol k (fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k) i) * (v i).coeff k) := by ring
            _ = ((‖multiSymbol α k‖ ^ 2 : ℝ) : ℂ) *
                  (conj (leraySymbol k (fun l => convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) l k) i) * (v i).coeff k) := by rw [hms]
        rw [hrew, hsym, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [adv, hlift_fn, PeriodicSobolev.coeff_ofCoeff, map_mul]
        have hms : conj (multiSymbol α k) * multiSymbol α k = ((‖multiSymbol α k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← hms]; ring
      · have hL : ∑ i : Fin 3, conj ((iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i)).coeff k) *
              (iterPartialHm m α (v i)).coeff k = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [coeff_iterPartialHm_of_le (mem_multiIdxFinset.mp hα), hv_supp i k hk]
        have hR : ∑ i : Fin 3, conj ((adv i).coeff k) * (hlift_fn i α).coeff k = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hv_supp i k hk, hlift_fn]
        rw [hL, hR]
    rw [hinner_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hparseval_real (adv i) (hlift_fn i α) (hreal_adv i)
      (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real i k])]
    congr 1; funext x; congr 1
    -- Pointwise Leibniz rule for finite trigonometric polynomials: `∂^α (v · ∇ v_i) = ∑_j ∑_{β ≤ α} C(α,β) ∂^{α-β} v_j ∂^{β+e_j} v_i`.
    have hadv_pt : realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (adv i) x =
        ∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
          (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * F j (α - β) x * F i (β + Pi.single j 1) x := by
      have hF_sum : ∀ l γ, toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn l γ) x =
          ∑ q ∈ freqCube 3 N, multiSymbol γ q * (v l).coeff q * UnitAddTorus.mFourier q x := by
        intro l γ
        rw [← (hasSum_toContinuousMapCLM_apply _ (hlift_fn l γ) x).tsum_eq]
        rw [tsum_eq_sum (s := freqCube 3 N) fun q hq => by simp [hlift_fn, hv_supp l q hq]]
        exact Finset.sum_congr rfl fun q _ => by simp [hlift_fn]
      have hF_real : ∀ l γ, (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn l γ) x).im = 0 := by
        intro l γ
        have hS : (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn l γ) x) =
            conj (toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn l γ) x) := by
          rw [hF_sum, map_sum]
          have hbi : ∑ q ∈ freqCube 3 N, conj (multiSymbol γ q * (v l).coeff q * UnitAddTorus.mFourier q x) =
              ∑ q ∈ freqCube 3 N, multiSymbol γ (-q) * (v l).coeff (-q) * UnitAddTorus.mFourier (-q) x :=
            Finset.sum_congr rfl fun q _ => by
              rw [map_mul, map_mul, conj_multiSymbol, hv_real l q, UnitAddTorus.mFourier_neg]
          rw [hbi]
          exact Finset.sum_nbij' Neg.neg Neg.neg
            (fun q hq => by simpa [mem_freqCube_iff] using hq)
            (fun q hq => by simpa [mem_freqCube_iff] using hq)
            (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun q _ => by simp)
        exact Complex.conj_eq_iff_im.mp hS.symm
      have hcx : toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (adv i) x =
          ∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
            ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ) *
              toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn j (α - β)) x *
              toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn i (β + Pi.single j 1)) x := by
        rw [← (hasSum_toContinuousMapCLM_apply _ (adv i) x).tsum_eq]
        rw [tsum_eq_sum (s := freqCube 3 (2 * N)) fun k hk => by
          simp only [adv, PeriodicSobolev.coeff_ofCoeff]
          have hc0 : convectiveCoeff u (galerkinLift N (s := 0) (t := 1) u) i k = 0 := by
            unfold convectiveCoeff
            refine Finset.sum_eq_zero fun j _ => (tsum_congr fun l => ?_).trans tsum_zero
            by_cases hl : l ∈ freqCube 3 N
            · have hkl : k - l ∉ freqCube 3 N := fun hmem => hk (by
                rw [mem_freqCube_iff] at hl hmem ⊢; intro p
                have h1 := hl p; have h2 := hmem p
                have : k p = l p + (k - l) p := by simp
                rw [this]; have := abs_add_le (l p) ((k - l) p); omega)
              simp [coeff_partialDerivH1, coeff_galerkinLift, hkl]
            · have hu0 : (u j).coeff l = 0 := by
                have := congrArg (fun w : PeriodicSobolevVec 3 0 => (w j).coeff l) hinc_v
                simp only [inc, coeff_inclusionVec] at this
                rw [← this]; exact hv_supp j l hl
              simp [hu0]
          simp [hc0]]
        simp only [adv, PeriodicSobolev.coeff_ofCoeff, convectiveCoeff, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hLHS : ∑ k ∈ freqCube 3 (2 * N),
              multiSymbol α k * (∑' l : Fin 3 → ℤ, (u j).coeff l *
                (partialDerivH1 j (galerkinLift N (s := 0) (t := 1) u i)).coeff (k - l)) *
                UnitAddTorus.mFourier k x =
            ∑ l ∈ freqCube 3 N, ∑ q ∈ freqCube 3 N,
              multiSymbol α (l + q) * ((v j).coeff l * (multiSymbol (Pi.single j 1) q * (v i).coeff q)) *
                UnitAddTorus.mFourier (l + q) x := by
          have hconv : ∀ k ∈ freqCube 3 (2 * N),
              (∑' l : Fin 3 → ℤ, (u j).coeff l *
                (partialDerivH1 j (galerkinLift N (s := 0) (t := 1) u i)).coeff (k - l)) =
              ∑ l ∈ freqCube 3 N, (v j).coeff l *
                (if k - l ∈ freqCube 3 N then multiSymbol (Pi.single j 1) (k - l) * (v i).coeff (k - l) else 0) := by
            intro k _
            have huv : ∀ l, (u j).coeff l = (v j).coeff l := fun l => by
              have := congrArg (fun w : PeriodicSobolevVec 3 0 => (w j).coeff l) hinc_v
              simpa only [inc, coeff_inclusionVec] using this.symm
            rw [tsum_eq_sum (s := freqCube 3 N) fun l hl => by
              rw [huv l, hv_supp j l hl, zero_mul]]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [huv l]; congr 1
            rw [coeff_partialDerivH1, coeff_galerkinLift]
            by_cases hkl : k - l ∈ freqCube 3 N
            · simp [hkl, v, coeff_galerkinLift, multiSymbol_single]
            · simp [hkl]
          rw [Finset.sum_congr rfl fun k hk => by rw [hconv k hk]]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hfilt : ∑ k ∈ freqCube 3 (2 * N),
                multiSymbol α k * ((v j).coeff l *
                  (if k - l ∈ freqCube 3 N then multiSymbol (Pi.single j 1) (k - l) * (v i).coeff (k - l) else 0)) *
                  UnitAddTorus.mFourier k x =
              ∑ k ∈ (freqCube 3 (2 * N)).filter (fun k => k - l ∈ freqCube 3 N),
                multiSymbol α k * ((v j).coeff l *
                  (multiSymbol (Pi.single j 1) (k - l) * (v i).coeff (k - l))) *
                  UnitAddTorus.mFourier k x := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          rw [hfilt]
          refine Finset.sum_nbij' (fun k => k - l) (fun q => l + q) ?_ ?_ ?_ ?_ ?_
          · intro k hk; exact (Finset.mem_filter.mp hk).2
          · intro q hq
            refine Finset.mem_filter.mpr ⟨?_, by simpa using hq⟩
            rw [mem_freqCube_iff] at hl hq ⊢; intro p
            have h1 := hl p; have h2 := hq p; have h3 := abs_add_le (l p) (q p)
            change |l p + q p| ≤ ((2 * N : ℕ) : ℤ); push_cast; linarith
          · intro k _; simp
          · intro q _; simp
          · intro k _; rw [add_sub_cancel]
        -- Wait: rewrite `Finset.sum_nbij'` cleanly with filter!
        rw [hLHS]
        have hbin : ∀ l q : Fin 3 → ℤ,
            multiSymbol α (l + q) =
              ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
                ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ) *
                  multiSymbol (α - β) l * multiSymbol β q := by
          intro l q
          have h1 : ∀ p : Fin 3,
              (Complex.I * (torusFreq (l + q) p : ℂ)) ^ (α p) =
                ∑ b ∈ Finset.range (α p + 1),
                  ((α p).choose b : ℂ) * (Complex.I * (torusFreq l p : ℂ)) ^ (α p - b) *
                    (Complex.I * (torusFreq q p : ℂ)) ^ b := fun p => by
            have hadd : Complex.I * (torusFreq (l + q) p : ℂ) =
                Complex.I * (torusFreq q p : ℂ) + Complex.I * (torusFreq l p : ℂ) := by
              rw [torusFreq_add, PiLp.add_apply, Complex.ofReal_add]; ring
            rw [hadd, add_pow]
            refine Finset.sum_congr rfl fun b _ => by ring
          unfold multiSymbol
          simp_rw [h1, Fin.prod_univ_three]
          have hexp3 : (∑ b0 ∈ Finset.range (α 0 + 1),
                  ((α 0).choose b0 : ℂ) * (Complex.I * (torusFreq l 0 : ℂ)) ^ (α 0 - b0) * (Complex.I * (torusFreq q 0 : ℂ)) ^ b0) *
                (∑ b1 ∈ Finset.range (α 1 + 1),
                  ((α 1).choose b1 : ℂ) * (Complex.I * (torusFreq l 1 : ℂ)) ^ (α 1 - b1) * (Complex.I * (torusFreq q 1 : ℂ)) ^ b1) *
                (∑ b2 ∈ Finset.range (α 2 + 1),
                  ((α 2).choose b2 : ℂ) * (Complex.I * (torusFreq l 2 : ℂ)) ^ (α 2 - b2) * (Complex.I * (torusFreq q 2 : ℂ)) ^ b2) =
              ∑ b0 ∈ Finset.range (α 0 + 1), ∑ b1 ∈ Finset.range (α 1 + 1), ∑ b2 ∈ Finset.range (α 2 + 1),
                (((α 0).choose b0 : ℂ) * (Complex.I * (torusFreq l 0 : ℂ)) ^ (α 0 - b0) * (Complex.I * (torusFreq q 0 : ℂ)) ^ b0) *
                (((α 1).choose b1 : ℂ) * (Complex.I * (torusFreq l 1 : ℂ)) ^ (α 1 - b1) * (Complex.I * (torusFreq q 1 : ℂ)) ^ b1) *
                (((α 2).choose b2 : ℂ) * (Complex.I * (torusFreq l 2 : ℂ)) ^ (α 2 - b2) * (Complex.I * (torusFreq q 2 : ℂ)) ^ b2) := by
            rw [mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b0 _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            conv_lhs =>
              arg 2; ext b1
              rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
          let B := (Finset.range (α 0 + 1)) ×ˢ ((Finset.range (α 1 + 1)) ×ˢ (Finset.range (α 2 + 1)))
          have hsum_eq : ∑ b0 ∈ Finset.range (α 0 + 1), ∑ b1 ∈ Finset.range (α 1 + 1),
                ∑ b2 ∈ Finset.range (α 2 + 1),
                  (((α 0).choose b0 : ℂ) * (Complex.I * (torusFreq l 0 : ℂ)) ^ (α 0 - b0) * (Complex.I * (torusFreq q 0 : ℂ)) ^ b0) *
                  (((α 1).choose b1 : ℂ) * (Complex.I * (torusFreq l 1 : ℂ)) ^ (α 1 - b1) * (Complex.I * (torusFreq q 1 : ℂ)) ^ b1) *
                  (((α 2).choose b2 : ℂ) * (Complex.I * (torusFreq l 2 : ℂ)) ^ (α 2 - b2) * (Complex.I * (torusFreq q 2 : ℂ)) ^ b2) =
              ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
                ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ) *
                  (∏ p : Fin 3, (Complex.I * (torusFreq l p : ℂ)) ^ (α p - β p)) *
                  (∏ p : Fin 3, (Complex.I * (torusFreq q p : ℂ)) ^ (β p)) := by
            let φ : ℕ × ℕ × ℕ → (Fin 3 → ℕ) := fun t => ![t.1, t.2.1, t.2.2]
            have hprod : ∑ b0 ∈ Finset.range (α 0 + 1), ∑ b1 ∈ Finset.range (α 1 + 1),
                  ∑ b2 ∈ Finset.range (α 2 + 1),
                    (((α 0).choose b0 : ℂ) * (Complex.I * (torusFreq l 0 : ℂ)) ^ (α 0 - b0) * (Complex.I * (torusFreq q 0 : ℂ)) ^ b0) *
                    (((α 1).choose b1 : ℂ) * (Complex.I * (torusFreq l 1 : ℂ)) ^ (α 1 - b1) * (Complex.I * (torusFreq q 1 : ℂ)) ^ b1) *
                    (((α 2).choose b2 : ℂ) * (Complex.I * (torusFreq l 2 : ℂ)) ^ (α 2 - b2) * (Complex.I * (torusFreq q 2 : ℂ)) ^ b2) =
                ∑ t ∈ B,
                  (((α 0).choose t.1 : ℂ) * (Complex.I * (torusFreq l 0 : ℂ)) ^ (α 0 - t.1) * (Complex.I * (torusFreq q 0 : ℂ)) ^ t.1) *
                  (((α 1).choose t.2.1 : ℂ) * (Complex.I * (torusFreq l 1 : ℂ)) ^ (α 1 - t.2.1) * (Complex.I * (torusFreq q 1 : ℂ)) ^ t.2.1) *
                  (((α 2).choose t.2.2 : ℂ) * (Complex.I * (torusFreq l 2 : ℂ)) ^ (α 2 - t.2.2) * (Complex.I * (torusFreq q 2 : ℂ)) ^ t.2.2) := by
              dsimp only [B]
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [Finset.sum_product]
            rw [hprod]
            refine Finset.sum_nbij' φ (fun β => (β 0, β 1, β 2)) ?_ ?_ ?_ ?_ ?_
            · intro t ht
              simp only [B, Finset.mem_product, Finset.mem_range] at ht
              simp only [Finset.mem_filter, mem_multiIdxFinset]
              have hαm := mem_multiIdxFinset.mp hα
              refine ⟨by unfold multiOrder at hαm ⊢; simp [φ]; omega, fun p => by fin_cases p <;> simp [φ] <;> omega⟩
            · intro β hβ
              simp only [Finset.mem_filter] at hβ
              simp only [B, Finset.mem_product, Finset.mem_range]
              exact ⟨by have := hβ.2 0; omega, by have := hβ.2 1; omega, by have := hβ.2 2; omega⟩
            · intro t _; rfl
            · intro β _; funext p; fin_cases p <;> rfl
            · intro t _
              simp only [φ, Fin.prod_univ_three, Complex.ofReal_mul, Complex.ofReal_natCast,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons]
              ring
          rw [hexp3, hsum_eq]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp only [Fin.prod_univ_three, Pi.sub_apply]
        calc ∑ l ∈ freqCube 3 N, ∑ q ∈ freqCube 3 N,
                multiSymbol α (l + q) * ((v j).coeff l * (multiSymbol (Pi.single j 1) q * (v i).coeff q)) *
                  UnitAddTorus.mFourier (l + q) x
            = ∑ l ∈ freqCube 3 N, ∑ q ∈ freqCube 3 N,
                ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
                  ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ) *
                    (multiSymbol (α - β) l * (v j).coeff l * UnitAddTorus.mFourier l x) *
                    (multiSymbol (β + Pi.single j 1) q * (v i).coeff q * UnitAddTorus.mFourier q x) := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
              rw [hbin, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [UnitAddTorus.mFourier_add, multiSymbol_add]; ring
          _ = ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
                ∑ l ∈ freqCube 3 N, ∑ q ∈ freqCube 3 N,
                  ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ) *
                    (multiSymbol (α - β) l * (v j).coeff l * UnitAddTorus.mFourier l x) *
                    (multiSymbol (β + Pi.single j 1) q * (v i).coeff q * UnitAddTorus.mFourier q x) := by
              trans ∑ l ∈ freqCube 3 N, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
                  ∑ q ∈ freqCube 3 N,
                    ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ) *
                      (multiSymbol (α - β) l * (v j).coeff l * UnitAddTorus.mFourier l x) *
                      (multiSymbol (β + Pi.single j 1) q * (v i).coeff q * UnitAddTorus.mFourier q x)
              · exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
              · exact Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun β _ => ?_
              simp_rw [hF_sum]
              have hA := Finset.mul_sum (freqCube 3 N)
                (fun l => multiSymbol (α - β) l * (v j).coeff l * UnitAddTorus.mFourier l x)
                ((∏ p : Fin 3, ((α p).choose (β p) : ℝ) : ℝ) : ℂ)
              rw [hA, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
      unfold realValTorus
      rw [hcx, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h1 := hF_real j (α - β)
      have h2 := hF_real i (β + Pi.single j 1)
      simp only [F, realValTorus]
      rw [show toContinuousMapCLM _ (hlift_fn j (α - β)) x =
            ((toContinuousMapCLM _ (hlift_fn j (α - β)) x).re : ℂ) from Complex.ext rfl h1,
          show toContinuousMapCLM _ (hlift_fn i (β + Pi.single j 1)) x =
            ((toContinuousMapCLM _ (hlift_fn i (β + Pi.single j 1)) x).re : ℂ) from Complex.ext rfl h2]
      norm_cast
    rw [hadv_pt]
  rw [PiLp.inner_apply, Complex.re_sum]
  calc ∑ i : Fin 3, (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i, v i⟫_ℂ).re
      = ∑ i : Fin 3, ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
          (⟪iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i),
            iterPartialHm m α (v i)⟫_ℂ).re :=
        Finset.sum_congr rfl fun i _ => re_inner_hm_eq_multinomial m _ _
    _ = ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
          ∑ i : Fin 3, (⟪iterPartialHm m α (galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u) i),
            iterPartialHm m α (v i)⟫_ℂ).re := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun α hα => by rw [hcoeff_sum α hα]

private theorem commutator_term_top_zero {m : ℕ} (_hm : 3 ≤ m) (N : ℕ)
    {u : PeriodicSobolevVec 3 0} (_hu : u ∈ GalerkinSpace N) :
    ∀ α ∈ multiIdxFinset m, ∀ i : Fin 3,
      ∫ x : UnitAddTorus (Fin 3),
        (∑ j : Fin 3, commF N m u j 0 x * commF N m u i (α + Pi.single j 1) x) *
        commF N m u i α x = 0 := by
  let v : PeriodicSobolevVec 3 m := galerkinLift N (s := 0) (t := m) u
  have hv_div : IsDivFree v := isDivFree_galerkinLift N u
  have hv_supp : ∀ i k, k ∉ freqCube 3 N → (v i).coeff k = 0 := fun i k hk => by
    simp [v, coeff_galerkinLift, hk]
  let hlift_fn : Fin 3 → (Fin 3 → ℕ) → PeriodicSobolev 3 2 := fun i α =>
    PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol α k * (v i).coeff k) <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp i k hk]
  let F : Fin 3 → (Fin 3 → ℕ) → UnitAddTorus (Fin 3) → ℝ := fun i α =>
    realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn i α)
  intro α _ i
  have hsum_zero : ∀ j : Fin 3,
      ∫ x : UnitAddTorus (Fin 3), F j 0 x * F i (α + Pi.single j 1) x * F i α x =
        -(1 / 2 : ℝ) * ∫ x : UnitAddTorus (Fin 3), F j (Pi.single j 1) x * (F i α x) ^ 2 := by
    intro j
    have hF_cont : ∀ l γ, Continuous (F l γ) := fun l γ => continuous_realValTorus _ _
    have htot_j : ∫ x : UnitAddTorus (Fin 3),
        (F j 0 x * F i (α + Pi.single j 1) x * F i α x +
          (1 / 2 : ℝ) * F j (Pi.single j 1) x * (F i α x) ^ 2) = 0 := by
      refine (integral_torus3_swap_coord j
        (fun x => F j 0 x * F i (α + Pi.single j 1) x * F i α x +
          (1 / 2 : ℝ) * F j (Pi.single j 1) x * (F i α x) ^ 2)
        ((((hF_cont j 0).mul (hF_cont i (α + Pi.single j 1))).mul (hF_cont i α)).add
          ((continuous_const.mul (hF_cont j (Pi.single j 1))).mul ((hF_cont i α).pow 2)))).trans ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun x₀ _ => ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun x₁ _ => ?_
      let base : Fin 3 → ℝ := match j with
        | 0 => ![0, x₀, x₁] | 1 => ![x₀, 0, x₁] | 2 => ![x₀, x₁, 0]
      let γ : ℝ → UnitAddTorus (Fin 3) := fun t p => (Function.update base j t p : UnitAddCircle)
      let G : ℝ → ℝ := fun t => (1 / 2 : ℝ) * F j 0 (γ t) * (F i α (γ t)) ^ 2
      have hd_step : ∀ (l : Fin 3) (β : Fin 3 → ℕ) (t : ℝ),
          HasDerivAt (fun s : ℝ => F l β (γ s)) (F l (β + Pi.single j 1) (γ t)) t := by
        intro l β t
        have h := hasDerivAt_realValTorus_line (N := N) (hlift_fn l β)
          (fun k hk => by simp [hlift_fn, hv_supp l k hk]) j (Function.update base j t)
        have hup : ∀ s : ℝ, Function.update (Function.update base j t) j s = Function.update base j s :=
          fun s => by funext p; simp [Function.update_idem]
        simp_rw [hup, Function.update_self] at h
        have heq_df : PeriodicSobolev.ofCoeff 2
            (fun k => multiSymbol (Pi.single j 1) k * (hlift_fn l β).coeff k)
            (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by
              simp [hlift_fn, hv_supp l k hk]) = hlift_fn l (β + Pi.single j 1) := by
          apply PeriodicSobolev.ext_coeff; intro k
          simp only [hlift_fn, PeriodicSobolev.coeff_ofCoeff, multiSymbol_add]; ring
        simpa only [F, γ, heq_df] using h
      have hdG : ∀ t : ℝ, HasDerivAt G
          (F j 0 (γ t) * F i (α + Pi.single j 1) (γ t) * F i α (γ t) +
            (1 / 2 : ℝ) * F j (Pi.single j 1) (γ t) * (F i α (γ t)) ^ 2) t := fun t => by
        have hd1 := hd_step j 0 t
        have hd2 := (hd_step i α t).pow 2
        exact ((hd1.const_mul (1 / 2 : ℝ)).mul hd2).congr_deriv (by
          rw [zero_add]; norm_num; ring)
      have hcont_d : Continuous (fun t : ℝ =>
          F j 0 (γ t) * F i (α + Pi.single j 1) (γ t) * F i α (γ t) +
            (1 / 2 : ℝ) * F j (Pi.single j 1) (γ t) * (F i α (γ t)) ^ 2) := by
        have hγc : Continuous γ := continuous_pi fun p => continuous_quotient_mk'.comp (show Continuous (fun t : ℝ => Function.update base j t p) from by
          by_cases hp : p = j
          · subst hp; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hp]; exact continuous_const)
        exact (((continuous_realValTorus _ _).comp hγc).mul
          ((continuous_realValTorus _ _).comp hγc) |>.mul
          ((continuous_realValTorus _ _).comp hγc)).add
          ((continuous_const.mul ((continuous_realValTorus _ _).comp hγc)).mul
            (((continuous_realValTorus _ _).comp hγc).pow 2))
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdG t)
            (hcont_d.intervalIntegrable 0 1)]
      have hγ01 : γ 1 = γ 0 := by
        funext p; by_cases hp : p = j
        · subst hp; simp only [γ, Function.update_self]; norm_cast
          exact QuotientAddGroup.eq.mpr (by simp)
        · simp [γ, Function.update_of_ne hp]
      simp [G, hγ01]
    have hint_of_cont : ∀ (g : UnitAddTorus (Fin 3) → ℝ), Continuous g → Integrable g volume :=
      fun g hg => integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
    rw [integral_add
          (f := fun x => F j 0 x * F i (α + Pi.single j 1) x * F i α x)
          (g := fun x => (1 / 2 : ℝ) * F j (Pi.single j 1) x * (F i α x) ^ 2)
          (hint_of_cont _ (((hF_cont j 0).mul (hF_cont i (α + Pi.single j 1))).mul (hF_cont i α)))
          (hint_of_cont _ ((continuous_const.mul (hF_cont j (Pi.single j 1))).mul ((hF_cont i α).pow 2)))] at htot_j
    have hcm : ∫ x : UnitAddTorus (Fin 3), (1 / 2 : ℝ) * F j (Pi.single j 1) x * (F i α x) ^ 2 =
        (1 / 2 : ℝ) * ∫ x : UnitAddTorus (Fin 3), F j (Pi.single j 1) x * (F i α x) ^ 2 := by
      simp_rw [mul_assoc]; exact integral_const_mul _ _
    linarith [htot_j, hcm]
  have hF_cont : ∀ l γ, Continuous (F l γ) := fun l γ => continuous_realValTorus _ _
  have hint_of_cont : ∀ (g : UnitAddTorus (Fin 3) → ℝ), Continuous g → Integrable g volume :=
    fun g hg => integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
  have htot : ∫ x, (∑ j : Fin 3, F j 0 x * F i (α + Pi.single j 1) x) * F i α x =
      -(1 / 2 : ℝ) * ∫ x, (∑ j : Fin 3, F j (Pi.single j 1) x) * (F i α x) ^ 2 := by
    simp_rw [Finset.sum_mul]
    have hL := integral_finsetSum (μ := volume) Finset.univ
      (f := fun j x => F j 0 x * F i (α + Pi.single j 1) x * F i α x) fun j _ =>
        hint_of_cont _ (((hF_cont j 0).mul (hF_cont i (α + Pi.single j 1))).mul (hF_cont i α))
    have hR := integral_finsetSum (μ := volume) Finset.univ
      (f := fun j x => F j (Pi.single j 1) x * (F i α x) ^ 2) fun j _ =>
        hint_of_cont _ ((hF_cont j (Pi.single j 1)).mul ((hF_cont i α).pow 2))
    rw [hL, hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hsum_zero j
  rw [htot]
  have hdiv_pt : ∀ x, ∑ j : Fin 3, F j (Pi.single j 1) x = 0 := fun x => by
    have hc : ∑ j : Fin 3, toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn j (Pi.single j 1)) x = 0 := by
      have hpt : ∀ j : Fin 3,
          toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn j (Pi.single j 1)) x =
          ∑ k ∈ freqCube 3 N, multiSymbol (Pi.single j 1) k * (v j).coeff k * UnitAddTorus.mFourier k x :=
        fun j => ((hasSum_toContinuousMapCLM_apply _ (hlift_fn j (Pi.single j 1)) x).tsum_eq.symm.trans
          (tsum_eq_sum (s := freqCube 3 N) fun k hk => by simp [hlift_fn, hv_supp j k hk])).trans
          (Finset.sum_congr rfl fun k _ => by simp [hlift_fn])
      rw [Finset.sum_congr rfl fun j _ => hpt j]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hfac : ∑ j : Fin 3, multiSymbol (Pi.single j 1) k * (v j).coeff k * UnitAddTorus.mFourier k x =
          Complex.I * UnitAddTorus.mFourier k x * ∑ j : Fin 3, (torusFreq k j : ℂ) * (v j).coeff k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [multiSymbol_single]; ring
      rw [hfac, hv_div k, mul_zero]
    have := congrArg Complex.re hc
    simpa [F, realValTorus] using this
  simp [hdiv_pt]

private theorem commutator_term_bound {m : ℕ} (hm : 3 ≤ m) (N : ℕ)
    {u : PeriodicSobolevVec 3 0} (hu : u ∈ GalerkinSpace N) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    let v : PeriodicSobolevVec 3 m := galerkinLift N (s := 0) (t := m) u
    ∀ α ∈ multiIdxFinset m,
      ∀ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
      ∀ i j : Fin 3,
      |∫ x : UnitAddTorus (Fin 3),
          commF N m u j (α - β) x * commF N m u i (β + Pi.single j 1) x * commF N m u i α x| ≤
        (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ ^ 2 := by
  intro hm5 v
  have hv_real : IsRealVec v := isRealVec_galerkinLift N hu.2
  have hv_supp : ∀ i k, k ∉ freqCube 3 N → (v i).coeff k = 0 := fun i k hk => by
    simp [v, coeff_galerkinLift, hk]
  let hlift_fn : Fin 3 → (Fin 3 → ℕ) → PeriodicSobolev 3 2 := fun i α =>
    PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol α k * (v i).coeff k) <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp i k hk]
  let F : Fin 3 → (Fin 3 → ℕ) → UnitAddTorus (Fin 3) → ℝ := fun i α =>
    realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn i α)
  have hparseval_real := commutator_parseval_real
  intro α hα β hβ i j
  simp only [Finset.mem_filter] at hβ
  obtain ⟨_, hβα, hne⟩ := hβ
  have hα_le : multiOrder α ≤ m := mem_multiIdxFinset.mp hα
  have hγ_pos : 1 ≤ multiOrder (α - β) := by
    have hex : ∃ p : Fin 3, β p < α p := by
      by_contra hall; push Not at hall
      exact hne (funext fun p => le_antisymm (hβα p) (hall p))
    obtain ⟨p, hp⟩ := hex
    unfold multiOrder; fin_cases p
    · change β 0 < α 0 at hp; simp; omega
    · change β 1 < α 1 at hp; simp; omega
    · change β 2 < α 2 at hp; simp; omega
  have hord_sum : multiOrder (α - β) + multiOrder (β + Pi.single j 1) = multiOrder α + 1 := by
    unfold multiOrder
    have h0 := hβα 0; have h1 := hβα 1; have h2 := hβα 2
    fin_cases j <;> simp <;> omega
  have hα_pos : 1 ≤ multiOrder α := by
    have : 1 ≤ multiOrder (β + Pi.single j 1) := by
      unfold multiOrder; fin_cases j <;> simp <;> omega
    omega
  -- Factor out one derivative from each factor: `α - β = γ' + e_p`, `β + e_j = δ' + e_j`.
  have hexp : ∃ p : Fin 3, 1 ≤ (α - β) p := by
    unfold multiOrder at hγ_pos; by_contra hall; push Not at hall
    have := hall 0; have := hall 1; have := hall 2; omega
  obtain ⟨p, hp⟩ := hexp
  let γ' : Fin 3 → ℕ := Function.update (α - β) p ((α - β) p - 1)
  let δ' : Fin 3 → ℕ := β
  let r : ℕ := multiOrder α - 1
  let a1 : ℕ := multiOrder γ'
  let a2 : ℕ := multiOrder δ'
  have ha_sum : a1 + a2 = r := by
    have hγ' : a1 = multiOrder (α - β) - 1 := by
      dsimp only [a1, γ']; unfold multiOrder
      fin_cases p
      · have hp0 : 1 ≤ α 0 - β 0 := hp
        simp only [Fin.isValue, Fin.zero_eta, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Pi.sub_apply]
        omega
      · have hp1 : 1 ≤ α 1 - β 1 := hp
        simp only [Fin.isValue, Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), Pi.sub_apply]
        omega
      · have hp2 : 1 ≤ α 2 - β 2 := hp
        simp only [Fin.isValue, Fin.reduceFinMk, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Pi.sub_apply]
        omega
    have hδ' : a2 = multiOrder (β + Pi.single j 1) - 1 := by
      dsimp only [a2, δ']; unfold multiOrder; fin_cases j <;> simp <;> omega
    have hδ_pos : 1 ≤ multiOrder (β + Pi.single j 1) := by
      unfold multiOrder; fin_cases j <;> simp <;> omega
    omega
  -- Define `h1 = ∂_p v_j` and `h2 = ∂_j v_i`, both in `H^r` with `‖h1‖_{L^∞}, ‖h2‖_{L^∞} ≤ gradInfNorm hm5 v`
  -- and `max_{|ν|=r} ‖∂^ν h_l‖_{L²} ≤ ‖v‖_{H^m}`.
  let h1 : PeriodicSobolev 3 r :=
    PeriodicSobolev.ofCoeff r (fun k => multiSymbol (Pi.single p 1) k * (v j).coeff k) <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp j k hk]
  let h2 : PeriodicSobolev 3 r :=
    PeriodicSobolev.ofCoeff r (fun k => multiSymbol (Pi.single j 1) k * (v i).coeff k) <|
      memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp i k hk]
  have hh1_real : PeriodicSobolev.IsRealValued h1 := fun k => by
    simp [h1, map_mul, conj_multiSymbol, hv_real j k]
  have hh2_real : PeriodicSobolev.IsRealValued h2 := fun k => by
    simp [h2, map_mul, conj_multiSymbol, hv_real i k]
  have hinf_le : ∀ (q l : Fin 3),
      ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn l (Pi.single q 1))‖ ≤
        gradInfNorm hm5 v := fun q l => by
    rw [ContinuousMap.norm_le _ (gradInfNorm_nonneg hm5 v)]
    intro x
    have heq : toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn l (Pi.single q 1)) x =
        toContinuousMapCLM (by linarith : (3 : ℝ) < 2 * ((m : ℝ) - 1))
          (partialDerivCLM q ((m : ℝ) - 1) (inclusionVec (by linarith : (m : ℝ) - 1 + 1 ≤ m) v l)) x := by
      rw [← (hasSum_toContinuousMapCLM_apply _ _ x).tsum_eq,
          ← (hasSum_toContinuousMapCLM_apply _ _ x).tsum_eq]
      refine tsum_congr fun k => by simp [hlift_fn, multiSymbol_single]
    rw [heq]; exact norm_partialDeriv_apply_le_gradInfNorm hm5 v q l x
  have hMr_le : ∀ (q l : Fin 3) (ν : Fin 3 → ℕ), multiOrder ν = r →
      ‖PeriodicSobolev.ofCoeff 0 (fun k => multiSymbol ν k * (multiSymbol (Pi.single q 1) k * (v l).coeff k))
        (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp l k hk])‖ ≤ ‖v‖ := by
    intro q l ν hν
    have hord : multiOrder (ν + Pi.single q 1) ≤ m := by
      unfold multiOrder at hν ⊢; fin_cases q <;> simp <;> omega
    have hst : (0 : ℝ) + (multiOrder (ν + Pi.single q 1) : ℝ) ≤ (m : ℝ) := by
      rw [zero_add]; exact_mod_cast hord
    have h1 := (norm_iterPartialCLM_le (ν + Pi.single q 1) hst (v l)).trans (PiLp.norm_apply_le v l)
    refine le_trans (le_of_eq ?_) h1
    congr 1; apply PeriodicSobolev.ext_coeff; intro k
    simp [multiSymbol_add, mul_assoc]
  have hL2_α : Real.sqrt (∫ x, (F i α x) ^ 2) ≤ ‖v‖ := by
    have hsq : ∫ x, (F i α x) ^ 2 =
        ‖iterPartialCLM (s := m) (t := 0) α (by rw [zero_add]; exact_mod_cast hα_le) (v i)‖ ^ 2 := by
      have hp' := hparseval_real (hlift_fn i α) (hlift_fn i α)
        (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real i k])
        (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real i k])
      have hself : (⟪PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn i α),
            PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn i α)⟫_ℂ).re =
          ‖iterPartialCLM (s := m) (t := 0) α (by rw [zero_add]; exact_mod_cast hα_le) (v i)‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        congr 2; apply PeriodicSobolev.ext_coeff; intro k; simp [hlift_fn]
      rw [← hself, hp']; exact integral_congr_ae (ae_of_all _ fun x => sq _)
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    exact (norm_iterPartialCLM_le _ _ (v i)).trans (PiLp.norm_apply_le v i)
  -- Apply Cauchy–Schwarz and (when `a1, a2 ≥ 1`) Hölder + `periodic_gagliardo_nirenberg`.
  have hcs := holder_continuous_torus3 Real.HolderConjugate.two_two
    ((continuous_abs.comp (continuous_realValTorus _ _)).mul
      (continuous_abs.comp (continuous_realValTorus _ _)))
    (continuous_abs.comp (continuous_realValTorus _ _))
    (fun x => mul_nonneg (abs_nonneg (F j (α - β) x)) (abs_nonneg (F i (β + Pi.single j 1) x)))
    (fun x => abs_nonneg (F i α x))
  have hprod_bound : (∫ x, (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ := by
    have hK_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hK_rpow_ge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ (2 * (m : ℝ) - 1) ^ t :=
      fun t ht => Real.one_le_rpow hK_ge1 ht
    have hrew_γ : ∀ x, F j (α - β) x =
        realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn j (γ' + Pi.single p 1)) x := fun x => by
      have heq : γ' + Pi.single p 1 = α - β := by
        funext q; by_cases hqp : q = p
        · subst hqp; simp only [γ', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
        · simp [γ', Function.update_of_ne hqp, Pi.single_eq_of_ne hqp]
      rw [heq]
    have hrew_δ : ∀ x, F i (β + Pi.single j 1) x =
        realValTorus (by norm_num : (3 : ℝ) < 2 * 2) (hlift_fn i (δ' + Pi.single j 1)) x :=
      fun _ => rfl
    by_cases ha1_0 : a1 = 0
    · have hγ'_0 : γ' = 0 := by
        dsimp only [a1] at ha1_0; unfold multiOrder at ha1_0
        funext q; fin_cases q <;> simp <;> omega
      have hF_inf : ∀ x, |F j (α - β) x| ≤ gradInfNorm hm5 v := fun x => by
        rw [hrew_γ x, hγ'_0, zero_add]
        exact ((Complex.abs_re_le_norm _).trans
          ((toContinuousMapCLM _ (hlift_fn j (Pi.single p 1))).norm_coe_le_norm x)).trans (hinf_le p j)
      have hL2_δ : (∫ x, |F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖v‖ := by
        have hord : multiOrder (β + Pi.single j 1) ≤ m := by omega
        have hsq : ∫ x, |F i (β + Pi.single j 1) x| ^ (2 : ℝ) =
            ‖iterPartialCLM (s := m) (t := 0) (β + Pi.single j 1) (by rw [zero_add]; exact_mod_cast hord) (v i)‖ ^ 2 := by
          have hp' := hparseval_real (hlift_fn i (β + Pi.single j 1)) (hlift_fn i (β + Pi.single j 1))
            (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real i k])
            (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real i k])
          have hself : (⟪PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn i (β + Pi.single j 1)),
                PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn i (β + Pi.single j 1))⟫_ℂ).re =
              ‖iterPartialCLM (s := m) (t := 0) (β + Pi.single j 1) (by rw [zero_add]; exact_mod_cast hord) (v i)‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K]; simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
            congr 2; apply PeriodicSobolev.ext_coeff; intro k; simp [hlift_fn]
          rw [← hself, hp']; exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [Real.rpow_two, sq_abs, sq])
        rw [hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (1 / (2 : ℝ)) = 1 by norm_num, Real.rpow_one]
        exact (norm_iterPartialCLM_le _ _ (v i)).trans (PiLp.norm_apply_le v i)
      have hI1_int : Integrable (fun x => (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) volume :=
        integrableOn_univ.mp ((((continuous_abs.comp (continuous_realValTorus _ _)).mul
          (continuous_abs.comp (continuous_realValTorus _ _))).rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2)).continuousOn.integrableOn_compact isCompact_univ)
      have hI2_int : Integrable (fun x => (gradInfNorm hm5 v) ^ (2 : ℝ) * |F i (β + Pi.single j 1) x| ^ (2 : ℝ)) volume :=
        integrableOn_univ.mp ((((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2)).const_mul _).continuousOn.integrableOn_compact isCompact_univ)
      calc (∫ x, (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (∫ x, (gradInfNorm hm5 v) ^ (2 : ℝ) * |F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _) ?_ (by norm_num)
            refine integral_mono hI1_int hI2_int fun x => by
              rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg _) (hF_inf x) (by norm_num)) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = gradInfNorm hm5 v * (∫ x, |F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (gradInfNorm_nonneg hm5 v) _) (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (gradInfNorm_nonneg hm5 v), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
        _ ≤ gradInfNorm hm5 v * ‖v‖ := mul_le_mul_of_nonneg_left hL2_δ (gradInfNorm_nonneg hm5 v)
        _ ≤ _ := by
            have hK1 := hK_rpow_ge1 ((multiOrder α : ℝ) ^ 2 / 4) (by positivity)
            have hgn : 0 ≤ gradInfNorm hm5 v := gradInfNorm_nonneg hm5 v
            exact mul_le_mul_of_nonneg_right (by simpa [one_mul] using mul_le_mul_of_nonneg_right hK1 hgn) (norm_nonneg v)
    · by_cases ha2_0 : a2 = 0
      · have hδ'_0 : δ' = 0 := by
          dsimp only [a2] at ha2_0; unfold multiOrder at ha2_0
          funext q; fin_cases q <;> simp <;> omega
        have hF_inf : ∀ x, |F i (β + Pi.single j 1) x| ≤ gradInfNorm hm5 v := fun x => by
          rw [hrew_δ x, hδ'_0, zero_add]
          exact ((Complex.abs_re_le_norm _).trans
            ((toContinuousMapCLM _ (hlift_fn i (Pi.single j 1))).norm_coe_le_norm x)).trans (hinf_le j i)
        have hL2_γ : (∫ x, |F j (α - β) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖v‖ := by
          have hord : multiOrder (α - β) ≤ m := by
            have : 1 ≤ multiOrder (β + Pi.single j 1) := by unfold multiOrder; fin_cases j <;> simp <;> omega
            omega
          have hsq : ∫ x, |F j (α - β) x| ^ (2 : ℝ) =
              ‖iterPartialCLM (s := m) (t := 0) (α - β) (by rw [zero_add]; exact_mod_cast hord) (v j)‖ ^ 2 := by
            have hp' := hparseval_real (hlift_fn j (α - β)) (hlift_fn j (α - β))
              (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real j k])
              (fun k => by simp [hlift_fn, map_mul, conj_multiSymbol, hv_real j k])
            have hself : (⟪PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn j (α - β)),
                  PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (hlift_fn j (α - β))⟫_ℂ).re =
                ‖iterPartialCLM (s := m) (t := 0) (α - β) (by rw [zero_add]; exact_mod_cast hord) (v j)‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K]; simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
              congr 2; apply PeriodicSobolev.ext_coeff; intro k; simp [hlift_fn]
            rw [← hself, hp']; exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [Real.rpow_two, sq_abs, sq])
          rw [hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (1 / (2 : ℝ)) = 1 by norm_num, Real.rpow_one]
          exact (norm_iterPartialCLM_le _ _ (v j)).trans (PiLp.norm_apply_le v j)
        have hI1_int : Integrable (fun x => (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) volume :=
          integrableOn_univ.mp ((((continuous_abs.comp (continuous_realValTorus _ _)).mul
            (continuous_abs.comp (continuous_realValTorus _ _))).rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2)).continuousOn.integrableOn_compact isCompact_univ)
        have hI2_int : Integrable (fun x => |F j (α - β) x| ^ (2 : ℝ) * (gradInfNorm hm5 v) ^ (2 : ℝ)) volume :=
          integrableOn_univ.mp ((((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2)).mul_const _).continuousOn.integrableOn_compact isCompact_univ)
        calc (∫ x, (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
            ≤ (∫ x, |F j (α - β) x| ^ (2 : ℝ) * (gradInfNorm hm5 v) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
              refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _) ?_ (by norm_num)
              refine integral_mono hI1_int hI2_int fun x => by
                rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (abs_nonneg _) (hF_inf x) (by norm_num)) (Real.rpow_nonneg (abs_nonneg _) _)
          _ = (∫ x, |F j (α - β) x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * gradInfNorm hm5 v := by
              rw [integral_mul_const, Real.mul_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (gradInfNorm_nonneg hm5 v) _),
                  ← Real.rpow_mul (gradInfNorm_nonneg hm5 v), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ ‖v‖ * gradInfNorm hm5 v := mul_le_mul_of_nonneg_right hL2_γ (gradInfNorm_nonneg hm5 v)
          _ ≤ _ := by
              have hK1 := hK_rpow_ge1 ((multiOrder α : ℝ) ^ 2 / 4) (by positivity)
              have hgn : 0 ≤ gradInfNorm hm5 v := gradInfNorm_nonneg hm5 v
              have h1 : gradInfNorm hm5 v * ‖v‖ ≤ (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ :=
                mul_le_mul_of_nonneg_right (by simpa [one_mul] using mul_le_mul_of_nonneg_right hK1 hgn) (norm_nonneg v)
              linarith
      · -- Both `a1 ≥ 1` and `a2 ≥ 1`, hence `r = a1 + a2 ≥ 2`!
        have ha1_pos : 1 ≤ a1 := Nat.pos_of_ne_zero ha1_0
        have ha2_pos : 1 ≤ a2 := Nat.pos_of_ne_zero ha2_0
        have hr2 : 2 ≤ r := by omega
        have hr_pos : (0 : ℝ) < r := by positivity
        have hconj : ((r : ℝ) / (a1 : ℝ)).HolderConjugate ((r : ℝ) / (a2 : ℝ)) := by
          rw [Real.holderConjugate_iff]
          have h1 : 1 < (r : ℝ) / (a1 : ℝ) := by
            rw [one_lt_div (by positivity)]; exact_mod_cast (by omega : a1 < r)
          refine ⟨h1, ?_⟩
          have hsum : (a1 : ℝ) + (a2 : ℝ) = (r : ℝ) := by exact_mod_cast ha_sum
          field_simp [hr_pos.ne', (by positivity : (0 : ℝ) < a1).ne', (by positivity : (0 : ℝ) < a2).ne']
          linarith
        have hh := holder_continuous_torus3 hconj
          ((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by norm_num))
          ((continuous_abs.comp (continuous_realValTorus _ _)).rpow_const fun _ => Or.inr (by norm_num))
          (fun x => Real.rpow_nonneg (abs_nonneg (F j (α - β) x)) 2)
          (fun x => Real.rpow_nonneg (abs_nonneg (F i (β + Pi.single j 1) x)) 2)
        have hgn1 := periodic_gagliardo_nirenberg (N := N) hr2 h1 hh1_real
          (fun k hk => by simp [h1, hv_supp j k hk]) ha1_pos (by omega : a1 ≤ r - 1) (μ := γ') rfl
        have hgn2 := periodic_gagliardo_nirenberg (N := N) hr2 h2 hh2_real
          (fun k hk => by simp [h2, hv_supp i k hk]) ha2_pos (by omega : a2 ≤ r - 1) (μ := δ') rfl
        -- Identify `h1` lifted by `γ'` with `F j (α - β)`, and `h2` lifted by `δ'` with `F i (β + e_j)`.
        have hM1_0 : ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
            (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol 0 k * (h1.coeff k))
              (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]))‖ ≤ gradInfNorm hm5 v := by
          have heq : PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol 0 k * (h1.coeff k))
              (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]) =
              hlift_fn j (Pi.single p 1) := by
            apply PeriodicSobolev.ext_coeff; intro k; simp [h1, hlift_fn, multiSymbol_zero]
          rw [heq]; exact hinf_le p j
        have hM2_0 : ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
            (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol 0 k * (h2.coeff k))
              (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]))‖ ≤ gradInfNorm hm5 v := by
          have heq : PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol 0 k * (h2.coeff k))
              (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]) =
              hlift_fn i (Pi.single j 1) := by
            apply PeriodicSobolev.ext_coeff; intro k; simp [h2, hlift_fn, multiSymbol_zero]
          rw [heq]; exact hinf_le j i
        have hM1_r : (multiIdxEq r).sup' ⟨fun q => if q = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
            (fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
              (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h1.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]))‖) ≤ ‖v‖ :=
          Finset.sup'_le _ _ fun ν hν => by
            have h := hMr_le p j ν (mem_multiIdxEq.mp hν)
            have heq : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h1.coeff k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk])) =
                PeriodicSobolev.ofCoeff 0
                  (fun k => multiSymbol ν k * (multiSymbol (Pi.single p 1) k * PeriodicSobolev.coeff (v.ofLp j) k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp j k hk]) := by
              apply PeriodicSobolev.ext_coeff; intro k; simp [h1]
            rw [heq]; exact h
        have hM2_r : (multiIdxEq r).sup' ⟨fun q => if q = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
            (fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
              (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h2.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]))‖) ≤ ‖v‖ :=
          Finset.sup'_le _ _ fun ν hν => by
            have h := hMr_le j i ν (mem_multiIdxEq.mp hν)
            have heq : PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h2.coeff k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk])) =
                PeriodicSobolev.ofCoeff 0
                  (fun k => multiSymbol ν k * (multiSymbol (Pi.single j 1) k * PeriodicSobolev.coeff (v.ofLp i) k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [hv_supp i k hk]) := by
              apply PeriodicSobolev.ext_coeff; intro k; simp [h2]
            rw [heq]; exact h
        have hbase_nn : 0 ≤ 2 * (r : ℝ) - 1 := by
          have h2r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
          linarith only [h2r]
        have hnorm1 : (∫ x, (|F j (α - β) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a1 : ℝ))) ^ ((a1 : ℝ) / (2 * (r : ℝ))) ≤
            (2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2) *
              (gradInfNorm hm5 v) ^ (1 - (a1 : ℝ) / (r : ℝ)) * ‖v‖ ^ ((a1 : ℝ) / (r : ℝ)) := by
          have heq_f : ∀ x, realValTorus (by norm_num : (3 : ℝ) < 2 * 2)
              (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol γ' k * (h1.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk])) x =
              F j (α - β) x := fun x => by
            have heq_s : PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol γ' k * (h1.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]) =
                hlift_fn j (γ' + Pi.single p 1) := by
              apply PeriodicSobolev.ext_coeff; intro k
              simp [h1, hlift_fn, multiSymbol_add, mul_assoc]
            rw [hrew_γ x, heq_s]
          have heq_e : ∀ x, (|F j (α - β) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a1 : ℝ)) =
              |F j (α - β) x| ^ (2 * (r : ℝ) / (a1 : ℝ)) := fun x => by
            rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
          simp_rw [heq_e, ← heq_f]
          have hgn1' : (∫ x, |realValTorus (by norm_num : (3 : ℝ) < 2 * 2)
              (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol γ' k * (h1.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk])) x| ^
                (2 * (r : ℝ) / (a1 : ℝ))) ^ ((a1 : ℝ) / (2 * (r : ℝ))) ≤
              (2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2) *
                ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
                  (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol 0 k * (h1.coeff k))
                    (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]))‖ ^
                  (1 - (a1 : ℝ) / (r : ℝ)) *
                ((multiIdxEq r).sup' ⟨fun q => if q = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
                  (fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                    (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h1.coeff k))
                      (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]))‖)) ^
                  ((a1 : ℝ) / (r : ℝ)) := by
            rw [show (a1 : ℝ) / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ) / (a1 : ℝ)) by rw [one_div_div]]
            exact hgn1
          have hr_exp1 : 0 ≤ 1 - (a1 : ℝ) / (r : ℝ) := by
            rw [sub_nonneg, div_le_one hr_pos]; exact_mod_cast (by omega : a1 ≤ r)
          have hr_exp2 : 0 ≤ (a1 : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg a1) hr_pos.le
          have hK_nn : 0 ≤ (2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2) :=
            Real.rpow_nonneg hbase_nn _
          have hMr1_nn : 0 ≤ (multiIdxEq r).sup' ⟨fun q => if q = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
              (fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h1.coeff k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]))‖) :=
            (norm_nonneg _).trans (Finset.le_sup'
              (f := fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h1.coeff k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h1, hv_supp j k hk]))‖)
              (b := fun q => if q = 0 then r else 0) (by rw [mem_multiIdxEq]; simp [multiOrder]))
          exact hgn1'.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hM1_0 hr_exp1) hK_nn)
            (Real.rpow_le_rpow hMr1_nn hM1_r hr_exp2)
            (Real.rpow_nonneg hMr1_nn _)
            (mul_nonneg hK_nn (Real.rpow_nonneg (gradInfNorm_nonneg hm5 v) _)))
        have hnorm2 : (∫ x, (|F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a2 : ℝ))) ^ ((a2 : ℝ) / (2 * (r : ℝ))) ≤
            (2 * (r : ℝ) - 1) ^ (((a2 * (r - a2) : ℕ) : ℝ) / 2) *
              (gradInfNorm hm5 v) ^ (1 - (a2 : ℝ) / (r : ℝ)) * ‖v‖ ^ ((a2 : ℝ) / (r : ℝ)) := by
          have heq_f : ∀ x, realValTorus (by norm_num : (3 : ℝ) < 2 * 2)
              (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol δ' k * (h2.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk])) x =
              F i (β + Pi.single j 1) x := fun x => by
            have heq_s : PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol δ' k * (h2.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]) =
                hlift_fn i (δ' + Pi.single j 1) := by
              apply PeriodicSobolev.ext_coeff; intro k
              simp [h2, hlift_fn, multiSymbol_add, mul_assoc]
            rw [hrew_δ x, heq_s]
          have heq_e : ∀ x, (|F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a2 : ℝ)) =
              |F i (β + Pi.single j 1) x| ^ (2 * (r : ℝ) / (a2 : ℝ)) := fun x => by
            rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
          simp_rw [heq_e, ← heq_f]
          have hgn2' : (∫ x, |realValTorus (by norm_num : (3 : ℝ) < 2 * 2)
              (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol δ' k * (h2.coeff k))
                (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk])) x| ^
                (2 * (r : ℝ) / (a2 : ℝ))) ^ ((a2 : ℝ) / (2 * (r : ℝ))) ≤
              (2 * (r : ℝ) - 1) ^ (((a2 * (r - a2) : ℕ) : ℝ) / 2) *
                ‖toContinuousMapCLM (by norm_num : (3 : ℝ) < 2 * 2)
                  (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol 0 k * (h2.coeff k))
                    (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]))‖ ^
                  (1 - (a2 : ℝ) / (r : ℝ)) *
                ((multiIdxEq r).sup' ⟨fun q => if q = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
                  (fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                    (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h2.coeff k))
                      (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]))‖)) ^
                  ((a2 : ℝ) / (r : ℝ)) := by
            rw [show (a2 : ℝ) / (2 * (r : ℝ)) = 1 / (2 * (r : ℝ) / (a2 : ℝ)) by rw [one_div_div]]
            exact hgn2
          have hr_exp1 : 0 ≤ 1 - (a2 : ℝ) / (r : ℝ) := by
            rw [sub_nonneg, div_le_one hr_pos]; exact_mod_cast (by omega : a2 ≤ r)
          have hr_exp2 : 0 ≤ (a2 : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg a2) hr_pos.le
          have hK_nn : 0 ≤ (2 * (r : ℝ) - 1) ^ (((a2 * (r - a2) : ℕ) : ℝ) / 2) :=
            Real.rpow_nonneg hbase_nn _
          have hMr2_nn : 0 ≤ (multiIdxEq r).sup' ⟨fun q => if q = 0 then r else 0, by rw [mem_multiIdxEq]; simp [multiOrder]⟩
              (fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h2.coeff k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]))‖) :=
            (norm_nonneg _).trans (Finset.le_sup'
              (f := fun ν => ‖PeriodicSobolev.inclusionCLM (by norm_num : (0 : ℝ) ≤ 2)
                (PeriodicSobolev.ofCoeff 2 (fun k => multiSymbol ν k * (h2.coeff k))
                  (memℓp_of_ne_finset_zero (s := freqCube 3 N) fun k hk => by simp [h2, hv_supp i k hk]))‖)
              (b := fun q => if q = 0 then r else 0) (by rw [mem_multiIdxEq]; simp [multiOrder]))
          exact hgn2'.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hM2_0 hr_exp1) hK_nn)
            (Real.rpow_le_rpow hMr2_nn hM2_r hr_exp2)
            (Real.rpow_nonneg hMr2_nn _)
            (mul_nonneg hK_nn (Real.rpow_nonneg (gradInfNorm_nonneg hm5 v) _)))
        have hpow_le : (2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2 + ((a2 * (r - a2) : ℕ) : ℝ) / 2) ≤
            (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) := by
          have hbase : 2 * (r : ℝ) - 1 ≤ 2 * (m : ℝ) - 1 := by
            have hrm : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
            linarith only [hrm]
          have hexp : ((a1 * (r - a1) : ℕ) : ℝ) / 2 + ((a2 * (r - a2) : ℕ) : ℝ) / 2 ≤
              (multiOrder α : ℝ) ^ 2 / 4 := by
            have ha12 : (a1 : ℝ) + (a2 : ℝ) = (r : ℝ) := by exact_mod_cast ha_sum
            have hrm : (r : ℝ) ≤ (multiOrder α : ℝ) := by exact_mod_cast (by omega : r ≤ multiOrder α)
            have hca1 : ((a1 * (r - a1) : ℕ) : ℝ) = (a1 : ℝ) * ((r : ℝ) - (a1 : ℝ)) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega : a1 ≤ r)]
            have hca2 : ((a2 * (r - a2) : ℕ) : ℝ) = (a2 : ℝ) * ((r : ℝ) - (a2 : ℝ)) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega : a2 ≤ r)]
            rw [hca1, hca2]
            have hle1 : (a1 : ℝ) * ((r : ℝ) - a1) + (a2 : ℝ) * ((r : ℝ) - a2) ≤ (r : ℝ) ^ 2 / 2 := by
              nlinarith only [ha12, sq_nonneg ((a1 : ℝ) - (a2 : ℝ))]
            have hle2 : (r : ℝ) ^ 2 ≤ (multiOrder α : ℝ) ^ 2 := by
              nlinarith only [hrm, hr_pos]
            linarith only [hle1, hle2]
          have hexp_nn : 0 ≤ ((a1 * (r - a1) : ℕ) : ℝ) / 2 + ((a2 * (r - a2) : ℕ) : ℝ) / 2 :=
            add_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
          exact (Real.rpow_le_rpow hbase_nn hbase hexp_nn).trans
            (Real.rpow_le_rpow_of_exponent_le hK_ge1 hexp)
        have hsq_rew : (fun x => (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) =
            fun x => |F j (α - β) x| ^ (2 : ℝ) * |F i (β + Pi.single j 1) x| ^ (2 : ℝ) :=
          funext fun x => Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
        rw [hsq_rew]
        have hI1_nn : 0 ≤ ∫ x, (|F j (α - β) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a1 : ℝ)) :=
          integral_nonneg fun _ => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
        have hI2_nn : 0 ≤ ∫ x, (|F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a2 : ℝ)) :=
          integral_nonneg fun _ => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
        have hh' : ∫ x, |F j (α - β) x| ^ (2 : ℝ) * |F i (β + Pi.single j 1) x| ^ (2 : ℝ) ≤
            (∫ x, (|F j (α - β) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a1 : ℝ))) ^ (1 / ((r : ℝ) / (a1 : ℝ))) *
            (∫ x, (|F i (β + Pi.single j 1) x| ^ (2 : ℝ)) ^ ((r : ℝ) / (a2 : ℝ))) ^ (1 / ((r : ℝ) / (a2 : ℝ))) := by
          simpa only [Function.comp_def, F] using hh
        have hrt := Real.rpow_le_rpow
          (integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
          hh' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_nn _),
            ← Real.rpow_mul hI1_nn, ← Real.rpow_mul hI2_nn] at hrt
        have he1 : (1 / ((r : ℝ) / (a1 : ℝ))) * (1 / 2) = (a1 : ℝ) / (2 * (r : ℝ)) := by
          field_simp [hr_pos.ne', (Nat.cast_pos.mpr ha1_pos).ne']
        have he2 : (1 / ((r : ℝ) / (a2 : ℝ))) * (1 / 2) = (a2 : ℝ) / (2 * (r : ℝ)) := by
          field_simp [hr_pos.ne', (Nat.cast_pos.mpr ha2_pos).ne']
        rw [he1, he2] at hrt
        refine hrt.trans ?_
        have hmul := mul_le_mul hnorm1 hnorm2
          (Real.rpow_nonneg hI2_nn _)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase_nn _) (Real.rpow_nonneg (gradInfNorm_nonneg hm5 v) _))
            (Real.rpow_nonneg (norm_nonneg v) _))
        refine hmul.trans ?_
        have hsum_r : (a1 : ℝ) / (r : ℝ) + (a2 : ℝ) / (r : ℝ) = 1 := by
          rw [← add_div, show (a1 : ℝ) + (a2 : ℝ) = (r : ℝ) by exact_mod_cast ha_sum, div_self hr_pos.ne']
        have hsum_g : (1 - (a1 : ℝ) / (r : ℝ)) + (1 - (a2 : ℝ) / (r : ℝ)) = 1 := by linarith only [hsum_r]
        calc ((2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2) *
                (gradInfNorm hm5 v) ^ (1 - (a1 : ℝ) / (r : ℝ)) * ‖v‖ ^ ((a1 : ℝ) / (r : ℝ))) *
              ((2 * (r : ℝ) - 1) ^ (((a2 * (r - a2) : ℕ) : ℝ) / 2) *
                (gradInfNorm hm5 v) ^ (1 - (a2 : ℝ) / (r : ℝ)) * ‖v‖ ^ ((a2 : ℝ) / (r : ℝ)))
            = ((2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2) *
                (2 * (r : ℝ) - 1) ^ (((a2 * (r - a2) : ℕ) : ℝ) / 2)) *
              ((gradInfNorm hm5 v) ^ (1 - (a1 : ℝ) / (r : ℝ)) *
                (gradInfNorm hm5 v) ^ (1 - (a2 : ℝ) / (r : ℝ))) *
              (‖v‖ ^ ((a1 : ℝ) / (r : ℝ)) * ‖v‖ ^ ((a2 : ℝ) / (r : ℝ))) := by ring
          _ = (2 * (r : ℝ) - 1) ^ (((a1 * (r - a1) : ℕ) : ℝ) / 2 + ((a2 * (r - a2) : ℕ) : ℝ) / 2) *
              gradInfNorm hm5 v * ‖v‖ := by
              have hbase_pos : 0 < 2 * (r : ℝ) - 1 := by
                have h2r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
                linarith only [h2r]
              rw [← Real.rpow_add hbase_pos,
                  ← Real.rpow_add' (gradInfNorm_nonneg hm5 v) (by linarith only [hsum_g]),
                  ← Real.rpow_add' (norm_nonneg v) (by linarith only [hsum_r]),
                  hsum_g, hsum_r, Real.rpow_one, Real.rpow_one]
          _ ≤ (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (gradInfNorm_nonneg hm5 v)) (norm_nonneg v)
  calc |∫ x, F j (α - β) x * F i (β + Pi.single j 1) x * F i α x|
      ≤ ∫ x, |F j (α - β) x * F i (β + Pi.single j 1) x * F i α x| := abs_integral_le_integral_abs
    _ = ∫ x, (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) * |F i α x| :=
        integral_congr_ae (ae_of_all _ fun x => by simp [abs_mul])
    _ ≤ (∫ x, (|F j (α - β) x| * |F i (β + Pi.single j 1) x|) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ x, |F i α x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
    _ ≤ ((2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖) * ‖v‖ := by
        have hL2' : (∫ x, |F i α x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x, (F i α x) ^ 2) := by
          rw [← Real.sqrt_eq_rpow]; congr 1
          exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [Real.rpow_two, sq_abs])
        rw [hL2']
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hK_nn : 0 ≤ (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) :=
          Real.rpow_nonneg (by linarith) _
        exact mul_le_mul hprod_bound hL2_α (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg hK_nn (gradInfNorm_nonneg hm5 v)) (norm_nonneg v))
    _ = (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ ^ 2 := by ring

/-- **True `L^∞` Kato–Ponce / Commutator Estimate** on `GalerkinSpace N`:
for every `m ≥ 3`, `N : ℕ`, and `u ∈ GalerkinSpace N` lifted to `v = galerkinLift N u ∈ H^m(𝕋³)³`,
`|Re ⟨galerkinLift N (galerkinConvCLM N u u), v⟩_{H^m}| ≤ commutatorConst m * gradInfNorm _ v * ‖v‖²`. -/
theorem commutator_bound_galerkin {m : ℕ} (hm : 3 ≤ m) (N : ℕ)
    {u : PeriodicSobolevVec 3 0} (hu : u ∈ GalerkinSpace N) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    let v : PeriodicSobolevVec 3 m := galerkinLift N (s := 0) (t := m) u
    |(⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N u u), v⟫_ℂ).re| ≤
      commutatorConst m * gradInfNorm hm5 v * ‖v‖ ^ 2 := by
  intro hm5 v
  let F := commF N m u
  have hdrop_leray := commutator_drop_leray hm N hu
  have hterm_top_zero := commutator_term_top_zero hm N hu
  have hcomm_term := commutator_term_bound hm N hu
  -- Combine all terms!
  rw [hdrop_leray]
  calc |∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
          ∑ i : Fin 3, ∫ x, (∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
            (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * F j (α - β) x * F i (β + Pi.single j 1) x) * F i α x|
      ≤ ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
          ∑ i : Fin 3, |∫ x, (∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
            (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * F j (α - β) x * F i (β + Pi.single j 1) x) * F i α x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
          (9 * ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
            (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
              (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ ^ 2) := by
        refine Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsplit : ∀ i : Fin 3,
            ∫ x, (∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
              (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * F j (α - β) x * F i (β + Pi.single j 1) x) * F i α x =
            ∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
              (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
                ∫ x, F j (α - β) x * F i (β + Pi.single j 1) x * F i α x := fun i => by
          have hmemα : α ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p) :=
            Finset.mem_filter.mpr ⟨hα, fun _ => le_rfl⟩
          have herase : ((multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p)).erase α =
              (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α) := by
            ext β; simp [Finset.mem_erase, Finset.mem_filter]; tauto
          have hsplit_sum : ∀ x,
              (∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => ∀ p, β p ≤ α p),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * F j (α - β) x * F i (β + Pi.single j 1) x) * F i α x =
              (∑ j : Fin 3, F j 0 x * F i (α + Pi.single j 1) x) * F i α x +
              ∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * (F j (α - β) x * F i (β + Pi.single j 1) x * F i α x) := fun x => by
            simp_rw [Finset.sum_mul, ← herase]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.add_sum_erase _ _ hmemα]
            have hα0 : α - α = 0 := funext fun p => Nat.sub_self (α p)
            rw [hα0]
            simp only [Nat.choose_self, Nat.cast_one, Finset.prod_const_one, one_mul, mul_assoc]
          simp_rw [hsplit_sum]
          have hF_cont : ∀ l γ, Continuous (F l γ) := fun l γ => continuous_realValTorus _ _
          have hint_of_cont : ∀ (g : UnitAddTorus (Fin 3) → ℝ), Continuous g → Integrable g volume :=
            fun g hg => integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
          have htop_int : Integrable (fun x => (∑ j : Fin 3, F j 0 x * F i (α + Pi.single j 1) x) * F i α x) volume :=
            hint_of_cont _ ((continuous_finsetSum _ fun j _ => (hF_cont j 0).mul (hF_cont i (α + Pi.single j 1))).mul (hF_cont i α))
          have hterm_int : ∀ j β, Integrable (fun x => (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * (F j (α - β) x * F i (β + Pi.single j 1) x * F i α x)) volume :=
            fun j β => hint_of_cont _ (continuous_const.mul (((hF_cont j (α - β)).mul (hF_cont i (β + Pi.single j 1))).mul (hF_cont i α)))
          rw [integral_add
                (f := fun x => (∑ j : Fin 3, F j 0 x * F i (α + Pi.single j 1) x) * F i α x)
                (g := fun x => ∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                  (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) * (F j (α - β) x * F i (β + Pi.single j 1) x * F i α x))
                htop_int
                (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun β _ => hterm_int j β),
              hterm_top_zero α hα i, zero_add,
              integral_finsetSum _ fun j _ => integrable_finsetSum _ fun β _ => hterm_int j β]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun β _ => hterm_int j β]
          exact Finset.sum_congr rfl fun β _ => integral_const_mul _ _
        calc ∑ i : Fin 3, |∫ x, _|
            = ∑ i : Fin 3, |∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
                  ∫ x, F j (α - β) x * F i (β + Pi.single j 1) x * F i α x| :=
              Finset.sum_congr rfl fun i _ => by rw [hsplit i]
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
                  ((2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
                Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
                  Finset.sum_le_sum fun β hβ => by
                    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
                    exact mul_le_mul_of_nonneg_left (hcomm_term α hα β hβ i j)
                      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = 9 * ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
                  (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ ^ 2 := by
              simp [mul_assoc]; ring
    _ ≤ commutatorConst m * gradInfNorm hm5 v * ‖v‖ ^ 2 := by
        unfold commutatorConst
        have hsum_eq : ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
              (9 * ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
                  (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4) * gradInfNorm hm5 v * ‖v‖ ^ 2) =
            (9 * ∑ α ∈ multiIdxFinset m, (multCoeff m α : ℝ) *
              ∑ β ∈ (multiIdxFinset m).filter (fun β => (∀ p, β p ≤ α p) ∧ β ≠ α),
                (∏ p : Fin 3, ((α p).choose (β p) : ℝ)) *
                  (2 * (m : ℝ) - 1) ^ ((multiOrder α : ℝ) ^ 2 / 4)) * gradInfNorm hm5 v * ‖v‖ ^ 2 := by
          rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
        rw [hsum_eq]
        nlinarith [gradInfNorm_nonneg hm5 v, sq_nonneg ‖v‖]

/-! ## Galerkin `H^m` Energy Inequality, Grönwall Bound, and Explicit Lifespan -/

/-- Cubic local-existence constant `9 * sobolevEmbedConst 3 (m - 1) * commutatorConst m` (for `m ≥ 3`). -/
def localCubicConst (m : ℕ) : ℝ :=
  if 3 ≤ m then 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m else 1

theorem localCubicConst_pos (m : ℕ) : 0 < localCubicConst m := by
  unfold localCubicConst
  split_ifs with hm
  · have h3m : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : 0 < sobolevEmbedConst 3 ((m : ℝ) - 1) := by
      unfold sobolevEmbedConst
      have hcast : ((3 : ℕ) : ℝ) < 2 * ((m : ℝ) - 1) := by norm_num; linarith
      have hs : Summable fun k : Fin 3 → ℤ => sobolevWeight (-((m : ℝ) - 1)) k ^ 2 := by
        refine (summable_one_add_norm_torusFreq_sq_rpow_neg (d := 3) (s := (m : ℝ) - 1) hcast).congr fun k => ?_
        rw [sobolevWeight_sq]
      have hterm0 : 0 < sobolevWeight (-((m : ℝ) - 1)) (0 : Fin 3 → ℤ) ^ 2 := by
        rw [sobolevWeight_sq]; exact Real.rpow_pos_of_pos (one_add_norm_torusFreq_sq_pos 0) _
      exact Real.sqrt_pos.mpr (hs.tsum_pos (fun _ => sq_nonneg _) 0 hterm0)
    exact mul_pos (mul_pos (by norm_num) hpos) (commutatorConst_pos m)
  · norm_num

/-- Explicit positive local strong lifespan `T₀(m, R) = 1 / (2 * localCubicConst m * √(1 + R²))`,
independent of both Galerkin level `N` and viscosity `ν > 0`. -/
def strongLifespan (m : ℕ) (R : ℝ) : ℝ :=
  1 / (2 * localCubicConst m * Real.sqrt (1 + R ^ 2))

theorem strongLifespan_pos (m : ℕ) (R : ℝ) : 0 < strongLifespan m R := by
  unfold strongLifespan
  have := localCubicConst_pos m
  positivity

/-- Higher-order Galerkin energy differential inequality on `[0, T]` (`m ≥ 3`). -/
theorem galerkin_hm_energy_ineq {ν : ℝ} (_hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution ν N u₀) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    let v : ℝ → PeriodicSobolevVec 3 m := fun t => galerkinLift N (s := 0) (t := m) (S.traj t).1
    (1 / 2 : ℝ) * ‖v b‖ ^ 2 + ν * ∫ t in a..b, gradNormSqHm m (v t) ≤
      (1 / 2 : ℝ) * ‖v a‖ ^ 2 +
        commutatorConst m * ∫ t in a..b, gradInfNorm hm5 (v t) * ‖v t‖ ^ 2 := by
  intro hm5 v
  let L : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 m :=
    ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  let _inst : InnerProductSpace ℝ (PeriodicSobolevVec 3 m) := InnerProductSpace.rclikeToReal ℂ _
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖v s‖ ^ 2)
        (-ν * gradNormSqHm m (v t) -
          (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1), v t⟫_ℂ).re)
        (Icc a b) t := fun t ht => by
    have hv_d : HasDerivWithinAt v (L (galerkinRHS ν N (S.traj t))) (Icc a b) t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1))
    have hnorm := hv_d.inner ℝ hv_d
    have hreal : HasDerivWithinAt (fun s => ‖v s‖ ^ 2)
        (2 * (⟪L (galerkinRHS ν N (S.traj t)), v t⟫_ℂ).re) (Icc a b) t := by
      refine (hnorm.congr_of_mem (fun s _ =>
        (@real_inner_self_eq_norm_sq (PeriodicSobolevVec 3 m) _ _ (v s)).symm) ht).congr_deriv ?_
      change (⟪v t, L (galerkinRHS ν N (S.traj t))⟫_ℂ).re +
          (⟪L (galerkinRHS ν N (S.traj t)), v t⟫_ℂ).re = _
      rw [← inner_conj_symm (v t) (L (galerkinRHS ν N (S.traj t))), Complex.conj_re]; ring
    refine (hreal.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hLval : L (galerkinRHS ν N (S.traj t)) =
        -ν • galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N (S.traj t).1) -
          galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1) := by
      change galerkinLift N (s := 0) (t := m)
        (-ν • galerkinStokesCLM N (S.traj t).1 - galerkinConvCLM N (S.traj t).1 (S.traj t).1) = _
      rw [map_sub]; congr 1
      exact map_smul ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ) (-ν) _
    rw [hLval, inner_sub_left, Complex.sub_re]
    have hsm : (⟪-ν • galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N (S.traj t).1), v t⟫_ℂ).re =
        -ν * (⟪galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N (S.traj t).1), v t⟫_ℂ).re := by
      rw [show (-ν : ℝ) • galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N (S.traj t).1) =
            ((-ν : ℝ) : ℂ) • galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N (S.traj t).1) from
          (Complex.coe_smul (-ν) _).symm,
          inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsm, re_inner_galerkinStokesCLM_hm_self m N (S.traj t).2]; ring
  have hv_cont : ContinuousOn v (Icc a b) :=
    L.continuous.comp_continuousOn fun t ht => ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1)).continuousWithinAt
  have hgrad_cont : ContinuousOn (fun t => gradNormSqHm m (v t)) (Icc a b) := by
    have heq : EqOn (fun t => gradNormSqHm m (v t))
        (fun t => (⟪galerkinLift N (s := 0) (t := m) (galerkinStokesCLM N (S.traj t).1), v t⟫_ℂ).re) (Icc a b) :=
      fun t _ => (re_inner_galerkinStokesCLM_hm_self m N (S.traj t).2).symm
    exact ContinuousOn.congr (Complex.continuous_re.comp_continuousOn
      (((galerkinLift N (s := 0) (t := m)).comp (galerkinStokesCLM N)).continuous.comp_continuousOn
        ((GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht =>
          ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1)).continuousWithinAt) |>.inner hv_cont)) heq
  have hconv_cont : ContinuousOn (fun t =>
      (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1), v t⟫_ℂ).re) (Icc a b) := by
    have hu_cont : ContinuousOn (fun t => (S.traj t).1) (Icc a b) :=
      (GalerkinSpace N).subtypeL.continuous.comp_continuousOn fun t ht =>
        ((S.hasDerivWithinAt t (ha.trans ht.1)).mono (fun _ hs => ha.trans hs.1)).continuousWithinAt
    exact Complex.continuous_re.comp_continuousOn
      (((galerkinLift N (s := 0) (t := m)).continuous.comp_continuousOn
        (((galerkinConvCLM N).continuous.comp_continuousOn hu_cont).clm_apply hu_cont)).inner hv_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (((continuousOn_const.mul hgrad_cont).sub hconv_cont).intervalIntegrable_of_Icc hab)
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (f := fun y => -ν * gradNormSqHm m (v y))
    (g := fun y => (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj y).1 (S.traj y).1), v y⟫_ℂ).re)
    ((continuousOn_const.mul hgrad_cont).intervalIntegrable_of_Icc hab)
    (hconv_cont.intervalIntegrable_of_Icc hab)
  rw [hsub, intervalIntegral.integral_const_mul] at hftc
  have hbd : -(∫ t in a..b, (⟪galerkinLift N (s := 0) (t := m) (galerkinConvCLM N (S.traj t).1 (S.traj t).1), v t⟫_ℂ).re) ≤
      commutatorConst m * ∫ t in a..b, gradInfNorm hm5 (v t) * ‖v t‖ ^ 2 := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      (hconv_cont.neg.intervalIntegrable_of_Icc hab)
      (((continuousOn_const.mul (((continuous_gradInfNorm hm5).comp_continuousOn hv_cont).mul
        (hv_cont.norm.pow 2)))).intervalIntegrable_of_Icc hab)
      fun t _ => (neg_le_abs _).trans ((commutator_bound_galerkin hm N (S.traj t).2).trans_eq (mul_assoc _ _ _))
  linarith

/-- Elementary continuous integral Grönwall inequality on `[a, b]`. -/
theorem gronwall_continuous_le {a b : ℝ} (hab : a ≤ b) {y g : ℝ → ℝ} {y0 : ℝ}
    (hy : ContinuousOn y (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg_nn : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hineq : ∀ t ∈ Icc a b, y t ≤ y0 + ∫ s in a..t, g s * y s) :
    ∀ t ∈ Icc a b, y t ≤ y0 * Real.exp (∫ s in a..t, g s) := by
  let G : ℝ → ℝ := fun t => ∫ s in a..t, g s
  let Z : ℝ → ℝ := fun t => y0 + ∫ s in a..t, g s * y s
  let F : ℝ → ℝ := fun t => Z t * Real.exp (-G t)
  have hgy : ContinuousOn (fun s => g s * y s) (Icc a b) := hg.mul hy
  have hG_cont : ContinuousOn G (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
    simpa [uIcc_of_le hab] using hprim
  have hZ_cont : ContinuousOn Z (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (by rw [uIcc_of_le hab]; exact hgy.integrableOn_Icc)
    exact continuousOn_const.add (by simpa [uIcc_of_le hab] using hprim)
  have hF_cont : ContinuousOn F (Icc a b) :=
    hZ_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)
  have hF_d : ∀ t ∈ interior (Icc a b), HasDerivWithinAt F (g t * (y t - Z t) * Real.exp (-G t)) (interior (Icc a b)) t := fun t ht => by
    rw [interior_Icc] at ht
    have hG_d : HasDerivAt G (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.mono (Icc_subset_Icc_right ht.2.le) |>.intervalIntegrable_of_Icc ht.1.le)
        ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hZ_d : HasDerivAt Z (g t * y t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hgy.mono (Icc_subset_Icc_right ht.2.le) |>.intervalIntegrable_of_Icc ht.1.le)
        ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2, (hgy.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hgy.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add y0
    refine ((hZ_d.mul hG_d.neg.exp).congr_deriv ?_).hasDerivWithinAt
    change g t * y t * Real.exp (-G t) + Z t * (Real.exp (-G t) * -g t) = _
    ring
  intro t ht
  have hF_le : F t ≤ F a := by
    have hanti : AntitoneOn F (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      hF_cont hF_d
      (fun s hs => mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hg_nn s (interior_subset hs))
          (sub_nonpos.mpr (hineq s (interior_subset hs))))
        (Real.exp_pos _).le)
    exact hanti ⟨le_rfl, hab⟩ ht ht.1
  have hFa : F a = y0 := by simp [F, Z, G]
  rw [hFa] at hF_le
  have hZt : Z t ≤ y0 * Real.exp (G t) := by
    have := mul_le_mul_of_nonneg_right hF_le (Real.exp_pos (G t)).le
    simpa [F, mul_assoc, ← Real.exp_add] using this
  exact (hineq t ht).trans hZt

/-- **Galerkin `H^m` Grönwall bound** controlled purely by `∫₀ᵗ ‖∇ v_N(s)‖_{L^∞} ds`. -/
theorem galerkin_hm_gronwall {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 0} (S : GalerkinSolution ν N u₀) {T : ℝ} (hT : 0 ≤ T) :
    let hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
    let v : ℝ → PeriodicSobolevVec 3 m := fun t => galerkinLift N (s := 0) (t := m) (S.traj t).1
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖v t‖ ^ 2 ≤ ‖v 0‖ ^ 2 * Real.exp (2 * commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (v s)) := by
  intro hm5 v
  let L : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 m :=
    ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    L.continuous.comp_continuousOn fun t ht => ((S.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  have h := gronwall_continuous_le hT (y := fun t => ‖v t‖ ^ 2)
    (g := fun t => 2 * commutatorConst m * gradInfNorm hm5 (v t)) (y0 := ‖v 0‖ ^ 2)
    (hv_cont.norm.pow 2)
    (continuousOn_const.mul ((continuous_gradInfNorm hm5).comp_continuousOn hv_cont))
    (fun t _ => mul_nonneg (mul_nonneg (by norm_num) (commutatorConst_pos m).le) (gradInfNorm_nonneg hm5 (v t)))
    (fun t ht => by
      have hen := galerkin_hm_energy_ineq hν hm S ht.1 le_rfl
      have hgnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSqHm m (v s) :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ => gradNormSqHm_nonneg m _
      have hr : (2 * commutatorConst m) * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (v s) * ‖v s‖ ^ 2 =
          ∫ s in (0 : ℝ)..t, (2 * commutatorConst m * gradInfNorm hm5 (v s)) * ‖v s‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      nlinarith [hen, hgnn, hr])
  intro t ht
  simpa only [intervalIntegral.integral_const_mul] using h t ht

/-- **Uniform `N`- and `ν`-independent local `H^m` and `L²([0, T₀]; H^{m+1})` bounds** for
Galerkin solutions on `[0, strongLifespan m ‖u₀‖]`. -/
theorem galerkin_hm_local_bound {ν : ℝ} (hν : 0 < ν) {m : ℕ} (hm : 3 ≤ m) {N : ℕ}
    {u₀ : PeriodicSobolevVec 3 m} (_hu₀ : IsRealVec u₀)
    (S : GalerkinSolution ν N (inclusionVec (by positivity) u₀)) :
    let v : ℝ → PeriodicSobolevVec 3 m := fun t => galerkinLift N (s := 0) (t := m) (S.traj t).1
    let T₀ : ℝ := strongLifespan m ‖u₀‖
    (∀ t ∈ Icc (0 : ℝ) T₀, ‖v t‖ ^ 2 ≤ 4 * (1 + ‖u₀‖ ^ 2)) ∧
    ν * ∫ t in (0 : ℝ)..T₀, gradNormSqHm m (v t) ≤ 5 * (1 + ‖u₀‖ ^ 2) := by
  intro v T₀
  have hm5 : 5 < 2 * (m : ℝ) := by exact_mod_cast (by omega : 5 < 2 * m)
  have hT₀_pos : 0 < T₀ := strongLifespan_pos m ‖u₀‖
  have hinit : ‖v 0‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    have hv0 : v 0 = galerkinProj N m u₀ := by
      dsimp only [v]; rw [S.init_eq]
      apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
      simp only [coeff_galerkinLift, coeff_galerkinProj, coeff_inclusionVec]
      by_cases hk : k ∈ freqCube 3 N
      · simp only [hk, ↓reduceIte]
        simp only [leraySymbol_idem]
      · simp [hk]
    rw [hv0]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le N m u₀) 2
  let A : ℝ := localCubicConst m
  have hA : 0 < A := localCubicConst_pos m
  have hA_eq : A = 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m := by
    dsimp only [A, localCubicConst]; exact ite_eq_left hm
  let R0 : ℝ := Real.sqrt (1 + ‖u₀‖ ^ 2)
  have hR0_pos : 0 < R0 := by positivity
  have hR0_sq : R0 ^ 2 = 1 + ‖u₀‖ ^ 2 := Real.sq_sqrt (by positivity)
  let L : GalerkinSpace N →L[ℝ] PeriodicSobolevVec 3 m :=
    ((galerkinLift N (s := 0) (t := m)).restrictScalars ℝ).comp (GalerkinSpace N).subtypeL
  have hv_cont : ContinuousOn v (Icc 0 T₀) :=
    L.continuous.comp_continuousOn fun t ht =>
      ((S.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  let y : ℝ → ℝ := fun t => Real.sqrt (1 + ‖v t‖ ^ 2)
  have hy_cont : ContinuousOn y (Icc 0 T₀) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hv_cont.norm.pow 2))
  have hy_pos : ∀ t, 0 < y t := fun t => Real.sqrt_pos.mpr (by positivity)
  have hcubic_pt : ∀ s : ℝ,
      commutatorConst m * (gradInfNorm hm5 (v s) * ‖v s‖ ^ 2) ≤ A * (y s) ^ 3 := fun s => by
    have h1 := gradInfNorm_le_sobolev hm5 (v s)
    have h2 : ‖v s‖ ≤ y s := Real.le_sqrt_of_sq_le (by linarith)
    rw [hA_eq]
    calc commutatorConst m * (gradInfNorm hm5 (v s) * ‖v s‖ ^ 2)
        ≤ commutatorConst m * ((9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * ‖v s‖) * ‖v s‖ ^ 2) := by
          gcongr; exact (commutatorConst_pos m).le
      _ = 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m * ‖v s‖ ^ 3 := by ring
      _ ≤ 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m * (y s) ^ 3 := by
          have hnn : 0 ≤ 9 * sobolevEmbedConst 3 ((m : ℝ) - 1) * commutatorConst m := by
            rw [← hA_eq]; exact hA.le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 3) hnn
  let Z : ℝ → ℝ := fun t => R0 ^ 2 + 2 * A * ∫ s in (0 : ℝ)..t, (y s) ^ 3
  have hZ_ge : ∀ t ∈ Icc (0 : ℝ) T₀, (y t) ^ 2 ≤ Z t := fun t ht => by
    have hen := galerkin_hm_energy_ineq hν hm S ht.1 le_rfl
    have hgnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSqHm m (v s) :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => gradNormSqHm_nonneg m _
    have hcb : commutatorConst m * ∫ s in (0 : ℝ)..t, gradInfNorm hm5 (v s) * ‖v s‖ ^ 2 ≤
        A * ∫ s in (0 : ℝ)..t, (y s) ^ 3 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_const.mul (((continuous_gradInfNorm hm5).comp_continuousOn
          (hv_cont.mono (Icc_subset_Icc_right ht.2))).mul
          ((hv_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2))).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.mul ((hy_cont.mono (Icc_subset_Icc_right ht.2)).pow 3)).intervalIntegrable_of_Icc ht.1)
        fun s _ => hcubic_pt s
    dsimp only [y, Z]
    rw [Real.sq_sqrt (by positivity), hR0_sq]
    nlinarith [hen, hgnn, hcb, hinit]
  have hZ_pos : ∀ t ∈ Icc (0 : ℝ) T₀, 0 < Z t := fun t ht => by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (y s) ^ 3 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => pow_nonneg (hy_pos s).le 3
    dsimp only [Z]; positivity
  let W : ℝ → ℝ := fun t => -((Z t) ^ (-(1 / 2 : ℝ)))
  have hy3 : ContinuousOn (fun s => (y s) ^ 3) (Icc 0 T₀) := hy_cont.pow 3
  have hZ_cont : ContinuousOn Z (Icc 0 T₀) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T₀)
      (by rw [uIcc_of_le hT₀_pos.le]; exact hy3.integrableOn_Icc)
    exact continuousOn_const.add (continuousOn_const.mul (by simpa [uIcc_of_le hT₀_pos.le] using hprim))
  have hW_cont : ContinuousOn W (Icc 0 T₀) :=
    (hZ_cont.rpow_const fun s hs => Or.inl (hZ_pos s hs).ne').neg
  have hW_le : ∀ t ∈ Icc (0 : ℝ) T₀, W t ≤ W 0 + A * t := fun t ht => by
    let F : ℝ → ℝ := fun s => W s - A * s
    have hF_cont : ContinuousOn F (Icc 0 T₀) := hW_cont.sub (continuousOn_const.mul continuousOn_id)
    have hF_d : ∀ s ∈ interior (Icc 0 T₀),
        HasDerivWithinAt F (A * (Z s) ^ (-(3 / 2 : ℝ)) * (y s) ^ 3 - A) (interior (Icc 0 T₀)) s := fun s hs => by
      have hs' : s ∈ Icc 0 T₀ := interior_subset hs
      rw [interior_Icc] at hs
      have hZ_d : HasDerivAt Z (2 * A * (y s) ^ 3) s :=
        ((intervalIntegral.integral_hasDerivAt_right (hy3.mono (Icc_subset_Icc_right hs.2.le) |>.intervalIntegrable_of_Icc hs.1.le)
          ⟨Ioo 0 T₀, Ioo_mem_nhds hs.1 hs.2, (hy3.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
          (hy3.continuousAt (Icc_mem_nhds hs.1 hs.2))).const_mul (2 * A)).const_add (R0 ^ 2)
      have hpow := (hZ_d.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hZ_pos s hs').ne')).neg
      have hW_ds : HasDerivAt W (A * (Z s) ^ (-(3 / 2 : ℝ)) * (y s) ^ 3) s := by
        refine hpow.congr_deriv ?_
        have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
        rw [hexp]; ring
      exact (hW_ds.sub ((hasDerivAt_id s).const_mul A |>.congr_deriv (mul_one A))).hasDerivWithinAt
    have hanti : AntitoneOn F (Icc 0 T₀) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T₀)
      hF_cont hF_d
      (fun s hs => by
        have hs' := interior_subset hs
        have hZp := hZ_pos s hs'
        have hy3_le : (y s) ^ 3 ≤ (Z s) ^ ((3 / 2 : ℝ)) := by
          have h1 : ((y s) ^ 2) ^ ((3 / 2 : ℝ)) ≤ (Z s) ^ ((3 / 2 : ℝ)) :=
            Real.rpow_le_rpow (sq_nonneg _) (hZ_ge s hs') (by norm_num)
          have h2 : ((y s) ^ 2) ^ ((3 / 2 : ℝ)) = (y s) ^ 3 := by
            rw [← Real.rpow_natCast (y s) 2, ← Real.rpow_mul (hy_pos s).le]
            norm_num
          linarith
        have hprod : (Z s) ^ (-(3 / 2 : ℝ)) * (y s) ^ 3 ≤ 1 := by
          calc (Z s) ^ (-(3 / 2 : ℝ)) * (y s) ^ 3
              ≤ (Z s) ^ (-(3 / 2 : ℝ)) * (Z s) ^ ((3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hy3_le (Real.rpow_nonneg hZp.le _)
            _ = (Z s) ^ (0 : ℝ) := by rw [← Real.rpow_add hZp]; norm_num
            _ = 1 := Real.rpow_zero _
        nlinarith [hA, hprod])
    have := hanti ⟨le_rfl, hT₀_pos.le⟩ ht ht.1
    dsimp only [F] at this; linarith
  have hZ_bound : ∀ t ∈ Icc (0 : ℝ) T₀, Z t ≤ 4 * R0 ^ 2 := fun t ht => by
    have hW0 : W 0 = -(R0⁻¹) := by
      dsimp only [W, Z]
      rw [intervalIntegral.integral_same, mul_zero, add_zero,
          ← Real.rpow_natCast R0 2, ← Real.rpow_mul hR0_pos.le]
      norm_num [Real.rpow_neg_one]
    have hAt : A * t ≤ (2 * R0)⁻¹ := by
      calc A * t ≤ A * T₀ := mul_le_mul_of_nonneg_left ht.2 hA.le
        _ = (2 * R0)⁻¹ := by
            dsimp only [T₀, strongLifespan, A, R0]
            have hA' : localCubicConst m ≠ 0 := hA.ne'
            have hR' : Real.sqrt (1 + ‖u₀‖ ^ 2) ≠ 0 := hR0_pos.ne'
            field_simp [hA', hR']
    have hWt := hW_le t ht
    rw [hW0] at hWt
    have hinv_ge : (2 * R0)⁻¹ ≤ (Z t) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [W] at hWt
      have hhalf : R0⁻¹ - (2 * R0)⁻¹ = (2 * R0)⁻¹ := by field_simp [hR0_pos.ne']; ring
      linarith
    have hsqrt_le : Real.sqrt (Z t) ≤ 2 * R0 := by
      have hinv_eq : (Z t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (Z t))⁻¹ := by
        rw [Real.rpow_neg (hZ_pos t ht).le, Real.sqrt_eq_rpow]
      rw [hinv_eq] at hinv_ge
      have := (inv_le_inv₀ (by positivity) (Real.sqrt_pos.mpr (hZ_pos t ht))).mp hinv_ge
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (hZ_pos t ht).le, mul_pow] at hsq
    linarith
  have hy_bound : ∀ t ∈ Icc (0 : ℝ) T₀, (y t) ^ 2 ≤ 4 * (1 + ‖u₀‖ ^ 2) := fun t ht => by
    calc (y t) ^ 2 ≤ Z t := hZ_ge t ht
      _ ≤ 4 * R0 ^ 2 := hZ_bound t ht
      _ = 4 * (1 + ‖u₀‖ ^ 2) := by rw [hR0_sq]
  refine ⟨fun t ht => by
    have := hy_bound t ht
    dsimp only [y] at this; rw [Real.sq_sqrt (by positivity)] at this; linarith, ?_⟩
  have hen := galerkin_hm_energy_ineq hν hm S hT₀_pos.le le_rfl
  have hcb : commutatorConst m * ∫ t in (0 : ℝ)..T₀, gradInfNorm hm5 (v t) * ‖v t‖ ^ 2 ≤
      A * ∫ t in (0 : ℝ)..T₀, (y t) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT₀_pos.le
      ((continuousOn_const.mul (((continuous_gradInfNorm hm5).comp_continuousOn hv_cont).mul
        (hv_cont.norm.pow 2))).intervalIntegrable_of_Icc hT₀_pos.le)
      ((continuousOn_const.mul (hy_cont.pow 3)).intervalIntegrable_of_Icc hT₀_pos.le)
      fun s _ => hcubic_pt s
  have hZ_T0 := hZ_bound T₀ ⟨hT₀_pos.le, le_rfl⟩
  dsimp only [Z] at hZ_T0
  have hAT0 : A * ∫ t in (0 : ℝ)..T₀, (y t) ^ 3 ≤ 4 * (1 + ‖u₀‖ ^ 2) := by
    nlinarith [hZ_T0, hR0_sq]
  linarith [hen, hcb, hAT0, hinit, sq_nonneg ‖v T₀‖, sq_nonneg ‖u₀‖]

/-! ## Higher-Order Convective Map `lerayConvHm` and Fourier–Hölder Interpolation -/

/-- Bounded bilinear convective operator `B : H^m(𝕋³)³ × H^m(𝕋³)³ → H^{m-1}(𝕋³)³` for `m ≥ 3`
(using the Banach algebra structure `mulCLM` on `H^m(𝕋³)`). -/
def lerayConvHm (m : ℕ) (hm : 3 ≤ m) :
    PeriodicSobolevVec 3 m →L[ℂ] PeriodicSobolevVec 3 m →L[ℂ] PeriodicSobolevVec 3 ((m : ℝ) - 1) :=
  have hm_alg : (3 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 3 < 2 * m)
  let divOp : PeriodicSobolevVec 3 m →L[ℂ] PeriodicSobolevVec 3 m →L[ℂ] PeriodicSobolevVec 3 ((m : ℝ) - 1) :=
    LinearMap.mkContinuous₂
      { toFun := fun u =>
          { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 =>
              ∑ j : Fin 3, partialDerivCLM j ((m : ℝ) - 1)
                (PeriodicSobolev.inclusionCLM (by linarith) (mulCLM hm_alg (u j) (v i)))
            map_add' := fun v₁ v₂ => PiLp.ext fun i => by simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun c v => PiLp.ext fun i => by simp [map_smul, Finset.smul_sum] }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => PiLp.ext fun i => by
          simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c u => LinearMap.ext fun v => PiLp.ext fun i => by
          simp [map_smul, Finset.smul_sum] }
      (3 * sobolevAlgebraConst 3 m)
      (fun u v => by
        have halg_nn : 0 ≤ sobolevAlgebraConst 3 m := by
          unfold sobolevAlgebraConst
          exact mul_nonneg (mul_nonneg (by norm_num) (sobolevSubaddConst_pos _).le)
            (sobolevEmbedConst_nonneg 3 m)
        have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 =>
              ∑ j : Fin 3, partialDerivCLM j ((m : ℝ) - 1)
                (PeriodicSobolev.inclusionCLM (by linarith) (mulCLM hm_alg (u j) (v i))))‖ ^ 2 ≤
            (3 * sobolevAlgebraConst 3 m * ‖u‖ * ‖v‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ i : Fin 3, ‖∑ j : Fin 3, partialDerivCLM j ((m : ℝ) - 1)
                  (PeriodicSobolev.inclusionCLM (by linarith) (mulCLM hm_alg (u j) (v i)))‖ ^ 2
              ≤ ∑ i : Fin 3, (3 * sobolevAlgebraConst 3 m * ‖u‖ * ‖v i‖) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h1 : ‖∑ j : Fin 3, partialDerivCLM j ((m : ℝ) - 1)
                      (PeriodicSobolev.inclusionCLM (by linarith) (mulCLM hm_alg (u j) (v i)))‖ ≤
                    3 * sobolevAlgebraConst 3 m * ‖u‖ * ‖v i‖ := by
                  calc _ ≤ ∑ j : Fin 3, ‖partialDerivCLM j ((m : ℝ) - 1)
                            (PeriodicSobolev.inclusionCLM (by linarith) (mulCLM hm_alg (u j) (v i)))‖ :=
                          norm_sum_le _ _
                    _ ≤ ∑ _j : Fin 3, sobolevAlgebraConst 3 m * ‖u‖ * ‖v i‖ := by
                        refine Finset.sum_le_sum fun j _ => ?_
                        calc _ ≤ ‖mulCLM hm_alg (u j) (v i)‖ :=
                                (norm_partialDerivCLM_le j _ _).trans
                                  (PeriodicSobolev.norm_inclusionCLM_le _ _)
                          _ ≤ sobolevAlgebraConst 3 m * ‖u j‖ * ‖v i‖ := by
                              rw [mulCLM_apply]
                              exact FluidKinetic.norm_mul_le hm_alg (u j) (v i)
                          _ ≤ sobolevAlgebraConst 3 m * ‖u‖ * ‖v i‖ :=
                              mul_le_mul_of_nonneg_right
                                (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u j) halg_nn)
                                (norm_nonneg (v i))
                    _ = 3 * sobolevAlgebraConst 3 m * ‖u‖ * ‖v i‖ := by simp; ring
                exact pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = (3 * sobolevAlgebraConst 3 m * ‖u‖ * ‖v‖) ^ 2 := by
                simp_rw [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
        exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) halg_nn) (norm_nonneg u)) (norm_nonneg v)))
  (ContinuousLinearMap.compL ℂ (PeriodicSobolevVec 3 m)
    (PeriodicSobolevVec 3 ((m : ℝ) - 1)) (PeriodicSobolevVec 3 ((m : ℝ) - 1))
    (lerayProjCLM 3 ((m : ℝ) - 1))).comp divOp

theorem inclusionVec_lerayConvHm (m : ℕ) (hm : 3 ≤ m)
    (u v : PeriodicSobolevVec 3 m) :
    inclusionVec (by linarith [show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm] : (-3 : ℝ) ≤ (m : ℝ) - 1)
      (lerayConvHm m hm u v) =
    lerayConvCLM (by norm_num : (5 : ℝ) < 2 * 3)
      (inclusionVec (by positivity) u) (inclusionVec (by positivity) v) := by
  have hm_alg : (3 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 3 < 2 * m)
  apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k
  rw [coeff_inclusionVec, coeff_lerayConvCLM]
  change (lerayProjCLM 3 ((m : ℝ) - 1) (WithLp.toLp 2 fun l : Fin 3 =>
      ∑ j : Fin 3, partialDerivCLM j ((m : ℝ) - 1)
        (PeriodicSobolev.inclusionCLM (by linarith) (mulCLM hm_alg (u j) (v l)))) i).coeff k = _
  rw [coeff_lerayProjCLM]
  congr 1; funext l
  rw [PeriodicSobolev.coeff_sum]
  unfold divConvectiveCoeff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_partialDerivCLM, PeriodicSobolev.coeff_inclusionCLM, mulCLM_apply, FluidKinetic.coeff_mul]
  congr 1; exact tsum_congr fun q => by simp

/-- **Fourier–Hölder Sobolev Interpolation**: for `0 ≤ r ≤ m` and `u ∈ H^m(𝕋³)³`,
`‖u‖_{H^r} ≤ ‖u‖_{H^0}^{1 - r/m} * ‖u‖_{H^m}^{r/m}`. -/
theorem norm_inclusionVec_interp {m r : ℝ} (hm : 0 < m) (hr0 : 0 ≤ r) (hrm : r ≤ m)
    (u : PeriodicSobolevVec 3 m) :
    ‖inclusionVec hrm u‖ ≤
      ‖inclusionVec (hr0.trans hrm) u‖ ^ (1 - r / m) * ‖u‖ ^ (r / m) := by
  by_cases hr_zero : r = 0
  · subst hr_zero; simp
  · by_cases hr_eq : r = m
    · subst hr_eq; simp only [div_self hm.ne', sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      have heq : inclusionVec le_rfl u = u := by apply PiLp.ext; intro i; apply PeriodicSobolev.ext_coeff; intro k; simp
      rw [heq]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hr_lt : r < m := lt_of_le_of_ne hrm hr_eq
      have hmr_pos : 0 < m - r := sub_pos.mpr hr_lt
      have hθ_pos : 0 < r / m := div_pos hr_pos hm
      have hθ_lt : r / m < 1 := (div_lt_one hm).mpr hr_lt
      let p : ℝ := m / (m - r)
      let q : ℝ := m / r
      have hep : (1 - r / m) * p = 1 := by dsimp only [p]; field_simp [hm.ne', hmr_pos.ne']
      have heq : (r / m) * q = 1 := by dsimp only [q]; field_simp [hm.ne', hr_pos.ne']
      have hinvp : 1 / p = 1 - r / m := by dsimp only [p]; field_simp [hm.ne', hmr_pos.ne']
      have hinvq : 1 / q = r / m := by dsimp only [q]; field_simp [hm.ne', hr_pos.ne']
      have hconj : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hmr_pos).mpr (by linarith), ?_⟩
        dsimp only [p, q]; field_simp [hm.ne', hmr_pos.ne', hr_pos.ne']; ring
      have hterm : ∀ i : Fin 3,
          ‖inclusionVec hrm u i‖ ^ 2 ≤
            (‖inclusionVec (hr0.trans hrm) u i‖ ^ 2) ^ (1 - r / m) * (‖u i‖ ^ 2) ^ (r / m) := fun i => by
        let a : (Fin 3 → ℤ) → ℝ := fun k => (‖(u i).coeff k‖ ^ 2) ^ (1 - r / m)
        let b : (Fin 3 → ℤ) → ℝ := fun k => ((1 + ‖torusFreq k‖ ^ 2) ^ m * ‖(u i).coeff k‖ ^ 2) ^ (r / m)
        have ha_pow : ∀ k, a k ^ p = ‖(u i).coeff k‖ ^ 2 := fun k => by
          dsimp only [a]; rw [← Real.rpow_mul (sq_nonneg _), hep, Real.rpow_one]
        have hb_pow : ∀ k, b k ^ q = (1 + ‖torusFreq k‖ ^ 2) ^ m * ‖(u i).coeff k‖ ^ 2 := fun k => by
          dsimp only [b]; rw [← Real.rpow_mul (by positivity), heq, Real.rpow_one]
        have ha_sum : Summable fun k => a k ^ p :=
          (PeriodicSobolev.summable_norm_sq (inclusionVec (hr0.trans hrm) u i)).congr fun k => by
            simp only [ha_pow, Real.rpow_zero, one_mul, coeff_inclusionVec]
        have hb_sum : Summable fun k => b k ^ q :=
          (PeriodicSobolev.summable_norm_sq (u i)).congr fun k => (hb_pow k).symm
        have hh := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
          (fun _ => by positivity) (fun _ => by positivity) ha_sum hb_sum).2
        have hrewL : ∀ k, (1 + ‖torusFreq k‖ ^ 2) ^ r * ‖(u i).coeff k‖ ^ 2 = a k * b k := fun k => by
          dsimp only [a, b]
          rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← mul_assoc,
              mul_comm ((‖(u i).coeff k‖ ^ 2) ^ (1 - r / m)), mul_assoc,
              ← Real.rpow_add' (sq_nonneg _) (by linarith),
              ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos k).le,
              mul_div_cancel₀ r hm.ne', show 1 - r / m + r / m = 1 by ring, Real.rpow_one, mul_comm]
        have hrewA : ∑' k, a k ^ p = ‖inclusionVec (hr0.trans hrm) u i‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]; refine tsum_congr fun k => ?_
          simp only [ha_pow, Real.rpow_zero, one_mul, coeff_inclusionVec]
        have hrewB : ∑' k, b k ^ q = ‖u i‖ ^ 2 := by
          rw [PeriodicSobolev.norm_sq_eq_tsum]; exact tsum_congr hb_pow
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        simp_rw [coeff_inclusionVec, hrewL]
        refine hh.trans_eq ?_
        rw [hrewA, hrewB, hinvp, hinvq]
      have hsq : ‖inclusionVec hrm u‖ ^ 2 ≤
          (‖inclusionVec (hr0.trans hrm) u‖ ^ 2) ^ (1 - r / m) * (‖u‖ ^ 2) ^ (r / m) := by
        let A : Fin 3 → ℝ := fun i => (‖inclusionVec (hr0.trans hrm) u i‖ ^ 2) ^ (1 - r / m)
        let B : Fin 3 → ℝ := fun i => (‖u i‖ ^ 2) ^ (r / m)
        have hfin : ∑ i : Fin 3, A i * B i ≤
            (∑ i : Fin 3, A i ^ p) ^ (1 / p) * (∑ i : Fin 3, B i ^ q) ^ (1 / q) := by
          have h := Real.inner_le_Lp_mul_Lq Finset.univ A B hconj
          have hA_eq : ∑ i : Fin 3, |A i| ^ p = ∑ i : Fin 3, A i ^ p :=
            Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
          have hB_eq : ∑ i : Fin 3, |B i| ^ q = ∑ i : Fin 3, B i ^ q :=
            Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
          rwa [hA_eq, hB_eq] at h
        have hsumA : ∑ i : Fin 3, A i ^ p = ‖inclusionVec (hr0.trans hrm) u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [A]; rw [← Real.rpow_mul (sq_nonneg _), hep, Real.rpow_one]
        have hsumB : ∑ i : Fin 3, B i ^ q = ‖u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [B]; rw [← Real.rpow_mul (sq_nonneg _), heq, Real.rpow_one]
        rw [PiLp.norm_sq_eq_of_L2]
        refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
        refine hfin.trans_eq ?_
        rw [hsumA, hsumB, hinvp, hinvq]
      have hR : (‖inclusionVec (hr0.trans hrm) u‖ ^ 2) ^ (1 - r / m) * (‖u‖ ^ 2) ^ (r / m) =
          (‖inclusionVec (hr0.trans hrm) u‖ ^ (1 - r / m) * ‖u‖ ^ (r / m)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 2 <;> ring
      rw [hR] at hsq
      exact le_of_sq_le_sq hsq (by positivity)

end

end TruthMines.Core.Analysis.FluidKinetic.NavierStokes
