-- SPDX-License-Identifier: MIT
import TruthMines.PlaneCubicCampana.Model
import TruthMines.PlaneCubicCampana.WeierstrassFibre.UniformWeierstrassPoints
import TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Uniform plane-curve and rational-line Campana bounds

To run the multi-prime separating sieve on `(ℙ², (1 - 1/m) D_F)` (`m ∈ {2, 3}`), we
establish a uniform upper bound `#(locus proj s p) ≤ X^(3 K₀ + 3)` across **all**
irreducible plane curves `p ∈ ℚ[U, V]` of degree `≤ d` when `B = X^(m K₀)`:

1. **Degree `≥ 2` (`plane_curve_ge_two_bound`)**: Linear elimination and good mod-`q`
   tangent reduction on the projective coordinates `(x₀, x₁, x₂)` yield
   `#(locus proj s p) ≤ X^(m K₀ + 3) ≤ X^(3 K₀ + 3)` without even using the `m`-full
   condition.
2. **Degree `1` (`uniform_line_campana_bound`, `line_locus_campana_bound`)**: Over any
   rational line `L = {∑ aᵢ xᵢ = 0} ⊂ ℙ²` containing at least two points of `s`,
   2D Lagrange–Gauss lattice reduction produces a `ℤ`-basis `(e₁, e₂)` of `Λ_L` with
   `‖e₁‖_∞ ≤ 8 B`, `‖e₂‖_∞ ≤ 2 B`, `c₃ = F(e₁) ≠ 0`, and point coordinates
   `|u| ≤ 2 B`, `|v| ≤ 8 B`.
   - **Simple tangent lines (`D_L = 0`, off flex lines)**: `OffFlexLines` forces the
     Hessian leading coefficient `A₂ ≠ 0`, and primitive division over `ℤ` factors
     `f_L(u, v) = ℓ₁(u, v)² ℓ₂(u, v)` with `det(ℓ₁, ℓ₂) ≠ 0`, injecting points into
     factorizations `m₁² m₂ = F(x)` of `m`-full integers `|F(x)| ≤ C_F B³` and yielding
     `O_{F, η}(B^{3/m + η})` uniformly in `L`.
   - **Transversal lines (`D_L ≠ 0`)**:
     * For `m = 3`, `F(x) = e c³` (`e = a⁴ b⁵ ≤ C_F B³`, `O_F(B^{3/4})` values of `e`)
       maps `≤ 3`-to-`1` via Cayley's syzygy `(X, Y) = (4 H_L / c², 4 J_L / c³)` into the
       smooth Mordell curve `Y² = X³ - 432 D_L e²`, where
       `weierstrass_uniform_rational_points_le` gives `O_{F, η}(B^{3/4 + η}) ≤ O_{F, η}(B^{1 + η})`.
     * For `m = 2`, writing `F(x) = w³ y₀²` and splitting at `|w| = B^{1/5}` bounds
       `|w| > B^{1/5}` (`y₀ ≤ C_F^{1/2} B^{6/5}`) by the same Mordell curve with
       `e = ± y₀²`, and bounds `|w| ≤ B^{1/5}` (writing `v = z t²` with `|z| ≤ 8 B`)
       by the smooth Weierstrass twist `(w z) Y₀² = f_L(X₀, 1)`, yielding
       `O_{F, η}(B^{6/5 + η}) ≤ O_{F, η}(B^{3/2 + η})` uniformly in `L`.
-/

open Real Finset Filter MvPolynomial
  TruthMines.Core.NumberTheory.SurfaceSieve
  TruthMines.PlaneCubicCampana.WeierstrassFibre
open scoped Classical
noncomputable section

namespace TruthMines.PlaneCubicCampana

/-! ## Section 1: Separating linear label and degree `≥ 2` plane curves -/

abbrev labelCampana (X K : ℕ) (z : Point) : Label :=
  slopeLabel (fun w => w 2) X K z

def labelCostCampana (K : ℕ) (F : CubicForm) : ℕ :=
  max (4 * K + cubicSumCoeff F) (4 * K + 3)

lemma labelCampana_good {F : CubicForm} (h : F.IsHomogeneous 3) {m_orb X K : ℕ} (hX : 3 ≤ X)
    {s : Finset Point} (hs : ∀ z ∈ s, ChartCampana F m_orb (X ^ K) z) (hi : Set.InjOn proj s) :
    Good X (labelCostCampana K F) (labelCampana X K) s := by
  have hpos : 0 < X := by omega
  have hdet_eq (x y : Point) :
      (labelCampana X K x).det (labelCampana X K y) =
        cross (zeroTwo x) (zeroTwo y) 0 + slope X K * cross (zeroTwo x) (zeroTwo y) 1 := by
    rw [slopeLabel_det]
    simp [cross, zeroTwo]
  constructor
  · intro z hz
    have hcz := hs z hz
    refine ⟨mul_ne_zero hcz.last hcz.f_ne, ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_left _ _))
    rw [show (labelCampana X K z).guard = z 3 * z 2 by simp [labelCampana, slopeLabel, Label.guard],
      Int.natAbs_mul]
    have hz3 : (z 3).natAbs ≤ X ^ K := hcz.small 2
    have hz2 : (z 2).natAbs ≤ cubicSumCoeff F * (X ^ K) ^ 3 := by
      rw [hcz.f_eq]
      exact eval_cubic_natAbs_le h hcz.small
    have hq_pow : cubicSumCoeff F ≤ X ^ cubicSumCoeff F :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ X) _)
    calc
      (z 3).natAbs * (z 2).natAbs
          ≤ X ^ K * (cubicSumCoeff F * (X ^ K) ^ 3) := Nat.mul_le_mul hz3 hz2
      _ ≤ X ^ K * (X ^ cubicSumCoeff F * (X ^ K) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_pow)
      _ = X ^ (4 * K + cubicSumCoeff F) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
  · intro x hx y hy hn
    have hcx := hs x hx
    have hcy := hs y hy
    rw [hdet_eq]
    have hproj_ne : proj (zeroTwo x) ≠ proj (zeroTwo y) := by
      rw [zeroTwo_proj, zeroTwo_proj]
      exact fun e => hn (hi hx hy e)
    exact ⟨slope_cross_ne hX (zeroTwo_small hcx.small) (zeroTwo_small hcy.small)
      hcx.last hcy.last hproj_ne,
      (slope_cross_natAbs_le (by omega) (zeroTwo_small hcx.small)
        (zeroTwo_small hcy.small)).trans (Nat.pow_le_pow_right hpos (le_max_right _ _))⟩

private def restrictPlaneLine (a₀ w : Fin 2 → ℚ) : Curve →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (a₀ i) + Polynomial.X * Polynomial.C (w i))

private lemma restrictPlaneLine_eval (p : Curve) (a₀ w : Fin 2 → ℚ) (t : ℚ) :
    (restrictPlaneLine a₀ w p).eval t = eval (fun i => a₀ i + t * w i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restrictPlaneLine]
  | add q r hq hr => rw [map_add, Polynomial.eval_add, map_add, hq, hr]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.eval_mul, map_mul, eval_X, hq]
    simp only [restrictPlaneLine, eval₂Hom_X', Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]

private lemma restrictPlaneLine_natDegree (p : Curve) (a₀ w : Fin 2 → ℚ) :
    (restrictPlaneLine a₀ w p).natDegree ≤ p.totalDegree := by
  let g (i : Fin 2) := Polynomial.C (a₀ i) + Polynomial.X * Polynomial.C (w i)
  have hg (i : Fin 2) : (g i).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [restrictPlaneLine, eval₂Hom_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le m.support (fun i => g i ^ m i)).trans ?_
  refine le_trans (b := ∑ i ∈ m.support, m i) ?_ (le_totalDegree hm)
  refine sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hg i)

private lemma totalDegree_eval₂Hom_linear (f : Fin 2 → Curve)
    (hf : ∀ i : Fin 2, (f i).totalDegree ≤ 1) (p : Curve) :
    (eval₂Hom C f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (b := ∑ i ∈ m.support, m i) ?_ (le_totalDegree hm)
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hf i)

private lemma totalDegree_unit_eq_zero {u : Curve} (hu : IsUnit u) :
    u.totalDegree = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : (↑v : Curve) ≠ 0 := v.ne_zero
  have h2 : (↑v⁻¹ : Curve) ≠ 0 := (v⁻¹).ne_zero
  have hm := totalDegree_mul_of_isDomain h1 h2
  rw [Units.mul_inv, totalDegree_one] at hm
  omega

private lemma dvd_X1_of_eval_zero {q : Curve}
    (hq : ∀ t : ℚ, eval ![t, 0] q = 0) : (X 1 : Curve) ∣ q := by
  let r₀ : Curve →+* Polynomial ℚ := eval₂Hom Polynomial.C ![Polynomial.X, 0]
  have hr₀_eval : ∀ (r : Curve) (t : ℚ), (r₀ r).eval t = eval ![t, 0] r := by
    intro r t
    induction r using MvPolynomial.induction_on with
    | C c => simp [r₀]
    | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, Polynomial.eval_mul, map_mul, ha]
      fin_cases i <;> simp [r₀]
  have hr₀ : r₀ q = 0 := Polynomial.funext fun t => by rw [hr₀_eval, hq t, Polynomial.eval_zero]
  let π₀ : Curve →+* Curve := eval₂Hom C ![X 0, 0]
  have hπ₀ : π₀ q = 0 := by
    let ι : Polynomial ℚ →+* Curve := (Polynomial.aeval (X 0 : Curve)).toRingHom
    have hcomp : ∀ r : Curve, ι (r₀ r) = π₀ r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp [r₀, π₀, ι]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]
        fin_cases i <;> simp [r₀, π₀, ι]
    rw [← hcomp q, hr₀, map_zero]
  have hdiff : ∀ r : Curve, (X 1 : Curve) ∣ r - π₀ r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [π₀]
    | add a b ha hb =>
      rw [map_add, show a + b - (π₀ a + π₀ b) = (a - π₀ a) + (b - π₀ b) by ring]
      exact dvd_add ha hb
    | mul_X a i ha =>
      fin_cases i
      · change (X 1 : Curve) ∣ a * X 0 - π₀ (a * X 0)
        rw [map_mul, show π₀ (X 0) = X 0 by simp [π₀],
          show a * X 0 - π₀ a * X 0 = (a - π₀ a) * X 0 by ring]
        exact ha.mul_right _
      · change (X 1 : Curve) ∣ a * X 1 - π₀ (a * X 1)
        rw [map_mul, show π₀ (X 1) = 0 by simp [π₀], mul_zero, sub_zero]
        exact dvd_mul_left _ _
  have hd := hdiff q
  rwa [hπ₀, sub_zero] at hd

private lemma prime_curve_ge_two_no_line {p : Curve} (hp : Prime p)
    (hdeg : 2 ≤ p.totalDegree) {a₀ w : Fin 2 → ℚ} (hw : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    restrictPlaneLine a₀ w p ≠ 0 := by
  intro hz
  have hval (t : ℚ) : eval (fun i => a₀ i + t * w i) p = 0 := by
    rw [← restrictPlaneLine_eval, hz, Polynomial.eval_zero]
  have shear_case (σ : Equiv.Perm (Fin 2)) (hwσ : w (σ 0) ≠ 0) : False := by
    let p' : Curve := rename σ.symm p
    have hp' : Prime p' :=
      (MulEquiv.prime_iff (renameEquiv ℚ σ.symm).toMulEquiv).mpr hp
    have hdeg' : 2 ≤ p'.totalDegree := by
      have hback : ∀ r : Curve, eval₂Hom C (fun i => X (σ i)) (rename σ.symm r) = r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | mul_X a i ha =>
          rw [map_mul, map_mul, ha, rename_X, eval₂Hom_X', Equiv.apply_symm_apply]
      have hle := totalDegree_eval₂Hom_linear (fun i => X (σ i)) (fun i => by simp) p'
      dsimp only [p'] at hle
      rw [hback p] at hle
      exact hdeg.trans hle
    let a' : Fin 2 → ℚ := a₀ ∘ σ
    let w' : Fin 2 → ℚ := w ∘ σ
    have hw0' : w' 0 ≠ 0 := hwσ
    have hval' (t : ℚ) : eval (fun i => a' i + t * w' i) p' = 0 := by
      simp only [p', eval_rename]
      have hfun : ((fun i => a' i + t * w' i) ∘ σ.symm) = (fun i => a₀ i + t * w i) := by
        ext i; simp [a', w']
      rw [hfun, hval t]
    let fΦ : Fin 2 → Curve :=
      ![C (a' 0) + X 0 * C (w' 0), C (a' 1) + X 0 * C (w' 1) + X 1]
    let fΨ : Fin 2 → Curve :=
      ![C ((w' 0)⁻¹) * (X 0 - C (a' 0)),
        (X 1 - C (a' 1)) - C (w' 1 * (w' 0)⁻¹) * (X 0 - C (a' 0))]
    let Φ : Curve →+* Curve := eval₂Hom C fΦ
    let Ψ : Curve →+* Curve := eval₂Hom C fΨ
    have hfΦ_deg (i : Fin 2) : (fΦ i).totalDegree ≤ 1 := by
      fin_cases i
      · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
        exact (totalDegree_mul _ _).trans (by simp)
      · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
        refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
        exact (totalDegree_mul _ _).trans (by simp)
    have hfΨ_deg (i : Fin 2) : (fΨ i).totalDegree ≤ 1 := by
      fin_cases i
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        simpa using totalDegree_sub_C_le (X 0 : Curve) (a' 0)
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simpa using totalDegree_sub_C_le (X 1 : Curve) (a' 1)
        · refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]
          simpa using totalDegree_sub_C_le (X 0 : Curve) (a' 0)
    have hΨΦ (r : Curve) : Ψ (Φ r) = r := by
      induction r using MvPolynomial.induction_on with
      | C c => simp [Φ, Ψ]
      | add q s hq hs => rw [map_add, map_add, hq, hs]
      | mul_X q i hq =>
        rw [map_mul, map_mul, hq]
        congr 1
        fin_cases i
        · change Ψ (Φ (X 0)) = X 0
          rw [show Φ (X 0) = fΦ 0 by simp [Φ]]; dsimp [fΦ]
          rw [Ψ.map_add, Ψ.map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X']; dsimp [fΨ]
          have h1 : (C ((w' 0)⁻¹) : Curve) * C (w' 0) = 1 := by
            rw [← C.map_mul, inv_mul_cancel₀ hw0', C.map_one]
          linear_combination ((X 0 : Curve) - C (a' 0)) * h1
        · change Ψ (Φ (X 1)) = X 1
          rw [show Φ (X 1) = fΦ 1 by simp [Φ]]; dsimp [fΦ]
          rw [Ψ.map_add, Ψ.map_add, Ψ.map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X', eval₂Hom_X']
          dsimp [fΨ]
          have h2 : (C ((w' 0)⁻¹) : Curve) * C (w' 1) = C (w' 1 * (w' 0)⁻¹) := by
            rw [← C.map_mul, mul_comm]
          linear_combination ((X 0 : Curve) - C (a' 0)) * h2
    have hΦΨ (r : Curve) : Φ (Ψ r) = r := by
      induction r using MvPolynomial.induction_on with
      | C c => simp [Φ, Ψ]
      | add q s hq hs => rw [map_add, map_add, hq, hs]
      | mul_X q i hq =>
        rw [map_mul, map_mul, hq]
        congr 1
        fin_cases i
        · change Φ (Ψ (X 0)) = X 0
          rw [show Ψ (X 0) = fΨ 0 by simp [Ψ]]; dsimp [fΨ]
          rw [Φ.map_mul, Φ.map_sub, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X']; dsimp [fΦ]
          have h1 : (C ((w' 0)⁻¹) : Curve) * C (w' 0) = 1 := by
            rw [← C.map_mul, inv_mul_cancel₀ hw0', C.map_one]
          linear_combination (X 0 : Curve) * h1
        · change Φ (Ψ (X 1)) = X 1
          rw [show Ψ (X 1) = fΨ 1 by simp [Ψ]]; dsimp [fΨ]
          rw [Φ.map_sub, Φ.map_sub, Φ.map_mul, eval₂Hom_X', eval₂Hom_C, eval₂Hom_C,
            Φ.map_sub, eval₂Hom_X', eval₂Hom_C]; dsimp [fΦ]
          have h2 : (C (w' 1 * (w' 0)⁻¹) : Curve) * C (w' 0) = C (w' 1) := by
            rw [← C.map_mul, inv_mul_cancel_right₀ hw0']
          linear_combination -(X 0 : Curve) * h2
    have hq_zero (t : ℚ) : eval ![t, 0] (Φ p') = 0 := by
      have hev (r : Curve) : eval ![t, 0] (Φ r) = eval (fun i => a' i + t * w' i) r := by
        induction r using MvPolynomial.induction_on with
        | C c => simp [Φ]
        | add q s hq hs => rw [map_add, map_add, map_add, hq, hs]
        | mul_X q i hq =>
          rw [map_mul, map_mul, map_mul, hq]
          congr 1
          fin_cases i <;> simp [Φ, fΦ]
      rw [hev, hval']
    obtain ⟨q₁, hq₁⟩ := dvd_X1_of_eval_zero hq_zero
    have hp'_fac : p' = Ψ (X 1) * Ψ q₁ := by
      calc
        p' = Ψ (Φ p') := (hΨΦ p').symm
        _ = Ψ (X 1 * q₁) := by rw [hq₁]
        _ = Ψ (X 1) * Ψ q₁ := map_mul Ψ _ _
    rcases hp'.irreducible.isUnit_or_isUnit hp'_fac with hu1 | hu2
    · have hd0 := totalDegree_unit_eq_zero hu1
      have hd1 : (X 1 : Curve).totalDegree ≤ (Ψ (X 1)).totalDegree := by
        have := totalDegree_eval₂Hom_linear fΦ hfΦ_deg (Ψ (X 1))
        rwa [hΦΨ] at this
      rw [totalDegree_X] at hd1
      omega
    · have hd0 := totalDegree_unit_eq_zero hu2
      have hle : p'.totalDegree ≤ 1 := by
        rw [hp'_fac]
        refine (totalDegree_mul _ _).trans ?_
        rw [hd0, add_zero, show Ψ (X 1) = fΨ 1 by simp [Ψ]]
        exact hfΨ_deg 1
      omega
  rcases hw with h0 | h1
  · exact shear_case (Equiv.refl (Fin 2)) h0
  · exact shear_case (Equiv.swap 0 1) (by simpa using h1)

private def planeTestCost (K d : ℕ) : ℕ :=
  K + (1 + liftCost K d + coneCost K d)

lemma plane_curve_ge_two_bound (K d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ z ∈ s, SmallP2 (X ^ K) (baseVec z) ∧ z 3 ≠ 0) →
      Set.InjOn proj s →
      ∀ p : Curve, Prime p → 2 ≤ p.totalDegree → p.totalDegree ≤ d →
        #(locus proj s p) ≤ X ^ (K + 3) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((d + 1) ^ 2),
    eventually_ge_atTop (planeTestCost K d + 1), prime_supply (K + 1),
    eventually_ge_atTop ((2 * d + 1) ^ 2 + (planeTestCost K d + 1) * (d * d + 1))]
      with X hX hx hk hh hbig s hs hi p hp hdeg2 hd
  let r := locus proj s p
  have sub : r ⊆ s := locus_sub _ _ _
  have hr (x : Point) (hx' : x ∈ r) := hs x (sub hx')
  obtain he | ⟨a, ha⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _; simp [he]
  have hr' (x : Point) (hx' : x ∈ r) : eval (proj x) p = 0 := (mem_filter.mp hx').2
  let r0 : Finset Point := r.image zeroTwo
  obtain ⟨v, hv, hv', hz⟩ := lift_relation (K := K) hp.ne_zero hX hx hd (s := r0)
    (fun z hzr => by
      obtain ⟨x, hxr, rfl⟩ := mem_image.mp hzr
      exact ⟨zeroTwo_small (hr x hxr).1, (hr x hxr).2, by rw [zeroTwo_proj]; exact hr' x hxr⟩)
  have hz_r (x : Point) (hxr : x ∈ r) :
      eval (zeroTwo x) (cone p.totalDegree p.support v) = 0 :=
    hz (zeroTwo x) (mem_image_of_mem _ hxr)
  obtain ⟨i, hg⟩ := derivative_exists (cone_nonzero _ _ _ hv)
    (shadow_value (p := p) (x := zeroTwo a) (hr a ha).2 (hz_r a ha))
  let H := cone p.totalDegree p.support v
  have hH : H.IsHomogeneous p.totalDegree := cone_homogeneous (fun _ hm => support_deg hm)
  let P (x : Point) := part H (ax i) (zeroTwo x) = 0
  have hb₁ : #(r.filter P) ≤ (2 * d + 1) ^ 2 := by
    refine exceptional_card hp hd hg ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hxr, he⟩ := mem_filter.mp h'
    exact ⟨(hr x hxr).2, hr' x hxr, by rwa [← part_zeroTwo_cone]⟩
  have hb₂ : #(r.filter fun x => ¬ P x) ≤ (planeTestCost K d + 1) * (d * d * X ^ (K + 2)) := by
    let reg := r.filter fun x => ¬ P x
    obtain ⟨t, ht, hq, hcov⟩ := cover (K := K) (k := planeTestCost K d) hX hk hh
    let f (q : ℕ) := reg.filter fun x => ¬ (q : ℤ) ∣ x 3 * part H (ax i) (zeroTwo x)
    have hcov_reg : reg ⊆ t.biUnion f := by
      intro x hreg
      obtain ⟨hxr, hPne⟩ := mem_filter.mp hreg
      have hsm : Small (X ^ K) (zeroTwo x) := zeroTwo_small (hr x hxr).1
      have habs : (x 3 * part H (ax i) (zeroTwo x)).natAbs ≤ X ^ planeTestCost K d := by
        rw [Int.natAbs_mul, planeTestCost, pow_add]
        exact Nat.mul_le_mul (hsm 3)
          (cone_bound hX hsm hd
            ((p.card_support_le.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 2)).trans hx)
            hv' i)
      obtain ⟨q, hqt, hnd⟩ := hcov _ (mul_ne_zero (hr x hxr).2 hPne) habs
      exact mem_biUnion.mpr ⟨q, hqt, mem_filter.mpr ⟨hreg, hnd⟩⟩
    rw [← ht]
    refine (card_le_card hcov_reg).trans (card_biUnion_le_card_mul t f _ fun q hqt => ?_)
    obtain ⟨hq_pr, hql, hqr⟩ := hq q hqt
    let _ : Fact q.Prime := ⟨hq_pr⟩
    refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul hd hd) hqr)
    have hmod_x (x : Point) (hxf : x ∈ f q) :
        (x 3 : ZMod q) ≠ 0 ∧ (part H (ax i) (zeroTwo x) : ZMod q) ≠ 0 := by
      have hnd := (mem_filter.mp hxf).2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul] at hnd
      exact ⟨left_ne_zero_of_mul hnd, right_ne_zero_of_mul hnd⟩
    have himg : #((f q).image fun x => planeImage x (ZMod q)) ≤ p.totalDegree * q := by
      have hsame : ((f q).image zeroTwo).image (fun z => planeImage z (ZMod q)) =
          (f q).image (fun x => planeImage x (ZMod q)) := by
        ext b; simp [zeroTwo_planeImage]
      rw [← hsame]
      refine plane_mod (p := p) (v := v) (i := i) fun z hz_im => ?_
      obtain ⟨x, hxf, rfl⟩ := mem_image.mp hz_im
      have hxr : x ∈ r := (mem_filter.mp (mem_filter.mp hxf).1).1
      exact ⟨(hmod_x x hxf).1, hz_r x hxr, (hmod_x x hxf).2⟩
    rw [show p.totalDegree * p.totalDegree * q = p.totalDegree * (p.totalDegree * q) by ring]
    refine le_trans ?_ (Nat.mul_le_mul_left p.totalDegree himg)
    apply card_le_mul_card_image
    intro b _
    let C_b := (f q).filter fun x => planeImage x (ZMod q) = b
    have hCb_sub_r : C_b ⊆ r := fun x hx' =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hx').1).1).1
    by_cases hcard : #C_b ≤ 1
    · exact hcard.trans (by omega)
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := one_lt_card.mp (lt_of_not_ge hcard)
    have hmin_zero (x y z : Point) (hxC : x ∈ C_b) (hyC : y ∈ C_b) (hzC : z ∈ C_b) :
        minor (zeroTwo x) (zeroTwo y) (zeroTwo z) 0 1 = 0 := by
      obtain ⟨hx3, hxp⟩ := hmod_x x (mem_filter.mp hxC).1
      obtain ⟨hy3, _⟩ := hmod_x y (mem_filter.mp hyC).1
      obtain ⟨hz3, _⟩ := hmod_x z (mem_filter.mp hzC).1
      obtain ⟨v₁, hv₁⟩ := difference (x := zeroTwo x) (y := zeroTwo y) hx3 hy3
        (zeroTwo_frame_eq_of_planeImage hx3 hy3
          ((mem_filter.mp hxC).2.trans (mem_filter.mp hyC).2.symm))
      obtain ⟨u₁, hu₁⟩ := difference (x := zeroTwo x) (y := zeroTwo z) hx3 hz3
        (zeroTwo_frame_eq_of_planeImage hx3 hz3
          ((mem_filter.mp hxC).2.trans (mem_filter.mp hzC).2.symm))
      have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq_pr.ne_zero
      have hv3 : v₁ 3 = 0 := (mul_eq_zero.mp ((hv₁ 3).symm.trans
        (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq_ne
      have hu3 : u₁ 3 = 0 := (mul_eq_zero.mp ((hu₁ 3).symm.trans
        (sub_eq_zero.mpr (mul_comm _ _)))).resolve_left hq_ne
      have hjv := jet_mod (x := zeroTwo x) (y := zeroTwo y) hH
        (hz_r x (hCb_sub_r hxC)) (hz_r y (hCb_sub_r hyC)) hy3 hv₁
      have hju := jet_mod (x := zeroTwo x) (y := zeroTwo z) hH
        (hz_r x (hCb_sub_r hxC)) (hz_r z (hCb_sub_r hzC)) hz3 hu₁
      have hp2_0 : part H 2 (zeroTwo x) = 0 := by simp [part, H, cone_independent]
      simp only [jet, Fin.sum_univ_four, hv3, hu3, hp2_0, mul_zero, zero_mul, add_zero,
        Int.cast_add, Int.cast_mul] at hjv hju
      have hdet_mod : (q : ℤ) ∣ v₁ 0 * u₁ 1 - u₁ 0 * v₁ 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul]
        fin_cases i
        · change (part H 0 (zeroTwo x) : ZMod q) ≠ 0 at hxp
          apply mul_left_cancel₀ hxp
          linear_combination (u₁ 1 : ZMod q) * hjv - (v₁ 1 : ZMod q) * hju
        · change (part H 1 (zeroTwo x) : ZMod q) ≠ 0 at hxp
          apply mul_left_cancel₀ hxp
          linear_combination (v₁ 0 : ZMod q) * hju - (u₁ 0 : ZMod q) * hjv
      exact minor_zero (x := zeroTwo x) (y := zeroTwo y) (z := zeroTwo z) hql hx3
        (zeroTwo_small (hr x (hCb_sub_r hxC)).1)
        (zeroTwo_small (hr y (hCb_sub_r hyC)).1) (zeroTwo_small (hr z (hCb_sub_r hzC)).1)
        hv₁ hu₁ hdet_mod
    let a₀ : Fin 2 → ℚ := proj x₁
    let w : Fin 2 → ℚ := proj x₂ - proj x₁
    have hproj12 : proj x₁ ≠ proj x₂ := fun e => hx12 (hi (sub (hCb_sub_r hx₁))
      (sub (hCb_sub_r hx₂)) e)
    have hwnz : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra! hh
      apply hproj12
      ext j
      fin_cases j
      · exact (sub_eq_zero.mp hh.1).symm
      · exact (sub_eq_zero.mp hh.2).symm
    have hline_ne : restrictPlaneLine a₀ w p ≠ 0 :=
      prime_curve_ge_two_no_line hp hdeg2 hwnz
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 2, w j0 ≠ 0 := by
      rcases hwnz with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    let t_param (z : Point) : ℚ := (proj z j0 - a₀ j0) / w j0
    have ht_eq (z : Point) (hzC : z ∈ C_b) :
        proj z = fun j => a₀ j + t_param z * w j := by
      ext j
      dsimp only [t_param]
      rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj0]
      change (proj z j - proj x₁ j) * (proj x₂ j0 - proj x₁ j0) =
        (proj z j0 - proj x₁ j0) * (proj x₂ j - proj x₁ j)
      fin_cases j <;> fin_cases j0
      · rfl
      · have hpar := parallel (x := zeroTwo x₁) (y := zeroTwo x₂) (z := zeroTwo z)
          (hr x₁ (hCb_sub_r hx₁)).2 (hr x₂ (hCb_sub_r hx₂)).2
          (hr z (hCb_sub_r hzC)).2 (hmin_zero x₁ x₂ z hx₁ hx₂ hzC)
        change (frame (zeroTwo z) ℚ 0 - frame (zeroTwo x₁) ℚ 0) *
            (frame (zeroTwo x₂) ℚ 1 - frame (zeroTwo x₁) ℚ 1) =
          (frame (zeroTwo z) ℚ 1 - frame (zeroTwo x₁) ℚ 1) *
            (frame (zeroTwo x₂) ℚ 0 - frame (zeroTwo x₁) ℚ 0)
        linarith
      · have hpar := parallel (x := zeroTwo x₁) (y := zeroTwo x₂) (z := zeroTwo z)
          (hr x₁ (hCb_sub_r hx₁)).2 (hr x₂ (hCb_sub_r hx₂)).2
          (hr z (hCb_sub_r hzC)).2 (hmin_zero x₁ x₂ z hx₁ hx₂ hzC)
        change (frame (zeroTwo z) ℚ 1 - frame (zeroTwo x₁) ℚ 1) *
            (frame (zeroTwo x₂) ℚ 0 - frame (zeroTwo x₁) ℚ 0) =
          (frame (zeroTwo z) ℚ 0 - frame (zeroTwo x₁) ℚ 0) *
            (frame (zeroTwo x₂) ℚ 1 - frame (zeroTwo x₁) ℚ 1)
        linarith
      · rfl
    have hinj_t : Set.InjOn t_param C_b := by
      intro z₁ hz₁ z₂ hz₂ hte
      apply hi (sub (hCb_sub_r hz₁)) (sub (hCb_sub_r hz₂))
      rw [ht_eq z₁ hz₁, ht_eq z₂ hz₂, hte]
    rw [← card_image_of_injOn hinj_t]
    refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans
      (restrictPlaneLine_natDegree p a₀ w)
    obtain ⟨z, hzC, rfl⟩ := mem_image.mp hτ
    rw [Polynomial.mem_roots hline_ne, Polynomial.IsRoot, restrictPlaneLine_eval,
      ← ht_eq z hzC]
    exact hr' z (hCb_sub_r hzC)
  change #r ≤ _
  rw [← card_filter_add_card_filter_not P]
  refine (Nat.add_le_add hb₁ hb₂).trans ?_
  rw [pow_succ' X (K + 2), ← mul_assoc (planeTestCost K d + 1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hbig)
  rw [add_mul ((2 * d + 1) ^ 2)]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-! ## Section 2: 2D Lagrange–Gauss lattice reduction on rational lines in `ℙ²` -/

def dot3 (x y : PointP2) : ℤ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def normSq3 (x : PointP2) : ℤ :=
  dot3 x x

def cross3Int (x y : PointP2) : PointP2 :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

@[simp] private lemma cross3Int_zero_left (y : PointP2) : cross3Int 0 y = 0 := by
  ext i; fin_cases i <;> simp [cross3Int]

@[simp] private lemma cross3Int_zero_right (x : PointP2) : cross3Int x 0 = 0 := by
  ext i; fin_cases i <;> simp [cross3Int]

private lemma dot3_eq_sum (x y : PointP2) :
    dot3 x y = ∑ i : Fin 3, x i * y i := by
  rw [Fin.sum_univ_three]; rfl

private lemma normSq3_nonneg (x : PointP2) : 0 ≤ normSq3 x := by
  dsimp [normSq3, dot3]
  nlinarith only [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma normSq3_pos_iff (x : PointP2) : 1 ≤ normSq3 x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst hx
    norm_num [normSq3, dot3] at h
  · intro hx
    have hnn0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (x 2) ^ 2 := sq_nonneg _
    have heq : normSq3 x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      dsimp [normSq3, dot3]; ring
    by_contra hlt
    have hnn := normSq3_nonneg x
    have hz : normSq3 x = 0 := by omega
    rw [heq] at hz
    have h0 : x 0 = 0 := by nlinarith only [hz, hnn0, hnn1, hnn2]
    have h1 : x 1 = 0 := by nlinarith only [hz, hnn0, hnn1, hnn2]
    have h2 : x 2 = 0 := by nlinarith only [hz, hnn0, hnn1, hnn2]
    apply hx
    ext i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2

private lemma lagrange_identity3 (x y : PointP2) :
    normSq3 x * normSq3 y - (dot3 x y) ^ 2 = normSq3 (cross3Int x y) := by
  dsimp [normSq3, dot3, cross3Int]; ring

private lemma baccab3 (u v w : PointP2) (i : Fin 3) :
    cross3Int u (cross3Int v w) i = dot3 u w * v i - dot3 u v * w i := by
  match i with
  | 0 => dsimp [cross3Int, dot3]; ring
  | 1 => dsimp [cross3Int, dot3]; ring
  | 2 => dsimp [cross3Int, dot3]; ring

private lemma cross3Int_left_zero {f u : PointP2} (h : cross3Int f u = 0) (i : Fin 3) :
    normSq3 f * u i = dot3 f u * f i := by
  have hb := baccab3 f f u i
  rw [h, cross3Int_zero_right, Pi.zero_apply] at hb
  dsimp [normSq3] at hb ⊢
  linarith

private lemma cross3Int_both_zero_contradiction {f x₀ x₁ : PointP2}
    (hf : f ≠ 0) (h0 : cross3Int f x₀ = 0) (h1 : cross3Int f x₁ = 0) :
    cross3Int x₀ x₁ = 0 := by
  have hNf : 1 ≤ normSq3 f := (normSq3_pos_iff f).mpr hf
  have hNf2 : (normSq3 f) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hu := cross3Int_left_zero h0
  have hv := cross3Int_left_zero h1
  ext j
  change cross3Int x₀ x₁ j = 0
  apply mul_left_cancel₀ hNf2
  rw [mul_zero]
  match j with
  | 0 =>
    dsimp [cross3Int]
    linear_combination (normSq3 f * x₁ 2) * hu 1 + (dot3 f x₀ * f 1) * hv 2 -
      (normSq3 f * x₁ 1) * hu 2 - (dot3 f x₀ * f 2) * hv 1
  | 1 =>
    dsimp [cross3Int]
    linear_combination (normSq3 f * x₁ 0) * hu 2 + (dot3 f x₀ * f 2) * hv 0 -
      (normSq3 f * x₁ 2) * hu 0 - (dot3 f x₀ * f 0) * hv 2
  | 2 =>
    dsimp [cross3Int]
    linear_combination (normSq3 f * x₁ 1) * hu 0 + (dot3 f x₀ * f 0) * hv 1 -
      (normSq3 f * x₁ 0) * hu 1 - (dot3 f x₀ * f 1) * hv 0

private lemma normSq3_le_of_smallP2 {B : ℕ} {x : PointP2} (hx : SmallP2 B x) :
    normSq3 x ≤ 3 * (B : ℤ) ^ 2 := by
  have hsq (i : Fin 3) : (x i) ^ 2 ≤ (B : ℤ) ^ 2 := by
    have h1 : (x i).natAbs ≤ B := hx i
    have h2 : ((x i).natAbs : ℤ) ^ 2 ≤ (B : ℤ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Int.ofNat_le.mpr h1) 2
    simpa [Int.natAbs_sq] using h2
  have heq : normSq3 x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    dsimp [normSq3, dot3]; ring
  linarith [hsq 0, hsq 1, hsq 2]

private lemma natAbs_le_of_sq_le {z : ℤ} {M : ℕ} (h : z ^ 2 ≤ (M : ℤ) ^ 2) :
    z.natAbs ≤ M := by
  have h1 : (z.natAbs : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by simpa [Int.natAbs_sq] using h
  have h2 : z.natAbs ^ 2 ≤ M ^ 2 := by exact_mod_cast h1
  nlinarith only [h2]

private lemma smallP2_of_normSq3_le {M : ℕ} {x : PointP2} (hx : normSq3 x ≤ (M : ℤ) ^ 2) :
    SmallP2 M x := by
  intro i
  have heq : normSq3 x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    dsimp [normSq3, dot3]; ring
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  refine natAbs_le_of_sq_le ?_
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private lemma int_round_rem (A D : ℤ) (hD : 0 < D) :
    ∃ q : ℤ, (2 * (A - q * D)) ^ 2 ≤ D ^ 2 := by
  let q : ℤ := (2 * A + D) / (2 * D)
  let rem : ℤ := (2 * A + D) % (2 * D)
  have h2D : 0 < 2 * D := by omega
  have hdiv : (2 * D) * q + rem = 2 * A + D := Int.mul_ediv_add_emod (2 * A + D) (2 * D)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ h2D.ne'
  have hrem1 : rem < 2 * D := Int.emod_lt_of_pos _ h2D
  refine ⟨q, ?_⟩
  have hrel : 2 * (A - q * D) = rem - D := by linarith
  rw [hrel]
  nlinarith only [hrem0, hrem1]

private lemma gauss_rem_contradiction_B {D N₁ N₂ M W rA rB : ℤ}
    (hD : 1 ≤ D) (hN₁ : 1 ≤ N₁) (hN12 : N₁ ≤ N₂)
    (hg1 : 2 * M ≤ N₁) (hg2 : -2 * M ≤ N₁)
    (hrA : (2 * rA) ^ 2 ≤ D ^ 2) (hrB : (2 * rB) ^ 2 ≤ D ^ 2)
    (hW_ge : N₂ ≤ W) (hW_eq : D ^ 2 * W = rA ^ 2 * N₁ + 2 * rA * rB * M + rB ^ 2 * N₂) :
    False := by
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN12
  have hD2_pos : 0 < D ^ 2 := by positivity
  have hab1 : 4 * rA * rB ≤ D ^ 2 := by
    have : 0 ≤ (2 * rA - 2 * rB) ^ 2 := sq_nonneg _
    linarith only [this, hrA, hrB]
  have hab2 : -4 * rA * rB ≤ D ^ 2 := by
    have : 0 ≤ (2 * rA + 2 * rB) ^ 2 := sq_nonneg _
    linarith only [this, hrA, hrB]
  have hcross : 8 * rA * rB * M ≤ D ^ 2 * N₁ := by
    by_cases hM : 0 ≤ M
    · have h1 : (4 * rA * rB) * (2 * M) ≤ D ^ 2 * (2 * M) :=
        mul_le_mul_of_nonneg_right hab1 (by omega)
      have h2 : D ^ 2 * (2 * M) ≤ D ^ 2 * N₁ :=
        mul_le_mul_of_nonneg_left hg1 hD2_pos.le
      linarith only [h1, h2]
    · have h1 : (-4 * rA * rB) * (-2 * M) ≤ D ^ 2 * (-2 * M) :=
        mul_le_mul_of_nonneg_right hab2 (by omega)
      have h2 : D ^ 2 * (-2 * M) ≤ D ^ 2 * N₁ :=
        mul_le_mul_of_nonneg_left hg2 hD2_pos.le
      linarith only [h1, h2]
  have hA_le : 4 * rA ^ 2 * N₁ ≤ D ^ 2 * N₁ := by
    have h4 : 4 * rA ^ 2 ≤ D ^ 2 := by linarith only [hrA, show (2 * rA) ^ 2 = 4 * rA ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h4 (by omega)
  have hB_le : 4 * rB ^ 2 * N₂ ≤ D ^ 2 * N₂ := by
    have h4 : 4 * rB ^ 2 ≤ D ^ 2 := by linarith only [hrB, show (2 * rB) ^ 2 = 4 * rB ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h4 (by omega)
  have hDN12 : D ^ 2 * N₁ ≤ D ^ 2 * N₂ := mul_le_mul_of_nonneg_left hN12 hD2_pos.le
  have hW_lo : D ^ 2 * N₂ ≤ D ^ 2 * W := mul_le_mul_of_nonneg_left hW_ge hD2_pos.le
  have hDN2_pos : 0 < D ^ 2 * N₂ := mul_pos hD2_pos (by omega)
  linarith only [hW_eq, hcross, hA_le, hB_le, hDN12, hW_lo, hDN2_pos]

private lemma gauss_rem_contradiction_A {D N₁ W rA : ℤ}
    (hD : 1 ≤ D) (hN₁ : 1 ≤ N₁) (hrA : (2 * rA) ^ 2 ≤ D ^ 2)
    (hW_ge : N₁ ≤ W) (hW_eq : D ^ 2 * W = rA ^ 2 * N₁) :
    False := by
  have hD2_pos : 0 < D ^ 2 := by positivity
  have h4 : 4 * rA ^ 2 ≤ D ^ 2 := by linarith only [hrA, show (2 * rA) ^ 2 = 4 * rA ^ 2 by ring]
  have hA_le : 4 * rA ^ 2 * N₁ ≤ D ^ 2 * N₁ := mul_le_mul_of_nonneg_right h4 (by omega)
  have hW_lo : D ^ 2 * N₁ ≤ D ^ 2 * W := mul_le_mul_of_nonneg_left hW_ge hD2_pos.le
  have hDN1_pos : 0 < D ^ 2 * N₁ := mul_pos hD2_pos (by omega)
  linarith only [hW_eq, hA_le, hW_lo, hDN1_pos]

private lemma gauss_coord_sq_bound {N₁ N₂ M X u v : ℤ} {B : ℕ}
    (hN₁ : 1 ≤ N₁) (hN12 : N₁ ≤ N₂) (hg1 : 2 * M ≤ N₁) (hg2 : -2 * M ≤ N₁)
    (hX_le : X ≤ 3 * (B : ℤ) ^ 2)
    (hX_eq : X = u ^ 2 * N₁ + 2 * u * v * M + v ^ 2 * N₂) :
    u ^ 2 ≤ (2 * (B : ℤ)) ^ 2 ∧ v ^ 2 ≤ (2 * (B : ℤ)) ^ 2 := by
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN12
  have h4M2 : 4 * M ^ 2 ≤ N₁ * N₂ := by
    have hM2 : (2 * M) ^ 2 ≤ N₁ ^ 2 := by
      by_cases hM : 0 ≤ M
      · nlinarith only [hM, hg1]
      · nlinarith only [hM, hg2]
    have hN1_sq : N₁ ^ 2 ≤ N₁ * N₂ := by
      simpa [sq] using mul_le_mul_of_nonneg_left hN12 (by omega : 0 ≤ N₁)
    linarith only [hM2, hN1_sq, show (2 * M) ^ 2 = 4 * M ^ 2 by ring]
  have hv : v ^ 2 ≤ (2 * (B : ℤ)) ^ 2 := by
    have hcomp : 4 * N₁ * X =
        (2 * N₁ * u + 2 * M * v) ^ 2 + (4 * N₁ * N₂ - 4 * M ^ 2) * v ^ 2 := by
      rw [hX_eq]; ring
    have hsq1 : 0 ≤ (2 * N₁ * u + 2 * M * v) ^ 2 := sq_nonneg _
    have hdiff : 3 * N₁ * N₂ ≤ 4 * N₁ * N₂ - 4 * M ^ 2 := by linarith only [h4M2]
    have hv_nn : 0 ≤ v ^ 2 := sq_nonneg v
    have h1 : (3 * N₁ * N₂) * v ^ 2 ≤ (4 * N₁ * N₂ - 4 * M ^ 2) * v ^ 2 :=
      mul_le_mul_of_nonneg_right hdiff hv_nn
    have h2 : 4 * N₁ * X ≤ 4 * N₁ * (3 * (B : ℤ) ^ 2) :=
      mul_le_mul_of_nonneg_left hX_le (by omega)
    have h3 : (3 * N₁) * (N₂ * v ^ 2) ≤ (3 * N₁) * (4 * (B : ℤ) ^ 2) := by
      linarith only [hcomp, hsq1, h1, h2]
    have h4 : N₂ * v ^ 2 ≤ 4 * (B : ℤ) ^ 2 :=
      le_of_mul_le_mul_left h3 (by omega)
    have h5 : 1 * v ^ 2 ≤ N₂ * v ^ 2 := mul_le_mul_of_nonneg_right hN₂ hv_nn
    linarith only [h4, h5, show (2 * (B : ℤ)) ^ 2 = 4 * (B : ℤ) ^ 2 by ring]
  have hu : u ^ 2 ≤ (2 * (B : ℤ)) ^ 2 := by
    have hcomp : 4 * N₂ * X =
        (2 * N₂ * v + 2 * M * u) ^ 2 + (4 * N₁ * N₂ - 4 * M ^ 2) * u ^ 2 := by
      rw [hX_eq]; ring
    have hsq1 : 0 ≤ (2 * N₂ * v + 2 * M * u) ^ 2 := sq_nonneg _
    have hdiff : 3 * N₁ * N₂ ≤ 4 * N₁ * N₂ - 4 * M ^ 2 := by linarith only [h4M2]
    have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
    have h1 : (3 * N₁ * N₂) * u ^ 2 ≤ (4 * N₁ * N₂ - 4 * M ^ 2) * u ^ 2 :=
      mul_le_mul_of_nonneg_right hdiff hu_nn
    have h2 : 4 * N₂ * X ≤ 4 * N₂ * (3 * (B : ℤ) ^ 2) :=
      mul_le_mul_of_nonneg_left hX_le (by omega)
    have h3 : (3 * N₂) * (N₁ * u ^ 2) ≤ (3 * N₂) * (4 * (B : ℤ) ^ 2) := by
      linarith only [hcomp, hsq1, h1, h2]
    have h4 : N₁ * u ^ 2 ≤ 4 * (B : ℤ) ^ 2 :=
      le_of_mul_le_mul_left h3 (by omega)
    have h5 : 1 * u ^ 2 ≤ N₁ * u ^ 2 := mul_le_mul_of_nonneg_right hN₁ hu_nn
    linarith only [h4, h5, show (2 * (B : ℤ)) ^ 2 = 4 * (B : ℤ) ^ 2 by ring]
  exact ⟨hu, hv⟩

/-- Given a nonzero dual vector `a ∈ ℤ³ \ {0}` and two non-proportional bounded points
`x₀, x₁ ∈ Λ_a ∩ [-B, B]³`, 2D Lagrange–Gauss reduction followed by a bounded shear
`e₁' = e₁ + s₀ e₂` (`s₀ ∈ {0, 1, 2, 3}`) produces a `ℤ`-basis `(e₁', e₂')` of `Λ_a` with
`eval e₁' F ≠ 0`, `SmallP2 (8 * B) e₁'`, `SmallP2 (2 * B) e₂'`, and integral coordinates
`|u| ≤ 2 B`, `|v| ≤ 8 B` for every `x ∈ Λ_a ∩ [-B, B]³`. -/
lemma exists_shifted_line_basis {F : CubicForm} (h : F.IsHomogeneous 3) (hs : SmoothCubic F)
    {B : ℕ} {a x₀ x₁ : PointP2} (ha : a ≠ 0)
    (hx₀_sm : SmallP2 B x₀) (hx₁_sm : SmallP2 B x₁)
    (hx₀_a : ∑ i : Fin 3, a i * x₀ i = 0) (hx₁_a : ∑ i : Fin 3, a i * x₁ i = 0)
    (hcr01 : cross3Int x₀ x₁ ≠ 0) :
    ∃ e₁ e₂ : PointP2,
      (∑ i : Fin 3, a i * e₁ i = 0) ∧
      (∑ i : Fin 3, a i * e₂ i = 0) ∧
      cross3Int e₁ e₂ ≠ 0 ∧
      eval e₁ F ≠ 0 ∧
      SmallP2 (8 * B) e₁ ∧
      SmallP2 (2 * B) e₂ ∧
      (∀ u₁ v₁ u₂ v₂ : ℤ,
        (fun i => u₁ * e₁ i + v₁ * e₂ i) = (fun i => u₂ * e₁ i + v₂ * e₂ i) →
          u₁ = u₂ ∧ v₁ = v₂) ∧
      ∀ x : PointP2, (∑ i : Fin 3, a i * x i = 0) → SmallP2 B x →
        ∃ u v : ℤ, x = (fun i => u * e₁ i + v * e₂ i) ∧
          u.natAbs ≤ 2 * B ∧ v.natAbs ≤ 8 * B := by
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; subst h0; exact hcr01 (cross3Int_zero_left x₁)
  let P₁ (n : ℕ) : Prop :=
    ∃ w : PointP2, (∑ i : Fin 3, a i * w i = 0) ∧ w ≠ 0 ∧ (normSq3 w).toNat = n
  have hP₁_ex : ∃ n : ℕ, P₁ n := ⟨(normSq3 x₀).toNat, x₀, hx₀_a, hx₀_ne, rfl⟩
  let n₁ : ℕ := Nat.find hP₁_ex
  obtain ⟨f₁, hf₁_a, hf₁_ne, hf₁_n⟩ := Nat.find_spec hP₁_ex
  have hf₁_min : ∀ w : PointP2, (∑ i : Fin 3, a i * w i = 0) → w ≠ 0 →
      normSq3 f₁ ≤ normSq3 w := by
    intro w hw_a hw_ne
    have hle_nat : n₁ ≤ (normSq3 w).toNat := Nat.find_min' hP₁_ex ⟨w, hw_a, hw_ne, rfl⟩
    have h1 : ((normSq3 f₁).toNat : ℤ) ≤ ((normSq3 w).toNat : ℤ) := by
      rw [hf₁_n]; exact_mod_cast hle_nat
    rwa [Int.toNat_of_nonneg (normSq3_nonneg _), Int.toNat_of_nonneg (normSq3_nonneg _)] at h1
  have hN₁_pos : 1 ≤ normSq3 f₁ := (normSq3_pos_iff f₁).mpr hf₁_ne
  have hN₁_le : normSq3 f₁ ≤ 3 * (B : ℤ) ^ 2 :=
    (hf₁_min x₀ hx₀_a hx₀_ne).trans (normSq3_le_of_smallP2 hx₀_sm)
  have hex_w₂ : ∃ w₂ : PointP2, (∑ i : Fin 3, a i * w₂ i = 0) ∧
      cross3Int f₁ w₂ ≠ 0 ∧ normSq3 w₂ ≤ 3 * (B : ℤ) ^ 2 := by
    by_cases h0 : cross3Int f₁ x₀ ≠ 0
    · exact ⟨x₀, hx₀_a, h0, normSq3_le_of_smallP2 hx₀_sm⟩
    · push Not at h0
      refine ⟨x₁, hx₁_a, ?_, normSq3_le_of_smallP2 hx₁_sm⟩
      intro h1
      exact hcr01 (cross3Int_both_zero_contradiction hf₁_ne h0 h1)
  obtain ⟨w₂, hw₂_a, hw₂_cr, hw₂_le⟩ := hex_w₂
  let P₂ (n : ℕ) : Prop :=
    ∃ w : PointP2, (∑ i : Fin 3, a i * w i = 0) ∧ cross3Int f₁ w ≠ 0 ∧ (normSq3 w).toNat = n
  have hP₂_ex : ∃ n : ℕ, P₂ n := ⟨(normSq3 w₂).toNat, w₂, hw₂_a, hw₂_cr, rfl⟩
  let n₂ : ℕ := Nat.find hP₂_ex
  obtain ⟨f₂, hf₂_a, hf₂_cr, hf₂_n⟩ := Nat.find_spec hP₂_ex
  have hf₂_min : ∀ w : PointP2, (∑ i : Fin 3, a i * w i = 0) → cross3Int f₁ w ≠ 0 →
      normSq3 f₂ ≤ normSq3 w := by
    intro w hw_a hw_cr
    have hle_nat : n₂ ≤ (normSq3 w).toNat := Nat.find_min' hP₂_ex ⟨w, hw_a, hw_cr, rfl⟩
    have h1 : ((normSq3 f₂).toNat : ℤ) ≤ ((normSq3 w).toNat : ℤ) := by
      rw [hf₂_n]; exact_mod_cast hle_nat
    rwa [Int.toNat_of_nonneg (normSq3_nonneg _), Int.toNat_of_nonneg (normSq3_nonneg _)] at h1
  have hf₂_ne : f₂ ≠ 0 := by
    intro h0; subst h0; exact hf₂_cr (cross3Int_zero_right f₁)
  have hN₁_le_N₂ : normSq3 f₁ ≤ normSq3 f₂ := hf₁_min f₂ hf₂_a hf₂_ne
  have hN₂_le : normSq3 f₂ ≤ 3 * (B : ℤ) ^ 2 := (hf₂_min w₂ hw₂_a hw₂_cr).trans hw₂_le
  have hgauss_pos : 2 * dot3 f₁ f₂ ≤ normSq3 f₁ := by
    let w : PointP2 := fun i => f₂ i - f₁ i
    have hw_a : ∑ i : Fin 3, a i * w i = 0 := by
      have : ∑ i : Fin 3, a i * w i = (∑ i : Fin 3, a i * f₂ i) - (∑ i : Fin 3, a i * f₁ i) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by dsimp [w]; ring
      rw [this, hf₂_a, hf₁_a, sub_self]
    have hw_cr : cross3Int f₁ w = cross3Int f₁ f₂ := by
      ext i; match i with | 0 => dsimp [cross3Int, w]; ring
                          | 1 => dsimp [cross3Int, w]; ring
                          | 2 => dsimp [cross3Int, w]; ring
    have hmin := hf₂_min w hw_a (hw_cr.symm ▸ hf₂_cr)
    have hexp : normSq3 w = normSq3 f₂ - 2 * dot3 f₁ f₂ + normSq3 f₁ := by
      dsimp [normSq3, dot3, w]; ring
    linarith only [hmin, hexp]
  have hgauss_neg : -2 * dot3 f₁ f₂ ≤ normSq3 f₁ := by
    let w : PointP2 := fun i => f₂ i + f₁ i
    have hw_a : ∑ i : Fin 3, a i * w i = 0 := by
      have : ∑ i : Fin 3, a i * w i = (∑ i : Fin 3, a i * f₂ i) + (∑ i : Fin 3, a i * f₁ i) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by dsimp [w]; ring
      rw [this, hf₂_a, hf₁_a, add_zero]
    have hw_cr : cross3Int f₁ w = cross3Int f₁ f₂ := by
      ext i; match i with | 0 => dsimp [cross3Int, w]; ring
                          | 1 => dsimp [cross3Int, w]; ring
                          | 2 => dsimp [cross3Int, w]; ring
    have hmin := hf₂_min w hw_a (hw_cr.symm ▸ hf₂_cr)
    have hexp : normSq3 w = normSq3 f₂ + 2 * dot3 f₁ f₂ + normSq3 f₁ := by
      dsimp [normSq3, dot3, w]; ring
    linarith only [hmin, hexp]
  let N₁ : ℤ := normSq3 f₁
  let N₂ : ℤ := normSq3 f₂
  let M : ℤ := dot3 f₁ f₂
  let D : ℤ := N₁ * N₂ - M ^ 2
  have hD_eq : D = normSq3 (cross3Int f₁ f₂) := lagrange_identity3 f₁ f₂
  have hD_pos : 1 ≤ D := by rw [hD_eq]; exact (normSq3_pos_iff _).mpr hf₂_cr
  have hspan_f : ∀ x : PointP2, (∑ i : Fin 3, a i * x i = 0) → SmallP2 B x →
      ∃ u v : ℤ, x = (fun i => u * f₁ i + v * f₂ i) ∧
        u.natAbs ≤ 2 * B ∧ v.natAbs ≤ 2 * B := by
    intro x hx_a hx_sm
    let A : ℤ := N₂ * dot3 x f₁ - M * dot3 x f₂
    let B' : ℤ := N₁ * dot3 x f₂ - M * dot3 x f₁
    let r : PointP2 := fun i => D * x i - A * f₁ i - B' * f₂ i
    have hr_f₁ : dot3 f₁ r = 0 := by dsimp [r, A, B', D, N₁, N₂, M, normSq3, dot3]; ring
    have hr_f₂ : dot3 f₂ r = 0 := by dsimp [r, A, B', D, N₁, N₂, M, normSq3, dot3]; ring
    have ha_f₁ : dot3 a f₁ = 0 := by rw [dot3_eq_sum]; exact hf₁_a
    have ha_f₂ : dot3 a f₂ = 0 := by rw [dot3_eq_sum]; exact hf₂_a
    have hr_a : dot3 a r = 0 := by
      have ha_x : dot3 a x = 0 := by rw [dot3_eq_sum]; exact hx_a
      have hexp : dot3 a r = D * dot3 a x - A * dot3 a f₁ - B' * dot3 a f₂ := by
        dsimp [r, dot3]; ring
      rw [hexp, ha_x, ha_f₁, ha_f₂]; ring
    let c : PointP2 := cross3Int f₁ f₂
    have ha_c_cr : cross3Int a c = 0 := by
      ext i
      change cross3Int a (cross3Int f₁ f₂) i = 0
      rw [baccab3 a f₁ f₂ i, ha_f₁, ha_f₂]
      ring
    have hac_ne : dot3 a c ≠ 0 := by
      have hlag := lagrange_identity3 a c
      rw [ha_c_cr, show normSq3 (0 : PointP2) = 0 from rfl] at hlag
      have ha_pos : 1 ≤ normSq3 a := (normSq3_pos_iff a).mpr ha
      have hc_pos : 1 ≤ normSq3 c := by rw [← hD_eq]; exact hD_pos
      intro hac0
      rw [hac0] at hlag
      have hprod_pos : 0 < normSq3 a * normSq3 c := mul_pos (by omega) (by omega)
      linarith only [hlag, hprod_pos]
    have hc_r_cr : cross3Int c r = 0 := by
      ext i
      have hb : cross3Int c r i = dot3 f₁ r * f₂ i - dot3 f₂ r * f₁ i := by
        match i with
        | 0 => dsimp [c, cross3Int, dot3]; ring
        | 1 => dsimp [c, cross3Int, dot3]; ring
        | 2 => dsimp [c, cross3Int, dot3]; ring
      change cross3Int c r i = 0
      rw [hb, hr_f₁, hr_f₂]
      ring
    have hDx (i : Fin 3) : D * x i = A * f₁ i + B' * f₂ i := by
      have hbac := baccab3 a c r i
      rw [hc_r_cr, cross3Int_zero_right, Pi.zero_apply, hr_a, zero_mul, zero_sub] at hbac
      have hprod0 : dot3 a c * r i = 0 := neg_eq_zero.mp hbac.symm
      have hri : r i = 0 := (mul_eq_zero.mp hprod0).resolve_left hac_ne
      dsimp [r] at hri
      linarith only [hri]
    obtain ⟨u, hu_rem⟩ := int_round_rem A D (by omega)
    obtain ⟨v, hv_rem⟩ := int_round_rem B' D (by omega)
    let rA : ℤ := A - u * D
    let rB : ℤ := B' - v * D
    let w : PointP2 := fun i => x i - u * f₁ i - v * f₂ i
    have hw_a : ∑ i : Fin 3, a i * w i = 0 := by
      have : ∑ i : Fin 3, a i * w i =
          (∑ i : Fin 3, a i * x i) - u * (∑ i : Fin 3, a i * f₁ i) -
            v * (∑ i : Fin 3, a i * f₂ i) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by dsimp [w]; ring
      rw [this, hx_a, hf₁_a, hf₂_a]; ring
    have hDw (i : Fin 3) : D * w i = rA * f₁ i + rB * f₂ i := by
      dsimp [w, rA, rB]
      linear_combination hDx i
    have hDw_norm : D ^ 2 * normSq3 w = rA ^ 2 * N₁ + 2 * rA * rB * M + rB ^ 2 * N₂ := by
      have h1 : D ^ 2 * normSq3 w = normSq3 (fun i => D * w i) := by
        dsimp [normSq3, dot3]; ring
      have h2 : (fun i => D * w i) = (fun i => rA * f₁ i + rB * f₂ i) := funext hDw
      rw [h1, h2]
      dsimp [normSq3, dot3, N₁, N₂, M]
      ring
    have hrB0 : rB = 0 := by
      by_contra hrB_ne
      have hw_cr : cross3Int f₁ w ≠ 0 := by
        intro hcr0
        apply hf₂_cr
        ext j
        change cross3Int f₁ f₂ j = 0
        have hcj : D * cross3Int f₁ w j = rB * cross3Int f₁ f₂ j := by
          have h0 := hDw 0; have h1 := hDw 1; have h2 := hDw 2
          match j with
          | 0 => dsimp [cross3Int]; linear_combination f₁ 1 * h2 - f₁ 2 * h1
          | 1 => dsimp [cross3Int]; linear_combination f₁ 2 * h0 - f₁ 0 * h2
          | 2 => dsimp [cross3Int]; linear_combination f₁ 0 * h1 - f₁ 1 * h0
        rw [congrFun hcr0 j, Pi.zero_apply, mul_zero] at hcj
        exact (mul_eq_zero.mp hcj.symm).resolve_left hrB_ne
      exact gauss_rem_contradiction_B hD_pos hN₁_pos hN₁_le_N₂ hgauss_pos hgauss_neg
        hu_rem hv_rem (hf₂_min w hw_a hw_cr) hDw_norm
    have hrA0 : rA = 0 := by
      by_contra hrA_ne
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hf₁_ne
        ext i
        change f₁ i = 0
        have hi := hDw i
        rw [congrFun hw0 i, Pi.zero_apply, mul_zero, hrB0, zero_mul, add_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hrA_ne
      have hDw_norm' : D ^ 2 * normSq3 w = rA ^ 2 * N₁ := by
        rw [hDw_norm, hrB0]; ring
      exact gauss_rem_contradiction_A hD_pos hN₁_pos hu_rem (hf₁_min w hw_a hw_ne) hDw_norm'
    have hx_eq : x = fun i => u * f₁ i + v * f₂ i := by
      ext i
      have hi := hDw i
      rw [hrA0, hrB0, zero_mul, zero_mul, add_zero] at hi
      have hwi : w i = 0 := (mul_eq_zero.mp hi).resolve_left (by omega)
      dsimp [w] at hwi
      linarith only [hwi]
    have hx_norm_eq : normSq3 x = u ^ 2 * N₁ + 2 * u * v * M + v ^ 2 * N₂ := by
      conv_lhs => rw [hx_eq]
      dsimp [normSq3, dot3, N₁, N₂, M]; ring
    obtain ⟨hu_sq, hv_sq⟩ := gauss_coord_sq_bound hN₁_pos hN₁_le_N₂ hgauss_pos hgauss_neg
      (normSq3_le_of_smallP2 hx_sm) hx_norm_eq
    have hu_abs : u.natAbs ≤ 2 * B :=
      natAbs_le_of_sq_le (by simpa using hu_sq)
    have hv_abs : v.natAbs ≤ 2 * B :=
      natAbs_le_of_sq_le (by simpa using hv_sq)
    exact ⟨u, v, hx_eq, hu_abs, hv_abs⟩
  have hex_s₀ : ∃ s₀ : ℕ, s₀ ≤ 3 ∧ eval (fun i => f₁ i + (s₀ : ℤ) * f₂ i) F ≠ 0 := by
    by_contra! hall0
    let u4 : Vec ℚ := ![f₁ 0, f₁ 1, 0, f₁ 2]
    let v4 : Vec ℚ := ![f₂ 0, f₂ 1, 0, f₂ 2]
    let P : Polynomial ℚ := restrictLine u4 v4 (liftCubic F)
    have hP_eval (t : ℚ) : P.eval t = cValue F (fun i => (f₁ i : ℚ) + t * (f₂ i : ℚ)) := by
      dsimp [P]
      rw [line_value, value_liftCubic]
      congr 1; ext i; fin_cases i <;> simp [along, u4, v4, baseIdx]
    have hP_ne : P ≠ 0 := by
      have hcr_ex : ∃ i₀ j₀ : Fin 3,
          (f₁ i₀ : ℚ) * (f₂ j₀ : ℚ) - (f₁ j₀ : ℚ) * (f₂ i₀ : ℚ) ≠ 0 := by
        by_contra! hcr_all
        apply hf₂_cr
        ext k
        change cross3Int f₁ f₂ k = 0
        match k with
        | 0 => exact_mod_cast hcr_all 1 2
        | 1 => exact_mod_cast hcr_all 2 0
        | 2 => exact_mod_cast hcr_all 0 1
      obtain ⟨i₀, j₀, hδ⟩ := hcr_ex
      obtain ⟨t, ht⟩ := smoothCubic_binary_ne_zero h hs
        (e₁ := fun i => (f₁ i : ℚ)) (e₂ := fun i => (f₂ i : ℚ)) hδ
      intro hPz
      apply ht
      rw [← hP_eval, hPz, Polynomial.eval_zero]
    have hH3 : (liftCubic F).IsHomogeneous 3 := h.rename_isHomogeneous
    have hP_deg : P.natDegree ≤ 3 :=
      (line_degree (liftCubic F) u4 v4).trans hH3.totalDegree_le
    let rts : Finset ℚ := (range 4).image (fun s : ℕ => (s : ℚ))
    have hrts_card : #rts = 4 := by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
    have hrts_le : #rts ≤ 3 := by
      refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hP_deg
      obtain ⟨s, hs_mem, rfl⟩ := mem_image.mp (show τ ∈ rts from hτ)
      have hs_le : s ≤ 3 := by have := mem_range.mp hs_mem; omega
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval]
      have hcast : cValue F (fun i => (f₁ i : ℚ) + (s : ℚ) * (f₂ i : ℚ)) =
          ((eval (fun i => f₁ i + (s : ℤ) * f₂ i) F : ℤ) : ℚ) := by
        unfold cValue
        have hm := (map_eval (Int.castRingHom ℚ) (fun i => f₁ i + (s : ℤ) * f₂ i) F).symm
        refine Eq.trans ?_ hm
        exact congrArg (fun u => eval u _) (funext fun i => by simp)
      rw [hcast, hall0 s hs_le, Int.cast_zero]
    omega
  obtain ⟨s₀, hs₀_le, hs₀_ne⟩ := hex_s₀
  let e₁ : PointP2 := fun i => f₁ i + (s₀ : ℤ) * f₂ i
  let e₂ : PointP2 := f₂
  have h3B_le_4B : 3 * (B : ℤ) ^ 2 ≤ ((2 * B : ℕ) : ℤ) ^ 2 := by
    push_cast
    have : 0 ≤ (B : ℤ) ^ 2 := sq_nonneg _
    linarith only [this, show (2 * (B : ℤ)) ^ 2 = 4 * (B : ℤ) ^ 2 by ring]
  have hf₁_sm : SmallP2 (2 * B) f₁ := smallP2_of_normSq3_le (hN₁_le.trans h3B_le_4B)
  have hf₂_sm : SmallP2 (2 * B) f₂ := smallP2_of_normSq3_le (hN₂_le.trans h3B_le_4B)
  have he₁_sm : SmallP2 (8 * B) e₁ := by
    intro i
    dsimp [e₁]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := hf₁_sm i
    have h2 := hf₂_sm i
    calc (f₁ i).natAbs + s₀ * (f₂ i).natAbs
        ≤ 2 * B + 3 * (2 * B) := Nat.add_le_add h1 (Nat.mul_le_mul hs₀_le h2)
      _ = 8 * B := by ring
  have he₁_a : ∑ i : Fin 3, a i * e₁ i = 0 := by
    have : ∑ i : Fin 3, a i * e₁ i =
        (∑ i : Fin 3, a i * f₁ i) + (s₀ : ℤ) * (∑ i : Fin 3, a i * f₂ i) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by dsimp [e₁]; ring
    rw [this, hf₁_a, hf₂_a]; ring
  have hcr_e : cross3Int e₁ e₂ = cross3Int f₁ f₂ := by
    ext i
    match i with
    | 0 => dsimp [e₁, e₂, cross3Int]; ring
    | 1 => dsimp [e₁, e₂, cross3Int]; ring
    | 2 => dsimp [e₁, e₂, cross3Int]; ring
  refine ⟨e₁, e₂, he₁_a, hf₂_a, hcr_e.symm ▸ hf₂_cr, hs₀_ne, he₁_sm, hf₂_sm, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ heq
    have hdiff (i : Fin 3) : (u₁ - u₂) * e₁ i + (v₁ - v₂) * e₂ i = 0 := by
      have hi : u₁ * e₁ i + v₁ * e₂ i = u₂ * e₁ i + v₂ * e₂ i := congrFun heq i
      linarith only [hi]
    have hv_eq : v₁ = v₂ := by
      by_contra hv_ne
      apply hcr_e.symm ▸ hf₂_cr
      ext j
      change cross3Int e₁ e₂ j = 0
      have h0 := hdiff 0; have h1 := hdiff 1; have h2 := hdiff 2
      have hcj : (v₁ - v₂) * cross3Int e₁ e₂ j = 0 := by
        match j with
        | 0 => dsimp [cross3Int]; linear_combination e₁ 1 * h2 - e₁ 2 * h1
        | 1 => dsimp [cross3Int]; linear_combination e₁ 2 * h0 - e₁ 0 * h2
        | 2 => dsimp [cross3Int]; linear_combination e₁ 0 * h1 - e₁ 1 * h0
      exact (mul_eq_zero.mp hcj).resolve_left (sub_ne_zero.mpr hv_ne)
    subst hv_eq
    have hu_eq : u₁ = u₂ := by
      by_contra hu_ne
      have he₁_ne : e₁ ≠ 0 := by
        intro h0; rw [h0, cross3Int_zero_left] at hcr_e; exact hf₂_cr hcr_e.symm
      apply he₁_ne
      ext i
      change e₁ i = 0
      have hi := hdiff i
      rw [sub_self, zero_mul, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hu_ne)
    exact ⟨hu_eq, rfl⟩
  · intro x hx_a hx_sm
    obtain ⟨u, v, hx_eq, hu_abs, hv_abs⟩ := hspan_f x hx_a hx_sm
    let v' : ℤ := v - (s₀ : ℤ) * u
    refine ⟨u, v', ?_, hu_abs, ?_⟩
    · ext i
      rw [congrFun hx_eq i]
      dsimp [e₁, e₂, v']
      ring
    · dsimp [v']
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc v.natAbs + s₀ * u.natAbs
          ≤ 2 * B + 3 * (2 * B) := Nat.add_le_add hv_abs (Nat.mul_le_mul hs₀_le hu_abs)
        _ = 8 * B := by ring


/-! ## Section 3: Binary cubic covariants, syzygies, and simple-tangent integer factorization -/

private lemma cValue_intCast (G : CubicForm) (x : PointP2) :
    cValue G (fun i => (x i : ℚ)) = (eval x G : ℚ) := by
  unfold cValue
  have hm := (map_eval (Int.castRingHom ℚ) x G).symm
  refine Eq.trans ?_ hm
  congr 1

def binCubicPoly (F : CubicForm) (e₁ e₂ : PointP2) : Polynomial ℤ :=
  eval₂ Polynomial.C (fun i => Polynomial.C (e₁ i) * Polynomial.X + Polynomial.C (e₂ i)) F

def binCoeff (F : CubicForm) (e₁ e₂ : PointP2) (k : ℕ) : ℤ :=
  (binCubicPoly F e₁ e₂).coeff k

private lemma binCubicPoly_natDegree_le {F : CubicForm} (h : F.IsHomogeneous 3)
    (e₁ e₂ : PointP2) :
    (binCubicPoly F e₁ e₂).natDegree ≤ 3 := by
  let g (i : Fin 3) : Polynomial ℤ := Polynomial.C (e₁ i) * Polynomial.X + Polynomial.C (e₂ i)
  have hg (i : Fin 3) : (g i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  dsimp [binCubicPoly]
  rw [F.as_sum, eval₂_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [eval₂_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le m.support (fun i => g i ^ m i)).trans ?_
  refine le_trans (b := ∑ i ∈ m.support, m i) ?_ ((le_totalDegree hm).trans h.totalDegree_le)
  refine sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hg i)

private lemma binCubicPoly_map_eval (F : CubicForm) (e₁ e₂ : PointP2) (t : ℚ) :
    ((binCubicPoly F e₁ e₂).map (Int.castRingHom ℚ)).eval t =
      cValue F (fun i => t * (e₁ i : ℚ) + (e₂ i : ℚ)) := by
  unfold binCubicPoly cValue
  induction F using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq =>
    rw [eval₂_add, Polynomial.map_add, Polynomial.eval_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [eval₂_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, map_mul, hp,
      eval₂_X, map_X, eval_X]
    simp [mul_comm]

private lemma binCubicPoly_eval_expand {F : CubicForm} (h : F.IsHomogeneous 3)
    (e₁ e₂ : PointP2) (t : ℚ) :
    ((binCubicPoly F e₁ e₂).map (Int.castRingHom ℚ)).eval t =
      (binCoeff F e₁ e₂ 0 : ℚ) + (binCoeff F e₁ e₂ 1 : ℚ) * t +
        (binCoeff F e₁ e₂ 2 : ℚ) * t ^ 2 + (binCoeff F e₁ e₂ 3 : ℚ) * t ^ 3 := by
  set Q := (binCubicPoly F e₁ e₂).map (Int.castRingHom ℚ)
  have hdeg : Q.natDegree < 4 := by
    have hle : Q.natDegree ≤ (binCubicPoly F e₁ e₂).natDegree := Polynomial.natDegree_map_le
    have h3 := binCubicPoly_natDegree_le h e₁ e₂
    omega
  conv_lhs => rw [Polynomial.as_sum_range' Q 4 hdeg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_monomial, Q, Polynomial.coeff_map,
    Int.coe_castRingHom, binCoeff]
  ring

lemma binCubic_cValue_rat {F : CubicForm} (h : F.IsHomogeneous 3)
    (e₁ e₂ : PointP2) (u v : ℚ) :
    cValue F (fun i => u * (e₁ i : ℚ) + v * (e₂ i : ℚ)) =
      (binCoeff F e₁ e₂ 3 : ℚ) * u ^ 3 + (binCoeff F e₁ e₂ 2 : ℚ) * u ^ 2 * v +
        (binCoeff F e₁ e₂ 1 : ℚ) * u * v ^ 2 + (binCoeff F e₁ e₂ 0 : ℚ) * v ^ 3 := by
  have h_vnz : ∀ (u' v' : ℚ), v' ≠ 0 →
      cValue F (fun i => u' * (e₁ i : ℚ) + v' * (e₂ i : ℚ)) =
        (binCoeff F e₁ e₂ 3 : ℚ) * u' ^ 3 + (binCoeff F e₁ e₂ 2 : ℚ) * u' ^ 2 * v' +
          (binCoeff F e₁ e₂ 1 : ℚ) * u' * v' ^ 2 + (binCoeff F e₁ e₂ 0 : ℚ) * v' ^ 3 := by
    intro u' v' hv'
    have hvec : (fun i => u' * (e₁ i : ℚ) + v' * (e₂ i : ℚ)) =
        fun i => v' * ((u' / v') * (e₁ i : ℚ) + (e₂ i : ℚ)) := by
      ext i; field_simp [hv']
    rw [hvec, cValue_scale h, ← binCubicPoly_map_eval, binCubicPoly_eval_expand h]
    field_simp [hv']
    ring
  by_cases hv : v ≠ 0
  · exact h_vnz u v hv
  · push Not at hv; subst hv
    have hc3 : cValue F (fun i => (e₁ i : ℚ)) = (binCoeff F e₁ e₂ 3 : ℚ) := by
      let u4 : Vec ℚ := ![e₁ 0, e₁ 1, 0, e₁ 2]
      let v4 : Vec ℚ := ![e₂ 0, e₂ 1, 0, e₂ 2]
      let R₁ : Polynomial ℚ := restrictLine u4 v4 (liftCubic F)
      let R₂ : Polynomial ℚ :=
        Polynomial.C (binCoeff F e₁ e₂ 3 : ℚ) +
          Polynomial.C (binCoeff F e₁ e₂ 2 : ℚ) * Polynomial.X +
          Polynomial.C (binCoeff F e₁ e₂ 1 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (binCoeff F e₁ e₂ 0 : ℚ) * Polynomial.X ^ 3
      have hR₁_eval (t : ℚ) : R₁.eval t = cValue F (fun i => (e₁ i : ℚ) + t * (e₂ i : ℚ)) := by
        dsimp [R₁]; rw [line_value, value_liftCubic]
        congr 1; ext i; fin_cases i <;> simp [along, u4, v4, baseIdx]
      have hR₁_deg : R₁.natDegree ≤ 3 :=
        (line_degree _ _ _).trans (h.rename_isHomogeneous).totalDegree_le
      have hR₂_deg : R₂.natDegree ≤ 3 := by
        dsimp [R₂]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hdiff_zero : R₁ - R₂ = 0 := by
        by_contra hne
        have hdeg : (R₁ - R₂).natDegree ≤ 3 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hR₁_deg hR₂_deg)
        let pts : Finset ℚ := {1, 2, 3, 4}
        have hcard : #pts = 4 := by decide
        have hle : #pts ≤ 3 := by
          refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hdeg
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero,
            hR₁_eval]
          have hτ_ne : τ ≠ 0 := by
            have hmem : τ ∈ pts := hτ
            simp only [pts, mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl <;> norm_num
          have h1 := h_vnz 1 τ hτ_ne
          simp only [one_mul, one_pow, R₂, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at h1 ⊢
          linarith only [h1]
        omega
      have heq : R₁ = R₂ := sub_eq_zero.mp hdiff_zero
      have he0 := congrArg (Polynomial.eval 0) heq
      rw [hR₁_eval] at he0
      simpa [R₂] using he0
    have hvec : (fun i => u * (e₁ i : ℚ) + 0 * (e₂ i : ℚ)) = fun i => u * (e₁ i : ℚ) := by
      ext i; ring
    rw [hvec, cValue_scale h, hc3]
    ring

lemma binCubic_eval_int {F : CubicForm} (h : F.IsHomogeneous 3)
    (e₁ e₂ : PointP2) (u v : ℤ) :
    eval (fun i => u * e₁ i + v * e₂ i) F =
      binCoeff F e₁ e₂ 3 * u ^ 3 + binCoeff F e₁ e₂ 2 * u ^ 2 * v +
        binCoeff F e₁ e₂ 1 * u * v ^ 2 + binCoeff F e₁ e₂ 0 * v ^ 3 := by
  have hQ := binCubic_cValue_rat h e₁ e₂ (u : ℚ) (v : ℚ)
  have hlhs : cValue F (fun i => (u : ℚ) * (e₁ i : ℚ) + (v : ℚ) * (e₂ i : ℚ)) =
      ((eval (fun i => u * e₁ i + v * e₂ i) F : ℤ) : ℚ) := by
    rw [← cValue_intCast]
    congr 1; ext i; push_cast; rfl
  rw [hlhs] at hQ
  exact_mod_cast hQ

lemma binCoeff_three_eq {F : CubicForm} (h : F.IsHomogeneous 3) (e₁ e₂ : PointP2) :
    binCoeff F e₁ e₂ 3 = eval e₁ F := by
  have h1 := binCubic_eval_int h e₁ e₂ 1 0
  have hvec : (fun i => (1 : ℤ) * e₁ i + 0 * e₂ i) = e₁ := by ext i; ring
  rw [hvec] at h1
  linarith

lemma binCoeff_natAbs_le {F : CubicForm} (h : F.IsHomogeneous 3) {B : ℕ}
    {e₁ e₂ : PointP2} (he₁ : SmallP2 (8 * B) e₁) (he₂ : SmallP2 (2 * B) e₂) (k : Fin 4) :
    (binCoeff F e₁ e₂ k.val).natAbs ≤ 2000 * cubicSumCoeff F * B ^ 3 := by
  have h3_eq := binCoeff_three_eq h e₁ e₂
  have h0_eq : binCoeff F e₁ e₂ 0 = eval e₂ F := by
    have h0 := binCubic_eval_int h e₁ e₂ 0 1
    have hvec : (fun i => (0 : ℤ) * e₁ i + 1 * e₂ i) = e₂ := by ext i; ring
    rw [hvec] at h0; linarith
  have hc3_le : (binCoeff F e₁ e₂ 3).natAbs ≤ 512 * cubicSumCoeff F * B ^ 3 := by
    rw [h3_eq]
    refine (eval_cubic_natAbs_le h he₁).trans ?_
    rw [show cubicSumCoeff F * (8 * B) ^ 3 = 512 * cubicSumCoeff F * B ^ 3 by ring]
  have hc0_le : (binCoeff F e₁ e₂ 0).natAbs ≤ 8 * cubicSumCoeff F * B ^ 3 := by
    rw [h0_eq]
    refine (eval_cubic_natAbs_le h he₂).trans ?_
    rw [show cubicSumCoeff F * (2 * B) ^ 3 = 8 * cubicSumCoeff F * B ^ 3 by ring]
  have hsm_p : SmallP2 (10 * B) (fun i => (1 : ℤ) * e₁ i + 1 * e₂ i) := by
    intro i; dsimp
    rw [one_mul, one_mul]
    refine (Int.natAbs_add_le _ _).trans ?_
    have h1 := he₁ i; have h2 := he₂ i; omega
  have hsm_m : SmallP2 (10 * B) (fun i => (1 : ℤ) * e₁ i + (-1) * e₂ i) := by
    intro i; dsimp
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg]
    refine (Int.natAbs_sub_le _ _).trans ?_
    have h1 := he₁ i; have h2 := he₂ i; omega
  have hp_le : (eval (fun i => (1 : ℤ) * e₁ i + 1 * e₂ i) F).natAbs ≤
      1000 * cubicSumCoeff F * B ^ 3 := by
    refine (eval_cubic_natAbs_le h hsm_p).trans ?_
    rw [show cubicSumCoeff F * (10 * B) ^ 3 = 1000 * cubicSumCoeff F * B ^ 3 by ring]
  have hm_le : (eval (fun i => (1 : ℤ) * e₁ i + (-1) * e₂ i) F).natAbs ≤
      1000 * cubicSumCoeff F * B ^ 3 := by
    refine (eval_cubic_natAbs_le h hsm_m).trans ?_
    rw [show cubicSumCoeff F * (10 * B) ^ 3 = 1000 * cubicSumCoeff F * B ^ 3 by ring]
  have hp_eq := binCubic_eval_int h e₁ e₂ 1 1
  have hm_eq := binCubic_eval_int h e₁ e₂ 1 (-1)
  match k with
  | 0 =>
    exact hc0_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 2000)))
  | 1 =>
    change (binCoeff F e₁ e₂ 1).natAbs ≤ _
    have h2c1 : 2 * binCoeff F e₁ e₂ 1 =
        eval (fun i => (1 : ℤ) * e₁ i + 1 * e₂ i) F +
          eval (fun i => (1 : ℤ) * e₁ i + (-1) * e₂ i) F - 2 * binCoeff F e₁ e₂ 3 := by
      linarith only [hp_eq, hm_eq]
    have h2abs : 2 * (binCoeff F e₁ e₂ 1).natAbs ≤ 3024 * cubicSumCoeff F * B ^ 3 := by
      have h1 : (2 * binCoeff F e₁ e₂ 1).natAbs = 2 * (binCoeff F e₁ e₂ 1).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, h2c1]
      refine (Int.natAbs_sub_le _ _).trans ?_
      refine (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl).trans ?_
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      linarith only [hp_le, hm_le, hc3_le]
    have h4000 : 3024 * cubicSumCoeff F * B ^ 3 ≤ 2 * (2000 * cubicSumCoeff F * B ^ 3) := by
      rw [show 2 * (2000 * cubicSumCoeff F * B ^ 3) = 4000 * cubicSumCoeff F * B ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact le_of_mul_le_mul_left (h2abs.trans h4000) (by decide)
  | 2 =>
    change (binCoeff F e₁ e₂ 2).natAbs ≤ _
    have h2c2 : 2 * binCoeff F e₁ e₂ 2 =
        eval (fun i => (1 : ℤ) * e₁ i + 1 * e₂ i) F -
          eval (fun i => (1 : ℤ) * e₁ i + (-1) * e₂ i) F - 2 * binCoeff F e₁ e₂ 0 := by
      linarith only [hp_eq, hm_eq]
    have h2abs : 2 * (binCoeff F e₁ e₂ 2).natAbs ≤ 2016 * cubicSumCoeff F * B ^ 3 := by
      have h1 : (2 * binCoeff F e₁ e₂ 2).natAbs = 2 * (binCoeff F e₁ e₂ 2).natAbs := by
        rw [Int.natAbs_mul]; rfl
      rw [← h1, h2c2]
      refine (Int.natAbs_sub_le _ _).trans ?_
      refine (Nat.add_le_add (Int.natAbs_sub_le _ _) le_rfl).trans ?_
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      linarith only [hp_le, hm_le, hc0_le]
    have h4000 : 2016 * cubicSumCoeff F * B ^ 3 ≤ 2 * (2000 * cubicSumCoeff F * B ^ 3) := by
      rw [show 2 * (2000 * cubicSumCoeff F * B ^ 3) = 4000 * cubicSumCoeff F * B ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact le_of_mul_le_mul_left (h2abs.trans h4000) (by decide)
  | 3 =>
    exact hc3_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 512 ≤ 2000)))

private lemma isFlexLine_of_cube_on_basis {F : CubicForm} {a e₁ e₂ : PointP2}
    (ha : a ≠ 0) (he₁_a : ∑ i : Fin 3, a i * e₁ i = 0)
    (he₂_a : ∑ i : Fin 3, a i * e₂ i = 0) (hcr : cross3Int e₁ e₂ ≠ 0)
    {c α β : ℚ}
    (hcube : ∀ u v : ℚ, cValue F (fun i => u * (e₁ i : ℚ) + v * (e₂ i : ℚ)) =
      c * (α * u + β * v) ^ 3) :
    IsFlexLine F a := by
  let N₁ : ℚ := (normSq3 e₁ : ℚ)
  let N₂ : ℚ := (normSq3 e₂ : ℚ)
  let M : ℚ := (dot3 e₁ e₂ : ℚ)
  let D : ℚ := (normSq3 (cross3Int e₁ e₂) : ℚ)
  have hD_posZ : 1 ≤ normSq3 (cross3Int e₁ e₂) := (normSq3_pos_iff _).mpr hcr
  have hD_ne : D ≠ 0 := by dsimp [D]; exact_mod_cast (by omega : normSq3 (cross3Int e₁ e₂) ≠ 0)
  have hD_eq : D = N₁ * N₂ - M ^ 2 := by
    dsimp [D, N₁, N₂, M]
    exact_mod_cast (lagrange_identity3 e₁ e₂).symm
  let cr : PointP2 := cross3Int e₁ e₂
  have ha_e₁ : dot3 a e₁ = 0 := by rw [dot3_eq_sum]; exact he₁_a
  have ha_e₂ : dot3 a e₂ = 0 := by rw [dot3_eq_sum]; exact he₂_a
  have ha_cr_zero : cross3Int a cr = 0 := by
    ext i
    change cross3Int a (cross3Int e₁ e₂) i = 0
    rw [baccab3 a e₁ e₂ i, ha_e₁, ha_e₂]; ring
  have hac_neZ : dot3 a cr ≠ 0 := by
    have hlag := lagrange_identity3 a cr
    rw [ha_cr_zero, show normSq3 (0 : PointP2) = 0 from rfl] at hlag
    have ha_pos : 1 ≤ normSq3 a := (normSq3_pos_iff a).mpr ha
    have hcr_pos : 1 ≤ normSq3 cr := hD_posZ
    intro hac0
    rw [hac0] at hlag
    have hp : 0 < normSq3 a * normSq3 cr := mul_pos (by omega) (by omega)
    linarith only [hlag, hp]
  have hac_neQ : (dot3 a cr : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hac_neZ
  let l (i : Fin 3) : ℚ :=
    (α * (N₂ * (e₁ i : ℚ) - M * (e₂ i : ℚ)) + β * (N₁ * (e₂ i : ℚ) - M * (e₁ i : ℚ))) / D
  refine ⟨ha, c, l, fun x hx_a => ?_⟩
  let d₁ : ℚ := x 0 * (e₁ 0 : ℚ) + x 1 * (e₁ 1 : ℚ) + x 2 * (e₁ 2 : ℚ)
  let d₂ : ℚ := x 0 * (e₂ 0 : ℚ) + x 1 * (e₂ 1 : ℚ) + x 2 * (e₂ 2 : ℚ)
  let u : ℚ := (N₂ * d₁ - M * d₂) / D
  let v : ℚ := (N₁ * d₂ - M * d₁) / D
  have hx_eq : x = fun i => u * (e₁ i : ℚ) + v * (e₂ i : ℚ) := by
    let A : ℚ := N₂ * d₁ - M * d₂
    let B' : ℚ := N₁ * d₂ - M * d₁
    let r (i : Fin 3) : ℚ := D * x i - A * (e₁ i : ℚ) - B' * (e₂ i : ℚ)
    have hr_e₁ : (e₁ 0 : ℚ) * r 0 + (e₁ 1 : ℚ) * r 1 + (e₁ 2 : ℚ) * r 2 = 0 := by
      dsimp [r, A, B', d₁, d₂]; rw [hD_eq]; dsimp [N₁, N₂, M, normSq3, dot3]; push_cast; ring
    have hr_e₂ : (e₂ 0 : ℚ) * r 0 + (e₂ 1 : ℚ) * r 1 + (e₂ 2 : ℚ) * r 2 = 0 := by
      dsimp [r, A, B', d₁, d₂]; rw [hD_eq]; dsimp [N₁, N₂, M, normSq3, dot3]; push_cast; ring
    have ha_x : (a 0 : ℚ) * x 0 + (a 1 : ℚ) * x 1 + (a 2 : ℚ) * x 2 = 0 := by
      simpa [Fin.sum_univ_three] using hx_a
    have ha_e₁Q : (a 0 : ℚ) * (e₁ 0 : ℚ) + (a 1 : ℚ) * (e₁ 1 : ℚ) + (a 2 : ℚ) * (e₁ 2 : ℚ) = 0 := by
      exact_mod_cast ha_e₁
    have ha_e₂Q : (a 0 : ℚ) * (e₂ 0 : ℚ) + (a 1 : ℚ) * (e₂ 1 : ℚ) + (a 2 : ℚ) * (e₂ 2 : ℚ) = 0 := by
      exact_mod_cast ha_e₂
    have hr_a : (a 0 : ℚ) * r 0 + (a 1 : ℚ) * r 1 + (a 2 : ℚ) * r 2 = 0 := by
      dsimp [r]
      linear_combination D * ha_x - A * ha_e₁Q - B' * ha_e₂Q
    let cr_r : Fin 3 → ℚ :=
      ![(cr 1 : ℚ) * r 2 - (cr 2 : ℚ) * r 1,
        (cr 2 : ℚ) * r 0 - (cr 0 : ℚ) * r 2,
        (cr 0 : ℚ) * r 1 - (cr 1 : ℚ) * r 0]
    have hcr_r (i : Fin 3) : cr_r i = 0 := by
      match i with
      | 0 => dsimp [cr_r, cr, cross3Int]; push_cast; linear_combination (e₂ 0 : ℚ) * hr_e₁ - (e₁ 0 : ℚ) * hr_e₂
      | 1 => dsimp [cr_r, cr, cross3Int]; push_cast; linear_combination (e₂ 1 : ℚ) * hr_e₁ - (e₁ 1 : ℚ) * hr_e₂
      | 2 => dsimp [cr_r, cr, cross3Int]; push_cast; linear_combination (e₂ 2 : ℚ) * hr_e₁ - (e₁ 2 : ℚ) * hr_e₂
    ext i
    have hbacQ : ((a 1 : ℚ) * cr_r 2 - (a 2 : ℚ) * cr_r 1) * (if i = 0 then 1 else 0) +
        ((a 2 : ℚ) * cr_r 0 - (a 0 : ℚ) * cr_r 2) * (if i = 1 then 1 else 0) +
        ((a 0 : ℚ) * cr_r 1 - (a 1 : ℚ) * cr_r 0) * (if i = 2 then 1 else 0) =
          ((a 0 : ℚ) * r 0 + (a 1 : ℚ) * r 1 + (a 2 : ℚ) * r 2) * (cr i : ℚ) -
            (dot3 a cr : ℚ) * r i := by
      dsimp [cr_r, dot3]; push_cast
      match i with
      | 0 => simp; ring
      | 1 => simp; ring
      | 2 => simp; ring
    rw [hcr_r 0, hcr_r 1, hcr_r 2, hr_a] at hbacQ
    simp only [mul_zero, sub_self, zero_mul, add_zero, zero_sub] at hbacQ
    have hri : r i = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hbacQ.symm)).resolve_left hac_neQ
    dsimp [r, u, v, A, B'] at hri ⊢
    field_simp [hD_ne]
    linarith only [hri]
  have hl_sum : α * u + β * v = ∑ i : Fin 3, l i * x i := by
    rw [Fin.sum_univ_three]
    dsimp [l, u, v, d₁, d₂]
    field_simp [hD_ne]
    ring
  conv_lhs => rw [hx_eq]
  rw [hcube u v, hl_sum]

def binF {R : Type} [CommRing R] (c₃ c₂ c₁ c₀ u v : R) : R :=
  c₃ * u ^ 3 + c₂ * u ^ 2 * v + c₁ * u * v ^ 2 + c₀ * v ^ 3

def binDiscr (c₃ c₂ c₁ c₀ : ℤ) : ℤ :=
  c₂ ^ 2 * c₁ ^ 2 - 4 * c₃ * c₁ ^ 3 - 4 * c₂ ^ 3 * c₀ - 27 * c₃ ^ 2 * c₀ ^ 2 +
    18 * c₃ * c₂ * c₁ * c₀

def hessA₂ (c₃ c₂ c₁ : ℤ) : ℤ := c₂ ^ 2 - 3 * c₃ * c₁
def hessA₁ (c₃ c₂ c₁ c₀ : ℤ) : ℤ := c₂ * c₁ - 9 * c₃ * c₀
def hessA₀ (c₂ c₁ c₀ : ℤ) : ℤ := c₁ ^ 2 - 3 * c₂ * c₀

def binHess (c₃ c₂ c₁ c₀ u v : ℤ) : ℤ :=
  hessA₂ c₃ c₂ c₁ * u ^ 2 + hessA₁ c₃ c₂ c₁ c₀ * u * v + hessA₀ c₂ c₁ c₀ * v ^ 2

def jacJ₃ (c₃ c₂ c₁ c₀ : ℤ) : ℤ := -2 * c₂ ^ 3 + 9 * c₃ * c₂ * c₁ - 27 * c₃ ^ 2 * c₀
def jacJ₂ (c₃ c₂ c₁ c₀ : ℤ) : ℤ := -3 * c₂ ^ 2 * c₁ + 18 * c₃ * c₁ ^ 2 - 27 * c₃ * c₂ * c₀
def jacJ₁ (c₃ c₂ c₁ c₀ : ℤ) : ℤ := 3 * c₂ * c₁ ^ 2 - 18 * c₂ ^ 2 * c₀ + 27 * c₃ * c₁ * c₀
def jacJ₀ (c₃ c₂ c₁ c₀ : ℤ) : ℤ := 2 * c₁ ^ 3 - 9 * c₂ * c₁ * c₀ + 27 * c₃ * c₀ ^ 2

def binJac (c₃ c₂ c₁ c₀ u v : ℤ) : ℤ :=
  jacJ₃ c₃ c₂ c₁ c₀ * u ^ 3 + jacJ₂ c₃ c₂ c₁ c₀ * u ^ 2 * v +
    jacJ₁ c₃ c₂ c₁ c₀ * u * v ^ 2 + jacJ₀ c₃ c₂ c₁ c₀ * v ^ 3

lemma cayley_syzygy (c₃ c₂ c₁ c₀ u v : ℤ) :
    (binJac c₃ c₂ c₁ c₀ u v) ^ 2 - 4 * (binHess c₃ c₂ c₁ c₀ u v) ^ 3 +
      27 * binDiscr c₃ c₂ c₁ c₀ * (binF c₃ c₂ c₁ c₀ u v) ^ 2 = 0 := by
  dsimp [binJac, jacJ₃, jacJ₂, jacJ₁, jacJ₀, binHess, hessA₂, hessA₁, hessA₀, binDiscr, binF]
  ring

private lemma hess_discr_syzygy (c₃ c₂ c₁ c₀ : ℤ) :
    (hessA₁ c₃ c₂ c₁ c₀) ^ 2 - 4 * hessA₂ c₃ c₂ c₁ * hessA₀ c₂ c₁ c₀ +
      3 * binDiscr c₃ c₂ c₁ c₀ = 0 := by
  dsimp [hessA₂, hessA₁, hessA₀, binDiscr]; ring

private lemma binF_at_hess_vertex (c₃ c₂ c₁ c₀ : ℤ) :
    binF c₃ c₂ c₁ c₀ (-hessA₁ c₃ c₂ c₁ c₀) (2 * hessA₂ c₃ c₂ c₁) =
      jacJ₃ c₃ c₂ c₁ c₀ * binDiscr c₃ c₂ c₁ c₀ := by
  dsimp [binF, hessA₂, hessA₁, jacJ₃, binDiscr]; ring

private lemma binF_deriv_at_hess_vertex (c₃ c₂ c₁ c₀ : ℤ) :
    3 * c₃ * (-hessA₁ c₃ c₂ c₁ c₀) ^ 2 +
      2 * c₂ * (-hessA₁ c₃ c₂ c₁ c₀) * (2 * hessA₂ c₃ c₂ c₁) +
      c₁ * (2 * hessA₂ c₃ c₂ c₁) ^ 2 = -9 * c₃ * binDiscr c₃ c₂ c₁ c₀ := by
  dsimp [hessA₂, hessA₁, binDiscr]; ring

private lemma binJac_linIndep_syzygy (c₃ c₂ c₁ c₀ : ℚ) (L₁ L₂ : ℚ) :
    let j₃ := -2 * c₂ ^ 3 + 9 * c₃ * c₂ * c₁ - 27 * c₃ ^ 2 * c₀
    let j₂ := -3 * c₂ ^ 2 * c₁ + 18 * c₃ * c₁ ^ 2 - 27 * c₃ * c₂ * c₀
    let j₁ := 3 * c₂ * c₁ ^ 2 - 18 * c₂ ^ 2 * c₀ + 27 * c₃ * c₁ * c₀
    let j₀ := 2 * c₁ ^ 3 - 9 * c₂ * c₁ * c₀ + 27 * c₃ * c₀ ^ 2
    let g₃ := L₁ * j₃ - L₂ * c₃
    let g₂ := L₁ * j₂ - L₂ * c₂
    let g₁ := L₁ * j₁ - L₂ * c₁
    let g₀ := L₁ * j₀ - L₂ * c₀
    let Df := c₂ ^ 2 * c₁ ^ 2 - 4 * c₃ * c₁ ^ 3 - 4 * c₂ ^ 3 * c₀ - 27 * c₃ ^ 2 * c₀ ^ 2 +
      18 * c₃ * c₂ * c₁ * c₀
    3 * (c₀ * g₃ - c₃ * g₀) - (c₁ * g₂ - c₂ * g₁) = 6 * L₁ * Df := by
  intro j₃ j₂ j₁ j₀ g₃ g₂ g₁ g₀ Df
  dsimp [g₃, g₂, g₁, g₀, j₃, j₂, j₁, j₀, Df]
  ring

/-- A nonzero binary cubic `g₃ u³ + g₂ u² v + g₁ u v² + g₀ v³` vanishes on at most `3`
projectively separated nonzero points `x = u(x) • e₁ + v(x) • e₂`. -/
private lemma binary_cubic_proj_roots_le_three {e₁ e₂ : PointP2}
    {g₃ g₂ g₁ g₀ : ℚ} (hg_ne : g₃ ≠ 0 ∨ g₂ ≠ 0 ∨ g₁ ≠ 0 ∨ g₀ ≠ 0)
    {S : Finset PointP2} (hsep : ProjectiveSeparatedP2 S) (hnz : ∀ x ∈ S, x ≠ 0)
    (uFn vFn : PointP2 → ℤ)
    (huv_eq : ∀ x ∈ S, x = fun i => uFn x * e₁ i + vFn x * e₂ i)
    (hroot : ∀ x ∈ S, g₃ * (uFn x : ℚ) ^ 3 + g₂ * (uFn x : ℚ) ^ 2 * (vFn x : ℚ) +
      g₁ * (uFn x : ℚ) * (vFn x : ℚ) ^ 2 + g₀ * (vFn x : ℚ) ^ 3 = 0) :
    #S ≤ 3 := by
  have huv_ne (x : PointP2) (hx : x ∈ S) : uFn x ≠ 0 ∨ vFn x ≠ 0 := by
    by_contra! hh
    apply hnz x hx
    rw [huv_eq x hx]; ext i; simp [hh.1, hh.2]
  let S₀ := S.filter fun x => vFn x = 0
  let S₁ := S.filter fun x => ¬ (vFn x = 0)
  have hsplit : #S = #S₀ + #S₁ := (S.card_filter_add_card_filter_not _).symm
  have hinj_ratio : Set.InjOn (fun x => (uFn x : ℚ) / (vFn x : ℚ)) S₁ := by
    intro x hx y hy hrat
    obtain ⟨hxS, hvx⟩ := mem_filter.mp hx
    obtain ⟨hyS, hvy⟩ := mem_filter.mp hy
    have hvxQ : (vFn x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvx
    have hvyQ : (vFn y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvy
    have hu_scale : (uFn x : ℚ) = ((vFn x : ℚ) / (vFn y : ℚ)) * (uFn y : ℚ) := by
      have := (div_eq_div_iff hvxQ hvyQ).mp hrat
      field_simp [hvyQ]
      linarith only [this]
    refine hsep x hxS y hyS ⟨(vFn x : ℚ) / (vFn y : ℚ), div_ne_zero hvxQ hvyQ, fun i => ?_⟩
    have hx_i := congrFun (huv_eq x hxS) i
    have hy_i := congrFun (huv_eq y hyS) i
    rw [hx_i, hy_i]
    push_cast
    rw [hu_scale]
    field_simp [hvyQ]
  by_cases hS₀_empty : S₀ = ∅
  · rw [hsplit, hS₀_empty, card_empty, zero_add]
    let P₃ : Polynomial ℚ :=
      Polynomial.C g₀ + Polynomial.C g₁ * Polynomial.X +
        Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₃ * Polynomial.X ^ 3
    have hP₃_ne : P₃ ≠ 0 := by
      intro hz
      have hc0 : g₀ = 0 := by simpa [P₃] using congrArg (fun Q => Q.coeff 0) hz
      have hc1 : g₁ = 0 := by simpa [P₃] using congrArg (fun Q => Q.coeff 1) hz
      have hc2 : g₂ = 0 := by simpa [P₃] using congrArg (fun Q => Q.coeff 2) hz
      have hc3 : g₃ = 0 := by simpa [P₃] using congrArg (fun Q => Q.coeff 3) hz
      rcases hg_ne with h3 | h2 | h1 | h0
      · exact h3 hc3
      · exact h2 hc2
      · exact h1 hc1
      · exact h0 hc0
    have hP₃_deg : P₃.natDegree ≤ 3 := by
      dsimp [P₃]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    rw [← card_image_of_injOn hinj_ratio]
    refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hP₃_deg
    obtain ⟨x, hx₁, rfl⟩ := mem_image.mp (show τ ∈ S₁.image _ from hτ)
    obtain ⟨hxS, hvx⟩ := mem_filter.mp hx₁
    have hvxQ : (vFn x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvx
    rw [Polynomial.mem_roots hP₃_ne, Polynomial.IsRoot]
    dsimp [P₃]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have hr := hroot x hxS
    apply mul_left_cancel₀ (pow_ne_zero 3 hvxQ)
    rw [mul_zero]
    field_simp [hvxQ]
    linarith only [hr]
  · obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hS₀_empty
    obtain ⟨hx₀S, hv₀⟩ := mem_filter.mp hx₀
    have hu₀ : uFn x₀ ≠ 0 := (huv_ne x₀ hx₀S).resolve_right (not_not.mpr hv₀)
    have hu₀Q : (uFn x₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu₀
    have hS₀_sub : S₀ ⊆ {x₀} := by
      intro x hx
      obtain ⟨hxS, hvx⟩ := mem_filter.mp hx
      have hux : uFn x ≠ 0 := (huv_ne x hxS).resolve_right (not_not.mpr hvx)
      have huxQ : (uFn x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hux
      rw [mem_singleton]
      refine hsep x hxS x₀ hx₀S ⟨(uFn x : ℚ) / (uFn x₀ : ℚ), div_ne_zero huxQ hu₀Q, fun i => ?_⟩
      rw [congrFun (huv_eq x hxS) i, congrFun (huv_eq x₀ hx₀S) i, hvx, hv₀]
      push_cast
      field_simp [hu₀Q]
      ring
    have hS₀_card : #S₀ ≤ 1 := (card_le_card hS₀_sub).trans (by simp)
    have hg₃0 : g₃ = 0 := by
      have hr₀ := hroot x₀ hx₀S
      rw [hv₀, Int.cast_zero] at hr₀
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
        add_zero] at hr₀
      exact (mul_eq_zero.mp hr₀).resolve_right (pow_ne_zero 3 hu₀Q)
    let P₂ : Polynomial ℚ :=
      Polynomial.C g₀ + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₂ * Polynomial.X ^ 2
    have hP₂_ne : P₂ ≠ 0 := by
      intro hz
      have hc0 : g₀ = 0 := by simpa [P₂] using congrArg (fun Q => Q.coeff 0) hz
      have hc1 : g₁ = 0 := by simpa [P₂] using congrArg (fun Q => Q.coeff 1) hz
      have hc2 : g₂ = 0 := by simpa [P₂] using congrArg (fun Q => Q.coeff 2) hz
      rcases hg_ne with h3 | h2 | h1 | h0
      · exact h3 hg₃0
      · exact h2 hc2
      · exact h1 hc1
      · exact h0 hc0
    have hP₂_deg : P₂.natDegree ≤ 2 := by
      dsimp [P₂]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hS₁_card : #S₁ ≤ 2 := by
      rw [← card_image_of_injOn hinj_ratio]
      refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hP₂_deg
      obtain ⟨x, hx₁, rfl⟩ := mem_image.mp (show τ ∈ S₁.image _ from hτ)
      obtain ⟨hxS, hvx⟩ := mem_filter.mp hx₁
      have hvxQ : (vFn x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvx
      rw [Polynomial.mem_roots hP₂_ne, Polynomial.IsRoot]
      dsimp [P₂]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      have hr := hroot x hxS
      rw [hg₃0, zero_mul, zero_add] at hr
      apply mul_left_cancel₀ (pow_ne_zero 3 hvxQ)
      rw [mul_zero]
      field_simp [hvxQ]
      linarith only [hr]
    omega

lemma binJac_fiber_card_le_three {e₁ e₂ : PointP2} {c₃ c₂ c₁ c₀ e : ℤ}
    (hDf : binDiscr c₃ c₂ c₁ c₀ ≠ 0) (he : e ≠ 0) (Y₀ : ℚ)
    {S : Finset PointP2} (hsep : ProjectiveSeparatedP2 S) (hnz : ∀ x ∈ S, x ≠ 0)
    (uFn vFn cFn : PointP2 → ℤ)
    (huv_eq : ∀ x ∈ S, x = fun i => uFn x * e₁ i + vFn x * e₂ i)
    (hc_ne : ∀ x ∈ S, cFn x ≠ 0)
    (hf_eq : ∀ x ∈ S, binF c₃ c₂ c₁ c₀ (uFn x) (vFn x) = e * (cFn x) ^ 3)
    (hY_eq : ∀ x ∈ S, (4 * binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℚ) / (cFn x : ℚ) ^ 3 = Y₀) :
    #S ≤ 3 := by
  let L₁ : ℚ := 4 * (e : ℚ)
  let g₃ : ℚ := L₁ * (jacJ₃ c₃ c₂ c₁ c₀ : ℚ) - Y₀ * (c₃ : ℚ)
  let g₂ : ℚ := L₁ * (jacJ₂ c₃ c₂ c₁ c₀ : ℚ) - Y₀ * (c₂ : ℚ)
  let g₁ : ℚ := L₁ * (jacJ₁ c₃ c₂ c₁ c₀ : ℚ) - Y₀ * (c₁ : ℚ)
  let g₀ : ℚ := L₁ * (jacJ₀ c₃ c₂ c₁ c₀ : ℚ) - Y₀ * (c₀ : ℚ)
  have hg_ne : g₃ ≠ 0 ∨ g₂ ≠ 0 ∨ g₁ ≠ 0 ∨ g₀ ≠ 0 := by
    by_contra! h0
    have hsyz := binJac_linIndep_syzygy (c₃ : ℚ) (c₂ : ℚ) (c₁ : ℚ) (c₀ : ℚ) L₁ Y₀
    have hJ₃ : (-2 * (c₂ : ℚ) ^ 3 + 9 * (c₃ : ℚ) * (c₂ : ℚ) * (c₁ : ℚ) -
        27 * (c₃ : ℚ) ^ 2 * (c₀ : ℚ)) = (jacJ₃ c₃ c₂ c₁ c₀ : ℚ) := by
      dsimp [jacJ₃]; push_cast; ring
    have hJ₂ : (-3 * (c₂ : ℚ) ^ 2 * (c₁ : ℚ) + 18 * (c₃ : ℚ) * (c₁ : ℚ) ^ 2 -
        27 * (c₃ : ℚ) * (c₂ : ℚ) * (c₀ : ℚ)) = (jacJ₂ c₃ c₂ c₁ c₀ : ℚ) := by
      dsimp [jacJ₂]; push_cast; ring
    have hJ₁ : (3 * (c₂ : ℚ) ^ 2 * (c₁ : ℚ) - 3 * (c₂ : ℚ) ^ 2 * (c₁ : ℚ) +
        (3 * (c₂ : ℚ) * (c₁ : ℚ) ^ 2 - 18 * (c₂ : ℚ) ^ 2 * (c₀ : ℚ) +
          27 * (c₃ : ℚ) * (c₁ : ℚ) * (c₀ : ℚ))) = (jacJ₁ c₃ c₂ c₁ c₀ : ℚ) := by
      dsimp [jacJ₁]; push_cast; ring
    have hJ₀ : (2 * (c₁ : ℚ) ^ 3 - 9 * (c₂ : ℚ) * (c₁ : ℚ) * (c₀ : ℚ) +
        27 * (c₃ : ℚ) * (c₀ : ℚ) ^ 2) = (jacJ₀ c₃ c₂ c₁ c₀ : ℚ) := by
      dsimp [jacJ₀]; push_cast; ring
    have hDfQ : ((c₂ : ℚ) ^ 2 * (c₁ : ℚ) ^ 2 - 4 * (c₃ : ℚ) * (c₁ : ℚ) ^ 3 -
        4 * (c₂ : ℚ) ^ 3 * (c₀ : ℚ) - 27 * (c₃ : ℚ) ^ 2 * (c₀ : ℚ) ^ 2 +
        18 * (c₃ : ℚ) * (c₂ : ℚ) * (c₁ : ℚ) * (c₀ : ℚ)) = (binDiscr c₃ c₂ c₁ c₀ : ℚ) := by
      dsimp [binDiscr]; push_cast; ring
    dsimp only at hsyz
    rw [hJ₃, hJ₂,
      show (3 * (c₂ : ℚ) * (c₁ : ℚ) ^ 2 - 18 * (c₂ : ℚ) ^ 2 * (c₀ : ℚ) +
          27 * (c₃ : ℚ) * (c₁ : ℚ) * (c₀ : ℚ)) = (jacJ₁ c₃ c₂ c₁ c₀ : ℚ) by
        dsimp [jacJ₁]; push_cast; ring,
      hJ₀, hDfQ] at hsyz
    change 3 * ((c₀ : ℚ) * g₃ - (c₃ : ℚ) * g₀) - ((c₁ : ℚ) * g₂ - (c₂ : ℚ) * g₁) =
      6 * L₁ * (binDiscr c₃ c₂ c₁ c₀ : ℚ) at hsyz
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] at hsyz
    simp only [mul_zero, sub_self] at hsyz
    have hrhs_ne : 6 * L₁ * (binDiscr c₃ c₂ c₁ c₀ : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num)
        (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr he))) (Int.cast_ne_zero.mpr hDf)
    exact hrhs_ne hsyz.symm
  refine binary_cubic_proj_roots_le_three hg_ne hsep hnz uFn vFn huv_eq fun x hx => ?_
  have hcxQ : ((cFn x : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 (Int.cast_ne_zero.mpr (hc_ne x hx))
  have hY : (4 * binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℚ) = Y₀ * (cFn x : ℚ) ^ 3 :=
    (div_eq_iff hcxQ).mp (hY_eq x hx)
  have hfQ : ((binF c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℤ) : ℚ) = (e : ℚ) * (cFn x : ℚ) ^ 3 := by
    rw [hf_eq x hx]; push_cast; rfl
  have hrel : (e : ℚ) * (4 * binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℚ) -
      Y₀ * ((binF c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℤ) : ℚ) = 0 := by
    linear_combination (e : ℚ) * hY - Y₀ * hfQ
  dsimp [g₃, g₂, g₁, g₀, L₁]
  dsimp [binJac, binF] at hrel
  push_cast at hrel
  linarith only [hrel]

/-- When `binDiscr c₃ c₂ c₁ c₀ = 0`, `c₃ ≠ 0`, and `binF` is not a rational scalar multiple of
the cube of a `ℚ`-linear form, `binF` factors in `ℤ[u, v]` as `(q₀ u - p₀ v)² (r₁ u + r₀ v)`
with `q₀ ≠ 0` and nonzero determinant `q₀ r₀ + p₀ r₁ ≠ 0`. -/
lemma simple_tangent_int_factor {c₃ c₂ c₁ c₀ : ℤ}
    (hDf : binDiscr c₃ c₂ c₁ c₀ = 0) (hc₃ : c₃ ≠ 0)
    (hnot_cube : ¬ ∃ c α β : ℚ, ∀ u v : ℚ,
      binF (c₃ : ℚ) (c₂ : ℚ) (c₁ : ℚ) (c₀ : ℚ) u v = c * (α * u + β * v) ^ 3) :
    ∃ p₀ q₀ r₁ r₀ : ℤ,
      q₀ ≠ 0 ∧
      q₀ * r₀ + p₀ * r₁ ≠ 0 ∧
      ∀ u v : ℤ, binF c₃ c₂ c₁ c₀ u v = (q₀ * u - p₀ * v) ^ 2 * (r₁ * u + r₀ * v) := by
  let A₂ := hessA₂ c₃ c₂ c₁
  let A₁ := hessA₁ c₃ c₂ c₁ c₀
  have hA₂_ne : A₂ ≠ 0 := by
    intro hA₂0
    have hsyz := hess_discr_syzygy c₃ c₂ c₁ c₀
    change A₁ ^ 2 - 4 * A₂ * hessA₀ c₂ c₁ c₀ + 3 * binDiscr c₃ c₂ c₁ c₀ = 0 at hsyz
    rw [hA₂0, hDf] at hsyz
    have hA₁0 : A₁ = 0 := eq_zero_of_pow_eq_zero (by linarith only [hsyz] : A₁ ^ 2 = 0)
    have hc1_rel : 3 * c₃ * c₁ = c₂ ^ 2 := by dsimp [A₂, hessA₂] at hA₂0; linarith only [hA₂0]
    have hc0_rel : 9 * c₃ * c₀ = c₂ * c₁ := by dsimp [A₁, hessA₁] at hA₁0; linarith only [hA₁0]
    have hc0_rel2 : 27 * c₃ ^ 2 * c₀ = c₂ ^ 3 := by
      calc 27 * c₃ ^ 2 * c₀ = 3 * c₃ * (9 * c₃ * c₀) := by ring
        _ = 3 * c₃ * (c₂ * c₁) := by rw [hc0_rel]
        _ = (3 * c₃ * c₁) * c₂ := by ring
        _ = c₂ ^ 3 := by rw [hc1_rel]; ring
    apply hnot_cube
    have hc₃Q : (c₃ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₃
    refine ⟨1 / (27 * (c₃ : ℚ) ^ 2), 3 * (c₃ : ℚ), (c₂ : ℚ), fun u v => ?_⟩
    have hc1Q : 3 * (c₃ : ℚ) * (c₁ : ℚ) = (c₂ : ℚ) ^ 2 := by exact_mod_cast hc1_rel
    have hc0Q : 27 * (c₃ : ℚ) ^ 2 * (c₀ : ℚ) = (c₂ : ℚ) ^ 3 := by exact_mod_cast hc0_rel2
    have h27 : (27 : ℚ) * (c₃ : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc₃Q)
    apply mul_left_cancel₀ h27
    dsimp [binF]
    field_simp [h27]
    linear_combination (9 * (c₃ : ℚ) * u * v ^ 2) * hc1Q + (v ^ 3) * hc0Q
  let g_nat : ℕ := Nat.gcd A₁.natAbs (2 * A₂).natAbs
  have h2A₂_ne : 2 * A₂ ≠ 0 := mul_ne_zero (by decide) hA₂_ne
  have hg_pos_nat : 0 < g_nat :=
    Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h2A₂_ne)
  let g : ℤ := (g_nat : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hg_pos_nat
  have hg_ne : g ≠ 0 := hg_pos.ne'
  have hg_dvd_A₁ : g ∣ A₁ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_2A₂ : g ∣ 2 * A₂ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  let p₀ : ℤ := -(A₁ / g)
  let q₀ : ℤ := (2 * A₂) / g
  have hgp₀ : g * p₀ = -A₁ := by
    dsimp [p₀]; rw [mul_neg, Int.mul_ediv_cancel' hg_dvd_A₁]
  have hgq₀ : g * q₀ = 2 * A₂ := Int.mul_ediv_cancel' hg_dvd_2A₂
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hgq₀; exact h2A₂_ne hgq₀.symm
  have hcop : IsCoprime q₀ p₀ := by
    rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]
    let d : ℕ := Nat.gcd q₀.natAbs p₀.natAbs
    have hgd_A₁ : g_nat * d ∣ A₁.natAbs := by
      have h1 : A₁.natAbs = g_nat * p₀.natAbs := by
        have := congrArg Int.natAbs hgp₀
        simpa [Int.natAbs_mul, g] using this.symm
      rw [h1]
      exact Nat.mul_dvd_mul_left g_nat (Nat.gcd_dvd_right _ _)
    have hgd_2A₂ : g_nat * d ∣ (2 * A₂).natAbs := by
      have h1 : (2 * A₂).natAbs = g_nat * q₀.natAbs := by
        have := congrArg Int.natAbs hgq₀
        simpa [Int.natAbs_mul, g] using this.symm
      rw [h1]
      exact Nat.mul_dvd_mul_left g_nat (Nat.gcd_dvd_left _ _)
    have hgd_g : g_nat * d ∣ g_nat := Nat.dvd_gcd hgd_A₁ hgd_2A₂
    have hd_le1 : d ≤ 1 := by
      have := Nat.le_of_dvd hg_pos_nat hgd_g
      nlinarith only [this, hg_pos_nat]
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hq₀_ne)
    omega
  have hcub0 : c₃ * p₀ ^ 3 + c₂ * p₀ ^ 2 * q₀ + c₁ * p₀ * q₀ ^ 2 + c₀ * q₀ ^ 3 = 0 := by
    have hv := binF_at_hess_vertex c₃ c₂ c₁ c₀
    rw [hDf, mul_zero] at hv
    dsimp [binF] at hv
    change c₃ * (-A₁) ^ 3 + c₂ * (-A₁) ^ 2 * (2 * A₂) + c₁ * (-A₁) * (2 * A₂) ^ 2 +
      c₀ * (2 * A₂) ^ 3 = 0 at hv
    rw [← hgp₀, ← hgq₀] at hv
    have hmul : g ^ 3 * (c₃ * p₀ ^ 3 + c₂ * p₀ ^ 2 * q₀ + c₁ * p₀ * q₀ ^ 2 + c₀ * q₀ ^ 3) = 0 := by
      linear_combination hv
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hg_ne)
  have hder0 : 3 * c₃ * p₀ ^ 2 + 2 * c₂ * p₀ * q₀ + c₁ * q₀ ^ 2 = 0 := by
    have hd := binF_deriv_at_hess_vertex c₃ c₂ c₁ c₀
    rw [hDf, mul_zero] at hd
    change 3 * c₃ * (-A₁) ^ 2 + 2 * c₂ * (-A₁) * (2 * A₂) + c₁ * (2 * A₂) ^ 2 = 0 at hd
    rw [← hgp₀, ← hgq₀] at hd
    have hmul : g ^ 2 * (3 * c₃ * p₀ ^ 2 + 2 * c₂ * p₀ * q₀ + c₁ * q₀ ^ 2) = 0 := by
      linear_combination hd
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne)
  -- Step 1: q₀ ∣ c₃
  have hdvd_c₃ : q₀ ∣ c₃ :=
    (hcop.pow_right (n := 3)).dvd_of_dvd_mul_right
      ⟨-(c₂ * p₀ ^ 2 + c₁ * p₀ * q₀ + c₀ * q₀ ^ 2), by linarith only [hcub0]⟩
  obtain ⟨c₃', hc₃'⟩ := hdvd_c₃
  have hcub1 : (c₃' * p₀ + c₂) * p₀ ^ 2 + c₁ * p₀ * q₀ + c₀ * q₀ ^ 2 = 0 := by
    apply mul_left_cancel₀ hq₀_ne
    rw [mul_zero]
    have h1 := hcub0
    rw [hc₃'] at h1
    linear_combination h1
  have hder1 : (3 * c₃' * p₀ + 2 * c₂) * p₀ + c₁ * q₀ = 0 := by
    apply mul_left_cancel₀ hq₀_ne
    rw [mul_zero]
    have h1 := hder0
    rw [hc₃'] at h1
    linear_combination h1
  -- Step 2: q₀ ∣ c₃' * p₀ + c₂ and q₀ ∣ 3 * c₃' * p₀ + 2 * c₂ ⇒ q₀ ∣ c₃' and q₀ ∣ c₂
  have hdvd_sum1 : q₀ ∣ c₃' * p₀ + c₂ :=
    (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right
      ⟨-(c₁ * p₀ + c₀ * q₀), by linarith only [hcub1]⟩
  have hdvd_sum2 : q₀ ∣ 3 * c₃' * p₀ + 2 * c₂ :=
    hcop.dvd_of_dvd_mul_right ⟨-c₁, by linarith only [hder1]⟩
  have hdvd_c₃' : q₀ ∣ c₃' := by
    have hdiff : (3 * c₃' * p₀ + 2 * c₂) - 2 * (c₃' * p₀ + c₂) = c₃' * p₀ := by ring
    have hd := dvd_sub hdvd_sum2 (hdvd_sum1.mul_left 2)
    rw [hdiff] at hd
    exact hcop.dvd_of_dvd_mul_right hd
  obtain ⟨r₁, hr₁⟩ := hdvd_c₃'
  have hdvd_c₂ : q₀ ∣ c₂ := by
    have hdiff : (c₃' * p₀ + c₂) - (q₀ * r₁) * p₀ = c₂ := by rw [← hr₁]; ring
    have hd := dvd_sub hdvd_sum1 (show q₀ ∣ (q₀ * r₁) * p₀ from ⟨r₁ * p₀, by ring⟩)
    rwa [hdiff] at hd
  obtain ⟨c₂', hc₂'⟩ := hdvd_c₂
  have hc₃_eq : c₃ = q₀ ^ 2 * r₁ := by rw [hc₃', hr₁]; ring
  -- Step 3: c₁ = -(3 * r₁ * p₀² + 2 * c₂' * p₀) and q₀ ∣ 2 * r₁ * p₀ + c₂'
  have hc₁_eq : c₁ = -(3 * r₁ * p₀ ^ 2 + 2 * c₂' * p₀) := by
    apply mul_left_cancel₀ hq₀_ne
    have h1 := hder1
    rw [hr₁, hc₂'] at h1
    linear_combination h1
  have hcub2 : c₀ * q₀ = (2 * r₁ * p₀ + c₂') * p₀ ^ 2 := by
    apply mul_left_cancel₀ hq₀_ne
    have h1 := hcub1
    rw [hr₁, hc₂', hc₁_eq] at h1
    linear_combination h1
  have hdvd_r₀ : q₀ ∣ 2 * r₁ * p₀ + c₂' :=
    (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨c₀, by linarith only [hcub2]⟩
  obtain ⟨r₀, hr₀⟩ := hdvd_r₀
  have hc₂'_eq : c₂' = q₀ * r₀ - 2 * r₁ * p₀ := by linarith only [hr₀]
  have hc₀_eq : c₀ = p₀ ^ 2 * r₀ := by
    apply mul_left_cancel₀ hq₀_ne
    have h1 := hcub2
    rw [hr₀] at h1
    linear_combination h1
  have hfac (u v : ℤ) : binF c₃ c₂ c₁ c₀ u v = (q₀ * u - p₀ * v) ^ 2 * (r₁ * u + r₀ * v) := by
    dsimp [binF]
    rw [hc₃_eq, hc₂', hc₁_eq, hc₀_eq, hc₂'_eq]
    ring
  have hdet_ne : q₀ * r₀ + p₀ * r₁ ≠ 0 := by
    intro hdet0
    apply hnot_cube
    have hq₀Q : (q₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₀_ne
    have hdetQ : (q₀ : ℚ) * (r₀ : ℚ) + (p₀ : ℚ) * (r₁ : ℚ) = 0 := by exact_mod_cast hdet0
    refine ⟨(r₁ : ℚ) / (q₀ : ℚ), (q₀ : ℚ), -(p₀ : ℚ), fun u v => ?_⟩
    dsimp [binF]
    rw [hc₃_eq, hc₂', hc₁_eq, hc₀_eq, hc₂'_eq]
    push_cast
    apply mul_left_cancel₀ hq₀Q
    field_simp [hq₀Q]
    linear_combination ((q₀ : ℚ) * u - (p₀ : ℚ) * v) ^ 2 * v * hdetQ
  exact ⟨p₀, q₀, r₁, r₀, hq₀_ne, hdet_ne, hfac⟩


/-! ## Section 4: `m`-full arithmetic decompositions, divisor bounds, and Weierstrass twists -/

private lemma finset_prod_rpow_local {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hbt ih =>
    rw [prod_insert hbt, prod_insert hbt]
    have hfb : 0 ≤ f b := hf b (mem_insert_self b t)
    have hft : 0 ≤ ∏ a ∈ t, f a := prod_nonneg fun a ha => hf a (mem_insert_of_mem ha)
    rw [Real.mul_rpow hfb hft, ih (fun a ha => hf a (mem_insert_of_mem ha))]

private lemma card_divisors_le_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∃ C_div : ℝ, 1 ≤ C_div ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ θ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let η : ℝ := θ * Real.log 2
  have hη : 0 < η := mul_pos hθ hlog2
  let K_p : ℝ := 1 + 1 / η
  have hK_ge1 : 1 ≤ K_p := by dsimp [K_p]; linarith [div_pos one_pos hη]
  let P₀ : ℕ := ⌈Real.exp (Real.log 2 / θ)⌉₊ + 2
  let C_div : ℝ := K_p ^ P₀
  have hC_ge1 : 1 ≤ C_div := one_le_pow₀ hK_ge1
  refine ⟨C_div, hC_ge1, fun n hn => ?_⟩
  have hn_ne : n ≠ 0 := by omega
  rw [Nat.card_divisors hn_ne, Nat.cast_prod]
  have hfac_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn_ne).symm
  have hterm (p : ℕ) (hp_mem : p ∈ n.primeFactors) :
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < P₀ then K_p else 1) * (((p ^ n.factorization p : ℕ) : ℝ) ^ θ) := by
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    let e : ℕ := n.factorization p
    have hpow_rpow : (((p ^ e : ℕ) : ℝ) ^ θ) = Real.exp ((e : ℝ) * θ * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        Real.rpow_def_of_pos hp_pos]
      ring_nf
    rw [hpow_rpow]
    by_cases hlt : p < P₀
    · simp only [hlt, ite_true]
      have h1 : ((e + 1 : ℕ) : ℝ) ≤ K_p * (1 + (e : ℝ) * η) := by
        dsimp [K_p]
        push_cast
        have hcalc : (1 + 1 / η) * (1 + (e : ℝ) * η) =
            ((e : ℝ) + 1) + (1 / η + (e : ℝ) * η) := by field_simp [hη.ne']; ring
        rw [hcalc]
        have hnn : 0 ≤ 1 / η + (e : ℝ) * η := by positivity
        linarith only [hnn]
      have h2 : 1 + (e : ℝ) * η ≤ Real.exp ((e : ℝ) * η) := by
        have := Real.add_one_le_exp ((e : ℝ) * η)
        linarith
      have h3 : Real.exp ((e : ℝ) * η) ≤ Real.exp ((e : ℝ) * θ * Real.log (p : ℝ)) := by
        apply Real.exp_le_exp.mpr
        dsimp [η]
        have hlog_le : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
        have heθ_nn : 0 ≤ (e : ℝ) * θ := by positivity
        calc (e : ℝ) * (θ * Real.log 2) = ((e : ℝ) * θ) * Real.log 2 := by ring
          _ ≤ ((e : ℝ) * θ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlog_le heθ_nn
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
    · simp only [hlt, ite_false, one_mul]
      have hp_ge : Real.exp (Real.log 2 / θ) ≤ (p : ℝ) := by
        have hceil : Real.exp (Real.log 2 / θ) ≤ (P₀ : ℝ) := by
          dsimp [P₀]; push_cast
          linarith [Nat.le_ceil (Real.exp (Real.log 2 / θ))]
        have hP₀_le : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt)
        exact hceil.trans hP₀_le
      have hlog_p : Real.log 2 ≤ θ * Real.log (p : ℝ) := by
        have h1 : Real.log 2 / θ ≤ Real.log (p : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) hp_ge
          rwa [Real.log_exp] at this
        rwa [div_le_iff₀ hθ, mul_comm] at h1
      have he1_le : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h2e : ((e + 1 : ℕ) : ℝ) ≤ Real.exp ((e : ℝ) * Real.log 2) := by
        have hcast : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he1_le
        refine hcast.trans ?_
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      refine h2e.trans (Real.exp_le_exp.mpr ?_)
      have he_nn : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
      calc (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (θ * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_p he_nn
        _ = (e : ℝ) * θ * Real.log (p : ℝ) := by ring
  calc
    ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ n.primeFactors,
            ((if p < P₀ then K_p else 1) * (((p ^ n.factorization p : ℕ) : ℝ) ^ θ)) := by
          gcongr with p hp
          exact hterm p hp
    _ = (∏ p ∈ n.primeFactors, if p < P₀ then K_p else 1) *
          (∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ θ)) := prod_mul_distrib
    _ ≤ C_div * (n : ℝ) ^ θ := by
          have hfirst : (∏ p ∈ n.primeFactors, if p < P₀ then K_p else 1) ≤ C_div := by
            rw [← prod_filter]
            simp only [prod_const]
            have hsub : n.primeFactors.filter (· < P₀) ⊆ range P₀ := fun p hp =>
              mem_range.mpr (mem_filter.mp hp).2
            have hcard : #(n.primeFactors.filter (· < P₀)) ≤ P₀ := by
              simpa using card_le_card hsub
            exact pow_le_pow_right₀ hK_ge1 hcard
          have hsecond : (∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ θ)) =
              (n : ℝ) ^ θ := by
            rw [← finset_prod_rpow_local _ _ (fun _ _ => Nat.cast_nonneg _) θ,
              ← Nat.cast_prod, hfac_n]
          rw [hsecond]
          exact mul_le_mul_of_nonneg_right hfirst (by positivity)

def sqCore (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

def sqRoot (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

lemma sqCore_mul_sqRoot_sq {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ sqCore n ∧ 1 ≤ sqRoot n ∧ sqCore n ≤ n ∧ sqCore n * (sqRoot n) ^ 2 = n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ≤ sqCore n := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have h2 : 1 ≤ sqRoot n := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have heq : sqCore n * (sqRoot n) ^ 2 = n := by
    dsimp [sqCore, sqRoot]
    rw [← prod_pow, ← prod_mul_distrib]
    have hprod : (∏ p ∈ n.primeFactors,
        p ^ (n.factorization p % 2) * (p ^ (n.factorization p / 2)) ^ 2) =
          ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hprod]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hle : sqCore n ≤ n := by
    conv_rhs => rw [← heq]
    exact Nat.le_mul_of_pos_right _ (pow_pos h2 2)
  exact ⟨h1, h2, hle, heq⟩

def twoFullW (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

def twoFullY (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2)

lemma twoFull_decomp {n : ℕ} (hn : 1 ≤ n) (hm : IsMFull 2 (n : ℤ)) :
    1 ≤ twoFullW n ∧ 1 ≤ twoFullY n ∧ (twoFullW n) ^ 3 * (twoFullY n) ^ 2 = n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ≤ twoFullW n := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have h2 : 1 ≤ twoFullY n := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨h1, h2, ?_⟩
  dsimp [twoFullW, twoFullY]
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  have hprod : (∏ p ∈ n.primeFactors,
      (p ^ (n.factorization p % 2)) ^ 3 *
        (p ^ ((n.factorization p - 3 * (n.factorization p % 2)) / 2)) ^ 2) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine prod_congr rfl fun p hp_mem => ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hdvd2Z : ((p : ℤ) ^ 2) ∣ (n : ℤ) := hm p hp (Int.natCast_dvd_natCast.mpr hdvd)
    have hdvd2 : p ^ 2 ∣ n := Int.natCast_dvd_natCast.mp (by simpa using hdvd2Z)
    have hge2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd2
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hprod]
  exact (Nat.prod_primeFactors_pow_factorization hn0).symm

def threeFullA (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, if n.factorization p % 3 = 1 then p else 1

def threeFullB (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, if n.factorization p % 3 = 2 then p else 1

def threeFullC (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors,
    p ^ ((n.factorization p -
      (if n.factorization p % 3 = 1 then 4 else if n.factorization p % 3 = 2 then 5 else 0)) / 3)

lemma threeFull_decomp {n : ℕ} (hn : 1 ≤ n) (hm : IsMFull 3 (n : ℤ)) :
    1 ≤ threeFullA n ∧ 1 ≤ threeFullB n ∧ 1 ≤ threeFullC n ∧
      (threeFullA n) ^ 4 * (threeFullB n) ^ 5 * (threeFullC n) ^ 3 = n := by
  have hn0 : n ≠ 0 := by omega
  have hA : 1 ≤ threeFullA n := Finset.one_le_prod fun p hp => by
    by_cases h1 : n.factorization p % 3 = 1
    · simp only [h1, ite_true]; exact (Nat.prime_of_mem_primeFactors hp).one_le
    · simp only [h1, ite_false]; exact le_rfl
  have hB : 1 ≤ threeFullB n := Finset.one_le_prod fun p hp => by
    by_cases h2 : n.factorization p % 3 = 2
    · simp only [h2, ite_true]; exact (Nat.prime_of_mem_primeFactors hp).one_le
    · simp only [h2, ite_false]; exact le_rfl
  have hC : 1 ≤ threeFullC n := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨hA, hB, hC, ?_⟩
  dsimp [threeFullA, threeFullB, threeFullC]
  rw [← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  have hprod : (∏ p ∈ n.primeFactors,
      (if n.factorization p % 3 = 1 then p else 1) ^ 4 *
        (if n.factorization p % 3 = 2 then p else 1) ^ 5 *
        (p ^ ((n.factorization p -
          (if n.factorization p % 3 = 1 then 4
           else if n.factorization p % 3 = 2 then 5 else 0)) / 3)) ^ 3) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine prod_congr rfl fun p hp_mem => ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hdvd3Z : ((p : ℤ) ^ 3) ∣ (n : ℤ) := hm p hp (Int.natCast_dvd_natCast.mpr hdvd)
    have hdvd3 : p ^ 3 ∣ n := Int.natCast_dvd_natCast.mp (by simpa using hdvd3Z)
    have hge3 : 3 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd3
    let e := n.factorization p
    change (if e % 3 = 1 then p else 1) ^ 4 * (if e % 3 = 2 then p else 1) ^ 5 *
      (p ^ ((e - (if e % 3 = 1 then 4 else if e % 3 = 2 then 5 else 0)) / 3)) ^ 3 = p ^ e
    have hmod : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp only [h0, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ite_false,
        one_pow, one_mul, Nat.sub_zero, ← pow_mul]
      congr 1; omega
    · simp only [h1, show (1 : ℕ) ≠ 2 by decide, ite_true, ite_false, one_pow, mul_one,
        ← pow_mul, ← pow_add]
      congr 1; omega
    · simp only [h2, show (2 : ℕ) ≠ 1 by decide, ite_true, ite_false, one_pow, one_mul,
        ← pow_mul, ← pow_add]
      congr 1; omega
  rw [hprod]
  exact (Nat.prod_primeFactors_pow_factorization hn0).symm

private lemma sum_inv_w_sqrt_le (M : ℕ) :
    ∑ w ∈ Icc 1 M, (1 : ℝ) / ((w : ℝ) * Real.sqrt (w : ℝ)) ≤ 3 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    let x : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    let y : ℝ := Real.sqrt (k : ℝ)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
    have hy_le_x : y ≤ x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hx2 : x ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hy2 : y ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hdiff_sq : (x - y) * (x + y) = 1 := by
      have : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
      rw [this, hx2, hy2]; push_cast; ring
    change 1 / (((k + 1 : ℕ) : ℝ) * x) ≤ 2 * (1 / y - 1 / x)
    rw [← hx2]
    have hrhs : 2 * (1 / y - 1 / x) = 2 * (x - y) / (y * x) := by
      field_simp [hy_pos.ne', hx_pos.ne']
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : y * x ≤ 2 * (x - y) * (x ^ 2 * x) := by
      have h2 : y * x * (x + y) ≤ 2 * x ^ 3 := by
        have hxy : x + y ≤ 2 * x := by linarith only [hy_le_x]
        have hyx : y * x ≤ x ^ 2 := by nlinarith only [hy_pos, hx_pos, hy_le_x]
        nlinarith only [hy_pos, hx_pos, hxy, hyx]
      calc y * x = (y * x * (x + y)) * (x - y) := by
            calc y * x = y * x * ((x - y) * (x + y)) := by rw [hdiff_sq, mul_one]
              _ = (y * x * (x + y)) * (x - y) := by ring
        _ ≤ (2 * x ^ 3) * (x - y) :=
            mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy_le_x)
        _ = 2 * (x - y) * (x ^ 2 * x) := by ring
    linarith only [h1]
  rcases M with _ | K
  · exact (hM0 rfl).elim
  have hsplit : Icc 1 (K + 1) = insert 1 ((Icc 1 K).image (· + 1)) := by
    ext w
    simp only [mem_Icc, mem_insert, mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨w - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · omega
      · omega
  have hnot1 : (1 : ℕ) ∉ (Icc 1 K).image (· + 1) := by
    simp only [mem_image, mem_Icc, not_exists, not_and]; omega
  rw [hsplit, sum_insert hnot1, sum_image (fun a _ b _ h => Nat.succ.inj h)]
  have hfirst : (1 : ℝ) / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by simp
  rw [hfirst]
  by_cases hK0 : K = 0
  · subst hK0; simp
  have htel : ∑ k ∈ Icc 1 K, 2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ 2 := by
    have hIcc : Icc 1 K = (range K).image (· + 1) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ => ⟨by omega, by omega⟩⟩
    rw [hIcc, sum_image (fun a _ b _ h => Nat.succ.inj h), ← mul_sum]
    let g (j : ℕ) : ℝ := -(1 / Real.sqrt ((j + 1 : ℕ) : ℝ))
    have hfg (j : ℕ) : 1 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((j + 1 + 1 : ℕ) : ℝ) =
        g (j + 1) - g j := by dsimp [g]; ring
    simp_rw [hfg]
    rw [Finset.sum_range_sub g K]
    dsimp [g]
    have hnn : 0 ≤ 1 / Real.sqrt ((K + 1 : ℕ) : ℝ) := by positivity
    have hg0 : Real.sqrt ((0 + 1 : ℕ) : ℝ) = 1 := by simp
    rw [hg0]
    linarith only [hnn]
  have hle_sum := sum_le_sum fun k (hk : k ∈ Icc 1 K) => hstep k (mem_Icc.mp hk).1
  linarith only [hle_sum, htel]

private lemma card_twoFull_le (M : ℕ) (hM : 1 ≤ M) :
    (#((Icc (1 : ℕ) M).filter fun n : ℕ => IsMFull 2 (n : ℤ)) : ℝ) ≤
      3 * (M : ℝ) ^ (1 / 2 : ℝ) := by
  let S : Finset ℕ := (Icc (1 : ℕ) M).filter fun n : ℕ => IsMFull 2 (n : ℤ)
  let φ (n : ℕ) : ℕ × ℕ := (twoFullW n, twoFullY n)
  have hinj : Set.InjOn φ S := by
    intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨hI₁, hm₁⟩ := mem_filter.mp hn₁
    obtain ⟨hI₂, hm₂⟩ := mem_filter.mp hn₂
    obtain ⟨_, _, hfac₁⟩ := twoFull_decomp (mem_Icc.mp hI₁).1 hm₁
    obtain ⟨_, _, hfac₂⟩ := twoFull_decomp (mem_Icc.mp hI₂).1 hm₂
    have hw_eq : twoFullW n₁ = twoFullW n₂ := congrArg Prod.fst heq
    have hy_eq : twoFullY n₁ = twoFullY n₂ := congrArg Prod.snd heq
    rw [← hfac₁, ← hfac₂, hw_eq, hy_eq]
  let T : Finset (ℕ × ℕ) :=
    (Icc 1 M).biUnion fun w =>
      (Icc 1 ⌊Real.sqrt ((M : ℝ) / (w : ℝ) ^ 3)⌋₊).image fun y => (w, y)
  have hsub : S.image φ ⊆ T := by
    intro pr hpr
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp hpr
    obtain ⟨hIn, hmn⟩ := mem_filter.mp hnS
    obtain ⟨hn1, hnM⟩ := mem_Icc.mp hIn
    obtain ⟨hw1, hy1, hfac⟩ := twoFull_decomp hn1 hmn
    have hw_le_M : twoFullW n ≤ M := by
      have : twoFullW n ≤ (twoFullW n) ^ 3 * (twoFullY n) ^ 2 := by
        calc twoFullW n ≤ (twoFullW n) ^ 3 := Nat.le_self_pow (by decide) _
          _ ≤ (twoFullW n) ^ 3 * (twoFullY n) ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hy1 2)
      omega
    have hy_le : twoFullY n ≤ ⌊Real.sqrt ((M : ℝ) / (twoFullW n : ℝ) ^ 3)⌋₊ := by
      apply Nat.le_floor
      have hw_pos : (0 : ℝ) < (twoFullW n : ℝ) ^ 3 := by positivity
      have hy_sq : ((twoFullY n : ℝ)) ^ 2 ≤ (M : ℝ) / (twoFullW n : ℝ) ^ 3 := by
        rw [le_div_iff₀ hw_pos]
        have : (twoFullY n) ^ 2 * (twoFullW n) ^ 3 ≤ M := by linarith only [hfac, hnM]
        exact_mod_cast this
      exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hy_sq
    exact mem_biUnion.mpr ⟨twoFullW n, mem_Icc.mpr ⟨hw1, hw_le_M⟩,
      mem_image.mpr ⟨twoFullY n, mem_Icc.mpr ⟨hy1, hy_le⟩, rfl⟩⟩
  have hcard_S : #S ≤ #T := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hcard_T : (#T : ℝ) ≤ ∑ w ∈ Icc 1 M, Real.sqrt (M : ℝ) *
      ((1 : ℝ) / ((w : ℝ) * Real.sqrt (w : ℝ))) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun w hw => ?_
    have hw1 : 1 ≤ w := (mem_Icc.mp hw).1
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
    have himg_le : #((Icc 1 ⌊Real.sqrt ((M : ℝ) / (w : ℝ) ^ 3)⌋₊).image fun y => (w, y)) ≤
        ⌊Real.sqrt ((M : ℝ) / (w : ℝ) ^ 3)⌋₊ := by
      refine card_image_le.trans ?_
      simp
    refine (Nat.cast_le.mpr himg_le).trans ?_
    refine (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_div (Nat.cast_nonneg M),
      show (w : ℝ) ^ 3 = (w : ℝ) ^ 2 * (w : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg (w : ℝ)), Real.sqrt_sq hw_pos.le]
    ring_nf
    exact le_rfl
  rw [← mul_sum] at hcard_T
  rw [← Real.sqrt_eq_rpow]
  calc (#S : ℝ) ≤ (#T : ℝ) := Nat.cast_le.mpr hcard_S
    _ ≤ Real.sqrt (M : ℝ) * ∑ w ∈ Icc 1 M, (1 : ℝ) / ((w : ℝ) * Real.sqrt (w : ℝ)) := by
        simpa [mul_sum] using hcard_T
    _ ≤ Real.sqrt (M : ℝ) * 3 :=
        mul_le_mul_of_nonneg_left (sum_inv_w_sqrt_le M) (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt (M : ℝ) := mul_comm _ _

private lemma sum_inv_k_four_thirds_le (M : ℕ) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ (4 / 3 : ℝ)) ≤ 4 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hstep (j : ℕ) (hj : 1 ≤ j) :
      (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ)) ≤
        3 * (1 / ((j : ℝ) ^ (1 / 3 : ℝ)) - 1 / (((j + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) := by
    let x : ℝ := ((j + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
    let y : ℝ := (j : ℝ) ^ (1 / 3 : ℝ)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos (by exact_mod_cast hj) _
    have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
    have hy_le_x : y ≤ x := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.le_succ j) (by norm_num)
    have hx3 : x ^ 3 = ((j + 1 : ℕ) : ℝ) := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hy3 : y ^ 3 = (j : ℝ) := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j)]
      norm_num
    have hx4 : ((j + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ) = x ^ 4 := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hx4]
    change 1 / (x ^ 4) ≤ 3 * (1 / y - 1 / x)
    have hdiff_cub : (x - y) * (x ^ 2 + x * y + y ^ 2) = 1 := by
      have : (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 := by ring
      rw [this, hx3, hy3]; push_cast; ring
    have hrhs : 3 * (1 / y - 1 / x) = 3 * (x - y) / (y * x) := by
      field_simp [hy_pos.ne', hx_pos.ne']
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hquad_le : x ^ 2 + x * y + y ^ 2 ≤ 3 * x ^ 2 := by
      nlinarith only [hy_pos, hx_pos, hy_le_x]
    have hyx_le : y * x ≤ x ^ 2 := by nlinarith only [hy_pos, hx_pos, hy_le_x]
    have hprod_le : (y * x) * (x ^ 2 + x * y + y ^ 2) ≤ 3 * x ^ 4 := by
      calc (y * x) * (x ^ 2 + x * y + y ^ 2)
          ≤ (x ^ 2) * (3 * x ^ 2) := mul_le_mul hyx_le hquad_le (by positivity) (by positivity)
        _ = 3 * x ^ 4 := by ring
    have h1 : y * x ≤ 3 * (x - y) * x ^ 4 := by
      calc y * x = ((y * x) * (x ^ 2 + x * y + y ^ 2)) * (x - y) := by
            calc y * x = y * x * ((x - y) * (x ^ 2 + x * y + y ^ 2)) := by rw [hdiff_cub, mul_one]
              _ = ((y * x) * (x ^ 2 + x * y + y ^ 2)) * (x - y) := by ring
        _ ≤ (3 * x ^ 4) * (x - y) := mul_le_mul_of_nonneg_right hprod_le (sub_nonneg.mpr hy_le_x)
        _ = 3 * (x - y) * x ^ 4 := by ring
    linarith only [h1]
  rcases M with _ | K
  · exact (hM0 rfl).elim
  have hsplit : Icc 1 (K + 1) = insert 1 ((Icc 1 K).image (· + 1)) := by
    ext k; simp only [mem_Icc, mem_insert, mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
  have hnot1 : (1 : ℕ) ∉ (Icc 1 K).image (· + 1) := by
    simp only [mem_image, mem_Icc, not_exists, not_and]; omega
  rw [hsplit, sum_insert hnot1, sum_image (fun a _ b _ h => Nat.succ.inj h)]
  have hfirst : (1 : ℝ) / (((1 : ℕ) : ℝ) ^ (4 / 3 : ℝ)) = 1 := by simp
  rw [hfirst]
  have htel : ∑ j ∈ Icc 1 K,
      3 * (1 / ((j : ℝ) ^ (1 / 3 : ℝ)) - 1 / (((j + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤ 3 := by
    have hIcc : Icc 1 K = (range K).image (· + 1) := by
      ext j; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨j - 1, by omega, by omega⟩, fun ⟨i, hi, hij⟩ => ⟨by omega, by omega⟩⟩
    rw [hIcc, sum_image (fun a _ b _ h => Nat.succ.inj h), ← mul_sum]
    let g (i : ℕ) : ℝ := -(1 / (((i + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)))
    have hfg (i : ℕ) :
        1 / (((i + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) - 1 / (((i + 1 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) =
          g (i + 1) - g i := by dsimp [g]; ring
    simp_rw [hfg]
    rw [Finset.sum_range_sub g K]
    dsimp [g]
    have hnn : 0 ≤ 1 / (((K + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by positivity
    have hg0 : (((0 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = 1 := by simp
    rw [hg0]
    linarith only [hnn]
  have hle_sum := sum_le_sum fun j (hj : j ∈ Icc 1 K) => hstep j (mem_Icc.mp hj).1
  linarith only [hle_sum, htel]

private lemma card_threeFull_le {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ M : ℕ, 1 ≤ M →
      (#((Icc (1 : ℕ) M).filter fun n : ℕ => IsMFull 3 (n : ℤ)) : ℝ) ≤
        C₃ * (M : ℝ) ^ (1 / 3 + θ) := by
  obtain ⟨C_div, hC_div1, hdiv⟩ := card_divisors_le_rpow hθ
  refine ⟨4 * C_div, by linarith, fun M hM => ?_⟩
  let S : Finset ℕ := (Icc (1 : ℕ) M).filter fun n : ℕ => IsMFull 3 (n : ℤ)
  let ψ (n : ℕ) : (ℕ × ℕ) × ℕ := ((threeFullA n * threeFullB n, threeFullA n), threeFullC n)
  have hinj : Set.InjOn ψ S := by
    intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨hI₁, hm₁⟩ := mem_filter.mp hn₁
    obtain ⟨hI₂, hm₂⟩ := mem_filter.mp hn₂
    obtain ⟨hA₁, _, _, hfac₁⟩ := threeFull_decomp (mem_Icc.mp hI₁).1 hm₁
    obtain ⟨_, _, _, hfac₂⟩ := threeFull_decomp (mem_Icc.mp hI₂).1 hm₂
    have hk_eq : threeFullA n₁ * threeFullB n₁ = threeFullA n₂ * threeFullB n₂ :=
      congrArg (fun p => p.1.1) heq
    have hA_eq : threeFullA n₁ = threeFullA n₂ := congrArg (fun p => p.1.2) heq
    have hC_eq : threeFullC n₁ = threeFullC n₂ := congrArg Prod.snd heq
    have hB_eq : threeFullB n₁ = threeFullB n₂ := by
      rw [hA_eq] at hk_eq hA₁
      exact Nat.eq_of_mul_eq_mul_left hA₁ hk_eq
    rw [← hfac₁, ← hfac₂, hA_eq, hB_eq, hC_eq]
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    (Icc 1 M).biUnion fun k =>
      k.divisors.biUnion fun a =>
        (Icc 1 ⌊((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))⌋₊).image fun c => ((k, a), c)
  have hsub : S.image ψ ⊆ T := by
    intro tr htr
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp htr
    obtain ⟨hIn, hmn⟩ := mem_filter.mp hnS
    obtain ⟨hn1, hnM⟩ := mem_Icc.mp hIn
    obtain ⟨hA, hB, hC, hfac⟩ := threeFull_decomp hn1 hmn
    let k : ℕ := threeFullA n * threeFullB n
    have hk1 : 1 ≤ k := Nat.mul_pos hA hB
    have hk4_c3 : k ^ 4 * (threeFullC n) ^ 3 ≤ M := by
      have hB45 : (threeFullB n) ^ 4 ≤ (threeFullB n) ^ 5 :=
        Nat.pow_le_pow_right hB (by decide)
      calc k ^ 4 * (threeFullC n) ^ 3
          = (threeFullA n) ^ 4 * (threeFullB n) ^ 4 * (threeFullC n) ^ 3 := by dsimp [k]; ring
        _ ≤ (threeFullA n) ^ 4 * (threeFullB n) ^ 5 * (threeFullC n) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB45)
        _ = n := hfac
        _ ≤ M := hnM
    have hk_le_M : k ≤ M := by
      calc k ≤ k ^ 4 := Nat.le_self_pow (by decide) k
        _ ≤ k ^ 4 * (threeFullC n) ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hC 3)
        _ ≤ M := hk4_c3
    have ha_div : threeFullA n ∈ k.divisors :=
      Nat.mem_divisors.mpr ⟨⟨threeFullB n, rfl⟩, by omega⟩
    have hc_le : threeFullC n ≤ ⌊((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))⌋₊ := by
      apply Nat.le_floor
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ (4 / 3 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hk1) _
      rw [le_div_iff₀ hk_pos]
      have h1 : (((k ^ 4 * (threeFullC n) ^ 3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk4_c3) (by norm_num)
      have h2 : (((k ^ 4 * (threeFullC n) ^ 3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) =
          (threeFullC n : ℝ) * (k : ℝ) ^ (4 / 3 : ℝ) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 4,
          ← Real.rpow_natCast (threeFullC n : ℝ) 3,
          ← Real.rpow_mul (Nat.cast_nonneg k), ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
        ring
      rwa [h2] at h1
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk1, hk_le_M⟩,
      mem_biUnion.mpr ⟨threeFullA n, ha_div,
        mem_image.mpr ⟨threeFullC n, mem_Icc.mpr ⟨hC, hc_le⟩, rfl⟩⟩⟩
  have hcard_S : #S ≤ #T := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hcard_T : (#T : ℝ) ≤
      (C_div * (M : ℝ) ^ θ * (M : ℝ) ^ (1 / 3 : ℝ)) *
        ∑ k ∈ Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ (4 / 3 : ℝ)) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hkM⟩ := mem_Icc.mp hk
    have hinner : (#(k.divisors.biUnion fun a =>
        (Icc 1 ⌊((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))⌋₊).image fun c => ((k, a), c)) : ℝ) ≤
          (k.divisors.card : ℝ) * (((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      have hterm_a : ∀ a ∈ k.divisors,
          (#((Icc 1 ⌊((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))⌋₊).image fun c => ((k, a), c)) : ℝ) ≤
            ((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ)) := by
        intro a _
        have h1 : #((Icc 1 ⌊((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))⌋₊).image
            fun c => ((k, a), c)) ≤
            ⌊((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))⌋₊ := card_image_le.trans (by simp)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      refine (sum_le_sum hterm_a).trans ?_
      simp
    have hdiv_k : (k.divisors.card : ℝ) ≤ C_div * (M : ℝ) ^ θ :=
      (hdiv k hk1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hkM) hθ.le) (by linarith))
    calc (#(k.divisors.biUnion _) : ℝ)
        ≤ (k.divisors.card : ℝ) * (((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))) := hinner
      _ ≤ (C_div * (M : ℝ) ^ θ) * (((M : ℝ) ^ (1 / 3 : ℝ)) / ((k : ℝ) ^ (4 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right hdiv_k (by positivity)
      _ = C_div * (M : ℝ) ^ θ * (M : ℝ) ^ (1 / 3 : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ (4 / 3 : ℝ))) := by
          ring
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (#S : ℝ) ≤ (#T : ℝ) := Nat.cast_le.mpr hcard_S
    _ ≤ (C_div * (M : ℝ) ^ θ * (M : ℝ) ^ (1 / 3 : ℝ)) * 4 :=
        hcard_T.trans (mul_le_mul_of_nonneg_left (sum_inv_k_four_thirds_le M) (by positivity))
    _ = 4 * C_div * ((M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ θ) := by ring
    _ = 4 * C_div * (M : ℝ) ^ (1 / 3 + θ) := by rw [Real.rpow_add hM_pos]

private lemma int_vec3_mulHeight_le (U V W : ℤ) (hW : W ≠ 0) :
    Height.mulHeight ![(U : ℚ) / (W : ℚ), (V : ℚ) / (W : ℚ), 1] ≤
      max (max (|(U : ℝ)|) (|(V : ℝ)|)) (|(W : ℝ)|) := by
  let u : Fin 3 → ℤ := ![U, V, W]
  let g_nat : ℕ := (univ : Finset (Fin 3)).gcd (fun i => (u i).natAbs)
  have hg_pos_nat : 0 < g_nat := by
    by_contra hnp
    have hg0 : g_nat = 0 := by omega
    have hdvd : g_nat ∣ (u 2).natAbs := Finset.gcd_dvd (mem_univ 2)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hW hdvd
  let g : ℤ := (g_nat : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hg_pos_nat
  have hg_dvd (i : Fin 3) : g ∣ u i :=
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (mem_univ i))
  let w : Fin 3 → ℤ := fun i => u i / g
  have huw (i : Fin 3) : u i = g * w i := (Int.mul_ediv_cancel' (hg_dvd i)).symm
  have hw_gcd : (univ : Finset (Fin 3)).gcd w = 1 := by
    let h_nat : ℕ := ((univ : Finset (Fin 3)).gcd w).natAbs
    have hgh : g_nat * h_nat ∣ g_nat := by
      refine Finset.dvd_gcd fun i _ => ?_
      have hw_dvd : h_nat ∣ (w i).natAbs :=
        Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (mem_univ i))
      have hu_abs : (u i).natAbs = g_nat * (w i).natAbs := by
        rw [huw i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hu_abs]
      exact Nat.mul_dvd_mul_left g_nat hw_dvd
    have hh_le1 : h_nat ≤ 1 := by
      have := Nat.le_of_dvd hg_pos_nat hgh
      nlinarith only [this, hg_pos_nat]
    have hh_ne0 : h_nat ≠ 0 := by
      intro hh0
      have hgcd0 : (univ : Finset (Fin 3)).gcd w = 0 := Int.natAbs_eq_zero.mp hh0
      have hdvd0 : (univ : Finset (Fin 3)).gcd w ∣ w 2 := Finset.gcd_dvd (mem_univ 2)
      rw [hgcd0, zero_dvd_iff] at hdvd0
      have hu2 : u 2 = 0 := by rw [huw 2, hdvd0, mul_zero]
      exact hW hu2
    have hh_eq1 : h_nat = 1 := by omega
    have hu_unit : IsUnit ((univ : Finset (Fin 3)).gcd w) :=
      Int.isUnit_iff_natAbs_eq.mpr hh_eq1
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu_unit]
  have hWQ : (W : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hW
  have hgQ : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg_pos.ne'
  let t : ℚ := (W : ℚ) / (g : ℚ)
  have ht_ne : t ≠ 0 := div_ne_zero hWQ hgQ
  have hw_smul : (fun i => (w i : ℚ)) = t • ![(U : ℚ) / (W : ℚ), (V : ℚ) / (W : ℚ), 1] := by
    ext i
    dsimp [t]
    have h1 : (g : ℚ) * (w i : ℚ) = (u i : ℚ) := by rw [huw i]; push_cast; rfl
    fin_cases i
    · dsimp [u] at h1 ⊢; field_simp [hWQ, hgQ]; linarith only [h1]
    · dsimp [u] at h1 ⊢; field_simp [hWQ, hgQ]; linarith only [h1]
    · dsimp [u] at h1 ⊢; field_simp [hWQ, hgQ]; linarith only [h1]
  have hH_eq : Height.mulHeight ![(U : ℚ) / (W : ℚ), (V : ℚ) / (W : ℚ), 1] =
      ((⨆ i, |w i| : ℤ) : ℝ) := by
    rw [← Height.mulHeight_smul_eq_mulHeight _ ht_ne, ← hw_smul]
    simpa [Function.comp_def] using Rat.mulHeight_eq_max_abs_of_gcd_eq_one hw_gcd
  rw [hH_eq]
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin 3 => |w i|)
  rw [← hi₀]
  have hw_le_u : ((|w i₀| : ℤ) : ℝ) ≤ |(u i₀ : ℝ)| := by
    have hnat : (w i₀).natAbs ≤ (u i₀).natAbs := by
      rw [huw i₀, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ hg_pos_nat
    have hZ : |w i₀| ≤ |u i₀| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hnat
    have hcast : ((|w i₀| : ℤ) : ℝ) ≤ ((|u i₀| : ℤ) : ℝ) := by exact_mod_cast hZ
    simpa only [Int.cast_abs] using hcast
  refine hw_le_u.trans ?_
  fin_cases i₀
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _


private lemma isMFull_natAbs {m : ℕ} {z : ℤ} (h : IsMFull m z) :
    IsMFull m (z.natAbs : ℤ) := by
  intro p hp hdvd
  exact Int.dvd_natAbs.mpr (h p hp (Int.dvd_natAbs.mp hdvd))

private lemma int_cast_abs_le_of_natAbs {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) :
    |(z : ℝ)| ≤ (N : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

private lemma card_le_mul_card_image_local {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (k : ℕ)
    (hfib : ∀ y ∈ S.image f, #(S.filter fun x => f x = y) ≤ k) :
    #S ≤ k * #(S.image f) := by
  rw [Finset.card_eq_sum_card_image f S]
  calc ∑ y ∈ S.image f, #(S.filter fun x => f x = y)
      ≤ ∑ _ ∈ S.image f, k := sum_le_sum hfib
    _ = #(S.image f) * k := by simp
    _ = k * #(S.image f) := mul_comm _ _

/-- Curve-uniform Weierstrass fiber bound for Cayley's Mordell curve
`Y² = X³ - 432 D_f e²` controlling `binF(u, v) = e · c³` (`D_f ≠ 0`, `e ≠ 0`). -/
private lemma mordell_twist_fiber_bound {F : CubicForm} (h : F.IsHomogeneous 3)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (B : ℕ), 1 ≤ B →
        ∀ (e₁ e₂ : PointP2), SmallP2 (8 * B) e₁ → SmallP2 (2 * B) e₂ →
          ∀ (e : ℤ), e ≠ 0 →
            binDiscr (binCoeff F e₁ e₂ 3) (binCoeff F e₁ e₂ 2)
              (binCoeff F e₁ e₂ 1) (binCoeff F e₁ e₂ 0) ≠ 0 →
            ∀ (S : Finset PointP2), ProjectiveSeparatedP2 S →
              (∀ x ∈ S, x ≠ 0 ∧ SmallP2 B x) →
              ∀ (uFn vFn cFn : PointP2 → ℤ),
                (∀ x ∈ S, x = (fun i => uFn x * e₁ i + vFn x * e₂ i) ∧
                  (uFn x).natAbs ≤ 2 * B ∧ (vFn x).natAbs ≤ 8 * B ∧
                  cFn x ≠ 0 ∧ eval x F = e * (cFn x) ^ 3) →
                (#S : ℝ) ≤ C₁ * (B : ℝ) ^ (12 * θ) := by
  obtain ⟨C_W, hCW_pos, hW_unif⟩ := weierstrass_uniform_rational_points_le hθ
  let M_F : ℝ := ((cubicSumCoeff F + 1 : ℕ) : ℝ)
  let C_H₁ : ℝ := 688 * (2000 * M_F) ^ 3 * (8 : ℝ) ^ 3
  have hCH₁_ge1 : 1 ≤ C_H₁ := by
    have h1 : (1 : ℝ) ≤ M_F := by dsimp [M_F]; exact_mod_cast Nat.succ_pos _
    have h2 : (1 : ℝ) ≤ (2000 * M_F) ^ 3 := one_le_pow₀ (by linarith)
    dsimp [C_H₁]; linarith
  let C₁ : ℝ := max 1 (3 * C_W * C_H₁ ^ θ)
  refine ⟨C₁, le_max_left _ _, fun B hB e₁ e₂ he₁ he₂ e he hDf S hsep hS_sm uFn vFn cFn hS_uv => ?_⟩
  let c₃ := binCoeff F e₁ e₂ 3
  let c₂ := binCoeff F e₁ e₂ 2
  let c₁ := binCoeff F e₁ e₂ 1
  let c₀ := binCoeff F e₁ e₂ 0
  let Df := binDiscr c₃ c₂ c₁ c₀
  change Df ≠ 0 at hDf
  let W₁ : WeierstrassCurve ℚ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := ((-432 * Df * e ^ 2 : ℤ) : ℚ) }
  have hW₁_Δ : W₁.Δ = ((-80621568 * Df ^ 2 * e ^ 4 : ℤ) : ℚ) := by
    dsimp [W₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast; ring
  have hW₁_ell : W₁.IsElliptic :=
    (WeierstrassCurve.isElliptic_iff W₁).mpr (isUnit_iff_ne_zero.mpr (by
      rw [hW₁_Δ]
      exact Int.cast_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hDf)) (pow_ne_zero 4 he))))
  have : W₁.IsElliptic := hW₁_ell
  let U₁ (x : PointP2) : ℤ := 4 * cFn x * binHess c₃ c₂ c₁ c₀ (uFn x) (vFn x)
  let V₁ (x : PointP2) : ℤ := 4 * binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x)
  let W₁_den (x : PointP2) : ℤ := (cFn x) ^ 3
  let X₁ (x : PointP2) : ℚ := (U₁ x : ℚ) / (W₁_den x : ℚ)
  let Y₁ (x : PointP2) : ℚ := (V₁ x : ℚ) / (W₁_den x : ℚ)
  have hf_bin (x : PointP2) (hx : x ∈ S) :
      binF c₃ c₂ c₁ c₀ (uFn x) (vFn x) = e * (cFn x) ^ 3 := by
    obtain ⟨hx_eq, _, _, _, hfeq⟩ := hS_uv x hx
    have hbin := binCubic_eval_int h e₁ e₂ (uFn x) (vFn x)
    rw [← hx_eq, hfeq] at hbin
    exact hbin.symm
  have hns₁ (x : PointP2) (hx : x ∈ S) : W₁.toAffine.Nonsingular (X₁ x) (Y₁ x) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    have hcFnQ : (cFn x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hS_uv x hx).2.2.2.1
    have hsyz := cayley_syzygy c₃ c₂ c₁ c₀ (uFn x) (vFn x)
    rw [hf_bin x hx] at hsyz
    have hsyzQ : ((binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℚ) ^ 2 -
        4 * (binHess c₃ c₂ c₁ c₀ (uFn x) (vFn x) : ℚ) ^ 3 +
        27 * (Df : ℚ) * ((e : ℚ) * (cFn x : ℚ) ^ 3) ^ 2) = 0 := by exact_mod_cast hsyz
    dsimp [W₁, X₁, Y₁, U₁, V₁, W₁_den]
    simp only [zero_mul, add_zero]
    push_cast
    field_simp [hcFnQ]
    linear_combination 16 * hsyzQ
  let ptFn (x : PointP2) : W₁.toAffine.Point :=
    if hx : x ∈ S then WeierstrassCurve.Affine.Point.some _ _ (hns₁ x hx) else 0
  let H₁ : ℝ := C_H₁ * (B : ℝ) ^ 12
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hH₁_ge1 : 1 ≤ H₁ := by
    dsimp [H₁]
    exact one_le_mul_of_one_le_of_one_le hCH₁_ge1 (one_le_pow₀ hB_ge1)
  have hpt_H : ∀ P ∈ S.image ptFn, weierstrassProjectiveHeight P ≤ H₁ := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hP
    simp only [ptFn, hx, ↓reduceDIte, weierstrassProjectiveHeight, X₁, Y₁]
    have hWden_ne : W₁_den x ≠ 0 := pow_ne_zero 3 (hS_uv x hx).2.2.2.1
    refine (int_vec3_mulHeight_le (U₁ x) (V₁ x) (W₁_den x) hWden_ne).trans ?_
    let K_cN : ℕ := 2000 * (cubicSumCoeff F + 1) * B ^ 3
    let K_uN : ℕ := 8 * B
    have hKcN_pos : 1 ≤ K_cN :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (pow_pos hB 3)
    have hKuN_pos : 1 ≤ K_uN := Nat.mul_pos (by decide) hB
    have hc_nat_le (k : Fin 4) : (binCoeff F e₁ e₂ k.val).natAbs ≤ K_cN :=
      (binCoeff_natAbs_le h he₁ he₂ k).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    have hc₃_n : c₃.natAbs ≤ K_cN := hc_nat_le 3
    have hc₂_n : c₂.natAbs ≤ K_cN := hc_nat_le 2
    have hc₁_n : c₁.natAbs ≤ K_cN := hc_nat_le 1
    have hc₀_n : c₀.natAbs ≤ K_cN := hc_nat_le 0
    obtain ⟨_, hu_le, hv_le, hc_ne, hfeq⟩ := hS_uv x hx
    have hu_n : (uFn x).natAbs ≤ K_uN := hu_le.trans (Nat.mul_le_mul_right B (by decide))
    have hv_n : (vFn x).natAbs ≤ K_uN := hv_le
    have hc3_nat : ((cFn x).natAbs) ^ 3 ≤ K_cN := by
      have he_pos : 1 ≤ e.natAbs := Int.natAbs_pos.mpr he
      have hprod : ((cFn x).natAbs) ^ 3 ≤ (e * (cFn x) ^ 3).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_left _ he_pos
      rw [← hfeq] at hprod
      refine hprod.trans ((eval_cubic_natAbs_le h (hS_sm x hx).2).trans ?_)
      dsimp [K_cN]
      calc cubicSumCoeff F * B ^ 3 ≤ 1 * (cubicSumCoeff F + 1) * B ^ 3 := by
            rw [one_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ 2000 * (cubicSumCoeff F + 1) * B ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hc_n : (cFn x).natAbs ≤ K_cN :=
      (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hc3_nat
    have hA₂_n : (hessA₂ c₃ c₂ c₁).natAbs ≤ 4 * K_cN ^ 2 := by
      dsimp [hessA₂]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]
      have h1 : c₂.natAbs ^ 2 ≤ K_cN ^ 2 := Nat.pow_le_pow_left hc₂_n 2
      have h2 : 3 * c₃.natAbs * c₁.natAbs ≤ 3 * K_cN ^ 2 := by
        rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hc₃_n) hc₁_n
      omega
    have hA₁_n : (hessA₁ c₃ c₂ c₁ c₀).natAbs ≤ 10 * K_cN ^ 2 := by
      dsimp [hessA₁]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, show (9 : ℤ).natAbs = 9 from rfl]
      have h1 : c₂.natAbs * c₁.natAbs ≤ K_cN ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc₂_n hc₁_n
      have h2 : 9 * c₃.natAbs * c₀.natAbs ≤ 9 * K_cN ^ 2 := by
        rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 9 hc₃_n) hc₀_n
      omega
    have hA₀_n : (hessA₀ c₂ c₁ c₀).natAbs ≤ 4 * K_cN ^ 2 := by
      dsimp [hessA₀]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]
      have h1 : c₁.natAbs ^ 2 ≤ K_cN ^ 2 := Nat.pow_le_pow_left hc₁_n 2
      have h2 : 3 * c₂.natAbs * c₀.natAbs ≤ 3 * K_cN ^ 2 := by
        rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hc₂_n) hc₀_n
      omega
    have hHess_n : (binHess c₃ c₂ c₁ c₀ (uFn x) (vFn x)).natAbs ≤ 18 * K_cN ^ 2 * K_uN ^ 2 := by
      dsimp [binHess]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) |>.trans ?_
      have p1 : (hessA₂ c₃ c₂ c₁ * (uFn x) ^ 2).natAbs ≤ 4 * K_cN ^ 2 * K_uN ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul hA₂_n (Nat.pow_le_pow_left hu_n 2)
      have p2 : (hessA₁ c₃ c₂ c₁ c₀ * uFn x * vFn x).natAbs ≤ 10 * K_cN ^ 2 * K_uN ^ 2 := by
        rw [mul_assoc, Int.natAbs_mul, Int.natAbs_mul, sq K_uN]
        exact Nat.mul_le_mul hA₁_n (Nat.mul_le_mul hu_n hv_n)
      have p3 : (hessA₀ c₂ c₁ c₀ * (vFn x) ^ 2).natAbs ≤ 4 * K_cN ^ 2 * K_uN ^ 2 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul hA₀_n (Nat.pow_le_pow_left hv_n 2)
      linarith only [p1, p2, p3]
    have hmon3_n (a b d : ℕ) (ha : a ≤ K_cN) (hb : b ≤ K_cN) (hd : d ≤ K_cN) :
        a * b * d ≤ K_cN ^ 3 := by
      calc a * b * d ≤ K_cN * K_cN * K_cN :=
            Nat.mul_le_mul (Nat.mul_le_mul ha hb) hd
        _ = K_cN ^ 3 := by ring
    have huv3_n (a b d : ℕ) (ha : a ≤ K_uN) (hb : b ≤ K_uN) (hd : d ≤ K_uN) :
        a * b * d ≤ K_uN ^ 3 := by
      calc a * b * d ≤ K_uN * K_uN * K_uN :=
            Nat.mul_le_mul (Nat.mul_le_mul ha hb) hd
        _ = K_uN ^ 3 := by ring
    have hJ₃_n : (jacJ₃ c₃ c₂ c₁ c₀).natAbs ≤ 38 * K_cN ^ 3 := by
      dsimp [jacJ₃]
      refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) |>.trans ?_
      have t1 : (-2 * c₂ ^ 3).natAbs ≤ 2 * K_cN ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, show (-2 : ℤ).natAbs = 2 from rfl]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc₂_n 3)
      have t2 : (9 * c₃ * c₂ * c₁).natAbs ≤ 9 * K_cN ^ 3 := by
        rw [show 9 * c₃ * c₂ * c₁ = 9 * (c₃ * c₂ * c₁) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (9 : ℤ).natAbs = 9 from rfl]
        exact Nat.mul_le_mul_left 9 (hmon3_n _ _ _ hc₃_n hc₂_n hc₁_n)
      have t3 : (27 * c₃ ^ 2 * c₀).natAbs ≤ 27 * K_cN ^ 3 := by
        rw [show 27 * c₃ ^ 2 * c₀ = 27 * (c₃ * c₃ * c₀) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (27 : ℤ).natAbs = 27 from rfl]
        exact Nat.mul_le_mul_left 27 (hmon3_n _ _ _ hc₃_n hc₃_n hc₀_n)
      omega
    have hJ₂_n : (jacJ₂ c₃ c₂ c₁ c₀).natAbs ≤ 48 * K_cN ^ 3 := by
      dsimp [jacJ₂]
      refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) |>.trans ?_
      have t1 : (-3 * c₂ ^ 2 * c₁).natAbs ≤ 3 * K_cN ^ 3 := by
        rw [show -3 * c₂ ^ 2 * c₁ = (-3) * (c₂ * c₂ * c₁) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (-3 : ℤ).natAbs = 3 from rfl]
        exact Nat.mul_le_mul_left 3 (hmon3_n _ _ _ hc₂_n hc₂_n hc₁_n)
      have t2 : (18 * c₃ * c₁ ^ 2).natAbs ≤ 18 * K_cN ^ 3 := by
        rw [show 18 * c₃ * c₁ ^ 2 = 18 * (c₃ * c₁ * c₁) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (18 : ℤ).natAbs = 18 from rfl]
        exact Nat.mul_le_mul_left 18 (hmon3_n _ _ _ hc₃_n hc₁_n hc₁_n)
      have t3 : (27 * c₃ * c₂ * c₀).natAbs ≤ 27 * K_cN ^ 3 := by
        rw [show 27 * c₃ * c₂ * c₀ = 27 * (c₃ * c₂ * c₀) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (27 : ℤ).natAbs = 27 from rfl]
        exact Nat.mul_le_mul_left 27 (hmon3_n _ _ _ hc₃_n hc₂_n hc₀_n)
      omega
    have hJ₁_n : (jacJ₁ c₃ c₂ c₁ c₀).natAbs ≤ 48 * K_cN ^ 3 := by
      dsimp [jacJ₁]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) |>.trans ?_
      have t1 : (3 * c₂ * c₁ ^ 2).natAbs ≤ 3 * K_cN ^ 3 := by
        rw [show 3 * c₂ * c₁ ^ 2 = 3 * (c₂ * c₁ * c₁) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]
        exact Nat.mul_le_mul_left 3 (hmon3_n _ _ _ hc₂_n hc₁_n hc₁_n)
      have t2 : (18 * c₂ ^ 2 * c₀).natAbs ≤ 18 * K_cN ^ 3 := by
        rw [show 18 * c₂ ^ 2 * c₀ = 18 * (c₂ * c₂ * c₀) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (18 : ℤ).natAbs = 18 from rfl]
        exact Nat.mul_le_mul_left 18 (hmon3_n _ _ _ hc₂_n hc₂_n hc₀_n)
      have t3 : (27 * c₃ * c₁ * c₀).natAbs ≤ 27 * K_cN ^ 3 := by
        rw [show 27 * c₃ * c₁ * c₀ = 27 * (c₃ * c₁ * c₀) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (27 : ℤ).natAbs = 27 from rfl]
        exact Nat.mul_le_mul_left 27 (hmon3_n _ _ _ hc₃_n hc₁_n hc₀_n)
      omega
    have hJ₀_n : (jacJ₀ c₃ c₂ c₁ c₀).natAbs ≤ 38 * K_cN ^ 3 := by
      dsimp [jacJ₀]
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) |>.trans ?_
      have t1 : (2 * c₁ ^ 3).natAbs ≤ 2 * K_cN ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc₁_n 3)
      have t2 : (9 * c₂ * c₁ * c₀).natAbs ≤ 9 * K_cN ^ 3 := by
        rw [show 9 * c₂ * c₁ * c₀ = 9 * (c₂ * c₁ * c₀) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (9 : ℤ).natAbs = 9 from rfl]
        exact Nat.mul_le_mul_left 9 (hmon3_n _ _ _ hc₂_n hc₁_n hc₀_n)
      have t3 : (27 * c₃ * c₀ ^ 2).natAbs ≤ 27 * K_cN ^ 3 := by
        rw [show 27 * c₃ * c₀ ^ 2 = 27 * (c₃ * c₀ * c₀) by ring, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul, show (27 : ℤ).natAbs = 27 from rfl]
        exact Nat.mul_le_mul_left 27 (hmon3_n _ _ _ hc₃_n hc₀_n hc₀_n)
      omega
    have hJac_n : (binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x)).natAbs ≤ 172 * K_cN ^ 3 * K_uN ^ 3 := by
      dsimp [binJac]
      refine (Int.natAbs_add_le _ _).trans
        (Nat.add_le_add_right
          ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)) _) |>.trans ?_
      have p3 : (jacJ₃ c₃ c₂ c₁ c₀ * (uFn x) ^ 3).natAbs ≤ 38 * K_cN ^ 3 * K_uN ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul hJ₃_n (Nat.pow_le_pow_left hu_n 3)
      have p2 : (jacJ₂ c₃ c₂ c₁ c₀ * (uFn x) ^ 2 * vFn x).natAbs ≤ 48 * K_cN ^ 3 * K_uN ^ 3 := by
        rw [mul_assoc, Int.natAbs_mul, show (uFn x) ^ 2 * vFn x = uFn x * uFn x * vFn x by ring,
          Int.natAbs_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul hJ₂_n (huv3_n _ _ _ hu_n hu_n hv_n)
      have p1 : (jacJ₁ c₃ c₂ c₁ c₀ * uFn x * (vFn x) ^ 2).natAbs ≤ 48 * K_cN ^ 3 * K_uN ^ 3 := by
        rw [mul_assoc, Int.natAbs_mul, show uFn x * (vFn x) ^ 2 = uFn x * vFn x * vFn x by ring,
          Int.natAbs_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul hJ₁_n (huv3_n _ _ _ hu_n hv_n hv_n)
      have p0 : (jacJ₀ c₃ c₂ c₁ c₀ * (vFn x) ^ 3).natAbs ≤ 38 * K_cN ^ 3 * K_uN ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul hJ₀_n (Nat.pow_le_pow_left hv_n 3)
      linarith only [p3, p2, p1, p0]
    have hU₁_n : (U₁ x).natAbs ≤ 688 * K_cN ^ 3 * K_uN ^ 3 := by
      dsimp [U₁]
      rw [mul_assoc, Int.natAbs_mul, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
      have hKu2_3 : K_uN ^ 2 ≤ K_uN ^ 3 := Nat.pow_le_pow_right hKuN_pos (by decide)
      calc 4 * ((cFn x).natAbs * (binHess c₃ c₂ c₁ c₀ (uFn x) (vFn x)).natAbs)
          ≤ 4 * (K_cN * (18 * K_cN ^ 2 * K_uN ^ 3)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul hc_n
              (hHess_n.trans (Nat.mul_le_mul_left _ hKu2_3)))
        _ = 72 * K_cN ^ 3 * K_uN ^ 3 := by ring
        _ ≤ 688 * K_cN ^ 3 * K_uN ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hV₁_n : (V₁ x).natAbs ≤ 688 * K_cN ^ 3 * K_uN ^ 3 := by
      dsimp [V₁]
      rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
      calc 4 * (binJac c₃ c₂ c₁ c₀ (uFn x) (vFn x)).natAbs
          ≤ 4 * (172 * K_cN ^ 3 * K_uN ^ 3) := Nat.mul_le_mul_left 4 hJac_n
        _ = 688 * K_cN ^ 3 * K_uN ^ 3 := by ring
    have hW₁_n : (W₁_den x).natAbs ≤ 688 * K_cN ^ 3 * K_uN ^ 3 := by
      dsimp [W₁_den]
      rw [Int.natAbs_pow]
      have h1 : K_cN ≤ K_cN ^ 3 := Nat.le_self_pow (by decide) _
      calc (cFn x).natAbs ^ 3 ≤ K_cN ^ 3 := hc3_nat.trans h1
        _ ≤ 1 * K_cN ^ 3 * K_uN ^ 3 := by
            rw [one_mul]; exact Nat.le_mul_of_pos_right _ (pow_pos hKuN_pos 3)
        _ ≤ 688 * K_cN ^ 3 * K_uN ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hH₁_eq : ((688 * K_cN ^ 3 * K_uN ^ 3 : ℕ) : ℝ) = H₁ := by
      dsimp [H₁, C_H₁, M_F, K_cN, K_uN]; push_cast; ring
    rw [← hH₁_eq]
    exact max_le
      (max_le (int_cast_abs_le_of_natAbs hU₁_n) (int_cast_abs_le_of_natAbs hV₁_n))
      (int_cast_abs_le_of_natAbs hW₁_n)
  have hfib_le3 : ∀ P ∈ S.image ptFn, #(S.filter fun x => ptFn x = P) ≤ 3 := by
    intro P hP
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hP
    let F_P := S.filter fun x => ptFn x = ptFn x₀
    refine binJac_fiber_card_le_three hDf he (Y₁ x₀)
      (fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => (hS_sm x (mem_filter.mp hx).1).1)
      uFn vFn cFn
      (fun x hx => (hS_uv x (mem_filter.mp hx).1).1)
      (fun x hx => (hS_uv x (mem_filter.mp hx).1).2.2.2.1)
      (fun x hx => hf_bin x (mem_filter.mp hx).1)
      fun x hx => ?_
    obtain ⟨hxS, hpt_eq⟩ := mem_filter.mp hx
    simp only [ptFn, hxS, hx₀, ↓reduceDIte] at hpt_eq
    have hinj := (WeierstrassCurve.Affine.Point.some.inj hpt_eq).2
    simpa [Y₁, V₁, W₁_den] using hinj
  have hcard_W := hW_unif W₁ H₁ hH₁_ge1 (S.image ptFn) hpt_H
  have hS_le : #S ≤ 3 * #(S.image ptFn) := card_le_mul_card_image_local S ptFn 3 hfib_le3
  have hH₁_rpow : H₁ ^ θ = C_H₁ ^ θ * (B : ℝ) ^ (12 * θ) := by
    dsimp [H₁]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (B : ℝ) 12, ← Real.rpow_mul (Nat.cast_nonneg B)]
    norm_num
  calc (#S : ℝ) ≤ (3 : ℝ) * (#(S.image ptFn) : ℝ) := by exact_mod_cast hS_le
    _ ≤ 3 * (C_W * H₁ ^ θ) := mul_le_mul_of_nonneg_left hcard_W (by norm_num)
    _ = (3 * C_W * C_H₁ ^ θ) * (B : ℝ) ^ (12 * θ) := by rw [hH₁_rpow]; ring
    _ ≤ C₁ * (B : ℝ) ^ (12 * θ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Curve-uniform Weierstrass fiber bound for the quadratic twist
`Y² = X³ + (w z) c₂ X² + (w z)² c₃ c₁ X + (w z)³ c₃² c₀` controlling
`binF(u, v) = w³ · y₀²` with `v = z · t² ≠ 0` (`c₃ ≠ 0`, `D_f ≠ 0`, `w ≠ 0`, `z ≠ 0`). -/
private lemma quad_twist_fiber_bound {F : CubicForm} (h : F.IsHomogeneous 3)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧
      ∀ (B : ℕ), 1 ≤ B →
        ∀ (e₁ e₂ : PointP2), SmallP2 (8 * B) e₁ → SmallP2 (2 * B) e₂ →
          binCoeff F e₁ e₂ 3 ≠ 0 →
          binDiscr (binCoeff F e₁ e₂ 3) (binCoeff F e₁ e₂ 2)
            (binCoeff F e₁ e₂ 1) (binCoeff F e₁ e₂ 0) ≠ 0 →
          ∀ (w_int z_int : ℤ), w_int ≠ 0 → w_int.natAbs ≤ B → z_int ≠ 0 →
            ∀ (S : Finset PointP2), ProjectiveSeparatedP2 S →
              (∀ x ∈ S, SmallP2 B x) →
              ∀ (uFn vFn yFn tFn : PointP2 → ℤ),
                (∀ x ∈ S, x = (fun i => uFn x * e₁ i + vFn x * e₂ i) ∧
                  (uFn x).natAbs ≤ 2 * B ∧ (vFn x).natAbs ≤ 8 * B ∧
                  vFn x = z_int * (tFn x) ^ 2 ∧ tFn x ≠ 0 ∧
                  eval x F = w_int ^ 3 * (yFn x) ^ 2) →
                (#S : ℝ) ≤ C₂ * (B : ℝ) ^ (9 * θ) := by
  obtain ⟨C_W, hCW_pos, hW_unif⟩ := weierstrass_uniform_rational_points_le hθ
  let M_F : ℝ := ((cubicSumCoeff F + 1 : ℕ) : ℝ)
  let C_H₂ : ℝ := 32000 * M_F ^ 2
  have hCH₂_ge1 : 1 ≤ C_H₂ := by
    have : (1 : ℝ) ≤ M_F := by dsimp [M_F]; exact_mod_cast Nat.succ_pos _
    dsimp [C_H₂]; nlinarith
  let C₂ : ℝ := max 1 (C_W * C_H₂ ^ θ)
  refine ⟨C₂, le_max_left _ _,
    fun B hB e₁ e₂ he₁ he₂ hc₃ hDf w_int z_int hw hw_le hz S hsep hS_sm uFn vFn yFn tFn hS_uv => ?_⟩
  let c₃ := binCoeff F e₁ e₂ 3
  let c₂ := binCoeff F e₁ e₂ 2
  let c₁ := binCoeff F e₁ e₂ 1
  let c₀ := binCoeff F e₁ e₂ 0
  let Df := binDiscr c₃ c₂ c₁ c₀
  change c₃ ≠ 0 at hc₃
  change Df ≠ 0 at hDf
  let m_tw : ℤ := w_int * z_int
  have hm_tw : m_tw ≠ 0 := mul_ne_zero hw hz
  let W₂ : WeierstrassCurve ℚ :=
    { a₁ := 0
      a₂ := ((m_tw * c₂ : ℤ) : ℚ)
      a₃ := 0
      a₄ := ((m_tw ^ 2 * c₃ * c₁ : ℤ) : ℚ)
      a₆ := ((m_tw ^ 3 * c₃ ^ 2 * c₀ : ℤ) : ℚ) }
  have hW₂_Δ : W₂.Δ = ((16 * c₃ ^ 2 * m_tw ^ 6 * Df : ℤ) : ℚ) := by
    dsimp [W₂, Df, binDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast; ring
  have hW₂_ell : W₂.IsElliptic :=
    (WeierstrassCurve.isElliptic_iff W₂).mpr (isUnit_iff_ne_zero.mpr (by
      rw [hW₂_Δ]
      exact Int.cast_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hc₃)) (pow_ne_zero 6 hm_tw)) hDf)))
  have : W₂.IsElliptic := hW₂_ell
  let U₂ (x : PointP2) : ℤ := w_int * c₃ * uFn x * tFn x
  let V₂ (x : PointP2) : ℤ := w_int ^ 3 * c₃ * yFn x
  let W₂_den (x : PointP2) : ℤ := (tFn x) ^ 3
  let X₂ (x : PointP2) : ℚ := (U₂ x : ℚ) / (W₂_den x : ℚ)
  let Y₂ (x : PointP2) : ℚ := (V₂ x : ℚ) / (W₂_den x : ℚ)
  have hns₂ (x : PointP2) (hx : x ∈ S) : W₂.toAffine.Nonsingular (X₂ x) (Y₂ x) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    obtain ⟨hx_eq, _, _, hv_eq, ht_ne, hfeq⟩ := hS_uv x hx
    have hbin := binCubic_eval_int h e₁ e₂ (uFn x) (vFn x)
    rw [← hx_eq, hfeq, hv_eq] at hbin
    have hbinQ : ((c₃ : ℚ) * (uFn x : ℚ) ^ 3 +
        (c₂ : ℚ) * (uFn x : ℚ) ^ 2 * ((z_int : ℚ) * (tFn x : ℚ) ^ 2) +
        (c₁ : ℚ) * (uFn x : ℚ) * ((z_int : ℚ) * (tFn x : ℚ) ^ 2) ^ 2 +
        (c₀ : ℚ) * ((z_int : ℚ) * (tFn x : ℚ) ^ 2) ^ 3) =
          (w_int : ℚ) ^ 3 * (yFn x : ℚ) ^ 2 := by exact_mod_cast hbin.symm
    have htFnQ : (tFn x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht_ne
    dsimp [W₂, X₂, Y₂, U₂, V₂, W₂_den, m_tw]
    simp only [zero_mul, add_zero]
    push_cast
    rw [div_pow, show ((w_int : ℚ) ^ 3 * (c₃ : ℚ) * (yFn x : ℚ)) ^ 2 =
      (w_int : ℚ) ^ 3 * (c₃ : ℚ) ^ 2 * ((w_int : ℚ) ^ 3 * (yFn x : ℚ) ^ 2) by ring, ← hbinQ]
    field_simp [htFnQ]
  let ptFn (x : PointP2) : W₂.toAffine.Point :=
    if hx : x ∈ S then WeierstrassCurve.Affine.Point.some _ _ (hns₂ x hx) else 0
  have hinj_pt : Set.InjOn ptFn S := by
    intro x₁ hx₁ x₂ hx₂ hpt
    have hx₁S : x₁ ∈ S := Finset.mem_coe.mp hx₁
    have hx₂S : x₂ ∈ S := Finset.mem_coe.mp hx₂
    simp only [ptFn, hx₁S, hx₂S, ↓reduceDIte] at hpt
    have hX_eq : X₂ x₁ = X₂ x₂ := (WeierstrassCurve.Affine.Point.some.inj hpt).1
    obtain ⟨hx₁_eq, _, _, hv₁_eq, ht₁_ne, _⟩ := hS_uv x₁ hx₁S
    obtain ⟨hx₂_eq, _, _, hv₂_eq, ht₂_ne, _⟩ := hS_uv x₂ hx₂S
    have ht₁Q : (tFn x₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht₁_ne
    have ht₂Q : (tFn x₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht₂_ne
    have hwQ : (w_int : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw
    have hc₃Q : (c₃ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₃
    have hzQ : (z_int : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hv₁_ne : (vFn x₁ : ℚ) ≠ 0 := by
      rw [hv₁_eq]; push_cast; exact mul_ne_zero hzQ (pow_ne_zero 2 ht₁Q)
    have hv₂_ne : (vFn x₂ : ℚ) ≠ 0 := by
      rw [hv₂_eq]; push_cast; exact mul_ne_zero hzQ (pow_ne_zero 2 ht₂Q)
    have huv_rel : (uFn x₁ : ℚ) * (vFn x₂ : ℚ) = (uFn x₂ : ℚ) * (vFn x₁ : ℚ) := by
      dsimp [X₂, U₂, W₂_den] at hX_eq
      push_cast at hX_eq
      rw [div_eq_div_iff (pow_ne_zero 3 ht₁Q) (pow_ne_zero 3 ht₂Q)] at hX_eq
      have h1 : ((w_int : ℚ) * (c₃ : ℚ) * (tFn x₁ : ℚ) * (tFn x₂ : ℚ)) *
          ((uFn x₁ : ℚ) * (tFn x₂ : ℚ) ^ 2 - (uFn x₂ : ℚ) * (tFn x₁ : ℚ) ^ 2) = 0 := by
        linear_combination hX_eq
      have h2 : (uFn x₁ : ℚ) * (tFn x₂ : ℚ) ^ 2 - (uFn x₂ : ℚ) * (tFn x₁ : ℚ) ^ 2 = 0 :=
        (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hwQ hc₃Q) ht₁Q) ht₂Q)
      rw [hv₁_eq, hv₂_eq]; push_cast
      linear_combination (z_int : ℚ) * h2
    apply hsep x₁ hx₁S x₂ hx₂S
    refine ⟨(vFn x₁ : ℚ) / (vFn x₂ : ℚ), div_ne_zero hv₁_ne hv₂_ne, fun i => ?_⟩
    rw [congrFun hx₁_eq i, congrFun hx₂_eq i]; push_cast
    field_simp [hv₂_ne]
    linear_combination (e₁ i : ℚ) * huv_rel
  let H₂ : ℝ := C_H₂ * (B : ℝ) ^ 9
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hH₂_ge1 : 1 ≤ H₂ := by
    dsimp [H₂]; exact one_le_mul_of_one_le_of_one_le hCH₂_ge1 (one_le_pow₀ hB_ge1)
  have hpt_H : ∀ P ∈ S.image ptFn, weierstrassProjectiveHeight P ≤ H₂ := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hP
    simp only [ptFn, hx, ↓reduceDIte, weierstrassProjectiveHeight, X₂, Y₂]
    obtain ⟨_, hu_le, hv_le, hv_eq, ht_ne, hfeq⟩ := hS_uv x hx
    have hWden_ne : W₂_den x ≠ 0 := pow_ne_zero 3 ht_ne
    refine (int_vec3_mulHeight_le (U₂ x) (V₂ x) (W₂_den x) hWden_ne).trans ?_
    have hc₃_le : c₃.natAbs ≤ 2000 * (cubicSumCoeff F + 1) * B ^ 3 :=
      (binCoeff_natAbs_le h he₁ he₂ 3).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    have ht_le : (tFn x).natAbs ≤ 8 * B := by
      have hz_pos : 1 ≤ z_int.natAbs := Int.natAbs_pos.mpr hz
      have ht_sq : ((tFn x).natAbs) ^ 2 ≤ (vFn x).natAbs := by
        rw [hv_eq, Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_left _ hz_pos
      exact ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ht_sq).trans hv_le
    have hy_le : (yFn x).natAbs ≤ (cubicSumCoeff F + 1) * B ^ 3 := by
      have hw3_pos : 1 ≤ (w_int.natAbs) ^ 3 := pow_pos (Int.natAbs_pos.mpr hw) 3
      have hy_sq : ((yFn x).natAbs) ^ 2 ≤ (eval x F).natAbs := by
        rw [hfeq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_left _ hw3_pos
      exact ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hy_sq).trans
        ((eval_cubic_natAbs_le h (hS_sm x hx)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hU₂_nat : (U₂ x).natAbs ≤ 32000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 9 := by
      dsimp [U₂]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      have hprod : w_int.natAbs * c₃.natAbs * (uFn x).natAbs * (tFn x).natAbs ≤
          B * (2000 * (cubicSumCoeff F + 1) * B ^ 3) * (2 * B) * (8 * B) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw_le hc₃_le) hu_le) ht_le
      refine hprod.trans ?_
      rw [show B * (2000 * (cubicSumCoeff F + 1) * B ^ 3) * (2 * B) * (8 * B) =
          32000 * (cubicSumCoeff F + 1) * B ^ 6 by ring]
      have hMF_sq : cubicSumCoeff F + 1 ≤ (cubicSumCoeff F + 1) ^ 2 :=
        Nat.le_self_pow (by decide) _
      have hB_pow : B ^ 6 ≤ B ^ 9 := Nat.pow_le_pow_right hB (by decide)
      calc 32000 * (cubicSumCoeff F + 1) * B ^ 6
          ≤ 32000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMF_sq)
        _ ≤ 32000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 9 :=
            Nat.mul_le_mul_left _ hB_pow
    have hV₂_nat : (V₂ x).natAbs ≤ 32000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 9 := by
      dsimp [V₂]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
      have hprod : w_int.natAbs ^ 3 * c₃.natAbs * (yFn x).natAbs ≤
          B ^ 3 * (2000 * (cubicSumCoeff F + 1) * B ^ 3) * ((cubicSumCoeff F + 1) * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hw_le 3) hc₃_le) hy_le
      refine hprod.trans ?_
      rw [show B ^ 3 * (2000 * (cubicSumCoeff F + 1) * B ^ 3) * ((cubicSumCoeff F + 1) * B ^ 3) =
          2000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 9 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2000 ≤ 32000))
    have hW₂_nat : (W₂_den x).natAbs ≤ 32000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 9 := by
      dsimp [W₂_den]
      rw [Int.natAbs_pow]
      have hprod : (tFn x).natAbs ^ 3 ≤ (8 * B) ^ 3 := Nat.pow_le_pow_left ht_le 3
      refine hprod.trans ?_
      rw [show (8 * B) ^ 3 = 512 * 1 * B ^ 3 by ring]
      have h1 : 1 ≤ (cubicSumCoeff F + 1) ^ 2 := pow_pos (Nat.succ_pos _) 2
      have hB_pow : B ^ 3 ≤ B ^ 9 := Nat.pow_le_pow_right hB (by decide)
      exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 512 ≤ 32000) h1) hB_pow
    have hH₂_eq : ((32000 * (cubicSumCoeff F + 1) ^ 2 * B ^ 9 : ℕ) : ℝ) = H₂ := by
      dsimp [H₂, C_H₂, M_F]; push_cast; ring
    rw [← hH₂_eq]
    exact max_le
      (max_le (int_cast_abs_le_of_natAbs hU₂_nat) (int_cast_abs_le_of_natAbs hV₂_nat))
      (int_cast_abs_le_of_natAbs hW₂_nat)
  have hcard_W := hW_unif W₂ H₂ hH₂_ge1 (S.image ptFn) hpt_H
  have hS_eq : #S = #(S.image ptFn) := (card_image_of_injOn hinj_pt).symm
  have hH₂_rpow : H₂ ^ θ = C_H₂ ^ θ * (B : ℝ) ^ (9 * θ) := by
    dsimp [H₂]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (B : ℝ) 9, ← Real.rpow_mul (Nat.cast_nonneg B)]
    norm_num
  calc (#S : ℝ) = (#(S.image ptFn) : ℝ) := by rw [hS_eq]
    _ ≤ C_W * H₂ ^ θ := hcard_W
    _ = (C_W * C_H₂ ^ θ) * (B : ℝ) ^ (9 * θ) := by rw [hH₂_rpow]; ring
    _ ≤ C₂ * (B : ℝ) ^ (9 * θ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private def intSign (z : ℤ) : ℤ :=
  if 0 ≤ z then 1 else -1

private lemma intSign_ne_zero (z : ℤ) : intSign z ≠ 0 := by
  unfold intSign; split_ifs <;> decide

private lemma intSign_mem (z : ℤ) : intSign z ∈ ({1, -1} : Finset ℤ) := by
  unfold intSign; split_ifs <;> simp

private lemma intSign_cube (z : ℤ) : (intSign z) ^ 3 = intSign z := by
  unfold intSign; split_ifs <;> norm_num

private lemma intSign_mul_natAbs (z : ℤ) : intSign z * (z.natAbs : ℤ) = z := by
  unfold intSign
  by_cases hz : 0 ≤ z
  · simp only [hz, ite_true, one_mul]
    exact Int.natAbs_of_nonneg hz
  · simp only [hz, ite_false, neg_one_mul]
    push Not at hz
    have h1 := Int.ofNat_natAbs_of_nonpos hz.le
    omega

set_option maxHeartbeats 800000 in
/-- Uniform Campana bound on a simple tangent line (`binDiscr = 0`, not a flex line),
for `m_orb ∈ {2, 3}`. -/
private lemma simple_tangent_line_bound {F : CubicForm} (h : F.IsHomogeneous 3)
    {m_orb : ℕ} (hm_orb : m_orb ∈ ({2, 3} : Set ℕ)) {η : ℝ} (hη : 0 < η) :
    ∃ C_tan : ℝ, 1 ≤ C_tan ∧
      ∀ (B : ℕ), 1 ≤ B →
        ∀ (a e₁ e₂ : PointP2), a ≠ 0 →
          (∑ i : Fin 3, a i * e₁ i = 0) →
          (∑ i : Fin 3, a i * e₂ i = 0) →
          cross3Int e₁ e₂ ≠ 0 →
          eval e₁ F ≠ 0 →
          ¬ IsFlexLine F a →
          binDiscr (binCoeff F e₁ e₂ 3) (binCoeff F e₁ e₂ 2)
            (binCoeff F e₁ e₂ 1) (binCoeff F e₁ e₂ 0) = 0 →
          (∀ u₁ v₁ u₂ v₂ : ℤ,
            (fun i => u₁ * e₁ i + v₁ * e₂ i) = (fun i => u₂ * e₁ i + v₂ * e₂ i) →
              u₁ = u₂ ∧ v₁ = v₂) →
          ∀ (S : Finset PointP2) (uFn vFn : PointP2 → ℤ),
            (∀ x ∈ S, SmallP2 B x ∧ eval x F ≠ 0 ∧ IsMFull m_orb (eval x F) ∧
              x = fun i => uFn x * e₁ i + vFn x * e₂ i) →
            (#S : ℝ) ≤ C_tan * (B : ℝ) ^ ((3 : ℝ) / (m_orb : ℝ) + η) := by
  let θ : ℝ := η / 6
  have hθ : 0 < θ := div_pos hη (by norm_num)
  obtain ⟨C_div, hCdiv1, hdiv⟩ := card_divisors_le_rpow hθ
  obtain ⟨C₃, hC₃1, hthree⟩ := card_threeFull_le hθ
  let M_F : ℝ := ((cubicSumCoeff F + 1 : ℕ) : ℝ)
  have hMF_ge1 : 1 ≤ M_F := by dsimp [M_F]; exact_mod_cast Nat.succ_pos _
  let C_tan : ℝ := 12 * C_div * C₃ * M_F ^ ((1 : ℝ) + η)
  have hCtan_ge1 : 1 ≤ C_tan := by
    dsimp [C_tan]
    have h1 : (1 : ℝ) ≤ M_F ^ ((1 : ℝ) + η) := Real.one_le_rpow hMF_ge1 (by linarith)
    have h2 : (1 : ℝ) ≤ 12 * C_div * C₃ := by nlinarith [hCdiv1, hC₃1]
    exact one_le_mul_of_one_le_of_one_le h2 h1
  refine ⟨C_tan, hCtan_ge1,
    fun B hB a e₁ e₂ ha he₁_a he₂_a hcr he₁_F hnot_flex hDf huniq S uFn vFn hS => ?_⟩
  let c₃ := binCoeff F e₁ e₂ 3
  let c₂ := binCoeff F e₁ e₂ 2
  let c₁ := binCoeff F e₁ e₂ 1
  let c₀ := binCoeff F e₁ e₂ 0
  have hc₃ : c₃ ≠ 0 := by dsimp [c₃]; rwa [binCoeff_three_eq h e₁ e₂]
  have hnot_cube : ¬ ∃ c α β : ℚ, ∀ u v : ℚ,
      binF (c₃ : ℚ) (c₂ : ℚ) (c₁ : ℚ) (c₀ : ℚ) u v = c * (α * u + β * v) ^ 3 := by
    rintro ⟨c, α, β, hcube⟩
    apply hnot_flex
    refine isFlexLine_of_cube_on_basis ha he₁_a he₂_a hcr (c := c) (α := α) (β := β)
      fun u v => ?_
    rw [binCubic_cValue_rat h e₁ e₂ u v]
    exact hcube u v
  obtain ⟨p₀, q₀, r₁, r₀, _, hdet, hfac⟩ := simple_tangent_int_factor hDf hc₃ hnot_cube
  let ℓ₁ (x : PointP2) : ℤ := q₀ * uFn x - p₀ * vFn x
  let ℓ₂ (x : PointP2) : ℤ := r₁ * uFn x + r₀ * vFn x
  have hF_fac (x : PointP2) (hx : x ∈ S) : eval x F = (ℓ₁ x) ^ 2 * (ℓ₂ x) := by
    have hx_eq := (hS x hx).2.2.2
    have hbin := binCubic_eval_int h e₁ e₂ (uFn x) (vFn x)
    rw [← hx_eq] at hbin
    exact hbin.trans (hfac (uFn x) (vFn x))
  let Φ (x : PointP2) : (ℕ × ℕ) × (ℤ × ℤ) :=
    (((eval x F).natAbs, (ℓ₁ x).natAbs), (intSign (eval x F), intSign (ℓ₁ x)))
  have hinj : Set.InjOn Φ S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hn_eq : (eval x₁ F).natAbs = (eval x₂ F).natAbs := congrArg (fun p => p.1.1) heq
    have hd_eq : (ℓ₁ x₁).natAbs = (ℓ₁ x₂).natAbs := congrArg (fun p => p.1.2) heq
    have hsF_eq : intSign (eval x₁ F) = intSign (eval x₂ F) := congrArg (fun p => p.2.1) heq
    have hs1_eq : intSign (ℓ₁ x₁) = intSign (ℓ₁ x₂) := congrArg (fun p => p.2.2) heq
    have hF_eq : eval x₁ F = eval x₂ F := by
      rw [← intSign_mul_natAbs (eval x₁ F), ← intSign_mul_natAbs (eval x₂ F), hsF_eq, hn_eq]
    have hℓ₁_eq : ℓ₁ x₁ = ℓ₁ x₂ := by
      rw [← intSign_mul_natAbs (ℓ₁ x₁), ← intSign_mul_natAbs (ℓ₁ x₂), hs1_eq, hd_eq]
    have hℓ₁_sq_ne : (ℓ₁ x₁) ^ 2 ≠ 0 := by
      intro h0
      have hF0 : eval x₁ F = 0 := by rw [hF_fac x₁ hx₁, h0, zero_mul]
      exact (hS x₁ hx₁).2.1 hF0
    have hℓ₂_eq : ℓ₂ x₁ = ℓ₂ x₂ := by
      apply mul_left_cancel₀ hℓ₁_sq_ne
      rw [← hF_fac x₁ hx₁, hF_eq, hF_fac x₂ hx₂, hℓ₁_eq]
    have hdu : (q₀ * r₀ + p₀ * r₁) * (uFn x₁ - uFn x₂) = 0 := by
      have h1 : ℓ₁ x₁ - ℓ₁ x₂ = 0 := sub_eq_zero.mpr hℓ₁_eq
      have h2 : ℓ₂ x₁ - ℓ₂ x₂ = 0 := sub_eq_zero.mpr hℓ₂_eq
      dsimp [ℓ₁, ℓ₂] at h1 h2
      linear_combination r₀ * h1 + p₀ * h2
    have hdv : (q₀ * r₀ + p₀ * r₁) * (vFn x₁ - vFn x₂) = 0 := by
      have h1 : ℓ₁ x₁ - ℓ₁ x₂ = 0 := sub_eq_zero.mpr hℓ₁_eq
      have h2 : ℓ₂ x₁ - ℓ₂ x₂ = 0 := sub_eq_zero.mpr hℓ₂_eq
      dsimp [ℓ₁, ℓ₂] at h1 h2
      linear_combination q₀ * h2 - r₁ * h1
    have hu_eq : uFn x₁ = uFn x₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdu).resolve_left hdet)
    have hv_eq : vFn x₁ = vFn x₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdv).resolve_left hdet)
    rw [(hS x₁ (Finset.mem_coe.mp hx₁)).2.2.2, (hS x₂ (Finset.mem_coe.mp hx₂)).2.2.2, hu_eq, hv_eq]
  let M : ℕ := (cubicSumCoeff F + 1) * B ^ 3
  have hM_ge1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (pow_pos hB 3)
  let S_M : Finset ℕ := (Icc (1 : ℕ) M).filter fun n : ℕ => IsMFull m_orb (n : ℤ)
  let sgns : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ)
  let T : Finset ((ℕ × ℕ) × (ℤ × ℤ)) :=
    (S_M.biUnion fun n => n.divisors.image fun d => (n, d)) ×ˢ sgns
  have hsub : S.image Φ ⊆ T := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨hx_sm, hx_Fne, hx_mf, _⟩ := hS x hx
    let n : ℕ := (eval x F).natAbs
    have hn_ge1 : 1 ≤ n := Int.natAbs_pos.mpr hx_Fne
    have hn_le : n ≤ M :=
      (eval_cubic_natAbs_le h hx_sm).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hn_SM : n ∈ S_M :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hn_ge1, hn_le⟩, isMFull_natAbs hx_mf⟩
    have hd_div : (ℓ₁ x).natAbs ∈ n.divisors := by
      rw [Nat.mem_divisors]
      refine ⟨⟨(ℓ₁ x).natAbs * (ℓ₂ x).natAbs, ?_⟩, by omega⟩
      have := congrArg Int.natAbs (hF_fac x hx)
      simpa [n, Int.natAbs_mul, Int.natAbs_pow, sq, mul_assoc] using this
    exact mem_product.mpr
      ⟨mem_biUnion.mpr ⟨n, hn_SM, mem_image.mpr ⟨(ℓ₁ x).natAbs, hd_div, rfl⟩⟩,
        mem_product.mpr ⟨intSign_mem _, intSign_mem _⟩⟩
  have hsgns_le : #sgns ≤ 4 := by
    dsimp [sgns]
    rw [card_product]
    have h2 : #({1, -1} : Finset ℤ) ≤ 2 := (card_insert_le 1 {-1}).trans (by rw [card_singleton])
    exact Nat.mul_le_mul h2 h2
  have hS_le_T : #S ≤ #T := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hT_le : (#T : ℝ) ≤ 4 * C_div * (M : ℝ) ^ θ * (#S_M : ℝ) := by
    dsimp [T]
    rw [card_product, Nat.cast_mul]
    have hsgR : (#sgns : ℝ) ≤ 4 := by exact_mod_cast hsgns_le
    have hbi : (#(S_M.biUnion fun n => n.divisors.image fun d => (n, d)) : ℝ) ≤
        (#S_M : ℝ) * (C_div * (M : ℝ) ^ θ) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      have hterm : ∀ n ∈ S_M,
          (#(n.divisors.image fun d => (n, d)) : ℝ) ≤ C_div * (M : ℝ) ^ θ := by
        intro n hn
        obtain ⟨hIn, _⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnM⟩ := mem_Icc.mp hIn
        have himg : (#(n.divisors.image fun d => (n, d)) : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast card_image_le
        exact himg.trans ((hdiv n hn1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnM) hθ.le) (by positivity)))
      exact (sum_le_sum hterm).trans (by rw [sum_const, nsmul_eq_mul])
    calc (#(S_M.biUnion _) : ℝ) * (#sgns : ℝ)
        ≤ ((#S_M : ℝ) * (C_div * (M : ℝ) ^ θ)) * 4 :=
          mul_le_mul hbi hsgR (Nat.cast_nonneg _) (by positivity)
      _ = 4 * C_div * (M : ℝ) ^ θ * (#S_M : ℝ) := by ring
  have hM_eq : (M : ℝ) = M_F * (B : ℝ) ^ 3 := by dsimp [M, M_F]; push_cast; ring
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hM_ge1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
  have hMF_pow_nn : (0 : ℝ) ≤ M_F ^ ((1 : ℝ) + η) :=
    Real.rpow_nonneg (by linarith [hMF_ge1]) _
  rcases Set.mem_insert_iff.mp hm_orb with rfl | hm3
  · -- Case m_orb = 2
    have hSM_le : (#S_M : ℝ) ≤ 3 * (M : ℝ) ^ (1 / 2 : ℝ) := card_twoFull_le M hM_ge1
    have hprod_M : (M : ℝ) ^ θ * (M : ℝ) ^ (1 / 2 : ℝ) ≤
        M_F ^ ((1 : ℝ) + η) * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
      have hexp : θ + (1 / 2 : ℝ) ≤ 1 / 2 + η / 3 := by dsimp [θ]; linarith
      have h1 : (M : ℝ) ^ (θ + (1 / 2 : ℝ)) ≤ (M : ℝ) ^ (1 / 2 + η / 3) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1R hexp
      refine h1.trans ?_
      rw [hM_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (B : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg B)]
      have hB_eq : ((3 : ℕ) : ℝ) * (1 / 2 + η / 3) = (3 : ℝ) / (2 : ℝ) + η := by
        push_cast; ring
      rw [hB_eq]
      have hMF_exp : M_F ^ (1 / 2 + η / 3) ≤ M_F ^ ((1 : ℝ) + η) :=
        Real.rpow_le_rpow_of_exponent_le hMF_ge1 (by linarith)
      exact mul_le_mul_of_nonneg_right hMF_exp (by positivity)
    have hC2_le : 12 * C_div * M_F ^ ((1 : ℝ) + η) ≤ C_tan := by
      dsimp [C_tan]
      have h12 : 12 * C_div ≤ 12 * C_div * C₃ := by nlinarith [hCdiv1, hC₃1]
      exact mul_le_mul_of_nonneg_right h12 hMF_pow_nn
    calc (#S : ℝ) ≤ (#T : ℝ) := Nat.cast_le.mpr hS_le_T
      _ ≤ 4 * C_div * (M : ℝ) ^ θ * (3 * (M : ℝ) ^ (1 / 2 : ℝ)) :=
          hT_le.trans (mul_le_mul_of_nonneg_left hSM_le (by positivity))
      _ = 12 * C_div * ((M : ℝ) ^ θ * (M : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 12 * C_div * (M_F ^ ((1 : ℝ) + η) * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hprod_M (by positivity)
      _ = (12 * C_div * M_F ^ ((1 : ℝ) + η)) * (B : ℝ) ^ ((3 : ℝ) / ((2 : ℕ) : ℝ) + η) := by
          push_cast; ring
      _ ≤ C_tan * (B : ℝ) ^ ((3 : ℝ) / ((2 : ℕ) : ℝ) + η) :=
          mul_le_mul_of_nonneg_right hC2_le (by positivity)
  · -- Case m_orb = 3
    have rfl3 : m_orb = 3 := Set.mem_singleton_iff.mp hm3
    subst rfl3
    have hSM_le : (#S_M : ℝ) ≤ C₃ * (M : ℝ) ^ (1 / 3 + θ) := hthree M hM_ge1
    have hprod_M : (M : ℝ) ^ θ * (M : ℝ) ^ (1 / 3 + θ) ≤
        M_F ^ ((1 : ℝ) + η) * (B : ℝ) ^ ((3 : ℝ) / (3 : ℝ) + η) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
      have hexp : θ + (1 / 3 + θ) = 1 / 3 + η / 3 := by dsimp [θ]; ring
      rw [hexp, hM_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (B : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg B)]
      have hB_eq : ((3 : ℕ) : ℝ) * (1 / 3 + η / 3) = (3 : ℝ) / (3 : ℝ) + η := by
        push_cast; ring
      rw [hB_eq]
      have hMF_exp : M_F ^ (1 / 3 + η / 3) ≤ M_F ^ ((1 : ℝ) + η) :=
        Real.rpow_le_rpow_of_exponent_le hMF_ge1 (by linarith)
      exact mul_le_mul_of_nonneg_right hMF_exp (by positivity)
    have hC3_le : 4 * C_div * C₃ * M_F ^ ((1 : ℝ) + η) ≤ C_tan := by
      dsimp [C_tan]
      have h4 : 4 * C_div * C₃ ≤ 12 * C_div * C₃ := by nlinarith [hCdiv1, hC₃1]
      exact mul_le_mul_of_nonneg_right h4 hMF_pow_nn
    calc (#S : ℝ) ≤ (#T : ℝ) := Nat.cast_le.mpr hS_le_T
      _ ≤ 4 * C_div * (M : ℝ) ^ θ * (C₃ * (M : ℝ) ^ (1 / 3 + θ)) :=
          hT_le.trans (mul_le_mul_of_nonneg_left hSM_le (by positivity))
      _ = 4 * C_div * C₃ * ((M : ℝ) ^ θ * (M : ℝ) ^ (1 / 3 + θ)) := by ring
      _ ≤ 4 * C_div * C₃ * (M_F ^ ((1 : ℝ) + η) * (B : ℝ) ^ ((3 : ℝ) / (3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hprod_M (by positivity)
      _ = (4 * C_div * C₃ * M_F ^ ((1 : ℝ) + η)) * (B : ℝ) ^ ((3 : ℝ) / ((3 : ℕ) : ℝ) + η) := by
          push_cast; ring
      _ ≤ C_tan * (B : ℝ) ^ ((3 : ℝ) / ((3 : ℕ) : ℝ) + η) :=
          mul_le_mul_of_nonneg_right hC3_le (by positivity)

/-- Uniform Campana bound on a transversal line (`binDiscr ≠ 0`) for `m_orb = 3`. -/
private lemma transversal_line_three_bound {F : CubicForm} (h : F.IsHomogeneous 3)
    {η : ℝ} (hη : 0 < η) :
    ∃ C_tr₃ : ℝ, 1 ≤ C_tr₃ ∧
      ∀ (B : ℕ), 1 ≤ B →
        ∀ (e₁ e₂ : PointP2), SmallP2 (8 * B) e₁ → SmallP2 (2 * B) e₂ →
          binDiscr (binCoeff F e₁ e₂ 3) (binCoeff F e₁ e₂ 2)
            (binCoeff F e₁ e₂ 1) (binCoeff F e₁ e₂ 0) ≠ 0 →
          ∀ (S : Finset PointP2), ProjectiveSeparatedP2 S →
            ∀ (uFn vFn : PointP2 → ℤ),
              (∀ x ∈ S, x ≠ 0 ∧ SmallP2 B x ∧ eval x F ≠ 0 ∧ IsMFull 3 (eval x F) ∧
                x = (fun i => uFn x * e₁ i + vFn x * e₂ i) ∧
                (uFn x).natAbs ≤ 2 * B ∧ (vFn x).natAbs ≤ 8 * B) →
              (#S : ℝ) ≤ C_tr₃ * (B : ℝ) ^ ((1 : ℝ) + η) := by
  let θ₁ : ℝ := η / 2
  let θ₂ : ℝ := η / 24
  have hθ₁ : 0 < θ₁ := div_pos hη (by norm_num)
  have hθ₂ : 0 < θ₂ := div_pos hη (by norm_num)
  obtain ⟨C_div, hCdiv1, hdiv⟩ := card_divisors_le_rpow hθ₁
  obtain ⟨C₁, hC₁1, hmord⟩ := mordell_twist_fiber_bound h hθ₂
  let M_F : ℝ := ((cubicSumCoeff F + 1 : ℕ) : ℝ)
  have hMF_ge1 : 1 ≤ M_F := by dsimp [M_F]; exact_mod_cast Nat.succ_pos _
  let C_tr₃ : ℝ := C₁ * C_div * M_F ^ ((1 : ℝ) + η)
  have hCtr₃_ge1 : 1 ≤ C_tr₃ := by
    dsimp [C_tr₃]
    have h1 : (1 : ℝ) ≤ M_F ^ ((1 : ℝ) + η) := Real.one_le_rpow hMF_ge1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁1 hCdiv1) h1
  refine ⟨C_tr₃, hCtr₃_ge1, fun B hB e₁ e₂ he₁ he₂ hDf S hsep uFn vFn hS => ?_⟩
  let M : ℕ := (cubicSumCoeff F + 1) * B ^ 3
  have hM_ge1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (pow_pos hB 3)
  have hM_ge1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
  let K_max : ℕ := max 1 ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hKmax_ge1 : 1 ≤ K_max := le_max_left _ _
  have hKmax_le : (K_max : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [K_max]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (Real.one_le_rpow hM_ge1R (by norm_num)) (Nat.floor_le (by positivity))
  let param₃ (x : PointP2) : ℕ × ℕ :=
    (threeFullA (eval x F).natAbs * threeFullB (eval x F).natAbs,
      threeFullA (eval x F).natAbs)
  let cFn (x : PointP2) : ℤ :=
    intSign (eval x F) * (threeFullC (eval x F).natAbs : ℤ)
  have hfib_le : ∀ p ∈ S.image param₃,
      (#(S.filter fun x => param₃ x = p) : ℝ) ≤ C₁ * (B : ℝ) ^ (12 * θ₂) := by
    intro p hp
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, hFx₀_ne, hFx₀_mf, _, _, _⟩ := hS x₀ hx₀
    obtain ⟨hA₀, hB₀, _, _⟩ :=
      threeFull_decomp (Int.natAbs_pos.mpr hFx₀_ne) (isMFull_natAbs hFx₀_mf)
    let e₀ : ℤ := (threeFullA (eval x₀ F).natAbs : ℤ) ^ 4 *
      (threeFullB (eval x₀ F).natAbs : ℤ) ^ 5
    have he₀_ne : e₀ ≠ 0 := by
      dsimp [e₀]
      exact mul_ne_zero (pow_ne_zero 4 (by exact_mod_cast (by omega : threeFullA (eval x₀ F).natAbs ≠ 0)))
        (pow_ne_zero 5 (by exact_mod_cast (by omega : threeFullB (eval x₀ F).natAbs ≠ 0)))
    refine hmord B hB e₁ e₂ he₁ he₂ e₀ he₀_ne hDf
      (S.filter fun x => param₃ x = param₃ x₀)
      (fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => ⟨(hS x (mem_filter.mp hx).1).1, (hS x (mem_filter.mp hx).1).2.1⟩)
      uFn vFn cFn fun x hx => ?_
    obtain ⟨hxS, hp_eq⟩ := mem_filter.mp hx
    obtain ⟨_, _, hFx_ne, hFx_mf, hx_eq, hu_le, hv_le⟩ := hS x hxS
    obtain ⟨hAx, _, hCx, hfac_x⟩ :=
      threeFull_decomp (Int.natAbs_pos.mpr hFx_ne) (isMFull_natAbs hFx_mf)
    have hA_eq : threeFullA (eval x F).natAbs = threeFullA (eval x₀ F).natAbs :=
      congrArg Prod.snd hp_eq
    have hk_eq : threeFullA (eval x F).natAbs * threeFullB (eval x F).natAbs =
        threeFullA (eval x₀ F).natAbs * threeFullB (eval x₀ F).natAbs :=
      congrArg Prod.fst hp_eq
    have hB_eq : threeFullB (eval x F).natAbs = threeFullB (eval x₀ F).natAbs := by
      rw [hA_eq] at hk_eq
      exact Nat.eq_of_mul_eq_mul_left hA₀ hk_eq
    have hc_ne : cFn x ≠ 0 :=
      mul_ne_zero (intSign_ne_zero _) (by exact_mod_cast (by omega : threeFullC (eval x F).natAbs ≠ 0))
    have hfeq : eval x F = e₀ * (cFn x) ^ 3 := by
      dsimp [e₀, cFn]
      rw [← hA_eq, ← hB_eq, mul_pow, intSign_cube]
      have hfacZ : ((threeFullA (eval x F).natAbs : ℤ) ^ 4 *
          (threeFullB (eval x F).natAbs : ℤ) ^ 5 *
          (threeFullC (eval x F).natAbs : ℤ) ^ 3) = ((eval x F).natAbs : ℤ) := by
        exact_mod_cast hfac_x
      exact (calc (threeFullA (eval x F).natAbs : ℤ) ^ 4 * (threeFullB (eval x F).natAbs : ℤ) ^ 5 *
              (intSign (eval x F) * (threeFullC (eval x F).natAbs : ℤ) ^ 3)
            = intSign (eval x F) * ((threeFullA (eval x F).natAbs : ℤ) ^ 4 *
                (threeFullB (eval x F).natAbs : ℤ) ^ 5 *
                (threeFullC (eval x F).natAbs : ℤ) ^ 3) := by ring
          _ = intSign (eval x F) * ((eval x F).natAbs : ℤ) := by rw [hfacZ]
          _ = eval x F := intSign_mul_natAbs (eval x F)).symm
    exact ⟨hx_eq, hu_le, hv_le, hc_ne, hfeq⟩
  let P_set : Finset (ℕ × ℕ) :=
    (Icc 1 K_max).biUnion fun k => k.divisors.image fun a => (k, a)
  have himg_sub : S.image param₃ ⊆ P_set := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨_, hx_sm, hFx_ne, hFx_mf, _, _, _⟩ := hS x hx
    let n : ℕ := (eval x F).natAbs
    obtain ⟨hAx, hBx, hCx, hfac_x⟩ :=
      threeFull_decomp (Int.natAbs_pos.mpr hFx_ne) (isMFull_natAbs hFx_mf)
    let k : ℕ := threeFullA n * threeFullB n
    have hk_ge1 : 1 ≤ k := Nat.mul_pos hAx hBx
    have hk4_le : k ^ 4 ≤ M := by
      have h1 : k ^ 4 ≤ (threeFullA n) ^ 4 * (threeFullB n) ^ 5 * (threeFullC n) ^ 3 := by
        dsimp [k]
        rw [mul_pow, show (threeFullB n) ^ 5 = (threeFullB n) ^ 4 * threeFullB n by ring]
        calc (threeFullA n) ^ 4 * (threeFullB n) ^ 4
            ≤ (threeFullA n) ^ 4 * (threeFullB n) ^ 4 *
                (threeFullB n * (threeFullC n) ^ 3) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos hBx (pow_pos hCx 3))
          _ = (threeFullA n) ^ 4 * ((threeFullB n) ^ 4 * threeFullB n) * (threeFullC n) ^ 3 := by
              ring
      have hn_le : n ≤ M :=
        (eval_cubic_natAbs_le h hx_sm).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      exact h1.trans (hfac_x.le.trans hn_le)
    have hk_le_Kmax : k ≤ K_max := by
      refine le_trans ?_ (le_max_right 1 _)
      apply Nat.le_floor
      have hk4R : ((k : ℝ)) ^ (4 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hk4_le
      have h1 : (k : ℝ) = ((k : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hk4R (by norm_num)
    have ha_div : threeFullA n ∈ k.divisors :=
      Nat.mem_divisors.mpr ⟨⟨threeFullB n, rfl⟩, by omega⟩
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_ge1, hk_le_Kmax⟩,
      mem_image.mpr ⟨threeFullA n, ha_div, rfl⟩⟩
  have hP_card : (#P_set : ℝ) ≤ C_div * (M : ℝ) ^ ((1 + θ₁) / 4) := by
    dsimp [P_set]
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have hterm : ∀ k ∈ Icc 1 K_max,
        (#(k.divisors.image fun a => (k, a)) : ℝ) ≤ C_div * (K_max : ℝ) ^ θ₁ := by
      intro k hk
      obtain ⟨hk1, hkK⟩ := mem_Icc.mp hk
      have himg : (#(k.divisors.image fun a => (k, a)) : ℝ) ≤ (k.divisors.card : ℝ) := by
        exact_mod_cast card_image_le
      exact himg.trans ((hdiv k hk1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkK) hθ₁.le) (by positivity)))
    have hsum : (∑ k ∈ Icc 1 K_max, (#(k.divisors.image fun a => (k, a)) : ℝ)) ≤
        (K_max : ℝ) * (C_div * (K_max : ℝ) ^ θ₁) := by
      refine (sum_le_sum hterm).trans ?_
      simp [Nat.card_Icc, show K_max + 1 - 1 = K_max by omega]
    have hK_pow : (K_max : ℝ) * (C_div * (K_max : ℝ) ^ θ₁) = C_div * (K_max : ℝ) ^ (1 + θ₁) := by
      rw [Real.rpow_add (by exact_mod_cast hKmax_ge1 : (0 : ℝ) < K_max), Real.rpow_one]
      ring
    refine hsum.trans ?_
    rw [hK_pow]
    have hKM : (K_max : ℝ) ^ (1 + θ₁) ≤ ((M : ℝ) ^ (1 / 4 : ℝ)) ^ (1 + θ₁) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hKmax_le (by positivity)
    rw [← Real.rpow_mul (Nat.cast_nonneg M),
      show (1 / 4 : ℝ) * (1 + θ₁) = (1 + θ₁) / 4 by ring] at hKM
    exact mul_le_mul_of_nonneg_left hKM (by positivity)
  have hS_sum : (#S : ℝ) ≤ (#(S.image param₃) : ℝ) * (C₁ * (B : ℝ) ^ (12 * θ₂)) := by
    rw [Finset.card_eq_sum_card_image param₃ S, Nat.cast_sum]
    exact (sum_le_sum hfib_le).trans (by simp)
  have himg_le : (#(S.image param₃) : ℝ) ≤ (#P_set : ℝ) :=
    Nat.cast_le.mpr (card_le_card himg_sub)
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hM_eq : (M : ℝ) = M_F * (B : ℝ) ^ 3 := by dsimp [M, M_F]; push_cast; ring
  have hexp_bound : (M : ℝ) ^ ((1 + θ₁) / 4) * (B : ℝ) ^ (12 * θ₂) ≤
      M_F ^ ((1 : ℝ) + η) * (B : ℝ) ^ ((1 : ℝ) + η) := by
    rw [hM_eq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (B : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg B),
      mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < B)]
    have hMF_le : M_F ^ ((1 + θ₁) / 4) ≤ M_F ^ ((1 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hMF_ge1 (by dsimp [θ₁]; linarith)
    have hB_le : (B : ℝ) ^ ((3 : ℝ) * ((1 + θ₁) / 4) + 12 * θ₂) ≤ (B : ℝ) ^ ((1 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hB_ge1 (by dsimp [θ₁, θ₂]; linarith)
    exact mul_le_mul hMF_le hB_le (by positivity) (by positivity)
  calc (#S : ℝ) ≤ (#(S.image param₃) : ℝ) * (C₁ * (B : ℝ) ^ (12 * θ₂)) := hS_sum
    _ ≤ (C_div * (M : ℝ) ^ ((1 + θ₁) / 4)) * (C₁ * (B : ℝ) ^ (12 * θ₂)) :=
        mul_le_mul_of_nonneg_right (himg_le.trans hP_card) (by positivity)
    _ = C₁ * C_div * ((M : ℝ) ^ ((1 + θ₁) / 4) * (B : ℝ) ^ (12 * θ₂)) := by ring
    _ ≤ C₁ * C_div * (M_F ^ ((1 : ℝ) + η) * (B : ℝ) ^ ((1 : ℝ) + η)) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = C_tr₃ * (B : ℝ) ^ ((1 : ℝ) + η) := by dsimp [C_tr₃]; ring

/-- Uniform Campana bound on a transversal line (`binDiscr ≠ 0`, `c₃ ≠ 0`) for `m_orb = 2`. -/
private lemma transversal_line_two_bound {F : CubicForm} (h : F.IsHomogeneous 3)
    {η : ℝ} (hη : 0 < η) :
    ∃ C_tr₂ : ℝ, 1 ≤ C_tr₂ ∧
      ∀ (B : ℕ), 1 ≤ B →
        ∀ (e₁ e₂ : PointP2), SmallP2 (8 * B) e₁ → SmallP2 (2 * B) e₂ →
          eval e₁ F ≠ 0 →
          binDiscr (binCoeff F e₁ e₂ 3) (binCoeff F e₁ e₂ 2)
            (binCoeff F e₁ e₂ 1) (binCoeff F e₁ e₂ 0) ≠ 0 →
          ∀ (S : Finset PointP2), ProjectiveSeparatedP2 S →
            ∀ (uFn vFn : PointP2 → ℤ),
              (∀ x ∈ S, x ≠ 0 ∧ SmallP2 B x ∧ eval x F ≠ 0 ∧ IsMFull 2 (eval x F) ∧
                x = (fun i => uFn x * e₁ i + vFn x * e₂ i) ∧
                (uFn x).natAbs ≤ 2 * B ∧ (vFn x).natAbs ≤ 8 * B) →
              (#S : ℝ) ≤ C_tr₂ * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
  let θ₂ : ℝ := η / 12
  have hθ₂ : 0 < θ₂ := div_pos hη (by norm_num)
  obtain ⟨C₁, hC₁1, hmord⟩ := mordell_twist_fiber_bound h hθ₂
  obtain ⟨C₂, hC₂1, hquad⟩ := quad_twist_fiber_bound h hθ₂
  let M_F : ℝ := ((cubicSumCoeff F + 1 : ℕ) : ℝ)
  have hMF_ge1 : 1 ≤ M_F := by dsimp [M_F]; exact_mod_cast Nat.succ_pos _
  let C_tr₂ : ℝ := 1 + C₁ * Real.sqrt M_F + 32 * C₂
  have hCtr₂_ge1 : 1 ≤ C_tr₂ := by
    dsimp [C_tr₂]
    have hnn : 0 ≤ C₁ * Real.sqrt M_F := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith [hnn, hC₂1]
  refine ⟨C_tr₂, hCtr₂_ge1, fun B hB e₁ e₂ he₁ he₂ he₁_F hDf S hsep uFn vFn hS => ?_⟩
  have hc₃ : binCoeff F e₁ e₂ 3 ≠ 0 := by rwa [binCoeff_three_eq h e₁ e₂]
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  let S_v0 : Finset PointP2 := S.filter fun x => vFn x = 0
  let S_vnz : Finset PointP2 := S.filter fun x => vFn x ≠ 0
  have hS_split : #S = #S_v0 + #S_vnz := by
    dsimp [S_v0, S_vnz]
    exact (card_filter_add_card_filter_not (fun x => vFn x = 0)).symm
  have hSv0_le : #S_v0 ≤ 1 := by
    by_contra! hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := one_lt_card.mp hgt
    obtain ⟨hx₁S, hv₁0⟩ := mem_filter.mp hx₁
    obtain ⟨hx₂S, hv₂0⟩ := mem_filter.mp hx₂
    have hx₁_eq := (hS x₁ hx₁S).2.2.2.2.1
    have hx₂_eq := (hS x₂ hx₂S).2.2.2.2.1
    have hu₁_ne : uFn x₁ ≠ 0 := by
      intro h0
      apply (hS x₁ hx₁S).1
      ext i; rw [congrFun hx₁_eq i, h0, hv₁0]; simp
    have hu₂_ne : uFn x₂ ≠ 0 := by
      intro h0
      apply (hS x₂ hx₂S).1
      ext i; rw [congrFun hx₂_eq i, h0, hv₂0]; simp
    have hu₁Q : (uFn x₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu₁_ne
    have hu₂Q : (uFn x₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu₂_ne
    apply hx12
    refine hsep x₁ hx₁S x₂ hx₂S ⟨(uFn x₁ : ℚ) / (uFn x₂ : ℚ), div_ne_zero hu₁Q hu₂Q, fun i => ?_⟩
    rw [congrFun hx₁_eq i, congrFun hx₂_eq i, hv₁0, hv₂0]; push_cast
    field_simp [hu₂Q]
    ring
  let W_cut : ℕ := ⌊(B : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let S_hi : Finset PointP2 := S_vnz.filter fun x => W_cut < twoFullW (eval x F).natAbs
  let S_lo : Finset PointP2 := S_vnz.filter fun x => ¬ (W_cut < twoFullW (eval x F).natAbs)
  have hSvnz_split : #S_vnz = #S_hi + #S_lo :=
    (card_filter_add_card_filter_not _).symm
  -- Bound #S_hi via Curve 1
  have hShi_le : (#S_hi : ℝ) ≤ (C₁ * Real.sqrt M_F) * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
    let Y_max : ℕ := max 1 ⌊Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ)⌋₊
    have hYmax_le : (Y_max : ℝ) ≤ Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ) := by
      dsimp [Y_max]; rw [Nat.cast_max, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          ((Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using hMF_ge1))
          (Real.one_le_rpow hB_ge1 (by norm_num))
      exact max_le h1 (Nat.floor_le (by positivity))
    let param_hi (x : PointP2) : ℕ := twoFullY (eval x F).natAbs
    let cFn_hi (x : PointP2) : ℤ := intSign (eval x F) * (twoFullW (eval x F).natAbs : ℤ)
    have hfib_hi : ∀ y₀ ∈ S_hi.image param_hi,
        (#(S_hi.filter fun x => param_hi x = y₀) : ℝ) ≤ C₁ * (B : ℝ) ^ (12 * θ₂) := by
      intro y₀ hy₀
      obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hy₀
      have hx₀S : x₀ ∈ S := (mem_filter.mp (mem_filter.mp hx₀).1).1
      obtain ⟨_, hy₀_pos, _⟩ :=
        twoFull_decomp (Int.natAbs_pos.mpr (hS x₀ hx₀S).2.2.1) (isMFull_natAbs (hS x₀ hx₀S).2.2.2.1)
      let e₀ : ℤ := (param_hi x₀ : ℤ) ^ 2
      have he₀_ne : e₀ ≠ 0 := pow_ne_zero 2 (by dsimp [param_hi]; exact_mod_cast (by omega : twoFullY (eval x₀ F).natAbs ≠ 0))
      refine hmord B hB e₁ e₂ he₁ he₂ e₀ he₀_ne hDf
        (S_hi.filter fun x => param_hi x = param_hi x₀)
        (fun x hx y hy => hsep x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
          y (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1)
        (fun x hx => by
          have hxS := (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
          exact ⟨(hS x hxS).1, (hS x hxS).2.1⟩)
        uFn vFn cFn_hi fun x hx => ?_
      obtain ⟨hx_hi, hy_eq⟩ := mem_filter.mp hx
      have hxS : x ∈ S := (mem_filter.mp (mem_filter.mp hx_hi).1).1
      obtain ⟨_, _, hFx_ne, hFx_mf, hx_eq, hu_le, hv_le⟩ := hS x hxS
      obtain ⟨hWx, _, hfac_x⟩ := twoFull_decomp (Int.natAbs_pos.mpr hFx_ne) (isMFull_natAbs hFx_mf)
      have hc_ne : cFn_hi x ≠ 0 :=
        mul_ne_zero (intSign_ne_zero _) (by exact_mod_cast (by omega : twoFullW (eval x F).natAbs ≠ 0))
      have hfeq : eval x F = e₀ * (cFn_hi x) ^ 3 := by
        dsimp [e₀, cFn_hi, param_hi] at hy_eq ⊢
        rw [← hy_eq, mul_pow, intSign_cube]
        have hfacZ : ((twoFullW (eval x F).natAbs : ℤ) ^ 3 *
            (twoFullY (eval x F).natAbs : ℤ) ^ 2) = ((eval x F).natAbs : ℤ) := by
          exact_mod_cast hfac_x
        exact (calc (twoFullY (eval x F).natAbs : ℤ) ^ 2 *
                (intSign (eval x F) * (twoFullW (eval x F).natAbs : ℤ) ^ 3)
              = intSign (eval x F) * ((twoFullW (eval x F).natAbs : ℤ) ^ 3 *
                  (twoFullY (eval x F).natAbs : ℤ) ^ 2) := by ring
            _ = intSign (eval x F) * ((eval x F).natAbs : ℤ) := by rw [hfacZ]
            _ = eval x F := intSign_mul_natAbs (eval x F)).symm
      exact ⟨hx_eq, hu_le, hv_le, hc_ne, hfeq⟩
    have himg_hi : S_hi.image param_hi ⊆ Icc 1 Y_max := by
      intro y₀ hy₀
      obtain ⟨x, hx_hi, rfl⟩ := mem_image.mp hy₀
      obtain ⟨hx_vnz, hW_gt⟩ := mem_filter.mp hx_hi
      have hxS : x ∈ S := (mem_filter.mp hx_vnz).1
      obtain ⟨_, hx_sm, hFx_ne, hFx_mf, _, _, _⟩ := hS x hxS
      let n : ℕ := (eval x F).natAbs
      obtain ⟨_, hYx, hfac_x⟩ := twoFull_decomp (Int.natAbs_pos.mpr hFx_ne) (isMFull_natAbs hFx_mf)
      have hW_gtR : (B : ℝ) ^ (1 / 5 : ℝ) < (twoFullW n : ℝ) :=
        Nat.lt_of_floor_lt hW_gt
      have hW3_gt : (B : ℝ) ^ (3 / 5 : ℝ) < (twoFullW n : ℝ) ^ 3 := by
        have h1 : (B : ℝ) ^ (3 / 5 : ℝ) = ((B : ℝ) ^ (1 / 5 : ℝ)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B)]; norm_num
        rw [h1]
        exact pow_lt_pow_left₀ hW_gtR (by positivity) (by decide)
      have hn_le : (n : ℝ) ≤ M_F * (B : ℝ) ^ 3 := by
        have hnat : n ≤ (cubicSumCoeff F + 1) * B ^ 3 :=
          (eval_cubic_natAbs_le h hx_sm).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
        have hR : (n : ℝ) ≤ (((cubicSumCoeff F + 1) * B ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        refine hR.trans ?_
        dsimp [M_F]; push_cast; exact le_rfl
      have hY_sq : (twoFullY n : ℝ) ^ 2 ≤ M_F * (B : ℝ) ^ (12 / 5 : ℝ) := by
        have hprodR : (twoFullW n : ℝ) ^ 3 * (twoFullY n : ℝ) ^ 2 ≤ M_F * (B : ℝ) ^ 3 := by
          have hcast : ((twoFullW n) ^ 3 * (twoFullY n) ^ 2 : ℝ) = (n : ℝ) := by
            exact_mod_cast hfac_x
          linarith
        have hB_split : M_F * (B : ℝ) ^ 3 = (B : ℝ) ^ (3 / 5 : ℝ) * (M_F * (B : ℝ) ^ (12 / 5 : ℝ)) := by
          have hpow : (B : ℝ) ^ (3 : ℕ) = (B : ℝ) ^ (3 / 5 : ℝ) * (B : ℝ) ^ (12 / 5 : ℝ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < B), ← Real.rpow_natCast]
            norm_num
          rw [← Real.rpow_natCast (B : ℝ) 3] at *
          rw [hpow]; ring
        have h2 : (B : ℝ) ^ (3 / 5 : ℝ) * (twoFullY n : ℝ) ^ 2 ≤
            (B : ℝ) ^ (3 / 5 : ℝ) * (M_F * (B : ℝ) ^ (12 / 5 : ℝ)) := by
          calc (B : ℝ) ^ (3 / 5 : ℝ) * (twoFullY n : ℝ) ^ 2
              ≤ (twoFullW n : ℝ) ^ 3 * (twoFullY n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hW3_gt.le (sq_nonneg _)
            _ ≤ (B : ℝ) ^ (3 / 5 : ℝ) * (M_F * (B : ℝ) ^ (12 / 5 : ℝ)) := by
                rw [← hB_split]; exact hprodR
        exact le_of_mul_le_mul_left h2 (by positivity)
      have hY_le_floor : twoFullY n ≤ Y_max := by
        refine le_trans ?_ (le_max_right 1 _)
        apply Nat.le_floor
        have hsq_rhs : (Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ)) ^ 2 =
            M_F * (B : ℝ) ^ (12 / 5 : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((B : ℝ) ^ (6 / 5 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg B)]
          norm_num
        nlinarith [hY_sq, hsq_rhs, show 0 ≤ (twoFullY n : ℝ) from Nat.cast_nonneg _,
          show 0 ≤ Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ) by positivity]
      exact mem_Icc.mpr ⟨hYx, hY_le_floor⟩
    have hcard_img : (#(S_hi.image param_hi) : ℝ) ≤ Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ) := by
      have h1 : #(S_hi.image param_hi) ≤ Y_max :=
        (card_le_card himg_hi).trans (by simp [Nat.card_Icc])
      exact (Nat.cast_le.mpr h1).trans hYmax_le
    have hsum_hi : (#S_hi : ℝ) ≤ (#(S_hi.image param_hi) : ℝ) * (C₁ * (B : ℝ) ^ (12 * θ₂)) := by
      rw [Finset.card_eq_sum_card_image param_hi S_hi, Nat.cast_sum]
      exact (sum_le_sum hfib_hi).trans (by simp)
    have hB_exp : (B : ℝ) ^ (6 / 5 : ℝ) * (B : ℝ) ^ (12 * θ₂) ≤
        (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < B)]
      exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by dsimp [θ₂]; linarith)
    calc (#S_hi : ℝ) ≤ (Real.sqrt M_F * (B : ℝ) ^ (6 / 5 : ℝ)) * (C₁ * (B : ℝ) ^ (12 * θ₂)) :=
          hsum_hi.trans (mul_le_mul_of_nonneg_right hcard_img (by positivity))
      _ = (C₁ * Real.sqrt M_F) * ((B : ℝ) ^ (6 / 5 : ℝ) * (B : ℝ) ^ (12 * θ₂)) := by ring
      _ ≤ (C₁ * Real.sqrt M_F) * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) :=
          mul_le_mul_of_nonneg_left hB_exp (by positivity)
  -- Bound #S_lo via Curve 2
  have hSlo_le : (#S_lo : ℝ) ≤ (32 * C₂) * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
    let W_max : ℕ := max 1 W_cut
    have hWmax_le_B : W_max ≤ B := by
      dsimp [W_max, W_cut]
      refine max_le hB ?_
      have h1 : (B : ℝ) ^ (1 / 5 : ℝ) ≤ (B : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (B : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
      exact Nat.floor_le_of_le h1
    have hWmax_leR : (W_max : ℝ) ≤ (B : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp [W_max, W_cut]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hB_ge1 (by norm_num)) (Nat.floor_le (by positivity))
    let param_lo (x : PointP2) : ℤ × ℤ :=
      (intSign (eval x F) * (twoFullW (eval x F).natAbs : ℤ),
        intSign (vFn x) * (sqCore (vFn x).natAbs : ℤ))
    let yFn (x : PointP2) : ℤ := (twoFullY (eval x F).natAbs : ℤ)
    let tFn (x : PointP2) : ℤ := (sqRoot (vFn x).natAbs : ℤ)
    have hfib_lo : ∀ pz ∈ S_lo.image param_lo,
        (#(S_lo.filter fun x => param_lo x = pz) : ℝ) ≤ C₂ * (B : ℝ) ^ (9 * θ₂) := by
      intro pz hpz
      obtain ⟨x₀, hx₀_lo, rfl⟩ := mem_image.mp hpz
      obtain ⟨hx₀_vnz, hW₀_le⟩ := mem_filter.mp hx₀_lo
      obtain ⟨hx₀S, hv₀_ne⟩ := mem_filter.mp hx₀_vnz
      obtain ⟨hW₀_pos, _, _⟩ :=
        twoFull_decomp (Int.natAbs_pos.mpr (hS x₀ hx₀S).2.2.1) (isMFull_natAbs (hS x₀ hx₀S).2.2.2.1)
      obtain ⟨hsq₀_pos, _, _, _⟩ := sqCore_mul_sqRoot_sq (Int.natAbs_pos.mpr hv₀_ne)
      let w₀ : ℤ := (param_lo x₀).1
      let z₀ : ℤ := (param_lo x₀).2
      have hw₀_ne : w₀ ≠ 0 :=
        mul_ne_zero (intSign_ne_zero _) (by exact_mod_cast (by omega : twoFullW (eval x₀ F).natAbs ≠ 0))
      have hz₀_ne : z₀ ≠ 0 :=
        mul_ne_zero (intSign_ne_zero _) (by exact_mod_cast (by omega : sqCore (vFn x₀).natAbs ≠ 0))
      have hw₀_abs : w₀.natAbs ≤ B := by
        dsimp [w₀, param_lo]
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hs1 : (intSign (eval x₀ F)).natAbs = 1 := by
          unfold intSign; split_ifs <;> rfl
        rw [hs1, one_mul]
        exact ((not_lt.mp hW₀_le).trans (le_max_right 1 W_cut)).trans hWmax_le_B
      refine hquad B hB e₁ e₂ he₁ he₂ hc₃ hDf w₀ z₀ hw₀_ne hw₀_abs hz₀_ne
        (S_lo.filter fun x => param_lo x = param_lo x₀)
        (fun x hx y hy => hsep x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
          y (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1)
        (fun x hx => (hS x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2.1)
        uFn vFn yFn tFn fun x hx => ?_
      obtain ⟨hx_lo, hpz_eq⟩ := mem_filter.mp hx
      obtain ⟨hx_vnz, _⟩ := mem_filter.mp hx_lo
      obtain ⟨hxS, hvx_ne⟩ := mem_filter.mp hx_vnz
      obtain ⟨_, _, hFx_ne, hFx_mf, hx_eq, hu_le, hv_le⟩ := hS x hxS
      obtain ⟨_, _, hfac_x⟩ := twoFull_decomp (Int.natAbs_pos.mpr hFx_ne) (isMFull_natAbs hFx_mf)
      obtain ⟨_, hrt_pos, _, hsq_x⟩ := sqCore_mul_sqRoot_sq (Int.natAbs_pos.mpr hvx_ne)
      have hw_eq : (param_lo x).1 = w₀ := congrArg Prod.fst hpz_eq
      have hz_eq : (param_lo x).2 = z₀ := congrArg Prod.snd hpz_eq
      have ht_ne : tFn x ≠ 0 := by dsimp [tFn]; exact_mod_cast (by omega : sqRoot (vFn x).natAbs ≠ 0)
      have hv_eq : vFn x = z₀ * (tFn x) ^ 2 := by
        rw [← hz_eq]
        dsimp [param_lo, tFn]
        have hsqZ : (sqCore (vFn x).natAbs : ℤ) * (sqRoot (vFn x).natAbs : ℤ) ^ 2 =
            ((vFn x).natAbs : ℤ) := by exact_mod_cast hsq_x
        exact (calc intSign (vFn x) * (sqCore (vFn x).natAbs : ℤ) * (sqRoot (vFn x).natAbs : ℤ) ^ 2
              = intSign (vFn x) * ((sqCore (vFn x).natAbs : ℤ) * (sqRoot (vFn x).natAbs : ℤ) ^ 2) := by ring
            _ = intSign (vFn x) * ((vFn x).natAbs : ℤ) := by rw [hsqZ]
            _ = vFn x := intSign_mul_natAbs (vFn x)).symm
      have hfeq : eval x F = w₀ ^ 3 * (yFn x) ^ 2 := by
        rw [← hw_eq]
        dsimp [param_lo, yFn]
        rw [mul_pow, intSign_cube]
        have hfacZ : (twoFullW (eval x F).natAbs : ℤ) ^ 3 *
            (twoFullY (eval x F).natAbs : ℤ) ^ 2 = ((eval x F).natAbs : ℤ) := by
          exact_mod_cast hfac_x
        exact (calc intSign (eval x F) * (twoFullW (eval x F).natAbs : ℤ) ^ 3 *
                (twoFullY (eval x F).natAbs : ℤ) ^ 2
              = intSign (eval x F) * ((twoFullW (eval x F).natAbs : ℤ) ^ 3 *
                  (twoFullY (eval x F).natAbs : ℤ) ^ 2) := by ring
            _ = intSign (eval x F) * ((eval x F).natAbs : ℤ) := by rw [hfacZ]
            _ = eval x F := intSign_mul_natAbs (eval x F)).symm
      exact ⟨hx_eq, hu_le, hv_le, hv_eq, ht_ne, hfeq⟩
    let W_box : Finset ℤ :=
      ((Icc 1 W_max) ×ˢ ({1, -1} : Finset ℤ)).image fun p : ℕ × ℤ => p.2 * (p.1 : ℤ)
    let Z_box : Finset ℤ :=
      ((Icc 1 (8 * B)) ×ˢ ({1, -1} : Finset ℤ)).image fun p : ℕ × ℤ => p.2 * (p.1 : ℤ)
    have himg_lo : S_lo.image param_lo ⊆ W_box ×ˢ Z_box := by
      intro pz hpz
      obtain ⟨x, hx_lo, rfl⟩ := mem_image.mp hpz
      obtain ⟨hx_vnz, hW_le⟩ := mem_filter.mp hx_lo
      obtain ⟨hxS, hvx_ne⟩ := mem_filter.mp hx_vnz
      obtain ⟨_, _, hFx_ne, hFx_mf, _, _, hv_le⟩ := hS x hxS
      obtain ⟨hWx_pos, _, _⟩ := twoFull_decomp (Int.natAbs_pos.mpr hFx_ne) (isMFull_natAbs hFx_mf)
      obtain ⟨hsq_pos, _, hsq_le, _⟩ := sqCore_mul_sqRoot_sq (Int.natAbs_pos.mpr hvx_ne)
      have hWx_le : twoFullW (eval x F).natAbs ≤ W_max :=
        (not_lt.mp hW_le).trans (le_max_right 1 W_cut)
      have hZx_le : sqCore (vFn x).natAbs ≤ 8 * B := hsq_le.trans hv_le
      exact mem_product.mpr
        ⟨mem_image.mpr ⟨(twoFullW (eval x F).natAbs, intSign (eval x F)),
          mem_product.mpr ⟨mem_Icc.mpr ⟨hWx_pos, hWx_le⟩, intSign_mem _⟩, rfl⟩,
         mem_image.mpr ⟨(sqCore (vFn x).natAbs, intSign (vFn x)),
          mem_product.mpr ⟨mem_Icc.mpr ⟨hsq_pos, hZx_le⟩, intSign_mem _⟩, rfl⟩⟩
    have h2 : #({1, -1} : Finset ℤ) ≤ 2 := (card_insert_le 1 {-1}).trans (by rw [card_singleton])
    have hWbox_le : #W_box ≤ 2 * W_max := by
      dsimp [W_box]
      refine card_image_le.trans ?_
      rw [card_product, Nat.card_Icc]
      have : W_max + 1 - 1 = W_max := by dsimp [W_max]
      rw [this, mul_comm]; exact Nat.mul_le_mul_right _ h2
    have hZbox_le : #Z_box ≤ 16 * B := by
      dsimp [Z_box]
      refine card_image_le.trans ?_
      rw [card_product, Nat.card_Icc]
      have : 8 * B + 1 - 1 = 8 * B := by omega
      rw [this]
      calc (8 * B) * #({1, -1} : Finset ℤ) ≤ (8 * B) * 2 := Nat.mul_le_mul_left _ h2
        _ = 16 * B := by ring
    have hcard_lo_img : (#(S_lo.image param_lo) : ℝ) ≤ 32 * (B : ℝ) ^ (6 / 5 : ℝ) := by
      have hnat : #(S_lo.image param_lo) ≤ (2 * W_max) * (16 * B) :=
        (card_le_card himg_lo).trans (by rw [card_product]; exact Nat.mul_le_mul hWbox_le hZbox_le)
      have hR : (#(S_lo.image param_lo) : ℝ) ≤ 32 * (W_max : ℝ) * (B : ℝ) := by
        have h1 : (#(S_lo.image param_lo) : ℝ) ≤ (((2 * W_max) * (16 * B) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        refine h1.trans ?_; push_cast; linarith
      calc (#(S_lo.image param_lo) : ℝ) ≤ 32 * (W_max : ℝ) * (B : ℝ) := hR
        _ ≤ 32 * (B : ℝ) ^ (1 / 5 : ℝ) * (B : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWmax_leR (by norm_num))
              (Nat.cast_nonneg B)
        _ = 32 * ((B : ℝ) ^ (1 / 5 : ℝ) * (B : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 32 * (B : ℝ) ^ (6 / 5 : ℝ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < B)]; norm_num
    have hsum_lo : (#S_lo : ℝ) ≤ (#(S_lo.image param_lo) : ℝ) * (C₂ * (B : ℝ) ^ (9 * θ₂)) := by
      rw [Finset.card_eq_sum_card_image param_lo S_lo, Nat.cast_sum]
      exact (sum_le_sum hfib_lo).trans (by rw [sum_const, nsmul_eq_mul])
    have hB_exp : (B : ℝ) ^ (6 / 5 : ℝ) * (B : ℝ) ^ (9 * θ₂) ≤
        (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < B)]
      exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by dsimp [θ₂]; linarith)
    calc (#S_lo : ℝ) ≤ (32 * (B : ℝ) ^ (6 / 5 : ℝ)) * (C₂ * (B : ℝ) ^ (9 * θ₂)) :=
          hsum_lo.trans (mul_le_mul_of_nonneg_right hcard_lo_img (by positivity))
      _ = (32 * C₂) * ((B : ℝ) ^ (6 / 5 : ℝ) * (B : ℝ) ^ (9 * θ₂)) := by ring
      _ ≤ (32 * C₂) * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) :=
          mul_le_mul_of_nonneg_left hB_exp (by positivity)
  have h1_le_Bpow : (1 : ℝ) ≤ (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) :=
    Real.one_le_rpow hB_ge1 (by linarith)
  have hSv0_R : (#S_v0 : ℝ) ≤ 1 * (B : ℝ) ^ ((3 : ℝ) / (2 : ℝ) + η) := by
    have h1 : (#S_v0 : ℝ) ≤ 1 := by exact_mod_cast hSv0_le
    nlinarith
  have hS_eqR : (#S : ℝ) = (#S_v0 : ℝ) + (#S_hi : ℝ) + (#S_lo : ℝ) := by
    rw [hS_split, hSvnz_split]; push_cast; ring
  rw [hS_eqR]
  dsimp [C_tr₂]
  linarith only [hSv0_R, hShi_le, hSlo_le]

/-- Line-uniform Campana rational point bound on any `ℚ`-rational line `{∑ aᵢ xᵢ = 0} ⊂ ℙ²`
for `m_orb ∈ {2, 3}`, away from `ℚ`-rational flex tangent lines. -/
theorem uniform_line_campana_bound {F : CubicForm} (h : F.IsHomogeneous 3) (hs : SmoothCubic F)
    {m_orb : ℕ} (hm_orb : m_orb ∈ ({2, 3} : Set ℕ)) {η : ℝ} (hη : 0 < η) :
    ∃ C_line : ℝ, 1 ≤ C_line ∧
      ∀ (B : ℕ), 1 ≤ B →
        ∀ (a : PointP2), a ≠ 0 →
          ∀ (S : Finset PointP2), ProjectiveSeparatedP2 S →
            (∀ x ∈ S, IsPrimitiveP2 x ∧ SmallP2 B x ∧ eval x F ≠ 0 ∧
              IsMFull m_orb (eval x F) ∧ OffFlexLines F x ∧
              ∑ i : Fin 3, a i * x i = 0) →
            (#S : ℝ) ≤ C_line * (B : ℝ) ^ ((3 : ℝ) / (m_orb : ℝ) + η) := by
  obtain ⟨C_tan, hCtan1, htan⟩ := simple_tangent_line_bound h hm_orb hη
  obtain ⟨C_tr₂, hCtr₂1, htr₂⟩ := transversal_line_two_bound h hη
  obtain ⟨C_tr₃, hCtr₃1, htr₃⟩ := transversal_line_three_bound h hη
  let C_line : ℝ := max C_tan (max C_tr₂ C_tr₃)
  have hCline1 : 1 ≤ C_line := hCtan1.trans (le_max_left _ _)
  refine ⟨C_line, hCline1, fun B hB a ha S hsep hS => ?_⟩
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have h1_pow : (1 : ℝ) ≤ (B : ℝ) ^ ((3 : ℝ) / (m_orb : ℝ) + η) :=
    Real.one_le_rpow hB_ge1 (by positivity)
  by_cases hcard1 : #S ≤ 1
  · have hSR : (#S : ℝ) ≤ 1 := by exact_mod_cast hcard1
    nlinarith
  obtain ⟨x₀, hx₀, x₁, hx₁, hx01⟩ := one_lt_card.mp (not_le.mp hcard1)
  have hx_nz : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := (hS x hx).1.exists_ne_zero
    exact hi (by simp [h0])
  have hcr01 : cross3Int x₀ x₁ ≠ 0 := by
    intro hcr0
    obtain ⟨j, hj⟩ := (hS x₁ hx₁).1.exists_ne_zero
    have hjQ : (x₁ j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj
    have hprop : ∀ i : Fin 3, (x₀ i : ℚ) = ((x₀ j : ℚ) / (x₁ j : ℚ)) * (x₁ i : ℚ) := by
      intro i
      field_simp [hjQ]
      have hcross_ij : x₀ i * x₁ j - x₀ j * x₁ i = 0 := by
        have hcr0_0 := congrFun hcr0 0
        have hcr0_1 := congrFun hcr0 1
        have hcr0_2 := congrFun hcr0 2
        dsimp [cross3Int] at hcr0_0 hcr0_1 hcr0_2
        fin_cases i <;> fin_cases j <;> dsimp <;> linarith
      have hQ : (x₀ i : ℚ) * (x₁ j : ℚ) - (x₀ j : ℚ) * (x₁ i : ℚ) = 0 := by
        exact_mod_cast hcross_ij
      linarith
    have hc_ne : (x₀ j : ℚ) / (x₁ j : ℚ) ≠ 0 := by
      intro hc0
      apply hx_nz x₀ hx₀
      ext i
      have hiQ := hprop i
      rw [hc0, zero_mul] at hiQ
      exact_mod_cast hiQ
    exact hx01 (hsep x₀ hx₀ x₁ hx₁ ⟨_, hc_ne, hprop⟩)
  have hnot_flex : ¬ IsFlexLine F a := fun hfl =>
    (hS x₀ hx₀).2.2.2.2.1 a hfl (hS x₀ hx₀).2.2.2.2.2
  obtain ⟨e₁, e₂, he₁_a, he₂_a, hcr_e, he₁_F, he₁_sm, he₂_sm, huniq, hspan⟩ :=
    exists_shifted_line_basis h hs ha (hS x₀ hx₀).2.1 (hS x₁ hx₁).2.1
      (hS x₀ hx₀).2.2.2.2.2 (hS x₁ hx₁).2.2.2.2.2 hcr01
  let uvPair (x : PointP2) : ℤ × ℤ :=
    if hx : x ∈ S then
      (Classical.choose (hspan x (hS x hx).2.2.2.2.2 (hS x hx).2.1),
        Classical.choose (Classical.choose_spec (hspan x (hS x hx).2.2.2.2.2 (hS x hx).2.1)))
    else (0, 0)
  let uFn (x : PointP2) : ℤ := (uvPair x).1
  let vFn (x : PointP2) : ℤ := (uvPair x).2
  have huv_spec (x : PointP2) (hx : x ∈ S) :
      x = (fun i => uFn x * e₁ i + vFn x * e₂ i) ∧
        (uFn x).natAbs ≤ 2 * B ∧ (vFn x).natAbs ≤ 8 * B := by
    simp only [uFn, vFn, uvPair, hx, ↓reduceDIte]
    exact Classical.choose_spec
      (Classical.choose_spec (hspan x (hS x hx).2.2.2.2.2 (hS x hx).2.1))
  by_cases hDf : binDiscr (binCoeff F e₁ e₂ 3) (binCoeff F e₁ e₂ 2)
      (binCoeff F e₁ e₂ 1) (binCoeff F e₁ e₂ 0) = 0
  · refine (htan B hB a e₁ e₂ ha he₁_a he₂_a hcr_e he₁_F hnot_flex hDf huniq S uFn vFn
      fun x hx => ⟨(hS x hx).2.1, (hS x hx).2.2.1, (hS x hx).2.2.2.1, (huv_spec x hx).1⟩).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rcases Set.mem_insert_iff.mp hm_orb with rfl | hm3
    · have h2 := htr₂ B hB e₁ e₂ he₁_sm he₂_sm he₁_F hDf S hsep uFn vFn fun x hx =>
        ⟨hx_nz x hx, (hS x hx).2.1, (hS x hx).2.2.1, (hS x hx).2.2.2.1,
          (huv_spec x hx).1, (huv_spec x hx).2.1, (huv_spec x hx).2.2⟩
      push_cast
      refine h2.trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · have rfl3 : m_orb = 3 := Set.mem_singleton_iff.mp hm3
      subst rfl3
      have h3 := htr₃ B hB e₁ e₂ he₁_sm he₂_sm hDf S hsep uFn vFn fun x hx =>
        ⟨hx_nz x hx, (hS x hx).2.1, (hS x hx).2.2.1, (hS x hx).2.2.2.1,
          (huv_spec x hx).1, (huv_spec x hx).2.1, (huv_spec x hx).2.2⟩
      have hdiv3 : (3 : ℝ) / ((3 : ℕ) : ℝ) + η = (1 : ℝ) + η := by push_cast; ring
      rw [hdiv3]
      refine h3.trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)


/-! ## Section 5: Unified `curve_bound_campana` and `extract_campana` for `iterate_sieve` -/

private lemma degree_one_dual_vec {p : Curve} (hp : Prime p) (hd1 : p.totalDegree ≤ 1) :
    ∃ a : PointP2, a ≠ 0 ∧
      ∀ z : Point, z 3 ≠ 0 → eval (proj z) p = 0 →
        ∑ i : Fin 3, a i * baseVec z i = 0 := by
  let m₀ : Fin 2 →₀ ℕ := 0
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hsupp : p.support ⊆ ({m₀, m₁, m₂} : Finset (Fin 2 →₀ ℕ)) := by
    intro m hm
    have hsum : m.sum (fun _ e => e) ≤ 1 := (le_totalDegree hm).trans hd1
    have h01 : m 0 + m 1 ≤ 1 := by
      have hf : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    simp only [mem_insert, mem_singleton]
    by_cases h0 : m 0 = 0
    · by_cases h1 : m 1 = 0
      · left; ext i; fin_cases i <;> simp [m₀, h0, h1]
      · right; right; ext i; fin_cases i <;> simp [m₂, h0]; omega
    · right; left; ext i; fin_cases i <;> simp [m₁] <;> omega
  let q₂ : ℚ := p.coeff m₀
  let q₀ : ℚ := p.coeff m₁
  let q₁ : ℚ := p.coeff m₂
  have hm01 : m₀ ≠ m₁ := by
    intro he; have := congrFun (congrArg DFunLike.coe he) 0; simp [m₀, m₁] at this
  have hm02 : m₀ ≠ m₂ := by
    intro he; have := congrFun (congrArg DFunLike.coe he) 1; simp [m₀, m₂] at this
  have hm12 : m₁ ≠ m₂ := by
    intro he; have := congrFun (congrArg DFunLike.coe he) 0; simp [m₁, m₂] at this
  have hp_eq : p = monomial m₀ q₂ + monomial m₁ q₀ + monomial m₂ q₁ := by
    conv_lhs => rw [p.as_sum]
    rw [sum_subset hsupp (fun m _ hnot => by rw [notMem_support_iff.mp hnot, monomial_zero])]
    rw [sum_insert (by simp [hm01, hm02]), sum_insert (by simp [hm12]), sum_singleton]
    dsimp [q₂, q₀, q₁]
    abel
  have hq_nz : q₀ ≠ 0 ∨ q₁ ≠ 0 := by
    by_contra! h0
    have hpC : p = C q₂ := by
      rw [hp_eq, h0.1, h0.2, monomial_zero, monomial_zero, add_zero, add_zero]
      exact congrFun monomial_zero' q₂
    have hdeg0 : p.totalDegree = 0 := by rw [hpC, totalDegree_C]
    have hpos := pos_degree hp
    omega
  let D : ℕ := q₀.den * q₁.den * q₂.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos q₀.pos q₁.pos) q₂.pos
  have hD_neQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let a : PointP2 :=
    ![q₀.num * ((q₁.den * q₂.den : ℕ) : ℤ),
      q₁.num * ((q₀.den * q₂.den : ℕ) : ℤ),
      q₂.num * ((q₀.den * q₁.den : ℕ) : ℤ)]
  have ha0 : (a 0 : ℚ) = (D : ℚ) * q₀ := by
    dsimp [a, D]; push_cast
    calc (q₀.num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ))
        = (q₀ * (q₀.den : ℚ)) * ((q₁.den : ℚ) * (q₂.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = (q₀.den : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) * q₀ := by ring
  have ha1 : (a 1 : ℚ) = (D : ℚ) * q₁ := by
    dsimp [a, D]; push_cast
    calc (q₁.num : ℚ) * ((q₀.den : ℚ) * (q₂.den : ℚ))
        = (q₁ * (q₁.den : ℚ)) * ((q₀.den : ℚ) * (q₂.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = (q₀.den : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) * q₁ := by ring
  have ha2 : (a 2 : ℚ) = (D : ℚ) * q₂ := by
    dsimp [a, D]; push_cast
    calc (q₂.num : ℚ) * ((q₀.den : ℚ) * (q₁.den : ℚ))
        = (q₂ * (q₂.den : ℚ)) * ((q₀.den : ℚ) * (q₁.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = (q₀.den : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) * q₂ := by ring
  have ha_ne : a ≠ 0 := by
    intro ha0_vec
    rcases hq_nz with hq0 | hq1
    · have h0 : (a 0 : ℚ) = 0 := by simp [ha0_vec]
      rw [ha0] at h0
      exact hq0 ((mul_eq_zero.mp h0).resolve_left hD_neQ)
    · have h1 : (a 1 : ℚ) = 0 := by simp [ha0_vec]
      rw [ha1] at h1
      exact hq1 ((mul_eq_zero.mp h1).resolve_left hD_neQ)
  refine ⟨a, ha_ne, fun z hz3 heval => ?_⟩
  have hz3Q : (z 3 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz3
  have hev_expand : eval (proj z) p =
      q₂ + q₀ * ((z 0 : ℚ) / (z 3 : ℚ)) + q₁ * ((z 1 : ℚ) / (z 3 : ℚ)) := by
    rw [hp_eq, map_add, map_add]
    simp only [m₀, m₁, m₂, eval_monomial, Finsupp.prod_zero_index, mul_one,
      Finsupp.prod_single_index, pow_zero, pow_one, proj, frame,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hev_expand] at heval
  have hsumQ : (a 0 : ℚ) * (baseVec z 0 : ℚ) + (a 1 : ℚ) * (baseVec z 1 : ℚ) +
      (a 2 : ℚ) * (baseVec z 2 : ℚ) = 0 := by
    rw [ha0, ha1, ha2]
    change (D : ℚ) * q₀ * (z 0 : ℚ) + (D : ℚ) * q₁ * (z 1 : ℚ) +
      (D : ℚ) * q₂ * (z 3 : ℚ) = 0
    have hmul : (D : ℚ) * (z 3 : ℚ) *
        (q₂ + q₀ * ((z 0 : ℚ) / (z 3 : ℚ)) + q₁ * ((z 1 : ℚ) / (z 3 : ℚ))) = 0 := by
      rw [heval, mul_zero]
    field_simp [hz3Q] at hmul
    linarith only [hmul]
  rw [Fin.sum_univ_three]
  exact_mod_cast hsumQ

lemma line_locus_campana_bound {F : CubicForm} (h : F.IsHomogeneous 3) (hs_cub : SmoothCubic F)
    {m_orb : ℕ} (hm_orb : m_orb ∈ ({2, 3} : Set ℕ)) {K₀ : ℕ} (hK₀ : 0 < K₀) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ z ∈ s, ChartCampana F m_orb (X ^ (m_orb * K₀)) z) →
      Set.InjOn proj s →
      ∀ p : Curve, Prime p → p.totalDegree ≤ 1 →
        #(locus proj s p) ≤ X ^ (3 * K₀ + 3) := by
  let η : ℝ := 1 / (2 * (K₀ : ℝ))
  have hK₀_posR : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C_line, hCline1, hline⟩ := uniform_line_campana_bound h hs_cub hm_orb hη
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈C_line⌉₊]
    with X hX2 hXC s hs hi p hp hd1
  let r := locus proj s p
  have sub : r ⊆ s := locus_sub _ _ _
  obtain ⟨a, ha_ne, ha_vanish⟩ := degree_one_dual_vec hp hd1
  have hinj_base : Set.InjOn baseVec r := by
    intro z₁ hz₁ z₂ hz₂ hbv
    apply hi (sub hz₁) (sub hz₂)
    have h0 : z₁ 0 = z₂ 0 := congrFun hbv 0
    have h1 : z₁ 1 = z₂ 1 := congrFun hbv 1
    have h3 : z₁ 3 = z₂ 3 := congrFun hbv 2
    ext j; fin_cases j <;> simp [proj, frame, h0, h1, h3]
  let S : Finset PointP2 := r.image baseVec
  have hsep_S : ProjectiveSeparatedP2 S := by
    intro x₁ hx₁ x₂ hx₂ ⟨c, hc_ne, hprop⟩
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.mp hx₂
    congr 1
    apply hi (sub hz₁) (sub hz₂)
    have hz₂3 : (z₂ 3 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hs z₂ (sub hz₂)).last
    have h0 := hprop 0; have h1 := hprop 1; have h2 := hprop 2
    change (z₁ 0 : ℚ) = c * (z₂ 0 : ℚ) at h0
    change (z₁ 1 : ℚ) = c * (z₂ 1 : ℚ) at h1
    change (z₁ 3 : ℚ) = c * (z₂ 3 : ℚ) at h2
    ext j
    fin_cases j
    · dsimp [proj, frame, ax]; rw [h0, h2, mul_div_mul_left _ _ hc_ne]
    · dsimp [proj, frame, ax]; rw [h1, h2, mul_div_mul_left _ _ hc_ne]
  have hB_ge1 : 1 ≤ X ^ (m_orb * K₀) := Nat.one_le_pow _ _ (by omega : 0 < X)
  have hS_cond : ∀ x ∈ S, IsPrimitiveP2 x ∧ SmallP2 (X ^ (m_orb * K₀)) x ∧ eval x F ≠ 0 ∧
      IsMFull m_orb (eval x F) ∧ OffFlexLines F x ∧ ∑ i : Fin 3, a i * x i = 0 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have hcz := hs z (sub hz)
    refine ⟨hcz.prim, hcz.small, ?_, ?_, hcz.off, ha_vanish z hcz.last (mem_filter.mp hz).2⟩
    · rw [← hcz.f_eq]; exact hcz.f_ne
    · rw [← hcz.f_eq]; exact hcz.mfull
  have hcard_S := hline (X ^ (m_orb * K₀)) hB_ge1 a ha_ne S hsep_S hS_cond
  have hr_eq : #r = #S := (card_image_of_injOn hinj_base).symm
  have hm_pos : (0 : ℝ) < (m_orb : ℝ) := by
    rcases Set.mem_insert_iff.mp hm_orb with rfl | hm3
    · norm_num
    · rw [Set.mem_singleton_iff.mp hm3]; norm_num
  have hm_le4 : (m_orb : ℝ) / 2 ≤ 2 := by
    rcases Set.mem_insert_iff.mp hm_orb with rfl | hm3
    · norm_num
    · rw [Set.mem_singleton_iff.mp hm3]; norm_num
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hC_le_X : C_line ≤ (X : ℝ) :=
    (Nat.le_ceil C_line).trans (by exact_mod_cast hXC)
  have hB_rpow : (((X ^ (m_orb * K₀) : ℕ) : ℝ) ^ ((3 : ℝ) / (m_orb : ℝ) + η)) ≤
      (X : ℝ) ^ (3 * K₀ + 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (X : ℝ) (m_orb * K₀),
      ← Real.rpow_mul (Nat.cast_nonneg X)]
    have hexp_eq : ((m_orb * K₀ : ℕ) : ℝ) * ((3 : ℝ) / (m_orb : ℝ) + η) =
        3 * (K₀ : ℝ) + (m_orb : ℝ) / 2 := by
      dsimp [η]; push_cast
      field_simp [hm_pos.ne', hK₀_posR.ne']
    rw [hexp_eq, ← Real.rpow_natCast (X : ℝ) (3 * K₀ + 2)]
    refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
    push_cast; linarith only [hm_le4]
  have hrR : (#r : ℝ) ≤ ((X ^ (3 * K₀ + 3) : ℕ) : ℝ) := by
    rw [hr_eq]
    calc (#S : ℝ) ≤ C_line * (((X ^ (m_orb * K₀) : ℕ) : ℝ) ^ ((3 : ℝ) / (m_orb : ℝ) + η)) :=
          hcard_S
      _ ≤ (X : ℝ) * (X : ℝ) ^ (3 * K₀ + 2) :=
          mul_le_mul hC_le_X hB_rpow (by positivity) (Nat.cast_nonneg X)
      _ = ((X ^ (3 * K₀ + 3) : ℕ) : ℝ) := by
          push_cast; rw [pow_succ']; ring
  exact_mod_cast hrR

theorem curve_bound_campana {F : CubicForm} (h : F.IsHomogeneous 3) (hs_cub : SmoothCubic F)
    {m_orb : ℕ} (hm_orb : m_orb ∈ ({2, 3} : Set ℕ)) {K₀ : ℕ} (hK₀ : 0 < K₀) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ z ∈ s, ChartCampana F m_orb (X ^ (m_orb * K₀)) z) →
      Set.InjOn proj s →
      ∀ p : Curve, Prime p → p.totalDegree ≤ d →
        #(locus proj s p) ≤ X ^ (3 * K₀ + 3) := by
  have hm_le3 : m_orb ≤ 3 := by
    rcases Set.mem_insert_iff.mp hm_orb with rfl | hm3
    · decide
    · rw [Set.mem_singleton_iff.mp hm3]
  filter_upwards [eventually_ge_atTop 2, plane_curve_ge_two_bound (m_orb * K₀) d,
    line_locus_campana_bound h hs_cub hm_orb hK₀] with X hX hge2 hle1 s hs hi p hp hd
  by_cases h2 : 2 ≤ p.totalDegree
  · refine (hge2 s (fun z hz => ⟨(hs z hz).small, (hs z hz).last⟩) hi p hp h2 hd).trans ?_
    exact Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_right K₀ hm_le3) 3)
  · exact hle1 s hs hi p hp (by omega)

theorem extract_campana {F : CubicForm} (h : F.IsHomogeneous 3) (hs_cub : SmoothCubic F)
    {m_orb : ℕ} (hm_orb : m_orb ∈ ({2, 3} : Set ℕ)) {K₀ l n : ℕ} (hK₀ : 0 < K₀)
    (hl : budget n ≤ l) (hk : budget n + (3 * K₀ + 3) ≤ stock l n) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ z ∈ s, ChartCampana F m_orb (X ^ (m_orb * K₀)) z) →
      Set.InjOn proj s →
      X ^ stock l n ≤ #s →
      ∃ (v : Finset Point) (t : Finset ℕ),
        (∀ x ∈ v, ChartCampana F m_orb (X ^ (m_orb * K₀)) x) ∧
        0 < #v ∧ Sparse proj d v X ∧ #t = n ∧
        Close X l (labelCampana X (m_orb * K₀)) v t := by
  filter_upwards [curve_bound_campana h hs_cub hm_orb hK₀ d, prime_supply l,
    eventually_ge_atTop 3,
    eventually_ge_atTop (64 * (labelCostCampana (m_orb * K₀) F + 1)),
    eventually_ge_atTop (2 * (2 * d + 1) ^ 2),
    eventually_ge_atTop n] with X hc hpr hX hC hd hn s hs hi hsize
  have sp : Sparse proj d s (X ^ budget n) := by
    intro p hp hg
    refine le_trans (Nat.mul_le_mul_left _ (hc s hs hi p hp hg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X ^ l := by
    simp only [card_empty, zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v, t, hv, hpos, hsp, ht, _, ht'⟩ :=
    iterate_sieve (labelCampana_good h hX hs hi) hi hl hC hd hsize sp hpr ∅ hn'
  exact ⟨v, t, fun x hx => hs x (hv hx), hpos, hsp, ht, ht'⟩

end TruthMines.PlaneCubicCampana

end
