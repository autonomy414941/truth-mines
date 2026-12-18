import TruthMines.DelPezzoDegreeTwo.Model
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Uniform plane-curve and rational-line determinant bounds on degree-two del Pezzo surfaces

To run the multi-prime separating sieve on `X : y² = F(x₀, x₁, x₂)` projected to
`ℙ²` via `π(x₀, x₁, x₂, y) = (x₀ / x₂, x₁ / x₂)`, we need an upper bound
`#(locus proj s p) ≤ X^(K + 4)` uniform in the coefficients of **every** irreducible
plane curve `p ∈ ℚ[U, V]` of bounded degree `≤ d`:

1. **Degree `≥ 2` (`plane_curve_ge_two_bound`)**: Applying linear elimination and good
   mod-`q` tangent reduction directly to the weight-`1` base coordinates `(x₀, x₁, x₂)`
   (`zeroTwo x`) forces `q³ ∣ minor x y z 0 1` within each mod-`q` residue class for
   `q > 2 X^K`, making every residue class collinear in `ℙ²`. An invertible affine shear
   shows that an irreducible polynomial `p ∈ ℚ[U, V]` of total degree `≥ 2` cannot vanish
   identically on any affine line, giving `≤ d` points per class across `≤ d q` classes.
2. **Degree `1` (`line_locus_dp2_bound`)**: Over a rational line `ℓ ⊂ ℙ²`, `π⁻¹(ℓ)` is a
   double cover `y² = F|_ℓ(u)` where `F|_ℓ ∈ ℚ[u]` has degree `≤ 4` and is **not** a square
   in `ℚ[u]` by `OffExceptional`. At an odd prime `q ∈ (X^(K+2), X^(K+3)]` of good
   reduction for the `y`-coordinate and line denominator, Newton–Hensel iteration in
   `(ℤ / q^L ℤ)[T]` (`L = N(N - 1)/2`, `N = 4(K + 1)`) expresses `y / x₂²` on each mod-`q`
   fiber `(u₀, y₀)` as a fixed polynomial in `δ = u - u₀ ∈ q (ℤ / q^L ℤ)`. Multilinear
   alternating expansion of the `N × N` monomial determinant on
   `{1, …, u^(2d), w_y, …, w_y u^(2d - 2)}` (`d = K + 1`) proves `q^L ∣ det M`, while
   `|det M| ≤ N! (C_F X^(2 K d))^N < q^L` forces `det M = 0` for every `N`-tuple in the
   class. Finite-dimensional rank deficiency produces one nonzero relation
   `A(u) + w_y B(u) = 0` on the entire class, and coprime cancellation in the Euclidean
   domain `ℚ[u]` ensures `A(u)² - F|_ℓ(u) B(u)² ≠ 0` of degree `≤ 4 d`, bounding each
   mod-`q` class by `≤ 4 d` points.
-/

open Real Finset Filter MvPolynomial CubicSurfaces
open scoped Classical
noncomputable section

namespace TruthMines.DelPezzoDegreeTwo

/-! ## Separating linear label with `y`-invertibility guard -/

def labelDP2 (X K : ℕ) (x : Point) : Label :=
  ⟨x 0 + slope X K * x 1, x 3, x 2⟩

def labelCostDP2 (K : ℕ) (F : QuarticForm) : ℕ :=
  max (3 * K + quarticSumCoeff F) (4 * K + 3)

lemma labelDP2_det_expand (X K : ℕ) (x y : Point) :
    (labelDP2 X K x).det (labelDP2 X K y) =
      cross (zeroTwo x) (zeroTwo y) 0 + slope X K * cross (zeroTwo x) (zeroTwo y) 1 := by
  simp only [labelDP2, Label.det, cross]
  dsimp [zeroTwo]
  ring

lemma labelDP2_det_ne {F : QuarticForm} {X K : ℕ} (hX : 3 ≤ X)
    {x y : Point} (hx : ChartDP2 F (X ^ K) x) (hy : ChartDP2 F (X ^ K) y)
    (hne : proj x ≠ proj y) :
    (labelDP2 X K x).det (labelDP2 X K y) ≠ 0 := by
  intro he
  rw [labelDP2_det_expand, add_eq_zero_iff_eq_neg] at he
  have hsmx : Small (X ^ K) (zeroTwo x) := zeroTwo_small hx.small
  have hsmy : Small (X ^ K) (zeroTwo y) := zeroTwo_small hy.small
  have ha : cross (zeroTwo x) (zeroTwo y) 1 = 0 := by
    by_contra hn
    have hl := cross_bound hsmx hsmy 0
    rw [he, Int.natAbs_neg, Int.natAbs_mul,
      show slope X K = (X : ℤ) ^ (2 * K + 1) from rfl,
      Int.natAbs_pow, Int.natAbs_natCast, pow_succ'] at hl
    have hpos : 0 < X := by omega
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)).trans hl))
      (Nat.mul_lt_mul_of_pos_right hX (by positivity))
  rw [ha, mul_zero, neg_zero] at he
  have hw : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hx.last
  have hw' : (y 3 : ℚ) ≠ 0 := by exact_mod_cast hy.last
  have hh (i : Fin 2) (hc : cross (zeroTwo x) (zeroTwo y) (ax i) = 0) :
      proj x i = proj y i := by
    fin_cases i <;>
    · simp only [proj, frame, cross, ax] at hc ⊢
      dsimp [zeroTwo] at hc
      exact (div_eq_div_iff hw hw').mpr (by exact_mod_cast sub_eq_zero.mp hc)
  exact hne (funext fun i => by fin_cases i; exact hh 0 he; exact hh 1 ha)

lemma labelDP2_good {F : QuarticForm} (h : F.IsHomogeneous 4) {X K : ℕ} (hX : 3 ≤ X)
    {s : Finset Point} (hs : ∀ x ∈ s, ChartDP2 F (X ^ K) x) (hi : Set.InjOn proj s) :
    Good X (labelCostDP2 K F) (labelDP2 X K) s := by
  have hpos : 0 < X := by omega
  constructor
  · intro x hx
    have hcx := hs x hx
    refine ⟨mul_ne_zero hcx.last hcx.y_ne, ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_left _ _))
    rw [Label.guard, labelDP2, Int.natAbs_mul]
    have hx3 : (x 3).natAbs ≤ X ^ K := hcx.small 2
    have hx2 : (x 2).natAbs ≤ quarticSumCoeff F * (X ^ K) ^ 2 :=
      y_natAbs_le h hcx.small hcx.surface
    have hq_pow : quarticSumCoeff F ≤ X ^ quarticSumCoeff F :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ X) _)
    calc
      (x 3).natAbs * (x 2).natAbs
          ≤ X ^ K * (quarticSumCoeff F * (X ^ K) ^ 2) := Nat.mul_le_mul hx3 hx2
      _ ≤ X ^ K * (X ^ quarticSumCoeff F * (X ^ K) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_pow)
      _ = X ^ (3 * K + quarticSumCoeff F) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
  · intro x hx y hy hn
    have hcx := hs x hx
    have hcy := hs y hy
    refine ⟨labelDP2_det_ne hX hcx hcy (fun e => hn (hi hx hy e)), ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_right _ _))
    rw [labelDP2_det_expand]
    have hb (i : Fin 4) := cross_bound (zeroTwo_small hcx.small) (zeroTwo_small hcy.small) i
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, show slope X K = (X : ℤ) ^ (2 * K + 1) from rfl,
      Int.natAbs_pow, Int.natAbs_natCast]
    have he (i : Fin 4) : (cross (zeroTwo x) (zeroTwo y) i).natAbs ≤ X ^ (2 * K + 1) := by
      rw [pow_succ']
      exact (hb i).trans (Nat.mul_le_mul_right _ (by omega))
    have ht (i : Fin 4) : (cross (zeroTwo x) (zeroTwo y) i).natAbs ≤ X ^ (4 * K + 2) :=
      (he i).trans (Nat.pow_le_pow_right hpos (by omega))
    rw [pow_succ' X (4 * K + 2)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ X by omega))
    rw [two_mul (X ^ (4 * K + 2))]
    refine Nat.add_le_add (ht 0) ?_
    refine (Nat.mul_le_mul_left _ (he 1)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hpos (by omega)

/-! ## Case 1: Irreducible plane curves of degree `≥ 2` -/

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
          rw [show Φ (X 0) = fΦ 0 by simp [Φ]]
          dsimp [fΦ]
          rw [Ψ.map_add, Ψ.map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X']
          dsimp [fΨ]
          have h1 : (C ((w' 0)⁻¹) : Curve) * C (w' 0) = 1 := by
            rw [← C.map_mul, inv_mul_cancel₀ hw0', C.map_one]
          linear_combination ((X 0 : Curve) - C (a' 0)) * h1
        · change Ψ (Φ (X 1)) = X 1
          rw [show Φ (X 1) = fΦ 1 by simp [Φ]]
          dsimp [fΦ]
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
          rw [show Ψ (X 0) = fΨ 0 by simp [Ψ]]
          dsimp [fΨ]
          rw [Φ.map_mul, Φ.map_sub, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X']
          dsimp [fΦ]
          have h1 : (C ((w' 0)⁻¹) : Curve) * C (w' 0) = 1 := by
            rw [← C.map_mul, inv_mul_cancel₀ hw0', C.map_one]
          linear_combination (X 0 : Curve) * h1
        · change Φ (Ψ (X 1)) = X 1
          rw [show Ψ (X 1) = fΨ 1 by simp [Ψ]]
          dsimp [fΨ]
          rw [Φ.map_sub, Φ.map_sub, Φ.map_mul, eval₂Hom_X', eval₂Hom_C, eval₂Hom_C,
            Φ.map_sub, eval₂Hom_X', eval₂Hom_C]
          dsimp [fΦ]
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
      (∀ x ∈ s, BaseSmall (X ^ K) x ∧ x 3 ≠ 0) →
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
  · change #r ≤ _
    simp [he]
  have hr' (x : Point) (hx' : x ∈ r) : eval (proj x) p = 0 := (mem_filter.mp hx').2
  let r0 : Finset Point := r.image zeroTwo
  have hinj_z : Set.InjOn zeroTwo r := by
    intro x₁ hx₁ x₂ hx₂ hz
    apply hi (sub hx₁) (sub hx₂)
    rw [← zeroTwo_proj x₁, ← zeroTwo_proj x₂, hz]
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
          (cone_bound hX hsm hd ((support_size hd).trans hx) hv' i)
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
        ext b
        simp [zeroTwo_planeImage]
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
  have hpos : 0 < X := by omega
  rw [pow_succ' X (K + 2), ← mul_assoc (planeTestCost K d + 1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hbig)
  rw [add_mul ((2 * d + 1) ^ 2)]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.le_mul_of_pos_right _ (by positivity)
/-! ## Case 2: Rational lines in `ℙ²` via Hensel square-root lifting in `ℤ / q^L ℤ` -/

private lemma cover_sharp {X K k : ℕ} (hX : 2 ≤ X) (hk : k + 1 ≤ X)
    (hh : 4 * X ^ (K + 2) ≤ (X ^ (K + 3)).primeCounting) :
    ∃ t : Finset ℕ, #t = k + 1 ∧
      (∀ q ∈ t, q.Prime ∧ X ^ (K + 2) < q ∧ q ≤ X ^ (K + 3)) ∧
      ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ X ^ k → ∃ q ∈ t, ¬ (q : ℤ) ∣ z := by
  obtain ⟨u, hu, hu'⟩ := fresh_primes hh ∅ (by simp)
  have he : X ≤ X ^ (K + 2) := Nat.le_self_pow (by omega) _
  obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq ((hk.trans he).trans hu.ge)
  refine ⟨t, ht', fun q hq => ?_, fun z hz hb => ?_⟩
  · obtain ⟨hp, hl, hb, _⟩ := hu' q (ht hq)
    exact ⟨hp, hl, hb⟩
  · by_contra! h
    have hc := large_divisors hX hz hb t (fun q hq =>
      ⟨(hu' q (ht hq)).1, he.trans (hu' q (ht hq)).2.1.le, h q hq⟩)
    omega

private lemma zmod_inv_of_not_dvd {q : ℕ} (hq : q.Prime) (L : ℕ) {z : ℤ}
    (hnd : ¬ (q : ℤ) ∣ z) :
    ∃ w : ZMod (q ^ L), (z : ZMod (q ^ L)) * w = 1 := by
  have hco : IsCoprime (q : ℤ) z :=
    (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hnd
  obtain ⟨a, b, hab⟩ := (hco.pow_left : IsCoprime ((q : ℤ) ^ L) z)
  refine ⟨(b : ZMod (q ^ L)), ?_⟩
  have hcast := congrArg (Int.castRingHom (ZMod (q ^ L))) hab
  have hqL : (((q : ℤ) ^ L : ℤ) : ZMod (q ^ L)) = 0 := by
    have h0 : ((q ^ L : ℕ) : ZMod (q ^ L)) = 0 := ZMod.natCast_self (q ^ L)
    exact_mod_cast h0
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom] at hcast
  rw [hqL, mul_zero, zero_add, mul_comm] at hcast
  exact hcast

private lemma finset_sum_ge_binom :
    ∀ (n : ℕ) (s : Finset ℕ), #s = n → n * (n - 1) ≤ 2 * ∑ a ∈ s, a
  | 0, _, _ => by simp
  | n + 1, s, hs => by
    have hs_ne : s.Nonempty := card_pos.mp (by omega)
    let m := s.max' hs_ne
    have hm : m ∈ s := max'_mem s hs_ne
    let s' := s.erase m
    have hs'_card : #s' = n := by
      dsimp [s']
      rw [card_erase_of_mem hm, hs]
      rfl
    have hsub : s' ⊆ range m := by
      intro a ha
      obtain ⟨hne, has⟩ := mem_erase.mp ha
      exact mem_range.mpr (lt_of_le_of_ne (le_max' s a has) hne)
    have hn_le_m : n ≤ m := by
      simpa [hs'_card] using card_le_card hsub
    have hih := finset_sum_ge_binom n s' hs'_card
    have hsum : ∑ a ∈ s, a = m + ∑ a ∈ s', a := (add_sum_erase s id hm).symm
    rw [hsum]
    have hstep : (n + 1) * n ≤ 2 * n + n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
    calc
      (n + 1) * (n + 1 - 1) = (n + 1) * n := by simp
      _ ≤ 2 * n + n * (n - 1) := hstep
      _ ≤ 2 * m + 2 * ∑ a ∈ s', a := Nat.add_le_add (Nat.mul_le_mul_left 2 hn_le_m) hih
      _ = 2 * (m + ∑ a ∈ s', a) := (mul_add 2 m _).symm

private lemma det_natAbs_le {N B : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (hM : ∀ i j, (M i j).natAbs ≤ B) :
    (M.det).natAbs ≤ N.factorial * B ^ N := by
  have hprod_abs : ∀ (s : Finset (Fin N)) (f : Fin N → ℤ),
      (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs :=
    fun s f => Finset.cons_induction (by simp) (fun a t hat ih => by
      rw [prod_cons hat, prod_cons hat, Int.natAbs_mul, ih]) s
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hterm (σ : Equiv.Perm (Fin N)) (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin N)))) :
      (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs ≤ B ^ N := by
    have h1 : (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs =
        ∏ i : Fin N, (M (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [Units.smul_def, hs, hprod_abs]
    rw [h1]
    calc
      ∏ i : Fin N, (M (σ i) i).natAbs ≤ ∏ _i : Fin N, B := by
        gcongr with i _
        exact hM (σ i) i
      _ = B ^ N := by simp
  calc
    ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin N))),
        (Equiv.Perm.sign σ • ∏ i : Fin N, M (σ i) i).natAbs
        ≤ ∑ _σ ∈ (univ : Finset (Equiv.Perm (Fin N))), B ^ N := sum_le_sum hterm
    _ = N.factorial * B ^ N := by simp [Fintype.card_perm]

private lemma zmod_poly_det_vanish {q N : ℕ}
    (_u₀ : ZMod (q ^ (N * (N - 1) / 2)))
    (ξ : Fin N → ZMod (q ^ (N * (N - 1) / 2)))
    (Q : Fin N → Polynomial (ZMod (q ^ (N * (N - 1) / 2)))) :
    let L := N * (N - 1) / 2
    let R := ZMod (q ^ L)
    (Matrix.of (fun i j : Fin N => (Q j).eval ((q : R) * ξ i))).det = 0 := by
  dsimp only
  by_cases hN : N ≤ 1
  · have hL0 : N * (N - 1) / 2 = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl <;> decide
    have : Subsingleton (ZMod (q ^ (N * (N - 1) / 2))) := by
      rw [hL0, pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  let L := N * (N - 1) / 2
  let R := ZMod (q ^ L)
  have hL_pos : 0 < L := by
    have h2 : 2 ≤ N * (N - 1) := by
      have : 2 ≤ N := by omega
      have : 1 ≤ N - 1 := by omega
      exact Nat.mul_le_mul ‹2 ≤ N› ‹1 ≤ N - 1›
    dsimp [L]
    omega
  have hqL_zero : (q : R) ^ L = 0 := by
    have h0 : ((q ^ L : ℕ) : R) = 0 := ZMod.natCast_self (q ^ L)
    rwa [Nat.cast_pow] at h0
  let δ (i : Fin N) : R := (q : R) * ξ i
  have hδ_pow_zero (i : Fin N) (k : ℕ) (hk : L ≤ k) : δ i ^ k = 0 := by
    dsimp [δ]
    rw [mul_pow, show k = L + (k - L) by omega, pow_add (q : R) L (k - L), hqL_zero]
    simp
  have heval_trunc (i j : Fin N) :
      (Q j).eval (δ i) = ∑ k : Fin L, (Q j).coeff k.val * δ i ^ k.val := by
    rw [Polynomial.eval_eq_sum_range]
    let B := max L ((Q j).natDegree + 1)
    have h1 : ∑ k ∈ range ((Q j).natDegree + 1), (Q j).coeff k * δ i ^ k =
        ∑ k ∈ range B, (Q j).coeff k * δ i ^ k := by
      refine sum_subset (range_mono (le_max_right _ _)) fun k _ hnot => ?_
      rw [mem_range, not_lt] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    have h2 : ∑ k ∈ range L, (Q j).coeff k * δ i ^ k =
        ∑ k ∈ range B, (Q j).coeff k * δ i ^ k := by
      refine sum_subset (range_mono (le_max_left _ _)) fun k _ hnot => ?_
      rw [mem_range, not_lt] at hnot
      rw [hδ_pow_zero i k hnot, mul_zero]
    rw [h1, ← h2, ← Fin.sum_univ_eq_sum_range]
  let c (k : Fin L) : Fin N → R := fun j => (Q j).coeff k.val
  let M : Matrix (Fin N) (Fin N) R := Matrix.of (fun i j => (Q j).eval (δ i))
  have hrow : (M : Fin N → Fin N → R) =
      fun i => ∑ k ∈ (univ : Finset (Fin L)), (δ i ^ k.val) • c k := by
    ext i j
    simp only [M, c, Matrix.of_apply, heval_trunc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  change (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)) M = 0
  rw [hrow]
  change (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)).toMultilinearMap
    (fun i => ∑ k ∈ (univ : Finset (Fin L)), (δ i ^ k.val) • c k) = 0
  rw [MultilinearMap.map_sum_finset]
  refine sum_eq_zero fun κ _ => ?_
  have hsmul :
      (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)).toMultilinearMap
        (fun i => (δ i ^ (κ i).val) • c (κ i)) =
      (∏ i : Fin N, δ i ^ (κ i).val) *
        Matrix.detRowAlternating (fun i => c (κ i)) := by
    simpa using
      (Matrix.detRowAlternating : AlternatingMap R (Fin N → R) R (Fin N)).toMultilinearMap.map_smul_univ
        (fun i => δ i ^ (κ i).val) (fun i => c (κ i))
  rw [hsmul]
  by_cases hinj : Function.Injective κ
  · have hinj_val : Function.Injective (fun i : Fin N => (κ i).val) :=
      Fin.val_injective.comp hinj
    have hcard : #((univ : Finset (Fin N)).image (fun i : Fin N => (κ i).val)) = N := by
      rw [card_image_of_injective _ hinj_val, card_univ, Fintype.card_fin]
    have hsum_ge : L ≤ ∑ i : Fin N, (κ i).val := by
      have hb := finset_sum_ge_binom N _ hcard
      rw [sum_image (fun x _ y _ h => hinj_val h)] at hb
      dsimp [L]
      omega
    have hprod_zero : (∏ i : Fin N, δ i ^ (κ i).val) = 0 := by
      calc
        ∏ i : Fin N, δ i ^ (κ i).val
            = ∏ i : Fin N, ((q : R) ^ (κ i).val * ξ i ^ (κ i).val) := by
                refine prod_congr rfl fun i _ => ?_
                dsimp [δ]
                rw [mul_pow]
        _ = ((q : R) ^ ∑ i : Fin N, (κ i).val) * ∏ i : Fin N, ξ i ^ (κ i).val := by
                rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        _ = 0 := by
                rw [show (∑ i : Fin N, (κ i).val) = L + ((∑ i : Fin N, (κ i).val) - L) by omega,
                  pow_add, hqL_zero, zero_mul, zero_mul]
    rw [hprod_zero, zero_mul]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i₁, i₂, hκ_eq, hne⟩ := hinj
    have halt0 : Matrix.detRowAlternating (fun i => c (κ i)) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq (fun i => c (κ i))
        (by simp [hκ_eq]) hne
    rw [halt0, mul_zero]

private lemma hensel_sqrt_poly {R : Type} [CommRing R]
    (H : Polynomial R) (y₀ u_inv qR : R) (hu : 2 * y₀ * u_inv = 1)
    (L : ℕ) :
    ∃ P : Polynomial R,
      ∀ (ξ y ζ : R), y - y₀ = qR * ζ → y ^ 2 = H.eval (qR * ξ) →
        (∃ α : R, P.eval (qR * ξ) - y₀ = qR * α) ∧
        (∃ β : R, y ^ 2 - (P.eval (qR * ξ)) ^ 2 = qR ^ (L + 1) * β) := by
  induction L with
  | zero =>
    refine ⟨Polynomial.C y₀, fun ξ y ζ hy _ => ⟨⟨0, by simp⟩, ?_⟩⟩
    refine ⟨ζ * (y + y₀), ?_⟩
    simp only [Polynomial.eval_C]
    have hy' : y = y₀ + qR * ζ := by linear_combination hy
    rw [hy']
    ring
  | succ m ih =>
    obtain ⟨Pm, hPm⟩ := ih
    let Pnext : Polynomial R := Pm + Polynomial.C u_inv * (H - Pm ^ 2)
    refine ⟨Pnext, fun ξ y ζ hy hH => ?_⟩
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hPm ξ y ζ hy hH
    let pm := Pm.eval (qR * ξ)
    have hpn_val : Pnext.eval (qR * ξ) = pm + u_inv * (y ^ 2 - pm ^ 2) := by
      simp [Pnext, pm, hH]
    refine ⟨⟨α + u_inv * qR ^ m * β, ?_⟩, ⟨β * (-2 * u_inv * α - u_inv ^ 2 * qR ^ m * β), ?_⟩⟩
    · rw [hpn_val]
      calc
        pm + u_inv * (y ^ 2 - pm ^ 2) - y₀
            = (pm - y₀) + u_inv * (y ^ 2 - pm ^ 2) := by ring
        _ = qR * α + u_inv * (qR ^ (m + 1) * β) := by rw [hα, hβ]
        _ = qR * (α + u_inv * qR ^ m * β) := by rw [pow_succ']; ring
    · rw [hpn_val]
      have hdiff : y ^ 2 - (pm + u_inv * (y ^ 2 - pm ^ 2)) ^ 2 =
          (y ^ 2 - pm ^ 2) *
            ((1 - 2 * y₀ * u_inv) - 2 * u_inv * (pm - y₀) - u_inv ^ 2 * (y ^ 2 - pm ^ 2)) := by
        ring
      rw [hdiff, hu, sub_self, zero_sub, hα, hβ]
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ (qR) (m + 1)]
      ring

private lemma kernel_from_vanishing_dets {α : Type} {N : ℕ} (S : Finset α)
    (ψ : α → Fin N → ℚ)
    (hdet : ∀ x : Fin N → α, (∀ i, x i ∈ S) →
      (Matrix.of (fun i j => ψ (x i) j)).det = 0) :
    ∃ c : Fin N → ℚ, c ≠ 0 ∧ ∀ x ∈ S, ∑ j : Fin N, c j * ψ x j = 0 := by
  let Im : Set (Fin N → ℚ) := ψ '' (S : Set α)
  have hIm_fin : Im.Finite := S.finite_toSet.image ψ
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℚ Im
  have hB_fin : B.Finite := hIm_fin.subset hB_sub
  let _ : Fintype B := hB_fin.fintype
  have hB_le : Fintype.card B ≤ N := by
    simpa [Module.finrank_pi] using hB_li.fintype_card_le_finrank
  have hB_lt : Fintype.card B < N := by
    refine lt_of_le_of_ne hB_le fun hcard => ?_
    let e : Fin N ≃ B := (Fintype.equivFinOfCardEq hcard).symm
    have hmem (i : Fin N) : (e i).val ∈ Im := hB_sub (e i).property
    choose x hxS hxψ using hmem
    let A : Matrix (Fin N) (Fin N) ℚ := Matrix.of (fun i j => ψ (x i) j)
    have hA_det : A.det = 0 := hdet x hxS
    have hAT_det : A.transpose.det = 0 := by rw [Matrix.det_transpose, hA_det]
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAT_det
    have hli_fin : LinearIndependent ℚ (fun i : Fin N => ψ (x i)) := by
      have hc := hB_li.comp e e.injective
      convert hc using 1
      ext i j
      exact hxψ i ▸ rfl
    have hcomb : ∑ i : Fin N, w i • ψ (x i) = 0 := by
      ext j
      have hj := congrFun hw0 j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
        Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli_fin w hcomb))
  let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let Mpad : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j =>
      if hi : i.val < Fintype.card B then (eB ⟨i.val, hi⟩).val j else 0
  have hMpad_det : Mpad.det = 0 := by
    let iLast : Fin N := ⟨Fintype.card B, hB_lt⟩
    exact Matrix.det_eq_zero_of_row_eq_zero iLast fun j => by
      simp [Mpad, iLast]
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMpad_det
  refine ⟨c, hc_ne, fun x hx => ?_⟩
  let φ : (Fin N → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ j : Fin N, c j * v j
      map_add' := fun v₁ v₂ => by simp [mul_add, sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun j _ => by ring }
  have hB_ker : B ⊆ (LinearMap.ker φ : Set (Fin N → ℚ)) := by
    intro v hv
    have hrow0 := congrFun hc0
      ⟨(eB.symm ⟨v, hv⟩).val, (eB.symm ⟨v, hv⟩).isLt.trans hB_lt⟩
    simp only [Matrix.mulVec, dotProduct, Mpad, Matrix.of_apply,
      (eB.symm ⟨v, hv⟩).isLt, dite_true, Fin.eta, Equiv.apply_symm_apply,
      Pi.zero_apply] at hrow0
    change ∑ j : Fin N, c j * v j = 0
    simpa only [mul_comm] using hrow0
  have hspan_ker : Submodule.span ℚ Im ≤ LinearMap.ker φ := by
    rw [← hB_span]
    exact Submodule.span_le.mpr hB_ker
  have hx_mem : ψ x ∈ Submodule.span ℚ Im :=
    Submodule.subset_span ⟨x, hx, rfl⟩
  exact hspan_ker hx_mem

private lemma poly_nonsquare_rel_ne_zero {g A B : Polynomial ℚ}
    (hg : ∀ Q : Polynomial ℚ, g ≠ Q ^ 2) (hAB : A ≠ 0 ∨ B ≠ 0) :
    A ^ 2 - g * B ^ 2 ≠ 0 := by
  intro hzero
  have heq : A ^ 2 = g * B ^ 2 := sub_eq_zero.mp hzero
  by_cases hB0 : B = 0
  · rw [hB0, zero_pow (by decide), mul_zero] at heq
    have hA0 : A = 0 := sq_eq_zero_iff.mp heq
    rcases hAB with hA | hB
    · exact hA hA0
    · exact hB hB0
  · let D := EuclideanDomain.gcd A B
    have hD_ne : D ≠ 0 := fun hD =>
      hB0 ((EuclideanDomain.gcd_eq_zero_iff.mp hD).2)
    obtain ⟨A₁, hA₁⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨B₁, hB₁⟩ := EuclideanDomain.gcd_dvd_right A B
    have hbez : D * 1 = D * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁) := by
      calc
        D * 1 = D := mul_one D
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
            EuclideanDomain.gcd_eq_gcd_ab A B
        _ = (D * A₁) * EuclideanDomain.gcdA A B + (D * B₁) * EuclideanDomain.gcdB A B := by
            rw [← hA₁, ← hB₁]
        _ = D * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁) := by ring
    have hcop : IsCoprime A₁ B₁ :=
      ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B,
        (mul_left_cancel₀ hD_ne hbez).symm⟩
    have heq₁ : A₁ ^ 2 = g * B₁ ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hD_ne)
      calc
        D ^ 2 * A₁ ^ 2 = (D * A₁) ^ 2 := by ring
        _ = A ^ 2 := by rw [← hA₁]
        _ = g * B ^ 2 := heq
        _ = g * (D * B₁) ^ 2 := by rw [← hB₁]
        _ = D ^ 2 * (g * B₁ ^ 2) := by ring
    obtain ⟨u, v, huv⟩ := hcop.pow (m := 2) (n := 2)
    have hunit_B₁ : IsUnit B₁ := by
      refine isUnit_iff_exists_inv.mpr ⟨B₁ * (u * g + v), ?_⟩
      calc
        B₁ * (B₁ * (u * g + v)) = u * (g * B₁ ^ 2) + v * B₁ ^ 2 := by ring
        _ = u * A₁ ^ 2 + v * B₁ ^ 2 := by rw [← heq₁]
        _ = 1 := huv
    obtain ⟨r, hr_unit, hr_eq⟩ := Polynomial.isUnit_iff.mp hunit_B₁
    have hr_ne : r ≠ 0 := hr_unit.ne_zero
    apply hg (Polynomial.C r⁻¹ * A₁)
    have hCr : Polynomial.C r * Polynomial.C r⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hr_ne, Polynomial.C_1]
    calc
      g = g * 1 := (mul_one g).symm
      _ = g * (Polynomial.C r * Polynomial.C r⁻¹) ^ 2 := by rw [hCr, one_pow]
      _ = (g * (Polynomial.C r) ^ 2) * (Polynomial.C r⁻¹) ^ 2 := by ring
      _ = (g * B₁ ^ 2) * (Polynomial.C r⁻¹) ^ 2 := by rw [hr_eq]
      _ = A₁ ^ 2 * (Polynomial.C r⁻¹) ^ 2 := by rw [← heq₁]
      _ = (Polynomial.C r⁻¹ * A₁) ^ 2 := by ring

private lemma degree_one_collinear {p : Curve} (hp : p ≠ 0) (hd : p.totalDegree ≤ 1)
    {x₀ x₁ x : Point} (_hx₀ : x₀ 3 ≠ 0) (_hx₁ : x₁ 3 ≠ 0) (_hx : x 3 ≠ 0)
    (hp₀ : eval (proj x₀) p = 0) (hp₁ : eval (proj x₁) p = 0) (hpx : eval (proj x) p = 0) :
    (proj x 0 - proj x₀ 0) * (proj x₁ 1 - proj x₀ 1) =
      (proj x 1 - proj x₀ 1) * (proj x₁ 0 - proj x₀ 0) := by
  let m00 : Fin 2 →₀ ℕ := @powerIndex 1 ![0, 0]
  let m10 : Fin 2 →₀ ℕ := @powerIndex 1 ![1, 0]
  let m01 : Fin 2 →₀ ℕ := @powerIndex 1 ![0, 1]
  have hm00_eq : m00 = 0 := by ext i; fin_cases i <;> simp [m00, powerIndex]
  have hm10_eq : m10 = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [m10, powerIndex]
  have hm01_eq : m01 = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [m01, powerIndex]
  let rhs : Curve := C (p.coeff m00) + C (p.coeff m10) * X 0 + C (p.coeff m01) * X 1
  have hrhs_deg : rhs.totalDegree ≤ 1 := by
    dsimp [rhs]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  have hcoeff_add (q₁ q₂ : Curve) (k : Fin 2 →₀ ℕ) :
      coeff k (q₁ + q₂) = coeff k q₁ + coeff k q₂ := by
    simp [MvPolynomial.coeff]
  have hcoeff_sub (q₁ q₂ : Curve) (k : Fin 2 →₀ ℕ) :
      coeff k (q₁ - q₂) = coeff k q₁ - coeff k q₂ := by
    simp [MvPolynomial.coeff]
  have hrhs_coeff (m : Fin 2 →₀ ℕ) :
      coeff m rhs =
        (if 0 = m then p.coeff m00 else 0) +
        (if Finsupp.single 0 1 = m then p.coeff m10 else 0) +
        (if Finsupp.single 1 1 = m then p.coeff m01 else 0) := by
    dsimp [rhs]
    rw [hcoeff_add, hcoeff_add]
    simp [MvPolynomial.coeff_X]
  have hp_decomp : p = C (p.coeff m00) + C (p.coeff m10) * X 0 + C (p.coeff m01) * X 1 := by
    change p = rhs
    apply sub_eq_zero.mp
    apply grid_ext ((totalDegree_sub _ _).trans (max_le hd hrhs_deg))
    intro a
    change coeff (powerIndex a) (p - rhs) = 0
    rw [hcoeff_sub, sub_eq_zero, hrhs_coeff]
    have ha : a 0 = 0 ∨ a 0 = 1 := by
      have hlt := (a 0).isLt
      rcases (by omega : (a 0).val = 0 ∨ (a 0).val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hb : a 1 = 0 ∨ a 1 = 1 := by
      have hlt := (a 1).isLt
      rcases (by omega : (a 1).val = 0 ∨ (a 1).val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · have heq : a = ![0, 0] := by ext i; fin_cases i <;> simp [ha0, hb0]
      subst heq
      have h1 : (0 : Fin 2 →₀ ℕ) = @powerIndex 1 ![0, 0] := hm00_eq.symm
      have h2 : Finsupp.single (0 : Fin 2) 1 ≠ @powerIndex 1 ![0, 0] := fun h => by
        have := Finsupp.ext_iff.mp h 0; simp [powerIndex] at this
      have h3 : Finsupp.single (1 : Fin 2) 1 ≠ @powerIndex 1 ![0, 0] := fun h => by
        have := Finsupp.ext_iff.mp h 1; simp [powerIndex] at this
      simp only [eq_true h1, eq_false h2, eq_false h3, ite_true, ite_false, add_zero]
      rfl
    · have heq : a = ![0, 1] := by ext i; fin_cases i <;> simp [ha0, hb1]
      subst heq
      have h1 : (0 : Fin 2 →₀ ℕ) ≠ @powerIndex 1 ![0, 1] := fun h => by
        have := Finsupp.ext_iff.mp h 1; simp [powerIndex] at this
      have h2 : Finsupp.single (0 : Fin 2) 1 ≠ @powerIndex 1 ![0, 1] := fun h => by
        have := Finsupp.ext_iff.mp h 1; simp [powerIndex] at this
      have h3 : Finsupp.single (1 : Fin 2) 1 = @powerIndex 1 ![0, 1] := hm01_eq.symm
      simp only [eq_false h1, eq_false h2, eq_true h3, ite_true, ite_false, zero_add]
      rfl
    · have heq : a = ![1, 0] := by ext i; fin_cases i <;> simp [ha1, hb0]
      subst heq
      have h1 : (0 : Fin 2 →₀ ℕ) ≠ @powerIndex 1 ![1, 0] := fun h => by
        have := Finsupp.ext_iff.mp h 0; simp [powerIndex] at this
      have h2 : Finsupp.single (0 : Fin 2) 1 = @powerIndex 1 ![1, 0] := hm10_eq.symm
      have h3 : Finsupp.single (1 : Fin 2) 1 ≠ @powerIndex 1 ![1, 0] := fun h => by
        have := Finsupp.ext_iff.mp h 0; simp [powerIndex] at this
      simp only [eq_false h1, eq_true h2, eq_false h3, ite_true, ite_false, zero_add, add_zero]
      rfl
    · by_cases hmem : powerIndex a ∈ p.support
      · exfalso
        have hdeg := (support_deg hmem).trans hd
        have : (powerIndex a) 0 = 1 := by simp [powerIndex, ha1]
        have : (powerIndex a) 1 = 1 := by simp [powerIndex, hb1]
        omega
      · have h0 : coeff (powerIndex a) p = 0 := notMem_support_iff.mp hmem
        have h1 : (0 : Fin 2 →₀ ℕ) ≠ powerIndex a := fun h => by
          have := Finsupp.ext_iff.mp h 0; simp [powerIndex, ha1] at this
        have h2 : Finsupp.single (0 : Fin 2) 1 ≠ powerIndex a := fun h => by
          have := Finsupp.ext_iff.mp h 1; simp [powerIndex, hb1] at this
        have h3 : Finsupp.single (1 : Fin 2) 1 ≠ powerIndex a := fun h => by
          have := Finsupp.ext_iff.mp h 0; simp [powerIndex, ha1] at this
        simp only [h0, eq_false h1, eq_false h2, eq_false h3, ite_false, add_zero]
  let α₀ := p.coeff m10
  let α₁ := p.coeff m01
  let α₂ := p.coeff m00
  have hev (z : Point) (hz : eval (proj z) p = 0) :
      α₂ + α₀ * proj z 0 + α₁ * proj z 1 = 0 := by
    have h1 := hz
    rw [hp_decomp] at h1
    simpa [α₀, α₁, α₂] using h1
  have e₀ := hev x₀ hp₀
  have e₁ := hev x₁ hp₁
  have ex := hev x hpx
  have hα_ne : α₀ ≠ 0 ∨ α₁ ≠ 0 := by
    by_contra! hh
    have hα₂ : α₂ = 0 := by
      have e0' := e₀
      rw [hh.1, hh.2] at e0'
      linarith
    apply hp
    rw [hp_decomp]
    change C α₂ + C α₀ * X 0 + C α₁ * X 1 = 0
    simp [hh.1, hh.2, hα₂]
  rcases hα_ne with h0 | h1
  · apply mul_left_cancel₀ h0
    linear_combination (proj x₁ 1 - proj x₀ 1) * (ex - e₀) -
      (proj x 1 - proj x₀ 1) * (e₁ - e₀)
  · apply mul_left_cancel₀ h1
    linear_combination (proj x 0 - proj x₀ 0) * (e₁ - e₀) -
      (proj x₁ 0 - proj x₀ 0) * (ex - e₀)

private def lineMonomial (d : ℕ) (idx : Fin 2) (j : Fin (4 * d)) (x : Point) : ℤ :=
  if j.val < 2 * d + 1 then
    x (ax idx) ^ j.val * x 3 ^ (2 * d - j.val)
  else
    let b := j.val - (2 * d + 1)
    x 2 * x (ax idx) ^ b * x 3 ^ (2 * d - 2 - b)

lemma line_locus_dp2_bound {F : QuarticForm} (h : F.IsHomogeneous 4) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      (∀ x ∈ s, ChartDP2 F (X ^ K) x) →
      Set.InjOn proj s →
      ∀ p : Curve, Prime p → p.totalDegree ≤ 1 →
        #(locus proj s p) ≤ X ^ (K + 4) := by
  let d : ℕ := K + 1
  let N : ℕ := 4 * d
  let L : ℕ := N * (N - 1) / 2
  let kGuard : ℕ := 6 * K + quarticSumCoeff F + 4
  let detConst : ℕ := N.factorial * quarticSumCoeff F ^ N + 1
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop (kGuard + 1),
    prime_supply (K + 2),
    eventually_ge_atTop detConst,
    eventually_ge_atTop ((kGuard + 1) * (2 * N) + 1)]
      with X hX hkGuard hpr hdetC hbig s hs hi p hp hd1
  let r := locus proj s p
  have sub : r ⊆ s := locus_sub _ _ _
  have hr (x : Point) (hxr : x ∈ r) : ChartDP2 F (X ^ K) x := hs x (sub hxr)
  have hr_p (x : Point) (hxr : x ∈ r) : eval (proj x) p = 0 := (mem_filter.mp hxr).2
  by_cases hcard1 : #r ≤ 1
  · refine hcard1.trans (Nat.one_le_pow _ _ (by omega))
  obtain ⟨x₀, hx₀, x₁, hx₁, hx01⟩ := one_lt_card.mp (lt_of_not_ge hcard1)
  have hproj01 : proj x₀ ≠ proj x₁ := fun e => hx01 (hi (sub hx₀) (sub hx₁) e)
  let Δ₀ : ℤ := cross (zeroTwo x₁) (zeroTwo x₀) 0
  let Δ₁ : ℤ := cross (zeroTwo x₁) (zeroTwo x₀) 1
  have hΔ_bound (j : Fin 2) :
      (cross (zeroTwo x₁) (zeroTwo x₀) (ax j)).natAbs ≤ 2 * X ^ (2 * K) :=
    cross_bound (zeroTwo_small (hr x₁ hx₁).small) (zeroTwo_small (hr x₀ hx₀).small) (ax j)
  have hΔ_ne : Δ₀ ≠ 0 ∨ Δ₁ ≠ 0 := by
    by_contra! hh
    have hw₀ : (x₀ 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x₀ hx₀).last
    have hw₁ : (x₁ 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x₁ hx₁).last
    apply hproj01
    ext j
    fin_cases j
    · have h0 := hh.1
      simp only [Δ₀, cross] at h0
      dsimp [zeroTwo] at h0
      simp only [proj, frame]
      exact (div_eq_div_iff hw₀ hw₁).mpr (by exact_mod_cast (sub_eq_zero.mp h0).symm)
    · have h1 := hh.2
      simp only [Δ₁, cross] at h1
      dsimp [zeroTwo] at h1
      simp only [proj, frame]
      exact (div_eq_div_iff hw₀ hw₁).mpr (by exact_mod_cast (sub_eq_zero.mp h1).symm)
  have hcol_int (x : Point) (hxr : x ∈ r) :
      (x 0 * x₀ 3 - x₀ 0 * x 3) * Δ₁ = (x 1 * x₀ 3 - x₀ 1 * x 3) * Δ₀ := by
    have hrat := degree_one_collinear hp.ne_zero hd1 (hr x₀ hx₀).last (hr x₁ hx₁).last
      (hr x hxr).last (hr_p x₀ hx₀) (hr_p x₁ hx₁) (hr_p x hxr)
    have hw₀ : (x₀ 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x₀ hx₀).last
    have hw₁ : (x₁ 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x₁ hx₁).last
    have hwx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x hxr).last
    suffices ((x 0 * x₀ 3 - x₀ 0 * x 3) * Δ₁ : ℚ) =
        ((x 1 * x₀ 3 - x₀ 1 * x 3) * Δ₀ : ℚ) by exact_mod_cast this
    simp only [proj, frame, Matrix.cons_val_zero, Matrix.cons_val_one] at hrat
    simp only [Δ₀, Δ₁, cross]
    dsimp [zeroTwo]
    push_cast
    field_simp at hrat
    linear_combination hrat
  let idx : Fin 2 := if Δ₀ = 0 then 1 else 0
  let oidx : Fin 2 := if Δ₀ = 0 then 0 else 1
  let Alin : ℤ := if Δ₀ = 0 then Δ₁ * x₀ 3 else Δ₀ * x₀ 3
  let Blin : ℤ := if Δ₀ = 0 then 0 else Δ₁ * x₀ 3
  let Clin : ℤ := if Δ₀ = 0 then Δ₁ * x₀ 0 else Δ₀ * x₀ 1 - Δ₁ * x₀ 0
  have Alin_ne : Alin ≠ 0 := by
    by_cases h0 : Δ₀ = 0
    · have h1 : Δ₁ ≠ 0 := hΔ_ne.resolve_left (not_not.mpr h0)
      simp [Alin, h0, h1, (hr x₀ hx₀).last]
    · simp [Alin, h0, (hr x₀ hx₀).last]
  have Alin_bound : Alin.natAbs ≤ 2 * X ^ (3 * K) := by
    have hx₀3 : (x₀ 3).natAbs ≤ X ^ K := (hr x₀ hx₀).small 2
    by_cases h0 : Δ₀ = 0
    · simp only [Alin, h0, ite_true, Int.natAbs_mul]
      calc
        Δ₁.natAbs * (x₀ 3).natAbs ≤ (2 * X ^ (2 * K)) * X ^ K :=
          Nat.mul_le_mul (hΔ_bound 1) hx₀3
        _ = 2 * X ^ (3 * K) := by rw [mul_assoc, ← pow_add]; ring_nf
    · simp only [Alin, h0, ite_false, Int.natAbs_mul]
      calc
        Δ₀.natAbs * (x₀ 3).natAbs ≤ (2 * X ^ (2 * K)) * X ^ K :=
          Nat.mul_le_mul (hΔ_bound 0) hx₀3
        _ = 2 * X ^ (3 * K) := by rw [mul_assoc, ← pow_add]; ring_nf
  have hline_eq (x : Point) (hxr : x ∈ r) :
      Alin * x (ax oidx) = Blin * x (ax idx) + Clin * x 3 := by
    have hc := hcol_int x hxr
    by_cases h0 : Δ₀ = 0
    · simp only [Alin, Blin, Clin, idx, oidx, h0, ite_true, ax]
      change Δ₁ * x₀ 3 * x 0 = 0 * x 1 + Δ₁ * x₀ 0 * x 3
      rw [h0, mul_zero] at hc
      linear_combination hc
    · simp only [Alin, Blin, Clin, idx, oidx, h0, ite_false, ax]
      change Δ₀ * x₀ 3 * x 1 = Δ₁ * x₀ 3 * x 0 + (Δ₀ * x₀ 1 - Δ₁ * x₀ 0) * x 3
      linear_combination -hc
  let uCoord (x : Point) : ℚ := (x (ax idx) : ℚ) / (x 3 : ℚ)
  have hu_inj : Set.InjOn uCoord r := by
    intro a ha b hb hu_eq
    apply hi (sub ha) (sub hb)
    have ha3 : (a 3 : ℚ) ≠ 0 := by exact_mod_cast (hr a ha).last
    have hb3 : (b 3 : ℚ) ≠ 0 := by exact_mod_cast (hr b hb).last
    have hAlin_q0 : (Alin : ℚ) ≠ 0 := by exact_mod_cast Alin_ne
    have hother_eq : (a (ax oidx) : ℚ) / (a 3 : ℚ) = (b (ax oidx) : ℚ) / (b 3 : ℚ) := by
      have hla : (Alin : ℚ) * ((a (ax oidx) : ℚ) / (a 3 : ℚ)) =
          (Blin : ℚ) * uCoord a + (Clin : ℚ) := by
        have h1 : (Alin * a (ax oidx) : ℚ) = (Blin * a (ax idx) + Clin * a 3 : ℚ) := by
          exact_mod_cast hline_eq a ha
        dsimp [uCoord]
        field_simp
        linarith
      have hlb : (Alin : ℚ) * ((b (ax oidx) : ℚ) / (b 3 : ℚ)) =
          (Blin : ℚ) * uCoord b + (Clin : ℚ) := by
        have h1 : (Alin * b (ax oidx) : ℚ) = (Blin * b (ax idx) + Clin * b 3 : ℚ) := by
          exact_mod_cast hline_eq b hb
        dsimp [uCoord]
        field_simp
        linarith
      apply mul_left_cancel₀ hAlin_q0
      rw [hla, hlb, hu_eq]
    ext j
    by_cases h0 : Δ₀ = 0
    · fin_cases j
      · simpa [proj, frame, oidx, h0, ax] using hother_eq
      · simpa [proj, frame, uCoord, idx, h0, ax] using hu_eq
    · fin_cases j
      · simpa [proj, frame, uCoord, idx, h0, ax] using hu_eq
      · simpa [proj, frame, oidx, h0, ax] using hother_eq
  let Alin_q : ℚ := (Alin : ℚ)
  have hAlin_q : Alin_q ≠ 0 := by dsimp [Alin_q]; exact_mod_cast Alin_ne
  let linePolyVec : Fin 3 → Polynomial ℚ :=
    if Δ₀ = 0 then
      ![Polynomial.C ((Blin : ℚ) / Alin_q) * Polynomial.X + Polynomial.C ((Clin : ℚ) / Alin_q),
        Polynomial.X,
        1]
    else
      ![Polynomial.X,
        Polynomial.C ((Blin : ℚ) / Alin_q) * Polynomial.X + Polynomial.C ((Clin : ℚ) / Alin_q),
        1]
  let g_rat : Polynomial ℚ :=
    eval₂ (Polynomial.C.comp (Int.castRingHom ℚ)) linePolyVec F
  have hlinePolyVec_deg (i : Fin 3) : (linePolyVec i).natDegree ≤ 1 := by
    have hlin1 : (Polynomial.C ((Blin : ℚ) / Alin_q) * Polynomial.X +
        Polynomial.C ((Clin : ℚ) / Alin_q)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
    by_cases h0 : Δ₀ = 0 <;> fin_cases i
    · simpa [linePolyVec, h0] using hlin1
    · simp [linePolyVec, h0]
    · simp [linePolyVec, h0]
    · simp [linePolyVec, h0]
    · simpa [linePolyVec, h0] using hlin1
    · simp [linePolyVec, h0]
  have hg_rat_deg : g_rat.natDegree ≤ 4 := by
    dsimp [g_rat]
    rw [F.as_sum, eval₂_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [eval₂_monomial, RingHom.comp_apply]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le m.support (fun i => linePolyVec i ^ m i)).trans ?_
    refine le_trans (b := ∑ i ∈ m.support, m i) ?_ (le_totalDegree hm |>.trans h.totalDegree_le)
    refine sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans ?_
    simpa using Nat.mul_le_mul_left (m i) (hlinePolyVec_deg i)
  have hlinePolyVec_eval (x : Point) (hxr : x ∈ r) (i : Fin 3) :
      (linePolyVec i).eval (uCoord x) = baseFrame x ℚ i := by
    have hx3 : (x 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x hxr).last
    have hother : (Blin : ℚ) / Alin_q * uCoord x + (Clin : ℚ) / Alin_q =
        (x (ax oidx) : ℚ) / (x 3 : ℚ) := by
      have h1 : (Alin : ℚ) * (x (ax oidx) : ℚ) =
          (Blin : ℚ) * (x (ax idx) : ℚ) + (Clin : ℚ) * (x 3 : ℚ) := by
        exact_mod_cast hline_eq x hxr
      dsimp [uCoord, Alin_q]
      field_simp
      linarith
    by_cases h0 : Δ₀ = 0 <;> fin_cases i
    · simpa [linePolyVec, h0, oidx, baseFrame, baseIdx, ax] using hother
    · simp [linePolyVec, h0, uCoord, idx, baseFrame, baseIdx, ax]
    · simp [linePolyVec, h0, baseFrame, baseIdx, div_self hx3]
    · simp [linePolyVec, h0, uCoord, idx, baseFrame, baseIdx, ax]
    · simpa [linePolyVec, h0, oidx, baseFrame, baseIdx, ax] using hother
    · simp [linePolyVec, h0, baseFrame, baseIdx, div_self hx3]
  have hg_rat_eval_gen (τ : ℚ) :
      g_rat.eval τ = qValue F (fun i => (linePolyVec i).eval τ) := by
    have hgen : ∀ P : QuarticForm,
        (eval₂ (Polynomial.C.comp (Int.castRingHom ℚ)) linePolyVec P).eval τ =
          qValue P (fun i => (linePolyVec i).eval τ) := by
      intro P
      unfold qValue
      induction P using MvPolynomial.induction_on with
      | C a => rw [eval₂_C, RingHom.comp_apply, Polynomial.eval_C, map_C, eval_C]
      | add p₁ p₂ hp₁ hp₂ =>
        rw [eval₂_add, Polynomial.eval_add, map_add, map_add, hp₁, hp₂]
      | mul_X p₁ i hp₁ =>
        rw [eval₂_mul, Polynomial.eval_mul, map_mul, map_mul, hp₁, eval₂_X, map_X, eval_X]
    exact hgen F
  have hg_rat_pt (x : Point) (hxr : x ∈ r) :
      g_rat.eval (uCoord x) = (wHeight x ℚ) ^ 2 := by
    rw [hg_rat_eval_gen, show (fun i => (linePolyVec i).eval (uCoord x)) = baseFrame x ℚ from
      funext (hlinePolyVec_eval x hxr), ← onDP2_frame h (hr x hxr).surface ℚ]
  have hg_rat_nonsq : ∀ Q : Polynomial ℚ, g_rat ≠ Q ^ 2 := by
    intro Q hQ
    let vDir : Fin 3 → ℚ :=
      if Δ₀ = 0 then ![(Blin : ℚ) / Alin_q, 1, 0] else ![1, (Blin : ℚ) / Alin_q, 0]
    have hx₀3 : (x₀ 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x₀ hx₀).last
    let Qtilde : Polynomial ℚ :=
      Polynomial.C ((x₀ 3 : ℚ) ^ 2) *
        Q.comp (Polynomial.C (uCoord x₀) + Polynomial.C ((x₀ 3 : ℚ)⁻¹) * Polynomial.X)
    have hsq_line (t : ℚ) :
        qValue F (fun i => (x₀ (baseIdx i) : ℚ) + t * vDir i) = (Qtilde.eval t) ^ 2 := by
      let τ := uCoord x₀ + (x₀ 3 : ℚ)⁻¹ * t
      have hvec : (fun i : Fin 3 => (x₀ (baseIdx i) : ℚ) + t * vDir i) =
          fun i => (x₀ 3 : ℚ) * (linePolyVec i).eval τ := by
        have hlin0_q : Alin_q * (x₀ (ax oidx) : ℚ) =
            (Blin : ℚ) * (x₀ (ax idx) : ℚ) + (Clin : ℚ) * (x₀ 3 : ℚ) := by
          dsimp [Alin_q]
          exact_mod_cast hline_eq x₀ hx₀
        ext i
        by_cases h0 : Δ₀ = 0 <;> fin_cases i
        · change (x₀ 0 : ℚ) + t * vDir 0 = (x₀ 3 : ℚ) * (linePolyVec 0).eval τ
          dsimp [vDir, linePolyVec, τ, uCoord, idx]
          simp only [h0, ite_true]
          dsimp [ax]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have hl : Alin_q * (x₀ 0 : ℚ) = (Blin : ℚ) * (x₀ 1 : ℚ) + (Clin : ℚ) * (x₀ 3 : ℚ) := by
            simpa [oidx, idx, h0, ax] using hlin0_q
          apply mul_left_cancel₀ hAlin_q
          field_simp [hx₀3, hAlin_q]
          linear_combination hl
        · change (x₀ 1 : ℚ) + t * vDir 1 = (x₀ 3 : ℚ) * (linePolyVec 1).eval τ
          dsimp [vDir, linePolyVec, τ, uCoord, idx]
          simp only [h0, ite_true]
          dsimp [ax]
          simp only [Polynomial.eval_X]
          field_simp [hx₀3]
        · change (x₀ 3 : ℚ) + t * vDir 2 = (x₀ 3 : ℚ) * (linePolyVec 2).eval τ
          dsimp [vDir, linePolyVec]
          simp [h0]
        · change (x₀ 0 : ℚ) + t * vDir 0 = (x₀ 3 : ℚ) * (linePolyVec 0).eval τ
          dsimp [vDir, linePolyVec, τ, uCoord, idx]
          simp only [h0, ite_false]
          dsimp [ax]
          simp only [Polynomial.eval_X]
          field_simp [hx₀3]
        · change (x₀ 1 : ℚ) + t * vDir 1 = (x₀ 3 : ℚ) * (linePolyVec 1).eval τ
          dsimp [vDir, linePolyVec, τ, uCoord, idx]
          simp only [h0, ite_false]
          dsimp [ax]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have hl : Alin_q * (x₀ 1 : ℚ) = (Blin : ℚ) * (x₀ 0 : ℚ) + (Clin : ℚ) * (x₀ 3 : ℚ) := by
            simpa [oidx, idx, h0, ax] using hlin0_q
          apply mul_left_cancel₀ hAlin_q
          field_simp [hx₀3, hAlin_q]
          linear_combination hl
        · change (x₀ 3 : ℚ) + t * vDir 2 = (x₀ 3 : ℚ) * (linePolyVec 2).eval τ
          dsimp [vDir, linePolyVec]
          simp [h0]
      rw [hvec, qValue_scale h, ← hg_rat_eval_gen, hQ]
      simp only [Qtilde, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, τ]
      ring
    obtain ⟨c, hc⟩ := (hr x₀ hx₀).off vDir ⟨Qtilde, hsq_line⟩
    have hv2 : vDir 2 = 0 := by by_cases h0 : Δ₀ = 0 <;> simp [vDir, h0]
    have hc2 := (hc 2).symm.trans hv2
    simp only [baseIdx, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc2
    have hc0 : c = 0 := (mul_eq_zero.mp hc2).resolve_right hx₀3
    by_cases h0 : Δ₀ = 0
    · have := hc 1
      simp [vDir, h0, hc0] at this
    · have := hc 0
      simp [vDir, h0, hc0] at this
  obtain ⟨tPrimes, ht_card, hq_info, hcov_primes⟩ :=
    cover_sharp (K := K) (k := kGuard) hX hkGuard hpr
  let f_q (q : ℕ) := r.filter fun x => ¬ (q : ℤ) ∣ 2 * Alin * x 3 * x 2
  have hr_cover : r ⊆ tPrimes.biUnion f_q := by
    intro x hxr
    have hcx := hr x hxr
    have hnz : 2 * Alin * x 3 * x 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) Alin_ne) hcx.last) hcx.y_ne
    have habs : (2 * Alin * x 3 * x 2).natAbs ≤ X ^ kGuard := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      have hx3 : (x 3).natAbs ≤ X ^ K := hcx.small 2
      have hx2 : (x 2).natAbs ≤ quarticSumCoeff F * (X ^ K) ^ 2 :=
        y_natAbs_le h hcx.small hcx.surface
      have h4_le : 4 ≤ X ^ 2 := Nat.pow_le_pow_left hX 2
      have hq_pow : quarticSumCoeff F ≤ X ^ quarticSumCoeff F :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX _)
      calc
        (2 : ℤ).natAbs * Alin.natAbs * (x 3).natAbs * (x 2).natAbs
            ≤ 2 * (2 * X ^ (3 * K)) * X ^ K * (quarticSumCoeff F * (X ^ K) ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl Alin_bound) hx3) hx2
        _ = 4 * quarticSumCoeff F * X ^ (6 * K) := by
              rw [← pow_mul]
              ring_nf
        _ ≤ X ^ 2 * X ^ quarticSumCoeff F * X ^ (6 * K) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h4_le hq_pow)
        _ ≤ X ^ kGuard := by
              rw [← pow_add, ← pow_add]
              exact Nat.pow_le_pow_right (by omega) (by dsimp [kGuard]; omega)
    obtain ⟨q, hqt, hnd⟩ := hcov_primes _ hnz habs
    exact mem_biUnion.mpr ⟨q, hqt, mem_filter.mpr ⟨hxr, hnd⟩⟩
  have bound_at_prime (q : ℕ) (hqt : q ∈ tPrimes) : #(f_q q) ≤ 2 * N * q := by
    obtain ⟨hq_pr, hq_lo, hq_hi⟩ := hq_info q hqt
    let _ : Fact q.Prime := ⟨hq_pr⟩
    let resPair (x : Point) : ZMod q × ZMod q :=
      ((x (ax idx) : ZMod q) / (x 3 : ZMod q), wHeight x (ZMod q))
    have hparts_q (x : Point) (hxf : x ∈ f_q q) :
        ¬ (q : ℤ) ∣ (2 : ℤ) ∧ ¬ (q : ℤ) ∣ Alin ∧ ¬ (q : ℤ) ∣ x 3 ∧ ¬ (q : ℤ) ∣ x 2 := by
      have hnd := (mem_filter.mp hxf).2
      refine ⟨fun h1 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h1 _) _) _),
        fun h2 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h2 _) _) _),
        fun h3 => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _),
        fun h4 => hnd (dvd_mul_of_dvd_right h4 _)⟩
    have himg_classes : #((f_q q).image resPair) ≤ 2 * q := by
      have hmap_fst : #((f_q q).image resPair) ≤
          2 * #(((f_q q).image resPair).image Prod.fst) := by
        apply card_le_mul_card_image
        intro u0 _
        let fib := ((f_q q).image resPair).filter fun p => p.1 = u0
        change #fib ≤ 2
        by_cases hfib : fib = ∅
        · simp [hfib]
        obtain ⟨p0, hp0⟩ := nonempty_iff_ne_empty.mpr hfib
        obtain ⟨x_w, hxw_f, _⟩ := mem_image.mp (mem_filter.mp hp0).1
        have hA_zq : (Alin : ZMod q) ≠ 0 := fun hz =>
          (hparts_q x_w hxw_f).2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
        let v0_other : ZMod q :=
          ((Blin : ZMod q) * u0 + (Clin : ZMod q)) / (Alin : ZMod q)
        let vec0 : Fin 3 → ZMod q :=
          if Δ₀ = 0 then ![v0_other, u0, 1] else ![u0, v0_other, 1]
        let Psq : Polynomial (ZMod q) :=
          Polynomial.X ^ 2 - Polynomial.C (qValue F vec0)
        have hPsq_deg : Psq.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
        have hPsq_ne : Psq ≠ 0 := by
          intro hz; rw [hz, Polynomial.natDegree_zero] at hPsq_deg; omega
        have hinj_snd : Set.InjOn Prod.snd (fib : Set (ZMod q × ZMod q)) := by
          intro a₁ ha₁ a₂ ha₂ he
          exact Prod.ext ((mem_filter.mp ha₁).2.trans (mem_filter.mp ha₂).2.symm) he
        rw [← card_image_of_injOn hinj_snd]
        refine (Polynomial.card_le_degree_of_subset_roots (p := Psq) fun y0 hy0 => ?_).trans
          hPsq_deg.le
        obtain ⟨pr, hpr_fib, rfl⟩ := mem_image.mp hy0
        obtain ⟨hpr_im, hpr_fst⟩ := mem_filter.mp hpr_fib
        obtain ⟨y_pt, hy_f, rfl⟩ := mem_image.mp hpr_im
        have hy_r : y_pt ∈ r := (mem_filter.mp hy_f).1
        have hy3_zq : (y_pt 3 : ZMod q) ≠ 0 := fun hz =>
          (hparts_q y_pt hy_f).2.2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
        have hbf_eq : baseFrame y_pt (ZMod q) = vec0 := by
          have hlin_z := congrArg (Int.castRingHom (ZMod q)) (hline_eq y_pt hy_r)
          simp only [map_mul, map_add, Int.coe_castRingHom] at hlin_z
          have hoth_y : (y_pt (ax oidx) : ZMod q) / (y_pt 3 : ZMod q) = v0_other := by
            dsimp [v0_other]
            rw [← hpr_fst]
            dsimp [resPair]
            field_simp [hA_zq, hy3_zq]
            linear_combination hlin_z
          ext k
          by_cases h0 : Δ₀ = 0 <;> fin_cases k
          · simpa [baseFrame, baseIdx, vec0, h0, oidx, ax] using hoth_y
          · simpa [baseFrame, baseIdx, vec0, h0, resPair, idx, ax] using hpr_fst
          · simp [baseFrame, baseIdx, vec0, h0, div_self hy3_zq]
          · simpa [baseFrame, baseIdx, vec0, h0, resPair, idx, ax] using hpr_fst
          · simpa [baseFrame, baseIdx, vec0, h0, oidx, ax] using hoth_y
          · simp [baseFrame, baseIdx, vec0, h0, div_self hy3_zq]
        have hsq_y := onDP2_frame h (hr y_pt hy_r).surface (ZMod q)
        rw [hbf_eq] at hsq_y
        rw [Polynomial.mem_roots hPsq_ne, Polynomial.IsRoot]
        simp [Psq, resPair, hsq_y]
      refine hmap_fst.trans (Nat.mul_le_mul_left 2 ?_)
      exact (card_le_univ _).trans (by simp [ZMod.card])
    rw [show 2 * N * q = N * (2 * q) by ring]
    refine le_trans ?_ (Nat.mul_le_mul_left N himg_classes)
    apply card_le_mul_card_image
    intro cls _
    let S := (f_q q).filter fun x => resPair x = cls
    change #S ≤ N
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    obtain ⟨xb, hxb⟩ := nonempty_iff_ne_empty.mpr hS_empty
    have hS_sub_f : S ⊆ f_q q := filter_subset _ _
    have hS_sub_r : S ⊆ r := fun x hx => (mem_filter.mp (hS_sub_f hx)).1
    let R := ZMod (q ^ L)
    obtain ⟨inv2, hinv2⟩ := zmod_inv_of_not_dvd hq_pr L (hparts_q xb (hS_sub_f hxb)).1
    obtain ⟨invA, hinvA⟩ := zmod_inv_of_not_dvd hq_pr L (hparts_q xb (hS_sub_f hxb)).2.1
    have hinvW_ex (x : Point) (hxS : x ∈ S) : ∃ w : R, (x 3 : R) * w = 1 :=
      zmod_inv_of_not_dvd hq_pr L (hparts_q x (hS_sub_f hxS)).2.2.1
    choose invW hinvW using hinvW_ex
    obtain ⟨invYb, hinvYb⟩ := zmod_inv_of_not_dvd hq_pr L (hparts_q xb (hS_sub_f hxb)).2.2.2
    let uR (x : Point) (hxS : x ∈ S) : R := (x (ax idx) : R) * invW x hxS
    let yR (x : Point) (hxS : x ∈ S) : R := (x 2 : R) * (invW x hxS) ^ 2
    let u₀R : R := uR xb hxb
    let y₀R : R := yR xb hxb
    let u_invR : R := inv2 * invYb * (xb 3 : R) ^ 2
    have hu_invR : 2 * y₀R * u_invR = 1 := by
      dsimp [y₀R, yR, u_invR]
      calc
        2 * ((xb 2 : R) * invW xb hxb ^ 2) * (inv2 * invYb * (xb 3 : R) ^ 2)
            = ((2 : ℤ) : R) * inv2 * ((xb 2 : R) * invYb) * ((xb 3 : R) * invW xb hxb) ^ 2 := by
                simp; ring
        _ = 1 := by rw [hinv2, hinvYb, hinvW xb hxb]; ring
    let linePolyR : Fin 3 → Polynomial R :=
      if Δ₀ = 0 then
        ![Polynomial.C ((Blin : R) * invA) * (Polynomial.C u₀R + Polynomial.X) +
            Polynomial.C ((Clin : R) * invA),
          Polynomial.C u₀R + Polynomial.X,
          1]
      else
        ![Polynomial.C u₀R + Polynomial.X,
          Polynomial.C ((Blin : R) * invA) * (Polynomial.C u₀R + Polynomial.X) +
            Polynomial.C ((Clin : R) * invA),
          1]
    let HR : Polynomial R :=
      eval₂ (Polynomial.C.comp (Int.castRingHom R)) linePolyR F
    have hHR_eval (δ : R) :
        HR.eval δ = qValue F (fun i => (linePolyR i).eval δ) := by
      have hgen : ∀ P : QuarticForm,
          (eval₂ (Polynomial.C.comp (Int.castRingHom R)) linePolyR P).eval δ =
            qValue P (fun i => (linePolyR i).eval δ) := by
        intro P
        unfold qValue
        induction P using MvPolynomial.induction_on with
        | C a => rw [eval₂_C, RingHom.comp_apply, Polynomial.eval_C, map_C, eval_C]
        | add p₁ p₂ hp₁ hp₂ =>
          rw [eval₂_add, Polynomial.eval_add, map_add, map_add, hp₁, hp₂]
        | mul_X p₁ i hp₁ =>
          rw [eval₂_mul, Polynomial.eval_mul, map_mul, map_mul, hp₁, eval₂_X, map_X, eval_X]
      exact hgen F
    have hyR_sq (x : Point) (hxS : x ∈ S) :
        (yR x hxS) ^ 2 = HR.eval (uR x hxS - u₀R) := by
      rw [hHR_eval]
      have hvec_x : (fun i : Fin 3 => (linePolyR i).eval (uR x hxS - u₀R)) =
          fun i => invW x hxS * (x (baseIdx i) : R) := by
        have hlin_R := congrArg (Int.castRingHom R) (hline_eq x (hS_sub_r hxS))
        simp only [map_mul, map_add, Int.coe_castRingHom] at hlin_R
        have hoth_R : (Blin : R) * invA * uR x hxS + (Clin : R) * invA =
            invW x hxS * (x (ax oidx) : R) := by
          dsimp [uR]
          calc
            (Blin : R) * invA * ((x (ax idx) : R) * invW x hxS) + (Clin : R) * invA
                = (Blin : R) * invA * ((x (ax idx) : R) * invW x hxS) +
                    (Clin : R) * invA * ((x 3 : R) * invW x hxS) := by
                    rw [hinvW x hxS, mul_one]
            _ = invA * invW x hxS * ((Blin : R) * (x (ax idx) : R) + (Clin : R) * (x 3 : R)) := by
                    ring
            _ = invA * invW x hxS * ((Alin : R) * (x (ax oidx) : R)) := by
                    rw [← hlin_R]
            _ = ((Alin : R) * invA) * (invW x hxS * (x (ax oidx) : R)) := by ring
            _ = invW x hxS * (x (ax oidx) : R) := by rw [hinvA, one_mul]
        ext k
        by_cases h0 : Δ₀ = 0 <;> fin_cases k
        · simpa [linePolyR, h0, oidx, baseIdx, ax] using hoth_R
        · change (linePolyR 1).eval (uR x hxS - u₀R) = invW x hxS * (x 1 : R)
          dsimp [linePolyR, uR, idx]
          simp only [h0, ite_true]
          dsimp [ax]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
          ring
        · change (linePolyR 2).eval (uR x hxS - u₀R) = invW x hxS * (x 3 : R)
          dsimp [linePolyR]
          simp only [h0, ite_true]
          dsimp
          rw [Polynomial.eval_one]
          exact ((mul_comm (invW x hxS) (x 3 : R)).trans (hinvW x hxS)).symm
        · change (linePolyR 0).eval (uR x hxS - u₀R) = invW x hxS * (x 0 : R)
          dsimp [linePolyR, uR, idx]
          simp only [h0, ite_false]
          dsimp [ax]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
          ring
        · simpa [linePolyR, h0, oidx, baseIdx, ax] using hoth_R
        · change (linePolyR 2).eval (uR x hxS - u₀R) = invW x hxS * (x 3 : R)
          dsimp [linePolyR]
          simp only [h0, ite_false]
          dsimp
          rw [Polynomial.eval_one]
          exact ((mul_comm (invW x hxS) (x 3 : R)).trans (hinvW x hxS)).symm
      rw [hvec_x, qValue_scale h]
      have hsurf_R := congrArg (Int.castRingHom R) (hr x (hS_sub_r hxS)).surface
      simp only [Int.coe_castRingHom] at hsurf_R
      have hqv_int : qValue F (fun i => (x (baseIdx i) : R)) = (eval (baseVec x) F : R) := by
        unfold qValue baseVec
        exact (map_eval (Int.castRingHom R) (fun i => x (baseIdx i)) F).symm
      rw [hqv_int, ← hsurf_R]
      dsimp [yR]
      push_cast
      ring
    obtain ⟨PHensel, hPHensel⟩ := hensel_sqrt_poly HR y₀R u_invR (q : R) hu_invR L
    have hyR_poly (x : Point) (hxS : x ∈ S) :
        ∃ ξ : R, uR x hxS - u₀R = (q : R) * ξ ∧ yR x hxS = PHensel.eval ((q : R) * ξ) := by
      have hres_eq : resPair x = resPair xb :=
        (mem_filter.mp hxS).2.trans (mem_filter.mp hxb).2.symm
      have hx3_zq : (x 3 : ZMod q) ≠ 0 := fun hz =>
        (hparts_q x (hS_sub_f hxS)).2.2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      have hxb3_zq : (xb 3 : ZMod q) ≠ 0 := fun hz =>
        (hparts_q xb (hS_sub_f hxb)).2.2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      have hu_dvd : (q : ℤ) ∣ x (ax idx) * xb 3 - xb (ax idx) * x 3 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
          sub_eq_zero]
        have h1 := congrArg Prod.fst hres_eq
        dsimp [resPair] at h1
        exact (div_eq_div_iff hx3_zq hxb3_zq).mp h1
      have hy_dvd : (q : ℤ) ∣ x 2 * xb 3 ^ 2 - xb 2 * x 3 ^ 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
          Int.cast_pow, Int.cast_pow, sub_eq_zero]
        have h2 := congrArg Prod.snd hres_eq
        dsimp [resPair, wHeight] at h2
        exact (div_eq_div_iff (pow_ne_zero 2 hx3_zq) (pow_ne_zero 2 hxb3_zq)).mp h2
      obtain ⟨k_u, hk_u⟩ := hu_dvd
      obtain ⟨k_y, hk_y⟩ := hy_dvd
      let ξ : R := (k_u : R) * invW x hxS * invW xb hxb
      let ζ : R := (k_y : R) * invW x hxS ^ 2 * invW xb hxb ^ 2
      have hξ_eq : uR x hxS - u₀R = (q : R) * ξ := by
        have hk_uR := congrArg (Int.castRingHom R) hk_u
        simp only [map_sub, map_mul, Int.coe_castRingHom, Int.cast_natCast] at hk_uR
        dsimp [uR, u₀R, ξ]
        calc
          (x (ax idx) : R) * invW x hxS - (xb (ax idx) : R) * invW xb hxb
              = ((x (ax idx) : R) * ((xb 3 : R) * invW xb hxb)) * invW x hxS -
                  ((xb (ax idx) : R) * ((x 3 : R) * invW x hxS)) * invW xb hxb := by
                  rw [hinvW xb hxb, hinvW x hxS, mul_one, mul_one]
          _ = ((x (ax idx) : R) * (xb 3 : R) - (xb (ax idx) : R) * (x 3 : R)) *
                invW x hxS * invW xb hxb := by ring
          _ = (q : R) * ((k_u : R) * invW x hxS * invW xb hxb) := by rw [hk_uR]; ring
      have hζ_eq : yR x hxS - y₀R = (q : R) * ζ := by
        have hk_yR := congrArg (Int.castRingHom R) hk_y
        simp only [map_sub, map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] at hk_yR
        dsimp [yR, y₀R, ζ]
        calc
          (x 2 : R) * invW x hxS ^ 2 - (xb 2 : R) * invW xb hxb ^ 2
              = ((x 2 : R) * ((xb 3 : R) * invW xb hxb) ^ 2) * invW x hxS ^ 2 -
                  ((xb 2 : R) * ((x 3 : R) * invW x hxS) ^ 2) * invW xb hxb ^ 2 := by
                  rw [hinvW xb hxb, hinvW x hxS, one_pow, mul_one, mul_one]
          _ = ((x 2 : R) * (xb 3 : R) ^ 2 - (xb 2 : R) * (x 3 : R) ^ 2) *
                invW x hxS ^ 2 * invW xb hxb ^ 2 := by ring
          _ = (q : R) * ((k_y : R) * invW x hxS ^ 2 * invW xb hxb ^ 2) := by rw [hk_yR]; ring
      obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hPHensel ξ (yR x hxS) ζ hζ_eq
        (by rw [← hξ_eq]; exact hyR_sq x hxS)
      have hqL0 : (q : R) ^ L = 0 := by
        have h0 : ((q ^ L : ℕ) : R) = 0 := ZMod.natCast_self (q ^ L)
        rwa [Nat.cast_pow] at h0
      have hsq_eq : (yR x hxS) ^ 2 - (PHensel.eval ((q : R) * ξ)) ^ 2 = 0 := by
        rw [hβ, pow_succ, hqL0, zero_mul, zero_mul]
      have hfac : (yR x hxS - PHensel.eval ((q : R) * ξ)) *
          (yR x hxS + PHensel.eval ((q : R) * ξ)) = 0 := by
        linear_combination hsq_eq
      have hsum_unit : ∃ wsum : R, (yR x hxS + PHensel.eval ((q : R) * ξ)) * wsum = 1 := by
        let η : R := u_invR * (ζ + α)
        have hsum_form : (yR x hxS + PHensel.eval ((q : R) * ξ)) * u_invR =
            1 + (q : R) * η := by
          have hy' : yR x hxS = y₀R + (q : R) * ζ := by linear_combination hζ_eq
          have hp' : PHensel.eval ((q : R) * ξ) = y₀R + (q : R) * α := by linear_combination hα
          rw [hy', hp']
          dsimp [η]
          calc
            (y₀R + (q : R) * ζ + (y₀R + (q : R) * α)) * u_invR
                = 2 * y₀R * u_invR + (q : R) * (u_invR * (ζ + α)) := by ring
            _ = 1 + (q : R) * (u_invR * (ζ + α)) := by rw [hu_invR]
        let geom : R := ∑ m ∈ range L, (-(q : R) * η) ^ m
        have hgeom : (1 + (q : R) * η) * geom = 1 - (-(q : R) * η) ^ L := by
          have h1 := geom_sum_mul (-(q : R) * η) L
          linear_combination -h1
        have hnil : (-(q : R) * η) ^ L = 0 := by
          rw [mul_pow, neg_pow, hqL0, mul_zero, zero_mul]
        refine ⟨u_invR * geom, ?_⟩
        rw [← mul_assoc, hsum_form, hgeom, hnil, sub_zero]
      obtain ⟨wsum, hwsum⟩ := hsum_unit
      have hdiff0 : yR x hxS - PHensel.eval ((q : R) * ξ) = 0 := by
        calc
          yR x hxS - PHensel.eval ((q : R) * ξ)
              = (yR x hxS - PHensel.eval ((q : R) * ξ)) *
                  ((yR x hxS + PHensel.eval ((q : R) * ξ)) * wsum) := by rw [hwsum, mul_one]
          _ = 0 := by rw [← mul_assoc, hfac, zero_mul]
      exact ⟨ξ, hξ_eq, sub_eq_zero.mp hdiff0⟩
    choose ξ_of hξ_u hξ_y using hyR_poly
    let ψ (x : Point) : Fin N → ℚ := fun j =>
      (lineMonomial d idx j x : ℚ) / ((x 3 : ℚ) ^ (2 * d))
    have hdet_zero : ∀ pts : Fin N → Point, (∀ i, pts i ∈ S) →
        (Matrix.of (fun i j => ψ (pts i) j)).det = 0 := by
      intro pts hpts
      let Mint : Matrix (Fin N) (Fin N) ℤ :=
        Matrix.of (fun i j => lineMonomial d idx j (pts i))
      have hMint_qL : (Mint.det : R) = 0 := by
        let Qcol (j : Fin N) : Polynomial R :=
          if j.val < 2 * d + 1 then
            (Polynomial.C u₀R + Polynomial.X) ^ j.val
          else
            PHensel * (Polynomial.C u₀R + Polynomial.X) ^ (j.val - (2 * d + 1))
        have hentry (i j : Fin N) :
            (Mint i j : R) = ((pts i 3 : R) ^ (2 * d)) *
              (Qcol j).eval ((q : R) * ξ_of (pts i) (hpts i)) := by
          have hw_i := hinvW (pts i) (hpts i)
          have hu_i : u₀R + (q : R) * ξ_of (pts i) (hpts i) = uR (pts i) (hpts i) := by
            linear_combination -(hξ_u (pts i) (hpts i))
          have hy_i := (hξ_y (pts i) (hpts i)).symm
          simp only [Mint, Matrix.of_apply, lineMonomial, Qcol]
          by_cases hj : j.val < 2 * d + 1
          · simp only [hj, ite_true, Polynomial.eval_pow, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, hu_i]
            dsimp only [R]
            rw [Int.cast_mul, Int.cast_pow, Int.cast_pow]
            dsimp [uR]
            calc
              (pts i (ax idx) : R) ^ j.val * (pts i 3 : R) ^ (2 * d - j.val)
                  = (pts i (ax idx) : R) ^ j.val * (pts i 3 : R) ^ (2 * d - j.val) *
                      ((pts i 3 : R) * invW (pts i) (hpts i)) ^ j.val := by
                        rw [hw_i, one_pow, mul_one]
              _ = ((pts i 3 : R) ^ (2 * d - j.val) * (pts i 3 : R) ^ j.val) *
                    ((pts i (ax idx) : R) * invW (pts i) (hpts i)) ^ j.val := by
                        rw [mul_pow]; ring
              _ = (pts i 3 : R) ^ (2 * d) *
                    ((pts i (ax idx) : R) * invW (pts i) (hpts i)) ^ j.val := by
                        rw [← pow_add, Nat.sub_add_cancel (by omega)]
          · have hb_le : j.val - (2 * d + 1) ≤ 2 * d - 2 := by
              have := j.isLt
              dsimp [N] at this
              omega
            simp only [hj, ite_false, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hu_i, hy_i]
            dsimp only [R]
            rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow]
            dsimp [uR, yR]
            let b := j.val - (2 * d + 1)
            calc
              (pts i 2 : R) * (pts i (ax idx) : R) ^ b * (pts i 3 : R) ^ (2 * d - 2 - b)
                  = (pts i 2 : R) * (pts i (ax idx) : R) ^ b * (pts i 3 : R) ^ (2 * d - 2 - b) *
                      ((pts i 3 : R) * invW (pts i) (hpts i)) ^ (b + 2) := by
                        rw [hw_i, one_pow, mul_one]
              _ = ((pts i 3 : R) ^ (2 * d - 2 - b) * (pts i 3 : R) ^ (b + 2)) *
                    ((pts i 2 : R) * invW (pts i) (hpts i) ^ 2 *
                      ((pts i (ax idx) : R) * invW (pts i) (hpts i)) ^ b) := by
                        rw [pow_add, mul_pow, mul_pow]
                        ring
              _ = (pts i 3 : R) ^ (2 * d) *
                    ((pts i 2 : R) * invW (pts i) (hpts i) ^ 2 *
                      ((pts i (ax idx) : R) * invW (pts i) (hpts i)) ^ b) := by
                        have hsum_exp : (2 * d - 2 - b) + (b + 2) = 2 * d := by
                          have hd_pos : 1 ≤ d := by dsimp [d]; omega
                          omega
                        rw [← pow_add, hsum_exp]
        let MR : Matrix (Fin N) (Fin N) R := Mint.map (Int.castRingHom R)
        have hMR_det : (Mint.det : R) = MR.det := by
          simpa [MR] using (RingHom.map_det (Int.castRingHom R) Mint)
        rw [hMR_det]
        have hMR_eq : MR = Matrix.diagonal (fun i => (pts i 3 : R) ^ (2 * d)) *
            Matrix.of (fun i j => (Qcol j).eval ((q : R) * ξ_of (pts i) (hpts i))) := by
          ext i j
          simp [MR, Matrix.diagonal_mul, hentry i j]
        rw [hMR_eq, Matrix.det_mul,
          zmod_poly_det_vanish u₀R (fun i => ξ_of (pts i) (hpts i)) Qcol, mul_zero]
      have hqL_dvd : ((q ^ L : ℕ) : ℤ) ∣ Mint.det :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd Mint.det (q ^ L)).mp hMint_qL
      have hMint_entry (i j : Fin N) :
          (Mint i j).natAbs ≤ quarticSumCoeff F * X ^ (2 * K * d) := by
        have hci := hr (pts i) (hS_sub_r (hpts i))
        have hbase_i : (pts i (ax idx)).natAbs ≤ X ^ K := by
          by_cases h0 : Δ₀ = 0 <;> simp [idx, h0, ax]
          · exact hci.small 1
          · exact hci.small 0
        have h3_i : (pts i 3).natAbs ≤ X ^ K := hci.small 2
        have h2_i : (pts i 2).natAbs ≤ quarticSumCoeff F * (X ^ K) ^ 2 :=
          y_natAbs_le h hci.small hci.surface
        dsimp [Mint, lineMonomial]
        by_cases hj : j.val < 2 * d + 1
        · simp only [hj, ite_true, Int.natAbs_mul, Int.natAbs_pow]
          calc
            (pts i (ax idx)).natAbs ^ j.val * (pts i 3).natAbs ^ (2 * d - j.val)
                ≤ (X ^ K) ^ j.val * (X ^ K) ^ (2 * d - j.val) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left hbase_i _) (Nat.pow_le_pow_left h3_i _)
            _ = 1 * X ^ (2 * K * d) := by
                  rw [one_mul, ← pow_add, Nat.add_sub_cancel' (by omega), ← pow_mul]
                  ring_nf
            _ ≤ quarticSumCoeff F * X ^ (2 * K * d) :=
                  Nat.mul_le_mul_right _ (quarticSumCoeff_pos F)
        · have hb_le : j.val - (2 * d + 1) ≤ 2 * d - 2 := by
            have := j.isLt; dsimp [N] at this; omega
          have hd_pos : 1 ≤ d := by dsimp [d]; omega
          simp only [hj, ite_false, Int.natAbs_mul, Int.natAbs_pow]
          let b := j.val - (2 * d + 1)
          calc
            (pts i 2).natAbs * (pts i (ax idx)).natAbs ^ b * (pts i 3).natAbs ^ (2 * d - 2 - b)
                ≤ (quarticSumCoeff F * (X ^ K) ^ 2) * (X ^ K) ^ b * (X ^ K) ^ (2 * d - 2 - b) :=
                  Nat.mul_le_mul
                    (Nat.mul_le_mul h2_i (Nat.pow_le_pow_left hbase_i _))
                    (Nat.pow_le_pow_left h3_i _)
            _ = quarticSumCoeff F * ((X ^ K) ^ 2 * (X ^ K) ^ b * (X ^ K) ^ (2 * d - 2 - b)) := by
                  ring
            _ = quarticSumCoeff F * X ^ (2 * K * d) := by
                  rw [← pow_add, ← pow_add,
                    show 2 + b + (2 * d - 2 - b) = 2 * d by omega, ← pow_mul]
                  ring_nf
      have hMint_bound : (Mint.det).natAbs < q ^ L := by
        have hle := det_natAbs_le Mint hMint_entry
        rw [mul_pow, ← mul_assoc, ← pow_mul] at hle
        have hL_val : L = 2 * d * (4 * d - 1) := by
          dsimp [L, N]
          have hdiv : 4 * d * (4 * d - 1) = 2 * (2 * d * (4 * d - 1)) := by ring
          rw [hdiv, Nat.mul_div_right _ (by decide : 0 < 2)]
        have hL_pos : 0 < L := by
          rw [hL_val]
          dsimp [d]
          have hsub1 : 4 * (K + 1) - 1 = 4 * K + 3 := by omega
          rw [hsub1]
          nlinarith
        have hexp_spare : 2 * K * d * N + 1 ≤ (K + 2) * L := by
          rw [hL_val]
          dsimp [N, d]
          have hsub1 : 4 * (K + 1) - 1 = 4 * K + 3 := by omega
          rw [hsub1]
          nlinarith
        calc
          (Mint.det).natAbs
              ≤ N.factorial * quarticSumCoeff F ^ N * X ^ (2 * K * d * N) := hle
          _ < X * X ^ (2 * K * d * N) := by
                refine Nat.mul_lt_mul_of_pos_right (by dsimp [detConst] at hdetC; omega) ?_
                positivity
          _ = X ^ (2 * K * d * N + 1) := (pow_succ' X _).symm
          _ ≤ X ^ ((K + 2) * L) := Nat.pow_le_pow_right (by omega) hexp_spare
          _ = (X ^ (K + 2)) ^ L := pow_mul X (K + 2) L
          _ < q ^ L := Nat.pow_lt_pow_left hq_lo hL_pos.ne'
      have hMint_zero : Mint.det = 0 := by
        by_contra hne
        have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
          (Int.natAbs_dvd_natAbs.mpr hqL_dvd)
        simp only [Int.natAbs_natCast] at hlo
        exact not_lt_of_ge hlo hMint_bound
      have hMrat : Matrix.of (fun i j => ψ (pts i) j) =
          Matrix.diagonal (fun i => ((pts i 3 : ℚ) ^ (2 * d))⁻¹) *
            Mint.map (Int.castRingHom ℚ) := by
        ext i j
        simp [ψ, Mint, Matrix.diagonal_mul, div_eq_inv_mul]
      have hdet_q : (Mint.map (Int.castRingHom ℚ)).det = (Mint.det : ℚ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℚ) Mint).symm
      rw [hMrat, Matrix.det_mul, hdet_q, hMint_zero, Int.cast_zero, mul_zero]
    obtain ⟨cVec, hc_ne, hc_rel⟩ := kernel_from_vanishing_dets S ψ hdet_zero
    let Apoly : Polynomial ℚ :=
      ∑ a : Fin (2 * d + 1), Polynomial.C (cVec ⟨a.val, by dsimp [N]; omega⟩) *
        Polynomial.X ^ a.val
    let Bpoly : Polynomial ℚ :=
      ∑ b : Fin (2 * d - 1), Polynomial.C (cVec ⟨2 * d + 1 + b.val, by dsimp [N, d]; omega⟩) *
        Polynomial.X ^ b.val
    have hAB_ne : Apoly ≠ 0 ∨ Bpoly ≠ 0 := by
      by_contra! hh
      apply hc_ne
      ext j
      by_cases hj : j.val < 2 * d + 1
      · have hcoeff := congrArg (fun P => P.coeff j.val) hh.1
        simp only [Apoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
        rw [sum_eq_single ⟨j.val, hj⟩] at hcoeff
        · simpa using hcoeff
        · intro a _ ha
          have hne_val : j.val ≠ a.val := fun e => ha (Fin.ext e.symm)
          simp [hne_val]
        · simp
      · have hb_lt : j.val - (2 * d + 1) < 2 * d - 1 := by
          have := j.isLt; dsimp [N, d] at this ⊢; omega
        have hcoeff := congrArg (fun P => P.coeff (j.val - (2 * d + 1))) hh.2
        simp only [Bpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
        rw [sum_eq_single ⟨j.val - (2 * d + 1), hb_lt⟩] at hcoeff
        · have hj_eq : (⟨2 * d + 1 + (j.val - (2 * d + 1)), by dsimp [N, d]; omega⟩ : Fin N) = j := by
            ext; dsimp; omega
          simpa [hj_eq] using hcoeff
        · intro b _ hb
          have hne_val : j.val - (2 * d + 1) ≠ b.val := fun e => hb (Fin.ext e.symm)
          simp [hne_val]
        · simp
    have hA_deg : Apoly.natDegree ≤ 2 * d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      omega
    have hB_deg : Bpoly.natDegree ≤ 2 * d - 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      have := b.isLt
      omega
    let Rpoly : Polynomial ℚ := Apoly ^ 2 - g_rat * Bpoly ^ 2
    have hR_ne : Rpoly ≠ 0 := poly_nonsquare_rel_ne_zero hg_rat_nonsq hAB_ne
    have hR_deg : Rpoly.natDegree ≤ N := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_pow_le.trans ?_
        dsimp [N]
        omega
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hB2 : (Bpoly ^ 2).natDegree ≤ 2 * (2 * d - 2) :=
          Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hB_deg)
        have hd_pos : 1 ≤ d := by dsimp [d]; omega
        have := Nat.add_le_add hg_rat_deg hB2
        dsimp [N]
        omega
    have hR_eval_zero (x : Point) (hxS : x ∈ S) : Rpoly.eval (uCoord x) = 0 := by
      have hx3 : (x 3 : ℚ) ≠ 0 := by exact_mod_cast (hr x (hS_sub_r hxS)).last
      have hpsi_val (j : Fin N) :
          ψ x j = if j.val < 2 * d + 1 then (uCoord x) ^ j.val
                  else wHeight x ℚ * (uCoord x) ^ (j.val - (2 * d + 1)) := by
        dsimp [ψ, lineMonomial, uCoord, wHeight]
        by_cases hj : j.val < 2 * d + 1
        · simp only [hj, ite_true, Int.cast_mul, Int.cast_pow, div_pow]
          have hexp : (x 3 : ℚ) ^ (2 * d) = (x 3 : ℚ) ^ j.val * (x 3 : ℚ) ^ (2 * d - j.val) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hexp]
          field_simp [hx3]
        · have hb_le : j.val - (2 * d + 1) ≤ 2 * d - 2 := by
            have := j.isLt; dsimp [N] at this; omega
          have hd_pos : 1 ≤ d := by dsimp [d]; omega
          simp only [hj, ite_false, Int.cast_mul, Int.cast_pow, div_pow]
          let b := j.val - (2 * d + 1)
          have hexp : (x 3 : ℚ) ^ (2 * d) =
              (x 3 : ℚ) ^ 2 * (x 3 : ℚ) ^ b * (x 3 : ℚ) ^ (2 * d - 2 - b) := by
            rw [← pow_add, ← pow_add, show 2 + b + (2 * d - 2 - b) = 2 * d by omega]
          rw [hexp]
          field_simp [hx3]
          dsimp [b]
          ring
      have hrel0 := hc_rel x hxS
      have hsplit : ∑ j : Fin N, cVec j * ψ x j =
          Apoly.eval (uCoord x) + wHeight x ℚ * Bpoly.eval (uCoord x) := by
        have hN_eq : 4 * d = (2 * d + 1) + (2 * d - 1) := by dsimp [d]; omega
        let eSplit : Fin (2 * d + 1) ⊕ Fin (2 * d - 1) ≃ Fin N :=
          (finSumFinEquiv.trans (finCongr hN_eq.symm))
        rw [← eSplit.sum_comp, Fintype.sum_sum_type]
        simp only [Apoly, Bpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_sum]
        congr 1
        · refine sum_congr rfl fun a _ => ?_
          have h1 : (eSplit (Sum.inl a)).val = a.val := rfl
          have ha_lt : a.val < 2 * d + 1 := a.isLt
          rw [hpsi_val (eSplit (Sum.inl a))]
          simp only [h1, ha_lt, ite_true]
          rfl
        · refine sum_congr rfl fun b _ => ?_
          have h1 : (eSplit (Sum.inr b)).val = 2 * d + 1 + b.val := rfl
          have hb_nlt : ¬ (2 * d + 1 + b.val < 2 * d + 1) := by omega
          rw [hpsi_val (eSplit (Sum.inr b))]
          simp only [h1, hb_nlt, ite_false, Nat.add_sub_cancel_left]
          change cVec ⟨2 * d + 1 + b.val, _⟩ * (wHeight x ℚ * uCoord x ^ b.val) =
            wHeight x ℚ * (cVec ⟨2 * d + 1 + b.val, _⟩ * uCoord x ^ b.val)
          ring
      rw [hsplit] at hrel0
      have hA_eq : Apoly.eval (uCoord x) = -(wHeight x ℚ * Bpoly.eval (uCoord x)) :=
        eq_neg_of_add_eq_zero_left hrel0
      simp only [Rpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        hg_rat_pt x (hS_sub_r hxS), hA_eq]
      ring
    have hinj_S : Set.InjOn uCoord S := hu_inj.mono hS_sub_r
    rw [← card_image_of_injOn hinj_S]
    refine (Polynomial.card_le_degree_of_subset_roots fun τ hτ => ?_).trans hR_deg
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hτ
    exact (Polynomial.mem_roots hR_ne).mpr (hR_eval_zero x hxS)
  change #r ≤ X ^ (K + 4)
  calc
    #r ≤ #(tPrimes.biUnion f_q) := card_le_card hr_cover
    _ ≤ #tPrimes * (2 * N * X ^ (K + 3)) := by
          refine card_biUnion_le_card_mul tPrimes f_q _ fun q hqt => ?_
          exact (bound_at_prime q hqt).trans
            (Nat.mul_le_mul_left (2 * N) (hq_info q hqt).2.2)
    _ = ((kGuard + 1) * (2 * N)) * X ^ (K + 3) := by rw [ht_card]; ring
    _ ≤ X * X ^ (K + 3) := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hbig)
    _ = X ^ (K + 4) := (pow_succ' X (K + 3)).symm

/-! ## Combined auxiliary curve bound and generic class extraction -/

theorem curve_bound_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4) (K d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, (∀ x ∈ s, ChartDP2 F (X ^ K) x) →
      Set.InjOn proj s → ∀ p : Curve, Prime p → p.totalDegree ≤ d →
        #(locus proj s p) ≤ X ^ (K + 4) := by
  filter_upwards [eventually_ge_atTop 2, plane_curve_ge_two_bound K d,
    line_locus_dp2_bound h K] with X hX hge2 hle1 s hs hi p hp hd
  by_cases h2 : 2 ≤ p.totalDegree
  · exact (hge2 s (fun x hx => ⟨(hs x hx).small, (hs x hx).last⟩) hi p hp h2 hd).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · exact hle1 s hs hi p hp (by omega)

theorem extract_dp2 {F : QuarticForm} (h : F.IsHomogeneous 4)
    {K l n : ℕ} (hl : budget n ≤ l) (hk : budget n + (K + 4) ≤ stock l n) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point, WeightedSeparated s →
      (∀ x ∈ s, ChartDP2 F (X ^ K) x) →
      2 * X ^ stock l n ≤ #s →
      ∃ (v : Finset Point) (t : Finset ℕ), (∀ x ∈ v, ChartDP2 F (X ^ K) x) ∧
        0 < #v ∧ Sparse proj d v X ∧ #t = n ∧ Close X l (labelDP2 X K) v t := by
  filter_upwards [curve_bound_dp2 h K d, prime_supply l, eventually_ge_atTop 3,
    eventually_ge_atTop (64 * (labelCostDP2 K F + 1)),
    eventually_ge_atTop (2 * (2 * d + 1) ^ 2),
    eventually_ge_atTop n] with X hc hpr hX hC hd hn s hsep hs hh
  obtain ⟨r, hr, hπ, hr'⟩ := choose_lifts_dp2 h hsep
    (fun x hx => ⟨(hs x hx).last, (hs x hx).surface⟩)
  have hsize : X ^ stock l n ≤ #r :=
    Nat.le_of_mul_le_mul_left (hh.trans hr') (by decide)
  have gs (x : Point) (hx : x ∈ r) : ChartDP2 F (X ^ K) x := hs x (hr hx)
  have sp : Sparse proj d r (X ^ budget n) := by
    intro p hp hg
    refine le_trans (Nat.mul_le_mul_left _ (hc r gs hπ p hp hg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X ^ l := by
    simp only [card_empty, zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v, t, hv, hpos, hsp, ht, _, ht'⟩ :=
    iterate_sieve (labelDP2_good h hX gs hπ) hπ hl hC hd hsize sp hpr ∅ hn'
  exact ⟨v, t, fun x hx => gs x (hv hx), hpos, hsp, ht, ht'⟩

end TruthMines.DelPezzoDegreeTwo
