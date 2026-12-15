import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TruthMines.LiebThirring3DEnergy.Defs

/-!
# Exact Legendre–Fenchel Duality for the 3D Lieb–Thirring Energy Conjecture ($\gamma = 1$)

This module proves the exact two-way equivalence over $C_c^\infty(\mathbb{R}^3)$ between the
three-dimensional Lieb–Thirring spectral inequality ($\operatorname{Tr}(-\Delta + V)_- \le L \int V_-^{5/2}$)
and the dual three-dimensional fermionic kinetic-energy inequality
($T(\psi) \ge K \int \rho_\psi^{5/3}$):

* `young_legendre_five_thirds`: sharp pointwise $(5/3, 5/2)$ Legendre–Young inequality derived via
  an exact degree-5 polynomial sum-of-squares factorization;
* `rpow_two_thirds_subadditive` and `isSmoothCompact3_shifted_density_potential`: smooth compactly
  supported shifted fractional-power dual trial potentials
  $V_\delta(x) = -c \bigl((\rho_\psi(x) + \delta)^{2/3} - \delta^{2/3}\bigr) \in C_c^\infty(\mathbb{R}^3)$
  achieving the Legendre dual without mollifier error or dominated-convergence overhead;
* `kineticBound3_iff_spectralBound3`, `ratio_spectralBound3_iff_kineticBound3`, and
  `liebThirringConjecture3D_iff_kineticBound3`: exact `↔` equivalence at arbitrary ratio $r > 0$
  and at the semiclassical point $r = 1$ ($L_{1,3}^{\mathrm{cl}} = (15\pi^2)^{-1}$,
  $K_3^{\mathrm{cl}} = \frac{3}{5}(6\pi^2)^{2/3}$);
* `exists_smoothCompact_counterexample_of_kinetic_violation`: constructive transfer turning any
  finite orthonormal family violating the kinetic inequality into an explicit smooth compactly
  supported potential $V \in C_c^\infty(\mathbb{R}^3)$ violating the spectral inequality.
-/

set_option autoImplicit false

open scoped Topology BigOperators
open Filter MeasureTheory Set
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.LiebThirring3DEnergy

noncomputable section

/-- Legendre dual spectral constant $L(K) = \frac{2}{5} \left(\frac{3}{5K}\right)^{3/2}$ associated
with a 3D kinetic-energy constant $K > 0$. -/
def dualSpectralConstant3 (K : ℝ) : ℝ :=
  ((2 : ℝ) / 5) * (3 / (5 * K)) ^ ((3 : ℝ) / 2)

/-- Inverse Legendre dual kinetic constant $K(L) = \frac{3}{5} \left(\frac{2}{5L}\right)^{2/3}$
associated with a 3D spectral constant $L > 0$. -/
def dualKineticConstant3 (L : ℝ) : ℝ :=
  ((3 : ℝ) / 5) * (2 / (5 * L)) ^ ((2 : ℝ) / 3)

lemma dualSpectralConstant3_pos {K : ℝ} (hK : 0 < K) : 0 < dualSpectralConstant3 K := by
  unfold dualSpectralConstant3
  have h1 : 0 < 3 / (5 * K) := by positivity
  positivity

lemma dualKineticConstant3_pos {L : ℝ} (hL : 0 < L) : 0 < dualKineticConstant3 L := by
  unfold dualKineticConstant3
  have h1 : 0 < 2 / (5 * L) := by positivity
  positivity

@[simp]
lemma dualSpectralConstant3_classical :
    dualSpectralConstant3 liebThirringClassicalK3 = liebThirringClassicalL3 :=
  classical_legendre_constant_eq

lemma dualSpectral_dualKinetic {L : ℝ} (hL : 0 < L) :
    dualSpectralConstant3 (dualKineticConstant3 L) = L := by
  unfold dualSpectralConstant3 dualKineticConstant3
  have hbase : 0 < 2 / (5 * L) := by positivity
  have hpow : 0 < (2 / (5 * L)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hbase _
  have hinner :
      3 / (5 * (((3 : ℝ) / 5) * (2 / (5 * L)) ^ ((2 : ℝ) / 3))) =
        ((2 / (5 * L)) ^ ((2 : ℝ) / 3))⁻¹ := by
    field_simp [hpow.ne']
  rw [hinner, Real.inv_rpow hpow.le, ← Real.rpow_mul hbase.le]
  have hexp : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  field_simp [hL.ne']

lemma dualKinetic_dualSpectral {K : ℝ} (hK : 0 < K) :
    dualKineticConstant3 (dualSpectralConstant3 K) = K := by
  unfold dualKineticConstant3 dualSpectralConstant3
  have hbase : 0 < 3 / (5 * K) := by positivity
  have hpow : 0 < (3 / (5 * K)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  have hinner :
      2 / (5 * (((2 : ℝ) / 5) * (3 / (5 * K)) ^ ((3 : ℝ) / 2))) =
        ((3 / (5 * K)) ^ ((3 : ℝ) / 2))⁻¹ := by
    field_simp [hpow.ne']
  rw [hinner, Real.inv_rpow hpow.le, ← Real.rpow_mul hbase.le]
  have hexp : ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  field_simp [hK.ne']

lemma dualSpectralConstant3_ratio {r : ℝ} (hr : 0 < r) :
    dualSpectralConstant3 (r ^ (-(2 : ℝ) / 3) * liebThirringClassicalK3) =
      r * liebThirringClassicalL3 := by
  unfold dualSpectralConstant3
  have hKcl : 0 < liebThirringClassicalK3 := liebThirringClassicalK3_pos
  have hrpow : 0 < r ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hr _
  have hbase_cl : 0 < 3 / (5 * liebThirringClassicalK3) := by positivity
  have hsplit :
      3 / (5 * (r ^ (-(2 : ℝ) / 3) * liebThirringClassicalK3)) =
        (r ^ (-(2 : ℝ) / 3))⁻¹ * (3 / (5 * liebThirringClassicalK3)) := by
    field_simp [hrpow.ne', hKcl.ne']
  rw [hsplit, Real.mul_rpow (inv_nonneg.mpr hrpow.le) hbase_cl.le,
    Real.inv_rpow hrpow.le, ← Real.rpow_mul hr.le]
  have hexp : (-(2 : ℝ) / 3) * ((3 : ℝ) / 2) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, inv_inv]
  calc
    ((2 : ℝ) / 5) * (r * (3 / (5 * liebThirringClassicalK3)) ^ ((3 : ℝ) / 2)) =
        r * (((2 : ℝ) / 5) * (3 / (5 * liebThirringClassicalK3)) ^ ((3 : ℝ) / 2)) := by ring
    _ = r * liebThirringClassicalL3 := by rw [classical_legendre_constant_eq]

/-- Algebraic degree-5 polynomial inequality $5 a^3 b^2 \le 3 a^5 + 2 b^5$ for $a, b \ge 0$,
via the exact factorization
$3 a^5 + 2 b^5 - 5 a^3 b^2 = (a - b)^2 (3 a^3 + 6 a^2 b + 4 a b^2 + 2 b^3)$. -/
lemma five_thirds_five_halves_poly_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    5 * a ^ 3 * b ^ 2 ≤ 3 * a ^ 5 + 2 * b ^ 5 := by
  have hfact :
      3 * a ^ 5 + 2 * b ^ 5 - 5 * a ^ 3 * b ^ 2 =
        (a - b) ^ 2 * (3 * a ^ 3 + 6 * a ^ 2 * b + 4 * a * b ^ 2 + 2 * b ^ 3) := by
    ring
  have hpos_factor : 0 ≤ 3 * a ^ 3 + 6 * a ^ 2 * b + 4 * a * b ^ 2 + 2 * b ^ 3 := by
    positivity
  have hnn : 0 ≤ (a - b) ^ 2 * (3 * a ^ 3 + 6 * a ^ 2 * b + 4 * a * b ^ 2 + 2 * b ^ 3) :=
    mul_nonneg (sq_nonneg (a - b)) hpos_factor
  linarith

/-- Sharp pointwise $(5/3, 5/2)$ Legendre–Young inequality: for $K > 0$ and $\rho, w \ge 0$,
$w \rho - K \rho^{5/3} \le L(K) w^{5/2}$. -/
theorem young_legendre_five_thirds {K ρ w : ℝ} (hK : 0 < K) (hρ : 0 ≤ ρ) (hw : 0 ≤ w) :
    w * ρ - K * ρ ^ ((5 : ℝ) / 3) ≤ dualSpectralConstant3 K * w ^ ((5 : ℝ) / 2) := by
  set c : ℝ := 3 / (5 * K)
  have hc : 0 < c := by dsimp [c]; positivity
  set a : ℝ := ρ ^ ((1 : ℝ) / 3)
  set b : ℝ := (c * w) ^ ((1 : ℝ) / 2)
  have ha : 0 ≤ a := Real.rpow_nonneg hρ _
  have hcw : 0 ≤ c * w := mul_nonneg hc.le hw
  have hb : 0 ≤ b := Real.rpow_nonneg hcw _
  have hpoly := five_thirds_five_halves_poly_nonneg ha hb
  have ha3 : a ^ 3 = ρ := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ]
    norm_num
  have ha5 : a ^ 5 = ρ ^ ((5 : ℝ) / 3) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ]
    norm_num
  have hb2 : b ^ 2 = c * w := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcw]
    norm_num
  have hb5 : b ^ 5 = c ^ ((5 : ℝ) / 2) * w ^ ((5 : ℝ) / 2) := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcw]
    have hexp : ((1 : ℝ) / 2) * (5 : ℕ) = (5 : ℝ) / 2 := by norm_num
    rw [hexp, Real.mul_rpow hc.le hw]
  rw [ha3, ha5, hb2, hb5] at hpoly
  have hmul := mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ K / 3 by positivity)
  have hlhs : (K / 3) * (5 * ρ * (c * w)) = w * ρ := by
    dsimp [c]
    field_simp [hK.ne']
  have hc_pow :
      (K / 3) * (2 * (c ^ ((5 : ℝ) / 2) * w ^ ((5 : ℝ) / 2))) =
        dualSpectralConstant3 K * w ^ ((5 : ℝ) / 2) := by
    unfold dualSpectralConstant3
    have hc52 : c ^ ((5 : ℝ) / 2) = c * c ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num]
      rw [Real.rpow_add hc, Real.rpow_one]
    change (K / 3) * (2 * (c ^ ((5 : ℝ) / 2) * w ^ ((5 : ℝ) / 2))) =
      ((2 : ℝ) / 5) * c ^ ((3 : ℝ) / 2) * w ^ ((5 : ℝ) / 2)
    rw [hc52]
    have hKc : (K / 3) * (2 * c) = (2 : ℝ) / 5 := by
      dsimp [c]
      field_simp [hK.ne']
    calc
      (K / 3) * (2 * (c * c ^ ((3 : ℝ) / 2) * w ^ ((5 : ℝ) / 2))) =
          ((K / 3) * (2 * c)) * c ^ ((3 : ℝ) / 2) * w ^ ((5 : ℝ) / 2) := by ring
      _ = ((2 : ℝ) / 5) * c ^ ((3 : ℝ) / 2) * w ^ ((5 : ℝ) / 2) := by rw [hKc]
  have hrhs :
      (K / 3) * (3 * ρ ^ ((5 : ℝ) / 3) + 2 * (c ^ ((5 : ℝ) / 2) * w ^ ((5 : ℝ) / 2))) =
        K * ρ ^ ((5 : ℝ) / 3) + dualSpectralConstant3 K * w ^ ((5 : ℝ) / 2) := by
    rw [mul_add, ← hc_pow]
    ring
  linarith

/-- Subadditivity of $t \mapsto t^{2/3}$ on $[0, \infty)$:
$(t + \delta)^{2/3} \le t^{2/3} + \delta^{2/3}$ for all $t, \delta \ge 0$. -/
lemma rpow_two_thirds_subadditive {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    (t + δ) ^ ((2 : ℝ) / 3) ≤ t ^ ((2 : ℝ) / 3) + δ ^ ((2 : ℝ) / 3) := by
  set x : ℝ := t ^ ((1 : ℝ) / 3)
  set y : ℝ := δ ^ ((1 : ℝ) / 3)
  set z : ℝ := (t + δ) ^ ((1 : ℝ) / 3)
  have hx : 0 ≤ x := Real.rpow_nonneg ht _
  have hy : 0 ≤ y := Real.rpow_nonneg hδ _
  have hz : 0 ≤ z := Real.rpow_nonneg (add_nonneg ht hδ) _
  have hx3 : x ^ 3 = t := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  have hy3 : y ^ 3 = δ := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have hz3 : z ^ 3 = t + δ := by
    dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ht hδ)]; norm_num
  have hx2 : x ^ 2 = t ^ ((2 : ℝ) / 3) := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  have hy2 : y ^ 2 = δ ^ ((2 : ℝ) / 3) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have hz2 : z ^ 2 = (t + δ) ^ ((2 : ℝ) / 3) := by
    dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ht hδ)]; norm_num
  rw [← hz2, ← hx2, ← hy2]
  have hcube_diff :
      (x ^ 2 + y ^ 2) ^ 3 - (z ^ 2) ^ 3 =
        x ^ 2 * y ^ 2 * (2 * x ^ 2 + (x - y) ^ 2 + 2 * y ^ 2) := by
    have hz6 : (z ^ 2) ^ 3 = (z ^ 3) ^ 2 := by ring
    rw [hz6, hz3, ← hx3, ← hy3]
    ring
  have hcube_le : (z ^ 2) ^ 3 ≤ (x ^ 2 + y ^ 2) ^ 3 := by
    have hnn : 0 ≤ x ^ 2 * y ^ 2 * (2 * x ^ 2 + (x - y) ^ 2 + 2 * y ^ 2) := by positivity
    linarith
  by_contra hlt
  push Not at hlt
  have hsum_nn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hz2_pos : 0 < z ^ 2 := lt_of_le_of_lt hsum_nn hlt
  have hdiff3 :
      (z ^ 2) ^ 3 - (x ^ 2 + y ^ 2) ^ 3 =
        (z ^ 2 - (x ^ 2 + y ^ 2)) *
          ((z ^ 2) ^ 2 + z ^ 2 * (x ^ 2 + y ^ 2) + (x ^ 2 + y ^ 2) ^ 2) := by
    ring
  have hfac_pos : 0 < (z ^ 2) ^ 2 + z ^ 2 * (x ^ 2 + y ^ 2) + (x ^ 2 + y ^ 2) ^ 2 := by
    positivity
  have hprod_pos : 0 < (z ^ 2) ^ 3 - (x ^ 2 + y ^ 2) ^ 3 := by
    rw [hdiff3]
    exact mul_pos (sub_pos.mpr hlt) hfac_pos
  linarith

/-- For $\rho \in C_c^\infty(\mathbb{R}^3)$ with $\rho \ge 0$, scalar $c \in \mathbb{R}$, and
shift $\delta > 0$, the regularized dual potential
$V_\delta(x) = -c \bigl((\rho(x) + \delta)^{2/3} - \delta^{2/3}\bigr)$ belongs to
$C_c^\infty(\mathbb{R}^3)$. -/
lemma isSmoothCompact3_shifted_density_potential {ρ : Space3 → ℝ}
    (hρ_sc : IsSmoothCompact3 ρ) (hρ_nn : ∀ x : Space3, 0 ≤ ρ x) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothCompact3 (fun x : Space3 => -c * ((ρ x + δ) ^ ((2 : ℝ) / 3) - δ ^ ((2 : ℝ) / 3))) := by
  have hsmooth :
      ContDiff ℝ smoothTop3
        (fun x : Space3 => -c * ((ρ x + δ) ^ ((2 : ℝ) / 3) - δ ^ ((2 : ℝ) / 3))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hpos : ρ x + δ ≠ 0 := by linarith [hρ_nn x]
    have hg : ContDiffAt ℝ smoothTop3 (fun y : Space3 => ρ y + δ) x :=
      hρ_sc.1.contDiffAt.add (contDiffAt_const (c := δ))
    have hrpow : ContDiffAt ℝ smoothTop3 (fun y : Space3 => (ρ y + δ) ^ ((2 : ℝ) / 3)) x := by
      simpa [Function.comp_def] using
        (Real.contDiffAt_rpow_const_of_ne (p := (2 : ℝ) / 3) (n := smoothTop3) hpos).comp x hg
    exact contDiffAt_const.mul (hrpow.sub contDiffAt_const)
  have hcs :
      HasCompactSupport
        (fun x : Space3 => -c * ((ρ x + δ) ^ ((2 : ℝ) / 3) - δ ^ ((2 : ℝ) / 3))) := by
    refine HasCompactSupport.of_support_subset_isCompact hρ_sc.2 (fun x hx => subset_tsupport ρ ?_)
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  exact ⟨hsmooth, hcs⟩

/-- Forward Legendre duality (`Kinetic → Spectral`): a 3D fermionic kinetic bound with constant
$K > 0$ implies the 3D Lieb–Thirring spectral bound with constant $L(K)$. -/
theorem kineticBound3_imp_spectralBound3 {K : ℝ} (hK : 0 < K)
    (hkin : LiebThirringKineticBound3 K) :
    LiebThirringSpectralBound3 (dualSpectralConstant3 K) := by
  intro V hV N ψ hψ
  rw [finiteRankNegTrace3_eq_potential_sub_kinetic hV.continuous hψ]
  have hkin_ψ := hkin N ψ hψ
  have hint_pot : Integrable (fun x : Space3 => (-V x) * familyDensity3 ψ x) := by
    have hprod_sc : IsSmoothCompact3 (fun x : Space3 => (-1 * V x) * familyDensity3 ψ x) :=
      (hV.smul (-1)).mul hψ.smoothCompact_density
    exact hprod_sc.isTestFunction3_univ.integrable.congr (ae_of_all _ (fun x => by ring))
  have hint_kin : Integrable (fun x : Space3 => K * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) :=
    (hψ.integrable_density_rpow (by norm_num)).const_mul K
  have hint_rhs :
      Integrable (fun x : Space3 => dualSpectralConstant3 K * (negPart (V x)) ^ ((5 : ℝ) / 2)) :=
    (hV.integrable_negPart_rpow (by norm_num)).const_mul (dualSpectralConstant3 K)
  have hpt (x : Space3) :
      (-V x) * familyDensity3 ψ x - K * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) ≤
        dualSpectralConstant3 K * (negPart (V x)) ^ ((5 : ℝ) / 2) := by
    have hle_np : (-V x) * familyDensity3 ψ x ≤ negPart (V x) * familyDensity3 ψ x :=
      mul_le_mul_of_nonneg_right (neg_le_negPart (V x)) (familyDensity3_nonneg ψ x)
    have hyoung :=
      young_legendre_five_thirds hK (familyDensity3_nonneg ψ x) (negPart_nonneg (V x))
    linarith
  have hint_ineq :
      (∫ x : Space3, ((-V x) * familyDensity3 ψ x - K * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3))) ≤
        ∫ x : Space3, dualSpectralConstant3 K * (negPart (V x)) ^ ((5 : ℝ) / 2) :=
    integral_mono (hint_pot.sub hint_kin) hint_rhs hpt
  rw [integral_sub hint_pot hint_kin, integral_const_mul, integral_const_mul] at hint_ineq
  linarith

/-- Constructive violation transfer: if an orthonormal family $\psi$ violates the 3D kinetic bound
at constant $K > 0$, there exists an explicit smooth compactly supported potential
$V \in C_c^\infty(\mathbb{R}^3)$ violating the 3D spectral bound at $L(K)$. -/
theorem exists_smoothCompact_counterexample_of_kinetic_violation {K : ℝ} (hK : 0 < K)
    {N : ℕ} {ψ : Fin N → Space3 → ℝ} (hψ : IsOrthonormalFamily3 ψ)
    (hviol : familyKinetic3 ψ < K * ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) :
    ∃ V : Space3 → ℝ,
      IsSmoothCompact3 V ∧
      dualSpectralConstant3 K * (∫ x : Space3, (negPart (V x)) ^ ((5 : ℝ) / 2)) <
        finiteRankNegTrace3 V N ψ := by
  set L : ℝ := dualSpectralConstant3 K
  have hL : 0 < L := dualSpectralConstant3_pos hK
  set c : ℝ := ((5 : ℝ) / 3) * K
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_ident : c - L * c ^ ((5 : ℝ) / 2) = K := by
    dsimp [L, c]
    unfold dualSpectralConstant3
    have hbase : 0 < 3 / (5 * K) := by positivity
    have hbase_c : 0 < ((5 : ℝ) / 3) * K := by positivity
    have hprod : (3 / (5 * K)) * (((5 : ℝ) / 3) * K) = 1 := by field_simp [hK.ne']
    have hc52 : (((5 : ℝ) / 3) * K) ^ ((5 : ℝ) / 2) =
        (((5 : ℝ) / 3) * K) * (((5 : ℝ) / 3) * K) ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num]
      rw [Real.rpow_add hbase_c, Real.rpow_one]
    rw [hc52]
    have hcancel :
        (3 / (5 * K)) ^ ((3 : ℝ) / 2) * (((5 : ℝ) / 3) * K) ^ ((3 : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow hbase.le hbase_c.le, hprod, Real.one_rpow]
    calc
      ((5 : ℝ) / 3) * K - ((2 : ℝ) / 5) * (3 / (5 * K)) ^ ((3 : ℝ) / 2) *
          ((((5 : ℝ) / 3) * K) * (((5 : ℝ) / 3) * K) ^ ((3 : ℝ) / 2))
        = ((5 : ℝ) / 3) * K - ((2 : ℝ) / 5) * (((5 : ℝ) / 3) * K) *
            ((3 / (5 * K)) ^ ((3 : ℝ) / 2) * (((5 : ℝ) / 3) * K) ^ ((3 : ℝ) / 2)) := by ring
      _ = ((5 : ℝ) / 3) * K - ((2 : ℝ) / 5) * (((5 : ℝ) / 3) * K) * 1 := by rw [hcancel]
      _ = K := by ring
  set gap : ℝ := K * (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) - familyKinetic3 ψ
  have hgap_pos : 0 < gap := sub_pos.mpr hviol
  set δ : ℝ := (gap / (2 * (c * (N : ℝ) + 1))) ^ ((3 : ℝ) / 2)
  have hdenom_pos : 0 < 2 * (c * (N : ℝ) + 1) := by positivity
  have hfrac_pos : 0 < gap / (2 * (c * (N : ℝ) + 1)) := div_pos hgap_pos hdenom_pos
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hfrac_pos _
  have hδ_two_thirds : δ ^ ((2 : ℝ) / 3) = gap / (2 * (c * (N : ℝ) + 1)) := by
    dsimp [δ]
    rw [← Real.rpow_mul hfrac_pos.le]
    have hexp : ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  set W : Space3 → ℝ :=
    fun x => c * ((familyDensity3 ψ x + δ) ^ ((2 : ℝ) / 3) - δ ^ ((2 : ℝ) / 3))
  set V : Space3 → ℝ := fun x => -W x
  have hV_sc : IsSmoothCompact3 V := by
    simpa [V, W, neg_mul] using
      isSmoothCompact3_shifted_density_potential hψ.smoothCompact_density
        (familyDensity3_nonneg ψ) c hδ_pos
  refine ⟨V, hV_sc, ?_⟩
  have hW_nn (x : Space3) : 0 ≤ W x := by
    dsimp [W]
    have hmono : δ ^ ((2 : ℝ) / 3) ≤ (familyDensity3 ψ x + δ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hδ_pos.le (by linarith [familyDensity3_nonneg ψ x]) (by norm_num)
    exact mul_nonneg hc.le (sub_nonneg.mpr hmono)
  have hW_le (x : Space3) : W x ≤ c * (familyDensity3 ψ x) ^ ((2 : ℝ) / 3) := by
    dsimp [W]
    have hsub := rpow_two_thirds_subadditive (familyDensity3_nonneg ψ x) hδ_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hnp_eq (x : Space3) : negPart (V x) = W x := by
    dsimp [V]
    exact negPart_neg_of_nonneg (hW_nn x)
  have hrhs_le :
      (∫ x : Space3, (negPart (V x)) ^ ((5 : ℝ) / 2)) ≤
        c ^ ((5 : ℝ) / 2) * ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
    have hint_r :
        Integrable (fun x : Space3 => c ^ ((5 : ℝ) / 2) * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) :=
      (hψ.integrable_density_rpow (by norm_num)).const_mul (c ^ ((5 : ℝ) / 2))
    rw [← integral_const_mul]
    refine integral_mono (hV_sc.integrable_negPart_rpow (by norm_num)) hint_r (fun x => ?_)
    rw [hnp_eq x]
    have h1 : (W x) ^ ((5 : ℝ) / 2) ≤ (c * (familyDensity3 ψ x) ^ ((2 : ℝ) / 3)) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow (hW_nn x) (hW_le x) (by norm_num)
    have h2 :
        (c * (familyDensity3 ψ x) ^ ((2 : ℝ) / 3)) ^ ((5 : ℝ) / 2) =
          c ^ ((5 : ℝ) / 2) * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg (familyDensity3_nonneg ψ x) _),
        ← Real.rpow_mul (familyDensity3_nonneg ψ x)]
      norm_num
    exact h1.trans_eq h2
  have hlhs_ge :
      c * (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) - c * (N : ℝ) * δ ^ ((2 : ℝ) / 3) ≤
        ∫ x : Space3, (-V x) * familyDensity3 ψ x := by
    have hint_pot : Integrable (fun x : Space3 => (-V x) * familyDensity3 ψ x) := by
      have hprod_sc : IsSmoothCompact3 (fun x : Space3 => (-1 * V x) * familyDensity3 ψ x) :=
        (hV_sc.smul (-1)).mul hψ.smoothCompact_density
      exact hprod_sc.isTestFunction3_univ.integrable.congr (ae_of_all _ (fun x => by ring))
    have hint1 : Integrable (fun x : Space3 => c * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) :=
      (hψ.integrable_density_rpow (by norm_num)).const_mul c
    have hint2 : Integrable (fun x : Space3 => (c * δ ^ ((2 : ℝ) / 3)) * familyDensity3 ψ x) :=
      hψ.smoothCompact_density.isTestFunction3_univ.integrable.const_mul (c * δ ^ ((2 : ℝ) / 3))
    have hpt (x : Space3) :
        c * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) - (c * δ ^ ((2 : ℝ) / 3)) * familyDensity3 ψ x ≤
          (-V x) * familyDensity3 ψ x := by
      have hnegV : -V x = W x := by dsimp [V]; ring
      rw [hnegV]
      dsimp [W]
      have hmono :
          (familyDensity3 ψ x) ^ ((2 : ℝ) / 3) ≤ (familyDensity3 ψ x + δ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (familyDensity3_nonneg ψ x) (by linarith) (by norm_num)
      have hprod_le :
          (familyDensity3 ψ x) ^ ((2 : ℝ) / 3) * familyDensity3 ψ x ≤
            (familyDensity3 ψ x + δ) ^ ((2 : ℝ) / 3) * familyDensity3 ψ x :=
        mul_le_mul_of_nonneg_right hmono (familyDensity3_nonneg ψ x)
      have hrpow_53 :
          (familyDensity3 ψ x) ^ ((2 : ℝ) / 3) * familyDensity3 ψ x =
            (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
        rcases eq_or_lt_of_le (familyDensity3_nonneg ψ x) with h0 | hpos
        · rw [← h0]; norm_num
        · calc
            (familyDensity3 ψ x) ^ ((2 : ℝ) / 3) * familyDensity3 ψ x
                = (familyDensity3 ψ x) ^ ((2 : ℝ) / 3) * (familyDensity3 ψ x) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
            _ = (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
                  rw [← Real.rpow_add hpos]; norm_num
      have hscaled := mul_le_mul_of_nonneg_left hprod_le hc.le
      rw [hrpow_53] at hscaled
      linarith
    have hint_ineq :
        (∫ x : Space3,
          (c * (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) -
            (c * δ ^ ((2 : ℝ) / 3)) * familyDensity3 ψ x)) ≤
          ∫ x : Space3, (-V x) * familyDensity3 ψ x :=
      integral_mono (hint1.sub hint2) hint_pot hpt
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      hψ.integral_density] at hint_ineq
    linarith
  rw [finiteRankNegTrace3_eq_potential_sub_kinetic hV_sc.continuous hψ]
  have hL_mul :
      L * (∫ x : Space3, (negPart (V x)) ^ ((5 : ℝ) / 2)) ≤
        L * c ^ ((5 : ℝ) / 2) * ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
    have := mul_le_mul_of_nonneg_left hrhs_le hL.le
    linarith
  have herr_lt : c * (N : ℝ) * δ ^ ((2 : ℝ) / 3) < gap := by
    rw [hδ_two_thirds]
    have h1 : c * (N : ℝ) < 2 * (c * (N : ℝ) + 1) := by
      have hcn_nn : 0 ≤ c * (N : ℝ) := by positivity
      linarith
    have h2 : (c * (N : ℝ)) / (2 * (c * (N : ℝ) + 1)) < 1 :=
      (div_lt_one hdenom_pos).mpr h1
    calc
      c * (N : ℝ) * (gap / (2 * (c * (N : ℝ) + 1))) =
          gap * ((c * (N : ℝ)) / (2 * (c * (N : ℝ) + 1))) := by ring
      _ < gap * 1 := mul_lt_mul_of_pos_left h2 hgap_pos
      _ = gap := mul_one gap
  have hcomb :
      (c - L * c ^ ((5 : ℝ) / 2)) * (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) =
        K * (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) := by
    rw [hc_ident]
  linarith

/-- Reverse Legendre duality (`Spectral → Kinetic`): a 3D Lieb–Thirring spectral bound with
constant $L > 0$ implies the 3D fermionic kinetic bound with constant $K(L)$. -/
theorem spectralBound3_imp_kineticBound3 {L : ℝ} (hL : 0 < L)
    (hspec : LiebThirringSpectralBound3 L) :
    LiebThirringKineticBound3 (dualKineticConstant3 L) := by
  intro N ψ hψ
  by_contra hnot
  push Not at hnot
  have hK : 0 < dualKineticConstant3 L := dualKineticConstant3_pos hL
  obtain ⟨V, hV_sc, hviol⟩ :=
    exists_smoothCompact_counterexample_of_kinetic_violation hK hψ hnot
  rw [dualSpectral_dualKinetic hL] at hviol
  exact absurd (hspec V hV_sc N ψ hψ) (not_le_of_gt hviol)

/-- Exact two-way Legendre–Fenchel equivalence between 3D kinetic-energy and 3D spectral
Lieb–Thirring bounds for every $K > 0$. -/
theorem kineticBound3_iff_spectralBound3 {K : ℝ} (hK : 0 < K) :
    LiebThirringKineticBound3 K ↔ LiebThirringSpectralBound3 (dualSpectralConstant3 K) := by
  refine ⟨kineticBound3_imp_spectralBound3 hK, fun hspec => ?_⟩
  have h := spectralBound3_imp_kineticBound3 (dualSpectralConstant3_pos hK) hspec
  rwa [dualKinetic_dualSpectral hK] at h

/-- Exact two-way equivalence at arbitrary constant ratio $r > 0$ relative to the 3D semiclassical
constants $(L_{1,3}^{\mathrm{cl}}, K_3^{\mathrm{cl}})$. -/
theorem ratio_spectralBound3_iff_kineticBound3 {r : ℝ} (hr : 0 < r) :
    LiebThirringSpectralBound3 (r * liebThirringClassicalL3) ↔
      LiebThirringKineticBound3 (r ^ (-(2 : ℝ) / 3) * liebThirringClassicalK3) := by
  have hK : 0 < r ^ (-(2 : ℝ) / 3) * liebThirringClassicalK3 :=
    mul_pos (Real.rpow_pos_of_pos hr _) liebThirringClassicalK3_pos
  rw [← dualSpectralConstant3_ratio hr]
  exact (kineticBound3_iff_spectralBound3 hK).symm

/-- Exact equivalence of the 3D Lieb–Thirring Conjecture ($L_{1,3} = (15\pi^2)^{-1}$) and the
sharp 3D fermionic kinetic-energy inequality ($K_3 = \frac{3}{5}(6\pi^2)^{2/3}$). -/
theorem liebThirringConjecture3D_iff_kineticBound3 :
    LiebThirringConjecture3D ↔ LiebThirringKineticBound3 liebThirringClassicalK3 := by
  unfold LiebThirringConjecture3D
  rw [← dualSpectralConstant3_classical]
  exact (kineticBound3_iff_spectralBound3 liebThirringClassicalK3_pos).symm

end

end TruthMines.LiebThirring3DEnergy
