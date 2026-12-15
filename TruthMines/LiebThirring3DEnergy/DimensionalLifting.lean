import TruthMines.LiebThirring3DEnergy.GramSubspace

/-!
# 3D Frame-Adapted Kinetic Decomposition, Laptev–Weidl / Read–Schulz Lifting Identities, and Critical $\lambda^2$ Dilation Homogeneity

This module establishes the structural identities governing the affirmative (upper-bound) direction
of the 3D Lieb–Thirring conjecture ($\gamma = 1$):

* `frame_kinetic_decomposition_3d` and `three_axis_transverse_kinetic_sum`: exact decomposition of
  the 3D kinetic energy along any orthonormal frame $(e_X, e_Y, e_Z)$ in $\mathbb{R}^3$, and the
  isotropic 3-axis transverse averaging identity
  $$\sum_{a \in \{0,1,2\}} \int_{\mathbb{R}^3} |\nabla_{\perp a} u(x)|^2\,dx
    = 2 \int_{\mathbb{R}^3} |\nabla u(x)|^2\,dx;$$
* `slice_negTrace_decomposition_x1` and `read_schulz_lifting_constant_eq`: exact Fubini 1D+2D slice
  variational decomposition of `finiteRankNegTrace3 V N ψ` on `Space3 = ℝ × Plane`, together with
  the exact factorization of the semiclassical constants
  $$L_{1,1}^{\mathrm{cl}} \cdot L_{3/2,2}^{\mathrm{cl}}
    = \frac{2}{3\pi} \cdot \frac{1}{10\pi}
    = \frac{1}{15\pi^2} = L_{1,3}^{\mathrm{cl}}$$
  and the Read–Schulz lifted constant
  $$L_{1,1}^{(1)} \cdot L_{3/2,2}^{\mathrm{cl}}
    = \frac{4}{3\sqrt{3}\pi} \cdot \frac{1}{10\pi}
    = \frac{2}{\sqrt{3}} L_{1,3}^{\mathrm{cl}},$$
  isolating the exact $2/\sqrt{3} - 1$ transverse slice-positivity / rank-incompatibility gap;
* `orthonormalFamily3_dilate`, `familyKinetic3_dilate`, and `integral_familyDensity3_five_thirds_dilate`:
  exact $L^2$-unitary dilation $\psi_\lambda(x) = \lambda^{3/2} \psi(\lambda x)$ ($\lambda > 0$) on
  $\mathbb{R}^3$, proving simultaneous $\lambda^2$-homogeneity of $T(\psi_\lambda) = \lambda^2 T(\psi)$
  and $\int \rho_{\psi_\lambda}^{5/3} = \lambda^2 \int \rho_\psi^{5/3}$.
-/

set_option autoImplicit false

open scoped Topology BigOperators
open Filter MeasureTheory Set
open TruthMines.DirichletEigenvalueRatioBounds
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.LiebThirring3DEnergy

noncomputable section

/-! ### Semiclassical Factorization and Read–Schulz 1D $\to$ 3D Lifting Constants -/

/-- Semiclassical 1D Lieb–Thirring constant at $\gamma = 1$:
$L_{1,1}^{\mathrm{cl}} = \frac{\Gamma(2)}{\sqrt{4\pi}\Gamma(5/2)} = \frac{2}{3\pi}$. -/
def liebThirringClassicalL1_1D : ℝ :=
  2 / (3 * Real.pi)

/-- Sharp 1D single-bound-state (and multi-state, Read–Schulz 2026) Lieb–Thirring constant at
$\gamma = 1$: $L_{1,1}^{(1)} = \frac{4}{3\sqrt{3}\pi} = \frac{2}{\sqrt{3}} L_{1,1}^{\mathrm{cl}}$. -/
def liebThirringSharpL1_1D : ℝ :=
  4 / (3 * Real.sqrt 3 * Real.pi)

/-- Semiclassical (and sharp Laptev–Weidl 2000) 2D Lieb–Thirring constant at $\gamma = 3/2$:
$L_{3/2, 2}^{\mathrm{cl}} = \frac{\Gamma(5/2)}{4\pi \Gamma(7/2)} = \frac{1}{10\pi}$. -/
def liebThirringClassicalL3Half_2D : ℝ :=
  1 / (10 * Real.pi)

/-- Exact factorization of the 3D semiclassical constant into 1D ($\gamma = 1$) and
2D ($\gamma = 3/2$) semiclassical constants:
$L_{1,1}^{\mathrm{cl}} \cdot L_{3/2,2}^{\mathrm{cl}} = L_{1,3}^{\mathrm{cl}}$. -/
theorem semiclassical_lifting_product_eq :
    liebThirringClassicalL1_1D * liebThirringClassicalL3Half_2D = liebThirringClassicalL3 := by
  unfold liebThirringClassicalL1_1D liebThirringClassicalL3Half_2D liebThirringClassicalL3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Exact algebraic relation for the Read–Schulz 1D $\to$ 3D dimension-lifted constant:
$L_{1,1}^{(1)} \cdot L_{3/2,2}^{\mathrm{cl}} = \frac{2}{\sqrt{3}} L_{1,3}^{\mathrm{cl}}$. -/
theorem read_schulz_lifting_constant_eq :
    liebThirringSharpL1_1D * liebThirringClassicalL3Half_2D =
      (2 / Real.sqrt 3) * liebThirringClassicalL3 := by
  unfold liebThirringSharpL1_1D liebThirringClassicalL3Half_2D liebThirringClassicalL3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi, hs3]
  ring

/-! ### Frame-Adapted and Isotropic 3-Axis Kinetic Energy Decompositions -/

/-- For any orthonormal frame $(e_X, e_Y, e_Z)$ in $\mathbb{R}^3$ and $u \in C_c^\infty(\mathbb{R}^3)$,
the 3D Dirichlet energy splits into longitudinal ($e_X$) and transverse ($e_Y, e_Z$) parts. -/
theorem frame_kinetic_decomposition_3d {eX eY eZ : Space3}
    (horth : IsOrthonormalTriple eX eY eZ) {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    (∫ x : Space3, gradNormSq3 u x) =
      (∫ x : Space3, (fderiv ℝ u x eX) ^ 2) +
        (∫ x : Space3, ((fderiv ℝ u x eY) ^ 2 + (fderiv ℝ u x eZ) ^ 2)) := by
  have hintX : Integrable (fun p : Space3 => (fderiv ℝ u p eX) ^ 2) :=
    hu.isTestFunction3_univ.integrable_fderiv_sq eX
  have hintY : Integrable (fun p : Space3 => (fderiv ℝ u p eY) ^ 2) :=
    hu.isTestFunction3_univ.integrable_fderiv_sq eY
  have hintZ : Integrable (fun p : Space3 => (fderiv ℝ u p eZ) ^ 2) :=
    hu.isTestFunction3_univ.integrable_fderiv_sq eZ
  have hintYZ : Integrable (fun p : Space3 => (fderiv ℝ u p eY) ^ 2 + (fderiv ℝ u p eZ) ^ 2) :=
    hintY.add hintZ
  rw [← integral_add hintX hintYZ]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  dsimp only
  rw [fderiv_eq_euclidDot3_spaceGrad, fderiv_eq_euclidDot3_spaceGrad,
    fderiv_eq_euclidDot3_spaceGrad]
  have hp := horth.parseval (spaceGrad u x) (spaceGrad u x)
  unfold gradNormSq3
  nlinarith

/-- Transverse squared gradient norm $|\nabla_{\perp a} u(x)|^2 = |\nabla u(x)|^2 - (\partial_{e_a} u(x))^2$
orthogonal to coordinate axis `a : Fin 3`. -/
def transverseGradNormSq3 (a : Fin 3) (u : Space3 → ℝ) (x : Space3) : ℝ :=
  gradNormSq3 u x - (coord3 a (spaceGrad u x)) ^ 2

lemma transverseGradNormSq3_nonneg (a : Fin 3) (u : Space3 → ℝ) (x : Space3) :
    0 ≤ transverseGradNormSq3 a u x := by
  unfold transverseGradNormSq3 gradNormSq3
  fin_cases a <;>
    (simp only [coord3_zero_idx, coord3_one_idx, coord3_two_idx, euclidDot3]
     nlinarith [sq_nonneg (spaceGrad u x).1, sq_nonneg (spaceGrad u x).2.1,
       sq_nonneg (spaceGrad u x).2.2])

/-- Isotropic 3-axis transverse kinetic identity: summing the 2D transverse Dirichlet energies over
all three coordinate planes equals twice the 3D Dirichlet energy. -/
theorem three_axis_transverse_kinetic_sum {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    (∑ a : Fin 3, ∫ x : Space3, transverseGradNormSq3 a u x) =
      2 * ∫ x : Space3, gradNormSq3 u x := by
  have hint_a (a : Fin 3) : Integrable (transverseGradNormSq3 a u) := by
    unfold transverseGradNormSq3
    have hc : Integrable (fun x : Space3 => (coord3 a (spaceGrad u x)) ^ 2) := by
      simpa [coord3_spaceGrad] using hu.isTestFunction3_univ.integrable_fderiv_sq (unitAxis3 a)
    exact hu.integrable_gradNormSq3.sub hc
  rw [← integral_finsetSum Finset.univ (fun a _ => hint_a a), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  dsimp only
  rw [Fin.sum_univ_three]
  unfold transverseGradNormSq3 gradNormSq3
  have hc0 : coord3 0 (spaceGrad u x) = (spaceGrad u x).1 := rfl
  have hc1 : coord3 1 (spaceGrad u x) = (spaceGrad u x).2.1 := rfl
  have hc2 : coord3 2 (spaceGrad u x) = (spaceGrad u x).2.2 := rfl
  rw [hc0, hc1, hc2]
  simp only [euclidDot3]
  ring

/-- 1D+2D Fubini slice decomposition of the 3D partial negative trace along $x_1 \in \mathbb{R}$
and transverse planes $q \in \mathbb{R}^2$:
`finiteRankNegTrace3 V N ψ` integrates the transverse 2D negative trace minus the longitudinal
$x_1$-kinetic density over $x_1 \in \mathbb{R}$. -/
theorem slice_negTrace_decomposition_x1 {V : Space3 → ℝ} (hV : IsSmoothCompact3 V)
    {N : ℕ} {ψ : Fin N → Space3 → ℝ} (hψ : IsOrthonormalFamily3 ψ) :
    finiteRankNegTrace3 V N ψ =
      ∑ j : Fin N,
        ∫ x1 : ℝ,
          ((∫ q : Plane,
              (-((fderiv ℝ (ψ j) (x1, q) (0, 1, 0)) ^ 2 +
                 (fderiv ℝ (ψ j) (x1, q) (0, 0, 1)) ^ 2) -
               V (x1, q) * (ψ j (x1, q)) ^ 2)) -
            (∫ q : Plane, (fderiv ℝ (ψ j) (x1, q) (1, 0, 0)) ^ 2)) := by
  unfold finiteRankNegTrace3 schrodingerEnergy3
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := hψ.smoothCompact j
  have hint_long : Integrable (fun p : Space3 => (fderiv ℝ (ψ j) p (1, 0, 0)) ^ 2) :=
    hj.isTestFunction3_univ.integrable_fderiv_sq (1, 0, 0)
  have hint_tr1 : Integrable (fun p : Space3 => (fderiv ℝ (ψ j) p (0, 1, 0)) ^ 2) :=
    hj.isTestFunction3_univ.integrable_fderiv_sq (0, 1, 0)
  have hint_tr2 : Integrable (fun p : Space3 => (fderiv ℝ (ψ j) p (0, 0, 1)) ^ 2) :=
    hj.isTestFunction3_univ.integrable_fderiv_sq (0, 0, 1)
  have hint_pot : Integrable (fun p : Space3 => V p * (ψ j p) ^ 2) :=
    hj.integrable_potential_mul_sq hV.continuous
  let F_tr : Space3 → ℝ :=
    fun p => -((fderiv ℝ (ψ j) p (0, 1, 0)) ^ 2 + (fderiv ℝ (ψ j) p (0, 0, 1)) ^ 2) -
      V p * (ψ j p) ^ 2
  let F_long : Space3 → ℝ := fun p => (fderiv ℝ (ψ j) p (1, 0, 0)) ^ 2
  have hint_Ftr : Integrable F_tr := ((hint_tr1.add hint_tr2).neg).sub hint_pot
  have hrew :
      -(∫ x : Space3, (gradNormSq3 (ψ j) x + V x * (ψ j x) ^ 2)) =
        ∫ x : Space3, (F_tr x - F_long x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp [F_tr, F_long]
    unfold gradNormSq3 spaceGrad euclidDot3
    ring
  have hprod_Ftr : (∫ a : Space3, F_tr a) = ∫ x1 : ℝ, ∫ q : Plane, F_tr (x1, q) :=
    MeasureTheory.integral_prod F_tr hint_Ftr
  have hprod_long : (∫ a : Space3, F_long a) = ∫ x1 : ℝ, ∫ q : Plane, F_long (x1, q) :=
    MeasureTheory.integral_prod F_long hint_long
  rw [hrew, integral_sub hint_Ftr hint_long]
  change (∫ a : Space3, F_tr a) - (∫ a : Space3, F_long a) = _
  rw [hprod_Ftr, hprod_long,
    ← integral_sub hint_Ftr.integral_prod_left hint_long.integral_prod_left]

/-! ### Exact 3D $L^2$-Unitary Dilation and Critical $\lambda^2$-Homogeneity -/

/-- $L^2(\mathbb{R}^3)$-unitary dilation $u_\lambda(x) = \lambda^{3/2} u(\lambda x)$ on `Space3`. -/
def dilate3 (lam : ℝ) (u : Space3 → ℝ) (x : Space3) : ℝ :=
  lam ^ ((3 : ℝ) / 2) * u (smul3 lam x)

/-- 3D Lebesgue change of variables under uniform positive scaling `smul3 lam`:
$\int_{\mathbb{R}^3} g(\lambda x)\,dx = \lambda^{-3} \int_{\mathbb{R}^3} g(x)\,dx$ for $\lambda > 0$. -/
theorem integral_comp_smul3 {g : Space3 → ℝ} (_hg : Integrable g) {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : Space3, g (smul3 lam x)) = (lam ^ 3)⁻¹ * ∫ x : Space3, g x := by
  have hHaar2 : (volume : Measure Plane).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hHaar3 : (volume : Measure Space3).IsAddHaarMeasure := by
    let _ := hHaar2
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Plane)
  let _ := hHaar3
  have hsm : (fun x : Space3 => g (smul3 lam x)) = fun x : Space3 => g (lam • x) := by
    ext ⟨x1, x2, x3⟩; rfl
  have hfin : Module.finrank ℝ Space3 = 3 := by
    simp [Space3]
  rw [hsm, Measure.integral_comp_smul (volume : Measure Space3) g lam, hfin,
    abs_of_pos (inv_pos.mpr (pow_pos hlam 3)), smul_eq_mul]

lemma IsSmoothCompact3.dilate {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) {lam : ℝ} (hlam : 0 < lam) :
    IsSmoothCompact3 (dilate3 lam u) := by
  have hsm_smooth : ContDiff ℝ smoothTop3 (smul3 lam) := by
    unfold smul3
    exact (contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  refine ⟨contDiff_const.mul (hu.1.comp hsm_smooth), ?_⟩
  let σ : Space3 ≃ₜ Space3 :=
    { toFun := smul3 lam⁻¹
      invFun := smul3 lam
      left_inv := fun ⟨x, y, z⟩ => by
        unfold smul3; ext <;> dsimp <;> field_simp [hlam.ne']
      right_inv := fun ⟨x, y, z⟩ => by
        unfold smul3; ext <;> dsimp <;> field_simp [hlam.ne']
      continuous_toFun :=
        (continuous_const.mul continuous_fst).prodMk
          ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
            (continuous_const.mul (continuous_snd.comp continuous_snd)))
      continuous_invFun := hsm_smooth.continuous }
  refine HasCompactSupport.of_support_subset_isCompact (hu.2.isCompact.image σ.continuous) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hne : u (smul3 lam x) ≠ 0 := fun h0 => hx (by simp [dilate3, h0])
  exact ⟨smul3 lam x, subset_tsupport u (by simpa [Function.mem_support] using hne), σ.right_inv x⟩

/-- $L^2(\mathbb{R}^3)$-orthonormality in $C_c^\infty(\mathbb{R}^3)$ is preserved under
`dilate3 lam` for every $\lambda > 0$. -/
theorem IsOrthonormalFamily3.dilate {N : ℕ} {ψ : Fin N → Space3 → ℝ}
    (hψ : IsOrthonormalFamily3 ψ) {lam : ℝ} (hlam : 0 < lam) :
    IsOrthonormalFamily3 (fun j => dilate3 lam (ψ j)) := by
  refine ⟨fun j => (hψ.smoothCompact j).dilate hlam, fun i j => ?_⟩
  have hprod :
      (fun x : Space3 => dilate3 lam (ψ i) x * dilate3 lam (ψ j) x) =
        fun x : Space3 => lam ^ 3 * (ψ i (smul3 lam x) * ψ j (smul3 lam x)) := by
    ext x
    unfold dilate3
    have hpow : lam ^ ((3 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2) = lam ^ 3 := by
      rw [← Real.rpow_add hlam]
      have hexp : ((3 : ℝ) / 2) + ((3 : ℝ) / 2) = (3 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    calc
      (lam ^ ((3 : ℝ) / 2) * ψ i (smul3 lam x)) * (lam ^ ((3 : ℝ) / 2) * ψ j (smul3 lam x))
          = (lam ^ ((3 : ℝ) / 2) * lam ^ ((3 : ℝ) / 2)) * (ψ i (smul3 lam x) * ψ j (smul3 lam x)) := by ring
      _ = lam ^ 3 * (ψ i (smul3 lam x) * ψ j (smul3 lam x)) := by rw [hpow]
  have hint_ij : Integrable (fun x : Space3 => ψ i x * ψ j x) :=
    ((hψ.smoothCompact i).mul (hψ.smoothCompact j)).isTestFunction3_univ.integrable
  rw [hprod, integral_const_mul,
    integral_comp_smul3 (g := fun y => ψ i y * ψ j y) hint_ij hlam,
    hψ.orthonormal i j]
  have hlam3 : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam.ne'
  by_cases hij : i = j <;> simp [hij, hlam3]

/-- Exact $\lambda^2$-scaling of the 3D fermionic density functional:
$\int_{\mathbb{R}^3} \rho_{\psi_\lambda}(x)^{5/3}\,dx
= \lambda^2 \int_{\mathbb{R}^3} \rho_\psi(x)^{5/3}\,dx$. -/
theorem integral_familyDensity3_five_thirds_dilate {N : ℕ} {ψ : Fin N → Space3 → ℝ}
    (hψ : IsOrthonormalFamily3 ψ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : Space3, (familyDensity3 (fun j => dilate3 lam (ψ j)) x) ^ ((5 : ℝ) / 3)) =
      lam ^ 2 * ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
  have hdens_pt (x : Space3) :
      (familyDensity3 (fun j => dilate3 lam (ψ j)) x) ^ ((5 : ℝ) / 3) =
        lam ^ 5 * (familyDensity3 ψ (smul3 lam x)) ^ ((5 : ℝ) / 3) := by
    have hd :
        familyDensity3 (fun j => dilate3 lam (ψ j)) x =
          lam ^ 3 * familyDensity3 ψ (smul3 lam x) := by
      unfold familyDensity3 dilate3
      have hpow : (lam ^ ((3 : ℝ) / 2)) ^ 2 = lam ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
        have : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_pow, hpow]
    rw [hd, Real.mul_rpow (pow_nonneg hlam.le 3) (familyDensity3_nonneg ψ _)]
    have hlam5 : (lam ^ 3) ^ ((5 : ℝ) / 3) = lam ^ 5 := by
      rw [← Real.rpow_natCast lam 3, ← Real.rpow_mul hlam.le]
      have : ((3 : ℕ) : ℝ) * ((5 : ℝ) / 3) = (5 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hlam5]
  simp_rw [hdens_pt]
  rw [integral_const_mul,
    integral_comp_smul3 (g := fun y => (familyDensity3 ψ y) ^ ((5 : ℝ) / 3))
      (hψ.integrable_density_rpow (by norm_num)) hlam]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]

/-- Exact $\lambda^2$-scaling of the 3D fermionic kinetic energy:
$T(\psi_\lambda) = \lambda^2 T(\psi)$. -/
theorem familyKinetic3_dilate {N : ℕ} {ψ : Fin N → Space3 → ℝ}
    (hψ : IsOrthonormalFamily3 ψ) {lam : ℝ} (hlam : 0 < lam) :
    familyKinetic3 (fun j => dilate3 lam (ψ j)) = lam ^ 2 * familyKinetic3 ψ := by
  unfold familyKinetic3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let L : Space3 →L[ℝ] Space3 :=
    (lam • ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((lam • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
        (lam • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)))
  have hL_eq (x : Space3) : L x = smul3 lam x := by
    rcases x with ⟨x1, x2, x3⟩
    rfl
  have hpt (x : Space3) :
      gradNormSq3 (dilate3 lam (ψ j)) x = lam ^ 5 * gradNormSq3 (ψ j) (smul3 lam x) := by
    have hj_diff : DifferentiableAt ℝ (ψ j) (L x) :=
      ((hψ.smoothCompact j).contDiff_one.differentiable one_ne_zero) (L x)
    have hdir (v : Space3) :
        fderiv ℝ (dilate3 lam (ψ j)) x v = lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) v := by
      have hfn : dilate3 lam (ψ j) = (lam ^ ((3 : ℝ) / 2)) • ((ψ j) ∘ L) := by
        ext y; simp [dilate3, hL_eq, Pi.smul_apply, smul_eq_mul]
      rw [hfn, fderiv_const_smul (hj_diff.comp x L.differentiableAt),
        smul_apply, smul_eq_mul,
        fderiv_comp x hj_diff L.differentiableAt,
        L.fderiv, ContinuousLinearMap.comp_apply, hL_eq x, hL_eq v]
      have hsm_v : smul3 lam v = lam • v := by rcases v with ⟨v1, v2, v3⟩; rfl
      rw [hsm_v, (fderiv ℝ (ψ j) (smul3 lam x)).map_smul, smul_eq_mul]
      have hpow : lam ^ ((3 : ℝ) / 2) * lam = lam ^ ((5 : ℝ) / 2) := by
        calc
          lam ^ ((3 : ℝ) / 2) * lam = lam ^ ((3 : ℝ) / 2) * lam ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = lam ^ (((3 : ℝ) / 2) + 1) := (Real.rpow_add hlam _ _).symm
          _ = lam ^ ((5 : ℝ) / 2) := by norm_num
      calc
        lam ^ ((3 : ℝ) / 2) * (lam * fderiv ℝ (ψ j) (smul3 lam x) v)
            = (lam ^ ((3 : ℝ) / 2) * lam) * fderiv ℝ (ψ j) (smul3 lam x) v := by ring
        _ = lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) v := by rw [hpow]
    unfold gradNormSq3 spaceGrad euclidDot3
    rw [hdir (1, 0, 0), hdir (0, 1, 0), hdir (0, 0, 1)]
    have hpow5 : lam ^ ((5 : ℝ) / 2) * lam ^ ((5 : ℝ) / 2) = lam ^ 5 := by
      rw [← Real.rpow_add hlam]
      have : ((5 : ℝ) / 2) + ((5 : ℝ) / 2) = (5 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    calc
      (lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) (1, 0, 0)) *
          (lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) (1, 0, 0)) +
        (lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) (0, 1, 0)) *
          (lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) (0, 1, 0)) +
        (lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) (0, 0, 1)) *
          (lam ^ ((5 : ℝ) / 2) * fderiv ℝ (ψ j) (smul3 lam x) (0, 0, 1))
        = (lam ^ ((5 : ℝ) / 2) * lam ^ ((5 : ℝ) / 2)) *
            (fderiv ℝ (ψ j) (smul3 lam x) (1, 0, 0) * fderiv ℝ (ψ j) (smul3 lam x) (1, 0, 0) +
             fderiv ℝ (ψ j) (smul3 lam x) (0, 1, 0) * fderiv ℝ (ψ j) (smul3 lam x) (0, 1, 0) +
             fderiv ℝ (ψ j) (smul3 lam x) (0, 0, 1) * fderiv ℝ (ψ j) (smul3 lam x) (0, 0, 1)) := by ring
      _ = lam ^ 5 *
            (fderiv ℝ (ψ j) (smul3 lam x) (1, 0, 0) * fderiv ℝ (ψ j) (smul3 lam x) (1, 0, 0) +
             fderiv ℝ (ψ j) (smul3 lam x) (0, 1, 0) * fderiv ℝ (ψ j) (smul3 lam x) (0, 1, 0) +
             fderiv ℝ (ψ j) (smul3 lam x) (0, 0, 1) * fderiv ℝ (ψ j) (smul3 lam x) (0, 0, 1)) := by
            rw [hpow5]
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_comp_smul3 (hψ.smoothCompact j).integrable_gradNormSq3 hlam]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]

end

end TruthMines.LiebThirring3DEnergy
