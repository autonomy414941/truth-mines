import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TruthMines.ThreeDimDirichletEigenvalueRatios.SobolevCalculus3D

/-!
# Three-Dimensional Lieb–Thirring Energy Conjecture ($\gamma = 1$): Model, Semiclassical Constants, and Non-Vacuity

This module formalizes on `Space3 := ℝ × ℝ × ℝ` the exact functional-analytic and spectral-variational
model of the three-dimensional spinless Lieb–Thirring conjecture at exponent $\gamma = 1$:

$$\operatorname{Tr}(-\Delta + V)_- \le L_{1,3}^{\mathrm{cl}} \int_{\mathbb{R}^3} V_-(x)^{5/2} \, dx,
  \qquad L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2},$$

together with its dual fermionic kinetic-energy formulation

$$\sum_{j=1}^{N} \int_{\mathbb{R}^3} |\nabla \psi_j(x)|^2 \, dx \ge
  K_3^{\mathrm{cl}} \int_{\mathbb{R}^3} \left(\sum_{j=1}^{N} |\psi_j(x)|^2\right)^{5/3} dx,
  \qquad K_3^{\mathrm{cl}} = \frac{3}{5} (6\pi^2)^{2/3},$$

over smooth compactly supported potentials and finite $L^2(\mathbb{R}^3)$-orthonormal families
in $C_c^\infty(\mathbb{R}^3)$:

* Exact bridge via Green's first identity (`schrodingerEnergy3_eq_laplacian_inner`) proving that
  the quadratic form $\int (|\nabla u|^2 + V u^2)$ coincides with $\langle u, (-\Delta + V) u \rangle_{L^2(\mathbb{R}^3)}$
  for all $u \in C_c^\infty(\mathbb{R}^3)$, where `spatialLaplacian` agrees with Mathlib's
  `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 3)` (`spatialLaplacian_eq_mathlib_laplacian`);
* Exact derivation of $L_{1,3}^{\mathrm{cl}} = (15\pi^2)^{-1}$ from the 3D Weyl phase-space radial
  integral $\frac{4\pi}{(2\pi)^3} \int_0^1 (1 - r^2) r^2 \, dr$ (`weyl_phase_space_constant_3d`)
  and the exact Legendre transform relation linking $K_3^{\mathrm{cl}}$ and $L_{1,3}^{\mathrm{cl}}$
  (`classical_legendre_constant_eq`);
* Constructive non-vacuity (`exists_orthonormalFamily3_of_card`) exhibiting an explicit
  $L^2(\mathbb{R}^3)$-orthonormal family in $C_c^\infty(\mathbb{R}^3)$ of size $N$ for every
  $N \in \mathbb{N}$, with strictly positive $\int \rho^{5/3}$ whenever $N \ge 1$.
-/

set_option autoImplicit false

open scoped Topology BigOperators
open Filter MeasureTheory Set
open TruthMines.DirichletEigenvalueRatioBounds
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.LiebThirring3DEnergy

noncomputable section

/-- Smooth compactly supported real-valued function $u \in C_c^\infty(\mathbb{R}^3)$ on `Space3`. -/
abbrev smoothTop3 : WithTop ℕ∞ := (⊤ : ℕ∞)

def IsSmoothCompact3 (u : Space3 → ℝ) : Prop :=
  ContDiff ℝ smoothTop3 u ∧ HasCompactSupport u

/-- Negative part $t_- = \max(-t, 0)$ of a real number, so $(-V)_+ = V_-$. -/
def negPart (t : ℝ) : ℝ := max (-t) 0

@[simp]
lemma negPart_nonneg (t : ℝ) : 0 ≤ negPart t := le_max_right (-t) 0

@[simp]
lemma neg_le_negPart (t : ℝ) : -t ≤ negPart t := le_max_left (-t) 0

@[simp]
lemma negPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : negPart t = -t :=
  max_eq_left (neg_nonneg.mpr ht)

@[simp]
lemma negPart_neg_of_nonneg {w : ℝ} (hw : 0 ≤ w) : negPart (-w) = w := by
  unfold negPart
  rw [neg_neg, max_eq_left hw]

/-- Pointwise squared Euclidean gradient norm $|\nabla u(x)|^2$ on `Space3`. -/
def gradNormSq3 (u : Space3 → ℝ) (x : Space3) : ℝ :=
  euclidDot3 (spaceGrad u x) (spaceGrad u x)

lemma gradNormSq3_nonneg (u : Space3 → ℝ) (x : Space3) : 0 ≤ gradNormSq3 u x :=
  euclidDot3_self_nonneg (spaceGrad u x)

lemma IsSmoothCompact3.contDiff_one {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    ContDiff ℝ 1 u :=
  hu.1.of_le (by simp [smoothTop3])

lemma IsSmoothCompact3.contDiff_two {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    ContDiff ℝ 2 u :=
  hu.1.of_le (by simp [smoothTop3])

lemma IsSmoothCompact3.continuous {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    Continuous u :=
  hu.1.continuous

lemma IsSmoothCompact3.isTestFunction3_univ {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    IsTestFunction3 (univ : Set Space3) u :=
  ⟨hu.contDiff_one, hu.2, subset_univ _⟩

lemma IsSmoothCompact3.memH1Zero3_univ {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    MemH1Zero3 (univ : Set Space3) u (spaceGrad u) :=
  hu.isTestFunction3_univ.memH1Zero3

lemma isSmoothCompact3_zero : IsSmoothCompact3 (fun _ : Space3 => (0 : ℝ)) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

lemma IsSmoothCompact3.smul {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) (c : ℝ) :
    IsSmoothCompact3 (fun x => c * u x) :=
  ⟨contDiff_const.mul hu.1, hu.2.mul_left⟩

lemma IsSmoothCompact3.add {u w : Space3 → ℝ} (hu : IsSmoothCompact3 u) (hw : IsSmoothCompact3 w) :
    IsSmoothCompact3 (fun x => u x + w x) :=
  ⟨hu.1.add hw.1, hu.2.add hw.2⟩

lemma IsSmoothCompact3.mul {u w : Space3 → ℝ} (hu : IsSmoothCompact3 u) (hw : IsSmoothCompact3 w) :
    IsSmoothCompact3 (fun x => u x * w x) :=
  ⟨hu.1.mul hw.1, hu.2.mul_right⟩

lemma IsSmoothCompact3.sum {ι : Type*} (s : Finset ι) {f : ι → Space3 → ℝ}
    (hf : ∀ i ∈ s, IsSmoothCompact3 (f i)) :
    IsSmoothCompact3 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothCompact3_zero
  | @insert a s ha ih =>
    have ha_sm : IsSmoothCompact3 (f a) := hf a (Finset.mem_insert_self a s)
    have hs_sm : IsSmoothCompact3 (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using ha_sm.add hs_sm

lemma IsSmoothCompact3.integrable_sq {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    Integrable (fun x => (u x) ^ 2) :=
  hu.isTestFunction3_univ.integrable_sq

lemma IsSmoothCompact3.integrable_gradNormSq3 {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) :
    Integrable (gradNormSq3 u) := by
  have h1 := hu.isTestFunction3_univ.integrable_fderiv_sq (1, 0, 0)
  have h2 := hu.isTestFunction3_univ.integrable_fderiv_sq (0, 1, 0)
  have h3 := hu.isTestFunction3_univ.integrable_fderiv_sq (0, 0, 1)
  refine ((h1.add h2).add h3).congr (ae_of_all _ (fun x => ?_))
  simp [gradNormSq3, spaceGrad, euclidDot3, sq]

lemma IsSmoothCompact3.integrable_potential_mul_sq {u : Space3 → ℝ} (hu : IsSmoothCompact3 u)
    {V : Space3 → ℝ} (hV : Continuous V) :
    Integrable (fun x => V x * (u x) ^ 2) := by
  refine (hV.mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport ?_
  have hcs_sq : HasCompactSupport (fun x => (u x) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hu.2 (fun x hx => subset_tsupport u ?_)
    rw [Function.mem_support] at hx ⊢
    exact fun h0 => hx (by simp [h0])
  exact hcs_sq.mul_left

/-- Single-particle 3D Schrödinger quadratic form
$\mathcal{E}_V(u) = \int_{\mathbb{R}^3} \bigl(|\nabla u(x)|^2 + V(x) u(x)^2\bigr)\,dx$. -/
def schrodingerEnergy3 (V u : Space3 → ℝ) : ℝ :=
  ∫ x : Space3, (gradNormSq3 u x + V x * (u x) ^ 2)

/-- Exact operator-form bridge via Green's first identity: for continuous $V$ and
$u \in C_c^\infty(\mathbb{R}^3)$, the quadratic form `schrodingerEnergy3 V u` equals
$\int_{\mathbb{R}^3} \bigl((-\Delta u(x)) + V(x) u(x)\bigr) u(x)\,dx$. -/
theorem schrodingerEnergy3_eq_laplacian_inner {V u : Space3 → ℝ}
    (hV : Continuous V) (hu : IsSmoothCompact3 u) :
    schrodingerEnergy3 V u =
      ∫ x : Space3, ((-spatialLaplacian u x) + V x * u x) * u x := by
  unfold schrodingerEnergy3
  rw [integral_add hu.integrable_gradNormSq3 (hu.integrable_potential_mul_sq hV)]
  have hgreen := greens_first_identity_testFunction3 hu.contDiff_two hu.isTestFunction3_univ
  change (∫ x : Space3, euclidDot3 (spaceGrad u x) (spaceGrad u x)) +
      (∫ x : Space3, V x * (u x) ^ 2) = _
  rw [hgreen]
  have hlap_cont : Continuous (fun x => (-spatialLaplacian u x) * u x) := by
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ u) := by
      have h2 : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
      exact hu.contDiff_two.fderiv_right (m := 1) (by simp [h2])
    have hc_dir (v : Space3) : Continuous (fun x => fderiv ℝ (fun q => fderiv ℝ u q v) x v) :=
      ((((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd_c1).continuous_fderiv
        one_ne_zero).clm_apply continuous_const)
    have hlap_c : Continuous (spatialLaplacian u) :=
      ((hc_dir (1, 0, 0)).add (hc_dir (0, 1, 0))).add (hc_dir (0, 0, 1))
    exact hlap_c.neg.mul hu.continuous
  have hlap_int : Integrable (fun x => (-spatialLaplacian u x) * u x) :=
    hlap_cont.integrable_of_hasCompactSupport hu.2.mul_left
  rw [← integral_add hlap_int (hu.integrable_potential_mul_sq hV)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  ring

/-- A finite $L^2(\mathbb{R}^3)$-orthonormal family $(\psi_1, \dots, \psi_N)$ in
$C_c^\infty(\mathbb{R}^3)$. -/
structure IsOrthonormalFamily3 {N : ℕ} (ψ : Fin N → Space3 → ℝ) : Prop where
  smoothCompact : ∀ j : Fin N, IsSmoothCompact3 (ψ j)
  orthonormal : ∀ i j : Fin N, (∫ x : Space3, ψ i x * ψ j x) = if i = j then 1 else 0

/-- Variational partial negative trace $\sum_{j=1}^{N} -\langle \psi_j, (-\Delta + V)\psi_j \rangle$
associated with an $N$-state family $\psi$. -/
def finiteRankNegTrace3 (V : Space3 → ℝ) (N : ℕ) (ψ : Fin N → Space3 → ℝ) : ℝ :=
  ∑ j : Fin N, (-schrodingerEnergy3 V (ψ j))

/-- Total fermionic kinetic energy $T(\psi) = \sum_{j=1}^{N} \int_{\mathbb{R}^3} |\nabla \psi_j(x)|^2\,dx$. -/
def familyKinetic3 {N : ℕ} (ψ : Fin N → Space3 → ℝ) : ℝ :=
  ∑ j : Fin N, ∫ x : Space3, gradNormSq3 (ψ j) x

/-- One-body fermionic particle density $\rho_\psi(x) = \sum_{j=1}^{N} |\psi_j(x)|^2$. -/
def familyDensity3 {N : ℕ} (ψ : Fin N → Space3 → ℝ) (x : Space3) : ℝ :=
  ∑ j : Fin N, (ψ j x) ^ 2

lemma familyKinetic3_nonneg {N : ℕ} (ψ : Fin N → Space3 → ℝ) : 0 ≤ familyKinetic3 ψ :=
  Finset.sum_nonneg (fun j _ => integral_nonneg (fun x => gradNormSq3_nonneg (ψ j) x))

lemma familyDensity3_nonneg {N : ℕ} (ψ : Fin N → Space3 → ℝ) (x : Space3) :
    0 ≤ familyDensity3 ψ x :=
  Finset.sum_nonneg (fun j _ => sq_nonneg (ψ j x))

lemma IsOrthonormalFamily3.smoothCompact_density {N : ℕ} {ψ : Fin N → Space3 → ℝ}
    (hψ : IsOrthonormalFamily3 ψ) :
    IsSmoothCompact3 (familyDensity3 ψ) := by
  unfold familyDensity3
  refine IsSmoothCompact3.sum Finset.univ (fun j _ => ?_)
  simpa [sq] using (hψ.smoothCompact j).mul (hψ.smoothCompact j)

lemma IsOrthonormalFamily3.integral_density {N : ℕ} {ψ : Fin N → Space3 → ℝ}
    (hψ : IsOrthonormalFamily3 ψ) :
    (∫ x : Space3, familyDensity3 ψ x) = (N : ℝ) := by
  unfold familyDensity3
  rw [integral_finsetSum Finset.univ (fun j _ => (hψ.smoothCompact j).integrable_sq)]
  have hdiag (j : Fin N) : (∫ x : Space3, (ψ j x) ^ 2) = 1 := by
    simpa [sq] using hψ.orthonormal j j
  simp [hdiag]

lemma IsOrthonormalFamily3.integrable_density_rpow {N : ℕ} {ψ : Fin N → Space3 → ℝ}
    (hψ : IsOrthonormalFamily3 ψ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : Space3 => (familyDensity3 ψ x) ^ p) := by
  have hd := hψ.smoothCompact_density
  have hcont : Continuous (fun x : Space3 => (familyDensity3 ψ x) ^ p) :=
    hd.continuous.rpow_const (fun _ => Or.inr hp.le)
  have hcs : HasCompactSupport (fun x : Space3 => (familyDensity3 ψ x) ^ p) := by
    refine HasCompactSupport.of_support_subset_isCompact hd.2 (fun x hx => subset_tsupport _ ?_)
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by rw [h0, Real.zero_rpow hp.ne'])
  exact hcont.integrable_of_hasCompactSupport hcs

lemma IsSmoothCompact3.integrable_negPart_rpow {V : Space3 → ℝ} (hV : IsSmoothCompact3 V)
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : Space3 => (negPart (V x)) ^ p) := by
  have hcont_np : Continuous (fun x : Space3 => negPart (V x)) :=
    hV.continuous.neg.max continuous_const
  have hcont : Continuous (fun x : Space3 => (negPart (V x)) ^ p) :=
    hcont_np.rpow_const (fun _ => Or.inr hp.le)
  have hcs : HasCompactSupport (fun x : Space3 => (negPart (V x)) ^ p) := by
    refine HasCompactSupport.of_support_subset_isCompact hV.2 (fun x hx => subset_tsupport _ ?_)
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [negPart, h0, Real.zero_rpow hp.ne']
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Decomposition of the partial negative trace into potential energy minus kinetic energy:
$\sum_{j=1}^N -\mathcal{E}_V(\psi_j) = \int_{\mathbb{R}^3} (-V(x)) \rho_\psi(x)\,dx - T(\psi)$. -/
theorem finiteRankNegTrace3_eq_potential_sub_kinetic {V : Space3 → ℝ} (hV : Continuous V)
    {N : ℕ} {ψ : Fin N → Space3 → ℝ} (hψ : IsOrthonormalFamily3 ψ) :
    finiteRankNegTrace3 V N ψ =
      (∫ x : Space3, (-V x) * familyDensity3 ψ x) - familyKinetic3 ψ := by
  unfold finiteRankNegTrace3 familyKinetic3 familyDensity3 schrodingerEnergy3
  have hsplit (j : Fin N) :
      -(∫ x : Space3, (gradNormSq3 (ψ j) x + V x * (ψ j x) ^ 2)) =
        (∫ x : Space3, (-V x) * (ψ j x) ^ 2) - (∫ x : Space3, gradNormSq3 (ψ j) x) := by
    rw [integral_add (hψ.smoothCompact j).integrable_gradNormSq3
      ((hψ.smoothCompact j).integrable_potential_mul_sq hV)]
    have hneg :
        ∫ x : Space3, (-V x) * (ψ j x) ^ 2 = -(∫ x : Space3, V x * (ψ j x) ^ 2) := by
      simpa [neg_mul] using integral_neg (fun x : Space3 => V x * (ψ j x) ^ 2)
    linarith
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  congr 1
  have hint (j : Fin N) : Integrable (fun x : Space3 => (-V x) * (ψ j x) ^ 2) := by
    simpa [neg_mul] using ((hψ.smoothCompact j).integrable_potential_mul_sq hV).neg
  rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  dsimp only
  rw [Finset.mul_sum]

/-- The 3D Lieb–Thirring spectral inequality with constant $L$:
for all $V \in C_c^\infty(\mathbb{R}^3)$ and all finite $L^2(\mathbb{R}^3)$-orthonormal families
$(\psi_1, \dots, \psi_N)$ in $C_c^\infty(\mathbb{R}^3)$,
$\sum_{j=1}^N -\langle \psi_j, (-\Delta + V)\psi_j \rangle \le L \int_{\mathbb{R}^3} V_-(x)^{5/2}\,dx$. -/
def LiebThirringSpectralBound3 (L : ℝ) : Prop :=
  ∀ V : Space3 → ℝ, IsSmoothCompact3 V →
    ∀ (N : ℕ) (ψ : Fin N → Space3 → ℝ), IsOrthonormalFamily3 ψ →
      finiteRankNegTrace3 V N ψ ≤ L * ∫ x : Space3, (negPart (V x)) ^ ((5 : ℝ) / 2)

/-- The 3D fermionic kinetic-energy inequality with constant $K$:
for all finite $L^2(\mathbb{R}^3)$-orthonormal families $(\psi_1, \dots, \psi_N)$ in
$C_c^\infty(\mathbb{R}^3)$,
$K \int_{\mathbb{R}^3} \rho_\psi(x)^{5/3}\,dx \le \sum_{j=1}^N \int_{\mathbb{R}^3} |\nabla \psi_j(x)|^2\,dx$. -/
def LiebThirringKineticBound3 (K : ℝ) : Prop :=
  ∀ (N : ℕ) (ψ : Fin N → Space3 → ℝ), IsOrthonormalFamily3 ψ →
    K * (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) ≤ familyKinetic3 ψ

/-- Semiclassical 3D Lieb–Thirring spectral constant $L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2}$. -/
def liebThirringClassicalL3 : ℝ :=
  1 / (15 * Real.pi ^ 2)

/-- Semiclassical 3D fermionic kinetic constant $K_3^{\mathrm{cl}} = \frac{3}{5} (6\pi^2)^{2/3}$. -/
def liebThirringClassicalK3 : ℝ :=
  (3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)

/-- The three-dimensional spinless Lieb–Thirring conjecture ($\gamma = 1$, Lieb & Thirring 1976):
$\operatorname{Tr}(-\Delta + V)_- \le (15\pi^2)^{-1} \int_{\mathbb{R}^3} V_-(x)^{5/2}\,dx$
for all $V \in C_c^\infty(\mathbb{R}^3)$. -/
def LiebThirringConjecture3D : Prop :=
  LiebThirringSpectralBound3 liebThirringClassicalL3

lemma liebThirringClassicalL3_pos : 0 < liebThirringClassicalL3 := by
  unfold liebThirringClassicalL3
  positivity

lemma liebThirringClassicalK3_pos : 0 < liebThirringClassicalK3 := by
  unfold liebThirringClassicalK3
  have h6pi : 0 < 6 * Real.pi ^ 2 := by positivity
  positivity

/-- Exact derivation of $L_{1,3}^{\mathrm{cl}} = (15\pi^2)^{-1}$ from the 3D Weyl phase-space
radial integral $(2\pi)^{-3} \int_{|\xi| \le 1} (1 - |\xi|^2)\,d\xi
= \frac{4\pi}{(2\pi)^3} \int_0^1 (1 - r^2) r^2\,dr$. -/
theorem weyl_phase_space_constant_3d :
    (4 * Real.pi / (2 * Real.pi) ^ 3) * (∫ r in (0 : ℝ)..1, (1 - r ^ 2) * r ^ 2) =
      liebThirringClassicalL3 := by
  have hint : (∫ r in (0 : ℝ)..1, (1 - r ^ 2) * r ^ 2) = (2 : ℝ) / 15 := by
    have hpoly : (fun r : ℝ => (1 - r ^ 2) * r ^ 2) = fun r : ℝ => r ^ 2 - r ^ 4 := by
      ext r; ring
    rw [hpoly, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; continuity)
      (by apply Continuous.intervalIntegrable; continuity)]
    rw [integral_pow, integral_pow]
    norm_num
  rw [hint]
  unfold liebThirringClassicalL3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Exact Legendre-transform relation linking the semiclassical kinetic constant
$K_3^{\mathrm{cl}} = \frac{3}{5}(6\pi^2)^{2/3}$ and the semiclassical spectral constant
$L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2}$. -/
theorem classical_legendre_constant_eq :
    ((2 : ℝ) / 5) * (3 / (5 * liebThirringClassicalK3)) ^ ((3 : ℝ) / 2) =
      liebThirringClassicalL3 := by
  unfold liebThirringClassicalK3 liebThirringClassicalL3
  have h6pi_pos : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
  have hpow_pos : (0 : ℝ) < (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos h6pi_pos _
  have hfrac :
      3 / (5 * ((3 / 5) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3))) =
        ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3))⁻¹ := by
    field_simp [hpow_pos.ne']
  rw [hfrac, Real.inv_rpow hpow_pos.le, ← Real.rpow_mul h6pi_pos.le]
  have hexp : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Constructive Non-Vacuity: Explicit $C_c^\infty(\mathbb{R}^3)$ Orthonormal Families of Arbitrary Size $N$ -/

/-- Translation of a smooth compactly supported function on `Space3` remains in
$C_c^\infty(\mathbb{R}^3)$. -/
lemma IsSmoothCompact3.translate {u : Space3 → ℝ} (hu : IsSmoothCompact3 u) (c : Space3) :
    IsSmoothCompact3 (fun x => u (sub3 x c)) := by
  have hsub_smooth : ContDiff ℝ smoothTop3 (fun x : Space3 => sub3 x c) := by
    unfold sub3
    exact (contDiff_fst.sub contDiff_const).prodMk
      (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_snd).sub contDiff_const))
  refine ⟨hu.1.comp hsub_smooth, ?_⟩
  let τ : Space3 ≃ₜ Space3 :=
    { toFun := fun y => add3 y c
      invFun := fun x => sub3 x c
      left_inv := fun ⟨x, y, z⟩ => by simp [add3, sub3]
      right_inv := fun ⟨x, y, z⟩ => by simp [add3, sub3]
      continuous_toFun := by
        unfold add3
        exact (continuous_fst.add continuous_const).prodMk
          (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
            ((continuous_snd.comp continuous_snd).add continuous_const))
      continuous_invFun := hsub_smooth.continuous }
  refine HasCompactSupport.of_support_subset_isCompact (hu.2.isCompact.image τ.continuous) ?_
  intro x hx
  rw [Function.mem_support] at hx
  refine ⟨sub3 x c, subset_tsupport u (by simpa [Function.mem_support] using hx), ?_⟩
  exact τ.right_inv x

/-- Explicit normalized $C_c^\infty(\mathbb{R}^3)$ bump function supported in the Euclidean open
unit ball $\{x \in \mathbb{R}^3 : |x| < 1\}$ with unit $L^2(\mathbb{R}^3)$ norm. -/
theorem exists_normalized_smoothCompact3_unitBall :
    ∃ φ : Space3 → ℝ,
      IsSmoothCompact3 φ ∧
      (∀ x : Space3, 0 ≤ φ x) ∧
      (∀ x : Space3, 1 ≤ euclidDot3 x x → φ x = 0) ∧
      (∫ x : Space3, (φ x) ^ 2) = 1 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let bump : ContDiffBump (0 : E) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let φ0 : Space3 → ℝ := fun x => bump (space3EuclideanEquiv x)
  have hφ0_smooth : ContDiff ℝ smoothTop3 φ0 :=
    (bump.contDiff (n := (⊤ : ℕ∞))).comp space3EuclideanEquiv.contDiff
  have hnorm_sq (x : Space3) : ‖space3EuclideanEquiv x‖ ^ 2 = euclidDot3 x x := by
    rw [EuclideanSpace.norm_eq]
    have hnn : 0 ≤ ∑ i : Fin 3, ‖space3EuclideanEquiv x i‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [Real.sq_sqrt hnn, Fin.sum_univ_three]
    rcases x with ⟨x1, x2, x3⟩
    simp [space3EuclideanEquiv, euclidDot3, Real.norm_eq_abs, sq_abs]
    ring
  have hφ0_zero_out (x : Space3) (hx : 1 ≤ euclidDot3 x x) : φ0 x = 0 := by
    have hnorm : 1 ≤ ‖space3EuclideanEquiv x - (0 : E)‖ := by
      rw [sub_zero]
      by_contra hlt
      push Not at hlt
      have hsq : ‖space3EuclideanEquiv x‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (space3EuclideanEquiv x)]
      rw [hnorm_sq] at hsq
      linarith
    exact bump.zero_of_le_dist hnorm
  have hφ0_cs : HasCompactSupport φ0 := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (zero3 : Space3) 1) (fun x hx => ?_)
    rw [Function.mem_support] at hx
    have hlt : euclidDot3 x x < 1 := by
      by_contra hge
      exact hx (hφ0_zero_out x (le_of_not_gt hge))
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_zero_right, Real.norm_eq_abs]
    have hx1 : |x.1| ≤ 1 := by
      have : x.1 ^ 2 < 1 := by unfold euclidDot3 at hlt; nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hx2 : |x.2.1| ≤ 1 := by
      have : x.2.1 ^ 2 < 1 := by unfold euclidDot3 at hlt; nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hx3 : |x.2.2| ≤ 1 := by
      have : x.2.2 ^ 2 < 1 := by unfold euclidDot3 at hlt; nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    exact max_le hx1 (max_le hx2 hx3)
  have hφ0_sc : IsSmoothCompact3 φ0 := ⟨hφ0_smooth, hφ0_cs⟩
  have hφ0_nn (x : Space3) : 0 ≤ φ0 x := bump.nonneg
  let box : Set Space3 :=
    Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4))
  have hbox_open : IsOpen box :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hbox_ne : box.Nonempty := ⟨zero3, by simp [box, zero3]; norm_num⟩
  have hbox_bdd : Bornology.IsBounded box :=
    (Metric.isBounded_Ioo _ _).prod ((Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _))
  have hφ0_one_box (x : Space3) (hx : x ∈ box) : φ0 x = 1 := by
    rcases x with ⟨x1, x2, x3⟩
    simp only [box, mem_prod, mem_Ioo] at hx
    rcases hx with ⟨⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, ⟨hx3a, hx3b⟩⟩
    have hdot : euclidDot3 (x1, x2, x3) (x1, x2, x3) ≤ (1 / 2 : ℝ) ^ 2 := by
      unfold euclidDot3
      have h1 : x1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have h2 : x2 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have h3 : x3 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      linarith
    have hnorm : ‖space3EuclideanEquiv (x1, x2, x3)‖ ≤ 1 / 2 := by
      rw [← hnorm_sq] at hdot
      nlinarith [norm_nonneg (space3EuclideanEquiv (x1, x2, x3))]
    have hmem_ball : space3EuclideanEquiv (x1, x2, x3) ∈ Metric.closedBall (0 : E) bump.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm
    exact bump.one_of_mem_closedBall hmem_ball
  have hint_pos : 0 < ∫ x : Space3, (φ0 x) ^ 2 := by
    have hsub_int : (∫ x in box, (1 : ℝ)) ≤ ∫ x : Space3, (φ0 x) ^ 2 := by
      have hconst_int : IntegrableOn (fun _ : Space3 => (1 : ℝ)) box volume :=
        integrableOn_const hbox_bdd.measure_lt_top.ne
      have h1 : (∫ x in box, (1 : ℝ)) ≤ ∫ x in box, (φ0 x) ^ 2 := by
        refine setIntegral_mono_on hconst_int hφ0_sc.integrable_sq.integrableOn
          hbox_open.measurableSet (fun x hx => ?_)
        rw [hφ0_one_box x hx]
        norm_num
      exact h1.trans (setIntegral_le_integral hφ0_sc.integrable_sq (ae_of_all _ (fun x => sq_nonneg _)))
    have hmeas_pos : 0 < (volume box).toReal :=
      ENNReal.toReal_pos (hbox_open.measure_ne_zero volume hbox_ne) hbox_bdd.measure_lt_top.ne
    have hconst : (∫ x in box, (1 : ℝ)) = (volume box).toReal := by
      simp [Measure.real]
    linarith
  set s : ℝ := Real.sqrt (∫ x : Space3, (φ0 x) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hint_pos
  have hs_sq : s ^ 2 = ∫ x : Space3, (φ0 x) ^ 2 := Real.sq_sqrt hint_pos.le
  refine ⟨fun x => (1 / s) * φ0 x, hφ0_sc.smul (1 / s),
    fun x => mul_nonneg (by positivity) (hφ0_nn x),
    fun x hx => by simp [hφ0_zero_out x hx], ?_⟩
  have hsq : (fun x : Space3 => ((1 / s) * φ0 x) ^ 2) = fun x => (1 / s ^ 2) * (φ0 x) ^ 2 := by
    ext x; ring
  rw [hsq, integral_const_mul, ← hs_sq]
  field_simp [hs_pos.ne']

/-- First-coordinate shift invariance of Lebesgue integrals on `Space3 = ℝ × Plane`. -/
lemma integral_shift_x1_eq_self {g : Space3 → ℝ} (hg : Integrable g) (a : ℝ) :
    (∫ x : Space3, g (x.1 - a, x.2)) = ∫ x : Space3, g x := by
  have hga : Integrable (fun x : Space3 => g (x.1 - a, x.2)) := by
    let e : ℝ × Plane ≃ᵐ ℝ × Plane :=
      (MeasurableEquiv.subRight a).prodCongr (MeasurableEquiv.refl Plane)
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_sub_right volume a).prod (MeasurePreserving.id volume)
    exact hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hg
  change (∫ p : ℝ × Plane, g (p.1 - a, p.2) ∂(volume.prod volume)) =
    ∫ p : ℝ × Plane, g p ∂(volume.prod volume)
  rw [MeasureTheory.integral_prod_symm _ hga, MeasureTheory.integral_prod_symm _ hg]
  refine integral_congr_ae (ae_of_all _ (fun q => ?_))
  simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun t : ℝ => g (t, q)) (-a)

/-- Constructive non-vacuity for every particle count $N \in \mathbb{N}$: there exists an
$L^2(\mathbb{R}^3)$-orthonormal family $\psi : \operatorname{Fin} N \to \mathbb{R}^3 \to \mathbb{R}$
in $C_c^\infty(\mathbb{R}^3)$, with strictly positive $\int_{\mathbb{R}^3} \rho_\psi^{5/3}$
whenever $N > 0$. -/
theorem exists_orthonormalFamily3_of_card (N : ℕ) :
    ∃ ψ : Fin N → Space3 → ℝ,
      IsOrthonormalFamily3 ψ ∧
      (0 < N → 0 < ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) := by
  obtain ⟨φ, hφ_sc, _, hφ_supp, hφ_norm⟩ := exists_normalized_smoothCompact3_unitBall
  let center (j : Fin N) : Space3 := (3 * (j.val : ℝ), 0, 0)
  let ψ (j : Fin N) (x : Space3) : ℝ := φ (sub3 x (center j))
  have hψ_sc (j : Fin N) : IsSmoothCompact3 (ψ j) := hφ_sc.translate (center j)
  have hψ_orth (i j : Fin N) :
      (∫ x : Space3, ψ i x * ψ j x) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsub_eq :
          (fun x : Space3 => (φ (sub3 x (center i))) ^ 2) =
            fun x : Space3 => (φ (x.1 - 3 * (i.val : ℝ), x.2)) ^ 2 := by
        ext ⟨x1, x2, x3⟩
        simp [sub3, center]
      have htrans :
          (∫ x : Space3, (φ (sub3 x (center i))) ^ 2) = ∫ x : Space3, (φ x) ^ 2 := by
        rw [hsub_eq]
        exact integral_shift_x1_eq_self hφ_sc.integrable_sq (3 * (i.val : ℝ))
      simpa [ψ, sq] using htrans.trans hφ_norm
    · simp only [hij, ↓reduceIte]
      have hdisj (x : Space3) : ψ i x * ψ j x = 0 := by
        by_cases hxi : 1 ≤ euclidDot3 (sub3 x (center i)) (sub3 x (center i))
        · simp [ψ, hφ_supp _ hxi]
        · push Not at hxi
          have hxj : 1 ≤ euclidDot3 (sub3 x (center j)) (sub3 x (center j)) := by
            have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have hdist : (3 : ℝ) ≤ |3 * (i.val : ℝ) - 3 * (j.val : ℝ)| := by
              rcases lt_or_gt_of_ne hij_val with hlt | hgt
              · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
                rw [abs_of_nonpos (by linarith)]
                linarith
              · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
                rw [abs_of_nonneg (by linarith)]
                linarith
            have hx1_i : |x.1 - 3 * (i.val : ℝ)| < 1 := by
              have hsq : (x.1 - 3 * (i.val : ℝ)) ^ 2 < 1 := by
                unfold euclidDot3 sub3 center at hxi
                nlinarith [sq_nonneg (x.2.1 - 0), sq_nonneg (x.2.2 - 0)]
              exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
            have hx1_j : 2 < |x.1 - 3 * (j.val : ℝ)| := by
              have htri := abs_sub_le (3 * (i.val : ℝ)) x.1 (3 * (j.val : ℝ))
              rw [abs_sub_comm (3 * (i.val : ℝ)) x.1] at htri
              linarith
            have hsq_j : 4 < (x.1 - 3 * (j.val : ℝ)) ^ 2 := by
              have h2 := sq_lt_sq.mpr (show |(2 : ℝ)| < |x.1 - 3 * (j.val : ℝ)| by simpa using hx1_j)
              nlinarith
            unfold euclidDot3 sub3 center
            nlinarith [sq_nonneg (x.2.1 - 0), sq_nonneg (x.2.2 - 0)]
          simp [ψ, hφ_supp _ hxj]
      simp [hdisj]
  have horth_fam : IsOrthonormalFamily3 ψ := ⟨hψ_sc, hψ_orth⟩
  refine ⟨ψ, horth_fam, fun hN => ?_⟩
  let j0 : Fin N := ⟨0, hN⟩
  by_contra hle
  push Not at hle
  have hnn : ∀ x : Space3, 0 ≤ (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) :=
    fun x => Real.rpow_nonneg (familyDensity3_nonneg ψ x) _
  have hzero_int : (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) = 0 :=
    le_antisymm hle (integral_nonneg hnn)
  have hae_zero :
      ∀ᵐ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn)
      (horth_fam.integrable_density_rpow (by norm_num))).mp hzero_int
  have hae_j0 : ∀ᵐ x : Space3, (ψ j0 x) ^ 2 = 0 := by
    filter_upwards [hae_zero] with x hx
    have hd0 : familyDensity3 ψ x = 0 := by
      by_contra hne
      have hd_pos : 0 < familyDensity3 ψ x :=
        lt_of_le_of_ne (familyDensity3_nonneg ψ x) (Ne.symm hne)
      exact absurd hx (Real.rpow_pos_of_pos hd_pos _).ne'
    have hle_d : (ψ j0 x) ^ 2 ≤ familyDensity3 ψ x :=
      Finset.single_le_sum (fun k _ => sq_nonneg (ψ k x)) (Finset.mem_univ j0)
    exact le_antisymm (hle_d.trans_eq hd0) (sq_nonneg _)
  have hint_j0 : (∫ x : Space3, (ψ j0 x) ^ 2) = 0 :=
    integral_eq_zero_of_ae hae_j0
  have hone_j0 : (∫ x : Space3, (ψ j0 x) ^ 2) = 1 := by
    simpa [sq] using hψ_orth j0 j0
  linarith

end

end TruthMines.LiebThirring3DEnergy
