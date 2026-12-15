import TruthMines.LiebThirring3DEnergy.DimensionalLifting

/-!
# Three-Dimensional Lieb–Thirring Energy Conjecture ($\gamma = 1$): Master Reductions and Cluster Additivity

This top-level module consolidates the formal reductions for the open three-dimensional
Lieb–Thirring conjecture at $\gamma = 1$ (`LiebThirringConjecture3D`):

$$\operatorname{Tr}(-\Delta + V)_- \stackrel{?}{\le} L_{1,3}^{\mathrm{cl}} \int_{\mathbb{R}^3} V_-(x)^{5/2}\,dx,
  \qquad L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2},$$

and establishes two additional structural pillars:

1. **Scale-Normalized Unit-Density Characterization (`ScaleNormalizedKineticBound3`)**:
   Using the exact critical $\lambda^2$-homogeneity of $T(\psi_\lambda)$ and
   $\int_{\mathbb{R}^3} \rho_{\psi_\lambda}^{5/3}$ under $L^2(\mathbb{R}^3)$-unitary dilation
   (`DimensionalLifting.lean`), `LiebThirringKineticBound3 K` is equivalent to the unit-normalized
   minimization problem $\inf \{T(\psi) : \int \rho_\psi^{5/3} = 1\} \ge K$.
   Together with `Duality.lean` and `GramSubspace.lean`, `liebThirringConjecture3D_equivalences`
   packages the four-way equivalence between the spectral, fermionic kinetic, square-root-free
   Gram-subspace, and scale-normalized formulations.

2. **Disjoint-Cluster Concatenation and Exact Additivity**:
   For any two smooth compactly supported orthonormal families $\psi_1$ ($N_1$ states) and
   $\psi_2$ ($N_2$ states) with pointwise disjoint supports, their block concatenation
   `Fin.addCases ψ₁ ψ₂` is an $L^2(\mathbb{R}^3)$-orthonormal family of $N_1 + N_2$ states whose
   kinetic energy and $\int \rho^{5/3}$ add identically. This formalizes the separated multi-well
   baseline underlying the Frank–Gontier–Lewin rank-doubling inequality $L_{1,3}^{(2N)} \ge L_{1,3}^{(N)}$.
-/

set_option autoImplicit false

open scoped Topology BigOperators
open Filter MeasureTheory Set
open TruthMines.DirichletEigenvalueRatioBounds
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.LiebThirring3DEnergy

noncomputable section

/-! ### Positivity of $\int \rho_\psi^{5/3}$ for Nonempty Orthonormal Families and Scale Normalization -/

/-- For every nonempty $L^2(\mathbb{R}^3)$-orthonormal family ($N > 0$), the $L^{5/3}$ density
functional $\int_{\mathbb{R}^3} \rho_\psi(x)^{5/3}\,dx$ is strictly positive. -/
theorem integral_familyDensity3_five_thirds_pos {N : ℕ} (hN : 0 < N)
    {ψ : Fin N → Space3 → ℝ} (hψ : IsOrthonormalFamily3 ψ) :
    0 < ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) := by
  have hnn : ∀ x : Space3, 0 ≤ (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) :=
    fun x => Real.rpow_nonneg (familyDensity3_nonneg ψ x) _
  have hint : Integrable (fun x : Space3 => (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) :=
    hψ.integrable_density_rpow (by norm_num)
  have hge : 0 ≤ ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) :=
    integral_nonneg hnn
  refine lt_of_le_of_ne hge (fun hzero => ?_)
  have hae_zero :
      (fun x : Space3 => (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hint).mp hzero.symm
  have hae_dens : familyDensity3 ψ =ᵐ[volume] fun _ : Space3 => (0 : ℝ) := by
    filter_upwards [hae_zero] with x hx
    change (familyDensity3 ψ x) ^ ((5 : ℝ) / 3) = 0 at hx
    by_contra hne
    have hpos : 0 < familyDensity3 ψ x :=
      lt_of_le_of_ne (familyDensity3_nonneg ψ x) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos ((5 : ℝ) / 3)).ne' hx
  have hint_dens : (∫ x : Space3, familyDensity3 ψ x) = (N : ℝ) := hψ.integral_density
  have hint_zero : (∫ x : Space3, familyDensity3 ψ x) = 0 := by
    rw [integral_congr_ae hae_dens, integral_zero]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith

/-- Scale-normalized 3D fermionic kinetic-energy bound on the unit-$L^{5/3}$-density manifold
$\{\psi : \int_{\mathbb{R}^3} \rho_\psi(x)^{5/3}\,dx = 1\}$. -/
def ScaleNormalizedKineticBound3 (K : ℝ) : Prop :=
  ∀ (N : ℕ) (ψ : Fin N → Space3 → ℝ),
    IsOrthonormalFamily3 ψ →
      (∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)) = 1 →
      K ≤ familyKinetic3 ψ

/-- Critical $\lambda^2$-dilation reduces `LiebThirringKineticBound3 K` without loss of generality
to unit-density-integral families `ScaleNormalizedKineticBound3 K`. -/
theorem kineticBound3_iff_scaleNormalizedKineticBound3 (K : ℝ) :
    LiebThirringKineticBound3 K ↔ ScaleNormalizedKineticBound3 K := by
  constructor
  · intro hK N ψ hψ hunit
    have h := hK N ψ hψ
    rw [hunit, mul_one] at h
    exact h
  · intro hNorm N ψ hψ
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hdens0 : ∀ x : Space3, familyDensity3 ψ x = 0 := fun x => by
        simp [familyDensity3]
      have hkin0 : familyKinetic3 ψ = 0 := by
        simp [familyKinetic3]
      simp [hdens0, hkin0]
    · set I := ∫ x : Space3, (familyDensity3 ψ x) ^ ((5 : ℝ) / 3)
      have hI : 0 < I := integral_familyDensity3_five_thirds_pos hN hψ
      let lam : ℝ := I ^ (-(1 : ℝ) / 2)
      have hlam : 0 < lam := Real.rpow_pos_of_pos hI _
      have hlam_sq : lam ^ 2 * I = 1 := by
        dsimp [lam]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI.le]
        have hexp : (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hI.ne']
      have hψ_sc : IsOrthonormalFamily3 (fun j => dilate3 lam (ψ j)) :=
        hψ.dilate hlam
      have hunit :
          (∫ x : Space3, (familyDensity3 (fun j => dilate3 lam (ψ j)) x) ^ ((5 : ℝ) / 3)) = 1 := by
        rw [integral_familyDensity3_five_thirds_dilate hψ hlam]
        exact hlam_sq
      have hbound := hNorm N (fun j => dilate3 lam (ψ j)) hψ_sc hunit
      rw [familyKinetic3_dilate hψ hlam] at hbound
      have hlam2_pos : 0 < lam ^ 2 := pow_pos hlam 2
      have hI_eq : I = (lam ^ 2)⁻¹ := by
        field_simp [hlam2_pos.ne']
        linarith
      rw [hI_eq]
      calc
        K * (lam ^ 2)⁻¹ ≤ (lam ^ 2 * familyKinetic3 ψ) * (lam ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hlam2_pos.le)
        _ = familyKinetic3 ψ := by field_simp [hlam2_pos.ne']

/-- Master four-way equivalence of the open three-dimensional Lieb–Thirring energy conjecture
($\gamma = 1, d = 3$):
1. Spectral negative-trace bound (`LiebThirringConjecture3D`),
2. Fermionic kinetic-energy bound (`LiebThirringKineticBound3 liebThirringClassicalK3`),
3. Square-root-free Gram-subspace bound (`GramSubspaceBound3 liebThirringClassicalK3`),
4. Unit-density scale-normalized bound (`ScaleNormalizedKineticBound3 liebThirringClassicalK3`). -/
theorem liebThirringConjecture3D_equivalences :
    (LiebThirringConjecture3D ↔ LiebThirringKineticBound3 liebThirringClassicalK3) ∧
    (LiebThirringConjecture3D ↔ GramSubspaceBound3 liebThirringClassicalK3) ∧
    (LiebThirringConjecture3D ↔ ScaleNormalizedKineticBound3 liebThirringClassicalK3) :=
  ⟨liebThirringConjecture3D_iff_kineticBound3,
   liebThirringConjecture3D_iff_gramSubspaceBound3,
   liebThirringConjecture3D_iff_kineticBound3.trans
     (kineticBound3_iff_scaleNormalizedKineticBound3 liebThirringClassicalK3)⟩

/-! ### Disjoint-Support Cluster Concatenation and Exact Functional Additivity -/

/-- Block concatenation of two smooth compactly supported $L^2(\mathbb{R}^3)$-orthonormal families
with pointwise disjoint supports yields an $L^2(\mathbb{R}^3)$-orthonormal family of size
$N_1 + N_2$. -/
theorem disjoint_cluster_orthonormalFamily3 {N₁ N₂ : ℕ}
    {ψ₁ : Fin N₁ → Space3 → ℝ} {ψ₂ : Fin N₂ → Space3 → ℝ}
    (hψ₁ : IsOrthonormalFamily3 ψ₁) (hψ₂ : IsOrthonormalFamily3 ψ₂)
    (hdisj : ∀ (i : Fin N₁) (j : Fin N₂) (x : Space3), ψ₁ i x = 0 ∨ ψ₂ j x = 0) :
    IsOrthonormalFamily3 (Fin.addCases ψ₁ ψ₂) := by
  refine ⟨fun k => ?_, fun a b => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using hψ₁.smoothCompact i
    · simpa using hψ₂.smoothCompact j
  · refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) a
    · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b
      · have hinj : (Fin.castAdd N₂ i₁ = Fin.castAdd N₂ i₂) ↔ i₁ = i₂ :=
          (Fin.castAdd_injective N₁ N₂).eq_iff
        simpa [Fin.addCases_left, hinj] using hψ₁.orthonormal i₁ i₂
      · have hne : Fin.castAdd N₂ i₁ ≠ Fin.natAdd N₁ j₂ := by
          intro hEq
          have := congrArg Fin.val hEq
          dsimp at this
          omega
        have hzero : ∀ x : Space3, ψ₁ i₁ x * ψ₂ j₂ x = 0 := fun x => by
          rcases hdisj i₁ j₂ x with h1 | h2
          · simp [h1]
          · simp [h2]
        simp [Fin.addCases_left, Fin.addCases_right, hzero, hne]
    · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b
      · have hzero : ∀ x : Space3, ψ₂ j₁ x * ψ₁ i₂ x = 0 := fun x => by
          rcases hdisj i₂ j₁ x with h1 | h2
          · simp [h1]
          · simp [h2]
        have hne : Fin.natAdd N₁ j₁ ≠ Fin.castAdd N₂ i₂ := by
          intro hEq
          have := congrArg Fin.val hEq
          dsimp at this
          omega
        simp [Fin.addCases_left, Fin.addCases_right, hzero, hne]
      · have hinj : (Fin.natAdd N₁ j₁ = Fin.natAdd N₁ j₂) ↔ j₁ = j₂ :=
          (Fin.natAdd_injective N₂ N₁).eq_iff
        simpa [Fin.addCases_right, hinj] using hψ₂.orthonormal j₁ j₂

/-- Exact kinetic-energy additivity under `Fin.addCases` concatenation. -/
theorem disjoint_cluster_kinetic_add {N₁ N₂ : ℕ}
    (ψ₁ : Fin N₁ → Space3 → ℝ) (ψ₂ : Fin N₂ → Space3 → ℝ) :
    familyKinetic3 (Fin.addCases ψ₁ ψ₂) = familyKinetic3 ψ₁ + familyKinetic3 ψ₂ := by
  unfold familyKinetic3
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Exact $L^{5/3}$-density integral additivity for two families with pointwise disjoint supports. -/
theorem disjoint_cluster_density_five_thirds_add {N₁ N₂ : ℕ}
    {ψ₁ : Fin N₁ → Space3 → ℝ} {ψ₂ : Fin N₂ → Space3 → ℝ}
    (hψ₁ : IsOrthonormalFamily3 ψ₁) (hψ₂ : IsOrthonormalFamily3 ψ₂)
    (hdisj : ∀ x : Space3, familyDensity3 ψ₁ x = 0 ∨ familyDensity3 ψ₂ x = 0) :
    (∫ x : Space3, (familyDensity3 (Fin.addCases ψ₁ ψ₂) x) ^ ((5 : ℝ) / 3)) =
      (∫ x : Space3, (familyDensity3 ψ₁ x) ^ ((5 : ℝ) / 3)) +
        (∫ x : Space3, (familyDensity3 ψ₂ x) ^ ((5 : ℝ) / 3)) := by
  have hpt (x : Space3) :
      (familyDensity3 (Fin.addCases ψ₁ ψ₂) x) ^ ((5 : ℝ) / 3) =
        (familyDensity3 ψ₁ x) ^ ((5 : ℝ) / 3) + (familyDensity3 ψ₂ x) ^ ((5 : ℝ) / 3) := by
    have hsum :
        familyDensity3 (Fin.addCases ψ₁ ψ₂) x =
          familyDensity3 ψ₁ x + familyDensity3 ψ₂ x := by
      unfold familyDensity3
      rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]
    rw [hsum]
    rcases hdisj x with h1 | h2
    · simp [h1]
    · simp [h2]
  simp_rw [hpt]
  exact integral_add (hψ₁.integrable_density_rpow (by norm_num))
    (hψ₂.integrable_density_rpow (by norm_num))

end

end TruthMines.LiebThirring3DEnergy
