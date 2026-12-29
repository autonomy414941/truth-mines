module

public import TruthMines.Results.BucklingPlateRatio.PlanarBucklingCertificates
public import TruthMines.Results.BucklingPlateRatio.PlanarClampedPlateCertificates
public import TruthMines.Results.BucklingPlateRatio.PlanarNormalFormBridge

/-!
# Universal Planar Eigenvalue Ratio Bounds for Buckling and Clamped Plates

This module combines:
1. The concrete planar Sobolev space `H2Zero Ω` ($H^2_0(\Omega) =
   \overline{C^\infty_c(\Omega)}^{\|\cdot\|_{H^2(\Omega)}}$), its `ContDiffBump` nontriviality on
   every nonempty open set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$, and Lemma 2.1 norm
   equivalence and strict positivity of $a_\Omega, b_{\mathrm{B}}, b_{\mathrm{P}}$ on bounded
   planar domains (`PlanarSobolev.lean`);
2. The complete analytic similarity normal-form bridge from a minimal weak first-eigenfunction
   datum `PlanarWeakEigenSystem` on `H2Zero Ω` to `PlanarNormalFormMoments`
   (`PlanarNormalFormBridge.lean`, proving Sections 3–5 of `main.tex`: smooth polynomial multiplier
   closure on `H2Zero Ω`, similarity scaling/translation/quadrupole-rotation gauges, divergence and
   null Lagrangian integration-by-parts identities, Gram positive semidefiniteness, and orthogonal
   polynomial trial Rayleigh–Ritz admissibility);
3. Exact real soundness of the Cholesky + diagonal-dominance interval SDP-Farkas moment checker
   (`PlanarMomentSoundness.lean`); and
4. Kernel-verified integer interval certificate covers for the planar buckling problem (35 cells at
   scale $L = 15$, `PlanarBucklingCertificates.lean`) and the planar clamped plate problem (16
   cells at scale $L = 100$, `PlanarClampedPlateCertificates.lean`),

to prove universal upper bounds on the fundamental eigenvalue ratios:
$$\frac{\Lambda_2(\Omega)}{\Lambda_1(\Omega)} < \frac{991}{500} = 1.982
  \qquad\text{and}\qquad
  \frac{\Gamma_2(\Omega)}{\Gamma_1(\Omega)} < \frac{2501}{500} = 5.002$$
(and consequently $\le 991/500$ and $\le 2501/500$) across arbitrary bounded planar domains
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$ without boundary regularity, connectedness,
eigenfunction sign, or simplicity assumptions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio

/-! ### Unconditional normal-form eigenvalue bounds from kernel-checked certificates -/

/-- Any normalized planar buckling moment system ($\Lambda_1 = 15$) satisfies
$\Lambda_2 < \frac{991}{500} \cdot 15$. -/
theorem planar_buckling_normal_form_second_lt {secondEig : ℝ}
    (hm : PlanarNormalFormMoments .buckling 15 secondEig) :
    secondEig < ((991 : ℝ) / 500) * 15 := by
  have h := checkAllCellsInt_sound hm (by decide) (by decide) (by decide)
    planarBucklingCertificates planarBucklingCertificates_valid
  push_cast at h
  linarith

/-- Unconditional strict ratio bound $\Lambda_2 / \Lambda_1 < 991 / 500$ in planar buckling normal
form ($\Lambda_1 = 15$). -/
theorem planar_buckling_normal_form_ratio_lt {secondEig : ℝ}
    (hm : PlanarNormalFormMoments .buckling 15 secondEig) :
    secondEig / 15 < (991 : ℝ) / 500 := by
  have h := planar_buckling_normal_form_second_lt hm
  linarith

/-- Unconditional non-strict ratio bound $\Lambda_2 / \Lambda_1 \le 991 / 500$ in planar buckling
normal form ($\Lambda_1 = 15$). -/
theorem planar_buckling_normal_form_ratio_le {secondEig : ℝ}
    (hm : PlanarNormalFormMoments .buckling 15 secondEig) :
    secondEig / 15 ≤ (991 : ℝ) / 500 :=
  le_of_lt (planar_buckling_normal_form_ratio_lt hm)

/-- Any normalized planar clamped plate moment system ($\Gamma_1 = 100$) satisfies
$\Gamma_2 < \frac{2501}{500} \cdot 100$. -/
theorem planar_clamped_plate_normal_form_second_lt {secondEig : ℝ}
    (hm : PlanarNormalFormMoments .plate 100 secondEig) :
    secondEig < ((2501 : ℝ) / 500) * 100 := by
  have h := checkAllCellsInt_sound hm (by decide) (by decide) (by decide)
    planarClampedPlateCertificates planarClampedPlateCertificates_valid
  push_cast at h
  linarith

/-- Unconditional strict ratio bound $\Gamma_2 / \Gamma_1 < 2501 / 500$ in planar clamped plate
normal form ($\Gamma_1 = 100$). -/
theorem planar_clamped_plate_normal_form_ratio_lt {secondEig : ℝ}
    (hm : PlanarNormalFormMoments .plate 100 secondEig) :
    secondEig / 100 < (2501 : ℝ) / 500 := by
  have h := planar_clamped_plate_normal_form_second_lt hm
  linarith

/-- Unconditional non-strict ratio bound $\Gamma_2 / \Gamma_1 \le 2501 / 500$ in planar clamped
plate normal form ($\Gamma_1 = 100$). -/
theorem planar_clamped_plate_normal_form_ratio_le {secondEig : ℝ}
    (hm : PlanarNormalFormMoments .plate 100 secondEig) :
    secondEig / 100 ≤ (2501 : ℝ) / 500 :=
  le_of_lt (planar_clamped_plate_normal_form_ratio_lt hm)

/-! ### Concrete planar domain eigenvalue ratio theorems over `H2Zero Ω` -/

/-- Theorem 1.1 (buckling, strict): for every bounded planar domain
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$ equipped with a weak first-eigenfunction system
`sys : PlanarWeakEigenSystem .buckling Ω` over `H2Zero Ω` (with no boundary regularity,
connectedness, sign, or simplicity assumptions),
$\Lambda_1(\Omega) > 0$ and $\Lambda_2(\Omega) / \Lambda_1(\Omega) < 991 / 500 = 1.982$. -/
theorem planar_buckling_eigenvalue_ratio_lt {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .buckling Ω) :
    0 < sys.firstEigenvalue ∧
      sys.secondEigenvalue / sys.firstEigenvalue < (991 : ℝ) / 500 := by
  have hpos : 0 < sys.firstEigenvalue := sys.firstEigenvalue_pos hΩ_bdd
  obtain ⟨hm⟩ := sys.exists_normalFormMoments hΩ_bdd
  have hlt := planar_buckling_normal_form_second_lt hm
  dsimp only [targetFirstScale] at hlt
  push_cast at hlt
  exact ⟨hpos, by linarith⟩

/-- Theorem 1.1 (buckling): for every bounded planar domain
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$,
$\Lambda_2(\Omega) / \Lambda_1(\Omega) \le 991 / 500 = 1.982$. -/
theorem planar_buckling_eigenvalue_ratio_le {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .buckling Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (991 : ℝ) / 500 :=
  le_of_lt (planar_buckling_eigenvalue_ratio_lt hΩ_bdd sys).2

/-- Theorem 1.1 (buckling, multiplicative form):
$\Lambda_2(\Omega) \le \frac{991}{500} \Lambda_1(\Omega)$. -/
theorem planar_buckling_second_eigenvalue_le {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .buckling Ω) :
    sys.secondEigenvalue ≤ ((991 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := planar_buckling_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

/-- Nonempty bounded open planar domain formulation (buckling): `H2Zero Ω` is nontrivial and
$\Lambda_2(\Omega) / \Lambda_1(\Omega) < 991 / 500$. -/
theorem planar_buckling_open_domain_ratio_lt {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .buckling Ω) :
    (∃ u : H2Zero Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧
      sys.secondEigenvalue / sys.firstEigenvalue < (991 : ℝ) / 500 :=
  ⟨exists_nonzero_h2Zero hΩ_open hΩ_ne, planar_buckling_eigenvalue_ratio_lt hΩ_bdd sys⟩

/-- Theorem 1.1 (clamped plate, strict): for every bounded planar domain
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$ equipped with a weak first-eigenfunction system
`sys : PlanarWeakEigenSystem .plate Ω` over `H2Zero Ω` (with no boundary regularity,
connectedness, sign, or simplicity assumptions),
$\Gamma_1(\Omega) > 0$ and $\Gamma_2(\Omega) / \Gamma_1(\Omega) < 2501 / 500 = 5.002$. -/
theorem planar_clamped_plate_eigenvalue_ratio_lt {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .plate Ω) :
    0 < sys.firstEigenvalue ∧
      sys.secondEigenvalue / sys.firstEigenvalue < (2501 : ℝ) / 500 := by
  have hpos : 0 < sys.firstEigenvalue := sys.firstEigenvalue_pos hΩ_bdd
  obtain ⟨hm⟩ := sys.exists_normalFormMoments hΩ_bdd
  have hlt := planar_clamped_plate_normal_form_second_lt hm
  dsimp only [targetFirstScale] at hlt
  push_cast at hlt
  exact ⟨hpos, by linarith⟩

/-- Theorem 1.1 (clamped plate): for every bounded planar domain
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$,
$\Gamma_2(\Omega) / \Gamma_1(\Omega) \le 2501 / 500 = 5.002$. -/
theorem planar_clamped_plate_eigenvalue_ratio_le {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .plate Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (2501 : ℝ) / 500 :=
  le_of_lt (planar_clamped_plate_eigenvalue_ratio_lt hΩ_bdd sys).2

/-- Theorem 1.1 (clamped plate, multiplicative form):
$\Gamma_2(\Omega) \le \frac{2501}{500} \Gamma_1(\Omega)$. -/
theorem planar_clamped_plate_second_eigenvalue_le {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .plate Ω) :
    sys.secondEigenvalue ≤ ((2501 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := planar_clamped_plate_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

/-- Nonempty bounded open planar domain formulation (clamped plate): `H2Zero Ω` is nontrivial and
$\Gamma_2(\Omega) / \Gamma_1(\Omega) < 2501 / 500$. -/
theorem planar_clamped_plate_open_domain_ratio_lt {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : PlanarWeakEigenSystem .plate Ω) :
    (∃ u : H2Zero Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧
      sys.secondEigenvalue / sys.firstEigenvalue < (2501 : ℝ) / 500 :=
  ⟨exists_nonzero_h2Zero hΩ_open hΩ_ne, planar_clamped_plate_eigenvalue_ratio_lt hΩ_bdd sys⟩

end TruthMines.Results.BucklingPlateRatio
