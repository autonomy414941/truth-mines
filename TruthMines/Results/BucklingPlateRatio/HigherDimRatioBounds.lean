module

public import TruthMines.Results.BucklingPlateRatio.HigherDimBucklingCertificates
public import TruthMines.Results.BucklingPlateRatio.HigherDimClampedPlateCertificates
public import TruthMines.Results.BucklingPlateRatio.HigherDimNormalFormBridge

/-!
# Universal Higher-Dimensional Eigenvalue Ratio Bounds for Buckling and Clamped Plates ($3 \le n \le 10$)

This module combines:
1. The concrete $n$-dimensional Sobolev space `H2ZeroNd n Ω`
   ($H^2_0(\Omega) = \overline{C^\infty_c(\Omega)}^{\|\cdot\|_{H^2(\Omega)}}$), its `ContDiffBump`
   nontriviality on every nonempty open set $\Omega \subseteq \mathbb{R}^n$, and Lemma 2.1 norm
   equivalence and strict positivity of $a_\Omega, b_{\mathrm{B}}, b_{\mathrm{P}}$ on bounded
   domains (`HigherDimSobolev.lean`);
2. The complete analytic $O(n)$-equivariant normal-form bridge from a minimal weak
   first-eigenfunction datum `WeakEigenSystemNd kind n Ω` on `H2ZeroNd n Ω` to
   `NormalFormMomentsNd kind n (secondEig / firstEig)` (`HigherDimNormalFormBridge.lean`);
3. Exact real soundness of the $O(n)$-equivariant Cholesky + diagonal-dominance interval
   SDP-Farkas moment checker (`HigherDimMomentSoundness.lean`); and
4. Kernel-verified integer interval certificate covers for buckling in dimensions $3 \le n \le 10$
   (`HigherDimBucklingCertificates.lean`) and clamped plates in dimensions $3 \le n \le 10$
   (`HigherDimClampedPlateCertificates.lean`),

to prove universal upper bounds on the fundamental eigenvalue ratios
$\Lambda_2(\Omega)/\Lambda_1(\Omega)$ and $\Gamma_2(\Omega)/\Gamma_1(\Omega)$ across arbitrary
bounded domains $\Omega \subseteq \mathbb{R}^n$ ($3 \le n \le 10$) without boundary regularity,
connectedness, eigenfunction sign, or simplicity assumptions:

* **Buckling ($\Delta^2 u = -\Lambda \Delta u$)**:
  - $n = 3$: $\Lambda_2 / \Lambda_1 < 16/9 \approx 1.7778$
  - $n = 4$: $\Lambda_2 / \Lambda_1 < 823/500 = 1.646$
  - $n = 5$: $\Lambda_2 / \Lambda_1 < 777/500 = 1.554$
  - $n = 6$: $\Lambda_2 / \Lambda_1 < 743/500 = 1.486$
  - $n = 7$: $\Lambda_2 / \Lambda_1 < 179/125 = 1.432$
  - $n = 8$: $\Lambda_2 / \Lambda_1 < 174/125 = 1.392$
  - $n = 9$: $\Lambda_2 / \Lambda_1 < 1357/1000 = 1.357$
  - $n = 10$: $\Lambda_2 / \Lambda_1 < 166/125 = 1.328$

* **Clamped plate ($\Delta^2 u = \Gamma u$)**:
  - $n = 3$: $\Gamma_2 / \Gamma_1 < 3631/1000 = 3.631$
  - $n = 4$: $\Gamma_2 / \Gamma_1 < 74/25 = 2.96$
  - $n = 5$: $\Gamma_2 / \Gamma_1 < 641/250 = 2.564$
  - $n = 6$: $\Gamma_2 / \Gamma_1 < 23/10 = 2.3$
  - $n = 7$: $\Gamma_2 / \Gamma_1 < 53/25 = 2.12$
  - $n = 8$: $\Gamma_2 / \Gamma_1 < 989/500 = 1.978$
  - $n = 9$: $\Gamma_2 / \Gamma_1 < 1869/1000 = 1.869$
  - $n = 10$: $\Gamma_2 / \Gamma_1 < 897/500 = 1.794$
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio

private theorem higherDim_eigenvalue_ratio_lt_of_certs {kind : ProblemKind} {n : ℕ}
    {Ω : Set (Eucl n)} (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd kind n Ω)
    {tNum tDen qCell : Int} {certs : List CellCertNd}
    (hValid : checkAllCellsNd kind (n : Int) tNum tDen qCell certs = true) :
    0 < sys.firstEigenvalue ∧
      sys.secondEigenvalue / sys.firstEigenvalue < (tNum : ℝ) / (tDen : ℝ) := by
  have hpos : 0 < sys.firstEigenvalue := sys.firstEigenvalue_pos hΩ_bdd
  obtain ⟨hm⟩ := sys.exists_normalFormMomentsNd hΩ_bdd
  exact ⟨hpos, checkAllCellsNd_sound hm hValid⟩

/-! ### Normal-form ratio bounds for buckling ($3 \le n \le 10$) -/

theorem buckling_dim3_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 3 secondEig) :
    secondEig < (16 : ℝ) / 9 := by
  have h := checkAllCellsNd_sound hm bucklingDim3Certificates_valid
  push_cast at h; exact h

theorem buckling_dim4_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 4 secondEig) :
    secondEig < (823 : ℝ) / 500 := by
  have h := checkAllCellsNd_sound hm bucklingDim4Certificates_valid
  push_cast at h; exact h

theorem buckling_dim5_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 5 secondEig) :
    secondEig < (777 : ℝ) / 500 := by
  have h := checkAllCellsNd_sound hm bucklingDim5Certificates_valid
  push_cast at h; exact h

theorem buckling_dim6_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 6 secondEig) :
    secondEig < (743 : ℝ) / 500 := by
  have h := checkAllCellsNd_sound hm bucklingDim6Certificates_valid
  push_cast at h; exact h

theorem buckling_dim7_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 7 secondEig) :
    secondEig < (179 : ℝ) / 125 := by
  have h := checkAllCellsNd_sound hm bucklingDim7Certificates_valid
  push_cast at h; exact h

theorem buckling_dim8_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 8 secondEig) :
    secondEig < (174 : ℝ) / 125 := by
  have h := checkAllCellsNd_sound hm bucklingDim8Certificates_valid
  push_cast at h; exact h

theorem buckling_dim9_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 9 secondEig) :
    secondEig < (1357 : ℝ) / 1000 := by
  have h := checkAllCellsNd_sound hm bucklingDim9Certificates_valid
  push_cast at h; exact h

theorem buckling_dim10_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .buckling 10 secondEig) :
    secondEig < (166 : ℝ) / 125 := by
  have h := checkAllCellsNd_sound hm bucklingDim10Certificates_valid
  push_cast at h; exact h

/-! ### Normal-form ratio bounds for clamped plates ($3 \le n \le 10$) -/

theorem clamped_plate_dim3_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 3 secondEig) :
    secondEig < (3631 : ℝ) / 1000 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim3Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim4_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 4 secondEig) :
    secondEig < (74 : ℝ) / 25 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim4Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim5_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 5 secondEig) :
    secondEig < (641 : ℝ) / 250 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim5Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim6_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 6 secondEig) :
    secondEig < (23 : ℝ) / 10 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim6Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim7_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 7 secondEig) :
    secondEig < (53 : ℝ) / 25 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim7Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim8_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 8 secondEig) :
    secondEig < (989 : ℝ) / 500 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim8Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim9_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 9 secondEig) :
    secondEig < (1869 : ℝ) / 1000 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim9Certificates_valid
  push_cast at h; exact h

theorem clamped_plate_dim10_normal_form_ratio_lt {secondEig : ℝ}
    (hm : NormalFormMomentsNd .plate 10 secondEig) :
    secondEig < (897 : ℝ) / 500 := by
  have h := checkAllCellsNd_sound hm clampedPlateDim10Certificates_valid
  push_cast at h; exact h

/-! ### Concrete domain eigenvalue ratio bounds for buckling ($3 \le n \le 10$) -/

theorem buckling_dim3_eigenvalue_ratio_lt {Ω : Set (Eucl 3)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 3 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (16 : ℝ) / 9 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim3Certificates_valid

theorem buckling_dim3_eigenvalue_ratio_le {Ω : Set (Eucl 3)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 3 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (16 : ℝ) / 9 :=
  le_of_lt (buckling_dim3_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim3_second_eigenvalue_le {Ω : Set (Eucl 3)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 3 Ω) :
    sys.secondEigenvalue ≤ ((16 : ℝ) / 9) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim3_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim3_open_domain_ratio_lt {Ω : Set (Eucl 3)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 3 Ω) :
    (∃ u : H2ZeroNd 3 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (16 : ℝ) / 9 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim3_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim4_eigenvalue_ratio_lt {Ω : Set (Eucl 4)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 4 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (823 : ℝ) / 500 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim4Certificates_valid

theorem buckling_dim4_eigenvalue_ratio_le {Ω : Set (Eucl 4)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 4 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (823 : ℝ) / 500 :=
  le_of_lt (buckling_dim4_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim4_second_eigenvalue_le {Ω : Set (Eucl 4)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 4 Ω) :
    sys.secondEigenvalue ≤ ((823 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim4_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim4_open_domain_ratio_lt {Ω : Set (Eucl 4)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 4 Ω) :
    (∃ u : H2ZeroNd 4 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (823 : ℝ) / 500 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim4_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim5_eigenvalue_ratio_lt {Ω : Set (Eucl 5)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 5 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (777 : ℝ) / 500 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim5Certificates_valid

theorem buckling_dim5_eigenvalue_ratio_le {Ω : Set (Eucl 5)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 5 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (777 : ℝ) / 500 :=
  le_of_lt (buckling_dim5_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim5_second_eigenvalue_le {Ω : Set (Eucl 5)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 5 Ω) :
    sys.secondEigenvalue ≤ ((777 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim5_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim5_open_domain_ratio_lt {Ω : Set (Eucl 5)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 5 Ω) :
    (∃ u : H2ZeroNd 5 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (777 : ℝ) / 500 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim5_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim6_eigenvalue_ratio_lt {Ω : Set (Eucl 6)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 6 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (743 : ℝ) / 500 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim6Certificates_valid

theorem buckling_dim6_eigenvalue_ratio_le {Ω : Set (Eucl 6)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 6 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (743 : ℝ) / 500 :=
  le_of_lt (buckling_dim6_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim6_second_eigenvalue_le {Ω : Set (Eucl 6)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 6 Ω) :
    sys.secondEigenvalue ≤ ((743 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim6_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim6_open_domain_ratio_lt {Ω : Set (Eucl 6)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 6 Ω) :
    (∃ u : H2ZeroNd 6 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (743 : ℝ) / 500 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim6_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim7_eigenvalue_ratio_lt {Ω : Set (Eucl 7)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 7 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (179 : ℝ) / 125 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim7Certificates_valid

theorem buckling_dim7_eigenvalue_ratio_le {Ω : Set (Eucl 7)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 7 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (179 : ℝ) / 125 :=
  le_of_lt (buckling_dim7_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim7_second_eigenvalue_le {Ω : Set (Eucl 7)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 7 Ω) :
    sys.secondEigenvalue ≤ ((179 : ℝ) / 125) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim7_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim7_open_domain_ratio_lt {Ω : Set (Eucl 7)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 7 Ω) :
    (∃ u : H2ZeroNd 7 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (179 : ℝ) / 125 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim7_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim8_eigenvalue_ratio_lt {Ω : Set (Eucl 8)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 8 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (174 : ℝ) / 125 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim8Certificates_valid

theorem buckling_dim8_eigenvalue_ratio_le {Ω : Set (Eucl 8)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 8 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (174 : ℝ) / 125 :=
  le_of_lt (buckling_dim8_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim8_second_eigenvalue_le {Ω : Set (Eucl 8)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 8 Ω) :
    sys.secondEigenvalue ≤ ((174 : ℝ) / 125) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim8_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim8_open_domain_ratio_lt {Ω : Set (Eucl 8)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 8 Ω) :
    (∃ u : H2ZeroNd 8 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (174 : ℝ) / 125 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim8_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim9_eigenvalue_ratio_lt {Ω : Set (Eucl 9)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 9 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (1357 : ℝ) / 1000 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim9Certificates_valid

theorem buckling_dim9_eigenvalue_ratio_le {Ω : Set (Eucl 9)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 9 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (1357 : ℝ) / 1000 :=
  le_of_lt (buckling_dim9_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim9_second_eigenvalue_le {Ω : Set (Eucl 9)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 9 Ω) :
    sys.secondEigenvalue ≤ ((1357 : ℝ) / 1000) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim9_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim9_open_domain_ratio_lt {Ω : Set (Eucl 9)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 9 Ω) :
    (∃ u : H2ZeroNd 9 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (1357 : ℝ) / 1000 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim9_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem buckling_dim10_eigenvalue_ratio_lt {Ω : Set (Eucl 10)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 10 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (166 : ℝ) / 125 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys bucklingDim10Certificates_valid

theorem buckling_dim10_eigenvalue_ratio_le {Ω : Set (Eucl 10)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 10 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (166 : ℝ) / 125 :=
  le_of_lt (buckling_dim10_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem buckling_dim10_second_eigenvalue_le {Ω : Set (Eucl 10)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .buckling 10 Ω) :
    sys.secondEigenvalue ≤ ((166 : ℝ) / 125) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := buckling_dim10_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem buckling_dim10_open_domain_ratio_lt {Ω : Set (Eucl 10)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .buckling 10 Ω) :
    (∃ u : H2ZeroNd 10 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (166 : ℝ) / 125 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, buckling_dim10_eigenvalue_ratio_lt hΩ_bdd sys⟩

/-! ### Concrete domain eigenvalue ratio bounds for clamped plates ($3 \le n \le 10$) -/

theorem clamped_plate_dim3_eigenvalue_ratio_lt {Ω : Set (Eucl 3)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 3 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (3631 : ℝ) / 1000 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim3Certificates_valid

theorem clamped_plate_dim3_eigenvalue_ratio_le {Ω : Set (Eucl 3)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 3 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (3631 : ℝ) / 1000 :=
  le_of_lt (clamped_plate_dim3_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim3_second_eigenvalue_le {Ω : Set (Eucl 3)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 3 Ω) :
    sys.secondEigenvalue ≤ ((3631 : ℝ) / 1000) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim3_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim3_open_domain_ratio_lt {Ω : Set (Eucl 3)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 3 Ω) :
    (∃ u : H2ZeroNd 3 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (3631 : ℝ) / 1000 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim3_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim4_eigenvalue_ratio_lt {Ω : Set (Eucl 4)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 4 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (74 : ℝ) / 25 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim4Certificates_valid

theorem clamped_plate_dim4_eigenvalue_ratio_le {Ω : Set (Eucl 4)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 4 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (74 : ℝ) / 25 :=
  le_of_lt (clamped_plate_dim4_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim4_second_eigenvalue_le {Ω : Set (Eucl 4)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 4 Ω) :
    sys.secondEigenvalue ≤ ((74 : ℝ) / 25) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim4_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim4_open_domain_ratio_lt {Ω : Set (Eucl 4)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 4 Ω) :
    (∃ u : H2ZeroNd 4 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (74 : ℝ) / 25 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim4_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim5_eigenvalue_ratio_lt {Ω : Set (Eucl 5)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 5 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (641 : ℝ) / 250 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim5Certificates_valid

theorem clamped_plate_dim5_eigenvalue_ratio_le {Ω : Set (Eucl 5)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 5 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (641 : ℝ) / 250 :=
  le_of_lt (clamped_plate_dim5_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim5_second_eigenvalue_le {Ω : Set (Eucl 5)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 5 Ω) :
    sys.secondEigenvalue ≤ ((641 : ℝ) / 250) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim5_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim5_open_domain_ratio_lt {Ω : Set (Eucl 5)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 5 Ω) :
    (∃ u : H2ZeroNd 5 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (641 : ℝ) / 250 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim5_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim6_eigenvalue_ratio_lt {Ω : Set (Eucl 6)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 6 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (23 : ℝ) / 10 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim6Certificates_valid

theorem clamped_plate_dim6_eigenvalue_ratio_le {Ω : Set (Eucl 6)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 6 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (23 : ℝ) / 10 :=
  le_of_lt (clamped_plate_dim6_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim6_second_eigenvalue_le {Ω : Set (Eucl 6)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 6 Ω) :
    sys.secondEigenvalue ≤ ((23 : ℝ) / 10) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim6_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim6_open_domain_ratio_lt {Ω : Set (Eucl 6)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 6 Ω) :
    (∃ u : H2ZeroNd 6 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (23 : ℝ) / 10 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim6_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim7_eigenvalue_ratio_lt {Ω : Set (Eucl 7)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 7 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (53 : ℝ) / 25 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim7Certificates_valid

theorem clamped_plate_dim7_eigenvalue_ratio_le {Ω : Set (Eucl 7)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 7 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (53 : ℝ) / 25 :=
  le_of_lt (clamped_plate_dim7_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim7_second_eigenvalue_le {Ω : Set (Eucl 7)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 7 Ω) :
    sys.secondEigenvalue ≤ ((53 : ℝ) / 25) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim7_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim7_open_domain_ratio_lt {Ω : Set (Eucl 7)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 7 Ω) :
    (∃ u : H2ZeroNd 7 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (53 : ℝ) / 25 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim7_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim8_eigenvalue_ratio_lt {Ω : Set (Eucl 8)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 8 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (989 : ℝ) / 500 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim8Certificates_valid

theorem clamped_plate_dim8_eigenvalue_ratio_le {Ω : Set (Eucl 8)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 8 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (989 : ℝ) / 500 :=
  le_of_lt (clamped_plate_dim8_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim8_second_eigenvalue_le {Ω : Set (Eucl 8)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 8 Ω) :
    sys.secondEigenvalue ≤ ((989 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim8_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim8_open_domain_ratio_lt {Ω : Set (Eucl 8)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 8 Ω) :
    (∃ u : H2ZeroNd 8 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (989 : ℝ) / 500 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim8_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim9_eigenvalue_ratio_lt {Ω : Set (Eucl 9)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 9 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (1869 : ℝ) / 1000 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim9Certificates_valid

theorem clamped_plate_dim9_eigenvalue_ratio_le {Ω : Set (Eucl 9)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 9 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (1869 : ℝ) / 1000 :=
  le_of_lt (clamped_plate_dim9_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim9_second_eigenvalue_le {Ω : Set (Eucl 9)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 9 Ω) :
    sys.secondEigenvalue ≤ ((1869 : ℝ) / 1000) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim9_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim9_open_domain_ratio_lt {Ω : Set (Eucl 9)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 9 Ω) :
    (∃ u : H2ZeroNd 9 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (1869 : ℝ) / 1000 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim9_eigenvalue_ratio_lt hΩ_bdd sys⟩

theorem clamped_plate_dim10_eigenvalue_ratio_lt {Ω : Set (Eucl 10)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 10 Ω) :
    0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (897 : ℝ) / 500 := by
  simpa using higherDim_eigenvalue_ratio_lt_of_certs hΩ_bdd sys clampedPlateDim10Certificates_valid

theorem clamped_plate_dim10_eigenvalue_ratio_le {Ω : Set (Eucl 10)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 10 Ω) :
    sys.secondEigenvalue / sys.firstEigenvalue ≤ (897 : ℝ) / 500 :=
  le_of_lt (clamped_plate_dim10_eigenvalue_ratio_lt hΩ_bdd sys).2

theorem clamped_plate_dim10_second_eigenvalue_le {Ω : Set (Eucl 10)}
    (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd .plate 10 Ω) :
    sys.secondEigenvalue ≤ ((897 : ℝ) / 500) * sys.firstEigenvalue := by
  obtain ⟨hpos, hlt⟩ := clamped_plate_dim10_eigenvalue_ratio_lt hΩ_bdd sys
  exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)

theorem clamped_plate_dim10_open_domain_ratio_lt {Ω : Set (Eucl 10)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (sys : WeakEigenSystemNd .plate 10 Ω) :
    (∃ u : H2ZeroNd 10 Ω, u ≠ 0) ∧
      0 < sys.firstEigenvalue ∧ sys.secondEigenvalue / sys.firstEigenvalue < (897 : ℝ) / 500 :=
  ⟨exists_nonzero_h2ZeroNd hΩ_open hΩ_ne, clamped_plate_dim10_eigenvalue_ratio_lt hΩ_bdd sys⟩

end TruthMines.Results.BucklingPlateRatio
