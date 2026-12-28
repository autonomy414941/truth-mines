module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.BesselZeroRatio
public import TruthMines.Results.DirichletEigenvalueRatioBounds.YangInequality
public import TruthMines.Results.DirichletEigenvalueRatioBounds.VariationalMoments
public import TruthMines.Results.DirichletEigenvalueRatioBounds.Onset3Over2Certs
public import TruthMines.Results.DirichletEigenvalueRatioBounds.Mid3Over2Certs
public import TruthMines.Results.DirichletEigenvalueRatioBounds.Upper3Over2Certs
public import TruthMines.Results.DirichletEigenvalueRatioBounds.LowerQuarterFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.UpperQuarterFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.SubSquareHalfFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.NearSquareHalfFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.PostSquareHalfFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.UpperHalfFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.ReciprocalSwitchUnitFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.MidLowerUnitFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.MidUpperUnitFrameCerts
public import TruthMines.Results.DirichletEigenvalueRatioBounds.AshbaughCapUnitFrameCerts

/-!
# Planar Dirichlet Laplacian Eigenvalue Ratio Upper Bounds

This module assembles the end-to-end Lean 4 proofs of the main theorems of
`papers/dirichlet-eigenvalue-ratio-bounds/main.tex` over every bounded open planar domain
`Ω ⊂ ℝ²` equipped with a weak Dirichlet spectrum `S : DirichletFirst3Spectrum Ω`:

* **Theorem 1.2 (`planar_dirichlet_certified_curve_lt`)**: On each of the 13 certified rational
  subintervals `[I.xLo, I.xHi]` covering `[189/125, 2539/1000]`,
  `S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1)`.
* **Theorem 1.1 (`planar_dirichlet_third_eigenvalue_ratio_lt`,
  `planar_dirichlet_sum_eigenvalue_ratio_lt`, `planar_dirichlet_eigenvalue_ratio_bounds`)**:
  Under the sole external spectral hypothesis `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant`
  (Ashbaugh–Benguria 1992, `λ₂ / λ₁ ≤ j_{1,1}² / j_{0,1}²`),
  `S.lam3 / S.lam1 < 3775663 / 1024000` (`< 3.6872`, improving `3.83103` of Ashbaugh–Benguria 1996)
  and `(S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000` (`< 5.2742`, improving `5.3507` of
  Chen–Zheng 2011).
* **Corollary 1.3 (`planar_dirichlet_reciprocal_gap_sum_ratio_lt`,
  `planar_dirichlet_reciprocal_gap_sum_ratio_le`)**: If in addition `S` satisfies the planar
  reciprocal-gap inequality
  `2 / (ashbaughBenguriaConstant - 1) ≤ S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1)`
  (Li–Tang–Zhang 2026 preprint), then `(S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000` (`< 5.2549`).
-/


@[expose] public section

set_option autoImplicit false

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

private lemma cast_mkRat_real (a : Int) (b : Nat) :
    ((mkRat a b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  rw [Rat.mkRat_eq_div]
  push_cast
  rfl

/-! ### Bridge from PDE moment realizability (`VariationalMoments`) to certified intervals -/

/-- General contradiction bridge: combining Proposition 4.4
(`DirichletFirst3Spectrum.exists_true_moments_satisfying_relaxed_system`) with a kernel-checked
interval certificate proves `S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1)` together with the
endpoint envelope bounds for `S.lam3 / S.lam1` and `(S.lam2 + S.lam3) / S.lam1`. -/
theorem spectrum_lt_certified_curve
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {I : IntervalSpec} {cells : List RelaxedCell}
    (hcert :
      (1 < I.beta ∧ 0 < I.alpha.1 ∧ 0 ≤ I.alpha.2 ∧ 0 < I.gamma.1 ∧ 0 ≤ I.gamma.2) ∧
      S.lam2 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) ∧
      I.evalCurve (S.lam2 / S.lam1) ≤ max (I.tLo : ℝ) (I.tHi : ℝ) ∧
      S.lam2 / S.lam1 + I.evalCurve (S.lam2 / S.lam1) ≤
        max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) ∧
      ∀ (v : Fin 29 → ℝ) {p m c : ℝ},
        0 ≤ p → 0 ≤ m → m ≤ 1 → 0 ≤ c → c ≤ 1 →
        ∃ C ∈ cells, C.Contains p m c ∧
          ¬ SatisfiesRelaxedSystem I.beta I.alpha I.gamma
              (S.lam2 / S.lam1) (I.evalCurve (S.lam2 / S.lam1)) C v) :
    S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) ∧
    S.lam3 / S.lam1 < max (I.tLo : ℝ) (I.tHi : ℝ) ∧
    (S.lam2 + S.lam3) / S.lam1 <
      max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := by
  rcases hcert with ⟨⟨hbeta, ha0, ha1, hb0, hb1⟩, hxt, ht_max, hsum_max, hexcl⟩
  have hlt : S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) := by
    by_contra hge
    push Not at hge
    obtain ⟨v, p, m, c, hp, hm0, hm1, hc0, hc1, hsat⟩ :=
      S.exists_true_moments_satisfying_relaxed_system hbeta ha0 ha1 hb0 hb1 hxt hge
    obtain ⟨C, _, hC_cont, hunsat⟩ := hexcl v hp hm0 hm1 hc0 hc1
    exact hunsat (hsat C hC_cont)
  have hsum_eq : (S.lam2 + S.lam3) / S.lam1 = S.lam2 / S.lam1 + S.lam3 / S.lam1 :=
    add_div S.lam2 S.lam3 S.lam1
  exact ⟨hlt, hlt.trans_le ht_max, by rw [hsum_eq]; linarith⟩

/-! ### Theorem 1.2: Certified 13-subinterval piecewise-affine upper-bound curve -/

/-- Ordered list of the 13 certified subinterval specifications covering `[189/125, 2539/1000]`
(`main.tex`, Table 2 and Theorem 1.2). -/
def certifiedIntervalSpecs : List IntervalSpec :=
  [onset3Over2Spec,
   mid3Over2Spec,
   upper3Over2Spec,
   lowerQuarterFrameSpec,
   upperQuarterFrameSpec,
   subSquareHalfFrameSpec,
   nearSquareHalfFrameSpec,
   postSquareHalfFrameSpec,
   upperHalfFrameSpec,
   reciprocalSwitchUnitFrameSpec,
   midLowerUnitFrameSpec,
   midUpperUnitFrameSpec,
   ashbaughCapUnitFrameSpec]

/-- **Theorem 1.2 (`thm:curve`)**: On each of the 13 certified subintervals `I ∈ certifiedIntervalSpecs`,
every bounded planar Dirichlet spectrum `S` with `S.lam2 / S.lam1 ∈ [I.xLo, I.xHi]` satisfies
`S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1)`. -/
theorem planar_dirichlet_certified_curve_lt
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {I : IntervalSpec} (hI : I ∈ certifiedIntervalSpecs)
    (hxLo : (I.xLo : ℝ) ≤ S.lam2 / S.lam1)
    (hxHi : S.lam2 / S.lam1 ≤ (I.xHi : ℝ)) :
    S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) := by
  simp only [certifiedIntervalSpecs, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (spectrum_lt_certified_curve S (onset3Over2_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (mid3Over2_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (upper3Over2_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (lowerQuarterFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (upperQuarterFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (subSquareHalfFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (nearSquareHalfFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (postSquareHalfFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (upperHalfFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (reciprocalSwitchUnitFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (midLowerUnitFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (midUpperUnitFrame_excludes_all_cells hxLo hxHi)).1
  · exact (spectrum_lt_certified_curve S (ashbaughCapUnitFrame_excludes_all_cells hxLo hxHi)).1

/-! ### Subinterval uniform bounds on `[189/125, 2539/1000]` -/

private lemma subinterval_global_bounds
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hx_lo : (189 / 125 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (2539 / 1000 : ℝ)) :
    S.lam3 / S.lam1 < 3775663 / 1024000 ∧
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000 := by
  set x : ℝ := S.lam2 / S.lam1
  rcases le_total x (153 / 100) with h1 | h1
  · have h := spectrum_lt_certified_curve S (onset3Over2_excludes_all_cells
      (by simp [onset3Over2Spec, cast_mkRat_real]; linarith)
      (by simp [onset3Over2Spec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [onset3Over2Spec, cast_mkRat_real]; norm_num)
  rcases le_total x (39 / 25) with h2 | h2
  · have h := spectrum_lt_certified_curve S (mid3Over2_excludes_all_cells
      (by simp [mid3Over2Spec, cast_mkRat_real]; linarith)
      (by simp [mid3Over2Spec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [mid3Over2Spec, cast_mkRat_real]; norm_num)
  rcases le_total x (8 / 5) with h3 | h3
  · have h := spectrum_lt_certified_curve S (upper3Over2_excludes_all_cells
      (by simp [upper3Over2Spec, cast_mkRat_real]; linarith)
      (by simp [upper3Over2Spec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [upper3Over2Spec, cast_mkRat_real]; norm_num)
  rcases le_total x (17 / 10) with h4 | h4
  · have h := spectrum_lt_certified_curve S (lowerQuarterFrame_excludes_all_cells
      (by simp [lowerQuarterFrameSpec, cast_mkRat_real]; linarith)
      (by simp [lowerQuarterFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [lowerQuarterFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (9 / 5) with h5 | h5
  · have h := spectrum_lt_certified_curve S (upperQuarterFrame_excludes_all_cells
      (by simp [upperQuarterFrameSpec, cast_mkRat_real]; linarith)
      (by simp [upperQuarterFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [upperQuarterFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (19 / 10) with h6 | h6
  · have h := spectrum_lt_certified_curve S (subSquareHalfFrame_excludes_all_cells
      (by simp [subSquareHalfFrameSpec, cast_mkRat_real]; linarith)
      (by simp [subSquareHalfFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [subSquareHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x 2 with h7 | h7
  · have h := spectrum_lt_certified_curve S (nearSquareHalfFrame_excludes_all_cells
      (by simp [nearSquareHalfFrameSpec, cast_mkRat_real]; linarith)
      (by simp [nearSquareHalfFrameSpec]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [nearSquareHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (21 / 10) with h8 | h8
  · have h := spectrum_lt_certified_curve S (postSquareHalfFrame_excludes_all_cells
      (by simp [postSquareHalfFrameSpec]; linarith)
      (by simp [postSquareHalfFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [postSquareHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (11 / 5) with h9 | h9
  · have h := spectrum_lt_certified_curve S (upperHalfFrame_excludes_all_cells
      (by simp [upperHalfFrameSpec, cast_mkRat_real]; linarith)
      (by simp [upperHalfFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [upperHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (23 / 10) with h10 | h10
  · have h := spectrum_lt_certified_curve S (reciprocalSwitchUnitFrame_excludes_all_cells
      (by simp [reciprocalSwitchUnitFrameSpec, cast_mkRat_real]; linarith)
      (by simp [reciprocalSwitchUnitFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [reciprocalSwitchUnitFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (12 / 5) with h11 | h11
  · have h := spectrum_lt_certified_curve S (midLowerUnitFrame_excludes_all_cells
      (by simp [midLowerUnitFrameSpec, cast_mkRat_real]; linarith)
      (by simp [midLowerUnitFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [midLowerUnitFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (5 / 2) with h12 | h12
  · have h := spectrum_lt_certified_curve S (midUpperUnitFrame_excludes_all_cells
      (by simp [midUpperUnitFrameSpec, cast_mkRat_real]; linarith)
      (by simp [midUpperUnitFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [midUpperUnitFrameSpec, cast_mkRat_real]; norm_num)
  · have h := spectrum_lt_certified_curve S (ashbaughCapUnitFrame_excludes_all_cells
      (by simp [ashbaughCapUnitFrameSpec, cast_mkRat_real]; linarith)
      (by simp [ashbaughCapUnitFrameSpec, cast_mkRat_real]; linarith))
    refine ⟨h.2.1.trans_le ?_, h.2.2.trans_le ?_⟩ <;>
      (simp [ashbaughCapUnitFrameSpec, cast_mkRat_real]; norm_num)

/-! ### Theorem 1.1: Global planar Dirichlet eigenvalue ratio upper bounds -/

/-- **Theorem 1.1 (`thm:main`)**: For every bounded open planar domain `Ω ⊂ ℝ²` with first three
Dirichlet eigenvalues `S : DirichletFirst3Spectrum Ω` satisfying the Ashbaugh–Benguria
inequality `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (`λ₂ / λ₁ ≤ j_{1,1}² / j_{0,1}²`),
`S.lam3 / S.lam1 < 3775663 / 1024000` (`< 3.6872`) and
`(S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000` (`< 5.2742`). -/
theorem planar_dirichlet_eigenvalue_ratio_bounds
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant) :
    S.lam3 / S.lam1 < 3775663 / 1024000 ∧
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000 := by
  rcases le_total (S.lam2 / S.lam1) (189 / 125) with hyang | hcert
  · obtain ⟨_, h3, _, hsum⟩ := S.yang_ratio_bounds_le_start hyang
    exact ⟨h3, hsum⟩
  · obtain ⟨hK1, hK2⟩ := ashbaughBenguriaConstant_lt_rational
    have hx_hi : S.lam2 / S.lam1 ≤ 2539 / 1000 := (hAB.trans_lt (hK1.trans hK2)).le
    exact subinterval_global_bounds S hcert hx_hi

/-- **Theorem 1.1 (first bound)**: `λ₃ / λ₁ < 3775663 / 1024000` (`≈ 3.6871709 < 3.6872`),
improving `3.83103` of Ashbaugh–Benguria (1996). -/
theorem planar_dirichlet_third_eigenvalue_ratio_lt
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant) :
    S.lam3 / S.lam1 < 3775663 / 1024000 :=
  (planar_dirichlet_eigenvalue_ratio_bounds S hAB).1

/-- **Theorem 1.1 (second bound)**: `(λ₂ + λ₃) / λ₁ < 5400747 / 1024000` (`≈ 5.2741670 < 5.2742`),
improving `5.3507` of Chen–Zheng (2011). -/
theorem planar_dirichlet_sum_eigenvalue_ratio_lt
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant) :
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000 :=
  (planar_dirichlet_eigenvalue_ratio_bounds S hAB).2

/-! ### Corollary 1.3: Improved sum-ratio bound under the planar reciprocal-gap inequality -/

private lemma certificate_sum_lt_up_to_switch
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hx_hi : S.lam2 / S.lam1 ≤ (281 / 125 : ℝ)) :
    (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000 := by
  set x : ℝ := S.lam2 / S.lam1
  rcases le_total x (189 / 125) with h0 | h0
  · obtain ⟨_, _, hsum, _⟩ := S.yang_ratio_bounds_le_start h0
    exact hsum.trans (by norm_num)
  rcases le_total x (153 / 100) with h1 | h1
  · have h := (spectrum_lt_certified_curve S (onset3Over2_excludes_all_cells
      (by simp [onset3Over2Spec, cast_mkRat_real]; linarith)
      (by simp [onset3Over2Spec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [onset3Over2Spec, cast_mkRat_real]; norm_num)
  rcases le_total x (39 / 25) with h2 | h2
  · have h := (spectrum_lt_certified_curve S (mid3Over2_excludes_all_cells
      (by simp [mid3Over2Spec, cast_mkRat_real]; linarith)
      (by simp [mid3Over2Spec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [mid3Over2Spec, cast_mkRat_real]; norm_num)
  rcases le_total x (8 / 5) with h3 | h3
  · have h := (spectrum_lt_certified_curve S (upper3Over2_excludes_all_cells
      (by simp [upper3Over2Spec, cast_mkRat_real]; linarith)
      (by simp [upper3Over2Spec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [upper3Over2Spec, cast_mkRat_real]; norm_num)
  rcases le_total x (17 / 10) with h4 | h4
  · have h := (spectrum_lt_certified_curve S (lowerQuarterFrame_excludes_all_cells
      (by simp [lowerQuarterFrameSpec, cast_mkRat_real]; linarith)
      (by simp [lowerQuarterFrameSpec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [lowerQuarterFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (9 / 5) with h5 | h5
  · have h := (spectrum_lt_certified_curve S (upperQuarterFrame_excludes_all_cells
      (by simp [upperQuarterFrameSpec, cast_mkRat_real]; linarith)
      (by simp [upperQuarterFrameSpec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [upperQuarterFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (19 / 10) with h6 | h6
  · have h := (spectrum_lt_certified_curve S (subSquareHalfFrame_excludes_all_cells
      (by simp [subSquareHalfFrameSpec, cast_mkRat_real]; linarith)
      (by simp [subSquareHalfFrameSpec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [subSquareHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x 2 with h7 | h7
  · have h := (spectrum_lt_certified_curve S (nearSquareHalfFrame_excludes_all_cells
      (by simp [nearSquareHalfFrameSpec, cast_mkRat_real]; linarith)
      (by simp [nearSquareHalfFrameSpec]; linarith))).2.2
    exact h.trans_le
      (by simp [nearSquareHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (21 / 10) with h8 | h8
  · have h := (spectrum_lt_certified_curve S (postSquareHalfFrame_excludes_all_cells
      (by simp [postSquareHalfFrameSpec]; linarith)
      (by simp [postSquareHalfFrameSpec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le
      (by simp [postSquareHalfFrameSpec, cast_mkRat_real]; norm_num)
  rcases le_total x (11 / 5) with h9 | h9
  · have h := (spectrum_lt_certified_curve S (upperHalfFrame_excludes_all_cells
      (by simp [upperHalfFrameSpec, cast_mkRat_real]; linarith)
      (by simp [upperHalfFrameSpec, cast_mkRat_real]; linarith))).2.2
    exact h.trans_le (by simp [upperHalfFrameSpec, cast_mkRat_real]; norm_num)
  · have hcurve := (spectrum_lt_certified_curve S (reciprocalSwitchUnitFrame_excludes_all_cells
      (by simp [reciprocalSwitchUnitFrameSpec, cast_mkRat_real]; linarith)
      (by simp [reciprocalSwitchUnitFrameSpec, cast_mkRat_real]; linarith))).1
    have hsum_eq : (S.lam2 + S.lam3) / S.lam1 = x + S.lam3 / S.lam1 :=
      add_div S.lam2 S.lam3 S.lam1
    have haff : x + reciprocalSwitchUnitFrameSpec.evalCurve x ≤ 1345251 / 256000 := by
      unfold IntervalSpec.evalCurve
      simp only [reciprocalSwitchUnitFrameSpec, cast_mkRat_real]
      norm_num at hx_hi ⊢
      linarith
    rw [hsum_eq]
    linarith [hcurve, haff]

/-- Lemma 5.6 (`lem:rg`) combined with rational Bessel cap `ashbaughBenguriaConstant < 367067281/144576576`
on `[281/125, ashbaughBenguriaConstant]`: under the reciprocal-gap inequality,
`(S.lam2 + S.lam3) / S.lam1 < 11360969503822 / 2162069198375 < 1345251 / 256000`. -/
private lemma reciprocal_gap_tail_lt
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant)
    (hRG : 2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1))
    (hx_lo : (281 / 125 : ℝ) ≤ S.lam2 / S.lam1) :
    (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  set a : ℝ := ashbaughBenguriaConstant - 1
  let us : ℝ := 156 / 125
  let aStar : ℝ := 222490705 / 144576576
  set u : ℝ := x - 1
  set v : ℝ := y - 1
  have hlam1 : 0 < S.lam1 := S.lam1_pos
  have hx_le_y : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 hlam1.le
  have hus_le_u : us ≤ u := by dsimp only [u, us]; linarith
  have hu_le_a : u ≤ a := by dsimp only [u, a]; linarith
  have ha_lt_star : a < aStar := by
    obtain ⟨hK, _⟩ := ashbaughBenguriaConstant_lt_rational
    dsimp only [a, aStar]
    linarith
  have hu_pos : 0 < u := by dsimp only [us] at hus_le_u; linarith
  have hv_pos : 0 < v := by dsimp only [u, v] at *; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le hu_pos hu_le_a
  have hden_star_pos : 0 < 2 * us - aStar := by dsimp only [us, aStar]; norm_num
  have hden_s_pos : 0 < 2 * us - a := by linarith
  have hden_u_pos : 0 < 2 * u - a := by linarith
  -- Normalize `S.lam1 / (S.lam2 - S.lam1)` to `1 / u` and `S.lam1 / (S.lam3 - S.lam1)` to `1 / v`
  have hterm2 : S.lam1 / (S.lam2 - S.lam1) = 1 / u := by
    have hsub2 : S.lam2 - S.lam1 = u * S.lam1 := by
      dsimp only [u, x]; field_simp [hlam1.ne']
    rw [hsub2]
    field_simp [hlam1.ne', hu_pos.ne']
  have hterm3 : S.lam1 / (S.lam3 - S.lam1) = 1 / v := by
    have hsub3 : S.lam3 - S.lam1 = v * S.lam1 := by
      dsimp only [v, y]; field_simp [hlam1.ne']
    rw [hsub3]
    field_simp [hlam1.ne', hv_pos.ne']
  have hrg_uv : 2 / a ≤ 1 / u + 1 / v := by
    simpa only [a, hterm2, hterm3] using hRG
  -- Lemma 5.6(a): `v * (2 * u - a) ≤ a * u`
  have hv_bound : v * (2 * u - a) ≤ a * u := by
    have hdiff : (2 * u - a) / (a * u) ≤ 1 / v := by
      have hid : (2 * u - a) / (a * u) = 2 / a - 1 / u := by
        field_simp [ha_pos.ne', hu_pos.ne']
      linarith [hrg_uv, hid]
    have hmul_pos : 0 < v * (a * u) := mul_pos hv_pos (mul_pos ha_pos hu_pos)
    have hscaled := mul_le_mul_of_nonneg_left hdiff hmul_pos.le
    have hL : v * (a * u) * ((2 * u - a) / (a * u)) = v * (2 * u - a) := by
      field_simp [(mul_pos ha_pos hu_pos).ne']
    have hR : v * (a * u) * (1 / v) = a * u := by
      field_simp [hv_pos.ne']
    linarith
  have huv_le : u + v ≤ 2 * u ^ 2 / (2 * u - a) := by
    rw [le_div_iff₀ hden_u_pos]
    have hid : (u + v) * (2 * u - a) = 2 * u ^ 2 - a * u + v * (2 * u - a) := by ring
    linarith
  -- Lemma 5.6(b): `2 * u^2 / (2 * u - a) ≤ 2 * us^2 / (2 * us - a)` on `[us, a]`
  have hmono_x : 2 * u ^ 2 / (2 * u - a) ≤ 2 * us ^ 2 / (2 * us - a) := by
    rw [div_le_div_iff₀ hden_u_pos hden_s_pos]
    have hpoly :
        2 * us ^ 2 * (2 * u - a) - 2 * u ^ 2 * (2 * us - a) =
          2 * (u - us) * (u * (a - us) + us * (a - u)) := by ring
    have h1 : 0 ≤ u - us := sub_nonneg.mpr hus_le_u
    have h2 : 0 ≤ a - u := sub_nonneg.mpr hu_le_a
    have h3 : 0 ≤ a - us := by linarith
    have h4 : 0 ≤ u * (a - us) + us * (a - u) :=
      add_nonneg (mul_nonneg hu_pos.le h3) (mul_nonneg (by dsimp only [us]; norm_num) h2)
    have h5 : 0 ≤ 2 * (u - us) * (u * (a - us) + us * (a - u)) :=
      mul_nonneg (by linarith) h4
    linarith
  -- Lemma 5.6(c): `2 * us^2 / (2 * us - a) < 2 * us^2 / (2 * us - aStar)`
  have hmono_a : 2 * us ^ 2 / (2 * us - a) < 2 * us ^ 2 / (2 * us - aStar) :=
    div_lt_div_of_pos_left (by dsimp only [us]; norm_num) hden_star_pos (by linarith)
  have hnum : 2 + 2 * us ^ 2 / (2 * us - aStar) < 1345251 / 256000 := by
    dsimp only [us, aStar]
    norm_num
  have hsum_eq : (S.lam2 + S.lam3) / S.lam1 = 2 + (u + v) := by
    rw [add_div S.lam2 S.lam3 S.lam1]
    dsimp only [u, v, x, y]
    ring
  rw [hsum_eq]
  linarith [huv_le, hmono_x, hmono_a, hnum]

/-- **Corollary 1.3 (`cor:rg`, strict form)**: Under the Ashbaugh–Benguria inequality and the
planar reciprocal-gap inequality (Li–Tang–Zhang 2026 preprint),
`(S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000` (`≈ 5.2548867 < 5.2549`). -/
theorem planar_dirichlet_reciprocal_gap_sum_ratio_lt
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant)
    (hRG : 2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1)) :
    (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000 := by
  rcases le_total (S.lam2 / S.lam1) (281 / 125) with hle | hge
  · exact certificate_sum_lt_up_to_switch S hle
  · exact reciprocal_gap_tail_lt S hAB hRG hge

/-- **Corollary 1.3 (`cor:rg`, non-strict form matching `main.tex` display)**:
`(S.lam2 + S.lam3) / S.lam1 ≤ 1345251 / 256000`. -/
theorem planar_dirichlet_reciprocal_gap_sum_ratio_le
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant)
    (hRG : 2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1)) :
    (S.lam2 + S.lam3) / S.lam1 ≤ 1345251 / 256000 :=
  (planar_dirichlet_reciprocal_gap_sum_ratio_lt S hAB hRG).le

end

end TruthMines.DirichletEigenvalueRatioBounds
