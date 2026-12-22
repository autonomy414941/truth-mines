module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.BlackHoleUniqueness.BoyerLindquistCurvature

/-!
# Horizon Weyl Trace 1-Jets, Calabi–Hartman `C² ⟹ C^∞` Bootstrap, and Equatorial Reflection

Establishes three foundational ingredients for unmarked local non-isometry across `S²`:

1. **Horizon 1-Jets of Algebraic Weyl Trace Scalars (`dek_curvatureTrace_horizon_eq_kerr`,
   `dek_curvatureTrace_horizon_universal`)**:
   Pulls back the closed-form Boyer–Lindquist evaluations of `ℐ₂, ℐ₃, (1/2) ℐ₂² - ℐ₄` to
   `extremalKerrMetric4 a₀`, extends across `r = 0` by `C^∞` regularity, and uses the `O(s²)`
   multipole remainder of `dekScaledMetric4` to show that for every truncation `(N, q)` and every
   `x = (v, 0, y, φ) ∈ nhekHorizon4`, `curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)` and
   all four of its first partial derivatives agree at `r = 0` with `extremalKerrMetric4 a₀`.
2. **Calabi–Hartman `C² ⟹ C^∞` Smoothness Bootstrap (`contDiffOn_top_of_isLocalIsometry4`)**:
   Any unmarked local `C^k` (`2 ≤ k ≤ ∞`) diffeomorphism-isometry between `C^∞` pseudo-Riemannian
   metrics on open subsets of `ℝ⁴` is `C^∞`.
3. **Cylindrical Equatorial-Reflection Pullback (`equatorialReflect4_pullback_dek`)**:
   Equatorial reflection `(v, r, y, φ) ↦ (v, r, -y, φ)` pulls back the parity-flipped multipole
   metric `parityFlipMultipoles q` (`q'_n = (-1)^n q_n`) to `q`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Horizon 1-jets of `curvatureTrace4` across all multipole sequences `(N, q)` -/

/-- Smoothness (`C^∞`) of `curvatureTrace4 m g` on any open domain where `g` is `C^∞` with
everywhere-nonvanishing determinant. -/
lemma contDiffOn_curvatureTrace4 (m : ℕ) {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (curvatureTrace4 m g) Ω := by
  have hinv : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ a b) Ω := by
    intro a b x hx
    exact (contDiffAt_matrix_inv_entry4
      (fun p q => (hg p q).contDiffAt (hΩ.mem_nhds hx))
      (hdet x hx) a b).contDiffWithinAt
  have hM : ∀ p q : Fin 4 × Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => mixedRiemannMat4 g x p q) Ω := fun p q => by
    unfold mixedRiemannMat4
    exact contDiffOn_const.mul (ContDiffOn.sum fun σ _ =>
      (hinv p.2 σ).mul (contDiffOn_riemann4 hΩ hg hdet p.1 σ q.1 q.2))
  have hpow : ∀ k : ℕ, ∀ p q : Fin 4 × Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (mixedRiemannMat4 g x ^ k) p q) Ω := by
    intro k
    induction k with
    | zero =>
        intro p q
        have hc : (fun x : Vec4 => ((1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q)) =
            fun _ => (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q := rfl
        simpa [pow_zero] using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun _ : Vec4 => (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q) Ω)
    | succ k ih =>
        intro p q
        have heq : (fun x => (mixedRiemannMat4 g x ^ (k + 1)) p q) =
            fun x => ∑ r : Fin 4 × Fin 4,
              (mixedRiemannMat4 g x ^ k) p r * mixedRiemannMat4 g x r q := by
          ext x; simp [pow_succ, Matrix.mul_apply]
        rw [heq]
        exact ContDiffOn.sum fun r _ => (ih p r).mul (hM r q)
  unfold curvatureTrace4
  have htr : (fun x => (mixedRiemannMat4 g x ^ m).trace) =
      fun x => ∑ p : Fin 4 × Fin 4, (mixedRiemannMat4 g x ^ m) p p := rfl
  rw [htr]
  exact ContDiffOn.sum fun p _ => hpow m p p

private lemma contDiffOn_standardIngoingEFExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => standardIngoingEFExtremalKerrMetric4 a₀ z μ ν)
      (blExtremalKerrDomain4 a₀) := by
  have hSig_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 ≠ 0 := by
    intro z hz
    have hR : 0 < z 1 := lt_trans ha₀ hz.1
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hR, sq_nonneg (a₀ * z 2)])
  have hOm_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, 1 - (z 2) ^ 2 ≠ 0 :=
    fun _ hz => ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hz.2)
  have cR := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 (blExtremalKerrDomain4 a₀)
  have cy := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 (blExtremalKerrDomain4 a₀)
  have cSig : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2)
      (blExtremalKerrDomain4 a₀) := (cR.pow 2).add (contDiffOn_const.mul (cy.pow 2))
  have cDel : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1 - a₀) ^ 2)
      (blExtremalKerrDomain4 a₀) := (cR.sub contDiffOn_const).pow 2
  have cOm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 - (z 2) ^ 2)
      (blExtremalKerrDomain4 a₀) := contDiffOn_const.sub (cy.pow 2)
  fin_cases μ <;> fin_cases ν <;>
    simp only [standardIngoingEFExtremalKerrMetric4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact (contDiffOn_const.sub ((contDiffOn_const.mul cR).div cSig hSig_ne)).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul cR).mul cOm).div cSig hSig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul cOm
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact cSig.div cOm hOm_ne
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul cR).mul cOm).div cSig hSig_ne
  · exact contDiffOn_const.mul cOm
  · exact contDiffOn_const
  · exact (cOm.mul ((((cR.pow 2).add contDiffOn_const).pow 2).sub
      ((cDel.mul contDiffOn_const).mul cOm))).div cSig hSig_ne

/-- Closed-form exterior (`0 < x 1`, `|x 2| < 1`) evaluation of `curvatureTrace4` (`m = 2, 3` and
`(1/2) ℐ₂² - ℐ₄`) on `extremalKerrMetric4 a₀`, obtained by pulling back
`curvatureTrace4_boyerLindquistExtremalKerr` across `blToIngoingEF4` and
`efExtremalKerrCoordMap4`. -/
private lemma curvatureTrace4_extremalKerr_pos {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : Vec4} (hx_pos : 0 < x 1) (hx_y : |x 2| < 1) :
    let α := kerrWeylAlpha a₀ (a₀ + x 1) (x 2)
    let β := kerrWeylBeta a₀ (a₀ + x 1) (x 2)
    curvatureTrace4 2 (extremalKerrMetric4 a₀) x = 12 * (α ^ 2 - β ^ 2) ∧
    curvatureTrace4 3 (extremalKerrMetric4 a₀) x =
      12 * (α ^ 3 - 3 * α * β ^ 2) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 (extremalKerrMetric4 a₀) x) ^ 2 -
      curvatureTrace4 4 (extremalKerrMetric4 a₀) x =
      36 * a₀ ^ 4 / ((a₀ + x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2) ^ 6 := by
  dsimp only
  let U_pos : Set Vec4 := {u : Vec4 | 0 < u 1 ∧ |u 2| < 1}
  have hU_open : IsOpen U_pos :=
    (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
      (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
  have hx_U : x ∈ U_pos := ⟨hx_pos, hx_y⟩
  have hU_sub_dek : U_pos ⊆ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) := by
    intro u ⟨hu1, hu2⟩
    refine ⟨hu2, ?_⟩
    rw [← dekBs_eq_distortedExtremalKerrB,
      (dekZero_helpers a₀ (u 1) (u 2)).2.2.2.2.2.2.2.2.2.1]
    have hap : 0 < a₀ + u 1 := by linarith
    nlinarith [sq_pos_of_pos hap, sq_nonneg (a₀ * u 2)]
  have hmaps_ef : MapsTo (efExtremalKerrCoordMap4 a₀) U_pos (blExtremalKerrDomain4 a₀) := by
    intro u ⟨hu1, hu2⟩
    refine ⟨?_, ?_⟩
    · simp only [efExtremalKerrCoordMap4, mkVec4_one]; linarith
    · simpa [efExtremalKerrCoordMap4, mkVec4_two] using hu2
  let w : Vec4 := efExtremalKerrCoordMap4 a₀ x
  have hw : w ∈ blExtremalKerrDomain4 a₀ := hmaps_ef hx_U
  have hsub_w : w 1 - a₀ ≠ 0 := ne_of_gt (sub_pos.mpr hw.1)
  let z : Vec4 := mkVec4
    (w 0 - (w 1 + 2 * a₀ * Real.log (w 1 - a₀) - 2 * a₀ ^ 2 / (w 1 - a₀)))
    (w 1) (w 2)
    (w 3 + a₀ / (w 1 - a₀))
  have hz : z ∈ blExtremalKerrDomain4 a₀ := by
    refine ⟨?_, ?_⟩
    · simpa [z, mkVec4_one] using hw.1
    · simpa [z, mkVec4_two] using hw.2
  have hbl_z : blToIngoingEF4 a₀ z = w := by
    ext i; fin_cases i <;>
      (simp [blToIngoingEF4, z, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]; try ring)
  have hz1 : z 1 = a₀ + x 1 := by simp [z, w, efExtremalKerrCoordMap4]
  have hz2 : z 2 = x 2 := by simp [z, w, efExtremalKerrCoordMap4]
  have hvac_kerr := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hJ_ef : IsUnit (jacobianMat4 (efExtremalKerrCoordMap4 a₀) x).det := by
    rw [det_jacobianMat4_efExtremalKerrCoordMap4]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (by positivity))
  have hG_w : IsUnit (standardIngoingEFExtremalKerrMetric4 a₀ w).det := by
    have hk_det : (extremalKerrMetric4 a₀ x).det ≠ 0 :=
      ne_of_lt (hvac_kerr.lorentzian x (hU_sub_dek hx_U)).det_neg
    rw [← extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hx_U)] at hk_det
    unfold pullbackSym2_4 at hk_det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hk_det
    exact isUnit_iff_ne_zero.mpr fun h0 => hk_det (by rw [h0]; ring)
  have hJ_bl : IsUnit (jacobianMat4 (blToIngoingEF4 a₀) z).det := by
    rw [det_jacobianMat4_blToIngoingEF4 hz]; exact isUnit_one
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have htr_eq : ∀ m : ℕ,
      curvatureTrace4 m (extremalKerrMetric4 a₀) x =
        curvatureTrace4 m (boyerLindquistExtremalKerrMetric4 a₀) z := by
    intro m
    have hcongr_ef :
        curvatureTrace4 m (extremalKerrMetric4 a₀) x =
          curvatureTrace4 m (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) x := by
      have hev : extremalKerrMetric4 a₀ =ᶠ[𝓝 x]
          pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀) := by
        filter_upwards [hU_open.mem_nhds hx_U] with u hu
        exact (extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hu)).symm
      -- Equal on open `U_pos`: all Christoffel, Riemann, and curvatureTrace4 values agree at `x`
      have hchr : ∀ σ μ ν, (fun u => christoffel4 (extremalKerrMetric4 a₀) u σ μ ν) =ᶠ[𝓝 x]
          (fun u => christoffel4 (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) u σ μ ν) := by
        intro σ μ ν
        filter_upwards [hU_open.mem_nhds hx_U] with u hu
        unfold christoffel4
        have hg_at : extremalKerrMetric4 a₀ u =
            pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
              (standardIngoingEFExtremalKerrMetric4 a₀) u :=
          (extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hu)).symm
        rw [hg_at]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hpd : ∀ a b c : Fin 4,
            pderiv4 a (fun q => extremalKerrMetric4 a₀ q b c) u =
              pderiv4 a (fun q => pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
                (standardIngoingEFExtremalKerrMetric4 a₀) q b c) u := fun a b c => by
          refine pderiv4_eq_of_eventuallyEq ?_ a
          filter_upwards [hU_open.mem_nhds hu] with q hq
          exact congr_fun (congr_fun
            (extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hq)).symm b) c
        rw [hpd μ ν ρ, hpd ν μ ρ, hpd ρ μ ν]
      have hM_eq : mixedRiemannMat4 (extremalKerrMetric4 a₀) x =
          mixedRiemannMat4 (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) x := by
        ext ⟨α', β'⟩ ⟨μ', ν'⟩
        unfold mixedRiemannMat4
        rw [(extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hx_U)).symm]
        congr 1; refine Finset.sum_congr rfl fun σ' _ => ?_
        congr 1
        unfold riemann4
        rw [pderiv4_eq_of_eventuallyEq (hchr α' ν' σ') μ',
          pderiv4_eq_of_eventuallyEq (hchr α' μ' σ') ν']
        congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
        have h1 : christoffel4 (extremalKerrMetric4 a₀) x α' μ' lam = _ := (hchr α' μ' lam).self_of_nhds
        have h2 : christoffel4 (extremalKerrMetric4 a₀) x lam ν' σ' = _ := (hchr lam ν' σ').self_of_nhds
        have h3 : christoffel4 (extremalKerrMetric4 a₀) x α' ν' lam = _ := (hchr α' ν' lam).self_of_nhds
        have h4 : christoffel4 (extremalKerrMetric4 a₀) x lam μ' σ' = _ := (hchr lam μ' σ').self_of_nhds
        dsimp only; rw [h1, h2, h3, h4]
      unfold curvatureTrace4
      rw [hM_eq]
    have hcongr_bl :
        curvatureTrace4 m (boyerLindquistExtremalKerrMetric4 a₀) z =
          curvatureTrace4 m (pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) z := by
      have hchr : ∀ σ μ ν, (fun u => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) u σ μ ν) =ᶠ[𝓝 z]
          (fun u => christoffel4 (pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) u σ μ ν) := by
        intro σ μ ν
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with u hu
        unfold christoffel4
        rw [(boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hu).symm]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hpd : ∀ a b c : Fin 4,
            pderiv4 a (fun q => boyerLindquistExtremalKerrMetric4 a₀ q b c) u =
              pderiv4 a (fun q => pullbackSym2_4 (blToIngoingEF4 a₀)
                (standardIngoingEFExtremalKerrMetric4 a₀) q b c) u := fun a b c => by
          refine pderiv4_eq_of_eventuallyEq ?_ a
          filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hu] with q hq
          exact congr_fun (congr_fun
            (boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hq).symm b) c
        rw [hpd μ ν ρ, hpd ν μ ρ, hpd ρ μ ν]
      have hM_eq : mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z =
          mixedRiemannMat4 (pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) z := by
        ext ⟨α', β'⟩ ⟨μ', ν'⟩
        unfold mixedRiemannMat4
        rw [(boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hz).symm]
        congr 1; refine Finset.sum_congr rfl fun σ' _ => ?_
        congr 1
        unfold riemann4
        rw [pderiv4_eq_of_eventuallyEq (hchr α' ν' σ') μ',
          pderiv4_eq_of_eventuallyEq (hchr α' μ' σ') ν']
        congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
        have h1 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z α' μ' lam = _ := (hchr α' μ' lam).self_of_nhds
        have h2 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z lam ν' σ' = _ := (hchr lam ν' σ').self_of_nhds
        have h3 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z α' ν' lam = _ := (hchr α' ν' lam).self_of_nhds
        have h4 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z lam μ' σ' = _ := (hchr lam μ' σ').self_of_nhds
        dsimp only; rw [h1, h2, h3, h4]
      unfold curvatureTrace4
      rw [hM_eq]
    rw [hcongr_ef, hcongr_bl,
      curvatureTrace4_pullback_on m hU_open (isOpen_blExtremalKerrDomain4 a₀) hmaps_ef
        ((contDiff_efExtremalKerrCoordMap4 a₀).contDiffOn.of_le h3top)
        (fun p q => (contDiffOn_standardIngoingEFExtremalKerrMetric4 ha₀ p q).of_le h2top)
        (fun u _ => isSymm_standardIngoingEFExtremalKerrMetric4 a₀ u)
        hx_U hJ_ef hG_w,
      curvatureTrace4_pullback_on m (isOpen_blExtremalKerrDomain4 a₀)
        (isOpen_blExtremalKerrDomain4 a₀)
        (fun u hu => ⟨by simpa [blToIngoingEF4] using hu.1, by simpa [blToIngoingEF4] using hu.2⟩)
        ((contDiffOn_blToIngoingEF4 a₀).of_le h3top)
        (fun p q => (contDiffOn_standardIngoingEFExtremalKerrMetric4 ha₀ p q).of_le h2top)
        (fun u _ => isSymm_standardIngoingEFExtremalKerrMetric4 a₀ u)
        hz hJ_bl (by rwa [hbl_z]),
      hbl_z]
  obtain ⟨h2, h3, h4⟩ := curvatureTrace4_boyerLindquistExtremalKerr ha₀ hz
  dsimp only at h2 h3 h4
  rw [hz1, hz2] at h2 h3 h4
  exact ⟨by rw [htr_eq 2, h2], by rw [htr_eq 3, h3], by rw [htr_eq 2, htr_eq 4, h4]⟩

/-- Two 1D differentiable functions at `0` that agree on `Ioi 0` have identical value and
derivative at `0`. -/
private lemma eq_and_deriv_eq_of_eqOn_Ioi {f g : ℝ → ℝ} {df dg : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (heq : ∀ t : ℝ, 0 < t → f t = g t) :
    f 0 = g 0 ∧ df = dg := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hft : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgt : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
    refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq t ht).symm
  have h0 : f 0 = g 0 := tendsto_nhds_unique hft hgt
  have hfw : HasDerivWithinAt f df (Ioi 0) 0 := hf.hasDerivWithinAt
  have hgw : HasDerivWithinAt f dg (Ioi 0) 0 :=
    hg.hasDerivWithinAt.congr (fun t ht => heq t ht) h0
  have hlin := congr_arg (fun L : ℝ →L[ℝ] ℝ => L 1)
    ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hfw hgw)
  exact ⟨h0, by simpa using hlin⟩

/-! #### 1.1 `O(s²)` parameter-spacetime congruence `SqParamEqOn` for `dekScaledMetric4` -/

/-- Two parameter-spacetime functions `F₁, F₂ : ℝ → Vec4 → ℝ` agree up to a smooth `O(s²)`
remainder on `Ioo (-δ) δ ×ˢ Ω`. -/
private def SqParamEqOn (δ : ℝ) (Ω : Set Vec4) (F₁ F₂ : ℝ → Vec4 → ℝ) : Prop :=
  (ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F₁ p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F₂ p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)) ∧
  ∃ H : ℝ × Vec4 → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) H (Ioo (-δ) δ ×ˢ Ω) ∧
    ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, F₁ p.1 p.2 - F₂ p.1 p.2 = p.1 ^ 2 * H p

private lemma sqParamEqOn_refl {δ : ℝ} {Ω : Set Vec4} {F : ℝ → Vec4 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)) :
    SqParamEqOn δ Ω F F :=
  ⟨hF, hF, fun _ => 0, contDiffOn_const, fun _ _ => by simp⟩

private lemma sqParamEqOn_add {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂) :
    SqParamEqOn δ Ω (fun s z => A₁ s z + B₁ s z) (fun s z => A₂ s z + B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.add hB1, hA2.add hB2, fun p => HA p + HB p, hHA.add hHB, fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp; linarith

private lemma sqParamEqOn_sub {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂) :
    SqParamEqOn δ Ω (fun s z => A₁ s z - B₁ s z) (fun s z => A₂ s z - B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.sub hB1, hA2.sub hB2, fun p => HA p - HB p, hHA.sub hHB, fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp; linarith

private lemma sqParamEqOn_mul {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂) :
    SqParamEqOn δ Ω (fun s z => A₁ s z * B₁ s z) (fun s z => A₂ s z * B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.mul hB1, hA2.mul hB2,
    fun p => HA p * B₁ p.1 p.2 + A₂ p.1 p.2 * HB p,
    (hHA.mul hB1).add (hA2.mul hHB), fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp
  calc
    A₁ p.1 p.2 * B₁ p.1 p.2 - A₂ p.1 p.2 * B₂ p.1 p.2
      = (A₁ p.1 p.2 - A₂ p.1 p.2) * B₁ p.1 p.2 +
        A₂ p.1 p.2 * (B₁ p.1 p.2 - B₂ p.1 p.2) := by ring
    _ = p.1 ^ 2 * (HA p * B₁ p.1 p.2 + A₂ p.1 p.2 * HB p) := by rw [h1, h2]; ring

private lemma sqParamEqOn_sum {ι : Type*} (s : Finset ι) {δ : ℝ} {Ω : Set Vec4}
    {A₁ A₂ : ι → ℝ → Vec4 → ℝ}
    (h : ∀ i ∈ s, SqParamEqOn δ Ω (A₁ i) (A₂ i)) :
    SqParamEqOn δ Ω (fun t z => ∑ i ∈ s, A₁ i t z) (fun t z => ∑ i ∈ s, A₂ i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using sqParamEqOn_refl (δ := δ) (Ω := Ω) (F := fun _ _ => (0 : ℝ)) contDiffOn_const
  | @insert a s' ha ih =>
      have h' := sqParamEqOn_add (h a (Finset.mem_insert_self a s'))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h'

private lemma sqParamEqOn_div {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂)
    (hB₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, B₁ p.1 p.2 ≠ 0)
    (hB₂_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, B₂ p.1 p.2 ≠ 0) :
    SqParamEqOn δ Ω (fun s z => A₁ s z / B₁ s z) (fun s z => A₂ s z / B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.div hB1 hB₁_ne, hA2.div hB2 hB₂_ne,
    fun p => (HA p * B₂ p.1 p.2 - A₂ p.1 p.2 * HB p) / (B₁ p.1 p.2 * B₂ p.1 p.2),
    ((hHA.mul hB2).sub (hA2.mul hHB)).div (hB1.mul hB2)
      (fun p hp => mul_ne_zero (hB₁_ne p hp) (hB₂_ne p hp)),
    fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp
  have hb1 := hB₁_ne p hp; have hb2 := hB₂_ne p hp
  rw [div_sub_div _ _ hb1 hb2]
  have hnum : A₁ p.1 p.2 * B₂ p.1 p.2 - B₁ p.1 p.2 * A₂ p.1 p.2 =
      p.1 ^ 2 * (HA p * B₂ p.1 p.2 - A₂ p.1 p.2 * HB p) := by
    linear_combination B₂ p.1 p.2 * h1 - A₂ p.1 p.2 * h2
  rw [hnum, mul_div_assoc]

private lemma sqParamEqOn_pderiv4 {δ : ℝ} {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {F₁ F₂ : ℝ → Vec4 → ℝ} (hF : SqParamEqOn δ Ω F₁ F₂) (α : Fin 4) :
    SqParamEqOn δ Ω (fun s z => pderiv4 α (F₁ s) z) (fun s z => pderiv4 α (F₂ s) z) := by
  rcases hF with ⟨hF1, hF2, H, hH, hFeq⟩
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have hU_open : IsOpen U := isOpen_Ioo.prod hΩ
  have hpd_param : ∀ G : ℝ × Vec4 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) G U →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => pderiv4 α (fun z => G (p.1, z)) p.2) U := by
    intro G hG
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ G) U :=
      hG.fderiv_of_isOpen hU_open (by simp)
    have hclm : ContDiff ℝ (⊤ : ℕ∞)
        (fun L : (ℝ × Vec4) →L[ℝ] ℝ => L ((0 : ℝ), basisVec4 α)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 α)).contDiff
    refine (hclm.comp_contDiffOn hdf).congr fun ⟨s, z⟩ hsz => ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply, pderiv4]
    have hd : DifferentiableAt ℝ G (s, z) :=
      (hG.contDiffAt (hU_open.mem_nhds hsz)).differentiableAt (by simp)
    have hslice := (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have hcomp := HasFDerivAt.comp z hd.hasFDerivAt hslice
    change fderiv ℝ (G ∘ fun w : Vec4 => (s, w)) z (basisVec4 α) = _
    rw [hcomp.fderiv]; rfl
  refine ⟨hpd_param _ hF1, hpd_param _ hF2,
    fun p => pderiv4 α (fun z => H (p.1, z)) p.2, hpd_param H hH, fun ⟨s, z⟩ hsz => ?_⟩
  dsimp only
  have hs : s ∈ Ioo (-δ) δ := hsz.1
  have hz : z ∈ Ω := hsz.2
  have hd1 : DifferentiableAt ℝ (F₁ s) z :=
    ((hF1.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hs, hw⟩).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (F₂ s) z :=
    ((hF2.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hs, hw⟩).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hdH : DifferentiableAt ℝ (fun w => H (s, w)) z :=
    ((hH.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hs, hw⟩).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  rw [← pderiv4_sub hd1 hd2 α]
  have hev : (fun w => F₁ s w - F₂ s w) =ᶠ[𝓝 z] (fun w => s ^ 2 * H (s, w)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hFeq (s, w) ⟨hs, hw⟩
  rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_const_mul hdH (s ^ 2) α]

private lemma sqParamEqOn_curvatureTrace4 (m : ℕ) {δ : ℝ} {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {G₁ G₂ : ℝ → Sym2Field4}
    (hG : ∀ μ ν : Fin 4, SqParamEqOn δ Ω (fun s z => G₁ s z μ ν) (fun s z => G₂ s z μ ν))
    (hdet₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, (G₁ p.1 p.2).det ≠ 0)
    (hdet₂ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, (G₂ p.1 p.2).det ≠ 0) :
    SqParamEqOn δ Ω (fun s z => curvatureTrace4 m (G₁ s) z)
      (fun s z => curvatureTrace4 m (G₂ s) z) := by
  have hdet_mat : ∀ {M₁ M₂ : ℝ → Vec4 → Matrix (Fin 4) (Fin 4) ℝ},
      (∀ a b : Fin 4, SqParamEqOn δ Ω (fun s z => M₁ s z a b) (fun s z => M₂ s z a b)) →
      SqParamEqOn δ Ω (fun s z => (M₁ s z).det) (fun s z => (M₂ s z).det) := by
    intro M₁ M₂ hM
    have heq : ∀ M : ℝ → Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
        (fun s z => (M s z).det) =
          fun s z => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (M s z (σ 0) 0 * M s z (σ 1) 1 * M s z (σ 2) 2 * M s z (σ 3) 3) := by
      intro M; ext s z
      simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
    rw [heq M₁, heq M₂]
    refine sqParamEqOn_sum Finset.univ fun σ _ => ?_
    exact sqParamEqOn_mul (sqParamEqOn_refl contDiffOn_const)
      (sqParamEqOn_mul
        (sqParamEqOn_mul (sqParamEqOn_mul (hM (σ 0) 0) (hM (σ 1) 1)) (hM (σ 2) 2))
        (hM (σ 3) 3))
  have hinv : ∀ a b : Fin 4,
      SqParamEqOn δ Ω (fun s z => (G₁ s z)⁻¹ a b) (fun s z => (G₂ s z)⁻¹ a b) := by
    intro a b
    have heq : ∀ G : ℝ → Sym2Field4,
        (fun s z => (G s z)⁻¹ a b) =
          fun s z => ((G s z).updateRow b (Pi.single a 1)).det / (G s z).det := by
      intro G; ext s z
      simp [Matrix.inv_def, Matrix.adjugate_apply, div_eq_inv_mul]
    rw [heq G₁, heq G₂]
    refine sqParamEqOn_div (hdet_mat fun i j => ?_) (hdet_mat hG) hdet₁ hdet₂
    by_cases hi : i = b
    · subst hi; simp only [Matrix.updateRow_self]; exact sqParamEqOn_refl contDiffOn_const
    · simp only [Matrix.updateRow_ne hi]; exact hG i j
  have hchr : ∀ σ μ ν : Fin 4,
      SqParamEqOn δ Ω (fun s z => christoffel4 (G₁ s) z σ μ ν)
        (fun s z => christoffel4 (G₂ s) z σ μ ν) := by
    intro σ μ ν
    unfold christoffel4
    refine sqParamEqOn_mul (sqParamEqOn_refl contDiffOn_const)
      (sqParamEqOn_sum Finset.univ fun ρ _ => ?_)
    exact sqParamEqOn_mul (hinv σ ρ)
      (sqParamEqOn_sub
        (sqParamEqOn_add (sqParamEqOn_pderiv4 hΩ (hG ν ρ) μ)
          (sqParamEqOn_pderiv4 hΩ (hG μ ρ) ν))
        (sqParamEqOn_pderiv4 hΩ (hG μ ν) ρ))
  have hriem : ∀ σ ρ μ ν : Fin 4,
      SqParamEqOn δ Ω (fun s z => riemann4 (G₁ s) z σ ρ μ ν)
        (fun s z => riemann4 (G₂ s) z σ ρ μ ν) := by
    intro σ ρ μ ν
    unfold riemann4
    refine sqParamEqOn_add
      (sqParamEqOn_sub (sqParamEqOn_pderiv4 hΩ (hchr σ ν ρ) μ)
        (sqParamEqOn_pderiv4 hΩ (hchr σ μ ρ) ν))
      (sqParamEqOn_sum Finset.univ fun lam _ =>
        sqParamEqOn_sub (sqParamEqOn_mul (hchr σ μ lam) (hchr lam ν ρ))
          (sqParamEqOn_mul (hchr σ ν lam) (hchr lam μ ρ)))
  have hM : ∀ p q : Fin 4 × Fin 4,
      SqParamEqOn δ Ω (fun s z => mixedRiemannMat4 (G₁ s) z p q)
        (fun s z => mixedRiemannMat4 (G₂ s) z p q) := by
    intro p q
    unfold mixedRiemannMat4
    exact sqParamEqOn_mul (sqParamEqOn_refl contDiffOn_const)
      (sqParamEqOn_sum Finset.univ fun σ _ =>
        sqParamEqOn_mul (hinv p.2 σ) (hriem p.1 σ q.1 q.2))
  have hpow : ∀ k : ℕ, ∀ p q : Fin 4 × Fin 4,
      SqParamEqOn δ Ω (fun s z => (mixedRiemannMat4 (G₁ s) z ^ k) p q)
        (fun s z => (mixedRiemannMat4 (G₂ s) z ^ k) p q) := by
    intro k
    induction k with
    | zero =>
        intro p q
        simpa [pow_zero] using sqParamEqOn_refl (δ := δ) (Ω := Ω)
          (F := fun _ _ => (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q) contDiffOn_const
    | succ k ih =>
        intro p q
        have heq : ∀ G : ℝ → Sym2Field4,
            (fun s z => (mixedRiemannMat4 (G s) z ^ (k + 1)) p q) =
              fun s z => ∑ r : Fin 4 × Fin 4,
                (mixedRiemannMat4 (G s) z ^ k) p r * mixedRiemannMat4 (G s) z r q := by
          intro G; ext s z; simp [pow_succ, Matrix.mul_apply]
        rw [heq G₁, heq G₂]
        exact sqParamEqOn_sum Finset.univ fun r _ => sqParamEqOn_mul (ih p r) (hM r q)
  unfold curvatureTrace4
  have htr : ∀ G : ℝ → Sym2Field4,
      (fun s z => (mixedRiemannMat4 (G s) z ^ m).trace) =
        fun s z => ∑ p : Fin 4 × Fin 4, (mixedRiemannMat4 (G s) z ^ m) p p := fun _ => rfl
  rw [htr G₁, htr G₂]
  exact sqParamEqOn_sum Finset.univ fun p _ => hpow m p p

private lemma sqParamEqOn_dekDen {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4}
    (hBs₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < dekBs a₀ N q (p.1 * (p.2 1)) (p.2 2))
    (hBs₀ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2) :
    SqParamEqOn δ Ω (fun s z => dekEUs N q (s * z 1) (z 2))
      (fun s z => dekEUs 2 (fun _ => 0) (s * z 1) (z 2)) ∧
    SqParamEqOn δ Ω (fun s z => dekEVs N q (s * z 1) (z 2))
      (fun s z => dekEVs 2 (fun _ => 0) (s * z 1) (z 2)) ∧
    SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)) ∧
    (∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0) ∧
    (∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have sqEUs : SqParamEqOn δ Ω (fun s z => dekEUs N q (s * z 1) (z 2))
      (fun s z => dekEUs 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨c2d (contDiff_dekEUs N q), c2d (contDiff_dekEUs 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2),
      (cr.pow 2).mul (c2d (contDiff_dekUp N q)), fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).1]; unfold dekEUs; ring
  have sqEVs : SqParamEqOn δ Ω (fun s z => dekEVs N q (s * z 1) (z 2))
      (fun s z => dekEVs 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨c2d (contDiff_dekEVs N q), c2d (contDiff_dekEVs 2 (fun _ => 0)),
      fun p => p.1 ^ 2 * (p.2 1) ^ 4 * dekVp N q (p.1 * (p.2 1)) (p.2 2),
      ((cs.pow 2).mul (cr.pow 4)).mul (c2d (contDiff_dekVp N q)), fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.1]; unfold dekEVs; ring
  have sqBs : SqParamEqOn δ Ω (fun s z => dekBs a₀ N q (s * z 1) (z 2))
      (fun s z => dekBs a₀ 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨c2d (contDiff_dekBs a₀ N q), c2d (contDiff_dekBs a₀ 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * dekDB a₀ N q (p.1 * (p.2 1)) (p.2 2),
      (cr.pow 2).mul (c2d (contDiff_dekDB a₀ N q)), fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.1]; unfold dekBs; ring
  refine ⟨sqEUs, sqEVs, sqParamEqOn_mul sqEUs sqBs,
    fun p hp => ne_of_gt (mul_pos (dekEUs_pos N q _ _) (hBs₁ p hp)),
    fun p hp => ?_⟩
  rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.2]
  exact ne_of_gt (hBs₀ p hp)

private lemma sqParamEqOn_dekScaled_row0 {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4}
    (sqDen : SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)))
    (hDen₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0)
    (hDen₀_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 0 0)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 0 0) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 0 1)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 0 1) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 0 3)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 0 3) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have cDDt := c2d (contDiff_dekDDt a₀ N q)
  have cComb := c2d (contDiff_dekCombCt a₀ N q)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.head_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have cbase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => -a₀ ^ 2 * (p.2 1) ^ 2 * (a₀ ^ 2 * ((p.2 2) ^ 4 + 6 * (p.2 2) ^ 2 - 3) +
          (4 * a₀ * (p.1 * (p.2 1)) + (p.1 * (p.2 1)) ^ 2) * ((p.2 2) ^ 2 - 1))) U :=
      ((contDiffOn_const.mul (cr.pow 2)).mul
        ((contDiffOn_const.mul (((cy.pow 4).add (contDiffOn_const.mul (cy.pow 2))).sub
          contDiffOn_const)).add (((contDiffOn_const.mul crs).add (crs.pow 2)).mul
          ((cy.pow 2).sub contDiffOn_const))))
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => a₀ ^ 2 * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * (p.2 1) ^ 4) U :=
      (contDiffOn_const.mul cDDt).mul (cr.pow 4)
    refine ⟨(cbase.add ((cs.pow 2).mul crem)).congr (fun p _ => by dsimp only; ring),
      cbase.congr (fun p _ => by
        dsimp only
        rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.1]; ring),
      fun p => a₀ ^ 2 * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * (p.2 1) ^ 4, crem, fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.1]; ring
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    refine ⟨c2d (contDiff_dekF01 a₀ N q), c2d (contDiff_dekF01 a₀ 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * (-a₀ ^ 2 * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) +
        2 * a₀ * (2 * a₀ + p.1 * (p.2 1)) * dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)),
      (cr.pow 2).mul ((contDiffOn_const.mul cDDt).add
        ((contDiffOn_const.mul (contDiffOn_const.add crs)).mul cComb)),
      fun p _ => ?_⟩
    dsimp only [dekF01]
    obtain ⟨_, _, _, _, _, _, hDDt, _, hComb, _, _⟩ := dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hComb]; ring
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have cbase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => -a₀ * (p.2 1) * ((p.2 2) ^ 2 - 1) *
          (4 * a₀ ^ 3 + a₀ ^ 2 * (p.1 * (p.2 1)) * ((p.2 2) ^ 2 + 7) +
            4 * a₀ * (p.1 * (p.2 1)) ^ 2 + (p.1 * (p.2 1)) ^ 3)) U :=
      (((contDiffOn_const.mul cr).mul ((cy.pow 2).sub contDiffOn_const)).mul
        (((contDiffOn_const.add ((contDiffOn_const.mul crs).mul
          ((cy.pow 2).add contDiffOn_const))).add (contDiffOn_const.mul (crs.pow 2))).add
          (crs.pow 3)))
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => a₀ * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * p.1 * (p.2 1) ^ 4 +
          4 * a₀ ^ 2 * (p.2 1) ^ 3 * dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)) U :=
      (((contDiffOn_const.mul cDDt).mul cs).mul (cr.pow 4)).add
        ((contDiffOn_const.mul (cr.pow 3)).mul cComb)
    refine ⟨(cbase.add ((cs.pow 2).mul crem)).congr (fun p _ => by dsimp only; ring),
      cbase.congr (fun p _ => by
        dsimp only
        obtain ⟨_, _, _, _, _, _, hDDt, _, hComb, _, _⟩ := dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
        rw [hDDt, hComb]; ring),
      _, crem, fun p _ => ?_⟩
    dsimp only
    obtain ⟨_, _, _, _, _, _, hDDt, _, hComb, _, _⟩ := dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hComb]; ring

private lemma sqParamEqOn_dekScaled_11_13 {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4}
    (sqDen : SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)))
    (hDen₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0)
    (hDen₀_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 1 1)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 1 1) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 1 3)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 1 3) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have cUp := c2d (contDiff_dekUp N q)
  have cDA3 := c2d (contDiff_dekDA3 a₀ N q)
  have cDDt := c2d (contDiff_dekDDt a₀ N q)
  have cComb := c2d (contDiff_dekCombCt a₀ N q)
  have cEUs := c2d (contDiff_dekEUs N q)
  have cF11 := c2d (contDiff_dekF11 a₀ N q)
  refine ⟨?_, ?_⟩
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    refine ⟨(cs.pow 2).mul cF11, (cs.pow 2).mul (c2d (contDiff_dekF11 a₀ 2 (fun _ => 0))),
      fun p => dekF11 a₀ N q (p.1 * (p.2 1)) (p.2 2), cF11, fun p _ => ?_⟩
    dsimp only
    obtain ⟨_, _, hUp, hVp, hDB, _, hDDt, hDA3, hComb, _, _⟩ :=
      dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    have hF11_0 : dekF11 a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) = 0 := by
      unfold dekF11; rw [hDDt, hDA3, hDB, hVp, hComb, hUp]; ring
    rw [hF11_0]; ring
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 =>
          -a₀ * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * p.1 * (p.2 1) ^ 2 -
          2 * a₀ * p.1 * (p.2 1) ^ 2 * (2 * a₀ + p.1 * (p.2 1)) *
            (dekEUs N q (p.1 * (p.2 1)) (p.2 2)) ^ 2 * dekDA3 a₀ N q (p.1 * (p.2 1)) (p.2 2) -
          2 * a₀ * dekUp N q (p.1 * (p.2 1)) (p.2 2) *
            (2 + (p.1 * (p.2 1)) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2)) * (p.2 1) *
            (2 * a₀ + p.1 * (p.2 1)) * (-a₀ ^ 2 * (1 - (p.2 2) ^ 2) + (p.1 * (p.2 1)) ^ 2) +
          2 * (p.2 1) * (-2 * a₀ ^ 2 + 2 * a₀ * (p.1 * (p.2 1)) + (p.1 * (p.2 1)) ^ 2) *
            dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)) U := by
      have t1 := ((((contDiffOn_const (c := -a₀)).mul cDDt).mul cs).mul (cr.pow 2))
      have t2 := ((((((contDiffOn_const (c := 2 * a₀)).mul cs).mul (cr.pow 2)).mul
        ((contDiffOn_const (c := 2 * a₀)).add crs)).mul (cEUs.pow 2)).mul cDA3)
      have t3 := (((((((contDiffOn_const (c := 2 * a₀)).mul cUp).mul
        ((contDiffOn_const (c := (2 : ℝ))).add ((crs.pow 2).mul cUp))).mul cr).mul
        ((contDiffOn_const (c := 2 * a₀)).add crs)).mul
        (((contDiffOn_const (c := -a₀ ^ 2)).mul
          ((contDiffOn_const (c := (1 : ℝ))).sub (cy.pow 2))).add (crs.pow 2))))
      have t4 := ((((contDiffOn_const (c := (2 : ℝ))).mul cr).mul
        (((contDiffOn_const (c := -2 * a₀ ^ 2)).add
          ((contDiffOn_const (c := 2 * a₀)).mul crs)).add (crs.pow 2))).mul cComb)
      exact ((t1.sub t2).sub t3).add t4
    refine ⟨cs.mul (c2d (contDiff_dekF13 a₀ N q)),
      cs.mul (c2d (contDiff_dekF13 a₀ 2 (fun _ => 0))), _, crem, fun p _ => ?_⟩
    dsimp only [dekF13]
    obtain ⟨hEUs, _, hUp, _, _, _, hDDt, hDA3, hComb, _, _⟩ :=
      dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hEUs, hDA3, hUp, hComb]; ring

private lemma sqParamEqOn_dekScaled_22_33 {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4} (hΩ_sub : Ω ⊆ nhekDomain4)
    (sqEUs : SqParamEqOn δ Ω (fun s z => dekEUs N q (s * z 1) (z 2))
      (fun s z => dekEUs 2 (fun _ => 0) (s * z 1) (z 2)))
    (sqEVs : SqParamEqOn δ Ω (fun s z => dekEVs N q (s * z 1) (z 2))
      (fun s z => dekEVs 2 (fun _ => 0) (s * z 1) (z 2)))
    (sqDen : SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)))
    (hDen₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0)
    (hDen₀_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 2 2)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 2 2) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 3 3)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 3 3) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have cUp := c2d (contDiff_dekUp N q)
  have cDA3 := c2d (contDiff_dekDA3 a₀ N q)
  have cDB := c2d (contDiff_dekDB a₀ N q)
  have cDDt := c2d (contDiff_dekDDt a₀ N q)
  have cComb := c2d (contDiff_dekCombCt a₀ N q)
  have cEUs := c2d (contDiff_dekEUs N q)
  have cBs := c2d (contDiff_dekBs a₀ N q)
  have sqBs : SqParamEqOn δ Ω (fun s z => dekBs a₀ N q (s * z 1) (z 2))
      (fun s z => dekBs a₀ 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨cBs, c2d (contDiff_dekBs a₀ 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * dekDB a₀ N q (p.1 * (p.2 1)) (p.2 2), (cr.pow 2).mul cDB, fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.1]; unfold dekBs; ring
  have hEUs₁_ne : ∀ p ∈ U, dekEUs N q (p.1 * (p.2 1)) (p.2 2) * (1 - (p.2 2) ^ 2) ≠ 0 :=
    fun p hp => mul_ne_zero (ne_of_gt (dekEUs_pos N q _ _))
      (ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 (hΩ_sub hp.2)))
  have hEUs₀_ne : ∀ p ∈ U,
      dekEUs 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) * (1 - (p.2 2) ^ 2) ≠ 0 :=
    fun p hp => by
      rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).1, one_mul]
      exact ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 (hΩ_sub hp.2))
  refine ⟨?_, ?_⟩
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact sqParamEqOn_div (sqParamEqOn_mul sqBs sqEVs)
      (sqParamEqOn_mul sqEUs (sqParamEqOn_refl (contDiffOn_const.sub (cy.pow 2))))
      hEUs₁_ne hEUs₀_ne
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 =>
          dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * p.1 ^ 2 * (p.2 1) ^ 4 -
          4 * a₀ ^ 2 * p.1 * (p.2 1) ^ 3 * (dekEUs N q (p.1 * (p.2 1)) (p.2 2)) ^ 2 *
            dekDA3 a₀ N q (p.1 * (p.2 1)) (p.2 2) -
          4 * a₀ ^ 2 * (p.2 1) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2) *
            (2 + (p.1 * (p.2 1)) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2)) *
            (-a₀ ^ 2 * (1 - (p.2 2) ^ 2) + (p.1 * (p.2 1)) ^ 2) +
          8 * a₀ * p.1 * (p.2 1) ^ 3 * dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)) U := by
      have t1 := (cDDt.mul (cs.pow 2)).mul (cr.pow 4)
      have t2 := (((((contDiffOn_const (c := 4 * a₀ ^ 2)).mul cs).mul (cr.pow 3)).mul
        (cEUs.pow 2)).mul cDA3)
      have t3 := ((((((contDiffOn_const (c := 4 * a₀ ^ 2)).mul (cr.pow 2)).mul cUp).mul
        ((contDiffOn_const (c := (2 : ℝ))).add ((crs.pow 2).mul cUp))).mul
        (((contDiffOn_const (c := -a₀ ^ 2)).mul
          ((contDiffOn_const (c := (1 : ℝ))).sub (cy.pow 2))).add (crs.pow 2))))
      have t4 := ((((contDiffOn_const (c := 8 * a₀)).mul cs).mul (cr.pow 3)).mul cComb)
      exact ((t1.sub t2).sub t3).add t4
    refine ⟨c2d (contDiff_dekF33 a₀ N q), c2d (contDiff_dekF33 a₀ 2 (fun _ => 0)),
      _, crem, fun p _ => ?_⟩
    dsimp only [dekF33]
    obtain ⟨hEUs, _, hUp, _, _, _, hDDt, hDA3, hComb, _, _⟩ :=
      dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hEUs, hDA3, hUp, hComb]; ring

private lemma sqParamEqOn_dekScaledMetric4 {a₀ : ℝ} (_ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4} (hΩ_sub : Ω ⊆ nhekDomain4)
    (hBs₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < dekBs a₀ N q (p.1 * (p.2 1)) (p.2 2))
    (hBs₀ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2)
    (μ ν : Fin 4) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z μ ν)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z μ ν) := by
  obtain ⟨sqEUs, sqEVs, sqDen, hDen₁_ne, hDen₀_ne⟩ := sqParamEqOn_dekDen N q hBs₁ hBs₀
  obtain ⟨sq00, sq01, sq03⟩ := sqParamEqOn_dekScaled_row0 N q sqDen hDen₁_ne hDen₀_ne
  obtain ⟨sq11, sq13⟩ := sqParamEqOn_dekScaled_11_13 N q sqDen hDen₁_ne hDen₀_ne
  obtain ⟨sq22, sq33⟩ :=
    sqParamEqOn_dekScaled_22_33 N q hΩ_sub sqEUs sqEVs sqDen hDen₁_ne hDen₀_ne
  have h10 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 1 0) =
      (fun s z => dekScaledMetric4 a₀ N' q' s z 0 1) := fun _ _ => rfl
  have h30 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 3 0) =
      (fun s z => dekScaledMetric4 a₀ N' q' s z 0 3) := fun _ _ => rfl
  have h31 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 3 1) =
      (fun s z => dekScaledMetric4 a₀ N' q' s z 1 3) := fun _ _ => rfl
  have hz02 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 0 2) = fun _ _ => 0 := fun _ _ => rfl
  have hz12 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 1 2) = fun _ _ => 0 := fun _ _ => rfl
  have hz20 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 2 0) = fun _ _ => 0 := fun _ _ => rfl
  have hz21 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 2 1) = fun _ _ => 0 := fun _ _ => rfl
  have hz23 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 2 3) = fun _ _ => 0 := fun _ _ => rfl
  have hz32 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 3 2) = fun _ _ => 0 := fun _ _ => rfl
  have hrefl0 : SqParamEqOn δ Ω (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) :=
    sqParamEqOn_refl contDiffOn_const
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact sq00
  · exact sq01
  · rw [hz02, hz02]; exact hrefl0
  · exact sq03
  · rw [h10, h10]; exact sq01
  · exact sq11
  · rw [hz12, hz12]; exact hrefl0
  · exact sq13
  · rw [hz20, hz20]; exact hrefl0
  · rw [hz21, hz21]; exact hrefl0
  · exact sq22
  · rw [hz23, hz23]; exact hrefl0
  · rw [h30, h30]; exact sq03
  · rw [h31, h31]; exact sq13
  · rw [hz32, hz32]; exact hrefl0
  · exact sq33

/-- Translation invariance of `curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)` in the
Killing coordinates `(v, φ) = (x 0, x 3)`. -/
lemma curvatureTrace4_dek_indep_v_phi (m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x y : Vec4} (hx : x ∈ distortedExtremalKerrDomain4 a₀ N q)
    (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) x =
      curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) y := by
  let Φ : Vec4 → Vec4 := fun u => mkVec4 (u 0 + (y 0 - x 0)) (u 1) (u 2) (u 3 + (y 3 - x 3))
  have hΦ_x : Φ x = y := by
    ext i; fin_cases i <;> simp [Φ, h1, h2]
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have heq : Φ = fun u : Vec4 =>
        (u 0 + (y 0 - x 0)) • basisVec4 0 + (u 1) • basisVec4 1 +
          (u 2) • basisVec4 2 + (u 3 + (y 3 - x 3)) • basisVec4 3 := by
      ext u i; fin_cases i <;> simp [Φ, mkVec4, basisVec4_apply]
    rw [heq]
    exact ((((((contDiff_coord4 0).add contDiff_const).smul contDiff_const).add
      ((contDiff_coord4 1).smul contDiff_const)).add
      ((contDiff_coord4 2).smul contDiff_const)).add
      (((contDiff_coord4 3).add contDiff_const).smul contDiff_const))
  have hJ : ∀ u : Vec4, jacobianMat4 Φ u = 1 := by
    intro u
    have hd0 : DifferentiableAt ℝ (fun z : Vec4 => z 0 + (y 0 - x 0)) u :=
      (differentiableAt_coord4 0 u).add_const _
    have hd3 : DifferentiableAt ℝ (fun z : Vec4 => z 3 + (y 3 - x 3)) u :=
      (differentiableAt_coord4 3 u).add_const _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [jacobianMat4, Φ, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
    · rw [pderiv4_add (differentiableAt_coord4 0 u) (differentiableAt_const _) 0,
        pderiv4_coord 0 0 u, pderiv4_const]; simp
    · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
    · exact pderiv4_coord 0 1 u
    · exact pderiv4_coord 1 1 u
    · exact pderiv4_coord 2 1 u
    · exact pderiv4_coord 3 1 u
    · exact pderiv4_coord 0 2 u
    · exact pderiv4_coord 1 2 u
    · exact pderiv4_coord 2 2 u
    · exact pderiv4_coord 3 2 u
    · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
    · rw [pderiv4_add (differentiableAt_coord4 3 u) (differentiableAt_const _) 3,
        pderiv4_coord 3 3 u, pderiv4_const]; simp
  have hpb : pullbackSym2_4 Φ (distortedExtremalKerrMetric4 a₀ N q) =
      distortedExtremalKerrMetric4 a₀ N q := by
    ext u i j
    unfold pullbackSym2_4
    rw [hJ u, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    dsimp [Φ, distortedExtremalKerrMetric4]
  have hvac := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hmaps : MapsTo Φ (distortedExtremalKerrDomain4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := fun u hu => ⟨hu.1, hu.2⟩
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hy : y ∈ distortedExtremalKerrDomain4 a₀ N q := by rw [← hΦ_x]; exact hmaps hx
  have htr := curvatureTrace4_pullback_on m hvac.isOpen_domain hvac.isOpen_domain hmaps
    (hΦ_cd.contDiffOn.of_le h3top)
    (fun a b => (hvac.smooth a b).of_le h2top)
    (fun u hu => (hvac.lorentzian u hu).isSymm)
    hx (by rw [hJ x, Matrix.det_one]; exact isUnit_one)
    (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian _ (hmaps hx)).det_neg))
  rwa [hpb, hΦ_x] at htr

/-- **Universal Horizon 1-Jet Theorem (`dek_curvatureTrace_horizon_eq_kerr`)**:
For every `m ∈ ℕ`, `a₀ > 0`, multipole cutoff `N : ℕ`, multipole sequence `q : ℕ → ℝ`, and horizon
point `x ∈ nhekHorizon4` (`x 1 = 0`, `|x 2| < 1`), `curvatureTrace4 m` and all four of its first
partial derivatives on `distortedExtremalKerrMetric4 a₀ N q` at `x` coincide identically with
those on `extremalKerrMetric4 a₀`. -/
theorem dek_curvatureTrace_horizon_eq_kerr (m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) {x : Vec4} (hx : x ∈ nhekHorizon4) :
    curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) x =
      curvatureTrace4 m (extremalKerrMetric4 a₀) x ∧
    ∀ μ : Fin 4,
      pderiv4 μ (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) x =
        pderiv4 μ (curvatureTrace4 m (extremalKerrMetric4 a₀)) x := by
  have hval_and_dr : ∀ y : ℝ, |y| < 1 →
      curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 0 y 0) =
        curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 0 y 0) ∧
      pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) (mkVec4 0 0 y 0) =
        pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) (mkVec4 0 0 y 0) := by
    intro y hy
    obtain ⟨r₁, hr₁_pos, hcol₁⟩ := exists_twoSidedCollar_distortedExtremalKerrDomain4 ha₀ N q
    obtain ⟨r₀, hr₀_pos, hcol₀⟩ :=
      exists_twoSidedCollar_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0)
    let r_star : ℝ := min r₁ r₀
    have hr_pos : 0 < r_star := lt_min hr₁_pos hr₀_pos
    let δ : ℝ := r_star / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    let W : Set Vec4 := {w : Vec4 | |w 1| < 2 ∧ |w 2| < 1}
    have hW_open : IsOpen W :=
      (isOpen_lt (continuous_abs.comp (coordCLM4 1).continuous) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
    let w₀ : Vec4 := mkVec4 0 1 y 0
    have hw₀ : w₀ ∈ W := by
      refine ⟨?_, ?_⟩
      · simp [w₀]
      · simpa [w₀] using hy
    have hW_sub : W ⊆ nhekDomain4 := fun w hw => hw.2
    have hsr_lt : ∀ p ∈ Ioo (-δ) δ ×ˢ W, |p.1 * (p.2 1)| < r_star := by
      intro p ⟨hs, hw⟩
      have hs_abs : |p.1| < r_star / 2 := abs_lt.mpr hs
      rw [abs_mul]
      have h1 : |p.1| * |p.2 1| ≤ |p.1| * 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hw.1) (abs_nonneg _)
      have h2 : |p.1| * 2 < (r_star / 2) * 2 :=
        mul_lt_mul_of_pos_right hs_abs two_pos
      linarith
    have hBs₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ W, 0 < dekBs a₀ N q (p.1 * (p.2 1)) (p.2 2) := by
      intro p hp
      have hlt1 : |p.1 * (p.2 1)| < r₁ := lt_of_lt_of_le (hsr_lt p hp) (min_le_left _ _)
      have hmem := @hcol₁ (mkVec4 0 (p.1 * (p.2 1)) (p.2 2) 0) ⟨by rw [mkVec4_one]; exact hlt1, by rw [mkVec4_two]; exact hp.2.2⟩
      rw [dekBs_eq_distortedExtremalKerrB]
      simpa using hmem.2
    have hBs₀ : ∀ p ∈ Ioo (-δ) δ ×ˢ W, 0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2 := by
      intro p hp
      have hlt0 : |p.1 * (p.2 1)| < r₀ := lt_of_lt_of_le (hsr_lt p hp) (min_le_right _ _)
      have hmem := @hcol₀ (mkVec4 0 (p.1 * (p.2 1)) (p.2 2) 0) ⟨by rw [mkVec4_one]; exact hlt0, by rw [mkVec4_two]; exact hp.2.2⟩
      have hBs := (dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.1
      rw [dekBs_eq_distortedExtremalKerrB] at hBs
      have hp0 : 0 < distortedExtremalKerrB a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) := by
        simpa using hmem.2
      linarith
    have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
    have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
    have hdet_scaled : ∀ (N' : ℕ) (q' : ℕ → ℝ),
        (∀ u : Vec4, |u 1| < r_star → |u 2| < 1 → u ∈ distortedExtremalKerrDomain4 a₀ N' q') →
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N' q')
          (distortedExtremalKerrDomain4 a₀ N' q') →
        ∀ p ∈ Ioo (-δ) δ ×ˢ W, (dekScaledMetric4 a₀ N' q' p.1 p.2).det ≠ 0 := by
      intro N' q' hcol' hvac' p hp
      by_cases hs0 : p.1 = 0
      · rw [hs0, dekScaledMetric4_zero (ne_of_gt ha₀)]
        exact ne_of_lt (det_nhekMetric4_neg ha₀ hp.2.2)
      · rw [dekScaledMetric4_eq_pullback a₀ N' q' hs0]
        unfold pullbackSym2_4
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          det_jacobianMat4_nhekBoostDilation4 hs0, one_mul, mul_one]
        have hmem' : nhekBoostDilation4 p.1 p.2 ∈ distortedExtremalKerrDomain4 a₀ N' q' :=
          hcol' _ (by simpa [nhekBoostDilation4] using hsr_lt p hp)
            (by simpa [nhekBoostDilation4] using hp.2.2)
        exact ne_of_lt (hvac'.lorentzian _ hmem').det_neg
    have hdet₁ := hdet_scaled N q
      (fun u hu1 hu2 => hcol₁ ⟨lt_of_lt_of_le hu1 (min_le_left _ _), hu2⟩) hvac₁
    have hdet₀ := hdet_scaled 2 (fun _ => 0)
      (fun u hu1 hu2 => hcol₀ ⟨lt_of_lt_of_le hu1 (min_le_right _ _), hu2⟩) hvac₀
    have hsq_tr := sqParamEqOn_curvatureTrace4 m hW_open
      (fun a b => sqParamEqOn_dekScaledMetric4 ha₀ N q hW_sub hBs₁ hBs₀ a b) hdet₁ hdet₀
    rcases hsq_tr with ⟨hcd₁_sc, hcd₀_sc, H, hH_cd, hH_eq⟩
    -- Connect `curvatureTrace4 m (dekScaledMetric4 ... s) w₀` for `0 < s < δ` with
    -- `curvatureTrace4 m (distortedExtremalKerrMetric4 ...) (mkVec4 0 s y 0)`
    have hpull_s : ∀ (N' : ℕ) (q' : ℕ → ℝ),
        (∀ u : Vec4, |u 1| < r_star → |u 2| < 1 → u ∈ distortedExtremalKerrDomain4 a₀ N' q') →
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N' q')
          (distortedExtremalKerrDomain4 a₀ N' q') →
        ∀ s : ℝ, 0 < s → s < δ →
          curvatureTrace4 m (dekScaledMetric4 a₀ N' q' s) w₀ =
            curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N' q') (mkVec4 0 s y 0) := by
      intro N' q' hcol' hvac' s hs_pos hs_lt
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_mem : s ∈ Ioo (-δ) δ := ⟨by linarith, hs_lt⟩
      have hmaps_s : MapsTo (nhekBoostDilation4 s) W
          (distortedExtremalKerrDomain4 a₀ N' q') := fun w hw =>
        hcol' _ (by simpa [nhekBoostDilation4] using hsr_lt (s, w) ⟨hs_mem, hw⟩)
          (by simpa [nhekBoostDilation4] using hw.2)
      have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have hpb_fn : dekScaledMetric4 a₀ N' q' s =
          pullbackSym2_4 (nhekBoostDilation4 s) (distortedExtremalKerrMetric4 a₀ N' q') :=
        funext (dekScaledMetric4_eq_pullback a₀ N' q' hs_ne)
      rw [hpb_fn, curvatureTrace4_pullback_on m hW_open hvac'.isOpen_domain hmaps_s
        ((contDiff_nhekBoostDilation4 s).contDiffOn.of_le h3top)
        (fun a b => (hvac'.smooth a b).of_le h2top)
        (fun u hu => (hvac'.lorentzian u hu).isSymm)
        hw₀
        (by rw [det_jacobianMat4_nhekBoostDilation4 hs_ne]; exact isUnit_one)
        (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac'.lorentzian _ (hmaps_s hw₀)).det_neg))]
      have hDw : nhekBoostDilation4 s w₀ = mkVec4 0 s y 0 := by
        ext i; fin_cases i <;> simp [nhekBoostDilation4, w₀]
      rw [hDw]
    let z₀ : Vec4 := mkVec4 0 0 y 0
    have hz₀_1 : z₀ ∈ distortedExtremalKerrDomain4 a₀ N q :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q ⟨by simp [z₀], by simpa [z₀] using hy⟩
    have hz₀_0 : z₀ ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0)
        ⟨by simp [z₀], by simpa [z₀] using hy⟩
    have htr₁_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q))
        (distortedExtremalKerrDomain4 a₀ N q) :=
      contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
        (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)
    have htr₀_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (curvatureTrace4 m (extremalKerrMetric4 a₀))
        (distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)) :=
      contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
        (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)
    have hray : ∀ t : ℝ, z₀ + t • basisVec4 1 = mkVec4 0 t y 0 := by
      intro t; ext i; fin_cases i <;> simp [z₀, mkVec4, basisVec4_apply]
    have hd_tr₁ : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0))
        (pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀) 0 := by
      have hd := (htr₁_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hz₀_1)).differentiableAt (by simp)
      simpa [hray] using hasDerivAt_line_pderiv4 hd 1
    have hd_tr₀ : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
        (pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀) 0 := by
      have hd := (htr₀_cd.contDiffAt (hvac₀.isOpen_domain.mem_nhds hz₀_0)).differentiableAt (by simp)
      simpa [hray] using hasDerivAt_line_pderiv4 hd 1
    have h0w_mem : ((0 : ℝ), w₀) ∈ Ioo (-δ) δ ×ˢ W := ⟨⟨by linarith, hδ_pos⟩, hw₀⟩
    have hU_open : IsOpen (Ioo (-δ) δ ×ˢ W) := isOpen_Ioo.prod hW_open
    have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (s, w₀)) :=
      contDiff_id.prodMk contDiff_const
    have hd_H : DifferentiableAt ℝ (fun s : ℝ => H (s, w₀)) 0 := by
      change DifferentiableAt ℝ (H ∘ fun s : ℝ => (s, w₀)) 0
      exact ((hH_cd.contDiffAt (hU_open.mem_nhds h0w_mem)).comp 0
        hslice_cd.contDiffAt).differentiableAt (by simp)
    have hd_diff_zero : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (dekScaledMetric4 a₀ N q s) w₀ -
          curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) s) w₀) 0 0 := by
      have hd_prod : HasDerivAt (fun s : ℝ => s ^ 2 * H (s, w₀)) 0 0 := by
        have hpow2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        simpa using hpow2.fun_mul hd_H.hasDerivAt
      refine hd_prod.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ_pos⟩ : (0 : ℝ) ∈ Ioo (-δ) δ)]
        with s hs
      exact hH_eq (s, w₀) ⟨hs, hw₀⟩
    -- Compare `(tr₁ - tr₀)` with `(sc₁ - sc₀)` on `(0, δ)`:
    have hd_sub_tr : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
          curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
        (pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ -
          pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀) 0 :=
      hd_tr₁.sub hd_tr₀
    have hne_pos : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev_pos :
        (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
          curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s : ℝ => curvatureTrace4 m (dekScaledMetric4 a₀ N q s) w₀ -
          curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) s) w₀) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ_pos)] with s hs_pos hs_lt
      rw [hpull_s N q (fun u hu1 hu2 => hcol₁ ⟨lt_of_lt_of_le hu1 (min_le_left _ _), hu2⟩)
        hvac₁ s hs_pos hs_lt,
        hpull_s 2 (fun _ => 0) (fun u hu1 hu2 => hcol₀ ⟨lt_of_lt_of_le hu1 (min_le_right _ _), hu2⟩)
        hvac₀ s hs_pos hs_lt, extremalKerrMetric4]
    have hval0 : curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) z₀ -
        curvatureTrace4 m (extremalKerrMetric4 a₀) z₀ = 0 := by
      have ht1 : Tendsto
          (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
            curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
          (𝓝[>] (0 : ℝ))
          (𝓝 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) z₀ -
            curvatureTrace4 m (extremalKerrMetric4 a₀) z₀)) :=
        hd_sub_tr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto
          (fun s : ℝ => curvatureTrace4 m (dekScaledMetric4 a₀ N q s) w₀ -
            curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) s) w₀)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0val : curvatureTrace4 m (dekScaledMetric4 a₀ N q 0) w₀ -
            curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) 0) w₀ = 0 := by
          have := hH_eq (0, w₀) h0w_mem; simpa using this
        simpa [h0val] using hd_diff_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev_pos.symm)
    have hderiv0 :
        pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ -
          pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀ = 0 := by
      have h0sc : curvatureTrace4 m (dekScaledMetric4 a₀ N q 0) w₀ -
          curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) 0) w₀ = 0 := by
        have := hH_eq (0, w₀) h0w_mem; simpa using this
      have hw1 : HasDerivWithinAt
          (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
            curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
          (pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ -
            pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀) (Ioi 0) 0 :=
        hd_sub_tr.hasDerivWithinAt
      have hw2 : HasDerivWithinAt
          (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
            curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0)) 0 (Ioi 0) 0 :=
        hd_diff_zero.hasDerivWithinAt.congr_of_eventuallyEq hev_pos (by rw [hval0, h0sc])
      have hlin := congr_arg (fun L : ℝ →L[ℝ] ℝ => L 1) ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hw1 hw2)
      simpa using hlin
    exact ⟨sub_eq_zero.mp hval0, sub_eq_zero.mp hderiv0⟩
  -- Extend from `(0, 0, y, 0)` to arbitrary `x = (v, 0, y, φ) ∈ nhekHorizon4` by `(v, φ)` invariance
  have hx_dek : x ∈ distortedExtremalKerrDomain4 a₀ N q :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx
  have hx_kerr : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hd₁ : DifferentiableAt ℝ
      (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) x :=
    ((contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
      (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)).contDiffAt
      (hvac₁.isOpen_domain.mem_nhds hx_dek)).differentiableAt (by simp)
  have hd₀ : DifferentiableAt ℝ (curvatureTrace4 m (extremalKerrMetric4 a₀)) x :=
    ((contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx_kerr)).differentiableAt (by simp)
  have hval_pt : ∀ u : Vec4, u ∈ nhekHorizon4 →
      curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) u =
        curvatureTrace4 m (extremalKerrMetric4 a₀) u := by
    intro u hu
    have hu₁ := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hu
    have hu₀ := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hu
    rw [curvatureTrace4_dek_indep_v_phi m ha₀ N q (y := mkVec4 0 0 (u 2) 0) hu₁
        (by simp [hu.1]) (by simp),
      extremalKerrMetric4,
      curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0) (y := mkVec4 0 0 (u 2) 0) hu₀
        (by simp [hu.1]) (by simp),
      ← extremalKerrMetric4]
    exact (hval_and_dr (u 2) hu.2).1
  refine ⟨hval_pt x hx, fun μ => ?_⟩
  fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [pderiv4_eq_zero_of_indep hd₁ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hx_dek.1, by simpa [basisVec4_apply] using hx_dek.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])),
      pderiv4_eq_zero_of_indep hd₀ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0)
          ⟨by simpa [basisVec4_apply] using hx_kerr.1, by simpa [basisVec4_apply] using hx_kerr.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]))]
  · let z₀ : Vec4 := mkVec4 0 0 (x 2) 0
    have hz₀_1 : z₀ ∈ distortedExtremalKerrDomain4 a₀ N q :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q ⟨by simp [z₀], by simpa [z₀] using hx.2⟩
    have hz₀_0 : z₀ ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0)
        ⟨by simp [z₀], by simpa [z₀] using hx.2⟩
    have hd₁_z : DifferentiableAt ℝ
        (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ :=
      ((contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
        (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)).contDiffAt
        (hvac₁.isOpen_domain.mem_nhds hz₀_1)).differentiableAt (by simp)
    have hd₀_z : DifferentiableAt ℝ (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀ :=
      ((contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
        (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
        (hvac₀.isOpen_domain.mem_nhds hz₀_0)).differentiableAt (by simp)
    have hsh1 : pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) x =
        pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ := by
      refine pderiv4_eq_of_hasDerivAt hd₁ ((hasDerivAt_line_pderiv4 hd₁_z 1).congr_of_eventuallyEq ?_)
      have hopen : IsOpen ((fun t : ℝ => x + t • basisVec4 1) ⁻¹'
          distortedExtremalKerrDomain4 a₀ N q) :=
        hvac₁.isOpen_domain.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hx_dek)] with t ht
      exact curvatureTrace4_dek_indep_v_phi m ha₀ N q ht
        (by simp [z₀, hx.1, basisVec4_apply]) (by simp [z₀, basisVec4_apply])
    have hsh0 : pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) x =
        pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀ := by
      refine pderiv4_eq_of_hasDerivAt hd₀ ((hasDerivAt_line_pderiv4 hd₀_z 1).congr_of_eventuallyEq ?_)
      have hopen : IsOpen ((fun t : ℝ => x + t • basisVec4 1) ⁻¹'
          distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)) :=
        hvac₀.isOpen_domain.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hx_kerr)] with t ht
      exact curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0) ht
        (by simp [z₀, hx.1, basisVec4_apply]) (by simp [z₀, basisVec4_apply])
    rw [hsh1, hsh0, (hval_and_dr (x 2) hx.2).2]
  · refine pderiv4_eq_of_hasDerivAt hd₁ ((hasDerivAt_line_pderiv4 hd₀ 2).congr_of_eventuallyEq ?_)
    have hopen : IsOpen {t : ℝ | |(x + t • basisVec4 2) 2| < 1} :=
      isOpen_lt (continuous_abs.comp ((coordCLM4 2).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using hx.2)] with t ht
    exact hval_pt (x + t • basisVec4 2) ⟨by simp [hx.1, basisVec4_apply], ht⟩
  · rw [pderiv4_eq_zero_of_indep hd₁ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hx_dek.1, by simpa [basisVec4_apply] using hx_dek.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])),
      pderiv4_eq_zero_of_indep hd₀ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0)
          ⟨by simpa [basisVec4_apply] using hx_kerr.1, by simpa [basisVec4_apply] using hx_kerr.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]))]

/-- Closed-form horizon values and radial derivatives of `curvatureTrace4` on
`extremalKerrMetric4 a₀`. -/
lemma extremalKerr_curvatureTrace_horizon_rjet {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : Vec4} (hx : x ∈ nhekHorizon4) :
    let y := x 2
    let GK := extremalKerrMetric4 a₀
    curvatureTrace4 2 GK x =
      12 * (1 - y ^ 2) * (y ^ 4 - 14 * y ^ 2 + 1) / (a₀ ^ 4 * (1 + y ^ 2) ^ 6) ∧
    pderiv4 1 (curvatureTrace4 2 GK) x =
      72 * (7 * y ^ 6 - 35 * y ^ 4 + 21 * y ^ 2 - 1) / (a₀ ^ 5 * (1 + y ^ 2) ^ 7) ∧
    curvatureTrace4 3 GK x =
      12 * (3 * y ^ 2 - 1) * (3 * y ^ 6 - 27 * y ^ 4 + 33 * y ^ 2 - 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 9) ∧
    pderiv4 1 (curvatureTrace4 3 GK) x =
      108 * (y ^ 2 - 1) * (y ^ 8 - 44 * y ^ 6 + 166 * y ^ 4 - 44 * y ^ 2 + 1) /
        (a₀ ^ 7 * (1 + y ^ 2) ^ 10) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 GK x) ^ 2 - curvatureTrace4 4 GK x =
      36 / (a₀ ^ 8 * (1 + y ^ 2) ^ 6) := by
  dsimp only
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have hS0 : (a₀ + (0 : ℝ)) ^ 2 + a₀ ^ 2 * y ^ 2 ≠ 0 := by
    have : (a₀ + (0 : ℝ)) ^ 2 + a₀ ^ 2 * y ^ 2 = a₀ ^ 2 * (1 + y ^ 2) := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 ha) h1p
  have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hx₀ : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx
  have hline_hd : ∀ m : ℕ,
      HasDerivAt (fun t : ℝ => curvatureTrace4 m (extremalKerrMetric4 a₀) (x + t • basisVec4 1))
        (pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) x) 0 := fun m => by
    have hd := ((contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx₀)).differentiableAt (by simp)
    exact hasDerivAt_line_pderiv4 hd 1
  have hR : HasDerivAt (fun t : ℝ => a₀ + t) 1 0 := (hasDerivAt_id 0).const_add a₀
  have hd_S : HasDerivAt (fun t : ℝ => (a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) (2 * a₀) 0 := by
    simpa using (hR.pow 2).add_const (a₀ ^ 2 * y ^ 2)
  have hd_S3 : HasDerivAt (fun t : ℝ => ((a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 3)
      (6 * a₀ ^ 5 * (1 + y ^ 2) ^ 2) 0 :=
    (hd_S.pow 3).congr_deriv (by ring)
  have hd_S6 : HasDerivAt (fun t : ℝ => ((a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6)
      (12 * a₀ ^ 11 * (1 + y ^ 2) ^ 5) 0 :=
    (hd_S.pow 6).congr_deriv (by ring)
  have hS0_fac : a₀ ^ 2 + a₀ ^ 2 * y ^ 2 = a₀ ^ 2 * (1 + y ^ 2) := by ring
  have hd_alpha : HasDerivAt (fun t : ℝ => kerrWeylAlpha a₀ (a₀ + t) y)
      (3 * (-y ^ 4 + 6 * y ^ 2 - 1) / (a₀ ^ 3 * (1 + y ^ 2) ^ 4)) 0 := by
    unfold kerrWeylAlpha
    have hnum : HasDerivAt (fun t : ℝ => a₀ * (a₀ + t) * ((a₀ + t) ^ 2 - 3 * a₀ ^ 2 * y ^ 2))
        (3 * a₀ ^ 3 * (1 - y ^ 2)) 0 :=
      (((hR.const_mul a₀).mul ((hR.pow 2).sub_const (3 * a₀ ^ 2 * y ^ 2)))).congr_deriv
        (by dsimp only [Pi.pow_apply]; ring)
    refine (hnum.div hd_S3 (pow_ne_zero 3 hS0)).congr_deriv ?_
    simp only [add_zero, hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hd_beta : HasDerivAt (fun t : ℝ => kerrWeylBeta a₀ (a₀ + t) y)
      (12 * y * (1 - y ^ 2) / (a₀ ^ 3 * (1 + y ^ 2) ^ 4)) 0 := by
    unfold kerrWeylBeta
    have hnum : HasDerivAt (fun t : ℝ => a₀ ^ 2 * y * (a₀ ^ 2 * y ^ 2 - 3 * (a₀ + t) ^ 2))
        (-6 * a₀ ^ 3 * y) 0 :=
      ((((hR.pow 2).const_mul 3).const_sub (a₀ ^ 2 * y ^ 2)).const_mul
        (a₀ ^ 2 * y)).congr_deriv (by simp only [add_zero]; ring)
    refine (hnum.div hd_S3 (pow_ne_zero 3 hS0)).congr_deriv ?_
    simp only [add_zero, hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have halpha0 : kerrWeylAlpha a₀ a₀ y =
      (1 - 3 * y ^ 2) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3) := by
    unfold kerrWeylAlpha; rw [hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hbeta0 : kerrWeylBeta a₀ a₀ y =
      y * (y ^ 2 - 3) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3) := by
    unfold kerrWeylBeta; rw [hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hd_R2 : HasDerivAt
      (fun t : ℝ => 12 * (kerrWeylAlpha a₀ (a₀ + t) y ^ 2 - kerrWeylBeta a₀ (a₀ + t) y ^ 2))
      (72 * (7 * y ^ 6 - 35 * y ^ 4 + 21 * y ^ 2 - 1) / (a₀ ^ 5 * (1 + y ^ 2) ^ 7)) 0 := by
    refine (((hd_alpha.pow 2).sub (hd_beta.pow 2)).const_mul 12).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one, add_zero, halpha0, hbeta0]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hd_R3 : HasDerivAt
      (fun t : ℝ => 12 * (kerrWeylAlpha a₀ (a₀ + t) y ^ 3 -
        3 * kerrWeylAlpha a₀ (a₀ + t) y * kerrWeylBeta a₀ (a₀ + t) y ^ 2))
      (108 * (y ^ 2 - 1) * (y ^ 8 - 44 * y ^ 6 + 166 * y ^ 4 - 44 * y ^ 2 + 1) /
        (a₀ ^ 7 * (1 + y ^ 2) ^ 10)) 0 := by
    refine (((hd_alpha.pow 3).sub
      ((hd_alpha.const_mul 3).mul (hd_beta.pow 2))).const_mul 12).congr_deriv ?_
    simp only [Nat.reduceSub, Pi.pow_apply, add_zero, halpha0, hbeta0]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hjet2 := eq_and_deriv_eq_of_eqOn_Ioi (hline_hd 2) hd_R2 fun t ht => by
    have hpos : 0 < (x + t • basisVec4 1) 1 := by simpa [hx.1, basisVec4_apply] using ht
    have hy_mem : |(x + t • basisVec4 1) 2| < 1 := by simpa [basisVec4_apply] using hx.2
    have h := (curvatureTrace4_extremalKerr_pos ha₀ hpos hy_mem).1
    simpa [hx.1, basisVec4_apply, y] using h
  have hjet3 := eq_and_deriv_eq_of_eqOn_Ioi (hline_hd 3) hd_R3 fun t ht => by
    have hpos : 0 < (x + t • basisVec4 1) 1 := by simpa [hx.1, basisVec4_apply] using ht
    have hy_mem : |(x + t • basisVec4 1) 2| < 1 := by simpa [basisVec4_apply] using hx.2
    have h := (curvatureTrace4_extremalKerr_pos ha₀ hpos hy_mem).2.1
    simpa [hx.1, basisVec4_apply, y] using h
  have hI2_0 : curvatureTrace4 2 (extremalKerrMetric4 a₀) x =
      12 * (1 - y ^ 2) * (y ^ 4 - 14 * y ^ 2 + 1) / (a₀ ^ 4 * (1 + y ^ 2) ^ 6) := by
    have h0 := hjet2.1
    simp only [zero_smul, add_zero, halpha0, hbeta0] at h0
    rw [h0]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hI3_0 : curvatureTrace4 3 (extremalKerrMetric4 a₀) x =
      12 * (3 * y ^ 2 - 1) * (3 * y ^ 6 - 27 * y ^ 4 + 33 * y ^ 2 - 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 9) := by
    have h0 := hjet3.1
    simp only [zero_smul, add_zero, halpha0, hbeta0] at h0
    rw [h0]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hK4_0 : (1 / 2 : ℝ) * (curvatureTrace4 2 (extremalKerrMetric4 a₀) x) ^ 2 -
      curvatureTrace4 4 (extremalKerrMetric4 a₀) x =
      36 / (a₀ ^ 8 * (1 + y ^ 2) ^ 6) := by
    have hd_lhs : HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) *
          (curvatureTrace4 2 (extremalKerrMetric4 a₀) (x + t • basisVec4 1)) ^ 2 -
          curvatureTrace4 4 (extremalKerrMetric4 a₀) (x + t • basisVec4 1))
        ((1 / 2 : ℝ) * (2 * curvatureTrace4 2 (extremalKerrMetric4 a₀) (x + (0 : ℝ) • basisVec4 1) ^ (2 - 1) *
          pderiv4 1 (curvatureTrace4 2 (extremalKerrMetric4 a₀)) x) -
          pderiv4 1 (curvatureTrace4 4 (extremalKerrMetric4 a₀)) x) 0 :=
      (((hline_hd 2).pow 2).const_mul (1 / 2 : ℝ)).sub (hline_hd 4)
    have hd_rhs : HasDerivAt
        (fun t : ℝ => 36 * a₀ ^ 4 / ((a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6)
        ((0 * ((a₀ + 0) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6 -
          36 * a₀ ^ 4 * (12 * a₀ ^ 11 * (1 + y ^ 2) ^ 5)) /
          (((a₀ + 0) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6) ^ 2) 0 :=
      (hasDerivAt_const 0 (36 * a₀ ^ 4)).div hd_S6 (pow_ne_zero 6 hS0)
    have h0 := (eq_and_deriv_eq_of_eqOn_Ioi hd_lhs hd_rhs fun t ht => by
      have hpos : 0 < (x + t • basisVec4 1) 1 := by simpa [hx.1, basisVec4_apply] using ht
      have hy_mem : |(x + t • basisVec4 1) 2| < 1 := by simpa [basisVec4_apply] using hx.2
      have h := (curvatureTrace4_extremalKerr_pos ha₀ hpos hy_mem).2.2
      simpa [hx.1, basisVec4_apply, y] using h).1
    simp only [zero_smul, add_zero] at h0
    rw [h0]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  exact ⟨hI2_0, hjet2.2, hI3_0, hjet3.2, hK4_0⟩

/-- Explicit closed-form horizon values and `(r, y)`-Jacobian determinant of
`(curvatureTrace4 2, curvatureTrace4 3)` (nonvanishing at every off-equatorial horizon point
`y ≠ 0` of `nhekHorizon4`, since `|y| < 1` implies `3 - y² > 2 > 0`), together with
`(1/2) (curvatureTrace4 2)² - curvatureTrace4 4 = 36 / (a₀⁸ (1 + y²)⁶)` across all multipole
sequences `(N, q)` on `nhekHorizon4`. -/
theorem dek_curvatureTrace_horizon_universal {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) {x : Vec4} (hx : x ∈ nhekHorizon4) :
    let y := x 2
    let G := distortedExtremalKerrMetric4 a₀ N q
    curvatureTrace4 2 G x =
      12 * (1 - y ^ 2) * (y ^ 4 - 14 * y ^ 2 + 1) / (a₀ ^ 4 * (1 + y ^ 2) ^ 6) ∧
    curvatureTrace4 3 G x =
      12 * (3 * y ^ 2 - 1) * (3 * y ^ 6 - 27 * y ^ 4 + 33 * y ^ 2 - 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 9) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 G x) ^ 2 - curvatureTrace4 4 G x =
      36 / (a₀ ^ 8 * (1 + y ^ 2) ^ 6) ∧
    pderiv4 1 (curvatureTrace4 2 G) x * pderiv4 2 (curvatureTrace4 3 G) x -
      pderiv4 2 (curvatureTrace4 2 G) x * pderiv4 1 (curvatureTrace4 3 G) x =
      7776 * y * (3 - y ^ 2) / (a₀ ^ 11 * (1 + y ^ 2) ^ 10) := by
  dsimp only
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  obtain ⟨hv2, hd2⟩ := dek_curvatureTrace_horizon_eq_kerr 2 ha₀ N q hx
  obtain ⟨hv3, hd3⟩ := dek_curvatureTrace_horizon_eq_kerr 3 ha₀ N q hx
  obtain ⟨hv4, _⟩ := dek_curvatureTrace_horizon_eq_kerr 4 ha₀ N q hx
  obtain ⟨hI2_0, hdr2, hI3_0, hdr3, hK4_0⟩ := extremalKerr_curvatureTrace_horizon_rjet ha₀ hx
  have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hx₀ : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx
  have hopen : IsOpen {t : ℝ | |(x + t • basisVec4 2) 2| < 1} :=
    isOpen_lt (continuous_abs.comp ((coordCLM4 2).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
  have hd_y2 : pderiv4 2 (curvatureTrace4 2 (extremalKerrMetric4 a₀)) x =
      72 * y * (y ^ 6 - 21 * y ^ 4 + 35 * y ^ 2 - 7) / (a₀ ^ 4 * (1 + y ^ 2) ^ 7) := by
    have hd_at := ((contDiffOn_curvatureTrace4 2 hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx₀)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hd_at ?_
    have hy_t : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
    have hnum : HasDerivAt
        (fun t : ℝ => 12 * (1 - (y + t) ^ 2) * ((y + t) ^ 4 - 14 * (y + t) ^ 2 + 1))
        (24 * y * (-3 * y ^ 4 + 30 * y ^ 2 - 15)) 0 :=
      ((((hy_t.pow 2).const_sub 1).const_mul 12).mul
        (((hy_t.pow 4).sub ((hy_t.pow 2).const_mul 14)).add_const 1)).congr_deriv
        (by simp only [Pi.pow_apply, Pi.sub_apply, add_zero]; ring)
    have hden : HasDerivAt (fun t : ℝ => a₀ ^ 4 * (1 + (y + t) ^ 2) ^ 6)
        (12 * a₀ ^ 4 * y * (1 + y ^ 2) ^ 5) 0 :=
      ((((hy_t.pow 2).const_add 1).pow 6).const_mul (a₀ ^ 4)).congr_deriv
        (by simp only [Pi.pow_apply, add_zero]; ring)
    have hrat : HasDerivAt
        (fun t : ℝ => 12 * (1 - (y + t) ^ 2) * ((y + t) ^ 4 - 14 * (y + t) ^ 2 + 1) /
          (a₀ ^ 4 * (1 + (y + t) ^ 2) ^ 6))
        (72 * y * (y ^ 6 - 21 * y ^ 4 + 35 * y ^ 2 - 7) / (a₀ ^ 4 * (1 + y ^ 2) ^ 7)) 0 := by
      refine (hnum.div hden (by simp [ha, h1p])).congr_deriv ?_
      simp only [add_zero]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hrat.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simpa using hx.2)] with t ht
    have hmem_h : x + t • basisVec4 2 ∈ nhekHorizon4 := ⟨by simp [hx.1, basisVec4_apply], ht⟩
    have h := (extremalKerr_curvatureTrace_horizon_rjet ha₀ hmem_h).1
    simpa [y, basisVec4_apply] using h
  have hd_y3 : pderiv4 2 (curvatureTrace4 3 (extremalKerrMetric4 a₀)) x =
      -216 * y * (y ^ 4 - 10 * y ^ 2 + 5) * (5 * y ^ 4 - 10 * y ^ 2 + 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 10) := by
    have hd_at := ((contDiffOn_curvatureTrace4 3 hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx₀)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hd_at ?_
    have hy_t : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
    have hnum : HasDerivAt
        (fun t : ℝ => 12 * (3 * (y + t) ^ 2 - 1) *
          (3 * (y + t) ^ 6 - 27 * (y + t) ^ 4 + 33 * (y + t) ^ 2 - 1))
        (72 * y * (12 * y ^ 6 - 84 * y ^ 4 + 84 * y ^ 2 - 12)) 0 :=
      (((((hy_t.pow 2).const_mul 3).sub_const 1).const_mul 12).mul
        ((((hy_t.pow 6).const_mul 3).sub ((hy_t.pow 4).const_mul 27)).add
          ((hy_t.pow 2).const_mul 33) |>.sub_const 1)).congr_deriv
        (by simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, add_zero]; ring)
    have hden : HasDerivAt (fun t : ℝ => a₀ ^ 6 * (1 + (y + t) ^ 2) ^ 9)
        (18 * a₀ ^ 6 * y * (1 + y ^ 2) ^ 8) 0 :=
      ((((hy_t.pow 2).const_add 1).pow 9).const_mul (a₀ ^ 6)).congr_deriv
        (by simp only [Pi.pow_apply, add_zero]; ring)
    have hrat : HasDerivAt
        (fun t : ℝ => 12 * (3 * (y + t) ^ 2 - 1) *
          (3 * (y + t) ^ 6 - 27 * (y + t) ^ 4 + 33 * (y + t) ^ 2 - 1) /
          (a₀ ^ 6 * (1 + (y + t) ^ 2) ^ 9))
        (-216 * y * (y ^ 4 - 10 * y ^ 2 + 5) * (5 * y ^ 4 - 10 * y ^ 2 + 1) /
          (a₀ ^ 6 * (1 + y ^ 2) ^ 10)) 0 := by
      refine (hnum.div hden (by simp [ha, h1p])).congr_deriv ?_
      simp only [add_zero]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hrat.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simpa using hx.2)] with t ht
    have hmem_h : x + t • basisVec4 2 ∈ nhekHorizon4 := ⟨by simp [hx.1, basisVec4_apply], ht⟩
    have h := (extremalKerr_curvatureTrace_horizon_rjet ha₀ hmem_h).2.2.1
    simpa [y, basisVec4_apply] using h
  refine ⟨by rw [hv2, hI2_0], by rw [hv3, hI3_0], by rw [hv2, hv4, hK4_0], ?_⟩
  rw [hd2 1, hd3 2, hd2 2, hd3 1, hdr2, hdr3, hd_y2, hd_y3]
  dsimp only [y] at h1p ⊢
  apply sub_eq_zero.mp
  field_simp [ha, h1p]
  ring

/-! ### 2. Calabi–Hartman `C² ⟹ C^∞` Bootstrap, Equatorial Reflection, and Unmarked Non-Isometry -/

private lemma contDiffOn_succ_of_pderiv4 {n : ℕ} {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hdf : DifferentiableOn ℝ f U)
    (hpd : ∀ a : Fin 4, ContDiffOn ℝ (n : WithTop ℕ∞) (pderiv4 a f) U) :
    ContDiffOn ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) f U := by
  have hcast : (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hdf, fun h => by simp at h, ?_⟩
  have hfd_eq : ∀ x : Vec4, fderiv ℝ f x = ∑ a : Fin 4, (pderiv4 a f x) • coordCLM4 a := by
    intro x; ext v
    rw [fderiv_apply_eq_sum_pderiv4, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [coordCLM4_apply, smul_eq_mul, mul_comm]
  exact (ContDiffOn.sum fun a _ => (hpd a).smul contDiffOn_const).congr fun x _ => hfd_eq x

lemma christoffel4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ x ∈ U, g₁ x = g₂ x) {x : Vec4} (hx : x ∈ U) (c a b : Fin 4) :
    christoffel4 g₁ x c a b = christoffel4 g₂ x c a b := by
  unfold christoffel4
  rw [heq x hx]
  congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
  have hpd : ∀ u p q : Fin 4,
      pderiv4 u (fun z => g₁ z p q) x = pderiv4 u (fun z => g₂ z p q) x := fun u p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ u
    filter_upwards [hU.mem_nhds hx] with z hz
    exact congr_fun (congr_fun (heq z hz) p) q
  rw [hpd a b ρ, hpd b a ρ, hpd ρ a b]

/-- **Calabi–Hartman / Myers–Steenrod `C² ⟹ C^∞` smoothness bootstrap** for unmarked local
isometries between smooth nondegenerate symmetric metrics on open subsets of `ℝ⁴`. -/
theorem contDiffOn_top_of_isLocalIsometry4 {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {g₁ g₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k g₁ g₂ U₁ U₂ ψ)
    (hg₁ : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g₁ x μ ν) U₁)
    (hg₂ : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g₂ y μ ν) U₂)
    (hg₂_symm : ∀ y ∈ U₂, (g₂ y).IsSymm)
    (hdet₁ : ∀ x ∈ U₁, (g₁ x).det ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ := by
  have hψ2 : ContDiffOn ℝ (2 : WithTop ℕ∞) ψ U₁ :=
    hψ.contDiff.of_le (WithTop.coe_le_coe.mpr hk)
  have hdet₂_ψ : ∀ x ∈ U₁, (g₂ (ψ x)).det ≠ 0 := by
    intro x hx
    have hd := hdet₁ x hx
    rw [← hψ.pullback_metric x hx] at hd
    unfold pullbackSym2_4 at hd
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    intro h0; exact hd (by rw [h0]; ring)
  have hpde : ∀ x ∈ U₁, ∀ r a b : Fin 4,
      pderiv4 a (pderiv4 b (fun z => ψ z r)) x =
        (∑ c : Fin 4, jacobianMat4 ψ x r c * christoffel4 g₁ x c a b) -
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) := by
    intro x hx r a b
    have hJ : IsUnit (jacobianMat4 ψ x).det :=
      isUnit_iff_ne_zero.mpr (hψ.jacobian_det_ne_zero x hx)
    have hG : IsUnit (g₂ (ψ x)).det := isUnit_iff_ne_zero.mpr (hdet₂_ψ x hx)
    have hg₂_1 : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun z => g₂ z p q) U₂ := fun p q =>
      (hg₂ p q).of_le (by simp)
    have hlaw : ∀ c : Fin 4,
        christoffel4 g₁ x c a b =
          ∑ m : Fin 4, (jacobianMat4 ψ x)⁻¹ c m *
            ((∑ p : Fin 4, ∑ q : Fin 4,
                christoffel4 g₂ (ψ x) m p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
             pderiv4 a (pderiv4 b (fun z => ψ z m)) x) := fun c => by
      rw [← christoffel4_congr_open hψ.isOpen_src hψ.pullback_metric hx c a b]
      exact christoffel4_pullback_on hψ.isOpen_src hψ.isOpen_dst hψ.mapsTo hψ2 hg₂_1 hg₂_symm
        hx hJ hG c a b
    have hmul : ∑ c : Fin 4, jacobianMat4 ψ x r c * christoffel4 g₁ x c a b =
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
        pderiv4 a (pderiv4 b (fun z => ψ z r)) x := by
      simp_rw [hlaw, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have hinv := Matrix.mul_nonsing_inv (jacobianMat4 ψ x) hJ
      have hcollapse : ∀ m : Fin 4,
          (∑ c : Fin 4, jacobianMat4 ψ x r c * (jacobianMat4 ψ x)⁻¹ c m) =
            if r = m then (1 : ℝ) else 0 := fun m => by
        have hm := congr_fun (congr_fun hinv r) m
        simpa [Matrix.mul_apply, Matrix.one_apply] using hm
      calc
        ∑ y : Fin 4, ∑ x_1 : Fin 4,
            jacobianMat4 ψ x r x_1 * (jacobianMat4 ψ x)⁻¹ x_1 y *
              ((∑ p : Fin 4, ∑ q : Fin 4,
                  christoffel4 g₂ (ψ x) y p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
                pderiv4 a (pderiv4 b (fun z => ψ z y)) x)
          = ∑ y : Fin 4,
              (∑ x_1 : Fin 4, jacobianMat4 ψ x r x_1 * (jacobianMat4 ψ x)⁻¹ x_1 y) *
              ((∑ p : Fin 4, ∑ q : Fin 4,
                  christoffel4 g₂ (ψ x) y p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
                pderiv4 a (pderiv4 b (fun z => ψ z y)) x) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]
        _ = (∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
            pderiv4 a (pderiv4 b (fun z => ψ z r)) x := by
              simp_rw [hcollapse]; simp
    linarith
  have hchr₁ : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g₁ x c a b) U₁ :=
    fun c a b => contDiffOn_christoffel4 hψ.isOpen_src hg₁ hdet₁ c a b
  -- Note `g₂` might only be known nondegenerate along `ψ '' U₁`; shrink `U₂` to
  -- `U₂' := {y ∈ U₂ | (g₂ y).det ≠ 0}` which is open and contains `ψ '' U₁`.
  let U₂' : Set Vec4 := {y ∈ U₂ | (g₂ y).det ≠ 0}
  have hU₂'_open : IsOpen U₂' := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hydet⟩
    have hcd_det : ContinuousAt (fun z => (g₂ z).det) y := by
      have hg_at : ∀ a b : Fin 4, ContDiffAt ℝ (1 : ℕ∞ω) (fun z => g₂ z a b) y :=
        fun a b => ((hg₂ a b).of_le (by simp)).contDiffAt (hψ.isOpen_dst.mem_nhds hyU)
      exact (contDiffAt_matrix_det4 hg_at).continuousAt
    exact Filter.inter_mem (hψ.isOpen_dst.mem_nhds hyU) (hcd_det.eventually_ne hydet)
  have hmaps' : MapsTo ψ U₁ U₂' := fun x hx => ⟨hψ.mapsTo hx, hdet₂_ψ x hx⟩
  have hchr₂ : ∀ r p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel4 g₂ y r p q) U₂' :=
    fun r p q => contDiffOn_christoffel4 hU₂'_open
      (fun a b => (hg₂ a b).mono fun _ hz => hz.1) (fun _ hz => hz.2) r p q
  have hboot : ∀ m : ℕ, ContDiffOn ℝ (((m + 2 : ℕ) : WithTop ℕ∞)) ψ U₁ := by
    intro m
    induction m with
    | zero => simpa using hψ2
    | succ m ih =>
      have hcoord : ∀ r : Fin 4,
          ContDiffOn ℝ (((m + 2 : ℕ) : WithTop ℕ∞)) (fun z => ψ z r) U₁ :=
        fun r => (contDiff_coord4 r).comp_contDiffOn ih
      have hJ_cd : ∀ p a : Fin 4,
          ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (fun z => jacobianMat4 ψ z p a) U₁ := by
        intro p a x hx
        have hfx : ContDiffAt ℝ (((m + 2 : ℕ) : ℕ∞ω)) (fun z => ψ z p) x :=
          (hcoord p).contDiffAt (hψ.isOpen_src.mem_nhds hx)
        exact (contDiffAt_pderiv4 a hfx (by norm_cast)).contDiffWithinAt
      have hJ_diff : ∀ r b : Fin 4, DifferentiableOn ℝ (pderiv4 b (fun z => ψ z r)) U₁ :=
        fun r b => (hJ_cd r b).differentiableOn (by simp)
      have hψ_diff : ∀ r : Fin 4, DifferentiableOn ℝ (fun z => ψ z r) U₁ :=
        fun r => (hcoord r).differentiableOn (by simp)
      have hdd_cd : ∀ r a b : Fin 4,
          ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
            (pderiv4 a (pderiv4 b (fun z => ψ z r))) U₁ := by
        intro r a b
        have hrhs1 : ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
            (fun x => ∑ c : Fin 4, jacobianMat4 ψ x r c * christoffel4 g₁ x c a b) U₁ :=
          ContDiffOn.sum fun c _ =>
            (hJ_cd r c).mul ((hchr₁ c a b).of_le (WithTop.coe_le_coe.mpr le_top))
        have hrhs2 : ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
            (fun x => ∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) U₁ :=
          ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => by
            have hle_m : (((m + 1 : ℕ) : WithTop ℕ∞)) ≤ (((m + 2 : ℕ) : WithTop ℕ∞)) :=
              WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_succ _))
            have hcomp : ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
                (fun x => christoffel4 g₂ (ψ x) r p q) U₁ :=
              ((hchr₂ r p q).of_le (WithTop.coe_le_coe.mpr le_top)).comp
                (ih.of_le hle_m) hmaps'
            exact (hcomp.mul (hJ_cd p a)).mul (hJ_cd q b)
        exact (hrhs1.sub hrhs2).congr fun x hx => hpde x hx r a b
      have hJ_succ : ∀ r b : Fin 4,
          ContDiffOn ℝ (((m + 2 : ℕ) : WithTop ℕ∞)) (pderiv4 b (fun z => ψ z r)) U₁ :=
        fun r b => contDiffOn_succ_of_pderiv4 hψ.isOpen_src (hJ_diff r b) (fun a => hdd_cd r a b)
      have hcoord_succ : ∀ r : Fin 4,
          ContDiffOn ℝ (((m + 3 : ℕ) : WithTop ℕ∞)) (fun z => ψ z r) U₁ :=
        fun r => contDiffOn_succ_of_pderiv4 hψ.isOpen_src (hψ_diff r) (fun b => hJ_succ r b)
      exact (ContDiffOn.sum fun r _ =>
        (hcoord_succ r).smul contDiffOn_const).congr fun x _ => vec4_eq_sum_basisVec4 (ψ x)
  rw [contDiffOn_infty]
  intro n
  rcases lt_or_ge n 2 with hn | hn
  · exact (hboot 0).of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega)))
  · have hsub : (n - 2) + 2 = n := by omega
    simpa [hsub] using hboot (n - 2)

/-! #### 2.2 Equatorial-reflection isometry `y ↦ -y` and parity transformation of multipoles -/

/-- Parity of Legendre polynomials: `P_n(-y) = (-1)^n P_n(y)`. -/
lemma legendreP_neg (n : ℕ) (y : ℝ) :
    legendreP n (-y) = (-1 : ℝ) ^ n * legendreP n y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendreP, legendrePoly]
    | 1 => simp [legendreP, legendrePoly]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      unfold legendreP at h1 h0 ⊢
      simp only [legendrePoly, eval_sub, eval_mul, eval_C, eval_X]
      rw [h1, h0, pow_succ, pow_succ]
      ring

/-- Parity-reflected multipole sequence `q_neg n = (-1)^n q_n`. -/
def parityFlipMultipoles (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * q n

/-- Equatorial reflection `(v, r, y, φ) ↦ (v, r, -y, φ)` on `ℝ⁴`. -/
def equatorialReflect4 (x : Vec4) : Vec4 :=
  mkVec4 (x 0) (x 1) (-x 2) (x 3)

@[simp] lemma equatorialReflect4_involutive (x : Vec4) :
    equatorialReflect4 (equatorialReflect4 x) = x := by
  ext i; fin_cases i <;> simp [equatorialReflect4]

lemma contDiff_equatorialReflect4 : ContDiff ℝ (⊤ : ℕ∞) equatorialReflect4 := by
  have heq : equatorialReflect4 = fun x : Vec4 =>
      x 0 • basisVec4 0 + x 1 • basisVec4 1 + (-x 2) • basisVec4 2 + x 3 • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [equatorialReflect4, basisVec4_apply]
  rw [heq]
  exact ((((contDiff_coord4 0).smul contDiff_const).add
    ((contDiff_coord4 1).smul contDiff_const)).add
    ((contDiff_coord4 2).neg.smul contDiff_const)).add
    ((contDiff_coord4 3).smul contDiff_const)

lemma jacobianMat4_equatorialReflect4 (x : Vec4) :
    jacobianMat4 equatorialReflect4 x =
      !![(1 : ℝ), 0,  0, 0;
         0,       1,  0, 0;
         0,       0, -1, 0;
         0,       0,  0, 1] := by
  have hd2 : DifferentiableAt ℝ (fun z : Vec4 => -z 2) x := (differentiableAt_coord4 2 x).neg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, equatorialReflect4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 x
  · exact pderiv4_coord 1 0 x
  · exact pderiv4_coord 2 0 x
  · exact pderiv4_coord 3 0 x
  · exact pderiv4_coord 0 1 x
  · exact pderiv4_coord 1 1 x
  · exact pderiv4_coord 2 1 x
  · exact pderiv4_coord 3 1 x
  · rw [pderiv4_neg 0, pderiv4_coord 0 2 x]; simp
  · rw [pderiv4_neg 1, pderiv4_coord 1 2 x]; simp
  · rw [pderiv4_neg 2, pderiv4_coord 2 2 x]; simp
  · rw [pderiv4_neg 3, pderiv4_coord 3 2 x]; simp
  · exact pderiv4_coord 0 3 x
  · exact pderiv4_coord 1 3 x
  · exact pderiv4_coord 2 3 x
  · exact pderiv4_coord 3 3 x

lemma det_jacobianMat4_equatorialReflect4 (x : Vec4) :
    (jacobianMat4 equatorialReflect4 x).det = -1 := by
  rw [jacobianMat4_equatorialReflect4, det_block2_2_mat4]; ring

private lemma weylReduced_parityFlip (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylReducedU N (parityFlipMultipoles q) r (-y) = weylReducedU N q r y ∧
    weylReducedPhi N (parityFlipMultipoles q) r (-y) = -weylReducedPhi N q r y ∧
    weylReducedSigma N (parityFlipMultipoles q) r (-y) = weylReducedSigma N q r y ∧
    weylReducedV N (parityFlipMultipoles q) r (-y) = weylReducedV N q r y := by
  have hpow_even : ∀ n : ℕ, (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := fun n => by
    rw [← mul_pow]; norm_num
  have hpow_odd : ∀ {n : ℕ}, 2 ≤ n → (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) = -1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    linear_combination -1 * hpow_even m
  have hpow_sub2 : ∀ {n : ℕ}, 2 ≤ n → (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 2) = 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    linear_combination hpow_even m
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylReducedU parityFlipMultipoles
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [legendreP_neg]
    linear_combination (q n * r ^ (n - 2) * legendreP n y) * hpow_even n
  · unfold weylReducedPhi parityFlipMultipoles
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [legendreP_neg]
    linear_combination (q n * r ^ (n - 2) * legendreP (n - 1) y) *
      hpow_odd (Finset.mem_Icc.mp hn).1
  · unfold weylReducedSigma parityFlipMultipoles
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 := (Finset.mem_Icc.mp hn).1
    rw [legendreP_neg, legendreP_neg]
    linear_combination
      -(q n * r ^ (n - 2) * y * legendreP (n - 1) y) * hpow_odd hn2 -
      (q n * r ^ (n - 2) * legendreP (n - 2) y) * hpow_sub2 hn2
  · unfold weylReducedV parityFlipMultipoles
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    have hn2 := (Finset.mem_Icc.mp hn).1
    have hk2 := (Finset.mem_Icc.mp hk).1
    rw [legendreP_neg n, legendreP_neg k, legendreP_neg (n - 1), legendreP_neg (k - 1)]
    set c := ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k - 4)
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) = 1 := by
      calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k)
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
        _ = 1 * 1 := by rw [hpow_even n, hpow_even k]
        _ = 1 := mul_one 1
    have h2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (k - 1)) = 1 := by
      calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (k - 1))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1)) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1)) := by ring
        _ = (-1) * (-1) := by rw [hpow_odd hn2, hpow_odd hk2]
        _ = 1 := by norm_num
    linear_combination
      (c * legendreP n y * legendreP k y) * h1 -
      (c * legendreP (n - 1) y * legendreP (k - 1) y) * h2

lemma dekBlocks_parityFlip (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    dekEUs N (parityFlipMultipoles q) r (-y) = dekEUs N q r y ∧
    dekEVs N (parityFlipMultipoles q) r (-y) = dekEVs N q r y ∧
    dekBs a₀ N (parityFlipMultipoles q) r (-y) = dekBs a₀ N q r y ∧
    dekDen a₀ N (parityFlipMultipoles q) r (-y) = dekDen a₀ N q r y ∧
    dekF00 a₀ N (parityFlipMultipoles q) r (-y) = dekF00 a₀ N q r y ∧
    dekF01 a₀ N (parityFlipMultipoles q) r (-y) = dekF01 a₀ N q r y ∧
    dekF03 a₀ N (parityFlipMultipoles q) r (-y) = dekF03 a₀ N q r y ∧
    dekF11 a₀ N (parityFlipMultipoles q) r (-y) = dekF11 a₀ N q r y ∧
    dekF13 a₀ N (parityFlipMultipoles q) r (-y) = dekF13 a₀ N q r y ∧
    dekF33 a₀ N (parityFlipMultipoles q) r (-y) = dekF33 a₀ N q r y := by
  obtain ⟨hU, hPhi, hSig, hV⟩ := weylReduced_parityFlip N q r y
  have hSh : dekSh N (parityFlipMultipoles q) r (-y) = -dekSh N q r y := by
    unfold dekSh; rw [hPhi]; simp only [mul_neg, neg_neg]; ring
  have hCh : dekCh N (parityFlipMultipoles q) r (-y) = dekCh N q r y := by
    unfold dekCh; rw [hPhi]; simp only [mul_neg, neg_neg]; ring
  have hUp : dekUp N (parityFlipMultipoles q) r (-y) = dekUp N q r y := by
    unfold dekUp; rw [hU]
  have hVp : dekVp N (parityFlipMultipoles q) r (-y) = dekVp N q r y := by
    unfold dekVp; rw [hV]
  have hDA3 : dekDA3 a₀ N (parityFlipMultipoles q) r (-y) = dekDA3 a₀ N q r y := by
    unfold dekDA3; rw [hSh, hSig]; ring
  have hDB : dekDB a₀ N (parityFlipMultipoles q) r (-y) = dekDB a₀ N q r y := by
    unfold dekDB; rw [hSh, hCh, hSig]; ring
  have hDCt : dekDCt a₀ N (parityFlipMultipoles q) r (-y) = dekDCt a₀ N q r y := by
    unfold dekDCt; rw [hSh, hCh, hSig]; ring
  have hDDt : dekDDt a₀ N (parityFlipMultipoles q) r (-y) = dekDDt a₀ N q r y := by
    unfold dekDDt; rw [hSh, hCh, hSig]; ring
  have hEUs : dekEUs N (parityFlipMultipoles q) r (-y) = dekEUs N q r y := by
    unfold dekEUs; rw [hUp]
  have hEVs : dekEVs N (parityFlipMultipoles q) r (-y) = dekEVs N q r y := by
    unfold dekEVs; rw [hVp]
  have hBs : dekBs a₀ N (parityFlipMultipoles q) r (-y) = dekBs a₀ N q r y := by
    unfold dekBs; rw [hDB]; ring
  have hDen : dekDen a₀ N (parityFlipMultipoles q) r (-y) = dekDen a₀ N q r y := by
    unfold dekDen; rw [hEUs, hBs]
  have hComb : dekCombCt a₀ N (parityFlipMultipoles q) r (-y) = dekCombCt a₀ N q r y := by
    unfold dekCombCt; rw [hEUs, hDCt, hUp]; ring
  refine ⟨hEUs, hEVs, hBs, hDen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dekF00; rw [hDDt]; ring
  · unfold dekF01; rw [hDDt, hComb]; ring
  · unfold dekF03; rw [hDDt, hComb]; ring
  · unfold dekF11; rw [hDDt, hDA3, hEUs, hDB, hEVs, hVp, hComb, hUp]; ring
  · unfold dekF13; rw [hDDt, hEUs, hDA3, hUp, hComb]; ring
  · unfold dekF33; rw [hDDt, hEUs, hDA3, hUp, hComb]; ring

/-- Equatorial reflection `y ↦ -y` pulls back `distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q)`
identically to `distortedExtremalKerrMetric4 a₀ N q` at every `x ∈ ℝ⁴`. -/
theorem equatorialReflect4_pullback_dek (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    pullbackSym2_4 equatorialReflect4
      (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q)) x =
      distortedExtremalKerrMetric4 a₀ N q x := by
  obtain ⟨hEUs, hEVs, hBs, hDen, h00, h01, h03, h11, h13, h33⟩ :=
    dekBlocks_parityFlip a₀ N q (x 1) (x 2)
  unfold pullbackSym2_4
  rw [jacobianMat4_equatorialReflect4]
  have hx1 : (equatorialReflect4 x) 1 = x 1 := by simp [equatorialReflect4]
  have hx2 : (equatorialReflect4 x) 2 = -(x 2) := by simp [equatorialReflect4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [distortedExtremalKerrMetric4, hx1, hx2, hEUs, hEVs, hBs, hDen, h00, h01, h03,
      h11, h13, h33, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    ring

lemma mapsTo_equatorialReflect4_dekDomain (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    MapsTo equatorialReflect4 (distortedExtremalKerrDomain4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N (parityFlipMultipoles q)) := by
  intro x ⟨hy, hB⟩
  refine ⟨by simpa [equatorialReflect4] using hy, ?_⟩
  have hBs := (dekBlocks_parityFlip a₀ N q (x 1) (x 2)).2.2.1
  rw [dekBs_eq_distortedExtremalKerrB, dekBs_eq_distortedExtremalKerrB] at hBs
  simpa [equatorialReflect4, hBs] using hB

end TruthMines.BlackHoleUniqueness
