import Mathlib.NumberTheory.Chebyshev
import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieveKernels

/-!
# Multi-Site Probed Continuum Pairings, Smooth Simplex Approximations, and Euler Asymptotics

Bridges the 1-site Bromwich–Laplace probe kernels (`probe1Density`, `probe2Density`) from
`ProbedOrdinarySieveKernels.lean` to `(k + 1)`-dimensional continuum multi-site pairings,
constructs smooth exponential-B-spline approximations to arbitrary coordinate polynomials on
dilated simplices, and evaluates the finite-prime local sieve expectation in the `(log R, w₀) → ∞`
limit via `sum_totient_inv_log_pow_approx` and Chebyshev prime-reciprocal bounds.
-/

set_option autoImplicit false

open scoped BigOperators Interval
open Complex MeasureTheory Set Filter Topology TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Multi-Site Continuum Insertion Pairings and Marginal `L¹ × L^∞` Bounds -/

lemma abs_integral_le_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hg_int : Integrable g μ) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hfg : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm f).trans
      (integral_mono_ae hf.norm hg_int (hfg.mono fun x hx => by simpa using hx))
  · rw [integral_undef hf, abs_zero]
    exact integral_nonneg_of_ae hg_nn

lemma integrable_ite_Icc_const (B c : ℝ) :
    Integrable (fun t : ℝ => if 0 ≤ t ∧ t ≤ B then c else 0) volume := by
  have heq : (fun t : ℝ => if 0 ≤ t ∧ t ≤ B then c else 0) =
      (Set.Icc (0 : ℝ) B).indicator (fun _ => c) := by
    ext t; by_cases ht : 0 ≤ t ∧ t ≤ B <;> simp [Set.indicator, ht]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := by simp)

lemma integral_ite_Icc_const {B : ℝ} (hB : 0 ≤ B) (c : ℝ) :
    (∫ t : ℝ, if 0 ≤ t ∧ t ≤ B then c else 0) = B * c := by
  have heq : (fun t : ℝ => if 0 ≤ t ∧ t ≤ B then c else 0) =
      (Set.Icc (0 : ℝ) B).indicator (fun _ => c) := by
    ext t; by_cases ht : 0 ≤ t ∧ t ≤ B <;> simp [Set.indicator, ht]
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hB, smul_eq_mul]

/-- Local probe insertion mode at a single coordinate site: zero, one, or two smooth probes. -/
inductive SiteInsertion
  | none : SiteInsertion
  | one (P : SmoothTruncProbe) : SiteInsertion
  | two (P1 P2 : SmoothTruncProbe) : SiteInsertion

namespace SiteInsertion

/-- Total logarithmic support budget consumed by a 1-site probe insertion. -/
noncomputable def cutoff : SiteInsertion → ℝ
  | .none => 0
  | .one P => P.cutoff
  | .two P1 P2 => P1.cutoff + P2.cutoff

lemma cutoff_nonneg : ∀ ins : SiteInsertion, 0 ≤ ins.cutoff
  | .none => le_rfl
  | .one P => P.cutoff_pos.le
  | .two P1 P2 => add_nonneg P1.cutoff_pos.le P2.cutoff_pos.le

/-- Whether a site carries at least one active probe. -/
def isActive : SiteInsertion → Bool
  | .none => false
  | .one _ => true
  | .two _ _ => true

end SiteInsertion

/-- Real-valued 1-site continuum operator associated to a `SiteInsertion`. -/
noncomputable def siteInsertionApply : SiteInsertion → (ℝ → ℝ → ℝ) → ℝ
  | .none, f => ∫ t : ℝ, if 0 ≤ t then f t t else 0
  | .one P, f =>
      ∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * f x y else 0
  | .two P1 P2, f =>
      ∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * f x y else 0

/-- Complex-valued 1-site continuum operator associated to a `SiteInsertion`. -/
noncomputable def siteInsertionApplyC : SiteInsertion → (ℝ → ℝ → ℂ) → ℂ
  | .none, f => ∫ t : ℝ, if 0 ≤ t then f t t else 0
  | .one P, f =>
      ∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then (probe1Density P x y : ℂ) * f x y else 0
  | .two P1 P2, f =>
      ∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then (probe2Density P1 P2 x y : ℂ) * f x y else 0

lemma ofReal_siteInsertionApply (ins : SiteInsertion) (f : ℝ → ℝ → ℝ) :
    ((siteInsertionApply ins f : ℝ) : ℂ) =
      siteInsertionApplyC ins (fun x y => ((f x y : ℝ) : ℂ)) := by
  cases ins with
  | none =>
    dsimp [siteInsertionApply, siteInsertionApplyC]
    refine integral_ofReal.symm.trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
    dsimp only
    by_cases ht : 0 ≤ t <;> simp [ht]
  | one P =>
    dsimp [siteInsertionApply, siteInsertionApplyC]
    refine integral_ofReal.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only
    refine integral_ofReal.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy]; push_cast; rfl
    · rw [ite_eq_right hxy, ite_eq_right hxy]; push_cast; rfl
  | two P1 P2 =>
    dsimp [siteInsertionApply, siteInsertionApplyC]
    refine integral_ofReal.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only
    refine integral_ofReal.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy]; push_cast; rfl
    · rw [ite_eq_right hxy, ite_eq_right hxy]; push_cast; rfl

/-- Iterated `n`-site real continuum pairing for `cfg : Fin n → SiteInsertion`. -/
noncomputable def multiSitePairing :
    (n : ℕ) → (Fin n → SiteInsertion) → ((Fin n → ℝ) → (Fin n → ℝ) → ℝ) → ℝ
  | 0, _, Φ => Φ Fin.elim0 Fin.elim0
  | n + 1, cfg, Φ =>
      siteInsertionApply (cfg 0) (fun x₀ y₀ =>
        multiSitePairing n (Fin.tail cfg) (fun x' y' =>
          Φ (Fin.cons x₀ x') (Fin.cons y₀ y')))

/-- Iterated `n`-site complex continuum pairing for `cfg : Fin n → SiteInsertion`. -/
noncomputable def multiSitePairingC :
    (n : ℕ) → (Fin n → SiteInsertion) → ((Fin n → ℝ) → (Fin n → ℝ) → ℂ) → ℂ
  | 0, _, Φ => Φ Fin.elim0 Fin.elim0
  | n + 1, cfg, Φ =>
      siteInsertionApplyC (cfg 0) (fun x₀ y₀ =>
        multiSitePairingC n (Fin.tail cfg) (fun x' y' =>
          Φ (Fin.cons x₀ x') (Fin.cons y₀ y')))

lemma ofReal_multiSitePairing :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion) (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      ((multiSitePairing n cfg Φ : ℝ) : ℂ) =
        multiSitePairingC n cfg (fun x y => ((Φ x y : ℝ) : ℂ))
  | 0, _, _ => rfl
  | n + 1, cfg, Φ => by
      dsimp [multiSitePairing, multiSitePairingC]
      rw [ofReal_siteInsertionApply]
      congr 1
      ext x₀ y₀
      exact ofReal_multiSitePairing n (Fin.tail cfg) _

lemma multiSitePairing_zero_fn :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion),
      multiSitePairing n cfg (fun _ _ => 0) = 0
  | 0, _ => rfl
  | n + 1, cfg => by
      dsimp [multiSitePairing]
      simp_rw [multiSitePairing_zero_fn n (Fin.tail cfg)]
      cases cfg 0 <;> simp [siteInsertionApply]

lemma siteInsertionApply_const_mul (ins : SiteInsertion) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    siteInsertionApply ins (fun x y => c * f x y) = c * siteInsertionApply ins f := by
  cases ins with
  | none =>
    dsimp [siteInsertionApply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : 0 ≤ t <;> simp [ht]
  | one P =>
    dsimp [siteInsertionApply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy]; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]
  | two P1 P2 =>
    dsimp [siteInsertionApply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy]; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]

lemma multiSitePairing_const_mul :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion) (c : ℝ) (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      multiSitePairing n cfg (fun x y => c * Φ x y) = c * multiSitePairing n cfg Φ
  | 0, _, _, _ => rfl
  | n + 1, cfg, c, Φ => by
      dsimp [multiSitePairing]
      simp_rw [multiSitePairing_const_mul n (Fin.tail cfg) c _]
      exact siteInsertionApply_const_mul (cfg 0) c _

/-- Exact 1-site Laplace transform corresponding to `ins : SiteInsertion` at `(s, t)` (`Re > 0`). -/
noncomputable def siteInsertionLaplace (ins : SiteInsertion) (s t : ℂ) : ℂ :=
  match ins with
  | .none => 1 / (s + t)
  | .one P => laplace2D (fun x y => (probe1Density P x y : ℂ)) s t
  | .two P1 P2 => laplace2D (fun x y => (probe2Density P1 P2 x y : ℂ)) s t

lemma siteInsertionApplyC_mul_const (ins : SiteInsertion) (f : ℝ → ℝ → ℂ) (c : ℂ) :
    siteInsertionApplyC ins (fun x y => f x y * c) = siteInsertionApplyC ins f * c := by
  cases ins with
  | none =>
    dsimp [siteInsertionApplyC]
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : 0 ≤ t <;> simp [ht]
  | one P =>
    dsimp [siteInsertionApplyC]
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy, mul_assoc]
    · rw [ite_eq_right hxy, ite_eq_right hxy, zero_mul]
  | two P1 P2 =>
    dsimp [siteInsertionApplyC]
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy, mul_assoc]
    · rw [ite_eq_right hxy, ite_eq_right hxy, zero_mul]

lemma siteInsertionApplyC_exp (ins : SiteInsertion) {s t : ℂ}
    (hs : 0 < s.re) (ht : 0 < t.re) :
    siteInsertionApplyC ins
        (fun x y => Complex.exp (-(x : ℂ) * s - (y : ℂ) * t)) =
      siteInsertionLaplace ins s t := by
  cases ins with
  | none =>
    dsimp [siteInsertionApplyC, siteInsertionLaplace]
    have hre : 0 < (s + t).re := by simp [add_re]; linarith
    have h1 := laplace1D_const_one hre
    dsimp [laplace1D] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases hu : 0 ≤ u
    · rw [ite_eq_left hu, ite_eq_left hu, mul_one]
      congr 1; ring
    · rw [ite_eq_right hu, ite_eq_right hu]
  | one P =>
    dsimp [siteInsertionApplyC, siteInsertionLaplace, laplace2D]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy, mul_comm]
    · rw [ite_eq_right hxy, ite_eq_right hxy]
  | two P1 P2 =>
    dsimp [siteInsertionApplyC, siteInsertionLaplace, laplace2D]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : 0 ≤ x ∧ 0 ≤ y
    · rw [ite_eq_left hxy, ite_eq_left hxy, mul_comm]
    · rw [ite_eq_right hxy, ite_eq_right hxy]

/-- **Exact Multi-Site Exponential Laplace Factorization**:
On a factored exponential pair `∏_{i < n} exp(-x_i s_i - y_i t_i)` with `Re(s_i), Re(t_i) > 0`,
`multiSitePairingC n cfg` factors into `∏_{i < n} siteInsertionLaplace (cfg i) (s i) (t i)`. -/
theorem multiSitePairingC_exp_eq :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion) (s t : Fin n → ℂ),
      (∀ i : Fin n, 0 < (s i).re) → (∀ i : Fin n, 0 < (t i).re) →
      multiSitePairingC n cfg
          (fun x y => ∏ i : Fin n, Complex.exp (-(x i : ℂ) * s i - (y i : ℂ) * t i)) =
        ∏ i : Fin n, siteInsertionLaplace (cfg i) (s i) (t i)
  | 0, _, _, _, _, _ => by simp [multiSitePairingC]
  | n + 1, cfg, s, t, hs, ht => by
      dsimp [multiSitePairingC]
      have hpull :
          (fun x₀ y₀ : ℝ =>
            multiSitePairingC n (Fin.tail cfg) (fun x' y' : Fin n → ℝ =>
              ∏ i : Fin (n + 1),
                Complex.exp (-((Fin.cons (α := fun _ => ℝ) x₀ x' i : ℝ) : ℂ) * s i -
                  ((Fin.cons (α := fun _ => ℝ) y₀ y' i : ℝ) : ℂ) * t i))) =
          fun x₀ y₀ : ℝ =>
            Complex.exp (-(x₀ : ℂ) * s 0 - (y₀ : ℂ) * t 0) *
              multiSitePairingC n (Fin.tail cfg) (fun x' y' =>
                ∏ j : Fin n,
                  Complex.exp (-(x' j : ℂ) * Fin.tail s j - (y' j : ℂ) * Fin.tail t j)) := by
        ext x₀ y₀
        have hcons :
            (fun x' y' : Fin n → ℝ =>
              ∏ i : Fin (n + 1),
                Complex.exp (-((Fin.cons (α := fun _ => ℝ) x₀ x' i : ℝ) : ℂ) * s i -
                  ((Fin.cons (α := fun _ => ℝ) y₀ y' i : ℝ) : ℂ) * t i)) =
            fun x' y' : Fin n → ℝ =>
              Complex.exp (-(x₀ : ℂ) * s 0 - (y₀ : ℂ) * t 0) *
                ∏ j : Fin n,
                  Complex.exp (-(x' j : ℂ) * Fin.tail s j - (y' j : ℂ) * Fin.tail t j) := by
          ext x' y'
          rw [Fin.prod_univ_succ]
          rfl
        rw [hcons]
        let c0 : ℂ := Complex.exp (-(x₀ : ℂ) * s 0 - (y₀ : ℂ) * t 0)
        have hconst_left : ∀ (m : ℕ) (cfg_m : Fin m → SiteInsertion)
            (Ψ : (Fin m → ℝ) → (Fin m → ℝ) → ℂ) (c : ℂ),
            multiSitePairingC m cfg_m (fun u v => c * Ψ u v) =
              c * multiSitePairingC m cfg_m Ψ := by
          intro m
          induction m with
          | zero => intros; rfl
          | succ m ihm =>
            intro cfg_m Ψ c
            dsimp [multiSitePairingC]
            simp_rw [ihm (Fin.tail cfg_m) _ c, mul_comm c _]
            rw [siteInsertionApplyC_mul_const, mul_comm]
        exact hconst_left n (Fin.tail cfg) _ c0
      rw [hpull, siteInsertionApplyC_mul_const,
        siteInsertionApplyC_exp (cfg 0) (hs 0) (ht 0),
        multiSitePairingC_exp_eq n (Fin.tail cfg) (Fin.tail s) (Fin.tail t)
          (fun j => hs j.succ) (fun j => ht j.succ),
        Fin.prod_univ_succ]
      rfl

/-- Iterated `ℝ^n` nonneg-orthant integral equals `∫ x : Fin n → ℝ, ...` when supported on `[0, ∞)^n`. -/
lemma multiSitePairing_all_none_eq_integral :
    ∀ (n : ℕ) (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      Integrable (fun x => Φ x x) volume →
      (∀ x : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ x i) → Φ x x = 0) →
      multiSitePairing n (fun _ => .none) Φ = ∫ x : Fin n → ℝ, Φ x x
  | 0, Φ, _, _ => by
      dsimp [multiSitePairing]
      have hcongr : ∀ s : Fin 0 → ℝ, Φ s s = Φ Fin.elim0 Fin.elim0 :=
        fun s => by rw [Subsingleton.elim s Fin.elim0]
      simp_rw [hcongr, MeasureTheory.integral_const]
      have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
          ext s; simp
        rw [huniv, MeasureTheory.volume_pi_pi]; simp
      simp [Measure.real, hvol]
  | n + 1, Φ, hg, hsupp => by
      dsimp [multiSitePairing, siteInsertionApply]
      let g : (Fin (n + 1) → ℝ) → ℝ := fun x => Φ x x
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he_mp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
        intro ⟨x₀, x'⟩; ext i; refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
      have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
          (volume.prod volume) := by
        have h1 := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
        have heq_fn : (g ∘ ⇑e.symm) = fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2) := by
          ext p; dsimp [Function.comp]; rw [hsymm]
        rwa [heq_fn] at h1
      have hslice : ∀ᵐ x₀ : ℝ, Integrable (fun x' : Fin n → ℝ => g (Fin.cons x₀ x')) volume :=
        hprod_int.prod_right_ae
      have hint_eq : (∫ x : Fin (n + 1) → ℝ, g x) =
          ∫ x₀ : ℝ, ∫ x' : Fin n → ℝ, g (Fin.cons x₀ x') := by
        have h1 := he_mp.symm.integral_comp' (g := g)
        simp_rw [hsymm] at h1
        rw [← h1, integral_prod _ hprod_int]
      change (∫ t : ℝ, if 0 ≤ t then
          multiSitePairing n (fun _ => .none)
            (fun x' y' => Φ (Fin.cons t x') (Fin.cons t y')) else 0) =
        ∫ x : Fin (n + 1) → ℝ, g x
      rw [hint_eq]
      refine integral_congr_ae (hslice.mono fun x₀ hx₀_int => ?_)
      dsimp only
      by_cases hx₀ : 0 ≤ x₀
      · rw [ite_eq_left hx₀]
        exact multiSitePairing_all_none_eq_integral n
          (fun x' y' => Φ (Fin.cons x₀ x') (Fin.cons x₀ y')) hx₀_int
          (fun x' hx' => hsupp (Fin.cons x₀ x') (fun hall => hx' (fun j => by simpa using hall j.succ)))
      · rw [ite_eq_right hx₀]
        symm
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x' => ?_)
        exact hsupp (Fin.cons x₀ x') (fun hall => hx₀ (by simpa using hall 0))

/-- Explicit uniform box bound `sup_{0 ≤ x, y ≤ B} |density(x, y)|` for a 1-site insertion. -/
lemma exists_siteInsertion_box_bound (ins : SiteInsertion) (B : ℝ) (_hB : 0 ≤ B) :
    ∃ K_ins : ℝ, 1 ≤ K_ins ∧
      (∀ P, ins = .one P → ∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B →
        |probe1Density P x y| ≤ K_ins) ∧
      (∀ P1 P2, ins = .two P1 P2 → ∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B →
        |probe2Density P1 P2 x y| ≤ K_ins) := by
  cases ins with
  | none =>
    exact ⟨1, le_rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | one P =>
    rcases isPolyBounded2D_probe1Density P with ⟨_, C, d, hC_nn, hbd⟩
    refine ⟨max 1 (C * (1 + B + B) ^ d), le_max_left _ _, ?_, (fun _ _ h => by cases h)⟩
    intro P' hP' x y hx0 hxB hy0 hyB
    cases hP'
    have h1 := hbd x y hx0 hy0
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) d) hC_nn).trans (le_max_right _ _))
  | two P1 P2 =>
    rcases isPolyBounded2D_probe2Density P1 P2 with ⟨_, C, d, hC_nn, hbd⟩
    refine ⟨max 1 (C * (1 + B + B) ^ d), le_max_left _ _, (fun _ h => by cases h), ?_⟩
    intro P1' P2' hP x y hx0 hxB hy0 hyB
    cases hP
    have h1 := hbd x y hx0 hy0
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) d) hC_nn).trans (le_max_right _ _))

/-- Canonical nonnegative box factor for `ins` on `[0, B]^2`. -/
noncomputable def siteInsertionBoxWeight (ins : SiteInsertion) (B : ℝ) : ℝ :=
  if h : 0 ≤ B then
    match ins with
    | .none => 1
    | .one _ => (Classical.choose (exists_siteInsertion_box_bound ins B h)) * max 1 B
    | .two _ _ => (Classical.choose (exists_siteInsertion_box_bound ins B h)) * max 1 B
  else 1

lemma one_le_siteInsertionBoxWeight (ins : SiteInsertion) {B : ℝ} (hB : 0 ≤ B) :
    1 ≤ siteInsertionBoxWeight ins B := by
  unfold siteInsertionBoxWeight
  rw [dite_eq_left hB]
  have hspec := Classical.choose_spec (exists_siteInsertion_box_bound ins B hB)
  cases ins with
  | none => exact le_rfl
  | one _ => exact one_le_mul_of_one_le_of_one_le hspec.1 (le_max_left 1 B)
  | two _ _ => exact one_le_mul_of_one_le_of_one_le hspec.1 (le_max_left 1 B)

/-- **`L¹ × L^∞` Marginal Bound (Left Input in `L¹`, Right Input in `L^∞`)**:
For any `Φ₁, Φ₂ : (Fin n → ℝ) → ℝ` supported inside `[0, B]^n` (`B ≥ 0`) with
`Integrable Φ₁` and `∀ y, |Φ₂ y| ≤ M₂`,
`|multiSitePairing n cfg (fun x y => Φ₁ x * Φ₂ y)| ≤ (∏ i, siteInsertionBoxWeight (cfg i) B) * M₂ * ∫ x, |Φ₁ x|`. -/
theorem abs_multiSitePairing_le_L1_left
    (n : ℕ) : ∀ (cfg : Fin n → SiteInsertion) {B M₂ : ℝ} (_hB : 0 ≤ B) (_hM₂ : 0 ≤ M₂)
      {Φ₁ Φ₂ : (Fin n → ℝ) → ℝ},
      Integrable Φ₁ volume →
      (∀ x : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) → Φ₁ x = 0) →
      (∀ y : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ B) → Φ₂ y = 0) →
      (∀ y : Fin n → ℝ, |Φ₂ y| ≤ M₂) →
      |multiSitePairing n cfg (fun x y => Φ₁ x * Φ₂ y)| ≤
        (∏ i : Fin n, siteInsertionBoxWeight (cfg i) B) * M₂ * ∫ x : Fin n → ℝ, |Φ₁ x| := by
  induction n with
  | zero =>
      intro cfg B M₂ _ _ Φ₁ Φ₂ _ _ _ hM₂_bd
      dsimp [multiSitePairing]
      rw [Fintype.prod_empty, one_mul, abs_mul]
      have hcongr : ∀ s : Fin 0 → ℝ, |Φ₁ s| = |Φ₁ Fin.elim0| :=
        fun s => congrArg (fun u => |Φ₁ u|) (Subsingleton.elim s Fin.elim0)
      simp_rw [hcongr, MeasureTheory.integral_const]
      have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
          ext s; simp
        rw [huniv, MeasureTheory.volume_pi_pi]; simp
      simp only [Measure.real, hvol, ENNReal.toReal_one, one_smul]
      rw [mul_comm M₂]
      exact mul_le_mul_of_nonneg_left (hM₂_bd Fin.elim0) (abs_nonneg _)
  | succ n ih =>
      intro cfg B M₂ hB hM₂ Φ₁ Φ₂ hΦ₁_int hΦ₁_supp hΦ₂_supp hΦ₂_bd
      dsimp [multiSitePairing]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he_mp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
        intro ⟨x₀, x'⟩; ext i; refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
      have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => Φ₁ (Fin.cons p.1 p.2))
          (volume.prod volume) := by
        have h1 := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hΦ₁_int
        have heq_fn : (Φ₁ ∘ ⇑e.symm) = fun p : ℝ × (Fin n → ℝ) => Φ₁ (Fin.cons p.1 p.2) := by
          ext p; dsimp [Function.comp]; rw [hsymm]
        rwa [heq_fn] at h1
      have hslice : ∀ᵐ x₀ : ℝ, Integrable (fun x' : Fin n → ℝ => Φ₁ (Fin.cons x₀ x')) volume :=
        hprod_int.prod_right_ae
      have hint_abs_eq : (∫ x : Fin (n + 1) → ℝ, |Φ₁ x|) =
          ∫ x₀ : ℝ, ∫ x' : Fin n → ℝ, |Φ₁ (Fin.cons x₀ x')| := by
        have h1 := he_mp.symm.integral_comp' (g := fun x => |Φ₁ x|)
        simp_rw [hsymm] at h1
        rw [← h1, integral_prod _ hprod_int.abs]
      let W_tail : ℝ := ∏ j : Fin n, siteInsertionBoxWeight (Fin.tail cfg j) B
      have hW_tail_nn : 0 ≤ W_tail :=
        Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hB))
      let I_x : ℝ → ℝ := fun x₀ => ∫ x' : Fin n → ℝ, |Φ₁ (Fin.cons x₀ x')|
      have hIx_nn : ∀ x₀ : ℝ, 0 ≤ I_x x₀ :=
        fun x₀ => integral_nonneg (fun _ => abs_nonneg _)
      have hIx_int : Integrable I_x volume := hprod_int.abs.integral_prod_left
      have h_inner_zero_x : ∀ x₀ : ℝ, ¬ (0 ≤ x₀ ∧ x₀ ≤ B) →
          ∀ y₀ : ℝ, multiSitePairing n (Fin.tail cfg)
            (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) = 0 := by
        intro x₀ hx₀ y₀
        have h0_fn : (fun x' y' : Fin n → ℝ => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) =
            fun _ _ => 0 := by
          ext x' y'
          rw [hΦ₁_supp _ (fun hall => hx₀ (by simpa using hall 0)), zero_mul]
        rw [h0_fn, multiSitePairing_zero_fn]
      have h_inner_zero_y : ∀ y₀ : ℝ, ¬ (0 ≤ y₀ ∧ y₀ ≤ B) →
          ∀ x₀ : ℝ, multiSitePairing n (Fin.tail cfg)
            (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) = 0 := by
        intro y₀ hy₀ x₀
        have h0_fn : (fun x' y' : Fin n → ℝ => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) =
            fun _ _ => 0 := by
          ext x' y'
          rw [hΦ₂_supp _ (fun hall => hy₀ (by simpa using hall 0)), mul_zero]
        rw [h0_fn, multiSitePairing_zero_fn]
      have h_ih_ae : ∀ᵐ x₀ : ℝ, ∀ y₀ : ℝ,
          |multiSitePairing n (Fin.tail cfg)
            (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))| ≤
          W_tail * M₂ * I_x x₀ := by
        refine hslice.mono (fun x₀ hx₀_int y₀ => ?_)
        refine ih (Fin.tail cfg) hB hM₂ hx₀_int ?_ ?_
          (fun y' => hΦ₂_bd (Fin.cons y₀ y'))
        · intro x' hx'
          by_cases hx₀B : 0 ≤ x₀ ∧ x₀ ≤ B
          · exact hΦ₁_supp (Fin.cons x₀ x') (fun hall => hx' (fun j => by simpa using hall j.succ))
          · exact hΦ₁_supp (Fin.cons x₀ x') (fun hall => hx₀B (by simpa using hall 0))
        · intro y' hy'
          by_cases hy₀B : 0 ≤ y₀ ∧ y₀ ≤ B
          · exact hΦ₂_supp (Fin.cons y₀ y') (fun hall => hy' (fun j => by simpa using hall j.succ))
          · exact hΦ₂_supp (Fin.cons y₀ y') (fun hall => hy₀B (by simpa using hall 0))
      rw [Fin.prod_univ_succ, hint_abs_eq]
      change |siteInsertionApply (cfg 0) _| ≤
        (siteInsertionBoxWeight (cfg 0) B * W_tail) * M₂ * ∫ x₀ : ℝ, I_x x₀
      cases hcfg0 : cfg 0 with
      | none =>
        have hw0 : siteInsertionBoxWeight (.none) B = 1 := by
          simp [siteInsertionBoxWeight, hB]
        rw [hw0, one_mul]
        dsimp [siteInsertionApply]
        refine (abs_integral_le_of_ae_le (hIx_int.const_mul (W_tail * M₂))
          (Eventually.of_forall fun x₀ => mul_nonneg (mul_nonneg hW_tail_nn hM₂) (hIx_nn x₀))
          (h_ih_ae.mono fun x₀ hx₀ => ?_)).trans_eq (integral_const_mul _ _)
        by_cases hx₀_nn : 0 ≤ x₀
        · rw [ite_eq_left hx₀_nn]; exact hx₀ x₀
        · rw [ite_eq_right hx₀_nn, abs_zero]
          exact mul_nonneg (mul_nonneg hW_tail_nn hM₂) (hIx_nn x₀)
      | one P =>
        let K_ins := Classical.choose (exists_siteInsertion_box_bound (.one P) B hB)
        have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.one P) B hB)
        have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
        have hw0 : siteInsertionBoxWeight (.one P) B = K_ins * max 1 B := by
          simp [siteInsertionBoxWeight, hB, K_ins]
        rw [hw0]
        dsimp [siteInsertionApply]
        refine (abs_integral_le_of_ae_le
          (hIx_int.const_mul ((K_ins * max 1 B * W_tail) * M₂))
          (Eventually.of_forall fun x₀ => by positivity)
          (h_ih_ae.mono fun x₀ hx₀ => ?_)).trans_eq (integral_const_mul _ _)
        by_cases hx₀B : 0 ≤ x₀ ∧ x₀ ≤ B
        · let c_x : ℝ := K_ins * (W_tail * M₂ * I_x x₀)
          have hcx_nn : 0 ≤ c_x := by positivity
          have hy_bd : ∀ y₀ : ℝ,
              |if 0 ≤ x₀ ∧ 0 ≤ y₀ then
                probe1Density P x₀ y₀ *
                  multiSitePairing n (Fin.tail cfg)
                    (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))
              else 0| ≤ if 0 ≤ y₀ ∧ y₀ ≤ B then c_x else 0 := by
            intro y₀
            by_cases hy₀B : 0 ≤ y₀ ∧ y₀ ≤ B
            · rw [ite_eq_left ⟨hx₀B.1, hy₀B.1⟩, ite_eq_left hy₀B, abs_mul]
              exact mul_le_mul (hspec.2.1 P rfl x₀ y₀ hx₀B.1 hx₀B.2 hy₀B.1 hy₀B.2)
                (hx₀ y₀) (abs_nonneg _) hK_nn
            · rw [ite_eq_right hy₀B]
              by_cases hy₀0 : 0 ≤ y₀
              · rw [ite_eq_left ⟨hx₀B.1, hy₀0⟩, h_inner_zero_y y₀ hy₀B x₀, mul_zero, abs_zero]
              · rw [ite_eq_right (fun h => hy₀0 h.2), abs_zero]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B c_x)
            (Eventually.of_forall fun y₀ => by split_ifs <;> positivity)
            (Eventually.of_forall hy_bd)).trans ?_
          rw [integral_ite_Icc_const hB c_x]
          dsimp [c_x]
          have hB_le : B ≤ max 1 B := le_max_right 1 B
          have hmul : B * (K_ins * (W_tail * M₂ * I_x x₀)) ≤
              max 1 B * (K_ins * (W_tail * M₂ * I_x x₀)) :=
            mul_le_mul_of_nonneg_right hB_le (by positivity)
          linarith only [hmul]
        · have hzero : (fun y₀ : ℝ =>
              if 0 ≤ x₀ ∧ 0 ≤ y₀ then
                probe1Density P x₀ y₀ *
                  multiSitePairing n (Fin.tail cfg)
                    (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))
              else 0) = fun _ => 0 := by
            ext y₀
            by_cases hxy : 0 ≤ x₀ ∧ 0 ≤ y₀
            · rw [ite_eq_left hxy, h_inner_zero_x x₀ hx₀B y₀, mul_zero]
            · rw [ite_eq_right hxy]
          rw [hzero, integral_zero, abs_zero]
          positivity
      | two P1 P2 =>
        let K_ins := Classical.choose (exists_siteInsertion_box_bound (.two P1 P2) B hB)
        have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.two P1 P2) B hB)
        have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
        have hw0 : siteInsertionBoxWeight (.two P1 P2) B = K_ins * max 1 B := by
          simp [siteInsertionBoxWeight, hB, K_ins]
        rw [hw0]
        dsimp [siteInsertionApply]
        refine (abs_integral_le_of_ae_le
          (hIx_int.const_mul ((K_ins * max 1 B * W_tail) * M₂))
          (Eventually.of_forall fun x₀ => by positivity)
          (h_ih_ae.mono fun x₀ hx₀ => ?_)).trans_eq (integral_const_mul _ _)
        by_cases hx₀B : 0 ≤ x₀ ∧ x₀ ≤ B
        · let c_x : ℝ := K_ins * (W_tail * M₂ * I_x x₀)
          have hcx_nn : 0 ≤ c_x := by positivity
          have hy_bd : ∀ y₀ : ℝ,
              |if 0 ≤ x₀ ∧ 0 ≤ y₀ then
                probe2Density P1 P2 x₀ y₀ *
                  multiSitePairing n (Fin.tail cfg)
                    (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))
              else 0| ≤ if 0 ≤ y₀ ∧ y₀ ≤ B then c_x else 0 := by
            intro y₀
            by_cases hy₀B : 0 ≤ y₀ ∧ y₀ ≤ B
            · rw [ite_eq_left ⟨hx₀B.1, hy₀B.1⟩, ite_eq_left hy₀B, abs_mul]
              exact mul_le_mul (hspec.2.2 P1 P2 rfl x₀ y₀ hx₀B.1 hx₀B.2 hy₀B.1 hy₀B.2)
                (hx₀ y₀) (abs_nonneg _) hK_nn
            · rw [ite_eq_right hy₀B]
              by_cases hy₀0 : 0 ≤ y₀
              · rw [ite_eq_left ⟨hx₀B.1, hy₀0⟩, h_inner_zero_y y₀ hy₀B x₀, mul_zero, abs_zero]
              · rw [ite_eq_right (fun h => hy₀0 h.2), abs_zero]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B c_x)
            (Eventually.of_forall fun y₀ => by split_ifs <;> positivity)
            (Eventually.of_forall hy_bd)).trans ?_
          rw [integral_ite_Icc_const hB c_x]
          dsimp [c_x]
          have hB_le : B ≤ max 1 B := le_max_right 1 B
          have hmul : B * (K_ins * (W_tail * M₂ * I_x x₀)) ≤
              max 1 B * (K_ins * (W_tail * M₂ * I_x x₀)) :=
            mul_le_mul_of_nonneg_right hB_le (by positivity)
          linarith only [hmul]
        · have hzero : (fun y₀ : ℝ =>
              if 0 ≤ x₀ ∧ 0 ≤ y₀ then
                probe2Density P1 P2 x₀ y₀ *
                  multiSitePairing n (Fin.tail cfg)
                    (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))
              else 0) = fun _ => 0 := by
            ext y₀
            by_cases hxy : 0 ≤ x₀ ∧ 0 ≤ y₀
            · rw [ite_eq_left hxy, h_inner_zero_x x₀ hx₀B y₀, mul_zero]
            · rw [ite_eq_right hxy]
          rw [hzero, integral_zero, abs_zero]
          positivity

/-- **`L^∞ × L¹` Marginal Bound (Left Input in `L^∞`, Right Input in `L¹`)**:
Symmetric counterpart to `abs_multiSitePairing_le_L1_left` without requiring `P1 = P2`. -/
theorem abs_multiSitePairing_le_L1_right
    (n : ℕ) : ∀ (cfg : Fin n → SiteInsertion) {B M₁ : ℝ} (_hB : 0 ≤ B) (_hM₁ : 0 ≤ M₁)
      {Φ₁ Φ₂ : (Fin n → ℝ) → ℝ},
      Integrable Φ₂ volume →
      (∀ x : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) → Φ₁ x = 0) →
      (∀ y : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ B) → Φ₂ y = 0) →
      (∀ x : Fin n → ℝ, |Φ₁ x| ≤ M₁) →
      |multiSitePairing n cfg (fun x y => Φ₁ x * Φ₂ y)| ≤
        (∏ i : Fin n, siteInsertionBoxWeight (cfg i) B) * M₁ * ∫ y : Fin n → ℝ, |Φ₂ y| := by
  induction n with
  | zero =>
      intro cfg B M₁ _ _ Φ₁ Φ₂ _ _ _ hM₁_bd
      dsimp [multiSitePairing]
      rw [Fintype.prod_empty, one_mul, abs_mul]
      have hcongr : ∀ s : Fin 0 → ℝ, |Φ₂ s| = |Φ₂ Fin.elim0| :=
        fun s => congrArg (fun u => |Φ₂ u|) (Subsingleton.elim s Fin.elim0)
      simp_rw [hcongr, MeasureTheory.integral_const]
      have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
          ext s; simp
        rw [huniv, MeasureTheory.volume_pi_pi]; simp
      simp only [Measure.real, hvol, ENNReal.toReal_one, one_smul]
      exact mul_le_mul_of_nonneg_right (hM₁_bd Fin.elim0) (abs_nonneg _)
  | succ n ih =>
      intro cfg B M₁ hB hM₁ Φ₁ Φ₂ hΦ₂_int hΦ₁_supp hΦ₂_supp hΦ₁_bd
      dsimp [multiSitePairing]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he_mp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
        intro ⟨y₀, y'⟩; ext i; refine Fin.cases (by simp [e]) (fun j => by simp [e]) i
      have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => Φ₂ (Fin.cons p.1 p.2))
          (volume.prod volume) := by
        have h1 := (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hΦ₂_int
        have heq_fn : (Φ₂ ∘ ⇑e.symm) = fun p : ℝ × (Fin n → ℝ) => Φ₂ (Fin.cons p.1 p.2) := by
          ext p; dsimp [Function.comp]; rw [hsymm]
        rwa [heq_fn] at h1
      have hslice : ∀ᵐ y₀ : ℝ, Integrable (fun y' : Fin n → ℝ => Φ₂ (Fin.cons y₀ y')) volume :=
        hprod_int.prod_right_ae
      have hint_abs_eq : (∫ y : Fin (n + 1) → ℝ, |Φ₂ y|) =
          ∫ y₀ : ℝ, ∫ y' : Fin n → ℝ, |Φ₂ (Fin.cons y₀ y')| := by
        have h1 := he_mp.symm.integral_comp' (g := fun y => |Φ₂ y|)
        simp_rw [hsymm] at h1
        rw [← h1, integral_prod _ hprod_int.abs]
      let W_tail : ℝ := ∏ j : Fin n, siteInsertionBoxWeight (Fin.tail cfg j) B
      have hW_tail_nn : 0 ≤ W_tail :=
        Finset.prod_nonneg (fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hB))
      let I_y : ℝ → ℝ := fun y₀ => ∫ y' : Fin n → ℝ, |Φ₂ (Fin.cons y₀ y')|
      have hIy_nn : ∀ y₀ : ℝ, 0 ≤ I_y y₀ :=
        fun y₀ => integral_nonneg (fun _ => abs_nonneg _)
      have hIy_int : Integrable I_y volume := hprod_int.abs.integral_prod_left
      have h_inner_zero_x : ∀ x₀ : ℝ, ¬ (0 ≤ x₀ ∧ x₀ ≤ B) →
          ∀ y₀ : ℝ, multiSitePairing n (Fin.tail cfg)
            (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) = 0 := by
        intro x₀ hx₀ y₀
        have h0_fn : (fun x' y' : Fin n → ℝ => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) =
            fun _ _ => 0 := by
          ext x' y'
          rw [hΦ₁_supp _ (fun hall => hx₀ (by simpa using hall 0)), zero_mul]
        rw [h0_fn, multiSitePairing_zero_fn]
      have h_ih_ae : ∀ᵐ y₀ : ℝ, ∀ x₀ : ℝ,
          |multiSitePairing n (Fin.tail cfg)
            (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))| ≤
          W_tail * M₁ * I_y y₀ := by
        refine hslice.mono (fun y₀ hy₀_int x₀ => ?_)
        refine ih (Fin.tail cfg) hB hM₁ hy₀_int ?_ ?_
          (fun x' => hΦ₁_bd (Fin.cons x₀ x'))
        · intro x' hx'
          by_cases hx₀B : 0 ≤ x₀ ∧ x₀ ≤ B
          · exact hΦ₁_supp (Fin.cons x₀ x') (fun hall => hx' (fun j => by simpa using hall j.succ))
          · exact hΦ₁_supp (Fin.cons x₀ x') (fun hall => hx₀B (by simpa using hall 0))
        · intro y' hy'
          by_cases hy₀B : 0 ≤ y₀ ∧ y₀ ≤ B
          · exact hΦ₂_supp (Fin.cons y₀ y') (fun hall => hy' (fun j => by simpa using hall j.succ))
          · exact hΦ₂_supp (Fin.cons y₀ y') (fun hall => hy₀B (by simpa using hall 0))
      rw [Fin.prod_univ_succ, hint_abs_eq]
      change |siteInsertionApply (cfg 0) _| ≤
        (siteInsertionBoxWeight (cfg 0) B * W_tail) * M₁ * ∫ y₀ : ℝ, I_y y₀
      cases hcfg0 : cfg 0 with
      | none =>
        have hw0 : siteInsertionBoxWeight (.none) B = 1 := by
          simp [siteInsertionBoxWeight, hB]
        rw [hw0, one_mul]
        dsimp [siteInsertionApply]
        refine (abs_integral_le_of_ae_le (hIy_int.const_mul (W_tail * M₁))
          (Eventually.of_forall fun y₀ => mul_nonneg (mul_nonneg hW_tail_nn hM₁) (hIy_nn y₀))
          (h_ih_ae.mono fun y₀ hy₀ => ?_)).trans_eq (integral_const_mul _ _)
        by_cases hy₀_nn : 0 ≤ y₀
        · rw [ite_eq_left hy₀_nn]; exact hy₀ y₀
        · rw [ite_eq_right hy₀_nn, abs_zero]
          exact mul_nonneg (mul_nonneg hW_tail_nn hM₁) (hIy_nn y₀)
      | one P =>
        let K_ins := Classical.choose (exists_siteInsertion_box_bound (.one P) B hB)
        have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.one P) B hB)
        have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
        have hw0 : siteInsertionBoxWeight (.one P) B = K_ins * max 1 B := by
          simp [siteInsertionBoxWeight, hB, K_ins]
        rw [hw0]
        dsimp [siteInsertionApply]
        let C_tot : ℝ := K_ins * (W_tail * M₁ * ∫ y₀ : ℝ, I_y y₀)
        have hC_tot_nn : 0 ≤ C_tot := by
          dsimp [C_tot]
          exact mul_nonneg hK_nn (mul_nonneg (mul_nonneg hW_tail_nn hM₁)
            (integral_nonneg hIy_nn))
        refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B C_tot)
          (Eventually.of_forall fun x₀ => by exact ite_nonneg hC_tot_nn le_rfl)
          (Eventually.of_forall fun x₀ => ?_)).trans ?_
        · by_cases hx₀B : 0 ≤ x₀ ∧ x₀ ≤ B
          · rw [ite_eq_left hx₀B]
            refine (abs_integral_le_of_ae_le (hIy_int.const_mul (K_ins * (W_tail * M₁)))
              (Eventually.of_forall fun y₀ => by positivity)
              (h_ih_ae.mono fun y₀ hy₀ => ?_)).trans_eq ?_
            · by_cases hy₀B : 0 ≤ y₀ ∧ y₀ ≤ B
              · rw [ite_eq_left ⟨hx₀B.1, hy₀B.1⟩, abs_mul]
                exact (mul_le_mul (hspec.2.1 P rfl x₀ y₀ hx₀B.1 hx₀B.2 hy₀B.1 hy₀B.2)
                  (hy₀ x₀) (abs_nonneg _) hK_nn).trans_eq (by ring)
              · by_cases hy₀0 : 0 ≤ y₀
                · have h0_fn : (fun x' y' : Fin n → ℝ =>
                      Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) = fun _ _ => 0 := by
                    ext x' y'
                    rw [hΦ₂_supp _ (fun hall => hy₀B (by simpa using hall 0)), mul_zero]
                  rw [ite_eq_left ⟨hx₀B.1, hy₀0⟩, h0_fn, multiSitePairing_zero_fn,
                    mul_zero, abs_zero]
                  positivity
                · rw [ite_eq_right (fun h => hy₀0 h.2), abs_zero]; positivity
            · rw [integral_const_mul]; dsimp [C_tot]; ring
          · rw [ite_eq_right hx₀B]
            have hzero : (fun y₀ : ℝ =>
                if 0 ≤ x₀ ∧ 0 ≤ y₀ then
                  probe1Density P x₀ y₀ *
                    multiSitePairing n (Fin.tail cfg)
                      (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))
                else 0) = fun _ => 0 := by
              ext y₀
              by_cases hxy : 0 ≤ x₀ ∧ 0 ≤ y₀
              · rw [ite_eq_left hxy, h_inner_zero_x x₀ hx₀B y₀, mul_zero]
              · rw [ite_eq_right hxy]
            rw [hzero, integral_zero, abs_zero]
        · rw [integral_ite_Icc_const hB C_tot]
          dsimp [C_tot]
          have hmul : B * (K_ins * (W_tail * M₁ * ∫ y₀ : ℝ, I_y y₀)) ≤
              max 1 B * (K_ins * (W_tail * M₁ * ∫ y₀ : ℝ, I_y y₀)) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 B) hC_tot_nn
          linarith only [hmul]
      | two P1 P2 =>
        let K_ins := Classical.choose (exists_siteInsertion_box_bound (.two P1 P2) B hB)
        have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.two P1 P2) B hB)
        have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
        have hw0 : siteInsertionBoxWeight (.two P1 P2) B = K_ins * max 1 B := by
          simp [siteInsertionBoxWeight, hB, K_ins]
        rw [hw0]
        dsimp [siteInsertionApply]
        let C_tot : ℝ := K_ins * (W_tail * M₁ * ∫ y₀ : ℝ, I_y y₀)
        have hC_tot_nn : 0 ≤ C_tot := by
          dsimp [C_tot]
          exact mul_nonneg hK_nn (mul_nonneg (mul_nonneg hW_tail_nn hM₁)
            (integral_nonneg hIy_nn))
        refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B C_tot)
          (Eventually.of_forall fun x₀ => by exact ite_nonneg hC_tot_nn le_rfl)
          (Eventually.of_forall fun x₀ => ?_)).trans ?_
        · by_cases hx₀B : 0 ≤ x₀ ∧ x₀ ≤ B
          · rw [ite_eq_left hx₀B]
            refine (abs_integral_le_of_ae_le (hIy_int.const_mul (K_ins * (W_tail * M₁)))
              (Eventually.of_forall fun y₀ => by positivity)
              (h_ih_ae.mono fun y₀ hy₀ => ?_)).trans_eq ?_
            · by_cases hy₀B : 0 ≤ y₀ ∧ y₀ ≤ B
              · rw [ite_eq_left ⟨hx₀B.1, hy₀B.1⟩, abs_mul]
                exact (mul_le_mul (hspec.2.2 P1 P2 rfl x₀ y₀ hx₀B.1 hx₀B.2 hy₀B.1 hy₀B.2)
                  (hy₀ x₀) (abs_nonneg _) hK_nn).trans_eq (by ring)
              · by_cases hy₀0 : 0 ≤ y₀
                · have h0_fn : (fun x' y' : Fin n → ℝ =>
                      Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y')) = fun _ _ => 0 := by
                    ext x' y'
                    rw [hΦ₂_supp _ (fun hall => hy₀B (by simpa using hall 0)), mul_zero]
                  rw [ite_eq_left ⟨hx₀B.1, hy₀0⟩, h0_fn, multiSitePairing_zero_fn,
                    mul_zero, abs_zero]
                  positivity
                · rw [ite_eq_right (fun h => hy₀0 h.2), abs_zero]; positivity
            · rw [integral_const_mul]; dsimp [C_tot]; ring
          · rw [ite_eq_right hx₀B]
            have hzero : (fun y₀ : ℝ =>
                if 0 ≤ x₀ ∧ 0 ≤ y₀ then
                  probe2Density P1 P2 x₀ y₀ *
                    multiSitePairing n (Fin.tail cfg)
                      (fun x' y' => Φ₁ (Fin.cons x₀ x') * Φ₂ (Fin.cons y₀ y'))
                else 0) = fun _ => 0 := by
              ext y₀
              by_cases hxy : 0 ≤ x₀ ∧ 0 ≤ y₀
              · rw [ite_eq_left hxy, h_inner_zero_x x₀ hx₀B y₀, mul_zero]
              · rw [ite_eq_right hxy]
            rw [hzero, integral_zero, abs_zero]
        · rw [integral_ite_Icc_const hB C_tot]
          dsimp [C_tot]
          have hmul : B * (K_ins * (W_tail * M₁ * ∫ y₀ : ℝ, I_y y₀)) ≤
              max 1 B * (K_ins * (W_tail * M₁ * ∫ y₀ : ℝ, I_y y₀)) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 B) hC_tot_nn
          linarith only [hmul]


/-- Box-supported, measurable, uniformly bounded 2-variable kernel on `[0, B]^n × [0, B]^n`. -/
def IsBoxBounded2 (n : ℕ) (B : ℝ) (Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  Measurable (Function.uncurry Φ) ∧
    (∀ x y : Fin n → ℝ,
      ¬ ((∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) ∧ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ B)) → Φ x y = 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : Fin n → ℝ, |Φ x y| ≤ M

lemma isBoxBounded2_prod {n : ℕ} {B : ℝ} {Φ₁ Φ₂ : (Fin n → ℝ) → ℝ}
    (h₁_m : Measurable Φ₁) (h₂_m : Measurable Φ₂)
    (h₁_supp : ∀ x : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) → Φ₁ x = 0)
    (h₂_supp : ∀ y : Fin n → ℝ, ¬ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ B) → Φ₂ y = 0)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁_bd : ∀ x : Fin n → ℝ, |Φ₁ x| ≤ M₁) (h₂_bd : ∀ y : Fin n → ℝ, |Φ₂ y| ≤ M₂) :
    IsBoxBounded2 n B (fun x y => Φ₁ x * Φ₂ y) := by
  refine ⟨(h₁_m.comp measurable_fst).mul (h₂_m.comp measurable_snd), ?_,
    M₁ * M₂, mul_nonneg hM₁ hM₂, fun x y => by
      rw [abs_mul]; exact mul_le_mul (h₁_bd x) (h₂_bd y) (abs_nonneg _) hM₁⟩
  intro x y hnot
  dsimp only
  by_cases hx : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B
  · have hy : ¬ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ B) := fun hy => hnot ⟨hx, hy⟩
    rw [h₂_supp y hy, mul_zero]
  · rw [h₁_supp x hx, zero_mul]

/-- Parametric measurability, support, and uniform bound for `multiSitePairing`. -/
lemma measurable_and_bounded_param_multiSitePairing
    (α : Type) [MeasurableSpace α] (n : ℕ) :
    ∀ (cfg : Fin n → SiteInsertion) {B M : ℝ} (_hB : 0 ≤ B) (_hM : 0 ≤ M)
      {Ψ : α → (Fin n → ℝ) → (Fin n → ℝ) → ℝ},
      Measurable (fun q : α × (Fin n → ℝ) × (Fin n → ℝ) => Ψ q.1 q.2.1 q.2.2) →
      (∀ p x y,
        ¬ ((∀ i : Fin n, 0 ≤ x i ∧ x i ≤ B) ∧ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ B)) → Ψ p x y = 0) →
      (∀ p x y, |Ψ p x y| ≤ M) →
      Measurable (fun p : α => multiSitePairing n cfg (Ψ p)) ∧
        (∀ p : α, |multiSitePairing n cfg (Ψ p)| ≤
          M * (∏ i : Fin n, siteInsertionBoxWeight (cfg i) B) * (max 1 B) ^ n) := by
  induction n generalizing α with
  | zero =>
    intro cfg B M _ _ Ψ hΨ_m _ hΨ_bd
    dsimp [multiSitePairing]
    have hm : Measurable (fun p : α => Ψ p Fin.elim0 Fin.elim0) :=
      hΨ_m.comp (measurable_id.prodMk (measurable_const (a := ((Fin.elim0 : Fin 0 → ℝ), (Fin.elim0 : Fin 0 → ℝ)))))
    refine ⟨hm, fun p => ?_⟩
    rw [Fintype.prod_empty, pow_zero, mul_one, mul_one]
    exact hΨ_bd p Fin.elim0 Fin.elim0
  | succ n ih =>
    intro cfg B M hB hM Ψ hΨ_m hΨ_supp hΨ_bd
    dsimp [multiSitePairing]
    have hcons_m : Measurable (fun u : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) u.1 u.2) := by
      rw [measurable_pi_iff]
      intro i
      refine Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
    let Ψ' : (α × ℝ × ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun px x' y' => Ψ px.1 (Fin.cons px.2.1 x') (Fin.cons px.2.2 y')
    have hΨ'_m : Measurable
        (fun q : (α × ℝ × ℝ) × (Fin n → ℝ) × (Fin n → ℝ) => Ψ' q.1 q.2.1 q.2.2) := by
      have hmap : Measurable (fun q : (α × ℝ × ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
          (q.1.1, (Fin.cons (α := fun _ => ℝ) q.1.2.1 q.2.1,
            Fin.cons (α := fun _ => ℝ) q.1.2.2 q.2.2))) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((hcons_m.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
              (measurable_fst.comp measurable_snd))).prodMk
            (hcons_m.comp (((measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
              (measurable_snd.comp measurable_snd))))
      exact hΨ_m.comp hmap
    have hΨ'_supp : ∀ px x' y',
        ¬ ((∀ j : Fin n, 0 ≤ x' j ∧ x' j ≤ B) ∧ (∀ j : Fin n, 0 ≤ y' j ∧ y' j ≤ B)) →
        Ψ' px x' y' = 0 := by
      intro px x' y' hnot
      refine hΨ_supp px.1 (Fin.cons px.2.1 x') (Fin.cons px.2.2 y') (fun ⟨hx, hy⟩ => hnot ⟨?_, ?_⟩)
      · exact fun j => by simpa using hx j.succ
      · exact fun j => by simpa using hy j.succ
    rcases ih (α × ℝ × ℝ) (Fin.tail cfg) hB hM hΨ'_m hΨ'_supp
      (fun px x' y' => hΨ_bd px.1 _ _) with ⟨hg_m, hg_bd⟩
    let g : α → ℝ → ℝ → ℝ := fun p x₀ y₀ => multiSitePairing n (Fin.tail cfg) (Ψ' (p, x₀, y₀))
    let C_tail : ℝ :=
      M * (∏ j : Fin n, siteInsertionBoxWeight (Fin.tail cfg j) B) * (max 1 B) ^ n
    have hC_tail_nn : 0 ≤ C_tail := by
      dsimp [C_tail]
      exact mul_nonneg (mul_nonneg hM
        (Finset.prod_nonneg fun _ _ => le_trans zero_le_one (one_le_siteInsertionBoxWeight _ hB)))
        (pow_nonneg (le_trans zero_le_one (le_max_left 1 B)) n)
    have hg_zero : ∀ p x₀ y₀, ¬ ((0 ≤ x₀ ∧ x₀ ≤ B) ∧ (0 ≤ y₀ ∧ y₀ ≤ B)) → g p x₀ y₀ = 0 := by
      intro p x₀ y₀ hnot
      have h0 : Ψ' (p, x₀, y₀) = fun _ _ => 0 := by
        ext x' y'
        refine hΨ_supp p (Fin.cons x₀ x') (Fin.cons y₀ y') (fun ⟨hx, hy⟩ => hnot ⟨?_, ?_⟩)
        · simpa using hx 0
        · simpa using hy 0
      dsimp [g]; rw [h0, multiSitePairing_zero_fn]
    rw [Fin.prod_univ_succ, pow_succ]
    cases hcfg0 : cfg 0 with
    | none =>
      have hw0 : siteInsertionBoxWeight (.none) B = 1 := by simp [siteInsertionBoxWeight, hB]
      rw [hw0]
      dsimp [siteInsertionApply]
      have h_int_m : Measurable (fun pt : α × ℝ => if 0 ≤ pt.2 then g pt.1 pt.2 pt.2 else 0) :=
        Measurable.ite (measurableSet_Ici.preimage measurable_snd)
          (hg_m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
          measurable_const
      refine ⟨h_int_m.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable, fun p => ?_⟩
      refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B C_tail)
(Eventually.of_forall fun _ => ite_nonneg hC_tail_nn le_rfl)
        (Eventually.of_forall fun t => ?_)).trans ?_
      · by_cases htB : 0 ≤ t ∧ t ≤ B
        · rw [ite_eq_left htB.1, ite_eq_left htB]; exact hg_bd (p, t, t)
        · rw [ite_eq_right htB]
          by_cases ht0 : 0 ≤ t
          · have hgz := hg_zero p t t (fun h => htB h.1); dsimp [g, Ψ'] at hgz; rw [ite_eq_left ht0, hgz, abs_zero]
          · rw [ite_eq_right ht0, abs_zero]
      · rw [integral_ite_Icc_const hB C_tail]
        have hmul : B * C_tail ≤ max 1 B * C_tail :=
          mul_le_mul_of_nonneg_right (le_max_right 1 B) hC_tail_nn
        refine hmul.trans_eq ?_
        dsimp [C_tail, Fin.tail]; ring
    | one P =>
      let K_ins := Classical.choose (exists_siteInsertion_box_bound (.one P) B hB)
      have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.one P) B hB)
      have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
      have hw0 : siteInsertionBoxWeight (.one P) B = K_ins * max 1 B := by
        simp [siteInsertionBoxWeight, hB, K_ins]
      rw [hw0]
      dsimp [siteInsertionApply]
      have hP_m : Measurable (fun xy : ℝ × ℝ => probe1Density P xy.1 xy.2) := by
        rcases isPolyBounded2D_probe1Density P with ⟨hmC, _⟩
        have h1 : Measurable (fun xy : ℝ × ℝ => ((probe1Density P xy.1 xy.2 : ℝ) : ℂ).re) :=
          Complex.continuous_re.measurable.comp hmC
        simpa using h1
      have h_xy_m : Measurable (fun pxy : (α × ℝ) × ℝ =>
          if 0 ≤ pxy.1.2 ∧ 0 ≤ pxy.2 then
            probe1Density P pxy.1.2 pxy.2 * g pxy.1.1 pxy.1.2 pxy.2
          else 0) :=
        Measurable.ite
          ((measurableSet_Ici.preimage (measurable_snd.comp measurable_fst)).inter
            (measurableSet_Ici.preimage measurable_snd))
          ((hP_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
            (hg_m.comp ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
          measurable_const
      have h_x_m : Measurable (fun px : α × ℝ =>
          ∫ y : ℝ, if 0 ≤ px.2 ∧ 0 ≤ y then probe1Density P px.2 y * g px.1 px.2 y else 0) :=
        h_xy_m.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
      refine ⟨h_x_m.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable, fun p => ?_⟩
      let C1 : ℝ := K_ins * max 1 B * C_tail
      have hC1_nn : 0 ≤ C1 := by
        dsimp [C1]
        exact mul_nonneg (mul_nonneg hK_nn (le_trans zero_le_one (le_max_left 1 B))) hC_tail_nn
      refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B C1)
(Eventually.of_forall fun _ => ite_nonneg hC1_nn le_rfl)
        (Eventually.of_forall fun x => ?_)).trans ?_
      · by_cases hxB : 0 ≤ x ∧ x ≤ B
        · rw [ite_eq_left hxB]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B (K_ins * C_tail))
(Eventually.of_forall fun _ => ite_nonneg (mul_nonneg hK_nn hC_tail_nn) le_rfl)
            (Eventually.of_forall fun y => ?_)).trans ?_
          · by_cases hyB : 0 ≤ y ∧ y ≤ B
            · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, ite_eq_left hyB, abs_mul]
              exact mul_le_mul (hspec.2.1 P rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
                (hg_bd (p, x, y)) (abs_nonneg _) hK_nn
            · rw [ite_eq_right hyB]
              by_cases hy0 : 0 ≤ y
              · have hgz := hg_zero p x y (fun h => hyB h.2); dsimp [g, Ψ'] at hgz; rw [ite_eq_left ⟨hxB.1, hy0⟩, hgz, mul_zero, abs_zero]
              · rw [ite_eq_right (fun h => hy0 h.2), abs_zero]
          · rw [integral_ite_Icc_const hB (K_ins * C_tail)]
            have hmul : B * (K_ins * C_tail) ≤ max 1 B * (K_ins * C_tail) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 B) (mul_nonneg hK_nn hC_tail_nn)
            dsimp [C1]; linarith only [hmul]
        · rw [ite_eq_right hxB]
          have hzero : (fun y : ℝ =>
              if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g p x y else 0) = fun _ => 0 := by
            ext y
            by_cases hxy : 0 ≤ x ∧ 0 ≤ y
            · rw [ite_eq_left hxy, hg_zero p x y (fun h => hxB h.1), mul_zero]
            · rw [ite_eq_right hxy]
          rw [hzero, integral_zero, abs_zero]
      · rw [integral_ite_Icc_const hB C1]
        have hmul : B * C1 ≤ max 1 B * C1 :=
          mul_le_mul_of_nonneg_right (le_max_right 1 B) hC1_nn
        refine hmul.trans_eq ?_
        dsimp [C1, C_tail, Fin.tail]; ring
    | two P1 P2 =>
      let K_ins := Classical.choose (exists_siteInsertion_box_bound (.two P1 P2) B hB)
      have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.two P1 P2) B hB)
      have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
      have hw0 : siteInsertionBoxWeight (.two P1 P2) B = K_ins * max 1 B := by
        simp [siteInsertionBoxWeight, hB, K_ins]
      rw [hw0]
      dsimp [siteInsertionApply]
      have hP_m : Measurable (fun xy : ℝ × ℝ => probe2Density P1 P2 xy.1 xy.2) := by
        rcases isPolyBounded2D_probe2Density P1 P2 with ⟨hmC, _⟩
        have h1 : Measurable (fun xy : ℝ × ℝ => ((probe2Density P1 P2 xy.1 xy.2 : ℝ) : ℂ).re) :=
          Complex.continuous_re.measurable.comp hmC
        simpa using h1
      have h_xy_m : Measurable (fun pxy : (α × ℝ) × ℝ =>
          if 0 ≤ pxy.1.2 ∧ 0 ≤ pxy.2 then
            probe2Density P1 P2 pxy.1.2 pxy.2 * g pxy.1.1 pxy.1.2 pxy.2
          else 0) :=
        Measurable.ite
          ((measurableSet_Ici.preimage (measurable_snd.comp measurable_fst)).inter
            (measurableSet_Ici.preimage measurable_snd))
          ((hP_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
            (hg_m.comp ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
          measurable_const
      have h_x_m : Measurable (fun px : α × ℝ =>
          ∫ y : ℝ, if 0 ≤ px.2 ∧ 0 ≤ y then probe2Density P1 P2 px.2 y * g px.1 px.2 y else 0) :=
        h_xy_m.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
      refine ⟨h_x_m.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable, fun p => ?_⟩
      let C1 : ℝ := K_ins * max 1 B * C_tail
      have hC1_nn : 0 ≤ C1 := by
        dsimp [C1]
        exact mul_nonneg (mul_nonneg hK_nn (le_trans zero_le_one (le_max_left 1 B))) hC_tail_nn
      refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B C1)
(Eventually.of_forall fun _ => ite_nonneg hC1_nn le_rfl)
        (Eventually.of_forall fun x => ?_)).trans ?_
      · by_cases hxB : 0 ≤ x ∧ x ≤ B
        · rw [ite_eq_left hxB]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B (K_ins * C_tail))
(Eventually.of_forall fun _ => ite_nonneg (mul_nonneg hK_nn hC_tail_nn) le_rfl)
            (Eventually.of_forall fun y => ?_)).trans ?_
          · by_cases hyB : 0 ≤ y ∧ y ≤ B
            · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, ite_eq_left hyB, abs_mul]
              exact mul_le_mul (hspec.2.2 P1 P2 rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
                (hg_bd (p, x, y)) (abs_nonneg _) hK_nn
            · rw [ite_eq_right hyB]
              by_cases hy0 : 0 ≤ y
              · have hgz := hg_zero p x y (fun h => hyB h.2); dsimp [g, Ψ'] at hgz; rw [ite_eq_left ⟨hxB.1, hy0⟩, hgz, mul_zero, abs_zero]
              · rw [ite_eq_right (fun h => hy0 h.2), abs_zero]
          · rw [integral_ite_Icc_const hB (K_ins * C_tail)]
            have hmul : B * (K_ins * C_tail) ≤ max 1 B * (K_ins * C_tail) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 B) (mul_nonneg hK_nn hC_tail_nn)
            dsimp [C1]; linarith only [hmul]
        · rw [ite_eq_right hxB]
          have hzero : (fun y : ℝ =>
              if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g p x y else 0) = fun _ => 0 := by
            ext y
            by_cases hxy : 0 ≤ x ∧ 0 ≤ y
            · rw [ite_eq_left hxy, hg_zero p x y (fun h => hxB h.1), mul_zero]
            · rw [ite_eq_right hxy]
          rw [hzero, integral_zero, abs_zero]
      · rw [integral_ite_Icc_const hB C1]
        have hmul : B * C1 ≤ max 1 B * C1 :=
          mul_le_mul_of_nonneg_right (le_max_right 1 B) hC1_nn
        refine hmul.trans_eq ?_
        dsimp [C1, C_tail, Fin.tail]; ring

/-- Additivity of `multiSitePairing` on compactly-supported measurable bounded 2-kernels. -/
theorem multiSitePairing_add (n : ℕ) :
    ∀ (cfg : Fin n → SiteInsertion) {B : ℝ} (_hB : 0 ≤ B)
      {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ},
      IsBoxBounded2 n B Φ → IsBoxBounded2 n B Ψ →
      multiSitePairing n cfg (fun x y => Φ x y + Ψ x y) =
        multiSitePairing n cfg Φ + multiSitePairing n cfg Ψ := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro cfg B hB Φ Ψ hΦ hΨ
    rcases hΦ with ⟨hΦ_m, hΦ_supp, M₁, hM₁, hΦ_bd⟩
    rcases hΨ with ⟨hΨ_m, hΨ_supp, M₂, hM₂, hΨ_bd⟩
    dsimp [multiSitePairing]
    have hcons_m : Measurable (fun u : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) u.1 u.2) := by
      rw [measurable_pi_iff]
      intro i
      refine Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
    have h_step : ∀ x₀ y₀ : ℝ,
        multiSitePairing n (Fin.tail cfg)
          (fun x' y' => Φ (Fin.cons x₀ x') (Fin.cons y₀ y') +
            Ψ (Fin.cons x₀ x') (Fin.cons y₀ y')) =
        multiSitePairing n (Fin.tail cfg) (fun x' y' => Φ (Fin.cons x₀ x') (Fin.cons y₀ y')) +
          multiSitePairing n (Fin.tail cfg) (fun x' y' => Ψ (Fin.cons x₀ x') (Fin.cons y₀ y')) := by
      intro x₀ y₀
      refine ih (Fin.tail cfg) hB ⟨?_, ?_, M₁, hM₁, fun x' y' => hΦ_bd _ _⟩
        ⟨?_, ?_, M₂, hM₂, fun x' y' => hΨ_bd _ _⟩
      · exact hΦ_m.comp ((hcons_m.comp (measurable_const.prodMk measurable_fst)).prodMk
          (hcons_m.comp (measurable_const.prodMk measurable_snd)))
      · intro x' y' hnot
        refine hΦ_supp _ _ (fun ⟨hx, hy⟩ => hnot ⟨fun j => by simpa using hx j.succ,
          fun j => by simpa using hy j.succ⟩)
      · exact hΨ_m.comp ((hcons_m.comp (measurable_const.prodMk measurable_fst)).prodMk
          (hcons_m.comp (measurable_const.prodMk measurable_snd)))
      · intro x' y' hnot
        refine hΨ_supp _ _ (fun ⟨hx, hy⟩ => hnot ⟨fun j => by simpa using hx j.succ,
          fun j => by simpa using hy j.succ⟩)
    simp_rw [h_step]
    let g₁ : ℝ → ℝ → ℝ := fun x₀ y₀ =>
      multiSitePairing n (Fin.tail cfg) (fun x' y' => Φ (Fin.cons x₀ x') (Fin.cons y₀ y'))
    let g₂ : ℝ → ℝ → ℝ := fun x₀ y₀ =>
      multiSitePairing n (Fin.tail cfg) (fun x' y' => Ψ (Fin.cons x₀ x') (Fin.cons y₀ y'))
    have hmap : Measurable (fun q : (ℝ × ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
        (Fin.cons (α := fun _ => ℝ) q.1.1 q.2.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2.2)) :=
      (hcons_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).prodMk
        (hcons_m.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))
    rcases measurable_and_bounded_param_multiSitePairing (ℝ × ℝ) n (Fin.tail cfg) hB hM₁
      (Ψ := fun (p : ℝ × ℝ) x' y' => Φ (Fin.cons p.1 x') (Fin.cons p.2 y'))
      (hΦ_m.comp hmap)
      (fun p x' y' hnot => hΦ_supp _ _ (fun ⟨hx, hy⟩ =>
        hnot ⟨fun j => by simpa using hx j.succ, fun j => by simpa using hy j.succ⟩))
      (fun _ _ _ => hΦ_bd _ _) with ⟨hg₁_m, hg₁_bd⟩
    rcases measurable_and_bounded_param_multiSitePairing (ℝ × ℝ) n (Fin.tail cfg) hB hM₂
      (Ψ := fun (p : ℝ × ℝ) x' y' => Ψ (Fin.cons p.1 x') (Fin.cons p.2 y'))
      (hΨ_m.comp hmap)
      (fun p x' y' hnot => hΨ_supp _ _ (fun ⟨hx, hy⟩ =>
        hnot ⟨fun j => by simpa using hx j.succ, fun j => by simpa using hy j.succ⟩))
      (fun _ _ _ => hΨ_bd _ _) with ⟨hg₂_m, hg₂_bd⟩
    have hg₁_zero : ∀ x₀ y₀, ¬ ((0 ≤ x₀ ∧ x₀ ≤ B) ∧ (0 ≤ y₀ ∧ y₀ ≤ B)) → g₁ x₀ y₀ = 0 := by
      intro x₀ y₀ hnot
      have h0 : (fun x' y' : Fin n → ℝ => Φ (Fin.cons x₀ x') (Fin.cons y₀ y')) = fun _ _ => 0 := by
        ext x' y'
        exact hΦ_supp _ _ (fun ⟨hx, hy⟩ => hnot ⟨by simpa using hx 0, by simpa using hy 0⟩)
      dsimp [g₁]; rw [h0, multiSitePairing_zero_fn]
    have hg₂_zero : ∀ x₀ y₀, ¬ ((0 ≤ x₀ ∧ x₀ ≤ B) ∧ (0 ≤ y₀ ∧ y₀ ≤ B)) → g₂ x₀ y₀ = 0 := by
      intro x₀ y₀ hnot
      have h0 : (fun x' y' : Fin n → ℝ => Ψ (Fin.cons x₀ x') (Fin.cons y₀ y')) = fun _ _ => 0 := by
        ext x' y'
        exact hΨ_supp _ _ (fun ⟨hx, hy⟩ => hnot ⟨by simpa using hx 0, by simpa using hy 0⟩)
      dsimp [g₂]; rw [h0, multiSitePairing_zero_fn]
    let C₁ := M₁ * (∏ j : Fin n, siteInsertionBoxWeight (Fin.tail cfg j) B) * (max 1 B) ^ n
    let C₂ := M₂ * (∏ j : Fin n, siteInsertionBoxWeight (Fin.tail cfg j) B) * (max 1 B) ^ n
    change siteInsertionApply (cfg 0) (fun x₀ y₀ => g₁ x₀ y₀ + g₂ x₀ y₀) =
      siteInsertionApply (cfg 0) g₁ + siteInsertionApply (cfg 0) g₂
    cases h0 : cfg 0 with
    | none =>
      dsimp [siteInsertionApply]
      have hi1 : Integrable (fun t : ℝ => if 0 ≤ t then g₁ t t else 0) volume := by
        refine (integrable_ite_Icc_const B C₁).mono'
          (Measurable.ite measurableSet_Ici (hg₁_m.comp (measurable_id.prodMk measurable_id))
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs]
        by_cases htB : 0 ≤ t ∧ t ≤ B
        · rw [ite_eq_left htB.1, ite_eq_left htB]; exact hg₁_bd (t, t)
        · rw [ite_eq_right htB]
          by_cases ht0 : 0 ≤ t
          · rw [ite_eq_left ht0, hg₁_zero t t (fun h => htB h.1), abs_zero]
          · rw [ite_eq_right ht0, abs_zero]
      have hi2 : Integrable (fun t : ℝ => if 0 ≤ t then g₂ t t else 0) volume := by
        refine (integrable_ite_Icc_const B C₂).mono'
          (Measurable.ite measurableSet_Ici (hg₂_m.comp (measurable_id.prodMk measurable_id))
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs]
        by_cases htB : 0 ≤ t ∧ t ≤ B
        · rw [ite_eq_left htB.1, ite_eq_left htB]; exact hg₂_bd (t, t)
        · rw [ite_eq_right htB]
          by_cases ht0 : 0 ≤ t
          · rw [ite_eq_left ht0, hg₂_zero t t (fun h => htB h.1), abs_zero]
          · rw [ite_eq_right ht0, abs_zero]
      have hpt : (fun t : ℝ => if 0 ≤ t then g₁ t t + g₂ t t else 0) =
          fun t : ℝ => (if 0 ≤ t then g₁ t t else 0) + (if 0 ≤ t then g₂ t t else 0) := by
        ext t; by_cases ht : 0 ≤ t <;> simp [ht]
      rw [hpt, integral_add hi1 hi2]
    | one P =>
      dsimp [siteInsertionApply]
      let K_ins := Classical.choose (exists_siteInsertion_box_bound (.one P) B hB)
      have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.one P) B hB)
      have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
      have hP_m : Measurable (fun xy : ℝ × ℝ => probe1Density P xy.1 xy.2) := by
        rcases isPolyBounded2D_probe1Density P with ⟨hmC, _⟩
        have h1 : Measurable (fun xy : ℝ × ℝ => ((probe1Density P xy.1 xy.2 : ℝ) : ℂ).re) :=
          Complex.continuous_re.measurable.comp hmC
        simpa using h1
      have hy_int1 : ∀ x : ℝ,
          Integrable (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₁ x y else 0)
            volume := by
        intro x
        refine (integrable_ite_Icc_const B (K_ins * C₁)).mono'
          (by
            refine (Measurable.ite
              ((measurableSet_Ici.preimage (measurable_const : Measurable fun _ : ℝ => x)).inter
                measurableSet_Ici)
              ((hP_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)).mul
                (hg₁_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)))
              (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]
        by_cases hyB : 0 ≤ y ∧ y ≤ B
        · rw [ite_eq_left hyB]
          by_cases hxB : 0 ≤ x ∧ x ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, abs_mul]
            exact mul_le_mul (hspec.2.1 P rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₁_bd (x, y)) (abs_nonneg _) hK_nn
          · by_cases hx0 : 0 ≤ x
            · rw [ite_eq_left ⟨hx0, hyB.1⟩, hg₁_zero x y (fun h => hxB h.1), mul_zero, abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₁_bd (0, 0)))
            · rw [ite_eq_right (fun h => hx0 h.1), abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₁_bd (0, 0)))
        · rw [ite_eq_right hyB]
          by_cases hxy : 0 ≤ x ∧ 0 ≤ y
          · rw [ite_eq_left hxy, hg₁_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
          · rw [ite_eq_right hxy, abs_zero]
      have hy_int2 : ∀ x : ℝ,
          Integrable (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₂ x y else 0)
            volume := by
        intro x
        refine (integrable_ite_Icc_const B (K_ins * C₂)).mono'
          (by
            refine (Measurable.ite
              ((measurableSet_Ici.preimage (measurable_const : Measurable fun _ : ℝ => x)).inter
                measurableSet_Ici)
              ((hP_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)).mul
                (hg₂_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)))
              (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]
        by_cases hyB : 0 ≤ y ∧ y ≤ B
        · rw [ite_eq_left hyB]
          by_cases hxB : 0 ≤ x ∧ x ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, abs_mul]
            exact mul_le_mul (hspec.2.1 P rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₂_bd (x, y)) (abs_nonneg _) hK_nn
          · by_cases hx0 : 0 ≤ x
            · rw [ite_eq_left ⟨hx0, hyB.1⟩, hg₂_zero x y (fun h => hxB h.1), mul_zero, abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₂_bd (0, 0)))
            · rw [ite_eq_right (fun h => hx0 h.1), abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₂_bd (0, 0)))
        · rw [ite_eq_right hyB]
          by_cases hxy : 0 ≤ x ∧ 0 ≤ y
          · rw [ite_eq_left hxy, hg₂_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
          · rw [ite_eq_right hxy, abs_zero]
      have hinner_add : ∀ x : ℝ,
          (∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * (g₁ x y + g₂ x y) else 0) =
          (∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₁ x y else 0) +
            (∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₂ x y else 0) := by
        intro x
        have hpt : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * (g₁ x y + g₂ x y) else 0) =
            fun y : ℝ => (if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₁ x y else 0) +
              (if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₂ x y else 0) := by
          ext y; by_cases hxy : 0 ≤ x ∧ 0 ≤ y <;> simp [hxy, mul_add]
        rw [hpt, integral_add (hy_int1 x) (hy_int2 x)]
      simp_rw [hinner_add]
      have hx_int1 : Integrable (fun x : ℝ =>
          ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₁ x y else 0) volume := by
        have hm : Measurable (fun xy : ℝ × ℝ =>
            if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then probe1Density P xy.1 xy.2 * g₁ xy.1 xy.2 else 0) :=
          Measurable.ite
            ((measurableSet_Ici.preimage measurable_fst).inter
              (measurableSet_Ici.preimage measurable_snd))
            (hP_m.mul hg₁_m) measurable_const
        refine (integrable_ite_Icc_const B (B * (K_ins * C₁))).mono'
          hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        by_cases hxB : 0 ≤ x ∧ x ≤ B
        · rw [ite_eq_left hxB]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B (K_ins * C₁))
            (Eventually.of_forall fun _ =>
              ite_nonneg (mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₁_bd (0, 0)))) le_rfl)
            (Eventually.of_forall fun y => ?_)).trans_eq (integral_ite_Icc_const hB _)
          by_cases hyB : 0 ≤ y ∧ y ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, ite_eq_left hyB, abs_mul]
            exact mul_le_mul (hspec.2.1 P rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₁_bd (x, y)) (abs_nonneg _) hK_nn
          · rw [ite_eq_right hyB]
            by_cases hy0 : 0 ≤ y
            · rw [ite_eq_left ⟨hxB.1, hy0⟩, hg₁_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
            · rw [ite_eq_right (fun h => hy0 h.2), abs_zero]
        · rw [ite_eq_right hxB]
          have h0 : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₁ x y else 0) =
              fun _ => 0 := by
            ext y
            by_cases hxy : 0 ≤ x ∧ 0 ≤ y
            · rw [ite_eq_left hxy, hg₁_zero x y (fun h => hxB h.1), mul_zero]
            · rw [ite_eq_right hxy]
          rw [h0, integral_zero, abs_zero]
      have hx_int2 : Integrable (fun x : ℝ =>
          ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₂ x y else 0) volume := by
        have hm : Measurable (fun xy : ℝ × ℝ =>
            if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then probe1Density P xy.1 xy.2 * g₂ xy.1 xy.2 else 0) :=
          Measurable.ite
            ((measurableSet_Ici.preimage measurable_fst).inter
              (measurableSet_Ici.preimage measurable_snd))
            (hP_m.mul hg₂_m) measurable_const
        refine (integrable_ite_Icc_const B (B * (K_ins * C₂))).mono'
          hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        by_cases hxB : 0 ≤ x ∧ x ≤ B
        · rw [ite_eq_left hxB]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B (K_ins * C₂))
            (Eventually.of_forall fun _ =>
              ite_nonneg (mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₂_bd (0, 0)))) le_rfl)
            (Eventually.of_forall fun y => ?_)).trans_eq (integral_ite_Icc_const hB _)
          by_cases hyB : 0 ≤ y ∧ y ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, ite_eq_left hyB, abs_mul]
            exact mul_le_mul (hspec.2.1 P rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₂_bd (x, y)) (abs_nonneg _) hK_nn
          · rw [ite_eq_right hyB]
            by_cases hy0 : 0 ≤ y
            · rw [ite_eq_left ⟨hxB.1, hy0⟩, hg₂_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
            · rw [ite_eq_right (fun h => hy0 h.2), abs_zero]
        · rw [ite_eq_right hxB]
          have h0 : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe1Density P x y * g₂ x y else 0) =
              fun _ => 0 := by
            ext y
            by_cases hxy : 0 ≤ x ∧ 0 ≤ y
            · rw [ite_eq_left hxy, hg₂_zero x y (fun h => hxB h.1), mul_zero]
            · rw [ite_eq_right hxy]
          rw [h0, integral_zero, abs_zero]
      exact integral_add hx_int1 hx_int2
    | two P1 P2 =>
      dsimp [siteInsertionApply]
      let K_ins := Classical.choose (exists_siteInsertion_box_bound (.two P1 P2) B hB)
      have hspec := Classical.choose_spec (exists_siteInsertion_box_bound (.two P1 P2) B hB)
      have hK_nn : 0 ≤ K_ins := le_trans zero_le_one hspec.1
      have hP_m : Measurable (fun xy : ℝ × ℝ => probe2Density P1 P2 xy.1 xy.2) := by
        rcases isPolyBounded2D_probe2Density P1 P2 with ⟨hmC, _⟩
        have h1 : Measurable (fun xy : ℝ × ℝ => ((probe2Density P1 P2 xy.1 xy.2 : ℝ) : ℂ).re) :=
          Complex.continuous_re.measurable.comp hmC
        simpa using h1
      have hy_int1 : ∀ x : ℝ,
          Integrable (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₁ x y else 0)
            volume := by
        intro x
        refine (integrable_ite_Icc_const B (K_ins * C₁)).mono'
          (by
            refine (Measurable.ite
              ((measurableSet_Ici.preimage (measurable_const : Measurable fun _ : ℝ => x)).inter
                measurableSet_Ici)
              ((hP_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)).mul
                (hg₁_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)))
              (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]
        by_cases hyB : 0 ≤ y ∧ y ≤ B
        · rw [ite_eq_left hyB]
          by_cases hxB : 0 ≤ x ∧ x ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, abs_mul]
            exact mul_le_mul (hspec.2.2 P1 P2 rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₁_bd (x, y)) (abs_nonneg _) hK_nn
          · by_cases hx0 : 0 ≤ x
            · rw [ite_eq_left ⟨hx0, hyB.1⟩, hg₁_zero x y (fun h => hxB h.1), mul_zero, abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₁_bd (0, 0)))
            · rw [ite_eq_right (fun h => hx0 h.1), abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₁_bd (0, 0)))
        · rw [ite_eq_right hyB]
          by_cases hxy : 0 ≤ x ∧ 0 ≤ y
          · rw [ite_eq_left hxy, hg₁_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
          · rw [ite_eq_right hxy, abs_zero]
      have hy_int2 : ∀ x : ℝ,
          Integrable (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₂ x y else 0)
            volume := by
        intro x
        refine (integrable_ite_Icc_const B (K_ins * C₂)).mono'
          (by
            refine (Measurable.ite
              ((measurableSet_Ici.preimage (measurable_const : Measurable fun _ : ℝ => x)).inter
                measurableSet_Ici)
              ((hP_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)).mul
                (hg₂_m.comp ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)))
              (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]
        by_cases hyB : 0 ≤ y ∧ y ≤ B
        · rw [ite_eq_left hyB]
          by_cases hxB : 0 ≤ x ∧ x ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, abs_mul]
            exact mul_le_mul (hspec.2.2 P1 P2 rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₂_bd (x, y)) (abs_nonneg _) hK_nn
          · by_cases hx0 : 0 ≤ x
            · rw [ite_eq_left ⟨hx0, hyB.1⟩, hg₂_zero x y (fun h => hxB h.1), mul_zero, abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₂_bd (0, 0)))
            · rw [ite_eq_right (fun h => hx0 h.1), abs_zero]
              exact mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₂_bd (0, 0)))
        · rw [ite_eq_right hyB]
          by_cases hxy : 0 ≤ x ∧ 0 ≤ y
          · rw [ite_eq_left hxy, hg₂_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
          · rw [ite_eq_right hxy, abs_zero]
      have hinner_add : ∀ x : ℝ,
          (∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * (g₁ x y + g₂ x y) else 0) =
          (∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₁ x y else 0) +
            (∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₂ x y else 0) := by
        intro x
        have hpt : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * (g₁ x y + g₂ x y) else 0) =
            fun y : ℝ => (if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₁ x y else 0) +
              (if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₂ x y else 0) := by
          ext y; by_cases hxy : 0 ≤ x ∧ 0 ≤ y <;> simp [hxy, mul_add]
        rw [hpt, integral_add (hy_int1 x) (hy_int2 x)]
      simp_rw [hinner_add]
      have hx_int1 : Integrable (fun x : ℝ =>
          ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₁ x y else 0) volume := by
        have hm : Measurable (fun xy : ℝ × ℝ =>
            if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then probe2Density P1 P2 xy.1 xy.2 * g₁ xy.1 xy.2 else 0) :=
          Measurable.ite
            ((measurableSet_Ici.preimage measurable_fst).inter
              (measurableSet_Ici.preimage measurable_snd))
            (hP_m.mul hg₁_m) measurable_const
        refine (integrable_ite_Icc_const B (B * (K_ins * C₁))).mono'
          hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        by_cases hxB : 0 ≤ x ∧ x ≤ B
        · rw [ite_eq_left hxB]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B (K_ins * C₁))
            (Eventually.of_forall fun _ =>
              ite_nonneg (mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₁_bd (0, 0)))) le_rfl)
            (Eventually.of_forall fun y => ?_)).trans_eq (integral_ite_Icc_const hB _)
          by_cases hyB : 0 ≤ y ∧ y ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, ite_eq_left hyB, abs_mul]
            exact mul_le_mul (hspec.2.2 P1 P2 rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₁_bd (x, y)) (abs_nonneg _) hK_nn
          · rw [ite_eq_right hyB]
            by_cases hy0 : 0 ≤ y
            · rw [ite_eq_left ⟨hxB.1, hy0⟩, hg₁_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
            · rw [ite_eq_right (fun h => hy0 h.2), abs_zero]
        · rw [ite_eq_right hxB]
          have h0 : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₁ x y else 0) =
              fun _ => 0 := by
            ext y
            by_cases hxy : 0 ≤ x ∧ 0 ≤ y
            · rw [ite_eq_left hxy, hg₁_zero x y (fun h => hxB h.1), mul_zero]
            · rw [ite_eq_right hxy]
          rw [h0, integral_zero, abs_zero]
      have hx_int2 : Integrable (fun x : ℝ =>
          ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₂ x y else 0) volume := by
        have hm : Measurable (fun xy : ℝ × ℝ =>
            if 0 ≤ xy.1 ∧ 0 ≤ xy.2 then probe2Density P1 P2 xy.1 xy.2 * g₂ xy.1 xy.2 else 0) :=
          Measurable.ite
            ((measurableSet_Ici.preimage measurable_fst).inter
              (measurableSet_Ici.preimage measurable_snd))
            (hP_m.mul hg₂_m) measurable_const
        refine (integrable_ite_Icc_const B (B * (K_ins * C₂))).mono'
          hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        by_cases hxB : 0 ≤ x ∧ x ≤ B
        · rw [ite_eq_left hxB]
          refine (abs_integral_le_of_ae_le (integrable_ite_Icc_const B (K_ins * C₂))
            (Eventually.of_forall fun _ =>
              ite_nonneg (mul_nonneg hK_nn (le_trans (abs_nonneg _) (hg₂_bd (0, 0)))) le_rfl)
            (Eventually.of_forall fun y => ?_)).trans_eq (integral_ite_Icc_const hB _)
          by_cases hyB : 0 ≤ y ∧ y ≤ B
          · rw [ite_eq_left ⟨hxB.1, hyB.1⟩, ite_eq_left hyB, abs_mul]
            exact mul_le_mul (hspec.2.2 P1 P2 rfl x y hxB.1 hxB.2 hyB.1 hyB.2)
              (hg₂_bd (x, y)) (abs_nonneg _) hK_nn
          · rw [ite_eq_right hyB]
            by_cases hy0 : 0 ≤ y
            · rw [ite_eq_left ⟨hxB.1, hy0⟩, hg₂_zero x y (fun h => hyB h.2), mul_zero, abs_zero]
            · rw [ite_eq_right (fun h => hy0 h.2), abs_zero]
        · rw [ite_eq_right hxB]
          have h0 : (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then probe2Density P1 P2 x y * g₂ x y else 0) =
              fun _ => 0 := by
            ext y
            by_cases hxy : 0 ≤ x ∧ 0 ≤ y
            · rw [ite_eq_left hxy, hg₂_zero x y (fun h => hxB h.1), mul_zero]
            · rw [ite_eq_right hxy]
          rw [h0, integral_zero, abs_zero]
      exact integral_add hx_int1 hx_int2

lemma IsBoxBounded2.const_mul {n : ℕ} {B : ℝ} {Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (c : ℝ) (hΦ : IsBoxBounded2 n B Φ) :
    IsBoxBounded2 n B (fun x y => c * Φ x y) := by
  rcases hΦ with ⟨hm, hsupp, M, hM, hbd⟩
  refine ⟨measurable_const.mul hm, fun x y h => by dsimp only; rw [hsupp x y h, mul_zero],
    |c| * M, mul_nonneg (abs_nonneg c) hM, fun x y => ?_⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd x y) (abs_nonneg c)

lemma IsBoxBounded2.add {n : ℕ} {B : ℝ} {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hΦ : IsBoxBounded2 n B Φ) (hΨ : IsBoxBounded2 n B Ψ) :
    IsBoxBounded2 n B (fun x y => Φ x y + Ψ x y) := by
  rcases hΦ with ⟨hm1, hs1, M₁, hM₁, hb1⟩
  rcases hΨ with ⟨hm2, hs2, M₂, hM₂, hb2⟩
  exact ⟨hm1.add hm2, fun x y h => by dsimp only; rw [hs1 x y h, hs2 x y h, add_zero],
    M₁ + M₂, add_nonneg hM₁ hM₂, fun x y => (abs_add_le _ _).trans (add_le_add (hb1 x y) (hb2 x y))⟩

theorem multiSitePairing_sub {n : ℕ} (cfg : Fin n → SiteInsertion) {B : ℝ} (hB : 0 ≤ B)
    {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hΦ : IsBoxBounded2 n B Φ) (hΨ : IsBoxBounded2 n B Ψ) :
    multiSitePairing n cfg (fun x y => Φ x y - Ψ x y) =
      multiSitePairing n cfg Φ - multiSitePairing n cfg Ψ := by
  have heq : (fun x y => Φ x y - Ψ x y) = fun x y => Φ x y + (-1 : ℝ) * Ψ x y := by
    ext x y; ring
  rw [heq, multiSitePairing_add n cfg hB hΦ (hΨ.const_mul (-1)),
    multiSitePairing_const_mul]
  ring

theorem multiSitePairing_finset_sum {ι : Type*} {n : ℕ} (cfg : Fin n → SiteInsertion)
    {B : ℝ} (hB : 0 ≤ B) (S : Finset ι) (Φ : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hΦ : ∀ a ∈ S, IsBoxBounded2 n B (Φ a)) :
    multiSitePairing n cfg (fun x y => ∑ a ∈ S, Φ a x y) =
      ∑ a ∈ S, multiSitePairing n cfg (Φ a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact multiSitePairing_zero_fn n cfg
  | @insert a s ha ih =>
    have hsum_box : ∀ t : Finset ι, (∀ b ∈ t, IsBoxBounded2 n B (Φ b)) →
        IsBoxBounded2 n B (fun x y => ∑ b ∈ t, Φ b x y) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨measurable_const, fun _ _ _ => by simp, 0, le_rfl, fun _ _ => by simp⟩
      | @insert b t' hb' iht =>
        intro ht
        simp_rw [Finset.sum_insert hb']
        exact (ht b (Finset.mem_insert_self b t')).add
          (iht (fun c hc => ht c (Finset.mem_insert_of_mem hc)))
    simp_rw [Finset.sum_insert ha]
    rw [multiSitePairing_add n cfg hB (hΦ a (Finset.mem_insert_self a s))
      (hsum_box s (fun b hb => hΦ b (Finset.mem_insert_of_mem hb))),
      ih (fun b hb => hΦ b (Finset.mem_insert_of_mem hb))]


/-! ## Section 2: Inductive B-Spline Collar Step Functions and Smooth Exponential Simplex Atoms -/

/-- Exact derivative `d/du ((max 0 (u - s))^{m + 1} / (m + 1)!) = (max 0 (u - s))^m / m!`
for every `m ≥ 1` and every `u, s ∈ ℝ` (including at the knot `u = s`). -/
lemma hasDerivAt_max_zero_pow_div_factorial {m : ℕ} (hm : 1 ≤ m) (s u : ℝ) :
    HasDerivAt (fun v : ℝ => (max 0 (v - s)) ^ (m + 1) / ((m + 1).factorial : ℝ))
      ((max 0 (u - s)) ^ m / (m.factorial : ℝ)) u := by
  rcases lt_trichotomy u s with hlt | rfl | hgt
  · have heq : (fun v : ℝ => (max 0 (v - s)) ^ (m + 1) / ((m + 1).factorial : ℝ)) =ᶠ[𝓝 u]
        fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hlt] with v hv
      rw [max_eq_left (by linarith [mem_Iio.mp hv]), zero_pow (by omega), zero_div]
    have h0 : (max 0 (u - s)) ^ m / (m.factorial : ℝ) = 0 := by
      rw [max_eq_left (by linarith), zero_pow (by omega), zero_div]
    rw [h0]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · have h0 : (max 0 (u - u)) ^ m / (m.factorial : ℝ) = 0 := by
      rw [sub_self, max_self, zero_pow (by omega), zero_div]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun t : ℝ => |t ^ m|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => |t ^ m|) := (continuous_pow m).abs
      have h00 : |(0 : ℝ) ^ m| = 0 := by rw [zero_pow (by omega), abs_zero]
      exact (hc.tendsto' 0 0 h00).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t => ?_) htend
    dsimp [slope_def_field]
    rw [sub_self, max_self, zero_pow (by omega), zero_div, sub_zero]
    by_cases ht : 0 < t
    · rw [add_sub_cancel_left, max_eq_right ht.le]
      have hfac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (m + 1)
      rw [abs_of_nonneg (by positivity)]
      calc t⁻¹ * (t ^ (m + 1) / ((m + 1).factorial : ℝ))
          = (t ^ m) / ((m + 1).factorial : ℝ) := by
            rw [pow_succ']; field_simp [ht.ne']
        _ ≤ t ^ m / 1 := div_le_div_of_nonneg_left (pow_nonneg ht.le m) zero_lt_one hfac
        _ = |t ^ m| := by rw [div_one, abs_of_nonneg (pow_nonneg ht.le m)]
    · push Not at ht
      rw [add_sub_cancel_left, max_eq_left ht, zero_pow (by omega), zero_div, mul_zero, abs_zero]
      exact abs_nonneg _
  · have heq : (fun v : ℝ => (max 0 (v - s)) ^ (m + 1) / ((m + 1).factorial : ℝ)) =ᶠ[𝓝 u]
        fun v => (v - s) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      rw [max_eq_right (by linarith [mem_Ioi.mp hv])]
    have hd : HasDerivAt (fun v : ℝ => (v - s) ^ (m + 1) / ((m + 1).factorial : ℝ))
        ((max 0 (u - s)) ^ m / (m.factorial : ℝ)) u := by
      rw [max_eq_right (by linarith)]
      have h1 := (((hasDerivAt_id' u).sub_const s).pow (m + 1)).div_const ((m + 1).factorial : ℝ)
      refine h1.congr_deriv ?_
      rw [Nat.add_sub_cancel, mul_one, Nat.factorial_succ]
      push_cast
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hne, hfac_ne]
    exact hd.congr_of_eventuallyEq heq

/-- Recursive coefficients of the order-`m` smooth B-spline cumulative step function at knot spacing `h`. -/
noncomputable def bSplineStepCoeff : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, h, j => if j = 0 then 1 / h else if j = 1 then -(1 / h) else 0
  | m + 2, h, j =>
      (bSplineStepCoeff (m + 1) h j -
        (if j = 0 then 0 else bSplineStepCoeff (m + 1) h (j - 1))) / h

lemma bSplineStepCoeff_eq_zero_of_gt :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (h : ℝ) {j : ℕ}, m < j → bSplineStepCoeff m h j = 0
  | 0, hm, _, _, _ => by omega
  | 1, _, h, j, hj => by
      dsimp [bSplineStepCoeff]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | m + 2, _, h, j, hj => by
      dsimp [bSplineStepCoeff]
      have h1 : bSplineStepCoeff (m + 1) h j = 0 :=
        bSplineStepCoeff_eq_zero_of_gt (m + 1) (by omega) h (by omega)
      have hj0 : j ≠ 0 := by omega
      have h2 : bSplineStepCoeff (m + 1) h (j - 1) = 0 :=
        bSplineStepCoeff_eq_zero_of_gt (m + 1) (by omega) h (by omega)
      rw [h1, ite_eq_right hj0, h2, sub_self, zero_div]

/-- Order-`m` (`C^{m-1}`-smooth) cumulative B-spline step function built from `m + 1`
degree-`m` truncated powers `(max 0 (x - j h))^m / m!` at knots `0, h, 2h, ..., m h`. -/
noncomputable def bSplineStep (m : ℕ) (h x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    bSplineStepCoeff m h j * ((max 0 (x - (j : ℝ) * h)) ^ m / (m.factorial : ℝ))

lemma continuous_bSplineStep (m : ℕ) (h : ℝ) : Continuous (bSplineStep m h) := by
  unfold bSplineStep
  fun_prop

/-- Fundamental inductive integral recurrence:
`bSplineStep (m + 1) h x = h⁻¹ ∫_{x - h}^x bSplineStep m h u du` for every `m ≥ 1` and `h ≠ 0`. -/
lemma bSplineStep_succ_eq_average {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    bSplineStep (m + 1) h x = (1 / h) * ∫ u in (x - h)..x, bSplineStep m h u := by
  unfold bSplineStep
  have hint_each : ∀ j ∈ Finset.range (m + 1),
      IntervalIntegrable
        (fun u : ℝ => bSplineStepCoeff m h j *
          ((max 0 (u - (j : ℝ) * h)) ^ m / (m.factorial : ℝ))) volume (x - h) x :=
    fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint_each]
  have hftc_j : ∀ j : ℕ,
      (∫ u in (x - h)..x,
        bSplineStepCoeff m h j * ((max 0 (u - (j : ℝ) * h)) ^ m / (m.factorial : ℝ))) =
      bSplineStepCoeff m h j *
        ((max 0 (x - (j : ℝ) * h)) ^ (m + 1) / ((m + 1).factorial : ℝ) -
          (max 0 (x - (((j + 1 : ℕ) : ℝ) * h))) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    intro j
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ u ∈ Set.uIcc (x - h) x,
        HasDerivAt
          (fun v : ℝ => (max 0 (v - (j : ℝ) * h)) ^ (m + 1) / ((m + 1).factorial : ℝ))
          ((max 0 (u - (j : ℝ) * h)) ^ m / (m.factorial : ℝ)) u :=
      fun u _ => hasDerivAt_max_zero_pow_div_factorial hm ((j : ℝ) * h) u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hshift : (x - h) - (j : ℝ) * h = x - (((j + 1 : ℕ) : ℝ) * h) := by push_cast; ring
    rw [hshift]
  simp_rw [hftc_j, mul_sub]
  rw [Finset.sum_sub_distrib]
  -- Reindex the subtracted sum by `j + 1`
  let F_term : ℕ → ℝ := fun j => (max 0 (x - (j : ℝ) * h)) ^ (m + 1) / ((m + 1).factorial : ℝ)
  change (∑ j ∈ Finset.range (m + 2), bSplineStepCoeff (m + 1) h j * F_term j) =
    (1 / h) * ((∑ j ∈ Finset.range (m + 1), bSplineStepCoeff m h j * F_term j) -
      (∑ j ∈ Finset.range (m + 1), bSplineStepCoeff m h j * F_term (j + 1)))
  have h1 : (∑ j ∈ Finset.range (m + 1), bSplineStepCoeff m h j * F_term j) =
      ∑ j ∈ Finset.range (m + 2), bSplineStepCoeff m h j * F_term j := by
    symm
    rw [Finset.sum_range_succ, bSplineStepCoeff_eq_zero_of_gt m hm h (Nat.lt_succ_self m),
      zero_mul, add_zero]
  have h2 : (∑ j ∈ Finset.range (m + 1), bSplineStepCoeff m h j * F_term (j + 1)) =
      ∑ j ∈ Finset.range (m + 2),
        (if j = 0 then 0 else bSplineStepCoeff m h (j - 1)) * F_term j := by
    rw [Finset.sum_range_succ' (fun j =>
      (if j = 0 then 0 else bSplineStepCoeff m h (j - 1)) * F_term j)]
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_succ_sub_one, add_zero, Nat.succ_ne_zero]
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  cases m with
  | zero => omega
  | succ m' =>
    change bSplineStepCoeff (m' + 2) h j * F_term j = _
    dsimp [bSplineStepCoeff]
    field_simp [hh]

/-- Exact support, monotonicity-free `[0, 1]` range, and plateau `= 1` for `bSplineStep m h`:
1. `x ≤ 0 → bSplineStep m h x = 0`,
2. `0 ≤ bSplineStep m h x ∧ bSplineStep m h x ≤ 1`,
3. `(m : ℝ) * h ≤ x → bSplineStep m h x = 1`. -/
theorem bSplineStep_spec {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) :
    (∀ x : ℝ, x ≤ 0 → bSplineStep m h x = 0) ∧
    (∀ x : ℝ, 0 ≤ bSplineStep m h x ∧ bSplineStep m h x ≤ 1) ∧
    (∀ x : ℝ, (m : ℝ) * h ≤ x → bSplineStep m h x = 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have heval : ∀ x : ℝ, bSplineStep 1 h x = (max 0 x - max 0 (x - h)) / h := by
        intro x
        unfold bSplineStep
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        dsimp [bSplineStepCoeff]
        norm_num
        ring
      refine ⟨fun x hx => ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · rw [heval x, max_eq_left hx, max_eq_left (by linarith), sub_self, zero_div]
      · rw [heval x]
        refine div_nonneg (sub_nonneg.mpr ?_) hh.le
        exact max_le_max_left 0 (by linarith)
      · rw [heval x, div_le_one hh]
        rcases le_total x 0 with hx0 | hx0
        · rw [max_eq_left hx0, max_eq_left (by linarith)]; linarith
        · rw [max_eq_right hx0]
          rcases le_total (x - h) 0 with hxh | hxh
          · rw [max_eq_left hxh]; linarith
          · rw [max_eq_right hxh]; linarith
      · rw [Nat.cast_one, one_mul] at hx
        rw [heval x, max_eq_right (by linarith), max_eq_right (by linarith)]
        have : x - (x - h) = h := by ring
        rw [this, div_self hh.ne']
    · rcases ih (Nat.pos_of_ne_zero hm0) with ⟨ih_zero, ih_01, ih_one⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hxh_le : ∀ x : ℝ, x - h ≤ x := fun x => by linarith
      refine ⟨fun x hx => ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · rw [bSplineStep_succ_eq_average hm1 hh.ne' x]
        have hcongr : ∀ u ∈ Set.uIcc (x - h) x, bSplineStep m h u = 0 := by
          intro u hu
          rw [Set.uIcc_of_le (hxh_le x)] at hu
          exact ih_zero u (by linarith [hu.2])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]
      · rw [bSplineStep_succ_eq_average hm1 hh.ne' x]
        refine mul_nonneg (by positivity) ?_
        exact intervalIntegral.integral_nonneg (hxh_le x) (fun u _ => (ih_01 u).1)
      · rw [bSplineStep_succ_eq_average hm1 hh.ne' x]
        have hle : (∫ u in (x - h)..x, bSplineStep m h u) ≤ ∫ _ in (x - h)..x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (hxh_le x)
            ((continuous_bSplineStep m h).intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ => (ih_01 u).2)
        have hone : (∫ _ in (x - h)..x, (1 : ℝ)) = h := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        rw [hone] at hle
        calc (1 / h) * ∫ u in (x - h)..x, bSplineStep m h u
            ≤ (1 / h) * h := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := one_div_mul_cancel hh.ne'
      · rw [bSplineStep_succ_eq_average hm1 hh.ne' x]
        have hcast : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
        rw [hcast] at hx
        have hcongr : ∀ u ∈ Set.uIcc (x - h) x, bSplineStep m h u = 1 := by
          intro u hu
          rw [Set.uIcc_of_le (hxh_le x)] at hu
          exact ih_one u (by linarith [hu.1])
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
          smul_eq_mul, mul_one]
        have : x - (x - h) = h := by ring
        rw [this, one_div_mul_cancel hh.ne']



/-! ## Section 2b: Smooth Exponential-Simplex Atoms, Multi-Site Bromwich Representation,
and Uniform-Plus-Collar Approximation of Coordinate Polynomials -/

lemma multiSitePairing_congr_orthant :
    ∀ (n : ℕ) (cfg : Fin n → SiteInsertion)
      {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ},
      (∀ x y : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → Φ x y = Ψ x y) →
      multiSitePairing n cfg Φ = multiSitePairing n cfg Ψ
  | 0, _, _, _, h => by
    dsimp [multiSitePairing]
    exact h Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | n + 1, cfg, Φ, Ψ, h => by
    have hstep : ∀ x₀ y₀ : ℝ, 0 ≤ x₀ → 0 ≤ y₀ →
        multiSitePairing n (Fin.tail cfg) (fun x' y' => Φ (Fin.cons x₀ x') (Fin.cons y₀ y')) =
        multiSitePairing n (Fin.tail cfg) (fun x' y' => Ψ (Fin.cons x₀ x') (Fin.cons y₀ y')) := by
      intro x₀ y₀ hx₀ hy₀
      refine multiSitePairing_congr_orthant n (Fin.tail cfg) (fun x' y' hx' hy' => h _ _ ?_ ?_)
      · intro i; exact Fin.cases hx₀ hx' i
      · intro i; exact Fin.cases hy₀ hy' i
    dsimp [multiSitePairing]
    cases h0 : cfg 0 with
    | none =>
      dsimp [siteInsertionApply]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : 0 ≤ u
      · rw [ite_eq_left hu, ite_eq_left hu, hstep u u hu hu]
      · rw [ite_eq_right hu, ite_eq_right hu]
    | one P =>
      dsimp [siteInsertionApply]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hxy : 0 ≤ x ∧ 0 ≤ y
      · rw [ite_eq_left hxy, ite_eq_left hxy, hstep x y hxy.1 hxy.2]
      · rw [ite_eq_right hxy, ite_eq_right hxy]
    | two P1 P2 =>
      dsimp [siteInsertionApply]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hxy : 0 ≤ x ∧ 0 ≤ y
      · rw [ite_eq_left hxy, ite_eq_left hxy, hstep x y hxy.1 hxy.2]
      · rw [ite_eq_right hxy, ite_eq_right hxy]

/-- A smooth exponential-truncated-power atom on `ℝ^n` of smoothness order `≥ 120`,
simplex cutoff `cutoff ≥ 0`, and non-negative coordinate decay rates `rate i ≥ 0`. -/
structure SmoothExpSimplexAtom (n : ℕ) where
  order : ℕ
  order_ge : 1000 ≤ order
  cutoff : ℝ
  cutoff_nonneg : 0 ≤ cutoff
  rate : Fin n → ℝ
  rate_nonneg : ∀ i : Fin n, 0 ≤ rate i

namespace SmoothExpSimplexAtom

/-- Full-space evaluation `exp(-∑ rate_i t_i) * (max 0 (cutoff - ∑ t_i))^order / order!`. -/
noncomputable def eval {n : ℕ} (A : SmoothExpSimplexAtom n) (t : Fin n → ℝ) : ℝ :=
  Real.exp (- ∑ i : Fin n, A.rate i * t i) *
    ((max 0 (A.cutoff - ∑ i : Fin n, t i)) ^ A.order / (A.order.factorial : ℝ))

/-- Non-negative orthant restriction `1_{∀ i, 0 ≤ t_i} * A.eval t`. -/
noncomputable def evalOrth {n : ℕ} (A : SmoothExpSimplexAtom n) (t : Fin n → ℝ) : ℝ :=
  open Classical in
  if ∀ i : Fin n, 0 ≤ t i then A.eval t else 0

/-- Shifted vertical Laplace frequency `(A.rate i + σ) + τ I` at site `i`. -/
noncomputable def freq {n : ℕ} (A : SmoothExpSimplexAtom n) (σ τ : ℝ) (i : Fin n) : ℂ :=
  (((A.rate i + σ : ℝ) : ℂ) + (τ : ℂ) * I)

/-- Scalar Bromwich contour weight `exp(cutoff * (σ + τ I)) / (σ + τ I)^{order + 1}`. -/
noncomputable def bromwichWeight {n : ℕ} (A : SmoothExpSimplexAtom n) (σ τ : ℝ) : ℂ :=
  Complex.exp ((A.cutoff : ℂ) * ((σ : ℂ) + (τ : ℂ) * I)) /
    ((σ : ℂ) + (τ : ℂ) * I) ^ (A.order + 1)

lemma order_pos {n : ℕ} (A : SmoothExpSimplexAtom n) : 1 ≤ A.order :=
  le_trans (by decide : 1 ≤ 1000) A.order_ge

lemma continuous_eval {n : ℕ} (A : SmoothExpSimplexAtom n) : Continuous A.eval := by
  unfold eval
  fun_prop

lemma measurable_evalOrth {n : ℕ} (A : SmoothExpSimplexAtom n) : Measurable A.evalOrth := by
  classical
  unfold evalOrth
  have hset : MeasurableSet {t : Fin n → ℝ | ∀ i : Fin n, 0 ≤ t i} := by
    have heq : {t : Fin n → ℝ | ∀ i : Fin n, 0 ≤ t i} =
        ⋂ i : Fin n, (fun t : Fin n → ℝ => t i) ⁻¹' Set.Ici (0 : ℝ) := by
      ext t; simp
    rw [heq]
    exact MeasurableSet.iInter (fun i => measurableSet_Ici.preimage (measurable_pi_apply i))
  exact Measurable.ite hset A.continuous_eval.measurable measurable_const

lemma eval_eq_zero_of_cutoff_le {n : ℕ} (A : SmoothExpSimplexAtom n) {t : Fin n → ℝ}
    (ht : A.cutoff ≤ ∑ i : Fin n, t i) : A.eval t = 0 := by
  unfold eval
  have hle : A.cutoff - ∑ i : Fin n, t i ≤ 0 := sub_nonpos.mpr ht
  have hord : A.order ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one A.order_pos)
  rw [max_eq_left hle, zero_pow hord, zero_div, mul_zero]

lemma eval_nonneg {n : ℕ} (A : SmoothExpSimplexAtom n) (t : Fin n → ℝ) : 0 ≤ A.eval t := by
  unfold eval
  refine mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (le_max_left 0 _) _) ?_)
  exact Nat.cast_nonneg _

lemma eval_le_on_orthant {n : ℕ} (A : SmoothExpSimplexAtom n) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, 0 ≤ t i) :
    A.eval t ≤ A.cutoff ^ A.order / (A.order.factorial : ℝ) := by
  unfold eval
  have hsum_rate : 0 ≤ ∑ i : Fin n, A.rate i * t i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (A.rate_nonneg i) (ht i))
  have hexp : Real.exp (- ∑ i : Fin n, A.rate i * t i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hsum_t : 0 ≤ ∑ i : Fin n, t i := Finset.sum_nonneg (fun i _ => ht i)
  have hmax : max 0 (A.cutoff - ∑ i : Fin n, t i) ≤ A.cutoff :=
    max_le A.cutoff_nonneg (by linarith)
  have hpow : (max 0 (A.cutoff - ∑ i : Fin n, t i)) ^ A.order ≤ A.cutoff ^ A.order :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax A.order
  have hdiv : (max 0 (A.cutoff - ∑ i : Fin n, t i)) ^ A.order / (A.order.factorial : ℝ) ≤
      A.cutoff ^ A.order / (A.order.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  calc Real.exp (- ∑ i : Fin n, A.rate i * t i) *
        ((max 0 (A.cutoff - ∑ i : Fin n, t i)) ^ A.order / (A.order.factorial : ℝ))
      ≤ 1 * (A.cutoff ^ A.order / (A.order.factorial : ℝ)) :=
        mul_le_mul hexp hdiv
          (div_nonneg (pow_nonneg (le_max_left 0 _) _) (Nat.cast_nonneg _)) zero_le_one
    _ = A.cutoff ^ A.order / (A.order.factorial : ℝ) := one_mul _

lemma evalOrth_supp_box {n : ℕ} (A : SmoothExpSimplexAtom n) {B : ℝ} (hB : A.cutoff ≤ B)
    (t : Fin n → ℝ) (ht : ¬ (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ B)) :
    A.evalOrth t = 0 := by
  classical
  unfold evalOrth
  by_cases hnn : ∀ i : Fin n, 0 ≤ t i
  · rw [ite_eq_left hnn]
    push Not at ht
    rcases ht with ⟨i₀, hi₀⟩
    have hgt : B < t i₀ := hi₀ (hnn i₀)
    have hle_sum : t i₀ ≤ ∑ i : Fin n, t i :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
    exact A.eval_eq_zero_of_cutoff_le (by linarith)
  · rw [ite_eq_right hnn]

lemma abs_evalOrth_le {n : ℕ} (A : SmoothExpSimplexAtom n) (t : Fin n → ℝ) :
    |A.evalOrth t| ≤ A.cutoff ^ A.order / (A.order.factorial : ℝ) := by
  classical
  unfold evalOrth
  by_cases hnn : ∀ i : Fin n, 0 ≤ t i
  · rw [ite_eq_left hnn, abs_of_nonneg (A.eval_nonneg t)]
    exact A.eval_le_on_orthant hnn
  · rw [ite_eq_right hnn, abs_zero]
    exact div_nonneg (pow_nonneg A.cutoff_nonneg _) (Nat.cast_nonneg _)

lemma freq_re {n : ℕ} (A : SmoothExpSimplexAtom n) (σ τ : ℝ) (i : Fin n) :
    (A.freq σ τ i).re = A.rate i + σ := by
  simp [freq]

lemma le_freq_re {n : ℕ} (A : SmoothExpSimplexAtom n) (σ τ : ℝ) (i : Fin n) :
    σ ≤ (A.freq σ τ i).re := by
  rw [A.freq_re]; linarith [A.rate_nonneg i]

lemma continuous_bromwichWeight {n : ℕ} (A : SmoothExpSimplexAtom n) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (A.bromwichWeight σ) := by
  unfold bromwichWeight
  refine Continuous.div (by fun_prop) (by fun_prop) (fun τ => ?_)
  exact pow_ne_zero (A.order + 1) (norm_vertical_ne_zero hσ τ)

lemma norm_bromwichWeight_le {n : ℕ} (A : SmoothExpSimplexAtom n) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ‖A.bromwichWeight σ τ‖ ≤
      (Real.exp (A.cutoff * σ) / σ ^ (A.order - 1)) * (1 / (σ ^ 2 + τ ^ 2)) := by
  simpa [bromwichWeight, truncPowKernel] using
    norm_truncPowKernel_le A.order_pos hσ A.cutoff τ

/-- Rapid vertical contour decay `O((1 + τ^2)^{-500})` of `A.bromwichWeight σ τ` for `σ ≥ 1`,
since `A.order + 1 ≥ 1001 ≥ 1000 = 2 * 500`. -/
lemma norm_bromwichWeight_le_inv_pow500 {n : ℕ} (A : SmoothExpSimplexAtom n)
    {σ : ℝ} (hσ : 1 ≤ σ) (τ : ℝ) :
    ‖A.bromwichWeight σ τ‖ ≤ Real.exp (A.cutoff * σ) / (1 + τ ^ 2) ^ 500 := by
  unfold bromwichWeight
  rw [norm_div, norm_exp_ofReal_mul, norm_pow]
  have hre : ((σ : ℂ) + (τ : ℂ) * I).re = σ := by simp
  rw [hre]
  set N := ‖(σ : ℂ) + (τ : ℂ) * I‖
  have hσ0 : 0 ≤ σ := le_trans zero_le_one hσ
  have hN_ge : σ ≤ N := norm_vertical_ge_sigma hσ0 τ
  have hN1 : 1 ≤ N := le_trans hσ hN_ge
  have hN_sq : σ ^ 2 + τ ^ 2 = N ^ 2 := sq_add_sq_eq_norm_sq σ τ
  have h1_le : 1 + τ ^ 2 ≤ N ^ 2 := by
    rw [← hN_sq]
    nlinarith [hσ]
  have hpow1 : (1 + τ ^ 2) ^ 500 ≤ (N ^ 2) ^ 500 :=
    pow_le_pow_left₀ (by positivity) h1_le 500
  have hpow2 : (N ^ 2) ^ 500 ≤ N ^ (A.order + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hN1 (by have := A.order_ge; omega)
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _)
    (by positivity) (le_trans hpow1 hpow2)

/-- Pointwise algebraic factorization connecting the Bromwich contour kernel to `truncPowKernel`. -/
lemma bromwichWeight_mul_prod_exp {n : ℕ} (A : SmoothExpSimplexAtom n) (σ τ : ℝ)
    (t : Fin n → ℝ) :
    A.bromwichWeight σ τ *
        (∏ i : Fin n, Complex.exp (-(t i : ℂ) * A.freq σ τ i)) =
      ((Real.exp (- ∑ i : Fin n, A.rate i * t i) : ℝ) : ℂ) *
        truncPowKernel A.order (A.cutoff - ∑ i : Fin n, t i)
          ((σ : ℂ) + (τ : ℂ) * I) := by
  unfold bromwichWeight truncPowKernel freq
  rw [← Complex.exp_sum, Complex.ofReal_exp, div_mul_eq_mul_div, mul_div_assoc',
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  have hsum :
      (∑ x : Fin n, -(t x : ℂ) * ((A.rate x : ℂ) + (σ : ℂ) + (τ : ℂ) * I)) =
        -(∑ x : Fin n, (A.rate x : ℂ) * (t x : ℂ)) -
          (∑ x : Fin n, (t x : ℂ)) * ((σ : ℂ) + (τ : ℂ) * I) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [hsum]
  ring

/-- **Exact Finite-Scale Bromwich Representation of a Smooth Simplex Atom**:
For every `σ > 0` and every `t : Fin n → ℝ` (including discrete logarithmic coordinates
`t_i = log r_i / log R`), the vertical Bromwich integral reproduces `A.eval t` identically. -/
theorem bromwich_eval {n : ℕ} (A : SmoothExpSimplexAtom n) {σ : ℝ} (hσ : 0 < σ)
    (t : Fin n → ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ τ : ℝ, A.bromwichWeight σ τ *
        (∏ i : Fin n, Complex.exp (-(t i : ℂ) * A.freq σ τ i))) =
      ((A.eval t : ℝ) : ℂ) := by
  simp_rw [A.bromwichWeight_mul_prod_exp σ _ t]
  rw [integral_const_mul, ← mul_assoc,
    mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ) ((Real.exp (- ∑ i : Fin n, A.rate i * t i) : ℝ) : ℂ),
    mul_assoc, bromwich_trunc_pow_integral A.order_pos hσ (A.cutoff - ∑ i : Fin n, t i)]
  unfold eval
  push_cast
  rfl

end SmoothExpSimplexAtom

/-- Rewriting `exp(-(log m / logR) * w)` as the Dirichlet power `m^{-w / logR}` for `m ≥ 1`. -/
lemma exp_neg_log_div_mul_eq_cpow {m : ℕ} (hm : 1 ≤ m) {logR : ℝ} (hlogR : 0 < logR) (w : ℂ) :
    Complex.exp (-(((Real.log (m : ℝ) / logR : ℝ) : ℂ)) * w) =
      (m : ℂ) ^ (-w / (logR : ℂ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hlogR_ne : (logR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogR.ne'
  rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hm_pos.le]
  congr 1
  push_cast
  field_simp [hlogR_ne]

/-- Product integrable dominator `((σ^2 + τ₁^2) (σ^2 + τ₂^2))⁻¹` on `ℝ × ℝ`. -/
noncomputable def bromwichDom2D (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (σ ^ 2 + p.1 ^ 2)) * (1 / (σ ^ 2 + p.2 ^ 2))

lemma bromwichDom2D_nonneg (σ : ℝ) (p : ℝ × ℝ) : 0 ≤ bromwichDom2D σ p := by
  unfold bromwichDom2D
  exact mul_nonneg (one_div_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (one_div_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma integrable_bromwichDom2D {σ : ℝ} (hσ : 0 < σ) :
    Integrable (bromwichDom2D σ) (volume.prod volume) :=
  (integrable_inv_sq_add_sq hσ).1.mul_prod (integrable_inv_sq_add_sq hσ).1

lemma integral_ite_nonneg_eq_Ioi (g : ℝ → ℂ) :
    (∫ u : ℝ, if 0 ≤ u then g u else 0) = ∫ u : ℝ in Ioi (0 : ℝ), g u := by
  have hind : (fun u : ℝ => if 0 ≤ u then g u else 0) = (Ici (0 : ℝ)).indicator g := by
    ext u; by_cases hu : 0 ≤ u <;> simp [Set.indicator, hu]
  rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Explicit exponential-decay integral factor for a 2D polynomially bounded kernel `D`
at vertical abscissa `σ > 0`, independent of the inner integrand. -/
private noncomputable def polyBounded2DExpFactor {σ : ℝ} (_hσ : 0 < σ)
    {D : ℝ → ℝ → ℝ} (hD : IsPolyBounded2D (fun x y => ((D x y : ℝ) : ℂ))) : ℝ :=
  let C_D := Classical.choose hD.2
  let k := Classical.choose (Classical.choose_spec hD.2)
  let A_k : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ) / (min 1 (σ / 2)) ^ k
  C_D * (∫ x : ℝ in Ioi (0 : ℝ), A_k * Real.exp (-(σ / 2) * x)) *
    (∫ y : ℝ in Ioi (0 : ℝ), A_k * Real.exp (-(σ / 2) * y))

private lemma hasBromwich2_weighted2D_factor {σ : ℝ} (hσ : 0 < σ)
    {D : ℝ → ℝ → ℝ} (hD : IsPolyBounded2D (fun x y => ((D x y : ℝ) : ℂ)))
    {K : (ℝ × ℝ) → ℝ → ℝ → ℂ}
    (hK_m : Measurable (fun q : (ℝ × ℝ) × ℝ × ℝ => K q.1 q.2.1 q.2.2))
    {val : ℝ → ℝ → ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hpt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
        (fun p => K p x y) (val x y) (C₀ * Real.exp (-σ * x - σ * y))) :
    HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => ∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * K p x y else 0)
      (∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * val x y else 0)
      (C₀ * polyBounded2DExpFactor hσ hD) := by
  let hD_mC := hD.1
  let C_D := Classical.choose hD.2
  let k := Classical.choose (Classical.choose_spec hD.2)
  have hspec := Classical.choose_spec (Classical.choose_spec hD.2)
  have hCD_nn : 0 ≤ C_D := hspec.1
  have hD_bd := hspec.2
  let A_k : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ) / (min 1 (σ / 2)) ^ k
  have hAk_nn : 0 ≤ A_k := by
    dsimp [A_k]
    exact div_nonneg (by positivity) (pow_nonneg (le_min zero_le_one (half_pos hσ).le) _)
  have hPhi_int := integrable_bromwichDom2D hσ
  have hPhi_nn := bromwichDom2D_nonneg σ
  have hhalf : 0 < σ / 2 := half_pos hσ
  let ψ_y : ℝ → ℝ → ℝ := fun x y =>
    (C_D * C₀ * (A_k * Real.exp (-(σ / 2) * x))) * (A_k * Real.exp (-(σ / 2) * y))
  have hD_pt_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      ‖((D x y : ℝ) : ℂ)‖ * (C₀ * Real.exp (-σ * x - σ * y)) ≤ ψ_y x y := by
    intro x y hx hy
    have h1 : ‖((D x y : ℝ) : ℂ)‖ ≤ C_D * ((1 + x) ^ k * (1 + y) ^ k) := by
      refine (hD_bd x y hx hy).trans ?_
      rw [← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ k) hCD_nn
      nlinarith
    have hx_dec := one_add_pow_mul_exp_neg_le k hσ hx
    have hy_dec := one_add_pow_mul_exp_neg_le k hσ hy
    have hexp_split : Real.exp (-σ * x - σ * y) = Real.exp (-σ * x) * Real.exp (-σ * y) := by
      rw [← Real.exp_add]; ring_nf
    calc ‖((D x y : ℝ) : ℂ)‖ * (C₀ * Real.exp (-σ * x - σ * y))
        ≤ (C_D * ((1 + x) ^ k * (1 + y) ^ k)) *
            (C₀ * (Real.exp (-σ * x) * Real.exp (-σ * y))) := by
          rw [hexp_split]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C_D * C₀ * ((1 + x) ^ k * Real.exp (-σ * x)) *
            ((1 + y) ^ k * Real.exp (-σ * y)) := by ring
      _ ≤ ψ_y x y := by
          dsimp [ψ_y]
          have hleft : C_D * C₀ * ((1 + x) ^ k * Real.exp (-σ * x)) ≤
              C_D * C₀ * (A_k * Real.exp (-(σ / 2) * x)) :=
            mul_le_mul_of_nonneg_left hx_dec (mul_nonneg hCD_nn hC₀)
          exact mul_le_mul hleft hy_dec (by positivity) (by positivity)
  have h_inner : ∀ x : ℝ, 0 < x →
      HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
        (fun p => ∫ y : ℝ in Ioi (0 : ℝ), ((D x y : ℝ) : ℂ) * K p x y)
        (∫ y : ℝ in Ioi (0 : ℝ), ((D x y : ℝ) : ℂ) * val x y)
        (∫ y : ℝ in Ioi (0 : ℝ), ψ_y x y) := by
    intro x hx
    have hKy_m : Measurable (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) =>
        ((D x y : ℝ) : ℂ) * K p x y) := by
      have hDm : Measurable (fun py : (ℝ × ℝ) × ℝ => ((D x py.2 : ℝ) : ℂ)) :=
        hD_mC.comp ((measurable_const : Measurable fun _ : (ℝ × ℝ) × ℝ => x).prodMk measurable_snd)
      have hKm : Measurable (fun py : (ℝ × ℝ) × ℝ => K py.1 x py.2) :=
        hK_m.comp (measurable_fst.prodMk
          ((measurable_const : Measurable fun _ : (ℝ × ℝ) × ℝ => x).prodMk measurable_snd))
      exact hDm.mul hKm
    refine HasBromwich2.integral_Ioi hPhi_int hPhi_nn hKy_m (by dsimp [ψ_y]; fun_prop)
      (fun y _ => by dsimp [ψ_y]; positivity)
      (((integrableOn_exp_neg_mul_real hhalf).const_mul A_k).const_mul _)
      (fun y hy => ?_)
    have hcm := (hpt x y hx.le hy.le).const_mul ((D x y : ℝ) : ℂ)
    refine ⟨hcm.measurable, by dsimp [ψ_y]; positivity, fun p => ?_, hcm.integral_eq⟩
    exact (hcm.norm_le p).trans
      (mul_le_mul_of_nonneg_right (hD_pt_le hx.le hy.le) (hPhi_nn p))
  let K_outer : (ℝ × ℝ) → ℝ → ℂ := fun p x =>
    ∫ y : ℝ in Ioi (0 : ℝ), ((D x y : ℝ) : ℂ) * K p x y
  have hKo_m : Measurable (Function.uncurry K_outer) := by
    have h1 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        (Ioi (0 : ℝ)).indicator (fun y => ((D q.1.2 y : ℝ) : ℂ) * K q.1.1 q.1.2 y) q.2) := by
      refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
      have hDm : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => ((D q.1.2 q.2 : ℝ) : ℂ)) :=
        hD_mC.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hKm : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ => K q.1.1 q.1.2 q.2) :=
        hK_m.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hDm.mul hKm
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have heq : Function.uncurry K_outer = fun px : (ℝ × ℝ) × ℝ =>
        ∫ y : ℝ, (Ioi (0 : ℝ)).indicator (fun y => ((D px.2 y : ℝ) : ℂ) * K px.1 px.2 y) y := by
      ext px
      exact (integral_indicator (μ := volume) measurableSet_Ioi).symm
    rwa [heq]
  let I_0 : ℝ := ∫ y : ℝ in Ioi (0 : ℝ), A_k * Real.exp (-(σ / 2) * y)
  have hI0_nn : 0 ≤ I_0 :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => by positivity)
  let ψ_x : ℝ → ℝ := fun x => (C₀ * C_D * I_0) * (A_k * Real.exp (-(σ / 2) * x))
  have hψy_eq : ∀ x : ℝ, (∫ y : ℝ in Ioi (0 : ℝ), ψ_y x y) = ψ_x x := by
    intro x
    dsimp [ψ_y, ψ_x, I_0]
    rw [integral_const_mul]
    ring
  have h_outer := HasBromwich2.integral_Ioi (ψ := ψ_x) hPhi_int hPhi_nn hKo_m
    (by fun_prop)
    (fun x _ => by positivity)
    (((integrableOn_exp_neg_mul_real hhalf).const_mul A_k).const_mul _)
    (fun x hx => by
      have hi := h_inner x hx
      rwa [hψy_eq x] at hi)
  have hbound_eq : (∫ x : ℝ in Ioi (0 : ℝ), ψ_x x) = C₀ * polyBounded2DExpFactor hσ hD := by
    dsimp [ψ_x, polyBounded2DExpFactor, C_D, k, A_k, I_0]
    rw [integral_const_mul]
    ring
  have hrew : ∀ G : ℝ → ℝ → ℂ,
      (∫ x : ℝ in Ioi (0 : ℝ), ∫ y : ℝ in Ioi (0 : ℝ), ((D x y : ℝ) : ℂ) * G x y) =
        ∫ x : ℝ, ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * G x y else 0 := by
    intro G
    rw [← integral_ite_nonneg_eq_Ioi]
    have hae : (fun x : ℝ =>
          if 0 ≤ x then ∫ y : ℝ in Ioi (0 : ℝ), ((D x y : ℝ) : ℂ) * G x y else 0) =ᵐ[volume]
        fun x : ℝ => ∫ y : ℝ, if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * G x y else 0 := by
      have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact MeasureTheory.measure_singleton 0
      filter_upwards [h0] with x hx_ne
      by_cases hx : 0 ≤ x
      · rw [ite_eq_left hx, ← integral_ite_nonneg_eq_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        by_cases hy : 0 ≤ y
        · rw [ite_eq_left hy, ite_eq_left ⟨hx, hy⟩]
        · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)]
      · rw [ite_eq_right hx]
        have hzero : (fun y : ℝ =>
            if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * G x y else 0) = fun _ => 0 := by
          ext y; rw [ite_eq_right (fun h => hx h.1)]
        rw [hzero, integral_zero]
    exact integral_congr_ae hae
  refine ⟨?_, by rw [← hbound_eq]; exact h_outer.bound_nonneg, ?_, ?_⟩
  · have heq : (fun p => ∫ x : ℝ, ∫ y : ℝ,
        if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * K p x y else 0) =
        fun p => ∫ x : ℝ in Ioi (0 : ℝ), K_outer p x := by
      ext p; exact (hrew (K p)).symm
    rw [heq]; exact h_outer.measurable
  · intro p
    rw [← hrew (K p), ← hbound_eq]
    exact h_outer.norm_le p
  · rw [← hrew val]
    have heq : (fun p => ∫ x : ℝ, ∫ y : ℝ,
        if 0 ≤ x ∧ 0 ≤ y then ((D x y : ℝ) : ℂ) * K p x y else 0) =
        fun p => ∫ x : ℝ in Ioi (0 : ℝ), K_outer p x := by
      ext p; exact (hrew (K p)).symm
    rw [heq]
    exact h_outer.integral_eq

private noncomputable def siteInsertionExpFactor {σ : ℝ} (hσ : 0 < σ) : SiteInsertion → ℝ
  | .none => ∫ u : ℝ in Ioi (0 : ℝ), Real.exp (-(2 * σ) * u)
  | .one P => polyBounded2DExpFactor hσ (isPolyBounded2D_probe1Density P)
  | .two P1 P2 => polyBounded2DExpFactor hσ (isPolyBounded2D_probe2Density P1 P2)

private lemma siteInsertionExpFactor_nonneg {σ : ℝ} (hσ : 0 < σ) (ins : SiteInsertion) :
    0 ≤ siteInsertionExpFactor hσ ins := by
  cases ins with
  | none =>
    dsimp [siteInsertionExpFactor]
    exact setIntegral_nonneg measurableSet_Ioi (fun _ _ => Real.exp_nonneg _)
  | one P =>
    dsimp [siteInsertionExpFactor, polyBounded2DExpFactor]
    have hCD := (Classical.choose_spec (Classical.choose_spec (isPolyBounded2D_probe1Density P).2)).1
    have hhalf : 0 < σ / 2 := half_pos hσ
    refine mul_nonneg (mul_nonneg hCD ?_) ?_ <;>
      exact setIntegral_nonneg measurableSet_Ioi (fun _ _ =>
        mul_nonneg (div_nonneg (by positivity) (pow_nonneg (le_min zero_le_one hhalf.le) _))
          (Real.exp_nonneg _))
  | two P1 P2 =>
    dsimp [siteInsertionExpFactor, polyBounded2DExpFactor]
    have hCD := (Classical.choose_spec (Classical.choose_spec (isPolyBounded2D_probe2Density P1 P2).2)).1
    have hhalf : 0 < σ / 2 := half_pos hσ
    refine mul_nonneg (mul_nonneg hCD ?_) ?_ <;>
      exact setIntegral_nonneg measurableSet_Ioi (fun _ _ =>
        mul_nonneg (div_nonneg (by positivity) (pow_nonneg (le_min zero_le_one hhalf.le) _))
          (Real.exp_nonneg _))

private lemma hasBromwich2_siteInsertionApplyC {σ : ℝ} (hσ : 0 < σ)
    (ins : SiteInsertion)
    {K : (ℝ × ℝ) → ℝ → ℝ → ℂ}
    (hK_m : Measurable (fun q : (ℝ × ℝ) × ℝ × ℝ => K q.1 q.2.1 q.2.2))
    {val : ℝ → ℝ → ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hpt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
        (fun p => K p x y) (val x y) (C₀ * Real.exp (-σ * x - σ * y))) :
    HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
      (fun p => siteInsertionApplyC ins (K p))
      (siteInsertionApplyC ins val)
      (C₀ * siteInsertionExpFactor hσ ins) := by
  cases ins with
  | none =>
    dsimp [siteInsertionApplyC, siteInsertionExpFactor]
    have hPhi_int := integrable_bromwichDom2D hσ
    have hPhi_nn := bromwichDom2D_nonneg σ
    have hdiag_m : Measurable (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) => K p u u) :=
      hK_m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
    have h2σ : 0 < 2 * σ := by positivity
    let ψ : ℝ → ℝ := fun u => C₀ * Real.exp (-(2 * σ) * u)
    have h_ioi := HasBromwich2.integral_Ioi (ψ := ψ) hPhi_int hPhi_nn hdiag_m
      (by fun_prop)
      (fun u _ => by positivity)
      ((integrableOn_exp_neg_mul_real h2σ).const_mul C₀)
      (fun u hu => by
        have hp := hpt u u hu.le hu.le
        have hrw : C₀ * Real.exp (-σ * u - σ * u) = ψ u := by
          dsimp [ψ]; congr 2; ring
        rwa [hrw] at hp)
    have hbound : (∫ u : ℝ in Ioi (0 : ℝ), ψ u) =
        C₀ * ∫ u : ℝ in Ioi (0 : ℝ), Real.exp (-(2 * σ) * u) := by
      dsimp [ψ]; rw [integral_const_mul]
    refine ⟨?_, by rw [← hbound]; exact h_ioi.bound_nonneg, ?_, ?_⟩
    · have heq : (fun p => ∫ u : ℝ, if 0 ≤ u then K p u u else 0) =
          fun p => ∫ u : ℝ in Ioi (0 : ℝ), K p u u := by
        ext p; exact integral_ite_nonneg_eq_Ioi (fun u => K p u u)
      rw [heq]; exact h_ioi.measurable
    · intro p
      rw [integral_ite_nonneg_eq_Ioi (fun u => K p u u), ← hbound]
      exact h_ioi.norm_le p
    · have heq : (fun p => ∫ u : ℝ, if 0 ≤ u then K p u u else 0) =
          fun p => ∫ u : ℝ in Ioi (0 : ℝ), K p u u := by
        ext p; exact integral_ite_nonneg_eq_Ioi (fun u => K p u u)
      rw [heq, integral_ite_nonneg_eq_Ioi (fun u => val u u)]
      exact h_ioi.integral_eq
  | one P =>
    dsimp [siteInsertionApplyC, siteInsertionExpFactor]
    exact hasBromwich2_weighted2D_factor hσ (isPolyBounded2D_probe1Density P) hK_m hC₀ hpt
  | two P1 P2 =>
    dsimp [siteInsertionApplyC, siteInsertionExpFactor]
    exact hasBromwich2_weighted2D_factor hσ (isPolyBounded2D_probe2Density P1 P2) hK_m hC₀ hpt

private lemma hasBromwich2_multiSite_ind :
    ∀ (m : ℕ) (cfg : Fin m → SiteInsertion) {σ : ℝ} (hσ : 0 < σ)
      {a b : Fin m → ℝ} (_ha : ∀ j, σ ≤ a j) (_hb : ∀ j, σ ≤ b j)
      {W : ℝ × ℝ → ℂ} (_hW_m : Measurable W) {C_W : ℝ} (_hCW : 0 ≤ C_W)
      (_hW_le : ∀ p : ℝ × ℝ, ‖W p‖ ≤ C_W * bromwichDom2D σ p)
      {val_base : (Fin m → ℝ) → (Fin m → ℝ) → ℂ}
      (_hbase : ∀ x y : Fin m → ℝ, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
        (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
          (∫ p : ℝ × ℝ,
            W p * ∏ j : Fin m,
              Complex.exp (-(x j : ℂ) * (((a j : ℝ) : ℂ) + (p.1 : ℂ) * I) -
                (y j : ℂ) * (((b j : ℝ) : ℂ) + (p.2 : ℂ) * I)) ∂(volume.prod volume)) =
          val_base x y),
      HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
        (fun p => W p * ∏ j : Fin m,
          siteInsertionLaplace (cfg j)
            (((a j : ℝ) : ℂ) + (p.1 : ℂ) * I)
            (((b j : ℝ) : ℂ) + (p.2 : ℂ) * I))
        (multiSitePairingC m cfg val_base)
        (C_W * ∏ j : Fin m, siteInsertionExpFactor hσ (cfg j))
  | 0, cfg, σ, _, _, _, _, _, W, hW_m, C_W, hCW, hW_le, val_base, hbase => by
    refine ⟨by simpa using hW_m, by simpa using hCW, fun p => by simpa using hW_le p, ?_⟩
    dsimp [multiSitePairingC]
    simpa using hbase Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  | m + 1, cfg, σ, hσ, a, b, ha, hb, W, hW_m, C_W, hCW, hW_le, val_base, hbase => by
    let s_fn : ℝ → Fin (m + 1) → ℂ := fun τ₁ j => ((a j : ℝ) : ℂ) + (τ₁ : ℂ) * I
    let t_fn : ℝ → Fin (m + 1) → ℂ := fun τ₂ j => ((b j : ℝ) : ℂ) + (τ₂ : ℂ) * I
    have hs_pos : ∀ τ₁ j, 0 < (s_fn τ₁ j).re := fun τ₁ j => by
      dsimp [s_fn]; simp only [ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      exact lt_of_lt_of_le hσ (ha j)
    have ht_pos : ∀ τ₂ j, 0 < (t_fn τ₂ j).re := fun τ₂ j => by
      dsimp [t_fn]; simp only [ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      exact lt_of_lt_of_le hσ (hb j)
    let P_tail : ℝ × ℝ → ℂ := fun p =>
      ∏ j : Fin m, siteInsertionLaplace (Fin.tail cfg j) (s_fn p.1 j.succ) (t_fn p.2 j.succ)
    -- Tail measurability from induction with W ≡ 1? Wait: get P_tail measurability directly from `ih` with `x₀ = 0, y₀ = 0` or by `ih`!
    -- Even better: for fixed (x₀, y₀) ≥ 0, apply `ih` to `W_{x₀, y₀}(p) := W p * exp(-x₀ s_0 - y₀ t_0)`!
    let K_step : (ℝ × ℝ) → ℝ → ℝ → ℂ := fun p x₀ y₀ =>
      W p * Complex.exp (-(x₀ : ℂ) * s_fn p.1 0 - (y₀ : ℂ) * t_fn p.2 0) * P_tail p
    have hP_tail_m : Measurable P_tail := by
      -- Obtain measurability of P_tail by applying `ih` to a dummy smooth weight `W₀(p) := ((bromwichDom2D σ p : ℝ) : ℂ)` and dividing by `W₀(p) ≠ 0`!
      let W₀ : ℝ × ℝ → ℂ := fun p => ((bromwichDom2D σ p : ℝ) : ℂ)
      have hW₀_m : Measurable W₀ := by
        unfold W₀ bromwichDom2D
        fun_prop
      have hW₀_le : ∀ p : ℝ × ℝ, ‖W₀ p‖ ≤ 1 * bromwichDom2D σ p := by
        intro p
        dsimp [W₀]
        rw [Complex.norm_real, Real.norm_of_nonneg (bromwichDom2D_nonneg σ p), one_mul]
      let vb₀ : (Fin m → ℝ) → (Fin m → ℝ) → ℂ := fun x' y' =>
        (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
          (∫ p : ℝ × ℝ,
            W₀ p * ∏ j : Fin m,
              Complex.exp (-(x' j : ℂ) * s_fn p.1 j.succ -
                (y' j : ℂ) * t_fn p.2 j.succ) ∂(volume.prod volume))
      have h_ih0 := hasBromwich2_multiSite_ind m (Fin.tail cfg) hσ
        (fun j => ha j.succ) (fun j => hb j.succ) hW₀_m zero_le_one hW₀_le
        (val_base := vb₀) (fun _ _ _ _ => rfl)
      have hW₀_ne : ∀ p : ℝ × ℝ, W₀ p ≠ 0 := by
        intro p
        dsimp [W₀, bromwichDom2D]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hdiv : P_tail = fun p => (W₀ p * P_tail p) / W₀ p := by
        ext p; exact (mul_div_cancel_left₀ (P_tail p) (hW₀_ne p)).symm
      rw [hdiv]
      exact h_ih0.measurable.div hW₀_m
    have hK_step_m : Measurable (fun q : (ℝ × ℝ) × ℝ × ℝ => K_step q.1 q.2.1 q.2.2) := by
      have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ × ℝ => W q.1) := hW_m.comp measurable_fst
      have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ × ℝ =>
          Complex.exp (-(q.2.1 : ℂ) * s_fn q.1.1 0 - (q.2.2 : ℂ) * t_fn q.1.2 0)) := by
        dsimp [s_fn, t_fn]; fun_prop
      have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ × ℝ => P_tail q.1) :=
        hP_tail_m.comp measurable_fst
      exact (hm1.mul hm2).mul hm3
    let C_tail : ℝ := C_W * ∏ j : Fin m, siteInsertionExpFactor hσ (Fin.tail cfg j)
    have hC_tail_nn : 0 ≤ C_tail :=
      mul_nonneg hCW (Finset.prod_nonneg (fun j _ => siteInsertionExpFactor_nonneg hσ _))
    have hpt : ∀ x₀ y₀ : ℝ, 0 ≤ x₀ → 0 ≤ y₀ →
        HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
          (fun p => K_step p x₀ y₀)
          (multiSitePairingC m (Fin.tail cfg) (fun x' y' =>
            val_base (Fin.cons x₀ x') (Fin.cons y₀ y')))
          (C_tail * Real.exp (-σ * x₀ - σ * y₀)) := by
      intro x₀ y₀ hx₀ hy₀
      let W' : ℝ × ℝ → ℂ := fun p =>
        W p * Complex.exp (-(x₀ : ℂ) * s_fn p.1 0 - (y₀ : ℂ) * t_fn p.2 0)
      have hW'_m : Measurable W' := by
        refine hW_m.mul ?_
        dsimp [s_fn, t_fn]; fun_prop
      let C_W' : ℝ := C_W * Real.exp (-σ * x₀ - σ * y₀)
      have hCW'_nn : 0 ≤ C_W' := mul_nonneg hCW (Real.exp_nonneg _)
      have hW'_le : ∀ p : ℝ × ℝ, ‖W' p‖ ≤ C_W' * bromwichDom2D σ p := by
        intro p
        dsimp [W', C_W']
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(x₀ : ℂ) * s_fn p.1 0 - (y₀ : ℂ) * t_fn p.2 0).re =
            -(a 0) * x₀ - (b 0) * y₀ := by
          dsimp [s_fn, t_fn]
          simp [mul_re]; ring
        rw [hre]
        have hexp_le : Real.exp (-(a 0) * x₀ - (b 0) * y₀) ≤ Real.exp (-σ * x₀ - σ * y₀) :=
          Real.exp_le_exp.mpr (by nlinarith [ha 0, hb 0, hx₀, hy₀])
        calc ‖W p‖ * Real.exp (-(a 0) * x₀ - (b 0) * y₀)
            ≤ (C_W * bromwichDom2D σ p) * Real.exp (-σ * x₀ - σ * y₀) :=
              mul_le_mul (hW_le p) hexp_le (Real.exp_nonneg _)
                (mul_nonneg hCW (bromwichDom2D_nonneg σ p))
          _ = C_W * Real.exp (-σ * x₀ - σ * y₀) * bromwichDom2D σ p := by ring
      have hbase' : ∀ x' y' : Fin m → ℝ, (∀ j, 0 ≤ x' j) → (∀ j, 0 ≤ y' j) →
          (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
            (∫ p : ℝ × ℝ,
              W' p * ∏ j : Fin m,
                Complex.exp (-(x' j : ℂ) * s_fn p.1 j.succ -
                  (y' j : ℂ) * t_fn p.2 j.succ) ∂(volume.prod volume)) =
            val_base (Fin.cons x₀ x') (Fin.cons y₀ y') := by
        intro x' y' hx' hy'
        have h1 := hbase (Fin.cons x₀ x') (Fin.cons y₀ y')
          (fun i => Fin.cases hx₀ hx' i) (fun i => Fin.cases hy₀ hy' i)
        rw [← h1]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp [W']
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      have h_ih := hasBromwich2_multiSite_ind m (Fin.tail cfg) hσ
        (fun j => ha j.succ) (fun j => hb j.succ) hW'_m hCW'_nn hW'_le hbase'
      have hC_eq : C_W' * (∏ j : Fin m, siteInsertionExpFactor hσ (Fin.tail cfg j)) =
          C_tail * Real.exp (-σ * x₀ - σ * y₀) := by
        dsimp [C_W', C_tail]; ring
      rwa [hC_eq] at h_ih
    have h_step := hasBromwich2_siteInsertionApplyC hσ (cfg 0) hK_step_m hC_tail_nn hpt
    -- Simplify `siteInsertionApplyC (cfg 0) (K_step p)` using `siteInsertionApplyC_const_mul` and `siteInsertionApplyC_exp`
    have hK_eval : ∀ p : ℝ × ℝ,
        siteInsertionApplyC (cfg 0) (K_step p) =
          W p * ∏ j : Fin (m + 1), siteInsertionLaplace (cfg j) (s_fn p.1 j) (t_fn p.2 j) := by
      intro p
      have hfn : K_step p = fun (x₀ y₀ : ℝ) =>
          Complex.exp (-(x₀ : ℂ) * s_fn p.1 0 - (y₀ : ℂ) * t_fn p.2 0) * (W p * P_tail p) := by
        ext x₀ y₀; dsimp [K_step]; ring
      rw [hfn, siteInsertionApplyC_mul_const,
        siteInsertionApplyC_exp (cfg 0) (hs_pos p.1 0) (ht_pos p.2 0),
        Fin.prod_univ_succ]
      dsimp [P_tail, Fin.tail]
      ring
    have hB_eq : C_tail * siteInsertionExpFactor hσ (cfg 0) =
        C_W * ∏ j : Fin (m + 1), siteInsertionExpFactor hσ (cfg j) := by
      dsimp [C_tail]
      rw [Fin.prod_univ_succ]
      dsimp [Fin.tail]
      ring
    have hK_fn : (fun p : ℝ × ℝ => W p * ∏ j : Fin (m + 1), siteInsertionLaplace (cfg j) (s_fn p.1 j) (t_fn p.2 j)) =
        (fun p : ℝ × ℝ => siteInsertionApplyC (cfg 0) (K_step p)) :=
      funext (fun p => (hK_eval p).symm)
    refine ⟨?_, by rw [← hB_eq]; exact h_step.bound_nonneg, ?_, ?_⟩
    · rw [hK_fn]; exact h_step.measurable
    · intro p; rw [← hK_eval p, ← hB_eq]; exact h_step.norm_le p
    · rw [hK_fn]
      dsimp [multiSitePairingC]
      exact h_step.integral_eq

/-- **Exact 2D Continuum Bromwich Identity for Multi-Site Atom Pairings**:
For any two smooth exponential-simplex atoms `A₁, A₂` and any `n`-site insertion configuration
`cfg : Fin n → SiteInsertion`, `multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)`
is given identically by the 2D vertical Bromwich contour integral of
`∏ i, siteInsertionLaplace (cfg i) (A₁.freq σ p.1 i) (A₂.freq σ p.2 i)`. -/
theorem hasBromwich2_multiSitePairing_atoms {n : ℕ} (cfg : Fin n → SiteInsertion)
    (A₁ A₂ : SmoothExpSimplexAtom n) {σ : ℝ} (hσ : 0 < σ) :
    ∃ B : ℝ,
      HasBromwich2 (bromwichDom2D σ) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2)
        (fun p : ℝ × ℝ =>
          (A₁.bromwichWeight σ p.1 * A₂.bromwichWeight σ p.2) *
            ∏ i : Fin n,
              siteInsertionLaplace (cfg i) (A₁.freq σ p.1 i) (A₂.freq σ p.2 i))
        (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))
        B := by
  have horth :
      multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) =
        multiSitePairing n cfg (fun x y => A₁.eval x * A₂.eval y) := by
    refine multiSitePairing_congr_orthant n cfg (fun x y hx hy => ?_)
    classical
    simp [SmoothExpSimplexAtom.evalOrth, hx, hy]
  rw [horth, ofReal_multiSitePairing]
  let W : ℝ × ℝ → ℂ := fun p => A₁.bromwichWeight σ p.1 * A₂.bromwichWeight σ p.2
  have hW_m : Measurable W :=
    ((A₁.continuous_bromwichWeight hσ).comp continuous_fst |>.mul
      ((A₂.continuous_bromwichWeight hσ).comp continuous_snd)).measurable
  let C₁ : ℝ := Real.exp (A₁.cutoff * σ) / σ ^ (A₁.order - 1)
  let C₂ : ℝ := Real.exp (A₂.cutoff * σ) / σ ^ (A₂.order - 1)
  have hCW_nn : 0 ≤ C₁ * C₂ := by dsimp [C₁, C₂]; positivity
  have hW_le : ∀ p : ℝ × ℝ, ‖W p‖ ≤ (C₁ * C₂) * bromwichDom2D σ p := by
    intro p
    dsimp [W, bromwichDom2D]
    rw [norm_mul]
    calc ‖A₁.bromwichWeight σ p.1‖ * ‖A₂.bromwichWeight σ p.2‖
        ≤ (C₁ * (1 / (σ ^ 2 + p.1 ^ 2))) * (C₂ * (1 / (σ ^ 2 + p.2 ^ 2))) :=
          mul_le_mul (A₁.norm_bromwichWeight_le hσ p.1) (A₂.norm_bromwichWeight_le hσ p.2)
            (norm_nonneg _) (by dsimp [C₁]; positivity)
      _ = (C₁ * C₂) * ((1 / (σ ^ 2 + p.1 ^ 2)) * (1 / (σ ^ 2 + p.2 ^ 2))) := by ring
  have hbase : ∀ x y : Fin n → ℝ, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        (∫ p : ℝ × ℝ,
          W p * ∏ j : Fin n,
            Complex.exp (-(x j : ℂ) * (((A₁.rate j + σ : ℝ) : ℂ) + (p.1 : ℂ) * I) -
              (y j : ℂ) * (((A₂.rate j + σ : ℝ) : ℂ) + (p.2 : ℂ) * I))
          ∂(volume.prod volume)) =
        (((A₁.eval x * A₂.eval y : ℝ) : ℂ)) := by
    intro x y _ _
    let f₁ : ℝ → ℂ := fun τ₁ =>
      A₁.bromwichWeight σ τ₁ * ∏ j : Fin n, Complex.exp (-(x j : ℂ) * A₁.freq σ τ₁ j)
    let f₂ : ℝ → ℂ := fun τ₂ =>
      A₂.bromwichWeight σ τ₂ * ∏ j : Fin n, Complex.exp (-(y j : ℂ) * A₂.freq σ τ₂ j)
    have hpt_eq :
        (fun p : ℝ × ℝ =>
          W p * ∏ j : Fin n,
            Complex.exp (-(x j : ℂ) * (((A₁.rate j + σ : ℝ) : ℂ) + (p.1 : ℂ) * I) -
              (y j : ℂ) * (((A₂.rate j + σ : ℝ) : ℂ) + (p.2 : ℂ) * I))) =
        fun p : ℝ × ℝ => f₁ p.1 * f₂ p.2 := by
      ext p
      dsimp [W, f₁, f₂, SmoothExpSimplexAtom.freq]
      have hprod :
          (∏ j : Fin n,
              Complex.exp (-(x j : ℂ) * (((A₁.rate j + σ : ℝ) : ℂ) + (p.1 : ℂ) * I) -
                (y j : ℂ) * (((A₂.rate j + σ : ℝ) : ℂ) + (p.2 : ℂ) * I))) =
            ∏ j : Fin n,
              (Complex.exp (-(x j : ℂ) * (((A₁.rate j + σ : ℝ) : ℂ) + (p.1 : ℂ) * I)) *
                Complex.exp (-(y j : ℂ) * (((A₂.rate j + σ : ℝ) : ℂ) + (p.2 : ℂ) * I))) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [← Complex.exp_add]
        congr 1; ring
      rw [hprod, Finset.prod_mul_distrib]
      ring
    have hf₁_int : Integrable f₁ volume := by
      have hf₁_eq : f₁ = fun (τ₁ : ℝ) =>
          ((Real.exp (- ∑ j : Fin n, A₁.rate j * x j) : ℝ) : ℂ) *
            truncPowKernel A₁.order (A₁.cutoff - ∑ j : Fin n, x j) ((σ : ℂ) + (τ₁ : ℂ) * I) := by
        ext τ₁; exact A₁.bromwichWeight_mul_prod_exp σ τ₁ x
      rw [hf₁_eq]
      exact (integrable_truncPowKernel A₁.order_pos hσ _).const_mul _
    have hf₂_int : Integrable f₂ volume := by
      have hf₂_eq : f₂ = fun (τ₂ : ℝ) =>
          ((Real.exp (- ∑ j : Fin n, A₂.rate j * y j) : ℝ) : ℂ) *
            truncPowKernel A₂.order (A₂.cutoff - ∑ j : Fin n, y j) ((σ : ℂ) + (τ₂ : ℂ) * I) := by
        ext τ₂; exact A₂.bromwichWeight_mul_prod_exp σ τ₂ y
      rw [hf₂_eq]
      exact (integrable_truncPowKernel A₂.order_pos hσ _).const_mul _
    rw [hpt_eq, integral_prod_mul hf₁_int hf₂_int]
    have hmul :
        (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) * ((∫ τ₁ : ℝ, f₁ τ₁) * (∫ τ₂ : ℝ, f₂ τ₂)) =
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ τ₁ : ℝ, f₁ τ₁)) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ τ₂ : ℝ, f₂ τ₂)) := by ring
    rw [hmul, A₁.bromwich_eval hσ x, A₂.bromwich_eval hσ y, Complex.ofReal_mul]
  exact ⟨_, hasBromwich2_multiSite_ind n cfg hσ
    (fun j => by linarith [A₁.rate_nonneg j])
    (fun j => by linarith [A₂.rate_nonneg j])
    hW_m hCW_nn hW_le
    (val_base := fun x y => ((A₁.eval x * A₂.eval y : ℝ) : ℂ)) hbase⟩

/-- Explicit uniform box bound on `[0, γ]^n` for any coordinate polynomial `G`, independent of
subsequent approximation parameters `(ε_unif, η)`. -/
private lemma prod_le_prod_univ :
    ∀ {m : ℕ} {f g : Fin m → ℝ}, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
      (∏ i : Fin m, f i) ≤ ∏ i : Fin m, g i
  | 0, _, _, _, _ => by simp
  | m + 1, f, g, hf0, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0)
      (prod_le_prod_univ (fun i => hf0 i.succ) (fun i => hfg i.succ))
      (Finset.prod_nonneg (fun i _ => hf0 i.succ))
      (le_trans (hf0 0) (hfg 0))

theorem exists_coordPoly_box_bound {n : ℕ} {γ : ℝ} (_hγ : 0 ≤ γ)
    {G : (Fin n → ℝ) → ℝ} (hG : IsCoordPolynomial n G) :
    ∃ M_G : ℝ, 0 < M_G ∧
      ∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ γ) → |G t| ≤ M_G := by
  rcases hG.exists_monomial_sum with ⟨S, coeff, hG_eq⟩
  let B₁ : ℝ := max 1 γ
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 γ)
  refine ⟨1 + ∑ e ∈ S, |coeff e| * B₁ ^ (∑ j : Fin n, e j), ?_, fun t ht => ?_⟩
  · have hnn : 0 ≤ ∑ e ∈ S, |coeff e| * B₁ ^ (∑ j : Fin n, e j) :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (abs_nonneg _) (pow_nonneg hB₁_pos.le _))
    linarith
  · rw [hG_eq t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun e _ => ?_)).trans (by linarith)
    rw [abs_mul, Finset.abs_prod]
    have hprod_le : (∏ j : Fin n, |t j ^ e j|) ≤ B₁ ^ (∑ j : Fin n, e j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine prod_le_prod_univ (fun j => abs_nonneg _) (fun j => ?_)
      rw [abs_of_nonneg (pow_nonneg (ht j).1 _)]
      exact pow_le_pow_left₀ (ht j).1 ((ht j).2.trans (le_max_right 1 γ)) (e j)
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)

/-- Elementary exponential approximation `(1 - exp(-δ u)) / δ` to `u` on `[0, γ]` using only
positive decay rates `0` and `δ > 0`. -/
lemma exp_approx_id_on_Icc {δ γ u : ℝ} (hδ : 0 < δ) (hu0 : 0 ≤ u) (huγ : u ≤ γ) :
    0 ≤ (1 - Real.exp (-δ * u)) / δ ∧
      (1 - Real.exp (-δ * u)) / δ ≤ u ∧
      |((1 - Real.exp (-δ * u)) / δ) - u| ≤ δ * γ ^ 2 := by
  have hx : 0 ≤ δ * u := mul_nonneg hδ.le hu0
  have hexp_le1 : Real.exp (-δ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1_sub_le : 1 - δ * u ≤ Real.exp (-δ * u) := by
    have h := Real.add_one_le_exp (-δ * u)
    linarith
  have hquad_pos : 0 ≤ 1 - δ * u + (δ * u) ^ 2 := by
    nlinarith [sq_nonneg (δ * u - 1 / 2)]
  have hexp_pos_ge : 1 + δ * u ≤ Real.exp (δ * u) := by
    have h := Real.add_one_le_exp (δ * u)
    linarith
  have hprod_ge1 : 1 ≤ (1 - δ * u + (δ * u) ^ 2) * Real.exp (δ * u) := by
    have hcube : 0 ≤ (δ * u) ^ 3 := pow_nonneg hx 3
    calc (1 : ℝ) ≤ 1 + (δ * u) ^ 3 := by linarith
      _ = (1 - δ * u + (δ * u) ^ 2) * (1 + δ * u) := by ring
      _ ≤ (1 - δ * u + (δ * u) ^ 2) * Real.exp (δ * u) :=
        mul_le_mul_of_nonneg_left hexp_pos_ge hquad_pos
  have hexp_upper : Real.exp (-δ * u) ≤ 1 - δ * u + (δ * u) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hprod_ge1 (Real.exp_nonneg (-δ * u))
    have hcancel : Real.exp (δ * u) * Real.exp (-δ * u) = 1 := by
      rw [← Real.exp_add]; simp
    rw [one_mul, mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  have hnn : 0 ≤ (1 - Real.exp (-δ * u)) / δ :=
    div_nonneg (by linarith) hδ.le
  have hle_u : (1 - Real.exp (-δ * u)) / δ ≤ u := by
    rw [div_le_iff₀ hδ]
    linarith
  refine ⟨hnn, hle_u, ?_⟩
  rw [abs_of_nonpos (by linarith), neg_sub]
  have hdiff : u - (1 - Real.exp (-δ * u)) / δ =
      (δ * u - (1 - Real.exp (-δ * u))) / δ := by
    field_simp [hδ.ne']
  rw [hdiff, div_le_iff₀ hδ]
  have hu2 : u ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) huγ
  nlinarith [hexp_upper, hu2, sq_nonneg δ]

private lemma abs_pow_sub_pow_le_on_Icc :
    ∀ (d : ℕ) {B a b : ℝ}, 1 ≤ B → 0 ≤ a → a ≤ B → 0 ≤ b → b ≤ B →
      |a ^ d - b ^ d| ≤ (d : ℝ) * B ^ d * |a - b|
  | 0, _, _, _, _, _, _, _, _ => by simp
  | d + 1, B, a, b, hB1, ha0, haB, hb0, hbB => by
    have hB0 : 0 ≤ B := le_trans zero_le_one hB1
    have ih := abs_pow_sub_pow_le_on_Icc d hB1 ha0 haB hb0 hbB
    have hsplit : a ^ (d + 1) - b ^ (d + 1) = a * (a ^ d - b ^ d) + (a - b) * b ^ d := by
      simp only [pow_succ']; ring
    rw [hsplit]
    have hbd : b ^ d ≤ B ^ d := pow_le_pow_left₀ hb0 hbB d
    have hBd_le : B ^ d ≤ B ^ (d + 1) := pow_le_pow_right₀ hB1 (Nat.le_succ d)
    calc |a * (a ^ d - b ^ d) + (a - b) * b ^ d|
        ≤ |a * (a ^ d - b ^ d)| + |(a - b) * b ^ d| := abs_add_le _ _
      _ = a * |a ^ d - b ^ d| + |a - b| * b ^ d := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 d)]
      _ ≤ B * ((d : ℝ) * B ^ d * |a - b|) + |a - b| * B ^ (d + 1) := by
          refine add_le_add
            (mul_le_mul haB ih (abs_nonneg _) hB0)
            (mul_le_mul_of_nonneg_left (hbd.trans hBd_le) (abs_nonneg _))
      _ = ((d + 1 : ℕ) : ℝ) * B ^ (d + 1) * |a - b| := by
          push_cast; rw [pow_succ']; ring

private lemma abs_prod_sub_prod_le_fin :
    ∀ (m : ℕ) {M η₀ : ℝ} (_hM1 : 1 ≤ M) (_hη0 : 0 ≤ η₀) {A B : Fin m → ℝ},
      (∀ i : Fin m, |A i| ≤ M) → (∀ i : Fin m, |B i| ≤ M) →
      (∀ i : Fin m, |A i - B i| ≤ η₀) →
      |(∏ i : Fin m, A i) - (∏ i : Fin m, B i)| ≤ (m : ℝ) * M ^ m * η₀
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | m + 1, M, η₀, hM1, hη0, A, B, hA, hB, hAB => by
    have hM0 : 0 ≤ M := le_trans zero_le_one hM1
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    let PA := ∏ i : Fin m, A i.succ
    let PB := ∏ i : Fin m, B i.succ
    have hsplit : A 0 * PA - B 0 * PB = A 0 * (PA - PB) + (A 0 - B 0) * PB := by ring
    rw [hsplit]
    have ih := abs_prod_sub_prod_le_fin m hM1 hη0
      (fun i => hA i.succ) (fun i => hB i.succ) (fun i => hAB i.succ)
    have hPB_le : |PB| ≤ M ^ m := by
      dsimp [PB]
      rw [Finset.abs_prod]
      calc (∏ i : Fin m, |B i.succ|) ≤ ∏ _i : Fin m, M :=
            prod_le_prod_univ (fun _ => abs_nonneg _) (fun i => hB i.succ)
        _ = M ^ m := by rw [Finset.prod_const, Finset.card_fin]
    have hMm_le : M ^ m ≤ M ^ (m + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ m)
    calc |A 0 * (PA - PB) + (A 0 - B 0) * PB|
        ≤ |A 0 * (PA - PB)| + |(A 0 - B 0) * PB| := abs_add_le _ _
      _ = |A 0| * |PA - PB| + |A 0 - B 0| * |PB| := by rw [abs_mul, abs_mul]
      _ ≤ M * ((m : ℝ) * M ^ m * η₀) + η₀ * M ^ (m + 1) := by
          refine add_le_add
            (mul_le_mul (hA 0) ih (abs_nonneg _) hM0)
            (mul_le_mul (hAB 0) (hPB_le.trans hMm_le) (abs_nonneg _) hη0)
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * η₀ := by
          push_cast; rw [pow_succ']; ring

/-- **Smooth Exponential-Atom Approximation of Coordinate Polynomials on `γ • Δ_n`**:
For any `IsCoordPolynomial n G`, uniform box bound `M_G` on `[0, γ]^n`, uniform interior
tolerance `ε_unif > 0`, and smooth boundary collar width `0 < η < γ`, there exists a finite
linear combination of order-`1000` `SmoothExpSimplexAtom n`s with cutoffs `≤ γ` that:
1. vanishes identically on `{t ≥ 0 : γ ≤ ∑ t_i}`,
2. is uniformly bounded by `M_G + ε_unif` on the entire orthant `{t : ∀ i, 0 ≤ t_i}`, and
3. agrees with `G` within `ε_unif` on the interior simplex `{t ≥ 0 : ∑ t_i ≤ γ - η}`. -/
theorem exists_smoothAtomSum_approx_coordPoly {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {G : (Fin n → ℝ) → ℝ} (hG : IsCoordPolynomial n G)
    {M_G : ℝ} (hMG_nn : 0 ≤ M_G)
    (hMG : ∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ γ) → |G t| ≤ M_G)
    {ε_unif η : ℝ} (hε : 0 < ε_unif) (hη0 : 0 < η) (hηγ : η < γ) :
    ∃ (N : ℕ) (atom : Fin N → SmoothExpSimplexAtom n) (weight : Fin N → ℝ),
      (∀ idx : Fin N, (atom idx).cutoff ≤ γ) ∧
      (∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i) →
        |∑ idx : Fin N, weight idx * (atom idx).eval t| ≤ M_G + ε_unif) ∧
      (∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i) → γ ≤ ∑ i : Fin n, t i →
        (∑ idx : Fin N, weight idx * (atom idx).eval t) = 0) ∧
      (∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i) → (∑ i : Fin n, t i) ≤ γ - η →
        |(∑ idx : Fin N, weight idx * (atom idx).eval t) - G t| ≤ ε_unif) := by
  classical
  rcases hG.exists_monomial_sum with ⟨S, coeff, hG_eq⟩
  let B₁ : ℝ := max 1 γ
  have hB₁_ge1 : 1 ≤ B₁ := le_max_left 1 γ
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one hB₁_ge1
  let D_err : ℝ :=
    1 + ∑ e ∈ S, |coeff e| *
      ((n : ℝ) * (B₁ ^ (1 + ∑ j : Fin n, e j)) ^ n *
        (((1 + ∑ j : Fin n, e j : ℕ) : ℝ) * B₁ ^ (1 + ∑ j : Fin n, e j) * γ ^ 2))
  have hD_pos : 0 < D_err := by
    have hnn : 0 ≤ ∑ e ∈ S, |coeff e| *
        ((n : ℝ) * (B₁ ^ (1 + ∑ j : Fin n, e j)) ^ n *
          (((1 + ∑ j : Fin n, e j : ℕ) : ℝ) * B₁ ^ (1 + ∑ j : Fin n, e j) * γ ^ 2)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp [D_err]; linarith
  let δ : ℝ := ε_unif / D_err
  have hδ_pos : 0 < δ := div_pos hε hD_pos
  let G_δ : (Fin n → ℝ) → ℝ := fun t =>
    ∑ e ∈ S, coeff e * ∏ i : Fin n, ((1 - Real.exp (-δ * t i)) / δ) ^ (e i)
  have hG_δ_err : ∀ t : Fin n → ℝ, (∀ i : Fin n, 0 ≤ t i ∧ t i ≤ γ) →
      |G_δ t - G t| ≤ ε_unif := by
    intro t ht
    dsimp [G_δ]
    rw [hG_eq t, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_e : ∀ e ∈ S,
        |coeff e * (∏ i : Fin n, ((1 - Real.exp (-δ * t i)) / δ) ^ (e i)) -
            coeff e * (∏ i : Fin n, (t i) ^ (e i))| ≤
          (|coeff e| *
            ((n : ℝ) * (B₁ ^ (1 + ∑ j : Fin n, e j)) ^ n *
              (((1 + ∑ j : Fin n, e j : ℕ) : ℝ) * B₁ ^ (1 + ∑ j : Fin n, e j) * γ ^ 2))) * δ := by
      intro e _
      rw [← mul_sub, abs_mul]
      let E : ℕ := 1 + ∑ j : Fin n, e j
      let M_e : ℝ := B₁ ^ E
      have hMe_ge1 : 1 ≤ M_e := one_le_pow₀ hB₁_ge1
      let η_e : ℝ := (E : ℝ) * M_e * (δ * γ ^ 2)
      have hηe_nn : 0 ≤ η_e := by dsimp [η_e, M_e]; positivity
      have hcoord_A : ∀ i : Fin n, |((1 - Real.exp (-δ * t i)) / δ) ^ (e i)| ≤ M_e := by
        intro i
        rcases exp_approx_id_on_Icc hδ_pos (ht i).1 (ht i).2 with ⟨h1, h2, _⟩
        rw [abs_of_nonneg (pow_nonneg h1 _)]
        have hle1 : ((1 - Real.exp (-δ * t i)) / δ) ^ (e i) ≤ B₁ ^ (e i) :=
          pow_le_pow_left₀ h1 (h2.trans ((ht i).2.trans (le_max_right 1 γ))) (e i)
        have hei_le : e i ≤ E := by
          dsimp [E]
          have hle_s : e i ≤ ∑ j : Fin n, e j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        exact hle1.trans (pow_le_pow_right₀ hB₁_ge1 hei_le)
      have hcoord_B : ∀ i : Fin n, |(t i) ^ (e i)| ≤ M_e := by
        intro i
        rw [abs_of_nonneg (pow_nonneg (ht i).1 _)]
        have hle1 : (t i) ^ (e i) ≤ B₁ ^ (e i) :=
          pow_le_pow_left₀ (ht i).1 ((ht i).2.trans (le_max_right 1 γ)) (e i)
        have hei_le : e i ≤ E := by
          dsimp [E]
          have hle_s : e i ≤ ∑ j : Fin n, e j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        exact hle1.trans (pow_le_pow_right₀ hB₁_ge1 hei_le)
      have hcoord_diff : ∀ i : Fin n,
          |((1 - Real.exp (-δ * t i)) / δ) ^ (e i) - (t i) ^ (e i)| ≤ η_e := by
        intro i
        rcases exp_approx_id_on_Icc hδ_pos (ht i).1 (ht i).2 with ⟨h1, h2, h3⟩
        have hpow_d := abs_pow_sub_pow_le_on_Icc (e i) hB₁_ge1
          h1 (h2.trans ((ht i).2.trans (le_max_right 1 γ)))
          (ht i).1 ((ht i).2.trans (le_max_right 1 γ))
        have hei_le : e i ≤ E := by
          dsimp [E]
          have hle_s : e i ≤ ∑ j : Fin n, e j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hcast_le : ((e i : ℕ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast hei_le
        have hBe_le : B₁ ^ (e i) ≤ M_e := pow_le_pow_right₀ hB₁_ge1 hei_le
        calc |((1 - Real.exp (-δ * t i)) / δ) ^ (e i) - (t i) ^ (e i)|
            ≤ ((e i : ℕ) : ℝ) * B₁ ^ (e i) * |((1 - Real.exp (-δ * t i)) / δ) - t i| := hpow_d
          _ ≤ (E : ℝ) * M_e * (δ * γ ^ 2) := by
              refine mul_le_mul
                (mul_le_mul hcast_le hBe_le (pow_nonneg hB₁_pos.le _) (by positivity))
                h3 (abs_nonneg _) (by dsimp [M_e]; positivity)
          _ = η_e := rfl
      have hprod_d := abs_prod_sub_prod_le_fin n hMe_ge1 hηe_nn hcoord_A hcoord_B hcoord_diff
      calc |coeff e| * |(∏ i : Fin n, ((1 - Real.exp (-δ * t i)) / δ) ^ (e i)) -
              (∏ i : Fin n, (t i) ^ (e i))|
          ≤ |coeff e| * ((n : ℝ) * M_e ^ n * η_e) :=
            mul_le_mul_of_nonneg_left hprod_d (abs_nonneg _)
        _ = (|coeff e| * ((n : ℝ) * M_e ^ n * ((E : ℝ) * M_e * γ ^ 2))) * δ := by
            dsimp [η_e]; ring
    calc (∑ e ∈ S, |coeff e * (∏ i : Fin n, ((1 - Real.exp (-δ * t i)) / δ) ^ (e i)) -
            coeff e * (∏ i : Fin n, (t i) ^ (e i))|)
        ≤ ∑ e ∈ S, (|coeff e| *
            ((n : ℝ) * (B₁ ^ (1 + ∑ j : Fin n, e j)) ^ n *
              (((1 + ∑ j : Fin n, e j : ℕ) : ℝ) * B₁ ^ (1 + ∑ j : Fin n, e j) * γ ^ 2))) * δ :=
          Finset.sum_le_sum hper_e
      _ = (D_err - 1) * δ := by
          rw [← Finset.sum_mul]; dsimp [D_err]; ring
      _ ≤ D_err * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = ε_unif := mul_div_cancel₀ ε_unif hD_pos.ne'
  -- Step 2: Smooth B-spline step multiplier `bSplineStep 1000 h (γ - ∑ t_i)` with `h = η / 1000`
  let h : ℝ := η / 1000
  have hh_pos : 0 < h := div_pos hη0 (by norm_num)
  have h1000h : (1000 : ℝ) * h = η := by dsimp [h]; ring
  rcases bSplineStep_spec (m := 1000) (by decide) hh_pos with ⟨hbs_zero, hbs_01, hbs_one⟩
  -- Index type flattening `(e : ↥S) × ((i : Fin n) → Fin (e.1 i + 1)) × Fin 1001`
  let κ : Type := (e : ↥S) × ((i : Fin n) → Fin (e.1 i + 1)) × Fin 1001
  let rawAtom : κ → SmoothExpSimplexAtom n := fun q =>
    { order := 1000
      order_ge := le_rfl
      cutoff := γ - (q.2.2.val : ℝ) * h
      cutoff_nonneg := by
        have hj : (q.2.2.val : ℝ) ≤ 1000 := by exact_mod_cast Nat.lt_succ_iff.mp q.2.2.isLt
        have hmul : (q.2.2.val : ℝ) * h ≤ (1000 : ℝ) * h :=
          mul_le_mul_of_nonneg_right hj hh_pos.le
        linarith
      rate := fun i => ((q.2.1 i).val : ℝ) * δ
      rate_nonneg := fun i => mul_nonneg (Nat.cast_nonneg _) hδ_pos.le }
  let rawWeight : κ → ℝ := fun q =>
    coeff q.1.1 *
      (∏ i : Fin n,
        ((-1 : ℝ) ^ (q.2.1 i).val * ((Nat.choose (q.1.1 i) (q.2.1 i).val : ℕ) : ℝ) /
          δ ^ (q.1.1 i))) *
      bSplineStepCoeff 1000 h q.2.2.val
  -- Verify algebraic identity `∑ q : κ, rawWeight q * (rawAtom q).eval t = G_δ t * bSplineStep 1000 h (γ - ∑ t_i)`
  have hraw_eq : ∀ t : Fin n → ℝ,
      (∑ q : κ, rawWeight q * (rawAtom q).eval t) =
        G_δ t * bSplineStep 1000 h (γ - ∑ i : Fin n, t i) := by
    intro t
    have hexp_expand : ∀ e : Fin n → ℕ,
        (∏ i : Fin n, ((1 - Real.exp (-δ * t i)) / δ) ^ (e i)) =
          ∑ r : ((i : Fin n) → Fin (e i + 1)),
            (∏ i : Fin n,
              ((-1 : ℝ) ^ (r i).val * ((Nat.choose (e i) (r i).val : ℕ) : ℝ) / δ ^ (e i))) *
            Real.exp (- ∑ i : Fin n, ((r i).val : ℝ) * δ * t i) := by
      intro e
      have h1d : ∀ i : Fin n,
          ((1 - Real.exp (-δ * t i)) / δ) ^ (e i) =
            ∑ r : Fin (e i + 1),
              (((-1 : ℝ) ^ r.val * ((Nat.choose (e i) r.val : ℕ) : ℝ) / δ ^ (e i)) *
                Real.exp (-((r.val : ℝ) * δ * t i))) := by
        intro i
        rw [div_pow]
        have hbin : (1 - Real.exp (-δ * t i)) ^ (e i) =
            ∑ r ∈ Finset.range (e i + 1),
              (-Real.exp (-δ * t i)) ^ r * (1 : ℝ) ^ (e i - r) *
                ((Nat.choose (e i) r : ℕ) : ℝ) := by
          rw [sub_eq_add_neg, add_comm, add_pow]
        rw [hbin, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hneg_exp : (-Real.exp (-δ * t i)) ^ r.val =
            (-1 : ℝ) ^ r.val * Real.exp (-((r.val : ℝ) * δ * t i)) := by
          rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
        rw [hneg_exp, one_pow, mul_one]
        ring
      simp_rw [h1d]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    dsimp [G_δ]
    simp_rw [hexp_expand]
    rw [← Finset.sum_coe_sort S]
    unfold bSplineStep
    rw [← Fin.sum_univ_eq_sum_range]
    -- Expand triple product sum over `(e : ↥S)`, `r`, and `j : Fin 1001`
    rw [Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun r _ => ?_)
    dsimp [rawWeight, rawAtom, SmoothExpSimplexAtom.eval]
    have hshift : (γ - (j.val : ℝ) * h) - ∑ i : Fin n, t i =
        (γ - ∑ i : Fin n, t i) - (j.val : ℝ) * h := by ring
    rw [hshift]
    ring
  let ev : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let N : ℕ := Fintype.card κ
  let atom : Fin N → SmoothExpSimplexAtom n := fun idx => rawAtom (ev.symm idx)
  let weight : Fin N → ℝ := fun idx => rawWeight (ev.symm idx)
  have hsum_eq : ∀ t : Fin n → ℝ,
      (∑ idx : Fin N, weight idx * (atom idx).eval t) =
        G_δ t * bSplineStep 1000 h (γ - ∑ i : Fin n, t i) := by
    intro t
    rw [← hraw_eq t]
    exact (Equiv.sum_comp ev.symm (fun q => rawWeight q * (rawAtom q).eval t))
  refine ⟨N, atom, weight, fun idx => ?_, fun t ht => ?_, fun t ht hsum => ?_, fun t ht hsum => ?_⟩
  · dsimp [atom, rawAtom]
    have hnn : 0 ≤ ((ev.symm idx).2.2.val : ℝ) * h :=
      mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    linarith
  · rw [hsum_eq t]
    by_cases hlt : ∑ i : Fin n, t i < γ
    · have ht_box : ∀ i : Fin n, 0 ≤ t i ∧ t i ≤ γ := fun i =>
        ⟨ht i, (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)).trans hlt.le⟩
      have hGd_le : |G_δ t| ≤ M_G + ε_unif := by
        have h1 := hMG t ht_box
        have h2 := hG_δ_err t ht_box
        have h3 : |G_δ t| ≤ |G t| + |G_δ t - G t| := by
          have : G_δ t = G t + (G_δ t - G t) := by ring
          conv_lhs => rw [this]
          exact abs_add_le _ _
        linarith
      rcases hbs_01 (γ - ∑ i : Fin n, t i) with ⟨hbs0, hbs1⟩
      rw [abs_mul, abs_of_nonneg hbs0]
      calc |G_δ t| * bSplineStep 1000 h (γ - ∑ i : Fin n, t i)
          ≤ (M_G + ε_unif) * 1 :=
            mul_le_mul hGd_le hbs1 hbs0 (by linarith)
        _ = M_G + ε_unif := mul_one _
    · push Not at hlt
      rw [hbs_zero _ (by linarith), mul_zero, abs_zero]
      linarith
  · rw [hsum_eq t, hbs_zero _ (by linarith), mul_zero]
  · rw [hsum_eq t]
    have hbs_eq1 : bSplineStep 1000 h (γ - ∑ i : Fin n, t i) = 1 :=
      hbs_one _ (by push_cast; linarith)
    rw [hbs_eq1, mul_one]
    have ht_box : ∀ i : Fin n, 0 ≤ t i ∧ t i ≤ γ := fun i =>
      ⟨ht i, (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)).trans (by linarith)⟩
    exact hG_δ_err t ht_box


/-! ## Section 3: Finite-Prime Totient Euler Product Asymptotics and Chebyshev Frequency Bounds -/

private lemma sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (a b : ℕ) (hab : a ≤ b)
    (g : ℕ → α) :
    (∑ k ∈ Finset.Icc a b, g k) = ∑ i ∈ Finset.range (b - a + 1), g (a + i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ (fun i => g (a + i)) (d + 1), Nat.add_assoc]

private lemma norm_finset_prod_complex {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∏ x ∈ S, f x‖ = ∏ x ∈ S, ‖f x‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, ih]

private lemma prod_le_prod_finset {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    (∏ x ∈ S, f x) ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
      (le_trans hfa hfga)

/-- Finite universe of primes `p ≤ N` coprime to the wheel modulus `W`. -/
def primeUniverse (W N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ W))

lemma mem_primeUniverse {W N p : ℕ} :
    p ∈ primeUniverse W N ↔ (1 ≤ p ∧ p ≤ N) ∧ Nat.Prime p ∧ ¬ (p ∣ W) := by
  simp [primeUniverse, and_assoc]

lemma gt_wheel_of_mem_primeUniverse {W N w₀ p : ℕ}
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    (hp : p ∈ primeUniverse W N) : w₀ < p := by
  rcases mem_primeUniverse.mp hp with ⟨_, hpr, hndvd⟩
  by_contra hle
  push Not at hle
  exact hndvd (hW_wheel p hpr hle)

/-- All squarefree integers whose prime factors belong to `primeUniverse W N`. -/
def smoothSqFreeSet (W N : ℕ) : Finset ℕ :=
  (primeUniverse W N).powerset.image (fun T => ∏ p ∈ T, p)

/-- Finite-prime totient Dirichlet product `Z_𝒫(w) = ∏_{p ∈ primeUniverse W N} (1 + p^{-w / logR} / (p - 1))`. -/
noncomputable def totientEulerProd (W N : ℕ) (logR : ℝ) (w : ℂ) : ℂ :=
  ∏ p ∈ primeUniverse W N,
    (1 + ((p : ℂ) ^ (-w / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ)))

private lemma prod_inj_on_prime_powerset {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have hsub₁ : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
  have hsub₂ : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
  have heq' : (∏ p ∈ T₁, p) = ∏ p ∈ T₂, p := heq
  ext q
  constructor
  · intro hq₁
    have hqp : Nat.Prime q := hS q (hsub₁ hq₁)
    have hdvd : q ∣ ∏ p ∈ T₂, p := by
      rw [← heq']
      exact Finset.dvd_prod_of_mem (fun x => x) hq₁
    rcases (hqp.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨p, hp₂, hqp_dvd⟩
    have hpp : Nat.Prime p := hS p (hsub₂ hp₂)
    have hqp_eq : q = p := ((Nat.dvd_prime hpp).mp hqp_dvd).resolve_left hqp.ne_one
    rwa [hqp_eq]
  · intro hq₂
    have hqp : Nat.Prime q := hS q (hsub₂ hq₂)
    have hdvd : q ∣ ∏ p ∈ T₁, p := by
      rw [heq']
      exact Finset.dvd_prod_of_mem (fun x => x) hq₂
    rcases (hqp.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨p, hp₁, hqp_dvd⟩
    have hpp : Nat.Prime p := hS p (hsub₁ hp₁)
    have hqp_eq : q = p := ((Nat.dvd_prime hpp).mp hqp_dvd).resolve_left hqp.ne_one
    rwa [hqp_eq]

private lemma prime_subset_prod_props {W : ℕ} :
    ∀ {T : Finset ℕ}, (∀ p ∈ T, Nat.Prime p ∧ ¬ (p ∣ W)) →
      1 ≤ (∏ p ∈ T, p) ∧
      Squarefree (∏ p ∈ T, p) ∧
      Nat.Coprime (∏ p ∈ T, p) W ∧
      (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp [Squarefree]
  | @insert p s hp_not_mem ih =>
    intro hTs
    have hp : Nat.Prime p ∧ ¬ (p ∣ W) := hTs p (Finset.mem_insert_self p s)
    rcases ih (fun q hq => hTs q (Finset.mem_insert_of_mem hq)) with
      ⟨hpos_s, hsf_s, hcop_s, htot_s⟩
    have hcop_ps : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.1.coprime_iff_not_dvd]
      intro hdvd
      rcases (hp.1.prime.dvd_finsetProd_iff (fun x => x)).mp hdvd with ⟨q, hqs, hpq⟩
      have hqp : Nat.Prime q := (hTs q (Finset.mem_insert_of_mem hqs)).1
      have heq : p = q := ((Nat.dvd_prime hqp).mp hpq).resolve_left hp.1.ne_one
      exact hp_not_mem (heq ▸ hqs)
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    refine ⟨Nat.mul_pos hp.1.pos hpos_s, ?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop_ps).mpr ⟨hp.1.squarefree, hsf_s⟩
    · exact Nat.Coprime.mul_left (hp.1.coprime_iff_not_dvd.mpr hp.2) hcop_s
    · rw [Nat.totient_mul hcop_ps, Nat.totient_prime hp.1, htot_s]

lemma mem_smoothSqFreeSet_props {W N m : ℕ} (hm : m ∈ smoothSqFreeSet W N) :
    1 ≤ m ∧ Squarefree m ∧ Nat.Coprime m W := by
  rcases Finset.mem_image.mp hm with ⟨T, hT, rfl⟩
  have hsub := Finset.mem_powerset.mp hT
  rcases prime_subset_prod_props (W := W)
    (fun p hp => (mem_primeUniverse.mp (hsub hp)).2) with ⟨h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

lemma sqFreeCoprimeIcc_subset_smoothSqFreeSet {W M N : ℕ} (hMN : M ≤ N) :
    sqFreeCoprimeIcc W M ⊆ smoothSqFreeSet W N := by
  intro m hm
  unfold sqFreeCoprimeIcc at hm
  rcases Finset.mem_filter.mp hm with ⟨hIcc, hsf, hcop⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨hm1, hmM⟩
  refine Finset.mem_image.mpr ⟨m.primeFactors, Finset.mem_powerset.mpr (fun p hp => ?_),
    Nat.prod_primeFactors_of_squarefree hsf⟩
  rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
  refine mem_primeUniverse.mpr ⟨⟨hpr.pos, (Nat.le_of_dvd (by omega) hdvd).trans (hmM.trans hMN)⟩,
    hpr, fun hdvdW => ?_⟩
  have h1 : p ∣ Nat.gcd m W := Nat.dvd_gcd hdvd hdvdW
  rw [hcop.gcd_eq_one] at h1
  exact hpr.not_dvd_one h1

lemma norm_cpow_neg_div_logR {m : ℕ} (hm : 1 ≤ m) {logR : ℝ} (hlogR : 0 < logR) (w : ℂ) :
    ‖(m : ℂ) ^ (-w / (logR : ℂ))‖ = Real.exp (-(w.re / logR) * Real.log (m : ℝ)) := by
  rw [← exp_neg_log_div_mul_eq_cpow hm hlogR w, Complex.norm_exp]
  congr 1
  have hrw : -(((Real.log (m : ℝ) / logR : ℝ) : ℂ)) * w =
      ((-(Real.log (m : ℝ) / logR) : ℝ) : ℂ) * w := by push_cast; ring
  rw [hrw, Complex.re_ofReal_mul]
  ring

lemma norm_cpow_neg_div_logR_le_one {m : ℕ} (hm : 1 ≤ m) {logR : ℝ} (hlogR : 0 < logR)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(m : ℂ) ^ (-w / (logR : ℂ))‖ ≤ 1 := by
  rw [norm_cpow_neg_div_logR hm hlogR w]
  refine Real.exp_le_one_iff.mpr ?_
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hdiv_nn : 0 ≤ w.re / logR := div_nonneg hw hlogR.le
  nlinarith

/-- Exact expansion of `totientEulerProd` as the Dirichlet sum over `smoothSqFreeSet W N`. -/
theorem totientEulerProd_eq_sum_smoothSqFreeSet (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (w : ℂ) :
    totientEulerProd W N logR w =
      ∑ m ∈ smoothSqFreeSet W N,
        ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ)) := by
  unfold totientEulerProd smoothSqFreeSet
  rw [Finset.prod_one_add, Finset.sum_image
    (prod_inj_on_prime_powerset (fun p hp => (mem_primeUniverse.mp hp).2.1))]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hsub := Finset.mem_powerset.mp hT
  have hT_pr : ∀ p ∈ T, Nat.Prime p ∧ ¬ (p ∣ W) :=
    fun p hp => (mem_primeUniverse.mp (hsub hp)).2
  rcases prime_subset_prod_props hT_pr with ⟨hpos, _, _, htot⟩
  rw [Finset.prod_div_distrib, htot]
  congr 1
  · rw [← exp_neg_log_div_mul_eq_cpow hpos hlogR w]
    have hEach : ∀ p ∈ T,
        (p : ℂ) ^ (-w / (logR : ℂ)) =
          Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * w) :=
      fun p hp => (exp_neg_log_div_mul_eq_cpow (hT_pr p hp).1.pos hlogR w).symm
    rw [Finset.prod_congr rfl hEach, ← Complex.exp_sum]
    congr 1
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hT_pr p hp).1.ne_zero),
      Finset.sum_div]
    push_cast
    rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
  · rw [Nat.cast_prod]

/-- Telescoping bound `∑_{j = J}^{J + K} (j + 2) exp(-j) ≤ 2 (J + 4) exp(-J)`. -/
private lemma sum_linear_mul_exp_neg_le (J K : ℕ) :
    (∑ j ∈ Finset.Icc J (J + K), ((j : ℝ) + 2) * Real.exp (-(j : ℝ))) ≤
      2 * ((J : ℝ) + 4) * Real.exp (-(J : ℝ)) := by
  have hexp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-1 : ℝ))
    have hc : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by rw [← Real.exp_add]; simp
    rw [hc] at hmul
    linarith
  let g : ℕ → ℝ := fun j => 2 * ((j : ℝ) + 4) * Real.exp (-(j : ℝ))
  have hstep : ∀ j : ℕ, ((j : ℝ) + 2) * Real.exp (-(j : ℝ)) ≤ g j - g (j + 1) := by
    intro j
    dsimp [g]
    have hsplit : Real.exp (-(((j + 1 : ℕ) : ℝ))) = Real.exp (-(j : ℝ)) * Real.exp (-1 : ℝ) := by
      push_cast; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    push_cast
    have hexp_pos : 0 < Real.exp (-(j : ℝ)) := Real.exp_pos _
    have hj_half : ((j : ℝ) + 5) * Real.exp (-1 : ℝ) ≤ ((j : ℝ) + 5) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hlin : (j : ℝ) + 2 ≤ 2 * ((j : ℝ) + 4) - 2 * (((j : ℝ) + 5) * Real.exp (-1 : ℝ)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlin hexp_pos.le
    linarith
  have htel : ∀ M : ℕ, (∑ i ∈ Finset.range (M + 1), (g (J + i) - g (J + i + 1))) =
      g J - g (J + M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have : J + (M + 1) = J + M + 1 := by omega
      rw [this]; ring
  rw [sum_Icc_eq_sum_range J (J + K) (by omega), show J + K - J + 1 = K + 1 by omega]
  have hle := Finset.sum_le_sum (s := Finset.range (K + 1)) (fun i _ => hstep (J + i))
  have hg_nn : 0 ≤ g (J + K + 1) := by dsimp [g]; positivity
  linarith [hle, htel K, hg_nn]

/-- Tail bound on `smoothSqFreeSet W N` above `R^J`. -/
lemma sum_smoothSqFreeSet_tail_le {W ω_max : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max)
    {logR : ℝ} (hlogR : 1 ≤ logR) (N J : ℕ)
    (huW : totientLogErrConst ω_max 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    (∑ m ∈ (smoothSqFreeSet W N).filter (fun (m : ℕ) => J ≤ ⌊Real.log (m : ℝ) / logR⌋₊),
      Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ)) ≤
      2 * ((J : ℝ) + 4) * Real.exp (-(J : ℝ)) * u_W := by
  classical
  intro u_W
  have hlogR_pos : 0 < logR := lt_of_lt_of_le zero_lt_one hlogR
  let S_tail : Finset ℕ :=
    (smoothSqFreeSet W N).filter (fun (m : ℕ) => J ≤ ⌊Real.log (m : ℝ) / logR⌋₊)
  let K : ℕ := S_tail.sup (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊)
  have hpart :
      (∑ m ∈ S_tail, Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ)) =
        ∑ j ∈ Finset.Icc J (J + K),
          ∑ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
            Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun m hm => ?_) _
    rcases Finset.mem_filter.mp hm with ⟨_, hJ_le⟩
    have hle_K : ⌊Real.log (m : ℝ) / logR⌋₊ ≤ K :=
      Finset.le_sup (f := fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊) hm
    exact Finset.mem_Icc.mpr ⟨hJ_le, by omega⟩
  rw [hpart]
  have hshell : ∀ j ∈ Finset.Icc J (J + K),
      (∑ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
        Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ)) ≤
        (((j : ℝ) + 2) * Real.exp (-(j : ℝ))) * u_W := by
    intro j _
    let Z_j : ℝ := Real.exp (((j + 1 : ℕ) : ℝ) * logR)
    have hZj_ge1 : 1 ≤ Z_j := Real.one_le_exp (by positivity)
    have hsub_shell :
        S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j) ⊆
          sqFreeCoprimeIcc W ⌊Z_j⌋₊ := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hfl⟩
      rcases Finset.mem_filter.mp hmS with ⟨hm_sm, _⟩
      rcases mem_smoothSqFreeSet_props hm_sm with ⟨hm1, hsf, hcop⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, ?_⟩, hsf, hcop⟩
      have hlt : Real.log (m : ℝ) / logR < ((j : ℝ) + 1) := by
        rw [← hfl]; exact Nat.lt_floor_add_one _
      have hlog_le : Real.log (m : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * logR) := by
        have h1 := (div_lt_iff₀ hlogR_pos).mp hlt
        push_cast; linarith
      have hm_le : (m : ℝ) ≤ Z_j := by
        have h1 := Real.exp_le_exp.mpr hlog_le
        rwa [Real.exp_log (by exact_mod_cast hm1)] at h1
      exact Nat.le_floor hm_le
    have hterm_le : ∀ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
        Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ) ≤
          Real.exp (-(j : ℝ)) * ((1 : ℝ) / (m.totient : ℝ)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hfl⟩
      rcases Finset.mem_filter.mp hmS with ⟨hm_sm, _⟩
      rcases mem_smoothSqFreeSet_props hm_sm with ⟨hm1, _, _⟩
      have hdiv_nn : 0 ≤ Real.log (m : ℝ) / logR :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hm1)) hlogR_pos.le
      have hj_le : (j : ℝ) ≤ Real.log (m : ℝ) / logR := by
        rw [← hfl]; exact Nat.floor_le hdiv_nn
      have hexp_le : Real.exp (-(Real.log (m : ℝ) / logR)) ≤ Real.exp (-(j : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hexp_le (Nat.cast_nonneg _)
    calc (∑ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
            Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ))
        ≤ ∑ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
            Real.exp (-(j : ℝ)) * ((1 : ℝ) / (m.totient : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = Real.exp (-(j : ℝ)) *
            ∑ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
              (1 : ℝ) / (m.totient : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (-(j : ℝ)) *
            ∑ m ∈ sqFreeCoprimeIcc W ⌊Z_j⌋₊, (1 : ℝ) / (m.totient : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_shell
              (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
            (Real.exp_nonneg _)
      _ ≤ Real.exp (-(j : ℝ)) * (((j : ℝ) + 2) * u_W) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have hap := (le_abs_self _).trans (sum_totient_inv_log_pow_approx hW1 hω 0 hZj_ge1)
          have hconv :
              (∑ r ∈ (Finset.Icc 1 ⌊Z_j⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
                (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) =
              ∑ m ∈ sqFreeCoprimeIcc W ⌊Z_j⌋₊, (1 : ℝ) / (m.totient : ℝ) := by
            unfold sqFreeCoprimeIcc
            exact Finset.sum_congr rfl (fun _ _ => by simp)
          rw [hconv] at hap
          simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
          have hlogZ : Real.log Z_j = ((j + 1 : ℕ) : ℝ) * logR := Real.log_exp _
          rw [hlogZ] at hap
          push_cast at hap
          dsimp [u_W]
          linarith [hap, huW]
      _ = (((j : ℝ) + 2) * Real.exp (-(j : ℝ))) * u_W := by ring
  have huW_nn : 0 ≤ u_W :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlogR_pos.le
  calc (∑ j ∈ Finset.Icc J (J + K),
          ∑ m ∈ S_tail.filter (fun (m : ℕ) => ⌊Real.log (m : ℝ) / logR⌋₊ = j),
            Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ))
      ≤ ∑ j ∈ Finset.Icc J (J + K), (((j : ℝ) + 2) * Real.exp (-(j : ℝ))) * u_W :=
        Finset.sum_le_sum hshell
    _ = (∑ j ∈ Finset.Icc J (J + K), ((j : ℝ) + 2) * Real.exp (-(j : ℝ))) * u_W := by
        rw [← Finset.sum_mul]
    _ ≤ (2 * ((J : ℝ) + 4) * Real.exp (-(J : ℝ))) * u_W :=
        mul_le_mul_of_nonneg_right (sum_linear_mul_exp_neg_le J K) huW_nn

/-- Uniform `8 u_W` upper bound on `‖totientEulerProd W N logR w‖` for all `Re(w) ≥ 1`,
valid uniformly across all `N` and all `W` with `W.primeFactors.card ≤ ω_max`. -/
theorem norm_totientEulerProd_le {W ω_max : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max)
    {logR : ℝ} (hlogR : 1 ≤ logR) (N : ℕ)
    (huW : totientLogErrConst ω_max 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    {w : ℂ} (hw : 1 ≤ w.re) :
    ‖totientEulerProd W N logR w‖ ≤ 8 * (((W.totient : ℝ) / (W : ℝ)) * logR) := by
  have hlogR_pos : 0 < logR := lt_of_lt_of_le zero_lt_one hlogR
  rw [totientEulerProd_eq_sum_smoothSqFreeSet W N hlogR_pos w]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ smoothSqFreeSet W N,
      ‖((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))‖ ≤
        Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ) := by
    intro m hm
    rcases mem_smoothSqFreeSet_props hm with ⟨hm1, _, _⟩
    rw [norm_div, norm_cpow_neg_div_logR hm1 hlogR_pos w, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hle_div : 1 / logR ≤ w.re / logR := div_le_div_of_nonneg_right hw hlogR_pos.le
    have := mul_le_mul_of_nonneg_right hle_div hlog_nn
    linarith [show (1 / logR) * Real.log (m : ℝ) = Real.log (m : ℝ) / logR by ring]
  have htail0 := sum_smoothSqFreeSet_tail_le hW1 hω hlogR N 0 huW
  have hfilter0 :
      (smoothSqFreeSet W N).filter (fun (m : ℕ) => 0 ≤ ⌊Real.log (m : ℝ) / logR⌋₊) =
        smoothSqFreeSet W N :=
    Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)
  rw [hfilter0] at htail0
  calc (∑ m ∈ smoothSqFreeSet W N,
          ‖((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))‖)
      ≤ ∑ m ∈ smoothSqFreeSet W N,
          Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ 2 * (((0 : ℕ) : ℝ) + 4) * Real.exp (-((0 : ℕ) : ℝ)) * (((W.totient : ℝ) / (W : ℝ)) * logR) := htail0
    _ = 8 * (((W.totient : ℝ) / (W : ℝ)) * logR) := by push_cast; norm_num

private lemma sum_inv_sq_Icc_two_le (M : ℕ) (hM : 2 ≤ M) :
    (∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (((m - 1 : ℕ) : ℝ)) ^ 2) ≤ 2 := by
  rw [sum_Icc_eq_sum_range 2 M hM]
  have htel : ∀ K : ℕ,
      (∑ i ∈ Finset.range (K + 1), (1 : ℝ) / (((2 + i - 1 : ℕ) : ℝ)) ^ 2) ≤
        2 - 1 / (((K + 1 : ℕ) : ℝ)) := by
    intro K
    induction K with
    | zero => norm_num
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hidx : 2 + (K + 1) - 1 = K + 2 := by omega
      rw [hidx]
      have hp1 : (0 : ℝ) < (((K + 1 : ℕ) : ℝ)) := by positivity
      have hp2 : (0 : ℝ) < (((K + 2 : ℕ) : ℝ)) := by positivity
      have h1 : (1 : ℝ) / (((K + 2 : ℕ) : ℝ)) ^ 2 ≤
          1 / (((K + 1 : ℕ) : ℝ)) - 1 / (((K + 2 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (sq_pos_of_pos hp2) (mul_pos hp1 hp2)]
        push_cast; nlinarith
      have h2 : (((K + 1 + 1 : ℕ) : ℝ)) = (((K + 2 : ℕ) : ℝ)) := by push_cast; ring
      rw [h2]; linarith
  have hlen : M - 2 + 1 = (M - 2) + 1 := rfl
  have hnn : 0 ≤ (1 : ℝ) / (((M - 2 + 1 : ℕ) : ℝ)) := by positivity
  linarith [htel (M - 2), hnn]

private lemma sum_delta_log_cpow_approx {logR : ℝ} (hlogR_pos : 0 < logR)
    {M : ℕ} (hM_ge2 : 2 ≤ M) {w : ℂ} (hw : 1 ≤ w.re) (hw_norm : ‖w‖ ≤ logR) :
    ‖(∑ m ∈ Finset.Icc 2 M,
        (((Real.log (m : ℝ) - Real.log (((m - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((m : ℂ) ^ (-w / (logR : ℂ))))) -
      ((logR : ℂ) / w) * (1 - ((M : ℂ) ^ (-w / (logR : ℂ))))‖ ≤
      2 * (‖w‖ / logR) := by
  have hw_ge1 : 1 ≤ ‖w‖ := le_trans hw ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw_ge1
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hlogR_ne : (logR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogR_pos.ne'
  let f : ℕ → ℂ := fun m => (m : ℂ) ^ (-w / (logR : ℂ))
  let δ_log : ℕ → ℝ := fun m => Real.log (m : ℝ) - Real.log (((m - 1 : ℕ) : ℝ))
  have hδ_bounds : ∀ m : ℕ, 2 ≤ m →
      0 ≤ δ_log m ∧ δ_log m ≤ 1 / (((m - 1 : ℕ) : ℝ)) := by
    intro m hm2
    have hm1_pos : (0 : ℝ) < (((m - 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 0 < m - 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine ⟨sub_nonneg.mpr (Real.log_le_log hm1_pos (by exact_mod_cast (by omega : m - 1 ≤ m))), ?_⟩
    dsimp [δ_log]
    rw [← Real.log_div hm_pos.ne' hm1_pos.ne']
    have hquot : (m : ℝ) / (((m - 1 : ℕ) : ℝ)) = 1 + 1 / (((m - 1 : ℕ) : ℝ)) := by
      have hcast : (m : ℝ) = (((m - 1 : ℕ) : ℝ)) + 1 := by
        have hm_eq : (((m - 1) + 1 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
        push_cast at hm_eq
        exact hm_eq.symm
      rw [hcast, add_div, div_self hm1_pos.ne']
    rw [hquot]
    have hexp := Real.add_one_le_exp (1 / (((m - 1 : ℕ) : ℝ)))
    have hlog := Real.log_le_log (by positivity)
      (by linarith : 1 + 1 / (((m - 1 : ℕ) : ℝ)) ≤ Real.exp (1 / (((m - 1 : ℕ) : ℝ))))
    rwa [Real.log_exp] at hlog
  have hmain_step : ∀ m ∈ Finset.Icc 2 M,
      ‖(f (m - 1) - f m) - (w / (logR : ℂ)) * (((δ_log m : ℝ) : ℂ) * f m)‖ ≤
        (‖w‖ / logR) ^ 2 * (1 / (((m - 1 : ℕ) : ℝ)) ^ 2) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    rcases hδ_bounds m hm2 with ⟨hδ0, hδ_le⟩
    let x_c : ℂ := -(((Real.log (m : ℝ) / logR : ℝ) : ℂ)) * w
    let z_c : ℂ := (w / (logR : ℂ)) * ((δ_log m : ℝ) : ℂ)
    have hfx : Complex.exp x_c = f m :=
      exp_neg_log_div_mul_eq_cpow (by omega) hlogR_pos w
    have hfxz : Complex.exp (x_c + z_c) = f (m - 1) := by
      dsimp only [f]
      rw [← exp_neg_log_div_mul_eq_cpow (by omega : 1 ≤ m - 1) hlogR_pos w]
      congr 1
      dsimp [x_c, z_c, δ_log]
      push_cast; field_simp [hlogR_ne]; ring
    have hz_norm : ‖z_c‖ = (‖w‖ / logR) * δ_log m := by
      dsimp [z_c]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlogR_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hδ0]
    have hz_le1 : ‖z_c‖ ≤ 1 := by
      rw [hz_norm]
      have hw_div_le1 : ‖w‖ / logR ≤ 1 := (div_le_one hlogR_pos).mpr hw_norm
      have hm1_ge1 : (1 : ℝ) ≤ (((m - 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      have hδ_le1 : δ_log m ≤ 1 := hδ_le.trans ((div_le_one (by positivity)).mpr hm1_ge1)
      calc (‖w‖ / logR) * δ_log m ≤ 1 * 1 :=
            mul_le_mul hw_div_le1 hδ_le1 hδ0 zero_le_one
        _ = 1 := one_mul 1
    have hsq := Complex.exp_bound_sq x_c z_c hz_le1
    rw [hfxz, hfx, smul_eq_mul] at hsq
    have hrew : f (m - 1) - f m - z_c * f m =
        (f (m - 1) - f m) - (w / (logR : ℂ)) * (((δ_log m : ℝ) : ℂ) * f m) := by
      dsimp [z_c]; ring
    rw [hrew] at hsq
    refine hsq.trans ?_
    have hfm_le1 : ‖f m‖ ≤ 1 :=
      norm_cpow_neg_div_logR_le_one (by omega) hlogR_pos (by linarith)
    calc ‖f m‖ * ‖z_c‖ ^ 2 ≤ 1 * ‖z_c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfm_le1 (sq_nonneg _)
      _ = (‖w‖ / logR) ^ 2 * (δ_log m) ^ 2 := by rw [one_mul, hz_norm, mul_pow]
      _ ≤ (‖w‖ / logR) ^ 2 * (1 / (((m - 1 : ℕ) : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have := pow_le_pow_left₀ hδ0 hδ_le 2
          simpa [one_pow, div_pow] using this
  have htel_f : (∑ m ∈ Finset.Icc 2 M, (f (m - 1) - f m)) = 1 - f M := by
    rw [sum_Icc_eq_sum_range 2 M hM_ge2]
    have hsub : ∀ K : ℕ,
        (∑ i ∈ Finset.range (K + 1), (f (2 + i - 1) - f (2 + i))) = f 1 - f (K + 2) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, show 2 + (K + 1) - 1 = K + 2 by omega,
          show 2 + (K + 1) = K + 3 by omega]
        ring
    have hlen : M - 2 + 1 = (M - 2) + 1 := rfl
    rw [hlen, hsub (M - 2), show M - 2 + 2 = M by omega]
    have hf1 : f 1 = 1 := by dsimp [f]; simp
    rw [hf1]
  change ‖(∑ m ∈ Finset.Icc 2 M, ((δ_log m : ℝ) : ℂ) * f m) -
      ((logR : ℂ) / w) * (1 - f M)‖ ≤ 2 * (‖w‖ / logR)
  have hmul_w :
      (∑ m ∈ Finset.Icc 2 M, ((δ_log m : ℝ) : ℂ) * f m) -
          ((logR : ℂ) / w) * (1 - f M) =
        -((logR : ℂ) / w) *
          ∑ m ∈ Finset.Icc 2 M,
            ((f (m - 1) - f m) - (w / (logR : ℂ)) * (((δ_log m : ℝ) : ℂ) * f m)) := by
    rw [Finset.sum_sub_distrib, htel_f, ← Finset.mul_sum]
    field_simp [hw_ne, hlogR_ne]
    ring
  rw [hmul_w, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hlogR_pos.le]
  have hsum_err :
      ‖∑ m ∈ Finset.Icc 2 M,
          ((f (m - 1) - f m) - (w / (logR : ℂ)) * (((δ_log m : ℝ) : ℂ) * f m))‖ ≤
        2 * (‖w‖ / logR) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ m ∈ Finset.Icc 2 M,
            ‖(f (m - 1) - f m) - (w / (logR : ℂ)) * (((δ_log m : ℝ) : ℂ) * f m)‖)
        ≤ ∑ m ∈ Finset.Icc 2 M, (‖w‖ / logR) ^ 2 * (1 / (((m - 1 : ℕ) : ℝ)) ^ 2) :=
          Finset.sum_le_sum hmain_step
      _ = (‖w‖ / logR) ^ 2 * ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (((m - 1 : ℕ) : ℝ)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (‖w‖ / logR) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_two_le M hM_ge2) (sq_nonneg _)
      _ = 2 * (‖w‖ / logR) ^ 2 := by ring
  calc (logR / ‖w‖) *
        ‖∑ m ∈ Finset.Icc 2 M,
            ((f (m - 1) - f m) - (w / (logR : ℂ)) * (((δ_log m : ℝ) : ℂ) * f m))‖
      ≤ (logR / ‖w‖) * (2 * (‖w‖ / logR) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_err (by positivity)
    _ = 2 * (‖w‖ / logR) := by field_simp [hw_pos.ne', hlogR_pos.ne']

private lemma sum_err_diff_cpow_le {logR C_E : ℝ} (hlogR_pos : 0 < logR) (hCE_nn : 0 ≤ C_E)
    {M J : ℕ} (hM_ge2 : 2 ≤ M) (hM_le : (M : ℝ) ≤ Real.exp ((J : ℝ) * logR))
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE_le : ∀ k : ℕ, |E k| ≤ C_E)
    {w : ℂ} (hw : 1 ≤ w.re) (hw_norm : ‖w‖ ≤ logR) :
    ‖∑ m ∈ Finset.Icc 1 M,
        (((E m - E (m - 1) : ℝ) : ℂ) * ((m : ℂ) ^ (-w / (logR : ℂ))))‖ ≤
      C_E * (1 + 2 * (J : ℝ) * ‖w‖) := by
  have hlogR_ne : (logR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogR_pos.ne'
  let f : ℕ → ℂ := fun m => (m : ℂ) ^ (-w / (logR : ℂ))
  have hf_norm_le1 : ∀ m : ℕ, 1 ≤ m → ‖f m‖ ≤ 1 :=
    fun m hm => norm_cpow_neg_div_logR_le_one hm hlogR_pos (by linarith)
  -- Summation by parts on `Icc 1 M`
  have hab :
      (∑ m ∈ Finset.Icc 1 M, (((E m - E (m - 1) : ℝ) : ℂ) * f m)) =
        ((E M : ℝ) : ℂ) * f M +
          ∑ m ∈ Finset.Icc 1 (M - 1), ((E m : ℝ) : ℂ) * (f m - f (m + 1)) := by
    have hbp : ∀ K : ℕ, 2 ≤ K →
        (∑ m ∈ Finset.Icc 1 K, (((E m - E (m - 1) : ℝ) : ℂ) * f m)) =
          ((E K : ℝ) : ℂ) * f K +
            ∑ m ∈ Finset.Icc 1 (K - 1), ((E m : ℝ) : ℂ) * (f m - f (m + 1)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have hIcc12 : Finset.Icc 1 2 = insert 1 {2} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        have hIcc11 : Finset.Icc 1 (2 - 1) = {1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hIcc12, hIcc11, Finset.sum_insert (by simp), Finset.sum_singleton,
          Finset.sum_singleton, show (1 - 1 : ℕ) = 0 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
          hE0]
        push_cast; ring
      | succ K hK2 ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih,
          show K + 1 - 1 = K by omega,
          show K = (K - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm]
        conv_rhs => rw [Finset.sum_Icc_succ_top (by omega)]
        rw [show (K - 1) + 1 = K from Nat.sub_add_cancel (by omega)]
        push_cast; ring
    exact hbp M hM_ge2
  change ‖∑ m ∈ Finset.Icc 1 M, (((E m - E (m - 1) : ℝ) : ℂ) * f m)‖ ≤
    C_E * (1 + 2 * (J : ℝ) * ‖w‖)
  rw [hab]
  let δ_log : ℕ → ℝ := fun m => Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ)
  have hdiff_f : ∀ m ∈ Finset.Icc 1 (M - 1),
      ‖f m - f (m + 1)‖ ≤ 2 * (‖w‖ / logR) * δ_log m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm1_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ)) := by positivity
    have hδ0 : 0 ≤ δ_log m :=
      sub_nonneg.mpr (Real.log_le_log hm_pos (by exact_mod_cast (Nat.le_succ m)))
    have hδ_le1 : δ_log m ≤ 1 := by
      dsimp [δ_log]
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have hquot : (((m + 1 : ℕ) : ℝ)) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
        push_cast; rw [add_div, div_self hm_pos.ne']
      rw [hquot]
      have h1m_le1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm1)
      have hexp := Real.add_one_le_exp (1 / (m : ℝ))
      have hlog := Real.log_le_log (by positivity)
        (by linarith : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)))
      rw [Real.log_exp] at hlog
      linarith
    let x_c : ℂ := -(((Real.log (((m + 1 : ℕ) : ℝ)) / logR : ℝ) : ℂ)) * w
    let z_c : ℂ := (w / (logR : ℂ)) * ((δ_log m : ℝ) : ℂ)
    have hfx : Complex.exp x_c = f (m + 1) :=
      exp_neg_log_div_mul_eq_cpow (by omega) hlogR_pos w
    have hfxz : Complex.exp (x_c + z_c) = f m := by
      dsimp only [f]
      rw [← exp_neg_log_div_mul_eq_cpow hm1 hlogR_pos w]
      congr 1
      dsimp [x_c, z_c, δ_log]
      push_cast; field_simp [hlogR_ne]; ring
    have hz_norm : ‖z_c‖ = (‖w‖ / logR) * δ_log m := by
      dsimp [z_c]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlogR_pos.le,
        Complex.norm_real, Real.norm_of_nonneg hδ0]
    have hz_le1 : ‖z_c‖ ≤ 1 := by
      rw [hz_norm]
      have hw_div_le1 : ‖w‖ / logR ≤ 1 := (div_le_one hlogR_pos).mpr hw_norm
      calc (‖w‖ / logR) * δ_log m ≤ 1 * 1 :=
            mul_le_mul hw_div_le1 hδ_le1 hδ0 zero_le_one
        _ = 1 := one_mul 1
    have hsq := Complex.exp_bound_sq x_c z_c hz_le1
    rw [hfxz, hfx, smul_eq_mul] at hsq
    have htri : ‖f m - f (m + 1)‖ ≤
        ‖f m - f (m + 1) - z_c * f (m + 1)‖ + ‖z_c * f (m + 1)‖ := by
      have : f m - f (m + 1) = (f m - f (m + 1) - z_c * f (m + 1)) + z_c * f (m + 1) := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hfm1_le1 : ‖f (m + 1)‖ ≤ 1 := hf_norm_le1 (m + 1) (by omega)
    calc ‖f m - f (m + 1)‖
        ≤ ‖f (m + 1)‖ * ‖z_c‖ ^ 2 + ‖z_c‖ * ‖f (m + 1)‖ := by
          rw [← norm_mul z_c (f (m + 1))]
          exact htri.trans (add_le_add hsq le_rfl)
      _ ≤ 1 * (‖z_c‖ * 1) + ‖z_c‖ * 1 := by
          refine add_le_add
            (mul_le_mul hfm1_le1 (by rw [sq]; exact mul_le_mul_of_nonneg_left hz_le1 (norm_nonneg _))
              (sq_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hfm1_le1 (norm_nonneg _))
      _ = 2 * (‖w‖ / logR) * δ_log m := by rw [hz_norm]; ring
  have htel_δ : (∑ m ∈ Finset.Icc 1 (M - 1), δ_log m) ≤ (J : ℝ) * logR := by
    rw [sum_Icc_eq_sum_range 1 (M - 1) (by omega), show M - 1 - 1 + 1 = (M - 2) + 1 by omega]
    have hsub : ∀ K : ℕ,
        (∑ i ∈ Finset.range (K + 1), δ_log (1 + i)) = Real.log (((K + 2 : ℕ) : ℝ)) := by
      intro K
      induction K with
      | zero => dsimp [δ_log]; norm_num [Real.log_one]
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [δ_log]
        rw [show 1 + (K + 1) + 1 = K + 3 by omega, show 1 + (K + 1) = K + 2 by omega,
          show K + 1 + 2 = K + 3 by omega]
        ring
    rw [hsub (M - 2), show M - 2 + 2 = M by omega]
    have hlogM := Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le
    rwa [Real.log_exp] at hlogM
  calc ‖((E M : ℝ) : ℂ) * f M +
          ∑ m ∈ Finset.Icc 1 (M - 1), ((E m : ℝ) : ℂ) * (f m - f (m + 1))‖
      ≤ ‖((E M : ℝ) : ℂ) * f M‖ +
          ‖∑ m ∈ Finset.Icc 1 (M - 1), ((E m : ℝ) : ℂ) * (f m - f (m + 1))‖ :=
        norm_add_le _ _
    _ ≤ C_E * 1 +
          ∑ m ∈ Finset.Icc 1 (M - 1), C_E * (2 * (‖w‖ / logR) * δ_log m) := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_)))
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hE_le M) (hf_norm_le1 M (by omega)) (norm_nonneg _) hCE_nn
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hE_le m) (hdiff_f m hm) (norm_nonneg _) hCE_nn
    _ = C_E + C_E * (2 * (‖w‖ / logR)) * ∑ m ∈ Finset.Icc 1 (M - 1), δ_log m := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ C_E + C_E * (2 * (‖w‖ / logR)) * ((J : ℝ) * logR) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htel_δ (by positivity))
    _ = C_E * (1 + 2 * (J : ℝ) * ‖w‖) := by field_simp [hlogR_pos.ne']

private lemma totient_div_uW_alg {cW logR uW : ℝ} (huW : uW = cW * logR)
    (hcW : cW ≠ 0) (hlogR : logR ≠ 0) {w Sm Se St fM : ℂ} (hw : w ≠ 0) :
    (((cW : ℂ) * Sm + Se + St) / (uW : ℂ)) - 1 / w =
      (((cW : ℂ) * (Sm - ((logR : ℂ) / w) * (1 - fM))) / (uW : ℂ) +
        (-(fM / w))) + (Se / (uW : ℂ) + St / (uW : ℂ)) := by
  subst huW
  have hcW_c : (cW : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcW
  have hlogR_c : (logR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogR
  push_cast
  field_simp [hcW_c, hlogR_c, hw]
  ring

/-- **Quantitative Uniform Asymptotic `Z_𝒫(w) / u_W ≈ 1 / w`**:
Proved by finite discrete summation by parts (`Complex.exp_bound_sq`) against
`sum_totient_inv_log_pow_approx` (`e = 0`) below `R^J` plus `sum_smoothSqFreeSet_tail_le` above
`R^J`, uniformly across all wheel moduli `W` with `W.primeFactors.card ≤ ω_max` (zero `ζ(s)`). -/
theorem totientEulerProd_div_uW_approx {W ω_max : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max)
    {logR : ℝ} (hlogR : 2 ≤ logR) {N J : ℕ} (hJ1 : 1 ≤ J)
    (hNJ : Real.exp ((J : ℝ) * logR) ≤ (N : ℝ))
    (huW : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    {w : ℂ} (hw : 1 ≤ w.re) (hw_norm : ‖w‖ ≤ logR) :
    let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
    ‖totientEulerProd W N logR w / (u_W : ℂ) - 1 / w‖ ≤
      (2 * (J : ℝ) + 10) * Real.exp (-(J : ℝ)) +
        ((4 + 4 * (J : ℝ) * ‖w‖) * (totientLogErrConst ω_max 0 + 2)) / u_W := by
  classical
  intro u_W
  have hlogR1 : 1 ≤ logR := by linarith
  have hlogR_pos : 0 < logR := by linarith
  have hCtot_nn : 0 ≤ totientLogErrConst ω_max 0 := by
    have h0 := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := 1) le_rfl
    simp only [Real.log_one, zero_pow (by omega : 0 + 1 ≠ 0), zero_div, mul_zero, sub_zero,
      add_zero, pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have huW_ge1 : 1 ≤ u_W := by dsimp [u_W]; linarith
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have hw_ge1 : 1 ≤ ‖w‖ := le_trans hw ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, zero_re] at hw; linarith
  let Z_J : ℝ := Real.exp ((J : ℝ) * logR)
  have hJ_cast : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hZJ_ge2 : 2 ≤ Z_J := by
    have h2 : (2 : ℝ) ≤ (J : ℝ) * logR := by nlinarith
    have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact le_trans hexp2 (Real.exp_le_exp.mpr h2)
  let M : ℕ := ⌊Z_J⌋₊
  have hM_ge2 : 2 ≤ M := Nat.le_floor hZJ_ge2
  have hMN : M ≤ N := Nat.floor_le_of_le hNJ
  have hM_le_ZJ : (M : ℝ) ≤ Z_J := Nat.floor_le (by positivity)
  have hZJ_lt_M1 : Z_J < (M : ℝ) + 1 := Nat.lt_floor_add_one Z_J
  rw [totientEulerProd_eq_sum_smoothSqFreeSet W N hlogR_pos w]
  have hsplit_set :
      (∑ m ∈ smoothSqFreeSet W N, ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))) =
        (∑ m ∈ sqFreeCoprimeIcc W M, ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))) +
        (∑ m ∈ (smoothSqFreeSet W N).filter (fun (m : ℕ) => ¬ (m ≤ M)),
          ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))) := by
    have hfeq : (smoothSqFreeSet W N).filter (fun (m : ℕ) => m ≤ M) = sqFreeCoprimeIcc W M := by
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm_sm, hmM⟩
        rcases mem_smoothSqFreeSet_props hm_sm with ⟨hm1, hsf, hcop⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmM⟩, hsf, hcop⟩
      · intro hm
        exact ⟨sqFreeCoprimeIcc_subset_smoothSqFreeSet hMN hm,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
    rw [← hfeq, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit_set]
  let tailSum : ℂ :=
    ∑ m ∈ (smoothSqFreeSet W N).filter (fun (m : ℕ) => ¬ (m ≤ M)),
      ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))
  have htail_norm : ‖tailSum‖ ≤ 2 * ((J : ℝ) + 4) * Real.exp (-(J : ℝ)) * u_W := by
    dsimp [tailSum]
    refine (norm_sum_le _ _).trans ?_
    have hsub_t :
        (smoothSqFreeSet W N).filter (fun (m : ℕ) => ¬ (m ≤ M)) ⊆
          (smoothSqFreeSet W N).filter (fun (m : ℕ) => J ≤ ⌊Real.log (m : ℝ) / logR⌋₊) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_sm, hnot⟩
      refine Finset.mem_filter.mpr ⟨hm_sm, ?_⟩
      have hgt : Z_J < (m : ℝ) := by
        have hM1 : M + 1 ≤ m := by omega
        have hcast : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hM1
        linarith
      have hlog_gt : (J : ℝ) * logR < Real.log (m : ℝ) := by
        have h1 := Real.log_lt_log (by positivity) hgt
        rwa [Real.log_exp] at h1
      exact Nat.le_floor ((le_div_iff₀ hlogR_pos).mpr hlog_gt.le)
    calc (∑ m ∈ (smoothSqFreeSet W N).filter (fun (m : ℕ) => ¬ (m ≤ M)),
            ‖((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))‖)
        ≤ ∑ m ∈ (smoothSqFreeSet W N).filter (fun (m : ℕ) => ¬ (m ≤ M)),
            Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          rcases mem_smoothSqFreeSet_props (Finset.mem_filter.mp hm).1 with ⟨hm1, _, _⟩
          rw [norm_div, norm_cpow_neg_div_logR hm1 hlogR_pos w, Complex.norm_natCast]
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
          have hle_div : 1 / logR ≤ w.re / logR := div_le_div_of_nonneg_right hw hlogR_pos.le
          have := mul_le_mul_of_nonneg_right hle_div hlog_nn
          linarith [show (1 / logR) * Real.log (m : ℝ) = Real.log (m : ℝ) / logR by ring]
      _ ≤ ∑ m ∈ (smoothSqFreeSet W N).filter (fun (m : ℕ) => J ≤ ⌊Real.log (m : ℝ) / logR⌋₊),
            Real.exp (-(Real.log (m : ℝ) / logR)) / (m.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_t
            (fun _ _ _ => div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      _ ≤ 2 * ((J : ℝ) + 4) * Real.exp (-(J : ℝ)) * u_W :=
          sum_smoothSqFreeSet_tail_le hW1 hω hlogR1 N J (by linarith [huW])
  let cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr (by omega)) (by exact_mod_cast hW1)
  have hcW_le1 : cW ≤ 1 := by
    dsimp [cW]
    rw [div_le_one (by exact_mod_cast hW1 : (0 : ℝ) < (W : ℝ))]
    exact_mod_cast Nat.totient_le W
  let a : ℕ → ℝ := fun m =>
    if 1 ≤ m ∧ Squarefree m ∧ Nat.Coprime m W then (1 : ℝ) / (m.totient : ℝ) else 0
  let S_part : ℕ → ℝ := fun k => ∑ r ∈ Finset.Icc 1 k, a r
  let E : ℕ → ℝ := fun k =>
    if k = 0 then 0 else S_part k - cW * Real.log (k : ℝ)
  have hE_le : ∀ k : ℕ, |E k| ≤ totientLogErrConst ω_max 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; dsimp [E]; simpa using hCtot_nn
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      dsimp [E]
      rw [ite_eq_right hk0]
      have hap := sum_totient_inv_log_pow_approx hW1 hω 0 (Z := (k : ℝ)) (by exact_mod_cast hk1)
      rw [Nat.floor_natCast] at hap
      simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
      have hSeq : (∑ r ∈ (Finset.Icc 1 k).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
          (1 : ℝ) / (r.totient : ℝ)) = S_part k := by
        dsimp [S_part, a]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        by_cases hcond : Squarefree r ∧ Nat.Coprime r W
        · rw [ite_eq_left hcond, ite_eq_left ⟨hr1, hcond⟩]
        · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2)]
      rwa [hSeq] at hap
  have ha_diff : ∀ m : ℕ, 1 ≤ m → a m =
      cW * (Real.log (m : ℝ) - (if m = 1 then 0 else Real.log (((m - 1 : ℕ) : ℝ)))) +
        (E m - E (m - 1)) := by
    intro m hm1
    have hS_step : S_part m - S_part (m - 1) = a m := by
      dsimp [S_part]
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv_lhs => rw [hm_eq, Finset.sum_Icc_succ_top (by omega)]
      simp [← hm_eq]
    have hSd : ∀ k : ℕ, S_part k = (if k = 0 then 0 else cW * Real.log (k : ℝ)) + E k := by
      intro k; by_cases hk0 : k = 0
      · subst hk0; simp [S_part, E]
      · dsimp [E]; rw [ite_eq_right hk0, ite_eq_right hk0]; ring
    rw [← hS_step, hSd m, hSd (m - 1)]
    by_cases hm_one : m = 1
    · subst hm_one; simp [Real.log_one]
    · have hm1_ne0 : m - 1 ≠ 0 := by omega
      have hm_ne0 : m ≠ 0 := by omega
      rw [ite_eq_right hm_ne0, ite_eq_right hm1_ne0, ite_eq_right hm_one]
      ring
  have hhead_split :
      (∑ m ∈ sqFreeCoprimeIcc W M, ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))) =
        (cW : ℂ) *
          (∑ m ∈ Finset.Icc 2 M,
            (((Real.log (m : ℝ) - Real.log (((m - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((m : ℂ) ^ (-w / (logR : ℂ))))) +
        (∑ m ∈ Finset.Icc 1 M,
          (((E m - E (m - 1) : ℝ) : ℂ) * ((m : ℂ) ^ (-w / (logR : ℂ))))) := by
    have h1 :
        (∑ m ∈ sqFreeCoprimeIcc W M, ((m : ℂ) ^ (-w / (logR : ℂ))) / (((m.totient : ℕ) : ℂ))) =
          ∑ m ∈ Finset.Icc 1 M, ((a m : ℝ) : ℂ) * ((m : ℂ) ^ (-w / (logR : ℂ))) := by
      unfold sqFreeCoprimeIcc
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      dsimp [a]
      by_cases hcond : Squarefree m ∧ Nat.Coprime m W
      · rw [ite_eq_left hcond, ite_eq_left ⟨hm1, hcond⟩]; push_cast; ring
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2)]; simp
    rw [h1]
    have hcongr : ∀ m ∈ Finset.Icc 1 M,
        ((a m : ℝ) : ℂ) * ((m : ℂ) ^ (-w / (logR : ℂ))) =
          (cW : ℂ) * (((Real.log (m : ℝ) -
              (if m = 1 then 0 else Real.log (((m - 1 : ℕ) : ℝ))) : ℝ) : ℂ) *
                ((m : ℂ) ^ (-w / (logR : ℂ)))) +
            (((E m - E (m - 1) : ℝ) : ℂ) * ((m : ℂ) ^ (-w / (logR : ℂ)))) := by
      intro m hm
      rw [ha_diff m (Finset.mem_Icc.mp hm).1]
      push_cast; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    have hIcc_1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_1, Finset.sum_insert (by simp)]
    have hterm1 : (((Real.log ((1 : ℕ) : ℝ) -
        (if (1 : ℕ) = 1 then 0 else Real.log (((1 - 1 : ℕ) : ℝ))) : ℝ) : ℂ) *
          (((1 : ℕ) : ℂ) ^ (-w / (logR : ℂ)))) = 0 := by
      simp [Real.log_one]
    rw [hterm1, zero_add]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hne1 : m ≠ 1 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [ite_eq_right hne1]
  rw [hhead_split, totient_div_uW_alg (uW := u_W) (cW := cW) (logR := logR)
    (fM := (M : ℂ) ^ (-w / (logR : ℂ))) rfl hcW_pos.ne' hlogR_pos.ne' hw_ne]
  have hmain_ap := sum_delta_log_cpow_approx hlogR_pos hM_ge2 hw hw_norm
  have herr_ap := sum_err_diff_cpow_le hlogR_pos hCtot_nn hM_ge2 hM_le_ZJ
    (by simp [E]) hE_le hw hw_norm
  have hfM_le : ‖(M : ℂ) ^ (-w / (logR : ℂ))‖ ≤ 2 * Real.exp (-(J : ℝ)) := by
    rw [norm_cpow_neg_div_logR (by omega : 1 ≤ M) hlogR_pos w]
    have hM_half : (1 / 2 : ℝ) * Z_J ≤ (M : ℝ) := by linarith [hZJ_lt_M1, hZJ_ge2]
    have hlog_ge : (J : ℝ) * logR - Real.log 2 ≤ Real.log (M : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hM_half
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h1
      linarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have h2 := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at h2
    have hexp_le : Real.exp (-(w.re / logR) * Real.log (M : ℝ)) ≤
        Real.exp (-(J : ℝ) + 1 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv_ge : 1 / logR ≤ w.re / logR := div_le_div_of_nonneg_right hw hlogR_pos.le
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      have h1 : (1 / logR) * Real.log (M : ℝ) ≤ (w.re / logR) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv_ge hlogM_nn
      have h2 : (J : ℝ) - 1 / 2 ≤ (1 / logR) * Real.log (M : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hlogR_pos]
        nlinarith [hlog_ge, hlog2_le, hlogR]
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hm := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
        (Real.exp_nonneg (1 / 2 : ℝ))
      have hc : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hc] at hmul; linarith
    calc Real.exp (-(w.re / logR) * Real.log (M : ℝ))
        ≤ Real.exp (-(J : ℝ) + 1 / 2) := hexp_le
      _ = Real.exp (1 / 2 : ℝ) * Real.exp (-(J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 2 * Real.exp (-(J : ℝ)) := mul_le_mul_of_nonneg_right hexp_half (Real.exp_nonneg _)
  have h1 :
      ‖((cW : ℂ) *
          ((∑ m ∈ Finset.Icc 2 M,
              (((Real.log (m : ℝ) - Real.log (((m - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((m : ℂ) ^ (-w / (logR : ℂ))))) -
            ((logR : ℂ) / w) * (1 - ((M : ℂ) ^ (-w / (logR : ℂ)))))) / (u_W : ℂ)‖ ≤
        (2 * ‖w‖) / u_W := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcW_pos.le,
      Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
    refine div_le_div_of_nonneg_right ?_ huW_pos.le
    calc cW * ‖_‖ ≤ cW * (2 * (‖w‖ / logR)) := mul_le_mul_of_nonneg_left hmain_ap hcW_pos.le
      _ ≤ 1 * (2 * (‖w‖ / 1)) :=
          mul_le_mul hcW_le1
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (norm_nonneg w) zero_lt_one hlogR1) (by norm_num))
            (by positivity) zero_le_one
      _ = 2 * ‖w‖ := by ring
  have h2 : ‖-(((M : ℂ) ^ (-w / (logR : ℂ))) / w)‖ ≤ 2 * Real.exp (-(J : ℝ)) := by
    rw [norm_neg, norm_div]
    calc ‖(M : ℂ) ^ (-w / (logR : ℂ))‖ / ‖w‖
        ≤ ‖(M : ℂ) ^ (-w / (logR : ℂ))‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw_ge1
      _ = ‖(M : ℂ) ^ (-w / (logR : ℂ))‖ := div_one _
      _ ≤ 2 * Real.exp (-(J : ℝ)) := hfM_le
  have h3 :
      ‖(∑ m ∈ Finset.Icc 1 M,
          (((E m - E (m - 1) : ℝ) : ℂ) * ((m : ℂ) ^ (-w / (logR : ℂ))))) / (u_W : ℂ)‖ ≤
        (totientLogErrConst ω_max 0 * (1 + 2 * (J : ℝ) * ‖w‖)) / u_W := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
    exact div_le_div_of_nonneg_right herr_ap huW_pos.le
  have h4 : ‖tailSum / (u_W : ℂ)‖ ≤ 2 * ((J : ℝ) + 4) * Real.exp (-(J : ℝ)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huW_pos.le, div_le_iff₀ huW_pos]
    exact htail_norm
  have htri := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
      ((norm_add_le _ _).trans (add_le_add h3 h4)))
  refine htri.trans ?_
  have hnum_le :
      2 * ‖w‖ + totientLogErrConst ω_max 0 * (1 + 2 * (J : ℝ) * ‖w‖) ≤
        (4 + 4 * (J : ℝ) * ‖w‖) * (totientLogErrConst ω_max 0 + 2) := by
    have hJw : ‖w‖ ≤ (J : ℝ) * ‖w‖ := by nlinarith [hJ_cast, norm_nonneg w]
    nlinarith [hCtot_nn, hJ_cast, norm_nonneg w, hJw]
  have hdiv_comb :
      (2 * ‖w‖) / u_W + (totientLogErrConst ω_max 0 * (1 + 2 * (J : ℝ) * ‖w‖)) / u_W ≤
        ((4 + 4 * (J : ℝ) * ‖w‖) * (totientLogErrConst ω_max 0 + 2)) / u_W := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnum_le huW_pos.le
  linarith [hdiv_comb]


/-! ## Section 3b: Chebyshev Prime-Slice Bounds and Uniform Polynomial 1-Site Frequency Bound -/

/-- Prime-by-prime probe insertion weight at a single site `ins : SiteInsertion`. -/
noncomputable def siteProbePrimeWeight (logR : ℝ) (ins : SiteInsertion) (p : ℕ) (u v : ℂ) : ℂ :=
  match ins with
  | .none => 0
  | .one _ => -((p : ℂ) ^ (-u / (logR : ℂ)))
  | .two _ _ =>
      -((p : ℂ) ^ (-u / (logR : ℂ))) - ((p : ℂ) ^ (-v / (logR : ℂ))) +
        ((p : ℂ) ^ (-u / (logR : ℂ))) * ((p : ℂ) ^ (-v / (logR : ℂ)))

/-- Exact 1-site prime factor `1 + (X Y)/(p - 1) + (1 - X)(1 - Y) W_p / p`. -/
noncomputable def oneSitePrimeFactor (logR : ℝ) (ins : SiteInsertion) (p : ℕ)
    (s t u v : ℂ) : ℂ :=
  let X : ℂ := (p : ℂ) ^ (-s / (logR : ℂ))
  let Y : ℂ := (p : ℂ) ^ (-t / (logR : ℂ))
  1 + (X * Y) / (((p - 1 : ℕ) : ℂ)) +
    ((1 - X) * (1 - Y) * siteProbePrimeWeight logR ins p u v) / (p : ℂ)

/-- Product of `oneSitePrimeFactor` over `primeUniverse W N`. -/
noncomputable def oneSitePrimeProd (W N : ℕ) (logR : ℝ) (ins : SiteInsertion)
    (s t u v : ℂ) : ℂ :=
  ∏ p ∈ primeUniverse W N, oneSitePrimeFactor logR ins p s t u v

lemma oneSitePrimeProd_none_eq (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR) (s t u v : ℂ) :
    oneSitePrimeProd W N logR .none s t u v = totientEulerProd W N logR (s + t) := by
  unfold oneSitePrimeProd totientEulerProd
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
  dsimp [oneSitePrimeFactor, siteProbePrimeWeight]
  rw [mul_zero, zero_div, add_zero]
  congr 2
  rw [← exp_neg_log_div_mul_eq_cpow hp1 hlogR s,
    ← exp_neg_log_div_mul_eq_cpow hp1 hlogR t,
    ← exp_neg_log_div_mul_eq_cpow hp1 hlogR (s + t),
    ← Complex.exp_add]
  congr 1; ring

/-- Dyadic Chebyshev bound `∑_{2^k ≤ p < 2^{k+1}, Prime p} log p ≤ (4 log 2) * 2^k`. -/
lemma sum_prime_log_dyadic_le (k : ℕ) :
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (4 * Real.log 2) * (2 : ℝ) ^ k := by
  have hsub : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime ⊆
      (Finset.Icc 0 ⌊(((2 ^ (k + 1) : ℕ) : ℝ))⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIco, hpr⟩
    rw [Nat.floor_natCast]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.mem_Ico.mp hIco).2.le⟩, hpr⟩
  have hle_theta :
      (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) ≤
        Chebyshev.theta (((2 ^ (k + 1) : ℕ) : ℝ)) := by
    rw [Chebyshev.theta_eq_sum_Icc]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos))
  refine hle_theta.trans ?_
  have hch := Chebyshev.theta_le_log4_mul_x (x := (((2 ^ (k + 1) : ℕ) : ℝ))) (Nat.cast_nonneg _)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast; rfl
  refine hch.trans_eq ?_
  rw [hlog4, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
  ring

lemma sum_prime_log_div_dyadic_le (k : ℕ) :
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ)) ≤ 4 * Real.log 2 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ))
      ≤ ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        rcases Finset.mem_filter.mp hp with ⟨hIco, hpr⟩
        have hge : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hIco).1
        exact div_le_div_of_nonneg_left
          (Real.log_nonneg (by exact_mod_cast hpr.pos)) h2k_pos hge
    _ = (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          (2 : ℝ) ^ k := by rw [← Finset.sum_div]
    _ ≤ ((4 * Real.log 2) * (2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (sum_prime_log_dyadic_le k) h2k_pos.le
    _ = 4 * Real.log 2 := mul_div_cancel_right₀ _ h2k_pos.ne'

lemma sum_prime_inv_dyadic_le {k : ℕ} (hk : 1 ≤ k) :
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      4 / (k : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden_pos : 0 < ((k : ℝ) * Real.log 2) * (2 : ℝ) ^ k := by positivity
  have hper_p : ∀ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (((k : ℝ) * Real.log 2) * (2 : ℝ) ^ k) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIco, hpr⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hge : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hIco).1
    have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h1 := Real.log_le_log h2k_pos hge
      rwa [Real.log_pow] at h1
    rw [div_le_div_iff₀ hp_pos hden_pos, one_mul]
    exact mul_le_mul hlog_ge hge h2k_pos.le (Real.log_nonneg (by exact_mod_cast hpr.pos))
  calc (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (((k : ℝ) * Real.log 2) * (2 : ℝ) ^ k) :=
        Finset.sum_le_sum hper_p
    _ = (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          (((k : ℝ) * Real.log 2) * (2 : ℝ) ^ k) := by rw [← Finset.sum_div]
    _ ≤ ((4 * Real.log 2) * (2 : ℝ) ^ k) / (((k : ℝ) * Real.log 2) * (2 : ℝ) ^ k) :=
        div_le_div_of_nonneg_right (sum_prime_log_dyadic_le k) hden_pos.le
    _ = 4 / (k : ℝ) := by field_simp [hk_pos.ne', hlog2_pos.ne', h2k_pos.ne']

private lemma norm_one_sub_exp_neg_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - Complex.exp (-z)‖ ≤ min 2 (2 * ‖z‖) := by
  have hexp_le1 : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hle2 : ‖1 - Complex.exp (-z)‖ ≤ 2 := by
    calc ‖1 - Complex.exp (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by simpa using hexp_le1
      _ = 2 := by norm_num
  refine le_min hle2 ?_
  by_cases hz1 : ‖z‖ ≤ 1
  · have hsq := Complex.exp_bound_sq 0 (-z) (by simpa using hz1)
    simp only [zero_add, Complex.exp_zero, norm_one, smul_eq_mul, mul_one, norm_neg,
      one_mul] at hsq
    have htri : ‖1 - Complex.exp (-z)‖ ≤ ‖Complex.exp (-z) - 1 - (-z)‖ + ‖z‖ := by
      rw [← norm_neg (1 - Complex.exp (-z))]
      have : -(1 - Complex.exp (-z)) = (Complex.exp (-z) - 1 - (-z)) + (-z) := by ring
      rw [this]
      exact (norm_add_le _ _).trans (by simp)
    have hsq_le : ‖z‖ ^ 2 ≤ ‖z‖ := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left hz1 (norm_nonneg z)).trans_eq (mul_one _)
    linarith
  · push Not at hz1
    linarith

private lemma sum_inv_Icc_le_two_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ)) ≤
      2 * Real.log ((((b + 1 : ℕ) : ℝ)) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb1_pos : (0 : ℝ) < (((b + 1 : ℕ) : ℝ)) := by positivity
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / (k : ℝ) ≤ 2 * (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) := by
    intro k hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1_pos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ)) := by positivity
    have hexp := Real.add_one_le_exp (-(1 / (((k + 1 : ℕ) : ℝ))))
    have hquot : 1 - 1 / (((k + 1 : ℕ) : ℝ)) = (k : ℝ) / (((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    have hle_exp : (k : ℝ) / (((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(1 / (((k + 1 : ℕ) : ℝ)))) := by
      linarith
    have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hle_exp
    rw [Real.log_exp, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have h1 : (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ≤ Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) := by
      linarith
    have h2 : (1 : ℝ) / (k : ℝ) ≤ 2 * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ))) := by
      rw [mul_one_div, div_le_div_iff₀ hk_pos hk1_pos]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      push_cast; linarith
    linarith
  rw [sum_Icc_eq_sum_range a b hab]
  have htel : ∀ K : ℕ,
      (∑ i ∈ Finset.range (K + 1),
        (Real.log (((a + i + 1 : ℕ) : ℝ)) - Real.log (((a + i : ℕ) : ℝ)))) =
        Real.log (((a + K + 1 : ℕ) : ℝ)) - Real.log (a : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show a + (K + 1) = a + K + 1 by omega]
      ring
  calc (∑ i ∈ Finset.range (b - a + 1), (1 : ℝ) / (((a + i : ℕ) : ℝ)))
      ≤ ∑ i ∈ Finset.range (b - a + 1),
          2 * (Real.log (((a + i + 1 : ℕ) : ℝ)) - Real.log (((a + i : ℕ) : ℝ))) :=
        Finset.sum_le_sum (fun i _ => hstep (a + i) (by omega))
    _ = 2 * ∑ i ∈ Finset.range ((b - a) + 1),
          (Real.log (((a + i + 1 : ℕ) : ℝ)) - Real.log (((a + i : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum]
    _ = 2 * (Real.log (((b + 1 : ℕ) : ℝ)) - Real.log (a : ℝ)) := by
        rw [htel (b - a), show a + (b - a) + 1 = b + 1 by omega]
    _ = 2 * Real.log ((((b + 1 : ℕ) : ℝ)) / (a : ℝ)) := by
        rw [Real.log_div hb1_pos.ne' ha_pos.ne']

/-- Three-slice Chebyshev bound on the prime-by-prime probe perturbation exponent,
uniform in `W`, `N`, and `logR ≥ 2`. -/
lemma sum_prime_probe_delta_le (W N : ℕ) {logR : ℝ} (hlogR : 2 ≤ logR) (s : ℂ) :
    (∑ p ∈ primeUniverse W N,
      (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
        min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))) ≤
      1100 + 192 * Real.log (5 * (1 + ‖s‖)) := by
  classical
  have hlogR_pos : 0 < logR := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have h2 := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ Real.exp 1)
    rwa [Real.log_exp] at h2
  let L : ℝ := logR / Real.log 2
  have hL_ge2 : 2 ≤ L := by
    dsimp [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith
  have hL_pos : 0 < L := by linarith
  let K_max : ℕ := Nat.log 2 N + 1
  let term : ℕ → ℝ := fun p =>
    (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
      min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))
  have hterm_nn : ∀ p : ℕ, 0 ≤ term p := fun p => by
    dsimp [term]
    refine mul_nonneg (by positivity) (le_min (by norm_num) ?_)
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg s))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le)
  have hpart :
      (∑ p ∈ primeUniverse W N, term p) =
        ∑ k ∈ Finset.Icc 1 K_max,
          ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k), term p := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    rcases mem_primeUniverse.mp hp with ⟨⟨_, hpN⟩, hpr, _⟩
    exact Finset.mem_Icc.mpr ⟨Nat.log_pos one_lt_two hpr.two_le,
      (Nat.log_mono_right hpN).trans (Nat.le_succ _)⟩
  rw [hpart]
  have hfiber_sub : ∀ k : ℕ,
      (primeUniverse W N).filter (fun p => Nat.log 2 p = k) ⊆
        (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime := by
    intro k p hp
    rcases Finset.mem_filter.mp hp with ⟨hpU, hlog_eq⟩
    rcases mem_primeUniverse.mp hpU with ⟨_, hpr, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hpr⟩
    · rw [← hlog_eq]; exact Nat.pow_log_le_self 2 hpr.ne_zero
    · rw [← hlog_eq]; exact Nat.lt_pow_succ_log_self one_lt_two p
  let K₀ : ℕ := ⌊L / (1 + ‖s‖)⌋₊
  let K₁ : ℕ := ⌊L⌋₊ + 1
  have hK₀_lt_K₁ : K₀ < K₁ := by
    dsimp [K₀, K₁]
    have hle : L / (1 + ‖s‖) ≤ L := div_le_self hL_pos.le (by linarith [norm_nonneg s])
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  let F_k : ℕ → ℝ := fun k =>
    ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k), term p
  have hF_nn : ∀ k : ℕ, 0 ≤ F_k k :=
    fun k => Finset.sum_nonneg (fun p _ => hterm_nn p)
  have hsplit3 :
      (∑ k ∈ Finset.Icc 1 K_max, F_k k) ≤
        (∑ k ∈ Finset.Icc 1 K₀, F_k k) +
          (∑ k ∈ Finset.Icc (K₀ + 1) K₁, F_k k) +
          (∑ k ∈ Finset.Icc (K₁ + 1) (K₁ + K_max), F_k k) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K_max) (fun k => k ≤ K₀) F_k
    have h2 := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 K_max).filter (fun k => ¬ (k ≤ K₀))) (fun k => k ≤ K₁) F_k
    have hs1 : (Finset.Icc 1 K_max).filter (fun k => k ≤ K₀) ⊆ Finset.Icc 1 K₀ := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hI, hle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle⟩
    have hs2 : ((Finset.Icc 1 K_max).filter (fun k => ¬ (k ≤ K₀))).filter (fun k => k ≤ K₁) ⊆
        Finset.Icc (K₀ + 1) K₁ := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hk', hle1⟩
      rcases Finset.mem_filter.mp hk' with ⟨_, hgt0⟩
      exact Finset.mem_Icc.mpr ⟨by omega, hle1⟩
    have hs3 : ((Finset.Icc 1 K_max).filter (fun k => ¬ (k ≤ K₀))).filter (fun k => ¬ (k ≤ K₁)) ⊆
        Finset.Icc (K₁ + 1) (K₁ + K_max) := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hk', hgt1⟩
      rcases Finset.mem_filter.mp hk' with ⟨hI, _⟩
      have hk_max := (Finset.mem_Icc.mp hI).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb1 := Finset.sum_le_sum_of_subset_of_nonneg hs1 (fun k _ _ => hF_nn k)
    have hb2 := Finset.sum_le_sum_of_subset_of_nonneg hs2 (fun k _ _ => hF_nn k)
    have hb3 := Finset.sum_le_sum_of_subset_of_nonneg hs3 (fun k _ _ => hF_nn k)
    linarith
  have hslice1 : (∑ k ∈ Finset.Icc 1 K₀, F_k k) ≤ 96 := by
    have hFk1 : ∀ k ∈ Finset.Icc 1 K₀, F_k k ≤ (96 * ‖s‖) / L := by
      intro k _
      dsimp [F_k, term]
      calc (∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k),
              (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
                min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)))
          ≤ ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k),
              ((24 * ‖s‖) / logR) * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            rcases mem_primeUniverse.mp (Finset.mem_filter.mp hp).1 with ⟨⟨hp1, _⟩, _, _⟩
            have hexp1 : Real.exp (-(Real.log (p : ℝ) / logR)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have : 0 ≤ Real.log (p : ℝ) / logR :=
                  div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le
                linarith)
            have h12 : 12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ) ≤ 12 / (p : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            have hmin_nn : 0 ≤ min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) :=
              le_min (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg s))
                (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le))
            calc (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
                  min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))
                ≤ (12 / (p : ℝ)) * (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) :=
                  mul_le_mul h12 (min_le_right _ _) hmin_nn (by positivity)
              _ = ((24 * ‖s‖) / logR) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        _ = ((24 * ‖s‖) / logR) *
              ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k),
                Real.log (p : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ ((24 * ‖s‖) / logR) * (4 * Real.log 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (hfiber_sub k) (fun p hp _ =>
              div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos))
                (Nat.cast_nonneg _))).trans (sum_prime_log_div_dyadic_le k)
        _ = (96 * ‖s‖) / L := by
            dsimp [L]; field_simp [hlogR_pos.ne', hlog2_pos.ne']; ring
    calc (∑ k ∈ Finset.Icc 1 K₀, F_k k)
        ≤ ∑ _k ∈ Finset.Icc 1 K₀, (96 * ‖s‖) / L := Finset.sum_le_sum hFk1
      _ = ((Finset.Icc 1 K₀).card : ℝ) * ((96 * ‖s‖) / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K₀ : ℝ) * ((96 * ‖s‖) / L) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : K₀ + 1 - 1 ≤ K₀)
      _ ≤ (L / (1 + ‖s‖)) * ((96 * ‖s‖) / L) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = (96 * ‖s‖) / (1 + ‖s‖) := by
          field_simp [hL_pos.ne', (by positivity : (1 : ℝ) + ‖s‖ ≠ 0)]
      _ ≤ 96 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [norm_nonneg s]
  have hslice2 : (∑ k ∈ Finset.Icc (K₀ + 1) K₁, F_k k) ≤
      192 * Real.log (5 * (1 + ‖s‖)) := by
    have hFk2 : ∀ k ∈ Finset.Icc (K₀ + 1) K₁, F_k k ≤ 96 * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ K₀ + 1) (Finset.mem_Icc.mp hk).1
      dsimp [F_k, term]
      calc (∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k),
              (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
                min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)))
          ≤ ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k),
              24 * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            rcases mem_primeUniverse.mp (Finset.mem_filter.mp hp).1 with ⟨⟨hp1, _⟩, _, _⟩
            have hexp1 : Real.exp (-(Real.log (p : ℝ) / logR)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have : 0 ≤ Real.log (p : ℝ) / logR :=
                  div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le
                linarith)
            have h12 : 12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ) ≤ 12 / (p : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            have hmin_nn : 0 ≤ min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) :=
              le_min (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg s))
                (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le))
            calc (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
                  min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))
                ≤ (12 / (p : ℝ)) * 2 := mul_le_mul h12 (min_le_left _ _) hmin_nn (by positivity)
              _ = 24 * ((1 : ℝ) / (p : ℝ)) := by ring
        _ = 24 * ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = k), (1 : ℝ) / (p : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ 24 * (4 / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (hfiber_sub k)
              (fun _ _ _ => by positivity)).trans (sum_prime_inv_dyadic_le hk1)
        _ = 96 * ((1 : ℝ) / (k : ℝ)) := by ring
    calc (∑ k ∈ Finset.Icc (K₀ + 1) K₁, F_k k)
        ≤ 96 * ∑ k ∈ Finset.Icc (K₀ + 1) K₁, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hFk2
      _ ≤ 96 * (2 * Real.log ((((K₁ + 1 : ℕ) : ℝ)) / (((K₀ + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_two_log (by omega) hK₀_lt_K₁) (by norm_num)
      _ ≤ 192 * Real.log (5 * (1 + ‖s‖)) := by
          have hratio : ((((K₁ + 1 : ℕ) : ℝ)) / (((K₀ + 1 : ℕ) : ℝ))) ≤ 5 * (1 + ‖s‖) := by
            have hK₁_le : (((K₁ + 1 : ℕ) : ℝ)) ≤ 3 * L := by
              have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL_pos.le
              dsimp [K₁]; push_cast; linarith [hL_ge2]
            have hK₀_gt : L / (1 + ‖s‖) < (((K₀ + 1 : ℕ) : ℝ)) := by
              dsimp [K₀]; push_cast; exact Nat.lt_floor_add_one _
            rw [div_le_iff₀ (by positivity)]
            have hs1_ne : (1 : ℝ) + ‖s‖ ≠ 0 := by positivity
            have hmul : 3 * L ≤ (5 * (1 + ‖s‖)) * (L / (1 + ‖s‖)) := by
              have hrw : (5 * (1 + ‖s‖)) * (L / (1 + ‖s‖)) = 5 * L := by
                field_simp [hs1_ne]
              rw [hrw]; linarith [hL_pos]
            have hmul2 : (5 * (1 + ‖s‖)) * (L / (1 + ‖s‖)) ≤
                (5 * (1 + ‖s‖)) * (((K₀ + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hK₀_gt.le (by positivity)
            linarith
          have hlog_le := Real.log_le_log (by positivity) hratio
          linarith
  have hslice3 : (∑ k ∈ Finset.Icc (K₁ + 1) (K₁ + K_max), F_k k) ≤ 960 := by
    have hFk3 : ∀ m : ℕ, 1 ≤ m →
        F_k (K₁ + m) ≤ (96 / L) * Real.exp (-((m : ℝ) / L)) := by
      intro m hm1
      have hk1 : 1 ≤ K₁ + m := by omega
      have hK₁_ge_L : L ≤ (K₁ : ℝ) := by
        dsimp [K₁]; push_cast; exact (Nat.lt_floor_add_one L).le
      have hk_ge_L : L ≤ (((K₁ + m : ℕ) : ℝ)) := by push_cast; linarith
      dsimp [F_k, term]
      calc (∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = K₁ + m),
              (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
                min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)))
          ≤ ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = K₁ + m),
              (24 * Real.exp (-((m : ℝ) / L))) * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hp_dyad := hfiber_sub (K₁ + m) hp
            rcases Finset.mem_filter.mp hp_dyad with ⟨hIco, hpr⟩
            have hp_ge : (2 : ℝ) ^ (K₁ + m) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hIco).1
            have hlog_p_ge : ((m : ℝ) / L) * logR ≤ Real.log (p : ℝ) := by
              have h1 := Real.log_le_log (by positivity) hp_ge
              rw [Real.log_pow] at h1
              have hcancel : ((m : ℝ) / L) * logR = (m : ℝ) * Real.log 2 := by
                dsimp [L]; field_simp [hlog2_pos.ne', hlogR_pos.ne']
              rw [hcancel]
              push_cast at h1
              nlinarith [h1, hlog2_pos, hK₁_ge_L, hL_pos]
            have hdiv_ge : (m : ℝ) / L ≤ Real.log (p : ℝ) / logR :=
              (le_div_iff₀ hlogR_pos).mpr hlog_p_ge
            have hexp_le : Real.exp (-(Real.log (p : ℝ) / logR)) ≤ Real.exp (-((m : ℝ) / L)) :=
              Real.exp_le_exp.mpr (by linarith)
            have hmin_nn : 0 ≤ min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) :=
              le_min (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg s))
                (div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.pos)) hlogR_pos.le))
            calc (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
                  min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))
                ≤ (12 * Real.exp (-((m : ℝ) / L)) / (p : ℝ)) * 2 :=
                  mul_le_mul (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
                    (min_le_left _ _) hmin_nn (by positivity)
              _ = (24 * Real.exp (-((m : ℝ) / L))) * ((1 : ℝ) / (p : ℝ)) := by ring
        _ = (24 * Real.exp (-((m : ℝ) / L))) *
              ∑ p ∈ (primeUniverse W N).filter (fun p => Nat.log 2 p = K₁ + m),
                (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (24 * Real.exp (-((m : ℝ) / L))) * (4 / (((K₁ + m : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (hfiber_sub _)
              (fun _ _ _ => by positivity)).trans (sum_prime_inv_dyadic_le hk1)
        _ ≤ (24 * Real.exp (-((m : ℝ) / L))) * (4 / L) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) hL_pos hk_ge_L) (by positivity)
        _ = (96 / L) * Real.exp (-((m : ℝ) / L)) := by ring
    have hshift_s3 :
        (∑ k ∈ Finset.Icc (K₁ + 1) (K₁ + K_max), F_k k) =
          ∑ m ∈ Finset.Icc 1 K_max, F_k (K₁ + m) := by
      have hKm_pos : 1 ≤ K_max := by dsimp [K_max]; omega
      rw [sum_Icc_eq_sum_range (K₁ + 1) (K₁ + K_max) (by omega),
        sum_Icc_eq_sum_range 1 K_max hKm_pos,
        show K₁ + K_max - (K₁ + 1) + 1 = K_max - 1 + 1 by omega]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show K₁ + 1 + i = K₁ + (1 + i) by omega]
    rw [hshift_s3]
    calc (∑ m ∈ Finset.Icc 1 K_max, F_k (K₁ + m))
        ≤ ∑ m ∈ Finset.Icc 1 K_max, (96 / L) * Real.exp (-((m : ℝ) / L)) :=
          Finset.sum_le_sum (fun m hm => hFk3 m (Finset.mem_Icc.mp hm).1)
      _ = (∑ m ∈ (Finset.Icc 1 K_max).filter (fun m => m ≤ ⌊L⌋₊),
              (96 / L) * Real.exp (-((m : ℝ) / L))) +
          (∑ m ∈ (Finset.Icc 1 K_max).filter (fun m => ¬ (m ≤ ⌊L⌋₊)),
              (96 / L) * Real.exp (-((m : ℝ) / L))) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ 96 + 864 := by
          refine add_le_add ?_ ?_
          · have hsub_lo : (Finset.Icc 1 K_max).filter (fun m => m ≤ ⌊L⌋₊) ⊆ Finset.Icc 1 ⌊L⌋₊ := by
              intro m hm; rcases Finset.mem_filter.mp hm with ⟨hI, hle⟩
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle⟩
            calc (∑ m ∈ (Finset.Icc 1 K_max).filter (fun m => m ≤ ⌊L⌋₊),
                    (96 / L) * Real.exp (-((m : ℝ) / L)))
                ≤ ∑ _m ∈ Finset.Icc 1 ⌊L⌋₊, (96 / L) := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_lo
                    (fun _ _ _ => by positivity)).trans (Finset.sum_le_sum (fun m _ => ?_))
                  have hexp1 : Real.exp (-((m : ℝ) / L)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by
                      have : 0 ≤ (m : ℝ) / L := div_nonneg (Nat.cast_nonneg _) hL_pos.le
                      linarith)
                  exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq (mul_one _)
              _ = ((Finset.Icc 1 ⌊L⌋₊).card : ℝ) * (96 / L) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ L * (96 / L) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  rw [Nat.card_Icc]
                  have h1 : ((⌊L⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
                    exact_mod_cast (by omega : ⌊L⌋₊ + 1 - 1 ≤ ⌊L⌋₊)
                  exact h1.trans (Nat.floor_le hL_pos.le)
              _ = 96 := mul_div_cancel₀ 96 hL_pos.ne'
          · have hfl_ge2 : 2 ≤ ⌊L⌋₊ := Nat.le_floor hL_ge2
            have hexp_inv_sq : ∀ x : ℝ, 0 < x → Real.exp (-x) ≤ 4 / x ^ 2 := by
              intro x hx
              have h1 := Real.add_one_le_exp (x / 2)
              have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by
                have hbase : x / 2 ≤ x / 2 + 1 := by linarith
                have hsq1 : (x / 2) ^ 2 ≤ (x / 2 + 1) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hbase 2
                exact hsq1.trans (pow_le_pow_left₀ (by positivity) h1 2)
              have hexp_sq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              rw [hexp_sq] at h2
              have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-x))
              have hc : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
              rw [hc] at hmul
              rw [le_div_iff₀ (sq_pos_of_pos hx)]
              nlinarith
            have hsub_hi :
                (Finset.Icc 1 K_max).filter (fun m => ¬ (m ≤ ⌊L⌋₊)) ⊆
                  Finset.Icc (⌊L⌋₊ + 1) (⌊L⌋₊ + 1 + K_max) := by
              intro m hm; rcases Finset.mem_filter.mp hm with ⟨hI, hgt⟩
              have hm_le := (Finset.mem_Icc.mp hI).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have htel_hi :
                (∑ m ∈ Finset.Icc (⌊L⌋₊ + 1) (⌊L⌋₊ + 1 + K_max), (1 : ℝ) / (m : ℝ) ^ 2) ≤
                  1 / (⌊L⌋₊ : ℝ) := by
              rw [sum_Icc_eq_sum_range (⌊L⌋₊ + 1) (⌊L⌋₊ + 1 + K_max) (by omega),
                show ⌊L⌋₊ + 1 + K_max - (⌊L⌋₊ + 1) + 1 = K_max + 1 by omega]
              have hsub_t : ∀ K : ℕ,
                  (∑ i ∈ Finset.range (K + 1),
                    (1 : ℝ) / (((⌊L⌋₊ + 1 + i : ℕ) : ℝ)) ^ 2) ≤
                    1 / (⌊L⌋₊ : ℝ) - 1 / (((⌊L⌋₊ + 1 + K : ℕ) : ℝ)) := by
                intro K
                induction K with
                | zero =>
                  rw [Finset.sum_range_one, add_zero]
                  have hp1 : (0 : ℝ) < (⌊L⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊L⌋₊)
                  have hp2 : (0 : ℝ) < (((⌊L⌋₊ + 1 : ℕ) : ℝ)) := by positivity
                  rw [div_sub_div _ _ hp1.ne' hp2.ne',
                    div_le_div_iff₀ (sq_pos_of_pos hp2) (mul_pos hp1 hp2)]
                  push_cast; nlinarith
                | succ K ih =>
                  rw [Finset.sum_range_succ]
                  have hp1 : (0 : ℝ) < (((⌊L⌋₊ + 1 + K : ℕ) : ℝ)) := by positivity
                  have hp2 : (0 : ℝ) < (((⌊L⌋₊ + 1 + (K + 1) : ℕ) : ℝ)) := by positivity
                  have hstep_k : (1 : ℝ) / (((⌊L⌋₊ + 1 + (K + 1) : ℕ) : ℝ)) ^ 2 ≤
                      1 / (((⌊L⌋₊ + 1 + K : ℕ) : ℝ)) -
                        1 / (((⌊L⌋₊ + 1 + (K + 1) : ℕ) : ℝ)) := by
                    rw [div_sub_div _ _ hp1.ne' hp2.ne',
                      div_le_div_iff₀ (sq_pos_of_pos hp2) (mul_pos hp1 hp2)]
                    push_cast; nlinarith
                  linarith
              have hnn_last : 0 ≤ (1 : ℝ) / (((⌊L⌋₊ + 1 + K_max : ℕ) : ℝ)) := by positivity
              linarith [hsub_t K_max, hnn_last]
            calc (∑ m ∈ (Finset.Icc 1 K_max).filter (fun m => ¬ (m ≤ ⌊L⌋₊)),
                    (96 / L) * Real.exp (-((m : ℝ) / L)))
                ≤ ∑ m ∈ (Finset.Icc 1 K_max).filter (fun m => ¬ (m ≤ ⌊L⌋₊)),
                    (384 * L) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
                  refine Finset.sum_le_sum (fun m hm => ?_)
                  have hm_pos : (0 : ℝ) < (m : ℝ) := by
                    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                  have hexp_m := hexp_inv_sq ((m : ℝ) / L) (div_pos hm_pos hL_pos)
                  calc (96 / L) * Real.exp (-((m : ℝ) / L))
                      ≤ (96 / L) * (4 / ((m : ℝ) / L) ^ 2) :=
                        mul_le_mul_of_nonneg_left hexp_m (by positivity)
                    _ = (384 * L) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
                        field_simp [hL_pos.ne', hm_pos.ne']; ring
              _ ≤ ∑ m ∈ Finset.Icc (⌊L⌋₊ + 1) (⌊L⌋₊ + 1 + K_max),
                    (384 * L) * ((1 : ℝ) / (m : ℝ) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun _ _ _ => by positivity)
              _ = (384 * L) * ∑ m ∈ Finset.Icc (⌊L⌋₊ + 1) (⌊L⌋₊ + 1 + K_max),
                    (1 : ℝ) / (m : ℝ) ^ 2 := by rw [← Finset.mul_sum]
              _ ≤ (384 * L) * (1 / (⌊L⌋₊ : ℝ)) :=
                  mul_le_mul_of_nonneg_left htel_hi (by positivity)
              _ ≤ (384 * L) * (2 / L) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hfl_pos : (0 : ℝ) < (⌊L⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊L⌋₊)
                  have hL_half : L ≤ 2 * (⌊L⌋₊ : ℝ) := by
                    have hlt := Nat.lt_floor_add_one L
                    have h2 : (2 : ℝ) ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
                    linarith
                  rw [div_le_div_iff₀ hfl_pos hL_pos]
                  linarith
              _ ≤ 864 := by field_simp [hL_pos.ne']; norm_num
      _ = 960 := by norm_num
  linarith [hsplit3, hslice1, hslice2, hslice3]

/-- **Uniform Polynomial Frequency Bound on 1-Site Prime Products**:
For `w₀ ≥ 16`, `logR ≥ 2`, `Re(s), Re(t), Re(u), Re(v) ≥ 1`, and `u_W ≥ totientLogErrConst ω_max 0`,
`‖oneSitePrimeProd W N logR ins s t u v‖ ≤ (8 * exp(1100) * 5^192) * u_W * (1 + ‖s‖)^192`
uniformly across all `N` and all `W` with `W.primeFactors.card ≤ ω_max`. -/
theorem norm_oneSitePrimeProd_le {W ω_max w₀ : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (hw₀ : 16 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 2 ≤ logR) (N : ℕ)
    (huW : totientLogErrConst ω_max 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    (ins : SiteInsertion) {s t u v : ℂ}
    (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) (hu : 1 ≤ u.re) (hv : 1 ≤ v.re) :
    ‖oneSitePrimeProd W N logR ins s t u v‖ ≤
      (8 * Real.exp 1100 * (5 : ℝ) ^ 192) *
        (((W.totient : ℝ) / (W : ℝ)) * logR) * (1 + ‖s‖) ^ 192 := by
  have hlogR1 : 1 ≤ logR := by linarith
  have hlogR_pos : 0 < logR := by linarith
  let u_W : ℝ := ((W.totient : ℝ) / (W : ℝ)) * logR
  have hst : 1 ≤ (s + t).re := by simp [add_re]; linarith
  have hZ_le := norm_totientEulerProd_le hW1 hω hlogR1 N huW hst
  have hpt : ∀ p ∈ primeUniverse W N,
      ‖oneSitePrimeFactor logR ins p s t u v‖ ≤
        ‖1 + ((p : ℂ) ^ (-(s + t) / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))‖ *
          Real.exp ((12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
            min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))) := by
    intro p hp
    have hp_gt : 16 < p := lt_of_le_of_lt hw₀ (gt_wheel_of_mem_primeUniverse hW_wheel hp)
    have hp1 : 1 ≤ p := by omega
    let A_p : ℂ := 1 + ((p : ℂ) ^ (-(s + t) / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))
    let X : ℂ := (p : ℂ) ^ (-s / (logR : ℂ))
    let Y : ℂ := (p : ℂ) ^ (-t / (logR : ℂ))
    let Δ_p : ℂ := ((1 - X) * (1 - Y) * siteProbePrimeWeight logR ins p u v) / (p : ℂ)
    have hXY : X * Y = (p : ℂ) ^ (-(s + t) / (logR : ℂ)) := by
      dsimp [X, Y]
      rw [← exp_neg_log_div_mul_eq_cpow hp1 hlogR_pos s,
        ← exp_neg_log_div_mul_eq_cpow hp1 hlogR_pos t,
        ← exp_neg_log_div_mul_eq_cpow hp1 hlogR_pos (s + t),
        ← Complex.exp_add]
      congr 1; ring
    have hfac_eq : oneSitePrimeFactor logR ins p s t u v = A_p + Δ_p := by
      dsimp [oneSitePrimeFactor, A_p, Δ_p, X, Y]
      rw [hXY]
    have hAp_ge : (1 / 2 : ℝ) ≤ ‖A_p‖ := by
      have hsub : ‖(1 : ℂ)‖ - ‖((p : ℂ) ^ (-(s + t) / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))‖ ≤
          ‖A_p‖ := by
        dsimp [A_p]
        have := norm_sub_norm_le (1 : ℂ)
          (-(((p : ℂ) ^ (-(s + t) / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))))
        simpa [sub_neg_eq_add] using this
      have hsmall : ‖((p : ℂ) ^ (-(s + t) / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_natCast]
        have hnum := norm_cpow_neg_div_logR_le_one hp1 hlogR_pos (by linarith : 0 ≤ (s + t).re)
        have hden : (2 : ℝ) ≤ (((p - 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 2 ≤ p - 1)
        exact div_le_div₀ zero_le_one hnum zero_lt_two hden
      rw [norm_one] at hsub
      linarith
    have hAp_pos : 0 < ‖A_p‖ := lt_of_lt_of_le (by norm_num) hAp_ge
    have hAp_ne : A_p ≠ 0 := norm_ne_zero_iff.mp hAp_pos.ne'
    have h1X : ‖1 - X‖ ≤ min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) := by
      dsimp [X]
      rw [← exp_neg_log_div_mul_eq_cpow hp1 hlogR_pos s]
      let z : ℂ := ((Real.log (p : ℝ) / logR : ℝ) : ℂ) * s
      have hz_re : 0 ≤ z.re := by
        dsimp [z]; rw [Complex.re_ofReal_mul]
        exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le)
          (by linarith)
      have hz_norm : 2 * ‖z‖ = 2 * ‖s‖ * (Real.log (p : ℝ) / logR) := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le)]
        ring
      have hrw_z : -(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * s = -z := by dsimp [z]; ring
      rw [hrw_z, ← hz_norm]
      exact norm_one_sub_exp_neg_le hz_re
    have h1Y : ‖1 - Y‖ ≤ 2 := by
      have hY1 : ‖Y‖ ≤ 1 := norm_cpow_neg_div_logR_le_one hp1 hlogR_pos (by linarith)
      have hsub := norm_sub_le (1 : ℂ) Y
      rw [norm_one] at hsub
      linarith
    have hW_le : ‖siteProbePrimeWeight logR ins p u v‖ ≤
        3 * Real.exp (-(Real.log (p : ℝ) / logR)) := by
      have hZu : ‖(p : ℂ) ^ (-u / (logR : ℂ))‖ ≤ Real.exp (-(Real.log (p : ℝ) / logR)) := by
        rw [norm_cpow_neg_div_logR hp1 hlogR_pos u]
        refine Real.exp_le_exp.mpr ?_
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
        have hdiv : 1 / logR ≤ u.re / logR := div_le_div_of_nonneg_right hu hlogR_pos.le
        have := mul_le_mul_of_nonneg_right hdiv hlog_nn
        linarith [show (1 / logR) * Real.log (p : ℝ) = Real.log (p : ℝ) / logR by ring]
      have hZv1 : ‖(p : ℂ) ^ (-v / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one hp1 hlogR_pos (by linarith)
      have hZv : ‖(p : ℂ) ^ (-v / (logR : ℂ))‖ ≤ Real.exp (-(Real.log (p : ℝ) / logR)) := by
        rw [norm_cpow_neg_div_logR hp1 hlogR_pos v]
        refine Real.exp_le_exp.mpr ?_
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
        have hdiv : 1 / logR ≤ v.re / logR := div_le_div_of_nonneg_right hv hlogR_pos.le
        have := mul_le_mul_of_nonneg_right hdiv hlog_nn
        linarith [show (1 / logR) * Real.log (p : ℝ) = Real.log (p : ℝ) / logR by ring]
      cases ins with
      | none =>
        dsimp [siteProbePrimeWeight]; rw [norm_zero]; positivity
      | one _ =>
        dsimp [siteProbePrimeWeight]; rw [norm_neg]
        linarith [hZu, Real.exp_nonneg (-(Real.log (p : ℝ) / logR))]
      | two _ _ =>
        dsimp [siteProbePrimeWeight]
        let Zu : ℂ := (p : ℂ) ^ (-u / (logR : ℂ))
        let Zv : ℂ := (p : ℂ) ^ (-v / (logR : ℂ))
        have ht1 := (norm_add_le (-Zu - Zv) (Zu * Zv)).trans
          (add_le_add (norm_sub_le (-Zu) Zv) (norm_mul Zu Zv).le)
        rw [norm_neg] at ht1
        have hmul_uv : ‖Zu‖ * ‖Zv‖ ≤ Real.exp (-(Real.log (p : ℝ) / logR)) :=
          (mul_le_mul hZu hZv1 (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_one _)
        linarith [ht1, hZu, hZv, hmul_uv]
    have hΔ_le : 2 * ‖Δ_p‖ ≤
        (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
          min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) := by
      dsimp [Δ_p]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
      have hnum : ‖1 - X‖ * ‖1 - Y‖ * ‖siteProbePrimeWeight logR ins p u v‖ ≤
          min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) * 2 *
            (3 * Real.exp (-(Real.log (p : ℝ) / logR))) := by
        have h12_m : ‖1 - X‖ * ‖1 - Y‖ ≤ min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) * 2 :=
          mul_le_mul h1X h1Y (norm_nonneg _)
            (le_min (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg s))
              (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le)))
        exact mul_le_mul h12_m hW_le (norm_nonneg _) (by
          refine mul_nonneg (le_min (by norm_num) ?_) (by norm_num)
          exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg s))
            (div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) hlogR_pos.le))
      have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
      linarith [hdiv, show 2 * (min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) * 2 *
          (3 * Real.exp (-(Real.log (p : ℝ) / logR))) / (p : ℝ)) =
        (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
          min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)) by ring]
    have hfactor : A_p + Δ_p = A_p * (1 + Δ_p / A_p) := by field_simp [hAp_ne]
    rw [hfac_eq, hfactor, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A_p)
    calc ‖1 + Δ_p / A_p‖
        ≤ 1 + ‖Δ_p / A_p‖ := by simpa using norm_add_le (1 : ℂ) (Δ_p / A_p)
      _ ≤ 1 + 2 * ‖Δ_p‖ := by
          rw [norm_div]
          have : ‖Δ_p‖ / ‖A_p‖ ≤ ‖Δ_p‖ / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hAp_ge
          linarith
      _ ≤ Real.exp (2 * ‖Δ_p‖) := by
          have := Real.add_one_le_exp (2 * ‖Δ_p‖)
          linarith
      _ ≤ Real.exp ((12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
            min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))) :=
          Real.exp_le_exp.mpr hΔ_le
  unfold oneSitePrimeProd
  rw [norm_finset_prod_complex]
  calc (∏ p ∈ primeUniverse W N, ‖oneSitePrimeFactor logR ins p s t u v‖)
      ≤ ∏ p ∈ primeUniverse W N,
          (‖1 + ((p : ℂ) ^ (-(s + t) / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))‖ *
            Real.exp ((12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
              min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR)))) :=
        prod_le_prod_finset (primeUniverse W N) (fun _ _ => norm_nonneg _) hpt
    _ = ‖totientEulerProd W N logR (s + t)‖ *
          Real.exp (∑ p ∈ primeUniverse W N,
            (12 * Real.exp (-(Real.log (p : ℝ) / logR)) / (p : ℝ)) *
              min 2 (2 * ‖s‖ * (Real.log (p : ℝ) / logR))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        unfold totientEulerProd
        rw [norm_finset_prod_complex]
    _ ≤ (8 * u_W) * Real.exp (1100 + 192 * Real.log (5 * (1 + ‖s‖))) :=
        mul_le_mul hZ_le (Real.exp_le_exp.mpr (sum_prime_probe_delta_le W N hlogR s))
          (Real.exp_nonneg _) (mul_nonneg (by norm_num)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlogR_pos.le))
    _ = (8 * Real.exp 1100 * (5 : ℝ) ^ 192) * u_W * (1 + ‖s‖) ^ 192 := by
        rw [Real.exp_add]
        have hpow_log : Real.exp (192 * Real.log (5 * (1 + ‖s‖))) =
            (5 : ℝ) ^ 192 * (1 + ‖s‖) ^ 192 := by
          have hrw : (192 : ℝ) * Real.log (5 * (1 + ‖s‖)) =
              ((192 : ℕ) : ℝ) * Real.log (5 * (1 + ‖s‖)) := by norm_num
          rw [hrw, Real.exp_nat_mul, Real.exp_log (by positivity), mul_pow]
        rw [hpow_log]
        ring


end TruthMines.UnconditionalPrimeGaps
