/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.StandardTest

/-! # Borel dependence of the completed theta numerator and its derivative on the full group -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct



namespace TruthMines.Core.NumberTheory.Automorphic.Global

theorem continuous_rowScaleRight_adelicGL_prod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (x : Fin n → Adele K) :
    Continuous (fun p : AdelicGL n K × Idele K => rowScaleRight p.2 p.1 x) := by
  refine continuous_pi fun j => ?_
  have ht : Continuous (fun p : AdelicGL n K × Idele K => Idele.toAdele p.2) :=
    Idele.continuous_toAdele.comp continuous_snd
  have hg_mat : Continuous (fun p : AdelicGL n K × Idele K => p.1.val) :=
    Units.continuous_val.comp (continuous_fst)
  have hvec : Continuous (fun p : AdelicGL n K × Idele K => (x ᵥ* p.1.val) j) := by
    change Continuous (fun p : AdelicGL n K × Idele K => ∑ i : Fin n, x i * p.1.val i j)
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hrow : Continuous (fun M : Matrix (Fin n) (Fin n) (Adele K) => M i) := continuous_apply i
    exact continuous_const.mul ((continuous_apply j).comp (hrow.comp hg_mat))
  exact ht.mul hvec

theorem measurable_mirabolicTheta_adelicGL_prod_shift {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (b : Idele K) :
    Measurable (fun p : AdelicGL n K × Idele K => mirabolicTheta Φ p.1 (b * p.2)) := by
  have : Countable (Fin n → K) :=
    (principalEquivVec (Fin n) K).countable_iff.mpr (principalVec_countable (Fin n) K)
  have : Countable {x : Fin n → K // x ≠ 0} := Subtype.countable
  have hΦ_meas : Measurable Φ := (schwartzBruhat_summation hΦ).1.measurable
  let shift : AdelicGL n K × Idele K → AdelicGL n K × Idele K := fun p => (p.1,b*p.2)
  have hshift : Continuous shift := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  refine Measurable.tsum fun ξ => ?_
  have hx := continuous_rowScaleRight_adelicGL_prod (diagVec (Fin n) K ξ.val)
  have hrow : Measurable (fun p : AdelicGL n K × Idele K =>
      rowScaleRight (b*p.2) p.1 (diagVec (Fin n) K ξ.val)) := (hx.comp hshift).measurable
  exact hΦ_meas.comp hrow

theorem measurable_mirabolicTheta_adelicGL_prod {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) :
    Measurable (fun p : AdelicGL n K × Idele K => mirabolicTheta Φ p.1 p.2) := by
  simpa only [one_mul] using measurable_mirabolicTheta_adelicGL_prod_shift (n := n) (K := K) hΦ 1

theorem measurable_mirabolicCompletedNum_adelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    Measurable (fun g : AdelicGL n K => mirabolicCompletedNum Φ ω g a s) := by
  have hm0 := measurable_mirabolicTheta_adelicGL_prod (n := n) (K := K) hΦ
  have hsh : ∀ b : Idele K,
      Measurable (fun p : AdelicGL n K × Idele K => mirabolicTheta Φ p.1 (b * p.2)) :=
    measurable_mirabolicTheta_adelicGL_prod_shift (n := n) (K := K) hΦ
  have hm1 : Measurable (fun p : AdelicGL n K × Idele K =>
      Thesis.Tate.diff (mirabolicTheta Φ p.1) a 1 p.2) := by
    have heq1 : (fun p : AdelicGL n K × Idele K =>
        Thesis.Tate.diff (mirabolicTheta Φ p.1) a 1 p.2) =
        (fun p => mirabolicTheta Φ p.1 p.2) - (fun p => mirabolicTheta Φ p.1 (a * p.2)) := by
      funext p
      dsimp only [Thesis.Tate.diff, Pi.sub_apply]
      rw [one_mul]
    rw [heq1]
    exact hm0.sub (hsh a)
  have hm_cent : Measurable (fun p : AdelicGL n K × Idele K =>
      mirabolicCentered n (mirabolicTheta Φ p.1) a p.2) := by
    dsimp only [mirabolicCentered, Thesis.Tate.centeredWeight, Thesis.Tate.diff]
    have hm1_shift : Measurable (fun p : AdelicGL n K × Idele K =>
        Thesis.Tate.diff (mirabolicTheta Φ p.1) a 1 (a * p.2)) := by
      have heq2 : (fun p : AdelicGL n K × Idele K =>
          Thesis.Tate.diff (mirabolicTheta Φ p.1) a 1 (a * p.2)) =
          (fun p => mirabolicTheta Φ p.1 (a * p.2)) -
            (fun p => mirabolicTheta Φ p.1 ((a * a) * p.2)) := by
        funext p
        dsimp only [Thesis.Tate.diff, Pi.sub_apply]
        rw [one_mul, mul_assoc]
      rw [heq2]
      exact (hsh a).sub (hsh (a * a))
    exact hm1.sub (measurable_const.mul hm1_shift)
  have hm_twist : Measurable (fun p : AdelicGL n K × Idele K =>
      Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ p.1) a)
        ω ((n : ℂ) * s) p.2) :=
    hm_cent.mul ((ω.continuous_zetaTwist ((n : ℂ) * s)).measurable.comp
      measurable_snd)
  have hsm_int : StronglyMeasurable (fun g : AdelicGL n K =>
      mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) ω s) :=
    (hm_twist.stronglyMeasurable).integral_prod_right
  have hdet : Measurable (fun g : AdelicGL n K =>
        ((determinantModulus n K g : ℝ) : ℂ) ^ s) := by
    fun_prop
  exact hdet.mul hsm_int.measurable

theorem measurable_deriv_mirabolicCompletedNum_adelicGL
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (a : Idele K) (s : ℂ) :
    Measurable (fun g : AdelicGL n K => deriv (mirabolicCompletedNum Φ ω g a) s) := by
  let seq : ℕ → AdelicGL n K → ℂ := fun k g =>
    ((k : ℂ) + 1) *
      (mirabolicCompletedNum Φ ω g a (s + ((k : ℂ) + 1)⁻¹) -
        mirabolicCompletedNum Φ ω g a s)
  have hseq_meas : ∀ k : ℕ, Measurable (seq k) := fun k =>
    measurable_const.mul
      ((measurable_mirabolicCompletedNum_adelicGL hΦ ω a (s + ((k : ℂ) + 1)⁻¹)).sub
        (measurable_mirabolicCompletedNum_adelicGL hΦ ω a s))
  refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr fun g => ?_)
  have hd : HasDerivAt (mirabolicCompletedNum Φ ω g a)
      (deriv (mirabolicCompletedNum Φ ω g a) s) s :=
    (analyticAt_mirabolicCompletedNum hΦ ω g a s).differentiableAt.hasDerivAt
  have hinv_tend : Tendsto (fun k : ℕ => (((k : ℂ) + 1))⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => ?_⟩
    · have hreal : Tendsto (fun k : ℕ => (((k : ℝ) + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcast : Tendsto (fun k : ℕ => (((((k : ℝ) + 1))⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      rw [Complex.ofReal_zero] at hcast
      exact hcast.congr fun k => by push_cast; rfl
    · exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hinv_tend
  refine hslope.congr fun k => ?_
  dsimp only [Function.comp_apply, seq]
  rw [smul_eq_mul, inv_inv]

/-- Equivariance under row translation of the test on the entire spectral plane, including
the normalized values at poles; the determinant factor is essential off the norm-one group. -/
theorem mirabolicEisenstein_rightTranslate {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (g h : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ ω (g*h) s = ((determinantModulus n K h : ℝ) : ℂ)^s *
      mirabolicEisenstein (fun x => Φ (rowScaleRight 1 h x)) ω g s := by
  let Ψ := fun x => Φ (rowScaleRight 1 h x)
  have hΨ : Ψ ∈ SchwartzBruhat (Fin n) K := schwartzBruhat_rowScaleRight 1 h hΦ
  have hrow (t : Idele K) (x : Fin n → Adele K) :
      rowScaleRight 1 h (rowScaleRight t g x) = rowScaleRight t (g*h) x := by
    have e : rowScaleRight t g x = Idele.toAdele t • (x ᵥ* g.val) := rfl
    rw [e]
    funext j
    simp only [rowScaleRight, map_one, one_mul, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Units.val_mul, Pi.smul_apply, smul_eq_mul]
  have htheta : mirabolicTheta Φ (g*h) = mirabolicTheta Ψ g := by
    funext t
    unfold mirabolicTheta
    exact tsum_congr fun ξ => congrArg Φ (hrow t (diagVec (Fin n) K ξ.val)).symm
  let d : ℂ := (determinantModulus n K h : ℝ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (determinantModulus_pos h).ne'
  have hdexp (z : ℂ) : AnalyticAt ℂ (fun u : ℂ => d^u) z := by
    simp_rw [Complex.cpow_def_of_ne_zero hd]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hev : mirabolicEisenstein Φ ω (g*h) =ᶠ[𝓝[≠] (2 : ℂ)]
      (fun z : ℂ => d ^ z * mirabolicEisenstein Ψ ω g z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    change mirabolicEisenstein _ _ _ z = d ^ z * mirabolicEisenstein _ _ _ z
    rw [mirabolicEisenstein_eq_on_re_gt_one hn hΦ ω _ hz, mirabolicEisenstein_eq_on_re_gt_one hn hΨ ω _ hz,
      htheta, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (determinantModulus_pos g).le (determinantModulus_pos h).le z]
    dsimp only [d]
    ring
  exact congrFun (Thesis.meroNF_ext (mirabolicEisenstein_meromorphicNFOn Φ ω (g*h))
    (fun z hz => (mirabolicEisenstein_meromorphicNFOn Ψ ω g hz).smul_analytic
        (hdexp z) (Complex.cpow_ne_zero_iff.mpr (.inl hd))) hev) s

end TruthMines.Core.NumberTheory.Automorphic.Global
