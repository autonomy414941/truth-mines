module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import TruthMines.Results.DegenerateErgoregionKillingExtension.LocalKillingExtension4

/-!
# 4D `T`-Conditional Carleman Estimates and Local Pseudoconvex Killing Continuation

Proves the smooth (`C^∞`, non-analytic) `T`-conditional Carleman energy inequality and local Killing
extension theorem (`local_killing_extension_of_strict_T_null_convex`, Ionescu–Klainerman
`Surv. Differ. Geom.` 20 (2015), Theorem 2.4 & Radu `arXiv:2609.23872v3`, Proposition 2.8; building
on the Carleman and wave–transport framework of Ionescu–Klainerman `Invent. Math.` 175 (2009),
Proposition 3.3, Alexakis–Ionescu–Klainerman `Comm. Math. Phys.` 299 (2010), Lemma 5.3,
Definition 5.6, & Lemmas 5.5, 5.7–5.8, and Ionescu–Klainerman `J. Amer. Math. Soc.` 26 (2013), Lemma 2.6, Proposition 2.9,
& Lemmas 2.10–2.11, whose 2013 extension theorem assumes strong pseudoconvexity for all tangent
null directions) under `IsStrictlyTNullConvexAt4`, consuming the closed wave–transport system
`exists_closed_wave_transport_killing_system` from `LocalKillingExtension4.lean` (and feeding into
compact-slice `2π`-periodic gluing in `PeriodicKillingGluing4.lean`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

open TruthMines.Core.Geometry.Lorentzian

open KillingTransport

/-! ### 1. Four-cube Bochner divergence theorem and positivity criterion on `ℝ⁴` -/

/-- Squared Euclidean distance `∑_{μ=0}^3 (x_μ - p_{0,μ})²` on `ℝ⁴`. -/
def euclidDistSq4 (p₀ x : Vec4) : ℝ :=
  ∑ μ : Fin 4, (x μ - p₀ μ) ^ 2

/-- Closed coordinate 4-cube `[p₀ - R, p₀ + R]⁴ ⊆ ℝ⁴`. -/
def closedCube4 (p₀ : Vec4) (R : ℝ) : Set Vec4 :=
  Set.Icc (fun μ => p₀ μ - R) (fun μ => p₀ μ + R)

/-- Open coordinate 4-cube `(p₀ - R, p₀ + R)⁴ ⊆ ℝ⁴`. -/
def openCube4 (p₀ : Vec4) (R : ℝ) : Set Vec4 :=
  Set.pi Set.univ fun μ => Set.Ioo (p₀ μ - R) (p₀ μ + R)

lemma openCube4_subset_closedCube4 (p₀ : Vec4) (R : ℝ) :
    openCube4 p₀ R ⊆ closedCube4 p₀ R := by
  intro x hx
  exact ⟨fun μ => le_of_lt (hx μ trivial).1, fun μ => le_of_lt (hx μ trivial).2⟩

lemma isOpen_openCube4 (p₀ : Vec4) (R : ℝ) : IsOpen (openCube4 p₀ R) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma mem_openCube4_self (p₀ : Vec4) {R : ℝ} (hR : 0 < R) : p₀ ∈ openCube4 p₀ R :=
  fun μ _ => ⟨by linarith, by linarith⟩

/-- **Four-dimensional Bochner divergence theorem with vanishing boundary flux**:
if `J : Vec4 → Vec4` has `C¹` components on an open neighborhood `U` of `Set.Icc a b` (`a ≤ b`)
and `J · i` vanishes on both `i`-th faces `{x_i = a_i}` and `{x_i = b_i}` of `Set.Icc a b`, then
`∫ x in Set.Icc a b, ∑ μ : Fin 4, pderiv4 μ (fun y => J y μ) x = 0`. -/
lemma integral_div_eq_zero_of_vanish_on_box_faces4
    {a b : Vec4} (hle : a ≤ b) {U : Set Vec4} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    {J : Vec4 → Vec4} (hJ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun x => J x μ) U)
    (hface : ∀ (i : Fin 4) (y : Fin 3 → ℝ),
      y ∈ Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i) →
      J (Fin.insertNth i (b i) y) i = 0 ∧ J (Fin.insertNth i (a i) y) i = 0) :
    (∫ x in Set.Icc a b, ∑ μ : Fin 4, pderiv4 μ (fun y => J y μ) x) = 0 := by
  have hJ_pi : ContDiffOn ℝ 1 J U := contDiffOn_pi.mpr hJ
  have hJ_cont : ContinuousOn J (Set.Icc a b) := hJ_pi.continuousOn.mono hsub
  have hbasis : ∀ i : Fin 4, (Pi.single i (1 : ℝ) : Vec4) = basisVec4 i := by
    intro i; ext ν; simp [basisVec4, Pi.single_apply, eq_comm]
  have hfderiv_apply : ∀ x ∈ U, ∀ i : Fin 4,
      (fderiv ℝ J x (Pi.single i (1 : ℝ))) i = pderiv4 i (fun y => J y i) x := by
    intro x hx i
    have hd : HasFDerivAt J (fderiv ℝ J x) x :=
      (hJ_pi.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
    have hdc : HasFDerivAt (fun y => J y i) ((coordCLM4 i).comp (fderiv ℝ J x)) x :=
      (coordCLM4 i).hasFDerivAt.comp x hd
    rw [hbasis i]; unfold pderiv4
    rw [hdc.fderiv]; rfl
  have hp_cont : ContinuousOn (fun x => ∑ i : Fin 4, pderiv4 i (fun y => J y i) x) (Set.Icc a b) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hfd_cont : ContinuousOn (fderiv ℝ (fun y => J y i)) U :=
      ((hJ i).fderiv_of_isOpen hU (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    exact ((hfd_cont.mono hsub).clm_apply continuousOn_const)
  have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin 4, (fderiv ℝ J x (Pi.single i 1)) i) (Set.Icc a b) :=
    hp_cont.congr fun x hx => Finset.sum_congr rfl fun i _ => hfderiv_apply x (hsub hx) i
  have hdiv_int : IntegrableOn (fun x => ∑ i : Fin 4, (fderiv ℝ J x (Pi.single i 1)) i) (Set.Icc a b) :=
    hdiv_cont.integrableOn_Icc
  have hHd : ∀ x ∈ (Set.pi Set.univ fun i : Fin 4 => Set.Ioo (a i) (b i)) \ (∅ : Set Vec4),
      HasFDerivAt J (fderiv ℝ J x) x := by
    intro x hx
    have hx_icc : x ∈ Set.Icc a b :=
      ⟨fun i => le_of_lt (hx.1 i trivial).1, fun i => le_of_lt (hx.1 i trivial).2⟩
    exact ((hJ_pi.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsub hx_icc))).hasFDerivAt
  have hthm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    (n := 3) a b hle J (fderiv ℝ J) ∅ Set.countable_empty hJ_cont hHd hdiv_int
  have hcongr :
      (∫ x in Set.Icc a b, ∑ μ : Fin 4, pderiv4 μ (fun y => J y μ) x) =
      (∫ x in Set.Icc a b, ∑ i : Fin 4, (fderiv ℝ J x (Pi.single i 1)) i) :=
    setIntegral_congr_fun measurableSet_Icc fun x hx =>
      Finset.sum_congr rfl fun i _ => (hfderiv_apply x (hsub hx) i).symm
  rw [hcongr, hthm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hf1 : (∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      J (Fin.insertNth i (b i) y) i) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => (hface i y hy).1), integral_zero]
  have hf2 : (∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      J (Fin.insertNth i (a i) y) i) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => (hface i y hy).2), integral_zero]
  rw [hf1, hf2, sub_self]

/-- Pointwise vanishing on an open 4-box from nonpositivity of the Bochner integral of a
continuous nonnegative function on the closed 4-box. -/
lemma eq_zero_on_openBox_of_nonneg_setIntegral_le_zero4
    {a b : Vec4} {F : Vec4 → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_nn : ∀ x ∈ Set.Icc a b, 0 ≤ F x)
    (hF_int_le : (∫ x in Set.Icc a b, F x) ≤ 0) :
    ∀ x ∈ (Set.pi Set.univ fun i : Fin 4 => Set.Ioo (a i) (b i)), F x = 0 := by
  intro x₀ hx₀
  have hx₀_icc : x₀ ∈ Set.Icc a b :=
    ⟨fun i => le_of_lt (hx₀ i trivial).1, fun i => le_of_lt (hx₀ i trivial).2⟩
  by_contra hne
  have hpos : 0 < F x₀ := lt_of_le_of_ne (hF_nn x₀ hx₀_icc) (Ne.symm hne)
  have hopen : IsOpen (Set.pi Set.univ fun i : Fin 4 => Set.Ioo (a i) (b i)) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hsub_ioo : (Set.pi Set.univ fun i : Fin 4 => Set.Ioo (a i) (b i)) ⊆ Set.Icc a b :=
    fun _ hy => ⟨fun i => le_of_lt (hy i trivial).1, fun i => le_of_lt (hy i trivial).2⟩
  have hcont_at : ContinuousAt F x₀ :=
    hF_cont.continuousAt (Filter.mem_of_superset (hopen.mem_nhds hx₀) hsub_ioo)
  have hnhds : {y : Vec4 | F x₀ / 2 < F y} ∩
      (Set.pi Set.univ fun i : Fin 4 => Set.Ioo (a i) (b i)) ∈ 𝓝 x₀ :=
    Filter.inter_mem (hcont_at.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos)))
      (hopen.mem_nhds hx₀)
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨ε, hε, hball⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let a' : Vec4 := fun i => x₀ i - r
  let b' : Vec4 := fun i => x₀ i + r
  have ha'b' : a' ≤ b' := fun i => by dsimp [a', b']; linarith
  have hsub_ball : Set.Icc a' b' ⊆ Metric.ball x₀ ε := by
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have h1 := hy.1 i
    have h2 := hy.2 i
    dsimp only [a', b', r] at h1 h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hsub_icc : Set.Icc a' b' ⊆ Set.Icc a b := by
    intro y hy
    have hmem := (hball (hsub_ball hy)).2
    exact ⟨fun i => le_of_lt (hmem i trivial).1, fun i => le_of_lt (hmem i trivial).2⟩
  have hge_half : ∀ y ∈ Set.Icc a' b', F x₀ / 2 ≤ F y :=
    fun y hy => le_of_lt (hball (hsub_ball hy)).1
  have hle_big : (∫ y in Set.Icc a' b', F y) ≤ ∫ y in Set.Icc a b, F y :=
    setIntegral_mono_set hF_cont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hF_nn))
      (Eventually.of_forall hsub_icc)
  have hconst_int : IntegrableOn (fun _ : Vec4 => F x₀ / 2) (Set.Icc a' b') :=
    continuousOn_const.integrableOn_Icc
  have hge_const : (∫ _ in Set.Icc a' b', (F x₀ / 2)) ≤ ∫ y in Set.Icc a' b', F y :=
    setIntegral_mono_on hconst_int (hF_cont.mono hsub_icc).integrableOn_Icc
      measurableSet_Icc hge_half
  rw [setIntegral_const, Measure.real, Real.volume_Icc_pi_toReal ha'b'] at hge_const
  have hvol_pos : 0 < ∏ i : Fin 4, (b' i - a' i) :=
    Finset.prod_pos fun i _ => by dsimp [a', b']; linarith
  have hprod_pos : 0 < (∏ i : Fin 4, (b' i - a' i)) * (F x₀ / 2) :=
    mul_pos hvol_pos (half_pos hpos)
  simp only [smul_eq_mul] at hge_const
  linarith

/-! ### 2. Non-characteristic / null-gradient dichotomy under strict `T`-null convexity -/

/-- Under `IsStrictlyTNullConvexAt4 g stationaryVec4 f p₀`, the metric gradient
`N^α = ∑_β g^{αβ}(p₀) ∂_β f(p₀)` either has `G₀ = g(N, N) ≠ 0`, or is null (`G₀ = 0`) and
satisfies `(D²f)_{p₀}(N, N) < 0`. Consequently `G₀² - ε (D²f)_{p₀}(N, N) > 0` for all small `ε > 0`,
covering both non-characteristic and null-hypersurface points `p₀` without extra hypotheses. -/
lemma strict_T_null_convex_grad_dichotomy4
    {g : Sym2Field4} {f : Vec4 → ℝ} {p₀ : Vec4}
    (hlor : IsLorentzianMatrix4 (g p₀))
    (hconv : IsStrictlyTNullConvexAt4 g stationaryVec4 f p₀) :
    let N : Vec4 := fun α => ∑ β : Fin 4, (g p₀)⁻¹ α β * pderiv4 β f p₀
    let G₀ : ℝ := ∑ α : Fin 4, N α * pderiv4 α f p₀
    G₀ ≠ 0 ∨ (G₀ = 0 ∧ covHessian4 g f p₀ N N < 0) := by
  rcases hconv with ⟨hTf, ⟨μ₀, hμ₀⟩, hnull_hess⟩
  intro N G₀
  by_cases hG : G₀ = 0
  · right
    refine ⟨hG, hnull_hess N ?_ ?_ ?_ ?_⟩
    · -- `N ≠ 0` since `g p₀ *ᵥ N = pderiv4 · f p₀` and `pderiv4 μ₀ f p₀ ≠ 0`
      have hdet : IsUnit (g p₀).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
      have hmul : ∀ β : Fin 4, ∑ α : Fin 4, g p₀ β α * N α = pderiv4 β f p₀ := by
        intro β
        have h1 : (g p₀ * (g p₀)⁻¹) = 1 := Matrix.mul_nonsing_inv (g p₀) hdet
        calc
          ∑ α : Fin 4, g p₀ β α * N α
            = ∑ γ : Fin 4, (∑ α : Fin 4, g p₀ β α * (g p₀)⁻¹ α γ) * pderiv4 γ f p₀ := by
                dsimp [N]; simp only [Fin.sum_univ_four]; ring
          _ = ∑ γ : Fin 4, ((g p₀ * (g p₀)⁻¹) β γ) * pderiv4 γ f p₀ := rfl
          _ = pderiv4 β f p₀ := by rw [h1]; simp [Matrix.one_apply]
      intro hN0
      apply hμ₀
      rw [← hmul μ₀, hN0]
      simp
    · exact hG
    · -- `quadForm4 (g p₀) N = G₀ = 0`
      have hdet : IsUnit (g p₀).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
      have h1 : (g p₀ * (g p₀)⁻¹) = 1 := Matrix.mul_nonsing_inv (g p₀) hdet
      have hmul : ∀ α : Fin 4, ∑ β : Fin 4, g p₀ α β * N β = pderiv4 α f p₀ := by
        intro α
        calc
          ∑ β : Fin 4, g p₀ α β * N β
            = ∑ γ : Fin 4, ((g p₀ * (g p₀)⁻¹) α γ) * pderiv4 γ f p₀ := by
                dsimp [N, Matrix.mul_apply]; simp only [Fin.sum_univ_four]; ring
          _ = pderiv4 α f p₀ := by rw [h1]; simp [Matrix.one_apply]
      calc
        quadForm4 (g p₀) N
          = ∑ α : Fin 4, N α * (∑ β : Fin 4, g p₀ α β * N β) := by
              unfold quadForm4 bilinForm4
              exact Finset.sum_congr rfl fun α _ => by simp only [Finset.mul_sum, mul_assoc]
        _ = G₀ := Finset.sum_congr rfl fun α _ => by rw [hmul α]
        _ = 0 := hG
    · -- `bilinForm4 (g p₀) (stationaryVec4 p₀) N = dirDeriv4 f p₀ (stationaryVec4 p₀) = 0`
      have hdet : IsUnit (g p₀).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
      have h1 : (g p₀ * (g p₀)⁻¹) = 1 := Matrix.mul_nonsing_inv (g p₀) hdet
      have hmul : ∀ α : Fin 4, ∑ β : Fin 4, g p₀ α β * N β = pderiv4 α f p₀ := by
        intro α
        calc
          ∑ β : Fin 4, g p₀ α β * N β
            = ∑ γ : Fin 4, ((g p₀ * (g p₀)⁻¹) α γ) * pderiv4 γ f p₀ := by
                dsimp [N, Matrix.mul_apply]; simp only [Fin.sum_univ_four]; ring
          _ = pderiv4 α f p₀ := by rw [h1]; simp [Matrix.one_apply]
      calc
        bilinForm4 (g p₀) (stationaryVec4 p₀) N
          = ∑ α : Fin 4, stationaryVec4 p₀ α * (∑ β : Fin 4, g p₀ α β * N β) := by
              unfold bilinForm4
              exact Finset.sum_congr rfl fun α _ => by simp only [Finset.mul_sum, mul_assoc]
        _ = dirDeriv4 f p₀ (stationaryVec4 p₀) :=
              Finset.sum_congr rfl fun α _ => by rw [hmul α]
        _ = 0 := hTf
  · exact Or.inl hG

/-! ### 3. Quantitative `T`-conditional pseudoconvexity S-lemma on `ℝ⁴` -/

/-- Euclidean unit 3-sphere `S³ = {X ∈ ℝ⁴ | ∑_α (X_α)² = 1}`. -/
private def unitSphere4 : Set Vec4 :=
  {X : Vec4 | ∑ α : Fin 4, (X α) ^ 2 = 1}

private lemma sum_sq_pos_of_ne_zero4 {X : Vec4} (hX : X ≠ 0) :
    0 < ∑ α : Fin 4, (X α) ^ 2 := by
  by_contra hle
  have hle' : ∑ α : Fin 4, (X α) ^ 2 ≤ 0 := not_lt.mp hle
  apply hX
  ext α
  simp only [Pi.zero_apply]
  have h0 : (X α) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun β _ => sq_nonneg (X β)) (Finset.mem_univ α)).trans hle'
  nlinarith [sq_nonneg (X α)]

private lemma norm_to_unitSphere4 {X : Vec4} (hX : X ≠ 0) :
    let r := Real.sqrt (∑ α : Fin 4, (X α) ^ 2)
    0 < r ∧ r ^ 2 = ∑ α : Fin 4, (X α) ^ 2 ∧
      (r⁻¹ : ℝ) • X ∈ unitSphere4 ∧ X = r • ((r⁻¹ : ℝ) • X) := by
  have hpos := sum_sq_pos_of_ne_zero4 hX
  let r := Real.sqrt (∑ α : Fin 4, (X α) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = ∑ α : Fin 4, (X α) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  refine ⟨hr_pos, hr_sq, ?_, ?_⟩
  · dsimp [unitSphere4]
    have h1 : (∑ α : Fin 4, (r⁻¹ * X α) ^ 2) = (r ^ 2)⁻¹ * ∑ α : Fin 4, (X α) ^ 2 := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1, hr_sq, inv_mul_cancel₀ (ne_of_gt hpos)]
  · ext α; simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_inv_cancel_left₀ (ne_of_gt hr_pos) (X α)).symm

private lemma isCompact_unitSphere4 : IsCompact unitSphere4 := by
  have hclosed : IsClosed unitSphere4 :=
    isClosed_eq (continuous_finsetSum Finset.univ fun α _ => (continuous_apply α).pow 2)
      continuous_const
  have hsub : unitSphere4 ⊆ Metric.closedBall (0 : Vec4) 1 := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro α
    have hsq : (X α) ^ 2 ≤ 1 := by
      rw [← hX]
      exact Finset.single_le_sum (fun β _ => sq_nonneg (X β)) (Finset.mem_univ α)
    simpa using (sq_le_one_iff_abs_le_one (X α)).mp hsq
  exact (isCompact_closedBall (0 : Vec4) 1).of_isClosed_subset hclosed hsub

private lemma unitSphere4_ne_zero {X : Vec4} (hX : X ∈ unitSphere4) : X ≠ 0 := by
  intro h0
  simp [unitSphere4, h0] at hX

private lemma continuous_quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Continuous (quadForm4 M) := by
  unfold quadForm4 bilinForm4
  exact continuous_finsetSum Finset.univ fun μ _ =>
    continuous_finsetSum Finset.univ fun ν _ =>
      ((continuous_apply μ).mul continuous_const).mul (continuous_apply ν)

private lemma quadForm4_smul' (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (X : Vec4) :
    quadForm4 M (c • X) = c ^ 2 * quadForm4 M X := by
  unfold quadForm4 bilinForm4
  simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

private lemma quadForm4_add_mat (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (X : Vec4) :
    quadForm4 (M₁ + ρ • M₂) X = quadForm4 M₁ X + ρ * quadForm4 M₂ X := by
  unfold quadForm4 bilinForm4
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

private lemma bilinForm4_symm_of_isSymm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (X Y : Vec4) : bilinForm4 M X Y = bilinForm4 M Y X := by
  have hs : ∀ a b : Fin 4, M a b = M b a := fun a b => by
    have := congr_fun (congr_fun hM b) a
    simpa [Matrix.transpose_apply] using this
  unfold bilinForm4
  simp only [Fin.sum_univ_four, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]; ring

private lemma quadForm4_add_smul_of_isSymm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (X V : Vec4) (t : ℝ) :
    quadForm4 M (X + t • V) =
      quadForm4 M X + 2 * t * bilinForm4 M X V + t ^ 2 * quadForm4 M V := by
  have h1 : quadForm4 M (X + t • V) =
      quadForm4 M X + t * (bilinForm4 M X V + bilinForm4 M V X) + t ^ 2 * quadForm4 M V := by
    unfold quadForm4 bilinForm4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  rw [h1, bilinForm4_symm_of_isSymm hM V X]; ring

/-- **Lorentzian Finsler S-Lemma**: if `M` is Lorentzian on `ℝ⁴` and `K₀` is a symmetric `4 × 4`
matrix strictly positive on the nonzero null cone `{X ∈ S³ | quadForm4 M X = 0}`, then there exist
`μ : ℝ` and `c₁ > 0` such that `c₁ ∑_α (X_α)² ≤ quadForm4 K₀ X + μ quadForm4 M X` for all `X ∈ ℝ⁴`. -/
private lemma lorentzian_finsler_s_lemma4
    {M K₀ : Matrix (Fin 4) (Fin 4) ℝ}
    (hlor : IsLorentzianMatrix4 M) (hK₀_symm : K₀.IsSymm)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hnull : ∀ X ∈ unitSphere4, quadForm4 M X = 0 → c₀ ≤ quadForm4 K₀ X) :
    ∃ (μ c₁ : ℝ), 0 < c₁ ∧
      ∀ X : Vec4, c₁ * (∑ α : Fin 4, (X α) ^ 2) ≤ quadForm4 K₀ X + μ * quadForm4 M X := by
  have hqM_cont := continuous_quadForm4 M
  have hqK_cont := continuous_quadForm4 K₀
  have hnull_hom : ∀ X : Vec4, X ≠ 0 → quadForm4 M X = 0 →
      c₀ * (∑ α : Fin 4, (X α) ^ 2) ≤ quadForm4 K₀ X := by
    intro X hX0 hMX0
    obtain ⟨_, hr_sq, hU_sph, hXU⟩ := norm_to_unitSphere4 hX0
    let r := Real.sqrt (∑ α : Fin 4, (X α) ^ 2)
    let U : Vec4 := r⁻¹ • X
    have hMU : quadForm4 M U = 0 := by
      rw [quadForm4_smul', hMX0, mul_zero]
    have hKU : c₀ ≤ quadForm4 K₀ U := hnull U hU_sph hMU
    have hKX : quadForm4 K₀ X = r ^ 2 * quadForm4 K₀ U := by
      calc quadForm4 K₀ X = quadForm4 K₀ (r • U) := congr_arg (quadForm4 K₀) hXU
        _ = r ^ 2 * quadForm4 K₀ U := quadForm4_smul' K₀ r U
    rw [hKX, ← hr_sq, mul_comm c₀]
    exact mul_le_mul_of_nonneg_left hKU (sq_nonneg r)
  -- Existence of spacelike `X_pw ∈ S³` with `0 < quadForm4 M X_pw`
  obtain ⟨t_lor, _, ht_orth_pos⟩ := hlor.timelike_split
  have hCplus_ne : {X ∈ unitSphere4 | 0 < quadForm4 M X}.Nonempty := by
    let w : Vec4 := fun ν => ∑ μ : Fin 4, t_lor μ * M μ ν
    let u : Vec4 := if w 0 ≠ 0 ∨ w 1 ≠ 0 then mkVec4 (w 1) (-w 0) 0 0 else mkVec4 1 0 0 0
    have hu_ne : u ≠ 0 := by
      by_cases hw : w 0 ≠ 0 ∨ w 1 ≠ 0
      · simp only [u, hw, ↓reduceIte]; intro h0
        rcases hw with hw0 | hw1
        · exact hw0 (neg_eq_zero.mp (by simpa using congr_fun h0 1))
        · exact hw1 (by simpa using congr_fun h0 0)
      · simp only [u, hw, ↓reduceIte]; intro h0
        have : (1 : ℝ) = 0 := by simpa using congr_fun h0 0
        norm_num at this
    have hu_orth : bilinForm4 M t_lor u = 0 := by
      have hbf : bilinForm4 M t_lor u = ∑ ν : Fin 4, w ν * u ν := by
        unfold bilinForm4; dsimp [w]; simp only [Fin.sum_univ_four]; ring
      rw [hbf]
      by_cases hw : w 0 ≠ 0 ∨ w 1 ≠ 0
      · simp only [u, hw, ↓reduceIte, Fin.sum_univ_four,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]; ring
      · have hw0 : w 0 = 0 := not_ne_iff.mp (not_or.mp hw).1
        simp only [u, hw, ↓reduceIte, Fin.sum_univ_four,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
        rw [hw0]; ring
    have hu_pos : 0 < quadForm4 M u := ht_orth_pos u hu_orth hu_ne
    obtain ⟨hr_pos, _, hU_sph, _⟩ := norm_to_unitSphere4 hu_ne
    refine ⟨(Real.sqrt (∑ α : Fin 4, (u α) ^ 2))⁻¹ • u, hU_sph, ?_⟩
    rw [quadForm4_smul']
    exact mul_pos (pow_pos (inv_pos.mpr hr_pos) 2) hu_pos
  -- Uniform band `|quadForm4 M X| ≤ δ'` on `S³` where `quadForm4 K₀ X ≥ c₀ / 2`
  have hband : ∃ δ' : ℝ, 0 < δ' ∧
      ∀ X ∈ unitSphere4, |quadForm4 M X| ≤ δ' → c₀ / 2 ≤ quadForm4 K₀ X := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ X ∈ unitSphere4,
        |quadForm4 M X| ≤ 1 / ((n : ℝ) + 1) ∧ quadForm4 K₀ X < c₀ / 2 := by
      intro n
      have h1 : ¬ (∀ X ∈ unitSphere4, |quadForm4 M X| ≤ 1 / ((n : ℝ) + 1) →
          c₀ / 2 ≤ quadForm4 K₀ X) := fun h => hnot ⟨1 / ((n : ℝ) + 1), by positivity, h⟩
      push Not at h1; exact h1
    choose Yn hYn_sph hYn_M hYn_lt using hseq
    obtain ⟨Ys, hYs_sph, φ, hφ_mono, hφ_lim⟩ := isCompact_unitSphere4.tendsto_subseq hYn_sph
    have hMY_zero : quadForm4 M Ys = 0 := by
      have h1 : Tendsto (fun k => |quadForm4 M (Yn (φ k))|) atTop (𝓝 |quadForm4 M Ys|) :=
        ((hqM_cont.tendsto Ys).comp hφ_lim).abs
      have h2 : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      have hle0 : |quadForm4 M Ys| ≤ 0 :=
        le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hYn_M (φ k))
      exact abs_nonpos_iff.mp hle0
    have hge : c₀ ≤ quadForm4 K₀ Ys := hnull Ys hYs_sph hMY_zero
    have hle : quadForm4 K₀ Ys ≤ c₀ / 2 :=
      le_of_tendsto ((hqK_cont.tendsto Ys).comp hφ_lim)
        (Eventually.of_forall fun k => le_of_lt (hYn_lt (φ k)))
    linarith
  rcases hband with ⟨δ', hδ'_pos, hband_le⟩
  obtain ⟨X_pw, hXpw_sph, hXpw_pos⟩ := hCplus_ne
  obtain ⟨X_kmin, _, hXkmin⟩ :=
    isCompact_unitSphere4.exists_isMinOn ⟨X_pw, hXpw_sph⟩ hqK_cont.continuousOn
  let S_ρ : Set ℝ := {ρ : ℝ | ∀ X ∈ unitSphere4, 0 < quadForm4 M X →
    0 ≤ quadForm4 K₀ X + ρ * quadForm4 M X}
  have hS_ne : S_ρ.Nonempty := by
    refine ⟨(|quadForm4 K₀ X_kmin| + 1) / δ', fun X hX_sph hX_pos => ?_⟩
    by_cases hle : quadForm4 M X ≤ δ'
    · have hk : c₀ / 2 ≤ quadForm4 K₀ X :=
        hband_le X hX_sph (by rw [abs_of_pos hX_pos]; exact hle)
      have hnn : 0 ≤ ((|quadForm4 K₀ X_kmin| + 1) / δ') * quadForm4 M X := by positivity
      linarith
    · have hgt : δ' < quadForm4 M X := not_le.mp hle
      have hk_ge : -(|quadForm4 K₀ X_kmin|) ≤ quadForm4 K₀ X :=
        (neg_abs_le _).trans (hXkmin hX_sph)
      have hmul : |quadForm4 K₀ X_kmin| + 1 ≤
          ((|quadForm4 K₀ X_kmin| + 1) / δ') * quadForm4 M X := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ'_pos]
        nlinarith [abs_nonneg (quadForm4 K₀ X_kmin)]
      linarith
  have hS_bdd : BddBelow S_ρ := by
    refine ⟨-(|quadForm4 K₀ X_pw| + 1) / quadForm4 M X_pw, fun ρ hρ => ?_⟩
    have h0 := hρ X_pw hXpw_sph hXpw_pos
    rw [div_le_iff₀ hXpw_pos]
    nlinarith [le_abs_self (quadForm4 K₀ X_pw)]
  let ρ₀ : ℝ := sInf S_ρ
  let K_ρ : Matrix (Fin 4) (Fin 4) ℝ := K₀ + ρ₀ • M
  have hKρ_symm : K_ρ.IsSymm := hK₀_symm.add (hlor.symm.smul ρ₀)
  have hρ₀_plus : ∀ X ∈ unitSphere4, 0 < quadForm4 M X → 0 ≤ quadForm4 K_ρ X := by
    intro X hX_sph hX_pos
    rw [quadForm4_add_mat]
    by_contra hlt
    have hlt' : quadForm4 K₀ X + ρ₀ * quadForm4 M X < 0 := not_le.mp hlt
    have hlt_div : ρ₀ < -quadForm4 K₀ X / quadForm4 M X :=
      (lt_div_iff₀ hX_pos).mpr (by linarith)
    have hlb : -quadForm4 K₀ X / quadForm4 M X ≤ ρ₀ :=
      le_csInf hS_ne fun ρ hρ =>
        (div_le_iff₀ hX_pos).mpr (by linarith [hρ X hX_sph hX_pos])
    linarith
  -- Attainability of `quadForm4 K_ρ X₀ = 0` at some `X₀ ∈ S³` with `0 < quadForm4 M X₀`
  have hX₀_exists : ∃ X₀ ∈ unitSphere4, 0 < quadForm4 M X₀ ∧ quadForm4 K_ρ X₀ = 0 := by
    have hseq : ∀ n : ℕ, ∃ X ∈ unitSphere4, 0 < quadForm4 M X ∧
        quadForm4 K₀ X + (ρ₀ - 1 / ((n : ℝ) + 1)) * quadForm4 M X < 0 := by
      intro n
      have hnot_mem : ρ₀ - 1 / ((n : ℝ) + 1) ∉ S_ρ := by
        intro hmem
        have hle := csInf_le hS_bdd hmem
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      dsimp [S_ρ] at hnot_mem; push Not at hnot_mem; exact hnot_mem
    choose Zn hZn_sph hZn_pos hZn_lt using hseq
    obtain ⟨X₀, hX₀_sph, φ, hφ_mono, hφ_lim⟩ := isCompact_unitSphere4.tendsto_subseq hZn_sph
    have hM_lim := (hqM_cont.tendsto X₀).comp hφ_lim
    have hK_lim := (hqK_cont.tendsto X₀).comp hφ_lim
    have hM_nn : 0 ≤ quadForm4 M X₀ :=
      ge_of_tendsto hM_lim (Eventually.of_forall fun k => le_of_lt (hZn_pos (φ k)))
    have hsum_le0 : quadForm4 K_ρ X₀ ≤ 0 := by
      rw [quadForm4_add_mat]
      have hcoef : Tendsto (fun k => ρ₀ - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (ρ₀ - 0)) :=
        tendsto_const_nhds.sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
      rw [sub_zero] at hcoef
      exact le_of_tendsto (hK_lim.add (hcoef.mul hM_lim))
        (Eventually.of_forall fun k => le_of_lt (hZn_lt (φ k)))
    have hM_pos : 0 < quadForm4 M X₀ := by
      by_contra hnp
      have hM0 : quadForm4 M X₀ = 0 := le_antisymm (not_lt.mp hnp) hM_nn
      have hkpos : c₀ ≤ quadForm4 K₀ X₀ := hnull X₀ hX₀_sph hM0
      rw [quadForm4_add_mat, hM0, mul_zero, add_zero] at hsum_le0
      linarith
    exact ⟨X₀, hX₀_sph, hM_pos, le_antisymm hsum_le0 (hρ₀_plus X₀ hX₀_sph hM_pos)⟩
  rcases hX₀_exists with ⟨X₀, hX₀_sph, hX₀_pos, hX₀_eq0⟩
  have hK_plus_all : ∀ Y : Vec4, 0 < quadForm4 M Y → 0 ≤ quadForm4 K_ρ Y := by
    intro Y hY_pos
    have hY_ne : Y ≠ 0 := by intro h0; simp [quadForm4, bilinForm4, h0] at hY_pos
    obtain ⟨hr_pos, _, hU_sph, hYU⟩ := norm_to_unitSphere4 hY_ne
    let U := (Real.sqrt (∑ α : Fin 4, (Y α) ^ 2))⁻¹ • Y
    have hU_pos : 0 < quadForm4 M U := by
      rw [quadForm4_smul']; exact mul_pos (pow_pos (inv_pos.mpr hr_pos) 2) hY_pos
    have hKY : quadForm4 K_ρ Y = (Real.sqrt (∑ α : Fin 4, (Y α) ^ 2)) ^ 2 * quadForm4 K_ρ U := by
      calc quadForm4 K_ρ Y = quadForm4 K_ρ ((Real.sqrt (∑ α : Fin 4, (Y α) ^ 2)) • U) :=
          congr_arg (quadForm4 K_ρ) hYU
        _ = (Real.sqrt (∑ α : Fin 4, (Y α) ^ 2)) ^ 2 * quadForm4 K_ρ U :=
          quadForm4_smul' K_ρ _ U
    rw [hKY]
    exact mul_nonneg (sq_nonneg _) (hρ₀_plus U hU_sph hU_pos)
  -- Interior minimum at `X₀` on `{Y | 0 < quadForm4 M Y}` gives `bilinForm4 K_ρ X₀ V = 0` & `0 ≤ quadForm4 K_ρ V`
  have hB_zero_and_nn : ∀ V : Vec4, bilinForm4 K_ρ X₀ V = 0 ∧ 0 ≤ quadForm4 K_ρ V := by
    intro V
    have hcurv_cont : Continuous (fun t : ℝ => quadForm4 M (X₀ + t • V)) :=
      hqM_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hpos0 : 0 < quadForm4 M (X₀ + (0 : ℝ) • V) := by simpa using hX₀_pos
    have hnhds : {t : ℝ | 0 < quadForm4 M (X₀ + t • V)} ∈ 𝓝 (0 : ℝ) :=
      hcurv_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos0)
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hineq : ∀ t : ℝ, |t| < ε →
        0 ≤ 2 * t * bilinForm4 K_ρ X₀ V + t ^ 2 * quadForm4 K_ρ V := by
      intro t ht
      have hmem : t ∈ Metric.ball (0 : ℝ) ε := by simpa [Real.dist_eq] using ht
      have h0 := hK_plus_all (X₀ + t • V) (hball hmem)
      rw [quadForm4_add_smul_of_isSymm hKρ_symm X₀ V t, hX₀_eq0, zero_add] at h0
      exact h0
    have hB0 : bilinForm4 K_ρ X₀ V = 0 := by
      by_contra hne
      let b := bilinForm4 K_ρ X₀ V
      let q := quadForm4 K_ρ V
      let t₁ : ℝ := min (ε / 2) (|b| / (|q| + 1))
      have ht₁_pos : 0 < t₁ := lt_min (half_pos hε) (div_pos (abs_pos.mpr hne) (by positivity))
      have ht₁_lt : t₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have ht₁_bd : t₁ * |q| < |b| := by
        have h1 : t₁ * (|q| + 1) ≤ |b| := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        nlinarith [abs_nonneg q]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hi := hineq t₁ (by rw [abs_of_pos ht₁_pos]; exact ht₁_lt)
        have hqv : t₁ ^ 2 * q ≤ t₁ ^ 2 * |q| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        rw [abs_of_neg hneg] at ht₁_bd
        nlinarith
      · have hi := hineq (-t₁) (by rw [abs_neg, abs_of_pos ht₁_pos]; exact ht₁_lt)
        have hqv : (-t₁) ^ 2 * q ≤ t₁ ^ 2 * |q| := by
          rw [neg_sq]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        rw [abs_of_pos hpos] at ht₁_bd
        nlinarith
    refine ⟨hB0, ?_⟩
    have hi := hineq (ε / 2) (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    rw [hB0, mul_zero, zero_add] at hi
    exact nonneg_of_mul_nonneg_right hi (pow_pos (half_pos hε) 2)
  -- Strict positivity of `quadForm4 K_ρ` on `S³ ∩ {quadForm4 M ≤ 0}`
  have hK_strict_nonpos : ∀ X ∈ unitSphere4, quadForm4 M X ≤ 0 → 0 < quadForm4 K_ρ X := by
    intro X₁ hX₁_sph hX₁_le
    rcases eq_or_lt_of_le hX₁_le with hX₁_eq0 | hX₁_neg
    · rw [quadForm4_add_mat, hX₁_eq0, mul_zero, add_zero]
      exact lt_of_lt_of_le hc₀_pos (hnull X₁ hX₁_sph hX₁_eq0)
    · have hnn := (hB_zero_and_nn X₁).2
      by_contra hnp
      have hK₁_eq0 : quadForm4 K_ρ X₁ = 0 := le_antisymm (not_lt.mp hnp) hnn
      let γ : ℝ → Vec4 := fun s => (1 - s) • X₁ + s • X₀
      have hγ_cont : ContinuousOn (fun s => quadForm4 M (γ s)) (Set.Icc 0 1) :=
        (hqM_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
      have h0_mem : (0 : ℝ) ∈ Set.Icc (quadForm4 M (γ 0)) (quadForm4 M (γ 1)) := by
        simp only [γ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
        exact ⟨le_of_lt hX₁_neg, le_of_lt hX₀_pos⟩
      obtain ⟨s₀, hs₀_mem, hs₀_null⟩ := intermediate_value_Icc zero_le_one hγ_cont h0_mem
      have hs₀_lt1 : s₀ < 1 := by
        rcases eq_or_lt_of_le hs₀_mem.2 with rfl | hlt
        · simp [γ] at hs₀_null; linarith
        · exact hlt
      have hγ_ne : γ s₀ ≠ 0 := by
        intro h0
        have hrel : X₁ = (-(s₀ / (1 - s₀))) • X₀ := by
          ext α
          have hα : (1 - s₀) * X₁ α + s₀ * X₀ α = 0 := congr_fun h0 α
          have h1s : 1 - s₀ ≠ 0 := by linarith
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp [h1s]; linarith
        have hq1 : quadForm4 M X₁ = (-(s₀ / (1 - s₀))) ^ 2 * quadForm4 M X₀ := by
          rw [hrel, quadForm4_smul']
        have : 0 ≤ quadForm4 M X₁ := by rw [hq1]; exact mul_nonneg (sq_nonneg _) (le_of_lt hX₀_pos)
        linarith
      dsimp only at hs₀_null
      have hK_γ_pos : 0 < quadForm4 K_ρ (γ s₀) := by
        rw [quadForm4_add_mat, hs₀_null, mul_zero, add_zero]
        exact lt_of_lt_of_le (mul_pos hc₀_pos (sum_sq_pos_of_ne_zero4 hγ_ne))
          (hnull_hom (γ s₀) hγ_ne hs₀_null)
      have hK_γ_zero : quadForm4 K_ρ (γ s₀) = 0 := by
        have hlin : γ s₀ = (1 - s₀) • (X₁ + (s₀ / (1 - s₀)) • X₀) := by
          ext α; dsimp [γ]
          have h1s : 1 - s₀ ≠ 0 := by linarith
          field_simp [h1s]
        rw [hlin, quadForm4_smul', quadForm4_add_smul_of_isSymm hKρ_symm X₁ X₀,
            bilinForm4_symm_of_isSymm hKρ_symm X₁ X₀,
            (hB_zero_and_nn X₁).1, hK₁_eq0, hX₀_eq0]
        ring
      linarith
  -- Perturb `ρ₀` to `μ = ρ₀ + τ` (`τ > 0`) for strict positivity on all of `S³`
  have hKρ_cont := continuous_quadForm4 K_ρ
  let C_np : Set Vec4 := {X ∈ unitSphere4 | quadForm4 M X ≤ 0}
  have hCnp_cpt : IsCompact C_np :=
    isCompact_unitSphere4.inter_right (isClosed_le hqM_cont continuous_const)
  have hη_exists : ∃ η : ℝ, 0 < η ∧ ∀ X ∈ C_np, η ≤ quadForm4 K_ρ X := by
    by_cases hne : C_np.Nonempty
    · obtain ⟨Xm, hXm_mem, hXm_min⟩ := hCnp_cpt.exists_isMinOn hne hKρ_cont.continuousOn
      exact ⟨quadForm4 K_ρ Xm, hK_strict_nonpos Xm hXm_mem.1 hXm_mem.2, fun X hX => hXm_min hX⟩
    · exact ⟨1, zero_lt_one, fun X hX => False.elim (hne ⟨X, hX⟩)⟩
  rcases hη_exists with ⟨η, hη_pos, hη_le⟩
  have hδ''_exists : ∃ δ'' : ℝ, 0 < δ'' ∧
      ∀ X ∈ unitSphere4, quadForm4 M X ≤ δ'' → η / 2 ≤ quadForm4 K_ρ X := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ X ∈ unitSphere4,
        quadForm4 M X ≤ 1 / ((n : ℝ) + 1) ∧ quadForm4 K_ρ X < η / 2 := by
      intro n
      have h1 : ¬ (∀ X ∈ unitSphere4, quadForm4 M X ≤ 1 / ((n : ℝ) + 1) →
          η / 2 ≤ quadForm4 K_ρ X) := fun h => hnot ⟨1 / ((n : ℝ) + 1), by positivity, h⟩
      push Not at h1; exact h1
    choose Wn hWn_sph hWn_M hWn_lt using hseq
    obtain ⟨Ws, hWs_sph, φ, hφ_mono, hφ_lim⟩ := isCompact_unitSphere4.tendsto_subseq hWn_sph
    have hM_le0 : quadForm4 M Ws ≤ 0 :=
      le_of_tendsto_of_tendsto ((hqM_cont.tendsto Ws).comp hφ_lim)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun k => hWn_M (φ k))
    have hge : η ≤ quadForm4 K_ρ Ws := hη_le Ws ⟨hWs_sph, hM_le0⟩
    have hle : quadForm4 K_ρ Ws ≤ η / 2 :=
      le_of_tendsto ((hKρ_cont.tendsto Ws).comp hφ_lim)
        (Eventually.of_forall fun k => le_of_lt (hWn_lt (φ k)))
    linarith
  rcases hδ''_exists with ⟨δ'', hδ''_pos, hδ''_le⟩
  obtain ⟨X_qmax, _, hXqmax⟩ :=
    isCompact_unitSphere4.exists_isMaxOn ⟨X₀, hX₀_sph⟩ hqM_cont.abs.continuousOn
  let M_q : ℝ := |quadForm4 M X_qmax| + 1
  have hMq_pos : 0 < M_q := by dsimp [M_q]; positivity
  let τ : ℝ := (η / 4) / M_q
  have hτ_pos : 0 < τ := div_pos (by linarith) hMq_pos
  let c₁ : ℝ := min (η / 4) (τ * δ'')
  have hc₁_pos : 0 < c₁ := lt_min (by linarith) (mul_pos hτ_pos hδ''_pos)
  refine ⟨ρ₀ + τ, c₁, hc₁_pos, fun X => ?_⟩
  by_cases hX0 : X = 0
  · simp [hX0, quadForm4, bilinForm4]
  · obtain ⟨_, hr_sq, hU_sph, hXU⟩ := norm_to_unitSphere4 hX0
    let r := Real.sqrt (∑ α : Fin 4, (X α) ^ 2)
    let U : Vec4 := r⁻¹ • X
    have hU_ineq : c₁ ≤ quadForm4 K_ρ U + τ * quadForm4 M U := by
      by_cases hq : quadForm4 M U ≤ δ''
      · have hk : η / 2 ≤ quadForm4 K_ρ U := hδ''_le U hU_sph hq
        have hq_abs : |quadForm4 M U| ≤ M_q := by
          have hmax : |quadForm4 M U| ≤ |quadForm4 M X_qmax| := hXqmax hU_sph
          dsimp [M_q]; linarith
        have hτq : -(η / 4) ≤ τ * quadForm4 M U := by
          have h1 : |τ * quadForm4 M U| ≤ η / 4 := by
            rw [abs_mul, abs_of_pos hτ_pos]; dsimp [τ]
            rw [div_mul_eq_mul_div, div_le_iff₀ hMq_pos]; nlinarith
          linarith [neg_abs_le (τ * quadForm4 M U)]
        linarith [min_le_left (η / 4) (τ * δ'')]
      · have hgt : δ'' < quadForm4 M U := not_le.mp hq
        have hk : 0 ≤ quadForm4 K_ρ U := (hB_zero_and_nn U).2
        have hτq : τ * δ'' ≤ τ * quadForm4 M U :=
          mul_le_mul_of_nonneg_left (le_of_lt hgt) (le_of_lt hτ_pos)
        linarith [min_le_right (η / 4) (τ * δ'')]
    rw [quadForm4_add_mat] at hU_ineq
    have hKX : quadForm4 K₀ X = r ^ 2 * quadForm4 K₀ U := by
      calc quadForm4 K₀ X = quadForm4 K₀ (r • U) := congr_arg (quadForm4 K₀) hXU
        _ = r ^ 2 * quadForm4 K₀ U := quadForm4_smul' K₀ r U
    have hMX : quadForm4 M X = r ^ 2 * quadForm4 M U := by
      calc quadForm4 M X = quadForm4 M (r • U) := congr_arg (quadForm4 M) hXU
        _ = r ^ 2 * quadForm4 M U := quadForm4_smul' M r U
    rw [hKX, hMX]
    have hfactor :
        r ^ 2 * quadForm4 K₀ U + (ρ₀ + τ) * (r ^ 2 * quadForm4 M U) =
        (∑ α : Fin 4, (X α) ^ 2) * (quadForm4 K₀ U + (ρ₀ + τ) * quadForm4 M U) := by
      rw [hr_sq]; ring
    rw [hfactor, mul_comm c₁]
    exact mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Quantitative `T`-Conditional Lorentzian S-Lemma** (generalizing Ionescu–Klainerman
`J. Amer. Math. Soc.` 26 (2013) Lemma 2.11(a) and `Invent. Math.` 175 (2009) `(3.8)` to
arbitrary `IsStrictlyTNullConvexAt4` defining functions):
if `g(p₀)` is Lorentzian and `f` is strictly `T`-null-convex at `p₀`, then there exist
`μ : ℝ`, `A₁ > 0`, and `c₁ > 0` such that for every `X ∈ ℝ⁴`,
`c₁ ∑_α (X_α)² ≤ μ g_{p₀}(X, X) - (D²f)_{p₀}(X, X) + A₁ (X(f)(p₀)² + g_{p₀}(T(p₀), X)²)`. -/
lemma t_conditional_pseudoconvex_s_lemma4
    {g : Sym2Field4} {f : Vec4 → ℝ} {p₀ : Vec4}
    (hlor : IsLorentzianMatrix4 (g p₀))
    (hconv : IsStrictlyTNullConvexAt4 g stationaryVec4 f p₀) :
    ∃ (μ A₁ c₁ : ℝ), 0 < A₁ ∧ 0 < c₁ ∧
      ∀ X : Vec4,
        c₁ * (∑ α : Fin 4, (X α) ^ 2) ≤
          (μ * quadForm4 (g p₀) X - covHessian4 g f p₀ X X) +
          A₁ * ((dirDeriv4 f p₀ X) ^ 2 +
                (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2) := by
  rcases hconv with ⟨_, _, hnull_neg⟩
  let H_mat : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν =>
    -(1 / 2 : ℝ) *
      ((pderiv4 μ (pderiv4 ν f) p₀ - ∑ σ : Fin 4, christoffel4 g p₀ σ μ ν * pderiv4 σ f p₀) +
       (pderiv4 ν (pderiv4 μ f) p₀ - ∑ σ : Fin 4, christoffel4 g p₀ σ ν μ * pderiv4 σ f p₀))
  have hH_symm : H_mat.IsSymm := by
    ext μ ν; change H_mat ν μ = H_mat μ ν; dsimp [H_mat]; ring
  have hH_quad : ∀ X : Vec4, quadForm4 H_mat X = -covHessian4 g f p₀ X X := by
    intro X; unfold quadForm4 bilinForm4 covHessian4
    dsimp [H_mat]; simp only [Fin.sum_univ_four]; ring
  let df_v : Vec4 := fun μ => pderiv4 μ f p₀
  let T_low : Vec4 := fun ν => ∑ μ : Fin 4, stationaryVec4 p₀ μ * g p₀ μ ν
  let P_mat : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν =>
    df_v μ * df_v ν + T_low μ * T_low ν
  have hP_symm : P_mat.IsSymm := by
    ext μ ν; change P_mat ν μ = P_mat μ ν; dsimp [P_mat]; ring
  have hP_quad : ∀ X : Vec4,
      quadForm4 P_mat X =
        (dirDeriv4 f p₀ X) ^ 2 + (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 := by
    intro X; unfold quadForm4 bilinForm4 dirDeriv4
    dsimp [P_mat, df_v, T_low]; simp only [Fin.sum_univ_four]; ring
  have hqM_cont := continuous_quadForm4 (g p₀)
  have hqH_cont := continuous_quadForm4 H_mat
  have hqP_cont := continuous_quadForm4 P_mat
  have hP_nn : ∀ X : Vec4, 0 ≤ quadForm4 P_mat X := fun X => by
    rw [hP_quad]; positivity
  -- Step 1: Uniform positivity `δ₀ > 0` of `quadForm4 H_mat` on `S³ ∩ {q_g = 0} ∩ {q_P = 0}`
  let Z_set : Set Vec4 := {X ∈ unitSphere4 | quadForm4 (g p₀) X = 0 ∧ quadForm4 P_mat X = 0}
  have hZ_cpt : IsCompact Z_set :=
    isCompact_unitSphere4.inter_right
      ((isClosed_eq hqM_cont continuous_const).inter (isClosed_eq hqP_cont continuous_const))
  have hδ₀_exists : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ X ∈ Z_set, δ₀ ≤ quadForm4 H_mat X := by
    by_cases hZ_ne : Z_set.Nonempty
    · obtain ⟨X₀, hX₀_mem, hX₀_min⟩ := hZ_cpt.exists_isMinOn hZ_ne hqH_cont.continuousOn
      have hP0 : (dirDeriv4 f p₀ X₀) ^ 2 + (bilinForm4 (g p₀) (stationaryVec4 p₀) X₀) ^ 2 = 0 := by
        rw [← hP_quad]; exact hX₀_mem.2.2
      have hdf0 : dirDeriv4 f p₀ X₀ = 0 := by
        nlinarith [sq_nonneg (dirDeriv4 f p₀ X₀),
          sq_nonneg (bilinForm4 (g p₀) (stationaryVec4 p₀) X₀)]
      have hT0 : bilinForm4 (g p₀) (stationaryVec4 p₀) X₀ = 0 := by
        nlinarith [sq_nonneg (dirDeriv4 f p₀ X₀),
          sq_nonneg (bilinForm4 (g p₀) (stationaryVec4 p₀) X₀)]
      have hpos : 0 < quadForm4 H_mat X₀ := by
        rw [hH_quad]
        exact neg_pos.mpr (hnull_neg X₀ (unitSphere4_ne_zero hX₀_mem.1) hdf0 hX₀_mem.2.1 hT0)
      exact ⟨quadForm4 H_mat X₀, hpos, fun X hX => hX₀_min hX⟩
    · exact ⟨1, zero_lt_one, fun X hX => False.elim (hZ_ne ⟨X, hX⟩)⟩
  rcases hδ₀_exists with ⟨δ₀, hδ₀_pos, hδ₀_le⟩
  -- Step 2: Penalization on `N_set = S³ ∩ {q_g = 0}` gives `A₁ > 0` with `q_H + A₁ q_P ≥ δ₀ / 2`
  let N_set : Set Vec4 := {X ∈ unitSphere4 | quadForm4 (g p₀) X = 0}
  have hN_cpt : IsCompact N_set :=
    isCompact_unitSphere4.inter_right (isClosed_eq hqM_cont continuous_const)
  have hpen_exists : ∃ A₁ : ℝ, 0 < A₁ ∧
      ∀ X ∈ N_set, δ₀ / 2 ≤ quadForm4 H_mat X + A₁ * quadForm4 P_mat X := by
    by_contra hnot
    have hseq : ∀ n : ℕ, ∃ X ∈ N_set,
        quadForm4 H_mat X + ((n : ℝ) + 1) * quadForm4 P_mat X < δ₀ / 2 := by
      intro n
      have h1 : ¬ (∀ X ∈ N_set, δ₀ / 2 ≤ quadForm4 H_mat X + ((n : ℝ) + 1) * quadForm4 P_mat X) :=
        fun h => hnot ⟨(n : ℝ) + 1, by positivity, h⟩
      push Not at h1; exact h1
    choose Xn hXn_mem hXn_lt using hseq
    obtain ⟨Xs, hXs_mem, φ, hφ_mono, hφ_lim⟩ := hN_cpt.tendsto_subseq hXn_mem
    have hH_lim := (hqH_cont.tendsto Xs).comp hφ_lim
    have hP_lim := (hqP_cont.tendsto Xs).comp hφ_lim
    obtain ⟨X_min, _, hmin⟩ := hN_cpt.exists_isMinOn ⟨Xn 0, hXn_mem 0⟩ hqH_cont.continuousOn
    have hP_zero : quadForm4 P_mat Xs = 0 := by
      by_contra hP_ne
      have hP_pos : 0 < quadForm4 P_mat Xs := lt_of_le_of_ne (hP_nn Xs) (Ne.symm hP_ne)
      have hev_P : ∀ᶠ k in atTop, quadForm4 P_mat Xs / 2 < quadForm4 P_mat (Xn (φ k)) :=
        hP_lim.eventually (Ioi_mem_nhds (half_lt_self hP_pos))
      obtain ⟨M_nat, hM_gt⟩ :=
        exists_nat_gt ((δ₀ / 2 - quadForm4 H_mat X_min) / (quadForm4 P_mat Xs / 2))
      have hev_φ : ∀ᶠ k in atTop, M_nat ≤ φ k :=
        hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop M_nat)
      obtain ⟨k, hkP, hkφ⟩ := (hev_P.and hev_φ).exists
      have hmin_k : quadForm4 H_mat X_min ≤ quadForm4 H_mat (Xn (φ k)) := hmin (hXn_mem (φ k))
      have hlt_k := hXn_lt (φ k)
      have hcast : (M_nat : ℝ) ≤ ((φ k : ℕ) : ℝ) + 1 := by
        have : (M_nat : ℝ) ≤ ((φ k : ℕ) : ℝ) := by exact_mod_cast hkφ
        linarith
      have hmul1 : (M_nat : ℝ) * (quadForm4 P_mat Xs / 2) ≤
          (((φ k : ℕ) : ℝ) + 1) * quadForm4 P_mat (Xn (φ k)) :=
        mul_le_mul hcast (le_of_lt hkP) (le_of_lt (half_pos hP_pos)) (by positivity)
      have hmul2 : δ₀ / 2 - quadForm4 H_mat X_min < (M_nat : ℝ) * (quadForm4 P_mat Xs / 2) :=
        (div_lt_iff₀ (half_pos hP_pos)).mp hM_gt
      linarith
    have hge : δ₀ ≤ quadForm4 H_mat Xs := hδ₀_le Xs ⟨hXs_mem.1, hXs_mem.2, hP_zero⟩
    have hle : quadForm4 H_mat Xs ≤ δ₀ / 2 := by
      refine le_of_tendsto hH_lim (Eventually.of_forall fun k => ?_)
      dsimp only [Function.comp_apply]
      have hnn : 0 ≤ (((φ k : ℕ) : ℝ) + 1) * quadForm4 P_mat (Xn (φ k)) :=
        mul_nonneg (by positivity) (hP_nn _)
      linarith [hXn_lt (φ k)]
    linarith
  rcases hpen_exists with ⟨A₁, hA₁_pos, hpen_le⟩
  -- Step 3: Apply `lorentzian_finsler_s_lemma4` to `K₀ = H_mat + A₁ • P_mat`
  let K₀ : Matrix (Fin 4) (Fin 4) ℝ := H_mat + A₁ • P_mat
  have hK₀_symm : K₀.IsSymm := hH_symm.add (hP_symm.smul A₁)
  obtain ⟨μ, c₁, hc₁_pos, hS⟩ := lorentzian_finsler_s_lemma4 hlor hK₀_symm (half_pos hδ₀_pos)
    (fun X hX_sph hX_null => by
      rw [quadForm4_add_mat]
      exact hpen_le X ⟨hX_sph, hX_null⟩)
  refine ⟨μ, A₁, c₁, hA₁_pos, hc₁_pos, fun X => ?_⟩
  have h := hS X
  rw [quadForm4_add_mat, hH_quad, hP_quad] at h
  linarith

/-! ### 4. Pointwise covariant wave & transport Carleman divergence identities -/

/-- Covariant divergence `(D_α X^α)(x) = ∑_α (∂_α X^α(x) + ∑_τ Γ^α_{ατ}(x) X^τ(x))`. -/
def covDivVec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) : ℝ :=
  ∑ α : Fin 4, covDerivVecSlot4 g X x α α

/-- Metric gradient vector field `(∇_g φ)^α(x) = ∑_β g^{αβ}(x) ∂_β φ(x)`. -/
def gradVec4 (g : Sym2Field4) (φ : Vec4 → ℝ) : VecField4 :=
  fun x α => ∑ β : Fin 4, (g x)⁻¹ α β * pderiv4 β φ x

/-- Metric gradient pairing `g^{αβ}(x) ∂_α φ₁(x) ∂_β φ₂(x)`. -/
def gradPair4 (g : Sym2Field4) (φ₁ φ₂ : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β * pderiv4 α φ₁ x * pderiv4 β φ₂ x

/-- Metric squared gradient `g^{αβ}(x) ∂_α φ(x) ∂_β φ(x)`. -/
def gradNormSq4 (g : Sym2Field4) (φ : Vec4 → ℝ) (x : Vec4) : ℝ :=
  gradPair4 g φ φ x

/-- Covariant Hessian entry `(D_α D_β φ)(x) = ∂_α ∂_β φ(x) - ∑_σ Γ^σ_{αβ}(x) ∂_σ φ(x)`. -/
def covHessEntry4 (g : Sym2Field4) (φ : Vec4 → ℝ) (x : Vec4) (α β : Fin 4) : ℝ :=
  pderiv4 α (pderiv4 β φ) x - ∑ σ : Fin 4, christoffel4 g x σ α β * pderiv4 σ φ x

lemma covHessian4_eq_sum_covHessEntry4 (g : Sym2Field4) (φ : Vec4 → ℝ) (x : Vec4) (u v : Vec4) :
    covHessian4 g φ x u v =
      ∑ α : Fin 4, ∑ β : Fin 4, covHessEntry4 g φ x α β * u α * v β := rfl

lemma covHessEntry4_symm {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hφ : ContDiffAt ℝ 2 φ x) (α β : Fin 4) :
    covHessEntry4 g φ x α β = covHessEntry4 g φ x β α := by
  unfold covHessEntry4
  rw [pderiv4_comm α β hφ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx σ α β]

/-- Coordinate divergence with volume density `√(-det g)`:
`∑_α ∂_α (√(-det g) X^α) = √(-det g) D_α X^α`. -/
lemma sum_pderiv4_sqrt_neg_det_mul_eq_covDivVec4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {X : VecField4} {x : Vec4} (hx : x ∈ U)
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x) :
    (∑ α : Fin 4, pderiv4 α (fun y => Real.sqrt (-(g y).det) * X y α) x) =
      Real.sqrt (-(g x).det) * covDivVec4 g X x := by
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hpos : 0 < -(g x).det := neg_pos.mpr (hg.lorentzian x hx).det_neg
  have hsqrt_diff : DifferentiableAt ℝ (fun z => Real.sqrt (-(g z).det)) x :=
    (differentiableAt_matrix_det4 hg_diff).neg.sqrt (ne_of_gt hpos)
  have hexp : ∀ α : Fin 4,
      pderiv4 α (fun y => Real.sqrt (-(g y).det) * X y α) x =
        Real.sqrt (-(g x).det) *
          (pderiv4 α (fun y => X y α) x +
            (∑ τ : Fin 4, christoffel4 g x τ α τ) * X x α) := by
    intro α
    rw [pderiv4_mul hsqrt_diff (hX α) α, pderiv4_sqrt_neg_det4 hg hx α]
    ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  unfold covDivVec4 covDerivVecSlot4
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [christoffel4_symm_on hg.open_domain (fun z hz => (hg.lorentzian z hz).symm) hx α τ α]

lemma covDivVec4_smul {g : Sym2Field4} {φ : Vec4 → ℝ} {X : VecField4} {x : Vec4}
    (hφ : DifferentiableAt ℝ φ x)
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x) :
    covDivVec4 g (fun y α => φ y * X y α) x =
      dirDeriv4 φ x (X x) + φ x * covDivVec4 g X x := by
  unfold covDivVec4 covDerivVecSlot4 dirDeriv4
  have hp : ∀ α : Fin 4,
      pderiv4 α (fun y => φ y * X y α) x =
        pderiv4 α φ x * X x α + φ x * pderiv4 α (fun y => X y α) x :=
    fun α => pderiv4_mul hφ (hX α) α
  simp_rw [hp]
  simp only [Fin.sum_univ_four]; ring

lemma covDivVec4_add {g : Sym2Field4} {X Y : VecField4} {x : Vec4}
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x)
    (hY : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => Y y α) x) :
    covDivVec4 g (fun y α => X y α + Y y α) x =
      covDivVec4 g X x + covDivVec4 g Y x := by
  unfold covDivVec4 covDerivVecSlot4
  have hp : ∀ α : Fin 4, pderiv4 α (fun y => X y α + Y y α) x =
      pderiv4 α (fun y => X y α) x + pderiv4 α (fun y => Y y α) x :=
    fun α => pderiv4_add (hX α) (hY α) α
  simp_rw [hp]; simp only [Fin.sum_univ_four]; ring

lemma covDivVec4_sub {g : Sym2Field4} {X Y : VecField4} {x : Vec4}
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x)
    (hY : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => Y y α) x) :
    covDivVec4 g (fun y α => X y α - Y y α) x =
      covDivVec4 g X x - covDivVec4 g Y x := by
  unfold covDivVec4 covDerivVecSlot4
  have hp : ∀ α : Fin 4, pderiv4 α (fun y => X y α - Y y α) x =
      pderiv4 α (fun y => X y α) x - pderiv4 α (fun y => Y y α) x :=
    fun α => pderiv4_sub (hX α) (hY α) α
  simp_rw [hp]; simp only [Fin.sum_univ_four]; ring

lemma covDerivVecSlot4_gradVec4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hφ : ContDiffAt ℝ 2 φ x) (α γ : Fin 4) :
    covDerivVecSlot4 g (gradVec4 g φ) x α γ =
      ∑ β : Fin 4, (g x)⁻¹ α β * covHessEntry4 g φ x γ β := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hgi_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ a b) x :=
    fun a b => differentiableAt_matrix_inv_entry4 hg_diff hdet a b
  have hdφ_diff : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b φ) x :=
    fun b => (contDiffAt_pderiv4 (n := 1) b hφ (by norm_num)).differentiableAt one_ne_zero
  unfold covDerivVecSlot4 gradVec4 covHessEntry4
  rw [pderiv4_sum Finset.univ (fun β _ => (hgi_diff α β).fun_mul (hdφ_diff β)) γ]
  have hp : ∀ β : Fin 4,
      pderiv4 γ (fun y => (g y)⁻¹ α β * pderiv4 β φ y) x =
        pderiv4 γ (fun y => (g y)⁻¹ α β) x * pderiv4 β φ x +
        (g x)⁻¹ α β * pderiv4 γ (pderiv4 β φ) x :=
    fun β => pderiv4_mul (hgi_diff α β) (hdφ_diff β) γ
  simp_rw [hp, pderiv4_inv_metric_eq_christoffel_sum hg hx γ α]
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  simp only [Fin.sum_univ_four]
  simp_rw [his 1 0, his 2 0, his 3 0, his 2 1, his 3 1, his 3 2]
  ring

lemma covDivVec4_gradVec4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hφ : ContDiffAt ℝ 2 φ x) :
    covDivVec4 g (gradVec4 g φ) x = waveOp4 g φ x := by
  unfold covDivVec4 waveOp4
  simp_rw [covDerivVecSlot4_gradVec4 hg hx hφ]
  rfl

lemma pderiv4_gradPair4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ₁ φ₂ : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hφ₁ : ContDiffAt ℝ 2 φ₁ x) (hφ₂ : ContDiffAt ℝ 2 φ₂ x) (γ : Fin 4) :
    pderiv4 γ (gradPair4 g φ₁ φ₂) x =
      (∑ α : Fin 4, covHessEntry4 g φ₁ x γ α * gradVec4 g φ₂ x α) +
      (∑ β : Fin 4, gradVec4 g φ₁ x β * covHessEntry4 g φ₂ x γ β) := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hgi_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ a b) x :=
    fun a b => differentiableAt_matrix_inv_entry4 hg_diff hdet a b
  have hd1 : ∀ a : Fin 4, DifferentiableAt ℝ (pderiv4 a φ₁) x :=
    fun a => (contDiffAt_pderiv4 (n := 1) a hφ₁ (by norm_num)).differentiableAt one_ne_zero
  have hd2 : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b φ₂) x :=
    fun b => (contDiffAt_pderiv4 (n := 1) b hφ₂ (by norm_num)).differentiableAt one_ne_zero
  unfold gradPair4 gradVec4 covHessEntry4
  rw [pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
    ((hgi_diff α β).fun_mul (hd1 α)).fun_mul (hd2 β)) γ]
  have hinner : ∀ α : Fin 4,
      pderiv4 γ (fun y => ∑ β : Fin 4, (g y)⁻¹ α β * pderiv4 α φ₁ y * pderiv4 β φ₂ y) x =
        ∑ β : Fin 4,
          ((pderiv4 γ (fun y => (g y)⁻¹ α β) x * pderiv4 α φ₁ x +
            (g x)⁻¹ α β * pderiv4 γ (pderiv4 α φ₁) x) * pderiv4 β φ₂ x +
           (g x)⁻¹ α β * pderiv4 α φ₁ x * pderiv4 γ (pderiv4 β φ₂) x) := by
    intro α
    rw [pderiv4_sum Finset.univ (fun β _ =>
      ((hgi_diff α β).fun_mul (hd1 α)).fun_mul (hd2 β)) γ]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul ((hgi_diff α β).fun_mul (hd1 α)) (hd2 β) γ,
        pderiv4_mul (hgi_diff α β) (hd1 α) γ]
  simp_rw [hinner, pderiv4_inv_metric_eq_christoffel_sum hg hx γ]
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  simp only [Fin.sum_univ_four]
  simp_rw [his 1 0, his 2 0, his 3 0, his 2 1, his 3 1, his 3 2]
  ring

lemma quadForm4_gradVec4_eq_gradNormSq4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (φ : Vec4 → ℝ) {x : Vec4} (hx : x ∈ U) :
    quadForm4 (g x) (gradVec4 g φ x) = gradNormSq4 g φ x := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hmul : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hdet
  have hmul_entry : ∀ γ β : Fin 4,
      (∑ α : Fin 4, (g x)⁻¹ γ α * g x α β) = if γ = β then 1 else 0 := fun γ β => by
    have h := congr_fun (congr_fun hmul γ) β
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hrow : ∀ β : Fin 4, ∑ α : Fin 4, g x α β * gradVec4 g φ x α = pderiv4 β φ x := by
    intro β
    have hexp : (∑ α : Fin 4, g x α β * gradVec4 g φ x α) =
        ∑ γ : Fin 4, (∑ α : Fin 4, (g x)⁻¹ γ α * g x α β) * pderiv4 γ φ x := by
      unfold gradVec4
      have h1 : ∀ α : Fin 4, g x α β * (∑ γ : Fin 4, (g x)⁻¹ α γ * pderiv4 γ φ x) =
          ∑ γ : Fin 4, ((g x)⁻¹ γ α * g x α β) * pderiv4 γ φ x := by
        intro α; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [his α γ]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => (Finset.sum_mul _ _ _).symm
    rw [hexp]
    simp_rw [hmul_entry]
    simp
  calc
    quadForm4 (g x) (gradVec4 g φ x)
      = ∑ β : Fin 4, (∑ α : Fin 4, g x α β * gradVec4 g φ x α) * gradVec4 g φ x β := by
          unfold quadForm4 bilinForm4
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring)
    _ = ∑ β : Fin 4, pderiv4 β φ x * gradVec4 g φ x β :=
          Finset.sum_congr rfl fun β _ => by rw [hrow β]
    _ = gradNormSq4 g φ x := by
          unfold gradNormSq4 gradPair4 gradVec4
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [his β γ]; ring

lemma bilinForm4_stationaryVec4_gradVec4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (φ : Vec4 → ℝ) {x : Vec4} (hx : x ∈ U) :
    bilinForm4 (g x) (stationaryVec4 x) (gradVec4 g φ x) = pderiv4 0 φ x := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hdet
  have hmul_entry : ∀ α β : Fin 4,
      (∑ ν : Fin 4, g x α ν * (g x)⁻¹ ν β) = if α = β then 1 else 0 := fun α β => by
    have h := congr_fun (congr_fun hmul α) β
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hrow : ∀ α : Fin 4, ∑ ν : Fin 4, g x α ν * gradVec4 g φ x ν = pderiv4 α φ x := by
    intro α
    have hexp : (∑ ν : Fin 4, g x α ν * gradVec4 g φ x ν) =
        ∑ β : Fin 4, (∑ ν : Fin 4, g x α ν * (g x)⁻¹ ν β) * pderiv4 β φ x := by
      unfold gradVec4
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hexp]
    simp_rw [hmul_entry]
    simp
  calc
    bilinForm4 (g x) (stationaryVec4 x) (gradVec4 g φ x)
      = ∑ α : Fin 4, stationaryVec4 x α * (∑ ν : Fin 4, g x α ν * gradVec4 g φ x ν) := by
          unfold bilinForm4
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
    _ = ∑ α : Fin 4, stationaryVec4 x α * pderiv4 α φ x :=
          Finset.sum_congr rfl fun α _ => by rw [hrow α]
    _ = pderiv4 0 φ x := by
          unfold stationaryVec4 basisVec4; simp

/-- Exponentially conjugated covariant wave operator (Ionescu–Klainerman `Invent. Math.` 175
(2009), eq. `(3.13)`):
`e^{-λ f_ε} □_g (e^{λ f_ε} ψ) = □_g ψ + 2 λ g^{αβ} ∂_α f_ε ∂_β ψ + λ² |∇f_ε|_g² ψ + λ (□_g f_ε) ψ`. -/
lemma exp_conj_waveOp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {f_ε ψ : Vec4 → ℝ} (lam : ℝ)
    {x : Vec4} (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f_ε x) (hψ : ContDiffAt ℝ 2 ψ x) :
    Real.exp (-lam * f_ε x) * waveOp4 g (fun y => Real.exp (lam * f_ε y) * ψ y) x =
      waveOp4 g ψ x + 2 * lam * gradPair4 g f_ε ψ x +
      lam ^ 2 * gradNormSq4 g f_ε x * ψ x + lam * waveOp4 g f_ε x * ψ x := by
  have hf1 : ∀ z, ContDiffAt ℝ 2 f_ε z → DifferentiableAt ℝ f_ε z :=
    fun _ h => (h.of_le one_le_two).differentiableAt one_ne_zero
  have hψ1 : ∀ z, ContDiffAt ℝ 2 ψ z → DifferentiableAt ℝ ψ z :=
    fun _ h => (h.of_le one_le_two).differentiableAt one_ne_zero
  have hexp_cd : ContDiffAt ℝ 2 (fun y => Real.exp (lam * f_ε y)) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hf)
  have h_ev1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => Real.exp (lam * f_ε y) * ψ y) =ᶠ[𝓝 x]
        fun y => Real.exp (lam * f_ε y) * (lam * pderiv4 ν f_ε y * ψ y + pderiv4 ν ψ y) := by
    intro ν
    have hev_f : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f_ε y := hf.eventually (by simp)
    have hev_ψ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ψ y := hψ.eventually (by simp)
    filter_upwards [hev_f, hev_ψ] with y hyf hyψ
    have hdf : DifferentiableAt ℝ f_ε y := hf1 y hyf
    have hdψ : DifferentiableAt ℝ ψ y := hψ1 y hyψ
    have hde : DifferentiableAt ℝ (fun z => Real.exp (lam * f_ε z)) y :=
      ( hdf.const_mul lam ).exp
    have hp_exp : pderiv4 ν (fun z => Real.exp (lam * f_ε z)) y =
        Real.exp (lam * f_ε y) * (lam * pderiv4 ν f_ε y) := by
      unfold pderiv4
      have h1 : HasFDerivAt (fun z => Real.exp (lam * f_ε z))
          (Real.exp (lam * f_ε y) • (lam • fderiv ℝ f_ε y)) y :=
        (hdf.hasFDerivAt.const_smul lam).exp
      rw [h1.fderiv]; simp [smul_eq_mul]
    rw [pderiv4_mul hde hdψ ν, hp_exp]; ring
  have hp1_x : ∀ ν : Fin 4,
      pderiv4 ν (fun y => Real.exp (lam * f_ε y) * ψ y) x =
        Real.exp (lam * f_ε x) * (lam * pderiv4 ν f_ε x * ψ x + pderiv4 ν ψ x) :=
    fun ν => (h_ev1 ν).self_of_nhds
  have hp2_x : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun y => Real.exp (lam * f_ε y) * ψ y)) x =
        Real.exp (lam * f_ε x) *
          (lam ^ 2 * pderiv4 μ f_ε x * pderiv4 ν f_ε x * ψ x +
           lam * pderiv4 μ (pderiv4 ν f_ε) x * ψ x +
           lam * pderiv4 ν f_ε x * pderiv4 μ ψ x +
           lam * pderiv4 μ f_ε x * pderiv4 ν ψ x +
           pderiv4 μ (pderiv4 ν ψ) x) := by
    intro μ ν
    rw [pderiv4_eq_of_eventuallyEq (h_ev1 ν) μ]
    have hdf : DifferentiableAt ℝ f_ε x := hf1 x hf
    have hdψ : DifferentiableAt ℝ ψ x := hψ1 x hψ
    have hde : DifferentiableAt ℝ (fun z => Real.exp (lam * f_ε z)) x := (hdf.const_mul lam).exp
    have hdpf : DifferentiableAt ℝ (pderiv4 ν f_ε) x :=
      (contDiffAt_pderiv4 (n := 1) ν hf (by norm_num)).differentiableAt one_ne_zero
    have hdpψ : DifferentiableAt ℝ (pderiv4 ν ψ) x :=
      (contDiffAt_pderiv4 (n := 1) ν hψ (by norm_num)).differentiableAt one_ne_zero
    have hp_exp : pderiv4 μ (fun z => Real.exp (lam * f_ε z)) x =
        Real.exp (lam * f_ε x) * (lam * pderiv4 μ f_ε x) := by
      unfold pderiv4
      have h1 : HasFDerivAt (fun z => Real.exp (lam * f_ε z))
          (Real.exp (lam * f_ε x) • (lam • fderiv ℝ f_ε x)) x :=
        (hdf.hasFDerivAt.const_smul lam).exp
      rw [h1.fderiv]; simp [smul_eq_mul]
    have hd_inner : DifferentiableAt ℝ
        (fun y => lam * pderiv4 ν f_ε y * ψ y + pderiv4 ν ψ y) x :=
      ((hdpf.const_mul lam).fun_mul hdψ).fun_add hdpψ
    rw [pderiv4_mul hde hd_inner μ, hp_exp,
        pderiv4_add ((hdpf.const_mul lam).fun_mul hdψ) hdpψ μ,
        pderiv4_mul (hdpf.const_mul lam) hdψ μ,
        pderiv4_const_mul hdpf lam μ]
    ring
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hexp_cancel : Real.exp (-lam * f_ε x) * Real.exp (lam * f_ε x) = 1 := by
    rw [← Real.exp_add]; simp
  have hpair_swap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * (lam * pderiv4 ν f_ε x * pderiv4 μ ψ x)) =
        lam * gradPair4 g f_ε ψ x := by
    unfold gradPair4
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [his ν μ]; ring
  unfold waveOp4 gradNormSq4
  simp_rw [hp2_x, hp1_x]
  have hterm : ∀ μ ν : Fin 4,
      (g x)⁻¹ μ ν *
        (Real.exp (lam * f_ε x) *
          (lam ^ 2 * pderiv4 μ f_ε x * pderiv4 ν f_ε x * ψ x +
           lam * pderiv4 μ (pderiv4 ν f_ε) x * ψ x +
           lam * pderiv4 ν f_ε x * pderiv4 μ ψ x +
           lam * pderiv4 μ f_ε x * pderiv4 ν ψ x +
           pderiv4 μ (pderiv4 ν ψ) x) -
         ∑ σ : Fin 4, christoffel4 g x σ μ ν *
          (Real.exp (lam * f_ε x) * (lam * pderiv4 σ f_ε x * ψ x + pderiv4 σ ψ x))) =
      Real.exp (lam * f_ε x) *
        (((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν ψ) x -
            ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ ψ x) +
          (g x)⁻¹ μ ν * (lam * pderiv4 ν f_ε x * pderiv4 μ ψ x)) +
         ((g x)⁻¹ μ ν * (lam * pderiv4 μ f_ε x * pderiv4 ν ψ x) +
          ((g x)⁻¹ μ ν * pderiv4 μ f_ε x * pderiv4 ν f_ε x) * (lam ^ 2 * ψ x) +
          ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν f_ε) x -
            ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f_ε x)) * (lam * ψ x))) := by
    intro μ ν
    simp_rw [show ∀ σ : Fin 4,
        christoffel4 g x σ μ ν *
          (Real.exp (lam * f_ε x) * (lam * pderiv4 σ f_ε x * ψ x + pderiv4 σ ψ x)) =
        Real.exp (lam * f_ε x) *
          (lam * ψ x * (christoffel4 g x σ μ ν * pderiv4 σ f_ε x) +
           christoffel4 g x σ μ ν * pderiv4 σ ψ x) from fun _ => by ring]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, hexp_cancel, one_mul]
  simp_rw [Finset.sum_add_distrib]
  rw [hpair_swap]
  have hpair_direct :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * (lam * pderiv4 μ f_ε x * pderiv4 ν ψ x)) =
        lam * gradPair4 g f_ε ψ x := by
    unfold gradPair4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by ring
  have hnsq_pull :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((g x)⁻¹ μ ν * pderiv4 μ f_ε x * pderiv4 ν f_ε x) * (lam ^ 2 * ψ x)) =
      gradPair4 g f_ε f_ε x * (lam ^ 2 * ψ x) := by
    unfold gradPair4
    simp_rw [← Finset.sum_mul]
  have hwf_pull :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν f_ε) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f_ε x)) * (lam * ψ x)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν f_ε) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ f_ε x)) * (lam * ψ x) := by
    simp_rw [← Finset.sum_mul]
  rw [hpair_direct, hnsq_pull, hwf_pull]
  ring

/-- Carleman wave energy-momentum vector field `J^α(x)` (Ionescu–Klainerman `Invent. Math.` 175
(2009), eqs. `(3.19)`–`(3.20)`). -/
def carlemanWaveVec4 (g : Sym2Field4) (f_ε w : Vec4 → ℝ) (lam : ℝ) (ψ : Vec4 → ℝ) : VecField4 :=
  fun y α =>
    2 * gradPair4 g f_ε ψ y * gradVec4 g ψ y α -
    gradNormSq4 g ψ y * gradVec4 g f_ε y α -
    2 * w y * ψ y * gradVec4 g ψ y α +
    (ψ y) ^ 2 * gradVec4 g w y α +
    lam ^ 2 * (ψ y) ^ 2 * gradNormSq4 g f_ε y * gradVec4 g f_ε y α

/-- **Pointwise Wave Carleman Divergence Identity** (Ionescu–Klainerman `Invent. Math.` 175
(2009), Steps 5–6, eqs. `(3.17)`, `(3.19)`, `(3.20)`):
with `w = μ₁ - ½ □_g f_ε`, `(□_g ψ + λ² |∇f_ε|_g² ψ) (2 (∇f_ε · ∇ψ) - 2 w ψ)` splits into the
exact covariant divergence `covDivVec4 g (carlemanWaveVec4 ...)` plus the 1-jet quadratic form
`2 (μ₁ g(∇ψ, ∇ψ) - D²f_ε(∇ψ, ∇ψ))` and the 0-jet weight
`ψ² (2 λ² (-μ₁ |∇f_ε|_g² - D²f_ε(∇f_ε, ∇f_ε)) - □_g w)`. -/
lemma waveOp4_carleman_covDiv_identity
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {f_ε w ψ : Vec4 → ℝ} (μ₁ lam : ℝ)
    (hw_def : ∀ y ∈ U, w y = μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y)
    {x : Vec4} (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f_ε x) (hw : ContDiffAt ℝ 2 w x) (hψ : ContDiffAt ℝ 2 ψ x) :
    (waveOp4 g ψ x + lam ^ 2 * gradNormSq4 g f_ε x * ψ x) *
        (2 * gradPair4 g f_ε ψ x - 2 * w x * ψ x) =
      covDivVec4 g (carlemanWaveVec4 g f_ε w lam ψ) x +
      2 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ x) -
           covHessian4 g f_ε x (gradVec4 g ψ x) (gradVec4 g ψ x)) +
      (ψ x) ^ 2 *
        (2 * lam ^ 2 *
          (-μ₁ * gradNormSq4 g f_ε x -
           covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) -
         waveOp4 g w x) := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hg.open_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hgi_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ a b) x :=
    fun a b => differentiableAt_matrix_inv_entry4 hg_diff hdet a b
  have hdf1 : DifferentiableAt ℝ f_ε x := (hf.of_le one_le_two).differentiableAt one_ne_zero
  have hdw1 : DifferentiableAt ℝ w x := (hw.of_le one_le_two).differentiableAt one_ne_zero
  have hdψ1 : DifferentiableAt ℝ ψ x := (hψ.of_le one_le_two).differentiableAt one_ne_zero
  have hdψ_sq : DifferentiableAt ℝ (fun y => (ψ y) ^ 2) x := hdψ1.pow 2
  have hdpf : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b f_ε) x :=
    fun b => (contDiffAt_pderiv4 (n := 1) b hf (by norm_num)).differentiableAt one_ne_zero
  have hdpw : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b w) x :=
    fun b => (contDiffAt_pderiv4 (n := 1) b hw (by norm_num)).differentiableAt one_ne_zero
  have hdpψ : ∀ b : Fin 4, DifferentiableAt ℝ (pderiv4 b ψ) x :=
    fun b => (contDiffAt_pderiv4 (n := 1) b hψ (by norm_num)).differentiableAt one_ne_zero
  have hd_gradf : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => gradVec4 g f_ε y α) x :=
    fun α => DifferentiableAt.fun_sum fun β _ => (hgi_diff α β).fun_mul (hdpf β)
  have hd_gradw : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => gradVec4 g w y α) x :=
    fun α => DifferentiableAt.fun_sum fun β _ => (hgi_diff α β).fun_mul (hdpw β)
  have hd_gradψ : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => gradVec4 g ψ y α) x :=
    fun α => DifferentiableAt.fun_sum fun β _ => (hgi_diff α β).fun_mul (hdpψ β)
  have hd_pair : DifferentiableAt ℝ (gradPair4 g f_ε ψ) x :=
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hgi_diff α β).fun_mul (hdpf α)).fun_mul (hdpψ β)
  have hd_nsqψ : DifferentiableAt ℝ (gradNormSq4 g ψ) x := by
    unfold gradNormSq4 gradPair4
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hgi_diff α β).fun_mul (hdpψ α)).fun_mul (hdpψ β)
  have hd_nsqf : DifferentiableAt ℝ (gradNormSq4 g f_ε) x := by
    unfold gradNormSq4 gradPair4
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hgi_diff α β).fun_mul (hdpf α)).fun_mul (hdpf β)
  -- Split `carlemanWaveVec4` into 5 summands
  let J₁ : VecField4 := fun y α => (2 * gradPair4 g f_ε ψ y) * gradVec4 g ψ y α
  let J₂ : VecField4 := fun y α => gradNormSq4 g ψ y * gradVec4 g f_ε y α
  let J₃ : VecField4 := fun y α => (2 * w y * ψ y) * gradVec4 g ψ y α
  let J₄ : VecField4 := fun y α => (ψ y) ^ 2 * gradVec4 g w y α
  let J₅ : VecField4 := fun y α => (lam ^ 2 * (ψ y) ^ 2 * gradNormSq4 g f_ε y) * gradVec4 g f_ε y α
  have hdJ₁ : ∀ α, DifferentiableAt ℝ (fun y => J₁ y α) x :=
    fun α => (hd_pair.const_mul 2).fun_mul (hd_gradψ α)
  have hdJ₂ : ∀ α, DifferentiableAt ℝ (fun y => J₂ y α) x :=
    fun α => hd_nsqψ.fun_mul (hd_gradf α)
  have hdJ₃ : ∀ α, DifferentiableAt ℝ (fun y => J₃ y α) x :=
    fun α => ((hdw1.const_mul 2).fun_mul hdψ1).fun_mul (hd_gradψ α)
  have hdJ₄ : ∀ α, DifferentiableAt ℝ (fun y => J₄ y α) x :=
    fun α => hdψ_sq.fun_mul (hd_gradw α)
  have hdJ₅ : ∀ α, DifferentiableAt ℝ (fun y => J₅ y α) x :=
    fun α => ((hdψ_sq.const_mul (lam ^ 2)).fun_mul hd_nsqf).fun_mul (hd_gradf α)
  have hJ_split : covDivVec4 g (carlemanWaveVec4 g f_ε w lam ψ) x =
      covDivVec4 g J₁ x - covDivVec4 g J₂ x - covDivVec4 g J₃ x +
      covDivVec4 g J₄ x + covDivVec4 g J₅ x := by
    change covDivVec4 g (fun y α => (((J₁ y α - J₂ y α) - J₃ y α) + J₄ y α) + J₅ y α) x = _
    rw [covDivVec4_add (fun α => (((hdJ₁ α).fun_sub (hdJ₂ α)).fun_sub (hdJ₃ α)).fun_add (hdJ₄ α)) hdJ₅,
        covDivVec4_add (fun α => ((hdJ₁ α).fun_sub (hdJ₂ α)).fun_sub (hdJ₃ α)) hdJ₄,
        covDivVec4_sub (fun α => (hdJ₁ α).fun_sub (hdJ₂ α)) hdJ₃,
        covDivVec4_sub hdJ₁ hdJ₂]
  rw [hJ_split]
  dsimp only [J₁, J₂, J₃, J₄, J₅]
  rw [covDivVec4_smul (hd_pair.const_mul 2) hd_gradψ,
      covDivVec4_smul hd_nsqψ hd_gradf,
      covDivVec4_smul ((hdw1.const_mul 2).fun_mul hdψ1) hd_gradψ,
      covDivVec4_smul hdψ_sq hd_gradw,
      covDivVec4_smul ((hdψ_sq.const_mul (lam ^ 2)).fun_mul hd_nsqf) hd_gradf,
      covDivVec4_gradVec4 hg hx hψ,
      covDivVec4_gradVec4 hg hx hf,
      covDivVec4_gradVec4 hg hx hw]
  -- Expand the 5 directional derivatives along `gradVec4`
  have hd_dir1 : dirDeriv4 (fun y => 2 * gradPair4 g f_ε ψ y) x (gradVec4 g ψ x) =
      2 * ∑ γ : Fin 4, gradVec4 g ψ x γ *
        ((∑ α : Fin 4, covHessEntry4 g f_ε x γ α * gradVec4 g ψ x α) +
         (∑ β : Fin 4, gradVec4 g f_ε x β * covHessEntry4 g ψ x γ β)) := by
    unfold dirDeriv4
    simp_rw [pderiv4_const_mul hd_pair 2 _, pderiv4_gradPair4 hg hx hf hψ]
    simp only [Fin.sum_univ_four]; ring
  have hd_dir2 : dirDeriv4 (gradNormSq4 g ψ) x (gradVec4 g f_ε x) =
      ∑ γ : Fin 4, gradVec4 g f_ε x γ *
        ((∑ α : Fin 4, covHessEntry4 g ψ x γ α * gradVec4 g ψ x α) +
         (∑ β : Fin 4, gradVec4 g ψ x β * covHessEntry4 g ψ x γ β)) := by
    unfold dirDeriv4 gradNormSq4
    simp_rw [pderiv4_gradPair4 hg hx hψ hψ]
  have hd_dir3 : dirDeriv4 (fun y => 2 * w y * ψ y) x (gradVec4 g ψ x) =
      2 * ψ x * (∑ γ : Fin 4, gradVec4 g ψ x γ * pderiv4 γ w x) +
      2 * w x * (∑ γ : Fin 4, gradVec4 g ψ x γ * pderiv4 γ ψ x) := by
    unfold dirDeriv4
    have hp : ∀ γ : Fin 4, pderiv4 γ (fun y => 2 * w y * ψ y) x =
        2 * pderiv4 γ w x * ψ x + 2 * w x * pderiv4 γ ψ x := by
      intro γ
      rw [pderiv4_mul (hdw1.const_mul 2) hdψ1 γ, pderiv4_const_mul hdw1 2 γ]
    simp_rw [hp]; simp only [Fin.sum_univ_four]; ring
  have hd_dir4 : dirDeriv4 (fun y => (ψ y) ^ 2) x (gradVec4 g w x) =
      2 * ψ x * (∑ γ : Fin 4, gradVec4 g w x γ * pderiv4 γ ψ x) := by
    unfold dirDeriv4
    have hp : ∀ γ : Fin 4, pderiv4 γ (fun y => (ψ y) ^ 2) x = 2 * ψ x * pderiv4 γ ψ x := by
      intro γ; simpa using pderiv4_pow hdψ1 2 γ
    simp_rw [hp]; simp only [Fin.sum_univ_four]; ring
  have hd_dir5 :
      dirDeriv4 (fun y => lam ^ 2 * (ψ y) ^ 2 * gradNormSq4 g f_ε y) x (gradVec4 g f_ε x) =
        2 * lam ^ 2 * ψ x * gradNormSq4 g f_ε x *
          (∑ γ : Fin 4, gradVec4 g f_ε x γ * pderiv4 γ ψ x) +
        lam ^ 2 * (ψ x) ^ 2 *
          (∑ γ : Fin 4, gradVec4 g f_ε x γ *
            ((∑ α : Fin 4, covHessEntry4 g f_ε x γ α * gradVec4 g f_ε x α) +
             (∑ β : Fin 4, gradVec4 g f_ε x β * covHessEntry4 g f_ε x γ β))) := by
    unfold dirDeriv4
    have hp : ∀ γ : Fin 4,
        pderiv4 γ (fun y => lam ^ 2 * (ψ y) ^ 2 * gradNormSq4 g f_ε y) x =
          lam ^ 2 * (2 * ψ x * pderiv4 γ ψ x) * gradNormSq4 g f_ε x +
          lam ^ 2 * (ψ x) ^ 2 * pderiv4 γ (gradNormSq4 g f_ε) x := by
      intro γ
      rw [pderiv4_mul (hdψ_sq.const_mul (lam ^ 2)) hd_nsqf γ,
          pderiv4_const_mul hdψ_sq (lam ^ 2) γ]
      have hsq : pderiv4 γ (fun y => (ψ y) ^ 2) x = 2 * ψ x * pderiv4 γ ψ x := by
        simpa using pderiv4_pow hdψ1 2 γ
      rw [hsq]
    simp_rw [hp]
    unfold gradNormSq4
    simp_rw [pderiv4_gradPair4 hg hx hf hf]
    simp only [Fin.sum_univ_four]; ring
  rw [hd_dir1, hd_dir2, hd_dir3, hd_dir4, hd_dir5,
      quadForm4_gradVec4_eq_gradNormSq4 hg ψ hx,
      covHessian4_eq_sum_covHessEntry4, covHessian4_eq_sum_covHessEntry4,
      hw_def x hx]
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hψ_symm : ∀ a b : Fin 4, covHessEntry4 g ψ x a b = covHessEntry4 g ψ x b a :=
    fun a b => covHessEntry4_symm hg hx hψ a b
  have hpair_fψ : (∑ γ : Fin 4, gradVec4 g f_ε x γ * pderiv4 γ ψ x) = gradPair4 g f_ε ψ x := by
    unfold gradVec4 gradPair4
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [his γ β]
  have hpair_ψψ : (∑ γ : Fin 4, gradVec4 g ψ x γ * pderiv4 γ ψ x) = gradNormSq4 g ψ x := by
    unfold gradVec4 gradNormSq4 gradPair4
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [his γ β]
  have hpair_wψ : (∑ γ : Fin 4, gradVec4 g ψ x γ * pderiv4 γ w x) =
      ∑ γ : Fin 4, gradVec4 g w x γ * pderiv4 γ ψ x := by
    unfold gradVec4
    simp only [Fin.sum_univ_four]
    simp_rw [his 1 0, his 2 0, his 3 0, his 2 1, his 3 1, his 3 2]; ring
  have hcancel_D2ψ :
      2 * (∑ γ : Fin 4, gradVec4 g ψ x γ *
        ((∑ α : Fin 4, covHessEntry4 g f_ε x γ α * gradVec4 g ψ x α) +
         (∑ β : Fin 4, gradVec4 g f_ε x β * covHessEntry4 g ψ x γ β))) -
      (∑ γ : Fin 4, gradVec4 g f_ε x γ *
        ((∑ α : Fin 4, covHessEntry4 g ψ x γ α * gradVec4 g ψ x α) +
         (∑ β : Fin 4, gradVec4 g ψ x β * covHessEntry4 g ψ x γ β))) =
      2 * ∑ α : Fin 4, ∑ β : Fin 4,
        covHessEntry4 g f_ε x α β * gradVec4 g ψ x α * gradVec4 g ψ x β := by
    simp only [Fin.sum_univ_four]
    simp_rw [hψ_symm 1 0, hψ_symm 2 0, hψ_symm 3 0, hψ_symm 2 1, hψ_symm 3 1, hψ_symm 3 2]
    ring
  rw [hpair_fψ, hpair_ψψ, hpair_wψ]
  have hstep :
      (2 * ∑ γ : Fin 4, gradVec4 g ψ x γ *
        ((∑ α : Fin 4, covHessEntry4 g f_ε x γ α * gradVec4 g ψ x α) +
         (∑ β : Fin 4, gradVec4 g f_ε x β * covHessEntry4 g ψ x γ β)) +
       2 * gradPair4 g f_ε ψ x * waveOp4 g ψ x) -
      (∑ γ : Fin 4, gradVec4 g f_ε x γ *
        ((∑ α : Fin 4, covHessEntry4 g ψ x γ α * gradVec4 g ψ x α) +
         (∑ β : Fin 4, gradVec4 g ψ x β * covHessEntry4 g ψ x γ β)) +
       gradNormSq4 g ψ x * waveOp4 g f_ε x) =
      (2 * ∑ α : Fin 4, ∑ β : Fin 4,
        covHessEntry4 g f_ε x α β * gradVec4 g ψ x α * gradVec4 g ψ x β) +
      2 * gradPair4 g f_ε ψ x * waveOp4 g ψ x -
      gradNormSq4 g ψ x * waveOp4 g f_ε x := by
    linarith [hcancel_D2ψ]
  rw [hstep]
  simp only [Fin.sum_univ_four]; ring

/-- **Pointwise Transport Carleman Divergence Identity** (Alexakis–Ionescu–Klainerman `CMP` 299
(2010), Lemma 5.8):
for `φ = e^{λ f_ε} ψ`,
`2 ψ (e^{-λ f_ε} L(φ)) = covDivVec4 g (ψ² L) + (2 λ L(f_ε) - covDivVec4 g L) ψ²`. -/
lemma transport_carleman_covDiv_identity
    {g : Sym2Field4} {L : VecField4} {f_ε ψ : Vec4 → ℝ} (lam : ℝ) {x : Vec4}
    (hL : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x)
    (hf : DifferentiableAt ℝ f_ε x) (hψ : DifferentiableAt ℝ ψ x) :
    2 * ψ x *
        (Real.exp (-lam * f_ε x) *
          dirDeriv4 (fun y => Real.exp (lam * f_ε y) * ψ y) x (L x)) =
      covDivVec4 g (fun y α => (ψ y) ^ 2 * L y α) x +
      (2 * lam * dirDeriv4 f_ε x (L x) - covDivVec4 g L x) * (ψ x) ^ 2 := by
  have hde : DifferentiableAt ℝ (fun z => Real.exp (lam * f_ε z)) x := (hf.const_mul lam).exp
  have hp_phi : ∀ α : Fin 4,
      pderiv4 α (fun y => Real.exp (lam * f_ε y) * ψ y) x =
        Real.exp (lam * f_ε x) * (lam * pderiv4 α f_ε x * ψ x + pderiv4 α ψ x) := by
    intro α
    have hp_exp : pderiv4 α (fun z => Real.exp (lam * f_ε z)) x =
        Real.exp (lam * f_ε x) * (lam * pderiv4 α f_ε x) := by
      unfold pderiv4
      have h1 : HasFDerivAt (fun z => Real.exp (lam * f_ε z))
          (Real.exp (lam * f_ε x) • (lam • fderiv ℝ f_ε x)) x :=
        (hf.hasFDerivAt.const_smul lam).exp
      rw [h1.fderiv]; simp [smul_eq_mul]
    rw [pderiv4_mul hde hψ α, hp_exp]; ring
  have hψ_sq : DifferentiableAt ℝ (fun y => (ψ y) ^ 2) x := hψ.pow 2
  rw [covDivVec4_smul hψ_sq hL]
  have hd_sq : dirDeriv4 (fun y => (ψ y) ^ 2) x (L x) = 2 * ψ x * dirDeriv4 ψ x (L x) := by
    unfold dirDeriv4
    have hp : ∀ α : Fin 4, pderiv4 α (fun y => (ψ y) ^ 2) x = 2 * ψ x * pderiv4 α ψ x := by
      intro α; simpa using pderiv4_pow hψ 2 α
    simp_rw [hp]; simp only [Fin.sum_univ_four]; ring
  rw [hd_sq]
  have hexp_cancel : Real.exp (-lam * f_ε x) * Real.exp (lam * f_ε x) = 1 := by
    rw [← Real.exp_add]; simp
  unfold dirDeriv4
  simp_rw [hp_phi]
  have hpull :
      Real.exp (-lam * f_ε x) *
        (∑ μ : Fin 4, L x μ *
          (Real.exp (lam * f_ε x) * (lam * pderiv4 μ f_ε x * ψ x + pderiv4 μ ψ x))) =
      (Real.exp (-lam * f_ε x) * Real.exp (lam * f_ε x)) *
        (∑ μ : Fin 4, L x μ * (lam * pderiv4 μ f_ε x * ψ x + pderiv4 μ ψ x)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hpull, hexp_cancel, one_mul]
  simp only [Fin.sum_univ_four]; ring

/-! ### 5. Logarithmic Carleman weight `f_ε = log h̃_ε` and uniform `T`-pseudoconvexity on `Q_ε` -/

/-- Warped level function `h̃_ε(x) = f(x) - f(p₀) + ε + ε^{12} |x - p₀|²` (Ionescu–Klainerman
`Invent. Math.` 175 (2009), eq. `(3.9)` / `(8.14)`). -/
def warpedLevel4 (f : Vec4 → ℝ) (p₀ : Vec4) (ε : ℝ) (x : Vec4) : ℝ :=
  f x - f p₀ + ε + ε ^ 12 * euclidDistSq4 p₀ x

/-- Logarithmic Carleman weight `f_ε(x) = log h̃_ε(x)`. -/
def carlemanWeight4 (f : Vec4 → ℝ) (p₀ : Vec4) (ε : ℝ) (x : Vec4) : ℝ :=
  Real.log (warpedLevel4 f p₀ ε x)

lemma mem_closedCube4_self (p₀ : Vec4) {r : ℝ} (hr : 0 ≤ r) : p₀ ∈ closedCube4 p₀ r :=
  ⟨fun _ => by linarith, fun _ => by linarith⟩

lemma abs_sub_le_of_mem_closedCube4 {p₀ x : Vec4} {r : ℝ} (hx : x ∈ closedCube4 p₀ r)
    (μ : Fin 4) : |x μ - p₀ μ| ≤ r := by
  rw [abs_le]
  exact ⟨by linarith [hx.1 μ], by linarith [hx.2 μ]⟩

lemma norm_sub_le_of_mem_closedCube4 {p₀ x : Vec4} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ closedCube4 p₀ r) : ‖x - p₀‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro μ
  simpa [Real.norm_eq_abs] using abs_sub_le_of_mem_closedCube4 hx μ

lemma euclidDistSq4_nonneg (p₀ x : Vec4) : 0 ≤ euclidDistSq4 p₀ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclidDistSq4_le_of_mem_closedCube4 {p₀ x : Vec4} {r : ℝ}
    (hx : x ∈ closedCube4 p₀ r) : euclidDistSq4 p₀ x ≤ 4 * r ^ 2 := by
  unfold euclidDistSq4
  have hterm : ∀ μ : Fin 4, (x μ - p₀ μ) ^ 2 ≤ r ^ 2 := fun μ => by
    have ha := abs_sub_le_of_mem_closedCube4 hx μ
    nlinarith [abs_le.mp ha]
  calc
    (∑ μ : Fin 4, (x μ - p₀ μ) ^ 2) ≤ ∑ _μ : Fin 4, r ^ 2 :=
      Finset.sum_le_sum fun μ _ => hterm μ
    _ = 4 * r ^ 2 := by simp

lemma closedCube4_mono (p₀ : Vec4) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedCube4 p₀ r₁ ⊆ closedCube4 p₀ r₂ := by
  intro x hx
  exact ⟨fun μ => by linarith [hx.1 μ], fun μ => by linarith [hx.2 μ]⟩

lemma closedCube4_subset_openCube4 (p₀ : Vec4) {r₁ r₂ : ℝ} (h : r₁ < r₂) :
    closedCube4 p₀ r₁ ⊆ openCube4 p₀ r₂ := by
  intro x hx μ _
  exact ⟨by linarith [hx.1 μ], by linarith [hx.2 μ]⟩

lemma exists_closedCube4_subset_of_isOpen {U : Set Vec4} (hU : IsOpen U) {p₀ : Vec4}
    (hp₀ : p₀ ∈ U) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ openCube4 p₀ R₀ ⊆ U ∧ closedCube4 p₀ R₀ ⊆ U := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨δ, hδ_pos, hball⟩ := hU p₀ hp₀
  let R₀ : ℝ := min (δ / 2) (1 / 2)
  have hR₀_pos : 0 < R₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hR₀_lt1 : R₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hR₀_ltδ : R₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hsub : closedCube4 p₀ R₀ ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (norm_sub_le_of_mem_closedCube4 (le_of_lt hR₀_pos) hx) hR₀_ltδ
  exact ⟨R₀, hR₀_pos, hR₀_lt1, (openCube4_subset_closedCube4 p₀ R₀).trans hsub, hsub⟩

lemma lipschitz_sub_center_on_closedCube4 {U : Set Vec4} (hU : IsOpen U)
    {p₀ : Vec4} {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hK : closedCube4 p₀ R₀ ⊆ U)
    {F : Vec4 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ x ∈ closedCube4 p₀ R₀, |F x| ≤ M) ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F x - F p₀| ≤ M * ‖x - p₀‖) := by
  let K : Set Vec4 := closedCube4 p₀ R₀
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_conv : Convex ℝ K := convex_Icc _ _
  have hp₀_K : p₀ ∈ K := mem_closedCube4_self p₀ hR₀
  have hK_nonempty : K.Nonempty := ⟨p₀, hp₀_K⟩
  have hF_c1 : ContDiffOn ℝ 1 F U := hF.of_le (by simp)
  have hfderiv_cont : ContinuousOn (fun x => ‖fderiv ℝ F x‖) K :=
    ((hF_c1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hK).norm
  have hF_cont : ContinuousOn (fun x => |F x|) K :=
    (hF.continuousOn.mono hK).abs
  obtain ⟨x₁, hx₁, hmax₁⟩ := hK_comp.exists_isMaxOn hK_nonempty hfderiv_cont
  obtain ⟨x₂, hx₂, hmax₂⟩ := hK_comp.exists_isMaxOn hK_nonempty hF_cont
  let M : ℝ := max 1 (max ‖fderiv ℝ F x₁‖ |F x₂|)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hF_diff : ∀ x ∈ K, DifferentiableAt ℝ F x := fun x hx =>
    (hF_c1.contDiffAt (hU.mem_nhds (hK hx))).differentiableAt one_ne_zero
  have hF_bound : ∀ x ∈ K, ‖fderiv ℝ F x‖ ≤ M := fun x hx =>
    (hmax₁ hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨M, hM1, ?_, ?_⟩
  · intro x hx
    exact (hmax₂ hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro x hx
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le hF_diff hF_bound hK_conv hp₀_K hx
    simpa [Real.norm_eq_abs] using h

lemma contDiff_euclidDistSq4 (p₀ : Vec4) : ContDiff ℝ (⊤ : ℕ∞) (euclidDistSq4 p₀) := by
  unfold euclidDistSq4
  have hcoord : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ - p₀ μ) :=
    fun μ => (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ).sub contDiff_const
  exact ContDiff.sum fun μ _ => (hcoord μ).pow 2

lemma pderiv4_euclidDistSq4 (p₀ : Vec4) (α : Fin 4) (x : Vec4) :
    pderiv4 α (euclidDistSq4 p₀) x = 2 * (x α - p₀ α) := by
  unfold euclidDistSq4
  have hcoord : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Vec4 => y μ) x := fun μ =>
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ).contDiffAt (n := 1)).differentiableAt one_ne_zero
  have hdiff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Vec4 => (y μ - p₀ μ) ^ 2) x :=
    fun μ => ((hcoord μ).sub_const (p₀ μ)).pow 2
  rw [pderiv4_sum Finset.univ (fun μ _ => hdiff μ) α]
  have hterm : ∀ μ : Fin 4,
      pderiv4 α (fun y : Vec4 => (y μ - p₀ μ) ^ 2) x =
        if μ = α then 2 * (x α - p₀ α) else 0 := by
    intro μ
    have hd1 : DifferentiableAt ℝ (fun y : Vec4 => y μ - p₀ μ) x :=
      (hcoord μ).sub_const (p₀ μ)
    have hsq : pderiv4 α (fun y : Vec4 => (y μ - p₀ μ) ^ 2) x =
        2 * (x μ - p₀ μ) * pderiv4 α (fun y : Vec4 => y μ - p₀ μ) x := by
      simpa using pderiv4_pow hd1 2 α
    rw [hsq]
    have hlin : pderiv4 α (fun y : Vec4 => y μ - p₀ μ) x = if μ = α then 1 else 0 := by
      rw [pderiv4_sub (hcoord μ) (differentiableAt_const _) α,
          pderiv4_coord, pderiv4_const]
      by_cases h : μ = α <;> simp [h]
    rw [hlin]
    by_cases h : μ = α <;> simp [h]
  simp_rw [hterm]
  simp

lemma pderiv4_log_comp4 {h : Vec4 → ℝ} {x : Vec4}
    (hh : DifferentiableAt ℝ h x) (hne : h x ≠ 0) (α : Fin 4) :
    pderiv4 α (fun y => Real.log (h y)) x = (h x)⁻¹ * pderiv4 α h x := by
  unfold pderiv4
  have hfd : HasFDerivAt (fun y => Real.log (h y)) ((h x)⁻¹ • fderiv ℝ h x) x :=
    hh.hasFDerivAt.log hne
  rw [hfd.fderiv]; simp [smul_eq_mul]

lemma dirDeriv4_log_comp4 {h : Vec4 → ℝ} {x : Vec4}
    (hh : DifferentiableAt ℝ h x) (hne : h x ≠ 0) (V : Vec4) :
    dirDeriv4 (fun y => Real.log (h y)) x V = (h x)⁻¹ * dirDeriv4 h x V := by
  unfold dirDeriv4
  simp_rw [pderiv4_log_comp4 hh hne]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

lemma gradVec4_log_comp4 (g : Sym2Field4) {h : Vec4 → ℝ} {x : Vec4}
    (hh : DifferentiableAt ℝ h x) (hne : h x ≠ 0) (α : Fin 4) :
    gradVec4 g (fun y => Real.log (h y)) x α = (h x)⁻¹ * gradVec4 g h x α := by
  unfold gradVec4
  simp_rw [pderiv4_log_comp4 hh hne]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

lemma gradPair4_log_comp4 (g : Sym2Field4) {h : Vec4 → ℝ} (ψ : Vec4 → ℝ) {x : Vec4}
    (hh : DifferentiableAt ℝ h x) (hne : h x ≠ 0) :
    gradPair4 g (fun y => Real.log (h y)) ψ x = (h x)⁻¹ * gradPair4 g h ψ x := by
  unfold gradPair4
  simp_rw [pderiv4_log_comp4 hh hne]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

lemma gradNormSq4_log_comp4 (g : Sym2Field4) {h : Vec4 → ℝ} {x : Vec4}
    (hh : DifferentiableAt ℝ h x) (hne : h x ≠ 0) :
    gradNormSq4 g (fun y => Real.log (h y)) x = ((h x)⁻¹) ^ 2 * gradNormSq4 g h x := by
  unfold gradNormSq4 gradPair4
  simp_rw [pderiv4_log_comp4 hh hne]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

lemma covHessian4_log_comp4 (g : Sym2Field4) {h : Vec4 → ℝ} {x : Vec4}
    (hh : ContDiffAt ℝ 2 h x) (hne : h x ≠ 0) (X : Vec4) :
    covHessian4 g (fun y => Real.log (h y)) x X X =
      (h x)⁻¹ * covHessian4 g h x X X - ((h x)⁻¹) ^ 2 * (dirDeriv4 h x X) ^ 2 := by
  have hh1 : DifferentiableAt ℝ h x := (hh.of_le one_le_two).differentiableAt one_ne_zero
  have hev : ∀ β : Fin 4,
      pderiv4 β (fun y => Real.log (h y)) =ᶠ[𝓝 x] fun y => (h y)⁻¹ * pderiv4 β h y := by
    intro β
    have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 h y := hh.eventually (by simp)
    have hev_ne : ∀ᶠ y in 𝓝 x, h y ≠ 0 := hh1.continuousAt.eventually_ne hne
    filter_upwards [hev_cd, hev_ne] with y hy_cd hy_ne
    exact pderiv4_log_comp4 ((hy_cd.of_le one_le_two).differentiableAt one_ne_zero) hy_ne β
  have hp2 : ∀ α β : Fin 4,
      pderiv4 α (pderiv4 β (fun y => Real.log (h y))) x =
        (h x)⁻¹ * pderiv4 α (pderiv4 β h) x -
        ((h x)⁻¹) ^ 2 * pderiv4 α h x * pderiv4 β h x := by
    intro α β
    rw [pderiv4_eq_of_eventuallyEq (hev β) α]
    have hd_inv : DifferentiableAt ℝ (fun y => (h y)⁻¹) x := hh1.inv hne
    have hd_pb : DifferentiableAt ℝ (pderiv4 β h) x :=
      (contDiffAt_pderiv4 (n := 1) β hh (by norm_num)).differentiableAt one_ne_zero
    have hp_inv : pderiv4 α (fun y => (h y)⁻¹) x = -(((h x)⁻¹) ^ 2 * pderiv4 α h x) := by
      have hev1 : (fun y => h y * (h y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hh1.continuousAt.eventually_ne hne] with y hy
        exact mul_inv_cancel₀ hy
      have h0 : pderiv4 α (fun y => h y * (h y)⁻¹) x = 0 := by
        rw [pderiv4_eq_of_eventuallyEq hev1 α, pderiv4_const]
      rw [pderiv4_mul hh1 hd_inv α] at h0
      have hmul : h x * (pderiv4 α (fun y => (h y)⁻¹) x + ((h x)⁻¹) ^ 2 * pderiv4 α h x) = 0 := by
        calc
          h x * (pderiv4 α (fun y => (h y)⁻¹) x + ((h x)⁻¹) ^ 2 * pderiv4 α h x)
            = h x * pderiv4 α (fun y => (h y)⁻¹) x + (h x * (h x)⁻¹) * ((h x)⁻¹ * pderiv4 α h x) := by
                ring
          _ = pderiv4 α h x * (h x)⁻¹ + h x * pderiv4 α (fun y => (h y)⁻¹) x := by
                rw [mul_inv_cancel₀ hne]; ring
          _ = 0 := h0
      rcases mul_eq_zero.mp hmul with hc | hc
      · exact False.elim (hne hc)
      · linarith
    rw [pderiv4_mul hd_inv hd_pb α, hp_inv]; ring
  have hentry : ∀ α β : Fin 4,
      covHessEntry4 g (fun y => Real.log (h y)) x α β =
        (h x)⁻¹ * covHessEntry4 g h x α β -
        ((h x)⁻¹) ^ 2 * pderiv4 α h x * pderiv4 β h x := by
    intro α β
    unfold covHessEntry4
    rw [hp2 α β]
    simp_rw [pderiv4_log_comp4 hh1 hne]
    have hsum_inv :
        (∑ σ : Fin 4, christoffel4 g x σ α β * ((h x)⁻¹ * pderiv4 σ h x)) =
          (h x)⁻¹ * ∑ σ : Fin 4, christoffel4 g x σ α β * pderiv4 σ h x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hsum_inv]; ring
  rw [covHessian4_eq_sum_covHessEntry4, covHessian4_eq_sum_covHessEntry4]
  simp_rw [hentry]
  unfold dirDeriv4
  simp only [Fin.sum_univ_four]; ring

lemma contDiffOn_warpedLevel4 {f : Vec4 → ℝ} {U : Set Vec4}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (p₀ : Vec4) (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (warpedLevel4 f p₀ ε) U := by
  unfold warpedLevel4
  exact ((hf.sub contDiffOn_const).add contDiffOn_const).add
    (contDiffOn_const.mul (contDiff_euclidDistSq4 p₀).contDiffOn)

lemma contDiffOn_carlemanWeight4 {f : Vec4 → ℝ} {U : Set Vec4}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (p₀ : Vec4) (ε : ℝ)
    (hpos : ∀ x ∈ U, 0 < warpedLevel4 f p₀ ε x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (carlemanWeight4 f p₀ ε) U := by
  intro x hx
  have hcd := (contDiffOn_warpedLevel4 hf p₀ ε) x hx
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Real.log (warpedLevel4 f p₀ ε x) :=
    Real.contDiffAt_log.mpr (ne_of_gt (hpos x hx))
  exact (hlog.comp_contDiffWithinAt x hcd)

lemma pderiv4_warpedLevel4 {f : Vec4 → ℝ} {x : Vec4} (hf : DifferentiableAt ℝ f x)
    (p₀ : Vec4) (ε : ℝ) (α : Fin 4) :
    pderiv4 α (warpedLevel4 f p₀ ε) x = pderiv4 α f x + 2 * ε ^ 12 * (x α - p₀ α) := by
  unfold warpedLevel4
  have hdist2 : ContDiffAt ℝ 2 (euclidDistSq4 p₀) x :=
    ((contDiff_euclidDistSq4 p₀).contDiffAt).of_le (by simp)
  have hdist : DifferentiableAt ℝ (euclidDistSq4 p₀) x :=
    (hdist2.of_le one_le_two).differentiableAt one_ne_zero
  have hf1 : DifferentiableAt ℝ (fun y => f y - f p₀ + ε) x :=
    (hf.sub_const (f p₀)).add_const ε
  rw [pderiv4_add hf1 (hdist.const_mul (ε ^ 12)) α,
      pderiv4_add (hf.sub_const (f p₀)) (differentiableAt_const ε) α,
      pderiv4_sub hf (differentiableAt_const (f p₀)) α,
      pderiv4_const_mul hdist (ε ^ 12) α,
      pderiv4_euclidDistSq4 p₀ α x, pderiv4_const, pderiv4_const]
  ring

lemma covHessEntry4_warpedLevel4 (g : Sym2Field4) {f : Vec4 → ℝ} {x : Vec4}
    (hf : ContDiffAt ℝ 2 f x) (p₀ : Vec4) (ε : ℝ) (α β : Fin 4) :
    covHessEntry4 g (warpedLevel4 f p₀ ε) x α β =
      covHessEntry4 g f x α β +
      2 * ε ^ 12 *
        ((if β = α then 1 else 0) -
         ∑ σ : Fin 4, christoffel4 g x σ α β * (x σ - p₀ σ)) := by
  have hev : pderiv4 β (warpedLevel4 f p₀ ε) =ᶠ[𝓝 x]
      fun y => pderiv4 β f y + 2 * ε ^ 12 * (y β - p₀ β) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact pderiv4_warpedLevel4 ((hy.of_le one_le_two).differentiableAt one_ne_zero) p₀ ε β
  have hp2 : pderiv4 α (pderiv4 β (warpedLevel4 f p₀ ε)) x =
      pderiv4 α (pderiv4 β f) x + 2 * ε ^ 12 * (if β = α then 1 else 0) := by
    rw [pderiv4_eq_of_eventuallyEq hev α]
    have hdpf : DifferentiableAt ℝ (pderiv4 β f) x :=
      (contDiffAt_pderiv4 (n := 1) β hf (by norm_num)).differentiableAt one_ne_zero
    have hcoord : DifferentiableAt ℝ (fun y : Vec4 => y β) x :=
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) β).contDiffAt (n := 1)).differentiableAt one_ne_zero
    have hlin : DifferentiableAt ℝ (fun y : Vec4 => y β - p₀ β) x := hcoord.sub_const (p₀ β)
    rw [pderiv4_add hdpf (hlin.const_mul (2 * ε ^ 12)) α,
        pderiv4_const_mul hlin (2 * ε ^ 12) α,
        pderiv4_sub hcoord (differentiableAt_const _) α,
        pderiv4_coord, pderiv4_const]
    by_cases h : β = α <;> simp [h]
  have hp1 : ∀ σ : Fin 4, pderiv4 σ (warpedLevel4 f p₀ ε) x =
      pderiv4 σ f x + 2 * ε ^ 12 * (x σ - p₀ σ) :=
    fun σ => pderiv4_warpedLevel4 ((hf.of_le one_le_two).differentiableAt one_ne_zero) p₀ ε σ
  unfold covHessEntry4
  rw [hp2]
  simp_rw [hp1]
  have hsum' : (∑ σ : Fin 4, christoffel4 g x σ α β * (pderiv4 σ f x + 2 * ε ^ 12 * (x σ - p₀ σ))) =
      (∑ σ : Fin 4, christoffel4 g x σ α β * pderiv4 σ f x) +
      2 * ε ^ 12 * (∑ σ : Fin 4, christoffel4 g x σ α β * (x σ - p₀ σ)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsum']; ring

lemma carlemanWeight4_zeroJet_eq (g : Sym2Field4) {h : Vec4 → ℝ} {x : Vec4}
    (hh : ContDiffAt ℝ 2 h x) (hne : h x ≠ 0) (μ₁ : ℝ) :
    -μ₁ * gradNormSq4 g (fun y => Real.log (h y)) x -
        covHessian4 g (fun y => Real.log (h y)) x
          (gradVec4 g (fun y => Real.log (h y)) x)
          (gradVec4 g (fun y => Real.log (h y)) x) =
      ((h x)⁻¹) ^ 4 *
        ((gradNormSq4 g h x) ^ 2 -
         h x * covHessian4 g h x (gradVec4 g h x) (gradVec4 g h x) -
         μ₁ * (h x) ^ 2 * gradNormSq4 g h x) := by
  have hh1 : DifferentiableAt ℝ h x := (hh.of_le one_le_two).differentiableAt one_ne_zero
  have hgvec : gradVec4 g (fun y => Real.log (h y)) x = fun α => (h x)⁻¹ * gradVec4 g h x α := by
    ext α; exact gradVec4_log_comp4 g hh1 hne α
  have hhess_scale :
      covHessian4 g (fun y => Real.log (h y)) x
        (fun α => (h x)⁻¹ * gradVec4 g h x α) (fun α => (h x)⁻¹ * gradVec4 g h x α) =
      ((h x)⁻¹) ^ 2 *
        covHessian4 g (fun y => Real.log (h y)) x (gradVec4 g h x) (gradVec4 g h x) := by
    rw [covHessian4_eq_sum_covHessEntry4, covHessian4_eq_sum_covHessEntry4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hdir_eq : dirDeriv4 h x (gradVec4 g h x) = gradNormSq4 g h x := by
    unfold dirDeriv4 gradVec4 gradNormSq4 gradPair4
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by ring
  rw [gradNormSq4_log_comp4 g hh1 hne, hgvec, hhess_scale,
      covHessian4_log_comp4 g hh hne (gradVec4 g h x), hdir_eq]
  have hinv : h x * (h x)⁻¹ = 1 := mul_inv_cancel₀ hne
  symm
  calc
    ((h x)⁻¹) ^ 4 *
        ((gradNormSq4 g h x) ^ 2 -
         h x * covHessian4 g h x (gradVec4 g h x) (gradVec4 g h x) -
         μ₁ * (h x) ^ 2 * gradNormSq4 g h x)
      = -μ₁ * ((h x * (h x)⁻¹) ^ 2 * (((h x)⁻¹) ^ 2 * gradNormSq4 g h x)) -
        (h x * (h x)⁻¹) * (((h x)⁻¹) ^ 2 * ((h x)⁻¹ * covHessian4 g h x (gradVec4 g h x) (gradVec4 g h x))) +
        ((h x)⁻¹) ^ 4 * (gradNormSq4 g h x) ^ 2 := by ring
    _ = -μ₁ * (((h x)⁻¹) ^ 2 * gradNormSq4 g h x) -
        ((h x)⁻¹) ^ 2 *
          ((h x)⁻¹ * covHessian4 g h x (gradVec4 g h x) (gradVec4 g h x) -
           ((h x)⁻¹) ^ 2 * (gradNormSq4 g h x) ^ 2) := by rw [hinv]; ring

lemma abs_sum_quad_diff_le4 {M₁ M₂ : Fin 4 → Fin 4 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ α β : Fin 4, |M₁ α β - M₂ α β| ≤ δ) (X : Vec4) :
    |(∑ α : Fin 4, ∑ β : Fin 4, M₁ α β * X α * X β) -
     (∑ α : Fin 4, ∑ β : Fin 4, M₂ α β * X α * X β)| ≤
      4 * δ * ∑ α : Fin 4, (X α) ^ 2 := by
  have hsub :
      (∑ α : Fin 4, ∑ β : Fin 4, M₁ α β * X α * X β) -
        (∑ α : Fin 4, ∑ β : Fin 4, M₂ α β * X α * X β) =
      ∑ α : Fin 4, ∑ β : Fin 4, (M₁ α β - M₂ α β) * (X α * X β) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsub]
  calc
    |∑ α : Fin 4, ∑ β : Fin 4, (M₁ α β - M₂ α β) * (X α * X β)|
      ≤ ∑ α : Fin 4, ∑ β : Fin 4, |(M₁ α β - M₂ α β) * (X α * X β)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ α : Fin 4, ∑ β : Fin 4, δ * (((X α) ^ 2 + (X β) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
          rw [abs_mul]
          have hxy : |X α * X β| ≤ ((X α) ^ 2 + (X β) ^ 2) / 2 := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|X α| - |X β|), sq_abs (X α), sq_abs (X β)]
          exact mul_le_mul (hdiff α β) hxy (abs_nonneg _) hδ
    _ = 4 * δ * ∑ α : Fin 4, (X α) ^ 2 := by
          simp only [Fin.sum_univ_four]; ring

private lemma eventually_const_mul_pow_lt_nhdsGT (C : ℝ) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ^ k < c := by
  have hcont : Continuous (fun ε : ℝ => C * ε ^ k) :=
    continuous_const.mul (continuous_pow k)
  have h0 : C * (0 : ℝ) ^ k < c := by
    rw [zero_pow (Nat.ne_of_gt hk), mul_zero]; exact hc
  exact ((hcont.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

private lemma contDiffOn_inv_metric_entry4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) U :=
  Coordinate.smooth_inv hg.smooth (fun x hx => (hg.lorentzian x hx).det_neg.ne) μ ν

private lemma contDiffOn_covHessEntry4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (α β : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covHessEntry4 g φ x α β) U := by
  unfold covHessEntry4
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  exact (contDiffOn_pderiv4_top α hg.open_domain
    (contDiffOn_pderiv4_top β hg.open_domain hφ)).sub
    (ContDiffOn.sum fun σ _ =>
      (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet σ α β).mul
        (contDiffOn_pderiv4_top σ hg.open_domain hφ))

lemma KillingTransport.contDiffOn_waveOp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (waveOp4 g φ) U := by
  have heq : waveOp4 g φ =
      fun x => ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β * covHessEntry4 g φ x α β := by
    ext x; rfl
  rw [heq]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (contDiffOn_inv_metric_entry4 hg α β).mul (contDiffOn_covHessEntry4 hg hφ α β)

lemma KillingTransport.exists_uniform_lipschitz_family_on_closedCube4
    {ι : Type*} [Fintype ι] {U : Set Vec4} (hU : IsOpen U)
    {p₀ : Vec4} {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hK : closedCube4 p₀ R₀ ⊆ U)
    (F : ι → Vec4 → ℝ) (hF : ∀ i : ι, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ B) ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ B * ‖x - p₀‖) := by
  have heach : ∀ i : ι, ∃ M : ℝ, 1 ≤ M ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ M) ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ M * ‖x - p₀‖) :=
    fun i => lipschitz_sub_center_on_closedCube4 hU hR₀ hK (hF i)
  choose M hM1 hMb hMlip using heach
  refine ⟨1 + ∑ i : ι, M i, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ i : ι, M i := Finset.sum_nonneg fun i _ => le_trans zero_le_one (hM1 i)
    linarith
  · intro i x hx
    have hi : M i ≤ ∑ j : ι, M j :=
      Finset.single_le_sum (fun j _ => le_trans zero_le_one (hM1 j)) (Finset.mem_univ i)
    linarith [hMb i x hx]
  · intro i x hx
    have hi : M i ≤ 1 + ∑ j : ι, M j := by
      have := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hM1 j)) (Finset.mem_univ i)
      linarith
    exact (hMlip i x hx).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

private lemma exists_warpedLevel_jet_bounds_on_cube4
    {g : Sym2Field4} {U_loc : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U_loc)
    {p₀ : Vec4} (hp₀ : p₀ ∈ U_loc)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f U_loc)
    {L : VecField4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) U_loc) :
    ∃ (R₀ C₀ : ℝ), 0 < R₀ ∧ R₀ < 1 ∧ 1 ≤ C₀ ∧
      openCube4 p₀ R₀ ⊆ U_loc ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 → 2 * ε ^ 10 < R₀ →
      ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
        (|f x - f p₀| ≤ C₀ * ‖x - p₀‖) ∧
        (|warpedLevel4 f p₀ ε x - ε| ≤ C₀ * ε ^ 10) ∧
        (|gradNormSq4 g (warpedLevel4 f p₀ ε) x - gradNormSq4 g f p₀| ≤ C₀ * ε ^ 10) ∧
        (|covHessian4 g (warpedLevel4 f p₀ ε) x
            (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x) -
          covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀)| ≤ C₀ * ε ^ 10) ∧
        (|dirDeriv4 (warpedLevel4 f p₀ ε) x (L x) - dirDeriv4 f p₀ (L p₀)| ≤ C₀ * ε ^ 10) ∧
        (∀ α β : Fin 4, |g x α β| ≤ C₀ ∧ |g x α β - g p₀ α β| ≤ C₀ * ε ^ 10 ∧
          |covHessEntry4 g (warpedLevel4 f p₀ ε) x α β - covHessEntry4 g f p₀ α β| ≤ C₀ * ε ^ 10) ∧
        (∀ α : Fin 4, |pderiv4 α (warpedLevel4 f p₀ ε) x - pderiv4 α f p₀| ≤ C₀ * ε ^ 10) := by
  have hU_open : IsOpen U_loc := hg.open_domain
  have hdet_ne : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨R₀, hR₀_pos, hR₀_lt1, hopen_R₀, hK₀⟩ :=
    exists_closedCube4_subset_of_isOpen hU_open hp₀
  have hR₀_nn : 0 ≤ R₀ := le_of_lt hR₀_pos
  -- Index a single finite family covering all needed smooth scalar components on `U_loc`
  let Idx :=
    Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕
    (Fin 4) ⊕ (Fin 4) ⊕
    (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4) ⊕
    (Fin 4 × Fin 4 × Fin 4)
  let F : Idx → Vec4 → ℝ
    | Sum.inl () => f
    | Sum.inr (Sum.inl ()) => fun x => dirDeriv4 f x (L x)
    | Sum.inr (Sum.inr (Sum.inl ())) => gradNormSq4 g f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) =>
        fun x => covHessian4 g f x (gradVec4 g f x) (gradVec4 g f x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl α)))) => fun x => L x α
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl α))))) => pderiv4 α f
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β))))))) =>
        fun x => g x α β
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β)))))))) =>
        fun x => (g x)⁻¹ α β
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β))))))))) =>
        fun x => covHessEntry4 g f x α β
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (σ, α, β))))))))) =>
        fun x => christoffel4 g x σ α β
  have hgrad_f_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => gradVec4 g f x α) U_loc :=
    fun α => ContDiffOn.sum fun β _ =>
      (contDiffOn_inv_metric_entry4 hg α β).mul (contDiffOn_pderiv4_top β hU_open hf_cd)
  have hF_cd : ∀ i : Idx, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U_loc := by
    intro i
    rcases i with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨α | ⟨α | ⟨⟨α, β⟩ | ⟨⟨α, β⟩ | ⟨⟨α, β⟩ | ⟨σ, α, β⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · exact hf_cd
    · exact ContDiffOn.sum fun α _ => (hL_cd α).mul (contDiffOn_pderiv4_top α hU_open hf_cd)
    · change ContDiffOn ℝ (⊤ : ℕ∞) (gradNormSq4 g f) U_loc
      unfold gradNormSq4 gradPair4
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((contDiffOn_inv_metric_entry4 hg α β).mul
          (contDiffOn_pderiv4_top α hU_open hf_cd)).mul
          (contDiffOn_pderiv4_top β hU_open hf_cd)
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => covHessian4 g f x (gradVec4 g f x) (gradVec4 g f x)) U_loc
      unfold covHessian4
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((contDiffOn_covHessEntry4 hg hf_cd α β).mul (hgrad_f_cd α)).mul (hgrad_f_cd β)
    · exact hL_cd α
    · exact contDiffOn_pderiv4_top α hU_open hf_cd
    · exact hg.smooth α β
    · exact contDiffOn_inv_metric_entry4 hg α β
    · exact contDiffOn_covHessEntry4 hg hf_cd α β
    · exact contDiffOn_christoffel4 hU_open hg.smooth hdet_ne σ α β
  obtain ⟨B, hB1, hBb, hBlip⟩ :=
    exists_uniform_lipschitz_family_on_closedCube4 hU_open hR₀_nn hK₀ F hF_cd
  -- One explicit polynomial bound `C₀` in the single atomic constant `B ≥ 1`
  have hB_pow : ∀ k : ℕ, 1 ≤ B ^ k := fun k => one_le_pow₀ hB1
  have hB1_5 : B ≤ B ^ 5 := by
    calc B = B * 1 := by ring
      _ ≤ B * B ^ 4 := mul_le_mul_of_nonneg_left (hB_pow 4) (by linarith)
      _ = B ^ 5 := by ring
  have hB2_5 : B ^ 2 ≤ B ^ 5 := by
    calc B ^ 2 = B ^ 2 * 1 := by ring
      _ ≤ B ^ 2 * B ^ 3 := mul_le_mul_of_nonneg_left (hB_pow 3) (by positivity)
      _ = B ^ 5 := by ring
  have hB4_5 : B ^ 4 ≤ B ^ 5 := by
    calc B ^ 4 = B ^ 4 * 1 := by ring
      _ ≤ B ^ 4 * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = B ^ 5 := by ring
  refine ⟨R₀, 200000 * B ^ 5, hR₀_pos, hR₀_lt1, by linarith [hB_pow 5], hopen_R₀, ?_⟩
  intro ε hε_pos hε_lt1 hε_R₀ x hx
  have hx_K₀ : x ∈ closedCube4 p₀ R₀ :=
    (closedCube4_subset_openCube4 p₀ hε_R₀).trans (openCube4_subset_closedCube4 p₀ R₀) hx
  have hx_U : x ∈ U_loc := hK₀ hx_K₀
  have hnorm : ‖x - p₀‖ ≤ 2 * ε ^ 10 := norm_sub_le_of_mem_closedCube4 (by positivity) hx
  have hdist : euclidDistSq4 p₀ x ≤ 16 * ε ^ 20 := by
    have := euclidDistSq4_le_of_mem_closedCube4 hx; linarith
  have hf_cd2 : ContDiffAt ℝ 2 f x :=
    (hf_cd.contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hf_d1 : DifferentiableAt ℝ f x := (hf_cd2.of_le one_le_two).differentiableAt one_ne_zero
  -- Specialize `B` bounds
  have hf_lip : |f x - f p₀| ≤ B * ‖x - p₀‖ := hBlip (Sum.inl ()) x hx_K₀
  have hLf_lip : |dirDeriv4 f x (L x) - dirDeriv4 f p₀ (L p₀)| ≤ B * ‖x - p₀‖ :=
    hBlip (Sum.inr (Sum.inl ())) x hx_K₀
  have hgn_lip : |gradNormSq4 g f x - gradNormSq4 g f p₀| ≤ B * ‖x - p₀‖ :=
    hBlip (Sum.inr (Sum.inr (Sum.inl ()))) x hx_K₀
  have hD2N_lip : |covHessian4 g f x (gradVec4 g f x) (gradVec4 g f x) -
      covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀)| ≤ B * ‖x - p₀‖ :=
    hBlip (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) x hx_K₀
  have hL_b : ∀ α, |L x α| ≤ B :=
    fun α => hBb (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl α))))) x hx_K₀
  have hpf_b : ∀ α, |pderiv4 α f x| ≤ B :=
    fun α => hBb (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl α)))))) x hx_K₀
  have hpf_lip : ∀ α, |pderiv4 α f x - pderiv4 α f p₀| ≤ B * ‖x - p₀‖ :=
    fun α => hBlip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl α)))))) x hx_K₀
  have hg_b : ∀ α β, |g x α β| ≤ B :=
    fun α β => hBb (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β)))))))) x hx_K₀
  have hg_lip : ∀ α β, |g x α β - g p₀ α β| ≤ B * ‖x - p₀‖ :=
    fun α β => hBlip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β)))))))) x hx_K₀
  have hgi_b : ∀ α β, |(g x)⁻¹ α β| ≤ B :=
    fun α β => hBb (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β))))))))) x hx_K₀
  have hHf_b : ∀ α β, |covHessEntry4 g f x α β| ≤ B :=
    fun α β => hBb (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β)))))))))) x hx_K₀
  have hHf_lip : ∀ α β, |covHessEntry4 g f x α β - covHessEntry4 g f p₀ α β| ≤ B * ‖x - p₀‖ :=
    fun α β => hBlip (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (α, β)))))))))) x hx_K₀
  have hΓ_b : ∀ σ α β, |christoffel4 g x σ α β| ≤ B :=
    fun σ α β => hBb (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (σ, α, β)))))))))) x hx_K₀
  have hB_le_C₀ : B ≤ 200000 * B ^ 5 := by linarith [hB_pow 5]
  have hp12_1 : ε ^ 12 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
  have hp10_1 : ε ^ 10 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
  have hp2_1 : ε ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
  have hp22_1 : ε ^ 22 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
  have hdiff_pf : ∀ γ, |pderiv4 γ (warpedLevel4 f p₀ ε) x - pderiv4 γ f x| ≤ 4 * ε ^ 10 := fun γ => by
    rw [pderiv4_warpedLevel4 hf_d1 p₀ ε γ, add_sub_cancel_left, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * ε ^ 12)]
    calc (2 * ε ^ 12) * |x γ - p₀ γ| ≤ 2 * (2 * ε ^ 10) :=
          mul_le_mul (by linarith) (abs_sub_le_of_mem_closedCube4 hx γ) (abs_nonneg _) (by norm_num)
      _ = 4 * ε ^ 10 := by ring
  have hph_b : ∀ γ, |pderiv4 γ (warpedLevel4 f p₀ ε) x| ≤ 5 * B := fun γ => by
    have h4 : |pderiv4 γ (warpedLevel4 f p₀ ε) x - pderiv4 γ f x| ≤ 4 :=
      (hdiff_pf γ).trans (by linarith)
    have htri : |pderiv4 γ (warpedLevel4 f p₀ ε) x| ≤
        |pderiv4 γ (warpedLevel4 f p₀ ε) x - pderiv4 γ f x| + |pderiv4 γ f x| := by
      simpa using abs_add_le
        (pderiv4 γ (warpedLevel4 f p₀ ε) x - pderiv4 γ f x) (pderiv4 γ f x)
    linarith [hpf_b γ]
  have hentry_diff_x : ∀ α β,
      |covHessEntry4 g (warpedLevel4 f p₀ ε) x α β - covHessEntry4 g f x α β| ≤ 18 * B * ε ^ 10 := by
    intro α β
    rw [covHessEntry4_warpedLevel4 g hf_cd2 p₀ ε α β, add_sub_cancel_left,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * ε ^ 12)]
    have hif : |(if β = α then (1 : ℝ) else 0)| ≤ 1 := by by_cases h : β = α <;> simp [h]
    have hΓs : |∑ σ : Fin 4, christoffel4 g x σ α β * (x σ - p₀ σ)| ≤ 8 * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ σ : Fin 4, |christoffel4 g x σ α β * (x σ - p₀ σ)| ≤ 2 * B := fun σ => by
        rw [abs_mul]
        calc _ ≤ B * 2 := mul_le_mul (hΓ_b σ α β)
              ((abs_sub_le_of_mem_closedCube4 hx σ).trans (by linarith)) (abs_nonneg _) (by linarith)
          _ = 2 * B := by ring
      calc (∑ σ : Fin 4, _) ≤ ∑ _σ : Fin 4, (2 * B) := Finset.sum_le_sum fun σ _ => ht σ
        _ = 8 * B := by simp; ring
    have hp12_10 : ε ^ 12 ≤ ε ^ 10 := by
      calc ε ^ 12 = ε ^ 10 * ε ^ 2 := by ring
        _ ≤ ε ^ 10 * 1 := mul_le_mul_of_nonneg_left hp2_1 (by positivity)
        _ = ε ^ 10 := by ring
    calc (2 * ε ^ 12) * _ ≤ (2 * ε ^ 10) * (1 + 8 * B) :=
          mul_le_mul (by linarith) ((abs_sub _ _).trans (add_le_add hif hΓs))
            (abs_nonneg _) (by positivity)
      _ ≤ (2 * ε ^ 10) * (B + 8 * B) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 18 * B * ε ^ 10 := by ring
  refine ⟨hf_lip.trans (mul_le_mul_of_nonneg_right hB_le_C₀ (norm_nonneg _)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|h̃_ε x - ε|`
    have hsub_eq : warpedLevel4 f p₀ ε x - ε = (f x - f p₀) + ε ^ 12 * euclidDistSq4 p₀ x := by
      unfold warpedLevel4; ring
    rw [hsub_eq]
    have h1 : |f x - f p₀| ≤ 2 * B * ε ^ 10 :=
      hf_lip.trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
    have h2 : |ε ^ 12 * euclidDistSq4 p₀ x| ≤ 16 * ε ^ 10 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (euclidDistSq4_nonneg p₀ x))]
      calc ε ^ 12 * euclidDistSq4 p₀ x ≤ ε ^ 12 * (16 * ε ^ 20) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 16 * ε ^ 10 * ε ^ 22 := by ring
        _ ≤ 16 * ε ^ 10 * 1 := mul_le_mul_of_nonneg_left hp22_1 (by positivity)
        _ = 16 * ε ^ 10 := by ring
    refine (abs_add_le _ _).trans ?_
    have : 2 * B + 16 ≤ 200000 * B ^ 5 := by linarith [hB_pow 5]
    exact (by linarith : |f x - f p₀| + |ε ^ 12 * euclidDistSq4 p₀ x| ≤ (2 * B + 16) * ε ^ 10).trans
      (mul_le_mul_of_nonneg_right this (by positivity))
  · -- `|gradNormSq4 g h̃_ε x - gradNormSq4 g f p₀|`
    have h1 : |gradNormSq4 g f x - gradNormSq4 g f p₀| ≤ 2 * B * ε ^ 10 :=
      hgn_lip.trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
    have h2 : |gradNormSq4 g (warpedLevel4 f p₀ ε) x - gradNormSq4 g f x| ≤
        384 * B ^ 2 * ε ^ 10 := by
      unfold gradNormSq4 gradPair4
      have hsub :
          (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β * pderiv4 α (warpedLevel4 f p₀ ε) x *
              pderiv4 β (warpedLevel4 f p₀ ε) x) -
          (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β * pderiv4 α f x * pderiv4 β f x) =
          ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β *
            ((pderiv4 α (warpedLevel4 f p₀ ε) x - pderiv4 α f x) *
               pderiv4 β (warpedLevel4 f p₀ ε) x +
             pderiv4 α f x * (pderiv4 β (warpedLevel4 f p₀ ε) x - pderiv4 β f x)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _).trans ?_)
      have ht : ∀ α β : Fin 4,
          |(g x)⁻¹ α β *
            ((pderiv4 α (warpedLevel4 f p₀ ε) x - pderiv4 α f x) *
               pderiv4 β (warpedLevel4 f p₀ ε) x +
             pderiv4 α f x * (pderiv4 β (warpedLevel4 f p₀ ε) x - pderiv4 β f x))| ≤
          24 * B ^ 2 * ε ^ 10 := fun α β => by
        rw [abs_mul]
        refine (mul_le_mul (hgi_b α β) (abs_add_le _ _) (abs_nonneg _) (by linarith)).trans ?_
        rw [abs_mul, abs_mul]
        have ha := mul_le_mul (hdiff_pf α) (hph_b β) (abs_nonneg _) (by positivity)
        have hb := mul_le_mul (hpf_b α) (hdiff_pf β) (abs_nonneg _) (by linarith)
        nlinarith
      calc (∑ α : Fin 4, ∑ β : Fin 4, _)
          ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (24 * B ^ 2 * ε ^ 10) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ht α β
        _ = 384 * B ^ 2 * ε ^ 10 := by simp; ring
    have htri := abs_sub_le (gradNormSq4 g (warpedLevel4 f p₀ ε) x) (gradNormSq4 g f x)
      (gradNormSq4 g f p₀)
    have hpoly : 2 * B + 384 * B ^ 2 ≤ 200000 * B ^ 5 := by linarith
    exact (htri.trans (by linarith : _ ≤ (2 * B + 384 * B ^ 2) * ε ^ 10)).trans
      (mul_le_mul_of_nonneg_right hpoly (by positivity))
  · -- `|D²h̃_ε(∇h̃_ε, ∇h̃_ε)(x) - D²f(∇f, ∇f)(p₀)|`
    have hgradh_b : ∀ α, |gradVec4 g (warpedLevel4 f p₀ ε) x α| ≤ 20 * B ^ 2 := fun α => by
      unfold gradVec4
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ β : Fin 4, |(g x)⁻¹ α β * pderiv4 β (warpedLevel4 f p₀ ε) x| ≤ 5 * B ^ 2 :=
        fun β => by
          rw [abs_mul]
          calc _ ≤ B * (5 * B) := mul_le_mul (hgi_b α β) (hph_b β) (abs_nonneg _) (by linarith)
            _ = 5 * B ^ 2 := by ring
      calc (∑ β : Fin 4, _) ≤ ∑ _β : Fin 4, (5 * B ^ 2) := Finset.sum_le_sum fun β _ => ht β
        _ = 20 * B ^ 2 := by simp; ring
    have hgradf_b : ∀ α, |gradVec4 g f x α| ≤ 4 * B ^ 2 := fun α => by
      unfold gradVec4
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ β : Fin 4, |(g x)⁻¹ α β * pderiv4 β f x| ≤ B ^ 2 := fun β => by
        rw [abs_mul]
        calc _ ≤ B * B := mul_le_mul (hgi_b α β) (hpf_b β) (abs_nonneg _) (by linarith)
          _ = B ^ 2 := by ring
      calc (∑ β : Fin 4, _) ≤ ∑ _β : Fin 4, B ^ 2 := Finset.sum_le_sum fun β _ => ht β
        _ = 4 * B ^ 2 := by simp
    have hgrad_diff : ∀ α, |gradVec4 g (warpedLevel4 f p₀ ε) x α - gradVec4 g f x α| ≤
        16 * B * ε ^ 10 := fun α => by
      unfold gradVec4; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ β : Fin 4,
          |(g x)⁻¹ α β * pderiv4 β (warpedLevel4 f p₀ ε) x - (g x)⁻¹ α β * pderiv4 β f x| ≤
            4 * B * ε ^ 10 := fun β => by
        rw [← mul_sub, abs_mul]
        calc _ ≤ B * (4 * ε ^ 10) :=
              mul_le_mul (hgi_b α β) (hdiff_pf β) (abs_nonneg _) (by linarith)
          _ = 4 * B * ε ^ 10 := by ring
      calc (∑ β : Fin 4, _) ≤ ∑ _β : Fin 4, (4 * B * ε ^ 10) := Finset.sum_le_sum fun β _ => ht β
        _ = 16 * B * ε ^ 10 := by simp; ring
    have h1 : |covHessian4 g f x (gradVec4 g f x) (gradVec4 g f x) -
        covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀)| ≤ 2 * B * ε ^ 10 :=
      hD2N_lip.trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
    have h2 : |covHessian4 g (warpedLevel4 f p₀ ε) x
          (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x) -
        covHessian4 g f x
          (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x)| ≤
        115200 * B ^ 5 * ε ^ 10 := by
      rw [covHessian4_eq_sum_covHessEntry4, covHessian4_eq_sum_covHessEntry4]
      have hq := abs_sum_quad_diff_le4 (by positivity : 0 ≤ 18 * B * ε ^ 10) hentry_diff_x
        (gradVec4 g (warpedLevel4 f p₀ ε) x)
      have hsum_sq : (∑ α : Fin 4, (gradVec4 g (warpedLevel4 f p₀ ε) x α) ^ 2) ≤ 1600 * B ^ 4 := by
        have ht : ∀ α : Fin 4, (gradVec4 g (warpedLevel4 f p₀ ε) x α) ^ 2 ≤ (20 * B ^ 2) ^ 2 :=
          fun α => by
            have := pow_le_pow_left₀ (abs_nonneg _) (hgradh_b α) 2
            simpa [sq_abs] using this
        calc (∑ α : Fin 4, _) ≤ ∑ _α : Fin 4, (20 * B ^ 2) ^ 2 :=
              Finset.sum_le_sum fun α _ => ht α
          _ = 1600 * B ^ 4 := by simp; ring
      calc _ ≤ 4 * (18 * B * ε ^ 10) * (1600 * B ^ 4) :=
            hq.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
        _ = 115200 * B ^ 5 * ε ^ 10 := by ring
    have h3 : |covHessian4 g f x
          (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x) -
        covHessian4 g f x (gradVec4 g f x) (gradVec4 g f x)| ≤
        6144 * B ^ 4 * ε ^ 10 := by
      rw [covHessian4_eq_sum_covHessEntry4, covHessian4_eq_sum_covHessEntry4]
      have hsub :
          (∑ α : Fin 4, ∑ β : Fin 4, covHessEntry4 g f x α β *
              gradVec4 g (warpedLevel4 f p₀ ε) x α * gradVec4 g (warpedLevel4 f p₀ ε) x β) -
          (∑ α : Fin 4, ∑ β : Fin 4, covHessEntry4 g f x α β *
              gradVec4 g f x α * gradVec4 g f x β) =
          ∑ α : Fin 4, ∑ β : Fin 4, covHessEntry4 g f x α β *
            ((gradVec4 g (warpedLevel4 f p₀ ε) x α - gradVec4 g f x α) *
               gradVec4 g (warpedLevel4 f p₀ ε) x β +
             gradVec4 g f x α *
               (gradVec4 g (warpedLevel4 f p₀ ε) x β - gradVec4 g f x β)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _).trans ?_)
      have ht : ∀ α β : Fin 4,
          |covHessEntry4 g f x α β *
            ((gradVec4 g (warpedLevel4 f p₀ ε) x α - gradVec4 g f x α) *
               gradVec4 g (warpedLevel4 f p₀ ε) x β +
             gradVec4 g f x α *
               (gradVec4 g (warpedLevel4 f p₀ ε) x β - gradVec4 g f x β))| ≤
          384 * B ^ 4 * ε ^ 10 := fun α β => by
        rw [abs_mul]
        refine (mul_le_mul (hHf_b α β) (abs_add_le _ _) (abs_nonneg _) (by linarith)).trans ?_
        rw [abs_mul, abs_mul]
        have ha := mul_le_mul (hgrad_diff α) (hgradh_b β) (abs_nonneg _) (by positivity)
        have hb := mul_le_mul (hgradf_b α) (hgrad_diff β) (abs_nonneg _) (by positivity)
        have hab : |(gradVec4 g (warpedLevel4 f p₀ ε) x α - gradVec4 g f x α)| *
              |gradVec4 g (warpedLevel4 f p₀ ε) x β| +
            |gradVec4 g f x α| *
              |gradVec4 g (warpedLevel4 f p₀ ε) x β - gradVec4 g f x β| ≤
            384 * B ^ 3 * ε ^ 10 := by linarith
        calc B * _ ≤ B * (384 * B ^ 3 * ε ^ 10) := mul_le_mul_of_nonneg_left hab (by linarith)
          _ = 384 * B ^ 4 * ε ^ 10 := by ring
      calc (∑ α : Fin 4, ∑ β : Fin 4, _)
          ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (384 * B ^ 4 * ε ^ 10) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ht α β
        _ = 6144 * B ^ 4 * ε ^ 10 := by simp; ring
    have htri1 := abs_sub_le
      (covHessian4 g (warpedLevel4 f p₀ ε) x
        (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x))
      (covHessian4 g f x
        (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x))
      (covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀))
    have htri2 := abs_sub_le
      (covHessian4 g f x
        (gradVec4 g (warpedLevel4 f p₀ ε) x) (gradVec4 g (warpedLevel4 f p₀ ε) x))
      (covHessian4 g f x (gradVec4 g f x) (gradVec4 g f x))
      (covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀))
    have hpoly : 115200 * B ^ 5 + 6144 * B ^ 4 + 2 * B ≤ 200000 * B ^ 5 := by linarith
    exact (htri1.trans (by linarith : _ ≤ (115200 * B ^ 5 + 6144 * B ^ 4 + 2 * B) * ε ^ 10)).trans
      (mul_le_mul_of_nonneg_right hpoly (by positivity))
  · -- `|dirDeriv4 h̃_ε x (L x) - dirDeriv4 f p₀ (L p₀)|`
    have hsplit : dirDeriv4 (warpedLevel4 f p₀ ε) x (L x) - dirDeriv4 f p₀ (L p₀) =
        (dirDeriv4 f x (L x) - dirDeriv4 f p₀ (L p₀)) +
        ∑ μ : Fin 4, L x μ * (pderiv4 μ (warpedLevel4 f p₀ ε) x - pderiv4 μ f x) := by
      unfold dirDeriv4; simp only [Fin.sum_univ_four]; ring
    rw [hsplit]
    have h1 : |dirDeriv4 f x (L x) - dirDeriv4 f p₀ (L p₀)| ≤ 2 * B * ε ^ 10 :=
      hLf_lip.trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
    have h2 : |∑ μ : Fin 4, L x μ * (pderiv4 μ (warpedLevel4 f p₀ ε) x - pderiv4 μ f x)| ≤
        16 * B * ε ^ 10 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ μ : Fin 4, |L x μ * (pderiv4 μ (warpedLevel4 f p₀ ε) x - pderiv4 μ f x)| ≤
          4 * B * ε ^ 10 := fun μ => by
        rw [abs_mul]
        calc _ ≤ B * (4 * ε ^ 10) :=
              mul_le_mul (hL_b μ) (hdiff_pf μ) (abs_nonneg _) (by linarith)
          _ = 4 * B * ε ^ 10 := by ring
      calc (∑ μ : Fin 4, _) ≤ ∑ _μ : Fin 4, (4 * B * ε ^ 10) := Finset.sum_le_sum fun μ _ => ht μ
        _ = 16 * B * ε ^ 10 := by simp; ring
    have hpoly : 18 * B ≤ 200000 * B ^ 5 := by linarith
    exact ((abs_add_le _ _).trans (by linarith : _ ≤ 18 * B * ε ^ 10)).trans
      (mul_le_mul_of_nonneg_right hpoly (by positivity))
  · -- Entry bounds on `g` and `covHessEntry4`
    intro α β
    have hg1 : |g x α β| ≤ 200000 * B ^ 5 := (hg_b α β).trans hB_le_C₀
    have hg2 : |g x α β - g p₀ α β| ≤ 200000 * B ^ 5 * ε ^ 10 := by
      have h1 : |g x α β - g p₀ α β| ≤ 2 * B * ε ^ 10 :=
        (hg_lip α β).trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
      have : 2 * B ≤ 200000 * B ^ 5 := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right this (by positivity))
    have hH : |covHessEntry4 g (warpedLevel4 f p₀ ε) x α β - covHessEntry4 g f p₀ α β| ≤
        200000 * B ^ 5 * ε ^ 10 := by
      have h1 : |covHessEntry4 g f x α β - covHessEntry4 g f p₀ α β| ≤ 2 * B * ε ^ 10 :=
        (hHf_lip α β).trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
      have htri := abs_sub_le (covHessEntry4 g (warpedLevel4 f p₀ ε) x α β)
        (covHessEntry4 g f x α β) (covHessEntry4 g f p₀ α β)
      have : 20 * B ≤ 200000 * B ^ 5 := by linarith
      exact (htri.trans (by linarith [hentry_diff_x α β] : _ ≤ 20 * B * ε ^ 10)).trans
        (mul_le_mul_of_nonneg_right this (by positivity))
    exact ⟨hg1, hg2, hH⟩
  · -- Gradient entry perturbation `|∂_α h̃_ε x - ∂_α f p₀|`
    intro α
    have h1 : |pderiv4 α f x - pderiv4 α f p₀| ≤ 2 * B * ε ^ 10 :=
      (hpf_lip α).trans ((mul_le_mul_of_nonneg_left hnorm (by linarith)).trans (by linarith))
    have htri := abs_sub_le (pderiv4 α (warpedLevel4 f p₀ ε) x) (pderiv4 α f x) (pderiv4 α f p₀)
    have : 2 * B + 4 ≤ 200000 * B ^ 5 := by linarith [hB_pow 5]
    exact (htri.trans (by linarith [hdiff_pf α] : _ ≤ (2 * B + 4) * ε ^ 10)).trans
      (mul_le_mul_of_nonneg_right this (by positivity))

private lemma exists_zeroJet_floor_nhdsGT (G₀ D₀ μ C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hdich : G₀ ≠ 0 ∨ (G₀ = 0 ∧ D₀ < 0)) :
    ∃ c_zero : ℝ, 0 < c_zero ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∀ H_val D_val h_val : ℝ,
          |H_val - G₀| ≤ C₀ * ε ^ 10 →
          |D_val - D₀| ≤ C₀ * ε ^ 10 →
          |h_val - ε| ≤ C₀ * ε ^ 10 →
          c_zero * ε ≤ H_val ^ 2 - h_val * D_val - (μ / ε) * h_val ^ 2 * H_val) ∧
        32 * ε ^ 4 < c_zero * ε := by
  have hev01 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_nhds_iff.mpr ⟨Set.Ioo (-1) 1, fun x hx => hx.2, isOpen_Ioo, by norm_num⟩)).mp
      (eventually_mem_nhdsWithin.mono fun ε hε h1 => ⟨hε, h1⟩)
  rcases hdich with hG₀_ne | ⟨hG₀_eq, hD₀_neg⟩
  · have hG₀_sq : 0 < G₀ ^ 2 := sq_pos_of_ne_zero hG₀_ne
    refine ⟨G₀ ^ 2 / 8, by positivity, ?_⟩
    have hev1 := eventually_const_mul_pow_lt_nhdsGT C₀ (by norm_num : (0 : ℝ) < 1 / 4) (k := 9) (by norm_num)
    have hev2 := eventually_const_mul_pow_lt_nhdsGT C₀ (half_pos (abs_pos.mpr hG₀_ne)) (k := 10) (by norm_num)
    have hev3 := eventually_const_mul_pow_lt_nhdsGT
      (2 * (|D₀| + C₀) + 6 * |μ| * |G₀| + 1) (by positivity : 0 < G₀ ^ 2 / 8) (k := 1) (by norm_num)
    have hev4 := eventually_const_mul_pow_lt_nhdsGT 32 (by positivity : 0 < G₀ ^ 2 / 8) (k := 3) (by norm_num)
    filter_upwards [hev01, hev1, hev2, hev3, hev4] with ε ⟨hε_pos, hε_lt1⟩ h1 h2 h3 h4
    refine ⟨fun H_val D_val h_val hH hD hh => ?_, by
      calc 32 * ε ^ 4 = (32 * ε ^ 3) * ε := by ring
        _ < (G₀ ^ 2 / 8) * ε := mul_lt_mul_of_pos_right h4 hε_pos⟩
    have hH_lb : |G₀| / 2 ≤ |H_val| := by
      have htri : |G₀| - |H_val| ≤ |H_val - G₀| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub G₀ H_val
      linarith
    have hH_ub : |H_val| ≤ (3 / 2 : ℝ) * |G₀| := by
      have htri : |H_val| - |G₀| ≤ |H_val - G₀| := abs_sub_abs_le_abs_sub H_val G₀
      linarith
    have hH_sq : G₀ ^ 2 / 4 ≤ H_val ^ 2 := by
      have hsq : (|G₀| / 2) ^ 2 ≤ |H_val| ^ 2 := pow_le_pow_left₀ (by positivity) hH_lb 2
      have hl : (|G₀| / 2) ^ 2 = G₀ ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
      have hr : |H_val| ^ 2 = H_val ^ 2 := sq_abs H_val
      linarith
    have hh_ub : |h_val| ≤ 2 * ε := by
      have : |h_val - ε| ≤ (1 / 4 : ℝ) * ε := by
        calc |h_val - ε| ≤ (C₀ * ε ^ 9) * ε := by linarith [show C₀ * ε ^ 10 = (C₀ * ε ^ 9) * ε by ring]
          _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hε_pos)
      rw [abs_le] at this ⊢; constructor <;> linarith
    have hD_ub : |D_val| ≤ |D₀| + C₀ := by
      have hp : ε ^ 10 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
      have : |D_val| - |D₀| ≤ C₀ * 1 :=
        (abs_sub_abs_le_abs_sub D_val D₀).trans
          (hD.trans (mul_le_mul_of_nonneg_left hp (by linarith)))
      linarith
    have hterm1 : |h_val * D_val| ≤ 2 * (|D₀| + C₀) * ε := by
      rw [abs_mul]
      calc |h_val| * |D_val| ≤ (2 * ε) * (|D₀| + C₀) :=
            mul_le_mul hh_ub hD_ub (abs_nonneg _) (by positivity)
        _ = 2 * (|D₀| + C₀) * ε := by ring
    have hterm2 : |(μ / ε) * h_val ^ 2 * H_val| ≤ 6 * |μ| * |G₀| * ε := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hε_pos, abs_pow]
      have hh2 : |h_val| ^ 2 ≤ 4 * ε ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg h_val) hh_ub 2; linarith
      calc (|μ| / ε) * |h_val| ^ 2 * |H_val|
          ≤ (|μ| / ε) * (4 * ε ^ 2) * ((3 / 2 : ℝ) * |G₀|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh2 (by positivity))
              hH_ub (abs_nonneg _) (by positivity)
        _ = 6 * |μ| * |G₀| * ε := by field_simp; ring
    have herr : |h_val * D_val| + |(μ / ε) * h_val ^ 2 * H_val| ≤ G₀ ^ 2 / 8 := by
      have : (2 * (|D₀| + C₀) + 6 * |μ| * |G₀|) * ε ≤
          (2 * (|D₀| + C₀) + 6 * |μ| * |G₀| + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε_pos)
      have h3' : (2 * (|D₀| + C₀) + 6 * |μ| * |G₀| + 1) * ε < G₀ ^ 2 / 8 := by simpa using h3
      linarith
    have hG8_eps : (G₀ ^ 2 / 8) * ε ≤ G₀ ^ 2 / 8 :=
      (mul_le_mul_of_nonneg_left (le_of_lt hε_lt1) (by positivity)).trans (by linarith)
    linarith [le_abs_self (h_val * D_val), le_abs_self ((μ / ε) * h_val ^ 2 * H_val)]
  · have hc_N : 0 < -D₀ := neg_pos.mpr hD₀_neg
    refine ⟨(-D₀) / 4, by positivity, ?_⟩
    have hev1 := eventually_const_mul_pow_lt_nhdsGT C₀ (by norm_num : (0 : ℝ) < 1 / 4) (k := 9) (by norm_num)
    have hev2 := eventually_const_mul_pow_lt_nhdsGT C₀ (by positivity : 0 < (-D₀) / 3) (k := 10) (by norm_num)
    have hev3 := eventually_const_mul_pow_lt_nhdsGT (4 * |μ| * C₀) (by positivity : 0 < (-D₀) / 4) (k := 10) (by norm_num)
    have hev4 := eventually_const_mul_pow_lt_nhdsGT 32 (by positivity : 0 < (-D₀) / 4) (k := 3) (by norm_num)
    filter_upwards [hev01, hev1, hev2, hev3, hev4] with ε ⟨hε_pos, _⟩ h1 h2 h3 h4
    refine ⟨fun H_val D_val h_val hH hD hh => ?_, by
      calc 32 * ε ^ 4 = (32 * ε ^ 3) * ε := by ring
        _ < ((-D₀) / 4) * ε := mul_lt_mul_of_pos_right h4 hε_pos⟩
    have hH_abs : |H_val| ≤ C₀ * ε ^ 10 := by simpa [hG₀_eq] using hH
    have hh_bounds : (3 / 4 : ℝ) * ε ≤ h_val ∧ h_val ≤ 2 * ε := by
      have : |h_val - ε| ≤ (1 / 4 : ℝ) * ε := by
        calc |h_val - ε| ≤ (C₀ * ε ^ 9) * ε := by linarith [show C₀ * ε ^ 10 = (C₀ * ε ^ 9) * ε by ring]
          _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hε_pos)
      rw [abs_le] at this; constructor <;> linarith
    have hD_lb : (2 / 3 : ℝ) * (-D₀) ≤ -D_val := by
      have : |D_val - D₀| ≤ (-D₀) / 3 := le_trans hD (le_of_lt h2)
      rw [abs_le] at this; linarith
    have hprod : (1 / 2 : ℝ) * (-D₀) * ε ≤ -h_val * D_val := by
      have hp := mul_le_mul hh_bounds.1 hD_lb (by positivity) (by linarith [hh_bounds.1])
      linarith
    have herr : |(μ / ε) * h_val ^ 2 * H_val| ≤ ((-D₀) / 4) * ε := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hε_pos, abs_of_nonneg (sq_nonneg h_val)]
      have hh2 : h_val ^ 2 ≤ 4 * ε ^ 2 := by
        have h0 : 0 ≤ h_val := by linarith [hh_bounds.1]
        have hp2 := pow_le_pow_left₀ h0 hh_bounds.2 2
        linarith [show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
      calc (|μ| / ε) * h_val ^ 2 * |H_val|
          ≤ (|μ| / ε) * (4 * ε ^ 2) * (C₀ * ε ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh2 (by positivity))
              hH_abs (abs_nonneg _) (by positivity)
        _ = (4 * |μ| * C₀ * ε ^ 10) * ε := by field_simp
        _ ≤ ((-D₀) / 4) * ε := mul_le_mul_of_nonneg_right (le_of_lt h3) (le_of_lt hε_pos)
    linarith [sq_nonneg H_val, le_abs_self ((μ / ε) * h_val ^ 2 * H_val)]

/-- Uniform small-scale selection `ε > 0` for the logarithmic Carleman weight
`f_ε = log h̃_ε` on `Q_ε = closedCube4 p₀ (2 * ε^{10})`, establishing simultaneous 0-jet
pseudoconvexity, 1-jet `T`-conditional pseudoconvexity, `T`-drift dominance, `L`-transport
positivity, and strict weight separation `r_inner < r_outer` between `openCube4 p₀ (ε^{35})`
and `{x ∈ Q_ε | ½ ε^{20} ≤ |x - p₀|² ∧ f(p₀) ≤ f(x)}`. -/
lemma exists_carleman_scale_on_cube4
    {g : Sym2Field4} {U_loc : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U_loc)
    {p₀ : Vec4} (hp₀ : p₀ ∈ U_loc)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f U_loc)
    (hf_p0_zero : ∀ x ∈ U_loc, pderiv4 0 f x = 0)
    (hf_convex : IsStrictlyTNullConvexAt4 g stationaryVec4 f p₀)
    {L : VecField4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) U_loc)
    (hLf_pos : 0 < dirDeriv4 f p₀ (L p₀)) :
    ∃ (ε μ₁ c_grad A_T c_L r_inner r_outer : ℝ) (U_ε : Set Vec4),
      0 < ε ∧ 0 < c_grad ∧ 0 < A_T ∧ 0 < c_L ∧ r_inner < r_outer ∧
      IsOpen U_ε ∧ U_ε ⊆ U_loc ∧
      closedCube4 p₀ (2 * ε ^ 10) ⊆ U_ε ∧
      (∀ x ∈ U_ε, 0 < warpedLevel4 f p₀ ε x) ∧
      (openCube4 p₀ (ε ^ 35) ⊆ closedCube4 p₀ (2 * ε ^ 10)) ∧
      (∀ x ∈ openCube4 p₀ (ε ^ 35),
        euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 ∧
        carlemanWeight4 f p₀ ε x ≤ r_inner) ∧
      (∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
        (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x → f p₀ ≤ f x →
        r_outer ≤ carlemanWeight4 f p₀ ε x) ∧
      (∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
        2 ≤ -μ₁ * gradNormSq4 g (carlemanWeight4 f p₀ ε) x -
          covHessian4 g (carlemanWeight4 f p₀ ε) x
            (gradVec4 g (carlemanWeight4 f p₀ ε) x)
            (gradVec4 g (carlemanWeight4 f p₀ ε) x) ∧
        8 * A_T * (pderiv4 0 (carlemanWeight4 f p₀ ε) x) ^ 2 ≤ 1) ∧
      (∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ ψ : Vec4 → ℝ,
        c_grad * (∑ β : Fin 4, (pderiv4 β ψ x) ^ 2) ≤
          4 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ x) -
               covHessian4 g (carlemanWeight4 f p₀ ε) x
                 (gradVec4 g ψ x) (gradVec4 g ψ x)) +
          4 * A_T * ((gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 +
                     (pderiv4 0 ψ x) ^ 2)) ∧
      (∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
        c_L ≤ dirDeriv4 (carlemanWeight4 f p₀ ε) x (L x)) := by
  have hU_open : IsOpen U_loc := hg.open_domain
  have hdet_ne : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨μ, A₁, c₁, hA₁_pos, hc₁_pos, hS_p₀⟩ :=
    t_conditional_pseudoconvex_s_lemma4 (hg.lorentzian p₀ hp₀) hf_convex
  have hdich_raw := strict_T_null_convex_grad_dichotomy4 (hg.lorentzian p₀ hp₀) hf_convex
  have hG₀_def_eq :
      (∑ α : Fin 4, (∑ β : Fin 4, (g p₀)⁻¹ α β * pderiv4 β f p₀) * pderiv4 α f p₀) =
        gradNormSq4 g f p₀ := by
    unfold gradNormSq4 gradPair4
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hdich : gradNormSq4 g f p₀ ≠ 0 ∨
      (gradNormSq4 g f p₀ = 0 ∧
       covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀) < 0) := by
    dsimp only at hdich_raw
    rw [hG₀_def_eq] at hdich_raw
    exact hdich_raw
  obtain ⟨R₀, C₀, hR₀_pos, _, hC₀1, hopen_R₀, hjet⟩ :=
    exists_warpedLevel_jet_bounds_on_cube4 hg hp₀ hf_cd hL_cd
  obtain ⟨c_zero, hc_zero_pos, hev_zero⟩ :=
    exists_zeroJet_floor_nhdsGT (gradNormSq4 g f p₀)
      (covHessian4 g f p₀ (gradVec4 g f p₀) (gradVec4 g f p₀)) μ C₀ hC₀1 hdich
  have hev01 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_nhds_iff.mpr ⟨Set.Ioo (-1) 1, fun x hx => hx.2, isOpen_Ioo, by norm_num⟩)).mp
      (eventually_mem_nhdsWithin.mono fun ε hε h1 => ⟨hε, h1⟩)
  have hev_R₀ := eventually_const_mul_pow_lt_nhdsGT 2 hR₀_pos (k := 10) (by norm_num)
  have hev_h := eventually_const_mul_pow_lt_nhdsGT C₀ (by norm_num : (0 : ℝ) < 1 / 2) (k := 9) (by norm_num)
  have hev_in1 := eventually_const_mul_pow_lt_nhdsGT 1 (by norm_num : (0 : ℝ) < 2) (k := 25) (by norm_num)
  have hev_in2 := eventually_const_mul_pow_lt_nhdsGT 4 (by norm_num : (0 : ℝ) < 1 / 2) (k := 50) (by norm_num)
  have hev_in3 := eventually_const_mul_pow_lt_nhdsGT (C₀ + 4) (by norm_num : (0 : ℝ) < 1 / 4) (k := 3) (by norm_num)
  have hev_L := eventually_const_mul_pow_lt_nhdsGT C₀ (half_pos hLf_pos) (k := 10) (by norm_num)
  have hev_T := eventually_const_mul_pow_lt_nhdsGT (8192 * A₁) zero_lt_one (k := 41) (by norm_num)
  have hev_1jet := eventually_const_mul_pow_lt_nhdsGT
    (4 * (|μ| * C₀ ^ 2 + (|μ| + 1) * C₀ + C₀) + 16 * A₁ * C₀ ^ 2)
    (half_pos hc₁_pos) (k := 9) (by norm_num)
  have hev_all :=
    hev01.and (hev_R₀.and (hev_h.and (hev_in1.and (hev_in2.and
      (hev_in3.and (hev_L.and (hev_T.and (hev_1jet.and hev_zero))))))))
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, ⟨hε_pos, hε_lt1⟩, hε_R₀, hε_h, hε_in1, hε_in2, hε_in3,
    hε_L, hε_T, hε_1jet, hε_zero, hε_32⟩ := hev_all.exists
  let U_ε : Set Vec4 := {x ∈ openCube4 p₀ R₀ | 0 < warpedLevel4 f p₀ ε x}
  have hQ_sub_openR₀ : closedCube4 p₀ (2 * ε ^ 10) ⊆ openCube4 p₀ R₀ :=
    closedCube4_subset_openCube4 p₀ hε_R₀
  have hh_bounds_on_Q : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
      ε / 2 ≤ warpedLevel4 f p₀ ε x ∧ warpedLevel4 f p₀ ε x ≤ 2 * ε := by
    intro x hx
    have hd : |warpedLevel4 f p₀ ε x - ε| ≤ ε / 2 := by
      calc |warpedLevel4 f p₀ ε x - ε|
          ≤ C₀ * ε ^ 10 := (hjet hε_pos hε_lt1 hε_R₀ x hx).2.1
        _ = (C₀ * ε ^ 9) * ε := by ring
        _ ≤ (1 / 2 : ℝ) * ε := mul_le_mul_of_nonneg_right (le_of_lt hε_h) (le_of_lt hε_pos)
        _ = ε / 2 := by ring
    rw [abs_le] at hd; exact ⟨by linarith, by linarith⟩
  have hU_ε_open : IsOpen U_ε :=
    ((contDiffOn_warpedLevel4 hf_cd p₀ ε).continuousOn.mono
      hopen_R₀).isOpen_inter_preimage (isOpen_openCube4 p₀ R₀) isOpen_Ioi
  have hQ_sub_Uε : closedCube4 p₀ (2 * ε ^ 10) ⊆ U_ε := fun x hx =>
    ⟨hQ_sub_openR₀ hx, lt_of_lt_of_le (half_pos hε_pos) (hh_bounds_on_Q x hx).1⟩
  have hrin_lt_rout :
      Real.log (ε + (1 / 4 : ℝ) * ε ^ 32) < Real.log (ε + (1 / 2 : ℝ) * ε ^ 32) := by
    apply Real.log_lt_log (by positivity)
    have : 0 < ε ^ 32 := by positivity
    linarith
  have hinner_sub_Q : openCube4 p₀ (ε ^ 35) ⊆ closedCube4 p₀ (2 * ε ^ 10) := by
    refine (openCube4_subset_closedCube4 p₀ (ε ^ 35)).trans (closedCube4_mono p₀ ?_)
    calc ε ^ 35 = (1 * ε ^ 25) * ε ^ 10 := by ring
      _ ≤ 2 * ε ^ 10 := mul_le_mul_of_nonneg_right (le_of_lt hε_in1) (by positivity)
  refine ⟨ε, μ / ε, c₁ / (64 * C₀ ^ 2 * ε), 16 * A₁ / ε,
    dirDeriv4 f p₀ (L p₀) / (4 * ε),
    Real.log (ε + (1 / 4 : ℝ) * ε ^ 32), Real.log (ε + (1 / 2 : ℝ) * ε ^ 32), U_ε,
    hε_pos, by positivity, by positivity, by positivity, hrin_lt_rout,
    hU_ε_open, fun _ hx => hopen_R₀ hx.1, hQ_sub_Uε, fun _ hx => hx.2,
    hinner_sub_Q, ?_, ?_, ?_, ?_, ?_⟩
  · -- Inner cube `openCube4 p₀ (ε^{35})`
    intro x hx
    have hx_cl : x ∈ closedCube4 p₀ (ε ^ 35) := openCube4_subset_closedCube4 p₀ _ hx
    have hx_Q : x ∈ closedCube4 p₀ (2 * ε ^ 10) := hinner_sub_Q hx
    have hdist : euclidDistSq4 p₀ x ≤ 4 * ε ^ 70 := by
      have := euclidDistSq4_le_of_mem_closedCube4 hx_cl; linarith
    have hdist_lt : euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 := by
      calc euclidDistSq4 p₀ x ≤ (4 * ε ^ 50) * ε ^ 20 := by linarith
        _ < (1 / 2 : ℝ) * ε ^ 20 := mul_lt_mul_of_pos_right hε_in2 (by positivity)
    refine ⟨hdist_lt, ?_⟩
    unfold carlemanWeight4
    apply Real.log_le_log (lt_of_lt_of_le (half_pos hε_pos) (hh_bounds_on_Q x hx_Q).1)
    have hnorm : ‖x - p₀‖ ≤ ε ^ 35 := norm_sub_le_of_mem_closedCube4 (by positivity) hx_cl
    have hfx : f x - f p₀ ≤ C₀ * ε ^ 35 := by
      have hl := ((hjet hε_pos hε_lt1 hε_R₀ x hx_Q).1).trans
        (mul_le_mul_of_nonneg_left hnorm (by linarith))
      linarith [le_abs_self (f x - f p₀)]
    have he82 : ε ^ 12 * euclidDistSq4 p₀ x ≤ 4 * ε ^ 35 := by
      have hp : ε ^ 47 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
      calc ε ^ 12 * euclidDistSq4 p₀ x ≤ ε ^ 12 * (4 * ε ^ 70) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = (4 * ε ^ 35) * ε ^ 47 := by ring
        _ ≤ (4 * ε ^ 35) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 4 * ε ^ 35 := by ring
    unfold warpedLevel4
    have h35 : (C₀ + 4) * ε ^ 35 ≤ (1 / 4 : ℝ) * ε ^ 32 := by
      calc (C₀ + 4) * ε ^ 35 = ((C₀ + 4) * ε ^ 3) * ε ^ 32 := by ring
        _ ≤ (1 / 4 : ℝ) * ε ^ 32 := mul_le_mul_of_nonneg_right (le_of_lt hε_in3) (by positivity)
    linarith
  · -- Outer cutoff annulus lower bound
    intro x _ hdist hfx
    unfold carlemanWeight4
    apply Real.log_le_log (by positivity)
    unfold warpedLevel4
    have : (1 / 2 : ℝ) * ε ^ 32 ≤ ε ^ 12 * euclidDistSq4 p₀ x := by
      calc (1 / 2 : ℝ) * ε ^ 32 = ε ^ 12 * ((1 / 2 : ℝ) * ε ^ 20) := by ring
        _ ≤ ε ^ 12 * euclidDistSq4 p₀ x := mul_le_mul_of_nonneg_left hdist (by positivity)
    linarith
  · -- 0-jet floor `≥ 2` and `T`-drift `8 A_T (∂₀ f_ε)² ≤ 1`
    intro x hx
    have hx_U : x ∈ U_loc := hopen_R₀ (hQ_sub_openR₀ hx)
    have hh_pos : 0 < warpedLevel4 f p₀ ε x :=
      lt_of_lt_of_le (half_pos hε_pos) (hh_bounds_on_Q x hx).1
    have hh_ne : warpedLevel4 f p₀ ε x ≠ 0 := ne_of_gt hh_pos
    have hf_cd2 : ContDiffAt ℝ 2 f x :=
      ((hf_cd.contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp))
    have hf_d1 : DifferentiableAt ℝ f x :=
      (hf_cd2.of_le one_le_two).differentiableAt one_ne_zero
    have hh_cd2 : ContDiffAt ℝ 2 (warpedLevel4 f p₀ ε) x :=
      (((contDiffOn_warpedLevel4 hf_cd p₀ ε).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp))
    have hh_d1 : DifferentiableAt ℝ (warpedLevel4 f p₀ ε) x :=
      (hh_cd2.of_le one_le_two).differentiableAt one_ne_zero
    have hjx := hjet hε_pos hε_lt1 hε_R₀ x hx
    refine ⟨?_, ?_⟩
    · unfold carlemanWeight4
      rw [carlemanWeight4_zeroJet_eq g hh_cd2 hh_ne (μ / ε)]
      have hnum_lb := hε_zero _ _ _ hjx.2.2.1 hjx.2.2.2.1 hjx.2.1
      have hinv4_lb : (2 * ε)⁻¹ ^ 4 ≤ ((warpedLevel4 f p₀ ε x)⁻¹) ^ 4 :=
        pow_le_pow_left₀ (by positivity)
          ((inv_le_inv₀ (by positivity) hh_pos).mpr (hh_bounds_on_Q x hx).2) 4
      have h2_le : 2 ≤ (2 * ε)⁻¹ ^ 4 * (c_zero * ε) := by
        have h16 : 0 < (2 * ε) ^ 4 := by positivity
        rw [inv_pow, le_inv_mul_iff₀ h16]
        linarith [show 2 * (2 * ε) ^ 4 = 32 * ε ^ 4 by ring]
      exact h2_le.trans (mul_le_mul hinv4_lb hnum_lb (by positivity) (by positivity))
    · unfold carlemanWeight4
      rw [pderiv4_log_comp4 hh_d1 hh_ne 0, pderiv4_warpedLevel4 hf_d1 p₀ ε 0, hf_p0_zero x hx_U,
          zero_add]
      have hx0 : |x 0 - p₀ 0| ≤ 2 * ε ^ 10 := abs_sub_le_of_mem_closedCube4 hx 0
      have hinv_ub : (warpedLevel4 f p₀ ε x)⁻¹ ≤ 2 / ε := by
        rw [inv_le_iff_one_le_mul₀ hh_pos]
        have := (hh_bounds_on_Q x hx).1; field_simp; linarith
      have hp_abs : |(warpedLevel4 f p₀ ε x)⁻¹ * (2 * ε ^ 12 * (x 0 - p₀ 0))| ≤ 8 * ε ^ 21 := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh_pos),
            abs_of_pos (by positivity : 0 < 2 * ε ^ 12)]
        calc (warpedLevel4 f p₀ ε x)⁻¹ * ((2 * ε ^ 12) * |x 0 - p₀ 0|)
            ≤ (2 / ε) * ((2 * ε ^ 12) * (2 * ε ^ 10)) :=
              mul_le_mul hinv_ub (mul_le_mul_of_nonneg_left hx0 (by positivity))
                (by positivity) (by positivity)
          _ = 8 * ε ^ 21 := by field_simp; ring
      have hp_sq : ((warpedLevel4 f p₀ ε x)⁻¹ * (2 * ε ^ 12 * (x 0 - p₀ 0))) ^ 2 ≤ 64 * ε ^ 42 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hp_abs 2
        have h64 : (8 * ε ^ 21) ^ 2 = 64 * ε ^ 42 := by ring
        rw [sq_abs, h64] at this; exact this
      calc 8 * (16 * A₁ / ε) * ((warpedLevel4 f p₀ ε x)⁻¹ * (2 * ε ^ 12 * (x 0 - p₀ 0))) ^ 2
          ≤ 8 * (16 * A₁ / ε) * (64 * ε ^ 42) :=
            mul_le_mul_of_nonneg_left hp_sq (by positivity)
        _ = 8192 * A₁ * ε ^ 41 := by field_simp; ring
        _ ≤ 1 := le_of_lt hε_T
  · -- 1-jet `T`-conditional pseudoconvexity
    intro x hx ψ
    have hx_U : x ∈ U_loc := hopen_R₀ (hQ_sub_openR₀ hx)
    have hh_pos : 0 < warpedLevel4 f p₀ ε x :=
      lt_of_lt_of_le (half_pos hε_pos) (hh_bounds_on_Q x hx).1
    have hh_ne : warpedLevel4 f p₀ ε x ≠ 0 := ne_of_gt hh_pos
    have hh_cd2 : ContDiffAt ℝ 2 (warpedLevel4 f p₀ ε) x :=
      (((contDiffOn_warpedLevel4 hf_cd p₀ ε).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp))
    have hh_d1 : DifferentiableAt ℝ (warpedLevel4 f p₀ ε) x :=
      (hh_cd2.of_le one_le_two).differentiableAt one_ne_zero
    have hjx := hjet hε_pos hε_lt1 hε_R₀ x hx
    let X : Vec4 := gradVec4 g ψ x
    let S_X : ℝ := ∑ α : Fin 4, (X α) ^ 2
    have hSX_nn : 0 ≤ S_X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp10_9 : ε ^ 10 ≤ ε ^ 9 := by
      calc ε ^ 10 = ε ^ 9 * ε := by ring
        _ ≤ ε ^ 9 * 1 := mul_le_mul_of_nonneg_left (le_of_lt hε_lt1) (by positivity)
        _ = ε ^ 9 := by ring
    have hp20_9 : ε ^ 20 ≤ ε ^ 9 := by
      have hp11 : ε ^ 11 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) (le_of_lt hε_lt1)
      calc ε ^ 20 = ε ^ 9 * ε ^ 11 := by ring
        _ ≤ ε ^ 9 * 1 := mul_le_mul_of_nonneg_left hp11 (by positivity)
        _ = ε ^ 9 := by ring
    have hμh_diff : |(μ / ε) * warpedLevel4 f p₀ ε x - μ| ≤ |μ| * C₀ * ε ^ 9 := by
      have heq_m : (μ / ε) * warpedLevel4 f p₀ ε x - μ = (μ / ε) * (warpedLevel4 f p₀ ε x - ε) := by
        field_simp
      rw [heq_m, abs_mul, abs_div, abs_of_pos hε_pos]
      calc (|μ| / ε) * |warpedLevel4 f p₀ ε x - ε|
          ≤ (|μ| / ε) * (C₀ * ε ^ 10) := mul_le_mul_of_nonneg_left hjx.2.1 (by positivity)
        _ = |μ| * C₀ * ε ^ 9 := by field_simp
    have hquad_entry : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        quadForm4 M X = ∑ α : Fin 4, ∑ β : Fin 4, M α β * X α * X β := fun M => by
      unfold quadForm4 bilinForm4
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hgx_abs : |quadForm4 (g x) X| ≤ 4 * C₀ * S_X := by
      have h0 : (∑ α : Fin 4, ∑ β : Fin 4, (0 : ℝ) * X α * X β) = 0 := by simp
      have hq := abs_sum_quad_diff_le4 (M₁ := fun α β => g x α β) (M₂ := fun _ _ => 0)
        (by linarith : 0 ≤ C₀) (fun α β => by simpa using (hjx.2.2.2.2.2.1 α β).1) X
      rw [← hquad_entry (g x), h0, sub_zero] at hq
      exact hq
    have hg_diff : |quadForm4 (g x) X - quadForm4 (g p₀) X| ≤ 4 * C₀ * ε ^ 10 * S_X := by
      rw [hquad_entry (g x), hquad_entry (g p₀)]
      have hq := abs_sum_quad_diff_le4 (by positivity : 0 ≤ C₀ * ε ^ 10)
        (fun α β => (hjx.2.2.2.2.2.1 α β).2.1) X
      simpa [S_X, mul_assoc] using hq
    have hhess_diff :
        |covHessian4 g (warpedLevel4 f p₀ ε) x X X - covHessian4 g f p₀ X X| ≤
          4 * C₀ * ε ^ 10 * S_X := by
      rw [covHessian4_eq_sum_covHessEntry4, covHessian4_eq_sum_covHessEntry4]
      have hq := abs_sum_quad_diff_le4 (by positivity : 0 ≤ C₀ * ε ^ 10)
        (fun α β => (hjx.2.2.2.2.2.1 α β).2.2) X
      simpa [S_X, mul_assoc] using hq
    have hpert_quad :
        |((μ / ε) * warpedLevel4 f p₀ ε x * quadForm4 (g x) X -
          covHessian4 g (warpedLevel4 f p₀ ε) x X X) -
         (μ * quadForm4 (g p₀) X - covHessian4 g f p₀ X X)| ≤
        4 * (|μ| * C₀ ^ 2 + (|μ| + 1) * C₀ + C₀) * ε ^ 9 * S_X := by
      have hsplit :
          ((μ / ε) * warpedLevel4 f p₀ ε x * quadForm4 (g x) X -
            covHessian4 g (warpedLevel4 f p₀ ε) x X X) -
          (μ * quadForm4 (g p₀) X - covHessian4 g f p₀ X X) =
          ((μ / ε) * warpedLevel4 f p₀ ε x - μ) * quadForm4 (g x) X +
          μ * (quadForm4 (g x) X - quadForm4 (g p₀) X) -
          (covHessian4 g (warpedLevel4 f p₀ ε) x X X - covHessian4 g f p₀ X X) := by ring
      rw [hsplit]
      have ha1 : |((μ / ε) * warpedLevel4 f p₀ ε x - μ) * quadForm4 (g x) X| ≤
          4 * |μ| * C₀ ^ 2 * ε ^ 9 * S_X := by
        rw [abs_mul]
        calc _ ≤ (|μ| * C₀ * ε ^ 9) * (4 * C₀ * S_X) :=
              mul_le_mul hμh_diff hgx_abs (abs_nonneg _) (by positivity)
          _ = 4 * |μ| * C₀ ^ 2 * ε ^ 9 * S_X := by ring
      have ha2 : |μ * (quadForm4 (g x) X - quadForm4 (g p₀) X)| ≤
          4 * (|μ| + 1) * C₀ * ε ^ 9 * S_X := by
        rw [abs_mul]
        calc |μ| * _ ≤ (|μ| + 1) * (4 * C₀ * ε ^ 10 * S_X) :=
              mul_le_mul (by linarith) hg_diff (abs_nonneg _) (by positivity)
          _ = (4 * (|μ| + 1) * C₀ * S_X) * ε ^ 10 := by ring
          _ ≤ (4 * (|μ| + 1) * C₀ * S_X) * ε ^ 9 :=
              mul_le_mul_of_nonneg_left hp10_9 (by positivity)
          _ = 4 * (|μ| + 1) * C₀ * ε ^ 9 * S_X := by ring
      have ha3 : |covHessian4 g (warpedLevel4 f p₀ ε) x X X - covHessian4 g f p₀ X X| ≤
          4 * C₀ * ε ^ 9 * S_X := by
        calc _ ≤ (4 * C₀ * S_X) * ε ^ 10 := by linarith
          _ ≤ (4 * C₀ * S_X) * ε ^ 9 := mul_le_mul_of_nonneg_left hp10_9 (by positivity)
          _ = 4 * C₀ * ε ^ 9 * S_X := by ring
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      linarith
    have hdir_sq : (dirDeriv4 f p₀ X) ^ 2 ≤
        8 * (gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 + 8 * C₀ ^ 2 * ε ^ 9 * S_X := by
      have hdir_eq : dirDeriv4 (warpedLevel4 f p₀ ε) x X =
          warpedLevel4 f p₀ ε x * gradPair4 g (carlemanWeight4 f p₀ ε) ψ x := by
        unfold carlemanWeight4
        rw [gradPair4_log_comp4 g ψ hh_d1 hh_ne, ← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul]
        dsimp [X]; unfold dirDeriv4 gradPair4 gradVec4
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ => by ring
      have hdiff_lin : (dirDeriv4 f p₀ X - dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 ≤
          4 * C₀ ^ 2 * ε ^ 20 * S_X := by
        unfold dirDeriv4; rw [← Finset.sum_sub_distrib]
        have hcs : (∑ μ : Fin 4, (X μ * pderiv4 μ f p₀ - X μ * pderiv4 μ (warpedLevel4 f p₀ ε) x)) ^ 2 ≤
            S_X * ∑ μ : Fin 4, (pderiv4 μ f p₀ - pderiv4 μ (warpedLevel4 f p₀ ε) x) ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X
            (fun μ => pderiv4 μ f p₀ - pderiv4 μ (warpedLevel4 f p₀ ε) x)
          simpa [mul_sub, S_X] using this
        have ht : ∀ μ : Fin 4, (pderiv4 μ f p₀ - pderiv4 μ (warpedLevel4 f p₀ ε) x) ^ 2 ≤
            (C₀ * ε ^ 10) ^ 2 := fun μ => by
          have ha : |pderiv4 μ f p₀ - pderiv4 μ (warpedLevel4 f p₀ ε) x| ≤ C₀ * ε ^ 10 := by
            rw [abs_sub_comm]; exact hjx.2.2.2.2.2.2 μ
          have := pow_le_pow_left₀ (abs_nonneg _) ha 2; simpa [sq_abs] using this
        calc _ ≤ S_X * ∑ _μ : Fin 4, (C₀ * ε ^ 10) ^ 2 :=
              hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => ht μ) hSX_nn)
          _ = 4 * C₀ ^ 2 * ε ^ 20 * S_X := by simp; ring
      have hh2_le4 : (warpedLevel4 f p₀ ε x) ^ 2 ≤ 4 := by
        have hle2 : warpedLevel4 f p₀ ε x ≤ 2 := (hh_bounds_on_Q x hx).2.trans (by linarith)
        have := pow_le_pow_left₀ (le_of_lt hh_pos) hle2 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h2sq : (dirDeriv4 f p₀ X) ^ 2 ≤
          2 * (dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 +
          2 * (dirDeriv4 f p₀ X - dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 := by
        have h0 : 0 ≤ (2 * dirDeriv4 (warpedLevel4 f p₀ ε) x X - dirDeriv4 f p₀ X) ^ 2 :=
          sq_nonneg _
        linarith [show 2 * (dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 +
            2 * (dirDeriv4 f p₀ X - dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 -
            (dirDeriv4 f p₀ X) ^ 2 =
            (2 * dirDeriv4 (warpedLevel4 f p₀ ε) x X - dirDeriv4 f p₀ X) ^ 2 by ring]
      rw [hdir_eq] at h2sq
      have h1_le : 2 * (warpedLevel4 f p₀ ε x * gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 ≤
          8 * (gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 := by
        calc 2 * (warpedLevel4 f p₀ ε x * gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2
            = (2 * (gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2) * (warpedLevel4 f p₀ ε x) ^ 2 := by ring
          _ ≤ (2 * (gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hh2_le4 (by positivity)
          _ = 8 * (gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 := by ring
      have h2_le : 2 * (dirDeriv4 f p₀ X - dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 ≤
          8 * C₀ ^ 2 * ε ^ 9 * S_X := by
        calc 2 * (dirDeriv4 f p₀ X - dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2
            ≤ 2 * (4 * C₀ ^ 2 * ε ^ 20 * S_X) := mul_le_mul_of_nonneg_left hdiff_lin (by norm_num)
          _ = (8 * C₀ ^ 2 * S_X) * ε ^ 20 := by ring
          _ ≤ (8 * C₀ ^ 2 * S_X) * ε ^ 9 := mul_le_mul_of_nonneg_left hp20_9 (by positivity)
          _ = 8 * C₀ ^ 2 * ε ^ 9 * S_X := by ring
      rw [hdir_eq] at h2_le
      linarith
    have hT_sq : (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 ≤
        2 * (pderiv4 0 ψ x) ^ 2 + 8 * C₀ ^ 2 * ε ^ 9 * S_X := by
      have hTx : bilinForm4 (g x) (stationaryVec4 x) X = pderiv4 0 ψ x :=
        bilinForm4_stationaryVec4_gradVec4 hg ψ hx_U
      have hdiff_T : (bilinForm4 (g p₀) (stationaryVec4 p₀) X -
          bilinForm4 (g x) (stationaryVec4 x) X) ^ 2 ≤ 4 * C₀ ^ 2 * ε ^ 20 * S_X := by
        have heq_T : bilinForm4 (g p₀) (stationaryVec4 p₀) X -
            bilinForm4 (g x) (stationaryVec4 x) X =
            ∑ ν : Fin 4, (g p₀ 0 ν - g x 0 ν) * X ν := by
          unfold bilinForm4 stationaryVec4 basisVec4; simp only [Fin.sum_univ_four]; simp; ring
        rw [heq_T]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun ν => g p₀ 0 ν - g x 0 ν) X
        have ht : ∀ ν : Fin 4, (g p₀ 0 ν - g x 0 ν) ^ 2 ≤ (C₀ * ε ^ 10) ^ 2 := fun ν => by
          have ha : |g p₀ 0 ν - g x 0 ν| ≤ C₀ * ε ^ 10 := by
            rw [abs_sub_comm]; exact (hjx.2.2.2.2.2.1 0 ν).2.1
          have := pow_le_pow_left₀ (abs_nonneg _) ha 2; simpa [sq_abs] using this
        calc _ ≤ (∑ _ν : Fin 4, (C₀ * ε ^ 10) ^ 2) * S_X :=
              hcs.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun ν _ => ht ν) hSX_nn)
          _ = 4 * C₀ ^ 2 * ε ^ 20 * S_X := by
              simp only [Fin.sum_univ_four]; ring
      have h2sq : (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 ≤
          2 * (bilinForm4 (g x) (stationaryVec4 x) X) ^ 2 +
          2 * (bilinForm4 (g p₀) (stationaryVec4 p₀) X -
               bilinForm4 (g x) (stationaryVec4 x) X) ^ 2 := by
        have h0 : 0 ≤ (2 * bilinForm4 (g x) (stationaryVec4 x) X -
            bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 := sq_nonneg _
        linarith [show 2 * (bilinForm4 (g x) (stationaryVec4 x) X) ^ 2 +
            2 * (bilinForm4 (g p₀) (stationaryVec4 p₀) X -
                 bilinForm4 (g x) (stationaryVec4 x) X) ^ 2 -
            (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 =
            (2 * bilinForm4 (g x) (stationaryVec4 x) X -
             bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 by ring]
      have h2_le : 2 * (bilinForm4 (g p₀) (stationaryVec4 p₀) X -
          bilinForm4 (g x) (stationaryVec4 x) X) ^ 2 ≤ 8 * C₀ ^ 2 * ε ^ 9 * S_X := by
        calc _ ≤ 2 * (4 * C₀ ^ 2 * ε ^ 20 * S_X) := mul_le_mul_of_nonneg_left hdiff_T (by norm_num)
          _ = (8 * C₀ ^ 2 * S_X) * ε ^ 20 := by ring
          _ ≤ (8 * C₀ ^ 2 * S_X) * ε ^ 9 := mul_le_mul_of_nonneg_left hp20_9 (by positivity)
          _ = 8 * C₀ ^ 2 * ε ^ 9 * S_X := by ring
      rw [hTx] at h2sq h2_le
      linarith
    have h1jet_h :
        (c₁ / 2) * S_X ≤
          ((μ / ε) * warpedLevel4 f p₀ ε x * quadForm4 (g x) X -
           covHessian4 g (warpedLevel4 f p₀ ε) x X X) +
          8 * A₁ * ((gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 + (pderiv4 0 ψ x) ^ 2) := by
      have hS_X := hS_p₀ X
      have hsum_pen : (dirDeriv4 f p₀ X) ^ 2 + (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2 ≤
          8 * ((gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 + (pderiv4 0 ψ x) ^ 2) +
          16 * C₀ ^ 2 * ε ^ 9 * S_X := by
        have hp0_nn : 0 ≤ (pderiv4 0 ψ x) ^ 2 := sq_nonneg _
        linarith
      have hpen : A₁ * ((dirDeriv4 f p₀ X) ^ 2 + (bilinForm4 (g p₀) (stationaryVec4 p₀) X) ^ 2) ≤
          8 * A₁ * ((gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 + (pderiv4 0 ψ x) ^ 2) +
          16 * A₁ * C₀ ^ 2 * ε ^ 9 * S_X := by
        calc A₁ * _ ≤ A₁ * (8 * ((gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 + (pderiv4 0 ψ x) ^ 2) +
              16 * C₀ ^ 2 * ε ^ 9 * S_X) := mul_le_mul_of_nonneg_left hsum_pen (le_of_lt hA₁_pos)
          _ = _ := by ring
      have hC1_le := mul_le_mul_of_nonneg_right (le_of_lt hε_1jet) hSX_nn
      have hlow := neg_abs_le (((μ / ε) * warpedLevel4 f p₀ ε x * quadForm4 (g x) X -
        covHessian4 g (warpedLevel4 f p₀ ε) x X X) -
        (μ * quadForm4 (g p₀) X - covHessian4 g f p₀ X X))
      linarith
    have hdiv :
        (c₁ / (4 * ε)) * S_X ≤
          ((μ / ε) * quadForm4 (g x) X - covHessian4 g (carlemanWeight4 f p₀ ε) x X X) +
          (16 * A₁ / ε) * ((gradPair4 g (carlemanWeight4 f p₀ ε) ψ x) ^ 2 +
            (pderiv4 0 ψ x) ^ 2) := by
      unfold carlemanWeight4 at h1jet_h ⊢
      rw [covHessian4_log_comp4 g hh_cd2 hh_ne X]
      have hsq_nn : 0 ≤ ((warpedLevel4 f p₀ ε x)⁻¹) ^ 2 * (dirDeriv4 (warpedLevel4 f p₀ ε) x X) ^ 2 :=
        by positivity
      have hmul_inv := mul_le_mul_of_nonneg_left h1jet_h (le_of_lt (inv_pos.mpr hh_pos))
      have hinv_lb : (2 * ε)⁻¹ ≤ (warpedLevel4 f p₀ ε x)⁻¹ :=
        (inv_le_inv₀ (by positivity) hh_pos).mpr (hh_bounds_on_Q x hx).2
      have hinv_ub : (warpedLevel4 f p₀ ε x)⁻¹ ≤ 2 / ε := by
        rw [inv_le_iff_one_le_mul₀ hh_pos]
        have := (hh_bounds_on_Q x hx).1; field_simp; linarith
      have hlhs : (c₁ / (4 * ε)) * S_X ≤ (warpedLevel4 f p₀ ε x)⁻¹ * ((c₁ / 2) * S_X) := by
        calc (c₁ / (4 * ε)) * S_X = (2 * ε)⁻¹ * ((c₁ / 2) * S_X) := by field_simp; ring
          _ ≤ (warpedLevel4 f p₀ ε x)⁻¹ * ((c₁ / 2) * S_X) :=
              mul_le_mul_of_nonneg_right hinv_lb (by positivity)
      have hrhs1 : (warpedLevel4 f p₀ ε x)⁻¹ *
          ((μ / ε) * warpedLevel4 f p₀ ε x * quadForm4 (g x) X -
           covHessian4 g (warpedLevel4 f p₀ ε) x X X) =
          (μ / ε) * quadForm4 (g x) X - (warpedLevel4 f p₀ ε x)⁻¹ *
            covHessian4 g (warpedLevel4 f p₀ ε) x X X := by
        have : (warpedLevel4 f p₀ ε x)⁻¹ * warpedLevel4 f p₀ ε x = 1 := inv_mul_cancel₀ hh_ne
        calc (warpedLevel4 f p₀ ε x)⁻¹ *
            ((μ / ε) * warpedLevel4 f p₀ ε x * quadForm4 (g x) X -
             covHessian4 g (warpedLevel4 f p₀ ε) x X X)
            = ((warpedLevel4 f p₀ ε x)⁻¹ * warpedLevel4 f p₀ ε x) * ((μ / ε) * quadForm4 (g x) X) -
              (warpedLevel4 f p₀ ε x)⁻¹ * covHessian4 g (warpedLevel4 f p₀ ε) x X X := by ring
          _ = _ := by rw [this, one_mul]
      have hrhs2 : (warpedLevel4 f p₀ ε x)⁻¹ *
          (8 * A₁ * ((gradPair4 g (fun y => Real.log (warpedLevel4 f p₀ ε y)) ψ x) ^ 2 +
            (pderiv4 0 ψ x) ^ 2)) ≤
          (16 * A₁ / ε) * ((gradPair4 g (fun y => Real.log (warpedLevel4 f p₀ ε y)) ψ x) ^ 2 +
            (pderiv4 0 ψ x) ^ 2) := by
        have hnn : 0 ≤ 8 * A₁ * ((gradPair4 g (fun y => Real.log (warpedLevel4 f p₀ ε y)) ψ x) ^ 2 +
            (pderiv4 0 ψ x) ^ 2) := by positivity
        calc (warpedLevel4 f p₀ ε x)⁻¹ * _ ≤ (2 / ε) * _ := mul_le_mul_of_nonneg_right hinv_ub hnn
          _ = (16 * A₁ / ε) * _ := by ring
      linarith
    have hpψ_le : (∑ β : Fin 4, (pderiv4 β ψ x) ^ 2) ≤ 16 * C₀ ^ 2 * S_X := by
      have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hdet_ne x hx_U)
      have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hdet
      have hmul_entry : ∀ β γ : Fin 4,
          (∑ α : Fin 4, g x β α * (g x)⁻¹ α γ) = if β = γ then 1 else 0 := fun β γ => by
        have h := congr_fun (congr_fun hmul β) γ
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      have hrow : ∀ β : Fin 4, pderiv4 β ψ x = ∑ α : Fin 4, g x β α * X α := fun β => by
        have hexp : (∑ α : Fin 4, g x β α * X α) =
            ∑ γ : Fin 4, (∑ α : Fin 4, g x β α * (g x)⁻¹ α γ) * pderiv4 γ ψ x := by
          dsimp [X]; unfold gradVec4; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by ring
        rw [hexp]; simp_rw [hmul_entry]; simp
      have ht : ∀ β : Fin 4, (pderiv4 β ψ x) ^ 2 ≤ 4 * C₀ ^ 2 * S_X := fun β => by
        rw [hrow β]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α => g x β α) X
        have hg2 : ∀ α : Fin 4, (g x β α) ^ 2 ≤ C₀ ^ 2 := fun α => by
          have := pow_le_pow_left₀ (abs_nonneg _) (hjx.2.2.2.2.2.1 β α).1 2
          simpa [sq_abs] using this
        calc _ ≤ (∑ _α : Fin 4, C₀ ^ 2) * S_X :=
              hcs.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => hg2 α) hSX_nn)
          _ = 4 * C₀ ^ 2 * S_X := by simp
      calc (∑ β : Fin 4, _) ≤ ∑ _β : Fin 4, (4 * C₀ ^ 2 * S_X) :=
            Finset.sum_le_sum fun β _ => ht β
        _ = 16 * C₀ ^ 2 * S_X := by simp; ring
    have hc_le : (c₁ / (64 * C₀ ^ 2 * ε)) * (∑ β : Fin 4, (pderiv4 β ψ x) ^ 2) ≤
        (c₁ / (4 * ε)) * S_X := by
      calc (c₁ / (64 * C₀ ^ 2 * ε)) * (∑ β : Fin 4, (pderiv4 β ψ x) ^ 2)
          ≤ (c₁ / (64 * C₀ ^ 2 * ε)) * (16 * C₀ ^ 2 * S_X) :=
            mul_le_mul_of_nonneg_left hpψ_le (by positivity)
        _ = (c₁ / (4 * ε)) * S_X := by
            have hC₀_ne : C₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hC₀1)
            field_simp; ring
    have : 0 ≤ (c₁ / (4 * ε)) * S_X := by positivity
    linarith
  · -- Transport positivity `c_L ≤ L(f_ε)(x)`
    intro x hx
    have hx_U : x ∈ U_loc := hopen_R₀ (hQ_sub_openR₀ hx)
    have hh_pos : 0 < warpedLevel4 f p₀ ε x :=
      lt_of_lt_of_le (half_pos hε_pos) (hh_bounds_on_Q x hx).1
    have hh_ne : warpedLevel4 f p₀ ε x ≠ 0 := ne_of_gt hh_pos
    have hh_cd2 : ContDiffAt ℝ 2 (warpedLevel4 f p₀ ε) x :=
      ((contDiffOn_warpedLevel4 hf_cd p₀ ε).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
    have hh_d1 : DifferentiableAt ℝ (warpedLevel4 f p₀ ε) x :=
      (hh_cd2.of_le one_le_two).differentiableAt one_ne_zero
    unfold carlemanWeight4
    rw [dirDeriv4_log_comp4 hh_d1 hh_ne (L x)]
    have hLh : dirDeriv4 f p₀ (L p₀) / 2 ≤ dirDeriv4 (warpedLevel4 f p₀ ε) x (L x) := by
      have hd := ((hjet hε_pos hε_lt1 hε_R₀ x hx).2.2.2.2.1).trans (le_of_lt hε_L)
      rw [abs_le] at hd; linarith
    have hinv_lb : (2 * ε)⁻¹ ≤ (warpedLevel4 f p₀ ε x)⁻¹ :=
      (inv_le_inv₀ (by positivity) hh_pos).mpr (hh_bounds_on_Q x hx).2
    calc dirDeriv4 f p₀ (L p₀) / (4 * ε) = (2 * ε)⁻¹ * (dirDeriv4 f p₀ (L p₀) / 2) := by
          field_simp; ring
      _ ≤ (warpedLevel4 f p₀ ε x)⁻¹ * dirDeriv4 (warpedLevel4 f p₀ ε) x (L x) :=
          mul_le_mul hinv_lb hLh (by positivity) (by positivity)

/-! ### 6. Integrated wave–transport Carleman uniqueness and local Killing extension -/

private lemma contDiffOn_sqrt_neg_det4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (-(g x).det)) U := by
  intro x hx
  have hdet : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (g z).det) x :=
    contDiffAt_matrix_det4 fun a b => (hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)
  have hpos : 0 < -(g x).det := neg_pos.mpr (hg.lorentzian x hx).det_neg
  exact (hdet.neg.sqrt (ne_of_gt hpos)).contDiffWithinAt

lemma KillingTransport.dirDeriv4_mul4 {η H : Vec4 → ℝ} {x : Vec4}
    (hη : DifferentiableAt ℝ η x) (hH : DifferentiableAt ℝ H x) (V : Vec4) :
    dirDeriv4 (fun y => η y * H y) x V = η x * dirDeriv4 H x V + dirDeriv4 η x V * H x := by
  unfold dirDeriv4
  simp_rw [pderiv4_mul hη hH]
  simp only [Fin.sum_univ_four]; ring

lemma KillingTransport.waveOp4_mul4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {η G : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hη : ContDiffAt ℝ 2 η x) (hG : ContDiffAt ℝ 2 G x) :
    waveOp4 g (fun y => η y * G y) x =
      η x * waveOp4 g G x + (2 * gradPair4 g η G x + waveOp4 g η x * G x) := by
  have hev1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => η y * G y) =ᶠ[𝓝 x]
        fun y => pderiv4 ν η y * G y + η y * pderiv4 ν G y := by
    intro ν
    filter_upwards [hη.eventually (by simp), hG.eventually (by simp)] with y hyη hyG
    exact pderiv4_mul ((hyη.of_le one_le_two).differentiableAt one_ne_zero)
      ((hyG.of_le one_le_two).differentiableAt one_ne_zero) ν
  have hp1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => η y * G y) x = pderiv4 ν η x * G x + η x * pderiv4 ν G x :=
    fun ν => (hev1 ν).self_of_nhds
  have hp2 : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun y => η y * G y)) x =
        pderiv4 μ (pderiv4 ν η) x * G x + pderiv4 ν η x * pderiv4 μ G x +
        pderiv4 μ η x * pderiv4 ν G x + η x * pderiv4 μ (pderiv4 ν G) x := by
    intro μ ν
    rw [pderiv4_eq_of_eventuallyEq (hev1 ν) μ]
    have hdη : DifferentiableAt ℝ η x := (hη.of_le one_le_two).differentiableAt one_ne_zero
    have hdG : DifferentiableAt ℝ G x := (hG.of_le one_le_two).differentiableAt one_ne_zero
    have hdpη : DifferentiableAt ℝ (pderiv4 ν η) x :=
      (contDiffAt_pderiv4 (n := 1) ν hη (by norm_num)).differentiableAt one_ne_zero
    have hdpG : DifferentiableAt ℝ (pderiv4 ν G) x :=
      (contDiffAt_pderiv4 (n := 1) ν hG (by norm_num)).differentiableAt one_ne_zero
    rw [pderiv4_add (hdpη.fun_mul hdG) (hdη.fun_mul hdpG) μ,
        pderiv4_mul hdpη hdG μ, pderiv4_mul hdη hdpG μ]
    ring
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hpair_swap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * (pderiv4 ν η x * pderiv4 μ G x)) =
        gradPair4 g η G x := by
    unfold gradPair4; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [his ν μ]; ring
  unfold waveOp4
  simp_rw [hp2, hp1]
  have hterm : ∀ μ ν : Fin 4,
      (g x)⁻¹ μ ν *
        (pderiv4 μ (pderiv4 ν η) x * G x + pderiv4 ν η x * pderiv4 μ G x +
         pderiv4 μ η x * pderiv4 ν G x + η x * pderiv4 μ (pderiv4 ν G) x -
         ∑ σ : Fin 4, christoffel4 g x σ μ ν * (pderiv4 σ η x * G x + η x * pderiv4 σ G x)) =
      (η x * ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν G) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ G x)) +
       (g x)⁻¹ μ ν * (pderiv4 ν η x * pderiv4 μ G x)) +
      ((g x)⁻¹ μ ν * pderiv4 μ η x * pderiv4 ν G x +
       ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν η) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ η x)) * G x) := by
    intro μ ν
    simp_rw [show ∀ σ : Fin 4,
        christoffel4 g x σ μ ν * (pderiv4 σ η x * G x + η x * pderiv4 σ G x) =
        G x * (christoffel4 g x σ μ ν * pderiv4 σ η x) +
        η x * (christoffel4 g x σ μ ν * pderiv4 σ G x) from fun _ => by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hpair_swap]; unfold gradPair4; ring

/-- Smooth radial bump cutoff `η_ε(x) = bump (|x - p₀|² / ε^{20})` equal to `1` on
`{|x - p₀|² ≤ ½ ε^{20}}` (with vanishing derivatives on `{|x - p₀|² < ½ ε^{20}}`) and
vanishing in a neighborhood of every face of `closedCube4 p₀ (2 * ε^{10})`. -/
lemma KillingTransport.exists_cube_radial_cutoff4 (p₀ : Vec4) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Vec4 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ x : Vec4, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 →
        (∀ α : Fin 4, pderiv4 α η x = 0) ∧
        (∀ α β : Fin 4, pderiv4 α (pderiv4 β η) x = 0)) ∧
      (∀ (i : Fin 4) (y : Fin 3 → ℝ),
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i + 2 * ε ^ 10) y), η z = 0) ∧
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i - 2 * ε ^ 10) y), η z = 0)) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let η : Vec4 → ℝ := fun x => bump (euclidDistSq4 p₀ x / ε ^ 20)
  have hε20_pos : 0 < ε ^ 20 := by positivity
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (bump.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_euclidDistSq4 p₀).div_const (ε ^ 20))
  have hη_one : ∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1 := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (euclidDistSq4_nonneg p₀ x) (le_of_lt hε20_pos))]
    change euclidDistSq4 p₀ x / ε ^ 20 ≤ 1 / 2
    rwa [div_le_iff₀ hε20_pos]
  have hη_zero_ge : ∀ z : Vec4, (3 / 4 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ z → η z = 0 := by
    intro z hz
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (euclidDistSq4_nonneg p₀ z) (le_of_lt hε20_pos))]
    change (3 / 4 : ℝ) ≤ euclidDistSq4 p₀ z / ε ^ 20
    rwa [le_div_iff₀ hε20_pos]
  refine ⟨η, hη_cd, fun x => ⟨bump.nonneg, bump.le_one⟩, hη_one, ?_, ?_⟩
  · intro x hx
    have hopen_in : IsOpen {z : Vec4 | euclidDistSq4 p₀ z < (1 / 2 : ℝ) * ε ^ 20} :=
      isOpen_lt (contDiff_euclidDistSq4 p₀).continuous continuous_const
    have hev1 : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen_in.mem_nhds hx] with z hz
      exact hη_one z (le_of_lt hz)
    have hp1_zero : ∀ β : Fin 4, ∀ᶠ z in 𝓝 x, pderiv4 β η z = 0 := by
      intro β
      filter_upwards [hopen_in.mem_nhds hx] with z hz
      have hev_z : η =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [hopen_in.mem_nhds hz] with w hw
        exact hη_one w (le_of_lt hw)
      rw [pderiv4_eq_of_eventuallyEq hev_z β, pderiv4_const]
    refine ⟨fun α => (hp1_zero α).self_of_nhds, fun α β => ?_⟩
    have hev_p : pderiv4 β η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hp1_zero β
    rw [pderiv4_eq_of_eventuallyEq hev_p α, pderiv4_const]
  · intro i y
    have hface_ev : ∀ z₀ : Vec4, |z₀ i - p₀ i| = 2 * ε ^ 10 → ∀ᶠ z in 𝓝 z₀, η z = 0 := by
      intro z₀ hz₀
      have hopen_out : IsOpen {z : Vec4 | ε ^ 10 < |z i - p₀ i|} :=
        isOpen_lt continuous_const (((continuous_apply i).sub continuous_const).abs)
      have hz₀_mem : z₀ ∈ {z : Vec4 | ε ^ 10 < |z i - p₀ i|} := by
        change ε ^ 10 < |z₀ i - p₀ i|
        rw [hz₀]; have : 0 < ε ^ 10 := by positivity
        linarith
      filter_upwards [hopen_out.mem_nhds hz₀_mem] with z hz
      apply hη_zero_ge
      have hi_le : (z i - p₀ i) ^ 2 ≤ euclidDistSq4 p₀ z := by
        unfold euclidDistSq4
        exact Finset.single_le_sum (fun μ _ => sq_nonneg (z μ - p₀ μ)) (Finset.mem_univ i)
      have hsq_gt : ε ^ 20 ≤ (z i - p₀ i) ^ 2 := by
        have hlt : ε ^ 10 ≤ |z i - p₀ i| := le_of_lt hz
        have := pow_le_pow_left₀ (by positivity) hlt 2
        have h20 : (ε ^ 10) ^ 2 = ε ^ 20 := by ring
        rw [sq_abs, h20] at this; exact this
      linarith
    refine ⟨hface_ev _ ?_, hface_ev _ ?_⟩
    · simp [Fin.insertNth_apply_same, abs_of_pos (by positivity : 0 < 2 * ε ^ 10)]
    · have : (p₀ i - 2 * ε ^ 10) - p₀ i = -(2 * ε ^ 10) := by ring
      simp [Fin.insertNth_apply_same, this, abs_of_pos (by positivity : 0 < 2 * ε ^ 10)]

lemma KillingTransport.sq_sum_abs_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ k : ι, |a k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (a k) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun k => |a k|)
  simpa [sq_abs] using h

lemma KillingTransport.covDivVec4_const_mul {g : Sym2Field4} (c : ℝ) {X : VecField4} {x : Vec4}
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x) :
    covDivVec4 g (fun y α => c * X y α) x = c * covDivVec4 g X x := by
  have h := covDivVec4_smul (g := g) (φ := fun _ => c) (differentiableAt_const c) hX
  have hd0 : dirDeriv4 (fun _ : Vec4 => c) x (X x) = 0 := by
    unfold dirDeriv4; simp [pderiv4_const]
  rw [hd0, zero_add] at h
  exact h

lemma KillingTransport.covDivVec4_finset_sum {ι : Type*} (s : Finset ι) {g : Sym2Field4}
    {X : ι → VecField4} {x : Vec4}
    (hX : ∀ k ∈ s, ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X k y α) x) :
    covDivVec4 g (fun y α => ∑ k ∈ s, X k y α) x = ∑ k ∈ s, covDivVec4 g (X k) x := by
  unfold covDivVec4 covDerivVecSlot4
  have hp : ∀ α : Fin 4,
      pderiv4 α (fun y => ∑ k ∈ s, X k y α) x =
        ∑ k ∈ s, pderiv4 α (fun y => X k y α) x :=
    fun α => pderiv4_sum s (fun k hk => hX k hk α) α
  simp_rw [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma KillingTransport.pderiv4_exp_neg_mul4 {f_ε u : Vec4 → ℝ} (lam : ℝ) {x : Vec4}
    (hf : DifferentiableAt ℝ f_ε x) (hu : DifferentiableAt ℝ u x) (μ : Fin 4) :
    pderiv4 μ (fun y => Real.exp (-lam * f_ε y) * u y) x =
      -lam * pderiv4 μ f_ε x * (Real.exp (-lam * f_ε x) * u x) +
      Real.exp (-lam * f_ε x) * pderiv4 μ u x := by
  have hde : DifferentiableAt ℝ (fun z => Real.exp (-lam * f_ε z)) x :=
    (hf.const_mul (-lam)).exp
  have hp_exp : pderiv4 μ (fun z => Real.exp (-lam * f_ε z)) x =
      Real.exp (-lam * f_ε x) * (-lam * pderiv4 μ f_ε x) := by
    unfold pderiv4
    have h1 : HasFDerivAt (fun z => Real.exp (-lam * f_ε z))
        (Real.exp (-lam * f_ε x) • ((-lam) • fderiv ℝ f_ε x)) x :=
      (hf.hasFDerivAt.const_smul (-lam)).exp
    rw [h1.fderiv]; simp [smul_eq_mul]
  rw [pderiv4_mul hde hu μ, hp_exp]; ring

lemma KillingTransport.sq_add4_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
      (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
  linarith [show 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
    (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
    (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 by ring]

lemma KillingTransport.sq_add2_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  linarith [show 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 by ring]

lemma KillingTransport.sq_sub2_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  linarith [show 2 * a ^ 2 + 2 * b ^ 2 - (a - b) ^ 2 = (a + b) ^ 2 by ring]

lemma KillingTransport.two_sub_two_sq_ge (a b : ℝ) :
    2 * a ^ 2 - 4 * b ^ 2 ≤ (2 * a - 2 * b) ^ 2 := by
  have h1 : 0 ≤ (a - 2 * b) ^ 2 := sq_nonneg _
  linarith [show (2 * a - 2 * b) ^ 2 - (2 * a ^ 2 - 4 * b ^ 2) = 2 * (a - 2 * b) ^ 2 by ring]

lemma KillingTransport.snd_eq_zero_of_mul_sum_sq_eq_zero {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {v : ℝ} (hv : 0 < v) {a : ιW → ℝ} {b : ιT → ℝ}
    (h : v * ((∑ i : ιW, (a i) ^ 2) + (∑ m : ιT, (b m) ^ 2)) = 0) (j : ιT) :
    b j = 0 := by
  rcases mul_eq_zero.mp h with hv0 | hsum0
  · linarith
  · have h1 : 0 ≤ ∑ i : ιW, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (b j) ^ 2 ≤ ∑ m : ιT, (b m) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : (b j) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _))

/-- Single-component pointwise wave Carleman inequality at `x ∈ U_ε`. -/
private lemma pointwise_wave_carleman_step_at4
    {g : Sym2Field4} {U_ε : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U_ε)
    {μ₁ c_grad A_T M₀ lam : ℝ} {f_ε w η G_i : Vec4 → ℝ} {x : Vec4}
    (hx_U : x ∈ U_ε) (hA_T : 0 < A_T) (hlam_pos : 0 < lam) (h2AT_le : 2 * A_T ≤ lam)
    (hw_def : ∀ y, w y = μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y)
    (hf_cd2 : ContDiffAt ℝ 2 f_ε x)
    (hw_cd2 : ContDiffAt ℝ 2 w x)
    (hη_d1 : DifferentiableAt ℝ η x)
    (hdG : DifferentiableAt ℝ G_i x)
    (hG_p0 : pderiv4 0 G_i x = 0)
    (hw_b : |w x| ≤ M₀)
    (hboxw_b : |waveOp4 g w x| ≤ M₀)
    (h0j : 2 ≤ -μ₁ * gradNormSq4 g f_ε x -
        covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x) ∧
      8 * A_T * (pderiv4 0 f_ε x) ^ 2 ≤ 1)
    (h1j : c_grad * (∑ β : Fin 4,
        (pderiv4 β (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) ^ 2) ≤
      4 * (μ₁ * quadForm4 (g x)
            (gradVec4 g (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) -
           covHessian4 g f_ε x
            (gradVec4 g (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x)
            (gradVec4 g (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x)) +
      4 * A_T * ((gradPair4 g f_ε (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) ^ 2 +
                 (pderiv4 0 (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) ^ 2))
    (hψ_cd2 : ContDiffAt ℝ 2 (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x)
    (hJw_d1 : ∀ α : Fin 4, DifferentiableAt ℝ
      (fun y => carlemanWaveVec4 g f_ε w lam
        (fun z => Real.exp (-lam * f_ε z) * (η z * G_i z)) y α) x) :
    let u_i : Vec4 → ℝ := fun y => η y * G_i y
    let ψ_i : Vec4 → ℝ := fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)
    c_grad * (∑ β : Fin 4, (pderiv4 β ψ_i x) ^ 2) +
      (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * (ψ_i x) ^ 2 ≤
    -covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam ψ_i y α) x +
    (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g u_i x) ^ 2 +
    8 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 := by
  intro u_i ψ_i
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  have hf_d1 : DifferentiableAt ℝ f_ε x := (hf_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hu_eq : (fun y => Real.exp (lam * f_ε y) * ψ_i y) = u_i := by
    ext y; dsimp [ψ_i, u_i]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hconj := exp_conj_waveOp4 hg lam hx_U hf_cd2 hψ_cd2
  rw [hu_eq] at hconj
  let A_i : ℝ := waveOp4 g ψ_i x + lam ^ 2 * gradNormSq4 g f_ε x * ψ_i x
  let B_i : ℝ := 2 * gradPair4 g f_ε ψ_i x - 2 * w x * ψ_i x
  have hAB_eq : Real.exp (-lam * f_ε x) * waveOp4 g u_i x - 2 * lam * μ₁ * ψ_i x =
      A_i + lam * B_i := by
    have hw_x : waveOp4 g f_ε x = 2 * μ₁ - 2 * w x := by rw [hw_def x]; ring
    dsimp [A_i, B_i]; rw [hconj, hw_x]; ring
  have hsq_lb : 2 * (A_i * B_i) + lam * B_i ^ 2 ≤
      (1 / lam) * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x - 2 * lam * μ₁ * ψ_i x) ^ 2 := by
    rw [hAB_eq]
    have hAi_nn : 0 ≤ A_i ^ 2 / lam := div_nonneg (sq_nonneg A_i) hlam_nn
    have hid : (1 / lam) * (A_i + lam * B_i) ^ 2 = A_i ^ 2 / lam + 2 * (A_i * B_i) + lam * B_i ^ 2 := by
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp; ring
    linarith
  have hsq_ub :
      (1 / lam) * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x - 2 * lam * μ₁ * ψ_i x) ^ 2 ≤
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g u_i x) ^ 2 +
      8 * μ₁ ^ 2 * lam * (ψ_i x) ^ 2 := by
    have h1 := sq_sub2_le (Real.exp (-lam * f_ε x) * waveOp4 g u_i x) (2 * lam * μ₁ * ψ_i x)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / lam)
    have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrhs : (1 / lam) * (2 * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x) ^ 2 +
          2 * (2 * lam * μ₁ * ψ_i x) ^ 2) =
        (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g u_i x) ^ 2 +
        8 * μ₁ ^ 2 * lam * (ψ_i x) ^ 2 := by
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      calc (1 / lam) * (2 * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x) ^ 2 +
            2 * (2 * lam * μ₁ * ψ_i x) ^ 2)
          = (2 / lam) * (Real.exp (-lam * f_ε x)) ^ 2 * (waveOp4 g u_i x) ^ 2 +
            8 * μ₁ ^ 2 * lam * (ψ_i x) ^ 2 := by field_simp; ring
        _ = _ := by rw [hexp2]
    linarith
  have hcarl := waveOp4_carleman_covDiv_identity hg μ₁ lam (fun y _ => hw_def y) hx_U hf_cd2 hw_cd2 hψ_cd2
  change A_i * B_i = _ at hcarl
  have hdiv2 : covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam ψ_i y α) x =
      2 * covDivVec4 g (carlemanWaveVec4 g f_ε w lam ψ_i) x :=
    covDivVec4_const_mul 2 hJw_d1
  have hB_lb : 2 * lam * (gradPair4 g f_ε ψ_i x) ^ 2 - 4 * M₀ ^ 2 * lam * (ψ_i x) ^ 2 ≤
      lam * B_i ^ 2 := by
    have h1 := two_sub_two_sq_ge (gradPair4 g f_ε ψ_i x) (w x * ψ_i x)
    have hmul := mul_le_mul_of_nonneg_left h1 hlam_nn
    have hw2 : (w x) ^ 2 ≤ M₀ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hw_b 2; simpa [sq_abs] using this
    have hw_term : 4 * lam * (w x * ψ_i x) ^ 2 ≤ 4 * M₀ ^ 2 * lam * (ψ_i x) ^ 2 := by
      calc 4 * lam * (w x * ψ_i x) ^ 2 = (4 * lam * (ψ_i x) ^ 2) * (w x) ^ 2 := by ring
        _ ≤ (4 * lam * (ψ_i x) ^ 2) * M₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hw2 (by positivity)
        _ = 4 * M₀ ^ 2 * lam * (ψ_i x) ^ 2 := by ring
    dsimp [B_i]; linarith
  have h2lam_ge : 4 * A_T * (gradPair4 g f_ε ψ_i x) ^ 2 ≤
      2 * lam * (gradPair4 g f_ε ψ_i x) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hp0_ψ : 4 * A_T * (pderiv4 0 ψ_i x) ^ 2 ≤
      lam ^ 2 * (ψ_i x) ^ 2 +
      8 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 := by
    have hdu : DifferentiableAt ℝ u_i x := hη_d1.mul hdG
    have hpu0 : pderiv4 0 u_i x = pderiv4 0 η x * G_i x := by
      dsimp [u_i]; rw [pderiv4_mul hη_d1 hdG 0, hG_p0, mul_zero, add_zero]
    have hpψ0 : pderiv4 0 ψ_i x =
        -lam * pderiv4 0 f_ε x * ψ_i x +
        Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x) := by
      have h := pderiv4_exp_neg_mul4 lam hf_d1 hdu 0
      rw [hpu0] at h; exact h
    rw [hpψ0]
    have h2 := sq_add2_le (-lam * pderiv4 0 f_ε x * ψ_i x)
      (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x))
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (by positivity : 0 < 4 * A_T))
    have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have ht1 : 4 * A_T * (2 * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2) ≤
        lam ^ 2 * (ψ_i x) ^ 2 := by
      calc 4 * A_T * (2 * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2)
          = (8 * A_T * (pderiv4 0 f_ε x) ^ 2) * (lam ^ 2 * (ψ_i x) ^ 2) := by ring
        _ ≤ 1 * (lam ^ 2 * (ψ_i x) ^ 2) :=
            mul_le_mul_of_nonneg_right h0j.2 (by positivity)
        _ = lam ^ 2 * (ψ_i x) ^ 2 := one_mul _
    have ht2 : 4 * A_T * (2 * (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x)) ^ 2) =
        8 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 := by
      calc 4 * A_T * (2 * (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x)) ^ 2)
          = 8 * A_T * (Real.exp (-lam * f_ε x)) ^ 2 * (pderiv4 0 η x * G_i x) ^ 2 := by ring
        _ = _ := by rw [hexp2]
    have hsplit2 : 4 * A_T * (2 * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2 +
          2 * (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x)) ^ 2) =
        4 * A_T * (2 * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2) +
        4 * A_T * (2 * (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x)) ^ 2) := by ring
    rw [hsplit2, ht2] at hmul
    linarith
  have h0j_ψ : 8 * lam ^ 2 * (ψ_i x) ^ 2 - 2 * M₀ * (ψ_i x) ^ 2 ≤
      2 * ((ψ_i x) ^ 2 *
        (2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
          covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) -
         waveOp4 g w x)) := by
    have h1 : 4 * lam ^ 2 ≤ 2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
        covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) := by
      calc 4 * lam ^ 2 = (2 * lam ^ 2) * 2 := by ring
        _ ≤ (2 * lam ^ 2) * _ := mul_le_mul_of_nonneg_left h0j.1 (by positivity)
    have h2 : waveOp4 g w x ≤ M₀ := (le_abs_self _).trans hboxw_b
    have h3 : 4 * lam ^ 2 - M₀ ≤
        2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
          covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) - waveOp4 g w x := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (ψ_i x) ^ 2)
    linarith
  change A_i * B_i =
    covDivVec4 g (carlemanWaveVec4 g f_ε w lam ψ_i) x +
      2 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ_i x) -
           covHessian4 g f_ε x (gradVec4 g ψ_i x) (gradVec4 g ψ_i x)) +
      (ψ_i x) ^ 2 *
        (2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
          covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) -
         waveOp4 g w x) at hcarl
  change c_grad * (∑ β : Fin 4, (pderiv4 β ψ_i x) ^ 2) ≤
    4 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ_i x) -
         covHessian4 g f_ε x (gradVec4 g ψ_i x) (gradVec4 g ψ_i x)) +
    4 * A_T * ((gradPair4 g f_ε ψ_i x) ^ 2 + (pderiv4 0 ψ_i x) ^ 2) at h1j
  linarith

/-- Single-component pointwise transport Carleman inequality at `x`. -/
lemma KillingTransport.pointwise_transport_carleman_step_at4
    {g : Sym2Field4} {c_L M₀ lam : ℝ} {f_ε η H_j : Vec4 → ℝ} {L : VecField4} {x : Vec4}
    (hc_L : 0 < c_L) (hlam_pos : 0 < lam)
    (hL_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x)
    (hf_d1 : DifferentiableAt ℝ f_ε x)
    (hφ_d1 : DifferentiableAt ℝ (fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)) x)
    (hdivL_b : |covDivVec4 g L x| ≤ M₀)
    (htransPos : c_L ≤ dirDeriv4 f_ε x (L x)) :
    let v_j : Vec4 → ℝ := fun y => η y * H_j y
    let φ_j : Vec4 → ℝ := fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)
    (c_L * lam - M₀) * (φ_j x) ^ 2 ≤
      -covDivVec4 g (fun y α => (φ_j y) ^ 2 * L y α) x +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
  intro v_j φ_j
  have hv_eq : (fun y => Real.exp (lam * f_ε y) * φ_j y) = v_j := by
    ext y; dsimp [φ_j, v_j]; rw [← mul_assoc, ← Real.exp_add]; simp
  have htc := transport_carleman_covDiv_identity (g := g) lam hL_d1 hf_d1 hφ_d1
  rw [hv_eq] at htc
  have hcs : 2 * φ_j x * (Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ≤
      lam * c_L * (φ_j x) ^ 2 +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
    have hpos_lc : 0 < lam * c_L := mul_pos hlam_pos hc_L
    have hsq : 0 ≤ ((lam * c_L) * φ_j x -
        Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ^ 2 / (lam * c_L) :=
      div_nonneg (sq_nonneg _) (le_of_lt hpos_lc)
    have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hid : ((lam * c_L) * φ_j x -
          Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ^ 2 / (lam * c_L) =
        lam * c_L * (φ_j x) ^ 2 +
        (1 / (lam * c_L)) * (Real.exp (-lam * f_ε x)) ^ 2 * (dirDeriv4 v_j x (L x)) ^ 2 -
        2 * φ_j x * (Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) := by
      have hne : lam * c_L ≠ 0 := ne_of_gt hpos_lc
      field_simp; ring
    rw [hid, hexp2] at hsq; linarith
  have hLf_lb : 2 * lam * c_L * (φ_j x) ^ 2 ≤
      2 * lam * dirDeriv4 f_ε x (L x) * (φ_j x) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htransPos (by positivity)) (sq_nonneg _)
  have hdiv_ub : -M₀ * (φ_j x) ^ 2 ≤ -covDivVec4 g L x * (φ_j x) ^ 2 := by
    have : -M₀ ≤ -covDivVec4 g L x := by linarith [(le_abs_self _).trans hdivL_b]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  linarith

/-- Pure real-scalar large-`lam` absorption step combining the summed wave and transport Carleman
inequalities into `S_ψ + S_φ ≤ -DivTot + C_ann_raw * exp_rout`. -/
private lemma carleman_coupling_absorb_algebra4
    {c_grad A_T c_L C_sys M₀ μ₁ N_card lam : ℝ}
    {S_ψ S_φ S_dψ JetSq R_cut_x BoxSum LSum P0Sum DivW DivT DivTot exp_f exp_rout : ℝ}
    (hc_grad : 0 < c_grad) (hA_T : 0 < A_T) (hc_L : 0 < c_L)
    (hM₀1 : 1 ≤ M₀) (hN_pos : 0 < N_card)
    (hexp_f_pos : 0 < exp_f) (hRcut_nn : 0 ≤ R_cut_x)
    (hSψ_nn : 0 ≤ S_ψ) (hSφ_nn : 0 ≤ S_φ) (hSdψ_nn : 0 ≤ S_dψ)
    (hlam :
      let K_cpl : ℝ := (2 + 1 / c_L) * (8 * (C_sys ^ 2 + 1) * N_card ^ 2)
      1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) ≤ lam)
    (hjet_sq : exp_f * JetSq ≤
      4 * N_card * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x))
    (hbox_u : BoxSum ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x)
    (hLv : LSum ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x)
    (hp0_η : P0Sum ≤ R_cut_x)
    (hRcut_exp : exp_f * R_cut_x ≤ M₀ * exp_rout)
    (hwave : c_grad * S_dψ + (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ ≤
      -DivW + (2 / lam) * exp_f * BoxSum + 8 * A_T * exp_f * P0Sum)
    (htrans : (c_L * lam - M₀) * S_φ ≤ -DivT + (1 / (lam * c_L)) * exp_f * LSum)
    (hdiv_add : DivW + DivT = DivTot) :
    let K_cpl : ℝ := (2 + 1 / c_L) * (8 * (C_sys ^ 2 + 1) * N_card ^ 2)
    let C_ann_raw : ℝ := (8 * A_T + K_cpl + 4 + 2 / c_L) * M₀
    S_ψ + S_φ ≤ -DivTot + C_ann_raw * exp_rout := by
  intro K_cpl C_ann_raw
  have hlam' :
      1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) ≤ lam := hlam
  have hK_nn : 0 ≤ K_cpl := by dsimp [K_cpl]; positivity
  have hlam_ge1 : 1 ≤ lam := by
    have : 0 ≤ 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) := by positivity
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  have hinv_lam_le1 : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam_ge1 hlam_nn
  have hexp_f_nn : 0 ≤ exp_f := le_of_lt hexp_f_pos
  have hrhs_cpl :
      (2 / lam) * exp_f * BoxSum + (1 / (lam * c_L)) * exp_f * LSum + 8 * A_T * exp_f * P0Sum ≤
      (K_cpl / lam) * S_ψ + (K_cpl / lam) * S_φ + (2 * K_cpl / lam) * S_dψ +
      (8 * K_cpl * M₀ ^ 2 * lam) * S_ψ + C_ann_raw * exp_rout := by
    have hpre : (2 / lam + 1 / (lam * c_L)) = (2 + 1 / c_L) * (1 / lam) := by
      have hcL_ne : c_L ≠ 0 := ne_of_gt hc_L
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp
    have h1 :
        (2 / lam) * exp_f * BoxSum + (1 / (lam * c_L)) * exp_f * LSum ≤
        ((2 + 1 / c_L) * (1 / lam)) * exp_f *
          (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) := by
      have ha := mul_le_mul_of_nonneg_left hbox_u
        (mul_nonneg (by positivity : 0 ≤ 2 / lam) hexp_f_nn)
      have hb := mul_le_mul_of_nonneg_left hLv
        (mul_nonneg (by positivity : 0 ≤ 1 / (lam * c_L)) hexp_f_nn)
      calc (2 / lam) * exp_f * BoxSum + (1 / (lam * c_L)) * exp_f * LSum
          ≤ (2 / lam + 1 / (lam * c_L)) * exp_f *
              (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) := by linarith
        _ = _ := by rw [hpre]
    have h2 :
        ((2 + 1 / c_L) * (1 / lam)) * exp_f *
          (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) ≤
        (K_cpl / lam) * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) +
        (4 + 2 / c_L) * (exp_f * R_cut_x) := by
      have hjet_mul :
          ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (exp_f * JetSq) ≤
          (K_cpl / lam) *
            (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) := by
        have hK_id : ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (4 * N_card) =
            K_cpl / lam := by dsimp [K_cpl]; ring
        have hm := mul_le_mul_of_nonneg_left hjet_sq
          (by positivity : 0 ≤ ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)))
        calc ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (exp_f * JetSq)
            ≤ ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) *
              (4 * N_card *
                (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x)) := hm
          _ = (((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (4 * N_card)) *
              (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) := by ring
          _ = _ := by rw [hK_id]
      have hrcut_mul :
          ((2 + 1 / c_L) * (1 / lam)) * 2 * (exp_f * R_cut_x) ≤
            (4 + 2 / c_L) * (exp_f * R_cut_x) := by
        have h42_nn : 0 ≤ 4 + 2 / c_L := by positivity
        have hle : ((2 + 1 / c_L) * (1 / lam)) * 2 ≤ 4 + 2 / c_L := by
          calc ((2 + 1 / c_L) * (1 / lam)) * 2
              = (4 + 2 / c_L) * (1 / lam) := by ring
            _ ≤ (4 + 2 / c_L) * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 h42_nn
            _ = 4 + 2 / c_L := mul_one _
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg hexp_f_nn hRcut_nn)
      have hdistr :
          ((2 + 1 / c_L) * (1 / lam)) * exp_f *
            (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) =
          ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (exp_f * JetSq) +
          ((2 + 1 / c_L) * (1 / lam)) * 2 * (exp_f * R_cut_x) := by ring
      rw [hdistr]; linarith
    have hp0_mul : 8 * A_T * exp_f * P0Sum ≤ 8 * A_T * (exp_f * R_cut_x) := by
      have h8AT_nn : 0 ≤ 8 * A_T * exp_f := mul_nonneg (by positivity : 0 ≤ 8 * A_T) hexp_f_nn
      calc 8 * A_T * exp_f * P0Sum ≤ 8 * A_T * exp_f * R_cut_x :=
            mul_le_mul_of_nonneg_left hp0_η h8AT_nn
        _ = 8 * A_T * (exp_f * R_cut_x) := by ring
    have hK_over_lam : K_cpl / lam ≤ K_cpl := by
      calc K_cpl / lam = K_cpl * (1 / lam) := by ring
        _ ≤ K_cpl * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 hK_nn
        _ = K_cpl := mul_one _
    have hrcut_tot :
        (8 * A_T + K_cpl / lam + (4 + 2 / c_L)) * (exp_f * R_cut_x) ≤ C_ann_raw * exp_rout := by
      have hcoeff : 8 * A_T + K_cpl / lam + (4 + 2 / c_L) ≤ 8 * A_T + K_cpl + 4 + 2 / c_L := by
        linarith
      have htop_nn : 0 ≤ 8 * A_T + K_cpl + 4 + 2 / c_L := by positivity
      calc (8 * A_T + K_cpl / lam + (4 + 2 / c_L)) * (exp_f * R_cut_x)
          ≤ (8 * A_T + K_cpl + 4 + 2 / c_L) * (M₀ * exp_rout) :=
            mul_le_mul hcoeff hRcut_exp (mul_nonneg hexp_f_nn hRcut_nn) htop_nn
        _ = C_ann_raw * exp_rout := by dsimp [C_ann_raw]; ring
    have h8K : (K_cpl / lam) * (8 * M₀ ^ 2 * lam ^ 2 * S_ψ) =
        (8 * K_cpl * M₀ ^ 2 * lam) * S_ψ := by
      calc (K_cpl / lam) * (8 * M₀ ^ 2 * lam ^ 2 * S_ψ)
          = (8 * K_cpl * M₀ ^ 2 * S_ψ) * ((lam * lam) / lam) := by ring
        _ = (8 * K_cpl * M₀ ^ 2 * S_ψ) * lam := by
            rw [mul_div_cancel_right₀ lam (ne_of_gt hlam_pos)]
        _ = (8 * K_cpl * M₀ ^ 2 * lam) * S_ψ := by ring
    have hexpand_K :
        (K_cpl / lam) * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) =
        (K_cpl / lam) * S_ψ + (K_cpl / lam) * S_φ + (2 * K_cpl / lam) * S_dψ +
        (K_cpl / lam) * (8 * M₀ ^ 2 * lam ^ 2 * S_ψ) +
        (K_cpl / lam) * (exp_f * R_cut_x) := by ring
    rw [hexpand_K, h8K] at h2
    linarith
  have hdψ_absorb : (2 * K_cpl / lam) * S_dψ ≤ c_grad * S_dψ := by
    have h1 : (2 * K_cpl + 1) / c_grad ≤ lam := by
      have : 0 ≤ 1 + 2 * A_T + (2 + K_cpl + M₀) / c_L +
          (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) := by positivity
      linarith
    have h2 : 2 * K_cpl ≤ c_grad * lam := by
      have := (div_le_iff₀ hc_grad).mp h1; linarith
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlam_pos).mpr h2) hSdψ_nn
  have hφ_absorb : (1 + K_cpl / lam) * S_φ ≤ (c_L * lam - M₀) * S_φ := by
    have h1 : (2 + K_cpl + M₀) / c_L ≤ lam := by
      have : 0 ≤ 1 + 2 * A_T + (2 * K_cpl + 1) / c_grad +
          (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) := by positivity
      linarith
    have h2 : 2 + K_cpl + M₀ ≤ c_L * lam := by
      have := (div_le_iff₀ hc_L).mp h1; linarith
    have hK_le : K_cpl / lam ≤ K_cpl := by
      calc K_cpl / lam = K_cpl * (1 / lam) := by ring
        _ ≤ K_cpl * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 hK_nn
        _ = K_cpl := mul_one _
    exact mul_le_mul_of_nonneg_right (by linarith) hSφ_nn
  have hψ_absorb :
      (1 + K_cpl / lam + 8 * K_cpl * M₀ ^ 2 * lam) * S_ψ ≤
        (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ := by
    have h1 : 4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2 ≤ lam := by
      have : 0 ≤ 1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L := by positivity
      linarith
    have hmul_lam :
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) * lam ≤ lam ^ 2 := by
      calc _ ≤ lam * lam := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ = lam ^ 2 := (sq lam).symm
    have hK_le : K_cpl / lam ≤ K_cpl * lam := by
      calc K_cpl / lam = K_cpl * (1 / lam) := by ring
        _ ≤ K_cpl * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 hK_nn
        _ = K_cpl * 1 := rfl
        _ ≤ K_cpl * lam := mul_le_mul_of_nonneg_left hlam_ge1 hK_nn
    have h2M_le : 2 * M₀ ≤ 2 * M₀ * lam := by
      have : 0 ≤ 2 * M₀ := by linarith
      calc 2 * M₀ = (2 * M₀) * 1 := (mul_one _).symm
        _ ≤ (2 * M₀) * lam := mul_le_mul_of_nonneg_left hlam_ge1 this
    have h1_le_lam : 1 ≤ 2 * lam := by linarith
    have h7 : lam ^ 2 ≤ 7 * lam ^ 2 := by
      have : 0 ≤ lam ^ 2 := sq_nonneg lam; linarith
    have hcoeff :
        1 + K_cpl / lam + 8 * K_cpl * M₀ ^ 2 * lam ≤
          7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀ := by
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hSψ_nn
  linarith

/-- Pointwise combined wave–transport Carleman inequality on `Q_ε = closedCube4 p₀ (2 * ε^{10})`
after absorbing all interior lower-order terms for sufficiently large `lam ≥ lam₀`.
Polymorphic over arbitrary finite index types `ιW, ιT` so Lean never unfolds large `Finset.univ`
product/sum enumerations during kernel reduction. -/
private lemma exists_pointwise_carleman_system_bound4
    {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {g : Sym2Field4} {U_ε : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U_ε)
    {p₀ : Vec4} {ε μ₁ c_grad A_T c_L r_outer : ℝ}
    (hε_pos : 0 < ε) (hc_grad : 0 < c_grad) (hA_T : 0 < A_T) (hc_L : 0 < c_L)
    (hQ_sub : closedCube4 p₀ (2 * ε ^ 10) ⊆ U_ε)
    {f f_ε η : Vec4 → ℝ} {L : VecField4}
    {G : ιW → Vec4 → ℝ} {H : ιT → Vec4 → ℝ}
    (hf_cont : ContinuousOn f U_ε)
    (hf_ε_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_ε U_ε)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bounds : ∀ x : Vec4, 0 ≤ η x ∧ η x ≤ 1)
    (hη_deriv_zero : ∀ x : Vec4, euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 →
      (∀ α : Fin 4, pderiv4 α η x = 0) ∧
      (∀ α β : Fin 4, pderiv4 α (pderiv4 β η) x = 0))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) U_ε)
    (hG_cd : ∀ i : ιW, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U_ε)
    (hH_cd : ∀ j : ιT, ContDiffOn ℝ (⊤ : ℕ∞) (H j) U_ε)
    (hG_p0 : ∀ i : ιW, ∀ x ∈ U_ε, pderiv4 0 (G i) x = 0)
    (hGH_sub_zero : ∀ x ∈ U_ε, f x < f p₀ →
      (∀ i : ιW, G i x = 0) ∧ (∀ j : ιT, H j x = 0))
    (houter : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
      (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x → f p₀ ≤ f x → r_outer ≤ f_ε x)
    (hzeroJet : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
      2 ≤ -μ₁ * gradNormSq4 g f_ε x -
        covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x) ∧
      8 * A_T * (pderiv4 0 f_ε x) ^ 2 ≤ 1)
    (honeJet : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ ψ : Vec4 → ℝ,
      c_grad * (∑ β : Fin 4, (pderiv4 β ψ x) ^ 2) ≤
        4 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ x) -
             covHessian4 g f_ε x (gradVec4 g ψ x) (gradVec4 g ψ x)) +
        4 * A_T * ((gradPair4 g f_ε ψ x) ^ 2 + (pderiv4 0 ψ x) ^ 2))
    (htransPos : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), c_L ≤ dirDeriv4 f_ε x (L x))
    {C_sys : ℝ} (_hC_sys : 0 ≤ C_sys)
    (hsys_G : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ i : ιW,
      |waveOp4 g (G i) x| ≤ C_sys *
        ((∑ l : ιW, |G l x|) +
         (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
         (∑ m : ιT, |H m x|)))
    (hsys_H : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ j : ιT,
      |dirDeriv4 (H j) x (L x)| ≤ C_sys *
        ((∑ l : ιW, |G l x|) +
         (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
         (∑ m : ιT, |H m x|))) :
    let w : Vec4 → ℝ := fun y => μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y
    let ψ : ℝ → ιW → Vec4 → ℝ :=
      fun lam i y => Real.exp (-lam * f_ε y) * (η y * G i y)
    let φ : ℝ → ιT → Vec4 → ℝ :=
      fun lam j y => Real.exp (-lam * f_ε y) * (η y * H j y)
    let V_tot : ℝ → VecField4 := fun lam y α =>
      (∑ i : ιW, 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) +
      (∑ j : ιT, (φ lam j y) ^ 2 * L y α)
    ∃ (lam₀ C_ann : ℝ), 1 ≤ lam₀ ∧ 0 ≤ C_ann ∧
      ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
        Real.sqrt (-(g x).det) *
            ((∑ i : ιW, (ψ lam i x) ^ 2) +
             (∑ j : ιT, (φ lam j x) ^ 2)) ≤
          -(∑ α : Fin 4, pderiv4 α (fun y => Real.sqrt (-(g y).det) * V_tot lam y α) x) +
          C_ann * Real.exp (-2 * lam * r_outer) := by
  intro w ψ φ V_tot
  have hU_open : IsOpen U_ε := hg.open_domain
  have hdet_ne : ∀ x ∈ U_ε, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  let Q_ε : Set Vec4 := closedCube4 p₀ (2 * ε ^ 10)
  have h2ε_nn : 0 ≤ 2 * ε ^ 10 := by positivity
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U_ε :=
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_waveOp4 hg hf_ε_cd))
  have hbox_w_cd : ContDiffOn ℝ (⊤ : ℕ∞) (waveOp4 g w) U_ε :=
    contDiffOn_waveOp4 hg hw_cd
  have hdivL_cd : ContDiffOn ℝ (⊤ : ℕ∞) (covDivVec4 g L) U_ε :=
    ContDiffOn.sum fun α _ =>
      (contDiffOn_pderiv4_top α hU_open (hL_cd α)).add
        (ContDiffOn.sum fun τ _ =>
          (contDiffOn_christoffel4 hU_open hg.smooth hdet_ne α α τ).mul (hL_cd τ))
  -- Uniform sup bounds on `Q_ε` (independent of `lam`) for `w`, `□_g w`, `div L`, `∂f_ε`, `√(-det g)`, and cutoff remainders
  let R_G : ιW → Vec4 → ℝ :=
    fun i y => 2 * gradPair4 g η (G i) y + waveOp4 g η y * G i y
  let R_H : ιT → Vec4 → ℝ :=
    fun j y => dirDeriv4 η y (L y) * H j y
  let R_cut : Vec4 → ℝ := fun y =>
    (∑ i : ιW, (R_G i y) ^ 2) +
    (∑ j : ιT, (R_H j y) ^ 2) +
    (∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η y * G i y) ^ 2)
  have hRG_cd : ∀ i : ιW, ContDiffOn ℝ (⊤ : ℕ∞) (R_G i) U_ε := fun i => by
    have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (gradPair4 g η (G i)) U_ε := by
      unfold gradPair4
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((contDiffOn_inv_metric_entry4 hg α β).mul
          (contDiffOn_pderiv4_top α hU_open hη_cd.contDiffOn)).mul
          (contDiffOn_pderiv4_top β hU_open (hG_cd i))
    exact (contDiffOn_const.mul hpair).add
      ((contDiffOn_waveOp4 hg hη_cd.contDiffOn).mul (hG_cd i))
  have hRH_cd : ∀ j : ιT, ContDiffOn ℝ (⊤ : ℕ∞) (R_H j) U_ε := fun j =>
    (ContDiffOn.sum fun μ _ =>
      (hL_cd μ).mul (contDiffOn_pderiv4_top μ hU_open hη_cd.contDiffOn)).mul (hH_cd j)
  have hRcut_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_cut U_ε :=
    ((ContDiffOn.sum fun i _ => (hRG_cd i).pow 2).add
     (ContDiffOn.sum fun j _ => (hRH_cd j).pow 2)).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun μ _ =>
      ((contDiffOn_pderiv4_top μ hU_open hη_cd.contDiffOn).mul (hG_cd i)).pow 2)
  let FamIdx := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 4
  let Fam : FamIdx → Vec4 → ℝ
    | Sum.inl () => w
    | Sum.inr (Sum.inl ()) => waveOp4 g w
    | Sum.inr (Sum.inr (Sum.inl ())) => covDivVec4 g L
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => fun x => Real.sqrt (-(g x).det)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => R_cut
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr μ)))) => pderiv4 μ f_ε
  have hFam_cd : ∀ k : FamIdx, ContDiffOn ℝ (⊤ : ℕ∞) (Fam k) U_ε := by
    intro k; rcases k with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | μ⟩⟩⟩⟩
    · exact hw_cd
    · exact hbox_w_cd
    · exact hdivL_cd
    · exact contDiffOn_sqrt_neg_det4 hg
    · exact hRcut_cd
    · exact contDiffOn_pderiv4_top μ hU_open hf_ε_cd
  obtain ⟨M₀, hM₀1, hFam_b, _⟩ :=
    exists_uniform_lipschitz_family_on_closedCube4 hU_open h2ε_nn hQ_sub Fam hFam_cd
  --Vanishing of `R_cut` outside the outer cutoff annulus `{½ ε^{20} ≤ |x - p₀|² ∧ f p₀ ≤ f x}`
  have hRcut_zero_outside : ∀ x ∈ Q_ε,
      ¬ ((1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x ∧ f p₀ ≤ f x) → R_cut x = 0 := by
    intro x hx hnot
    have hx_U : x ∈ U_ε := hQ_sub hx
    by_cases hdist : euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20
    · obtain ⟨hp1, hp2⟩ := hη_deriv_zero x hdist
      have hgrad_η : ∀ i : ιW, gradPair4 g η (G i) x = 0 := fun i => by
        unfold gradPair4; simp [hp1]
      have hbox_η : waveOp4 g η x = 0 := by
        unfold waveOp4; simp [hp1, hp2]
      have hdir_η : dirDeriv4 η x (L x) = 0 := by
        unfold dirDeriv4; simp [hp1]
      dsimp only [R_cut, R_G, R_H]
      simp [hgrad_η, hbox_η, hdir_η, hp1]
    · have hfx_lt : f x < f p₀ := by
        have hd_ge : (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x := le_of_not_gt hdist
        by_contra hfg
        exact hnot ⟨hd_ge, le_of_not_gt hfg⟩
      have hopen_sub : IsOpen {z ∈ U_ε | f z < f p₀} :=
        hf_cont.isOpen_inter_preimage hU_open isOpen_Iio
      have hx_sub : x ∈ {z ∈ U_ε | f z < f p₀} := ⟨hx_U, hfx_lt⟩
      have hG_z : ∀ i : ιW, G i x = 0 := fun i => (hGH_sub_zero x hx_U hfx_lt).1 i
      have hH_z : ∀ j : ιT, H j x = 0 := fun j => (hGH_sub_zero x hx_U hfx_lt).2 j
      have hpG_z : ∀ i : ιW, ∀ β : Fin 4, pderiv4 β (G i) x = 0 := fun i β => by
        have hev : G i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_sub.mem_nhds hx_sub] with z hz
          exact (hGH_sub_zero z hz.1 hz.2).1 i
        rw [pderiv4_eq_of_eventuallyEq hev β, pderiv4_const]
      have hgrad_G : ∀ i : ιW, gradPair4 g η (G i) x = 0 := fun i => by
        unfold gradPair4; simp [hpG_z i]
      dsimp only [R_cut, R_G, R_H]
      simp [hgrad_G, hG_z, hH_z]
  -- Consequently `e^{-2 lam f_ε(x)} * R_cut(x) ≤ M₀ * e^{-2 lam r_outer}` everywhere on `Q_ε` (`0 ≤ lam`)
  have hRcut_nn : ∀ x : Vec4, 0 ≤ R_cut x := fun x => by
    dsimp only [R_cut]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hRcut_exp_bound : ∀ {lam : ℝ}, 0 ≤ lam → ∀ x ∈ Q_ε,
      Real.exp (-2 * lam * f_ε x) * R_cut x ≤ M₀ * Real.exp (-2 * lam * r_outer) := by
    intro lam hlam x hx
    by_cases hann : (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x ∧ f p₀ ≤ f x
    · have hrout : r_outer ≤ f_ε x := houter x hx hann.1 hann.2
      have hexp_le : Real.exp (-2 * lam * f_ε x) ≤ Real.exp (-2 * lam * r_outer) :=
        Real.exp_le_exp.mpr (by
          have : 2 * lam * r_outer ≤ 2 * lam * f_ε x :=
            mul_le_mul_of_nonneg_left hrout (by positivity)
          linarith)
      have hRb : R_cut x ≤ M₀ := (le_abs_self _).trans
        (hFam_b (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) x hx)
      calc Real.exp (-2 * lam * f_ε x) * R_cut x
          ≤ Real.exp (-2 * lam * r_outer) * M₀ :=
            mul_le_mul hexp_le hRb (hRcut_nn x) (le_of_lt (Real.exp_pos _))
        _ = M₀ * Real.exp (-2 * lam * r_outer) := by ring
    · rw [hRcut_zero_outside x hx hann, mul_zero]
      have : 0 ≤ M₀ := by linarith
      positivity
  -- Set explicit coupling & absorption constants (all atomic in `C_sys, M₀, μ₁, A_T, c_grad, c_L`)
  let N_card : ℝ :=
    (Fintype.card ιW : ℝ) +
    (Fintype.card (ιW × Fin 4) : ℝ) +
    (Fintype.card ιT : ℝ) + 1
  have hN_pos : 0 < N_card := by dsimp [N_card]; positivity
  have hcardW_le_N : (Fintype.card ιW : ℝ) ≤ N_card := by
    have : 0 ≤ (Fintype.card (ιW × Fin 4) : ℝ) + (Fintype.card ιT : ℝ) + 1 := by positivity
    dsimp [N_card]; linarith
  have hcardW4_le_N : (Fintype.card (ιW × Fin 4) : ℝ) ≤ N_card := by
    have : 0 ≤ (Fintype.card ιW : ℝ) + (Fintype.card ιT : ℝ) + 1 := by positivity
    dsimp [N_card]; linarith
  have hcardT_le_N : (Fintype.card ιT : ℝ) ≤ N_card := by
    have : 0 ≤ (Fintype.card ιW : ℝ) + (Fintype.card (ιW × Fin 4) : ℝ) + 1 := by positivity
    dsimp [N_card]; linarith
  let K_cpl : ℝ := (2 + 1 / c_L) * (8 * (C_sys ^ 2 + 1) * N_card ^ 2)
  have hK_nn : 0 ≤ K_cpl := by dsimp [K_cpl]; positivity
  let lam₀ : ℝ :=
    1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
    (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2)
  have hlam₀1 : 1 ≤ lam₀ := by
    have : 0 ≤ 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) := by positivity
    dsimp [lam₀]; linarith
  let C_ann_raw : ℝ := (8 * A_T + K_cpl + 4 + 2 / c_L) * M₀
  have hCann_raw_nn : 0 ≤ C_ann_raw := by
    have : 0 ≤ M₀ := by linarith
    dsimp [C_ann_raw]; positivity
  refine ⟨lam₀, M₀ * C_ann_raw, hlam₀1, by positivity, ?_⟩
  intro lam hlam x hx
  have hx_U : x ∈ U_ε := hQ_sub hx
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (hlam₀1.trans hlam)
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  -- Regularity at `x`
  let u : ιW → Vec4 → ℝ := fun i y => η y * G i y
  let v : ιT → Vec4 → ℝ := fun j y => η y * H j y
  have hf_cd2 : ContDiffAt ℝ 2 f_ε x :=
    (hf_ε_cd.contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hf_d1 : DifferentiableAt ℝ f_ε x := (hf_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hw_cd2 : ContDiffAt ℝ 2 w x :=
    (hw_cd.contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hη_cd2 : ContDiffAt ℝ 2 η x := (hη_cd.contDiffAt).of_le (by simp)
  have hη_d1 : DifferentiableAt ℝ η x := (hη_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hL_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x := fun α =>
    ((((hL_cd α).contDiffAt (hU_open.mem_nhds hx_U) : ContDiffAt ℝ (⊤ : ℕ∞) _ x).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
  have hu_cd2 : ∀ i, ContDiffAt ℝ 2 (u i) x := fun i =>
    hη_cd2.mul (((hG_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp))
  have hv_d1 : ∀ j, DifferentiableAt ℝ (v j) x := fun j =>
    hη_d1.mul (((((hH_cd j).contDiffAt (hU_open.mem_nhds hx_U) : ContDiffAt ℝ (⊤ : ℕ∞) _ x).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero)
  have hψ_cd : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (ψ lam i) U_ε := fun i =>
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
      (hη_cd.contDiffOn.mul (hG_cd i))
  have hφ_cd : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (φ lam j) U_ε := fun j =>
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
      (hη_cd.contDiffOn.mul (hH_cd j))
  have hψ_cd2 : ∀ i, ContDiffAt ℝ 2 (ψ lam i) x := fun i =>
    ((hψ_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hφ_d1 : ∀ j, DifferentiableAt ℝ (φ lam j) x := fun j =>
    ((((hφ_cd j).contDiffAt (hU_open.mem_nhds hx_U) : ContDiffAt ℝ (⊤ : ℕ∞) _ x).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
  have hJw_d1 : ∀ i : ιW, ∀ α : Fin 4,
      DifferentiableAt ℝ (fun y => carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x := by
    intro i α
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) U_ε := by
      unfold carlemanWaveVec4 gradPair4 gradNormSq4 gradVec4
      have hgi := fun a b => contDiffOn_inv_metric_entry4 hg a b
      have hpf := fun a => contDiffOn_pderiv4_top a hU_open hf_ε_cd
      have hpw := fun a => contDiffOn_pderiv4_top a hU_open hw_cd
      have hpψ := fun a => contDiffOn_pderiv4_top a hU_open (hψ_cd i)
      have hpair_fψ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b (ψ lam i) y) U_ε :=
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpψ b)
      have hnsq_ψ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a (ψ lam i) y * pderiv4 b (ψ lam i) y) U_ε :=
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpψ a)).mul (hpψ b)
      have hnsq_f : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b f_ε y) U_ε :=
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpf b)
      have hgv_ψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b (ψ lam i) y) U_ε :=
        ContDiffOn.sum fun b _ => (hgi α b).mul (hpψ b)
      have hgv_f : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b f_ε y) U_ε :=
        ContDiffOn.sum fun b _ => (hgi α b).mul (hpf b)
      have hgv_w : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b w y) U_ε :=
        ContDiffOn.sum fun b _ => (hgi α b).mul (hpw b)
      exact (((((contDiffOn_const.mul hpair_fψ).mul hgv_ψ).sub (hnsq_ψ.mul hgv_f)).sub
        (((contDiffOn_const.mul hw_cd).mul (hψ_cd i)).mul hgv_ψ)).add
        (((hψ_cd i).pow 2).mul hgv_w)).add
        (((contDiffOn_const.mul ((hψ_cd i).pow 2)).mul hnsq_f).mul hgv_f)
    exact (((hcd.contDiffAt (hU_open.mem_nhds hx_U)).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
  -- Local bounds from `M₀` at `x ∈ Q_ε`
  have hw_b : |w x| ≤ M₀ := hFam_b (Sum.inl ()) x hx
  have hboxw_b : |waveOp4 g w x| ≤ M₀ := hFam_b (Sum.inr (Sum.inl ())) x hx
  have hdivL_b : |covDivVec4 g L x| ≤ M₀ := hFam_b (Sum.inr (Sum.inr (Sum.inl ()))) x hx
  have hvol_b : Real.sqrt (-(g x).det) ≤ M₀ :=
    (le_abs_self _).trans (hFam_b (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) x hx)
  have hpf_b : ∀ μ : Fin 4, |pderiv4 μ f_ε x| ≤ M₀ :=
    fun μ => hFam_b (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr μ))))) x hx
  -- Step 1 & Step 2: Pointwise Wave & Transport Carleman inequalities via extracted sublemmas
  have h2AT_le_lam : 2 * A_T ≤ lam := by
    have : 0 ≤ 1 + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + 2) := by positivity
    dsimp [lam₀] at hlam; linarith
  have hwave_each : ∀ i : ιW,
      c_grad * (∑ β : Fin 4, (pderiv4 β (ψ lam i) x) ^ 2) +
        (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * (ψ lam i x) ^ 2 ≤
      -covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x +
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g (u i) x) ^ 2 +
      8 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G i x) ^ 2 := fun i =>
    pointwise_wave_carleman_step_at4 hg hx_U hA_T hlam_pos h2AT_le_lam (fun _ => rfl)
      hf_cd2 hw_cd2 hη_d1
      (((((hG_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le
        (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero)
      (hG_p0 i x hx_U) hw_b hboxw_b (hzeroJet x hx) (honeJet x hx (ψ lam i))
      (hψ_cd2 i) (hJw_d1 i)
  have htrans_each : ∀ j : ιT,
      (c_L * lam - M₀) * (φ lam j x) ^ 2 ≤
        -covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x +
        (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 (v j) x (L x)) ^ 2 := fun j =>
    pointwise_transport_carleman_step_at4 hc_L hlam_pos hL_d1 hf_d1 (hφ_d1 j)
      hdivL_b (htransPos x hx)
  -- Step 3: Bound `∑_i (□_g u_i)²` and `∑_j (L v_j)²` via `(2.25)` + `R_cut`
  let S_ψ : ℝ := ∑ l : ιW, (ψ lam l x) ^ 2
  let S_φ : ℝ := ∑ m : ιT, (φ lam m x) ^ 2
  let S_dψ : ℝ := ∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (ψ lam l) x) ^ 2
  have hSψ_nn : 0 ≤ S_ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSφ_nn : 0 ≤ S_φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSdψ_nn : 0 ≤ S_dψ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp2_eq : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  -- Relate `e^{-2 lam f_ε} (∂_μ u_l)²` to `(∂_μ ψ_l)²` and `lam² M₀² ψ_l²`
  have hdu_sq_sum :
      Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) ≤
        2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ := by
    have ht : ∀ l : ιW, ∀ μ : Fin 4,
        Real.exp (-2 * lam * f_ε x) * (pderiv4 μ (u l) x) ^ 2 ≤
          2 * (pderiv4 μ (ψ lam l) x) ^ 2 + 2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2 := by
      intro l μ
      have hdG : DifferentiableAt ℝ (G l) x :=
        ((((hG_cd l).contDiffAt (hU_open.mem_nhds hx_U)).of_le
          (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
      have hp := pderiv4_exp_neg_mul4 lam hf_d1 (hη_d1.mul hdG) μ
      change pderiv4 μ (ψ lam l) x =
        -lam * pderiv4 μ f_ε x * ψ lam l x + Real.exp (-lam * f_ε x) * pderiv4 μ (u l) x at hp
      have hexp_du : Real.exp (-lam * f_ε x) * pderiv4 μ (u l) x =
          pderiv4 μ (ψ lam l) x + lam * pderiv4 μ f_ε x * ψ lam l x := by linarith
      have hsq := sq_add2_le (pderiv4 μ (ψ lam l) x) (lam * pderiv4 μ f_ε x * ψ lam l x)
      rw [← hexp_du] at hsq
      have hlhs : (Real.exp (-lam * f_ε x) * pderiv4 μ (u l) x) ^ 2 =
          Real.exp (-2 * lam * f_ε x) * (pderiv4 μ (u l) x) ^ 2 := by
        rw [mul_pow, hexp2_eq]
      have hpf2 : (pderiv4 μ f_ε x) ^ 2 ≤ M₀ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hpf_b μ) 2; simpa [sq_abs] using this
      have hrhs : 2 * (lam * pderiv4 μ f_ε x * ψ lam l x) ^ 2 ≤
          2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2 := by
        calc 2 * (lam * pderiv4 μ f_ε x * ψ lam l x) ^ 2
            = (2 * lam ^ 2 * (ψ lam l x) ^ 2) * (pderiv4 μ f_ε x) ^ 2 := by ring
          _ ≤ (2 * lam ^ 2 * (ψ lam l x) ^ 2) * M₀ ^ 2 :=
              mul_le_mul_of_nonneg_left hpf2 (by positivity)
          _ = 2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2 := by ring
      linarith
    rw [Finset.mul_sum]
    calc (∑ l : ιW, Real.exp (-2 * lam * f_ε x) * ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2)
        = ∑ l : ιW, ∑ μ : Fin 4, Real.exp (-2 * lam * f_ε x) * (pderiv4 μ (u l) x) ^ 2 :=
          Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
      _ ≤ ∑ l : ιW, ∑ μ : Fin 4,
            (2 * (pderiv4 μ (ψ lam l) x) ^ 2 + 2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun μ _ => ht l μ
      _ = 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ := by
          dsimp [S_dψ, S_ψ]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h4 : ∀ l : ιW, (∑ _μ : Fin 4, (ψ lam l x) ^ 2) = 4 * (ψ lam l x) ^ 2 :=
            fun _ => by simp
          simp_rw [h4, ← Finset.mul_sum]; ring
  -- Bound the common `(2.25)` jet square `η(x)² * (∑ |G| + ∑ |∂G| + ∑ |H|)²`
  have hjet_sq_bound :
      Real.exp (-2 * lam * f_ε x) *
        (η x * ((∑ l : ιW, |G l x|) +
                (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                (∑ m : ιT, |H m x|))) ^ 2 ≤
      4 * N_card * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ +
        Real.exp (-2 * lam * f_ε x) * R_cut x) := by
    have hη_nn : 0 ≤ η x := (hη_bounds x).1
    have hη_abs : |η x| = η x := abs_of_nonneg hη_nn
    have h1 : η x * (∑ l : ιW, |G l x|) = ∑ l : ιW, |u l x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [u]; rw [abs_mul, hη_abs]
    have h3 : η x * (∑ m : ιT, |H m x|) = ∑ m : ιT, |v m x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [v]; rw [abs_mul, hη_abs]
    have h2 : η x * (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) ≤
        (∑ p : ιW × Fin 4, |pderiv4 p.2 (u p.1) x|) +
        (∑ p : ιW × Fin 4, |pderiv4 p.2 η x * G p.1 x|) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun μ _ => ?_
      have hdG : DifferentiableAt ℝ (G l) x :=
        ((((hG_cd l).contDiffAt (hU_open.mem_nhds hx_U)).of_le
          (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
      have hpu : η x * pderiv4 μ (G l) x = pderiv4 μ (u l) x - pderiv4 μ η x * G l x := by
        dsimp [u]; rw [pderiv4_mul hη_d1 hdG μ]; ring
      calc η x * |pderiv4 μ (G l) x|
          = |η x * pderiv4 μ (G l) x| := by rw [abs_mul, hη_abs]
        _ = |pderiv4 μ (u l) x - pderiv4 μ η x * G l x| := by rw [hpu]
        _ ≤ |pderiv4 μ (u l) x| + |pderiv4 μ η x * G l x| := abs_sub _ _
    have hlin_nn : 0 ≤ η x * ((∑ l : ιW, |G l x|) +
        (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
        (∑ m : ιT, |H m x|)) :=
      mul_nonneg hη_nn (add_nonneg (add_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have hlin_le :
        η x * ((∑ l : ιW, |G l x|) +
               (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
               (∑ m : ιT, |H m x|)) ≤
        (∑ l : ιW, |u l x|) +
        (∑ p : ιW × Fin 4, |pderiv4 p.2 (u p.1) x|) +
        (∑ m : ιT, |v m x|) +
        (∑ p : ιW × Fin 4, |pderiv4 p.2 η x * G p.1 x|) := by
      have hdistr : η x * ((∑ l, |G l x|) + (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + (∑ m, |H m x|)) =
          η x * (∑ l, |G l x|) + η x * (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + η x * (∑ m, |H m x|) := by ring
      rw [hdistr, h1, h3]; linarith
    have hsq_4 := (pow_le_pow_left₀ hlin_nn hlin_le 2).trans (sq_add4_le _ _ _ _)
    have hcs1 : (∑ l : ιW, |u l x|) ^ 2 ≤ N_card * ∑ l : ιW, (u l x) ^ 2 :=
      (sq_sum_abs_le_card_mul_sum_sq _).trans
        (mul_le_mul_of_nonneg_right hcardW_le_N
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcs2 : (∑ p : ιW × Fin 4, |pderiv4 p.2 (u p.1) x|) ^ 2 ≤
        N_card * ∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2 := by
      have h1' := sq_sum_abs_le_card_mul_sum_sq (fun p : ιW × Fin 4 => pderiv4 p.2 (u p.1) x)
      have h2' := h1'.trans
        (mul_le_mul_of_nonneg_right hcardW4_le_N (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      simpa only [Fintype.sum_prod_type] using h2'
    have hcs3 : (∑ m : ιT, |v m x|) ^ 2 ≤ N_card * ∑ m : ιT, (v m x) ^ 2 :=
      (sq_sum_abs_le_card_mul_sum_sq _).trans
        (mul_le_mul_of_nonneg_right hcardT_le_N
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcs4 : (∑ p : ιW × Fin 4, |pderiv4 p.2 η x * G p.1 x|) ^ 2 ≤ N_card * R_cut x := by
      have h1' := sq_sum_abs_le_card_mul_sum_sq (fun p : ιW × Fin 4 => pderiv4 p.2 η x * G p.1 x)
      have hsum_eq : (∑ p : ιW × Fin 4, (pderiv4 p.2 η x * G p.1 x) ^ 2) =
          ∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G l x) ^ 2 := Fintype.sum_prod_type _
      have hsub_R : (∑ p : ιW × Fin 4, (pderiv4 p.2 η x * G p.1 x) ^ 2) ≤ R_cut x := by
        rw [hsum_eq]; dsimp [R_cut]
        have : 0 ≤ (∑ i : ιW, (R_G i x) ^ 2) + (∑ j : ιT, (R_H j x) ^ 2) :=
          add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      exact h1'.trans (mul_le_mul hcardW4_le_N hsub_R
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hN_pos))
    have hexp_u : Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, (u l x) ^ 2) = S_ψ := by
      dsimp [S_ψ, ψ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [u]; rw [← hexp2_eq]; ring
    have hexp_v : Real.exp (-2 * lam * f_ε x) * (∑ m : ιT, (v m x) ^ 2) = S_φ := by
      dsimp [S_φ, φ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [v]; rw [← hexp2_eq]; ring
    have hcomb_sq :
        (η x * ((∑ l : ιW, |G l x|) +
                (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                (∑ m : ιT, |H m x|))) ^ 2 ≤
        4 * N_card * ((∑ l : ιW, (u l x) ^ 2) +
          (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) +
          (∑ m : ιT, (v m x) ^ 2) + R_cut x) := by linarith
    have hmul_exp := mul_le_mul_of_nonneg_left hcomb_sq (le_of_lt (Real.exp_pos (-2 * lam * f_ε x)))
    have hrhs_exp :
        Real.exp (-2 * lam * f_ε x) *
          (4 * N_card * ((∑ l : ιW, (u l x) ^ 2) +
            (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) +
            (∑ m : ιT, (v m x) ^ 2) + R_cut x)) =
        4 * N_card * (Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, (u l x) ^ 2) +
          Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) +
          Real.exp (-2 * lam * f_ε x) * (∑ m : ιT, (v m x) ^ 2) +
          Real.exp (-2 * lam * f_ε x) * R_cut x) := by ring
    rw [hrhs_exp, hexp_u, hexp_v] at hmul_exp
    have h4N_nn : 0 ≤ 4 * N_card := by positivity
    exact hmul_exp.trans (mul_le_mul_of_nonneg_left (by linarith) h4N_nn)
  -- Use `hjet_sq_bound` to bound the summed Wave + Transport RHS
  let JetSq : ℝ :=
    (η x * ((∑ l : ιW, |G l x|) +
            (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
            (∑ m : ιT, |H m x|))) ^ 2
  have hJetSq_nn : 0 ≤ JetSq := sq_nonneg _
  have hbox_u_sum :
      (∑ i : ιW, (waveOp4 g (u i) x) ^ 2) ≤
        2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
    have ht : ∀ i : ιW,
        (waveOp4 g (u i) x) ^ 2 ≤ 2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_G i x) ^ 2 := fun i => by
      have hG_cd2 : ContDiffAt ℝ 2 (G i) x :=
        ((hG_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
      have hw_mul : waveOp4 g (u i) x = η x * waveOp4 g (G i) x + R_G i x :=
        waveOp4_mul4 hg hx_U hη_cd2 hG_cd2
      rw [hw_mul]
      have h2 := sq_add2_le (η x * waveOp4 g (G i) x) (R_G i x)
      have hη_nn : 0 ≤ η x := (hη_bounds x).1
      have ha : |η x * waveOp4 g (G i) x| ≤ C_sys *
          (η x * ((∑ l, |G l x|) + (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + (∑ m, |H m x|))) := by
        rw [abs_mul, abs_of_nonneg hη_nn]
        calc η x * |waveOp4 g (G i) x|
            ≤ η x * (C_sys * _) := mul_le_mul_of_nonneg_left (hsys_G x hx i) hη_nn
          _ = _ := by ring
      have hsq_a : (η x * waveOp4 g (G i) x) ^ 2 ≤ (C_sys ^ 2 + 1) * JetSq := by
        have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs, mul_pow C_sys] at hp
        change (η x * waveOp4 g (G i) x) ^ 2 ≤ C_sys ^ 2 * JetSq at hp
        have hcs_le : C_sys ^ 2 * JetSq ≤ (C_sys ^ 2 + 1) * JetSq :=
          mul_le_mul_of_nonneg_right (by linarith) hJetSq_nn
        exact hp.trans hcs_le
      linarith
    have h2cs_nn : 0 ≤ 2 * (C_sys ^ 2 + 1) * JetSq :=
      mul_nonneg (by positivity : 0 ≤ 2 * (C_sys ^ 2 + 1)) hJetSq_nn
    calc (∑ i : ιW, (waveOp4 g (u i) x) ^ 2)
        ≤ ∑ i : ιW, (2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_G i x) ^ 2) :=
          Finset.sum_le_sum fun i _ => ht i
      _ = (Fintype.card ιW : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) +
          2 * ∑ i : ιW, (R_G i x) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum Finset.univ (fun i : ιW => (R_G i x) ^ 2) 2]
      _ ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
          have h1 : (Fintype.card ιW : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) ≤
              N_card * (2 * (C_sys ^ 2 + 1) * JetSq) :=
            mul_le_mul_of_nonneg_right hcardW_le_N h2cs_nn
          have h2 : (∑ i : ιW, (R_G i x) ^ 2) ≤ R_cut x := by
            dsimp [R_cut]
            have : 0 ≤ (∑ j : ιT, (R_H j x) ^ 2) +
                (∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G i x) ^ 2) :=
              add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          linarith
  have hLv_sum :
      (∑ j : ιT, (dirDeriv4 (v j) x (L x)) ^ 2) ≤
        2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
    have ht : ∀ j : ιT,
        (dirDeriv4 (v j) x (L x)) ^ 2 ≤ 2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_H j x) ^ 2 := fun j => by
      have hdH : DifferentiableAt ℝ (H j) x :=
        ((((hH_cd j).contDiffAt (hU_open.mem_nhds hx_U)).of_le
          (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
      have hd_mul : dirDeriv4 (v j) x (L x) = η x * dirDeriv4 (H j) x (L x) + R_H j x :=
        dirDeriv4_mul4 hη_d1 hdH (L x)
      rw [hd_mul]
      have h2 := sq_add2_le (η x * dirDeriv4 (H j) x (L x)) (R_H j x)
      have hη_nn : 0 ≤ η x := (hη_bounds x).1
      have ha : |η x * dirDeriv4 (H j) x (L x)| ≤ C_sys *
          (η x * ((∑ l, |G l x|) + (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + (∑ m, |H m x|))) := by
        rw [abs_mul, abs_of_nonneg hη_nn]
        calc η x * |dirDeriv4 (H j) x (L x)|
            ≤ η x * (C_sys * _) := mul_le_mul_of_nonneg_left (hsys_H x hx j) hη_nn
          _ = _ := by ring
      have hsq_a : (η x * dirDeriv4 (H j) x (L x)) ^ 2 ≤ (C_sys ^ 2 + 1) * JetSq := by
        have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs, mul_pow C_sys] at hp
        change (η x * dirDeriv4 (H j) x (L x)) ^ 2 ≤ C_sys ^ 2 * JetSq at hp
        have hcs_le : C_sys ^ 2 * JetSq ≤ (C_sys ^ 2 + 1) * JetSq :=
          mul_le_mul_of_nonneg_right (by linarith) hJetSq_nn
        exact hp.trans hcs_le
      linarith
    have h2cs_nn : 0 ≤ 2 * (C_sys ^ 2 + 1) * JetSq :=
      mul_nonneg (by positivity : 0 ≤ 2 * (C_sys ^ 2 + 1)) hJetSq_nn
    calc (∑ j : ιT, (dirDeriv4 (v j) x (L x)) ^ 2)
        ≤ ∑ j : ιT, (2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_H j x) ^ 2) :=
          Finset.sum_le_sum fun j _ => ht j
      _ = (Fintype.card ιT : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) +
          2 * ∑ j : ιT, (R_H j x) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum Finset.univ (fun j : ιT => (R_H j x) ^ 2) 2]
      _ ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
          have h1 : (Fintype.card ιT : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) ≤
              N_card * (2 * (C_sys ^ 2 + 1) * JetSq) :=
            mul_le_mul_of_nonneg_right hcardT_le_N h2cs_nn
          have h2 : (∑ j : ιT, (R_H j x) ^ 2) ≤ R_cut x := by
            dsimp [R_cut]
            have : 0 ≤ (∑ i : ιW, (R_G i x) ^ 2) +
                (∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G i x) ^ 2) :=
              add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          linarith
  -- Sum `hwave_each` over `i` and `htrans_each` over `j`
  have hwave_sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hwave_each i)
  have htrans_sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => htrans_each j)
  have hp0_η_sum : (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) ≤ R_cut x := by
    have h1 : (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) ≤
        ∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G i x) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun μ : Fin 4 => (pderiv4 μ η x * G i x) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
    dsimp [R_cut]
    have : 0 ≤ (∑ i : ιW, (R_G i x) ^ 2) + (∑ j : ιT, (R_H j x) ^ 2) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  -- Identify `covDivVec4 g (V_tot lam) x`
  have hVtot_div :
      (∑ i : ιW, covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x) +
      (∑ j : ιT, covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x) =
      covDivVec4 g (V_tot lam) x := by
    have hd1 : ∀ i ∈ (Finset.univ : Finset ιW), ∀ α : Fin 4,
        DifferentiableAt ℝ (fun y => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x :=
      fun i _ α => (hJw_d1 i α).const_mul 2
    have hd2 : ∀ j ∈ (Finset.univ : Finset ιT), ∀ α : Fin 4,
        DifferentiableAt ℝ (fun y => (φ lam j y) ^ 2 * L y α) x :=
      fun j _ α => ((hφ_d1 j).pow 2).fun_mul (hL_d1 α)
    rw [← covDivVec4_finset_sum Finset.univ hd1, ← covDivVec4_finset_sum Finset.univ hd2]
    exact (covDivVec4_add
      (fun α => DifferentiableAt.fun_sum fun i hi => hd1 i hi α)
      (fun α => DifferentiableAt.fun_sum fun j hj => hd2 j hj α)).symm
  have hVtot_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => V_tot lam y α) x := fun α =>
    (DifferentiableAt.fun_sum fun i _ => (hJw_d1 i α).const_mul 2).fun_add
      (DifferentiableAt.fun_sum fun j _ => ((hφ_d1 j).pow 2).fun_mul (hL_d1 α))
  -- Rewrite summed wave & transport inequalities in terms of `S_ψ, S_φ, S_dψ`
  have hlhs_wave_eq :
      (∑ i : ιW,
        (c_grad * (∑ β : Fin 4, (pderiv4 β (ψ lam i) x) ^ 2) +
         (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * (ψ lam i x) ^ 2)) =
      c_grad * S_dψ + (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ := by
    dsimp only [S_dψ, S_ψ]
    rw [Finset.sum_add_distrib,
        ← Finset.mul_sum Finset.univ (fun i : ιW => ∑ β : Fin 4, (pderiv4 β (ψ lam i) x) ^ 2) c_grad,
        ← Finset.mul_sum Finset.univ (fun i : ιW => (ψ lam i x) ^ 2)
          (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀)]
  have hrhs_wave_eq :
      (∑ i : ιW,
        (-covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x +
         (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g (u i) x) ^ 2 +
         8 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G i x) ^ 2)) =
      -(∑ i : ιW,
          covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x) +
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (∑ i : ιW, (waveOp4 g (u i) x) ^ 2) +
      8 * A_T * Real.exp (-2 * lam * f_ε x) *
        (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum Finset.univ (fun i : ιW => (waveOp4 g (u i) x) ^ 2)
          ((2 / lam) * Real.exp (-2 * lam * f_ε x)),
        ← Finset.mul_sum Finset.univ (fun i : ιW => (pderiv4 0 η x * G i x) ^ 2)
          (8 * A_T * Real.exp (-2 * lam * f_ε x))]
  have hlhs_trans_eq :
      (∑ j : ιT, (c_L * lam - M₀) * (φ lam j x) ^ 2) =
      (c_L * lam - M₀) * S_φ := by
    dsimp only [S_φ]
    rw [← Finset.mul_sum Finset.univ (fun j : ιT => (φ lam j x) ^ 2) (c_L * lam - M₀)]
  have hrhs_trans_eq :
      (∑ j : ιT,
        (-covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x +
         (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 (v j) x (L x)) ^ 2)) =
      -(∑ j : ιT, covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x) +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) *
        (∑ j : ιT, (dirDeriv4 (v j) x (L x)) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum Finset.univ (fun j : ιT => (dirDeriv4 (v j) x (L x)) ^ 2)
          ((1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x))]
  rw [hlhs_wave_eq, hrhs_wave_eq] at hwave_sum
  rw [hlhs_trans_eq, hrhs_trans_eq] at htrans_sum
  have hscalar_ineq :
      S_ψ + S_φ ≤ -covDivVec4 g (V_tot lam) x + C_ann_raw * Real.exp (-2 * lam * r_outer) :=
    carleman_coupling_absorb_algebra4 hc_grad hA_T hc_L hM₀1 hN_pos
      (Real.exp_pos (-2 * lam * f_ε x)) (hRcut_nn x) hSψ_nn hSφ_nn hSdψ_nn hlam
      hjet_sq_bound hbox_u_sum hLv_sum hp0_η_sum (hRcut_exp_bound hlam_nn x hx)
      hwave_sum htrans_sum hVtot_div
  -- Multiply by `√(-det g(x)) ≥ 0` and rewrite `√(-det g) covDivVec4` as coordinate divergence
  have hvol_nn : 0 ≤ Real.sqrt (-(g x).det) := Real.sqrt_nonneg _
  have hmul_vol := mul_le_mul_of_nonneg_left hscalar_ineq hvol_nn
  have hdiv_coord := sum_pderiv4_sqrt_neg_det_mul_eq_covDivVec4 hg hx_U hVtot_d1
  have hann_vol :
      Real.sqrt (-(g x).det) * (C_ann_raw * Real.exp (-2 * lam * r_outer)) ≤
        (M₀ * C_ann_raw) * Real.exp (-2 * lam * r_outer) := by
    calc Real.sqrt (-(g x).det) * (C_ann_raw * Real.exp (-2 * lam * r_outer))
        ≤ M₀ * (C_ann_raw * Real.exp (-2 * lam * r_outer)) :=
          mul_le_mul_of_nonneg_right hvol_b
            (mul_nonneg hCann_raw_nn (le_of_lt (Real.exp_pos (-2 * lam * r_outer))))
      _ = (M₀ * C_ann_raw) * Real.exp (-2 * lam * r_outer) := by ring
  have hsplit_vol :
      Real.sqrt (-(g x).det) *
        (-covDivVec4 g (V_tot lam) x + C_ann_raw * Real.exp (-2 * lam * r_outer)) =
      -(Real.sqrt (-(g x).det) * covDivVec4 g (V_tot lam) x) +
      Real.sqrt (-(g x).det) * (C_ann_raw * Real.exp (-2 * lam * r_outer)) := by ring
  rw [hsplit_vol, ← hdiv_coord] at hmul_vol
  dsimp only [S_ψ, S_φ] at hmul_vol
  linarith

/-- **Section 3 Main Theorem (`T`-Conditional Local Smooth Killing Extension,
Ionescu–Klainerman 2015 Theorem 2.4 (`Surv. Differ. Geom.` 20, p. 153) & Radu `arXiv:2609.23872v3`
Proposition 2.8; building on the geodesic candidate construction of Alexakis–Ionescu–Klainerman
2010 Lemma 5.3 (`arXiv:0904.0982`, p. 25) and the transport orthogonality identities of
Ionescu–Klainerman 2013 Lemma 2.6 (`arXiv:1108.3575`, p. 8), whereas the 2013 extension theorem
requires strong pseudoconvexity for all tangent null directions)**:
given a smooth stationary 4D Einstein-vacuum spacetime `(stationaryCylinder4 W_amb, g, T = ∂₀)`,
a `T`-invariant smooth boundary defining function `f` that is strictly `T`-null convex at
`p₀ = (0, q₀)`, and a smooth Killing vector field `Z_neg` on `stationaryCylinder4 W_neg`
(`{f < f(p₀)} ⊆ W_neg`) commuting with `T`, there exist an open neighborhood `W_ext ⊆ V_f` of `q₀`
and a smooth `T`-invariant Killing vector field `Z_ext` on `stationaryCylinder4 W_ext` commuting
with `T` and agreeing with `Z_neg` on `{x ∈ stationaryCylinder4 W_ext | f(x) < f(p₀)}`. -/
theorem local_killing_extension_of_strict_T_null_convex
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_convex : IsStrictlyTNullConvexAt4 g stationaryVec4 f (spacetimePoint4 0 q₀))
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 W_neg, lieBracket4 stationaryVec4 Z_neg x = 0) :
    ∃ (W_ext : Set Vec3) (Z_ext : VecField4),
      IsOpen W_ext ∧ q₀ ∈ W_ext ∧ W_ext ⊆ V_f ∧
      IsKillingField4 Z_ext g (stationaryCylinder4 W_ext) ∧
      (∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 W_ext, lieBracket4 stationaryVec4 Z_ext x = 0) ∧
      (∀ x ∈ stationaryCylinder4 W_ext,
        f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  -- 1. Extract the closed wave–transport differential inequality system from Section 2B
  obtain ⟨W_loc, L, Z_ext, G, H, hW_loc, hq₀_loc, hW_loc_sub,
    hL_cd, hZ_cd, _, hZ_time, hLf_pos, hZ_agree,
    hG_cd, hH_cd, hG_time, hH_time, hGH_sub_zero, hkill_of_H, hsys_compact⟩ :=
    exists_closed_wave_transport_killing_system hW_amb hV_f hW_neg hV_f_sub hW_neg_sub
      hg_vac hT_kill hq₀ hf_cd hf_stat hf_convex.2.1 hsub_neg hZ_kill hZ_comm
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc_open : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hU_loc_amb : U_loc ⊆ stationaryCylinder4 W_amb :=
    fun _ hx => hV_f_sub (hW_loc_sub hx)
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc_open, fun μ ν => (hg_vac.smooth μ ν).mono hU_loc_amb,
     fun x hx => hg_vac.lorentzian x (hU_loc_amb hx)⟩
  have hp₀_loc : p₀ ∈ U_loc := by
    change (fun k : Fin 3 => p₀ k.succ) ∈ W_loc
    have : (fun k : Fin 3 => p₀ k.succ) = q₀ := by ext k; simp [p₀]
    rw [this]; exact hq₀_loc
  have hf_cd_loc : ContDiffOn ℝ (⊤ : ℕ∞) f U_loc :=
    hf_cd.mono (fun _ hx => hW_loc_sub hx)
  have hf_p0_zero : ∀ x ∈ U_loc, pderiv4 0 f x = 0 := by
    intro x hx
    have h0 := hf_stat x (hW_loc_sub hx)
    unfold dirDeriv4 stationaryVec4 basisVec4 at h0
    simpa [Fin.sum_univ_four] using h0
  -- 2. Fix small Carleman scale `ε > 0` on `Q_ε = closedCube4 p₀ (2 * ε^{10})`
  obtain ⟨ε, μ₁, c_grad, A_T, c_L, r_inner, r_outer, U_ε,
    hε_pos, hc_grad, hA_T, hc_L, hrin_lt_rout,
    hU_ε_open, hU_ε_sub, hQ_sub_Uε, hpos_Uε,
    hinner_sub_Q, hinner_props, houter_props, hzeroJet, honeJet, htransPos⟩ :=
    exists_carleman_scale_on_cube4 hg_loc hp₀_loc hf_cd_loc hf_p0_zero hf_convex hL_cd hLf_pos
  let Q_ε : Set Vec4 := closedCube4 p₀ (2 * ε ^ 10)
  let f_ε : Vec4 → ℝ := carlemanWeight4 f p₀ ε
  have hf_ε_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_ε U_ε :=
    contDiffOn_carlemanWeight4 (hf_cd_loc.mono hU_ε_sub) p₀ ε hpos_Uε
  have hg_Uε : IsSmoothLorentzianMetric4 g U_ε :=
    ⟨hU_ε_open, fun μ ν => (hg_loc.smooth μ ν).mono hU_ε_sub,
     fun x hx => hg_loc.lorentzian x (hU_ε_sub hx)⟩
  -- 3. Smooth radial cutoff `η` supported strictly inside `Q_ε` and equal to `1` on `openCube4 p₀ (ε^{35})`
  obtain ⟨η, hη_cd, hη_bounds, hη_one, hη_deriv_zero, hη_faces⟩ :=
    exists_cube_radial_cutoff4 p₀ hε_pos
  -- 4. Instantiate `(2.25)` on compact `Q_ε ⊆ U_loc` and the pointwise Carleman system bound
  obtain ⟨C_sys, hC_sys, hsys_G, hsys_H⟩ :=
    hsys_compact Q_ε isCompact_Icc (hQ_sub_Uε.trans hU_ε_sub)
  have hG_p0 : ∀ i : ikWaveIdx4, ∀ x ∈ U_ε, pderiv4 0 (G i) x = 0 := fun i x hx =>
    pderiv4_zero_of_time_indep (hG_time i) (hU_ε_sub hx)
  obtain ⟨lam₀, C_ann, hlam₀1, hCann_nn, hpt_bound⟩ :=
    exists_pointwise_carleman_system_bound4 hg_Uε hε_pos hc_grad hA_T hc_L hQ_sub_Uε
      (hf_cd_loc.continuousOn.mono hU_ε_sub) hf_ε_cd hη_cd hη_bounds hη_deriv_zero
      (fun μ => (hL_cd μ).mono hU_ε_sub)
      (fun i => (hG_cd i).mono hU_ε_sub)
      (fun j => (hH_cd j).mono hU_ε_sub)
      hG_p0
      (fun x hx hfx => hGH_sub_zero x (hU_ε_sub hx) hfx)
      houter_props hzeroJet honeJet htransPos hC_sys hsys_G hsys_H
  -- 5. Integrate over `Q_ε` for arbitrary `lam ≥ lam₀`: boundary flux vanishes by `hη_faces`
  let w : Vec4 → ℝ := fun y => μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y
  let ψ : ℝ → ikWaveIdx4 → Vec4 → ℝ :=
    fun lam i y => Real.exp (-lam * f_ε y) * (η y * G i y)
  let φ : ℝ → ikTransIdx4 → Vec4 → ℝ :=
    fun lam j y => Real.exp (-lam * f_ε y) * (η y * H j y)
  let V_tot : ℝ → VecField4 := fun lam y α =>
    (∑ i : ikWaveIdx4, 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) +
    (∑ j : ikTransIdx4, (φ lam j y) ^ 2 * L y α)
  let B_half : Set Vec4 := closedCube4 p₀ (ε ^ 35 / 2)
  have hB_sub_inner : B_half ⊆ openCube4 p₀ (ε ^ 35) :=
    closedCube4_subset_openCube4 p₀ (half_lt_self (by positivity : 0 < ε ^ 35))
  have hB_sub_Q : B_half ⊆ Q_ε := hB_sub_inner.trans hinner_sub_Q
  let E_GH : Vec4 → ℝ := fun x =>
    Real.sqrt (-(g x).det) * ((∑ i : ikWaveIdx4, (G i x) ^ 2) + (∑ j : ikTransIdx4, (H j x) ^ 2))
  have hE_cd : ContDiffOn ℝ (⊤ : ℕ∞) E_GH U_ε :=
    (contDiffOn_sqrt_neg_det4 hg_Uε).mul
      ((ContDiffOn.sum fun i _ => ((hG_cd i).mono hU_ε_sub).pow 2).add
       (ContDiffOn.sum fun j _ => ((hH_cd j).mono hU_ε_sub).pow 2))
  have hE_cont_B : ContinuousOn E_GH B_half :=
    hE_cd.continuousOn.mono (hB_sub_Q.trans hQ_sub_Uε)
  have hE_nn_B : ∀ x ∈ B_half, 0 ≤ E_GH x := fun x _ =>
    mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Show `(∫ x in B_half, E_GH x) ≤ C_vol_ann * exp(-2 lam (r_outer - r_inner))` for all `lam ≥ lam₀`
  let Vol_Q : ℝ := (volume Q_ε).toReal
  have hVol_nn : 0 ≤ Vol_Q := ENNReal.toReal_nonneg
  have hint_decay : ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      (∫ x in B_half, E_GH x) ≤
        (Vol_Q * C_ann) * Real.exp (-2 * lam * (r_outer - r_inner)) := by
    intro lam hlam
    have hlam_nn : 0 ≤ lam := le_trans zero_le_one (hlam₀1.trans hlam)
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U_ε :=
      contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_waveOp4 hg_Uε hf_ε_cd))
    have hψ_cd : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (ψ lam i) U_ε := fun i =>
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
        (hη_cd.contDiffOn.mul ((hG_cd i).mono hU_ε_sub))
    have hφ_cd : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (φ lam j) U_ε := fun j =>
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
        (hη_cd.contDiffOn.mul ((hH_cd j).mono hU_ε_sub))
    have hVtot_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => V_tot lam y α) U_ε := by
      intro α
      have hJw_cd : ∀ i : ikWaveIdx4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun y => carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) U_ε := by
        intro i
        unfold carlemanWaveVec4 gradPair4 gradNormSq4 gradVec4
        have hgi := fun a b => contDiffOn_inv_metric_entry4 hg_Uε a b
        have hpf := fun a => contDiffOn_pderiv4_top a hU_ε_open hf_ε_cd
        have hpw := fun a => contDiffOn_pderiv4_top a hU_ε_open hw_cd
        have hpψ := fun a => contDiffOn_pderiv4_top a hU_ε_open (hψ_cd i)
        have hpair_fψ : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b (ψ lam i) y) U_ε :=
          ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpψ b)
        have hnsq_ψ : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a (ψ lam i) y * pderiv4 b (ψ lam i) y) U_ε :=
          ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpψ a)).mul (hpψ b)
        have hnsq_f : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b f_ε y) U_ε :=
          ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpf b)
        have hgv_ψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b (ψ lam i) y) U_ε :=
          ContDiffOn.sum fun b _ => (hgi α b).mul (hpψ b)
        have hgv_f : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b f_ε y) U_ε :=
          ContDiffOn.sum fun b _ => (hgi α b).mul (hpf b)
        have hgv_w : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b w y) U_ε :=
          ContDiffOn.sum fun b _ => (hgi α b).mul (hpw b)
        exact (((((contDiffOn_const.mul hpair_fψ).mul hgv_ψ).sub (hnsq_ψ.mul hgv_f)).sub
          (((contDiffOn_const.mul hw_cd).mul (hψ_cd i)).mul hgv_ψ)).add
          (((hψ_cd i).pow 2).mul hgv_w)).add
          (((contDiffOn_const.mul ((hψ_cd i).pow 2)).mul hnsq_f).mul hgv_f)
      exact (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hJw_cd i)).add
        (ContDiffOn.sum fun j _ => ((hφ_cd j).pow 2).mul ((hL_cd α).mono hU_ε_sub))
    let J_flux : Vec4 → Vec4 := fun y α => Real.sqrt (-(g y).det) * V_tot lam y α
    have hJ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => J_flux y α) U_ε :=
      fun α => (contDiffOn_sqrt_neg_det4 hg_Uε).mul (hVtot_cd α)
    -- Vanishing of `J_flux` on all 8 faces of `Q_ε`
    have hJ_vanish_of_ev : ∀ z₀ : Vec4, (∀ᶠ z in 𝓝 z₀, η z = 0) → ∀ α : Fin 4, J_flux z₀ α = 0 := by
      intro z₀ hev α
      have hψ_z : ∀ i : ikWaveIdx4, ψ lam i z₀ = 0 := fun i => by
        dsimp [ψ]; rw [hev.self_of_nhds]; ring
      have hpψ_z : ∀ i : ikWaveIdx4, ∀ β : Fin 4, pderiv4 β (ψ lam i) z₀ = 0 := fun i β => by
        have hev_ψ : ψ lam i =ᶠ[𝓝 z₀] fun _ => (0 : ℝ) := by
          filter_upwards [hev] with z hz; dsimp [ψ]; rw [hz]; ring
        rw [pderiv4_eq_of_eventuallyEq hev_ψ β, pderiv4_const]
      have hφ_z : ∀ j : ikTransIdx4, φ lam j z₀ = 0 := fun j => by
        dsimp [φ]; rw [hev.self_of_nhds]; ring
      have hJw_z : ∀ i : ikWaveIdx4, carlemanWaveVec4 g f_ε w lam (ψ lam i) z₀ α = 0 := fun i => by
        unfold carlemanWaveVec4
        unfold gradNormSq4
        unfold gradPair4 gradVec4
        simp [hψ_z i, hpψ_z i]
      dsimp [J_flux, V_tot]
      simp [hJw_z, hφ_z]
    have hdiv_int_zero :
        (∫ x in Q_ε, ∑ α : Fin 4, pderiv4 α (fun y => J_flux y α) x) = 0 := by
      apply integral_div_eq_zero_of_vanish_on_box_faces4
        (a := fun μ => p₀ μ - 2 * ε ^ 10) (b := fun μ => p₀ μ + 2 * ε ^ 10)
        (fun μ => by linarith [show 0 < 2 * ε ^ 10 by positivity])
        hU_ε_open hQ_sub_Uε
        (fun α => (hJ_cd α).of_le (by simp))
      intro i y _
      exact ⟨hJ_vanish_of_ev _ (hη_faces i y).1 i, hJ_vanish_of_ev _ (hη_faces i y).2 i⟩
    -- Integrate the pointwise Carleman bound over `Q_ε`
    let F_lhs : Vec4 → ℝ := fun x =>
      Real.sqrt (-(g x).det) *
        ((∑ i : ikWaveIdx4, (ψ lam i x) ^ 2) + (∑ j : ikTransIdx4, (φ lam j x) ^ 2))
    let F_div : Vec4 → ℝ := fun x => ∑ α : Fin 4, pderiv4 α (fun y => J_flux y α) x
    have hFlhs_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_lhs U_ε :=
      (contDiffOn_sqrt_neg_det4 hg_Uε).mul
        ((ContDiffOn.sum fun i _ => (hψ_cd i).pow 2).add
         (ContDiffOn.sum fun j _ => (hφ_cd j).pow 2))
    have hFdiv_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_div U_ε :=
      ContDiffOn.sum fun α _ => contDiffOn_pderiv4_top α hU_ε_open (hJ_cd α)
    have hFlhs_int : IntegrableOn F_lhs Q_ε :=
      (hFlhs_cd.continuousOn.mono hQ_sub_Uε).integrableOn_Icc
    have hFdiv_int : IntegrableOn F_div Q_ε :=
      (hFdiv_cd.continuousOn.mono hQ_sub_Uε).integrableOn_Icc
    have hconst_int : IntegrableOn (fun _ : Vec4 => C_ann * Real.exp (-2 * lam * r_outer)) Q_ε :=
      continuousOn_const.integrableOn_Icc
    have hint_Q :
        (∫ x in Q_ε, F_lhs x) ≤ Vol_Q * (C_ann * Real.exp (-2 * lam * r_outer)) := by
      have hFdiv_neg_int : IntegrableOn (fun x => -F_div x) Q_ε := hFdiv_int.neg
      have hrhs_int : IntegrableOn (fun x => -F_div x + C_ann * Real.exp (-2 * lam * r_outer)) Q_ε :=
        hFdiv_neg_int.add hconst_int
      have hmono := setIntegral_mono_on hFlhs_int hrhs_int
        measurableSet_Icc (fun x hx => hpt_bound hlam x hx)
      rw [integral_add hFdiv_neg_int hconst_int, integral_neg, hdiv_int_zero, neg_zero,
          zero_add, integral_const] at hmono
      have hvol_eq : (volume.restrict Q_ε).real Set.univ = Vol_Q := by
        simp [Measure.real, Vol_Q]
      rw [hvol_eq, smul_eq_mul] at hmono
      exact hmono
    -- Lower-bound `∫_{Q_ε} F_lhs` by `exp(-2 lam r_inner) * ∫_{B_half} E_GH`
    have hFlhs_nn_ae : 0 ≤ᵐ[volume.restrict Q_ε] F_lhs :=
      Filter.Eventually.of_forall fun x =>
        mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsub_int : (∫ x in B_half, F_lhs x) ≤ ∫ x in Q_ε, F_lhs x :=
      setIntegral_mono_set hFlhs_int hFlhs_nn_ae (Filter.Eventually.of_forall hB_sub_Q)
    have hinner_pt : ∀ x ∈ B_half, Real.exp (-2 * lam * r_inner) * E_GH x ≤ F_lhs x := by
      intro x hx
      obtain ⟨hdist_x, hf_in⟩ := hinner_props x (hB_sub_inner hx)
      have hη1 : η x = 1 := hη_one x (le_of_lt hdist_x)
      have hexp_ge : Real.exp (-2 * lam * r_inner) ≤ Real.exp (-2 * lam * f_ε x) :=
        Real.exp_le_exp.mpr (by
          have : 2 * lam * f_ε x ≤ 2 * lam * r_inner :=
            mul_le_mul_of_nonneg_left hf_in (by positivity)
          linarith)
      have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hFlhs_eq : F_lhs x = Real.exp (-2 * lam * f_ε x) * E_GH x := by
        dsimp [F_lhs, E_GH, ψ, φ]
        simp_rw [hη1, one_mul, mul_pow, hexp2, ← Finset.mul_sum]
        ring
      rw [hFlhs_eq]
      exact mul_le_mul_of_nonneg_right hexp_ge (hE_nn_B x hx)
    have hE_int_B : IntegrableOn E_GH B_half := hE_cont_B.integrableOn_Icc
    have hFlhs_int_B : IntegrableOn F_lhs B_half := hFlhs_int.mono_set hB_sub_Q
    have hmono_B := setIntegral_mono_on (hE_int_B.const_mul (Real.exp (-2 * lam * r_inner)))
      hFlhs_int_B measurableSet_Icc hinner_pt
    rw [integral_const_mul] at hmono_B
    have hcomb := hmono_B.trans (hsub_int.trans hint_Q)
    -- Multiply both sides by `exp(2 lam r_inner) > 0`
    have hmul_rin := mul_le_mul_of_nonneg_left hcomb
      (le_of_lt (Real.exp_pos (2 * lam * r_inner)))
    have hlhs_cancel :
        Real.exp (2 * lam * r_inner) *
          (Real.exp (-2 * lam * r_inner) * ∫ x in B_half, E_GH x) =
        ∫ x in B_half, E_GH x := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 2 * lam * r_inner + -2 * lam * r_inner = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hrhs_combine :
        Real.exp (2 * lam * r_inner) *
          (Vol_Q * (C_ann * Real.exp (-2 * lam * r_outer))) =
        (Vol_Q * C_ann) * Real.exp (-2 * lam * (r_outer - r_inner)) := by
      calc Real.exp (2 * lam * r_inner) *
            (Vol_Q * (C_ann * Real.exp (-2 * lam * r_outer)))
          = (Vol_Q * C_ann) * (Real.exp (2 * lam * r_inner) * Real.exp (-2 * lam * r_outer)) := by ring
        _ = (Vol_Q * C_ann) * Real.exp (-2 * lam * (r_outer - r_inner)) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [hlhs_cancel, hrhs_combine] at hmul_rin
    exact hmul_rin
  -- 6. Let `lam → +∞`: since `r_outer - r_inner > 0`, `∫_{B_half} E_GH ≤ 0`, so `E_GH = 0` on `openCube4 p₀ (ε^{35} / 2)`
  have hint_le_zero : (∫ x in B_half, E_GH x) ≤ 0 := by
    by_contra hpos_int
    push Not at hpos_int
    let I₀ : ℝ := ∫ x in B_half, E_GH x
    have hI₀_pos : 0 < I₀ := hpos_int
    have hgap_pos : 0 < 2 * (r_outer - r_inner) := by linarith
    let C_top : ℝ := Vol_Q * C_ann + 1
    have hCtop_pos : 0 < C_top := by dsimp [C_top]; positivity
    let lam_star : ℝ := max lam₀ ((Real.log (C_top / (I₀ / 2)) + 1) / (2 * (r_outer - r_inner)))
    have hlam_ge : lam₀ ≤ lam_star := le_max_left _ _
    have hdec := hint_decay hlam_ge
    have hlog_lt : Real.log (C_top / (I₀ / 2)) < 2 * lam_star * (r_outer - r_inner) := by
      have h1 : (Real.log (C_top / (I₀ / 2)) + 1) / (2 * (r_outer - r_inner)) ≤ lam_star :=
        le_max_right _ _
      have h2 := (div_le_iff₀ hgap_pos).mp h1
      linarith
    have hexp_lt : Real.exp (-2 * lam_star * (r_outer - r_inner)) < (I₀ / 2) / C_top := by
      have h1 : -2 * lam_star * (r_outer - r_inner) < -Real.log (C_top / (I₀ / 2)) := by linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_neg, Real.exp_log (div_pos hCtop_pos (half_pos hI₀_pos)), inv_div] at h2
      exact h2
    have hrhs_lt : (Vol_Q * C_ann) * Real.exp (-2 * lam_star * (r_outer - r_inner)) < I₀ / 2 := by
      have hVC_le : Vol_Q * C_ann ≤ C_top := by dsimp [C_top]; linarith
      calc (Vol_Q * C_ann) * Real.exp (-2 * lam_star * (r_outer - r_inner))
          ≤ C_top * Real.exp (-2 * lam_star * (r_outer - r_inner)) :=
            mul_le_mul_of_nonneg_right hVC_le (le_of_lt (Real.exp_pos _))
        _ < C_top * ((I₀ / 2) / C_top) := mul_lt_mul_of_pos_left hexp_lt hCtop_pos
        _ = I₀ / 2 := mul_div_cancel₀ _ (ne_of_gt hCtop_pos)
    change I₀ ≤ _ at hdec
    linarith
  have hE_zero_open : ∀ x ∈ openCube4 p₀ (ε ^ 35 / 2), E_GH x = 0 :=
    eq_zero_on_openBox_of_nonneg_setIntegral_le_zero4 hE_cont_B hE_nn_B hint_le_zero
  -- 7. Lift `H = 0` from `openCube4 p₀ (ε^{35} / 2)` to the full cylinder `stationaryCylinder4 W_ext`
  let W_ext : Set Vec3 := {q ∈ W_loc | spacetimePoint4 0 q ∈ openCube4 p₀ (ε ^ 35 / 2)}
  have hsp0_cont : Continuous (spacetimePoint4 0) := by
    rw [continuous_pi_iff]
    intro μ; refine Fin.cases ?_ ?_ μ
    · simpa [spacetimePoint4] using continuous_const
    · intro k; simpa [spacetimePoint4] using continuous_apply k
  have hW_ext_open : IsOpen W_ext :=
    hW_loc.inter ((isOpen_openCube4 p₀ (ε ^ 35 / 2)).preimage hsp0_cont)
  have hq₀_ext : q₀ ∈ W_ext :=
    ⟨hq₀_loc, mem_openCube4_self p₀ (by positivity : 0 < ε ^ 35 / 2)⟩
  have hW_ext_sub : W_ext ⊆ V_f := fun _ hq => hW_loc_sub hq.1
  have hH_zero_cyl : ∀ x ∈ stationaryCylinder4 W_ext, ∀ j : ikTransIdx4, H j x = 0 := by
    intro x hx j
    let q_x : Vec3 := fun k : Fin 3 => x k.succ
    have hqx : q_x ∈ W_ext := hx
    have hx_eq : spacetimePoint4 (x 0) q_x = x := by
      ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4, q_x]
    rw [← hx_eq, hH_time j q_x hqx.1 (x 0)]
    have hE0 := hE_zero_open (spacetimePoint4 0 q_x) hqx.2
    have hsp_U : spacetimePoint4 0 q_x ∈ U_loc := by
      change (fun k : Fin 3 => (spacetimePoint4 0 q_x) k.succ) ∈ W_loc
      have : (fun k : Fin 3 => (spacetimePoint4 0 q_x) k.succ) = q_x := by
        ext k; simp [spacetimePoint4]
      rw [this]; exact hqx.1
    have hvol_pos : 0 < Real.sqrt (-(g (spacetimePoint4 0 q_x)).det) :=
      Real.sqrt_pos.mpr (neg_pos.mpr (hg_loc.lorentzian _ hsp_U).det_neg)
    exact snd_eq_zero_of_mul_sum_sq_eq_zero hvol_pos hE0 j
  have hU_ext_sub_loc : stationaryCylinder4 W_ext ⊆ U_loc :=
    fun _ hq => hq.1
  have hZ_kill_ext : IsKillingField4 Z_ext g (stationaryCylinder4 W_ext) :=
    ⟨fun μ => (hZ_cd μ).mono hU_ext_sub_loc,
     fun x hx a b => hkill_of_H x (hU_ext_sub_loc hx) (hH_zero_cyl x hx) a b⟩
  have hZ_comm_ext : ∀ x ∈ stationaryCylinder4 W_ext,
      lieBracket4 stationaryVec4 Z_ext x = 0 := by
    intro x hx
    ext μ
    unfold lieBracket4 stationaryVec4 basisVec4
    simp only [Fin.sum_univ_four]
    have hp0_Z : pderiv4 0 (fun y => Z_ext y μ) x = 0 :=
      pderiv4_zero_of_time_indep
        (fun q hq t => congr_fun (hZ_time q hq t) μ) (hU_ext_sub_loc hx)
    simp [hp0_Z, pderiv4_const]
  exact ⟨W_ext, Z_ext, hW_ext_open, hq₀_ext, hW_ext_sub, hZ_kill_ext,
    fun q hq t => hZ_time q hq.1 t, hZ_comm_ext,
    fun x hx hfx => hZ_agree x (hU_ext_sub_loc hx) hfx⟩

end TruthMines.DegenerateErgoregionKillingExtension
