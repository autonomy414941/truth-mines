module

public import TruthMines.StrongCosmicCensorship.DoubleNullDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# General Even-Reflection `C⁰ ∩ W^{1,p}_{loc}` Future Horizon Extensions

General construction of future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extensions (`1 ≤ p < ∞`) across a
null horizon `{w = 0}` onto the two-sided connected domain `extHorizonDomain4 V_max` across the
entire maximal `C^∞` smooth atlas:

* Generalized double-null matrices `genDoubleNullMat4` with explicit rational unit timelike observer
  and continuous Lorentzian metric realization (`continuousLorentzianOfGenDoubleNull`).
* Smooth strictly monotone horizon coordinate re-indexings (`HorizonCoordChange4`) with automatic
  continuous/smooth inverse `V_inv` and open smooth isometric embedding `ι`.
* Distributional `W^{1,p}_{loc}` weak partial derivatives across every chart in the maximal `C^∞`
  atlas via `C^∞` reflection regularization `ρ_ε(w) = -√(w² + ε²)`, Jacobian pullback bounds, and
  monotone `L^p` envelope domination (`weakDeriv_reflectedHalfCoeff_mul_smooth`).
* Main extension criterion (`EvenReflectionExtensionSpec4`,
  `isFutureC0W1pLocExtendible4_of_evenReflection`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)

private lemma mkVec4_at_0 (a b c d : ℝ) : (mkVec4 a b c d) 0 = a := rfl
private lemma mkVec4_at_1 (a b c d : ℝ) : (mkVec4 a b c d) 1 = b := rfl
private lemma mkVec4_at_2 (a b c d : ℝ) : (mkVec4 a b c d) 2 = c := rfl
private lemma mkVec4_at_3 (a b c d : ℝ) : (mkVec4 a b c d) 3 = d := rfl

/-! ## Section 4: General Even-Reflection `C⁰ ∩ W^{1,p}_{loc}` Future Horizon Extension -/

/-- Smoothness into an open Euclidean domain `U : Opens Vec4` follows from smoothness into `Vec4`. -/
lemma contMDiff_codRestrict_opens {M : Type*} [TopologicalSpace M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [ChartedSpace H M]
    (U : TopologicalSpace.Opens Vec4) {f : M → Vec4}
    (hf : ContMDiff IM I₄ ∞ f) (hmem : ∀ x, f x ∈ U) :
    ContMDiff IM I₄ ∞ (fun x : M => (⟨f x, hmem x⟩ : U)) := by
  intro x
  let y : U := ⟨f x, hmem x⟩
  have hy_tgt : f x ∈ (chartAt Vec4 y).target :=
    (chartAt Vec4 y).map_source (mem_chart_source Vec4 y)
  have hsymm : ContMDiffAt I₄ I₄ ∞ (chartAt Vec4 y).symm (f x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hy_tgt
  have hcomp : ContMDiffAt IM I₄ ∞ ((chartAt Vec4 y).symm ∘ f) x :=
    hsymm.comp x (hf x)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hf x).continuousAt.preimage_mem_nhds
    ((chartAt Vec4 y).open_target.mem_nhds hy_tgt)] with x' hx'
  exact Subtype.ext ((chartAt Vec4 y).right_inv hx').symm

/-- Generalized `4 × 4` double-null matrix
`g = s₀ du² - 4 a du dw + f₁ dx² + f₂ dy²` allowing a non-zero `g_{uu} = s₀` component generated
by an `(u, v) ↦ (u, W_emb(u, v))` horizon coordinate change. -/
def genDoubleNullMat4 (s₀ a f₁ f₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s₀, -2 * a, 0, 0;
     -2 * a, 0, 0, 0;
     0, 0, f₁, 0;
     0, 0, 0, f₂]

lemma genDoubleNullMat4_zero (a f₁ f₂ : ℝ) :
    genDoubleNullMat4 0 a f₁ f₂ = diagDoubleNullMat4 a f₁ f₂ := rfl

lemma genDoubleNullMat4_isSymm (s₀ a f₁ f₂ : ℝ) :
    (genDoubleNullMat4 s₀ a f₁ f₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genDoubleNullMat4]

lemma matrixPair4_genDoubleNullMat4 (s₀ a f₁ f₂ : ℝ) (u v : Vec4) :
    matrixPair4 (genDoubleNullMat4 s₀ a f₁ f₂) u v =
      s₀ * (u 0 * v 0) - 2 * a * (u 0 * v 1 + u 1 * v 0) +
        f₁ * (u 2 * v 2) + f₂ * (u 3 * v 3) := by
  rw [matrixPair4_eq_bilinForm4]
  unfold bilinForm4
  simp [Fin.sum_univ_four, genDoubleNullMat4]
  ring

lemma matrixPair4_genDoubleNull_injective {s₀ a f₁ f₂ : ℝ}
    (ha : 0 < a) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    Function.Injective (matrixPair4 (genDoubleNullMat4 s₀ a f₁ f₂)) := by
  let M := genDoubleNullMat4 s₀ a f₁ f₂
  intro u₁ u₂ h
  have hdiff : ∀ v : Vec4, matrixPair4 M (u₁ - u₂) v = 0 := by
    intro v
    have hv := DFunLike.congr_fun h v
    have hsub : matrixPair4 M (u₁ - u₂) v = matrixPair4 M u₁ v - matrixPair4 M u₂ v := by
      rw [map_sub]; rfl
    rw [hsub, hv, sub_self]
  let d := u₁ - u₂
  have hd1 := hdiff (basisVec4 1)
  rw [matrixPair4_genDoubleNullMat4] at hd1
  change s₀ * (d 0 * (basisVec4 1) 0) - 2 * a * (d 0 * (basisVec4 1) 1 + d 1 * (basisVec4 1) 0) +
    f₁ * (d 2 * (basisVec4 1) 2) + f₂ * (d 3 * (basisVec4 1) 3) = 0 at hd1
  simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
    add_zero, zero_sub] at hd1
  have hd0_eq : d 0 = 0 := by nlinarith [ha, hd1]
  have hd0 := hdiff (basisVec4 0)
  rw [matrixPair4_genDoubleNullMat4] at hd0
  change s₀ * (d 0 * (basisVec4 0) 0) - 2 * a * (d 0 * (basisVec4 0) 1 + d 1 * (basisVec4 0) 0) +
    f₁ * (d 2 * (basisVec4 0) 2) + f₂ * (d 3 * (basisVec4 0) 3) = 0 at hd0
  simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
    add_zero, zero_add, hd0_eq, zero_sub] at hd0
  have hd1_eq : d 1 = 0 := by nlinarith [ha, hd0]
  have hd2 := hdiff (basisVec4 2)
  rw [matrixPair4_genDoubleNullMat4] at hd2
  change s₀ * (d 0 * (basisVec4 2) 0) - 2 * a * (d 0 * (basisVec4 2) 1 + d 1 * (basisVec4 2) 0) +
    f₁ * (d 2 * (basisVec4 2) 2) + f₂ * (d 3 * (basisVec4 2) 3) = 0 at hd2
  simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
    add_zero, sub_zero, zero_add] at hd2
  have hd2_eq : d 2 = 0 := by nlinarith [hf₁, hd2]
  have hd3 := hdiff (basisVec4 3)
  rw [matrixPair4_genDoubleNullMat4] at hd3
  change s₀ * (d 0 * (basisVec4 3) 0) - 2 * a * (d 0 * (basisVec4 3) 1 + d 1 * (basisVec4 3) 0) +
    f₁ * (d 2 * (basisVec4 3) 2) + f₂ * (d 3 * (basisVec4 3) 3) = 0 at hd3
  simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
    add_zero, sub_zero, zero_add] at hd3
  have hd3_eq : d 3 = 0 := by nlinarith [hf₂, hd3]
  ext i
  have hdi : d i = 0 := by
    fin_cases i
    · exact hd0_eq
    · exact hd1_eq
    · exact hd2_eq
    · exact hd3_eq
  change u₁ i = u₂ i
  have : u₁ i - u₂ i = 0 := hdi
  linarith

lemma matrixPair4_genDoubleNull_index_one {s₀ a f₁ f₂ : ℝ}
    (ha : 0 < a) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    ∃ t : Vec4,
      matrixPair4 (genDoubleNullMat4 s₀ a f₁ f₂) t t = -1 ∧
      ∀ u : Vec4, matrixPair4 (genDoubleNullMat4 s₀ a f₁ f₂) t u = 0 → u ≠ 0 →
        0 < matrixPair4 (genDoubleNullMat4 s₀ a f₁ f₂) u u := by
  let t : Vec4 := mkVec4 1 ((s₀ + 1) / (4 * a)) 0 0
  refine ⟨t, ?_, ?_⟩
  · rw [matrixPair4_genDoubleNullMat4]
    simp [t, mkVec4]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp [ha_ne]
    ring
  · intro u htu hu_ne
    rw [matrixPair4_genDoubleNullMat4] at htu ⊢
    simp [t, mkVec4] at htu
    have ha_ne : a ≠ 0 := ha.ne'
    have hu1_rel : 2 * a * u 1 = ((s₀ - 1) / 2) * u 0 := by
      have h1 : 4 * a * (s₀ * u 0 - 2 * a * (u 1 + (s₀ + 1) / (4 * a) * u 0)) = 0 := by
        rw [htu, mul_zero]
      have h2 : 4 * a * (s₀ * u 0 - 2 * a * (u 1 + (s₀ + 1) / (4 * a) * u 0)) =
          2 * a * ((s₀ - 1) * u 0 - 4 * a * u 1) := by
        field_simp [ha_ne]
        ring
      rw [h2] at h1
      rcases mul_eq_zero.mp h1 with h2a | hrel
      · exfalso; linarith
      · linarith
    have hquad : s₀ * (u 0 * u 0) - 2 * a * (u 0 * u 1 + u 1 * u 0) +
        f₁ * (u 2 * u 2) + f₂ * (u 3 * u 3) =
        (u 0) ^ 2 + f₁ * (u 2) ^ 2 + f₂ * (u 3) ^ 2 := by
      have hprod : 2 * a * (u 0 * u 1 + u 1 * u 0) = 2 * u 0 * (2 * a * u 1) := by ring
      rw [hprod, hu1_rel]
      ring
    rw [hquad]
    by_contra hnot_pos
    push Not at hnot_pos
    have h0_nn : 0 ≤ (u 0) ^ 2 := sq_nonneg _
    have h2_nn : 0 ≤ f₁ * (u 2) ^ 2 := mul_nonneg hf₁.le (sq_nonneg _)
    have h3_nn : 0 ≤ f₂ * (u 3) ^ 2 := mul_nonneg hf₂.le (sq_nonneg _)
    have hu0_sq : (u 0) ^ 2 = 0 := by linarith
    have hu2_sq : (u 2) ^ 2 = 0 := by nlinarith [hf₁]
    have hu3_sq : (u 3) ^ 2 = 0 := by nlinarith [hf₂]
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp hu0_sq
    have hu2 : u 2 = 0 := sq_eq_zero_iff.mp hu2_sq
    have hu3 : u 3 = 0 := sq_eq_zero_iff.mp hu3_sq
    rw [hu0, mul_zero] at hu1_rel
    have hu1 : u 1 = 0 := by nlinarith [ha, hu1_rel]
    apply hu_ne
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3

/-- Construct a `ContinuousLorentzianMetric4` on an open Euclidean domain `U : Opens Vec4` from
continuous coefficient functions `s₀, a, f₁, f₂ : U → ℝ` with `a, f₁, f₂ > 0`. -/
def continuousLorentzianOfGenDoubleNull (U : TopologicalSpace.Opens Vec4)
    (s₀ a f₁ f₂ : U → ℝ)
    (hs₀ : Continuous s₀) (ha : Continuous a) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (ha_pos : ∀ x : U, 0 < a x) (hf₁_pos : ∀ x : U, 0 < f₁ x) (hf₂_pos : ∀ x : U, 0 < f₂ x) :
    ContinuousLorentzianMetric4 U where
  form x := matrixPair4 (genDoubleNullMat4 (s₀ x) (a x) (f₁ x) (f₂ x))
  continuous_form := by
    apply open_continuous_bilinear4
    refine matrixPair4.continuous.comp (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [genDoubleNullMat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · exact hs₀
    · exact continuous_const.mul ha
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul ha
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hf₁
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hf₂
  symmetric x u v := by
    change matrixPair4 _ u v = matrixPair4 _ v u
    rw [matrixPair4_genDoubleNullMat4, matrixPair4_genDoubleNullMat4]
    ring
  nondegenerate x :=
    matrixPair4_genDoubleNull_injective (ha_pos x) (hf₁_pos x) (hf₂_pos x)
  index_one x :=
    matrixPair4_genDoubleNull_index_one (ha_pos x) (hf₁_pos x) (hf₂_pos x)

/-- Smooth strictly monotone horizon coordinate re-indexing `(u, v) ↦ (u, W_emb u v)` mapping
`(-1, +∞)_u × [-1, 0]_v` bijectively onto `(-1, +∞)_u × [-V_max, 0]_w`, together with its
automatic continuous/smooth inverse `V_inv` and smooth open embedding
`ι : futureHorizonDomain4 → extHorizonDomain4 V_max`. -/
structure HorizonCoordChange4 (V_max : ℝ) where
  hV_max : 0 < V_max
  W_emb : ℝ → ℝ → ℝ
  hW_cont : ContinuousOn (fun q : ℝ × ℝ => W_emb q.1 q.2)
    (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0)
  hW_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => W_emb q.1 q.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hW_bot : ∀ u : ℝ, -1 < u → W_emb u (-1) = -V_max
  hW_top : ∀ u : ℝ, -1 < u → W_emb u 0 = 0
  hW_deriv_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < deriv (W_emb u) v

namespace HorizonCoordChange4

lemma continuousOn_u {V_max : ℝ} (C : HorizonCoordChange4 V_max) {u : ℝ} (hu : -1 < u) :
    ContinuousOn (C.W_emb u) (Set.Icc (-1) 0) :=
  C.hW_cont.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hv => ⟨hu, hv⟩)

lemma contDiffOn_u {V_max : ℝ} (C : HorizonCoordChange4 V_max) {u : ℝ} (hu : -1 < u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (C.W_emb u) (Set.Ioo (-1) 0) :=
  C.hW_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hv => ⟨hu, hv⟩)

lemma contDiffOn_v {V_max : ℝ} (C : HorizonCoordChange4 V_max) {v : ℝ}
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => C.W_emb t v) (Set.Ioi (-1)) :=
  C.hW_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _t ht => ⟨ht, hv⟩)

lemma strictMonoOn_u {V_max : ℝ} (C : HorizonCoordChange4 V_max) {u : ℝ} (hu : -1 < u) :
    StrictMonoOn (C.W_emb u) (Set.Icc (-1) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 0) (C.continuousOn_u hu) ?_
  intro v hv
  rw [interior_Icc] at hv
  exact C.hW_deriv_pos u hu v hv

lemma mem_Icc_of_mem_Icc {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    C.W_emb u v ∈ Set.Icc (-V_max) 0 := by
  have hmono := (C.strictMonoOn_u hu).monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← C.hW_bot u hu]
    exact hmono ⟨le_rfl, by norm_num⟩ hv hv.1
  · rw [← C.hW_top u hu]
    exact hmono hv ⟨by norm_num, le_rfl⟩ hv.2

lemma mem_Ioo_of_mem_Ioo {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    C.W_emb u v ∈ Set.Ioo (-V_max) 0 := by
  have hsm := C.strictMonoOn_u hu
  refine ⟨?_, ?_⟩
  · rw [← C.hW_bot u hu]
    exact hsm ⟨le_rfl, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩ hv.1
  · rw [← C.hW_top u hu]
    exact hsm ⟨hv.1.le, hv.2.le⟩ ⟨by norm_num, le_rfl⟩ hv.2

lemma exists_v_Icc {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Icc (-V_max) 0) :
    ∃ v ∈ Set.Icc (-1 : ℝ) 0, C.W_emb u v = w := by
  have hivt : Set.Icc (C.W_emb u (-1)) (C.W_emb u 0) ⊆ C.W_emb u '' Set.Icc (-1) 0 :=
    intermediate_value_Icc (by norm_num) (C.continuousOn_u hu)
  rw [C.hW_bot u hu, C.hW_top u hu] at hivt
  exact hivt hw

/-- Inverse horizon coordinate `V_inv u w ∈ [-1, 0]` solving `W_emb u (V_inv u w) = w` for
`u > -1` and `w ∈ [-V_max, 0]`. -/
def V_inv {V_max : ℝ} (C : HorizonCoordChange4 V_max) (u w : ℝ) : ℝ :=
  if h : -1 < u ∧ w ∈ Set.Icc (-V_max) 0 then
    Classical.choose (C.exists_v_Icc h.1 h.2)
  else 0

lemma V_inv_mem_Icc {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Icc (-V_max) 0) :
    C.V_inv u w ∈ Set.Icc (-1 : ℝ) 0 := by
  have h : -1 < u ∧ w ∈ Set.Icc (-V_max) 0 := ⟨hu, hw⟩
  simp only [V_inv, h]
  exact (Classical.choose_spec (C.exists_v_Icc h.1 h.2)).1

lemma W_emb_V_inv {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Icc (-V_max) 0) :
    C.W_emb u (C.V_inv u w) = w := by
  have h : -1 < u ∧ w ∈ Set.Icc (-V_max) 0 := ⟨hu, hw⟩
  simp only [V_inv, h]
  exact (Classical.choose_spec (C.exists_v_Icc h.1 h.2)).2

lemma V_inv_W_emb {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    C.V_inv u (C.W_emb u v) = v := by
  have hw := C.mem_Icc_of_mem_Icc hu hv
  exact (C.strictMonoOn_u hu).injOn (C.V_inv_mem_Icc hu hw) hv (C.W_emb_V_inv hu hw)

lemma V_inv_bot {V_max : ℝ} (C : HorizonCoordChange4 V_max) {u : ℝ} (hu : -1 < u) :
    C.V_inv u (-V_max) = -1 := by
  have := C.V_inv_W_emb hu (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) 0)
  rwa [C.hW_bot u hu] at this

lemma V_inv_top {V_max : ℝ} (C : HorizonCoordChange4 V_max) {u : ℝ} (hu : -1 < u) :
    C.V_inv u 0 = 0 := by
  have := C.V_inv_W_emb hu (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0)
  rwa [C.hW_top u hu] at this

lemma V_inv_mem_Ioo {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Ioo (-V_max) 0) :
    C.V_inv u w ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hmem := C.V_inv_mem_Icc hu ⟨hw.1.le, hw.2.le⟩
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro heq
    have := C.W_emb_V_inv hu ⟨hw.1.le, hw.2.le⟩
    rw [← heq, C.hW_bot u hu] at this
    exact hw.1.ne this
  · intro heq
    have := C.W_emb_V_inv hu ⟨hw.1.le, hw.2.le⟩
    rw [heq, C.hW_top u hu] at this
    exact hw.2.ne this.symm

/-- Continuity of `(u, w) ↦ C.V_inv u w` up to both boundaries `w = -V_max` and `w = 0`. -/
lemma continuousOn_V_inv {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    ContinuousOn (fun q : ℝ × ℝ => C.V_inv q.1 q.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-V_max) 0) := by
  intro q₀ hq₀
  rcases q₀ with ⟨u₀, w₀⟩
  rcases hq₀ with ⟨hu₀, hw₀⟩
  change -1 < u₀ at hu₀
  change w₀ ∈ Set.Icc (-V_max) 0 at hw₀
  let u₁ : ℝ := (u₀ + (-1)) / 2
  let u₂ : ℝ := u₀ + 1
  have hu₁ : -1 < u₁ := by dsimp [u₁]; linarith
  have hu₁₀ : u₁ < u₀ := by dsimp [u₁]; linarith
  have hu₀₂ : u₀ < u₂ := by dsimp [u₂]; linarith
  let K_dom : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
  let K_cod : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-V_max) 0
  have hK_dom_comp : IsCompact K_dom := isCompact_Icc.prod isCompact_Icc
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, C.W_emb p.1 p.2)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, C.V_inv q.1 q.2)
  have hΦ_cont : ContinuousOn Φ K_dom :=
    continuousOn_fst.prodMk
      (C.hW_cont.mono fun p hp => ⟨lt_of_lt_of_le hu₁ hp.1.1, hp.2⟩)
  have hΨ_maps : Set.MapsTo Ψ K_cod K_dom := fun q hq =>
    ⟨hq.1, C.V_inv_mem_Icc (lt_of_lt_of_le hu₁ hq.1.1) hq.2⟩
  have hΦΨ : ∀ q ∈ K_cod, Φ (Ψ q) = q := fun q hq =>
    Prod.ext rfl (C.W_emb_V_inv (lt_of_lt_of_le hu₁ hq.1.1) hq.2)
  have hΨΦ : ∀ p ∈ K_dom, Ψ (Φ p) = p := fun p hp =>
    Prod.ext rfl (C.V_inv_W_emb (lt_of_lt_of_le hu₁ hp.1.1) hp.2)
  have hΨ_cont_K : ContinuousOn Ψ K_cod := by
    rw [continuousOn_iff_isClosed]
    intro S hS
    refine ⟨Φ '' (S ∩ K_dom), (hK_dom_comp.inter_left hS).image_of_continuousOn
      (hΦ_cont.mono Set.inter_subset_right) |>.isClosed, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hqS, hqK⟩
      exact ⟨⟨Ψ q, ⟨hqS, hΨ_maps hqK⟩, hΦΨ q hqK⟩, hqK⟩
    · rintro ⟨⟨p, ⟨hpS, hpK⟩, rfl⟩, hqK⟩
      rw [hΨΦ p hpK]
      exact ⟨hpS, hqK⟩
  have hΨ_snd : ContinuousOn (fun q : ℝ × ℝ => C.V_inv q.1 q.2) K_cod :=
    continuous_snd.comp_continuousOn hΨ_cont_K
  have hnhds : K_cod ∈ 𝓝[Set.Ioi (-1) ×ˢ Set.Icc (-V_max) 0] (u₀, w₀) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo u₁ u₂ ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨hu₁₀, hu₀₂⟩, trivial⟩, ?_⟩
    rintro ⟨u, w⟩ ⟨⟨hu_in, _⟩, ⟨_, hw_in⟩⟩
    exact ⟨⟨hu_in.1.le, hu_in.2.le⟩, hw_in⟩
  exact (hΨ_snd (u₀, w₀) ⟨⟨hu₁₀.le, hu₀₂.le⟩, hw₀⟩).mono_of_mem_nhdsWithin hnhds

/-- Two-dimensional upper-triangular linear equivalence `(du, dv) ↦ (du, a * du + b * dv)`
(`b ≠ 0`) for the inverse function theorem on `(u, v) ↦ (u, W_emb u v)`. -/
private def upperTriCLE2 (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun p => (p.1, a * p.1 + b * p.2)
      map_add' := fun p q => Prod.ext rfl (by dsimp; ring)
      map_smul' := fun c p => Prod.ext (by simp) (by dsimp; ring)
      invFun := fun q => (q.1, (q.2 - a * q.1) / b)
      left_inv := fun p => by
        ext
        · rfl
        · dsimp; field_simp [hb]; ring
      right_inv := fun q => by
        ext
        · rfl
        · dsimp; field_simp [hb]; ring }
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)

/-- Smoothness (`C^∞`) of `(u, w) ↦ C.V_inv u w` on the interior
`(-1, +∞)_u × (-V_max, 0)_w`. -/
lemma contDiffOn_V_inv {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => C.V_inv q.1 q.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-V_max) 0) := by
  have hU_dom : IsOpen (Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 0) :=
    isOpen_Ioi.prod isOpen_Ioo
  have hU_cod : IsOpen (Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-V_max) 0) :=
    isOpen_Ioi.prod isOpen_Ioo
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, C.W_emb p.1 p.2)
  intro q₀ hq₀
  rcases q₀ with ⟨u₀, w₀⟩
  rcases hq₀ with ⟨hu₀, hw₀⟩
  change -1 < u₀ at hu₀
  change w₀ ∈ Set.Ioo (-V_max) 0 at hw₀
  let v₀ : ℝ := C.V_inv u₀ w₀
  have hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0 := C.V_inv_mem_Ioo hu₀ hw₀
  have hΦ_p₀ : Φ (u₀, v₀) = (u₀, w₀) :=
    Prod.ext rfl (C.W_emb_V_inv hu₀ ⟨hw₀.1.le, hw₀.2.le⟩)
  have hW_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u₀, v₀) :=
    C.hW_smooth.contDiffAt (hU_dom.mem_nhds (show (u₀, v₀) ∈ _ from ⟨hu₀, hv₀⟩))
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ (u₀, v₀) :=
    contDiffAt_fst.prodMk hW_cd
  have hW_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u₀, v₀) :=
    hW_cd.differentiableAt (by simp)
  let L_W := fderiv ℝ (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u₀, v₀)
  have hb_eq : deriv (C.W_emb u₀) v₀ = L_W (0, 1) := by
    have hc : HasDerivAt (fun s : ℝ => (u₀, s)) (0, 1) v₀ :=
      (hasDerivAt_const v₀ u₀).prodMk (hasDerivAt_id v₀)
    have hcomp := hW_diff.hasFDerivAt.comp_hasDerivAt v₀ hc
    change HasDerivAt (C.W_emb u₀) (L_W (0, 1)) v₀ at hcomp
    exact hcomp.deriv
  have hb_pos : 0 < L_W (0, 1) := hb_eq ▸ C.hW_deriv_pos u₀ hu₀ v₀ hv₀
  let e_lin := upperTriCLE2 (L_W (1, 0)) (L_W (0, 1)) hb_pos.ne'
  have hLW_eq : ∀ d : ℝ × ℝ, L_W d = L_W (1, 0) * d.1 + L_W (0, 1) * d.2 := by
    intro d
    have hd : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul]
    simp [smul_eq_mul, mul_comm]
  have hΦ_fderiv : HasFDerivAt Φ (e_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u₀, v₀) := by
    have hraw : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L_W) (u₀, v₀) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀))).prodMk hW_diff.hasFDerivAt
    have hlin : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L_W = (e_lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
      apply ContinuousLinearMap.ext
      intro d
      exact Prod.ext rfl (hLW_eq d)
    rwa [hlin] at hraw
  let loc_oph := hΦ_cd.toOpenPartialHomeomorph Φ (f' := e_lin) hΦ_fderiv (by simp)
  have hloc_coe : (loc_oph : ℝ × ℝ → ℝ × ℝ) = Φ :=
    ContDiffAt.toOpenPartialHomeomorph_coe hΦ_cd hΦ_fderiv (by simp)
  have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (hΦ_cd.localInverse hΦ_fderiv (by simp)) (Φ (u₀, v₀)) :=
    hΦ_cd.to_localInverse hΦ_fderiv (by simp)
  rw [hΦ_p₀] at hinv_cd
  have hp₀_src : (u₀, v₀) ∈ loc_oph.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_cd hΦ_fderiv (by simp)
  have hq₀_tgt : (u₀, w₀) ∈ loc_oph.target := by
    rw [← hΦ_p₀, ← hloc_coe]
    exact loc_oph.map_source hp₀_src
  let S_good : Set (ℝ × ℝ) := loc_oph.source ∩ (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  have hS_open : IsOpen S_good := loc_oph.open_source.inter hU_dom
  have hp₀_good : (u₀, v₀) ∈ S_good := ⟨hp₀_src, hu₀, hv₀⟩
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, C.V_inv q.1 q.2)
  have hΨ_contAt : ContinuousAt Ψ (u₀, w₀) :=
    continuousAt_fst.prodMk
      ((C.continuousOn_V_inv.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)).continuousAt
        (hU_cod.mem_nhds (show (u₀, w₀) ∈ _ from ⟨hu₀, hw₀⟩)))
  have hΨ_p₀ : Ψ (u₀, w₀) = (u₀, v₀) := rfl
  have hev_eq : (fun q : ℝ × ℝ => C.V_inv q.1 q.2) =ᶠ[𝓝 (u₀, w₀)]
      (fun q : ℝ × ℝ => (hΦ_cd.localInverse hΦ_fderiv (by simp) q).2) := by
    have h1 : loc_oph.target ∈ 𝓝 (u₀, w₀) := loc_oph.open_target.mem_nhds hq₀_tgt
    have h2 : Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-V_max) 0 ∈ 𝓝 (u₀, w₀) :=
      hU_cod.mem_nhds (show (u₀, w₀) ∈ _ from ⟨hu₀, hw₀⟩)
    have h3 : Ψ ⁻¹' S_good ∈ 𝓝 (u₀, w₀) :=
      hΨ_contAt.preimage_mem_nhds (hΨ_p₀.symm ▸ hS_open.mem_nhds hp₀_good)
    filter_upwards [h1, h2, h3] with q hq_tgt hq_cod hq_Ψ
    have hloc_src : loc_oph.symm q ∈ loc_oph.source := loc_oph.map_target hq_tgt
    have hΦ_loc : Φ (loc_oph.symm q) = q := by
      have : loc_oph (loc_oph.symm q) = q := loc_oph.right_inv hq_tgt
      rwa [hloc_coe] at this
    have hΦ_Ψ : Φ (Ψ q) = q :=
      Prod.ext rfl (C.W_emb_V_inv hq_cod.1 ⟨hq_cod.2.1.le, hq_cod.2.2.le⟩)
    have heq_pair : Ψ q = loc_oph.symm q := by
      apply loc_oph.injOn hq_Ψ.1 hloc_src
      rw [hloc_coe]
      exact hΦ_Ψ.trans hΦ_loc.symm
    exact congrArg Prod.snd heq_pair
  have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => C.V_inv q.1 q.2) (u₀, w₀) :=
    (contDiffAt_snd.comp (u₀, w₀) hinv_cd).congr_of_eventuallyEq hev_eq
  exact hcd_at.contDiffWithinAt

lemma deriv_V_inv_w {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Ioo (-V_max) 0) :
    deriv (C.V_inv u) w = 1 / deriv (C.W_emb u) (C.V_inv u w) := by
  have hv : C.V_inv u w ∈ Set.Ioo (-1 : ℝ) 0 := C.V_inv_mem_Ioo hu hw
  have hV_diff : DifferentiableAt ℝ (C.V_inv u) w :=
    ((C.contDiffOn_V_inv.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun s hs => ⟨hu, hs⟩)).contDiffAt (isOpen_Ioo.mem_nhds hw)).differentiableAt (by simp)
  have hW_diff : DifferentiableAt ℝ (C.W_emb u) (C.V_inv u w) :=
    ((C.contDiffOn_u hu).contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp)
  have hcomp : HasDerivAt (fun s => C.W_emb u (C.V_inv u s))
      (deriv (C.W_emb u) (C.V_inv u w) * deriv (C.V_inv u) w) w :=
    hW_diff.hasDerivAt.comp w hV_diff.hasDerivAt
  have hev : (fun s => C.W_emb u (C.V_inv u s)) =ᶠ[𝓝 w] (fun s => s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with s hs
    exact C.W_emb_V_inv hu ⟨hs.1.le, hs.2.le⟩
  have hid : deriv (fun s => C.W_emb u (C.V_inv u s)) w = 1 := by
    rw [hev.deriv_eq, deriv_id'']
  rw [hcomp.deriv] at hid
  have hpos := C.hW_deriv_pos u hu (C.V_inv u w) hv
  rw [eq_div_iff hpos.ne', mul_comm]
  exact hid

lemma deriv_V_inv_u {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Ioo (-V_max) 0) :
    deriv (fun t => C.V_inv t w) u =
      -deriv (fun t => C.W_emb t (C.V_inv u w)) u /
        deriv (C.W_emb u) (C.V_inv u w) := by
  let v₀ := C.V_inv u w
  have hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0 := C.V_inv_mem_Ioo hu hw
  have hW_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u, v₀) :=
    (C.hW_smooth.contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds (show (u, v₀) ∈ _ from ⟨hu, hv₀⟩))).differentiableAt
      (by simp)
  have hVu_diff : DifferentiableAt ℝ (fun t => C.V_inv t w) u :=
    ((C.contDiffOn_V_inv.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _t ht => ⟨ht, hw⟩)).contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by simp)
  let L_W := fderiv ℝ (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u, v₀)
  have ha_eq : deriv (fun t => C.W_emb t v₀) u = L_W (1, 0) := by
    have h1 := hW_diff.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u v₀))
    change HasDerivAt (fun t => C.W_emb t v₀) (L_W (1, 0)) u at h1
    exact h1.deriv
  have hb_eq : deriv (C.W_emb u) v₀ = L_W (0, 1) := by
    have h2 := hW_diff.hasFDerivAt.comp_hasDerivAt v₀
      ((hasDerivAt_const v₀ u).prodMk (hasDerivAt_id v₀))
    change HasDerivAt (C.W_emb u) (L_W (0, 1)) v₀ at h2
    exact h2.deriv
  have hcurve : HasDerivAt (fun t : ℝ => (t, C.V_inv t w))
      (1, deriv (fun t => C.V_inv t w) u) u :=
    (hasDerivAt_id u).prodMk hVu_diff.hasDerivAt
  have hcomp : HasDerivAt (fun t => C.W_emb t (C.V_inv t w))
      (L_W (1, deriv (fun t => C.V_inv t w) u)) u := by
    have hc := hW_diff.hasFDerivAt.comp_hasDerivAt u hcurve
    change HasDerivAt (fun t => C.W_emb t (C.V_inv t w))
      (L_W (1, deriv (fun t => C.V_inv t w) u)) u at hc
    exact hc
  have hev : (fun t : ℝ => C.W_emb t (C.V_inv t w)) =ᶠ[𝓝 u] fun _ => w := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact C.W_emb_V_inv ht ⟨hw.1.le, hw.2.le⟩
  have h0 : deriv (fun t : ℝ => C.W_emb t (C.V_inv t w)) u = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [hcomp.deriv] at h0
  have hsplit : ((1 : ℝ), deriv (fun t => C.V_inv t w) u) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (deriv (fun t => C.V_inv t w) u) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul] at h0
  simp only [smul_eq_mul, one_mul] at h0
  rw [← ha_eq, ← hb_eq] at h0
  have hpos := C.hW_deriv_pos u hu v₀ hv₀
  rw [eq_div_iff hpos.ne']
  linarith

/-- Smooth horizon coordinate embedding `ι : futureHorizonDomain4 → extHorizonDomain4 V_max`
defined by `(u, v, x, y) ↦ (u, W_emb u v, x, y)`. -/
def embVec {V_max : ℝ} (C : HorizonCoordChange4 V_max) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (C.W_emb (z 0) (z 1)) (z 2) (z 3)

lemma embVec_mem_ext {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    {z : Vec4} (hz : z ∈ futureHorizonDomain4) :
    C.embVec z ∈ extHorizonDomain4 V_max := by
  have hw := C.mem_Ioo_of_mem_Ioo hz.1 ⟨hz.2.1, hz.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [embVec, mkVec4] using hz.1
  · simpa [embVec, mkVec4] using hw.1
  · simpa [embVec, mkVec4] using lt_trans hw.2 C.hV_max

def ι {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    (x : futureHorizonDomain4) : extHorizonDomain4 V_max :=
  ⟨C.embVec (x : Vec4), C.embVec_mem_ext x.2⟩

lemma contDiffOn_embVec {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    ContDiffOn ℝ (⊤ : ℕ∞) C.embVec (futureHorizonDomain4 : Set Vec4) := by
  have hW_vec : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => C.W_emb (z 0) (z 1))
      (futureHorizonDomain4 : Set Vec4) :=
    C.hW_smooth.comp DiagDoubleNullData4.uvProj_contDiff.contDiffOn
      DiagDoubleNullData4.mapsTo_uvProj
  have hsum : C.embVec = fun z : Vec4 =>
      z 0 • basisVec4 0 + C.W_emb (z 0) (z 1) • basisVec4 1 +
        z 2 • basisVec4 2 + z 3 • basisVec4 3 := by
    ext z i
    fin_cases i <;> simp [embVec, mkVec4, basisVec4_apply]
  rw [hsum]
  exact (((((coordCLM4 0).contDiff.contDiffOn).smul contDiffOn_const).add
    (hW_vec.smul contDiffOn_const)).add
    (((coordCLM4 2).contDiff.contDiffOn).smul contDiffOn_const)).add
    (((coordCLM4 3).contDiff.contDiffOn).smul contDiffOn_const)

lemma contMDiff_ι {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    ContMDiff I₄ I₄ ∞ C.ι := by
  have hval : ContMDiff I₄ I₄ ∞ (fun x : futureHorizonDomain4 => C.embVec (x : Vec4)) := by
    intro x
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) C.embVec (x : Vec4) :=
      C.contDiffOn_embVec.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds x.2)
    exact hcd.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
  exact contMDiff_codRestrict_opens (extHorizonDomain4 V_max) hval (fun x => C.embVec_mem_ext x.2)

lemma injective_ι {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    Function.Injective C.ι := by
  intro x y hxy
  have hval : C.embVec (x : Vec4) = C.embVec (y : Vec4) := congrArg Subtype.val hxy
  have h0 : (x : Vec4) 0 = (y : Vec4) 0 := by
    have := congrArg (fun v : Vec4 => v 0) hval
    simpa [embVec, mkVec4] using this
  have h2 : (x : Vec4) 2 = (y : Vec4) 2 := by
    have := congrArg (fun v : Vec4 => v 2) hval
    simpa [embVec, mkVec4] using this
  have h3 : (x : Vec4) 3 = (y : Vec4) 3 := by
    have := congrArg (fun v : Vec4 => v 3) hval
    simpa [embVec, mkVec4] using this
  have h1_w : C.W_emb ((x : Vec4) 0) ((x : Vec4) 1) =
      C.W_emb ((x : Vec4) 0) ((y : Vec4) 1) := by
    have := congrArg (fun v : Vec4 => v 1) hval
    change C.W_emb ((x : Vec4) 0) ((x : Vec4) 1) =
      C.W_emb ((y : Vec4) 0) ((y : Vec4) 1) at this
    rwa [← h0] at this
  have h1 : (x : Vec4) 1 = (y : Vec4) 1 :=
    (C.strictMonoOn_u x.2.1).injOn
      ⟨x.2.2.1.le, x.2.2.2.le⟩ ⟨y.2.2.1.le, y.2.2.2.le⟩ h1_w
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma range_ι {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    Set.range C.ι = {z : extHorizonDomain4 V_max | (z : Vec4) 1 < 0} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hw := C.mem_Ioo_of_mem_Ioo x.2.1 ⟨x.2.2.1, x.2.2.2⟩
    simpa [ι, embVec, mkVec4] using hw.2
  · intro hz1
    have hu : -1 < (z : Vec4) 0 := z.2.1
    have hw : (z : Vec4) 1 ∈ Set.Ioo (-V_max) 0 := ⟨z.2.2.1, hz1⟩
    let v := C.V_inv ((z : Vec4) 0) ((z : Vec4) 1)
    have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := C.V_inv_mem_Ioo hu hw
    let x : futureHorizonDomain4 :=
      ⟨mkVec4 ((z : Vec4) 0) v ((z : Vec4) 2) ((z : Vec4) 3), by
        refine ⟨?_, ?_, ?_⟩
        · simpa [mkVec4] using hu
        · simpa [mkVec4] using hv.1
        · simpa [mkVec4] using hv.2⟩
    refine ⟨x, ?_⟩
    ext i
    fin_cases i <;> simp [ι, embVec, x, mkVec4]
    exact C.W_emb_V_inv hu ⟨hw.1.le, hw.2.le⟩

lemma proper_range_ι {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    Set.range C.ι ≠ Set.univ := by
  intro hall
  let z₀ : extHorizonDomain4 V_max :=
    ⟨mkVec4 0 0 0 0, by simp [extHorizonDomain4, mkVec4, C.hV_max]⟩
  have hz₀ : z₀ ∈ Set.range C.ι := hall ▸ Set.mem_univ z₀
  rw [C.range_ι] at hz₀
  simp [z₀, mkVec4] at hz₀

lemma isOpenMap_ι {V_max : ℝ} (C : HorizonCoordChange4 V_max) :
    IsOpenMap C.ι := by
  intro O hO
  obtain ⟨U_vec, hU_open, rfl⟩ := isOpen_induced_iff.mp hO
  let invVec : Vec4 → Vec4 := fun z =>
    mkVec4 (z 0) (C.V_inv (z 0) (z 1)) (z 2) (z 3)
  let W_neg : Set Vec4 := {z : Vec4 | -1 < z 0 ∧ -V_max < z 1 ∧ z 1 < 0}
  have hW_open : IsOpen W_neg := by
    have c0 : Continuous fun z : Vec4 => z 0 := coordCLM4 0 |>.continuous
    have c1 : Continuous fun z : Vec4 => z 1 := coordCLM4 1 |>.continuous
    exact (isOpen_lt continuous_const c0).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))
  have hinv_cont : ContinuousOn invVec W_neg := by
    have hV_vec : ContinuousOn (fun z : Vec4 => C.V_inv (z 0) (z 1)) W_neg :=
      (C.continuousOn_V_inv.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self)).comp
        (((coordCLM4 0).continuous.prodMk (coordCLM4 1).continuous).continuousOn)
        (fun z hz => ⟨hz.1, hz.2.1, hz.2.2⟩)
    have hsum : invVec = fun z : Vec4 =>
        z 0 • basisVec4 0 + C.V_inv (z 0) (z 1) • basisVec4 1 +
          z 2 • basisVec4 2 + z 3 • basisVec4 3 := by
      ext z i
      fin_cases i <;> simp [invVec, mkVec4, basisVec4_apply]
    rw [hsum]
    exact (((((coordCLM4 0).continuous.continuousOn).smul continuousOn_const).add
      (hV_vec.smul continuousOn_const)).add
      (((coordCLM4 2).continuous.continuousOn).smul continuousOn_const)).add
      (((coordCLM4 3).continuous.continuousOn).smul continuousOn_const)
  have himg_open_vec : IsOpen (W_neg ∩ invVec ⁻¹' U_vec) :=
    hinv_cont.isOpen_inter_preimage hW_open hU_open
  rw [isOpen_induced_iff]
  refine ⟨W_neg ∩ invVec ⁻¹' U_vec, himg_open_vec, ?_⟩
  ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hzW, hzU⟩
    have hv : C.V_inv ((z : Vec4) 0) ((z : Vec4) 1) ∈ Set.Ioo (-1 : ℝ) 0 :=
      C.V_inv_mem_Ioo hzW.1 ⟨hzW.2.1, hzW.2.2⟩
    let x : futureHorizonDomain4 := ⟨invVec (z : Vec4), by
      refine ⟨?_, ?_, ?_⟩
      · simpa [invVec, mkVec4] using hzW.1
      · simpa [invVec, mkVec4] using hv.1
      · simpa [invVec, mkVec4] using hv.2⟩
    refine ⟨x, hzU, ?_⟩
    ext i
    fin_cases i <;> simp [ι, embVec, x, invVec, mkVec4]
    exact C.W_emb_V_inv hzW.1 ⟨hzW.2.1.le, hzW.2.2.le⟩
  · rintro ⟨x, hxU, rfl⟩
    have hw := C.mem_Ioo_of_mem_Ioo x.2.1 ⟨x.2.2.1, x.2.2.2⟩
    have hzW : C.embVec (x : Vec4) ∈ W_neg := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [embVec, mkVec4] using x.2.1
      · simpa [embVec, mkVec4] using hw.1
      · simpa [embVec, mkVec4] using hw.2
    have hinv_eq : invVec (C.embVec (x : Vec4)) = (x : Vec4) := by
      ext i
      fin_cases i <;> simp [invVec, embVec, mkVec4]
      exact C.V_inv_W_emb x.2.1 ⟨x.2.2.1.le, x.2.2.2.le⟩
    exact ⟨hzW, hinv_eq.symm ▸ hxU⟩

lemma mfderiv_ι_apply {V_max : ℝ} (C : HorizonCoordChange4 V_max)
    (x : futureHorizonDomain4) (X : TangentSpace I₄ x) :
    (show Vec4 from mfderiv I₄ I₄ C.ι x X) =
      mkVec4 ((show Vec4 from X) 0)
        (deriv (fun t => C.W_emb t ((x : Vec4) 1)) ((x : Vec4) 0) * (show Vec4 from X) 0 +
          deriv (C.W_emb ((x : Vec4) 0)) ((x : Vec4) 1) * (show Vec4 from X) 1)
        ((show Vec4 from X) 2) ((show Vec4 from X) 3) := by
  have hsub_ext : MDifferentiableAt I₄ I₄
      (fun z : extHorizonDomain4 V_max => (z : Vec4)) (C.ι x) :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hι_md : MDifferentiableAt I₄ I₄ C.ι x :=
    C.contMDiff_ι.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp1 := DFunLike.congr_fun (mfderiv_comp x hsub_ext hι_md) X
  have hid_ext : mfderiv I₄ I₄ (fun z : extHorizonDomain4 V_max => (z : Vec4)) (C.ι x) =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := C.ι x)
  change mfderiv I₄ I₄ ((fun z : extHorizonDomain4 V_max => (z : Vec4)) ∘ C.ι) x X =
    (mfderiv I₄ I₄ (fun z : extHorizonDomain4 V_max => (z : Vec4)) (C.ι x))
      (mfderiv I₄ I₄ C.ι x X) at hcomp1
  rw [hid_ext] at hcomp1
  have hemb_diff : DifferentiableAt ℝ C.embVec (x : Vec4) :=
    (C.contDiffOn_embVec.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have hsub_fut : MDifferentiableAt I₄ I₄ (fun y : futureHorizonDomain4 => (y : Vec4)) x :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp2 := DFunLike.congr_fun (mfderiv_comp x hemb_diff.mdifferentiableAt hsub_fut) X
  have hid_fut : mfderiv I₄ I₄ (fun y : futureHorizonDomain4 => (y : Vec4)) x =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := x)
  change mfderiv I₄ I₄ (C.embVec ∘ fun y : futureHorizonDomain4 => (y : Vec4)) x X =
    (mfderiv I₄ I₄ C.embVec (x : Vec4))
      ((mfderiv I₄ I₄ (fun y : futureHorizonDomain4 => (y : Vec4)) x) X) at hcomp2
  rw [hid_fut, mfderiv_eq_fderiv] at hcomp2
  have hfd_X : (show Vec4 from mfderiv I₄ I₄ C.ι x X) =
      fderiv ℝ C.embVec (x : Vec4) (show Vec4 from X) :=
    hcomp1.symm.trans hcomp2
  rw [hfd_X]
  let u₀ := (x : Vec4) 0
  let v₀ := (x : Vec4) 1
  have hu₀ : -1 < u₀ := x.2.1
  have hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨x.2.2.1, x.2.2.2⟩
  have hW_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u₀, v₀) :=
    (C.hW_smooth.contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds (show (u₀, v₀) ∈ _ from ⟨hu₀, hv₀⟩))).differentiableAt
      (by simp)
  let L_W := fderiv ℝ (fun p : ℝ × ℝ => C.W_emb p.1 p.2) (u₀, v₀)
  have ha_eq : deriv (fun t => C.W_emb t v₀) u₀ = L_W (1, 0) := by
    have h1 := hW_diff.hasFDerivAt.comp_hasDerivAt u₀
      ((hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ v₀))
    change HasDerivAt (fun t => C.W_emb t v₀) (L_W (1, 0)) u₀ at h1
    exact h1.deriv
  have hb_eq : deriv (C.W_emb u₀) v₀ = L_W (0, 1) := by
    have h2 := hW_diff.hasFDerivAt.comp_hasDerivAt v₀
      ((hasDerivAt_const v₀ u₀).prodMk (hasDerivAt_id v₀))
    change HasDerivAt (C.W_emb u₀) (L_W (0, 1)) v₀ at h2
    exact h2.deriv
  have hW_vec_fderiv : HasFDerivAt (fun z : Vec4 => C.W_emb (z 0) (z 1))
      (L_W.comp ((coordCLM4 0).prod (coordCLM4 1))) (x : Vec4) := by
    have hc := hW_diff.hasFDerivAt.comp (x : Vec4)
      ((coordCLM4 0).hasFDerivAt.prodMk (coordCLM4 1).hasFDerivAt)
    exact hc
  have hci : ∀ i : Fin 4, HasFDerivAt (fun z : Vec4 => C.embVec z i)
      ((coordCLM4 i).comp (fderiv ℝ C.embVec (x : Vec4))) (x : Vec4) :=
    fun i => (coordCLM4 i).hasFDerivAt.comp (x : Vec4) hemb_diff.hasFDerivAt
  ext i
  fin_cases i
  · have h0 := hci 0
    have hfn : (fun z : Vec4 => C.embVec z 0) = (coordCLM4 0 : Vec4 → ℝ) := by
      ext z; simp [embVec, mkVec4]
    rw [hfn] at h0
    have := DFunLike.congr_fun (h0.unique (coordCLM4 0).hasFDerivAt) (show Vec4 from X)
    simpa [mkVec4] using this
  · have h1_fd := hci 1
    have hfn : (fun z : Vec4 => C.embVec z 1) = (fun z : Vec4 => C.W_emb (z 0) (z 1)) := by
      ext z; simp [embVec, mkVec4]
    rw [hfn] at h1_fd
    have h1 := DFunLike.congr_fun (h1_fd.unique hW_vec_fderiv) (show Vec4 from X)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      coordCLM4_apply, Fin.isValue] at h1
    change ((fderiv ℝ C.embVec (x : Vec4)) (show Vec4 from X)) 1 = _
    rw [h1]
    have hsplit : (((show Vec4 from X) 0), ((show Vec4 from X) 1)) =
        ((show Vec4 from X) 0) • ((1 : ℝ), (0 : ℝ)) +
          ((show Vec4 from X) 1) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, ← ha_eq, ← hb_eq]
    change X.ofLp 0 * deriv (fun t => C.W_emb t v₀) u₀ + X.ofLp 1 * deriv (C.W_emb u₀) v₀ =
      deriv (fun t => C.W_emb t v₀) u₀ * X.ofLp 0 + deriv (C.W_emb u₀) v₀ * X.ofLp 1
    ring
  · have h2 := hci 2
    have hfn : (fun z : Vec4 => C.embVec z 2) = (coordCLM4 2 : Vec4 → ℝ) := by
      ext z; simp [embVec, mkVec4]
    rw [hfn] at h2
    have := DFunLike.congr_fun (h2.unique (coordCLM4 2).hasFDerivAt) (show Vec4 from X)
    simpa [mkVec4] using this
  · have h3 := hci 3
    have hfn : (fun z : Vec4 => C.embVec z 3) = (coordCLM4 3 : Vec4 → ℝ) := by
      ext z; simp [embVec, mkVec4]
    rw [hfn] at h3
    have := DFunLike.congr_fun (h3.unique (coordCLM4 3).hasFDerivAt) (show Vec4 from X)
    simpa [mkVec4] using this

end HorizonCoordChange4

/-! ### Subsection 4C: Maximal-Atlas `W^{1,p}_{loc}` Weak Derivatives for Even-Reflected Coefficients -/

private lemma integrable_mul_of_compactSupp_contOn
    {U : Set Vec4} (hU : IsOpen U) {ψ Φ : Vec4 → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U)
    (hΦ_cont : ContinuousOn Φ U) :
    Integrable (fun x => ψ x * Φ x) volume := by
  have hcont : Continuous (fun x => ψ x * Φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hψ_cont.continuousAt.mul (hΦ_cont.continuousAt (hU.mem_nhds hx))
    · have hx_not : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
      have hev : (fun z => ψ z * Φ z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport ψ)).mem_nhds hx_not] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr hev.symm
  exact hcont.integrable_of_hasCompactSupport hψ_supp.mul_right

/-- Integration by parts for a `C¹` function `F` on an open set `U ⊆ Vec4` against any smooth
test function `φ` with `tsupport φ ⊆ U`. -/
lemma c1_ibp_on_open
    {U : Set Vec4} (hU_open : IsOpen U) {F : Vec4 → ℝ} (hF_c1 : ContDiffOn ℝ 1 F U)
    {φ : Vec4 → ℝ} (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ U) (σ : Fin 4) :
    (∫ y : Vec4, F y * pderiv4 σ φ y) = -(∫ y : Vec4, pderiv4 σ F y * φ y) := by
  have hpF_cont : ContinuousOn (pderiv4 σ F) U := by
    intro y hy
    have hFy : ContDiffAt ℝ 1 F y := hF_c1.contDiffAt (hU_open.mem_nhds hy)
    exact (contDiffAt_pderiv4 (n := 0) σ hFy (by simp)).continuousAt.continuousWithinAt
  let G : Vec4 → ℝ := U.indicator fun y => F y * φ y
  have hG_c1 : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have hev : G =ᶠ[𝓝 y] fun z => F z * φ z := by
        filter_upwards [hU_open.mem_nhds hy] with z hz
        exact Set.indicator_of_mem hz _
      exact ((hF_c1.contDiffAt (hU_open.mem_nhds hy)).mul
        (hφ_smooth.contDiffAt.of_le (by simp))).congr_of_eventuallyEq hev
    · have hy_not_ts : y ∉ tsupport φ := fun hts => hy (hφ_sub hts)
      have hev : G =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport φ) |>.mem_nhds hy_not_ts]
          with z hz
        have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzU : z ∈ U
        · simp [G, Set.indicator_of_mem hzU, hz0]
        · simp [G, Set.indicator_of_notMem hzU]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun y hy => ?_
    rw [Function.mem_support] at hy
    by_contra hnot
    have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    by_cases hyU : y ∈ U
    · simp [G, Set.indicator_of_mem hyU, h0] at hy
    · simp [G, Set.indicator_of_notMem hyU] at hy
  obtain ⟨KG, hG_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hG_supp hG_c1 one_ne_zero
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure Vec4))
    (LipschitzWith.const (1 : ℝ)) hG_lip hG_supp (-basisVec4 σ)
  have hlhs0 : ∫ x : Vec4, lineDeriv ℝ (fun _ : Vec4 => (1 : ℝ)) x (-basisVec4 σ) * G x = 0 := by
    have h0 : ∀ x : Vec4, lineDeriv ℝ (fun _ : Vec4 => (1 : ℝ)) x (-basisVec4 σ) = 0 :=
      fun x => (differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv.trans (by simp)
    simp [h0]
  rw [hlhs0, neg_neg] at hibp
  have hline_G : ∀ x : Vec4,
      lineDeriv ℝ G x (basisVec4 σ) * (1 : ℝ) =
        pderiv4 σ F x * φ x + F x * pderiv4 σ φ x := by
    intro x
    rw [mul_one, (hG_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
    change pderiv4 σ G x = _
    by_cases hxU : x ∈ U
    · have hev : G =ᶠ[𝓝 x] fun z => F z * φ z := by
        filter_upwards [hU_open.mem_nhds hxU] with z hz
        exact Set.indicator_of_mem hz _
      rw [pderiv4_eq_of_eventuallyEq hev σ,
        pderiv4_mul ((hF_c1.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt one_ne_zero)
          (hφ_smooth.differentiable (by simp) x) σ]
    · have hx_not_ts : x ∉ tsupport φ := fun hts => hxU (hφ_sub hts)
      have hopen_c : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
      have hevG : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hx_not_ts] with z hz
        have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzU : z ∈ U
        · simp [G, Set.indicator_of_mem hzU, hz0]
        · simp [G, Set.indicator_of_notMem hzU]
      have hevφ : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hx_not_ts] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [pderiv4_eq_of_eventuallyEq hevG σ, pderiv4_eq_of_eventuallyEq hevφ σ,
        pderiv4_const, image_eq_zero_of_notMem_tsupport hx_not_ts]
      ring
  simp_rw [hline_G] at hibp
  have hint_pF : Integrable (fun x : Vec4 => pderiv4 σ F x * φ x) volume := by
    simpa only [mul_comm] using
      integrable_mul_of_compactSupp_contOn hU_open hφ_smooth.continuous hφ_supp hφ_sub hpF_cont
  have hint_Fpφ : Integrable (fun x : Vec4 => F x * pderiv4 σ φ x) volume := by
    have hpφ_cont : Continuous (pderiv4 σ φ) :=
      ((hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hpφ_sub : tsupport (pderiv4 σ φ) ⊆ tsupport φ := by
      refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
      exact closure_mono fun w hw => by
        rw [Function.mem_support] at hw ⊢
        intro hfd0; apply hw; unfold pderiv4; rw [hfd0]; simp
    have hpφ_supp : HasCompactSupport (pderiv4 σ φ) :=
      hφ_supp.of_isClosed_subset (isClosed_tsupport _) hpφ_sub
    simpa only [mul_comm] using
      integrable_mul_of_compactSupp_contOn hU_open hpφ_cont hpφ_supp
        (hpφ_sub.trans hφ_sub) hF_c1.continuousOn
  have hsplit : (∫ x : Vec4, pderiv4 σ F x * φ x) + (∫ x : Vec4, F x * pderiv4 σ φ x) = 0 := by
    rw [← integral_add hint_pF hint_Fpφ, ← hibp]
  linarith

section OpenAtlasChartHelpers

lemma openChartSymm_contDiffOn {U : TopologicalSpace.Opens Vec4}
    {c : OpenPartialHomeomorph U Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (c.symm y : Vec4)) c.target := by
  intro y hy
  have hsymm : ContMDiffAt I₄ I₄ ∞ c.symm y := contMDiffAt_symm_of_mem_maximalAtlas hc hy
  have hcomp : ContMDiffAt I₄ I₄ ∞ (fun z : Vec4 => (c.symm z : Vec4)) y :=
    contMDiff_subtype_val.contMDiffAt.comp y hsymm
  exact hcomp.contDiffAt.contDiffWithinAt

lemma openChartSymm_injOn {U : TopologicalSpace.Opens Vec4}
    (c : OpenPartialHomeomorph U Vec4) :
    Set.InjOn (fun y : Vec4 => (c.symm y : Vec4)) c.target := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hsub : c.symm y₁ = c.symm y₂ := Subtype.ext heq
  calc y₁ = c (c.symm y₁) := (c.right_inv hy₁).symm
    _ = c (c.symm y₂) := congrArg c hsub
    _ = y₂ := c.right_inv hy₂

lemma openAtlasField_eq_fderiv {U : TopologicalSpace.Opens Vec4}
    {c : OpenPartialHomeomorph U Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U)
    {y : Vec4} (hy : y ∈ c.target) (u : Vec4) :
    (show Vec4 from AtlasChart.field c u (c.symm y)) =
      fderiv ℝ (fun z : Vec4 => (c.symm z : Vec4)) y u := by
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  let x : U := c.symm y
  have hx : x ∈ c.source := c.map_target hy
  have hcx : c x = y := c.right_inv hy
  have hΨ_diff : DifferentiableAt ℝ Ψ y :=
    ((openChartSymm_contDiffOn hc).contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp)
  ext i
  have hrate := AtlasChart.rate c hc hx (fun q : U => (q : Vec4) i) u
  rw [hcx] at hrate
  have hsub_md : MDifferentiableAt I₄ I₄ (fun q : U => (q : Vec4)) x :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hci_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) (coordCLM4 i : Vec4 → ℝ) (x : Vec4) :=
    (coordCLM4 i).differentiableAt.mdifferentiableAt
  have hlhs := DFunLike.congr_fun (mfderiv_comp x hci_md hsub_md) (AtlasChart.field c u x)
  change mfderiv I₄ 𝓘(ℝ, ℝ) (fun q : U => (q : Vec4) i) x (AtlasChart.field c u x) =
    (mfderiv I₄ 𝓘(ℝ, ℝ) (coordCLM4 i : Vec4 → ℝ) (x : Vec4))
      ((mfderiv I₄ I₄ (fun q : U => (q : Vec4)) x) (AtlasChart.field c u x)) at hlhs
  have hid_x : mfderiv I₄ I₄ (fun q : U => (q : Vec4)) x = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := x)
  rw [hid_x, mfderiv_eq_fderiv, (coordCLM4 i).fderiv] at hlhs
  change mfderiv I₄ 𝓘(ℝ, ℝ) (fun q : U => (q : Vec4) i) x (AtlasChart.field c u x) =
    (show Vec4 from AtlasChart.field c u x) i at hlhs
  have hrhs : fderiv ℝ (fun z : Vec4 => (c.symm z : Vec4) i) y u = (fderiv ℝ Ψ y u) i := by
    have hcomp := (coordCLM4 i).hasFDerivAt.comp y hΨ_diff.hasFDerivAt
    exact DFunLike.congr_fun hcomp.fderiv u
  exact hlhs.symm.trans (hrate.trans hrhs)

lemma openChartSymm_fderiv_det_ne_zero {U : TopologicalSpace.Opens Vec4}
    {c : OpenPartialHomeomorph U Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U)
    {y : Vec4} (hy : y ∈ c.target) :
    (fderiv ℝ (fun z : Vec4 => (c.symm z : Vec4)) y).det ≠ 0 := by
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  let x : U := c.symm y
  have hx : x ∈ c.source := c.map_target hy
  let L_c : Vec4 →L[ℝ] Vec4 := (mfderiv I₄ I₄ c x : TangentSpace I₄ x →L[ℝ] Vec4)
  have hcomp_id : L_c.comp (fderiv ℝ Ψ y) = ContinuousLinearMap.id ℝ Vec4 := by
    apply ContinuousLinearMap.ext
    intro u
    change (mfderiv I₄ I₄ c x) (fderiv ℝ Ψ y u) = u
    rw [← openAtlasField_eq_fderiv hc hy u]
    exact AtlasChart.push_field c hc u hx
  have hlin_comp : L_c.toLinearMap.comp (fderiv ℝ Ψ y).toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hcomp_id
  have hdet_mul : LinearMap.det L_c.toLinearMap * (fderiv ℝ Ψ y).det = 1 := by
    change LinearMap.det L_c.toLinearMap * LinearMap.det (fderiv ℝ Ψ y).toLinearMap = 1
    rw [← LinearMap.det_comp, hlin_comp, LinearMap.det_id]
  intro h0
  rw [h0, mul_zero] at hdet_mul
  exact zero_ne_one hdet_mul

lemma volume_coord1_zero_vec4 :
    (volume : Measure Vec4) {z : Vec4 | z 1 = 0} = 0 := by
  let H₁ : Submodule ℝ Vec4 := LinearMap.ker (coordCLM4 1).toLinearMap
  have hne_top : H₁ ≠ ⊤ := by
    intro htop
    have hmem : basisVec4 1 ∈ H₁ := htop ▸ Submodule.mem_top
    have h1 : (coordCLM4 1) (basisVec4 1) = 0 := hmem
    simp [coordCLM4_apply, basisVec4_apply] at h1
  have hset : {z : Vec4 | z 1 = 0} = (H₁ : Set Vec4) := by
    ext z; rfl
  rw [hset]
  exact Measure.addHaar_submodule volume H₁ hne_top

lemma isCompact_chartSymm_coord1_zero {U : TopologicalSpace.Opens Vec4}
    {c : OpenPartialHomeomorph U Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U)
    {K : Set Vec4} (hK : IsCompact K) (hKc : K ⊆ c.target) :
    IsCompact {y ∈ K | (c.symm y : Vec4) 1 = 0} := by
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  have hΨ_contK : ContinuousOn (fun y : Vec4 => Ψ y 1) K :=
    ((coordCLM4 1).continuous.comp_continuousOn ((openChartSymm_contDiffOn hc).continuousOn)).mono hKc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K → ℝ := K.domRestrict (fun y : Vec4 => Ψ y 1)
  have hg_cont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hΨ_contK
  have hclosed_sub : IsClosed (g ⁻¹' {(0 : ℝ)}) := isClosed_singleton.preimage hg_cont
  have hcomp_img : IsCompact ((Subtype.val : K → Vec4) '' (g ⁻¹' {(0 : ℝ)})) :=
    hclosed_sub.isCompact.image continuous_subtype_val
  convert hcomp_img using 1
  ext y
  simp only [Set.mem_sep_iff, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
    Subtype.exists, exists_and_right, exists_eq_right, g]
  tauto

lemma volume_chartSymm_coord1_zero {U : TopologicalSpace.Opens Vec4}
    {c : OpenPartialHomeomorph U Vec4} (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U)
    {K : Set Vec4} (hK : IsCompact K) (hKc : K ⊆ c.target) :
    (volume : Measure Vec4) {y ∈ K | (c.symm y : Vec4) 1 = 0} = 0 := by
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  let S₀ : Set Vec4 := {y ∈ K | Ψ y 1 = 0}
  by_cases hne : S₀.Nonempty
  · have hK_ne : K.Nonempty := hne.mono (Set.sep_subset _ _)
    have hS₀_comp : IsCompact S₀ := isCompact_chartSymm_coord1_zero hc hK hKc
    have hS₀_meas : MeasurableSet S₀ := hS₀_comp.isClosed.measurableSet
    have hΨ_cd := openChartSymm_contDiffOn hc
    have hdet_cont : ContinuousOn (fun y : Vec4 => |(fderiv ℝ Ψ y).det|) K :=
      (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
        ((hΨ_cd.continuousOn_fderiv_of_isOpen c.open_target (by simp)).mono hKc)
    obtain ⟨y_min, hy_min_K, hy_min⟩ := hK.exists_isMinOn hK_ne hdet_cont
    let δ_det : ℝ := |(fderiv ℝ Ψ y_min).det|
    have hδ_pos : 0 < δ_det :=
      abs_pos.mpr (openChartSymm_fderiv_det_ne_zero hc (hKc hy_min_K))
    have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure Vec4))
      (f := Ψ) (f' := fderiv ℝ Ψ) hS₀_meas
      (fun y hy => ((hΨ_cd.contDiffAt (c.open_target.mem_nhds (hKc hy.1))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      ((openChartSymm_injOn c).mono (fun y hy => hKc hy.1))
      (fun _ => (1 : ℝ≥0∞))
    have himg0 : ∫⁻ _x in Ψ '' S₀, (1 : ℝ≥0∞) ∂volume = 0 := by
      rw [lintegral_one, Measure.restrict_apply_univ]
      refine measure_mono_null (fun x hx => ?_) volume_coord1_zero_vec4
      rcases hx with ⟨y, hy, rfl⟩
      exact hy.2
    rw [himg0] at hjac
    have hlow : ENNReal.ofReal δ_det * volume S₀ ≤
        ∫⁻ y in S₀, ENNReal.ofReal |(fderiv ℝ Ψ y).det| * 1 ∂volume := by
      have hconst : ∫⁻ _y in S₀, ENNReal.ofReal δ_det ∂volume =
          ENNReal.ofReal δ_det * volume S₀ := by
        simp [lintegral_const]
      rw [← hconst]
      refine setLIntegral_mono' hS₀_meas fun y hy => ?_
      rw [mul_one]
      exact ENNReal.ofReal_le_ofReal (hy_min hy.1)
    rw [← hjac] at hlow
    have hmul0 : ENNReal.ofReal δ_det * volume S₀ = 0 := le_bot_iff.mp hlow
    rcases mul_eq_zero.mp hmul0 with hδ0 | hvol0
    · exfalso
      exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' hδ0
    · exact hvol0
  · change volume S₀ = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

end OpenAtlasChartHelpers

/-- Specification for a single half-space metric coefficient `h : ℝ → ℝ → ℝ` on
`(-1, +∞)_u × (-V_max, 0]_w` whose first partial derivatives on compact `u`-intervals are bounded
by `C_box * (1 + E_dom (-w))`. -/
structure ReflectedHalfCoeffSpec4 (V_max : ℝ) (E_dom : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop where
  h_cont : ContinuousOn (fun q : ℝ × ℝ => h q.1 q.2)
    (Set.Ioi (-1) ×ˢ Set.Ioc (-V_max) 0)
  h_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => h q.1 q.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-V_max) 0)
  h_bound : ∀ u₁ u₂ w_max : ℝ,
    -1 < u₁ → u₁ ≤ u₂ → 0 < w_max → w_max < V_max →
    ∃ C_box : ℝ, 0 ≤ C_box ∧
      ∀ u ∈ Set.Icc u₁ u₂, ∀ w ∈ Set.Ioo (-w_max) 0,
        |deriv (fun t => h t w) u| ≤ C_box * (1 + E_dom (-w)) ∧
        |deriv (h u) w| ≤ C_box * (1 + E_dom (-w))

lemma reflectedHalfCoeffSpec4_zero (V_max : ℝ) (E_dom : ℝ → ℝ) :
    ReflectedHalfCoeffSpec4 V_max E_dom (fun _ _ => (0 : ℝ)) where
  h_cont := continuousOn_const
  h_c1 := contDiffOn_const
  h_bound _ _ _ _ _ _ _ := ⟨0, le_rfl, fun _ _ _ _ => by simp⟩

lemma reflectedHalfCoeffSpec4_const_mul {V_max : ℝ} {E_dom : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (c₀ : ℝ) (hs : ReflectedHalfCoeffSpec4 V_max E_dom h) :
    ReflectedHalfCoeffSpec4 V_max E_dom (fun u w => c₀ * h u w) where
  h_cont := continuousOn_const.mul hs.h_cont
  h_c1 := contDiffOn_const.mul hs.h_c1
  h_bound u₁ u₂ w_max hu₁ hu₁₂ hw₀ hw_lt := by
    obtain ⟨C_box, hC_nn, hC⟩ := hs.h_bound u₁ u₂ w_max hu₁ hu₁₂ hw₀ hw_lt
    refine ⟨|c₀| * C_box, mul_nonneg (abs_nonneg _) hC_nn, fun u hu w hw => ?_⟩
    obtain ⟨h1, h2⟩ := hC u hu w hw
    rw [deriv_const_mul_field, deriv_const_mul_field, abs_mul, abs_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h1 (abs_nonneg _),
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)⟩

/-- Measure-preserving coordinate split `Vec4 ≃ᵐ ℝ × (Fin 3 → ℝ)` isolating coordinate `1`. -/
private def splitCoord1Equiv4 : Vec4 ≃ᵐ ℝ × (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 1)

private lemma measurePreserving_splitCoord1Equiv4 :
    MeasurePreserving splitCoord1Equiv4 volume volume := by
  unfold splitCoord1Equiv4
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1)

/-- Pullback `L^p` bound on any compact chart subset `K ⊆ c.target` for `y ↦ E_dom (|(c.symm y) 1|)`. -/
lemma memLp_envelope_comp_chartSymm {V_max p : ℝ} (hp1 : 1 ≤ p) (_hV_max : 0 < V_max)
    {E_dom : ℝ → ℝ} (hE_meas : Measurable E_dom)
    (hE_Lp : MemLp E_dom (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 V_max)))
    {c : OpenPartialHomeomorph (extHorizonDomain4 V_max) Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ (extHorizonDomain4 V_max))
    {K : Set Vec4} (hK : IsCompact K) (hKc : K ⊆ c.target) :
    MemLp (fun y : Vec4 => E_dom (|(c.symm y : Vec4) 1|))
      (ENNReal.ofReal p) (volume.restrict K) := by
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let S₀ : Set Vec4 := {y ∈ K | Ψ y 1 = 0}
  have hS₀_comp : IsCompact S₀ := isCompact_chartSymm_coord1_zero hc hK hKc
  have hS₀_meas : MeasurableSet S₀ := hS₀_comp.isClosed.measurableSet
  have hS₀_vol : volume S₀ = 0 := volume_chartSymm_coord1_zero hc hK hKc
  let K_nz : Set Vec4 := K \ S₀
  have hK_nz_meas : MeasurableSet K_nz := hK.isClosed.measurableSet.diff hS₀_meas
  have hrestrict_eq : (volume : Measure Vec4).restrict K = volume.restrict K_nz := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : K \ K_nz ⊆ S₀ := fun y hy => by
        by_contra hnot
        exact hy.2 ⟨hy.1, hnot⟩
      exact measure_mono_null hsub hS₀_vol
    · have : K_nz \ K = ∅ := Set.sdiff_eq_empty.mpr Set.sdiff_subset
      simp [this]
  rw [hrestrict_eq]
  have hΨ_cd := openChartSymm_contDiffOn hc
  have hΨ1_contK : ContinuousOn (fun y : Vec4 => |Ψ y 1|) K_nz :=
    (continuous_abs.comp (coordCLM4 1).continuous).comp_continuousOn
      (hΨ_cd.continuousOn.mono (Set.sdiff_subset.trans hKc))
  have haesm : AEStronglyMeasurable (fun y : Vec4 => E_dom (|Ψ y 1|)) (volume.restrict K_nz) :=
    (hE_meas.comp_aemeasurable (hΨ1_contK.aestronglyMeasurable hK_nz_meas).aemeasurable).aestronglyMeasurable
  rw [memLp_iff]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top haesm,
    ENNReal.toReal_ofReal hp_pos.le]
  by_cases hKne : K.Nonempty
  · have hdet_cont : ContinuousOn (fun y : Vec4 => |(fderiv ℝ Ψ y).det|) K :=
      (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
        ((hΨ_cd.continuousOn_fderiv_of_isOpen c.open_target (by simp)).mono hKc)
    obtain ⟨y_min, hy_min_K, hy_min⟩ := hK.exists_isMinOn hKne hdet_cont
    let δ_det : ℝ := |(fderiv ℝ Ψ y_min).det|
    have hδ_pos : 0 < δ_det :=
      abs_pos.mpr (openChartSymm_fderiv_det_ne_zero hc (hKc hy_min_K))
    have hnorm_cont : ContinuousOn (fun y : Vec4 => ‖Ψ y‖) K :=
      continuous_norm.comp_continuousOn (hΨ_cd.continuousOn.mono hKc)
    obtain ⟨y_rmax, hy_rmax_K, hy_rmax⟩ := hK.exists_isMaxOn hKne hnorm_cont
    let R_box : ℝ := ‖Ψ y_rmax‖ + 1
    have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure Vec4))
      (f := Ψ) (f' := fderiv ℝ Ψ) hK_nz_meas
      (fun y hy => ((hΨ_cd.contDiffAt (c.open_target.mem_nhds (hKc hy.1))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      ((openChartSymm_injOn c).mono (fun y hy => hKc hy.1))
      (fun x : Vec4 => ‖E_dom (|x 1|)‖ₑ ^ p)
    have hmul_le : ENNReal.ofReal δ_det *
        ∫⁻ y in K_nz, ‖E_dom (|Ψ y 1|)‖ₑ ^ p ∂volume ≤
        ∫⁻ x in Ψ '' K_nz, ‖E_dom (|x 1|)‖ₑ ^ p ∂volume := by
      rw [hjac, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hK_nz_meas fun y hy => ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hy_min hy.1)) le_rfl
    -- Bound ∫⁻ x in Ψ '' K_nz via splitCoord1Equiv4 into (Ioo (-V_max) 0 ∪ Ioo 0 V_max) ×ˢ [-R_box, R_box]³
    let W_1d : Set ℝ := Set.Ioo 0 V_max ∪ Set.Ioo (-V_max) 0
    let B_3d : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-R_box) R_box)
    have hW_meas : MeasurableSet W_1d := isOpen_Ioo.measurableSet.union isOpen_Ioo.measurableSet
    have hB_comp : IsCompact B_3d := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hB_meas : MeasurableSet B_3d := hB_comp.isClosed.measurableSet
    have himg_sub : Ψ '' K_nz ⊆ splitCoord1Equiv4 ⁻¹' (W_1d ×ˢ B_3d) := by
      rintro x ⟨y, ⟨hyK, hy_not0⟩, rfl⟩
      have hdom := (c.symm y).2
      have hw_ne0 : Ψ y 1 ≠ 0 := fun h0 => hy_not0 ⟨hyK, h0⟩
      have hw_mem : Ψ y 1 ∈ W_1d := by
        rcases lt_or_gt_of_ne hw_ne0 with hneg | hpos
        · exact Or.inr ⟨hdom.2.1, hneg⟩
        · exact Or.inl ⟨hpos, hdom.2.2⟩
      have hrest_mem : ∀ j : Fin 3, Ψ y (Fin.succAbove 1 j) ∈ Set.Icc (-R_box) R_box := by
        intro j
        have hcoord_le : |Ψ y (Fin.succAbove 1 j)| ≤ R_box := by
          have h1 : |Ψ y (Fin.succAbove 1 j)| ≤ ‖Ψ y‖ := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (Ψ y) (Fin.succAbove 1 j))
          have h2 : ‖Ψ y‖ ≤ ‖Ψ y_rmax‖ := hy_rmax hyK
          dsimp [R_box]; linarith
        exact abs_le.mp hcoord_le
      exact ⟨hw_mem, fun j _ => hrest_mem j⟩
    have hprod_bound : ∫⁻ x in Ψ '' K_nz, ‖E_dom (|x 1|)‖ₑ ^ p ∂volume < ⊤ := by
      have hle1 : ∫⁻ x in Ψ '' K_nz, ‖E_dom (|x 1|)‖ₑ ^ p ∂volume ≤
          ∫⁻ x in splitCoord1Equiv4 ⁻¹' (W_1d ×ˢ B_3d), ‖E_dom (|(splitCoord1Equiv4 x).1|)‖ₑ ^ p ∂volume := by
        have hcongr : ∫⁻ x in Ψ '' K_nz, ‖E_dom (|x 1|)‖ₑ ^ p ∂volume =
            ∫⁻ x in Ψ '' K_nz, ‖E_dom (|(splitCoord1Equiv4 x).1|)‖ₑ ^ p ∂volume := rfl
        rw [hcongr]
        exact lintegral_mono_set himg_sub
      have hmp_eq : ∫⁻ x in splitCoord1Equiv4 ⁻¹' (W_1d ×ˢ B_3d),
          ‖E_dom (|(splitCoord1Equiv4 x).1|)‖ₑ ^ p ∂volume =
          ∫⁻ q in W_1d ×ˢ B_3d, ‖E_dom (|q.1|)‖ₑ ^ p ∂volume := by
        rw [← lintegral_indicator (splitCoord1Equiv4.measurable (hW_meas.prod hB_meas)),
          ← lintegral_indicator (hW_meas.prod hB_meas)]
        have hfn : (fun x : Vec4 => (splitCoord1Equiv4 ⁻¹' (W_1d ×ˢ B_3d)).indicator
            (fun z => ‖E_dom (|(splitCoord1Equiv4 z).1|)‖ₑ ^ p) x) =
            (fun q : ℝ × (Fin 3 → ℝ) => (W_1d ×ˢ B_3d).indicator
              (fun r => ‖E_dom (|r.1|)‖ₑ ^ p) q) ∘ splitCoord1Equiv4 := by
          ext x
          by_cases hx : splitCoord1Equiv4 x ∈ W_1d ×ˢ B_3d
          · simp [Set.indicator_of_mem, hx]
          · simp [Set.indicator_of_notMem, hx]
        rw [hfn]
        exact measurePreserving_splitCoord1Equiv4.lintegral_comp
          (((hE_meas.comp (continuous_abs.measurable.comp measurable_fst)).enorm.pow_const p).indicator
            (hW_meas.prod hB_meas))
      have hprod_split : ∫⁻ q in W_1d ×ˢ B_3d, ‖E_dom (|q.1|)‖ₑ ^ p ∂volume =
          (∫⁻ w in W_1d, ‖E_dom (|w|)‖ₑ ^ p ∂volume) * volume B_3d := by
        change ∫⁻ q in W_1d ×ˢ B_3d, ‖E_dom (|q.1|)‖ₑ ^ p ∂((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) = _
        have hf_prod : AEMeasurable (fun q : ℝ × (Fin 3 → ℝ) => ‖E_dom (|q.1|)‖ₑ ^ p)
            ((volume.restrict W_1d).prod (volume.restrict B_3d)) :=
          ((hE_meas.comp (continuous_abs.measurable.comp measurable_fst)).enorm.pow_const p).aemeasurable
        rw [← Measure.prod_restrict W_1d B_3d, lintegral_prod _ hf_prod]
        simp only [lintegral_const, Measure.restrict_apply_univ]
        exact lintegral_mul_const _ ((hE_meas.comp continuous_abs.measurable).enorm.pow_const p)
      have hE_fin : ∫⁻ w in Set.Ioo 0 V_max, ‖E_dom w‖ₑ ^ p ∂volume < ⊤ := by
        have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hE_Lp.eLpNorm_lt_top
        rwa [ENNReal.toReal_ofReal hp_pos.le] at this
      have hpos_int : ∫⁻ w in Set.Ioo 0 V_max, ‖E_dom (|w|)‖ₑ ^ p ∂volume < ⊤ := by
        have heq_pos : ∫⁻ w in Set.Ioo 0 V_max, ‖E_dom (|w|)‖ₑ ^ p ∂volume =
            ∫⁻ w in Set.Ioo 0 V_max, ‖E_dom w‖ₑ ^ p ∂volume := by
          refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun w hw => ?_
          rw [abs_of_pos hw.1]
        rwa [heq_pos]
      have hneg_int : ∫⁻ w in Set.Ioo (-V_max) 0, ‖E_dom (|w|)‖ₑ ^ p ∂volume < ⊤ := by
        have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 V_max) = Set.Ioo (-V_max) 0 := by
          ext w
          simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [← hpre, ← lintegral_indicator (isOpen_Ioo.measurableSet.preimage measurable_neg)]
        have hfn : (fun w : ℝ => ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 V_max).indicator
            (fun s => ‖E_dom (|s|)‖ₑ ^ p) w) =
            ((Set.Ioo 0 V_max).indicator (fun s => ‖E_dom (|s|)‖ₑ ^ p)) ∘ Neg.neg := by
          ext w
          by_cases hw : -w ∈ Set.Ioo 0 V_max
          · have hw' : w ∈ (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 V_max := hw
            simp only [Function.comp_apply, Set.indicator_of_mem hw', Set.indicator_of_mem hw,
              abs_neg]
          · have hw' : w ∉ (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 V_max := hw
            simp only [Function.comp_apply, Set.indicator_of_notMem hw', Set.indicator_of_notMem hw]
        have hmeas_ind : Measurable ((Set.Ioo 0 V_max).indicator (fun s => ‖E_dom (|s|)‖ₑ ^ p)) :=
          (((hE_meas.comp continuous_abs.measurable).enorm.pow_const p).indicator
            (isOpen_Ioo (a := (0 : ℝ)) (b := V_max)).measurableSet)
        have hcomp_neg := hmp_neg.lintegral_comp hmeas_ind
        change (∫⁻ w : ℝ, (((Set.Ioo 0 V_max).indicator (fun s => ‖E_dom (|s|)‖ₑ ^ p)) ∘ Neg.neg) w ∂volume) = _
          at hcomp_neg
        rw [hfn, hcomp_neg, lintegral_indicator isOpen_Ioo.measurableSet]
        exact hpos_int
      have hW_fin : ∫⁻ w in W_1d, ‖E_dom (|w|)‖ₑ ^ p ∂volume < ⊤ :=
        lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨hpos_int, hneg_int⟩)
      exact lt_of_le_of_lt (hle1.trans_eq (hmp_eq.trans hprod_split))
        (ENNReal.mul_lt_top hW_fin hB_comp.measure_lt_top)
    have hmul_fin : ENNReal.ofReal δ_det *
        ∫⁻ y in K_nz, ‖E_dom (|Ψ y 1|)‖ₑ ^ p ∂volume < ⊤ :=
      lt_of_le_of_lt hmul_le hprod_bound
    by_contra htop
    push Not at htop
    rw [top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ_pos).ne'] at hmul_fin
    exact lt_irrefl ⊤ hmul_fin
  · have hK_emp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have hKnz_emp : K_nz = ∅ := Set.Subset.antisymm (Set.sdiff_subset.trans (by simp [hK_emp]))
      (Set.empty_subset _)
    simp [hKnz_emp]

/-- Smooth regularization `ρ_ε(w) = -√(w² + ε²)` of `-|w|` for `ε > 0`. -/
private def regNegAbs (ε w : ℝ) : ℝ :=
  -Real.sqrt (w ^ 2 + ε ^ 2)

private lemma regNegAbs_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regNegAbs ε) := by
  unfold regNegAbs
  refine ContDiff.neg ?_
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => w ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact contDiff_iff_contDiffAt.mpr fun w =>
    (ContDiffAt.sqrt (hpoly.contDiffAt) (by positivity))

private lemma hasDerivAt_regNegAbs {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    HasDerivAt (regNegAbs ε) (-w / Real.sqrt (w ^ 2 + ε ^ 2)) w := by
  unfold regNegAbs
  have hpos : 0 < w ^ 2 + ε ^ 2 := by positivity
  have hpoly : HasDerivAt (fun s : ℝ => s ^ 2 + ε ^ 2) (2 * w) w := by
    simpa using ((hasDerivAt_pow 2 w).add_const (ε ^ 2))
  have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + ε ^ 2))
      ((2 * w) / (2 * Real.sqrt (w ^ 2 + ε ^ 2))) w :=
    hpoly.sqrt hpos.ne'
  have hneg := hsq.neg
  convert hneg using 1
  have hne : Real.sqrt (w ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma abs_deriv_regNegAbs_le_one {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    |-w / Real.sqrt (w ^ 2 + ε ^ 2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (w ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

private lemma regNegAbs_mem_Ioo {ε w w_open : ℝ} (hε : 0 < ε)
    (hw : |w| < w_open) :
    regNegAbs ε w ∈ Set.Ioo (-(w_open + ε)) 0 := by
  unfold regNegAbs
  have hpos : 0 < Real.sqrt (w ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : Real.sqrt (w ^ 2 + ε ^ 2) ≤ |w| + ε := by
    have h1 : 0 ≤ |w| + ε := by positivity
    rw [← Real.sqrt_sq h1]
    refine Real.sqrt_le_sqrt ?_
    have : |w| ^ 2 = w ^ 2 := sq_abs w
    nlinarith [abs_nonneg w, hε]
  exact ⟨by linarith, by linarith⟩

private lemma abs_le_neg_regNegAbs (ε w : ℝ) :
    |w| ≤ -regNegAbs ε w := by
  unfold regNegAbs
  rw [neg_neg, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

/-- Core single-term distributional weak derivative lemma across the maximal `C^∞` atlas of
`extHorizonDomain4 V_max`: for any half-space coefficient `h` satisfying
`ReflectedHalfCoeffSpec4 V_max E_dom h` with monotone `L^p` envelope `E_dom`, any smooth chart
`c ∈ maximalAtlas`, and any `C^∞` Jacobian weight `J` on `c.target`, the reflected product
`y ↦ h ((c.symm y) 0) (-|(c.symm y) 1|) * J y` admits `L^p_{loc}(c.target)` weak partial
derivatives in every chart direction `σ : Fin 4`. -/
lemma weakDeriv_reflectedHalfCoeff_mul_smooth
    {V_max p : ℝ} (hp1 : 1 ≤ p) (hV_max : 0 < V_max)
    {E_dom : ℝ → ℝ} (hE_meas : Measurable E_dom)
    (hE_nonneg : ∀ r ∈ Set.Ioo 0 V_max, 0 ≤ E_dom r)
    (hE_anti : AntitoneOn E_dom (Set.Ioo 0 V_max))
    (hE_Lp : MemLp E_dom (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 V_max)))
    {h : ℝ → ℝ → ℝ} (hspec : ReflectedHalfCoeffSpec4 V_max E_dom h)
    {c : OpenPartialHomeomorph (extHorizonDomain4 V_max) Vec4}
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ (extHorizonDomain4 V_max))
    {J : Vec4 → ℝ} (hJ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) J c.target) :
    ∃ D_term : Fin 4 → Vec4 → ℝ,
      (∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
        ∀ σ : Fin 4, MemLp (D_term σ) (ENNReal.ofReal p) (volume.restrict K)) ∧
      (∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ c.target →
        ∀ σ : Fin 4,
          (∫ y : Vec4,
            c.target.indicator
              (fun z => h ((c.symm z : Vec4) 0) (-|(c.symm z : Vec4) 1|) * J z) y *
              pderiv4 σ φ y) =
            -(∫ y : Vec4, D_term σ y * φ y)) := by
  classical
  let Ψ : Vec4 → Vec4 := fun z => (c.symm z : Vec4)
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ c.target := openChartSymm_contDiffOn hc
  let U_half : Set (ℝ × ℝ) := Set.Ioi (-1) ×ˢ Set.Ioo (-V_max) 0
  have hU_half_open : IsOpen U_half := isOpen_Ioi.prod isOpen_Ioo
  let h_pair : ℝ × ℝ → ℝ := fun q => h q.1 q.2
  have hh_fderiv_cont : ContinuousOn (fderiv ℝ h_pair) U_half :=
    hspec.h_c1.continuousOn_fderiv_of_isOpen hU_half_open le_rfl
  have hdu_eq : ∀ u w : ℝ, (u, w) ∈ U_half →
      deriv (fun t => h t w) u = fderiv ℝ h_pair (u, w) (1, 0) := by
    intro u w huw
    have hdiff : DifferentiableAt ℝ h_pair (u, w) :=
      (hspec.h_c1.contDiffAt (hU_half_open.mem_nhds huw)).differentiableAt one_ne_zero
    have hc1 := hdiff.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u w))
    change HasDerivAt (fun t => h t w) (fderiv ℝ h_pair (u, w) (1, 0)) u at hc1
    exact hc1.deriv
  have hdw_eq : ∀ u w : ℝ, (u, w) ∈ U_half →
      deriv (h u) w = fderiv ℝ h_pair (u, w) (0, 1) := by
    intro u w huw
    have hdiff : DifferentiableAt ℝ h_pair (u, w) :=
      (hspec.h_c1.contDiffAt (hU_half_open.mem_nhds huw)).differentiableAt one_ne_zero
    have hc2 := hdiff.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_const w u).prodMk (hasDerivAt_id w))
    change HasDerivAt (h u) (fderiv ℝ h_pair (u, w) (0, 1)) w at hc2
    exact hc2.deriv
  let U_nz : Set Vec4 := {y ∈ c.target | Ψ y 1 ≠ 0}
  let D_term : Fin 4 → Vec4 → ℝ := fun σ =>
    U_nz.indicator fun y =>
      (deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0) * pderiv4 σ (fun z => Ψ z 0) y +
        deriv (h (Ψ y 0)) (-|Ψ y 1|) *
          (-(if 0 < Ψ y 1 then (1 : ℝ) else -1)) * pderiv4 σ (fun z => Ψ z 1) y) * J y +
        h (Ψ y 0) (-|Ψ y 1|) * pderiv4 σ J y
  have hΨ_coord_cd : ∀ i : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Ψ z i) c.target :=
    fun i => (coordCLM4 i).contDiff.comp_contDiffOn hΨ_cd
  have hpΨ_cont : ∀ σ i : Fin 4, ContinuousOn (pderiv4 σ (fun z : Vec4 => Ψ z i)) c.target := by
    intro σ i y hy
    have hcd : ContDiffAt ℝ 1 (fun z : Vec4 => Ψ z i) y :=
      ((hΨ_coord_cd i).contDiffAt (c.open_target.mem_nhds hy)).of_le (by simp)
    exact (contDiffAt_pderiv4 (n := 0) σ hcd (by simp)).continuousAt.continuousWithinAt
  have hpJ_cont : ∀ σ : Fin 4, ContinuousOn (pderiv4 σ J) c.target := by
    intro σ y hy
    have hcd : ContDiffAt ℝ 1 J y :=
      (hJ_smooth.contDiffAt (c.open_target.mem_nhds hy)).of_le (by simp)
    exact (contDiffAt_pderiv4 (n := 0) σ hcd (by simp)).continuousAt.continuousWithinAt
  have hU_nz_open : IsOpen U_nz := by
    have h1 : ContinuousOn (fun y : Vec4 => Ψ y 1) c.target := (hΨ_coord_cd 1).continuousOn
    exact h1.isOpen_inter_preimage c.open_target isOpen_ne
  have hD_cont_Unz : ∀ σ : Fin 4, ContinuousOn (D_term σ) U_nz := by
    intro σ y₀ hy₀
    rcases hy₀ with ⟨hy₀_tgt, hw₀_ne⟩
    have hdom₀ := (c.symm y₀).2
    have hmap_half : ∀ y ∈ U_nz, (Ψ y 0, -|Ψ y 1|) ∈ U_half := by
      intro y ⟨hy_tgt, hw_ne⟩
      have hd := (c.symm y).2
      have habs_lt : |Ψ y 1| < V_max := abs_lt.mpr ⟨hd.2.1, hd.2.2⟩
      exact ⟨hd.1, by linarith, neg_lt_zero.mpr (abs_pos.mpr hw_ne)⟩
    have hpair_cont : ContinuousAt (fun y : Vec4 => (Ψ y 0, -|Ψ y 1|)) y₀ := by
      have h0 : ContinuousAt (fun y : Vec4 => Ψ y 0) y₀ :=
        (hΨ_coord_cd 0).continuousOn.continuousAt (c.open_target.mem_nhds hy₀_tgt)
      have h1 : ContinuousAt (fun y : Vec4 => Ψ y 1) y₀ :=
        (hΨ_coord_cd 1).continuousOn.continuousAt (c.open_target.mem_nhds hy₀_tgt)
      exact h0.prodMk (continuous_neg.continuousAt.comp (continuous_abs.continuousAt.comp h1))
    have hdu_contAt : ContinuousAt (fun y : Vec4 => fderiv ℝ h_pair (Ψ y 0, -|Ψ y 1|) (1, 0)) y₀ :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => fderiv ℝ h_pair q (1, 0))
        ((hh_fderiv_cont.clm_apply continuousOn_const).continuousAt
          (hU_half_open.mem_nhds (hmap_half y₀ ⟨hy₀_tgt, hw₀_ne⟩))) hpair_cont
    have hdw_contAt : ContinuousAt (fun y : Vec4 => fderiv ℝ h_pair (Ψ y 0, -|Ψ y 1|) (0, 1)) y₀ :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => fderiv ℝ h_pair q (0, 1))
        ((hh_fderiv_cont.clm_apply continuousOn_const).continuousAt
          (hU_half_open.mem_nhds (hmap_half y₀ ⟨hy₀_tgt, hw₀_ne⟩))) hpair_cont
    have hh_contAt : ContinuousAt (fun y : Vec4 => h (Ψ y 0) (-|Ψ y 1|)) y₀ :=
      (((hspec.h_c1.continuousOn).continuousAt
        (hU_half_open.mem_nhds (hmap_half y₀ ⟨hy₀_tgt, hw₀_ne⟩))).tendsto.comp hpair_cont.tendsto)
    have hsign_contAt : ContinuousAt
        (fun y : Vec4 => -(if 0 < Ψ y 1 then (1 : ℝ) else -1)) y₀ := by
      have h1_cont : ContinuousAt (fun y : Vec4 => Ψ y 1) y₀ :=
        (hΨ_coord_cd 1).continuousOn.continuousAt (c.open_target.mem_nhds hy₀_tgt)
      rcases lt_or_gt_of_ne hw₀_ne with hneg | hpos
      · have hev : (fun y : Vec4 => -(if 0 < Ψ y 1 then (1 : ℝ) else -1)) =ᶠ[𝓝 y₀]
            fun _ => (1 : ℝ) := by
          filter_upwards [h1_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)] with y hy
          have hnot : ¬ (0 < Ψ y 1) := not_lt.mpr (le_of_lt (show Ψ y 1 < 0 from hy))
          simp [hnot]
        exact continuousAt_const.congr hev.symm
      · have hev : (fun y : Vec4 => -(if 0 < Ψ y 1 then (1 : ℝ) else -1)) =ᶠ[𝓝 y₀]
            fun _ => (-1 : ℝ) := by
          filter_upwards [h1_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)] with y hy
          simp [show 0 < Ψ y 1 from hy]
        exact continuousAt_const.congr hev.symm
    have hcomb_contAt : ContinuousAt (fun y : Vec4 =>
        (fderiv ℝ h_pair (Ψ y 0, -|Ψ y 1|) (1, 0) * pderiv4 σ (fun z => Ψ z 0) y +
          fderiv ℝ h_pair (Ψ y 0, -|Ψ y 1|) (0, 1) *
            (-(if 0 < Ψ y 1 then (1 : ℝ) else -1)) * pderiv4 σ (fun z => Ψ z 1) y) * J y +
          h (Ψ y 0) (-|Ψ y 1|) * pderiv4 σ J y) y₀ := by
      have hp0 := (hpΨ_cont σ 0).continuousAt (c.open_target.mem_nhds hy₀_tgt)
      have hp1 := (hpΨ_cont σ 1).continuousAt (c.open_target.mem_nhds hy₀_tgt)
      have hJc := hJ_smooth.continuousOn.continuousAt (c.open_target.mem_nhds hy₀_tgt)
      have hpJc := (hpJ_cont σ).continuousAt (c.open_target.mem_nhds hy₀_tgt)
      exact (((hdu_contAt.mul hp0).add ((hdw_contAt.mul hsign_contAt).mul hp1)).mul hJc).add
        (hh_contAt.mul hpJc)
    have hev_D : D_term σ =ᶠ[𝓝 y₀] (fun y : Vec4 =>
        (fderiv ℝ h_pair (Ψ y 0, -|Ψ y 1|) (1, 0) * pderiv4 σ (fun z => Ψ z 0) y +
          fderiv ℝ h_pair (Ψ y 0, -|Ψ y 1|) (0, 1) *
            (-(if 0 < Ψ y 1 then (1 : ℝ) else -1)) * pderiv4 σ (fun z => Ψ z 1) y) * J y +
          h (Ψ y 0) (-|Ψ y 1|) * pderiv4 σ J y) := by
      filter_upwards [hU_nz_open.mem_nhds ⟨hy₀_tgt, hw₀_ne⟩] with y hy
      have hmem := hmap_half y hy
      dsimp only [D_term]
      rw [Set.indicator_of_mem hy, hdu_eq _ _ hmem, hdw_eq _ _ hmem]
    exact (hcomb_contAt.congr hev_D.symm).continuousWithinAt
  -- Helper: on any compact K ⊆ c.target, prove MemLp (D_term σ)
  have hD_memLp : ∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
      ∀ σ : Fin 4, MemLp (D_term σ) (ENNReal.ofReal p) (volume.restrict K) := by
    intro K hK hKc σ
    by_cases hKne : K.Nonempty
    · let S₀ : Set Vec4 := {y ∈ K | Ψ y 1 = 0}
      have hS₀_meas : MeasurableSet S₀ :=
        (isCompact_chartSymm_coord1_zero hc hK hKc).isClosed.measurableSet
      have hS₀_vol : volume S₀ = 0 := volume_chartSymm_coord1_zero hc hK hKc
      let K_nz : Set Vec4 := K \ S₀
      have hK_nz_meas : MeasurableSet K_nz := hK.isClosed.measurableSet.diff hS₀_meas
      have hrestrict_eq : (volume : Measure Vec4).restrict K = volume.restrict K_nz := by
        apply Measure.restrict_congr_set
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun y hy => by
          by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩) hS₀_vol, ?_⟩
        rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
      have hK_nz_sub : K_nz ⊆ U_nz := fun y hy =>
        ⟨hKc hy.1, fun h0 => hy.2 ⟨hy.1, h0⟩⟩
      have haesm : AEStronglyMeasurable (D_term σ) (volume.restrict K) := by
        rw [hrestrict_eq]
        exact ((hD_cont_Unz σ).mono hK_nz_sub).aestronglyMeasurable hK_nz_meas
      -- Obtain box bounds [u₁, u₂] × (-w_max, 0) for (Ψ y 0, -|Ψ y 1|) on K
      obtain ⟨y_umin, hy_umin_K, hy_umin⟩ :=
        hK.exists_isMinOn hKne ((hΨ_coord_cd 0).continuousOn.mono hKc)
      obtain ⟨y_umax, hy_umax_K, hy_umax⟩ :=
        hK.exists_isMaxOn hKne ((hΨ_coord_cd 0).continuousOn.mono hKc)
      obtain ⟨y_wmax, hy_wmax_K, hy_wmax⟩ :=
        hK.exists_isMaxOn hKne
          ((continuous_abs.comp_continuousOn (hΨ_coord_cd 1).continuousOn).mono hKc)
      let u₁ : ℝ := Ψ y_umin 0
      let u₂ : ℝ := Ψ y_umax 0
      have hu₁ : -1 < u₁ := (c.symm y_umin).2.1
      have hu₁₂ : u₁ ≤ u₂ := hy_umin hy_umax_K
      have hw_K_lt : |Ψ y_wmax 1| < V_max :=
        abs_lt.mpr ⟨(c.symm y_wmax).2.2.1, (c.symm y_wmax).2.2.2⟩
      let w_max : ℝ := (|Ψ y_wmax 1| + V_max) / 2
      have hw_max_pos : 0 < w_max := by
        have := abs_nonneg (Ψ y_wmax 1); dsimp [w_max]; linarith
      have hw_max_lt : w_max < V_max := by dsimp [w_max]; linarith
      obtain ⟨C_box, hC_nn, hC_bound⟩ :=
        hspec.h_bound u₁ u₂ w_max hu₁ hu₁₂ hw_max_pos hw_max_lt
      -- Continuous factors on compact K are bounded
      have hhK_cont : ContinuousOn (fun y : Vec4 => h (Ψ y 0) (-|Ψ y 1|)) K := by
        refine hspec.h_cont.comp (((hΨ_coord_cd 0).continuousOn.mono hKc).prodMk
          (continuous_neg.comp_continuousOn
            (continuous_abs.comp_continuousOn ((hΨ_coord_cd 1).continuousOn.mono hKc)))) ?_
        intro y _hy
        have hd := (c.symm y).2
        have habs_lt : |Ψ y 1| < V_max := abs_lt.mpr ⟨hd.2.1, hd.2.2⟩
        exact ⟨hd.1, neg_lt_neg habs_lt, neg_nonpos.mpr (abs_nonneg (Ψ y 1))⟩
      obtain ⟨M_p0, hM_p0⟩ := hK.exists_bound_of_continuousOn ((hpΨ_cont σ 0).mono hKc)
      obtain ⟨M_p1, hM_p1⟩ := hK.exists_bound_of_continuousOn ((hpΨ_cont σ 1).mono hKc)
      obtain ⟨M_J, hM_J⟩ := hK.exists_bound_of_continuousOn (hJ_smooth.continuousOn.mono hKc)
      obtain ⟨M_h, hM_h⟩ := hK.exists_bound_of_continuousOn hhK_cont
      obtain ⟨M_pJ, hM_pJ⟩ := hK.exists_bound_of_continuousOn ((hpJ_cont σ).mono hKc)
      let M_tot : ℝ :=
        C_box * (|M_p0| + |M_p1|) * |M_J| + |M_h| * |M_pJ|
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨(volume.restrict_apply_univ K).trans_lt hK.measure_lt_top⟩
      have hdom_Lp : MemLp (fun y : Vec4 => M_tot * (1 + E_dom (|Ψ y 1|)))
          (ENNReal.ofReal p) (volume.restrict K) :=
        ((memLp_const (1 : ℝ)).add
          (memLp_envelope_comp_chartSymm hp1 hV_max hE_meas hE_Lp hc hK hKc)).const_mul M_tot
      refine hdom_Lp.mono' haesm ?_
      rw [hrestrict_eq]
      filter_upwards [ae_restrict_mem hK_nz_meas] with y hy
      have hyK : y ∈ K := hy.1
      have hw_ne : Ψ y 1 ≠ 0 := fun h0 => hy.2 ⟨hyK, h0⟩
      have hy_tgt : y ∈ c.target := hKc hyK
      have hu_mem : Ψ y 0 ∈ Set.Icc u₁ u₂ := ⟨hy_umin hyK, hy_umax hyK⟩
      have hw_lt_wmax : |Ψ y 1| < w_max := by
        have hle : |Ψ y 1| ≤ |Ψ y_wmax 1| := hy_wmax hyK
        dsimp [w_max]; linarith
      have hw_mem : -|Ψ y 1| ∈ Set.Ioo (-w_max) 0 :=
        ⟨by linarith, neg_lt_zero.mpr (abs_pos.mpr hw_ne)⟩
      obtain ⟨hb_u, hb_w⟩ := hC_bound (Ψ y 0) hu_mem (-|Ψ y 1|) hw_mem
      rw [neg_neg] at hb_u hb_w
      have hE_nn : 0 ≤ E_dom (|Ψ y 1|) :=
        hE_nonneg (|Ψ y 1|) ⟨abs_pos.mpr hw_ne, lt_trans hw_lt_wmax hw_max_lt⟩
      have h1E_nn : 0 ≤ 1 + E_dom (|Ψ y 1|) := by linarith
      have h1E_ge1 : 1 ≤ 1 + E_dom (|Ψ y 1|) := by linarith
      have hsign_abs : |-(if 0 < Ψ y 1 then (1 : ℝ) else -1)| = 1 := by
        split_ifs <;> norm_num
      have hp0_le : |pderiv4 σ (fun z => Ψ z 0) y| ≤ |M_p0| :=
        (Real.norm_eq_abs _ ▸ hM_p0 y hyK).trans (le_abs_self _)
      have hp1_le : |pderiv4 σ (fun z => Ψ z 1) y| ≤ |M_p1| :=
        (Real.norm_eq_abs _ ▸ hM_p1 y hyK).trans (le_abs_self _)
      have hJ_le : |J y| ≤ |M_J| :=
        (Real.norm_eq_abs _ ▸ hM_J y hyK).trans (le_abs_self _)
      have hh_le : |h (Ψ y 0) (-|Ψ y 1|)| ≤ |M_h| :=
        (Real.norm_eq_abs _ ▸ hM_h y hyK).trans (le_abs_self _)
      have hpJ_le : |pderiv4 σ J y| ≤ |M_pJ| :=
        (Real.norm_eq_abs _ ▸ hM_pJ y hyK).trans (le_abs_self _)
      rw [Real.norm_eq_abs]
      have hD_eq : D_term σ y =
          (deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0) * pderiv4 σ (fun z => Ψ z 0) y +
            deriv (h (Ψ y 0)) (-|Ψ y 1|) * (-(if 0 < Ψ y 1 then (1 : ℝ) else -1)) *
              pderiv4 σ (fun z => Ψ z 1) y) * J y +
            h (Ψ y 0) (-|Ψ y 1|) * pderiv4 σ J y := by
        dsimp only [D_term]
        have hy_Unz : y ∈ U_nz := ⟨hy_tgt, hw_ne⟩; rw [Set.indicator_of_mem hy_Unz]
      rw [hD_eq]
      have htri1 : |(deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0) * pderiv4 σ (fun z => Ψ z 0) y +
          deriv (h (Ψ y 0)) (-|Ψ y 1|) * (-(if 0 < Ψ y 1 then (1 : ℝ) else -1)) *
            pderiv4 σ (fun z => Ψ z 1) y) * J y +
            h (Ψ y 0) (-|Ψ y 1|) * pderiv4 σ J y| ≤
          (|deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0)| * |pderiv4 σ (fun z => Ψ z 0) y| +
            |deriv (h (Ψ y 0)) (-|Ψ y 1|)| * 1 * |pderiv4 σ (fun z => Ψ z 1) y|) * |J y| +
            |h (Ψ y 0) (-|Ψ y 1|)| * |pderiv4 σ J y| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        rw [abs_mul, abs_mul, abs_mul, hsign_abs]
      refine htri1.trans ?_
      have hpart1 : (|deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0)| * |pderiv4 σ (fun z => Ψ z 0) y| +
            |deriv (h (Ψ y 0)) (-|Ψ y 1|)| * 1 * |pderiv4 σ (fun z => Ψ z 1) y|) * |J y| ≤
          C_box * (|M_p0| + |M_p1|) * |M_J| * (1 + E_dom (|Ψ y 1|)) := by
        have ha : |deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0)| * |pderiv4 σ (fun z => Ψ z 0) y| ≤
            (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p0| :=
          mul_le_mul hb_u hp0_le (abs_nonneg _) (mul_nonneg hC_nn h1E_nn)
        have hb : |deriv (h (Ψ y 0)) (-|Ψ y 1|)| * 1 * |pderiv4 σ (fun z => Ψ z 1) y| ≤
            (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p1| := by
          rw [mul_one]
          exact mul_le_mul hb_w hp1_le (abs_nonneg _) (mul_nonneg hC_nn h1E_nn)
        have hsum_le : |deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0)| * |pderiv4 σ (fun z => Ψ z 0) y| +
            |deriv (h (Ψ y 0)) (-|Ψ y 1|)| * 1 * |pderiv4 σ (fun z => Ψ z 1) y| ≤
            C_box * (|M_p0| + |M_p1|) * (1 + E_dom (|Ψ y 1|)) := by
          calc _ ≤ (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p0| +
                (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p1| := add_le_add ha hb
            _ = C_box * (|M_p0| + |M_p1|) * (1 + E_dom (|Ψ y 1|)) := by ring
        calc _ ≤ (C_box * (|M_p0| + |M_p1|) * (1 + E_dom (|Ψ y 1|))) * |M_J| :=
              mul_le_mul hsum_le hJ_le (abs_nonneg _)
                (mul_nonneg (mul_nonneg hC_nn (by positivity)) h1E_nn)
          _ = C_box * (|M_p0| + |M_p1|) * |M_J| * (1 + E_dom (|Ψ y 1|)) := by ring
      have hpart2 : |h (Ψ y 0) (-|Ψ y 1|)| * |pderiv4 σ J y| ≤
          |M_h| * |M_pJ| * (1 + E_dom (|Ψ y 1|)) := by
        calc |h (Ψ y 0) (-|Ψ y 1|)| * |pderiv4 σ J y|
            ≤ |M_h| * |M_pJ| * 1 := by
              rw [mul_one]
              exact mul_le_mul hh_le hpJ_le (abs_nonneg _) (abs_nonneg _)
          _ ≤ |M_h| * |M_pJ| * (1 + E_dom (|Ψ y 1|)) :=
              mul_le_mul_of_nonneg_left h1E_ge1 (by positivity)
      calc _ ≤ C_box * (|M_p0| + |M_p1|) * |M_J| * (1 + E_dom (|Ψ y 1|)) +
            |M_h| * |M_pJ| * (1 + E_dom (|Ψ y 1|)) := add_le_add hpart1 hpart2
        _ = M_tot * (1 + E_dom (|Ψ y 1|)) := by dsimp [M_tot]; ring
    · have hK_emp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      rw [hK_emp, Measure.restrict_empty, memLp_iff]
      simp
  refine ⟨D_term, hD_memLp, ?_⟩
  -- Weak derivative IBP identity via ε_n → 0⁺ regularized reflection ρ_{ε_n}(w) = -√(w² + ε_n²)
  intro φ hφ_smooth hφ_supp hφ_sub σ
  let K : Set Vec4 := tsupport φ
  have hK : IsCompact K := hφ_supp
  have hpφ_sub : tsupport (pderiv4 σ φ) ⊆ K := by
    refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
    exact closure_mono fun w hw => by
      rw [Function.mem_support] at hw ⊢
      intro hfd0; apply hw; unfold pderiv4; rw [hfd0]; simp
  by_cases hKne : K.Nonempty
  · obtain ⟨y_umin, hy_umin_K, hy_umin⟩ :=
      hK.exists_isMinOn hKne ((hΨ_coord_cd 0).continuousOn.mono hφ_sub)
    obtain ⟨y_umax, hy_umax_K, hy_umax⟩ :=
      hK.exists_isMaxOn hKne ((hΨ_coord_cd 0).continuousOn.mono hφ_sub)
    obtain ⟨y_wmax, hy_wmax_K, hy_wmax⟩ :=
      hK.exists_isMaxOn hKne
        ((continuous_abs.comp_continuousOn (hΨ_coord_cd 1).continuousOn).mono hφ_sub)
    let u₁ : ℝ := (Ψ y_umin 0 + (-1)) / 2
    let u₂ : ℝ := Ψ y_umax 0 + 1
    have hu₁ : -1 < u₁ := by have := (c.symm y_umin).2.1; dsimp [u₁]; linarith
    have hu₁_lt : u₁ < Ψ y_umin 0 := by have := (c.symm y_umin).2.1; dsimp [u₁]; linarith
    have hu₂_gt : Ψ y_umax 0 < u₂ := by dsimp [u₂]; linarith
    have hu₁₂ : u₁ ≤ u₂ := by have hle : Ψ y_umin 0 ≤ Ψ y_umax 0 := hy_umin hy_umax_K; linarith
    let w_K : ℝ := |Ψ y_wmax 1|
    have hw_K_nn : 0 ≤ w_K := abs_nonneg _
    have hw_K_lt : w_K < V_max :=
      abs_lt.mpr ⟨(c.symm y_wmax).2.2.1, (c.symm y_wmax).2.2.2⟩
    let w_open : ℝ := (2 * w_K + V_max) / 3
    let ε_max : ℝ := (V_max - w_K) / 3
    let w_max : ℝ := w_open + ε_max
    have hw_open_pos : 0 < w_open := by dsimp [w_open]; linarith
    have hw_K_lt_open : w_K < w_open := by dsimp [w_open]; linarith
    have hε_max_pos : 0 < ε_max := by dsimp [ε_max]; linarith
    have hw_max_pos : 0 < w_max := by dsimp [w_max]; linarith
    have hw_max_lt : w_max < V_max := by dsimp [w_max, w_open, ε_max]; linarith
    -- Open neighborhood U_φ ⊆ c.target of K = tsupport φ
    let U_φ : Set Vec4 :=
      {y ∈ c.target | u₁ < Ψ y 0 ∧ Ψ y 0 < u₂ ∧ |Ψ y 1| < w_open}
    have hU_φ_open : IsOpen U_φ := by
      have h0 : ContinuousOn (fun y : Vec4 => Ψ y 0) c.target := (hΨ_coord_cd 0).continuousOn
      have h1 : ContinuousOn (fun y : Vec4 => |Ψ y 1|) c.target :=
        continuous_abs.comp_continuousOn (hΨ_coord_cd 1).continuousOn
      have hU0 : IsOpen {y ∈ c.target | Ψ y 0 ∈ Set.Ioo u₁ u₂} :=
        h0.isOpen_inter_preimage c.open_target isOpen_Ioo
      have hU1 : IsOpen {y ∈ c.target | |Ψ y 1| ∈ Set.Iio w_open} :=
        h1.isOpen_inter_preimage c.open_target isOpen_Iio
      convert hU0.inter hU1 using 1
      ext y
      simp only [U_φ, Set.mem_inter_iff, Set.mem_sep_iff, Set.mem_Ioo, Set.mem_Iio]
      tauto
    have hK_sub_Uφ : K ⊆ U_φ := fun y hy =>
      ⟨hφ_sub hy, lt_of_lt_of_le hu₁_lt (hy_umin hy),
        lt_of_le_of_lt (hy_umax hy) hu₂_gt,
        lt_of_le_of_lt (hy_wmax hy) hw_K_lt_open⟩
    -- Sequence ε_n := (ε_max / 2) / (n + 1) → 0⁺
    let ε_seq : ℕ → ℝ := fun n => (ε_max / 2) / ((n : ℝ) + 1)
    have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n => by
      dsimp [ε_seq]; positivity
    have hε_lt : ∀ n : ℕ, ε_seq n < ε_max := fun n => by
      dsimp [ε_seq]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (ε_max / 2) / ((n : ℝ) + 1) ≤ ε_max / 2 :=
        div_le_self (by positivity) h1
      linarith
    have hε_tendsto : Tendsto ε_seq atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [ε_seq, div_eq_mul_inv] using h0.const_mul (ε_max / 2)
    let H_reg : ℕ → Vec4 → ℝ := fun n y =>
      if y ∈ U_φ then h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)) * J y else 0
    have hH_reg_c1 : ∀ n : ℕ, ContDiffOn ℝ 1 (H_reg n) U_φ := by
      intro n
      have hpair_cd : ContDiffOn ℝ 1
          (fun y : Vec4 => (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1))) U_φ :=
        (((hΨ_coord_cd 0).of_le (by simp)).mono (fun y hy => hy.1)).prodMk
          (((regNegAbs_contDiff (hε_pos n)).of_le (by simp)).comp_contDiffOn
            (((hΨ_coord_cd 1).of_le (by simp)).mono (fun y hy => hy.1)))
      have hmaps_n : Set.MapsTo (fun y : Vec4 => (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)))
          U_φ U_half := by
        intro y hy
        have hreg := regNegAbs_mem_Ioo (hε_pos n) hy.2.2.2
        have hw_lt : w_open + ε_seq n < V_max := by linarith [hε_lt n, hw_max_lt]
        exact ⟨lt_trans hu₁ hy.2.1, by linarith [hreg.1], hreg.2⟩
      have hprod_c1 : ContDiffOn ℝ 1
          (fun y : Vec4 => h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)) * J y) U_φ :=
        (hspec.h_c1.comp hpair_cd hmaps_n).mul
          ((hJ_smooth.of_le (by simp)).mono (fun y hy => hy.1))
      refine hprod_c1.congr fun y hy => ?_
      simp [H_reg, hy]
    -- IBP holds for every n : ℕ!
    have hibp_n : ∀ n : ℕ,
        (∫ y : Vec4, H_reg n y * pderiv4 σ φ y) =
          -(∫ y : Vec4, pderiv4 σ (H_reg n) y * φ y) :=
      fun n => c1_ibp_on_open hU_φ_open (hH_reg_c1 n) hφ_smooth hφ_supp hK_sub_Uφ σ
    -- Explicit chain-rule formula for pderiv4 σ (H_reg n) y on y ∈ U_φ
    have hpH_eq : ∀ (n : ℕ) {y : Vec4}, y ∈ U_φ →
        pderiv4 σ (H_reg n) y =
          (deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
              pderiv4 σ (fun z => Ψ z 0) y +
            deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
              (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
              pderiv4 σ (fun z => Ψ z 1) y) * J y +
            h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)) * pderiv4 σ J y := by
      intro n y hy
      have hev : H_reg n =ᶠ[𝓝 y]
          (fun z : Vec4 => h_pair (Ψ z 0, regNegAbs (ε_seq n) (Ψ z 1)) * J z) := by
        filter_upwards [hU_φ_open.mem_nhds hy] with z hz
        simp [H_reg, h_pair, hz]
      rw [pderiv4_eq_of_eventuallyEq hev σ]
      have hreg := regNegAbs_mem_Ioo (hε_pos n) hy.2.2.2
      have hw_lt : w_open + ε_seq n < V_max := by linarith [hε_lt n, hw_max_lt]
      have hpt_half : (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) ∈ U_half :=
        ⟨lt_trans hu₁ hy.2.1, by linarith [hreg.1], hreg.2⟩
      have hh_diff : DifferentiableAt ℝ h_pair (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) :=
        (hspec.h_c1.contDiffAt (hU_half_open.mem_nhds hpt_half)).differentiableAt one_ne_zero
      have hΨ0_diff : DifferentiableAt ℝ (fun z : Vec4 => Ψ z 0) y :=
        ((hΨ_coord_cd 0).contDiffAt (c.open_target.mem_nhds hy.1)).differentiableAt (by simp)
      have hΨ1_diff : DifferentiableAt ℝ (fun z : Vec4 => Ψ z 1) y :=
        ((hΨ_coord_cd 1).contDiffAt (c.open_target.mem_nhds hy.1)).differentiableAt (by simp)
      have hJ_diff : DifferentiableAt ℝ J y :=
        (hJ_smooth.contDiffAt (c.open_target.mem_nhds hy.1)).differentiableAt (by simp)
      have hρ_fd : HasFDerivAt (fun z : Vec4 => regNegAbs (ε_seq n) (Ψ z 1))
          ((-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) •
            fderiv ℝ (fun z : Vec4 => Ψ z 1) y) y :=
        HasDerivAt.comp_hasFDerivAt (h₂ := regNegAbs (ε_seq n)) (f := fun z : Vec4 => Ψ z 1) y
          (hasDerivAt_regNegAbs (hε_pos n) (Ψ y 1)) hΨ1_diff.hasFDerivAt
      have hpair_fd : HasFDerivAt (fun z : Vec4 => (Ψ z 0, regNegAbs (ε_seq n) (Ψ z 1)))
          ((fderiv ℝ (fun z : Vec4 => Ψ z 0) y).prod
            ((-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) •
              fderiv ℝ (fun z : Vec4 => Ψ z 1) y)) y :=
        hΨ0_diff.hasFDerivAt.prodMk hρ_fd
      have hcomp_fd := hh_diff.hasFDerivAt.comp y hpair_fd
      change HasFDerivAt (fun z : Vec4 => h_pair (Ψ z 0, regNegAbs (ε_seq n) (Ψ z 1))) _ y at hcomp_fd
      rw [pderiv4_mul hcomp_fd.differentiableAt hJ_diff σ]
      have hp_comp : pderiv4 σ (fun z : Vec4 => h_pair (Ψ z 0, regNegAbs (ε_seq n) (Ψ z 1))) y =
          deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
            pderiv4 σ (fun z => Ψ z 0) y +
          deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
            (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
            pderiv4 σ (fun z => Ψ z 1) y := by
        unfold pderiv4
        rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          smul_apply, smul_eq_mul]
        let a0 := fderiv ℝ (fun z : Vec4 => Ψ z 0) y (basisVec4 σ)
        let b1 := (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
          fderiv ℝ (fun z : Vec4 => Ψ z 1) y (basisVec4 σ)
        have hsplit : (a0, b1) = a0 • ((1 : ℝ), (0 : ℝ)) + b1 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        change fderiv ℝ h_pair (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) (a0, b1) = _
        rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← hdu_eq _ _ hpt_half, ← hdw_eq _ _ hpt_half]
        dsimp [a0, b1]
        ring
      rw [hp_comp]
    -- 1. Dominated convergence on LHS: ∫ H_reg n y * pderiv4 σ φ y → ∫ H_lim y * pderiv4 σ φ y
    let H_lim : Vec4 → ℝ :=
      c.target.indicator (fun y => h (Ψ y 0) (-|Ψ y 1|) * J y)
    have hlhs_tendsto : Tendsto (fun n : ℕ => ∫ y : Vec4, H_reg n y * pderiv4 σ φ y)
        atTop (𝓝 (∫ y : Vec4, H_lim y * pderiv4 σ φ y)) := by
      let Rect_h : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-w_max) 0
      have hRect_comp : IsCompact Rect_h := isCompact_Icc.prod isCompact_Icc
      have hRect_sub : Rect_h ⊆ Set.Ioi (-1) ×ˢ Set.Ioc (-V_max) 0 := fun q hq =>
        ⟨lt_of_lt_of_le hu₁ hq.1.1, lt_of_lt_of_le (neg_lt_neg hw_max_lt) hq.2.1, hq.2.2⟩
      obtain ⟨M_hR, hM_hR⟩ := hRect_comp.exists_bound_of_continuousOn
        (hspec.h_cont.mono hRect_sub)
      obtain ⟨M_JK, hM_JK⟩ := hK.exists_bound_of_continuousOn
        (hJ_smooth.continuousOn.mono hφ_sub)
      have hpφ_cont : Continuous (pderiv4 σ φ) :=
        ((hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hpφ_supp : HasCompactSupport (pderiv4 σ φ) :=
        hφ_supp.of_isClosed_subset (isClosed_tsupport _) hpφ_sub
      let bound_lhs : Vec4 → ℝ := fun y => |M_hR| * |M_JK| * |pderiv4 σ φ y|
      have hbound_lhs_int : Integrable bound_lhs volume :=
        ((hpφ_cont.abs).integrable_of_hasCompactSupport hpφ_supp.norm).const_mul
          (|M_hR| * |M_JK|)
      refine tendsto_integral_of_dominated_convergence bound_lhs ?_ hbound_lhs_int ?_ ?_
      · intro n
        have hcont_n : Continuous (fun y : Vec4 => H_reg n y * pderiv4 σ φ y) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ U_φ
          · exact (((hH_reg_c1 n).continuousOn.continuousAt (hU_φ_open.mem_nhds hy)).mul
              hpφ_cont.continuousAt)
          · have hy_not : y ∉ tsupport (pderiv4 σ φ) :=
              fun hts => hy (hK_sub_Uφ (hpφ_sub hts))
            have hev0 : (fun z : Vec4 => H_reg n z * pderiv4 σ φ z) =ᶠ[𝓝 y] fun _ => 0 := by
              filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hy_not]
                with z hz
              simp [image_eq_zero_of_notMem_tsupport hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont_n.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs]
        by_cases hyK : y ∈ K
        · have hyU : y ∈ U_φ := hK_sub_Uφ hyK
          have hreg := regNegAbs_mem_Ioo (hε_pos n) hyU.2.2.2
          have hq_mem : (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) ∈ Rect_h :=
            ⟨⟨hyU.2.1.le, hyU.2.2.1.le⟩, ⟨by linarith [hreg.1, hε_lt n], hreg.2.le⟩⟩
          have hh_le : |h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1))| ≤ |M_hR| :=
            (Real.norm_eq_abs _ ▸ hM_hR _ hq_mem).trans (le_abs_self _)
          have hJ_le : |J y| ≤ |M_JK| :=
            (Real.norm_eq_abs _ ▸ hM_JK y hyK).trans (le_abs_self _)
          simp only [H_reg, hyU, ↓reduceIte, abs_mul, bound_lhs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hh_le hJ_le (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        · have hp0 : pderiv4 σ φ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hts => hyK (hpφ_sub hts)
          simp [bound_lhs, hp0]
      · refine Filter.Eventually.of_forall fun y => ?_
        by_cases hyK : y ∈ K
        · have hyU : y ∈ U_φ := hK_sub_Uφ hyK
          have hy_tgt : y ∈ c.target := hφ_sub hyK
          have hρ_lim : Tendsto (fun n : ℕ => regNegAbs (ε_seq n) (Ψ y 1))
              atTop (𝓝 (-|Ψ y 1|)) := by
            unfold regNegAbs
            have h1 : Tendsto (fun n : ℕ => (Ψ y 1) ^ 2 + (ε_seq n) ^ 2)
                atTop (𝓝 ((Ψ y 1) ^ 2 + 0 ^ 2)) :=
              tendsto_const_nhds.add (hε_tendsto.pow 2)
            have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).neg
            simpa [Real.sqrt_sq_eq_abs] using h2
          have hpt_lim : (Ψ y 0, -|Ψ y 1|) ∈ Set.Ioi (-1) ×ˢ Set.Ioc (-V_max) 0 := by
            have hd := (c.symm y).2
            have habs : |Ψ y 1| < V_max := abs_lt.mpr ⟨hd.2.1, hd.2.2⟩
            exact ⟨hd.1, by linarith, neg_nonpos.mpr (abs_nonneg _)⟩
          have hseq_in : ∀ n : ℕ,
              (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) ∈ Set.Ioi (-1) ×ˢ Set.Ioc (-V_max) 0 := by
            intro n
            have hreg := regNegAbs_mem_Ioo (hε_pos n) hyU.2.2.2
            exact ⟨lt_trans hu₁ hyU.2.1, by linarith [hreg.1, hε_lt n, hw_max_lt], hreg.2.le⟩
          have hpair_lim : Tendsto (fun n : ℕ => (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)))
              atTop (𝓝[Set.Ioi (-1) ×ˢ Set.Ioc (-V_max) 0] (Ψ y 0, -|Ψ y 1|)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨tendsto_const_nhds.prodMk_nhds hρ_lim, Filter.Eventually.of_forall hseq_in⟩
          have hh_lim := (hspec.h_cont (Ψ y 0, -|Ψ y 1|) hpt_lim).tendsto.comp hpair_lim
          have hmul_lim := (hh_lim.mul (tendsto_const_nhds (x := J y))).mul (tendsto_const_nhds (x := pderiv4 σ φ y))
          simpa only [H_reg, H_lim, hyU, ↓reduceIte, Set.indicator_of_mem hy_tgt, Function.comp_def] using hmul_lim
        · have hp0 : pderiv4 σ φ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hts => hyK (hpφ_sub hts)
          simp [hp0]
    -- 2. Dominated convergence on RHS: ∫ pderiv4 σ (H_reg n) y * φ y → ∫ D_term σ y * φ y
    have hrhs_tendsto : Tendsto (fun n : ℕ => ∫ y : Vec4, pderiv4 σ (H_reg n) y * φ y)
        atTop (𝓝 (∫ y : Vec4, D_term σ y * φ y)) := by
      obtain ⟨C_box, hC_nn, hC_bound⟩ :=
        hspec.h_bound u₁ u₂ w_max hu₁ hu₁₂ hw_max_pos hw_max_lt
      let Rect_h : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-w_max) 0
      have hRect_comp : IsCompact Rect_h := isCompact_Icc.prod isCompact_Icc
      have hRect_sub : Rect_h ⊆ Set.Ioi (-1) ×ˢ Set.Ioc (-V_max) 0 := fun q hq =>
        ⟨lt_of_lt_of_le hu₁ hq.1.1, lt_of_lt_of_le (neg_lt_neg hw_max_lt) hq.2.1, hq.2.2⟩
      obtain ⟨M_hR, hM_hR⟩ := hRect_comp.exists_bound_of_continuousOn
        (hspec.h_cont.mono hRect_sub)
      obtain ⟨M_p0, hM_p0⟩ := hK.exists_bound_of_continuousOn ((hpΨ_cont σ 0).mono hφ_sub)
      obtain ⟨M_p1, hM_p1⟩ := hK.exists_bound_of_continuousOn ((hpΨ_cont σ 1).mono hφ_sub)
      obtain ⟨M_JK, hM_JK⟩ := hK.exists_bound_of_continuousOn (hJ_smooth.continuousOn.mono hφ_sub)
      obtain ⟨M_pJ, hM_pJ⟩ := hK.exists_bound_of_continuousOn ((hpJ_cont σ).mono hφ_sub)
      obtain ⟨M_φ, hM_φ⟩ := hK.exists_bound_of_continuousOn hφ_smooth.continuous.continuousOn
      let M_rhs : ℝ :=
        (C_box * (|M_p0| + |M_p1|) * |M_JK| + |M_hR| * |M_pJ|) * |M_φ|
      let bound_rhs : Vec4 → ℝ :=
        K.indicator (fun y : Vec4 => M_rhs * (1 + E_dom (|Ψ y 1|)))
      have hbound_rhs_int : Integrable bound_rhs volume := by
        rw [integrable_indicator_iff hK.isClosed.measurableSet]
        have : IsFiniteMeasure (volume.restrict K) :=
          ⟨(volume.restrict_apply_univ K).trans_lt hK.measure_lt_top⟩
        have hdom_Lp : MemLp (fun y : Vec4 => M_rhs * (1 + E_dom (|Ψ y 1|)))
            (ENNReal.ofReal p) (volume.restrict K) :=
          ((memLp_const (1 : ℝ)).add
            (memLp_envelope_comp_chartSymm hp1 hV_max hE_meas hE_Lp hc hK hφ_sub)).const_mul M_rhs
        exact hdom_Lp.integrable (ENNReal.one_le_ofReal.mpr hp1)
      let S₀ : Set Vec4 := {y ∈ K | Ψ y 1 = 0}
      have hS₀_ae : ∀ᵐ y : Vec4 ∂volume, y ∉ S₀ := by
        rw [ae_iff]
        simpa [Classical.not_not] using volume_chartSymm_coord1_zero hc hK hφ_sub
      refine tendsto_integral_of_dominated_convergence bound_rhs ?_ hbound_rhs_int ?_ ?_
      · intro n
        have hpH_cont_U : ContinuousOn (pderiv4 σ (H_reg n)) U_φ := by
          intro z hz
          have hcd : ContDiffAt ℝ 1 (H_reg n) z :=
            (hH_reg_c1 n).contDiffAt (hU_φ_open.mem_nhds hz)
          exact (contDiffAt_pderiv4 (n := 0) σ hcd (by simp)).continuousAt.continuousWithinAt
        have hcont_n : Continuous (fun y : Vec4 => pderiv4 σ (H_reg n) y * φ y) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ U_φ
          · exact (hpH_cont_U.continuousAt (hU_φ_open.mem_nhds hy)).mul hφ_smooth.continuous.continuousAt
          · have hy_not : y ∉ K := fun hts => hy (hK_sub_Uφ hts)
            have hev0 : (fun z : Vec4 => pderiv4 σ (H_reg n) z * φ z) =ᶠ[𝓝 y] fun _ => 0 := by
              filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hy_not]
                with z hz
              simp [image_eq_zero_of_notMem_tsupport hz]
            exact continuousAt_const.congr hev0.symm
        exact hcont_n.aestronglyMeasurable
      · intro n
        filter_upwards [hS₀_ae] with y hy_notS₀
        rw [Real.norm_eq_abs]
        by_cases hyK : y ∈ K
        · have hw_ne : Ψ y 1 ≠ 0 := fun h0 => hy_notS₀ ⟨hyK, h0⟩
          have hyU : y ∈ U_φ := hK_sub_Uφ hyK
          dsimp only [bound_rhs]
          rw [Set.indicator_of_mem hyK, hpH_eq n hyU]
          have hreg := regNegAbs_mem_Ioo (hε_pos n) hyU.2.2.2
          have hw_reg_mem : regNegAbs (ε_seq n) (Ψ y 1) ∈ Set.Ioo (-w_max) 0 :=
            ⟨by linarith [hreg.1, hε_lt n], hreg.2⟩
          have hu_mem : Ψ y 0 ∈ Set.Icc u₁ u₂ := ⟨hyU.2.1.le, hyU.2.2.1.le⟩
          obtain ⟨hb_u, hb_w⟩ := hC_bound (Ψ y 0) hu_mem _ hw_reg_mem
          -- Use AntitoneOn E_dom on (0, V_max): 0 < |Ψ y 1| ≤ -regNegAbs (ε_seq n) (Ψ y 1) < V_max
          have habs_pos : 0 < |Ψ y 1| := abs_pos.mpr hw_ne
          have habs_le_reg : |Ψ y 1| ≤ -regNegAbs (ε_seq n) (Ψ y 1) :=
            abs_le_neg_regNegAbs (ε_seq n) (Ψ y 1)
          have hreg_lt_V : -regNegAbs (ε_seq n) (Ψ y 1) < V_max := by
            linarith [hw_reg_mem.1, hw_max_lt]
          have hE_le : E_dom (-regNegAbs (ε_seq n) (Ψ y 1)) ≤ E_dom (|Ψ y 1|) :=
            hE_anti ⟨habs_pos, lt_of_le_of_lt habs_le_reg hreg_lt_V⟩
              ⟨lt_of_lt_of_le habs_pos habs_le_reg, hreg_lt_V⟩ habs_le_reg
          have hbu' : |deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0)| ≤
              C_box * (1 + E_dom (|Ψ y 1|)) :=
            hb_u.trans (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
          have hbw' : |deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1))| ≤
              C_box * (1 + E_dom (|Ψ y 1|)) :=
            hb_w.trans (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
          have hE_nn : 0 ≤ E_dom (|Ψ y 1|) :=
            hE_nonneg (|Ψ y 1|) ⟨habs_pos, lt_of_le_of_lt habs_le_reg hreg_lt_V⟩
          have h1E_nn : 0 ≤ 1 + E_dom (|Ψ y 1|) := by linarith
          have h1E_ge1 : 1 ≤ 1 + E_dom (|Ψ y 1|) := by linarith
          have hρ'_le : |-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)| ≤ 1 :=
            abs_deriv_regNegAbs_le_one (hε_pos n) (Ψ y 1)
          have hq_mem : (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) ∈ Rect_h :=
            ⟨hu_mem, ⟨hw_reg_mem.1.le, hw_reg_mem.2.le⟩⟩
          have hh_le : |h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1))| ≤ |M_hR| :=
            (Real.norm_eq_abs _ ▸ hM_hR _ hq_mem).trans (le_abs_self _)
          have hp0_le : |pderiv4 σ (fun z => Ψ z 0) y| ≤ |M_p0| :=
            (Real.norm_eq_abs _ ▸ hM_p0 y hyK).trans (le_abs_self _)
          have hp1_le : |pderiv4 σ (fun z => Ψ z 1) y| ≤ |M_p1| :=
            (Real.norm_eq_abs _ ▸ hM_p1 y hyK).trans (le_abs_self _)
          have hJ_le : |J y| ≤ |M_JK| :=
            (Real.norm_eq_abs _ ▸ hM_JK y hyK).trans (le_abs_self _)
          have hpJ_le : |pderiv4 σ J y| ≤ |M_pJ| :=
            (Real.norm_eq_abs _ ▸ hM_pJ y hyK).trans (le_abs_self _)
          have hφ_le : |φ y| ≤ |M_φ| :=
            (Real.norm_eq_abs _ ▸ hM_φ y hyK).trans (le_abs_self _)
          rw [abs_mul]
          have hinner_le :
              |(deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
                  pderiv4 σ (fun z => Ψ z 0) y +
                deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
                  (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
                  pderiv4 σ (fun z => Ψ z 1) y) * J y +
                h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)) * pderiv4 σ J y| ≤
              (C_box * (|M_p0| + |M_p1|) * |M_JK| + |M_hR| * |M_pJ|) *
                (1 + E_dom (|Ψ y 1|)) := by
            have ht1 : |deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
                pderiv4 σ (fun z => Ψ z 0) y| ≤
                (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p0| := by
              rw [abs_mul]
              exact mul_le_mul hbu' hp0_le (abs_nonneg _) (mul_nonneg hC_nn h1E_nn)
            have ht2 : |deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
                (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
                pderiv4 σ (fun z => Ψ z 1) y| ≤
                (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p1| := by
              rw [abs_mul, abs_mul]
              have hbw1 : |deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1))| *
                  |-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)| ≤
                  (C_box * (1 + E_dom (|Ψ y 1|))) * 1 :=
                mul_le_mul hbw' hρ'_le (abs_nonneg _) (mul_nonneg hC_nn h1E_nn)
              rw [mul_one] at hbw1
              exact mul_le_mul hbw1 hp1_le (abs_nonneg _) (mul_nonneg hC_nn h1E_nn)
            have hpart1 : |(deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
                  pderiv4 σ (fun z => Ψ z 0) y +
                deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
                  (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
                  pderiv4 σ (fun z => Ψ z 1) y) * J y| ≤
                C_box * (|M_p0| + |M_p1|) * |M_JK| * (1 + E_dom (|Ψ y 1|)) := by
              rw [abs_mul]
              have hsum : |deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
                  pderiv4 σ (fun z => Ψ z 0) y +
                deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
                  (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
                  pderiv4 σ (fun z => Ψ z 1) y| ≤
                  C_box * (|M_p0| + |M_p1|) * (1 + E_dom (|Ψ y 1|)) := by
                calc _ ≤ (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p0| +
                      (C_box * (1 + E_dom (|Ψ y 1|))) * |M_p1| :=
                      (abs_add_le _ _).trans (add_le_add ht1 ht2)
                  _ = C_box * (|M_p0| + |M_p1|) * (1 + E_dom (|Ψ y 1|)) := by ring
              calc _ ≤ (C_box * (|M_p0| + |M_p1|) * (1 + E_dom (|Ψ y 1|))) * |M_JK| :=
                    mul_le_mul hsum hJ_le (abs_nonneg _)
                      (mul_nonneg (mul_nonneg hC_nn (by positivity)) h1E_nn)
                _ = C_box * (|M_p0| + |M_p1|) * |M_JK| * (1 + E_dom (|Ψ y 1|)) := by ring
            have hpart2 : |h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)) * pderiv4 σ J y| ≤
                |M_hR| * |M_pJ| * (1 + E_dom (|Ψ y 1|)) := by
              rw [abs_mul]
              calc _ ≤ |M_hR| * |M_pJ| * 1 := by
                    rw [mul_one]
                    exact mul_le_mul hh_le hpJ_le (abs_nonneg _) (abs_nonneg _)
                _ ≤ |M_hR| * |M_pJ| * (1 + E_dom (|Ψ y 1|)) :=
                    mul_le_mul_of_nonneg_left h1E_ge1 (by positivity)
            calc _ ≤ C_box * (|M_p0| + |M_p1|) * |M_JK| * (1 + E_dom (|Ψ y 1|)) +
                  |M_hR| * |M_pJ| * (1 + E_dom (|Ψ y 1|)) :=
                  (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
              _ = (C_box * (|M_p0| + |M_p1|) * |M_JK| + |M_hR| * |M_pJ|) *
                  (1 + E_dom (|Ψ y 1|)) := by ring
          calc _ ≤ ((C_box * (|M_p0| + |M_p1|) * |M_JK| + |M_hR| * |M_pJ|) *
                (1 + E_dom (|Ψ y 1|))) * |M_φ| :=
                mul_le_mul hinner_le hφ_le (abs_nonneg _)
                  (mul_nonneg (by positivity) h1E_nn)
            _ = M_rhs * (1 + E_dom (|Ψ y 1|)) := by dsimp [M_rhs]; ring
        · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
          simp [bound_rhs, Set.indicator_of_notMem hyK, hφ0]
      · filter_upwards [hS₀_ae] with y hy_notS₀
        by_cases hyK : y ∈ K
        · have hw_ne : Ψ y 1 ≠ 0 := fun h0 => hy_notS₀ ⟨hyK, h0⟩
          have hyU : y ∈ U_φ := hK_sub_Uφ hyK
          have hy_tgt : y ∈ c.target := hφ_sub hyK
          have hpt_lim : (Ψ y 0, -|Ψ y 1|) ∈ U_half := by
            have hd := (c.symm y).2
            have habs : |Ψ y 1| < V_max := abs_lt.mpr ⟨hd.2.1, hd.2.2⟩
            exact ⟨hd.1, by linarith, neg_lt_zero.mpr (abs_pos.mpr hw_ne)⟩
          have hρ_lim : Tendsto (fun n : ℕ => regNegAbs (ε_seq n) (Ψ y 1))
              atTop (𝓝 (-|Ψ y 1|)) := by
            unfold regNegAbs
            have h1 : Tendsto (fun n : ℕ => (Ψ y 1) ^ 2 + (ε_seq n) ^ 2)
                atTop (𝓝 ((Ψ y 1) ^ 2 + 0 ^ 2)) :=
              tendsto_const_nhds.add (hε_tendsto.pow 2)
            have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).neg
            simpa [Real.sqrt_sq_eq_abs] using h2
          have hpair_lim : Tendsto (fun n : ℕ => (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)))
              atTop (𝓝 (Ψ y 0, -|Ψ y 1|)) :=
            tendsto_const_nhds.prodMk_nhds hρ_lim
          have hseq_half : ∀ n : ℕ, (Ψ y 0, regNegAbs (ε_seq n) (Ψ y 1)) ∈ U_half := by
            intro n
            have hreg := regNegAbs_mem_Ioo (hε_pos n) hyU.2.2.2
            exact ⟨lt_trans hu₁ hyU.2.1, by linarith [hreg.1, hε_lt n, hw_max_lt], hreg.2⟩
          have hdu_lim : Tendsto
              (fun n : ℕ => deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0))
              atTop (𝓝 (deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0))) := by
            have hf := (((hh_fderiv_cont.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousAt
              (hU_half_open.mem_nhds hpt_lim)).tendsto.comp hpair_lim)
            rw [← hdu_eq _ _ hpt_lim] at hf
            refine hf.congr fun n => ?_
            exact (hdu_eq _ _ (hseq_half n)).symm
          have hdw_lim : Tendsto
              (fun n : ℕ => deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)))
              atTop (𝓝 (deriv (h (Ψ y 0)) (-|Ψ y 1|))) := by
            have hf := (((hh_fderiv_cont.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).continuousAt
              (hU_half_open.mem_nhds hpt_lim)).tendsto.comp hpair_lim)
            rw [← hdw_eq _ _ hpt_lim] at hf
            refine hf.congr fun n => ?_
            exact (hdw_eq _ _ (hseq_half n)).symm
          have hh_lim : Tendsto
              (fun n : ℕ => h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)))
              atTop (𝓝 (h (Ψ y 0) (-|Ψ y 1|))) :=
            ((hspec.h_c1.continuousOn.continuousAt
              (hU_half_open.mem_nhds hpt_lim)).tendsto.comp hpair_lim)
          have hρ'_lim : Tendsto
              (fun n : ℕ => -(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2))
              atTop (𝓝 (-(if 0 < Ψ y 1 then (1 : ℝ) else -1))) := by
            have hsq_lim : Tendsto (fun n : ℕ => Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2))
                atTop (𝓝 (|Ψ y 1|)) := by
              have h1 : Tendsto (fun n : ℕ => (Ψ y 1) ^ 2 + (ε_seq n) ^ 2)
                  atTop (𝓝 ((Ψ y 1) ^ 2 + 0 ^ 2)) :=
                tendsto_const_nhds.add (hε_tendsto.pow 2)
              simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
            have hdiv := (tendsto_const_nhds (x := -(Ψ y 1))).div hsq_lim (abs_pos.mpr hw_ne).ne'
            have hsign_eq : -(Ψ y 1) / |Ψ y 1| = -(if 0 < Ψ y 1 then (1 : ℝ) else -1) := by
              rcases lt_or_gt_of_ne hw_ne with hneg | hpos
              · have hnot : ¬ (0 < Ψ y 1) := not_lt.mpr hneg.le
                rw [abs_of_neg hneg]
                simp only [hnot, ↓reduceIte]
                field_simp [hw_ne]
              · rw [abs_of_pos hpos]
                simp only [hpos, ↓reduceIte]
                field_simp [hw_ne]
            rwa [hsign_eq] at hdiv
          have htot_lim := (((((hdu_lim.mul (tendsto_const_nhds (x := pderiv4 σ (fun z => Ψ z 0) y))).add
            ((hdw_lim.mul hρ'_lim).mul (tendsto_const_nhds (x := pderiv4 σ (fun z => Ψ z 1) y)))).mul
              (tendsto_const_nhds (x := J y))).add
            (hh_lim.mul (tendsto_const_nhds (x := pderiv4 σ J y)))).mul (tendsto_const_nhds (x := φ y)))
          have heq_fn : (fun n : ℕ => pderiv4 σ (H_reg n) y * φ y) = fun n : ℕ =>
              ((deriv (fun t => h t (regNegAbs (ε_seq n) (Ψ y 1))) (Ψ y 0) *
                  pderiv4 σ (fun z => Ψ z 0) y +
                deriv (h (Ψ y 0)) (regNegAbs (ε_seq n) (Ψ y 1)) *
                  (-(Ψ y 1) / Real.sqrt ((Ψ y 1) ^ 2 + (ε_seq n) ^ 2)) *
                  pderiv4 σ (fun z => Ψ z 1) y) * J y +
                h (Ψ y 0) (regNegAbs (ε_seq n) (Ψ y 1)) * pderiv4 σ J y) * φ y := by
            ext n; rw [hpH_eq n hyU]
          rw [heq_fn]
          have hD_val : D_term σ y =
              (deriv (fun t => h t (-|Ψ y 1|)) (Ψ y 0) * pderiv4 σ (fun z => Ψ z 0) y +
                deriv (h (Ψ y 0)) (-|Ψ y 1|) *
                  (-(if 0 < Ψ y 1 then (1 : ℝ) else -1)) * pderiv4 σ (fun z => Ψ z 1) y) * J y +
                h (Ψ y 0) (-|Ψ y 1|) * pderiv4 σ J y := by
            dsimp only [D_term]
            have hy_Unz : y ∈ U_nz := ⟨hy_tgt, hw_ne⟩; rw [Set.indicator_of_mem hy_Unz]
          rwa [hD_val]
        · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
          simp [hφ0]
    have hrhs_neg := hrhs_tendsto.neg
    have hlhs_eq : (fun n : ℕ => ∫ y : Vec4, H_reg n y * pderiv4 σ φ y) =
        (fun n : ℕ => -(∫ y : Vec4, pderiv4 σ (H_reg n) y * φ y)) :=
      funext hibp_n
    rw [← hlhs_eq] at hrhs_neg
    exact tendsto_nhds_unique hlhs_tendsto hrhs_neg
  · have hK_emp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have hφ0 : ∀ y : Vec4, φ y = 0 := fun y =>
      image_eq_zero_of_notMem_tsupport (by simp [K, hK_emp] : y ∉ K)
    have hpφ0 : ∀ y : Vec4, pderiv4 σ φ y = 0 := fun y =>
      image_eq_zero_of_notMem_tsupport fun hts => by
        have := hpφ_sub hts; simp [K, hK_emp] at this
    simp [hφ0, hpφ0]

/-! ### Subsection 4D: `EvenReflectionExtensionSpec4` and Main Reflection Extension Theorem -/

/-- Smooth bounded sigmoid `θ₀(s) = (s - 1) / √(1 + (s - 1)²)` crossing `0` at `s = 1` with
`|θ₀(s)| < 1` and `θ₀'(s) > 0` for all `s ∈ ℝ`. -/
private def crossingSigmoid (s : ℝ) : ℝ :=
  (s - 1) / Real.sqrt (1 + (s - 1) ^ 2)

private lemma crossingSigmoid_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) crossingSigmoid := by
  unfold crossingSigmoid
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => s - 1) := contDiff_id.sub contDiff_const
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 1 + (s - 1) ^ 2) :=
    contDiff_const.add (hnum.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (1 + (s - 1) ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun s =>
      ContDiffAt.sqrt hpoly.contDiffAt (by positivity)
  exact contDiff_iff_contDiffAt.mpr fun s =>
    hnum.contDiffAt.div hden.contDiffAt
      ((Real.sqrt_pos.mpr (by positivity : 0 < 1 + (s - 1) ^ 2)).ne')

private lemma abs_crossingSigmoid_lt_one (s : ℝ) :
    |crossingSigmoid s| < 1 := by
  unfold crossingSigmoid
  have hpos : 0 < Real.sqrt (1 + (s - 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

private lemma crossingSigmoid_one : crossingSigmoid 1 = 0 := by
  simp [crossingSigmoid]

private lemma crossingSigmoid_neg_of_lt_one {s : ℝ} (hs : s < 1) :
    crossingSigmoid s < 0 := by
  unfold crossingSigmoid
  exact div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))

private lemma crossingSigmoid_nonpos_of_le_one {s : ℝ} (hs : s ≤ 1) :
    crossingSigmoid s ≤ 0 := by
  unfold crossingSigmoid
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

private lemma hasDerivAt_crossingSigmoid (s : ℝ) :
    HasDerivAt crossingSigmoid
      (1 / ((1 + (s - 1) ^ 2) * Real.sqrt (1 + (s - 1) ^ 2))) s := by
  unfold crossingSigmoid
  have hp_pos : 0 < 1 + (s - 1) ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + (s - 1) ^ 2) := Real.sqrt_pos.mpr hp_pos
  have hnum : HasDerivAt (fun r : ℝ => r - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hpoly : HasDerivAt (fun r : ℝ => 1 + (r - 1) ^ 2) (2 * (s - 1)) s := by
    have hmul := hnum.mul hnum
    have hpow : HasDerivAt (fun r : ℝ => (r - 1) ^ 2) (2 * (s - 1)) s := by
      convert hmul using 1
      · ext r; dsimp; ring
      · ring
    exact hpow.const_add (1 : ℝ)
  have hden : HasDerivAt (fun r : ℝ => Real.sqrt (1 + (r - 1) ^ 2))
      ((2 * (s - 1)) / (2 * Real.sqrt (1 + (s - 1) ^ 2))) s :=
    hpoly.sqrt hp_pos.ne'
  have hquot := hnum.div hden hsq_pos.ne'
  convert hquot using 1
  have hsq_sq : Real.sqrt (1 + (s - 1) ^ 2) ^ 2 = 1 + (s - 1) ^ 2 :=
    Real.sq_sqrt hp_pos.le
  have hsq_ne : Real.sqrt (1 + (s - 1) ^ 2) ≠ 0 := hsq_pos.ne'
  have hp_ne : 1 + (s - 1) ^ 2 ≠ 0 := hp_pos.ne'
  field_simp [hsq_ne, hp_ne]
  nlinarith [hsq_sq]

private lemma deriv_crossingSigmoid_pos (s : ℝ) :
    0 < deriv crossingSigmoid s := by
  rw [(hasDerivAt_crossingSigmoid s).deriv]
  have hp_pos : 0 < 1 + (s - 1) ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + (s - 1) ^ 2) := Real.sqrt_pos.mpr hp_pos
  positivity

/-- Complete specification for constructing a future `C⁰ ∩ W^{1,p}_{loc}` extension of
`(futureHorizonDomain4, D.metric, D.timeOrient)` across `{w = 0}` onto
`extHorizonDomain4 V_max` via even reflection `(u, w) ↦ (u, -|w|)`. -/
structure EvenReflectionExtensionSpec4 (D : DiagDoubleNullData4) (p : ℝ) where
  hp1 : 1 ≤ p
  V_max : ℝ
  coord : HorizonCoordChange4 V_max
  s₀_half : ℝ → ℝ → ℝ
  A_half : ℝ → ℝ → ℝ
  F₁_half : ℝ → ℝ → ℝ
  F₂_half : ℝ → ℝ → ℝ
  E_dom : ℝ → ℝ
  hE_meas : Measurable E_dom
  hE_nonneg : ∀ r ∈ Set.Ioo 0 V_max, 0 ≤ E_dom r
  hE_anti : AntitoneOn E_dom (Set.Ioo 0 V_max)
  hE_Lp : MemLp E_dom (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 V_max))
  hs₀_spec : ReflectedHalfCoeffSpec4 V_max E_dom s₀_half
  hA_spec : ReflectedHalfCoeffSpec4 V_max E_dom A_half
  hF₁_spec : ReflectedHalfCoeffSpec4 V_max E_dom F₁_half
  hF₂_spec : ReflectedHalfCoeffSpec4 V_max E_dom F₂_half
  hA_half_pos : ∀ u : ℝ, -1 < u → ∀ w ∈ Set.Ioc (-V_max) 0, 0 < A_half u w
  hF₁_half_pos : ∀ u : ℝ, -1 < u → ∀ w ∈ Set.Ioc (-V_max) 0, 0 < F₁_half u w
  hF₂_half_pos : ∀ u : ℝ, -1 < u → ∀ w ∈ Set.Ioc (-V_max) 0, 0 < F₂_half u w
  hisom_uu : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
    s₀_half u (coord.W_emb u v) =
      4 * A_half u (coord.W_emb u v) * deriv (fun t => coord.W_emb t v) u
  hisom_uv : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
    A_half u (coord.W_emb u v) * deriv (coord.W_emb u) v = D.A u v
  hisom_11 : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
    F₁_half u (coord.W_emb u v) = D.F₁ u v
  hisom_22 : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
    F₂_half u (coord.W_emb u v) = D.F₂ u v

namespace EvenReflectionExtensionSpec4

lemma reflPair_mem_half {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) (z : extHorizonDomain4 S.V_max) :
    ((z : Vec4) 0, -|(z : Vec4) 1|) ∈ Set.Ioi (-1) ×ˢ Set.Ioc (-S.V_max) 0 := by
  have habs : |(z : Vec4) 1| < S.V_max := abs_lt.mpr ⟨z.2.2.1, z.2.2.2⟩
  exact ⟨z.2.1, neg_lt_neg habs, neg_nonpos.mpr (abs_nonneg _)⟩

lemma continuous_reflCoeff {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (fun q : ℝ × ℝ => h q.1 q.2) (Set.Ioi (-1) ×ˢ Set.Ioc (-S.V_max) 0)) :
    Continuous (fun z : extHorizonDomain4 S.V_max => h ((z : Vec4) 0) (-|(z : Vec4) 1|)) := by
  have hpair : Continuous (fun z : extHorizonDomain4 S.V_max =>
      ((z : Vec4) 0, -|(z : Vec4) 1|)) :=
    ((coordCLM4 0).continuous.comp continuous_subtype_val).prodMk
      (continuous_neg.comp (continuous_abs.comp ((coordCLM4 1).continuous.comp continuous_subtype_val)))
  exact hh.comp_continuous hpair S.reflPair_mem_half

/-- Even-reflected continuous Lorentzian metric on `extHorizonDomain4 S.V_max`. -/
def g_ext {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) :
    ContinuousLorentzianMetric4 (extHorizonDomain4 S.V_max) :=
  continuousLorentzianOfGenDoubleNull (extHorizonDomain4 S.V_max)
    (fun z => S.s₀_half ((z : Vec4) 0) (-|(z : Vec4) 1|))
    (fun z => S.A_half ((z : Vec4) 0) (-|(z : Vec4) 1|))
    (fun z => S.F₁_half ((z : Vec4) 0) (-|(z : Vec4) 1|))
    (fun z => S.F₂_half ((z : Vec4) 0) (-|(z : Vec4) 1|))
    (S.continuous_reflCoeff S.hs₀_spec.h_cont)
    (S.continuous_reflCoeff S.hA_spec.h_cont)
    (S.continuous_reflCoeff S.hF₁_spec.h_cont)
    (S.continuous_reflCoeff S.hF₂_spec.h_cont)
    (fun z => S.hA_half_pos _ (S.reflPair_mem_half z).1 _ (S.reflPair_mem_half z).2)
    (fun z => S.hF₁_half_pos _ (S.reflPair_mem_half z).1 _ (S.reflPair_mem_half z).2)
    (fun z => S.hF₂_half_pos _ (S.reflPair_mem_half z).1 _ (S.reflPair_mem_half z).2)

/-- Half-space `(a, b)` matrix entry of `genDoubleNullMat4`. -/
def coeffHalf {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) (a b : Fin 4) (u w : ℝ) : ℝ :=
  genDoubleNullMat4 (S.s₀_half u w) (S.A_half u w) (S.F₁_half u w) (S.F₂_half u w) a b

lemma coeffHalf_spec {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) (a b : Fin 4) :
    ReflectedHalfCoeffSpec4 S.V_max S.E_dom (S.coeffHalf a b) := by
  fin_cases a <;> fin_cases b <;>
    dsimp only [coeffHalf, genDoubleNullMat4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · exact S.hs₀_spec
  · exact reflectedHalfCoeffSpec4_const_mul (-2) S.hA_spec
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_const_mul (-2) S.hA_spec
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact S.hF₁_spec
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact reflectedHalfCoeffSpec4_zero S.V_max S.E_dom
  · exact S.hF₂_spec

lemma hasWeakChartDerivatives {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) :
    HasWeakChartDerivativesInLpLoc4 S.g_ext p := by
  intro c hc
  let Ψ : Vec4 → Vec4 := fun y => (c.symm y : Vec4)
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ c.target := openChartSymm_contDiffOn hc
  let J_ab : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ := fun a b μ ν y =>
    (fderiv ℝ Ψ y (basisVec4 μ) a) * (fderiv ℝ Ψ y (basisVec4 ν) b)
  have hJ_smooth : ∀ a b μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (J_ab a b μ ν) c.target := by
    intro a b μ ν
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) c.target :=
      hΨ_cd.fderiv_of_isOpen c.open_target (by simp)
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => fderiv ℝ Ψ y (basisVec4 μ) a) c.target :=
      (coordCLM4 a).contDiff.comp_contDiffOn (hf.clm_apply contDiffOn_const)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => fderiv ℝ Ψ y (basisVec4 ν) b) c.target :=
      (coordCLM4 b).contDiff.comp_contDiffOn (hf.clm_apply contDiffOn_const)
    exact h1.mul h2
  have hex_term : ∀ a b μ ν : Fin 4,
      ∃ D_term : Fin 4 → Vec4 → ℝ,
        (∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
          ∀ σ : Fin 4, MemLp (D_term σ) (ENNReal.ofReal p) (volume.restrict K)) ∧
        (∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ c.target →
          ∀ σ : Fin 4,
            (∫ y : Vec4,
              c.target.indicator
                (fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) y *
                pderiv4 σ φ y) =
              -(∫ y : Vec4, D_term σ y * φ y)) :=
    fun a b μ ν => weakDeriv_reflectedHalfCoeff_mul_smooth
      S.hp1 S.coord.hV_max S.hE_meas S.hE_nonneg S.hE_anti S.hE_Lp
      (S.coeffHalf_spec a b) hc (hJ_smooth a b μ ν)
  let D_ab : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ :=
    fun a b μ ν => Classical.choose (hex_term a b μ ν)
  have hD_ab_Lp : ∀ a b μ ν : Fin 4, ∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
      ∀ σ : Fin 4, MemLp (D_ab a b μ ν σ) (ENNReal.ofReal p) (volume.restrict K) :=
    fun a b μ ν => (Classical.choose_spec (hex_term a b μ ν)).1
  have hD_ab_ibp : ∀ a b μ ν : Fin 4, ∀ φ : Vec4 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ c.target →
      ∀ σ : Fin 4,
        (∫ y : Vec4,
          c.target.indicator
            (fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) y *
            pderiv4 σ φ y) =
          -(∫ y : Vec4, D_ab a b μ ν σ y * φ y) :=
    fun a b μ ν => (Classical.choose_spec (hex_term a b μ ν)).2
  let D_tot : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ :=
    fun σ μ ν y => ∑ a : Fin 4, ∑ b : Fin 4, D_ab a b μ ν σ y
  refine ⟨D_tot, ?_, ?_⟩
  · intro K hK hKc σ μ ν
    exact memLp_finsetSum Finset.univ fun a _ =>
      memLp_finsetSum Finset.univ fun b _ =>
        hD_ab_Lp a b μ ν K hK hKc σ
  · intro φ hφ_smooth hφ_supp hφ_sub σ μ ν
    have hpφ_sub : tsupport (pderiv4 σ φ) ⊆ c.target := by
      refine Set.Subset.trans ?_ hφ_sub
      refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
      exact closure_mono fun w hw => by
        rw [Function.mem_support] at hw ⊢
        intro hfd0; apply hw; unfold pderiv4; rw [hfd0]; simp
    have hlhs_pt : ∀ y : Vec4,
        cMetricInChart4 S.g_ext c y μ ν * pderiv4 σ φ y =
          ∑ a : Fin 4, ∑ b : Fin 4,
            c.target.indicator
              (fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) y *
              pderiv4 σ φ y := by
      intro y
      by_cases hy : y ∈ c.target
      · have hcm : cMetricInChart4 S.g_ext c y μ ν =
            ∑ a : Fin 4, ∑ b : Fin 4,
              S.coeffHalf a b (Ψ y 0) (-|Ψ y 1|) * J_ab a b μ ν y := by
          have h1 := openAtlasField_eq_fderiv hc hy (basisVec4 μ)
          have h2 := openAtlasField_eq_fderiv hc hy (basisVec4 ν)
          have hform : cMetricInChart4 S.g_ext c y μ ν =
              matrixPair4
                (genDoubleNullMat4
                  (S.s₀_half (Ψ y 0) (-|Ψ y 1|))
                  (S.A_half (Ψ y 0) (-|Ψ y 1|))
                  (S.F₁_half (Ψ y 0) (-|Ψ y 1|))
                  (S.F₂_half (Ψ y 0) (-|Ψ y 1|)))
                (show Vec4 from AtlasChart.field c (basisVec4 μ) (c.symm y))
                (show Vec4 from AtlasChart.field c (basisVec4 ν) (c.symm y)) := rfl
          rw [hform, h1, h2, matrixPair4_eq_bilinForm4]
          unfold bilinForm4 coeffHalf J_ab
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
        rw [hcm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Set.indicator_of_mem hy]
      · have hp0 : pderiv4 σ φ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hts => hy (hpφ_sub hts)
        simp [hp0]
    have hint_lhs : ∀ a b : Fin 4,
        Integrable (fun y : Vec4 =>
          c.target.indicator
            (fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) y *
            pderiv4 σ φ y) volume := by
      intro a b
      have hpφ_cont : Continuous (pderiv4 σ φ) :=
        ((hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hpφ_supp : HasCompactSupport (pderiv4 σ φ) := by
        refine hφ_supp.of_isClosed_subset (isClosed_tsupport _) ?_
        refine Set.Subset.trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
        exact closure_mono fun w hw => by
          rw [Function.mem_support] at hw ⊢
          intro hfd0; apply hw; unfold pderiv4; rw [hfd0]; simp
      have hpair_c : ContinuousOn (fun z : Vec4 => (Ψ z 0, -|Ψ z 1|)) c.target :=
        ((coordCLM4 0).continuous.comp_continuousOn hΨ_cd.continuousOn).prodMk
          (continuous_neg.comp_continuousOn
            (continuous_abs.comp_continuousOn
              ((coordCLM4 1).continuous.comp_continuousOn hΨ_cd.continuousOn)))
      have hmaps_c : Set.MapsTo (fun z : Vec4 => (Ψ z 0, -|Ψ z 1|)) c.target
          (Set.Ioi (-1) ×ˢ Set.Ioc (-S.V_max) 0) :=
        fun z _ => S.reflPair_mem_half (c.symm z)
      have hc_only : ContinuousOn (fun z : Vec4 => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|)) c.target :=
        ContinuousOn.comp (g := fun q : ℝ × ℝ => S.coeffHalf a b q.1 q.2)
          (S.coeffHalf_spec a b).h_cont hpair_c hmaps_c
      have hcoeff_cont : ContinuousOn
          (fun z : Vec4 => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) c.target :=
        hc_only.mul (hJ_smooth a b μ ν).continuousOn
      have hind_cont : ContinuousOn
          (c.target.indicator fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z)
          c.target :=
        hcoeff_cont.congr fun z hz => Set.indicator_of_mem hz _
      simpa only [mul_comm] using
        integrable_mul_of_compactSupp_contOn c.open_target hpφ_cont hpφ_supp hpφ_sub hind_cont
    have hint_rhs : ∀ a b : Fin 4,
        Integrable (fun y : Vec4 => D_ab a b μ ν σ y * φ y) volume := by
      intro a b
      let K := tsupport φ
      let f_D : Vec4 → ℝ := D_ab a b μ ν σ
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨(volume.restrict_apply_univ K).trans_lt hφ_supp.measure_lt_top⟩
      have hD_intK : IntegrableOn f_D K volume :=
        (hD_ab_Lp a b μ ν K hφ_supp hφ_sub σ).integrable (ENNReal.one_le_ofReal.mpr S.hp1)
      obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuousOn hφ_smooth.continuous.continuousOn
      have hbound_int : Integrable (K.indicator fun y => |Mφ| * |f_D y|) volume := by
        rw [integrable_indicator_iff hφ_supp.isClosed.measurableSet]
        exact hD_intK.norm.const_mul |Mφ|
      have haesm_prod : AEStronglyMeasurable (fun y : Vec4 => f_D y * φ y) volume := by
        have hind_eq : (fun y : Vec4 => f_D y * φ y) =
            (fun y : Vec4 => K.indicator f_D y * φ y) := by
          ext y
          by_cases hyK : y ∈ K
          · rw [Set.indicator_of_mem hyK]
          · rw [Set.indicator_of_notMem hyK, image_eq_zero_of_notMem_tsupport hyK, mul_zero, zero_mul]
        rw [hind_eq]
        have hind_meas : AEStronglyMeasurable (K.indicator f_D) volume :=
          (aestronglyMeasurable_indicator_iff hφ_supp.isClosed.measurableSet).mpr
            hD_intK.aestronglyMeasurable
        exact hind_meas.mul hφ_smooth.continuous.aestronglyMeasurable
      refine hbound_int.mono' haesm_prod (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hyK : y ∈ K
      · rw [Set.indicator_of_mem hyK]
        change |f_D y| * |φ y| ≤ |Mφ| * |f_D y|
        rw [mul_comm |f_D y| |φ y|]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _ ▸ hMφ y hyK).trans (le_abs_self _)) (abs_nonneg (f_D y))
      · rw [Set.indicator_of_notMem hyK, image_eq_zero_of_notMem_tsupport hyK, abs_zero, mul_zero]
    have hlhs_int_eq : (∫ y : Vec4, cMetricInChart4 S.g_ext c y μ ν * pderiv4 σ φ y) =
        ∫ y : Vec4, ∑ a : Fin 4, ∑ b : Fin 4,
          c.target.indicator
            (fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) y *
            pderiv4 σ φ y :=
      integral_congr_ae (Filter.Eventually.of_forall hlhs_pt)
    rw [hlhs_int_eq, integral_finsetSum Finset.univ (fun a _ =>
      integrable_finsetSum Finset.univ (fun b _ => hint_lhs a b))]
    have hsum1 : (∑ a : Fin 4, ∫ y : Vec4, ∑ b : Fin 4,
        c.target.indicator
          (fun z => S.coeffHalf a b (Ψ z 0) (-|Ψ z 1|) * J_ab a b μ ν z) y *
          pderiv4 σ φ y) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          -(∫ y : Vec4, D_ab a b μ ν σ y * φ y) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum Finset.univ (fun b _ => hint_lhs a b)]
      refine Finset.sum_congr rfl fun b _ => hD_ab_ibp a b μ ν φ hφ_smooth hφ_supp hφ_sub σ
    rw [hsum1]
    have hrhs_pt : ∀ y : Vec4,
        D_tot σ μ ν y * φ y = ∑ a : Fin 4, ∑ b : Fin 4, D_ab a b μ ν σ y * φ y := by
      intro y
      change (∑ a : Fin 4, ∑ b : Fin 4, D_ab a b μ ν σ y) * φ y = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
    have hrhs_int_eq : (∫ y : Vec4, D_tot σ μ ν y * φ y) =
        ∫ y : Vec4, ∑ a : Fin 4, ∑ b : Fin 4, D_ab a b μ ν σ y * φ y :=
      integral_congr_ae (Filter.Eventually.of_forall hrhs_pt)
    rw [hrhs_int_eq, integral_finsetSum Finset.univ (fun a _ =>
      integrable_finsetSum Finset.univ (fun b _ => hint_rhs a b))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ (fun b _ => hint_rhs a b), Finset.sum_neg_distrib]

lemma isometry_ι {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p)
    (x : futureHorizonDomain4) (X Y : TangentSpace I₄ x) :
    S.g_ext.form (S.coord.ι x) (mfderiv I₄ I₄ S.coord.ι x X)
      (mfderiv I₄ I₄ S.coord.ι x Y) = D.metric.form x X Y := by
  let u := (x : Vec4) 0
  let v := (x : Vec4) 1
  have hu : -1 < u := x.2.1
  have hv : v ∈ Set.Ioo (-1 : ℝ) 0 := ⟨x.2.2.1, x.2.2.2⟩
  let w := S.coord.W_emb u v
  have hw : w ∈ Set.Ioo (-S.V_max) 0 := S.coord.mem_Ioo_of_mem_Ioo hu hv
  have hneg_abs : -|w| = w := by rw [abs_of_neg hw.2, neg_neg]
  have hdX := S.coord.mfderiv_ι_apply x X
  have hdY := S.coord.mfderiv_ι_apply x Y
  change matrixPair4
    (genDoubleNullMat4
      (S.s₀_half ((S.coord.ι x : Vec4) 0) (-|(S.coord.ι x : Vec4) 1|))
      (S.A_half ((S.coord.ι x : Vec4) 0) (-|(S.coord.ι x : Vec4) 1|))
      (S.F₁_half ((S.coord.ι x : Vec4) 0) (-|(S.coord.ι x : Vec4) 1|))
      (S.F₂_half ((S.coord.ι x : Vec4) 0) (-|(S.coord.ι x : Vec4) 1|)))
    (show Vec4 from mfderiv I₄ I₄ S.coord.ι x X)
    (show Vec4 from mfderiv I₄ I₄ S.coord.ι x Y) =
    matrixPair4 (D.field x) (show Vec4 from X) (show Vec4 from Y)
  have hι0 : (S.coord.ι x : Vec4) 0 = u := by simp [HorizonCoordChange4.ι, HorizonCoordChange4.embVec, mkVec4, u]
  have hι1 : (S.coord.ι x : Vec4) 1 = w := by simp [HorizonCoordChange4.ι, HorizonCoordChange4.embVec, mkVec4, u, v, w]
  rw [hι0, hι1, hneg_abs, hdX, hdY, matrixPair4_genDoubleNullMat4]
  unfold DiagDoubleNullData4.field diagDoubleNullField4
  rw [matrixPair4_diagDoubleNullMat4]
  change _ = -2 * D.A u v * ((show Vec4 from X) 0 * (show Vec4 from Y) 1 +
      (show Vec4 from X) 1 * (show Vec4 from Y) 0) +
    D.F₁ u v * ((show Vec4 from X) 2 * (show Vec4 from Y) 2) +
    D.F₂ u v * ((show Vec4 from X) 3 * (show Vec4 from Y) 3)
  simp only [mkVec4_at_0, mkVec4_at_1, mkVec4_at_2, mkVec4_at_3]
  have his_uu := S.hisom_uu u hu v hv
  have his_uv := S.hisom_uv u hu v hv
  have his_11 := S.hisom_11 u hu v hv
  have his_22 := S.hisom_22 u hu v hv
  change S.s₀_half u w = 4 * S.A_half u w * deriv (fun t => S.coord.W_emb t v) u at his_uu
  change S.A_half u w * deriv (S.coord.W_emb u) v = D.A u v at his_uv
  change S.F₁_half u w = D.F₁ u v at his_11
  change S.F₂_half u w = D.F₂ u v at his_22
  rw [his_uu, ← his_uv, his_11, his_22]
  ring

lemma futureBoundary_nonempty {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) :
    (futureBoundary4 D.metric D.timeOrient S.g_ext S.coord.ι).Nonempty := by
  have hV : 0 < S.V_max := S.coord.hV_max
  let p_ext : extHorizonDomain4 S.V_max :=
    ⟨mkVec4 1 0 0 0, by
      refine ⟨?_, ?_, ?_⟩ <;> simp [mkVec4, hV]⟩
  refine ⟨p_ext, ?_, ?_⟩
  · rw [S.coord.range_ι]
    simp [p_ext, mkVec4]
  · -- Compact box K_γ = [0, 2] × [-V_max / 2, 0] for bounding s₀_half above and A_half below
    let K_γ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (-S.V_max / 2) 0
    have hK_γ_comp : IsCompact K_γ := isCompact_Icc.prod isCompact_Icc
    have hK_γ_ne : K_γ.Nonempty := ⟨(1, 0), ⟨by norm_num, by norm_num⟩, ⟨by linarith, le_rfl⟩⟩
    have hK_γ_sub : K_γ ⊆ Set.Ioi (-1) ×ˢ Set.Ioc (-S.V_max) 0 := by
      rintro ⟨u, w⟩ ⟨⟨hu1, _⟩, ⟨hw1, hw2⟩⟩
      change (0 : ℝ) ≤ u at hu1
      change -S.V_max / 2 ≤ w at hw1
      change w ≤ 0 at hw2
      exact ⟨show -1 < u by linarith, ⟨show -S.V_max < w by linarith, hw2⟩⟩
    obtain ⟨q_amin, hq_amin_K, hq_amin⟩ :=
      hK_γ_comp.exists_isMinOn hK_γ_ne (S.hA_spec.h_cont.mono hK_γ_sub)
    let a_min : ℝ := S.A_half q_amin.1 q_amin.2
    have ha_min_pos : 0 < a_min :=
      S.hA_half_pos q_amin.1 (hK_γ_sub hq_amin_K).1 q_amin.2 (hK_γ_sub hq_amin_K).2
    obtain ⟨M_s, hM_s⟩ :=
      hK_γ_comp.exists_bound_of_continuousOn (S.hs₀_spec.h_cont.mono hK_γ_sub)
    let ε_u : ℝ := min (1 / 2 : ℝ) (S.V_max * a_min / (2 * (|M_s| + 1)))
    have hε_u_pos : 0 < ε_u := lt_min (by norm_num) (by positivity)
    have hε_u_le_half : ε_u ≤ 1 / 2 := min_le_left _ _
    have hε_u_bound : |M_s| * ε_u < a_min * S.V_max := by
      have hle : ε_u ≤ S.V_max * a_min / (2 * (|M_s| + 1)) := min_le_right _ _
      have h1 : |M_s| * ε_u ≤ |M_s| * (S.V_max * a_min / (2 * (|M_s| + 1))) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      have h2 : |M_s| * (S.V_max * a_min / (2 * (|M_s| + 1))) < a_min * S.V_max := by
        have hden_pos : 0 < 2 * (|M_s| + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]
        nlinarith [abs_nonneg M_s, mul_pos ha_min_pos hV]
      exact lt_of_le_of_lt h1 h2
    -- Smooth crossing curve γ : ℝ → extHorizonDomain4 S.V_max
    let γ_vec : ℝ → Vec4 := fun s =>
      mkVec4 (1 + ε_u * crossingSigmoid s) ((S.V_max / 2) * crossingSigmoid s) 0 0
    have hγ_mem : ∀ s : ℝ, γ_vec s ∈ extHorizonDomain4 S.V_max := by
      intro s
      have habs := abs_crossingSigmoid_lt_one s
      have h1 := (abs_lt.mp habs).1
      have h2 := (abs_lt.mp habs).2
      refine ⟨?_, ?_, ?_⟩
      · simp only [γ_vec, mkVec4_at_0]
        nlinarith [hε_u_pos, hε_u_le_half]
      · simp only [γ_vec, mkVec4_at_1]
        nlinarith [hV]
      · simp only [γ_vec, mkVec4_at_1]
        nlinarith [hV]
    let γ : ℝ → extHorizonDomain4 S.V_max := fun s => ⟨γ_vec s, hγ_mem s⟩
    have hγ_vec_cd : ContDiff ℝ (⊤ : ℕ∞) γ_vec := by
      have hsum : γ_vec = fun s : ℝ =>
          (1 + ε_u * crossingSigmoid s) • basisVec4 0 +
            ((S.V_max / 2) * crossingSigmoid s) • basisVec4 1 := by
        ext s i
        fin_cases i <;> simp [γ_vec, mkVec4, basisVec4_apply]
      rw [hsum]
      exact ((contDiff_const.add (contDiff_const.mul crossingSigmoid_contDiff)).smul contDiff_const).add
        ((contDiff_const.mul crossingSigmoid_contDiff).smul contDiff_const)
    have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ :=
      contMDiff_codRestrict_opens (extHorizonDomain4 S.V_max)
        (fun s => hγ_vec_cd.contDiffAt.contMDiffAt) hγ_mem
    have hγ_vel : ∀ s : ℝ,
        (show Vec4 from curveVelocity4 γ s) =
          mkVec4 (ε_u * deriv crossingSigmoid s)
            ((S.V_max / 2) * deriv crossingSigmoid s) 0 0 := by
      intro s
      have hrw := curveVelocity4_open_apply hγ_smooth s
      have hdθ := hasDerivAt_crossingSigmoid s
      ext i
      fin_cases i
      · change (show Vec4 from curveVelocity4 γ s) 0 = ε_u * deriv crossingSigmoid s
        rw [hrw 0]
        have hfn : (fun r : ℝ => (γ r : Vec4) 0) = fun r => 1 + ε_u * crossingSigmoid r := rfl
        rw [hfn]
        have hd : HasDerivAt (fun r : ℝ => 1 + ε_u * crossingSigmoid r)
            (ε_u * deriv crossingSigmoid s) s := by
          rw [hdθ.deriv]
          exact (hdθ.const_mul ε_u).const_add (1 : ℝ)
        exact hd.deriv
      · change (show Vec4 from curveVelocity4 γ s) 1 = (S.V_max / 2) * deriv crossingSigmoid s
        rw [hrw 1]
        have hfn : (fun r : ℝ => (γ r : Vec4) 1) = fun r => (S.V_max / 2) * crossingSigmoid r := rfl
        rw [hfn]
        have hd : HasDerivAt (fun r : ℝ => (S.V_max / 2) * crossingSigmoid r)
            ((S.V_max / 2) * deriv crossingSigmoid s) s := by
          rw [hdθ.deriv]
          exact hdθ.const_mul (S.V_max / 2)
        exact hd.deriv
      · change (show Vec4 from curveVelocity4 γ s) 2 = 0
        rw [hrw 2]
        have hfn : (fun r : ℝ => (γ r : Vec4) 2) = fun _ => 0 := rfl
        rw [hfn, deriv_const]
      · change (show Vec4 from curveVelocity4 γ s) 3 = 0
        rw [hrw 3]
        have hfn : (fun r : ℝ => (γ r : Vec4) 3) = fun _ => 0 := rfl
        rw [hfn, deriv_const]
    have hγ_in_K : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 + ε_u * crossingSigmoid s, -|(S.V_max / 2) * crossingSigmoid s|) ∈ K_γ := by
      intro s hs
      have hθ_le0 : crossingSigmoid s ≤ 0 := crossingSigmoid_nonpos_of_le_one hs.2
      have hθ_gt : -1 < crossingSigmoid s := (abs_lt.mp (abs_crossingSigmoid_lt_one s)).1
      have hw_nonpos : (S.V_max / 2) * crossingSigmoid s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ_le0
      rw [abs_of_nonpos hw_nonpos, neg_neg]
      refine ⟨⟨by nlinarith [hε_u_pos, hε_u_le_half], by nlinarith [hε_u_pos, hε_u_le_half]⟩,
        ⟨by nlinarith [hV], hw_nonpos⟩⟩
    refine ⟨γ, hγ_smooth, ?_, ?_, ?_⟩
    · -- γ 1 = p_ext
      ext i
      fin_cases i <;> simp [γ, γ_vec, p_ext, crossingSigmoid_one, mkVec4]
    · -- Timelike on [0, 1]
      intro s hs
      let u_s := 1 + ε_u * crossingSigmoid s
      let w_s := -|(S.V_max / 2) * crossingSigmoid s|
      have hmemK : (u_s, w_s) ∈ K_γ := hγ_in_K s hs
      have ha_ge : a_min ≤ S.A_half u_s w_s := hq_amin hmemK
      have hs_le : |S.s₀_half u_s w_s| ≤ |M_s| :=
        (Real.norm_eq_abs _ ▸ hM_s (u_s, w_s) hmemK).trans (le_abs_self _)
      have hs_upper : S.s₀_half u_s w_s ≤ |M_s| := (le_abs_self _).trans hs_le
      change matrixPair4
        (genDoubleNullMat4 (S.s₀_half u_s w_s) (S.A_half u_s w_s)
          (S.F₁_half u_s w_s) (S.F₂_half u_s w_s))
        (show Vec4 from curveVelocity4 γ s)
        (show Vec4 from curveVelocity4 γ s) < 0
      rw [hγ_vel s, matrixPair4_genDoubleNullMat4]
      simp only [mkVec4_at_0, mkVec4_at_1, mkVec4_at_2, mkVec4_at_3, mul_zero, add_zero]
      have hdθ_pos : 0 < deriv crossingSigmoid s := deriv_crossingSigmoid_pos s
      have hfac : S.s₀_half u_s w_s * (ε_u * deriv crossingSigmoid s * (ε_u * deriv crossingSigmoid s)) -
          2 * S.A_half u_s w_s *
            (ε_u * deriv crossingSigmoid s * (S.V_max / 2 * deriv crossingSigmoid s) +
              S.V_max / 2 * deriv crossingSigmoid s * (ε_u * deriv crossingSigmoid s)) =
          (deriv crossingSigmoid s) ^ 2 * ε_u *
            (S.s₀_half u_s w_s * ε_u - 2 * S.A_half u_s w_s * S.V_max) := by
        ring
      rw [hfac]
      have hneg_inner : S.s₀_half u_s w_s * ε_u - 2 * S.A_half u_s w_s * S.V_max < 0 := by
        have h1 : S.s₀_half u_s w_s * ε_u ≤ |M_s| * ε_u :=
          mul_le_mul_of_nonneg_right hs_upper hε_u_pos.le
        have h2 : a_min * S.V_max ≤ S.A_half u_s w_s * S.V_max :=
          mul_le_mul_of_nonneg_right ha_ge hV.le
        linarith [hε_u_bound, mul_pos ha_min_pos hV]
      have hpos_outer : 0 < (deriv crossingSigmoid s) ^ 2 * ε_u :=
        mul_pos (sq_pos_of_pos hdθ_pos) hε_u_pos
      exact mul_neg_of_pos_of_neg hpos_outer hneg_inner
    · -- Interior future-directedness on [0, 1)
      intro s hs
      have hθ_neg : crossingSigmoid s < 0 := crossingSigmoid_neg_of_lt_one hs.2
      have hθ_gt : -1 < crossingSigmoid s := (abs_lt.mp (abs_crossingSigmoid_lt_one s)).1
      let u_s := 1 + ε_u * crossingSigmoid s
      let w_raw := (S.V_max / 2) * crossingSigmoid s
      have hu_s : -1 < u_s := by dsimp [u_s]; nlinarith [hε_u_pos, hε_u_le_half]
      have hw_raw : w_raw ∈ Set.Ioo (-S.V_max) 0 := by
        dsimp [w_raw]
        exact ⟨by nlinarith [hV], mul_neg_of_pos_of_neg (by positivity) hθ_neg⟩
      let v_s := S.coord.V_inv u_s w_raw
      have hv_s : v_s ∈ Set.Ioo (-1 : ℝ) 0 := S.coord.V_inv_mem_Ioo hu_s hw_raw
      have hW_vs : S.coord.W_emb u_s v_s = w_raw :=
        S.coord.W_emb_V_inv hu_s ⟨hw_raw.1.le, hw_raw.2.le⟩
      let x : futureHorizonDomain4 :=
        ⟨mkVec4 u_s v_s 0 0, by
          refine ⟨?_, ?_, ?_⟩
          · simpa [mkVec4] using hu_s
          · simpa [mkVec4] using hv_s.1
          · simpa [mkVec4] using hv_s.2⟩
      have hιx : S.coord.ι x = γ s := by
        ext i
        fin_cases i <;> simp [HorizonCoordChange4.ι, HorizonCoordChange4.embVec,
          x, γ, γ_vec, u_s, w_raw, v_s, hW_vs, mkVec4]
      refine ⟨x, hιx, ?_⟩
      rw [hιx]
      have hw_abs : -|w_raw| = w_raw := by rw [abs_of_neg hw_raw.2, neg_neg]
      have hmemK : (u_s, w_raw) ∈ K_γ := by
        rw [← hw_abs]
        exact hγ_in_K s ⟨hs.1, hs.2.le⟩
      have ha_ge : a_min ≤ S.A_half u_s w_raw := hq_amin hmemK
      have hs_le : |S.s₀_half u_s w_raw| ≤ |M_s| :=
        (Real.norm_eq_abs _ ▸ hM_s (u_s, w_raw) hmemK).trans (le_abs_self _)
      have hs_upper : S.s₀_half u_s w_raw ≤ |M_s| := (le_abs_self _).trans hs_le
      have hdT := S.coord.mfderiv_ι_apply x (D.timeOrient.vec x)
      change matrixPair4
        (genDoubleNullMat4 (S.s₀_half u_s (-|w_raw|)) (S.A_half u_s (-|w_raw|))
          (S.F₁_half u_s (-|w_raw|)) (S.F₂_half u_s (-|w_raw|)))
        (show Vec4 from mfderiv I₄ I₄ S.coord.ι x (D.timeOrient.vec x))
        (show Vec4 from curveVelocity4 γ s) < 0
      rw [hw_abs, hdT, hγ_vel s, matrixPair4_genDoubleNullMat4]
      have hx0 : (x : Vec4) 0 = u_s := by simp [x, mkVec4]
      have hx1 : (x : Vec4) 1 = v_s := by simp [x, mkVec4]
      have hT0 : (show Vec4 from D.timeOrient.vec x) 0 = 1 := by simp [DiagDoubleNullData4.timeOrient, mkVec4]
      have hT1 : (show Vec4 from D.timeOrient.vec x) 1 = 1 := by simp [DiagDoubleNullData4.timeOrient, mkVec4]
      have hT2 : (show Vec4 from D.timeOrient.vec x) 2 = 0 := by simp [DiagDoubleNullData4.timeOrient, mkVec4]
      have hT3 : (show Vec4 from D.timeOrient.vec x) 3 = 0 := by simp [DiagDoubleNullData4.timeOrient, mkVec4]
      rw [hx0, hx1, hT0, hT1, hT2, hT3]
      simp only [mkVec4_at_0, mkVec4_at_1, mkVec4_at_2, mkVec4_at_3,
        one_mul, mul_one, mul_zero, add_zero]
      have his_uu := S.hisom_uu u_s hu_s v_s hv_s
      have his_uv := S.hisom_uv u_s hu_s v_s hv_s
      rw [hW_vs] at his_uu his_uv
      have hfac :
          S.s₀_half u_s w_raw * (ε_u * deriv crossingSigmoid s) -
            2 * S.A_half u_s w_raw *
              (S.V_max / 2 * deriv crossingSigmoid s +
                (deriv (fun t => S.coord.W_emb t v_s) u_s + deriv (S.coord.W_emb u_s) v_s) *
                  (ε_u * deriv crossingSigmoid s)) =
            deriv crossingSigmoid s *
              ((1 / 2 : ℝ) * (S.s₀_half u_s w_raw * ε_u) - S.A_half u_s w_raw * S.V_max -
                2 * (S.A_half u_s w_raw * deriv (S.coord.W_emb u_s) v_s) * ε_u +
                (1 / 2 : ℝ) * (S.s₀_half u_s w_raw -
                  4 * S.A_half u_s w_raw * deriv (fun t => S.coord.W_emb t v_s) u_s) * ε_u) := by
        ring
      rw [hfac, his_uu, sub_self, mul_zero, zero_mul, add_zero, ← his_uu, his_uv]
      have hdθ_pos : 0 < deriv crossingSigmoid s := deriv_crossingSigmoid_pos s
      have hDA_pos : 0 < D.A u_s v_s := D.hA_pos u_s hu_s v_s hv_s
      have hneg_inner :
          (1 / 2 : ℝ) * (S.s₀_half u_s w_raw * ε_u) - S.A_half u_s w_raw * S.V_max -
            2 * D.A u_s v_s * ε_u < 0 := by
        have h1 : S.s₀_half u_s w_raw * ε_u ≤ |M_s| * ε_u :=
          mul_le_mul_of_nonneg_right hs_upper hε_u_pos.le
        have h2 : a_min * S.V_max ≤ S.A_half u_s w_raw * S.V_max :=
          mul_le_mul_of_nonneg_right ha_ge hV.le
        have h3 : 0 < 2 * D.A u_s v_s * ε_u := by positivity
        nlinarith [abs_nonneg M_s, hε_u_pos, hε_u_bound, h1, h2, h3]
      exact mul_neg_of_pos_of_neg hdθ_pos hneg_inner

end EvenReflectionExtensionSpec4

/-- General even-reflection future `C⁰ ∩ W^{1,p}_{loc}` extendibility theorem across `{w = 0}`
for diagonal double-null spacetimes `(futureHorizonDomain4, D.metric, D.timeOrient)`. -/
theorem isFutureC0W1pLocExtendible4_of_evenReflection
    {D : DiagDoubleNullData4} {p : ℝ}
    (S : EvenReflectionExtensionSpec4 D p) :
    IsFutureC0W1pLocExtendible4 D.metric D.timeOrient p := by
  let : ConnectedSpace (extHorizonDomain4 S.V_max) :=
    connectedSpace_extHorizonDomain4 S.coord.hV_max
  refine ⟨extHorizonDomain4 S.V_max, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S.g_ext, S.coord.ι, ?_, S.futureBoundary_nonempty⟩
  exact
    { one_le_p := S.hp1
      toC0 :=
        { smooth_emb := S.coord.contMDiff_ι
          injective := S.coord.injective_ι
          isOpenMap := S.coord.isOpenMap_ι
          proper_range := S.coord.proper_range_ι
          isometry := S.isometry_ι }
      weak_w1p := S.hasWeakChartDerivatives }

end TruthMines.StrongCosmicCensorship
