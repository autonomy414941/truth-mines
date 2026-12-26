/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.MetricSpace.Basic
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.TimeSeparation
public import TruthMines.Results.StationaryProperTimeMass.Statement

/-!
# Bridge from `Statement.lean` Spacetime Domains to `TruthMines.Core.Geometry.Lorentzian`

Connects 4D coordinate open domains `(E ⊆ ℝ⁴, g, ϑ)` with smooth Lorentzian metric `g` and
smooth temporal function `ϑ` (`gradNormSq4 g ϑ < 0`) to the native manifold causality library
`TruthMines.Core.Geometry.Lorentzian`:

1. Instantiates `LorentzianMetric 𝓘(ℝ, Vec4) (OpenSpacetime4 E hE)` and
   `TimeOrientation` (`field x = - lorentzGrad4 g ϑ x.1`).
2. Establishes exact equivalence `T.Causal x y ↔ CausalIn4 g ϑ E x.1 y.1` and
   `Subtype.val '' T.causalDiamond x y = causalDiamond4 g ϑ E x.1 y.1`.
3. Derives `T.StronglyCausal` directly from the temporal function `ϑ` (`gradNormSq4 g ϑ < 0`).
4. Upgrades precompactness of causal diamonds (`∃ K ⊆ E, IsCompact K ∧ causalDiamond4 ... ⊆ K`)
   to full compactness `IsCompact (causalDiamond4 g ϑ E p q)` via
   `TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.exists_compact_weight_graph`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Finset Matrix Set
open scoped ContDiff ENNReal Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryProperTimeMass

/-- Open 4-manifold subtype `⟨E, hE⟩ : TopologicalSpace.Opens Vec4` for an open spacetime domain
`E ⊆ ℝ⁴`. -/
abbrev OpenSpacetime4 (E : Set Vec4) (hE : IsOpen E) : TopologicalSpace.Opens Vec4 :=
  ⟨E, hE⟩

/-! ### 1. Smoothness, Tangent Trivialization, and Curve Velocity on `TopologicalSpace.Opens Vec4` -/

lemma openSpacetime4_sub_val_smooth (U : TopologicalSpace.Opens Vec4) :
    ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (Subtype.val : U → Vec4) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [show range (𝓘(ℝ, Vec4) : Vec4 → Vec4) = univ by simp, contDiffWithinAt_univ]
  have hx_eq : (extChartAt 𝓘(ℝ, Vec4) x) x = x.1 := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  rw [hx_eq]
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [U.2.mem_nhds x.2] with y hy
  let yU : U := ⟨y, hy⟩
  have hy_src : yU ∈ (chartAt Vec4 x).source := by
    simp [TopologicalSpace.Opens.chartAt_eq]
  have hy_eq : (chartAt Vec4 x) yU = y := by
    simp [TopologicalSpace.Opens.chartAt_eq]; rfl
  dsimp [Function.comp, extChartAt]
  rw [← hy_eq, (chartAt Vec4 x).left_inv hy_src]
  rfl

lemma openSpacetime4_lift_smooth (U : TopologicalSpace.Opens Vec4) {f : ℝ → U} {t : ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (f s).1) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ f t := by
  have hcont : ContinuousAt f t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  rw [show range (𝓘(ℝ, ℝ) : ℝ → ℝ) = univ by simp, contDiffWithinAt_univ]
  have ht_eq : (extChartAt 𝓘(ℝ, ℝ) t) t = t := by simp [extChartAt]
  rw [ht_eq]
  have hf' : ContDiffAt ℝ ∞ (fun s => (f s).1) t := hf
  refine hf'.congr_of_eventuallyEq ?_
  filter_upwards [Filter.univ_mem] with s _
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]

lemma openSpacetime4_triv_tangent_snd (U : TopologicalSpace.Opens Vec4)
    (x₀ x : U) (v : Vec4) :
    (trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀ ⟨x, v⟩).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  dsimp only
  rw [show range (𝓘(ℝ, Vec4) : Vec4 → Vec4) = univ by simp, fderivWithin_univ]
  have hx_eq : (((chartAt Vec4 x).extend 𝓘(ℝ, Vec4)) x) = x.1 := by
    simp [TopologicalSpace.Opens.chartAt_eq]
  rw [hx_eq]
  have hev : (↑((chartAt Vec4 x₀).extend 𝓘(ℝ, Vec4)) ∘
      ↑((chartAt Vec4 x).extend 𝓘(ℝ, Vec4)).symm) =ᶠ[𝓝 x.1] (fun y : Vec4 => y) := by
    filter_upwards [U.2.mem_nhds x.2] with y hy
    let yU : U := ⟨y, hy⟩
    have hy_src : yU ∈ (chartAt Vec4 x).source := by
      simp [TopologicalSpace.Opens.chartAt_eq]
    have hy_eq : (chartAt Vec4 x) yU = y := by
      simp [TopologicalSpace.Opens.chartAt_eq]; rfl
    dsimp [Function.comp]
    rw [← hy_eq, (chartAt Vec4 x).left_inv hy_src]
    simp [TopologicalSpace.Opens.chartAt_eq]
  rw [hev.fderiv_eq, fderiv_fun_id]
  rfl

lemma openSpacetime4_curveVelocity_eq_deriv (U : TopologicalSpace.Opens Vec4)
    {c : ℝ → U} {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ c t) :
    (curveVelocity (I := 𝓘(ℝ, Vec4)) c t : Vec4) = deriv (fun s => (c s).1) t := by
  classical
  unfold curveVelocity
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) c t := hc.mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte]
  rw [writtenInExtChartAt, show Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ) = Set.univ by simp, fderivWithin_univ]
  have ht_eq : (extChartAt 𝓘(ℝ, ℝ) t) t = t := by simp [extChartAt]
  rw [ht_eq]
  have heq_fn : ((extChartAt 𝓘(ℝ, Vec4) (c t)) ∘ c ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm) =
      (fun s => (c s).1) := by
    funext s
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  rw [heq_fn]
  rfl

/-! ### 2. Continuous Bilinear Metric Form, `LorentzianMetric`, and `TimeOrientation` -/

/-- Coordinate projection `u ↦ u μ` as a continuous linear map on `Vec4 = EuclideanSpace ℝ (Fin 4)`. -/
def vec4CoordCLM (μ : Fin 4) : Vec4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ)

/-- Continuous bilinear form `(u, v) ↦ bilinForm4 M u v` on `Vec4`. -/
def matrixBilinCLM4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    M μ ν • (vec4CoordCLM μ).smulRight (vec4CoordCLM ν)

@[simp]
lemma matrixBilinCLM4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    matrixBilinCLM4 M u v = bilinForm4 M u v := by
  unfold matrixBilinCLM4 bilinForm4 vec4CoordCLM
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (u μ * v ν) = M μ ν * u μ * v ν
  ring

lemma contDiffOn_matrixBilinCLM4 {g : Sym2Field4} {E : Set Vec4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => matrixBilinCLM4 (g x)) E := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  simp only [matrixBilinCLM4_apply, bilinForm4]
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  exact ((hg μ ν).mul contDiffOn_const).mul contDiffOn_const

lemma bilinForm4_symm_of_isSymm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (u v : Vec4) :
    bilinForm4 M u v = bilinForm4 M v u := by
  unfold bilinForm4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  have h1 : M μ ν = M ν μ := by
    have := congr_fun (congr_fun hM ν) μ
    simpa [Matrix.transpose_apply] using this
  rw [h1]
  ring

lemma bilinForm4_nondegenerate_of_det_ne_zero {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hdet : M.det ≠ 0) :
    Function.Injective (matrixBilinCLM4 M) := by
  intro u v huv
  have hdiff : ∀ z : Vec4, bilinForm4 M (u - v) z = 0 := by
    intro z
    have h1 := congrArg (fun L : Vec4 →L[ℝ] ℝ => L z) huv
    simp only [matrixBilinCLM4_apply] at h1
    unfold bilinForm4 at h1 ⊢
    calc ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * (u - v) μ * z ν
        = (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * z ν) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * v μ * z ν) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ν _ => ?_
            change M μ ν * (u μ - v μ) * z ν = M μ ν * u μ * z ν - M μ ν * v μ * z ν
            ring
      _ = 0 := sub_eq_zero.mpr h1
  have hmul : Mᵀ.mulVec (fun μ => (u - v) μ) = 0 := by
    ext ν
    have hz := hdiff (basisVec4 ν)
    unfold bilinForm4 basisVec4 at hz
    have hb : ∀ ρ : Fin 4, (EuclideanSpace.single ν (1 : ℝ) : Vec4) ρ = (if ρ = ν then 1 else 0) := by
      intro ρ
      change (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) ρ = if ρ = ν then 1 else 0
      simp [Pi.single_apply]
    simp_rw [hb] at hz
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hz
  have hu_inv : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hvec0 : (fun μ : Fin 4 => (u - v) μ) = 0 := by
    have := congrArg (Matrix.mulVec (Mᵀ)⁻¹) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu_inv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  ext μ
  have hμ := congr_fun hvec0 μ
  simpa [sub_eq_zero] using hμ

lemma isLorentzianMatrix4_index_one {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzianMatrix4 M) :
    ∃ t : Vec4, bilinForm4 M t t = -1 ∧
      ∀ u : Vec4, bilinForm4 M t u = 0 → u ≠ 0 → 0 < bilinForm4 M u u := by
  obtain ⟨t₀, ht₀⟩ := hM.timelike_exists
  obtain ⟨e₁, e₂, e₃, hsp⟩ := hM.spacelike3_exists
  have hneg_pos : 0 < -quadForm4 M t₀ := neg_pos.mpr ht₀
  let s : ℝ := (Real.sqrt (-quadForm4 M t₀))⁻¹
  let t : Vec4 := s • t₀
  have hs_sq : s ^ 2 * quadForm4 M t₀ = -1 := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hneg_pos)]
    field_simp [ne_of_gt hneg_pos]
    rw [div_self (ne_of_lt ht₀)]
  have htt : bilinForm4 M t t = -1 := by
    have hq : bilinForm4 M t t = s ^ 2 * quadForm4 M t₀ := by
      unfold quadForm4 bilinForm4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change M μ ν * (s * t₀ μ) * (s * t₀ ν) = s ^ 2 * (M μ ν * t₀ μ * t₀ ν)
      ring
    rw [hq, hs_sq]
  refine ⟨t, htt, ?_⟩
  intro u htu hu_ne
  -- `W₃ = span{e₁, e₂, e₃}` has dimension 3 because `quadForm4 M > 0` on `W₃ \ {0}`
  have hli3 : LinearIndependent ℝ ![e₁, e₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    have hpos := hsp (c 0) (c 1) (c 2) hor
    have hsum : c 0 • e₁ + c 1 • e₂ + c 2 • e₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    rw [hsum] at hpos
    unfold quadForm4 bilinForm4 at hpos
    simp at hpos
  let W₃ : Submodule ℝ Vec4 := Submodule.span ℝ (Set.range ![e₁, e₂, e₃])
  have hdim_W₃ : Module.finrank ℝ W₃ = 3 := by
    rw [finrank_span_eq_card hli3, Fintype.card_fin]
  have hli2 : LinearIndependent ℝ ![t, u] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • t + c 1 • u = 0 := by simpa [Fin.sum_univ_two] using hc
    have hpair_t : bilinForm4 M t (c 0 • t + c 1 • u) = 0 := by
      rw [hsum]; unfold bilinForm4; simp
    have hlin_t : bilinForm4 M t (c 0 • t + c 1 • u) =
        c 0 * bilinForm4 M t t + c 1 * bilinForm4 M t u := by
      unfold bilinForm4
      have hadd : ∀ y : Fin 4, (c 0 • t + c 1 • u) y = c 0 * t y + c 1 * u y := fun _ => rfl
      simp_rw [hadd]
      simp only [Fin.sum_univ_four]
      ring
    rw [hlin_t, htt, htu, mul_zero, add_zero] at hpair_t
    have hc0 : c 0 = 0 := by linarith
    rw [hc0, zero_smul, zero_add] at hsum
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hu_ne
    intro j; fin_cases j <;> assumption
  let W₂ : Submodule ℝ Vec4 := Submodule.span ℝ (Set.range ![t, u])
  have hdim_W₂ : Module.finrank ℝ W₂ = 2 := by
    rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have hdim_V : Module.finrank ℝ Vec4 = 4 := by simp [Vec4]
  have hdim_inf : 0 < Module.finrank ℝ ↥(W₂ ⊓ W₃) := by
    have hle : Module.finrank ℝ ↥(W₂ ⊔ W₃) ≤ Module.finrank ℝ Vec4 :=
      Submodule.finrank_le (W₂ ⊔ W₃)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₂ W₃
    omega
  have hne_bot : W₂ ⊓ W₃ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_inf
    exact lt_irrefl 0 hdim_inf
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hw_mem with ⟨hw₂, hw₃⟩
  have hw₂_mem : w ∈ Submodule.span ℝ ({t, u} : Set Vec4) := by
    have hrng : Set.range ![t, u] = ({t, u} : Set Vec4) := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rwa [← hrng]
  rw [Submodule.mem_span_pair] at hw₂_mem
  rcases hw₂_mem with ⟨a, b, hab⟩
  have hw₃_mem : w ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set Vec4) := by
    have hrng : Set.range ![e₁, e₂, e₃] = ({e₁, e₂, e₃} : Set Vec4) := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rwa [← hrng]
  rw [Submodule.mem_span_triple] at hw₃_mem
  rcases hw₃_mem with ⟨c₁, c₂, c₃, hcs⟩
  have hor_c : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    apply hw_ne
    rw [← hcs, h1, h2, h3]
    simp
  have hw_pos : 0 < quadForm4 M w := by
    rw [← hcs]
    exact hsp c₁ c₂ c₃ hor_c
  have hw_eval : quadForm4 M w = -(a ^ 2) + b ^ 2 * bilinForm4 M u u := by
    rw [← hab]
    have hsym := bilinForm4_symm_of_isSymm hM.isSymm t u
    have hut : bilinForm4 M u t = 0 := by linarith
    calc quadForm4 M (a • t + b • u)
        = a ^ 2 * bilinForm4 M t t + a * b * bilinForm4 M t u +
          a * b * bilinForm4 M u t + b ^ 2 * bilinForm4 M u u := by
            unfold quadForm4 bilinForm4
            change (∑ x : Fin 4, ∑ y : Fin 4, M x y * (a * t x + b * u x) * (a * t y + b * u y)) = _
            simp only [Fin.sum_univ_four]
            ring
      _ = -(a ^ 2) + b ^ 2 * bilinForm4 M u u := by
            rw [htt, htu, hut]; ring
  rw [hw_eval] at hw_pos
  have hb_sq_pos : 0 < b ^ 2 * bilinForm4 M u u := by nlinarith [sq_nonneg a]
  exact pos_of_mul_pos_right hb_sq_pos (sq_nonneg b)

/-! ### 3. Instantiation of `LorentzianMetric` and `TimeOrientation` on `OpenSpacetime4 E hE` -/

lemma openSpacetime4_triv_tangent_baseSet (U : TopologicalSpace.Opens Vec4) (x₀ y : U) :
    y ∈ (trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀).baseSet := by
  simp [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq]

lemma openSpacetime4_triv_tangent_symmL (U : TopologicalSpace.Opens Vec4)
    (x₀ y : U) (w : Vec4) :
    (trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀).symmL ℝ y w = w := by
  have hbase := openSpacetime4_triv_tangent_baseSet U x₀ y
  let tr := trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀
  apply (tr.linearEquivAt ℝ y hbase).injective
  have h1 : (tr.linearEquivAt ℝ y hbase) (tr.symmL ℝ y w) = w := by
    simpa [Trivialization.coe_linearMapAt_of_mem (R := ℝ) tr hbase] using
      tr.continuousLinearMapAt_symmL (R := ℝ) hbase w
  have h2 : (tr.linearEquivAt ℝ y hbase) (w : TangentSpace 𝓘(ℝ, Vec4) y) = w :=
    openSpacetime4_triv_tangent_snd U x₀ y w
  exact h1.trans h2.symm

/-- Native `TruthMines.Core.Geometry.Lorentzian.LorentzianMetric` induced on `OpenSpacetime4 E hE`
by a smooth Lorentzian metric `g` on `E ⊆ ℝ⁴`. -/
def coreLorentzianMetric4 {E : Set Vec4} (hE : IsOpen E) {g : Sym2Field4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E) :
    LorentzianMetric 𝓘(ℝ, Vec4) (OpenSpacetime4 E hE) where
  form x := matrixBilinCLM4 (g x.1)
  smooth_form := by
    let U := OpenSpacetime4 E hE
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hB : ContDiffAt ℝ ∞ (fun y : Vec4 => matrixBilinCLM4 (g y)) x₀.1 :=
      (contDiffOn_matrixBilinCLM4 hg_sm).contDiffAt (hE.mem_nhds x₀.2)
    have hBM : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) ∞
        (fun x : U => matrixBilinCLM4 (g x.1)) x₀ :=
      (contMDiffAt_iff_contDiffAt.mpr hB).comp x₀ (openSpacetime4_sub_val_smooth U x₀)
    refine hBM.congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with x _
    ext u v
    change (ContinuousLinearMap.inCoordinates Vec4 (TangentSpace 𝓘(ℝ, Vec4))
        (Vec4 →L[ℝ] ℝ) (fun y : U => TangentSpace 𝓘(ℝ, Vec4) y →L[ℝ] ℝ)
        x₀ x x₀ x (matrixBilinCLM4 (g x.1))) u v = matrixBilinCLM4 (g x.1) u v
    have hbase_t := openSpacetime4_triv_tangent_baseSet U x₀ x
    have hbase_h : x ∈ (trivializationAt (Vec4 →L[ℝ] ℝ)
        (fun y : U => TangentSpace 𝓘(ℝ, Vec4) y →L[ℝ] ℝ) x₀).baseSet := by
      change x ∈ (trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀).baseSet ∩
        (trivializationAt ℝ (fun _ : U => ℝ) x₀).baseSet
      exact ⟨hbase_t, trivial⟩
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      hbase_h, hom_trivializationAt_apply]
    simp only [ite_true, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
    simp
    change matrixBilinCLM4 (g x.1)
      ((trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀).symmL ℝ x u)
      ((trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀).symmL ℝ x v) =
      bilinForm4 (g x.1) u v
    rw [openSpacetime4_triv_tangent_symmL U x₀ x u, openSpacetime4_triv_tangent_symmL U x₀ x v,
      matrixBilinCLM4_apply]
  symmetric x u v := by
    change matrixBilinCLM4 (g x.1) u v = matrixBilinCLM4 (g x.1) v u
    rw [matrixBilinCLM4_apply, matrixBilinCLM4_apply]
    exact bilinForm4_symm_of_isSymm (hg_lor x.1 x.2).isSymm u v
  nondegenerate x :=
    bilinForm4_nondegenerate_of_det_ne_zero (ne_of_lt (hg_lor x.1 x.2).det_neg)
  index_one x := by
    obtain ⟨t, htt, hpos⟩ := isLorentzianMatrix4_index_one (hg_lor x.1 x.2)
    refine ⟨t, ?_, ?_⟩
    · change matrixBilinCLM4 (g x.1) t t = -1
      rwa [matrixBilinCLM4_apply]
    · intro u htu hu
      change matrixBilinCLM4 (g x.1) t u = 0 at htu
      rw [matrixBilinCLM4_apply] at htu
      change 0 < matrixBilinCLM4 (g x.1) u u
      rw [matrixBilinCLM4_apply]
      exact hpos u htu hu

lemma continuousOn_lorentzGrad4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E) :
    ContinuousOn (lorentzGrad4 g ϑ) E := by
  have hp_cont : ∀ ν : Fin 4, ContinuousOn (pderiv4 ν ϑ) E := by
    intro ν
    have hf_cont : ContinuousOn (fderiv ℝ ϑ) E :=
      (hϑ_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn_fderiv_of_isOpen hE le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).continuous.comp_continuousOn hf_cont
  have hg_cont : ∀ a b : Fin 4, ContinuousOn (fun x => g x a b) E :=
    fun a b => (hg_sm a b).continuousOn
  have hdet_cont : ContinuousOn (fun x => (g x).det) E := by
    have heq : (fun x => (g x).det) = fun x =>
        ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 4, g x (σ i) i := by
      funext x; rw [Matrix.det_apply']
    rw [heq]
    refine continuousOn_finsetSum univ fun σ _ => continuousOn_const.mul ?_
    exact continuousOn_finsetProd univ fun i _ => hg_cont (σ i) i
  have hadj_cont : ∀ μ ν : Fin 4, ContinuousOn (fun x => (g x).adjugate μ ν) E := by
    intro μ ν
    have heq : (fun x => (g x).adjugate μ ν) = fun x =>
        ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin 4, ((g x).updateRow ν (Pi.single μ 1)) (σ i) i := by
      funext x
      rw [Matrix.adjugate_apply, Matrix.det_apply']
    rw [heq]
    refine continuousOn_finsetSum univ fun σ _ => continuousOn_const.mul ?_
    refine continuousOn_finsetProd univ fun i _ => ?_
    by_cases hi : σ i = ν
    · have hc : (fun x => ((g x).updateRow ν (Pi.single μ 1)) (σ i) i) =
          fun _ => (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) i := by
        funext x; rw [hi, Matrix.updateRow_self]
      rw [hc]; exact continuousOn_const
    · have hc : (fun x => ((g x).updateRow ν (Pi.single μ 1)) (σ i) i) =
          fun x => g x (σ i) i := by
        funext x; rw [Matrix.updateRow_ne hi]
      rw [hc]; exact hg_cont (σ i) i
  have hinv_cont : ∀ μ ν : Fin 4, ContinuousOn (fun x => (g x)⁻¹ μ ν) E := by
    intro μ ν
    have heq : (fun x => (g x)⁻¹ μ ν) =
        (fun x => ((g x).det)⁻¹ * (g x).adjugate μ ν) := by
      funext x
      have h1 : (g x)⁻¹ = Ring.inverse (g x).det • (g x).adjugate := Matrix.inv_def (g x)
      rw [h1, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]
    exact (hdet_cont.inv₀ fun x hx => ne_of_lt (hg_lor x hx).det_neg).mul (hadj_cont μ ν)
  have hcoord : ContinuousOn
      (fun x : Vec4 => fun μ : Fin 4 => ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν ϑ x) E :=
    continuousOn_pi.mpr fun μ =>
      continuousOn_finsetSum univ fun ν _ => (hinv_cont μ ν).mul (hp_cont ν)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp_continuousOn
    hcoord

lemma bilinForm4_lorentzGrad4_eq_dirDeriv4 {g : Sym2Field4} {ϑ : Vec4 → ℝ} {x : Vec4}
    (hlor : IsLorentzianMatrix4 (g x)) (v : Vec4) :
    bilinForm4 (g x) (lorentzGrad4 g ϑ x) v = dirDeriv4 ϑ x v := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := g x
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hrow : ∀ ν ρ : Fin 4, ∑ μ : Fin 4, M ν μ * M⁻¹ μ ρ = if ν = ρ then 1 else 0 := by
    intro ν ρ
    have h1 := congr_fun (congr_fun hmul ν) ρ
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hsym : ∀ μ ν : Fin 4, M μ ν = M ν μ := by
    intro μ ν
    have := congr_fun (congr_fun hlor.isSymm ν) μ
    simpa [Matrix.transpose_apply] using this
  unfold bilinForm4 lorentzGrad4 dirDeriv4
  change (∑ μ : Fin 4, ∑ ν : Fin 4,
      M μ ν * (∑ ρ : Fin 4, M⁻¹ μ ρ * pderiv4 ρ ϑ x) * v ν) =
    ∑ ν : Fin 4, v ν * pderiv4 ν ϑ x
  have hswap : (∑ μ : Fin 4, ∑ ν : Fin 4,
      M μ ν * (∑ ρ : Fin 4, M⁻¹ μ ρ * pderiv4 ρ ϑ x) * v ν) =
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      M ν μ * (∑ ρ : Fin 4, M⁻¹ μ ρ * pderiv4 ρ ϑ x) * v ν := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hsym μ ν]
  rw [hswap]
  have hlhs : (∑ μ : Fin 4, ∑ ν : Fin 4,
      M ν μ * (∑ ρ : Fin 4, M⁻¹ μ ρ * pderiv4 ρ ϑ x) * v ν) =
    ∑ ν : Fin 4, v ν * ∑ ρ : Fin 4,
      (∑ μ : Fin 4, M ν μ * M⁻¹ μ ρ) * pderiv4 ρ ϑ x := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hsum_ρ :
      (∑ ρ : Fin 4, (∑ μ : Fin 4, M ν μ * M⁻¹ μ ρ) * pderiv4 ρ ϑ x) = pderiv4 ν ϑ x := by
    calc (∑ ρ : Fin 4, (∑ μ : Fin 4, M ν μ * M⁻¹ μ ρ) * pderiv4 ρ ϑ x)
        = ∑ ρ : Fin 4, (if ν = ρ then (1 : ℝ) else 0) * pderiv4 ρ ϑ x := by
            refine Finset.sum_congr rfl fun ρ _ => by rw [hrow ν ρ]
      _ = pderiv4 ν ϑ x := by simp
  rw [hsum_ρ]

lemma bilinForm4_neg_lorentzGrad4_self {g : Sym2Field4} {ϑ : Vec4 → ℝ} {x : Vec4}
    (hlor : IsLorentzianMatrix4 (g x)) :
    bilinForm4 (g x) (-lorentzGrad4 g ϑ x) (-lorentzGrad4 g ϑ x) = gradNormSq4 g ϑ x := by
  have h1 : bilinForm4 (g x) (-lorentzGrad4 g ϑ x) (-lorentzGrad4 g ϑ x) =
      bilinForm4 (g x) (lorentzGrad4 g ϑ x) (lorentzGrad4 g ϑ x) := by
    unfold bilinForm4
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    change g x μ ν * -(lorentzGrad4 g ϑ x μ) * -(lorentzGrad4 g ϑ x ν) =
      g x μ ν * lorentzGrad4 g ϑ x μ * lorentzGrad4 g ϑ x ν
    ring
  rw [h1, bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor]
  unfold dirDeriv4 lorentzGrad4 gradNormSq4
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hμ : ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun a => ∑ ν : Fin 4, (g x)⁻¹ a ν * pderiv4 ν ϑ x) μ =
      ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν ϑ x := rfl
  rw [hμ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => by ring

/-- Native `TimeOrientation` on `OpenSpacetime4 E hE` given by `T.field x = - lorentzGrad4 g ϑ x.1`,
for any smooth temporal function `ϑ` (`gradNormSq4 g ϑ < 0` on `E`). -/
def coreTimeOrientation4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0) :
    TimeOrientation (coreLorentzianMetric4 hE hg_sm hg_lor) where
  field x := -lorentzGrad4 g ϑ x.1
  continuous := by
    let U := OpenSpacetime4 E hE
    rw [continuous_iff_continuousAt]
    intro x₀
    let tr := trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4)) x₀
    have hbase₀ : x₀ ∈ tr.baseSet := openSpacetime4_triv_tangent_baseSet U x₀ x₀
    have hmem_src : TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) x₀ (-lorentzGrad4 g ϑ x₀.1) ∈
        tr.source := tr.mem_source.mpr hbase₀
    have hcont_grad : Continuous (fun x : U => -lorentzGrad4 g ϑ x.1) :=
      ((continuousOn_lorentzGrad4 hE hg_sm hg_lor hϑ_sm).comp_continuous
        continuous_subtype_val fun x => x.2).neg
    have hcont_pair : Continuous (fun x : U => (x, -lorentzGrad4 g ϑ x.1)) :=
      continuous_id.prodMk hcont_grad
    have htr_x₀ : tr.toOpenPartialHomeomorph ⟨x₀, -lorentzGrad4 g ϑ x₀.1⟩ =
        (x₀, -lorentzGrad4 g ϑ x₀.1) :=
      Prod.ext rfl (openSpacetime4_triv_tangent_snd U x₀ x₀ (-lorentzGrad4 g ϑ x₀.1))
    have hmem_tgt : (x₀, -lorentzGrad4 g ϑ x₀.1) ∈ tr.target := by
      have h1 := tr.map_source hmem_src
      rwa [htr_x₀] at h1
    have hsymm_cont : ContinuousAt tr.toOpenPartialHomeomorph.symm (x₀, -lorentzGrad4 g ϑ x₀.1) :=
      tr.toOpenPartialHomeomorph.continuousAt_symm hmem_tgt
    have hcomp : ContinuousAt
        (fun x : U => tr.toOpenPartialHomeomorph.symm (x, -lorentzGrad4 g ϑ x.1)) x₀ :=
      ContinuousAt.comp (g := tr.toOpenPartialHomeomorph.symm)
        (f := fun x : U => (x, -lorentzGrad4 g ϑ x.1)) hsymm_cont hcont_pair.continuousAt
    refine hcomp.congr ?_
    filter_upwards [Filter.univ_mem] with x _
    have hbx : x ∈ tr.baseSet := openSpacetime4_triv_tangent_baseSet U x₀ x
    have htr_eq : tr.toOpenPartialHomeomorph ⟨x, -lorentzGrad4 g ϑ x.1⟩ =
        (x, -lorentzGrad4 g ϑ x.1) :=
      Prod.ext rfl (openSpacetime4_triv_tangent_snd U x₀ x (-lorentzGrad4 g ϑ x.1))
    rw [← htr_eq]
    exact tr.toOpenPartialHomeomorph.left_inv (tr.mem_source.mpr hbx)
  timelike x := by
    dsimp only [coreLorentzianMetric4]
    change matrixBilinCLM4 (g x.1) (-lorentzGrad4 g ϑ x.1) (-lorentzGrad4 g ϑ x.1) < 0
    rw [matrixBilinCLM4_apply, bilinForm4_neg_lorentzGrad4_self (hg_lor x.1 x.2)]
    exact hϑ_tl x.1 x.2

/-! ### 4. Causal-Relation Equivalence, Strong Causality, and Precompact-to-Compact Diamonds -/

lemma bilinForm4_neg_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    bilinForm4 M (-u) v = -bilinForm4 M u v := by
  unfold bilinForm4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * -(u μ) * v ν = -(M μ ν * u μ * v ν)
  ring

lemma futureCausalAt_iff_quad_and_dirDeriv {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (x : OpenSpacetime4 E hE) (v : Vec4) :
    let G := coreLorentzianMetric4 hE hg_sm hg_lor
    let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
    (G.FutureCausalAt (T.field x) v ∧ v ≠ 0) ↔
      (quadForm4 (g x.1) v ≤ 0 ∧ 0 < dirDeriv4 ϑ x.1 v) := by
  dsimp only
  have hlor : IsLorentzianMatrix4 (g x.1) := hg_lor x.1 x.2
  have hpair : (coreLorentzianMetric4 hE hg_sm hg_lor).form x
      ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).field x) v =
      -dirDeriv4 ϑ x.1 v := by
    dsimp only [coreLorentzianMetric4, coreTimeOrientation4]
    change matrixBilinCLM4 (g x.1) (-lorentzGrad4 g ϑ x.1) v = -dirDeriv4 ϑ x.1 v
    rw [matrixBilinCLM4_apply, bilinForm4_neg_left, bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor]
  have hquad : (coreLorentzianMetric4 hE hg_sm hg_lor).form x v v = quadForm4 (g x.1) v := by
    dsimp only [coreLorentzianMetric4]
    change matrixBilinCLM4 (g x.1) v v = quadForm4 (g x.1) v
    rw [matrixBilinCLM4_apply]; rfl
  constructor
  · rintro ⟨⟨hq, ho⟩, hv_ne⟩
    rw [hquad] at hq
    rw [hpair] at ho
    have hnn : 0 ≤ dirDeriv4 ϑ x.1 v := by linarith
    refine ⟨hq, lt_of_le_of_ne hnn fun hzero => ?_⟩
    have horth : (coreLorentzianMetric4 hE hg_sm hg_lor).form x
        ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).field x) v = 0 := by
      rw [hpair, ← hzero, neg_zero]
    have hpos := ObserverFrame.positive_perpendicular
      (coreLorentzianMetric4 hE hg_sm hg_lor)
      ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).timelike x) hv_ne horth
    rw [hquad] at hpos
    linarith
  · rintro ⟨hq, hdir_pos⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0] at hdir_pos
      unfold dirDeriv4 at hdir_pos
      simp at hdir_pos
    refine ⟨⟨?_, ?_⟩, hv_ne⟩
    · rwa [hquad]
    · rw [hpair]; linarith

lemma coreCausalPiece_iff_exists_piece4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (p q : OpenSpacetime4 E hE) :
    (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).CausalPiece p q ↔
      ∃ (a b : ℝ) (c : ℝ → Vec4),
        IsFutureCausalPieceOn4 g ϑ E a b c ∧ c a = p.1 ∧ c b = q.1 := by
  let U := OpenSpacetime4 E hE
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  constructor
  · rintro ⟨cU, hcU⟩
    refine ⟨cU.start, cU.finish, fun s => (cU.curve s).1, ?_, ?_, ?_⟩
    · refine ⟨cU.ordered, fun s _ => (cU.curve s).2, ?_, ?_⟩
      · intro s hs
        have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ (Subtype.val ∘ cU.curve) s :=
          (openSpacetime4_sub_val_smooth U (cU.curve s)).comp s (cU.smooth s hs)
        exact contMDiffAt_iff_contDiffAt.mp hsm
      · intro s hs
        have hvel := openSpacetime4_curveVelocity_eq_deriv U (cU.smooth s hs)
        have hfc := hcU s hs
        rw [hvel] at hfc
        exact (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor hϑ_sm hϑ_tl
          (cU.curve s) (deriv (fun u => (cU.curve u).1) s)).mp hfc
    · exact congrArg Subtype.val cU.start_eq
    · exact congrArg Subtype.val cU.finish_eq
  · rintro ⟨a, b, c, ⟨hab, hmaps, hsm, hfc⟩, hca, hcb⟩
    classical
    let cU : ℝ → OpenSpacetime4 E hE := fun s => if hs : c s ∈ E then ⟨c s, hs⟩ else p
    have hcU_val : ∀ s : ℝ, c s ∈ E → (cU s).1 = c s := by
      intro s hs
      simp only [cU, hs, ↓reduceDIte]
    have hcU_val_ev : ∀ t ∈ Icc a b, (fun s => (cU s).1) =ᶠ[𝓝 t] c := by
      intro t ht
      have hct : ContinuousAt c t := (hsm t ht).continuousAt
      filter_upwards [hct.preimage_mem_nhds (hE.mem_nhds (hmaps ht))] with s hsE
      exact hcU_val s hsE
    have hcU_sm : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ cU t := by
      intro t ht
      exact openSpacetime4_lift_smooth U ((hsm t ht).congr_of_eventuallyEq (hcU_val_ev t ht))
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, le_of_lt hab⟩
    have hb_mem : b ∈ Icc a b := ⟨le_of_lt hab, le_rfl⟩
    have hcU_a : cU a = p := Subtype.ext ((hcU_val a (hmaps ha_mem)).trans hca)
    have hcU_b : cU b = q := Subtype.ext ((hcU_val b (hmaps hb_mem)).trans hcb)
    let piece : SmoothCurvePiece 𝓘(ℝ, Vec4) p q :=
      { start := a
        finish := b
        ordered := hab
        curve := cU
        start_eq := hcU_a
        finish_eq := hcU_b
        smooth := hcU_sm }
    refine ⟨piece, fun t ht => ?_⟩
    have hvel : (curveVelocity (I := 𝓘(ℝ, Vec4)) piece.curve t : Vec4) = deriv c t := by
      change (curveVelocity (I := 𝓘(ℝ, Vec4)) cU t : Vec4) = deriv c t
      rw [openSpacetime4_curveVelocity_eq_deriv U (hcU_sm t ht)]
      exact (hcU_val_ev t ht).deriv_eq
    have hct_eq : (piece.curve t).1 = c t := hcU_val t (hmaps ht)
    rw [hvel]
    refine (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor hϑ_sm hϑ_tl
      (piece.curve t) (deriv c t)).mpr ?_
    rw [hct_eq]
    exact hfc t ht

/-- Exact equivalence between `TimeOrientation.Causal` on `OpenSpacetime4 E hE` and
`CausalIn4 g ϑ E` in `Statement.lean`. -/
theorem coreCausal_iff_causalIn4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (p q : OpenSpacetime4 E hE) :
    (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).Causal p q ↔
      CausalIn4 g ϑ E p.1 q.1 := by
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  constructor
  · intro h
    refine ⟨p.2, q.2, ?_⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      exact Relation.ReflTransGen.tail ih
        ((coreCausalPiece_iff_exists_piece4 hE hg_sm hg_lor hϑ_sm hϑ_tl y z).mp hyz)
  · rintro ⟨_, _, hrel⟩
    have hgen : ∀ x y : Vec4,
        Relation.ReflTransGen
          (fun u w => ∃ (a b : ℝ) (c : ℝ → Vec4),
            IsFutureCausalPieceOn4 g ϑ E a b c ∧ c a = u ∧ c b = w) x y →
        ∀ (hx : x ∈ E) (hy : y ∈ E),
          T.Causal ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro hx _; exact Relation.ReflTransGen.refl
      | @tail u w _ huw ih =>
        intro hx hw
        rcases huw with ⟨a, b, c, hpc, hca, hcb⟩
        have hu : u ∈ E := by rw [← hca]; exact hpc.2.1 ⟨le_rfl, le_of_lt hpc.1⟩
        exact Relation.ReflTransGen.tail (ih hx hu)
          ((coreCausalPiece_iff_exists_piece4 hE hg_sm hg_lor hϑ_sm hϑ_tl ⟨u, hu⟩ ⟨w, hw⟩).mpr
            ⟨a, b, c, hpc, hca, hcb⟩)
    exact hgen p.1 q.1 hrel p.2 q.2

lemma coreCausalDiamond_image_eq {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (p q : OpenSpacetime4 E hE) :
    Subtype.val '' (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).causalDiamond p q =
      causalDiamond4 g ϑ E p.1 q.1 := by
  ext x
  constructor
  · rintro ⟨z, ⟨hpz, hzq⟩, rfl⟩
    exact ⟨z.2,
      (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl p z).mp hpz,
      (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl z q).mp hzq⟩
  · rintro ⟨hxE, hpx, hxq⟩
    refine ⟨⟨x, hxE⟩, ⟨?_, ?_⟩, rfl⟩
    · exact (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl p ⟨x, hxE⟩).mpr hpx
    · exact (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl ⟨x, hxE⟩ q).mpr hxq

/-! ### 5. Monotonicity of `ϑ`, `StronglyCausal`, and Precompact-to-Compact Upgrade -/

lemma vec4_eq_sum_basisVec4 (u : Vec4) :
    u = ∑ μ : Fin 4, u μ • basisVec4 μ := by
  ext ν
  have hb : ∀ μ : Fin 4, (basisVec4 μ) ν = (if ν = μ then 1 else 0) := by
    intro μ
    change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
    simp [Pi.single_apply]
  change u ν = ∑ μ : Fin 4, u μ * basisVec4 μ ν
  simp_rw [hb]
  simp

lemma dirDeriv4_eq_fderiv_apply {f : Vec4 → ℝ} {x : Vec4} (u : Vec4) :
    dirDeriv4 f x u = fderiv ℝ f x u := by
  conv_rhs => rw [vec4_eq_sum_basisVec4 u]
  rw [map_sum]
  unfold dirDeriv4 pderiv4
  refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]

lemma temporal_hasDerivAt_along_curve {E : Set Vec4} (hE : IsOpen E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    {c : ℝ → Vec4} {s : ℝ} (hcs : c s ∈ E) (hc : DifferentiableAt ℝ c s) :
    HasDerivAt (ϑ ∘ c) (dirDeriv4 ϑ (c s) (deriv c s)) s := by
  have hϑ_d : DifferentiableAt ℝ ϑ (c s) :=
    ((hϑ_sm.contDiffAt (hE.mem_nhds hcs)).of_le (by simp)).differentiableAt one_ne_zero
  rw [dirDeriv4_eq_fderiv_apply (deriv c s)]
  exact hϑ_d.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt

lemma temporal_le_of_piece4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    {a b : ℝ} {c : ℝ → Vec4} (hpc : IsFutureCausalPieceOn4 g ϑ E a b c) :
    ϑ (c a) ≤ ϑ (c b) := by
  rcases hpc with ⟨hab, hmaps, hsm, hfc⟩
  have hcont : ContinuousOn (ϑ ∘ c) (Icc a b) := by
    intro s hs
    have hϑ_c : ContinuousAt ϑ (c s) := (hϑ_sm.contDiffAt (hE.mem_nhds (hmaps hs))).continuousAt
    exact (hϑ_c.comp (hsm s hs).continuousAt).continuousWithinAt
  have hmono : MonotoneOn (ϑ ∘ c) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_
    · intro s hs
      have hmem : s ∈ Icc a b := interior_subset hs
      exact (temporal_hasDerivAt_along_curve hE hϑ_sm (hmaps hmem)
        ((hsm s hmem).of_le (by simp) |>.differentiableAt one_ne_zero)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem : s ∈ Icc a b := interior_subset hs
      have hd := (temporal_hasDerivAt_along_curve hE hϑ_sm (hmaps hmem)
        ((hsm s hmem).of_le (by simp) |>.differentiableAt one_ne_zero)).deriv
      rw [hd]
      exact le_of_lt (hfc s hmem).2
  exact hmono ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)

theorem temporal_le_of_causalIn4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    {p q : Vec4} (hpq : CausalIn4 g ϑ E p q) :
    ϑ p ≤ ϑ q := by
  rcases hpq with ⟨_, _, hrel⟩
  have hgen : ∀ x y : Vec4,
      Relation.ReflTransGen
        (fun u w => ∃ (a b : ℝ) (c : ℝ → Vec4),
          IsFutureCausalPieceOn4 g ϑ E a b c ∧ c a = u ∧ c b = w) x y →
      ϑ x ≤ ϑ y := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | @tail u w _ huw ih =>
      rcases huw with ⟨a, b, c, hpc, hca, hcb⟩
      have hstep := temporal_le_of_piece4 hE hϑ_sm hpc
      rw [hca, hcb] at hstep
      exact ih.trans hstep
  exact hgen p q hrel

lemma temporal_cone_norm_bound_on_compact {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    {B : Set Vec4} (hB_cpt : IsCompact B) (hB_sub : B ⊆ E) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ y ∈ B, ∀ v : Vec4,
        quadForm4 (g y) v ≤ 0 → 0 ≤ dirDeriv4 ϑ y v →
          c₀ * ‖v‖ ≤ dirDeriv4 ϑ y v := by
  let Sph : Set Vec4 := Metric.sphere (0 : Vec4) 1
  have hSph_cpt : IsCompact Sph := isCompact_sphere (0 : Vec4) 1
  have hprod_cpt : IsCompact (B ×ˢ Sph) := hB_cpt.prod hSph_cpt
  have hq_cont : ContinuousOn (fun p : Vec4 × Vec4 => quadForm4 (g p.1) p.2) (B ×ˢ Sph) := by
    unfold quadForm4 bilinForm4
    refine continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ => ?_
    have hg_c : ContinuousOn (fun p : Vec4 × Vec4 => g p.1 μ ν) (B ×ˢ Sph) :=
      ((hg_sm μ ν).continuousOn.mono hB_sub).comp continuousOn_fst fun p hp => hp.1
    have hu_c : ∀ α : Fin 4, ContinuousOn (fun p : Vec4 × Vec4 => p.2 α) (B ×ˢ Sph) :=
      fun α => ((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
    exact (hg_c.mul (hu_c μ)).mul (hu_c ν)
  have hd_cont : ContinuousOn (fun p : Vec4 × Vec4 => dirDeriv4 ϑ p.1 p.2) (B ×ˢ Sph) := by
    unfold dirDeriv4
    refine continuousOn_finsetSum univ fun μ _ => ?_
    have hu_c : ContinuousOn (fun p : Vec4 × Vec4 => p.2 μ) (B ×ˢ Sph) :=
      ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
    have hp_c : ContinuousOn (fun x : Vec4 => pderiv4 μ ϑ x) E := by
      have hf_cont : ContinuousOn (fderiv ℝ ϑ) E :=
        (hϑ_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn_fderiv_of_isOpen hE le_rfl
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).continuous.comp_continuousOn hf_cont
    exact hu_c.mul ((hp_c.mono hB_sub).comp continuousOn_fst fun p hp => hp.1)
  let K : Set (Vec4 × Vec4) :=
    {p ∈ B ×ˢ Sph | quadForm4 (g p.1) p.2 ≤ 0 ∧ 0 ≤ dirDeriv4 ϑ p.1 p.2}
  have hK_cpt : IsCompact K := by
    have hK_eq : K = ((B ×ˢ Sph) ∩ {p | quadForm4 (g p.1) p.2 ≤ 0}) ∩
        ((B ×ˢ Sph) ∩ {p | 0 ≤ dirDeriv4 ϑ p.1 p.2}) := by
      ext p; simp [K]
    rw [hK_eq]
    have hc1 : IsCompact ((B ×ˢ Sph) ∩ {p | quadForm4 (g p.1) p.2 ≤ 0}) := by
      obtain ⟨C₁, hC₁_closed, hC₁_eq⟩ :=
        continuousOn_iff_isClosed.mp hq_cont (Iic (0 : ℝ)) isClosed_Iic
      have hset : (B ×ˢ Sph) ∩ {p | quadForm4 (g p.1) p.2 ≤ 0} = (B ×ˢ Sph) ∩ C₁ := by
        rw [Set.inter_comm (B ×ˢ Sph) C₁, ← hC₁_eq]
        ext p; exact and_comm
      rw [hset]
      exact hprod_cpt.inter_right hC₁_closed
    have hc2 : IsCompact ((B ×ˢ Sph) ∩ {p | 0 ≤ dirDeriv4 ϑ p.1 p.2}) := by
      obtain ⟨C₂, hC₂_closed, hC₂_eq⟩ :=
        continuousOn_iff_isClosed.mp hd_cont (Ici (0 : ℝ)) isClosed_Ici
      have hset : (B ×ˢ Sph) ∩ {p | 0 ≤ dirDeriv4 ϑ p.1 p.2} = (B ×ˢ Sph) ∩ C₂ := by
        rw [Set.inter_comm (B ×ˢ Sph) C₂, ← hC₂_eq]
        ext p; exact and_comm
      rw [hset]
      exact hprod_cpt.inter_right hC₂_closed
    exact hc1.inter_right hc2.isClosed
  have hpos_on_K : ∀ p ∈ K, 0 < dirDeriv4 ϑ p.1 p.2 := by
    intro p ⟨⟨hpB, hpS⟩, hq, hd⟩
    have hu_ne : p.2 ≠ 0 := by
      intro h0; simp [Sph, h0] at hpS
    have hxE : p.1 ∈ E := hB_sub hpB
    let xU : OpenSpacetime4 E hE := ⟨p.1, hxE⟩
    have hpair : (coreLorentzianMetric4 hE hg_sm hg_lor).form xU
        ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).field xU) p.2 =
        -dirDeriv4 ϑ p.1 p.2 := by
      dsimp only [coreLorentzianMetric4, coreTimeOrientation4]
      change matrixBilinCLM4 (g p.1) (-lorentzGrad4 g ϑ p.1) p.2 = -dirDeriv4 ϑ p.1 p.2
      rw [matrixBilinCLM4_apply, bilinForm4_neg_left,
        bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor p.1 hxE)]
    refine lt_of_le_of_ne hd fun hzero => ?_
    have horth : (coreLorentzianMetric4 hE hg_sm hg_lor).form xU
        ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).field xU) p.2 = 0 := by
      rw [hpair, ← hzero, neg_zero]
    have hpos := ObserverFrame.positive_perpendicular
      (coreLorentzianMetric4 hE hg_sm hg_lor)
      ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).timelike xU) hu_ne horth
    dsimp only [coreLorentzianMetric4] at hpos
    change 0 < matrixBilinCLM4 (g p.1) p.2 p.2 at hpos
    rw [matrixBilinCLM4_apply] at hpos
    change 0 < quadForm4 (g p.1) p.2 at hpos
    linarith
  by_cases hKne : K.Nonempty
  · obtain ⟨p_min, hp_min, hmin⟩ :=
      hK_cpt.exists_isMinOn hKne (hd_cont.mono fun p hp => hp.1)
    refine ⟨dirDeriv4 ϑ p_min.1 p_min.2, hpos_on_K p_min hp_min, ?_⟩
    intro y hy v hqv hdv
    by_cases hv : v = 0
    · subst hv; unfold dirDeriv4; simp
    · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Vec4 := ‖v‖⁻¹ • v
      have hu_S : u ∈ Sph := by
        simp [Sph, u, norm_smul, inv_mul_cancel₀ (ne_of_gt hn_pos)]
      have hqu : quadForm4 (g y) u ≤ 0 := by
        have h1 : quadForm4 (g y) u = (‖v‖⁻¹) ^ 2 * quadForm4 (g y) v := by
          unfold quadForm4 bilinForm4
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          change g y μ ν * (‖v‖⁻¹ * v μ) * (‖v‖⁻¹ * v ν) = (‖v‖⁻¹) ^ 2 * (g y μ ν * v μ * v ν)
          ring
        rw [h1]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hqv
      have hdu_eq : dirDeriv4 ϑ y u = ‖v‖⁻¹ * dirDeriv4 ϑ y v := by
        unfold dirDeriv4
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        change (‖v‖⁻¹ * v μ) * pderiv4 μ ϑ y = ‖v‖⁻¹ * (v μ * pderiv4 μ ϑ y)
        ring
      have hdu : 0 ≤ dirDeriv4 ϑ y u := by
        rw [hdu_eq]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)) hdv
      have hmem_K : (y, u) ∈ K := ⟨⟨hy, hu_S⟩, hqu, hdu⟩
      have hle : dirDeriv4 ϑ p_min.1 p_min.2 ≤ dirDeriv4 ϑ y u := hmin hmem_K
      rw [hdu_eq] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hn_pos)
      calc dirDeriv4 ϑ p_min.1 p_min.2 * ‖v‖
          ≤ (‖v‖⁻¹ * dirDeriv4 ϑ y v) * ‖v‖ := hmul
        _ = dirDeriv4 ϑ y v := by field_simp [ne_of_gt hn_pos]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy v hqv hdv
    by_cases hv : v = 0
    · subst hv; unfold dirDeriv4; simp
    · exfalso
      have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Vec4 := ‖v‖⁻¹ • v
      have hu_S : u ∈ Sph := by
        simp [Sph, u, norm_smul, inv_mul_cancel₀ (ne_of_gt hn_pos)]
      have hqu : quadForm4 (g y) u ≤ 0 := by
        have h1 : quadForm4 (g y) u = (‖v‖⁻¹) ^ 2 * quadForm4 (g y) v := by
          unfold quadForm4 bilinForm4
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          change g y μ ν * (‖v‖⁻¹ * v μ) * (‖v‖⁻¹ * v ν) = (‖v‖⁻¹) ^ 2 * (g y μ ν * v μ * v ν)
          ring
        rw [h1]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hqv
      have hdu : 0 ≤ dirDeriv4 ϑ y u := by
        have h1 : dirDeriv4 ϑ y u = ‖v‖⁻¹ * dirDeriv4 ϑ y v := by
          unfold dirDeriv4
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          change (‖v‖⁻¹ * v μ) * pderiv4 μ ϑ y = ‖v‖⁻¹ * (v μ * pderiv4 μ ϑ y)
          ring
        rw [h1]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)) hdv
      exact hKne ⟨(y, u), ⟨hy, hu_S⟩, hqu, hdu⟩

lemma norm_sub_le_temporal_on_ball {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    {B : Set Vec4} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcone : ∀ y ∈ B, ∀ v : Vec4,
      quadForm4 (g y) v ≤ 0 → 0 ≤ dirDeriv4 ϑ y v → c₀ * ‖v‖ ≤ dirDeriv4 ϑ y v)
    {a b : ℝ} {c : ℝ → Vec4} (hpc : IsFutureCausalPieceOn4 g ϑ E a b c)
    {t : ℝ} (ht : t ∈ Icc a b) (hinB : ∀ s ∈ Icc a t, c s ∈ B) :
    ‖c t - c a‖ ≤ c₀⁻¹ * (ϑ (c t) - ϑ (c a)) := by
  by_cases hca_eq : c t - c a = 0
  · rw [hca_eq, norm_zero]
    have hle : ϑ (c a) ≤ ϑ (c t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact le_rfl
      · exact temporal_le_of_piece4 hE hϑ_sm
          ⟨hlt, fun s hs => hpc.2.1 ⟨hs.1, hs.2.trans ht.2⟩,
           fun s hs => hpc.2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩,
           fun s hs => hpc.2.2.2 s ⟨hs.1, hs.2.trans ht.2⟩⟩
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hc₀)) (sub_nonneg.mpr hle)
  · have hn_pos : 0 < ‖c t - c a‖ := norm_pos_iff.mpr hca_eq
    let e : Vec4 := ‖c t - c a‖⁻¹ • (c t - c a)
    have he_norm : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (ne_of_gt hn_pos)]
    let L_e : Vec4 →L[ℝ] ℝ := innerSL ℝ e
    let φ : ℝ → ℝ := fun s => c₀⁻¹ * ϑ (c s) - L_e (c s - c a)
    have hφ_hd : ∀ s ∈ Icc a t,
        HasDerivAt φ (c₀⁻¹ * dirDeriv4 ϑ (c s) (deriv c s) - L_e (deriv c s)) s := by
      intro s hs
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hc_d : DifferentiableAt ℝ c s :=
        ((hpc.2.2.1 s hs_ab).of_le (by simp)).differentiableAt one_ne_zero
      have h1 := (temporal_hasDerivAt_along_curve hE hϑ_sm (hpc.2.1 hs_ab) hc_d).const_mul c₀⁻¹
      have h2 : HasDerivAt (fun u => L_e (c u - c a)) (L_e (deriv c s)) s :=
        L_e.hasFDerivAt.comp_hasDerivAt s (hc_d.hasDerivAt.sub_const (c a))
      exact h1.sub h2
    have hφ_cont : ContinuousOn φ (Icc a t) :=
      fun s hs => (hφ_hd s hs).continuousAt.continuousWithinAt
    have hφ_mono : MonotoneOn φ (Icc a t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a t) hφ_cont ?_ ?_
      · intro s hs
        exact (hφ_hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem : s ∈ Icc a t := interior_subset hs
        have hs_ab : s ∈ Icc a b := ⟨hmem.1, hmem.2.trans ht.2⟩
        rw [(hφ_hd s hmem).deriv]
        have hfc := hpc.2.2.2 s hs_ab
        have hcb := hcone (c s) (hinB s hmem) (deriv c s) hfc.1 (le_of_lt hfc.2)
        have hcs : L_e (deriv c s) ≤ ‖deriv c s‖ := by
          calc L_e (deriv c s)
              = @inner ℝ Vec4 _ e (deriv c s) := rfl
            _ ≤ ‖e‖ * ‖deriv c s‖ := real_inner_le_norm e (deriv c s)
            _ = ‖deriv c s‖ := by rw [he_norm, one_mul]
        have hdiv : ‖deriv c s‖ ≤ c₀⁻¹ * dirDeriv4 ϑ (c s) (deriv c s) := by
          have := mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr (le_of_lt hc₀))
          rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc₀), one_mul] at this
        linarith
    have hle := hφ_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp [φ, L_e] at hle
    have ha_sub : @inner ℝ Vec4 _ e (c a - c a) = 0 := by simp
    have ht_sub : @inner ℝ Vec4 _ e (c t - c a) = ‖c t - c a‖ := by
      dsimp [e]
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
      field_simp [ne_of_gt hn_pos]
    rw [ha_sub, sub_zero, ht_sub] at hle
    linarith

/-- Any smooth Lorentzian spacetime `(E ⊆ ℝ⁴, g)` admitting a smooth temporal function `ϑ`
(`gradNormSq4 g ϑ < 0`) is strongly causal (`T.StronglyCausal`). -/
theorem coreTimeOrientation4_stronglyCausal {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0) :
    (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).StronglyCausal := by
  let U := OpenSpacetime4 E hE
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  intro x₀ W hW_open hx₀W
  have hW_val_open : IsOpen (Subtype.val '' W) := hE.isOpenMap_subtype_val W hW_open
  have hx₀_val : x₀.1 ∈ Subtype.val '' W := ⟨x₀, hx₀W, rfl⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hW_val_open x₀.1 hx₀_val
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  let B : Set Vec4 := Metric.closedBall x₀.1 r₀
  have hB_cpt : IsCompact B := isCompact_closedBall x₀.1 r₀
  have hB_sub_W : B ⊆ Subtype.val '' W := by
    refine (Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hr₁_sub
  have hB_sub_E : B ⊆ E := by
    intro y hy
    rcases hB_sub_W hy with ⟨z, _, rfl⟩
    exact z.2
  obtain ⟨c₀, hc₀_pos, hcone⟩ :=
    temporal_cone_norm_bound_on_compact hE hg_sm hg_lor hϑ_sm hϑ_tl hB_cpt hB_sub_E
  let V : Set U :=
    {z : U | ‖z.1 - x₀.1‖ < r₀ / 4 ∧ |ϑ z.1 - ϑ x₀.1| < c₀ * r₀ / 8}
  have hϑU_cont : Continuous (fun z : U => ϑ z.1) :=
    hϑ_sm.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  have hV_open : IsOpen V := by
    refine (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const).inter ?_
    exact isOpen_lt ((hϑU_cont.sub continuous_const).abs) continuous_const
  have hx₀V : x₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · simp; linarith
    · simp; positivity
  have hB_to_W : ∀ z : U, z.1 ∈ B → z ∈ W := by
    intro z hzB
    rcases hB_sub_W hzB with ⟨w, hwW, hw_eq⟩
    have hzw : z = w := Subtype.ext hw_eq.symm
    rwa [hzw]
  have hV_sub_W : V ⊆ W := by
    intro z hzV
    apply hB_to_W z
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [hzV.1]
  refine ⟨V, hV_open, hx₀V, hV_sub_W, ?_⟩
  intro a b haV hbV P
  -- Prove by induction on `Q` that for any chain starting at `a ∈ V` whose endpoint `q` has
  -- `ϑ q.1 - ϑ a.1 < c₀ * r₀ / 4`, every `z ∈ Q.image` stays in `B` with
  -- `‖z.1 - a.1‖ ≤ c₀⁻¹ * (ϑ z.1 - ϑ a.1)`.
  have hchain_stay : ∀ {q : U} (Q : T.CausalChainWithin univ a q),
      ϑ q.1 - ϑ a.1 < c₀ * r₀ / 4 →
      ∀ z ∈ Q.image, z.1 ∈ B ∧ ‖z.1 - a.1‖ ≤ c₀⁻¹ * (ϑ z.1 - ϑ a.1) := by
    intro q Q
    induction Q with
    | nil _ =>
      intro _ z hz
      simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hz
      subst hz
      refine ⟨?_, by simp⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [haV.1]
    | @snoc p₁ p₂ prev cU hcU _ ih =>
      intro hϑ_p₂
      let c_raw : ℝ → Vec4 := fun s => (cU.curve s).1
      have hpc_raw : IsFutureCausalPieceOn4 g ϑ E cU.start cU.finish c_raw := by
        refine ⟨cU.ordered, fun s _ => (cU.curve s).2, ?_, ?_⟩
        · intro s hs
          exact contMDiffAt_iff_contDiffAt.mp
            ((openSpacetime4_sub_val_smooth U (cU.curve s)).comp s (cU.smooth s hs))
        · intro s hs
          have hvel := openSpacetime4_curveVelocity_eq_deriv U (cU.smooth s hs)
          have hfc := hcU s hs
          rw [hvel] at hfc
          exact (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor hϑ_sm hϑ_tl
            (cU.curve s) (deriv c_raw s)).mp hfc
      have hc_start : c_raw cU.start = p₁.1 := congrArg Subtype.val cU.start_eq
      have hc_finish : c_raw cU.finish = p₂.1 := congrArg Subtype.val cU.finish_eq
      have hϑ_mono_piece : ∀ {u w : ℝ}, u ∈ Icc cU.start cU.finish →
          w ∈ Icc cU.start cU.finish → u ≤ w → ϑ (c_raw u) ≤ ϑ (c_raw w) := by
        intro u w hu hw huw
        rcases eq_or_lt_of_le huw with rfl | hlt
        · exact le_rfl
        · exact temporal_le_of_piece4 hE hϑ_sm
            ⟨hlt, fun τ hτ => hpc_raw.2.1 ⟨hu.1.trans hτ.1, hτ.2.trans hw.2⟩,
             fun τ hτ => hpc_raw.2.2.1 τ ⟨hu.1.trans hτ.1, hτ.2.trans hw.2⟩,
             fun τ hτ => hpc_raw.2.2.2 τ ⟨hu.1.trans hτ.1, hτ.2.trans hw.2⟩⟩
      have hstart_mem : cU.start ∈ Icc cU.start cU.finish := ⟨le_rfl, le_of_lt cU.ordered⟩
      have hfinish_mem : cU.finish ∈ Icc cU.start cU.finish := ⟨le_of_lt cU.ordered, le_rfl⟩
      have hϑ_p₁_le_p₂ : ϑ p₁.1 ≤ ϑ p₂.1 := by
        rw [← hc_start, ← hc_finish]
        exact hϑ_mono_piece hstart_mem hfinish_mem (le_of_lt cU.ordered)
      have hϑ_p₁ : ϑ p₁.1 - ϑ a.1 < c₀ * r₀ / 4 := by linarith
      have hprev_stay := ih hϑ_p₁
      obtain ⟨hp₁_B, hp₁_lip⟩ := hprev_stay p₁ prev.finish_mem
      have ha_p₁_causal : CausalIn4 g ϑ E a.1 p₁.1 :=
        (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl a p₁).mp
          ((TimeOrientation.causalWithin_univ_iff T).mp prev.causalWithin)
      have hϑ_a_le_p₁ : ϑ a.1 ≤ ϑ p₁.1 := temporal_le_of_causalIn4 hE hϑ_sm ha_p₁_causal
      have hp₁_rad : ‖p₁.1 - x₀.1‖ < r₀ / 2 := by
        have htri : ‖p₁.1 - x₀.1‖ ≤ ‖p₁.1 - a.1‖ + ‖a.1 - x₀.1‖ := by
          simpa [dist_eq_norm] using dist_triangle p₁.1 a.1 x₀.1
        have hlip_bd : c₀⁻¹ * (ϑ p₁.1 - ϑ a.1) < r₀ / 4 := by
          have := mul_lt_mul_of_pos_left hϑ_p₁ (inv_pos.mpr hc₀_pos)
          have hrhs : c₀⁻¹ * (c₀ * r₀ / 4) = r₀ / 4 := by field_simp [ne_of_gt hc₀_pos]
          rwa [hrhs] at this
        linarith [haV.1]
      have hpiece_inB : ∀ s ∈ Icc cU.start cU.finish, c_raw s ∈ B := by
        by_contra hnot_all
        push Not at hnot_all
        rcases hnot_all with ⟨s_bad, hs_bad, hnotB⟩
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnotB
        let f_rad : ℝ → ℝ := fun u => ‖c_raw u - x₀.1‖
        have hf_cont : ContinuousOn f_rad (Icc cU.start cU.finish) := by
          intro u hu
          exact (((hpc_raw.2.2.1 u hu).continuousAt.sub continuousAt_const).norm).continuousWithinAt
        let S_exit : Set ℝ := {u ∈ Icc cU.start s_bad | r₀ ≤ f_rad u}
        have hS_ne : S_exit.Nonempty := ⟨s_bad, ⟨hs_bad.1, le_rfl⟩, le_of_lt hnotB⟩
        have hS_bdd : BddBelow S_exit := ⟨cU.start, fun u hu => hu.1.1⟩
        let t_star : ℝ := sInf S_exit
        have hS_closed : IsClosed S_exit := by
          have hf_sub : ContinuousOn f_rad (Icc cU.start s_bad) :=
            hf_cont.mono fun u hu => ⟨hu.1, hu.2.trans hs_bad.2⟩
          obtain ⟨C_cl, hC_cl, hC_eq⟩ :=
            continuousOn_iff_isClosed.mp hf_sub (Ici r₀) isClosed_Ici
          have heq : S_exit = Icc cU.start s_bad ∩ C_cl := by
            rw [Set.inter_comm _ C_cl, ← hC_eq]
            ext u; simp [S_exit, Set.mem_inter_iff, and_comm]
          rw [heq]
          exact isClosed_Icc.inter hC_cl
        have ht_mem : t_star ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
        have ht_ab : t_star ∈ Icc cU.start cU.finish :=
          ⟨ht_mem.1.1, ht_mem.1.2.trans hs_bad.2⟩
        have hprefix_inB : ∀ u ∈ Icc cU.start t_star, c_raw u ∈ B := by
          intro u hu
          rw [Metric.mem_closedBall, dist_eq_norm]
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · by_contra hgt
            push Not at hgt
            have ht_gt_start : cU.start < t_star := by
              refine lt_of_le_of_ne ht_mem.1.1 fun heq => ?_
              have h0 : f_rad cU.start < r₀ / 2 := by simpa [f_rad, hc_start] using hp₁_rad
              rw [heq] at h0
              linarith
            have hf_t_cont : ContinuousWithinAt f_rad (Icc cU.start t_star) t_star :=
              (hf_cont t_star ht_ab).mono fun w hw => ⟨hw.1, hw.2.trans ht_ab.2⟩
            have hev_gt : {w : ℝ | r₀ < f_rad w} ∈ nhdsWithin t_star (Icc cU.start t_star) :=
              hf_t_cont.eventually (isOpen_Ioi.mem_nhds hgt)
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_gt
            let w₀ : ℝ := max cU.start (t_star - δ / 2)
            have hw₀_lt : w₀ < t_star := max_lt ht_gt_start (by linarith)
            have hw₀_Icc : w₀ ∈ Icc cU.start t_star := ⟨le_max_left _ _, le_of_lt hw₀_lt⟩
            have hw₀_dist : w₀ ∈ Metric.ball t_star δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw₀_lt)]
              have : t_star - δ / 2 ≤ w₀ := le_max_right _ _
              linarith
            have hw₀_S : w₀ ∈ S_exit :=
              ⟨⟨hw₀_Icc.1, hw₀_Icc.2.trans ht_mem.1.2⟩, le_of_lt (hδ ⟨hw₀_dist, hw₀_Icc⟩)⟩
            exact not_lt_of_ge (csInf_le hS_bdd hw₀_S) hw₀_lt
          · by_contra hgt
            push Not at hgt
            have hu_S : u ∈ S_exit :=
              ⟨⟨hu.1, (le_of_lt hlt).trans ht_mem.1.2⟩, le_of_lt hgt⟩
            exact not_lt_of_ge (csInf_le hS_bdd hu_S) hlt
        have hlip_t :=
          norm_sub_le_temporal_on_ball hE hϑ_sm hc₀_pos hcone hpc_raw ht_ab hprefix_inB
        rw [hc_start] at hlip_t
        have hϑ_t_le : ϑ (c_raw t_star) ≤ ϑ p₂.1 := by
          rw [← hc_finish]
          exact hϑ_mono_piece ht_ab hfinish_mem ht_ab.2
        have htri₁ : ‖c_raw t_star - x₀.1‖ ≤ ‖c_raw t_star - p₁.1‖ + ‖p₁.1 - a.1‖ + ‖a.1 - x₀.1‖ := by
          have h1 : ‖c_raw t_star - x₀.1‖ ≤ ‖c_raw t_star - p₁.1‖ + ‖p₁.1 - x₀.1‖ := by
            simpa [dist_eq_norm] using dist_triangle (c_raw t_star) p₁.1 x₀.1
          have h2 : ‖p₁.1 - x₀.1‖ ≤ ‖p₁.1 - a.1‖ + ‖a.1 - x₀.1‖ := by
            simpa [dist_eq_norm] using dist_triangle p₁.1 a.1 x₀.1
          linarith
        have hsum_lip : ‖c_raw t_star - p₁.1‖ + ‖p₁.1 - a.1‖ ≤ c₀⁻¹ * (ϑ p₂.1 - ϑ a.1) := by
          have hadd : c₀⁻¹ * (ϑ (c_raw t_star) - ϑ p₁.1) + c₀⁻¹ * (ϑ p₁.1 - ϑ a.1) =
              c₀⁻¹ * (ϑ (c_raw t_star) - ϑ a.1) := by ring
          have hle_p₂ : c₀⁻¹ * (ϑ (c_raw t_star) - ϑ a.1) ≤ c₀⁻¹ * (ϑ p₂.1 - ϑ a.1) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hc₀_pos))
          linarith
        have hlip_bd : c₀⁻¹ * (ϑ p₂.1 - ϑ a.1) < r₀ / 4 := by
          have := mul_lt_mul_of_pos_left hϑ_p₂ (inv_pos.mpr hc₀_pos)
          have hrhs : c₀⁻¹ * (c₀ * r₀ / 4) = r₀ / 4 := by field_simp [ne_of_gt hc₀_pos]
          rwa [hrhs] at this
        have hge_r₀ : r₀ ≤ ‖c_raw t_star - x₀.1‖ := ht_mem.2
        linarith [haV.1]
      intro z hz
      simp only [TimeOrientation.CausalChainWithin.image, mem_union, mem_image] at hz
      rcases hz with hz_prev | ⟨s, hs, rfl⟩
      · exact hprev_stay z hz_prev
      · refine ⟨hpiece_inB s hs, ?_⟩
        have hlip_s := norm_sub_le_temporal_on_ball hE hϑ_sm hc₀_pos hcone hpc_raw hs
          (fun u hu => hpiece_inB u ⟨hu.1, hu.2.trans hs.2⟩)
        rw [hc_start] at hlip_s
        have htri : ‖c_raw s - a.1‖ ≤ ‖c_raw s - p₁.1‖ + ‖p₁.1 - a.1‖ := by
          simpa [dist_eq_norm] using dist_triangle (c_raw s) p₁.1 a.1
        linarith
  have hϑ_ba : ϑ b.1 - ϑ a.1 < c₀ * r₀ / 4 := by
    have ha_abs := abs_lt.mp haV.2
    have hb_abs := abs_lt.mp hbV.2
    linarith
  intro z hz
  exact hB_to_W z (hchain_stay P hϑ_ba z hz).1

/-- **Precompact-to-Compact Causal Closedness (`TruthMines.Core` Upgrade)**:
if every causal diamond `T.causalDiamond p q` on `OpenSpacetime4 E hE` is contained in some
compact subset `K ⊆ OpenSpacetime4 E hE`, then `exists_compact_weight_graph` yields closedness of
`{z : U × U | T.Causal z.1 z.2}` and hence compactness of every causal diamond. -/
theorem isClosed_coreCausal_of_precompact {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hpre : ∀ p q : OpenSpacetime4 E hE,
      ∃ K : Set (OpenSpacetime4 E hE),
        IsCompact K ∧
        (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).causalDiamond p q ⊆ K) :
    IsClosed {z : OpenSpacetime4 E hE × OpenSpacetime4 E hE |
      (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).Causal z.1 z.2} := by
  let U := OpenSpacetime4 E hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hstrong : T.StronglyCausal :=
    coreTimeOrientation4_stronglyCausal hE hg_sm hg_lor hϑ_sm hϑ_tl
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨p, _, hp⟩ := mem_closure_iff_nhds.mp (T.self_mem_closure_chronological z.1).2 univ
    Filter.univ_mem
  obtain ⟨q, _, hq⟩ := mem_closure_iff_nhds.mp (T.self_mem_closure_chronological z.2).1 univ
    Filter.univ_mem
  let W : Set (U × U) := {w | T.Chronological p w.1 ∧ T.Chronological w.2 q}
  have hoW : IsOpen W :=
    (T.isOpen_chronological.preimage (continuous_const.prodMk continuous_fst)).inter
      (T.isOpen_chronological.preimage (continuous_snd.prodMk continuous_const))
  obtain ⟨K, hK_cpt, hK_sub⟩ := hpre p q
  obtain ⟨D, met, tor⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D met tor
  obtain ⟨V, hcV, realize, major⟩ := exists_compact_weight_graph hstrong hreg met tor hK_cpt
  let R : Set (U × U) := (fun e : U × U × ℝ => (e.1, e.2.1)) '' V
  have hcR : IsClosed R :=
    (hcV.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have hnotR : z ∉ R := by
    rintro ⟨e, he, heq⟩
    obtain ⟨P, _, _⟩ := realize e he
    apply hz
    rw [← heq]
    exact P.ambient_causal
  have hnei := (hoW.inter hcR.isOpen_compl).mem_nhds ⟨⟨hp, hq⟩, hnotR⟩
  apply Filter.mem_of_superset hnei
  rintro ⟨x, y⟩ ⟨hinW, houtR⟩ hc
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).mpr hc)
  have hP_in_K : P.image ⊆ K := by
    intro a ha
    have h := P.image_subset_causalDiamond ha
    exact hK_sub ⟨hinW.1.causal.trans h.1, h.2.trans hinW.2.causal⟩
  obtain ⟨w, hw, _⟩ := major P hP_in_K
  exact houtR ⟨(x, y, w), hw, rfl⟩

/-- **Precompact-to-Compact `causalDiamond4` Theorem**:
if `(E ⊆ ℝ⁴, g)` admits a smooth temporal function `ϑ` (`gradNormSq4 g ϑ < 0` on `E`) and every
`causalDiamond4 g ϑ E p q` (`p, q ∈ E`) is contained in some compact subset `K ⊆ E`, then every
`causalDiamond4 g ϑ E p q` is compact. -/
theorem isCompact_causalDiamond4_of_precompact {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hpre : ∀ p ∈ E, ∀ q ∈ E,
      ∃ K : Set Vec4, IsCompact K ∧ K ⊆ E ∧ causalDiamond4 g ϑ E p q ⊆ K) :
    ∀ p ∈ E, ∀ q ∈ E, IsCompact (causalDiamond4 g ϑ E p q) := by
  let U := OpenSpacetime4 E hE
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hpreU : ∀ pU qU : U, ∃ KU : Set U, IsCompact KU ∧ T.causalDiamond pU qU ⊆ KU := by
    intro pU qU
    obtain ⟨K, hK_cpt, hK_sub_E, hdiam_sub⟩ := hpre pU.1 pU.2 qU.1 qU.2
    let KU : Set U := Subtype.val ⁻¹' K
    have hKU_cpt : IsCompact KU := by
      have him : K = Subtype.val '' KU := by
        ext x
        constructor
        · intro hx; exact ⟨⟨x, hK_sub_E hx⟩, hx, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact hz
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (him ▸ hK_cpt)
    refine ⟨KU, hKU_cpt, ?_⟩
    intro z hz
    apply hdiam_sub
    rw [← coreCausalDiamond_image_eq hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU]
    exact ⟨z, hz, rfl⟩
  have hclosed := isClosed_coreCausal_of_precompact hE hg_sm hg_lor hϑ_sm hϑ_tl hpreU
  intro p hp q hq
  let pU : U := ⟨p, hp⟩
  let qU : U := ⟨q, hq⟩
  obtain ⟨KU, hKU_cpt, hKU_sub⟩ := hpreU pU qU
  have hdiam_closed : IsClosed (T.causalDiamond pU qU) :=
    (hclosed.preimage (continuous_const.prodMk continuous_id)).inter
      (hclosed.preimage (continuous_id.prodMk continuous_const))
  have hdiam_cpt : IsCompact (T.causalDiamond pU qU) :=
    hKU_cpt.of_isClosed_subset hdiam_closed hKU_sub
  rw [← coreCausalDiamond_image_eq hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU]
  exact hdiam_cpt.image continuous_subtype_val

/-- Direct translation from compactness of `causalDiamond4 g ϑ E p q` (`p, q ∈ E`) to compactness
of `(coreTimeOrientation4 ...).causalDiamond pU qU` on `OpenSpacetime4 E hE`. -/
theorem coreCausalDiamond_isCompact_of_compact4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ p ∈ E, ∀ q ∈ E, IsCompact (causalDiamond4 g ϑ E p q))
    (pU qU : OpenSpacetime4 E hE) :
    IsCompact ((coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).causalDiamond pU qU) := by
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    ((coreCausalDiamond_image_eq hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU).symm ▸
      hcpt pU.1 pU.2 qU.1 qU.2)



/-! ### 6. Equivalence of `lorentzDistance4` with `Core` Time Separation and Unit-Speed Maximizers -/

lemma pieceProperTime4_nonneg (g : Sym2Field4) {a b : ℝ} (hab : a ≤ b) (c : ℝ → Vec4) :
    0 ≤ pieceProperTime4 g a b c :=
  intervalIntegral.integral_nonneg hab fun _ _ => Real.sqrt_nonneg _

lemma FutureCausalChainIn4.start_mem {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q : Vec4} (P : FutureCausalChainIn4 g ϑ E p q) : p ∈ E := by
  induction P with
  | nil hp => exact hp
  | snoc prev _ _ _ _ _ _ ih => exact ih

lemma FutureCausalChainIn4.finish_mem {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q : Vec4} (P : FutureCausalChainIn4 g ϑ E p q) : q ∈ E := by
  induction P with
  | nil hp => exact hp
  | snoc _ a b c hpc _ hfinish =>
    rw [← hfinish]
    exact hpc.2.1 ⟨le_of_lt hpc.1, le_rfl⟩

lemma FutureCausalChainIn4.properTimeLength_nonneg {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q : Vec4} (P : FutureCausalChainIn4 g ϑ E p q) :
    0 ≤ P.properTimeLength := by
  induction P with
  | nil _ => simp [FutureCausalChainIn4.properTimeLength]
  | snoc prev a b c hpc _ _ ih =>
    simp only [FutureCausalChainIn4.properTimeLength]
    exact add_nonneg ih (pieceProperTime4_nonneg g (le_of_lt hpc.1) c)

/-- Concatenation of two `FutureCausalChainIn4` paths in `E`. -/
def FutureCausalChainIn4.append {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q r : Vec4} (P : FutureCausalChainIn4 g ϑ E p q) :
    FutureCausalChainIn4 g ϑ E q r → FutureCausalChainIn4 g ϑ E p r
  | .nil _ => P
  | .snoc prev a b c hpc hstart hfinish =>
    .snoc (P.append prev) a b c hpc hstart hfinish

lemma FutureCausalChainIn4.properTimeLength_append {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q r : Vec4} (P : FutureCausalChainIn4 g ϑ E p q)
    (Q : FutureCausalChainIn4 g ϑ E q r) :
    (P.append Q).properTimeLength = P.properTimeLength + Q.properTimeLength := by
  induction Q with
  | nil _ => simp [FutureCausalChainIn4.append, FutureCausalChainIn4.properTimeLength]
  | snoc prev a b c hpc hstart hfinish ih =>
    simp only [FutureCausalChainIn4.append, FutureCausalChainIn4.properTimeLength, ih]
    ring

lemma FutureCausalChainIn4.toCausalIn4 {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q : Vec4} (P : FutureCausalChainIn4 g ϑ E p q) :
    CausalIn4 g ϑ E p q := by
  refine ⟨P.start_mem, P.finish_mem, ?_⟩
  induction P with
  | nil _ => exact Relation.ReflTransGen.refl
  | snoc _ a b c hpc hstart hfinish ih =>
    exact Relation.ReflTransGen.tail ih ⟨a, b, c, hpc, hstart, hfinish⟩

lemma nonempty_futureCausalChainIn4_iff_causalIn4 {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q : Vec4} :
    Nonempty (FutureCausalChainIn4 g ϑ E p q) ↔ CausalIn4 g ϑ E p q := by
  constructor
  · rintro ⟨P⟩; exact P.toCausalIn4
  · rintro ⟨hp, _, hrel⟩
    have hgen : ∀ y : Vec4,
        Relation.ReflTransGen
          (fun u w => ∃ (a b : ℝ) (c : ℝ → Vec4),
            IsFutureCausalPieceOn4 g ϑ E a b c ∧ c a = u ∧ c b = w) p y →
        Nonempty (FutureCausalChainIn4 g ϑ E p y) := by
      intro y hpy
      induction hpy with
      | refl => exact ⟨.nil hp⟩
      | @tail u w _ huw ih =>
        obtain ⟨prev⟩ := ih
        rcases huw with ⟨a, b, c, hpc, hca, hcb⟩
        exact ⟨.snoc prev a b c hpc hca hcb⟩
    exact hgen q hrel

lemma corePiece_properTime_eq_pieceProperTime4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {p q : OpenSpacetime4 E hE} (cU : SmoothCurvePiece 𝓘(ℝ, Vec4) p q) :
    cU.properTime (coreLorentzianMetric4 hE hg_sm hg_lor) =
      pieceProperTime4 g cU.start cU.finish (fun s => (cU.curve s).1) := by
  let U := OpenSpacetime4 E hE
  unfold SmoothCurvePiece.properTime pieceProperTime4
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (le_of_lt cU.ordered)] at ht
  dsimp only
  have hvel := openSpacetime4_curveVelocity_eq_deriv U (cU.smooth t ht)
  rw [hvel]
  dsimp only [coreLorentzianMetric4]
  change Real.sqrt (-matrixBilinCLM4 (g (cU.curve t).1)
      (deriv (fun s => (cU.curve s).1) t) (deriv (fun s => (cU.curve s).1) t)) =
    Real.sqrt (-quadForm4 (g (cU.curve t).1) (deriv (fun s => (cU.curve s).1) t))
  rw [matrixBilinCLM4_apply]
  rfl

lemma exists_corePiece_of_piece4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (p q : OpenSpacetime4 E hE) {a b : ℝ} {c : ℝ → Vec4}
    (hpc : IsFutureCausalPieceOn4 g ϑ E a b c) (hca : c a = p.1) (hcb : c b = q.1) :
    ∃ cU : SmoothCurvePiece 𝓘(ℝ, Vec4) p q,
      cU.IsFutureCausal (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl) ∧
      cU.properTime (coreLorentzianMetric4 hE hg_sm hg_lor) = pieceProperTime4 g a b c := by
  classical
  let U := OpenSpacetime4 E hE
  rcases hpc with ⟨hab, hmaps, hsm, hfc⟩
  let fU : ℝ → U := fun s => if hs : c s ∈ E then ⟨c s, hs⟩ else p
  have hfU_val : ∀ s : ℝ, c s ∈ E → (fU s).1 = c s := by
    intro s hs; simp only [fU, hs, ↓reduceDIte]
  have hfU_val_ev : ∀ t ∈ Icc a b, (fun s => (fU s).1) =ᶠ[𝓝 t] c := by
    intro t ht
    have hct : ContinuousAt c t := (hsm t ht).continuousAt
    filter_upwards [hct.preimage_mem_nhds (hE.mem_nhds (hmaps ht))] with s hsE
    exact hfU_val s hsE
  have hfU_sm : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ fU t := by
    intro t ht
    exact openSpacetime4_lift_smooth U ((hsm t ht).congr_of_eventuallyEq (hfU_val_ev t ht))
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, le_of_lt hab⟩
  have hb_mem : b ∈ Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hfU_a : fU a = p := Subtype.ext ((hfU_val a (hmaps ha_mem)).trans hca)
  have hfU_b : fU b = q := Subtype.ext ((hfU_val b (hmaps hb_mem)).trans hcb)
  let piece : SmoothCurvePiece 𝓘(ℝ, Vec4) p q :=
    { start := a
      finish := b
      ordered := hab
      curve := fU
      start_eq := hfU_a
      finish_eq := hfU_b
      smooth := hfU_sm }
  refine ⟨piece, ?_, ?_⟩
  · intro t ht
    have hvel : (curveVelocity (I := 𝓘(ℝ, Vec4)) piece.curve t : Vec4) = deriv c t := by
      change (curveVelocity (I := 𝓘(ℝ, Vec4)) fU t : Vec4) = deriv c t
      rw [openSpacetime4_curveVelocity_eq_deriv U (hfU_sm t ht)]
      exact (hfU_val_ev t ht).deriv_eq
    have hct_eq : (piece.curve t).1 = c t := hfU_val t (hmaps ht)
    rw [hvel]
    refine (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor hϑ_sm hϑ_tl
      (piece.curve t) (deriv c t)).mpr ?_
    rw [hct_eq]
    exact hfc t ht
  · rw [corePiece_properTime_eq_pieceProperTime4 hE hg_sm hg_lor piece]
    unfold pieceProperTime4
    change (∫ s in a..b, Real.sqrt (-quadForm4 (g (fU s).1) (deriv (fun u => (fU u).1) s))) =
      ∫ s in a..b, Real.sqrt (-quadForm4 (g (c s)) (deriv c s))
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_of_lt hab)] at ht
    dsimp only
    rw [hfU_val t (hmaps ht), (hfU_val_ev t ht).deriv_eq]

lemma exists_coreChain_eq_length {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    {p q : Vec4} (P : FutureCausalChainIn4 g ϑ E p q)
    (hp : p ∈ E) (hq : q ∈ E) :
    ∃ Q : (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).CausalChainWithin
        Set.univ ⟨p, hp⟩ ⟨q, hq⟩,
      Q.length = P.properTimeLength := by
  let U := OpenSpacetime4 E hE
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  revert hq
  induction P with
  | nil _ =>
    intro hq
    have hpq : (⟨p, hp⟩ : U) = ⟨p, hq⟩ := rfl
    rw [← hpq]
    refine ⟨.nil (⟨p, hp⟩ : U) (Set.mem_univ _), ?_⟩
    simp [TimeOrientation.CausalChainWithin.length, FutureCausalChainIn4.properTimeLength]
  | @snoc u w prev a b c hpc hca hcb ih =>
    intro hq
    have hu : u ∈ E := prev.finish_mem
    obtain ⟨Q_prev, hlen_prev⟩ := ih hu
    obtain ⟨cU, hcU, hpt⟩ :=
      exists_corePiece_of_piece4 hE hg_sm hg_lor hϑ_sm hϑ_tl ⟨u, hu⟩ ⟨w, hq⟩ hpc hca hcb
    refine ⟨.snoc Q_prev cU hcU (fun _ _ => Set.mem_univ _), ?_⟩
    simp only [TimeOrientation.CausalChainWithin.length, FutureCausalChainIn4.properTimeLength,
      hlen_prev, hpt]

lemma exists_chainIn4_eq_length {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    {p q : OpenSpacetime4 E hE}
    (Q : (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl).CausalChainWithin Set.univ p q) :
    ∃ P : FutureCausalChainIn4 g ϑ E p.1 q.1,
      P.properTimeLength = Q.length := by
  let U := OpenSpacetime4 E hE
  induction Q with
  | nil _ =>
    refine ⟨.nil p.2, ?_⟩
    simp [TimeOrientation.CausalChainWithin.length, FutureCausalChainIn4.properTimeLength]
  | @snoc z₂ z₃ prev cU hcU _ ih =>
    obtain ⟨P_prev, hlen_prev⟩ := ih
    let c_raw : ℝ → Vec4 := fun s => (cU.curve s).1
    have hpc : IsFutureCausalPieceOn4 g ϑ E cU.start cU.finish c_raw := by
      refine ⟨cU.ordered, fun s _ => (cU.curve s).2, ?_, ?_⟩
      · intro s hs
        exact contMDiffAt_iff_contDiffAt.mp
          ((openSpacetime4_sub_val_smooth U (cU.curve s)).comp s (cU.smooth s hs))
      · intro s hs
        have hvel := openSpacetime4_curveVelocity_eq_deriv U (cU.smooth s hs)
        have hfc := hcU s hs
        rw [hvel] at hfc
        exact (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor hϑ_sm hϑ_tl
          (cU.curve s) (deriv c_raw s)).mp hfc
    refine ⟨.snoc P_prev cU.start cU.finish c_raw hpc
      (congrArg Subtype.val cU.start_eq) (congrArg Subtype.val cU.finish_eq), ?_⟩
    simp only [FutureCausalChainIn4.properTimeLength, TimeOrientation.CausalChainWithin.length,
      hlen_prev, corePiece_properTime_eq_pieceProperTime4 hE hg_sm hg_lor cU]
    rfl

/-- Exact equality between `lorentzDistance4 g ϑ E p.1 q.1` in `Statement.lean` and
`(GeodesicExponential.timeSeparation T p q).toReal` in `TruthMines.Core.Geometry.Lorentzian`. -/
theorem lorentzDistance4_eq_core_timeSeparation {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (p q : OpenSpacetime4 E hE) :
    lorentzDistance4 g ϑ E p.1 q.1 =
      (timeSeparation (coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl) p q).toReal := by
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  unfold lorentzDistance4 timeSeparation
  congr 2
  ext l
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_coreChain_eq_length hE hg_sm hg_lor hϑ_sm hϑ_tl P p.2 q.2
    exact ⟨Q, by rw [hQ]⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨P, hP⟩ := exists_chainIn4_eq_length hE hg_sm hg_lor hϑ_sm hϑ_tl Q
    exact ⟨P, by rw [hP]⟩

lemma lorentzDistance4_nonneg (g : Sym2Field4) (ϑ : Vec4 → ℝ) (E : Set Vec4) (p q : Vec4) :
    0 ≤ lorentzDistance4 g ϑ E p q :=
  ENNReal.toReal_nonneg

lemma lorentzDistance4_of_not_causalIn4 {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4}
    {p q : Vec4} (hnot : ¬ CausalIn4 g ϑ E p q) :
    lorentzDistance4 g ϑ E p q = 0 := by
  have hempty : {l : ℝ≥0∞ |
      ∃ P : FutureCausalChainIn4 g ϑ E p q, ENNReal.ofReal P.properTimeLength = l} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro l ⟨P, _⟩
    exact hnot P.toCausalIn4
  simp [lorentzDistance4, hempty]

/-- Every future causal chain in a globally hyperbolic `(E, g, ϑ)` has elapsed proper time bounded
above by `lorentzDistance4 g ϑ E p q`. -/
theorem properTimeLength_le_lorentzDistance4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ x ∈ E, ∀ y ∈ E, IsCompact (causalDiamond4 g ϑ E x y))
    {p q : Vec4} (P : FutureCausalChainIn4 g ϑ E p q) :
    P.properTimeLength ≤ lorentzDistance4 g ϑ E p q := by
  let U := OpenSpacetime4 E hE
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  let pU : U := ⟨p, P.start_mem⟩
  let qU : U := ⟨q, P.finish_mem⟩
  have hstrong := coreTimeOrientation4_stronglyCausal hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hcptU := coreCausalDiamond_isCompact_of_compact4 hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt
  have hfin := globallyHyperbolic_timeSeparation_finite hstrong hcptU pU qU
  obtain ⟨Q, hQ⟩ := exists_coreChain_eq_length hE hg_sm hg_lor hϑ_sm hϑ_tl P pU.2 qU.2
  have hle : ENNReal.ofReal P.properTimeLength ≤ timeSeparation T pU qU := by
    rw [← hQ]
    exact length_le_timeSeparation Q
  rw [show lorentzDistance4 g ϑ E p q = lorentzDistance4 g ϑ E pU.1 qU.1 from rfl,
    lorentzDistance4_eq_core_timeSeparation hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU]
  have h1 := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal P.properTimeLength_nonneg] at h1

/-- Reverse triangle inequality for `lorentzDistance4` along causally ordered triples in `E`. -/
theorem lorentzDistance4_reverse_triangle {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ x ∈ E, ∀ y ∈ E, IsCompact (causalDiamond4 g ϑ E x y))
    {p q r : Vec4} (hpq : CausalIn4 g ϑ E p q) (hqr : CausalIn4 g ϑ E q r) :
    lorentzDistance4 g ϑ E p q + lorentzDistance4 g ϑ E q r ≤ lorentzDistance4 g ϑ E p r := by
  let U := OpenSpacetime4 E hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  let pU : U := ⟨p, hpq.1⟩
  let qU : U := ⟨q, hpq.2.1⟩
  let rU : U := ⟨r, hqr.2.1⟩
  have hstrong := coreTimeOrientation4_stronglyCausal hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hcptU := coreCausalDiamond_isCompact_of_compact4 hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt
  have hcpq : T.Causal pU qU := (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU).mpr hpq
  have hcqr : T.Causal qU rU := (coreCausal_iff_causalIn4 hE hg_sm hg_lor hϑ_sm hϑ_tl qU rU).mpr hqr
  have hrealize : ∀ (x y : U), T.Causal x y →
      ∃ Q : T.CausalChainWithin univ x y, Q.length = (timeSeparation T x y).toReal := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq
      refine ⟨.nil x (mem_univ _), ?_⟩
      rw [timeSeparation_self hstrong x]
      simp [TimeOrientation.CausalChainWithin.length]
    · obtain ⟨D, met, tor, c, hc, _, hts⟩ :=
        avez_seifert_timeSeparation hstrong hxy heq (hcptU x y)
      refine ⟨c.asChain hc, ?_⟩
      rw [c.length_asChain hc, hts, ENNReal.toReal_ofReal]
      unfold SmoothCurvePiece.properTime
      exact intervalIntegral.integral_nonneg (le_of_lt c.ordered) fun _ _ => Real.sqrt_nonneg _
  obtain ⟨Q₁, hQ₁⟩ := hrealize pU qU hcpq
  obtain ⟨Q₂, hQ₂⟩ := hrealize qU rU hcqr
  obtain ⟨P, hP⟩ := exists_chainIn4_eq_length hE hg_sm hg_lor hϑ_sm hϑ_tl (Q₁.append Q₂)
  have hle := properTimeLength_le_lorentzDistance4 hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt P
  rw [hP, TimeOrientation.CausalChainWithin.length_append, hQ₁, hQ₂,
    ← lorentzDistance4_eq_core_timeSeparation hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU,
    ← lorentzDistance4_eq_core_timeSeparation hE hg_sm hg_lor hϑ_sm hϑ_tl qU rU] at hle
  exact hle

/-- Joint continuity of `lorentzDistance4 g ϑ E` on `E ×ˢ E` when `(E, g, ϑ)` has compact causal
diamonds. -/
theorem lorentzDistance4_continuousOn {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ x ∈ E, ∀ y ∈ E, IsCompact (causalDiamond4 g ϑ E x y)) :
    ContinuousOn (fun z : Vec4 × Vec4 => lorentzDistance4 g ϑ E z.1 z.2) (E ×ˢ E) := by
  let U := OpenSpacetime4 E hE
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hstrong := coreTimeOrientation4_stronglyCausal hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hcptU := coreCausalDiamond_isCompact_of_compact4 hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt
  have hcontU : Continuous (fun w : U × U => (timeSeparation T w.1 w.2).toReal) :=
    globallyHyperbolic_realDistance_continuous hstrong hcptU
  intro z ⟨hz₁, hz₂⟩
  let zU : U × U := (⟨z.1, hz₁⟩, ⟨z.2, hz₂⟩)
  classical
  let lift : Vec4 × Vec4 → U × U := fun w =>
    if hw : w.1 ∈ E ∧ w.2 ∈ E then (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩) else zU
  have hlift_z : lift z = zU := by simp [lift, hz₁, hz₂, zU]
  have hlift_ev : ∀ᶠ w in 𝓝 z, w.1 ∈ E ∧ w.2 ∈ E :=
    Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (hE.mem_nhds hz₁))
      (continuous_snd.continuousAt.preimage_mem_nhds (hE.mem_nhds hz₂))
  have hlift_cont : ContinuousAt lift z := by
    rw [continuousAt_def]
    intro W hW
    rw [hlift_z] at hW
    rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀_sub, hW₀_open, hzW₀⟩
    obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hzW₁, hzW₂, hsub⟩ :=
      isOpen_prod_iff.mp hW₀_open zU.1 zU.2 hzW₀
    have hV₁ : Subtype.val '' W₁ ∈ 𝓝 z.1 :=
      (hE.isOpenMap_subtype_val W₁ hW₁_open).mem_nhds ⟨zU.1, hzW₁, rfl⟩
    have hV₂ : Subtype.val '' W₂ ∈ 𝓝 z.2 :=
      (hE.isOpenMap_subtype_val W₂ hW₂_open).mem_nhds ⟨zU.2, hzW₂, rfl⟩
    filter_upwards [hlift_ev, continuous_fst.continuousAt.preimage_mem_nhds hV₁,
      continuous_snd.continuousAt.preimage_mem_nhds hV₂] with w hw hw₁ hw₂
    apply hW₀_sub
    apply hsub
    have hlw : lift w = (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩) := by simp [lift, hw]
    rw [hlw]
    rcases hw₁ with ⟨u₁, hu₁, heq₁⟩
    rcases hw₂ with ⟨u₂, hu₂, heq₂⟩
    have h1 : (⟨w.1, hw.1⟩ : U) = u₁ := Subtype.ext heq₁.symm
    have h2 : (⟨w.2, hw.2⟩ : U) = u₂ := Subtype.ext heq₂.symm
    rw [h1, h2]
    exact ⟨hu₁, hu₂⟩
  have hcomp : ContinuousAt (fun w : Vec4 × Vec4 => (timeSeparation T (lift w).1 (lift w).2).toReal) z :=
    ContinuousAt.comp (g := fun u : U × U => (timeSeparation T u.1 u.2).toReal)
      (by rw [hlift_z]; exact hcontU.continuousAt) hlift_cont
  have heq_ev : (fun w : Vec4 × Vec4 => (timeSeparation T (lift w).1 (lift w).2).toReal) =ᶠ[𝓝 z]
      (fun w : Vec4 × Vec4 => lorentzDistance4 g ϑ E w.1 w.2) := by
    filter_upwards [hlift_ev] with w hw
    have hlw : lift w = (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩) := by simp [lift, hw]
    rw [hlw]
    exact (lorentzDistance4_eq_core_timeSeparation hE hg_sm hg_lor hϑ_sm hϑ_tl
      ⟨w.1, hw.1⟩ ⟨w.2, hw.2⟩).symm
  exact (hcomp.congr heq_ev).continuousWithinAt

/-- **Attained Maximum and Smooth Unit-Speed Future-Timelike Maximizing Curve Between Compact Sets**:
Given nonempty compact subsets `K₁, K₂ ⊆ E`, `lorentzDistance4 g ϑ E` attains its maximum `L` on
`K₁ ×ˢ K₂` at some `(p_*, q_*) ∈ K₁ ×ˢ K₂`, and whenever `0 < L`, there exist `δ > 0` and a smooth
curve `γ : ℝ → Vec4` defined on `Ioo (-δ) (L + δ)` into `E` with `γ 0 = p_*`, `γ L = q_*`, constant
unit timelike speed `quadForm4 (g (γ τ)) (deriv γ τ) = -1` and `0 < dirDeriv4 ϑ (γ τ) (deriv γ τ)`
on `Ioo (-δ) (L + δ)`, `pieceProperTime4 g 0 L γ = L`, and global proper-time maximality over all
future causal chains in `E` between `K₁` and `K₂`. -/
theorem exists_max_pair_between_compact {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ x ∈ E, ∀ y ∈ E, IsCompact (causalDiamond4 g ϑ E x y))
    {K₁ K₂ : Set Vec4} (hK₁_cpt : IsCompact K₁) (hK₂_cpt : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (hK₁_sub : K₁ ⊆ E) (hK₂_sub : K₂ ⊆ E) :
    ∃ p₀ ∈ K₁, ∃ q₀ ∈ K₂,
      ∀ p ∈ K₁, ∀ q ∈ K₂,
        lorentzDistance4 g ϑ E p q ≤ lorentzDistance4 g ϑ E p₀ q₀ := by
  have hcont := (lorentzDistance4_continuousOn hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt).mono
    (Set.prod_mono hK₁_sub hK₂_sub)
  obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hmax⟩ :=
    (hK₁_cpt.prod hK₂_cpt).exists_isMaxOn (hK₁_ne.prod hK₂_ne) hcont
  refine ⟨p₀, hp₀, q₀, hq₀, fun p hp q hq => ?_⟩
  exact hmax (show (p, q) ∈ K₁ ×ˢ K₂ from ⟨hp, hq⟩)

theorem exists_unitSpeed_maximizer_of_pos {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ x ∈ E, ∀ y ∈ E, IsCompact (causalDiamond4 g ϑ E x y))
    {p₀ q₀ : Vec4} (hp₀ : p₀ ∈ E) (hq₀ : q₀ ∈ E)
    (hL_pos : 0 < lorentzDistance4 g ϑ E p₀ q₀) :
    let L := lorentzDistance4 g ϑ E p₀ q₀
    ∃ (δ : ℝ) (γ : ℝ → Vec4),
      0 < δ ∧
      γ 0 = p₀ ∧
      γ L = q₀ ∧
      MapsTo γ (Ioo (-δ) (L + δ)) E ∧
      ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ) (L + δ)) ∧
      (∀ τ ∈ Ioo (-δ) (L + δ),
        quadForm4 (g (γ τ)) (deriv γ τ) = -1 ∧
        0 < dirDeriv4 ϑ (γ τ) (deriv γ τ)) ∧
      pieceProperTime4 g 0 L γ = L := by
  let U := OpenSpacetime4 E hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T := coreTimeOrientation4 hE hg_sm hg_lor hϑ_sm hϑ_tl
  let pU : U := ⟨p₀, hp₀⟩
  let qU : U := ⟨q₀, hq₀⟩
  let L : ℝ := lorentzDistance4 g ϑ E p₀ q₀
  have hL_eq : L = (timeSeparation T pU qU).toReal :=
    lorentzDistance4_eq_core_timeSeparation hE hg_sm hg_lor hϑ_sm hϑ_tl pU qU
  have hstrong := coreTimeOrientation4_stronglyCausal hE hg_sm hg_lor hϑ_sm hϑ_tl
  have hcptU := coreCausalDiamond_isCompact_of_compact4 hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt
  have hneq : pU ≠ qU := by
    intro heq
    have h0 : L = 0 := by rw [hL_eq, heq, timeSeparation_self hstrong qU]; simp
    linarith [show 0 < L from hL_pos]
  have hcausal : T.Causal pU qU := by
    by_contra hnc
    have h0 : L = 0 := by rw [hL_eq, timeSeparation_of_not_causal hnc]; simp
    linarith [show 0 < L from hL_pos]
  obtain ⟨D, met, tor, c, hc, gc, hdist⟩ :=
    avez_seifert_timeSeparation hstrong hcausal hneq (hcptU pU qU)
  have hpt_nonneg : 0 ≤ c.properTime G :=
    intervalIntegral.integral_nonneg (le_of_lt c.ordered) fun _ _ => Real.sqrt_nonneg _
  have hpt_eq_L : c.properTime G = L := by
    rw [hL_eq, hdist, ENNReal.toReal_ofReal hpt_nonneg]
  have hpt_pos : 0 < c.properTime G := by linarith [show 0 < L from hL_pos]
  let v : ℝ := c.properTimeSpeed G c.start
  have hlen_aff : L = (c.finish - c.start) * v := by
    rw [← hpt_eq_L]
    exact c.affine_length met gc
  have hv_pos : 0 < v :=
    pos_of_mul_pos_right (hlen_aff ▸ hL_pos) (sub_nonneg.mpr c.ordered.le)
  have htl := c.timelike_of_affine_positive_length met gc hc hpt_pos
  obtain ⟨a₀, b₀, ha₀, hb₀, hgeo⟩ := gc
  let δ : ℝ := v * min (c.start - a₀) (b₀ - c.finish)
  have hδ_pos : 0 < δ :=
    mul_pos hv_pos (lt_min (sub_pos.mpr ha₀) (sub_pos.mpr hb₀))
  let φ : ℝ → ℝ := fun τ => v⁻¹ * τ + c.start
  have hφ_maps : MapsTo φ (Ioo (-δ) (L + δ)) (Ioo a₀ b₀) := by
    intro τ ⟨hτ₁, hτ₂⟩
    have hmin₁ : δ ≤ v * (c.start - a₀) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hv_pos)
    have hmin₂ : δ ≤ v * (b₀ - c.finish) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hv_pos)
    constructor
    · have h1 : -(c.start - a₀) < v⁻¹ * τ := by
        have := mul_lt_mul_of_pos_left (lt_of_le_of_lt (neg_le_neg hmin₁) hτ₁) (inv_pos.mpr hv_pos)
        have hl : v⁻¹ * -(v * (c.start - a₀)) = -(c.start - a₀) := by
          field_simp [ne_of_gt hv_pos]
        rwa [hl] at this
      dsimp [φ]; linarith
    · have h2 : v⁻¹ * τ < c.finish - c.start + (b₀ - c.finish) := by
        have hsum : L + δ ≤ v * ((c.finish - c.start) + (b₀ - c.finish)) := by
          nlinarith [hlen_aff, hmin₂]
        have := mul_lt_mul_of_pos_left (lt_of_lt_of_le hτ₂ hsum) (inv_pos.mpr hv_pos)
        have hr : v⁻¹ * (v * ((c.finish - c.start) + (b₀ - c.finish))) =
            c.finish - c.start + (b₀ - c.finish) := by
          field_simp [ne_of_gt hv_pos]
        rwa [hr] at this
      dsimp [φ]; linarith
  let c_raw : ℝ → Vec4 := fun s => (c.curve s).1
  let γ : ℝ → Vec4 := c_raw ∘ φ
  have hφ_0 : φ 0 = c.start := by simp [φ]
  have hφ_L : φ L = c.finish := by
    dsimp [φ]
    rw [hlen_aff]
    field_simp [ne_of_gt hv_pos]
    ring
  have hc_raw_sm : ∀ s ∈ Ioo a₀ b₀, ContDiffAt ℝ (⊤ : ℕ∞) c_raw s := by
    intro s hs
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ c.curve s :=
      hgeo.1.contMDiffAt (isOpen_Ioo.mem_nhds hs)
    exact contMDiffAt_iff_contDiffAt.mp ((openSpacetime4_sub_val_smooth U (c.curve s)).comp s hcm)
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ) (L + δ)) := by
    intro τ hτ
    exact ((hc_raw_sm (φ τ) (hφ_maps hτ)).comp τ (hφ_sm.contDiffAt)).contDiffWithinAt
  have hγ_deriv : ∀ τ ∈ Ioo (-δ) (L + δ),
      deriv γ τ = v⁻¹ • (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve (φ τ) : Vec4) := by
    intro τ hτ
    have hs : φ τ ∈ Ioo a₀ b₀ := hφ_maps hτ
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ c.curve (φ τ) :=
      hgeo.1.contMDiffAt (isOpen_Ioo.mem_nhds hs)
    have hvel := openSpacetime4_curveVelocity_eq_deriv U hcm
    have hd_φ : HasDerivAt φ v⁻¹ τ := by
      have h1 : HasDerivAt (fun u : ℝ => v⁻¹ * u) (v⁻¹ * 1) τ :=
        (hasDerivAt_id τ).const_mul v⁻¹
      rw [mul_one] at h1
      exact h1.add_const c.start
    have hd_c : DifferentiableAt ℝ c_raw (φ τ) :=
      ((hc_raw_sm (φ τ) hs).of_le (by simp)).differentiableAt one_ne_zero
    have hcomp := (hd_c.hasDerivAt.scomp τ hd_φ).deriv
    change deriv (c_raw ∘ φ) τ = _
    rw [hcomp, hvel]
  -- Constant energy `-v^2` along the entire geodesic open interval `Ioo a₀ b₀`
  have hstart_in : c.start ∈ Ioo a₀ b₀ := ⟨ha₀, c.ordered.trans hb₀⟩
  have hstart_neg :
      G.form (c.curve c.start) (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start) = -(v ^ 2) := by
    have hneg := (htl.2 c.start ⟨le_rfl, le_of_lt c.ordered⟩).1
    have hv_sq : v ^ 2 = -G.form (c.curve c.start)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start) := by
      dsimp [v, SmoothCurvePiece.properTimeSpeed]
      exact Real.sq_sqrt (le_of_lt (neg_pos.mpr hneg))
    linarith
  have henergy_const : ∀ s ∈ Ioo a₀ b₀,
      G.form (c.curve s) (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve s) = -(v ^ 2) := by
    intro s hs
    have hrate := fun u hu => hgeo.energy_deriv_zero (G := G) met isOpen_Ioo (t := u) hu
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hrate u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hrate u hu).deriv) hs hstart_in
    exact heq.trans hstart_neg
  have hquad_neg_one : ∀ τ ∈ Ioo (-δ) (L + δ),
      quadForm4 (g (γ τ)) (deriv γ τ) = -1 := by
    intro τ hτ
    have hs : φ τ ∈ Ioo a₀ b₀ := hφ_maps hτ
    rw [hγ_deriv τ hτ]
    let w : Vec4 := (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve (φ τ) : Vec4)
    have hgw : quadForm4 (g (γ τ)) w = -(v ^ 2) := by
      have h1 := henergy_const (φ τ) hs
      dsimp only [G, coreLorentzianMetric4] at h1
      change matrixBilinCLM4 (g (c.curve (φ τ)).1) w w = -(v ^ 2) at h1
      rw [matrixBilinCLM4_apply] at h1
      exact h1
    have hscale : quadForm4 (g (γ τ)) (v⁻¹ • w) = (v⁻¹) ^ 2 * quadForm4 (g (γ τ)) w := by
      unfold quadForm4 bilinForm4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change g (γ τ) μ ν * (v⁻¹ * w μ) * (v⁻¹ * w ν) = (v⁻¹) ^ 2 * (g (γ τ) μ ν * w μ * w ν)
      ring
    rw [hscale, hgw]
    field_simp [ne_of_gt hv_pos]
  -- Connectedness of `Ioo (-δ) (L + δ)` forces `0 < dirDeriv4 ϑ (γ τ) (deriv γ τ)` everywhere
  have hdir_ne_zero : ∀ τ ∈ Ioo (-δ) (L + δ), dirDeriv4 ϑ (γ τ) (deriv γ τ) ≠ 0 := by
    intro τ hτ hzero
    have hq := hquad_neg_one τ hτ
    have hv_ne : deriv γ τ ≠ 0 := by
      intro h0; rw [h0] at hq; unfold quadForm4 bilinForm4 at hq; simp at hq
    let xU : U := c.curve (φ τ)
    have hpair : G.form xU (T.field xU) (deriv γ τ) = 0 := by
      dsimp only [G, T, coreLorentzianMetric4, coreTimeOrientation4]
      change matrixBilinCLM4 (g (γ τ)) (-lorentzGrad4 g ϑ (γ τ)) (deriv γ τ) = 0
      rw [matrixBilinCLM4_apply, bilinForm4_neg_left,
        bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor (γ τ) xU.2), hzero, neg_zero]
    have hpos := ObserverFrame.positive_perpendicular G (T.timelike xU) hv_ne hpair
    dsimp only [G, coreLorentzianMetric4] at hpos
    change 0 < matrixBilinCLM4 (g (γ τ)) (deriv γ τ) (deriv γ τ) at hpos
    rw [matrixBilinCLM4_apply] at hpos
    change 0 < quadForm4 (g (γ τ)) (deriv γ τ) at hpos
    linarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) (L + δ) := ⟨by linarith, by linarith [show 0 < L from hL_pos]⟩
  have hdir_0_pos : 0 < dirDeriv4 ϑ (γ 0) (deriv γ 0) := by
    rw [hγ_deriv 0 h0_mem, hφ_0]
    have hfc_start := hc c.start ⟨le_rfl, le_of_lt c.ordered⟩
    have h1 := ((futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor hϑ_sm hϑ_tl
      (c.curve c.start) (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start)).mp hfc_start).2
    have hlin : dirDeriv4 ϑ (γ 0)
        (v⁻¹ • (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start : Vec4)) =
        v⁻¹ * dirDeriv4 ϑ (c.curve c.start).1
          (curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start : Vec4) := by
      change dirDeriv4 ϑ (c.curve (φ 0)).1 _ = _
      rw [hφ_0]
      unfold dirDeriv4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      let w₀ : Vec4 := curveVelocity (I := 𝓘(ℝ, Vec4)) c.curve c.start
      change (v⁻¹ * w₀ μ) * pderiv4 μ ϑ (c.curve c.start).1 =
        v⁻¹ * (w₀ μ * pderiv4 μ ϑ (c.curve c.start).1)
      ring
    rw [hlin]
    exact mul_pos (inv_pos.mpr hv_pos) h1
  have hdir_cont : ContinuousOn (fun τ => dirDeriv4 ϑ (γ τ) (deriv γ τ)) (Ioo (-δ) (L + δ)) := by
    unfold dirDeriv4
    refine continuousOn_finsetSum univ fun μ _ => ?_
    have hd_cont : ContinuousOn (deriv γ) (Ioo (-δ) (L + δ)) := by
      have h1 : ContDiffOn ℝ 1 γ (Ioo (-δ) (L + δ)) := hγ_sm.of_le (by simp)
      have h2 := h1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
      exact h2
    have hcoord_cont : ContinuousOn (fun τ => deriv γ τ μ) (Ioo (-δ) (L + δ)) :=
      (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.comp_continuousOn hd_cont
    have hp_cont : ContinuousOn (pderiv4 μ ϑ) E := by
      have hf_cont : ContinuousOn (fderiv ℝ ϑ) E :=
        (hϑ_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn_fderiv_of_isOpen hE le_rfl
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).continuous.comp_continuousOn hf_cont
    have hγ_maps_E : MapsTo γ (Ioo (-δ) (L + δ)) E := fun τ _ => (c.curve (φ τ)).2
    exact hcoord_cont.mul (hp_cont.comp hγ_sm.continuousOn hγ_maps_E)
  have hdir_pos : ∀ τ ∈ Ioo (-δ) (L + δ), 0 < dirDeriv4 ϑ (γ τ) (deriv γ τ) := by
    intro τ hτ
    by_contra hle
    push Not at hle
    have hlt : dirDeriv4 ϑ (γ τ) (deriv γ τ) < 0 := lt_of_le_of_ne hle (hdir_ne_zero τ hτ)
    have himg : (0 : ℝ) ∈ (fun u => dirDeriv4 ϑ (γ u) (deriv γ u)) '' Ioo (-δ) (L + δ) :=
      isPreconnected_Ioo.intermediate_value hτ h0_mem hdir_cont ⟨le_of_lt hlt, le_of_lt hdir_0_pos⟩
    rcases himg with ⟨u, hu, hu0⟩
    exact hdir_ne_zero u hu hu0
  refine ⟨δ, γ, hδ_pos, ?_, ?_, fun τ _ => (c.curve (φ τ)).2, hγ_sm,
    fun τ hτ => ⟨hquad_neg_one τ hτ, hdir_pos τ hτ⟩, ?_⟩
  · change (c.curve (φ 0)).1 = p₀
    rw [hφ_0, c.start_eq]
  · change (c.curve (φ L)).1 = q₀
    rw [hφ_L, c.finish_eq]
  · unfold pieceProperTime4
    have hcongr : (∫ τ in (0 : ℝ)..L, Real.sqrt (-quadForm4 (g (γ τ)) (deriv γ τ))) =
        ∫ _ in (0 : ℝ)..L, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
      dsimp only
      have hτ_open : τ ∈ Ioo (-δ) (L + δ) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [hquad_neg_one τ hτ_open]
      simp
    rw [hcongr]
    simp [L]

end TruthMines.Results.StationaryProperTimeMass
