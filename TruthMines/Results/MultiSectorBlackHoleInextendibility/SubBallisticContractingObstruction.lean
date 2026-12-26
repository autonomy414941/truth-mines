module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.SubBallisticContracting
public import TruthMines.Results.MultiSectorBlackHoleInextendibility.PositiveAreaCornerObstruction
import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.UnderGraphComponentBoundary
import TruthMines.Results.AsymptoticallyKasnerInextendibility.SliceLengthObstruction
import TruthMines.StrongCosmicCensorship.BoundaryChart
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Inextendibility of Sub-Ballistic Contracting / Particle-Horizon Singularities

Completes Part 1 (Primary Headline Result) of `Claim.multisector_black_hole_w1s_inextendibility`:
1. `volume_subBallisticContractingExitSet4_eq_zero`: For every `(1 : ℝ≥0∞) ≤ s` (already at `s = 1`),
   every 4D smooth time-oriented spacetime `(M, g, T)`, every sub-ballistic contracting collar
   `C : SubBallisticContractingCollar4 g T`, every proper `C⁰ ∩ W^{1,s}_loc` extension
   `(M_ext, g_ext, ι)`, and every adapted Lipschitz under-graph future boundary chart `B`,
   `volume (subBallisticContractingExitSet4 B C) = 0`.
2. `futureBoundary4_eq_empty_of_globalSubBallisticContracting` and
   `pastBoundary4_eq_empty_of_globalSubBallisticContracting`: Globally hyperbolic `(0, T₀) × ℝ³`
   spacetimes satisfying `IsGlobalSubBallisticContractingSpacetime4 C` have empty future boundary
   (`futureBoundary4 g T g_ext ι = ∅`) under Big Crunch orientation `g(T, -∂_τ) < 0` and empty past
   boundary (`pastBoundary4 g T_past g_ext ι = ∅`) under Big Bang orientation `g(T_past, ∂_τ) < 0`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Coordinate Metric Matrix, Determinant, and Partial-Derivative Bridges -/

section ContractingChartMatrix

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}

/-- Coordinate metric matrix `diag(-N(τ, x)², h_sp(τ, x))` on `C.chart.target`. -/
def G_contract (C : SubBallisticContractingCollar4 g T) (z : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β =>
    Fin.cases
      (Fin.cases (-(C.N_lapse (z 0) (spatialProj4 z)) ^ 2) (fun _ => 0) β)
      (fun i => Fin.cases 0 (fun j => C.h_sp (z 0) (spatialProj4 z) i j) β)
      α

@[simp] lemma G_contract_zero_zero (C : SubBallisticContractingCollar4 g T) (z : Vec4) :
    G_contract C z 0 0 = -(C.N_lapse (z 0) (spatialProj4 z)) ^ 2 := rfl

@[simp] lemma G_contract_zero_succ (C : SubBallisticContractingCollar4 g T) (z : Vec4) (i : Fin 3) :
    G_contract C z 0 i.succ = 0 := rfl

@[simp] lemma G_contract_succ_zero (C : SubBallisticContractingCollar4 g T) (z : Vec4) (i : Fin 3) :
    G_contract C z i.succ 0 = 0 := rfl

@[simp] lemma G_contract_succ_succ (C : SubBallisticContractingCollar4 g T) (z : Vec4)
    (i j : Fin 3) :
    G_contract C z i.succ j.succ = C.h_sp (z 0) (spatialProj4 z) i j := rfl

lemma chartGram_contractChart4 (C : SubBallisticContractingCollar4 g T)
    {z : Vec4} (hz : z ∈ C.chart.target) :
    G_contract C z = chartGram g.toPseudoRiemannianMetric C.chart z := by
  ext α β
  rw [chartGram_eq_field_gram4 g C.chart_mem hz]
  obtain ⟨h00, h0i, hij⟩ := C.hmetric z hz
  refine Fin.cases ?_ (fun i => ?_) α <;> refine Fin.cases ?_ (fun j => ?_) β
  · exact h00.symm
  · exact (h0i j).symm
  · rw [G_contract_succ_zero, g.symmetric]; exact (h0i i).symm
  · exact (hij i j).symm

lemma contDiffOn_G_contract_c1 (C : SubBallisticContractingCollar4 g T) (α β : Fin 4) :
    ContDiffOn ℝ 1 (fun z => G_contract C z α β) C.chart.target := by
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  refine Fin.cases ?_ (fun i => ?_) α <;> refine Fin.cases ?_ (fun j => ?_) β
  · exact ((C.hN_smooth.of_le hle1).pow 2).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (C.hh_smooth i j).of_le hle1

lemma G_contract_det_eq (C : SubBallisticContractingCollar4 g T) (z : Vec4) :
    (G_contract C z).det =
      -(C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * (C.h_sp (z 0) (spatialProj4 z)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    G_contract_zero_zero, G_contract_zero_succ, pow_zero, one_mul]
  have hsub : (G_contract C z).submatrix Fin.succ (Fin.succAbove 0) =
      C.h_sp (z 0) (spatialProj4 z) := by
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_zero]
  rw [hsub]
  ring

lemma h_sp_det_pos_of_coercive
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hsym : ∀ i j : Fin 3, H i j = H j i)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ ξ : Vec3, c * ‖ξ‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, H i j * ξ i * ξ j) :
    0 < H.det := by
  have hpd : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; simp [hsym j i]
    · intro x hx
      let ξ : Vec3 := WithLp.toLp 2 x
      have hξ_ne : ξ ≠ 0 := by
        intro h0
        apply hx
        ext i; exact congrArg (fun v : Vec3 => v i) h0
      have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
      have hpos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, H i j * ξ i * ξ j :=
        lt_of_lt_of_le (by positivity) (hcoerc ξ)
      have heq : dotProduct (star x) (H.mulVec x) =
          ∑ i : Fin 3, ∑ j : Fin 3, H i j * ξ i * ξ j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change x i * (H i j * x j) = H i j * x i * x j
        ring
      rwa [heq]
  exact hpd.det_pos

lemma pderiv4_succ_eq_fderiv_spatialProj4
    {F : ℝ → Vec3 → ℝ} {z : Vec4}
    (hF : DifferentiableAt ℝ (fun w : Vec4 => F (w 0) (spatialProj4 w)) z) (k : Fin 3) :
    pderiv4 k.succ (fun w : Vec4 => F (w 0) (spatialProj4 w)) z =
      fderiv ℝ (fun y : Vec3 => F (z 0) y) (spatialProj4 z)
        (EuclideanSpace.single k (1 : ℝ)) := by
  let x := spatialProj4 z
  let ek : Vec3 := EuclideanSpace.single k (1 : ℝ)
  let gk : ℝ → Vec3 := fun s => x + s • ek
  let hk : ℝ → Vec4 := fun s => z + s • basisVec4 k.succ
  let F_vec4 : Vec4 → ℝ := fun w => F (w 0) (spatialProj4 w)
  let F_sp : Vec3 → ℝ := fun y => F (z 0) y
  have h_eq : (F_sp ∘ gk) = (F_vec4 ∘ hk) := by
    ext s
    dsimp [F_sp, F_vec4]
    have h0 : (hk s) 0 = z 0 := by fin_cases k <;> simp [hk, basisVec4_apply]
    have hsp : spatialProj4 (hk s) = gk s := by
      ext i; fin_cases k <;> fin_cases i <;>
        simp [hk, gk, x, ek, spatialProj4, basisVec4_apply]
    rw [h0, hsp]
  have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => joinTimeSpatial4 (z 0) y) := by
    have heq : (fun y : Vec3 => joinTimeSpatial4 (z 0) y) = fun y =>
        (z 0) • basisVec4 0 + (y 0) • basisVec4 1 +
          (y 1) • basisVec4 2 + (y 2) • basisVec4 3 := by
      ext y μ
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp [joinTimeSpatial4, basisVec4_apply]
      · fin_cases i <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
    rw [heq]
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact (((contDiff_const.add (h0.smul contDiff_const)).add
      (h1.smul contDiff_const)).add (h2.smul contDiff_const))
  have hFsp_d : DifferentiableAt ℝ F_sp x := by
    have hf_eq : F_sp = F_vec4 ∘ (fun y : Vec3 => joinTimeSpatial4 (z 0) y) := by
      ext y
      have h0 : (joinTimeSpatial4 (z 0) y) 0 = z 0 := rfl
      have hsp : spatialProj4 (joinTimeSpatial4 (z 0) y) = y := by ext i; fin_cases i <;> rfl
      change F (z 0) y = F ((joinTimeSpatial4 (z 0) y) 0) (spatialProj4 (joinTimeSpatial4 (z 0) y))
      rw [h0, hsp]
    have hmz : joinTimeSpatial4 (z 0) x = z := joinTimeSpatial4_eta_local z
    rw [hf_eq]
    exact DifferentiableAt.comp (g := F_vec4) x (by rw [hmz]; exact hF)
      (hm_cd.differentiable (by simp) x)
  have hgk_hd : HasDerivAt gk ek 0 := by
    simpa [gk] using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add x
  have hhk_hd : HasDerivAt hk (basisVec4 k.succ) 0 := by
    simpa [hk] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 k.succ)).const_add z
  have hgk0 : gk 0 = x := by simp [gk]
  have hhk0 : hk 0 = z := by simp [hk]
  have hd1 : HasDerivAt (F_sp ∘ gk) (fderiv ℝ F_sp x ek) 0 :=
    (by rw [hgk0]; exact hFsp_d.hasFDerivAt : HasFDerivAt F_sp (fderiv ℝ F_sp x) (gk 0)).comp_hasDerivAt 0 hgk_hd
  have hd2 : HasDerivAt (F_vec4 ∘ hk) (pderiv4 k.succ F_vec4 z) 0 :=
    (by rw [hhk0]; exact hF.hasFDerivAt : HasFDerivAt F_vec4 (fderiv ℝ F_vec4 z) (hk 0)).comp_hasDerivAt 0 hhk_hd
  rw [h_eq] at hd1
  exact hd2.unique hd1

end ContractingChartMatrix

/-! ### 2. Spatial Coordinate Killing-Like Momenta and Pointwise Grönwall Bound -/

section ContractingKoszulSpatialMomenta

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}

/-- Constant spatial coordinate vector field `∂_{x^k}` (`k : Fin 3`) on `Vec4`. -/
def W_sp_contract (k : Fin 3) : Vec4 → Fin 4 → ℝ :=
  fun _ μ => if μ = k.succ then 1 else 0

lemma contDiffOn_W_sp_contract_c1 (C : SubBallisticContractingCollar4 g T)
    (k : Fin 3) (γ : Fin 4) :
    ContDiffOn ℝ 1 (fun z => W_sp_contract k z γ) C.chart.target :=
  contDiffOn_const

lemma contract_quad_eq (C : SubBallisticContractingCollar4 g T)
    (v : Fin 4 → ℝ) (z : Vec4) :
    (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * G_contract C z α β) =
      -(C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * (v 0) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          C.h_sp (z 0) (spatialProj4 z) i j * v i.succ * v j.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [G_contract_zero_zero, G_contract_zero_succ, mul_zero, Finset.sum_const_zero,
    add_zero]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [G_contract_succ_zero, G_contract_succ_succ, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma contract_koszul_identities (C : SubBallisticContractingCollar4 g T)
    (v : Fin 4 → ℝ) (k : Fin 3) {z : Vec4} (hz : z ∈ C.chart.target) :
    let τ := z 0
    let x := spatialProj4 z
    let ek : Vec3 := EuclideanSpace.single k (1 : ℝ)
    (∑ α : Fin 4, ∑ γ' : Fin 4,
      G_contract C z α γ' * W_sp_contract k z α * W_sp_contract k z γ' =
        C.h_sp τ x k k) ∧
    (∑ α : Fin 4, ∑ γ' : Fin 4,
      v α * G_contract C z α γ' * W_sp_contract k z γ' =
        ∑ i : Fin 3, v i.succ * C.h_sp τ x i k) ∧
    (2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
          v α * G_contract C z α γ' * v β *
            pderiv4 β (fun z' => W_sp_contract k z' γ') z) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * v β * W_sp_contract k z γ' *
          pderiv4 γ' (fun z' => G_contract C z' α β) z) =
      -2 * C.N_lapse τ x *
          (fderiv ℝ (fun y => C.N_lapse τ y) x ek) * (v 0) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun y => C.h_sp τ y i j) x ek) * v i.succ * v j.succ) := by
  intro τ x ek
  have hW_pd : ∀ β γ' : Fin 4, pderiv4 β (fun z' => W_sp_contract k z' γ') z = 0 := by
    intro β γ'; unfold pderiv4 W_sp_contract; simp
  have hW_zero : W_sp_contract k z 0 = 0 := by
    simp [W_sp_contract, (Fin.succ_ne_zero k).symm]
  have hW_succ : ∀ j : Fin 3, W_sp_contract k z j.succ = if j = k then 1 else 0 := by
    intro j; dsimp [W_sp_contract]; simp [Fin.succ_inj]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [hW_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    calc (∑ i : Fin 3, ∑ γ' : Fin 4,
            G_contract C z i.succ γ' * W_sp_contract k z i.succ * W_sp_contract k z γ')
        = ∑ i : Fin 3, (if i = k then C.h_sp τ x i k else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [hW_zero, hW_succ, G_contract_succ_succ, mul_zero, zero_add,
            mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          split_ifs <;> ring
      _ = C.h_sp τ x k k := by simp
  · rw [Fin.sum_univ_succ]
    have h0 : (∑ γ' : Fin 4, v 0 * G_contract C z 0 γ' * W_sp_contract k z γ') = 0 := by
      rw [Fin.sum_univ_succ]
      simp [hW_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [hW_zero, hW_succ, τ, x]
  · have h1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * G_contract C z α γ' * v β *
          pderiv4 β (fun z' => W_sp_contract k z' γ') z) = 0 := by
      simp [hW_pd]
    have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ' : Fin 4,
        v α * v β * W_sp_contract k z γ' *
          pderiv4 γ' (fun z' => G_contract C z' α β) z) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          v α * v β * pderiv4 k.succ (fun z' => G_contract C z' α β) z := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [Fin.sum_univ_succ]
      simp [hW_zero, hW_succ]
    rw [h1, mul_zero, zero_add, h2]
    have hN_d : DifferentiableAt ℝ (fun w : Vec4 => C.N_lapse (w 0) (spatialProj4 w)) z :=
      (C.hN_smooth.contDiffAt (C.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hh_d : ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun w : Vec4 => C.h_sp (w 0) (spatialProj4 w) i j) z :=
      fun i j =>
        ((C.hh_smooth i j).contDiffAt (C.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
    have h00_pd : pderiv4 k.succ (fun z' => G_contract C z' 0 0) z =
        -2 * C.N_lapse τ x * (fderiv ℝ (fun y => C.N_lapse τ y) x ek) := by
      have hfd : HasFDerivAt (fun z' : Vec4 => -(C.N_lapse (z' 0) (spatialProj4 z')) ^ 2)
          ((-2 * C.N_lapse τ x) •
            fderiv ℝ (fun w : Vec4 => C.N_lapse (w 0) (spatialProj4 w)) z) z := by
        have hsq := (hN_d.hasFDerivAt.pow 2).neg
        refine hsq.congr_fderiv ?_
        ext u; simp only [neg_apply, smul_apply, smul_eq_mul, τ, x]; ring
      change fderiv ℝ (fun z' : Vec4 => -(C.N_lapse (z' 0) (spatialProj4 z')) ^ 2) z
        (basisVec4 k.succ) = _
      rw [hfd.fderiv]
      simp only [smul_apply, smul_eq_mul]
      rw [← pderiv4_succ_eq_fderiv_spatialProj4 hN_d k]; rfl
    have h0i_pd : ∀ i : Fin 3, pderiv4 k.succ (fun z' => G_contract C z' 0 i.succ) z = 0 := by
      intro i; unfold pderiv4; simp
    have hi0_pd : ∀ i : Fin 3, pderiv4 k.succ (fun z' => G_contract C z' i.succ 0) z = 0 := by
      intro i; unfold pderiv4; simp
    have hij_pd : ∀ i j : Fin 3,
        pderiv4 k.succ (fun z' => G_contract C z' i.succ j.succ) z =
          fderiv ℝ (fun y => C.h_sp τ y i j) x ek :=
      fun i j => pderiv4_succ_eq_fderiv_spatialProj4
        (F := fun t y => C.h_sp t y i j) (hh_d i j) k
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [h00_pd, h0i_pd, mul_zero, Finset.sum_const_zero, add_zero]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp only [hi0_pd, hij_pd, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => by ring

/-- Smooth spatial observer momentum sum `1 + ∑_{k=0}^2 √(J_k(w)² + 1)`. -/
def contractMomentumSum4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T) (w : Vec4) : ℝ :=
  let Φ := chartOverlapPhi4 hc0 B C.chart
  let J : Fin 3 → ℝ := fun k =>
    ∑ α : Fin 4, ∑ γ' : Fin 4,
      pderiv4 0 (fun r => Φ r α) w * G_contract C (Φ w) α γ' * W_sp_contract k (Φ w) γ'
  1 + ∑ k : Fin 3, Real.sqrt ((J k) ^ 2 + 1)

/-- Explicit positive Grönwall rate constant for `SubBallisticContractingCollar4`. -/
def contractRateConst4 (A_max c_N C_N c_h C_h c_g00 C_g00 c_obs : ℝ) : ℝ :=
  let K_τ := Real.sqrt (C_g00 * A_max ^ 2 + c_h⁻¹) / c_N
  let K_obs := 2 * Real.sqrt (c_obs⁻¹ * (C_h + 2 * c_g00⁻¹ * 1))
  let C_src := 2 * C_N * K_τ + C_N / Real.sqrt c_h
  (3 / 2) * C_src + (9 / 2) * K_obs + 1

lemma contractRateConst4_pos {A_max c_N C_N c_h C_h c_g00 C_g00 c_obs : ℝ}
    (_hA : 0 < A_max) (_hcN : 0 < c_N) (_hCN : 0 < C_N) (_hch : 0 < c_h)
    (_hCh : 0 < C_h) (_hcg00 : 0 < c_g00) (_hCg00 : 0 < C_g00) (_hcobs : 0 < c_obs) :
    0 < contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs := by
  unfold contractRateConst4
  positivity

/-- Pointwise spatial-momentum Grönwall and velocity bound at any point `w` in the overlap between
`underGraphOpen4 B` and `C.chart` lying in `(0, T_loc) × B(x_star, r_loc)`. -/
lemma contract_momentum_sum_pderiv4_le
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T)
    {A_max c_N C_N c_h C_h c_g00 C_g00 c_obs : ℝ} {M_sp : ℝ → ℝ}
    (hA_max : 0 < A_max) (hc_N : 0 < c_N) (hc_N_le : c_N ≤ C_N)
    (hc_h : 0 < c_h) (hc_h_le : c_h ≤ C_h)
    (hc_g00 : 0 < c_g00) (hc_g00_le : c_g00 ≤ C_g00) (hc_obs : 0 < c_obs)
    {w : Vec4} (hw : w ∈ chartOverlapUnderGraphOpen4 hc0 B C.chart)
    (hcoerc : c_g00 ≤ -cMetricInChart4 g_ext B.c w 0 0 ∧
      -cMetricInChart4 g_ext B.c w 0 0 ≤ C_g00 ∧
      ∀ u : Fin 4 → ℝ,
        c_obs * (∑ a : Fin 4, (u a) ^ 2) ≤
          (∑ a : Fin 4, ∑ b : Fin 4, cMetricInChart4 g_ext B.c w a b * u a * u b) +
            2 * (-cMetricInChart4 g_ext B.c w 0 0)⁻¹ *
              (∑ b : Fin 4, cMetricInChart4 g_ext B.c w 0 b * u b) ^ 2)
    (ha_pos_pt : 0 < C.a_min ((chartOverlapPhi4 hc0 B C.chart w) 0))
    (ha_ub_pt : C.a_min ((chartOverlapPhi4 hc0 B C.chart w) 0) ≤ A_max)
    (hM_nn_pt : 0 ≤ M_sp ((chartOverlapPhi4 hc0 B C.chart w) 0))
    (hloc_pt :
      let z := chartOverlapPhi4 hc0 B C.chart w
      let τ := z 0
      let x := spatialProj4 z
      c_N ≤ C.N_lapse τ x ∧ C.N_lapse τ x ≤ C_N ∧
      (∀ ξ : Vec3, c_h * (C.a_min τ) ^ 2 * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, C.h_sp τ x i j * ξ i * ξ j) ∧
      (∀ i : Fin 3, C.h_sp τ x i i ≤ C_h) ∧
      (∀ k : Fin 3,
        |fderiv ℝ (fun y => C.N_lapse τ y) x (EuclideanSpace.single k (1 : ℝ))| ≤ M_sp τ) ∧
      (∀ k : Fin 3, ∀ ξ : Vec3,
        |∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun y => C.h_sp τ y i j) x (EuclideanSpace.single k (1 : ℝ)) * ξ i * ξ j| ≤
          M_sp τ * (∑ i : Fin 3, ∑ j : Fin 3, C.h_sp τ x i j * ξ i * ξ j))) :
    let Φ := chartOverlapPhi4 hc0 B C.chart
    let z := Φ w
    let τ' := pderiv4 0 (fun r => Φ r 0) w
    let S_sp := contractMomentumSum4 hc0 B C
    let K_τ := Real.sqrt (C_g00 * A_max ^ 2 + c_h⁻¹) / c_N
    τ' ≠ 0 ∧
    DifferentiableAt ℝ S_sp w ∧
    (τ' < 0 →
      1 ≤ S_sp w ∧
      C.a_min (z 0) * (-τ') ≤ K_τ * S_sp w ∧
      pderiv4 0 S_sp w ≤
        contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs *
          (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') + extMetricDerivSum4 g_ext B.c w) *
          S_sp w) := by
  intro Φ z τ' S_sp K_τ
  obtain ⟨_, _, hV_sub, _, _, _, _, hpull⟩ := chartOverlapPhi4_properties hc0 B C.chart_mem
  have hz_t : z ∈ C.chart.target := hV_sub ⟨w, hw, rfl⟩
  have hC_N_pos : 0 < C_N := lt_of_lt_of_le hc_N hc_N_le
  have hC_h_pos : 0 < C_h := lt_of_lt_of_le hc_h hc_h_le
  have _ : 0 < C_g00 := lt_of_lt_of_le hc_g00 hc_g00_le
  have _ : 0 < A_max := hA_max
  rcases hloc_pt with ⟨hN_lb, hN_ub, hh_coerc, hh_diag_ub, hN_sp, hh_sp⟩
  let vel : Fin 4 → ℝ := fun α => pderiv4 0 (fun r => Φ r α) w
  let x'_vec : Vec3 := WithLp.toLp 2 (fun i : Fin 3 => vel i.succ)
  let Q_sp : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, C.h_sp (z 0) (spatialProj4 z) i j * vel i.succ * vel j.succ
  -- 1. Velocity identity `g_{00} = -N² (τ')² + Q_sp` and `τ' ≠ 0`
  have hpull00 : cMetricInChart4 g_ext B.c w 0 0 =
      -(C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * τ' ^ 2 + Q_sp := by
    rw [hpull w hw 0 0]
    have hcongr : (∑ α : Fin 4, ∑ β : Fin 4,
        vel α * chartGram g.toPseudoRiemannianMetric C.chart z α β * vel β) =
        ∑ α : Fin 4, ∑ β : Fin 4, vel α * vel β * G_contract C z α β := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [← chartGram_contractChart4 C hz_t]; ring
    change (∑ α : Fin 4, ∑ β : Fin 4,
      vel α * chartGram g.toPseudoRiemannianMetric C.chart z α β * vel β) = _
    rw [hcongr, contract_quad_eq C vel z]
  have hQ_lb : c_h * (C.a_min (z 0)) ^ 2 * ‖x'_vec‖ ^ 2 ≤ Q_sp := hh_coerc x'_vec
  have hQ_nn : 0 ≤ Q_sp := le_trans (by positivity) hQ_lb
  have hNτ_sq_eq : (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * τ' ^ 2 =
      -cMetricInChart4 g_ext B.c w 0 0 + Q_sp := by linarith only [hpull00]
  have hτ'_ne : τ' ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hNτ_sq_eq
    have hg00 := hcoerc.1
    linarith only [hNτ_sq_eq, hg00, hc_g00, hQ_nn]
  -- 2. Apply `koszul_vertical_ray_momentum_bound4` to `W_sp_contract k` (`k : Fin 3`)
  let J_fn : Fin 3 → Vec4 → ℝ := fun k q =>
    ∑ α : Fin 4, ∑ γ' : Fin 4,
      pderiv4 0 (fun r => Φ r α) q * G_contract C (Φ q) α γ' * W_sp_contract k (Φ q) γ'
  have hkos : ∀ k : Fin 3, _ := fun k =>
    koszul_vertical_ray_momentum_bound4 hc0 B C.chart_mem
      (fun z' hz' => chartGram_contractChart4 C hz')
      (contDiffOn_G_contract_c1 C) (contDiffOn_W_sp_contract_c1 C k) hw
  have hJ_d : ∀ k : Fin 3, DifferentiableAt ℝ (J_fn k) w := fun k => (hkos k).2.2.1
  have hterm_fd : ∀ k : Fin 3,
      HasFDerivAt (fun q => Real.sqrt ((J_fn k q) ^ 2 + 1))
        ((J_fn k w / Real.sqrt ((J_fn k w) ^ 2 + 1)) • fderiv ℝ (J_fn k) w) w := by
    intro k
    have h1 : HasFDerivAt (fun q => (J_fn k q) ^ 2 + 1)
        ((2 * J_fn k w) • fderiv ℝ (J_fn k) w) w := by
      have hp := ((hJ_d k).hasFDerivAt.pow 2).add_const (1 : ℝ)
      refine hp.congr_fderiv ?_
      ext u; simp
    have hpos : (J_fn k w) ^ 2 + 1 ≠ 0 := by positivity
    have hsq := h1.sqrt hpos
    refine hsq.congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul]
    field_simp
  have hS_fd : HasFDerivAt S_sp
      (∑ k : Fin 3, (J_fn k w / Real.sqrt ((J_fn k w) ^ 2 + 1)) • fderiv ℝ (J_fn k) w) w := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm_fd k
    have hadd := (hasFDerivAt_const (1 : ℝ) w).add hsum
    exact hadd.congr_fderiv (by simp)
  refine ⟨hτ'_ne, hS_fd.differentiableAt, ?_⟩
  intro hτ'_neg
  have hneg_τ'_pos : 0 < -τ' := neg_pos.mpr hτ'_neg
  -- 3. Cauchy-Schwarz `Q_sp` and velocity bound `C.a_min (z 0) * (-τ') ≤ K_τ * S_sp w`
  have hS_ge_J : 1 + ∑ k : Fin 3, |J_fn k w| ≤ S_sp w := by
    dsimp [S_sp, contractMomentumSum4]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have hS_ge_one : 1 ≤ S_sp w := by
    have hnn : 0 ≤ ∑ k : Fin 3, |J_fn k w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [hS_ge_J, hnn]
  have hJ_val : ∀ k : Fin 3,
      J_fn k w = ∑ i : Fin 3, vel i.succ * C.h_sp (z 0) (spatialProj4 z) i k :=
    fun k => (contract_koszul_identities C vel k hz_t).2.1
  have hQ_eq_J : Q_sp = ∑ k : Fin 3, J_fn k w * vel k.succ := by
    dsimp [Q_sp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hJ_val k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hQ_le_Jx : Q_sp ≤ (∑ k : Fin 3, |J_fn k w|) * ‖x'_vec‖ := by
    rw [hQ_eq_J, Finset.sum_mul]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le x'_vec k
  have hx'_le_J : c_h * (C.a_min (z 0)) ^ 2 * ‖x'_vec‖ ≤ ∑ k : Fin 3, |J_fn k w| := by
    by_cases hx0 : ‖x'_vec‖ = 0
    · rw [hx0, mul_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have hx_pos : 0 < ‖x'_vec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have hmul : (c_h * (C.a_min (z 0)) ^ 2 * ‖x'_vec‖) * ‖x'_vec‖ ≤
          (∑ k : Fin 3, |J_fn k w|) * ‖x'_vec‖ := by
        have heq : (c_h * (C.a_min (z 0)) ^ 2 * ‖x'_vec‖) * ‖x'_vec‖ =
            c_h * (C.a_min (z 0)) ^ 2 * ‖x'_vec‖ ^ 2 := by ring
        rw [heq]
        exact hQ_lb.trans hQ_le_Jx
      exact le_of_mul_le_mul_right hmul hx_pos
  have hQ_le_Jsq : c_h * (C.a_min (z 0)) ^ 2 * Q_sp ≤ (∑ k : Fin 3, |J_fn k w|) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hQ_le_Jx (by positivity : 0 ≤ c_h * (C.a_min (z 0)) ^ 2)
    have h2 : c_h * (C.a_min (z 0)) ^ 2 * ((∑ k : Fin 3, |J_fn k w|) * ‖x'_vec‖) =
        (∑ k : Fin 3, |J_fn k w|) * (c_h * (C.a_min (z 0)) ^ 2 * ‖x'_vec‖) := by ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hx'_le_J
      (Finset.sum_nonneg fun _ _ => abs_nonneg _ : 0 ≤ ∑ k : Fin 3, |J_fn k w|)
    have h4 : (∑ k : Fin 3, |J_fn k w|) * (∑ k : Fin 3, |J_fn k w|) =
        (∑ k : Fin 3, |J_fn k w|) ^ 2 := by ring
    linarith only [h1, h3, h4]
  have hJsum_le_S : ∑ k : Fin 3, |J_fn k w| ≤ S_sp w := by linarith only [hS_ge_J]
  have hJsq_le_Ssq : (∑ k : Fin 3, |J_fn k w|) ^ 2 ≤ (S_sp w) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hJsum_le_S 2
  have haτ_le : C.a_min (z 0) * (-τ') ≤ K_τ * S_sp w := by
    have hQ_div : (C.a_min (z 0)) ^ 2 * Q_sp ≤ c_h⁻¹ * (S_sp w) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀' hc_h]
      have heq : c_h * ((C.a_min (z 0)) ^ 2 * Q_sp) = c_h * (C.a_min (z 0)) ^ 2 * Q_sp := by ring
      rw [heq]
      exact hQ_le_Jsq.trans hJsq_le_Ssq
    have hN_pos : 0 < C.N_lapse (z 0) (spatialProj4 z) := lt_of_lt_of_le hc_N hN_lb
    have hN2_lb : c_N ^ 2 * ((C.a_min (z 0) * (-τ')) ^ 2) ≤
        (C.a_min (z 0)) ^ 2 * ((C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * τ' ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_N.le hN_lb 2)
        (by positivity : 0 ≤ (C.a_min (z 0)) ^ 2 * τ' ^ 2)
      have he1 : c_N ^ 2 * ((C.a_min (z 0)) ^ 2 * τ' ^ 2) =
          c_N ^ 2 * ((C.a_min (z 0) * (-τ')) ^ 2) := by ring
      have he2 : (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * ((C.a_min (z 0)) ^ 2 * τ' ^ 2) =
          (C.a_min (z 0)) ^ 2 * ((C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * τ' ^ 2) := by ring
      linarith only [hm, he1, he2]
    have hg00_ub : (C.a_min (z 0)) ^ 2 * (-cMetricInChart4 g_ext B.c w 0 0) ≤
        C_g00 * A_max ^ 2 * (S_sp w) ^ 2 := by
      have ha2 : (C.a_min (z 0)) ^ 2 ≤ A_max ^ 2 := pow_le_pow_left₀ ha_pos_pt.le ha_ub_pt 2
      have hm1 := mul_le_mul ha2 hcoerc.2.1 (le_trans hc_g00.le hcoerc.1) (by positivity)
      have hS2_ge1 : 1 ≤ (S_sp w) ^ 2 := by
        have h1 := pow_le_pow_left₀ zero_le_one hS_ge_one 2
        simpa using h1
      have hm2 := mul_le_mul_of_nonneg_left hS2_ge1 (by positivity : 0 ≤ A_max ^ 2 * C_g00)
      have heq : A_max ^ 2 * C_g00 * (S_sp w) ^ 2 = C_g00 * A_max ^ 2 * (S_sp w) ^ 2 := by ring
      have heq1 : A_max ^ 2 * C_g00 * 1 = A_max ^ 2 * C_g00 := by ring
      linarith only [hm1, hm2, heq, heq1]
    have hsq_all : (C.a_min (z 0) * (-τ')) ^ 2 ≤ (K_τ * S_sp w) ^ 2 := by
      rw [show (K_τ * S_sp w) ^ 2 = ((C_g00 * A_max ^ 2 + c_h⁻¹) * (S_sp w) ^ 2) / c_N ^ 2 by
        dsimp [K_τ]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring]
      rw [le_div_iff₀' (sq_pos_of_pos hc_N)]
      have hrhs_eq : (C.a_min (z 0)) ^ 2 * ((C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * τ' ^ 2) =
          (C.a_min (z 0)) ^ 2 * (-cMetricInChart4 g_ext B.c w 0 0) +
            (C.a_min (z 0)) ^ 2 * Q_sp := by
        rw [hNτ_sq_eq]; ring
      have hcomb : C_g00 * A_max ^ 2 * (S_sp w) ^ 2 + c_h⁻¹ * (S_sp w) ^ 2 =
          (C_g00 * A_max ^ 2 + c_h⁻¹) * (S_sp w) ^ 2 := by ring
      linarith only [hN2_lb, hrhs_eq, hg00_ub, hQ_div, hcomb]
    have hlhs_nn : 0 ≤ C.a_min (z 0) * (-τ') := by positivity
    have hrhs_nn : 0 ≤ K_τ * S_sp w := by
      have hS_nn : 0 ≤ S_sp w := le_trans zero_le_one hS_ge_one
      have hK_nn : 0 ≤ K_τ := by dsimp [K_τ]; positivity
      exact mul_nonneg hK_nn hS_nn
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_all
  -- 4. Bound `Q_sp ≤ (C_N / √c_h) * (1 / a_min) * (-τ') * S_sp w` and Koszul source `|Src_k|`
  have hQ_ub1 : Q_sp ≤ C_N ^ 2 * (-τ') ^ 2 := by
    have h1 : Q_sp ≤ (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * (-τ') ^ 2 := by
      have hg00 := hcoerc.1
      have heq : (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * τ' ^ 2 =
          (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * (-τ') ^ 2 := by ring
      linarith only [hNτ_sq_eq, hg00, hc_g00, heq]
    have hN_nn : 0 ≤ C.N_lapse (z 0) (spatialProj4 z) := le_trans hc_N.le hN_lb
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN_nn hN_ub 2) (sq_nonneg _))
  have hsqrtQ_ub1 : Real.sqrt Q_sp ≤ C_N * (-τ') := by
    have hrhs_nn : 0 ≤ C_N * (-τ') := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt (by simpa [mul_pow] using hQ_ub1)
  have hsqrtQ_ub2 : Real.sqrt Q_sp ≤ S_sp w / (Real.sqrt c_h * C.a_min (z 0)) := by
    have hS_nn : 0 ≤ S_sp w := le_trans zero_le_one hS_ge_one
    have hden_pos : 0 < Real.sqrt c_h * C.a_min (z 0) := by positivity
    have hrhs_nn : 0 ≤ S_sp w / (Real.sqrt c_h * C.a_min (z 0)) := div_nonneg hS_nn hden_pos.le
    rw [← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    rw [div_pow, mul_pow, Real.sq_sqrt hc_h.le, le_div_iff₀' (by positivity)]
    exact hQ_le_Jsq.trans hJsq_le_Ssq
  have hQ_mixed : Q_sp ≤ (C_N / Real.sqrt c_h) * ((-τ') / C.a_min (z 0)) * S_sp w := by
    have hsq : Real.sqrt Q_sp * Real.sqrt Q_sp = Q_sp := Real.mul_self_sqrt hQ_nn
    rw [← hsq]
    calc Real.sqrt Q_sp * Real.sqrt Q_sp
        ≤ (C_N * (-τ')) * (S_sp w / (Real.sqrt c_h * C.a_min (z 0))) :=
          mul_le_mul hsqrtQ_ub1 hsqrtQ_ub2 (Real.sqrt_nonneg _) (by positivity)
      _ = (C_N / Real.sqrt c_h) * ((-τ') / C.a_min (z 0)) * S_sp w := by field_simp
  let K_obs : ℝ := 2 * Real.sqrt (c_obs⁻¹ * (C_h + 2 * c_g00⁻¹ * 1))
  let C_src : ℝ := 2 * C_N * K_τ + C_N / Real.sqrt c_h
  have hJ_pderiv_ub : ∀ k : Fin 3,
      |pderiv4 0 (J_fn k) w| ≤
        (C_src / 2) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) +
          ((3 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w) := by
    intro k
    obtain ⟨hpair_k, hquad_k, _, hbd_k⟩ := hkos k
    obtain ⟨hq_id, _, hsrc_id⟩ := contract_koszul_identities C vel k hz_t
    have hl1_k : (∑ ν : Fin 4,
        |∑ γ' : Fin 4, pderiv4 γ' (fun z' => chartOverlapPhiInv4 hc0 B C.chart z' ν) z *
          W_sp_contract k z γ'|) ≤ K_obs * S_sp w := by
      have hob := observer_l1_norm_le_of_spacelike_or_null4 B hc_g00 hc_obs hC_h_pos.le
        ⟨hcoerc.1, hcoerc.2.2⟩ _ (by rw [hquad_k, hq_id]; exact hh_diag_ub k)
      rw [hpair_k] at hob
      have h1J_le : 1 + |J_fn k w| ≤ S_sp w := by
        have hk_le : |J_fn k w| ≤ ∑ l : Fin 3, |J_fn l w| :=
          Finset.single_le_sum (f := fun l : Fin 3 => |J_fn l w|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        linarith only [hk_le, hS_ge_J]
      have hKobs_nn : 0 ≤ K_obs := by positivity
      exact hob.trans (mul_le_mul_of_nonneg_left h1J_le hKobs_nn)
    let Src_k : ℝ :=
      -2 * C.N_lapse (z 0) (spatialProj4 z) *
          (fderiv ℝ (fun y => C.N_lapse (z 0) y) (spatialProj4 z)
            (EuclideanSpace.single k (1 : ℝ))) * τ' ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun y => C.h_sp (z 0) y i j) (spatialProj4 z)
            (EuclideanSpace.single k (1 : ℝ))) * vel i.succ * vel j.succ
    have hSrc_ub : |Src_k| ≤
        C_src * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) := by
      have htri : |Src_k| ≤
          |-2 * C.N_lapse (z 0) (spatialProj4 z) *
              (fderiv ℝ (fun y => C.N_lapse (z 0) y) (spatialProj4 z)
                (EuclideanSpace.single k (1 : ℝ))) * τ' ^ 2| +
            |∑ i : Fin 3, ∑ j : Fin 3,
              (fderiv ℝ (fun y => C.h_sp (z 0) y i j) (spatialProj4 z)
                (EuclideanSpace.single k (1 : ℝ))) * vel i.succ * vel j.succ| :=
        abs_add_le _ _
      have ht1 : |-2 * C.N_lapse (z 0) (spatialProj4 z) *
          (fderiv ℝ (fun y => C.N_lapse (z 0) y) (spatialProj4 z)
            (EuclideanSpace.single k (1 : ℝ))) * τ' ^ 2| ≤
          (2 * C_N * K_τ) * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) := by
        have hN_pos : 0 < C.N_lapse (z 0) (spatialProj4 z) := lt_of_lt_of_le hc_N hN_lb
        rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
          abs_of_pos hN_pos, abs_pow]
        have habs_τ : |τ'| ^ 2 = (-τ') * (-τ') := by
          have hn : |τ'| = -τ' := abs_of_neg hτ'_neg
          rw [hn]; ring
        rw [habs_τ]
        have hτ_div : -τ' ≤ (K_τ / C.a_min (z 0)) * S_sp w := by
          rw [div_mul_eq_mul_div, le_div_iff₀' ha_pos_pt]
          exact haτ_le
        have hm1 : 2 * C.N_lapse (z 0) (spatialProj4 z) *
            |fderiv ℝ (fun y => C.N_lapse (z 0) y) (spatialProj4 z)
              (EuclideanSpace.single k (1 : ℝ))| ≤ 2 * C_N * M_sp (z 0) := by
          have ha := mul_le_mul hN_ub (hN_sp k) (abs_nonneg _) hC_N_pos.le
          linarith only [ha]
        have hm2 : (-τ') * (-τ') ≤ (-τ') * ((K_τ / C.a_min (z 0)) * S_sp w) :=
          mul_le_mul_of_nonneg_left hτ_div hneg_τ'_pos.le
        have hm3 := mul_le_mul hm1 hm2 (by positivity) (by positivity)
        calc 2 * C.N_lapse (z 0) (spatialProj4 z) *
              |fderiv ℝ (fun y => C.N_lapse (z 0) y) (spatialProj4 z)
                (EuclideanSpace.single k (1 : ℝ))| * ((-τ') * (-τ'))
            ≤ (2 * C_N * M_sp (z 0)) * ((-τ') * ((K_τ / C.a_min (z 0)) * S_sp w)) := hm3
          _ = (2 * C_N * K_τ) * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) := by
              field_simp
      have ht2 : |∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun y => C.h_sp (z 0) y i j) (spatialProj4 z)
            (EuclideanSpace.single k (1 : ℝ))) * vel i.succ * vel j.succ| ≤
          (C_N / Real.sqrt c_h) * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) := by
        have h1 : |∑ i : Fin 3, ∑ j : Fin 3,
            (fderiv ℝ (fun y => C.h_sp (z 0) y i j) (spatialProj4 z)
              (EuclideanSpace.single k (1 : ℝ))) * vel i.succ * vel j.succ| ≤
            M_sp (z 0) * Q_sp := hh_sp k x'_vec
        have h2 := mul_le_mul_of_nonneg_left hQ_mixed hM_nn_pt
        calc |∑ i : Fin 3, ∑ j : Fin 3,
              (fderiv ℝ (fun y => C.h_sp (z 0) y i j) (spatialProj4 z)
                (EuclideanSpace.single k (1 : ℝ))) * vel i.succ * vel j.succ|
            ≤ M_sp (z 0) * ((C_N / Real.sqrt c_h) * ((-τ') / C.a_min (z 0)) * S_sp w) :=
              h1.trans h2
          _ = (C_N / Real.sqrt c_h) * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) := by
              field_simp
      have hM_le_1M : (M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w ≤
          ((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w := by
        have hS_nn : 0 ≤ S_sp w := le_trans zero_le_one hS_ge_one
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hneg_τ'_pos.le) hS_nn
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha_pos_pt.le
      have hCsrc_nn : 0 ≤ C_src := by dsimp [C_src, K_τ]; positivity
      have hcomb : (2 * C_N * K_τ) * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) +
          (C_N / Real.sqrt c_h) * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) =
          C_src * ((M_sp (z 0) / C.a_min (z 0)) * (-τ') * S_sp w) := by
        dsimp [C_src]; ring
      have hstep := mul_le_mul_of_nonneg_left hM_le_1M hCsrc_nn
      linarith only [htri, ht1, ht2, hcomb, hstep]
    rw [hsrc_id] at hbd_k
    have hSig_nn : 0 ≤ extMetricDerivSum4 g_ext B.c w := extMetricDerivSum4_nonneg g_ext B.c w
    have h2J : |2 * pderiv4 0 (J_fn k) w| ≤
        |Src_k| + 3 * (K_obs * S_sp w) * extMetricDerivSum4 g_ext B.c w := by
      have h1 : |2 * pderiv4 0 (J_fn k) w| - |Src_k| ≤ |2 * pderiv4 0 (J_fn k) w - Src_k| :=
        abs_sub_abs_le_abs_sub _ _
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl1_k (by norm_num : (0 : ℝ) ≤ 3)) hSig_nn
      linarith only [h1, hbd_k, h2]
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2J
    have hhalf : |pderiv4 0 (J_fn k) w| ≤
        |Src_k| / 2 + ((3 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w) := by
      have heq : 3 * (K_obs * S_sp w) * extMetricDerivSum4 g_ext B.c w =
          2 * (((3 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w)) := by ring
      linarith only [h2J, heq]
    have hSrc_half : |Src_k| / 2 ≤
        (C_src / 2) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) := by
      have h := div_le_div_of_nonneg_right hSrc_ub (by norm_num : (0 : ℝ) ≤ 2)
      have heq : (C_src * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w)) / 2 =
          (C_src / 2) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) := by ring
      linarith only [h, heq]
    linarith only [hhalf, hSrc_half]
  -- 5. Combine `hS_fd` and `hJ_pderiv_ub`
  refine ⟨hS_ge_one, haτ_le, ?_⟩
  have hpderiv_S : pderiv4 0 S_sp w =
      ∑ k : Fin 3, (J_fn k w / Real.sqrt ((J_fn k w) ^ 2 + 1)) * pderiv4 0 (J_fn k) w := by
    unfold pderiv4
    rw [hS_fd.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  have hS_le_sum : pderiv4 0 S_sp w ≤ ∑ k : Fin 3, |pderiv4 0 (J_fn k) w| := by
    rw [hpderiv_S]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    have hcoeff_le1 : |J_fn k w / Real.sqrt ((J_fn k w) ^ 2 + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff_le1 (abs_nonneg _)
  have hsum3 : (∑ k : Fin 3, |pderiv4 0 (J_fn k) w|) ≤
      ((3 / 2) * C_src) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) +
        ((9 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w) := by
    calc (∑ k : Fin 3, |pderiv4 0 (J_fn k) w|)
        ≤ ∑ _k : Fin 3,
            ((C_src / 2) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) +
              ((3 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w)) :=
          Finset.sum_le_sum fun k _ => hJ_pderiv_ub k
      _ = ((3 / 2) * C_src) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) +
            ((9 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w) := by
          simp only [Fin.sum_univ_three]; ring
  have hCrate_def : contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs =
      (3 / 2) * C_src + (9 / 2) * K_obs + 1 := rfl
  have hS_nn : 0 ≤ S_sp w := le_trans zero_le_one hS_ge_one
  have hA_term_nn : 0 ≤ ((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w :=
    mul_nonneg (mul_nonneg (div_nonneg (add_nonneg zero_le_one hM_nn_pt) ha_pos_pt.le) hneg_τ'_pos.le) hS_nn
  have hB_term_nn : 0 ≤ extMetricDerivSum4 g_ext B.c w * S_sp w :=
    mul_nonneg (extMetricDerivSum4_nonneg g_ext B.c w) hS_nn
  have hCsrc_nn : 0 ≤ C_src := by positivity
  have hKobs_nn : 0 ≤ K_obs := by positivity
  have h1_le : ((3 / 2) * C_src) * (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) ≤
      (contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs) *
        (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) :=
    mul_le_mul_of_nonneg_right (by rw [hCrate_def]; linarith only [hCsrc_nn, hKobs_nn]) hA_term_nn
  have h2_le : ((9 / 2) * K_obs) * (extMetricDerivSum4 g_ext B.c w * S_sp w) ≤
      (contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs) *
        (extMetricDerivSum4 g_ext B.c w * S_sp w) :=
    mul_le_mul_of_nonneg_right (by rw [hCrate_def]; linarith only [hCsrc_nn, hKobs_nn]) hB_term_nn
  have hfact :
      (contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs) *
          (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') * S_sp w) +
        (contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs) *
          (extMetricDerivSum4 g_ext B.c w * S_sp w) =
      contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs *
        (((1 + M_sp (z 0)) / C.a_min (z 0)) * (-τ') + extMetricDerivSum4 g_ext B.c w) *
        S_sp w := by ring
  linarith only [hS_le_sum, hsum3, h1_le, h2_le, hfact]

end ContractingKoszulSpatialMomenta

/-! ### 3. Scale Primitive `A_prim`, `o(ε)` vs `Ω(ε)` Volume Collapse, and Null Exit Set -/

section ContractingExitMeasureZero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  {g : LorentzianMetric I₄ M} {T : TimeOrientation g}

def ratVec3 (q0 q1 q2 : ℚ) : Vec3 :=
  (q0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
  (q1 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
  (q2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

lemma ratVec3_apply_zero (q0 q1 q2 : ℚ) : (ratVec3 q0 q1 q2) 0 = (q0 : ℝ) := by
  simp [ratVec3]

lemma ratVec3_apply_one (q0 q1 q2 : ℚ) : (ratVec3 q0 q1 q2) 1 = (q1 : ℝ) := by
  simp [ratVec3]

lemma ratVec3_apply_two (q0 q1 q2 : ℚ) : (ratVec3 q0 q1 q2) 2 = (q2 : ℝ) := by
  simp [ratVec3]

lemma volume_vec3_box_eq4 (a b : Fin 3 → ℝ) :
    volume {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioo (a i) (b i)} =
      ∏ i : Fin 3, ENNReal.ofReal (b i - a i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e (volume : Measure Vec3) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioo (a i) (b i)} =
      e ⁻¹' (Set.univ.pi fun i : Fin 3 => Set.Ioo (a i) (b i)) := by
    ext x; simp [e]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun i : Fin 3 => Set.Ioo (a i) (b i)) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => Real.volume_Ioo

def aMinExt4 (C : SubBallisticContractingCollar4 g T) : ℝ → ℝ :=
  (Set.Ioo 0 C.T₀).indicator C.a_min

def aMinPrim4 (C : SubBallisticContractingCollar4 g T) (τ : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..τ, aMinExt4 C ξ

lemma aMinPrim4_properties (C : SubBallisticContractingCollar4 g T) :
    ∃ A_max : ℝ, 0 < A_max ∧
      (∀ τ ∈ Set.Ioo 0 C.T₀, C.a_min τ ≤ A_max) ∧
      (∀ ξ : ℝ, 0 ≤ aMinExt4 C ξ ∧ aMinExt4 C ξ ≤ A_max) ∧
      (∀ a b : ℝ, IntegrableOn (aMinExt4 C) (Set.Icc a b) volume) ∧
      (∀ a b : ℝ, IntervalIntegrable (aMinExt4 C) volume a b) ∧
      aMinPrim4 C 0 = 0 ∧
      Continuous (aMinPrim4 C) ∧
      Monotone (aMinPrim4 C) ∧
      (∀ τ ∈ Set.Ioo 0 C.T₀, HasDerivAt (aMinPrim4 C) (C.a_min τ) τ) ∧
      (∀ τ ∈ Set.Ioo 0 C.T₀, 0 < aMinPrim4 C τ) := by
  obtain ⟨A_max, hA_pos, hA_ub⟩ := C.ha_bdd
  have ha_bounds : ∀ ξ : ℝ, 0 ≤ aMinExt4 C ξ ∧ aMinExt4 C ξ ≤ A_max := by
    intro ξ
    by_cases hξ : ξ ∈ Set.Ioo 0 C.T₀
    · simp only [aMinExt4, Set.indicator_of_mem hξ]
      exact ⟨(C.ha_pos ξ hξ).le, hA_ub ξ hξ⟩
    · simp only [aMinExt4, Set.indicator_of_notMem hξ]
      exact ⟨le_rfl, hA_pos.le⟩
  have ha_aesm : AEStronglyMeasurable (aMinExt4 C) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (C.ha_cont.aestronglyMeasurable measurableSet_Ioo)
  have ha_int_icc : ∀ a b : ℝ, IntegrableOn (aMinExt4 C) (Set.Icc a b) volume := by
    intro a b
    let : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    refine Integrable.of_bound ha_aesm.restrict A_max (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha_bounds ξ).1]
    exact (ha_bounds ξ).2
  have ha_ii : ∀ a b : ℝ, IntervalIntegrable (aMinExt4 C) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    exact (ha_int_icc (min a b) (max a b)).mono_set Set.Ioc_subset_Icc_self
  have hprim_zero : aMinPrim4 C 0 = 0 := intervalIntegral.integral_same
  have hprim_lip : ∀ τ₁ τ₂ : ℝ, |aMinPrim4 C τ₂ - aMinPrim4 C τ₁| ≤ A_max * |τ₂ - τ₁| := by
    intro τ₁ τ₂
    have hdiff : aMinPrim4 C τ₂ - aMinPrim4 C τ₁ = ∫ ξ in τ₁..τ₂, aMinExt4 C ξ := by
      dsimp [aMinPrim4]
      linarith [intervalIntegral.integral_add_adjacent_intervals (ha_ii 0 τ₁) (ha_ii τ₁ τ₂)]
    rw [hdiff, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun ξ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha_bounds ξ).1]
      exact (ha_bounds ξ).2
  have hprim_cont : Continuous (aMinPrim4 C) := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (A_max + 1), div_pos hε (by positivity), fun τ hτ => ?_⟩
    rw [Real.dist_eq] at hτ ⊢
    calc |aMinPrim4 C τ - aMinPrim4 C τ₀|
        ≤ A_max * |τ - τ₀| := hprim_lip τ₀ τ
      _ < (A_max + 1) * (ε / (A_max + 1)) := by
          by_cases h0 : |τ - τ₀| = 0
          · rw [h0, mul_zero]; positivity
          · have hp : 0 < |τ - τ₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
            have h1 : A_max * |τ - τ₀| < (A_max + 1) * |τ - τ₀| :=
              mul_lt_mul_of_pos_right (by linarith) hp
            have h2 : (A_max + 1) * |τ - τ₀| < (A_max + 1) * (ε / (A_max + 1)) :=
              mul_lt_mul_of_pos_left hτ (by positivity)
            exact lt_trans h1 h2
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hprim_mono : Monotone (aMinPrim4 C) := by
    intro τ₁ τ₂ hle
    have hdiff : aMinPrim4 C τ₂ - aMinPrim4 C τ₁ = ∫ ξ in Set.Ioc τ₁ τ₂, aMinExt4 C ξ := by
      rw [← intervalIntegral.integral_of_le hle]
      dsimp [aMinPrim4]
      linarith [intervalIntegral.integral_add_adjacent_intervals (ha_ii 0 τ₁) (ha_ii τ₁ τ₂)]
    have hnn : 0 ≤ ∫ ξ in Set.Ioc τ₁ τ₂, aMinExt4 C ξ :=
      setIntegral_nonneg measurableSet_Ioc fun ξ _ => (ha_bounds ξ).1
    linarith only [hdiff, hnn]
  have hprim_hd : ∀ τ ∈ Set.Ioo 0 C.T₀, HasDerivAt (aMinPrim4 C) (C.a_min τ) τ := by
    intro τ hτ
    have hcont_on : ContinuousOn (aMinExt4 C) (Set.Ioo 0 C.T₀) :=
      C.ha_cont.congr fun ξ hξ => Set.indicator_of_mem hξ _
    have hval : C.a_min τ = aMinExt4 C τ := (Set.indicator_of_mem hτ C.a_min).symm
    rw [hval]
    exact intervalIntegral.integral_hasDerivAt_right (ha_ii 0 τ)
      (hcont_on.stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      (hcont_on.continuousAt (isOpen_Ioo.mem_nhds hτ))
  have hprim_pos : ∀ τ ∈ Set.Ioo 0 C.T₀, 0 < aMinPrim4 C τ := by
    intro τ hτ
    have hhalf_lt : τ / 2 < τ := half_lt_self hτ.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (aMinPrim4 C) C.a_min hhalf_lt
      hprim_cont.continuousOn
      (fun ξ hξ => hprim_hd ξ ⟨lt_trans (half_pos hτ.1) hξ.1, lt_trans hξ.2 hτ.2⟩)
    have hc_pos : 0 < C.a_min c :=
      C.ha_pos c ⟨lt_trans (half_pos hτ.1) hc.1, lt_trans hc.2 hτ.2⟩
    have hlen : 0 < τ - τ / 2 := sub_pos.mpr hhalf_lt
    have hdiff_pos : 0 < aMinPrim4 C τ - aMinPrim4 C (τ / 2) := by
      have heq : aMinPrim4 C τ - aMinPrim4 C (τ / 2) = C.a_min c * (τ - τ / 2) := by
        rw [hslope, div_mul_cancel₀ _ hlen.ne']
      rw [heq]; exact mul_pos hc_pos hlen
    have h0_le : 0 ≤ aMinPrim4 C (τ / 2) := by
      rw [← hprim_zero]; exact hprim_mono (half_pos hτ.1).le
    linarith only [hdiff_pos, h0_le]
  exact ⟨A_max, hA_pos, hA_ub, ha_bounds, ha_int_icc, ha_ii, hprim_zero,
    hprim_cont, hprim_mono, hprim_hd, hprim_pos⟩

def HasContractBoxBounds4 (C : SubBallisticContractingCollar4 g T)
    (T₁ : ℝ) (x₀ : Vec3) (r_a : ℝ) : Prop :=
  0 < T₁ ∧ T₁ ≤ C.T₀ ∧ 0 < r_a ∧
  Metric.closedBall x₀ (2 * r_a) ⊆ C.U_sp ∧
  ∃ (c_N C_N c_h C_h : ℝ) (M_sp : ℝ → ℝ),
    0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_h ∧ c_h ≤ C_h ∧
    ContinuousOn M_sp (Set.Ioo 0 T₁) ∧
    (∀ τ ∈ Set.Ioo 0 T₁, 0 ≤ M_sp τ) ∧
    IntegrableOn (fun τ => (1 + M_sp τ) / C.a_min τ) (Set.Ioo 0 T₁) volume ∧
    (∀ τ ∈ Set.Ioo 0 T₁, ∀ x ∈ Metric.closedBall x₀ (2 * r_a),
      c_N ≤ C.N_lapse τ x ∧ C.N_lapse τ x ≤ C_N ∧
      (∀ ξ : Vec3, c_h * (C.a_min τ) ^ 2 * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, C.h_sp τ x i j * ξ i * ξ j) ∧
      (∀ i : Fin 3, C.h_sp τ x i i ≤ C_h) ∧
      (C.h_sp τ x).det ≤ C_h ^ 2 * (C.a_min τ) ^ 2 * (C.ω_area τ) ^ 2 ∧
      (∀ k : Fin 3,
        |fderiv ℝ (fun y => C.N_lapse τ y) x (EuclideanSpace.single k (1 : ℝ))| ≤ M_sp τ) ∧
      (∀ k : Fin 3, ∀ ξ : Vec3,
        |∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun y => C.h_sp τ y i j) x (EuclideanSpace.single k (1 : ℝ)) * ξ i * ξ j| ≤
          M_sp τ * (∑ i : Fin 3, ∑ j : Fin 3, C.h_sp τ x i j * ξ i * ξ j)))

def contractPiece4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T)
    (t₁ T₁ : ℝ) (x₀ : Vec3) (r_a : ℝ) (k : ℕ) : Set Vec3 :=
  let Φ := chartOverlapPhi4 hc0 B C.chart
  let S_sp := contractMomentumSum4 hc0 B C
  let M_k : ℝ := (k : ℝ) + 1
  {y ∈ Metric.ball (0 : Vec3) B.r |
    M_k⁻¹ ≤ B.f y - t₁ ∧
    IntegrableOn (fun τ : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ y))
      (Set.Ioo (-B.ε₀) (B.f y)) volume ∧
    (∫ τ in Set.Ioo (-B.ε₀) (B.f y),
      extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ y)) ≤ M_k ∧
    S_sp (joinTimeSpatial4 t₁ y) ≤ M_k ∧
    (∀ s ∈ Set.Ico t₁ (B.f y),
      joinTimeSpatial4 s y ∈ chartOverlapUnderGraphOpen4 hc0 B C.chart ∧
      (Φ (joinTimeSpatial4 s y)) 0 ∈ Set.Ioo 0 T₁ ∧
      spatialProj4 (Φ (joinTimeSpatial4 s y)) ∈ Metric.ball x₀ r_a) ∧
    Tendsto (fun s => (Φ (joinTimeSpatial4 s y)) 0)
      (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds 0)}

lemma volume_contractPiece_eq_zero4
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T)
    {t₁ T₁ : ℝ} (ht₁_lo : -B.ε₀ < t₁)
    (x₀ : Vec3) {r_a : ℝ} (hbox : HasContractBoxBounds4 C T₁ x₀ r_a)
    (k : ℕ) :
    volume (contractPiece4 hc0 B C t₁ T₁ x₀ r_a k) = 0 := by
  rcases hbox with ⟨hT₁_pos, hT₁_le, hr_a, hK_sub,
    c_N, C_N, c_h, C_h, M_sp, hc_N, hc_N_le, hc_h, hc_h_le,
    hM_cont, hM_nn, hM_int, hloc⟩
  obtain ⟨A_max, hA_pos, hA_ub, ha_ext_bds, ha_int_icc, _,
      hA_zero, hA_cont, hA_mono, hA_hd, hA_pos_on⟩ := aMinPrim4_properties C
  obtain ⟨hU_open, _, _, _, _, hΦ_smooth, _, _⟩ := chartOverlapPhi4_properties hc0 B C.chart_mem
  obtain ⟨_, c_g00, C_g00, c_gdet, c_obs, hc_g00, hc_g00_le, hc_gdet, hc_obs, hbox_coerc⟩ :=
    underGraph_metric_smooth_and_coercive hc0 B
  have hC_N_pos : 0 < C_N := lt_of_lt_of_le hc_N hc_N_le
  have hC_h_pos : 0 < C_h := lt_of_lt_of_le hc_h hc_h_le
  have hC_g00_pos : 0 < C_g00 := lt_of_lt_of_le hc_g00 hc_g00_le
  let Φ := chartOverlapPhi4 hc0 B C.chart
  let S_sp := contractMomentumSum4 hc0 B C
  let M_k : ℝ := (k : ℝ) + 1
  let K_sp : Set Vec3 := Metric.closedBall x₀ (2 * r_a)
  let E := contractPiece4 hc0 B C t₁ T₁ x₀ r_a k
  have hM_k_ge1 : 1 ≤ M_k := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hM_k_pos : 0 < M_k := lt_of_lt_of_le zero_lt_one hM_k_ge1
  let K_τ : ℝ := Real.sqrt (C_g00 * A_max ^ 2 + c_h⁻¹) / c_N
  let C_rate : ℝ := contractRateConst4 A_max c_N C_N c_h C_h c_g00 C_g00 c_obs
  have hCrate_pos : 0 < C_rate :=
    contractRateConst4_pos hA_pos hc_N hC_N_pos hc_h hC_h_pos hc_g00 hC_g00_pos hc_obs
  let h_rate : ℝ → ℝ := fun τ => (1 + M_sp τ) / C.a_min τ
  have hhrate_cont : ContinuousOn h_rate (Set.Ioo 0 T₁) :=
    (continuousOn_const.add hM_cont).div
      (C.ha_cont.mono (Set.Ioo_subset_Ioo_right hT₁_le))
      (fun τ hτ => (C.ha_pos τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hT₁_le⟩).ne')
  have hhrate_nn : ∀ τ ∈ Set.Ioo 0 T₁, 0 ≤ h_rate τ := fun τ hτ =>
    div_nonneg (add_nonneg zero_le_one (hM_nn τ hτ)) (C.ha_pos τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hT₁_le⟩).le
  let I_sp : ℝ := ∫ ξ in Set.Ioo 0 T₁, h_rate ξ
  let S_max : ℝ := M_k * Real.exp (C_rate * (I_sp + M_k))
  let K_vel : ℝ := K_τ * S_max + 1
  have hK_vel_pos : 0 < K_vel := by dsimp [K_vel, S_max, K_τ]; positivity
  -- 1. Uniform primitive scale bound `aMinPrim4 C (τ(s)) ≤ K_vel * (B.f y - s)` along every `y ∈ E`
  have hray_bound : ∀ y ∈ E, ∀ s ∈ Set.Ico t₁ (B.f y),
      aMinPrim4 C ((Φ (joinTimeSpatial4 s y)) 0) ≤ K_vel * (B.f y - s) := by
    intro y hy
    rcases hy with ⟨hy_ball, hgap, hint_y, hint_le, hS_init, hray_mem, hτ_tend⟩
    have ht₁_lt_fy : t₁ < B.f y := by
      have hp : 0 < M_k⁻¹ := inv_pos.mpr hM_k_pos
      linarith only [hgap, hp]
    let τ_ray : ℝ → ℝ := fun s => (Φ (joinTimeSpatial4 s y)) 0
    let τ'_ray : ℝ → ℝ := fun s => pderiv4 0 (fun r => Φ r 0) (joinTimeSpatial4 s y)
    let S_ray : ℝ → ℝ := fun s => S_sp (joinTimeSpatial4 s y)
    let S'_ray : ℝ → ℝ := fun s => pderiv4 0 S_sp (joinTimeSpatial4 s y)
    have hjoin_cont : Continuous (fun s : ℝ => joinTimeSpatial4 s y) := by
      have heq : (fun s : ℝ => joinTimeSpatial4 s y) =
          fun s : ℝ => joinTimeSpatial4 0 y + s • basisVec4 0 := by
        ext s μ; fin_cases μ <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
      rw [heq]; fun_prop
    have hΦ0_cd : ∀ {w : Vec4}, w ∈ chartOverlapUnderGraphOpen4 hc0 B C.chart →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φ r 0) w := fun hw =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.comp _
        (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw))
    have hτ_hd : ∀ s ∈ Set.Ico t₁ (B.f y), HasDerivAt τ_ray (τ'_ray s) s := fun s hs =>
      hasDerivAt_comp_joinTimeSpatial4 y s
        ((hΦ0_cd (hray_mem s hs).1).differentiableAt (by simp))
    have hneg_τ_hd : ∀ s ∈ Set.Ico t₁ (B.f y), HasDerivAt (fun r => -τ_ray r) (-τ'_ray s) s :=
      fun s hs => (hτ_hd s hs).neg
    have hneg_τ'_cont : ContinuousOn (fun r => -τ'_ray r) (Set.Ico t₁ (B.f y)) := by
      refine ContinuousOn.neg ?_
      intro s hs
      have hcd := contDiffAt_pderiv4_top4 (μ := 0) (hΦ0_cd (hray_mem s hs).1)
      exact (ContinuousAt.comp (g := pderiv4 0 (fun r => Φ r 0))
        (f := fun s' : ℝ => joinTimeSpatial4 s' y)
        hcd.continuousAt hjoin_cont.continuousAt).continuousWithinAt
    have hpt : ∀ s ∈ Set.Ico t₁ (B.f y),
        τ'_ray s ≠ 0 ∧
        DifferentiableAt ℝ S_sp (joinTimeSpatial4 s y) ∧
        (τ'_ray s < 0 →
          1 ≤ S_ray s ∧
          C.a_min (τ_ray s) * (-τ'_ray s) ≤ K_τ * S_ray s ∧
          S'_ray s ≤
            C_rate * (h_rate (τ_ray s) * (-τ'_ray s) +
              extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 s y)) * S_ray s) := by
      intro s hs
      obtain ⟨hw_ov, hτ_mem, hsp_ball⟩ := hray_mem s hs
      have hτ_T0 : τ_ray s ∈ Set.Ioo 0 C.T₀ := ⟨hτ_mem.1, lt_of_lt_of_le hτ_mem.2 hT₁_le⟩
      have hsp_K : spatialProj4 (Φ (joinTimeSpatial4 s y)) ∈ K_sp :=
        Metric.closedBall_subset_closedBall (by linarith only [hr_a])
          (Metric.ball_subset_closedBall hsp_ball)
      have hbc := hbox_coerc (joinTimeSpatial4 s y) (underGraphOpen4_subset_box B hw_ov.1)
      obtain ⟨h1, h2, h3, h4, _, h6, h7⟩ := hloc (τ_ray s) hτ_mem _ hsp_K
      exact contract_momentum_sum_pderiv4_le hc0 B C hA_pos hc_N hc_N_le hc_h hc_h_le
        hc_g00 hc_g00_le hc_obs hw_ov ⟨hbc.1, hbc.2.1, hbc.2.2.2⟩
        (C.ha_pos _ hτ_T0) (hA_ub _ hτ_T0) (hM_nn _ hτ_mem) ⟨h1, h2, h3, h4, h6, h7⟩
    have hneg_τ'_ne : ∀ s ∈ Set.Ico t₁ (B.f y), -τ'_ray s ≠ 0 :=
      fun s hs => neg_ne_zero.mpr (hpt s hs).1
    have hneg_init : -τ_ray t₁ < 0 :=
      neg_neg_of_pos (hray_mem t₁ ⟨le_rfl, ht₁_lt_fy⟩).2.1.1
    have hneg_tend : Tendsto (fun r => -τ_ray r)
        (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds 0) := by
      simpa using hτ_tend.neg
    have hneg_τ'_pos : ∀ s ∈ Set.Ico t₁ (B.f y), 0 < -τ'_ray s :=
      (pos_of_hasDerivAt_ne_zero_tendsto_gt4 ht₁_lt_fy hneg_τ_hd hneg_τ'_cont
        hneg_τ'_ne hneg_init hneg_tend).1
    have hτ'_neg_all : ∀ s ∈ Set.Ico t₁ (B.f y), τ'_ray s < 0 :=
      fun s hs => neg_pos.mp (hneg_τ'_pos s hs)
    -- Grönwall function `Ψ` on `[t₁, B.f y)`
    let g_sig : ℝ → ℝ := fun τ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ y)
    have hgsig_cont : ContinuousOn g_sig (Set.Ioo (-B.ε₀) (B.f y)) := by
      intro τ hτ
      have hw_ug : joinTimeSpatial4 τ y ∈ underGraphOpen4 B := by
        have hs_eq : spatialProj4 (joinTimeSpatial4 τ y) = y := by ext j; fin_cases j <;> rfl
        have h0_eq : (joinTimeSpatial4 τ y) 0 = τ := rfl
        exact ⟨hs_eq.symm ▸ hy_ball, h0_eq.symm ▸ hτ.1, by rw [h0_eq, hs_eq]; exact hτ.2⟩
      have hc_at := (continuousOn_extMetricDerivSum4 hc0 B).continuousAt
        ((isOpen_underGraphOpen4 B).mem_nhds hw_ug)
      exact (ContinuousAt.comp (g := extMetricDerivSum4 g_ext B.c)
        (f := fun τ' : ℝ => joinTimeSpatial4 τ' y)
        hc_at hjoin_cont.continuousAt).continuousWithinAt
    let Ψ : ℝ → ℝ := fun s =>
      Real.log (S_ray s) -
        C_rate * (-(∫ ξ in (τ_ray t₁)..(τ_ray s), h_rate ξ) + (∫ τ in t₁..s, g_sig τ))
    let Ψ' : ℝ → ℝ := fun s =>
      S'_ray s / S_ray s - C_rate * (h_rate (τ_ray s) * (-τ'_ray s) + g_sig s)
    have hΨ_hd : ∀ s ∈ Set.Ico t₁ (B.f y), HasDerivAt Ψ (Ψ' s) s := by
      intro s hs
      obtain ⟨_, hSd, hmain⟩ := hpt s hs
      obtain ⟨hS_ge1, _, _⟩ := hmain (hτ'_neg_all s hs)
      have hS_hd : HasDerivAt S_ray (S'_ray s) s := hasDerivAt_comp_joinTimeSpatial4 y s hSd
      have hlog_hd : HasDerivAt (fun r => Real.log (S_ray r)) (S'_ray s / S_ray s) s :=
        hS_hd.log (lt_of_lt_of_le zero_lt_one hS_ge1).ne'
      have hτ_t1 : τ_ray t₁ ∈ Set.Ioo 0 T₁ := (hray_mem t₁ ⟨le_rfl, ht₁_lt_fy⟩).2.1
      have hτ_s : τ_ray s ∈ Set.Ioo 0 T₁ := (hray_mem s hs).2.1
      have hτ_uIcc : Set.uIcc (τ_ray t₁) (τ_ray s) ⊆ Set.Ioo 0 T₁ := by
        intro r hr; rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hτ_t1.1 h1, lt_of_le_of_lt h2 hτ_s.2⟩
        · exact ⟨lt_of_lt_of_le hτ_s.1 h1, lt_of_le_of_lt h2 hτ_t1.2⟩
      have hIτ_hd : HasDerivAt (fun r => -(∫ ξ in (τ_ray t₁)..(τ_ray r), h_rate ξ))
          (h_rate (τ_ray s) * (-τ'_ray s)) s := by
        have hc := ((hasDerivAt_intervalIntegral_of_continuousOn_open4 isOpen_Ioo hhrate_cont
          hτ_uIcc hτ_s).comp s (hτ_hd s hs)).neg
        exact hc.congr_deriv (by ring)
      have ht_s : s ∈ Set.Ioo (-B.ε₀) (B.f y) := ⟨lt_of_lt_of_le ht₁_lo hs.1, hs.2⟩
      have ht_uIcc : Set.uIcc t₁ s ⊆ Set.Ioo (-B.ε₀) (B.f y) := by
        intro r hr; rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le ht₁_lo h1, lt_of_le_of_lt h2 hs.2⟩
        · exact ⟨lt_of_lt_of_le ht_s.1 h1, lt_of_le_of_lt h2 ht₁_lt_fy⟩
      have hIsig_hd : HasDerivAt (fun r => ∫ τ in t₁..r, g_sig τ) (g_sig s) s :=
        hasDerivAt_intervalIntegral_of_continuousOn_open4 isOpen_Ioo hgsig_cont ht_uIcc ht_s
      exact hlog_hd.sub ((hIτ_hd.add hIsig_hd).const_mul C_rate)
    have hΨ'_np : ∀ s ∈ Set.Ico t₁ (B.f y), Ψ' s ≤ 0 := by
      intro s hs
      obtain ⟨hS_ge1, _, hS'_le⟩ := (hpt s hs).2.2 (hτ'_neg_all s hs)
      have hS_pos : 0 < S_ray s := lt_of_lt_of_le zero_lt_one hS_ge1
      have hdiv : S'_ray s / S_ray s ≤
          C_rate * (h_rate (τ_ray s) * (-τ'_ray s) + g_sig s) := by
        rw [div_le_iff₀ hS_pos]; exact hS'_le
      dsimp [Ψ']; linarith only [hdiv]
    have hS_le_Smax : ∀ s ∈ Set.Ico t₁ (B.f y), S_ray s ≤ S_max := by
      intro s hs
      have hΨ_le : Ψ s ≤ Ψ t₁ := le_of_hasDerivAt_nonpos4 hs.1
        (fun r hr => hΨ_hd r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩)
        (fun r hr => hΨ'_np r ⟨hr.1.le, lt_trans hr.2 hs.2⟩)
      have hΨ_t1 : Ψ t₁ = Real.log (S_ray t₁) := by
        dsimp [Ψ]
        rw [intervalIntegral.integral_same, intervalIntegral.integral_same]
        ring
      rw [hΨ_t1] at hΨ_le
      have hτ_anti : τ_ray s ≤ τ_ray t₁ :=
        le_of_hasDerivAt_nonpos4 hs.1
          (fun r hr => hτ_hd r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩)
          (fun r hr => (hτ'_neg_all r ⟨hr.1.le, lt_trans hr.2 hs.2⟩).le)
      have hτ_t1_mem := (hray_mem t₁ ⟨le_rfl, ht₁_lt_fy⟩).2.1
      have hτ_s_mem := (hray_mem s hs).2.1
      have h1_int : -(∫ ξ in (τ_ray t₁)..(τ_ray s), h_rate ξ) ≤ I_sp := by
        rw [intervalIntegral.integral_symm (τ_ray s) (τ_ray t₁), neg_neg]
        exact intervalIntegral_le_setIntegral_of_nonneg4 hτ_anti measurableSet_Ioo
          (fun ξ hξ => ⟨lt_trans hτ_s_mem.1 hξ.1, lt_of_le_of_lt hξ.2 hτ_t1_mem.2⟩)
          hM_int hhrate_nn
      have h2_int : (∫ τ in t₁..s, g_sig τ) ≤ M_k :=
        (intervalIntegral_le_setIntegral_of_nonneg4 hs.1 measurableSet_Ioo
          (fun τ hτ => ⟨lt_trans ht₁_lo hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩)
          hint_y (fun τ _ => extMetricDerivSum4_nonneg g_ext B.c _)).trans hint_le
      have hSt1_pos : 0 < S_ray t₁ :=
        lt_of_lt_of_le zero_lt_one ((hpt t₁ ⟨le_rfl, ht₁_lt_fy⟩).2.2
          (hτ'_neg_all t₁ ⟨le_rfl, ht₁_lt_fy⟩)).1
      have hlog_St1 : Real.log (S_ray t₁) ≤ Real.log M_k := Real.log_le_log hSt1_pos hS_init
      have hSs_pos : 0 < S_ray s :=
        lt_of_lt_of_le zero_lt_one ((hpt s hs).2.2 (hτ'_neg_all s hs)).1
      have hlog_Ss : Real.log (S_ray s) ≤ Real.log M_k + C_rate * (I_sp + M_k) := by
        have hsum_le : C_rate * (-(∫ ξ in (τ_ray t₁)..(τ_ray s), h_rate ξ) +
            (∫ τ in t₁..s, g_sig τ)) ≤ C_rate * (I_sp + M_k) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1_int, h2_int]) hCrate_pos.le
        dsimp [Ψ] at hΨ_le
        linarith only [hΨ_le, hlog_St1, hsum_le]
      have hexp := Real.exp_le_exp.mpr hlog_Ss
      rw [Real.exp_log hSs_pos, Real.exp_add, Real.exp_log hM_k_pos] at hexp
      exact hexp
    -- Integrate `d/ds (-aMinPrim4 C (τ_ray s)) = C.a_min (τ_ray s) * (-τ'_ray s) ≤ K_vel`
    have hA_ray_hd : ∀ s ∈ Set.Ico t₁ (B.f y),
        HasDerivAt (fun r => -aMinPrim4 C (τ_ray r)) (C.a_min (τ_ray s) * (-τ'_ray s)) s := by
      intro s hs
      have hτ_mem := (hray_mem s hs).2.1
      have hτ_T0 : τ_ray s ∈ Set.Ioo 0 C.T₀ := ⟨hτ_mem.1, lt_of_lt_of_le hτ_mem.2 hT₁_le⟩
      exact ((hA_hd (τ_ray s) hτ_T0).comp s (hτ_hd s hs)).neg.congr_deriv (by ring)
    have hA_ray_le : ∀ s ∈ Set.Ico t₁ (B.f y), C.a_min (τ_ray s) * (-τ'_ray s) ≤ K_vel := by
      intro s hs
      have h1 := ((hpt s hs).2.2 (hτ'_neg_all s hs)).2.1
      have hK_nn : 0 ≤ K_τ := by dsimp [K_τ]; positivity
      have h2 := mul_le_mul_of_nonneg_left (hS_le_Smax s hs) hK_nn
      dsimp [K_vel]; linarith only [h1, h2]
    have hA_tend0 : Tendsto (fun r => -aMinPrim4 C (τ_ray r))
        (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds 0) := by
      have ht := (hA_cont.tendsto 0).comp hτ_tend
      rw [hA_zero] at ht
      simpa using ht.neg
    intro s hs
    have hsub := tendsto_sub_le_mul_of_hasDerivAt_le4 hA_ray_hd hA_ray_le hA_tend0 hs
    linarith only [hsub]
  -- 2. Volume density upper bound `≤ C_N * C_h * C.a_min (z 0) * C.ω_area (z 0)`
  have hdens_ub : ∀ z : Vec4,
      z 0 ∈ Set.Ioo 0 T₁ → spatialProj4 z ∈ K_sp →
      chartVolumeDensity g.toPseudoRiemannianMetric C.chart z ≤
        C_N * C_h * C.a_min (z 0) * C.ω_area (z 0) := by
    intro z hz0 hzx
    have hz0_T0 : z 0 ∈ Set.Ioo 0 C.T₀ := ⟨hz0.1, lt_of_lt_of_le hz0.2 hT₁_le⟩
    have hz_t : z ∈ C.chart.target := by rw [C.htarget]; exact ⟨hz0_T0, hK_sub hzx⟩
    obtain ⟨hN_lb, hN_ub, hh_c, _, hdet_ub, _, _⟩ := hloc (z 0) hz0 (spatialProj4 z) hzx
    have ha_pos_z : 0 < C.a_min (z 0) := C.ha_pos (z 0) hz0_T0
    have hω_nn_z : 0 ≤ C.ω_area (z 0) := C.hω_nonneg (z 0) hz0_T0
    have hdet_pos : 0 < (C.h_sp (z 0) (spatialProj4 z)).det :=
      h_sp_det_pos_of_coercive (C.hh_symm (z 0) hz0_T0 (spatialProj4 z) (hK_sub hzx))
        (by positivity : 0 < c_h * (C.a_min (z 0)) ^ 2) hh_c
    have hN_nn : 0 ≤ C.N_lapse (z 0) (spatialProj4 z) := le_trans hc_N.le hN_lb
    unfold chartVolumeDensity
    rw [← chartGram_contractChart4 C hz_t, G_contract_det_eq]
    have habs_eq : |-(C.N_lapse (z 0) (spatialProj4 z)) ^ 2 *
        (C.h_sp (z 0) (spatialProj4 z)).det| =
        (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 * (C.h_sp (z 0) (spatialProj4 z)).det := by
      have hnp : -(C.N_lapse (z 0) (spatialProj4 z)) ^ 2 *
          (C.h_sp (z 0) (spatialProj4 z)).det ≤ 0 := by
        have hp : 0 ≤ (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 *
            (C.h_sp (z 0) (spatialProj4 z)).det := mul_nonneg (sq_nonneg _) hdet_pos.le
        linarith only [hp]
      rw [abs_of_nonpos hnp]; ring
    rw [habs_eq]
    have hrhs_nn : 0 ≤ C_N * C_h * C.a_min (z 0) * C.ω_area (z 0) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    have hm := mul_le_mul (pow_le_pow_left₀ hN_nn hN_ub 2) hdet_ub hdet_pos.le (by positivity)
    have heq : C_N ^ 2 * (C_h ^ 2 * (C.a_min (z 0)) ^ 2 * (C.ω_area (z 0)) ^ 2) =
        (C_N * C_h * C.a_min (z 0) * C.ω_area (z 0)) ^ 2 := by ring
    linarith only [hm, heq]
  -- 3. `o(ε)` vs `Ω(ε)` volume cancellation for every `δ_ω > 0`
  have hE_fin : volume E < ⊤ :=
    lt_of_le_of_lt
      (measure_mono (fun y hy => Metric.ball_subset_closedBall hy.1))
      (isCompact_closedBall (0 : Vec3) B.r).measure_lt_top
  have hvol_delta : ∀ δ_ω : ℝ, 0 < δ_ω →
      Real.sqrt c_gdet * (volume E).toReal ≤ (8 * C_N * C_h * r_a ^ 3 * K_vel) * δ_ω := by
    intro δ_ω hδ_pos
    -- Choose `τ_δ ∈ (0, T₁)` so `C.ω_area τ ≤ δ_ω` on `(0, τ_δ)`
    have hev_ω : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), C.ω_area τ < δ_ω :=
      C.hω_zero.eventually (Iio_mem_nhds hδ_pos)
    obtain ⟨δ_nhds, hδ_nhds_pos, hδ_nhds_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_ω
    let τ_δ : ℝ := min (T₁ / 2) (δ_nhds / 2)
    have hτ_δ_pos : 0 < τ_δ := lt_min (half_pos hT₁_pos) (half_pos hδ_nhds_pos)
    have hτ_δ_lt_T1 : τ_δ < T₁ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT₁_pos)
    have hτ_δ_T0 : τ_δ ∈ Set.Ioo 0 C.T₀ := ⟨hτ_δ_pos, lt_of_lt_of_le hτ_δ_lt_T1 hT₁_le⟩
    have hω_le_δ : ∀ τ ∈ Set.Ioo 0 τ_δ, C.ω_area τ ≤ δ_ω := by
      intro τ hτ
      have hdist : dist τ 0 < δ_nhds := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        have hle : τ_δ ≤ δ_nhds / 2 := min_le_right _ _
        linarith only [hτ.2, hle, hδ_nhds_pos]
      exact (hδ_nhds_prop ⟨hdist, hτ.1⟩).le
    have hA_τδ_pos : 0 < aMinPrim4 C τ_δ := hA_pos_on τ_δ hτ_δ_T0
    let ε : ℝ := min (M_k⁻¹ / 2) (aMinPrim4 C τ_δ / (2 * K_vel))
    have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hA_τδ_pos (by positivity))
    have hε_gap : ε < M_k⁻¹ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self (inv_pos.mpr hM_k_pos))
    have hKε_lt_Aδ : K_vel * ε < aMinPrim4 C τ_δ := by
      have hle : ε ≤ aMinPrim4 C τ_δ / (2 * K_vel) := min_le_right _ _
      calc K_vel * ε
          ≤ K_vel * (aMinPrim4 C τ_δ / (2 * K_vel)) :=
            mul_le_mul_of_nonneg_left hle hK_vel_pos.le
        _ = aMinPrim4 C τ_δ / 2 := by field_simp
        _ < aMinPrim4 C τ_δ := half_lt_self hA_τδ_pos
    -- Closed sublevel threshold `τ_* = sSup S_cl ∈ (0, τ_δ]` with `aMinPrim4 C τ_* ≤ K_vel * ε`
    let S_cl : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) τ_δ | aMinPrim4 C τ ≤ K_vel * ε}
    have hS_ne : S_cl.Nonempty :=
      ⟨0, ⟨le_rfl, hτ_δ_pos.le⟩, by rw [hA_zero]; positivity⟩
    have hS_closed : IsClosed S_cl :=
      isClosed_Icc.inter (isClosed_le hA_cont continuous_const)
    have hS_bdd : BddAbove S_cl := ⟨τ_δ, fun _ hτ => hτ.1.2⟩
    let τ_star : ℝ := sSup S_cl
    have hτ_star_mem : τ_star ∈ S_cl := hS_closed.csSup_mem hS_ne hS_bdd
    have hτ_star_le_δ : τ_star ≤ τ_δ := hτ_star_mem.1.2
    have hA_star_le : aMinPrim4 C τ_star ≤ K_vel * ε := hτ_star_mem.2
    -- Any `τ ∈ [0, T₁)` with `aMinPrim4 C τ < K_vel * ε` satisfies `τ < τ_star`
    have hlt_star_of_lt : ∀ τ : ℝ, 0 ≤ τ → aMinPrim4 C τ < K_vel * ε → τ < τ_star := by
      intro τ hτ_nn hA_lt
      have hτ_lt_δ : τ < τ_δ := by
        by_contra hnot
        have hδ_le : τ_δ ≤ τ := not_lt.mp hnot
        have hmono := hA_mono hδ_le
        linarith only [hA_lt, hKε_lt_Aδ, hmono]
      have hev_lt : ∀ᶠ ξ in 𝓝 τ, aMinPrim4 C ξ < K_vel * ε :=
        hA_cont.continuousAt.eventually (Iio_mem_nhds hA_lt)
      obtain ⟨r_n, hr_n_pos, hr_n_ball⟩ := Metric.mem_nhds_iff.mp hev_lt
      let ξ_up : ℝ := min ((τ + τ_δ) / 2) (τ + r_n / 2)
      have hτ_lt_ξ : τ < ξ_up := lt_min (by linarith only [hτ_lt_δ]) (by linarith only [hr_n_pos])
      have hξ_le_δ : ξ_up ≤ τ_δ := (min_le_left _ _).trans (by linarith only [hτ_lt_δ])
      have hξ_dist : dist ξ_up τ < r_n := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_lt_ξ)]
        have hle : ξ_up ≤ τ + r_n / 2 := min_le_right _ _
        linarith only [hle, hr_n_pos]
      have hξ_S : ξ_up ∈ S_cl :=
        ⟨⟨le_trans hτ_nn hτ_lt_ξ.le, hξ_le_δ⟩, (hr_n_ball hξ_dist).le⟩
      exact lt_of_lt_of_le hτ_lt_ξ (le_csSup hS_bdd hξ_S)
    have hτ_star_pos : 0 < τ_star :=
      hlt_star_of_lt 0 le_rfl (by rw [hA_zero]; positivity)
    -- Open 4-box `Box_z = (0, τ_star) × Cube(x₀, r_a)`
    let a_sp : Fin 3 → ℝ := fun i => x₀ i - r_a
    let b_sp : Fin 3 → ℝ := fun i => x₀ i + r_a
    let Cube3 : Set Vec3 := {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioo (a_sp i) (b_sp i)}
    let Box_z : Set Vec4 :=
      {z : Vec4 | z 0 ∈ Set.Ioo 0 τ_star ∧ spatialProj4 z ∈ Cube3}
    have hCube_open : IsOpen Cube3 := by
      have heq : Cube3 = ⋂ i : Fin 3,
          (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (a_sp i) (b_sp i) := by
        ext x; simp [Cube3]
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hBox_open : IsOpen Box_z :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
        (hCube_open.preimage (joinTimeSpatialCLE4.symm.continuous.snd))
    let U_tube : Set Vec4 := chartOverlapUnderGraphOpen4 hc0 B C.chart ∩ (Φ ⁻¹' Box_z)
    have hUtube_open : IsOpen U_tube :=
      hΦ_smooth.continuousOn.isOpen_inter_preimage hU_open hBox_open
    have hUtube_ug : U_tube ⊆ underGraphOpen4 B := fun _ hw => hw.1.1
    have hUtube_e2 : ∀ w ∈ U_tube,
        (pullbackChart4 hc0 B.c B.hc_atlas (underGraphDefaultPoint4 B)).symm w ∈ C.chart.source :=
      fun _ hw => hw.1.2
    have hslice : ∀ y ∈ E, ∀ t ∈ Set.Ioo (B.f y - ε) (B.f y),
        joinTimeSpatial4 t y ∈ U_tube := by
      intro y hy t ht
      rcases hy with ⟨hy_b, hgap, hy_i, hy_le, hy_S, hray_m, hy_tt⟩
      have ht_ico : t ∈ Set.Ico t₁ (B.f y) :=
        ⟨by linarith only [hgap, hε_gap, ht.1], ht.2⟩
      obtain ⟨hw_ov, hτ_m, hsp_m⟩ := hray_m t ht_ico
      have hA_bd := hray_bound y ⟨hy_b, hgap, hy_i, hy_le, hy_S, hray_m, hy_tt⟩ t ht_ico
      have hke_lt : K_vel * (B.f y - t) < K_vel * ε :=
        mul_lt_mul_of_pos_left (by linarith only [ht.1]) hK_vel_pos
      have hτ_lt_star : (Φ (joinTimeSpatial4 t y)) 0 < τ_star :=
        hlt_star_of_lt _ hτ_m.1.le (lt_of_le_of_lt hA_bd hke_lt)
      refine ⟨hw_ov, ⟨hτ_m.1, hτ_lt_star⟩, fun i => ?_⟩
      have hd : |spatialProj4 (Φ (joinTimeSpatial4 t y)) i - x₀ i| < r_a := by
        have h1 : |spatialProj4 (Φ (joinTimeSpatial4 t y)) i - x₀ i| ≤
            ‖spatialProj4 (Φ (joinTimeSpatial4 t y)) - x₀‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (spatialProj4 (Φ (joinTimeSpatial4 t y)) - x₀) i
        exact lt_of_le_of_lt h1 (Metric.mem_ball.mp hsp_m)
      rw [abs_lt] at hd
      dsimp only [a_sp, b_sp]
      exact ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
    have hlb := openTube_verticalSlice_volume_lower_bound4 B hUtube_open hUtube_ug
      (fun w hw => (hbox_coerc w hw).2.2.1) hslice
    have hcmp := openTube_chartVolume_compare4 hc0 B C.chart_mem hUtube_open hUtube_ug hUtube_e2
    have himg_sub : Φ '' U_tube ⊆ Box_z := by rintro _ ⟨w, hw, rfl⟩; exact hw.2
    have hCube_sub_K : Cube3 ⊆ K_sp := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_of_L2]
      have hr2_nn : 0 ≤ 2 * r_a := by positivity
      rw [← Real.sqrt_sq hr2_nn]
      apply Real.sqrt_le_sqrt
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hsq_i : ∀ i : Fin 3, (x i - x₀ i) ^ 2 ≤ r_a ^ 2 := by
        intro i
        have hxi := hx i
        dsimp [a_sp, b_sp] at hxi
        have habs : |x i - x₀ i| ≤ r_a :=
          abs_le.mpr ⟨by linarith only [hxi.1], by linarith only [hxi.2]⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hs0 := hsq_i 0; have hs1 := hsq_i 1; have hs2 := hsq_i 2
      have h4 : (2 * r_a) ^ 2 = 4 * r_a ^ 2 := by ring
      have hra2 : 0 ≤ r_a ^ 2 := sq_nonneg r_a
      linarith only [hs0, hs1, hs2, h4, hra2]
    -- Evaluate Tonelli upper bound on `Box_z`
    let c_pref : ℝ := C_N * C_h * δ_ω
    have hc_pref_nn : 0 ≤ c_pref := by dsimp [c_pref]; positivity
    have hpt_box : ∀ z ∈ Box_z,
        chartVolumeDensity g.toPseudoRiemannianMetric C.chart z ≤ c_pref * aMinExt4 C (z 0) := by
      intro z ⟨hz0, hzx⟩
      have hz0_δ : z 0 ∈ Set.Ioo 0 τ_δ := ⟨hz0.1, lt_of_lt_of_le hz0.2 hτ_star_le_δ⟩
      have hz0_T1 : z 0 ∈ Set.Ioo 0 T₁ := ⟨hz0.1, lt_trans hz0_δ.2 hτ_δ_lt_T1⟩
      have hz0_T0 : z 0 ∈ Set.Ioo 0 C.T₀ := ⟨hz0.1, lt_of_lt_of_le hz0_T1.2 hT₁_le⟩
      have ha_eq : aMinExt4 C (z 0) = C.a_min (z 0) := Set.indicator_of_mem hz0_T0 _
      rw [ha_eq]
      calc chartVolumeDensity g.toPseudoRiemannianMetric C.chart z
          ≤ C_N * C_h * C.a_min (z 0) * C.ω_area (z 0) := hdens_ub z hz0_T1 (hCube_sub_K hzx)
        _ ≤ C_N * C_h * C.a_min (z 0) * δ_ω :=
            mul_le_mul_of_nonneg_left (hω_le_δ (z 0) hz0_δ)
              (mul_nonneg (by positivity) (C.ha_pos (z 0) hz0_T0).le)
        _ = c_pref * C.a_min (z 0) := by dsimp [c_pref]; ring
    have ha_ext_meas : Measurable (fun τ : ℝ => ENNReal.ofReal (c_pref * aMinExt4 C τ)) := by
      have hind_m : Measurable (aMinExt4 C) := by
        have hcont : ContinuousOn C.a_min (Set.Ioo 0 C.T₀) := C.ha_cont
        have hgen : @Measurable ℝ ℝ inferInstance (borel ℝ) (aMinExt4 C) := by
          refine measurable_generateFrom fun U hU => ?_
          by_cases h0U : (0 : ℝ) ∈ U
          · have heq : (aMinExt4 C) ⁻¹' U =
                ((Set.Ioo 0 C.T₀)ᶜ) ∪ (Set.Ioo 0 C.T₀ ∩ (C.a_min ⁻¹' U)) := by
              ext ξ; by_cases hξ : ξ ∈ Set.Ioo 0 C.T₀ <;>
                simp [aMinExt4, hξ, h0U]
            rw [heq]
            exact measurableSet_Ioo.compl.union
              (hcont.isOpen_inter_preimage isOpen_Ioo hU).measurableSet
          · have heq : (aMinExt4 C) ⁻¹' U = Set.Ioo 0 C.T₀ ∩ (C.a_min ⁻¹' U) := by
              ext ξ; by_cases hξ : ξ ∈ Set.Ioo 0 C.T₀ <;>
                simp [aMinExt4, hξ, h0U]
            rw [heq]
            exact (hcont.isOpen_inter_preimage isOpen_Ioo hU).measurableSet
        simpa only [← BorelSpace.measurable_eq (α := ℝ)] using hgen
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul hind_m)
    have htonelli_box :
        (∫⁻ z in Box_z, ENNReal.ofReal (c_pref * aMinExt4 C (z 0)) ∂volume) =
          (∫⁻ τ in Set.Ioo 0 τ_star, ENNReal.ofReal (c_pref * aMinExt4 C τ) ∂volume) *
            volume Cube3 := by
      let f_τ : ℝ → ℝ≥0∞ :=
        (Set.Ioo 0 τ_star).indicator (fun τ => ENNReal.ofReal (c_pref * aMinExt4 C τ))
      let f_x : Vec3 → ℝ≥0∞ := Cube3.indicator 1
      have hf_τ_m : Measurable f_τ := ha_ext_meas.indicator measurableSet_Ioo
      have hf_x_m : Measurable f_x := measurable_const.indicator hCube_open.measurableSet
      let F_z : Vec4 → ℝ≥0∞ :=
        Box_z.indicator (fun z => ENNReal.ofReal (c_pref * aMinExt4 C (z 0)))
      have hFz_m : Measurable F_z :=
        (ha_ext_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).measurable).indicator
          hBox_open.measurableSet
      have hmp := measurePreserving_vec4EquivTimeSpatial4.symm
      rw [← lintegral_indicator hBox_open.measurableSet, ← hmp.lintegral_comp hFz_m]
      have hprod_eq : (F_z ∘ vec4EquivTimeSpatial4.symm) = fun p : ℝ × Vec3 => f_τ p.1 * f_x p.2 := by
        ext ⟨τ, x⟩
        dsimp only [Function.comp_apply, F_z, f_τ, f_x]
        rw [vec4EquivTimeSpatial4_symm_apply]
        have h0 : (joinTimeSpatial4 τ x) 0 = τ := rfl
        have hsp : spatialProj4 (joinTimeSpatial4 τ x) = x := by ext i; fin_cases i <;> rfl
        by_cases h1 : τ ∈ Set.Ioo 0 τ_star <;> by_cases h2 : x ∈ Cube3
        · have hb : joinTimeSpatial4 τ x ∈ Box_z := ⟨h0.symm ▸ h1, hsp.symm ▸ h2⟩
          simp [Set.indicator_of_mem hb, Set.indicator_of_mem h1, Set.indicator_of_mem h2, h0]
        · have hb : joinTimeSpatial4 τ x ∉ Box_z := fun h => h2 (hsp ▸ h.2)
          simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem h2]
        · have hb : joinTimeSpatial4 τ x ∉ Box_z := fun h => h1 (h0 ▸ h.1)
          simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem h1]
        · have hb : joinTimeSpatial4 τ x ∉ Box_z := fun h => h1 (h0 ▸ h.1)
          simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem h1]
      have hprod_pt : ∀ p : ℝ × Vec3,
          F_z (vec4EquivTimeSpatial4.symm p) = f_τ p.1 * f_x p.2 := congr_fun hprod_eq
      simp_rw [hprod_pt]
      rw [lintegral_prod_mul hf_τ_m.aemeasurable hf_x_m.aemeasurable,
        lintegral_indicator measurableSet_Ioo, lintegral_indicator_one hCube_open.measurableSet]
    have h1d_eval :
        (∫⁻ τ in Set.Ioo 0 τ_star, ENNReal.ofReal (c_pref * aMinExt4 C τ) ∂volume) =
          ENNReal.ofReal (c_pref * aMinPrim4 C τ_star) := by
      have hint_ioo : IntegrableOn (fun τ => c_pref * aMinExt4 C τ) (Set.Ioo 0 τ_star) volume :=
        ((ha_int_icc 0 τ_star).mono_set Set.Ioo_subset_Icc_self).const_mul c_pref
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Eventually.of_forall fun τ _ => mul_nonneg hc_pref_nn (ha_ext_bds τ).1)),
        MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ_star_pos.le]
      rfl
    have hCube_vol : volume Cube3 = ENNReal.ofReal (8 * r_a ^ 3) := by
      rw [volume_vec3_box_eq4 a_sp b_sp, Fin.prod_univ_three]
      dsimp [a_sp, b_sp]
      have he : ∀ i : Fin 3, x₀ i + r_a - (x₀ i - r_a) = 2 * r_a := fun _ => by ring
      rw [he 0, he 1, he 2,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hub : (∫⁻ z in Φ '' U_tube,
        ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric C.chart z) ∂volume) ≤
        ENNReal.ofReal (((8 * C_N * C_h * r_a ^ 3 * K_vel) * δ_ω) * ε) := by
      calc (∫⁻ z in Φ '' U_tube,
            ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric C.chart z) ∂volume)
          ≤ ∫⁻ z in Box_z,
              ENNReal.ofReal (chartVolumeDensity g.toPseudoRiemannianMetric C.chart z) ∂volume :=
            MeasureTheory.lintegral_mono_set himg_sub
        _ ≤ ∫⁻ z in Box_z, ENNReal.ofReal (c_pref * aMinExt4 C (z 0)) ∂volume :=
            setLIntegral_mono' hBox_open.measurableSet fun z hz =>
              ENNReal.ofReal_le_ofReal (hpt_box z hz)
        _ = ENNReal.ofReal (c_pref * aMinPrim4 C τ_star) * ENNReal.ofReal (8 * r_a ^ 3) := by
            rw [htonelli_box, h1d_eval, hCube_vol]
        _ = ENNReal.ofReal ((c_pref * aMinPrim4 C τ_star) * (8 * r_a ^ 3)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hc_pref_nn
              (by rw [← hA_zero]; exact hA_mono hτ_star_pos.le))]
        _ ≤ ENNReal.ofReal (((8 * C_N * C_h * r_a ^ 3 * K_vel) * δ_ω) * ε) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA_star_le hc_pref_nn)
              (by positivity : 0 ≤ 8 * r_a ^ 3)
            have heq : (c_pref * (K_vel * ε)) * (8 * r_a ^ 3) =
                ((8 * C_N * C_h * r_a ^ 3 * K_vel) * δ_ω) * ε := by
              dsimp [c_pref]; ring
            linarith only [hm, heq]
    have hall : ENNReal.ofReal (Real.sqrt c_gdet) * (ENNReal.ofReal ε * volume E) ≤
        ENNReal.ofReal (((8 * C_N * C_h * r_a ^ 3 * K_vel) * δ_ω) * ε) :=
      hlb.trans (hcmp.le.trans hub)
    have hlhs_eq : ENNReal.ofReal (Real.sqrt c_gdet) * (ENNReal.ofReal ε * volume E) =
        ENNReal.ofReal ((Real.sqrt c_gdet * (volume E).toReal) * ε) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hE_fin.ne]
      rw [← ENNReal.ofReal_mul hε_pos.le,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg c_gdet)]
      congr 1; ring
    rw [hlhs_eq] at hall
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hall
    exact le_of_mul_le_mul_right hreal hε_pos
  -- Send `δ_ω → 0⁺` to conclude `volume E = 0`
  have htoReal_zero : (volume E).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (volume E).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    have hlhs_pos : 0 < Real.sqrt c_gdet * (volume E).toReal :=
      mul_pos (Real.sqrt_pos.mpr hc_gdet) hpos
    let M_coeff : ℝ := 8 * C_N * C_h * r_a ^ 3 * K_vel + 1
    have hM_pos : 0 < M_coeff := by positivity
    let δ_pick : ℝ := (Real.sqrt c_gdet * (volume E).toReal) / (2 * M_coeff)
    have hδ_pick_pos : 0 < δ_pick := div_pos hlhs_pos (by positivity)
    have hbd := hvol_delta δ_pick hδ_pick_pos
    have hbd2 : (8 * C_N * C_h * r_a ^ 3 * K_vel) * δ_pick < M_coeff * δ_pick :=
      mul_lt_mul_of_pos_right (lt_add_one (8 * C_N * C_h * r_a ^ 3 * K_vel)) hδ_pick_pos
    have hbd3 : M_coeff * δ_pick = (Real.sqrt c_gdet * (volume E).toReal) / 2 := by
      dsimp [δ_pick]; field_simp
    linarith only [hbd, hbd2, hbd3, hlhs_pos]
  exact (ENNReal.toReal_eq_zero_iff (volume E)).mp htoReal_zero |>.resolve_right hE_fin.ne

open scoped Classical in
/-- **Part 1A — Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Sub-Ballistic Contracting Exit
Measure Zero**:
For every `(1 : ℝ≥0∞) ≤ s`, every 4D smooth time-oriented Lorentzian spacetime `(M, g, T)`, every
sub-ballistic contracting collar `C : SubBallisticContractingCollar4 g T`, every proper
`C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`, and every adapted Lipschitz under-graph future
boundary chart `B : UnderGraphBoundaryChart4 g T g_ext ι`,
`volume (subBallisticContractingExitSet4 B C) = 0`. -/
public theorem volume_subBallisticContractingExitSet4_eq_zero
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) ≤ s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T) :
    volume (subBallisticContractingExitSet4 B C) = 0 := by
  have hc0 : IsProperC0Extension4 g g_ext ι := h_ext.toProperC0
  have hae := ae_spatial_ray_extMetricDerivSum_integrable_of_one_le hs h_ext B
  let BadRays : Set Vec3 :=
    {y : Vec3 | ¬ (y ∈ Metric.ball (0 : Vec3) B.r →
      IntegrableOn (fun t : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 t y))
        (Set.Ioo (-B.ε₀) (B.f y)) (volume : Measure ℝ))}
  have hbad_zero : volume BadRays = 0 := ae_iff.mp hae
  let Idx := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℕ
  let pieceIdx : Idx → Set Vec3 := fun ⟨qt₁, qT₁, q0, q1, q2, qr, k⟩ =>
    if -B.ε₀ < (qt₁ : ℝ) ∧
        HasContractBoxBounds4 C (qT₁ : ℝ) (ratVec3 q0 q1 q2) (qr : ℝ) then
      contractPiece4 hc0 B C (qt₁ : ℝ) (qT₁ : ℝ) (ratVec3 q0 q1 q2) (qr : ℝ) k
    else ∅
  have hpiece_zero : ∀ idx : Idx, volume (pieceIdx idx) = 0 := by
    rintro ⟨qt₁, qT₁, q0, q1, q2, qr, k⟩
    dsimp only [pieceIdx]
    split_ifs with h
    · exact volume_contractPiece_eq_zero4 hc0 B C h.1 (ratVec3 q0 q1 q2) h.2 k
    · exact measure_empty
  have hunion_zero : volume (⋃ idx : Idx, pieceIdx idx) = 0 :=
    measure_iUnion_null hpiece_zero
  have hsub : subBallisticContractingExitSet4 B C ⊆ BadRays ∪ (⋃ idx : Idx, pieceIdx idx) := by
    intro y hy
    by_cases hbad : y ∈ BadRays
    · exact Or.inl hbad
    · right
      have hy_int : IntegrableOn
          (fun τ : ℝ => extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ y))
          (Set.Ioo (-B.ε₀) (B.f y)) volume :=
        (not_not.mp hbad) hy.1
      rcases hy with ⟨hy_ball, t₀, x_lim, γ_exit, ht₀_lo, ht₀_hi, hx_lim_U,
        hγ_mem, hτ_lim, hx_lim⟩
      let q_def := underGraphDefaultPoint4 B
      let cp := pullbackChart4 hc0 B.c B.hc_atlas q_def
      have hγ_eq_cp : ∀ s ∈ Set.Ico t₀ (B.f y),
          joinTimeSpatial4 s y ∈ underGraphOpen4 B ∧
          γ_exit s = cp.symm (joinTimeSpatial4 s y) := by
        intro s hs
        have hw_ug : joinTimeSpatial4 s y ∈ underGraphOpen4 B := by
          have hs_eq : spatialProj4 (joinTimeSpatial4 s y) = y := by ext j; fin_cases j <;> rfl
          have h0_eq : (joinTimeSpatial4 s y) 0 = s := rfl
          exact ⟨hs_eq.symm ▸ hy_ball, h0_eq.symm ▸ lt_of_lt_of_le ht₀_lo hs.1,
            by rw [h0_eq, hs_eq]; exact hs.2⟩
        have hw_cp : joinTimeSpatial4 s y ∈ cp.target := by
          have hw_eta : joinTimeSpatial4 ((joinTimeSpatial4 s y) 0)
              (spatialProj4 (joinTimeSpatial4 s y)) = joinTimeSpatial4 s y :=
            joinTimeSpatial4_eta_local _
          refine ⟨underGraphBox4_subset_target B (underGraphOpen4_subset_box B hw_ug), ?_⟩
          rw [Set.mem_preimage, ← hw_eta]
          exact B.hunder_range _ hw_ug.1 _ ⟨hw_ug.2.1, hw_ug.2.2⟩
        have hι_cp : ι (cp.symm (joinTimeSpatial4 s y)) = B.c.symm (joinTimeSpatial4 s y) :=
          pullbackChart4_symm_ι hc0 B.c B.hc_atlas q_def hw_cp
        exact ⟨hw_ug, hc0.injective ((hγ_mem s hs).2.trans hι_cp.symm)⟩
      -- Unpack `C.hlocal_bounds x_lim hx_lim_U` and pick rational parameters `(qT₁, q0, q1, q2, qr)`
      obtain ⟨r_loc, T_loc, c_N, C_N, c_h, C_h, M_sp,
          hr_loc, hT_loc, hc_N, hc_N_le, hc_h, hc_h_le,
          hball_sub_U, hM_cont, hM_nn, hM_int, hloc_bds⟩ :=
        C.hlocal_bounds x_lim hx_lim_U
      obtain ⟨qT₁, hqT₁_pos_rat, hqT₁_lt⟩ := exists_rat_btwn hT_loc.1
      have hqT₁_pos : (0 : ℝ) < (qT₁ : ℝ) := by exact_mod_cast hqT₁_pos_rat
      obtain ⟨qr, hqr_pos_rat, hqr_lt⟩ :=
        exists_rat_btwn (show (0 : ℝ) < r_loc / 4 by positivity)
      have hqr_pos : (0 : ℝ) < (qr : ℝ) := by exact_mod_cast hqr_pos_rat
      obtain ⟨q0, hq0_lo, hq0_hi⟩ := exists_rat_btwn
        (show x_lim 0 - (qr : ℝ) / 3 < x_lim 0 + (qr : ℝ) / 3 by linarith only [hqr_pos])
      obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn
        (show x_lim 1 - (qr : ℝ) / 3 < x_lim 1 + (qr : ℝ) / 3 by linarith only [hqr_pos])
      obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn
        (show x_lim 2 - (qr : ℝ) / 3 < x_lim 2 + (qr : ℝ) / 3 by linarith only [hqr_pos])
      have hx_in_ball : x_lim ∈ Metric.ball (ratVec3 q0 q1 q2) (qr : ℝ) := by
        rw [Metric.mem_ball]
        have hsq : dist x_lim (ratVec3 q0 q1 q2) ^ 2 < (qr : ℝ) ^ 2 := by
          rw [dist_eq_norm, PiLp.norm_eq_of_L2,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
            ratVec3_apply_zero, ratVec3_apply_one, ratVec3_apply_two]
          have hd0 : |x_lim 0 - (q0 : ℝ)| < (qr : ℝ) / 3 :=
            abs_lt.mpr ⟨by linarith only [hq0_hi], by linarith only [hq0_lo]⟩
          have hd1 : |x_lim 1 - (q1 : ℝ)| < (qr : ℝ) / 3 :=
            abs_lt.mpr ⟨by linarith only [hq1_hi], by linarith only [hq1_lo]⟩
          have hd2 : |x_lim 2 - (q2 : ℝ)| < (qr : ℝ) / 3 :=
            abs_lt.mpr ⟨by linarith only [hq2_hi], by linarith only [hq2_lo]⟩
          have hs0 : (x_lim 0 - (q0 : ℝ)) ^ 2 < ((qr : ℝ) / 3) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd0 (abs_nonneg _) two_ne_zero
          have hs1 : (x_lim 1 - (q1 : ℝ)) ^ 2 < ((qr : ℝ) / 3) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd1 (abs_nonneg _) two_ne_zero
          have hs2 : (x_lim 2 - (q2 : ℝ)) ^ 2 < ((qr : ℝ) / 3) ^ 2 := by
            rw [← sq_abs]; exact pow_lt_pow_left₀ hd2 (abs_nonneg _) two_ne_zero
          have hthird : 3 * ((qr : ℝ) / 3) ^ 2 < (qr : ℝ) ^ 2 := by
            have hq2 : 0 < (qr : ℝ) ^ 2 := sq_pos_of_pos hqr_pos
            have heq : 3 * ((qr : ℝ) / 3) ^ 2 = (qr : ℝ) ^ 2 / 3 := by ring
            linarith only [hq2, heq]
          linarith only [hs0, hs1, hs2, hthird]
        exact lt_of_pow_lt_pow_left₀ 2 hqr_pos.le hsq
      have hK_sub_ball : Metric.closedBall (ratVec3 q0 q1 q2) (2 * (qr : ℝ)) ⊆
          Metric.ball x_lim r_loc := by
        intro x hx
        rw [Metric.mem_closedBall] at hx
        rw [Metric.mem_ball]
        have hd_lim : dist (ratVec3 q0 q1 q2) x_lim < (qr : ℝ) := by
          rw [dist_comm]; exact Metric.mem_ball.mp hx_in_ball
        have htri := dist_triangle x (ratVec3 q0 q1 q2) x_lim
        linarith only [htri, hx, hd_lim, hqr_lt, hqr_pos]
      have hbox_q : HasContractBoxBounds4 C (qT₁ : ℝ) (ratVec3 q0 q1 q2) (qr : ℝ) := by
        have hIoo_sub : Set.Ioo (0 : ℝ) (qT₁ : ℝ) ⊆ Set.Ioo 0 T_loc :=
          Set.Ioo_subset_Ioo_right hqT₁_lt.le
        exact ⟨hqT₁_pos, hqT₁_lt.le.trans hT_loc.2, hqr_pos,
          hK_sub_ball.trans hball_sub_U,
          c_N, C_N, c_h, C_h, M_sp, hc_N, hc_N_le, hc_h, hc_h_le,
          hM_cont.mono hIoo_sub, fun τ hτ => hM_nn τ (hIoo_sub hτ),
          hM_int.mono_set hIoo_sub,
          fun τ hτ x hx => hloc_bds τ (hIoo_sub hτ) x (hK_sub_ball hx)⟩
      -- Extract uniform tail interval `[qt₁, B.f y)`
      have hev_τ : ∀ᶠ s in nhdsWithin (B.f y) (Set.Iio (B.f y)),
          (C.chart (γ_exit s)) 0 < (qT₁ : ℝ) :=
        hτ_lim.eventually (Iio_mem_nhds hqT₁_pos)
      have hev_x : ∀ᶠ s in nhdsWithin (B.f y) (Set.Iio (B.f y)),
          spatialProj4 (C.chart (γ_exit s)) ∈ Metric.ball (ratVec3 q0 q1 q2) (qr : ℝ) :=
        hx_lim.eventually (Metric.isOpen_ball.mem_nhds hx_in_ball)
      obtain ⟨δ, hδ_pos, hδ_tail⟩ := Metric.mem_nhdsWithin_iff.mp (hev_τ.and hev_x)
      obtain ⟨qt₁, hqt₁_lo, hqt₁_hi⟩ := exists_rat_btwn
        (show max t₀ (B.f y - δ) < B.f y from max_lt ht₀_hi (by linarith only [hδ_pos]))
      have ht₁_gt_t0 : t₀ < (qt₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hqt₁_lo
      have ht₁_gt_δ : B.f y - δ < (qt₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqt₁_lo
      have ht₁_gt_ε : -B.ε₀ < (qt₁ : ℝ) := lt_trans ht₀_lo ht₁_gt_t0
      let Φ := chartOverlapPhi4 hc0 B C.chart
      let S_sp := contractMomentumSum4 hc0 B C
      have hray_tail : ∀ s ∈ Set.Ico (qt₁ : ℝ) (B.f y),
          joinTimeSpatial4 s y ∈ chartOverlapUnderGraphOpen4 hc0 B C.chart ∧
          (Φ (joinTimeSpatial4 s y)) 0 = (C.chart (γ_exit s)) 0 ∧
          (Φ (joinTimeSpatial4 s y)) 0 ∈ Set.Ioo 0 (qT₁ : ℝ) ∧
          spatialProj4 (Φ (joinTimeSpatial4 s y)) ∈ Metric.ball (ratVec3 q0 q1 q2) (qr : ℝ) := by
        intro s hs
        have hs_t0 : s ∈ Set.Ico t₀ (B.f y) := ⟨(lt_of_lt_of_le ht₁_gt_t0 hs.1).le, hs.2⟩
        obtain ⟨hw_ug, hγ_cp⟩ := hγ_eq_cp s hs_t0
        have hsrc : γ_exit s ∈ C.chart.source := (hγ_mem s hs_t0).1
        have htgt : C.chart (γ_exit s) ∈ C.chart.target := C.chart.map_source hsrc
        rw [C.htarget] at htgt
        have hdist : dist s (B.f y) < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          linarith only [hs.1, ht₁_gt_δ]
        obtain ⟨hτ_lt_q, hx_in⟩ := hδ_tail ⟨hdist, hs.2⟩
        have hcp_src : cp.symm (joinTimeSpatial4 s y) ∈ C.chart.source := by
          rwa [← hγ_cp]
        have hΦ_eq : Φ (joinTimeSpatial4 s y) = C.chart (γ_exit s) := by
          dsimp [Φ, chartOverlapPhi4]; rw [← hγ_cp]
        exact ⟨⟨hw_ug, hcp_src⟩, congrArg (fun z : Vec4 => z 0) hΦ_eq,
          ⟨by rw [hΦ_eq]; exact htgt.1.1, by rw [hΦ_eq]; exact hτ_lt_q⟩,
          by rw [hΦ_eq]; exact hx_in⟩
      let I_sig : ℝ :=
        ∫ τ in Set.Ioo (-B.ε₀) (B.f y), extMetricDerivSum4 g_ext B.c (joinTimeSpatial4 τ y)
      obtain ⟨k, hk_gt⟩ := exists_nat_gt
        (max (B.f y - (qt₁ : ℝ))⁻¹ (max I_sig (S_sp (joinTimeSpatial4 (qt₁ : ℝ) y))))
      let M_k : ℝ := (k : ℝ) + 1
      have hmax_lt : max (B.f y - (qt₁ : ℝ))⁻¹
          (max I_sig (S_sp (joinTimeSpatial4 (qt₁ : ℝ) y))) < M_k :=
        lt_trans hk_gt (by dsimp [M_k]; linarith)
      have hgap_k : M_k⁻¹ ≤ B.f y - (qt₁ : ℝ) := by
        have hpos_diff : 0 < B.f y - (qt₁ : ℝ) := sub_pos.mpr hqt₁_hi
        have hinv_lt : (B.f y - (qt₁ : ℝ))⁻¹ < M_k :=
          lt_of_le_of_lt (le_max_left _ _) hmax_lt
        exact (inv_le_comm₀ (lt_trans (inv_pos.mpr hpos_diff) hinv_lt) hpos_diff).mpr hinv_lt.le
      have hIsig_le : I_sig ≤ M_k :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_lt.le
      have hS_init_le : S_sp (joinTimeSpatial4 (qt₁ : ℝ) y) ≤ M_k :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hmax_lt.le
      have hev_t1 : ∀ᶠ s in nhdsWithin (B.f y) (Set.Iio (B.f y)),
          s ∈ Set.Ico (qt₁ : ℝ) (B.f y) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hqt₁_hi), self_mem_nhdsWithin]
          with s hs1 hs2
        exact ⟨hs1.le, hs2⟩
      have hτ_tend_Φ : Tendsto (fun s => (Φ (joinTimeSpatial4 s y)) 0)
          (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds 0) :=
        hτ_lim.congr' (by filter_upwards [hev_t1] with s hs; exact (hray_tail s hs).2.1.symm)
      refine Set.mem_iUnion.mpr ⟨(qt₁, qT₁, q0, q1, q2, qr, k), ?_⟩
      have hcond : -B.ε₀ < (qt₁ : ℝ) ∧
          HasContractBoxBounds4 C (qT₁ : ℝ) (ratVec3 q0 q1 q2) (qr : ℝ) :=
        ⟨ht₁_gt_ε, hbox_q⟩
      dsimp only [pieceIdx]
      simp only [hcond]
      exact ⟨hy_ball, hgap_k, hy_int, hIsig_le, hS_init_le,
        fun s hs => ⟨(hray_tail s hs).1, (hray_tail s hs).2.2.1, (hray_tail s hs).2.2.2⟩,
        hτ_tend_Φ⟩
  exact measure_mono_null hsub (measure_union_null hbad_zero hunion_zero)

end ContractingExitMeasureZero

/-! ### 4. Global `(0, T₀) × ℝ³` Particle-Horizon Future & Time-Dual Past Inextendibility -/

section GlobalSubBallisticContractingInextendibility

/-- Type bridge from `ContinuousLorentzianMetric4` to `TruthMines.StrongCosmicCensorship`. -/
private def toSCMetric4_ms
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) :
    TruthMines.StrongCosmicCensorship.ContinuousLorentzianMetric4 M_ext where
  form := g_ext.form
  continuous_form := g_ext.continuous_form
  symmetric := g_ext.symmetric
  nondegenerate := g_ext.nondegenerate
  index_one := g_ext.index_one

/-- Type bridge from `TimeOrientation` to `TruthMines.StrongCosmicCensorship.TimeOrientation4`. -/
private def toSCTimeOrient4_ms
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g) :
    TruthMines.StrongCosmicCensorship.TimeOrientation4 g where
  vec := T.field
  continuous_vec := T.continuous
  timelike := T.timelike

private lemma toSCProperC0_ms
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι) :
    TruthMines.StrongCosmicCensorship.IsProperC0Extension4 g (toSCMetric4_ms g_ext) ι where
  smooth_emb := hc0.smooth_emb
  injective := hc0.injective
  isOpenMap := hc0.isOpenMap
  proper_range := hc0.proper_range
  isometry := hc0.isometry

private lemma joinTimeSpatial4_toSC_eq_ms (t : ℝ) (x : Vec3) :
    TruthMines.StrongCosmicCensorship.joinTimeSpatial4 t x = joinTimeSpatial4 t x := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · fin_cases i <;> rfl

private lemma spatialProj4_toSC_eq_ms (y : Vec4) :
    TruthMines.StrongCosmicCensorship.spatialProj4 y = spatialProj4 y := by
  ext i; fin_cases i <;> rfl

private lemma basisVec4_eq_bhu_ms (μ : Fin 4) :
    TruthMines.BlackHoleUniqueness.basisVec4 μ = basisVec4 μ := by
  ext a; fin_cases μ <;> fin_cases a <;>
    simp [TruthMines.BlackHoleUniqueness.basisVec4, basisVec4]

private lemma cMetricInChart4_toSC_eq_ms
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (c : OpenPartialHomeomorph M_ext Vec4)
    (y : Vec4) (a b : Fin 4) :
    TruthMines.StrongCosmicCensorship.cMetricInChart4 (toSCMetric4_ms g_ext) c y a b =
      cMetricInChart4 g_ext c y a b := by
  dsimp [TruthMines.StrongCosmicCensorship.cMetricInChart4, cMetricInChart4, toSCMetric4_ms]
  rw [basisVec4_eq_bhu_ms a, basisVec4_eq_bhu_ms b]

private lemma hasCompactCausalDiamonds4_of_globallyHyperbolic_ms
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T) :
    TruthMines.StrongCosmicCensorship.HasCompactCausalDiamonds4 g (toSCTimeOrient4_ms T) := by
  intro x₀ x₁
  have hcomp : IsCompact (T.causalDiamond x₀ x₁) := h_gh.compact_diamonds x₀ x₁
  refine hcomp.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ hcomp.isClosed
  rintro z ⟨β, hβ_sm, hβ0, hβ1, htime, t, ht, rfl⟩
  let piece : SmoothCurvePiece I₄ x₀ x₁ :=
    { start := 0
      finish := 1
      ordered := zero_lt_one
      curve := β
      start_eq := hβ0
      finish_eq := hβ1
      smooth := fun τ _ => hβ_sm.contMDiffAt }
  have hc : piece.IsFutureCausal T := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := htime τ hτ
    have h1' : g.form (β τ) (curveVelocity (I := I₄) β τ) (curveVelocity (I := I₄) β τ) < 0 := h1
    have h2' : g.form (β τ) (T.field (β τ)) (curveVelocity (I := I₄) β τ) < 0 := h2
    refine ⟨⟨h1'.le, h2'.le⟩, fun h0 => ?_⟩
    change curveVelocity (I := I₄) β τ = 0 at h0
    rw [h0] at h1'
    simp at h1'
  exact piece.causal_between hc ht

private lemma mem_sc_futureBoundary4_of_mem_futureBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {p_ext : M_ext} (hp : p_ext ∈ futureBoundary4 g T g_ext ι) :
    p_ext ∈ TruthMines.StrongCosmicCensorship.futureBoundary4 g
      (toSCTimeOrient4_ms T) (toSCMetric4_ms g_ext) ι := by
  rcases hp with ⟨hnot, γ, hsm, h1, htl, hfut⟩
  exact ⟨hnot, γ, hsm, h1, htl, hfut⟩

lemma norm_joinTimeSpatial4_le_add_ms (t : ℝ) (x : Vec3) :
    ‖joinTimeSpatial4 t x‖ ≤ |t| + ‖x‖ := by
  have hrhs : 0 ≤ |t| + ‖x‖ := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs]
  apply Real.sqrt_le_sqrt
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  have hx : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    Real.norm_eq_abs, sq_abs]
  change t ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (|t| + ‖x‖) ^ 2
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hprod : 0 ≤ 2 * |t| * ‖x‖ := by positivity
  nlinarith only [hx, ht2, hprod]

/-- Converts a `FirstExitGraphChart4` from `BoundaryChart.lean` directly into an
`UnderGraphBoundaryChart4 g T g_ext ι`. -/
private def underGraphBoundaryChart4_of_firstExitGraphChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {p_ext : M_ext}
    (F : TruthMines.StrongCosmicCensorship.FirstExitGraphChart4 g
      (toSCTimeOrient4_ms T) (toSCMetric4_ms g_ext) ι p_ext) :
    UnderGraphBoundaryChart4 g T g_ext ι :=
  let ε_B : ℝ := min F.τ₀ (F.R₀ / 4)
  let r_B : ℝ := min F.r (ε_B / 8)
  have hε_pos : 0 < ε_B := lt_min F.hτ₀_pos (by linarith only [F.hR₀_pos])
  have hr_pos : 0 < r_B := lt_min F.hr_pos (by linarith only [hε_pos])
  have hε_le_τ : ε_B ≤ F.τ₀ := min_le_left _ _
  have hε_le_R : ε_B ≤ F.R₀ / 4 := min_le_right _ _
  have hr_le_Fr : r_B ≤ F.r := min_le_left _ _
  have hr_le_ε : r_B ≤ ε_B / 8 := min_le_right _ _
  have hbox_ball : ∀ t ∈ Set.Icc (-ε_B) ε_B, ∀ x ∈ Metric.closedBall (0 : Vec3) r_B,
      joinTimeSpatial4 t x ∈ Metric.ball (0 : Vec4) F.R₀ := by
    intro t ht x hx
    rw [Metric.mem_ball, dist_zero_right]
    have ht_abs : |t| ≤ ε_B := abs_le.mpr ht
    have hx_norm : ‖x‖ ≤ r_B := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hle := norm_joinTimeSpatial4_le_add_ms t x
    linarith only [hle, ht_abs, hx_norm, hr_le_ε, hε_le_R, F.hR₀_pos]
  have hf_abs_le : ∀ x ∈ Metric.closedBall (0 : Vec3) r_B, |F.f x| ≤ ε_B / 4 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ r_B := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hlip : dist (F.f x) (F.f 0) ≤ (2 : ℝ) * dist x 0 := by
      simpa using F.hf_lip.dist_le_mul x 0
    rw [F.hf_zero, Real.dist_eq, sub_zero, dist_zero_right] at hlip
    linarith only [hlip, hx_norm, hr_le_ε]
  { c := F.c
    hc_atlas := F.hc_atlas
    ε₀ := ε_B
    r := r_B
    L_lip := 2
    f := F.f
    hε₀_pos := hε_pos
    hr_pos := hr_pos
    hf_lip := F.hf_lip
    hbox_target := fun t ht x hx => F.hball_target (hbox_ball t ht x hx)
    hf_bounds := fun x hx => by
      have habs := abs_le.mp (hf_abs_le x hx)
      exact ⟨by linarith only [habs.1, hε_pos], by linarith only [habs.2, hε_pos]⟩
    hunder_range := fun x hx t ht => by
      have hx_cb : x ∈ Metric.closedBall (0 : Vec3) r_B := Metric.ball_subset_closedBall hx
      have habs := abs_le.mp (hf_abs_le x hx_cb)
      have hx_lt : dist x 0 < F.r := lt_of_lt_of_le (Metric.mem_ball.mp hx) hr_le_Fr
      have hw_col : joinTimeSpatial4 t x ∈
          TruthMines.StrongCosmicCensorship.underGraphCollar4 F.f F.r (2 * F.τ₀) := by
        have hsp : TruthMines.StrongCosmicCensorship.spatialProj4 (joinTimeSpatial4 t x) = x := by
          rw [spatialProj4_toSC_eq_ms]; ext i; fin_cases i <;> rfl
        have h0 : (joinTimeSpatial4 t x) 0 = t := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hsp]; exact hx_lt
        · rw [hsp, h0]; linarith only [ht.1, habs.2, hε_le_τ, hε_pos]
        · rw [hsp, h0]; exact ht.2
      exact F.hU_range hw_col
    hgraph_exit := fun x hx => by
      have hx_cb : x ∈ Metric.closedBall (0 : Vec3) F.r :=
        Metric.closedBall_subset_closedBall hr_le_Fr (Metric.ball_subset_closedBall hx)
      have hex := (F.hgraph_exit x hx_cb).2
      rwa [joinTimeSpatial4_toSC_eq_ms] at hex
    hdt_timelike := fun t ht x hx => by
      have hnear := F.hM_near (joinTimeSpatial4 t x) (hbox_ball t ht x hx) 0 0
      rw [cMetricInChart4_toSC_eq_ms] at hnear
      have hm0 : TruthMines.StrongCosmicCensorship.minkowskiInvMat4 0 0 = -1 := rfl
      rw [hm0] at hnear
      linarith only [(abs_le.mp hnear).2]
    hdt_future := fun p hp_src hsp ht_lo ht_hi => by
      let w := F.c (ι p)
      have hsp_cb : spatialProj4 w ∈ Metric.closedBall (0 : Vec3) r_B :=
        Metric.ball_subset_closedBall hsp
      have habs := abs_le.mp (hf_abs_le (spatialProj4 w) hsp_cb)
      have hw_col : w ∈
          TruthMines.StrongCosmicCensorship.underGraphCollar4 F.f F.r (2 * F.τ₀) := by
        change dist (TruthMines.StrongCosmicCensorship.spatialProj4 w) 0 < F.r ∧
          F.f (TruthMines.StrongCosmicCensorship.spatialProj4 w) - 2 * F.τ₀ < w 0 ∧
          w 0 < F.f (TruthMines.StrongCosmicCensorship.spatialProj4 w)
        rw [spatialProj4_toSC_eq_ms]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hsp) hr_le_Fr,
          by linarith only [ht_lo, habs.2, hε_le_τ, hε_pos], ht_hi⟩
      have htc := F.hT_collar p hp_src hw_col
      dsimp [toSCMetric4_ms, toSCTimeOrient4_ms] at htc
      rwa [basisVec4_eq_bhu_ms 0] at htc }

/-- Every future timelike boundary point of a globally hyperbolic 4D spacetime admits an adapted
Lipschitz `UnderGraphBoundaryChart4`. -/
lemma exists_underGraphBoundaryChart4_of_mem_futureBoundary4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (hp_ext : p_ext ∈ futureBoundary4 g T g_ext ι) :
    Nonempty (UnderGraphBoundaryChart4 g T g_ext ι) := by
  obtain ⟨F⟩ := TruthMines.StrongCosmicCensorship.exists_firstExitGraphChart4
    (toSCProperC0_ms hc0) (hasCompactCausalDiamonds4_of_globallyHyperbolic_ms h_gh)
    (mem_sc_futureBoundary4_of_mem_futureBoundary4 hp_ext)
  exact ⟨underGraphBoundaryChart4_of_firstExitGraphChart4 F⟩

/-- Time-orientation cone positivity forces `∂_{w₀} τ(w) < 0` throughout the overlap
`chartOverlapUnderGraphOpen4 hc0 B C.chart`. -/
lemma pderiv4_zero_chartOverlapPhi0_lt_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T)
    {w : Vec4} (hw : w ∈ chartOverlapUnderGraphOpen4 hc0 B C.chart) :
    pderiv4 0 (fun r => chartOverlapPhi4 hc0 B C.chart r 0) w < 0 := by
  obtain ⟨hU_open, _, hΦ_sub, _, _, hΦ_smooth, _, _⟩ :=
    chartOverlapPhi4_properties hc0 B C.chart_mem
  let q_def := underGraphDefaultPoint4 B
  let cp := pullbackChart4 hc0 B.c B.hc_atlas q_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas hc0 B.c B.hc_atlas q_def
  have hw_cp : w ∈ cp.target := by
    have hw_eta : joinTimeSpatial4 (w 0) (spatialProj4 w) = w := joinTimeSpatial4_eta_local w
    refine ⟨underGraphBox4_subset_target B (underGraphOpen4_subset_box B hw.1), ?_⟩
    rw [Set.mem_preimage, ← hw_eta]
    exact B.hunder_range (spatialProj4 w) hw.1.1 (w 0) ⟨hw.1.2.1, hw.1.2.2⟩
  let q : M := cp.symm w
  have hps_cp : q ∈ cp.source := cp.map_target hw_cp
  have hps_C : q ∈ C.chart.source := hw.2
  let Φ := chartOverlapPhi4 hc0 B C.chart
  let z : Vec4 := Φ w
  have hz_tgt : z ∈ C.chart.target := C.chart.map_source hps_C
  have hsymm_z : C.chart.symm z = q := C.chart.left_inv hps_C
  have hfield_decomp :
      AtlasChart.field cp (basisVec4 0) q =
        ∑ α : Fin 4, pderiv4 0 (fun r => Φ r α) w •
          AtlasChart.field C.chart (basisVec4 α) q := by
    obtain ⟨Je, hJe⟩ := AtlasConnection.mvfderiv_chart_isInvertible C.chart C.chart_mem hps_C
    apply Je.injective
    change Je.toContinuousLinearMap (AtlasChart.field cp (basisVec4 0) q) =
      Je.toContinuousLinearMap (∑ α : Fin 4, pderiv4 0 (fun r => Φ r α) w •
        AtlasChart.field C.chart (basisVec4 α) q)
    rw [hJe, map_sum]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply, map_smul]
    have hpush_lhs : mfderiv I₄ I₄ C.chart q (AtlasChart.field cp (basisVec4 0) q) =
        fderiv ℝ Φ w (basisVec4 0) := by
      have hm1 : MDifferentiableAt I₄ I₄ cp.symm w :=
        (contMDiffAt_symm_of_mem_maximalAtlas hcp hw_cp).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt I₄ I₄ C.chart q :=
        (contMDiffAt_of_mem_maximalAtlas C.chart_mem hps_C).mdifferentiableAt (by simp)
      have hfld : AtlasChart.field cp (basisVec4 0) q =
          mfderiv I₄ I₄ cp.symm w (basisVec4 0) := by
        obtain ⟨Jcp, hJcp⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hps_cp
        apply Jcp.injective
        change Jcp.toContinuousLinearMap _ = Jcp.toContinuousLinearMap _
        rw [hJcp]
        unfold mvfderiv
        simp only [ContinuousLinearMap.comp_apply]
        congr 1
        rw [AtlasChart.push_field cp hcp (basisVec4 0) hps_cp]
        let v_t : TangentSpace I₄ w := basisVec4 0
        have hcomp_id := mfderiv_comp w
          ((contMDiffAt_of_mem_maximalAtlas hcp hps_cp).mdifferentiableAt (by simp)) hm1
        have hev_id : (cp ∘ cp.symm) =ᶠ[𝓝 w] (id : Vec4 → Vec4) := by
          filter_upwards [cp.open_target.mem_nhds hw_cp] with u hu
          exact cp.right_inv hu
        have hid_app : mfderiv I₄ I₄ (cp ∘ cp.symm) w v_t = v_t := by
          rw [hev_id.mfderiv_eq, mfderiv_id]; rfl
        exact hid_app.symm.trans (congrArg (fun L => L v_t) hcomp_id)
      rw [hfld]
      have hcomp := mfderiv_comp w hm2 hm1
      change (mfderiv I₄ I₄ C.chart q).comp (mfderiv I₄ I₄ cp.symm w) (basisVec4 0) = _
      rw [← hcomp, mfderiv_eq_fderiv]; rfl
    rw [hpush_lhs, Fin.sum_univ_four,
      AtlasChart.push_field C.chart C.chart_mem (basisVec4 0) hps_C,
      AtlasChart.push_field C.chart C.chart_mem (basisVec4 1) hps_C,
      AtlasChart.push_field C.chart C.chart_mem (basisVec4 2) hps_C,
      AtlasChart.push_field C.chart C.chart_mem (basisVec4 3) hps_C]
    change (fderiv ℝ Φ w) (basisVec4 0) =
      pderiv4 0 (fun r => Φ r 0) w • basisVec4 0 +
        pderiv4 0 (fun r => Φ r 1) w • basisVec4 1 +
        pderiv4 0 (fun r => Φ r 2) w • basisVec4 2 +
        pderiv4 0 (fun r => Φ r 3) w • basisVec4 3
    ext α
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_push : ∀ β : Fin 4, basisVec4 β α = if β = α then 1 else 0 := by
      intro β; fin_cases β <;> fin_cases α <;> simp [basisVec4_apply]
    rw [hb_push 0, hb_push 1, hb_push 2, hb_push 3]
    have hΦ_d : DifferentiableAt ℝ Φ w :=
      (hΦ_smooth.contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by simp)
    have hp := ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp w hΦ_d.hasFDerivAt).fderiv
    have hproj : (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ w (basisVec4 0)) =
        pderiv4 0 (fun r => Φ r α) w := by
      change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ w (basisVec4 0)) =
        fderiv ℝ (fun r => Φ r α) w (basisVec4 0)
      rw [← ContinuousLinearMap.comp_apply, ← hp]; rfl
    change (EuclideanSpace.proj (𝕜 := ℝ) α) (fderiv ℝ Φ w (basisVec4 0)) = _
    rw [hproj]
    fin_cases α <;> simp
  -- Same-cone negativity between `v_C = -e₀` and `v_B = AtlasChart.field cp (basisVec4 0) q`
  let e_C := fun μ : Fin 4 => AtlasChart.field C.chart (basisVec4 μ) q
  let v_C := -e_C 0
  let v_B := AtlasChart.field cp (basisVec4 0) q
  have hz_mem : z 0 ∈ Set.Ioo 0 C.T₀ ∧ spatialProj4 z ∈ C.U_sp := by
    rwa [C.htarget] at hz_tgt
  have hN_pos : 0 < C.N_lapse (z 0) (spatialProj4 z) := C.hN_pos (z 0) hz_mem.1 _ hz_mem.2
  have hmet := C.hmetric z hz_tgt
  dsimp only at hmet
  rw [hsymm_z] at hmet
  have hvC_tl : g.form q v_C v_C < 0 := by
    dsimp [v_C]
    rw [map_neg, map_neg, neg_apply, neg_neg, hmet.1]
    nlinarith only [hN_pos]
  have hT_vC : g.form q (T.field q) v_C < 0 := by
    have hfc := C.hfuture_crushing z hz_tgt
    dsimp only at hfc
    rwa [hsymm_z] at hfc
  have hι_q : ι q = B.c.symm w := pullbackChart4_symm_ι hc0 B.c B.hc_atlas q_def hw_cp
  have hw_box : w ∈ underGraphBox4 B := underGraphOpen4_subset_box B hw.1
  have hvB_tl : g.form q v_B v_B < 0 := by
    rw [← hc0.isometry q,
      mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q_def hps_cp (basisVec4 0)]
    have hw_sp_cb : spatialProj4 w ∈ Metric.closedBall (0 : Vec3) B.r :=
      Metric.ball_subset_closedBall hw.1.1
    have hfw := B.hf_bounds (spatialProj4 w) hw_sp_cb
    have hdt := B.hdt_timelike (w 0)
      ⟨hw.1.2.1.le, hw.1.2.2.le.trans (by linarith only [hfw.2, B.hε₀_pos])⟩
      (spatialProj4 w) hw_sp_cb
    rw [joinTimeSpatial4_eta_local w] at hdt
    dsimp [cMetricInChart4] at hdt
    rwa [hι_q]
  have hT_vB : g.form q (T.field q) v_B < 0 := by
    rw [← hc0.isometry q,
      mfderiv_ι_field_pullbackChart4 hc0 B.c B.hc_atlas q_def hps_cp (basisVec4 0)]
    have hw_bt : w ∈ B.c.target := underGraphBox4_subset_target B hw_box
    have hι_src : ι q ∈ B.c.source := by rw [hι_q]; exact B.c.map_target hw_bt
    have hc_ι : B.c (ι q) = w := by rw [hι_q]; exact B.c.right_inv hw_bt
    refine B.hdt_future q hι_src ?_ ?_ ?_
    · rw [hc_ι]; exact hw.1.1
    · rw [hc_ι]; exact hw.1.2.1
    · rw [hc_ι]; exact hw.1.2.2
  have hvC_vB_neg : g.form q v_C v_B < 0 :=
    timelike_causal_same_cone_neg g (T.timelike q) hvC_tl hvB_tl.le hT_vC hT_vB
  have hvC_vB_eval :
      g.form q v_C v_B =
        pderiv4 0 (fun r => Φ r 0) w * (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 := by
    dsimp [v_B]
    rw [hfield_decomp, map_sum, Fin.sum_univ_four]
    simp only [map_smul, smul_eq_mul]
    have h0 : g.form q v_C (e_C 0) = (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 := by
      dsimp [v_C]; rw [map_neg (g.form q), neg_apply, hmet.1, neg_neg]
    have hi : ∀ i : Fin 3, g.form q v_C (e_C i.succ) = 0 := by
      intro i; dsimp [v_C]; rw [map_neg (g.form q), neg_apply, hmet.2.1 i, neg_zero]
    change pderiv4 0 (fun r => Φ r 0) w * g.form q v_C (e_C 0) +
        pderiv4 0 (fun r => Φ r 1) w * g.form q v_C (e_C ((0 : Fin 3).succ)) +
        pderiv4 0 (fun r => Φ r 2) w * g.form q v_C (e_C ((1 : Fin 3).succ)) +
        pderiv4 0 (fun r => Φ r 3) w * g.form q v_C (e_C ((2 : Fin 3).succ)) = _
    rw [h0, hi 0, hi 1, hi 2]
    ring
  rw [hvC_vB_eval] at hvC_vB_neg
  have hN2_pos : 0 < (C.N_lapse (z 0) (spatialProj4 z)) ^ 2 := sq_pos_of_pos hN_pos
  nlinarith only [hvC_vB_neg, hN2_pos]

/-- On a global `(0, T₀) × ℝ³` sub-ballistic contracting spacetime
`IsGlobalSubBallisticContractingSpacetime4 C`, **every** vertical ray `y ∈ Metric.ball 0 B.r` of
any adapted `UnderGraphBoundaryChart4` converges to a finite spatial point `x_lim ∈ ℝ³` and
`τ → 0⁺`, hence belongs to `subBallisticContractingExitSet4 B C`. -/
lemma ball_subset_subBallisticContractingExitSet4_of_global
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : SubBallisticContractingCollar4 g T}
    (hglob : IsGlobalSubBallisticContractingSpacetime4 C)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hc0 : IsProperC0Extension4 g g_ext ι)
    (B : UnderGraphBoundaryChart4 g T g_ext ι) :
    Metric.ball (0 : Vec3) B.r ⊆ subBallisticContractingExitSet4 B C := by
  obtain ⟨c_glob, C_glob, hc_glob, hC_glob, hdrift⟩ := hglob.hglobal_drift
  obtain ⟨hU_open, _, _, _, _, hΦ_smooth, _, hpull⟩ := chartOverlapPhi4_properties hc0 B C.chart_mem
  let q_def := underGraphDefaultPoint4 B
  let cp := pullbackChart4 hc0 B.c B.hc_atlas q_def
  let Φ := chartOverlapPhi4 hc0 B C.chart
  intro y hy_ball
  have hy_cb : y ∈ Metric.closedBall (0 : Vec3) B.r := Metric.ball_subset_closedBall hy_ball
  have hfy_bds := B.hf_bounds y hy_cb
  let t₀ : ℝ := (-B.ε₀ + B.f y) / 2
  have ht₀_lo : -B.ε₀ < t₀ := by dsimp [t₀]; linarith only [B.hε₀_pos, hfy_bds.1]
  have ht₀_hi : t₀ < B.f y := by dsimp [t₀]; linarith only [B.hε₀_pos, hfy_bds.1]
  have hray_ov : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f y),
      joinTimeSpatial4 t y ∈ chartOverlapUnderGraphOpen4 hc0 B C.chart := by
    intro t ht
    have hsp : spatialProj4 (joinTimeSpatial4 t y) = y := by ext i; fin_cases i <;> rfl
    have h0 : (joinTimeSpatial4 t y) 0 = t := rfl
    have hug : joinTimeSpatial4 t y ∈ underGraphOpen4 B :=
      ⟨hsp.symm ▸ hy_ball, h0.symm ▸ ht.1, by rw [h0, hsp]; exact ht.2⟩
    refine ⟨hug, ?_⟩
    rw [Set.mem_preimage, hglob.hsource_univ]
    exact Set.mem_univ _
  let γ_exit : ℝ → M := fun t => cp.symm (joinTimeSpatial4 t y)
  have hγ_mem : ∀ t ∈ Set.Ico t₀ (B.f y),
      γ_exit t ∈ C.chart.source ∧ ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t y) := by
    intro t ht
    have ht_ioo : t ∈ Set.Ioo (-B.ε₀) (B.f y) := ⟨lt_of_lt_of_le ht₀_lo ht.1, ht.2⟩
    have hug : joinTimeSpatial4 t y ∈ underGraphOpen4 B := (hray_ov t ht_ioo).1
    have hcp_t : joinTimeSpatial4 t y ∈ cp.target := by
      have hw_eta : joinTimeSpatial4 ((joinTimeSpatial4 t y) 0)
          (spatialProj4 (joinTimeSpatial4 t y)) = joinTimeSpatial4 t y :=
        joinTimeSpatial4_eta_local _
      refine ⟨underGraphBox4_subset_target B (underGraphOpen4_subset_box B hug), ?_⟩
      rw [Set.mem_preimage, ← hw_eta]
      exact B.hunder_range _ hug.1 _ ⟨hug.2.1, hug.2.2⟩
    exact ⟨by rw [hglob.hsource_univ]; exact Set.mem_univ _,
      pullbackChart4_symm_ι hc0 B.c B.hc_atlas q_def hcp_t⟩
  -- Coordinate curves `τ_ray` and `x_ray` on `[t₀, B.f y)`
  let τ_ray : ℝ → ℝ := fun t => (Φ (joinTimeSpatial4 t y)) 0
  let x_ray : ℝ → Vec3 := fun t => spatialProj4 (Φ (joinTimeSpatial4 t y))
  let vel_μ : Fin 4 → ℝ → ℝ := fun μ t => pderiv4 0 (fun r => Φ r μ) (joinTimeSpatial4 t y)
  let x'_ray : ℝ → Vec3 := fun t => WithLp.toLp 2 (fun i : Fin 3 => vel_μ i.succ t)
  have hjoin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => joinTimeSpatial4 t y) := by
    have heq : (fun t : ℝ => joinTimeSpatial4 t y) =
        fun t : ℝ => joinTimeSpatial4 0 y + t • basisVec4 0 := by
      ext t μ; fin_cases μ <;> simp [joinTimeSpatial4, basisVec4_apply] <;> rfl
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hΦμ_cd : ∀ (μ : Fin 4) {t : ℝ}, t ∈ Set.Ioo (-B.ε₀) (B.f y) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun r => Φ r μ) (joinTimeSpatial4 t y) := by
    intro μ t ht
    have h1 := hΦ_smooth.contDiffAt (hU_open.mem_nhds (hray_ov t ht))
    exact (ContinuousLinearMap.contDiff (n := (⊤ : ℕ∞))
      (EuclideanSpace.proj (𝕜 := ℝ) μ)).contDiffAt.comp _ h1
  have hcoord_cd : ∀ (μ : Fin 4) {t : ℝ}, t ∈ Set.Ioo (-B.ε₀) (B.f y) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (Φ (joinTimeSpatial4 s y)) μ) t :=
    fun μ {t} ht => ContDiffAt.comp (g := fun r : Vec4 => Φ r μ)
      (f := fun s : ℝ => joinTimeSpatial4 s y) t (hΦμ_cd μ ht) hjoin_cd.contDiffAt
  have hcoord_hd : ∀ (μ : Fin 4) {t : ℝ}, t ∈ Set.Ioo (-B.ε₀) (B.f y) →
      HasDerivAt (fun s => (Φ (joinTimeSpatial4 s y)) μ) (vel_μ μ t) t :=
    fun μ {t} ht => hasDerivAt_comp_joinTimeSpatial4 y t
      ((hΦμ_cd μ ht).differentiableAt (by simp))
  have hτ_in : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f y), τ_ray t ∈ Set.Ioo 0 C.T₀ := by
    intro t ht
    have hps : γ_exit t ∈ C.chart.source := by rw [hglob.hsource_univ]; exact Set.mem_univ _
    have htgt : Φ (joinTimeSpatial4 t y) ∈ C.chart.target := C.chart.map_source hps
    rw [C.htarget] at htgt
    exact htgt.1
  have hτ'_neg : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f y), vel_μ 0 t < 0 :=
    fun t ht => pderiv4_zero_chartOverlapPhi0_lt_zero hc0 B C (hray_ov t ht)
  -- Radial velocity inequality from `g_w(∂_t, ∂_t) < 0` and `hglobal_drift`
  have hspeed_bound : ∀ t ∈ Set.Ioo (-B.ε₀) (B.f y),
      ‖x'_ray t‖ / Real.sqrt (1 + ‖x_ray t‖ ^ 2) ≤
        (C_glob / Real.sqrt c_glob) * ((-vel_μ 0 t) / C.a_min (τ_ray t)) := by
    intro t ht
    let w := joinTimeSpatial4 t y
    have hw_ov := hray_ov t ht
    have hps : γ_exit t ∈ C.chart.source := by rw [hglob.hsource_univ]; exact Set.mem_univ _
    have hz_tgt : Φ w ∈ C.chart.target := C.chart.map_source hps
    have hτ_mem : τ_ray t ∈ Set.Ioo 0 C.T₀ := hτ_in t ht
    have ha_pos : 0 < C.a_min (τ_ray t) := C.ha_pos _ hτ_mem
    have h00_pull := hpull w hw_ov 0 0
    rw [← chartGram_contractChart4 C hz_tgt] at h00_pull
    have h00_expand :
        ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 0 (fun r => Φ r α) w * G_contract C (Φ w) α β *
              pderiv4 0 (fun r => Φ r β) w =
          -(C.N_lapse (τ_ray t) (x_ray t)) ^ 2 * (vel_μ 0 t) ^ 2 +
            ∑ i : Fin 3, ∑ j : Fin 3,
              C.h_sp (τ_ray t) (x_ray t) i j * (x'_ray t i) * (x'_ray t j) := by
      have hsplit : ∀ f_sum : Fin 4 → ℝ,
          ∑ α : Fin 4, f_sum α = f_sum 0 + ∑ i : Fin 3, f_sum i.succ := Fin.sum_univ_succ
      rw [hsplit]
      simp only [hsplit, G_contract_zero_zero, G_contract_zero_succ, G_contract_succ_zero,
        G_contract_succ_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      change pderiv4 0 (fun r => Φ r 0) w * -(C.N_lapse (τ_ray t) (x_ray t)) ^ 2 *
          pderiv4 0 (fun r => Φ r 0) w +
          ∑ i : Fin 3, ∑ j : Fin 3,
            vel_μ i.succ t * C.h_sp (τ_ray t) (x_ray t) i j * vel_μ j.succ t = _
      have h1 : pderiv4 0 (fun r => Φ r 0) w * -(C.N_lapse (τ_ray t) (x_ray t)) ^ 2 *
          pderiv4 0 (fun r => Φ r 0) w =
          -(C.N_lapse (τ_ray t) (x_ray t)) ^ 2 * (vel_μ 0 t) ^ 2 := by
        dsimp [vel_μ]; ring
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change vel_μ i.succ t * C.h_sp (τ_ray t) (x_ray t) i j * vel_μ j.succ t =
        C.h_sp (τ_ray t) (x_ray t) i j * vel_μ i.succ t * vel_μ j.succ t
      ring
    rw [h00_expand] at h00_pull
    have hdt_neg : cMetricInChart4 g_ext B.c w 0 0 < 0 := by
      have hε2 : B.ε₀ / 2 ≤ B.ε₀ := by have h := B.hε₀_pos; linarith only [h]
      exact B.hdt_timelike t ⟨ht.1.le, ht.2.le.trans (hfy_bds.2.trans hε2)⟩ y hy_cb
    obtain ⟨hN_ub, hQ_lb⟩ := hdrift (τ_ray t) hτ_mem (x_ray t) (x'_ray t)
    have hN_pos : 0 < C.N_lapse (τ_ray t) (x_ray t) :=
      C.hN_pos _ hτ_mem _ (by rw [hglob.hU_univ]; exact Set.mem_univ _)
    have hQ_ub :
        ∑ i : Fin 3, ∑ j : Fin 3,
            C.h_sp (τ_ray t) (x_ray t) i j * (x'_ray t i) * (x'_ray t j) ≤
          C_glob ^ 2 * (-vel_μ 0 t) ^ 2 := by
      have hN2 : (C.N_lapse (τ_ray t) (x_ray t)) ^ 2 ≤ C_glob ^ 2 :=
        pow_le_pow_left₀ hN_pos.le hN_ub 2
      have hv2 : (vel_μ 0 t) ^ 2 = (-vel_μ 0 t) ^ 2 := by ring
      nlinarith only [h00_pull, hdt_neg, hN2, hv2]
    have hsq_ineq :
        (‖x'_ray t‖ / Real.sqrt (1 + ‖x_ray t‖ ^ 2)) ^ 2 ≤
          ((C_glob / Real.sqrt c_glob) * ((-vel_μ 0 t) / C.a_min (τ_ray t))) ^ 2 := by
      have h1p : 0 < 1 + ‖x_ray t‖ ^ 2 := by positivity
      rw [div_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt h1p.le, Real.sq_sqrt hc_glob.le]
      have hcomb := hQ_lb.trans hQ_ub
      rw [div_le_iff₀ h1p]
      have hdiv : c_glob * (C.a_min (τ_ray t)) ^ 2 * (‖x'_ray t‖ ^ 2 / (1 + ‖x_ray t‖ ^ 2)) ≤
          C_glob ^ 2 * (-vel_μ 0 t) ^ 2 := by
        have heq : c_glob * (C.a_min (τ_ray t)) ^ 2 * (‖x'_ray t‖ ^ 2 / (1 + ‖x_ray t‖ ^ 2)) =
            c_glob * (C.a_min (τ_ray t)) ^ 2 / (1 + ‖x_ray t‖ ^ 2) * ‖x'_ray t‖ ^ 2 := by ring
        rw [heq]; exact hcomb
      have hca_pos : 0 < c_glob * (C.a_min (τ_ray t)) ^ 2 := by positivity
      have hstep : ‖x'_ray t‖ ^ 2 / (1 + ‖x_ray t‖ ^ 2) ≤
          (C_glob ^ 2 / c_glob) * ((-vel_μ 0 t) ^ 2 / (C.a_min (τ_ray t)) ^ 2) := by
        have hrw : (C_glob ^ 2 / c_glob) * ((-vel_μ 0 t) ^ 2 / (C.a_min (τ_ray t)) ^ 2) =
            (C_glob ^ 2 * (-vel_μ 0 t) ^ 2) / (c_glob * (C.a_min (τ_ray t)) ^ 2) := by ring
        rw [hrw, le_div_iff₀' hca_pos]
        exact hdiv
      exact (div_le_iff₀ h1p).mp hstep
    have hneg_pos : 0 < -vel_μ 0 t := neg_pos.mpr (hτ'_neg t ht)
    have hlhs_nn : 0 ≤ ‖x'_ray t‖ / Real.sqrt (1 + ‖x_ray t‖ ^ 2) := by positivity
    have hrhs_nn : 0 ≤ (C_glob / Real.sqrt c_glob) * ((-vel_μ 0 t) / C.a_min (τ_ray t)) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_ineq
  -- Uniform radial bound `Real.sqrt (1 + ‖x_ray t‖ ^ 2) ≤ R_max` on `[t₀, B.f y)`
  let h_ph : ℝ → ℝ := fun ξ => (C.a_min ξ)⁻¹
  have hh_ph_cont : ContinuousOn h_ph (Set.Ioo 0 C.T₀) :=
    C.ha_cont.inv₀ fun ξ hξ => (C.ha_pos ξ hξ).ne'
  have hh_ph_nn : ∀ ξ ∈ Set.Ioo 0 C.T₀, 0 ≤ h_ph ξ :=
    fun ξ hξ => inv_nonneg.mpr (C.ha_pos ξ hξ).le
  let K_rad : ℝ := 2 * C_glob / Real.sqrt c_glob
  let I_ph : ℝ := ∫ ξ in Set.Ioo 0 C.T₀, h_ph ξ
  let L_rad : ℝ := Real.log (1 + ‖x_ray t₀‖ ^ 2) + K_rad * I_ph
  let R_max : ℝ := Real.exp (L_rad / 2) + 1
  have hR_max_pos : 0 < R_max := by dsimp [R_max]; positivity
  have hrad_bound : ∀ t ∈ Set.Ico t₀ (B.f y),
      Real.sqrt (1 + ‖x_ray t‖ ^ 2) ≤ R_max := by
    let Φ_rad : ℝ → ℝ := fun s =>
      Real.log (1 + ∑ i : Fin 3, (x_ray s i) ^ 2) +
        K_rad * (∫ ξ in (τ_ray t₀)..(τ_ray s), h_ph ξ)
    let Φ'_rad : ℝ → ℝ := fun s =>
      (2 * ∑ i : Fin 3, x_ray s i * vel_μ i.succ s) / (1 + ∑ i : Fin 3, (x_ray s i) ^ 2) +
        K_rad * (h_ph (τ_ray s) * vel_μ 0 s)
    have hnorm_x_eq : ∀ s : ℝ, ‖x_ray s‖ ^ 2 = ∑ i : Fin 3, (x_ray s i) ^ 2 := by
      intro s
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    have hΦ_hd : ∀ s ∈ Set.Ico t₀ (B.f y), HasDerivAt Φ_rad (Φ'_rad s) s := by
      intro s hs
      have hs_ioo : s ∈ Set.Ioo (-B.ε₀) (B.f y) := ⟨lt_of_lt_of_le ht₀_lo hs.1, hs.2⟩
      have hsum_hd : HasDerivAt (fun r => 1 + ∑ i : Fin 3, (x_ray r i) ^ 2)
          (2 * ∑ i : Fin 3, x_ray s i * vel_μ i.succ s) s := by
        have hi : ∀ i : Fin 3,
            HasDerivAt (fun r => (x_ray r i) ^ 2) (2 * (x_ray s i * vel_μ i.succ s)) s := by
          intro i
          have hd : HasDerivAt (fun r => x_ray r i) (vel_μ i.succ s) s := hcoord_hd i.succ hs_ioo
          exact (hd.pow 2).congr_deriv (by ring)
        have h1 := (hasDerivAt_const s (1 : ℝ)).add
          (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i)
        exact h1.congr_deriv (by rw [zero_add, Finset.mul_sum])
      have hpos_d : 1 + ∑ i : Fin 3, (x_ray s i) ^ 2 ≠ 0 := by
        rw [← hnorm_x_eq s]; positivity
      have hlog_hd := hsum_hd.log hpos_d
      have hτ_t0 : τ_ray t₀ ∈ Set.Ioo 0 C.T₀ := hτ_in t₀ ⟨ht₀_lo, ht₀_hi⟩
      have hτ_s : τ_ray s ∈ Set.Ioo 0 C.T₀ := hτ_in s hs_ioo
      have huIcc : Set.uIcc (τ_ray t₀) (τ_ray s) ⊆ Set.Ioo 0 C.T₀ := by
        intro r hr; rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le hτ_t0.1 h1, lt_of_le_of_lt h2 hτ_s.2⟩
        · exact ⟨lt_of_lt_of_le hτ_s.1 h1, lt_of_le_of_lt h2 hτ_t0.2⟩
      have hI_hd : HasDerivAt (fun r => ∫ ξ in (τ_ray t₀)..(τ_ray r), h_ph ξ)
          (h_ph (τ_ray s) * vel_μ 0 s) s :=
        (hasDerivAt_intervalIntegral_of_continuousOn_open4 isOpen_Ioo hh_ph_cont
          huIcc hτ_s).comp s (hcoord_hd 0 hs_ioo)
      exact hlog_hd.add (hI_hd.const_mul K_rad)
    have hΦ'_np : ∀ s ∈ Set.Ico t₀ (B.f y), Φ'_rad s ≤ 0 := by
      intro s hs
      have hs_ioo : s ∈ Set.Ioo (-B.ε₀) (B.f y) := ⟨lt_of_lt_of_le ht₀_lo hs.1, hs.2⟩
      have h1p : 0 < 1 + ‖x_ray s‖ ^ 2 := by positivity
      -- Cauchy-Schwarz in ℝ³: `∑ x_i v_i ≤ ‖x‖ * ‖v‖ ≤ √(1 + ‖x‖²) * ‖v‖`
      have hcs3 : (∑ i : Fin 3, x_ray s i * vel_μ i.succ s) ≤
          Real.sqrt (1 + ‖x_ray s‖ ^ 2) * ‖x'_ray s‖ := by
        have hsq : (∑ i : Fin 3, x_ray s i * vel_μ i.succ s) ^ 2 ≤
            (1 + ‖x_ray s‖ ^ 2) * ‖x'_ray s‖ ^ 2 := by
          rw [hnorm_x_eq s, PiLp.norm_sq_eq_of_L2]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (x_ray s 0 * vel_μ 1 s + x_ray s 1 * vel_μ 2 s + x_ray s 2 * vel_μ 3 s) ^ 2 ≤
            (1 + (x_ray s 0 ^ 2 + x_ray s 1 ^ 2 + x_ray s 2 ^ 2)) *
              (vel_μ 1 s ^ 2 + vel_μ 2 s ^ 2 + vel_μ 3 s ^ 2)
          have hid :
              (1 + (x_ray s 0 ^ 2 + x_ray s 1 ^ 2 + x_ray s 2 ^ 2)) *
                  (vel_μ 1 s ^ 2 + vel_μ 2 s ^ 2 + vel_μ 3 s ^ 2) -
                (x_ray s 0 * vel_μ 1 s + x_ray s 1 * vel_μ 2 s + x_ray s 2 * vel_μ 3 s) ^ 2 =
              (x_ray s 0 * vel_μ 2 s - x_ray s 1 * vel_μ 1 s) ^ 2 +
                (x_ray s 0 * vel_μ 3 s - x_ray s 2 * vel_μ 1 s) ^ 2 +
                (x_ray s 1 * vel_μ 3 s - x_ray s 2 * vel_μ 2 s) ^ 2 +
                vel_μ 1 s ^ 2 + vel_μ 2 s ^ 2 + vel_μ 3 s ^ 2 := by ring
          have hnn : 0 ≤
              (x_ray s 0 * vel_μ 2 s - x_ray s 1 * vel_μ 1 s) ^ 2 +
                (x_ray s 0 * vel_μ 3 s - x_ray s 2 * vel_μ 1 s) ^ 2 +
                (x_ray s 1 * vel_μ 3 s - x_ray s 2 * vel_μ 2 s) ^ 2 +
                vel_μ 1 s ^ 2 + vel_μ 2 s ^ 2 + vel_μ 3 s ^ 2 := by positivity
          linarith only [hid, hnn]
        have hrhs_nn : 0 ≤ Real.sqrt (1 + ‖x_ray s‖ ^ 2) * ‖x'_ray s‖ := by positivity
        have habs_le : |∑ i : Fin 3, x_ray s i * vel_μ i.succ s| ≤
            Real.sqrt (1 + ‖x_ray s‖ ^ 2) * ‖x'_ray s‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt h1p.le]
          exact hsq
        exact (le_abs_self _).trans habs_le
      have hterm1 :
          (2 * ∑ i : Fin 3, x_ray s i * vel_μ i.succ s) / (1 + ∑ i : Fin 3, (x_ray s i) ^ 2) ≤
            2 * (‖x'_ray s‖ / Real.sqrt (1 + ‖x_ray s‖ ^ 2)) := by
        rw [← hnorm_x_eq s]
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs3 zero_le_two) h1p.le
        have hsimp : (2 * (Real.sqrt (1 + ‖x_ray s‖ ^ 2) * ‖x'_ray s‖)) / (1 + ‖x_ray s‖ ^ 2) =
            2 * (‖x'_ray s‖ / Real.sqrt (1 + ‖x_ray s‖ ^ 2)) := by
          have hrt_pos : 0 < Real.sqrt (1 + ‖x_ray s‖ ^ 2) := Real.sqrt_pos.mpr h1p
          have hsq_rt : 1 + ‖x_ray s‖ ^ 2 = (Real.sqrt (1 + ‖x_ray s‖ ^ 2)) ^ 2 :=
            (Real.sq_sqrt h1p.le).symm
          conv_lhs => rw [hsq_rt]
          field_simp [hrt_pos.ne']
          rw [Real.sqrt_sq hrt_pos.le]
        rwa [hsimp] at hdiv
      have hsp := hspeed_bound s hs_ioo
      have heq_rhs : 2 * ((C_glob / Real.sqrt c_glob) * ((-vel_μ 0 s) / C.a_min (τ_ray s))) =
          -(K_rad * (h_ph (τ_ray s) * vel_μ 0 s)) := by
        dsimp [K_rad, h_ph]; ring
      dsimp [Φ'_rad]
      linarith only [hterm1, hsp, heq_rhs]
    intro t ht
    have hΦ_le : Φ_rad t ≤ Φ_rad t₀ :=
      le_of_hasDerivAt_nonpos4 ht.1
        (fun r hr => hΦ_hd r ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩)
        (fun r hr => hΦ'_np r ⟨hr.1.le, lt_trans hr.2 ht.2⟩)
    have hΦ_t0 : Φ_rad t₀ = Real.log (1 + ‖x_ray t₀‖ ^ 2) := by
      dsimp [Φ_rad]
      rw [← hnorm_x_eq t₀, intervalIntegral.integral_same, mul_zero, add_zero]
    -- Since `τ` is decreasing on `[t₀, t]`, `τ_ray t ≤ τ_ray t₀`
    have hτ_le_t0 : τ_ray t ≤ τ_ray t₀ :=
      le_of_hasDerivAt_nonpos4 ht.1
        (fun r hr => hcoord_hd 0 ⟨lt_of_lt_of_le ht₀_lo hr.1, lt_of_le_of_lt hr.2 ht.2⟩)
        (fun r hr => (hτ'_neg r ⟨lt_of_lt_of_le ht₀_lo hr.1.le, lt_trans hr.2 ht.2⟩).le)
    have hτ_t_in : τ_ray t ∈ Set.Ioo 0 C.T₀ := hτ_in t ⟨lt_of_lt_of_le ht₀_lo ht.1, ht.2⟩
    have hτ_0_in : τ_ray t₀ ∈ Set.Ioo 0 C.T₀ := hτ_in t₀ ⟨ht₀_lo, ht₀_hi⟩
    have hI_le : -(∫ ξ in (τ_ray t₀)..(τ_ray t), h_ph ξ) ≤ I_ph := by
      rw [intervalIntegral.integral_symm (τ_ray t) (τ_ray t₀), neg_neg,
        intervalIntegral.integral_of_le hτ_le_t0]
      have hsub : Set.Ioc (τ_ray t) (τ_ray t₀) ⊆ Set.Ioo 0 C.T₀ := fun ξ hξ =>
        ⟨lt_trans hτ_t_in.1 hξ.1, lt_of_le_of_lt hξ.2 hτ_0_in.2⟩
      exact setIntegral_mono_set C.ha_particle_horizon
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hh_ph_nn))
        hsub.eventuallyLE
    have hlog_le : Real.log (1 + ‖x_ray t‖ ^ 2) ≤ L_rad := by
      rw [hΦ_t0] at hΦ_le
      dsimp [Φ_rad] at hΦ_le
      rw [← hnorm_x_eq t] at hΦ_le
      have hK_nn : 0 ≤ K_rad := by dsimp [K_rad]; positivity
      have hmul := mul_le_mul_of_nonneg_left hI_le hK_nn
      dsimp [L_rad]
      linarith only [hΦ_le, hmul]
    have h1p : 0 < 1 + ‖x_ray t‖ ^ 2 := by positivity
    have hexp_le : 1 + ‖x_ray t‖ ^ 2 ≤ Real.exp L_rad := by
      rw [← Real.exp_log h1p]
      exact Real.exp_le_exp.mpr hlog_le
    have hrt_le : Real.sqrt (1 + ‖x_ray t‖ ^ 2) ≤ Real.exp (L_rad / 2) := by
      have heq : Real.exp L_rad = (Real.exp (L_rad / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq] at hexp_le
      simpa [Real.sqrt_sq (Real.exp_pos (L_rad / 2)).le] using Real.sqrt_le_sqrt hexp_le
    dsimp [R_max]
    linarith only [hrt_le]
  -- Reparametrize `[t₀, B.f y)` to `[1/2, 1)` to apply `tendsto_coord_of_integrable_speed_envelope`
  let Δt : ℝ := B.f y - t₀
  have hΔt_pos : 0 < Δt := sub_pos.mpr ht₀_hi
  let t_of_s : ℝ → ℝ := fun s => 2 * t₀ - B.f y + 2 * Δt * s
  have hts_mem : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, t_of_s s ∈ Set.Ico t₀ (B.f y) := by
    intro s hs
    dsimp [t_of_s, Δt]
    exact ⟨by nlinarith only [hs.1, hΔt_pos], by nlinarith only [hs.2, hΔt_pos]⟩
  have hts_cd : ContDiff ℝ (⊤ : ℕ∞) t_of_s :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hts_hd : ∀ s : ℝ, HasDerivAt t_of_s (2 * Δt) s := by
    intro s
    have h1 := (hasDerivAt_const s (2 * t₀ - B.f y)).add ((hasDerivAt_id s).const_mul (2 * Δt))
    exact h1.congr_deriv (by ring)
  let M_env : ℝ → ℝ := fun ξ => (R_max * C_glob / Real.sqrt c_glob) * (C.a_min ξ)⁻¹
  have hM_cont : ContinuousOn M_env (Set.Ioo 0 C.T₀) := continuousOn_const.mul hh_ph_cont
  have hM_int : IntegrableOn M_env (Set.Ioo 0 C.T₀) volume :=
    C.ha_particle_horizon.const_mul _
  have hM_nn : ∀ ξ ∈ Set.Ioo 0 C.T₀, 0 ≤ M_env ξ :=
    fun ξ hξ => mul_nonneg (by positivity) (hh_ph_nn ξ hξ)
  have hex_coord_lim : ∀ k : Fin 3,
      ∃ L_k : ℝ, Tendsto (fun t => x_ray t k)
        (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds L_k) := by
    intro k
    have hτs_cd : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) (τ_ray ∘ t_of_s) s := by
      intro s hs
      have ht_ioo : t_of_s s ∈ Set.Ioo (-B.ε₀) (B.f y) :=
        ⟨lt_of_lt_of_le ht₀_lo (hts_mem s hs).1, (hts_mem s hs).2⟩
      exact (hcoord_cd 0 ht_ioo).comp s hts_cd.contDiffAt
    have hxs_cd : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
        ContDiffAt ℝ (⊤ : ℕ∞) ((fun t => x_ray t k) ∘ t_of_s) s := by
      intro s hs
      have ht_ioo : t_of_s s ∈ Set.Ioo (-B.ε₀) (B.f y) :=
        ⟨lt_of_lt_of_le ht₀_lo (hts_mem s hs).1, (hts_mem s hs).2⟩
      exact (hcoord_cd k.succ ht_ioo).comp s hts_cd.contDiffAt
    have hτs_in : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, (τ_ray ∘ t_of_s) s ∈ Set.Ioo 0 C.T₀ :=
      fun s hs => hτ_in _ ⟨lt_of_lt_of_le ht₀_lo (hts_mem s hs).1, (hts_mem s hs).2⟩
    have hτs_hd : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasDerivAt (τ_ray ∘ t_of_s) (vel_μ 0 (t_of_s s) * (2 * Δt)) s :=
      fun s hs => (hcoord_hd 0 ⟨lt_of_lt_of_le ht₀_lo (hts_mem s hs).1, (hts_mem s hs).2⟩).comp
        s (hts_hd s)
    have hxs_hd : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasDerivAt ((fun t => x_ray t k) ∘ t_of_s) (vel_μ k.succ (t_of_s s) * (2 * Δt)) s :=
      fun s hs => (hcoord_hd k.succ
        ⟨lt_of_lt_of_le ht₀_lo (hts_mem s hs).1, (hts_mem s hs).2⟩).comp s (hts_hd s)
    have hτs_neg : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, deriv (τ_ray ∘ t_of_s) s < 0 := by
      intro s hs
      rw [(hτs_hd s hs).deriv]
      have hn := hτ'_neg _ ⟨lt_of_lt_of_le ht₀_lo (hts_mem s hs).1, (hts_mem s hs).2⟩
      nlinarith only [hn, hΔt_pos]
    have hxs_speed : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1,
        |deriv ((fun t => x_ray t k) ∘ t_of_s) s| ≤
          M_env ((τ_ray ∘ t_of_s) s) * (-deriv (τ_ray ∘ t_of_s) s) := by
      intro s hs
      rw [(hxs_hd s hs).deriv, (hτs_hd s hs).deriv, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Δt)]
      have ht_ico := hts_mem s hs
      have ht_ioo : t_of_s s ∈ Set.Ioo (-B.ε₀) (B.f y) :=
        ⟨lt_of_lt_of_le ht₀_lo ht_ico.1, ht_ico.2⟩
      have hk_le_norm : |vel_μ k.succ (t_of_s s)| ≤ ‖x'_ray (t_of_s s)‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x'_ray (t_of_s s)) k
      have hrt_pos : 0 < Real.sqrt (1 + ‖x_ray (t_of_s s)‖ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h1 := (div_le_iff₀ hrt_pos).mp (hspeed_bound (t_of_s s) ht_ioo)
      have hnp_vel : 0 < -vel_μ 0 (t_of_s s) := neg_pos.mpr (hτ'_neg (t_of_s s) ht_ioo)
      have ha_vel : 0 < C.a_min (τ_ray (t_of_s s)) := C.ha_pos _ (hτ_in _ ht_ioo)
      have h2 := mul_le_mul_of_nonneg_left (hrad_bound (t_of_s s) ht_ico)
        (mul_nonneg (div_nonneg hC_glob.le (Real.sqrt_nonneg c_glob))
          (div_nonneg hnp_vel.le ha_vel.le))
      have hvel_le : |vel_μ k.succ (t_of_s s)| ≤
          M_env (τ_ray (t_of_s s)) * (-vel_μ 0 (t_of_s s)) := by
        have heq : (C_glob / Real.sqrt c_glob) *
            ((-vel_μ 0 (t_of_s s)) / C.a_min (τ_ray (t_of_s s))) * R_max =
            M_env (τ_ray (t_of_s s)) * (-vel_μ 0 (t_of_s s)) := by
          dsimp [M_env]; ring
        have h2' : (C_glob / Real.sqrt c_glob) *
            ((-vel_μ 0 (t_of_s s)) / C.a_min (τ_ray (t_of_s s))) *
            Real.sqrt (1 + ‖x_ray (t_of_s s)‖ ^ 2) ≤
            M_env (τ_ray (t_of_s s)) * (-vel_μ 0 (t_of_s s)) := by
          rw [← heq]; linarith only [h2]
        exact hk_le_norm.trans (h1.trans h2')
      have hm := mul_le_mul_of_nonneg_right hvel_le (by positivity : 0 ≤ 2 * Δt)
      have hrw : M_env (τ_ray (t_of_s s)) * (-vel_μ 0 (t_of_s s)) * (2 * Δt) =
          M_env ((τ_ray ∘ t_of_s) s) * (-(vel_μ 0 (t_of_s s) * (2 * Δt))) := by
        dsimp [Function.comp]; ring
      rwa [hrw] at hm
    obtain ⟨L_k, hLk⟩ := tendsto_coord_of_integrable_speed_envelope C.hT₀_pos
      hM_cont hM_int hM_nn hτs_cd hxs_cd hτs_in hτs_neg hxs_speed
    refine ⟨L_k, ?_⟩
    let s_of_t : ℝ → ℝ := fun t => 1 - (B.f y - t) / (2 * Δt)
    have hs_tend : Tendsto s_of_t (nhdsWithin (B.f y) (Set.Iio (B.f y)))
        (nhdsWithin 1 (Set.Iio 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous s_of_t := by dsimp [s_of_t]; fun_prop
        have h1 : s_of_t (B.f y) = 1 := by dsimp [s_of_t]; simp
        rw [← h1]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change t < B.f y at ht
        have hpos : 0 < (B.f y - t) / (2 * Δt) := div_pos (sub_pos.mpr ht) (by positivity)
        change s_of_t t < 1
        dsimp [s_of_t]
        linarith only [hpos]
    have hinv_eq : ∀ t : ℝ, t_of_s (s_of_t t) = t := by
      intro t
      dsimp [t_of_s, s_of_t, Δt]
      field_simp [hΔt_pos.ne']
      ring
    exact (hLk.comp hs_tend).congr fun t => by dsimp [Function.comp]; rw [hinv_eq]
  choose L_vec hL_tend using hex_coord_lim
  let x_lim : Vec3 := WithLp.toLp 2 L_vec
  let e3 : Fin 3 → Vec3 := fun i => WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hvec3_decomp : ∀ v : Vec3, v = ∑ i : Fin 3, (v i) • e3 i := by
    intro v; ext j
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [e3]
  have hx_tend : Tendsto x_ray (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds x_lim) := by
    have hsum : Tendsto
        (fun t => ∑ i : Fin 3, (x_ray t i) • e3 i)
        (nhdsWithin (B.f y) (Set.Iio (B.f y)))
        (nhds (∑ i : Fin 3, (x_lim i) • e3 i)) :=
      tendsto_finsetSum _ fun i _ => (hL_tend i).smul_const _
    simpa only [← hvec3_decomp] using hsum
  -- Monotone decreasing limit `τ_ray t → τ_lim ∈ [0, τ_ray t₀]` and `τ_lim = 0`
  have hτ_anti : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Ioo t₀ (B.f y) → t₂ ∈ Set.Ioo t₀ (B.f y) →
      t₁ ≤ t₂ → τ_ray t₂ ≤ τ_ray t₁ := by
    intro t₁ t₂ ht₁ ht₂ hle
    exact le_of_hasDerivAt_nonpos4 hle
      (fun r hr => hcoord_hd 0 ⟨(lt_trans ht₀_lo ht₁.1).trans_le hr.1, lt_of_le_of_lt hr.2 ht₂.2⟩)
      (fun r hr => (hτ'_neg r ⟨(lt_trans ht₀_lo ht₁.1).trans_le hr.1.le, lt_trans hr.2 ht₂.2⟩).le)
  have hτ_bdd : BddBelow (τ_ray '' Set.Ioo t₀ (B.f y)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ_in t ⟨lt_trans ht₀_lo ht.1, ht.2⟩).1.le
  let τ_lim : ℝ := sInf (τ_ray '' Set.Ioo t₀ (B.f y))
  have hτ_tend_lim : Tendsto τ_ray (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds τ_lim) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_hi), self_mem_nhdsWithin]
        with t ht1 ht2
      exact lt_of_lt_of_le ha (csInf_le hτ_bdd ⟨t, ⟨ht1, ht2⟩, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁_lt⟩ :=
        (csInf_lt_iff hτ_bdd ((Set.nonempty_Ioo.mpr ht₀_hi).image τ_ray)).mp hb
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₁.2), self_mem_nhdsWithin]
        with t ht_gt ht_lt
      exact lt_of_le_of_lt (hτ_anti ht₁ ⟨lt_trans ht₁.1 ht_gt, ht_lt⟩ ht_gt.le) ht₁_lt
  have hτ_lim_nn : 0 ≤ τ_lim :=
    le_csInf ((Set.nonempty_Ioo.mpr ht₀_hi).image τ_ray) (by
      rintro _ ⟨t, ht, rfl⟩; exact (hτ_in t ⟨lt_trans ht₀_lo ht.1, ht.2⟩).1.le)
  have hτ_lim_lt_T0 : τ_lim < C.T₀ := by
    let t_mid : ℝ := (t₀ + B.f y) / 2
    have hmid : t_mid ∈ Set.Ioo t₀ (B.f y) :=
      ⟨by dsimp [t_mid]; linarith only [ht₀_hi], by dsimp [t_mid]; linarith only [ht₀_hi]⟩
    have hle : τ_lim ≤ τ_ray t_mid := csInf_le hτ_bdd ⟨t_mid, hmid, rfl⟩
    exact lt_of_le_of_lt hle (hτ_in t_mid ⟨lt_trans ht₀_lo hmid.1, hmid.2⟩).2
  have hτ_lim_zero : τ_lim = 0 := by
    by_contra hne
    have hτ_pos : 0 < τ_lim := lt_of_le_of_ne hτ_lim_nn (Ne.symm hne)
    let z_lim : Vec4 := joinTimeSpatial4 τ_lim x_lim
    have hz_lim_tgt : z_lim ∈ C.chart.target := by
      rw [C.htarget]
      have h0 : z_lim 0 = τ_lim := rfl
      have hsp : spatialProj4 z_lim = x_lim := by ext i; fin_cases i <;> rfl
      exact ⟨h0.symm ▸ ⟨hτ_pos, hτ_lim_lt_T0⟩, by rw [hsp, hglob.hU_univ]; exact Set.mem_univ _⟩
    let q_lim : M := C.chart.symm z_lim
    have hvec4_decomp : ∀ v : Vec4, v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
      intro v; ext ν
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases ν <;> simp [basisVec4_apply]
    have hz_tend : Tendsto (fun t => Φ (joinTimeSpatial4 t y))
        (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds z_lim) := by
      have hcoord_z : ∀ μ : Fin 4,
          Tendsto (fun t => (Φ (joinTimeSpatial4 t y)) μ)
            (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds (z_lim μ)) := by
        intro μ
        refine Fin.cases ?_ (fun i => ?_) μ
        · exact hτ_tend_lim
        · simpa [z_lim, joinTimeSpatial4, x_ray, spatialProj4] using hL_tend i
      have hsum : Tendsto
          (fun t => ∑ μ : Fin 4, ((Φ (joinTimeSpatial4 t y)) μ) • basisVec4 μ)
          (nhdsWithin (B.f y) (Set.Iio (B.f y)))
          (nhds (∑ μ : Fin 4, (z_lim μ) • basisVec4 μ)) :=
        tendsto_finsetSum _ fun μ _ => (hcoord_z μ).smul_const _
      simpa only [← hvec4_decomp] using hsum
    have hγ_tend : Tendsto γ_exit (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds q_lim) := by
      have hc_symm : ContinuousAt C.chart.symm z_lim :=
        C.chart.continuousOn_symm.continuousAt (C.chart.open_target.mem_nhds hz_lim_tgt)
      have hev_eq : (fun t => C.chart.symm (Φ (joinTimeSpatial4 t y))) =ᶠ[
          nhdsWithin (B.f y) (Set.Iio (B.f y))] γ_exit := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_hi), self_mem_nhdsWithin]
          with t ht1 ht2
        exact C.chart.left_inv (hγ_mem t ⟨ht1.le, ht2⟩).1
      exact (hc_symm.tendsto.comp hz_tend).congr' hev_eq
    have hι_tend1 : Tendsto (ι ∘ γ_exit) (nhdsWithin (B.f y) (Set.Iio (B.f y)))
        (nhds (ι q_lim)) :=
      hc0.smooth_emb.continuous.continuousAt.tendsto.comp hγ_tend
    have hfy_tgt : joinTimeSpatial4 (B.f y) y ∈ B.c.target :=
      B.hbox_target (B.f y)
        ⟨by linarith only [hfy_bds.1, B.hε₀_pos], by linarith only [hfy_bds.2, B.hε₀_pos]⟩
        y hy_cb
    have hι_tend2 : Tendsto (ι ∘ γ_exit) (nhdsWithin (B.f y) (Set.Iio (B.f y)))
        (nhds (B.c.symm (joinTimeSpatial4 (B.f y) y))) := by
      have hc_B : ContinuousAt B.c.symm (joinTimeSpatial4 (B.f y) y) :=
        B.c.continuousOn_symm.continuousAt (B.c.open_target.mem_nhds hfy_tgt)
      have hjoin_tend : Tendsto (fun t => joinTimeSpatial4 t y)
          (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds (joinTimeSpatial4 (B.f y) y)) :=
        hjoin_cd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev_ι : (fun t => B.c.symm (joinTimeSpatial4 t y)) =ᶠ[
          nhdsWithin (B.f y) (Set.Iio (B.f y))] (ι ∘ γ_exit) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_hi), self_mem_nhdsWithin]
          with t ht1 ht2
        exact ((hγ_mem t ⟨ht1.le, ht2⟩).2).symm
      exact (hc_B.tendsto.comp hjoin_tend).congr' hev_ι
    have : Filter.NeBot (nhdsWithin (B.f y) (Set.Iio (B.f y))) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    have heq_ext : B.c.symm (joinTimeSpatial4 (B.f y) y) = ι q_lim :=
      tendsto_nhds_unique hι_tend2 hι_tend1
    exact B.hgraph_exit y hy_ball ⟨q_lim, heq_ext.symm⟩
  rw [hτ_lim_zero] at hτ_tend_lim
  exact ⟨hy_ball, t₀, x_lim, γ_exit, ht₀_lo, ht₀_hi,
    by rw [hglob.hU_univ]; exact Set.mem_univ _,
    hγ_mem, hτ_tend_lim, hx_tend⟩

/-- **Primary Result 1b (Future Big Crunch):** On a globally hyperbolic 4D spacetime `(M, g, T)`
carrying `IsGlobalSubBallisticContractingSpacetime4 C`, `futureBoundary4 g T g_ext ι = ∅` for every
`1 ≤ s ≤ ∞` and every proper `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`. -/
theorem futureBoundary4_eq_empty_of_globalSubBallisticContracting
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : SubBallisticContractingCollar4 g T}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    (hglob : IsGlobalSubBallisticContractingSpacetime4 C)
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) ≤ s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι) :
    futureBoundary4 g T g_ext ι = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p_ext hp_ext
  obtain ⟨B⟩ := exists_underGraphBoundaryChart4_of_mem_futureBoundary4 h_gh h_ext.toProperC0 hp_ext
  have hsub := ball_subset_subBallisticContractingExitSet4_of_global hglob h_ext.toProperC0 B
  have hzero := volume_subBallisticContractingExitSet4_eq_zero hs h_ext B C
  have hball_zero : volume (Metric.ball (0 : Vec3) B.r) = 0 :=
    measure_mono_null hsub hzero
  have hball_pos : 0 < volume (Metric.ball (0 : Vec3) B.r) :=
    Metric.measure_ball_pos volume (0 : Vec3) B.hr_pos
  exact hball_pos.ne' hball_zero

/-- **Primary Result 1c (Time-Dual Past Big Bang):** On a globally hyperbolic 4D spacetime `(M, g, T)`
carrying `IsGlobalSubBallisticContractingSpacetime4 C`, `pastBoundary4 g T_past g_ext ι = ∅` for
every Big Bang time orientation `T_past` (`g(T_past, ∂_τ) < 0`), every `1 ≤ s ≤ ∞`, and every
proper `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`. -/
theorem pastBoundary4_eq_empty_of_globalSubBallisticContracting
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : SubBallisticContractingCollar4 g T}
    (h_gh : IsGloballyHyperbolicSpacetime4 g T)
    (hglob : IsGlobalSubBallisticContractingSpacetime4 C)
    {s : ℝ≥0∞} (hs : (1 : ℝ≥0∞) ≤ s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0W1pLocExtension4 s g g_ext ι)
    (T_past : TimeOrientation g)
    (hT_past : ∀ y ∈ C.chart.target,
      let q := C.chart.symm y
      g.form q (T_past.field q) (AtlasChart.field C.chart (basisVec4 0) q) < 0) :
    pastBoundary4 g T_past g_ext ι = ∅ := by
  by_contra hne
  have hpb_ne : (pastBoundary4 g T_past g_ext ι).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨p_ext, hp_rev⟩ :=
    nonempty_futureBoundary4_reverse_of_pastBoundary4 g T_past g_ext ι hpb_ne
  -- Double same-cone transitivity via `e_neg = -∂_τ` places `p_ext` in `futureBoundary4 g T g_ext ι`
  have hp_fut : p_ext ∈ futureBoundary4 g T g_ext ι := by
    rcases hp_rev with ⟨hp_not, γ, hγ_sm, hγ1, hγ_tl, hγ_rev⟩
    refine ⟨hp_not, γ, hγ_sm, hγ1, hγ_tl, fun r hr => ?_⟩
    obtain ⟨x, hx_eq, hrev_neg⟩ := hγ_rev r hr
    refine ⟨x, hx_eq, ?_⟩
    have hx_src : x ∈ C.chart.source := by rw [hglob.hsource_univ]; exact Set.mem_univ _
    let y := C.chart x
    have hy_tgt : y ∈ C.chart.target := C.chart.map_source hx_src
    have hsymm_y : C.chart.symm y = x := C.chart.left_inv hx_src
    have hy_mem : y 0 ∈ Set.Ioo 0 C.T₀ ∧ spatialProj4 y ∈ C.U_sp := by
      rwa [C.htarget] at hy_tgt
    let e_neg : TangentSpace I₄ x := -AtlasChart.field C.chart (basisVec4 0) x
    let u_e : TangentSpace I₄ (ι x) := mfderiv I₄ I₄ ι x e_neg
    let u_rev : TangentSpace I₄ (ι x) :=
      mfderiv I₄ I₄ ι x ((reverseTimeOrientation4 T_past).field x)
    let u_T : TangentSpace I₄ (ι x) := mfderiv I₄ I₄ ι x (T.field x)
    let v_γ : TangentSpace I₄ (ι x) := curveVelocity (I := I₄) γ r
    have hc0 := h_ext.toProperC0
    have hue_tl : g_ext.form (ι x) u_e u_e < 0 := by
      rw [hc0.isometry x e_neg e_neg]
      have hm := (C.hmetric y hy_tgt).1
      dsimp only at hm
      rw [hsymm_y] at hm
      dsimp [e_neg]
      rw [map_neg, map_neg, neg_apply, neg_neg, hm]
      have hNp := C.hN_pos (y 0) hy_mem.1 _ hy_mem.2
      nlinarith only [hNp]
    have hurev_tl : g_ext.form (ι x) u_rev u_rev < 0 := by
      rw [hc0.isometry x]
      exact (reverseTimeOrientation4 T_past).timelike x
    have huT_tl : g_ext.form (ι x) u_T u_T < 0 := by
      rw [hc0.isometry x]
      exact T.timelike x
    have hvγ_tl : g_ext.form (ι x) v_γ v_γ < 0 := by
      have htl := hγ_tl r ⟨hr.1, hr.2.le⟩
      rwa [← hx_eq] at htl
    have hrev_vγ : g_ext.form (ι x) u_rev v_γ < 0 := hrev_neg
    have hue_urev : g_ext.form (ι x) u_e u_rev < 0 := by
      rw [hc0.isometry x, g.symmetric x e_neg]
      dsimp [reverseTimeOrientation4, e_neg]
      rw [map_neg, map_neg, neg_apply, neg_neg]
      have hp := hT_past y hy_tgt
      dsimp only at hp
      rwa [hsymm_y] at hp
    have huT_ue : g_ext.form (ι x) u_T u_e < 0 := by
      rw [hc0.isometry x]
      have hfc := C.hfuture_crushing y hy_tgt
      dsimp only at hfc
      rwa [hsymm_y] at hfc
    have hue_vγ : g_ext.form (ι x) u_e v_γ < 0 :=
      TruthMines.StrongCosmicCensorship.continuousMetric_timelike_same_cone
        (toSCMetric4_ms g_ext) hue_tl hurev_tl hvγ_tl hue_urev hrev_vγ
    exact TruthMines.StrongCosmicCensorship.continuousMetric_timelike_same_cone
      (toSCMetric4_ms g_ext) huT_tl hue_tl hvγ_tl huT_ue hue_vγ
  have hemp := futureBoundary4_eq_empty_of_globalSubBallisticContracting h_gh hglob hs h_ext
  rw [hemp] at hp_fut
  exact hp_fut

end GlobalSubBallisticContractingInextendibility

end TruthMines.Results.MultiSectorBlackHoleInextendibility
