import TruthMines.YauMinimalHypersurfaceEigenvalue.CoareaSurfaceMeasureAndFirstEigenvalue
import TruthMines.YauMinimalHypersurfaceEigenvalue.MinimalHypersurfaceCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Intrinsic Coarea Riemannian Measure, Tangential Stokes, and True First Eigenvalue on `Σ^m ⊂ S^{m+1}`

Constructs from first principles on **every** closed connected embedded minimal hypersurface
`S : EmbeddedMinimalSphereHypersurface m` (`Σ^m ⊂ S^{m+1}`, `m ≥ 2`, requiring only `C²` regularity
of `S.Phi`):

1. **`minimalSurfaceRiemannianIntegral S : SurfaceIntegralFunctional S.carrier`**:
   - Defined as the `δ → 0⁺` tubular coarea limit of
     `∫_{S^{m+1}} χ̃_δ(Φ(p)) |∇^S Φ(p)| F(p) dσ_{S^{m+1}}(p)` on Tietze extensions `F ∈ C⁰(ℝ^{m+2})`,
     independent of the choice of ambient extension.
   - Proves positive volume `minimalSurfaceRiemannianIntegral_vol_pos` (`0 < ∫_S 1 dσ_S`),
     strict positivity and faithfulness `minimalSurfaceRiemannianIntegral_faithful`
     (`g ≥ 0 ∧ ∫_S g dσ_S = 0 ⟹ g ≡ 0`), and the intrinsic tangential Stokes theorem
     `minimalSurfaceRiemannianIntegral_stokes` (`∫_S div_S W dσ_S = 0` for every tangent `C¹`
     vector field `W` on any open neighborhood `U ⊇ S.carrierSet`, including `regularOpenSet S.Phi`).
2. **`trueFirstEigenvalue S : ℝ`**:
   - Defined intrinsically as the Rayleigh-Ritz variational infimum `sInf (rayleighQuotientSet S)`
     of `(∫_S |∇_S u|² dσ_S) / (∫_S u² dσ_S)` over mean-zero `C¹` functions `u` with `∫_S u² dσ_S > 0`.
   - Proves `0 ≤ trueFirstEigenvalue S`, `trueFirstEigenvalue S ≤ m` (via Takahashi's coordinate
     identity `Δ_S x_i + m x_i = 0`), and the unconditional Rayleigh-Ritz inequality
     `trueFirstEigenvalue S * ∫_S u² dσ_S ≤ ∫_S |∇_S u|² dσ_S` for every mean-zero `C¹` function `u`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Open-Cover Regularity Helpers and Carrier Continuity -/

lemma isClosed_unitSphereSet (d : ℕ) :
    IsClosed {y : Fin (d + 1) → ℝ | vecNormSq y = 1} :=
  isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2))
    continuous_const

lemma continuousOn_of_open_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U ⊆ U₁ ∪ U₂)
    {f : X → Y} (hf₁ : ContinuousOn f U₁) (hf₂ : ContinuousOn f U₂) :
    ContinuousOn f U := by
  intro x hx
  rcases hcov hx with hx₁ | hx₂
  · exact (hf₁.continuousAt (hU₁.mem_nhds hx₁)).continuousWithinAt
  · exact (hf₂.continuousAt (hU₂.mem_nhds hx₂)).continuousWithinAt

/-- Every `HasContPartialsOn U F gF` on an open set `U ⊆ ℝ^d` implies `ContinuousOn F U`
via the coordinate-step Mean Value Theorem `exists_coord_mvt_box`. -/
lemma HasContPartialsOn.continuousOn_of_isOpen {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {F : (Fin d → ℝ) → ℝ} {gF : (Fin d → ℝ) → Fin d → ℝ}
    (hF : HasContPartialsOn U F gF) :
    ContinuousOn F U := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hbox_sub : ∀ z : Fin d → ℝ, (∀ k : Fin d, |z k - x k| ≤ r) → z ∈ U := by
    intro z hz
    refine hball₀ ?_
    rw [Metric.mem_ball]
    have hdist_le : dist z x ≤ r :=
      (dist_pi_le_iff (le_of_lt hr_pos)).mpr (fun k => by simpa [Real.dist_eq] using hz k)
    exact lt_of_le_of_lt hdist_le (by dsimp [r]; linarith)
  let box : Set (Fin d → ℝ) := Set.pi Set.univ (fun k => Set.Icc (x k - r) (x k + r))
  have hbox_compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hbox_ne : box.Nonempty := ⟨x, fun k _ => ⟨by linarith, by linarith⟩⟩
  have hbox_in_U : box ⊆ U := by
    intro z hz
    exact hbox_sub z (fun k => abs_le.mpr ⟨by linarith [(hz k trivial).1],
      by linarith [(hz k trivial).2]⟩)
  have hM_ex : ∀ k : Fin d, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ z ∈ box, |gF z k| ≤ Mk := by
    intro k
    have hck : ContinuousOn (fun z => |gF z k|) box :=
      ((hF.grad_contOn k).mono hbox_in_U).abs
    obtain ⟨zk, hzk_mem, hzk_max⟩ := hbox_compact.exists_isMaxOn hbox_ne hck
    exact ⟨|gF zk k|, abs_nonneg _, fun z hz => hzk_max hz⟩
  choose Mk hMk using hM_ex
  let M : ℝ := (∑ k : Fin d, Mk k) + 1
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun k _ => (hMk k).1)) zero_lt_one
  intro ε hε
  let η : ℝ := min r (ε / M)
  refine ⟨η, lt_min hr_pos (div_pos hε hM_pos), fun {y} hy => ?_⟩
  have hy_r : dist y x < r := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_ε : dist y x < ε / M := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_coord : ∀ k : Fin d, |y k - x k| ≤ r := by
    intro k
    have hk := dist_le_pi_dist y x k
    rw [Real.dist_eq] at hk
    exact le_trans hk (le_of_lt hy_r)
  obtain ⟨ξ, hξ_box, _, hF_diff⟩ := exists_coord_mvt_box hF hbox_sub hy_coord
  rw [Real.dist_eq, hF_diff]
  have hξ_mem : ∀ k : Fin d, ξ k ∈ box := by
    intro k j _
    have hkj : |ξ k j - x j| ≤ r := le_trans (hξ_box k j) (hy_coord j)
    have hb := abs_le.mp hkj
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hsum_le :
      |∑ k : Fin d, gF (ξ k) k * (y k - x k)| ≤ (∑ k : Fin d, Mk k) * dist y x := by
    calc |∑ k : Fin d, gF (ξ k) k * (y k - x k)|
        ≤ ∑ k : Fin d, |gF (ξ k) k * (y k - x k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin d, |gF (ξ k) k| * |y k - x k| :=
          Finset.sum_congr rfl (fun k _ => abs_mul _ _)
      _ ≤ ∑ k : Fin d, Mk k * dist y x := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hk_dist : |y k - x k| ≤ dist y x := by
            simpa [Real.dist_eq] using dist_le_pi_dist y x k
          exact mul_le_mul ((hMk k).2 (ξ k) (hξ_mem k)) hk_dist (abs_nonneg _) (hMk k).1
      _ = (∑ k : Fin d, Mk k) * dist y x := (Finset.sum_mul _ _ _).symm
  calc |∑ k : Fin d, gF (ξ k) k * (y k - x k)|
      ≤ (∑ k : Fin d, Mk k) * dist y x := hsum_le
    _ ≤ M * dist y x :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hy_ε hM_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hM_pos)

/-- Restriction of any `ContinuousOn (regularOpenSet S.Phi)` function to `S.carrier` is `Continuous`. -/
lemma continuous_on_carrier_of_regularOpenSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {F : (Fin (m + 2) → ℝ) → ℝ} (hF : ContinuousOn F (regularOpenSet S.Phi)) :
    Continuous (fun p : S.carrier => F p.1) :=
  hF.comp_continuous continuous_subtype_val (fun p => S.hRegular p.1 p.2.1 p.2.2)

/-- Continuity of `tangentialDivExpr S.Phi DW` on `S.carrier` for any `C¹` ambient field `W`. -/
lemma continuous_tangentialDivExpr_on_carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    {DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ}
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet S.Phi) (fun y => W y i) (fun y j => DW y i j)) :
    Continuous (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1) := by
  have hP := (ambient_basic_hasContPartialsOn S.Phi).2.2.2
  refine continuous_on_carrier_of_regularOpenSet S
    (F := fun y => tangentialDivExpr S.Phi DW y) ?_
  unfold tangentialDivExpr
  exact continuousOn_finsetSum Finset.univ (fun i _ =>
    continuousOn_finsetSum Finset.univ (fun j _ =>
      (hP i j).1.mul ((hDW i).grad_contOn j)))

/-- Continuity of `vecNormSq (P ∇u)` on `S.carrier` for any `C¹` ambient function `u`. -/
lemma continuous_tangentialGradNormSq_on_carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {u : (Fin (m + 2) → ℝ) → ℝ} {du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du) :
    Continuous (fun p : S.carrier =>
      vecNormSq (fun i => ∑ j : Fin (m + 2),
        tangentialProjectorEntry S.Phi p.1 i j * du p.1 j)) := by
  have hP := (ambient_basic_hasContPartialsOn S.Phi).2.2.2
  refine continuous_on_carrier_of_regularOpenSet S
    (F := fun y => vecNormSq (fun i => ∑ j : Fin (m + 2),
      tangentialProjectorEntry S.Phi y i j * du y j)) ?_
  unfold vecNormSq
  exact continuousOn_finsetSum Finset.univ (fun i _ =>
    (continuousOn_finsetSum Finset.univ (fun j _ =>
      (hP i j).1.mul (hdu.grad_contOn j))).pow 2)

/-- Continuity of `minimalSurfaceLaplaceBeltrami S.Phi h` on `S.carrier` for `C²` `h`. -/
lemma continuous_laplaceBeltrami_on_carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (h : TwiceDiffAmbientFunction (m + 2)) :
    Continuous (fun p : S.carrier => minimalSurfaceLaplaceBeltrami S.Phi h p.1) := by
  have hB := ambient_basic_hasContPartialsOn S.Phi
  refine continuous_on_carrier_of_regularOpenSet S
    (F := fun y => minimalSurfaceLaplaceBeltrami S.Phi h y) ?_
  unfold minimalSurfaceLaplaceBeltrami
  have hnu := hB.2.2.1
  have hhh : ∀ i j : Fin (m + 2), ContinuousOn (fun y => h.hess y i j) (regularOpenSet S.Phi) :=
    fun i j => ((continuous_apply j).comp ((continuous_apply i).comp h.hess_continuous)).continuousOn
  have hhg : ∀ i : Fin (m + 2), ContinuousOn (fun y => h.grad y i) (regularOpenSet S.Phi) :=
    fun i => ((continuous_apply i).comp h.grad_continuous).continuousOn
  have hcoord : ∀ i : Fin (m + 2), ContinuousOn (fun y => y i) (regularOpenSet S.Phi) :=
    fun i => (continuous_apply i).continuousOn
  exact (((continuousOn_finsetSum Finset.univ (fun i _ => hhh i i)).sub
    (continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ =>
        ((hcoord i).mul (hhh i j)).mul (hcoord j))))).sub
    (continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ =>
        (((hnu i).1).mul (hhh i j)).mul ((hnu j).1))))).sub
    (continuousOn_const.mul
      (continuousOn_finsetSum Finset.univ (fun i _ => (hhg i).mul (hcoord i))))

/-- Constant ambient `C²` function `x ↦ 1` on `ℝ^d`. -/
def ambientConstOneFunction (d : ℕ) : TwiceDiffAmbientFunction d where
  val := fun _ => 1
  grad := fun _ _ => 0
  hess := fun _ _ _ => 0
  grad_continuous := continuous_const
  hess_continuous := continuous_const
  hess_symm := fun _ _ _ => rfl
  hasDerivAt_val := fun _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) 1
  hasDerivAt_grad := fun _ _ _ => by
    simp only [zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const (0 : ℝ) 0

/-- Open ambient neighborhood `regularOpenSet S.Phi ∪ {y | s₀ < |S.Phi.val y|}` covering
`UnitSphere (m + 1)` whenever `{p : UnitSphere (m + 1) | |S.Phi.val p.1| ≤ s₀} ⊆ Ω₁`. -/
lemma collarKernel_mul_hasContPartialsOn {m : ℕ}
    (Phi : TwiceDiffAmbientFunction (m + 2))
    {Ω₁ : Set (Fin (m + 2) → ℝ)} (hΩ₁ : IsOpen Ω₁)
    {s₀ : ℝ}
    {ψ ψ' : ℝ → ℝ} (hψ'_c : Continuous ψ') (hψ_d : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s)
    (hψ_zero : ∀ s : ℝ, s₀ ≤ |s| → ψ s = 0 ∧ ψ' s = 0)
    {H : (Fin (m + 2) → ℝ) → ℝ} {gH : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (hH_c : ContinuousOn H Ω₁) (hH_p : HasContPartialsOn Ω₁ H gH) :
    let Ω₂ : Set (Fin (m + 2) → ℝ) := {y | s₀ < |Phi.val y|}
    IsOpen (Ω₁ ∪ Ω₂) ∧
      ContinuousOn (fun y => ψ (Phi.val y) * H y) (Ω₁ ∪ Ω₂) ∧
      HasContPartialsOn (Ω₁ ∪ Ω₂) (fun y => ψ (Phi.val y) * H y)
        (fun y b => (ψ' (Phi.val y) * Phi.grad y b) * H y + ψ (Phi.val y) * gH y b) := by
  intro Ω₂
  have hΩ₂ : IsOpen Ω₂ := isOpen_lt continuous_const Phi.continuous_val.abs
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.mpr (fun s => (hψ_d s).continuousAt)
  have hψ_comp_c : Continuous (fun y : Fin (m + 2) → ℝ => ψ (Phi.val y)) :=
    hψ_cont.comp Phi.continuous_val
  have hψ_comp_p : HasContPartialsOn Ω₁ (fun y => ψ (Phi.val y))
      (fun y b => ψ' (Phi.val y) * Phi.grad y b) :=
    HasContPartialsOn.comp_real Phi.continuous_val.continuousOn
      (twiceDiff_val_hasContPartialsOn Phi Ω₁) hψ'_c hψ_d
  have hp₁ : HasContPartialsOn Ω₁ (fun y => ψ (Phi.val y) * H y)
      (fun y b => (ψ' (Phi.val y) * Phi.grad y b) * H y + ψ (Phi.val y) * gH y b) :=
    hψ_comp_p.mul hψ_comp_c.continuousOn hH_c hH_p
  have hp₂ : HasContPartialsOn Ω₂ (fun y => ψ (Phi.val y) * H y)
      (fun y b => (ψ' (Phi.val y) * Phi.grad y b) * H y + ψ (Phi.val y) * gH y b) := by
    refine (HasContPartialsOn.const Ω₂ 0).congr_open hΩ₂
      (fun y hy => ?_) (fun y hy b => ?_)
    · have hz := hψ_zero (Phi.val y) (le_of_lt hy)
      rw [hz.1, zero_mul]
    · have hz := hψ_zero (Phi.val y) (le_of_lt hy)
      rw [hz.1, hz.2]; ring
  have hp : HasContPartialsOn (Ω₁ ∪ Ω₂) (fun y => ψ (Phi.val y) * H y)
      (fun y b => (ψ' (Phi.val y) * Phi.grad y b) * H y + ψ (Phi.val y) * gH y b) :=
    HasContPartialsOn.of_open_cover hΩ₁ hΩ₂ (Set.Subset.refl _) hp₁ hp₂
  exact ⟨hΩ₁.union hΩ₂, hp.continuousOn_of_isOpen (hΩ₁.union hΩ₂), hp⟩

/-! ## Section 2: Tubular Coarea Integrals `coareaApprox` and Normal Stokes Cauchy Bound -/

/-- Pointwise tubular coarea integrand `χ̃_δ(Φ(p)) * |∇^S Φ(p)| * u(p)` on `S^{m+1}`. -/
noncomputable def coareaDensity {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (δ : ℝ) (u : (Fin (m + 2) → ℝ) → ℝ) (p : UnitSphere (m + 1)) : ℝ :=
  coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
    Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * u p.1

lemma continuous_coareaDensity {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {δ : ℝ} (hδ : 0 < δ) {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) :
    Continuous (coareaDensity S δ u) := by
  have hδ₀ : 0 < collarHalfWidth S := (collarHalfWidth_spec S).1
  have hc1 : Continuous (fun p : UnitSphere (m + 1) =>
      coareaBump (collarHalfWidth S) δ (S.Phi.val p.1)) :=
    (continuous_coareaBump hδ₀ hδ).comp (S.Phi.continuous_val.comp (continuous_unitSphere_val (m + 1)))
  have hc2 : Continuous (fun p : UnitSphere (m + 1) =>
      Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1))) :=
    Real.continuous_sqrt.comp
      ((continuous_sphereGradNormSq_ambient S.Phi).comp (continuous_unitSphere_val (m + 1)))
  have hc3 : Continuous (fun p : UnitSphere (m + 1) => u p.1) :=
    hu.comp (continuous_unitSphere_val (m + 1))
  exact pcont_mul (pcont_mul hc1 hc2) hc3

/-- Approximate surface integral `Ĩ_δ(u) = ∫_{S^{m+1}} χ̃_δ(Φ(p)) |∇^S Φ(p)| u(p) dσ_{S^{m+1}}`. -/
noncomputable def coareaApprox {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (δ : ℝ) (hδ : 0 < δ) (u : (Fin (m + 2) → ℝ) → ℝ) (hu : Continuous u) : ℝ :=
  (sphereRiemannianIntegral m).eval (coareaDensity S δ u) (continuous_coareaDensity S hδ hu)

lemma coareaApprox_nonneg {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {δ : ℝ} (hδ : 0 < δ) {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u)
    (hnn : ∀ p : UnitSphere (m + 1), 0 ≤ u p.1) :
    0 ≤ coareaApprox S δ hδ u hu :=
  (sphereRiemannianIntegral m).nonneg_of_pointwise _ (continuous_coareaDensity S hδ hu)
    (fun p => mul_nonneg
      (mul_nonneg (coareaBump_nonneg hδ _) (Real.sqrt_nonneg _)) (hnn p))

lemma coareaApprox_vol_pos {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < coareaApprox S δ hδ (fun _ => 1) (pcont_const 1) := by
  have hδ₀ : 0 < collarHalfWidth S := (collarHalfWidth_spec S).1
  obtain ⟨x₀, hx₀⟩ := S.hConnected.nonempty
  let p₀ : UnitSphere (m + 1) := ⟨x₀, hx₀.1⟩
  refine sphereRiemannianIntegral_pos_of_pos_at m
    (continuous_coareaDensity S hδ (pcont_const 1))
    (fun p => mul_nonneg (mul_nonneg (coareaBump_nonneg hδ _) (Real.sqrt_nonneg _)) zero_le_one)
    ⟨p₀, ?_⟩
  unfold coareaDensity
  have h0 : S.Phi.val p₀.1 = 0 := hx₀.2
  rw [h0, coareaBump_zero_val hδ₀]
  have hG : 0 < Real.sqrt (vecNormSq (sphereGradientVec S.Phi p₀.1)) :=
    Real.sqrt_pos.mpr (S.hRegular x₀ hx₀.1 hx₀.2)
  positivity

lemma coareaApprox_abs_sub_le {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {δ : ℝ} (hδ : 0 < δ)
    {u v : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v)
    {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ p : UnitSphere (m + 1), |u p.1 - v p.1| ≤ M) :
    |coareaApprox S δ hδ u hu - coareaApprox S δ hδ v hv| ≤
      M * coareaApprox S δ hδ (fun _ => 1) (pcont_const 1) := by
  unfold coareaApprox
  have hcu := continuous_coareaDensity S hδ hu
  have hcv := continuous_coareaDensity S hδ hv
  have hc1 := continuous_coareaDensity S hδ (pcont_const 1)
  rw [← (sphereRiemannianIntegral m).map_sub _ _ hcu hcv (hs := pcont_sub hcu hcv),
    ← (sphereRiemannianIntegral m).map_const_mul M _ hc1 (hcf := pcont_const_mul M hc1)]
  refine (sphereRiemannianIntegral m).abs_eval_le (pcont_sub hcu hcv) (pcont_const_mul M hc1)
    (fun p => ?_)
  have hw_nn : 0 ≤ coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
      Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) :=
    mul_nonneg (coareaBump_nonneg hδ _) (Real.sqrt_nonneg _)
  have hpt : coareaDensity S δ u p - coareaDensity S δ v p =
      (coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
        Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1))) * (u p.1 - v p.1) := by
    unfold coareaDensity; ring
  rw [hpt, abs_mul, abs_of_nonneg hw_nn]
  have hrhs : M * coareaDensity S δ (fun _ => 1) p =
      (coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
        Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1))) * M := by
    unfold coareaDensity; ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left (hbound p) hw_nn

/-- **Master Normal Coarea Stokes Comparison**:
For any `B : ℝ^{m+2} → ℝ` that is continuous on `ℝ^{m+2}` and `HasContPartialsOn (regularOpenSet S.Phi) B gB`:
1. If `|(div_{S^{m+1}}(B ν_Φ))(p)| ≤ M_B` on `{p ∈ S^{m+1} | |Φ(p)| ≤ δ₀}`, then for all `0 < ε ≤ δ`,
   `|Ĩ_δ(B) - Ĩ_ε(B)| ≤ (2 * δ₀² * M_B / g_min) * δ * Ĩ_δ(1)`.
2. If `0 ≤ B(p)` and `|(div_{S^{m+1}}(B ν_Φ))(p)| ≤ K_B * B(p)` on `{p ∈ S^{m+1} | |Φ(p)| ≤ δ₀}`,
   then for all `0 < ε ≤ δ`,
   `|Ĩ_δ(B) - Ĩ_ε(B)| ≤ (2 * δ₀² * K_B / g_min) * δ * Ĩ_δ(B)`. -/
lemma coareaApprox_normal_stokes_bounds {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {B : (Fin (m + 2) → ℝ) → ℝ} {gB : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (hBc : Continuous B) (hBp : HasContPartialsOn (regularOpenSet S.Phi) B gB)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    let δ₀ := collarHalfWidth S
    let g_min := collarGradMin S
    let hδ : 0 < δ := lt_of_lt_of_le hε hεδ
    let divRest : (Fin (m + 2) → ℝ) → ℝ := fun y =>
      ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
        (gB y b * sphereUnitNormalVec S.Phi y a + B y * ambientUnitNormalDeriv S.Phi y a b) *
          sphereProj y b a
    (∀ {M_B : ℝ}, 0 ≤ M_B →
      (∀ p : UnitSphere (m + 1), |S.Phi.val p.1| ≤ δ₀ → |divRest p.1| ≤ M_B) →
      |coareaApprox S δ hδ B hBc - coareaApprox S ε hε B hBc| ≤
        ((2 * δ₀ ^ 2 * M_B / g_min) * δ) * coareaApprox S δ hδ (fun _ => 1) (pcont_const 1)) ∧
    (∀ {K_B : ℝ}, 0 ≤ K_B →
      (∀ p : UnitSphere (m + 1), |S.Phi.val p.1| ≤ δ₀ →
        0 ≤ B p.1 ∧ |divRest p.1| ≤ K_B * B p.1) →
      |coareaApprox S δ hδ B hBc - coareaApprox S ε hε B hBc| ≤
        ((2 * δ₀ ^ 2 * K_B / g_min) * δ) * coareaApprox S δ hδ B hBc) := by
  intro δ₀ g_min hδ divRest
  obtain ⟨hδ₀_pos, _, hgmin_pos, hcollar⟩ := collarHalfWidth_spec S
  let U₁ := regularOpenSet S.Phi
  have hU₁ : IsOpen U₁ := isOpen_regularOpenSet S.Phi
  let U₂ : Set (Fin (m + 2) → ℝ) := {y | δ₀ < |S.Phi.val y|}
  let Ω := U₁ ∪ U₂
  have hcov_sp : ∀ p : UnitSphere (m + 1), p.1 ∈ Ω := by
    intro p
    by_cases hp : |S.Phi.val p.1| ≤ δ₀
    · exact Or.inl (hcollar p hp).1
    · rw [not_le] at hp; exact Or.inr hp
  let ψ : ℝ → ℝ := fun s => coareaSigmoid δ₀ δ s - coareaSigmoid δ₀ ε s
  let ψ' : ℝ → ℝ := fun s => coareaBump δ₀ δ s - coareaBump δ₀ ε s
  have hψ'_c : Continuous ψ' :=
    pcont_sub (continuous_coareaBump hδ₀_pos hδ) (continuous_coareaBump hδ₀_pos hε)
  have hψ_d : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s :=
    fun s => phd_sub (hasDerivAt_coareaSigmoid hδ₀_pos hδ s) (hasDerivAt_coareaSigmoid hδ₀_pos hε s)
  have hψ_zero : ∀ s : ℝ, δ₀ ≤ |s| → ψ s = 0 ∧ ψ' s = 0 := by
    intro s hs
    refine ⟨coareaSigmoid_sub_eq_zero_of_ge hδ₀_pos hs, ?_⟩
    dsimp [ψ']; rw [coareaBump_eq_zero_of_ge hs, coareaBump_eq_zero_of_ge hs, sub_self]
  have hnu := (ambient_basic_hasContPartialsOn S.Phi).2.2.1
  let H : Fin (m + 2) → (Fin (m + 2) → ℝ) → ℝ :=
    fun a y => B y * sphereUnitNormalVec S.Phi y a
  let gH : Fin (m + 2) → (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
    fun a y b => gB y b * sphereUnitNormalVec S.Phi y a + B y * ambientUnitNormalDeriv S.Phi y a b
  have hH_reg : ∀ a : Fin (m + 2), ContinuousOn (H a) U₁ ∧ HasContPartialsOn U₁ (H a) (gH a) :=
    fun a => ⟨hBc.continuousOn.mul (hnu a).1, hBp.mul hBc.continuousOn (hnu a).1 (hnu a).2⟩
  let N : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
    fun y a => ψ (S.Phi.val y) * H a y
  let DN : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b => (ψ' (S.Phi.val y) * S.Phi.grad y b) * H a y + ψ (S.Phi.val y) * gH a y b
  have hN_glued : ∀ a : Fin (m + 2),
      IsOpen Ω ∧ ContinuousOn (fun y => N y a) Ω ∧
        HasContPartialsOn Ω (fun y => N y a) (fun y b => DN y a b) :=
    fun a => collarKernel_mul_hasContPartialsOn S.Phi hU₁ hψ'_c hψ_d hψ_zero (hH_reg a).1 (hH_reg a).2
  have hΩ_open : IsOpen Ω := (hN_glued 0).1
  have hN_cont : ∀ a : Fin (m + 2), ContinuousOn (fun y => N y a) Ω := fun a => (hN_glued a).2.1
  have hN_part : ∀ a : Fin (m + 2), HasContPartialsOn Ω (fun y => N y a) (fun y b => DN y a b) :=
    fun a => (hN_glued a).2.2
  have hN_tan : ∀ p : UnitSphere (m + 1), (∑ a : Fin (m + 2), N p.1 a * p.1 a) = 0 := by
    intro p
    by_cases hp : |S.Phi.val p.1| < δ₀
    · have hreg : 0 < vecNormSq (sphereGradientVec S.Phi p.1) := (hcollar p (le_of_lt hp)).1
      have horth := (sphereUnitNormal_normSq_and_orth S.Phi p.2 hreg).2
      have hpt : ∀ a : Fin (m + 2),
          N p.1 a * p.1 a = (ψ (S.Phi.val p.1) * B p.1) * (sphereUnitNormalVec S.Phi p.1 a * p.1 a) :=
        fun _ => by dsimp [N, H]; ring
      simp_rw [hpt]
      rw [← Finset.mul_sum]
      change (ψ (S.Phi.val p.1) * B p.1) * vecDot (sphereUnitNormalVec S.Phi p.1) p.1 = 0
      rw [horth, mul_zero]
    · rw [not_lt] at hp
      have hz := (hψ_zero (S.Phi.val p.1) hp).1
      refine Finset.sum_eq_zero (fun a _ => ?_)
      dsimp [N]; rw [hz, zero_mul, zero_mul]
  have hstokes := sphereRiemannianIntegral_stokes m hΩ_open hcov_sp hN_cont hN_part hN_tan
  have hc_δ := continuous_coareaDensity S hδ hBc
  have hc_ε := continuous_coareaDensity S hε hBc
  have hc_div := continuous_sphereDiv hcov_sp hN_part
  have hdiff_int :
      coareaApprox S δ hδ B hBc - coareaApprox S ε hε B hBc =
        (sphereRiemannianIntegral m).eval
          (fun p => (coareaDensity S δ B p - coareaDensity S ε B p) - sphereDiv DN p.1)
          (pcont_sub (pcont_sub hc_δ hc_ε) hc_div) := by
    unfold coareaApprox
    have h1 := (sphereRiemannianIntegral m).map_sub _ _ hc_δ hc_ε (hs := pcont_sub hc_δ hc_ε)
    have h2 := (sphereRiemannianIntegral m).map_sub _ _ (pcont_sub hc_δ hc_ε) hc_div
      (hs := pcont_sub (pcont_sub hc_δ hc_ε) hc_div)
    linarith [hstokes]
  have hpt_ident :
      ∀ p : UnitSphere (m + 1),
        (coareaDensity S δ B p - coareaDensity S ε B p) - sphereDiv DN p.1 =
          if |S.Phi.val p.1| ≤ δ₀ then -ψ (S.Phi.val p.1) * divRest p.1 else 0 := by
    intro p
    by_cases hp : |S.Phi.val p.1| ≤ δ₀
    · rw [if_pos hp]
      have hreg : 0 < vecNormSq (sphereGradientVec S.Phi p.1) := (hcollar p hp).1
      have hnorm_id := pointwise_coarea_normal_div_eq S.Phi p.2 hreg (B p.1) (gB p.1)
        (ψ (S.Phi.val p.1)) (ψ' (S.Phi.val p.1))
      have hDN_eq : sphereDiv DN p.1 =
          ψ' (S.Phi.val p.1) * Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * B p.1 +
            ψ (S.Phi.val p.1) * divRest p.1 := by
        unfold sphereDiv
        have hcongr :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DN p.1 a b * sphereProj p.1 b a) =
              ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                (ψ' (S.Phi.val p.1) * S.Phi.grad p.1 b * B p.1 * sphereUnitNormalVec S.Phi p.1 a +
                  ψ (S.Phi.val p.1) * (gB p.1 b * sphereUnitNormalVec S.Phi p.1 a +
                    B p.1 * ambientUnitNormalDeriv S.Phi p.1 a b)) * sphereProj p.1 b a :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by dsimp [DN, H, gH]; ring))
        rw [hcongr]
        exact hnorm_id
      rw [hDN_eq]
      unfold coareaDensity
      dsimp [ψ', δ₀]
      ring
    · rw [if_neg hp]
      have hp_gt : δ₀ ≤ |S.Phi.val p.1| := le_of_not_ge hp
      have hz := hψ_zero (S.Phi.val p.1) hp_gt
      have hbδ : coareaBump δ₀ δ (S.Phi.val p.1) = 0 := coareaBump_eq_zero_of_ge hp_gt
      have hbε : coareaBump δ₀ ε (S.Phi.val p.1) = 0 := coareaBump_eq_zero_of_ge hp_gt
      have hd0 : coareaDensity S δ B p = 0 := by
        unfold coareaDensity; change coareaBump δ₀ δ (S.Phi.val p.1) * _ * _ = 0
        rw [hbδ]; ring
      have he0 : coareaDensity S ε B p = 0 := by
        unfold coareaDensity; change coareaBump δ₀ ε (S.Phi.val p.1) * _ * _ = 0
        rw [hbε]; ring
      have hdiv0 : sphereDiv DN p.1 = 0 := by
        unfold sphereDiv
        refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        dsimp [DN]; rw [hz.1, hz.2]; ring
      rw [hd0, he0, hdiv0]; ring
  constructor
  · intro M_B hMB_nn hMB
    rw [hdiff_int]
    have hc1 := continuous_coareaDensity S hδ (pcont_const 1)
    let C : ℝ := (2 * δ₀ ^ 2 * M_B / g_min) * δ
    have hC_nn : 0 ≤ C :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg δ₀)) hMB_nn)
        hgmin_pos.le) hδ.le
    unfold coareaApprox
    rw [← (sphereRiemannianIntegral m).map_const_mul C _ hc1 (hcf := pcont_const_mul C hc1)]
    refine (sphereRiemannianIntegral m).abs_eval_le
      (pcont_sub (pcont_sub hc_δ hc_ε) hc_div) (pcont_const_mul C hc1) (fun p => ?_)
    rw [hpt_ident p]
    by_cases hp : |S.Phi.val p.1| ≤ δ₀
    · rw [if_pos hp, abs_mul, abs_neg]
      have hsig := abs_coareaSigmoid_sub_le hδ₀_pos hε hεδ (S.Phi.val p.1)
      have hG_ge : g_min ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) := (hcollar p hp).2
      have h1_le_G : 1 ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) / g_min :=
        (one_le_div hgmin_pos).mpr hG_ge
      have hbump_nn : 0 ≤ coareaBump δ₀ δ (S.Phi.val p.1) := coareaBump_nonneg hδ _
      have h2d_nn : 0 ≤ 2 * δ₀ ^ 2 * δ * coareaBump δ₀ δ (S.Phi.val p.1) :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg δ₀)) hδ.le) hbump_nn
      have hprod1 : |ψ (S.Phi.val p.1)| * |divRest p.1| ≤
          (2 * δ₀ ^ 2 * δ * coareaBump δ₀ δ (S.Phi.val p.1)) * M_B :=
        mul_le_mul hsig (hMB p hp) (abs_nonneg _) h2d_nn
      have hpref_nn : 0 ≤ 2 * δ₀ ^ 2 * M_B * δ * coareaBump δ₀ δ (S.Phi.val p.1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg δ₀)) hMB_nn) hδ.le)
          hbump_nn
      calc |ψ (S.Phi.val p.1)| * |divRest p.1|
          ≤ (2 * δ₀ ^ 2 * M_B * δ * coareaBump δ₀ δ (S.Phi.val p.1)) * 1 := by linarith
        _ ≤ (2 * δ₀ ^ 2 * M_B * δ * coareaBump δ₀ δ (S.Phi.val p.1)) *
              (Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) / g_min) :=
            mul_le_mul_of_nonneg_left h1_le_G hpref_nn
        _ = C * coareaDensity S δ (fun _ => 1) p := by
            dsimp [C]; unfold coareaDensity; change _ = _ * (coareaBump δ₀ δ _ * _ * 1)
            field_simp [ne_of_gt hgmin_pos]
    · rw [if_neg hp, abs_zero]
      have hw_nn : 0 ≤ coareaDensity S δ (fun _ => 1) p :=
        mul_nonneg (mul_nonneg (coareaBump_nonneg hδ _) (Real.sqrt_nonneg _)) zero_le_one
      exact mul_nonneg hC_nn hw_nn
  · intro K_B hKB_nn hKB
    rw [hdiff_int]
    let C : ℝ := (2 * δ₀ ^ 2 * K_B / g_min) * δ
    unfold coareaApprox
    rw [← (sphereRiemannianIntegral m).map_const_mul C _ hc_δ (hcf := pcont_const_mul C hc_δ)]
    refine (sphereRiemannianIntegral m).abs_eval_le
      (pcont_sub (pcont_sub hc_δ hc_ε) hc_div) (pcont_const_mul C hc_δ) (fun p => ?_)
    rw [hpt_ident p]
    by_cases hp : |S.Phi.val p.1| ≤ δ₀
    · rw [if_pos hp, abs_mul, abs_neg]
      have hsig := abs_coareaSigmoid_sub_le hδ₀_pos hε hεδ (S.Phi.val p.1)
      have hG_ge : g_min ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) := (hcollar p hp).2
      have h1_le_G : 1 ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) / g_min :=
        (one_le_div hgmin_pos).mpr hG_ge
      obtain ⟨hB_nn, hdiv_le⟩ := hKB p hp
      have hbump_nn : 0 ≤ coareaBump δ₀ δ (S.Phi.val p.1) := coareaBump_nonneg hδ _
      have h2d_nn : 0 ≤ 2 * δ₀ ^ 2 * δ * coareaBump δ₀ δ (S.Phi.val p.1) :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg δ₀)) hδ.le) hbump_nn
      have hprod1 : |ψ (S.Phi.val p.1)| * |divRest p.1| ≤
          (2 * δ₀ ^ 2 * δ * coareaBump δ₀ δ (S.Phi.val p.1)) * (K_B * B p.1) :=
        mul_le_mul hsig hdiv_le (abs_nonneg _) h2d_nn
      have hpref_nn : 0 ≤ 2 * δ₀ ^ 2 * K_B * δ * coareaBump δ₀ δ (S.Phi.val p.1) * B p.1 :=
        mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg δ₀)) hKB_nn) hδ.le)
            hbump_nn) hB_nn
      calc |ψ (S.Phi.val p.1)| * |divRest p.1|
          ≤ (2 * δ₀ ^ 2 * K_B * δ * coareaBump δ₀ δ (S.Phi.val p.1) * B p.1) * 1 := by linarith
        _ ≤ (2 * δ₀ ^ 2 * K_B * δ * coareaBump δ₀ δ (S.Phi.val p.1) * B p.1) *
              (Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) / g_min) :=
            mul_le_mul_of_nonneg_left h1_le_G hpref_nn
        _ = C * coareaDensity S δ B p := by
            dsimp [C]; unfold coareaDensity; change _ = _ * (coareaBump δ₀ δ _ * _ * B p.1)
            field_simp [ne_of_gt hgmin_pos]
    · rw [if_neg hp, abs_zero]
      have hp_gt : δ₀ ≤ |S.Phi.val p.1| := le_of_not_ge hp
      have hd0 : coareaDensity S δ B p = 0 := by
        unfold coareaDensity; change coareaBump δ₀ δ (S.Phi.val p.1) * _ * _ = 0
        rw [coareaBump_eq_zero_of_ge hp_gt]; ring
      rw [hd0, mul_zero]

/-- For every `C¹` `B` on `regularOpenSet S.Phi` (continuous on `ℝ^{m+2}`), there exists `C_B ≥ 0`
such that `|Ĩ_δ(B) - Ĩ_ε(B)| ≤ C_B * δ * Ĩ_δ(1)` for all `0 < ε ≤ δ`. -/
lemma exists_coareaApprox_c1_cauchy_const {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {B : (Fin (m + 2) → ℝ) → ℝ} {gB : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ}
    (hBc : Continuous B) (hBp : HasContPartialsOn (regularOpenSet S.Phi) B gB) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ),
        |coareaApprox S δ (lt_of_lt_of_le hε hεδ) B hBc - coareaApprox S ε hε B hBc| ≤
          (C_B * δ) * coareaApprox S δ (lt_of_lt_of_le hε hεδ) (fun _ => 1) (pcont_const 1) := by
  let δ₀ := collarHalfWidth S
  let g_min := collarGradMin S
  obtain ⟨hδ₀_pos, _, hgmin_pos, hcollar⟩ := collarHalfWidth_spec S
  let divRest : (Fin (m + 2) → ℝ) → ℝ := fun y =>
    ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
      (gB y b * sphereUnitNormalVec S.Phi y a + B y * ambientUnitNormalDeriv S.Phi y a b) *
        sphereProj y b a
  let C_col : Set (UnitSphere (m + 1)) := {p : UnitSphere (m + 1) | |S.Phi.val p.1| ≤ δ₀}
  have hC_closed : IsClosed C_col :=
    isClosed_le ((S.Phi.continuous_val.comp (continuous_unitSphere_val (m + 1))).abs)
      continuous_const
  have hC_compact : IsCompact C_col := hC_closed.isCompact
  obtain ⟨x₀, hx₀⟩ := S.hConnected.nonempty
  let p₀ : UnitSphere (m + 1) := ⟨x₀, hx₀.1⟩
  have hp₀_mem : p₀ ∈ C_col := by
    show |S.Phi.val x₀| ≤ δ₀
    rw [hx₀.2, abs_zero]; exact le_of_lt hδ₀_pos
  have hB_reg := ambient_basic_hasContPartialsOn S.Phi
  have hnu := hB_reg.2.2.1
  -- Continuity of `ambientUnitNormalDeriv` on `regularOpenSet S.Phi`:
  have hdnu_c : ∀ a b : Fin (m + 2),
      ContinuousOn (fun y => ambientUnitNormalDeriv S.Phi y a b) (regularOpenSet S.Phi) := by
    intro a b
    unfold ambientUnitNormalDeriv
    have hsg_c := (hB_reg.1 a).1
    have hdsg_c := (hB_reg.1 a).2.grad_contOn b
    have hG_c := hB_reg.2.1.1
    have hdG_c := hB_reg.2.1.2.grad_contOn b
    exact ((hdsg_c.mul hG_c).sub (hsg_c.mul hdG_c)).div (hG_c.pow 2)
      (fun y hy => pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr hy)))
  have hsp_c : ∀ b a : Fin (m + 2),
      ContinuousOn (fun y : Fin (m + 2) → ℝ => sphereProj y b a) (regularOpenSet S.Phi) := by
    intro b a; unfold sphereProj
    exact (continuous_const.sub ((continuous_apply b).mul (continuous_apply a))).continuousOn
  have hdiv_reg : ContinuousOn (fun y => |divRest y|) (regularOpenSet S.Phi) := by
    refine (continuousOn_finsetSum Finset.univ (fun a _ =>
      continuousOn_finsetSum Finset.univ (fun b _ => ?_))).abs
    exact (((hBp.grad_contOn b).mul (hnu a).1).add (hBc.continuousOn.mul (hdnu_c a b))).mul
      (hsp_c b a)
  have hdiv_col : ContinuousOn (fun p : UnitSphere (m + 1) => |divRest p.1|) C_col :=
    hdiv_reg.comp (continuous_unitSphere_val (m + 1)).continuousOn (fun p hp => (hcollar p hp).1)
  obtain ⟨p_max, _, hp_max⟩ := hC_compact.exists_isMaxOn ⟨p₀, hp₀_mem⟩ hdiv_col
  let M_B : ℝ := |divRest p_max.1|
  refine ⟨2 * δ₀ ^ 2 * M_B / g_min, by positivity, fun {ε δ} hε hεδ => ?_⟩
  exact (coareaApprox_normal_stokes_bounds S hBc hBp hε hεδ).1 (abs_nonneg _)
    (fun p hp => hp_max hp)

/-- Uniform positive lower bound and finite upper bound on the approximate tubular volume
`Ĩ_ε(1)` as `ε → 0⁺`: there exist `δ₁ > 0` and `V₀ > 0` such that
`V₀ ≤ Ĩ_ε(1) ≤ 3 * V₀` for all `0 < ε ≤ δ₁`. -/
lemma exists_coarea_uniform_vol_bounds {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    ∃ (δ₁ V₀ : ℝ), 0 < δ₁ ∧ 0 < V₀ ∧
      ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ δ₁ →
        V₀ ≤ coareaApprox S ε hε (fun _ => 1) (pcont_const 1) ∧
        coareaApprox S ε hε (fun _ => 1) (pcont_const 1) ≤ 3 * V₀ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_coareaApprox_c1_cauchy_const S (pcont_const 1)
      (HasContPartialsOn.const (regularOpenSet S.Phi) 1)
  let δ₁ : ℝ := min 1 (1 / (2 * (C₁ + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hCδ₁ : C₁ * δ₁ ≤ 1 / 2 := by
    have hle : δ₁ ≤ 1 / (2 * (C₁ + 1)) := min_le_right _ _
    calc C₁ * δ₁ ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hle hC₁_nn
      _ ≤ (C₁ + 1) / (2 * (C₁ + 1)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [ne_of_gt (by linarith : 0 < C₁ + 1)]
  let V₁ : ℝ := coareaApprox S δ₁ hδ₁_pos (fun _ => 1) (pcont_const 1)
  have hV₁_pos : 0 < V₁ := coareaApprox_vol_pos S hδ₁_pos
  refine ⟨δ₁, V₁ / 2, hδ₁_pos, half_pos hV₁_pos, fun {ε} hε hεδ₁ => ?_⟩
  have hdiff := hC₁ hε hεδ₁
  have hprod : (C₁ * δ₁) * V₁ ≤ (1 / 2) * V₁ :=
    mul_le_mul_of_nonneg_right hCδ₁ (le_of_lt hV₁_pos)
  have habs := abs_le.mp (le_trans hdiff hprod)
  constructor <;> linarith

/-! ## Section 3: Ambient Coarea Limit `coareaAmbientLimit` and Tietze Surface Measure -/

/-- Uniform Cauchy oscillation property of `coareaApprox S δ _ u hu` as `δ → 0⁺` for EVERY
continuous `u : ℝ^{m+2} → ℝ` (proved by `C¹` product-bell mollification + normal Stokes). -/
lemma coareaApprox_cauchy_at_zero {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) :
    ∀ η : ℝ, 0 < η →
      ∃ Δ : ℝ, 0 < Δ ∧
        ∀ {δ₁' δ₂' : ℝ} (h₁ : 0 < δ₁') (h₂ : 0 < δ₂'),
          δ₁' < Δ → δ₂' < Δ →
          |coareaApprox S δ₁' h₁ u hu - coareaApprox S δ₂' h₂ u hu| < η := by
  obtain ⟨δ₁, V₀, hδ₁_pos, hV₀_pos, hV_bounds⟩ := exists_coarea_uniform_vol_bounds S
  intro η hη
  let V_max : ℝ := 3 * V₀
  have hVmax_pos : 0 < V_max := by dsimp [V_max]; positivity
  obtain ⟨r, hr_pos, _, hr_approx⟩ :=
    mollify_uniform_approx_on_unitSphere hu (ε := η / (4 * V_max)) (by positivity)
  have hmoll_p_univ := mollify_hasContPartialsOn (ne_of_gt hr_pos) hu
  have hmoll_c : Continuous (mollify r u hu) := hmoll_p_univ.1
  have hmoll_p : HasContPartialsOn (regularOpenSet S.Phi) (mollify r u hu) (mollifyGrad r u hu) :=
    hmoll_p_univ.2.mono (Set.subset_univ _)
  obtain ⟨C_m, hCm_nn, hCm⟩ := exists_coareaApprox_c1_cauchy_const S hmoll_c hmoll_p
  let Δ : ℝ := min δ₁ ((η / 4) / ((C_m + 1) * V_max))
  have hΔ_pos : 0 < Δ := lt_min hδ₁_pos (by positivity)
  refine ⟨Δ, hΔ_pos, fun {d1 d2} hd1 hd2 hd1_lt hd2_lt => ?_⟩
  have hd1_le : d1 ≤ δ₁ := le_of_lt (lt_of_lt_of_le hd1_lt (min_le_left _ _))
  have hd2_le : d2 ≤ δ₁ := le_of_lt (lt_of_lt_of_le hd2_lt (min_le_left _ _))
  have happrox_d : ∀ {d : ℝ} (hd : 0 < d), d ≤ δ₁ →
      |coareaApprox S d hd u hu - coareaApprox S d hd (mollify r u hu) hmoll_c| ≤ η / 4 := by
    intro d hd hd_le
    have h1 := coareaApprox_abs_sub_le S hd hu hmoll_c (by positivity : 0 ≤ η / (4 * V_max))
      (fun p => by rw [abs_sub_comm]; exact hr_approx p)
    have h2 : coareaApprox S d hd (fun _ => 1) (pcont_const 1) ≤ V_max := (hV_bounds hd hd_le).2
    calc |coareaApprox S d hd u hu - coareaApprox S d hd (mollify r u hu) hmoll_c|
        ≤ (η / (4 * V_max)) * V_max :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = η / 4 := by field_simp [ne_of_gt hVmax_pos]
  let ε : ℝ := min d1 d2
  have hε_pos : 0 < ε := lt_min hd1 hd2
  have hm1 : |coareaApprox S d1 hd1 (mollify r u hu) hmoll_c -
      coareaApprox S ε hε_pos (mollify r u hu) hmoll_c| < η / 4 := by
    have hc := hCm hε_pos (min_le_left d1 d2)
    have hv : coareaApprox S d1 hd1 (fun _ => 1) (pcont_const 1) ≤ V_max := (hV_bounds hd1 hd1_le).2
    have hd1_b : d1 < (η / 4) / ((C_m + 1) * V_max) := lt_of_lt_of_le hd1_lt (min_le_right _ _)
    calc |coareaApprox S d1 hd1 (mollify r u hu) hmoll_c -
            coareaApprox S ε hε_pos (mollify r u hu) hmoll_c|
        ≤ (C_m * d1) * V_max := le_trans hc (mul_le_mul_of_nonneg_left hv (by positivity))
      _ ≤ ((C_m + 1) * V_max) * d1 := by nlinarith [hd1, hVmax_pos]
      _ < ((C_m + 1) * V_max) * ((η / 4) / ((C_m + 1) * V_max)) :=
          mul_lt_mul_of_pos_left hd1_b (by positivity)
      _ = η / 4 := mul_div_cancel₀ _ (by positivity)
  have hm2 : |coareaApprox S d2 hd2 (mollify r u hu) hmoll_c -
      coareaApprox S ε hε_pos (mollify r u hu) hmoll_c| < η / 4 := by
    have hc := hCm hε_pos (min_le_right d1 d2)
    have hv : coareaApprox S d2 hd2 (fun _ => 1) (pcont_const 1) ≤ V_max := (hV_bounds hd2 hd2_le).2
    have hd2_b : d2 < (η / 4) / ((C_m + 1) * V_max) := lt_of_lt_of_le hd2_lt (min_le_right _ _)
    calc |coareaApprox S d2 hd2 (mollify r u hu) hmoll_c -
            coareaApprox S ε hε_pos (mollify r u hu) hmoll_c|
        ≤ (C_m * d2) * V_max := le_trans hc (mul_le_mul_of_nonneg_left hv (by positivity))
      _ ≤ ((C_m + 1) * V_max) * d2 := by nlinarith [hd2, hVmax_pos]
      _ < ((C_m + 1) * V_max) * ((η / 4) / ((C_m + 1) * V_max)) :=
          mul_lt_mul_of_pos_left hd2_b (by positivity)
      _ = η / 4 := mul_div_cancel₀ _ (by positivity)
  have he1 := happrox_d hd1 hd1_le
  have he2 := happrox_d hd2 hd2_le
  have htri1 := abs_add_le
    (coareaApprox S d1 hd1 u hu - coareaApprox S d1 hd1 (mollify r u hu) hmoll_c)
    (coareaApprox S d1 hd1 (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu)
  have htri2 := abs_add_le
    (coareaApprox S d1 hd1 (mollify r u hu) hmoll_c - coareaApprox S ε hε_pos (mollify r u hu) hmoll_c)
    (coareaApprox S ε hε_pos (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu)
  have htri3 := abs_add_le
    (coareaApprox S ε hε_pos (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 (mollify r u hu) hmoll_c)
    (coareaApprox S d2 hd2 (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu)
  rw [abs_sub_comm (coareaApprox S ε hε_pos _ _) (coareaApprox S d2 hd2 _ _)] at htri3
  rw [abs_sub_comm (coareaApprox S d2 hd2 (mollify r u hu) hmoll_c) (coareaApprox S d2 hd2 u hu)] at htri3
  have hsum1 :
      (coareaApprox S d1 hd1 u hu - coareaApprox S d1 hd1 (mollify r u hu) hmoll_c) +
        (coareaApprox S d1 hd1 (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu) =
      coareaApprox S d1 hd1 u hu - coareaApprox S d2 hd2 u hu := by ring
  have hsum2 :
      (coareaApprox S d1 hd1 (mollify r u hu) hmoll_c - coareaApprox S ε hε_pos (mollify r u hu) hmoll_c) +
        (coareaApprox S ε hε_pos (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu) =
      coareaApprox S d1 hd1 (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu := by ring
  have hsum3 :
      (coareaApprox S ε hε_pos (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 (mollify r u hu) hmoll_c) +
        (coareaApprox S d2 hd2 (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu) =
      coareaApprox S ε hε_pos (mollify r u hu) hmoll_c - coareaApprox S d2 hd2 u hu := by ring
  rw [hsum1] at htri1; rw [hsum2] at htri2; rw [hsum3] at htri3
  linarith

/-- Existence of the `δ → 0⁺` limit `L` of `coareaApprox S δ _ u hu` for every continuous `u`. -/
lemma exists_coareaAmbientLimit {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ Δ : ℝ, 0 < Δ ∧
        ∀ {δ : ℝ} (hδ : 0 < δ), δ < Δ → |coareaApprox S δ hδ u hu - L| < ε := by
  let seq : ℕ → ℝ := fun k =>
    coareaApprox S (1 / ((k : ℝ) + 1)) (by positivity) u hu
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨Δ, hΔ_pos, hΔ⟩ := coareaApprox_cauchy_at_zero S hu ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Δ)
    refine ⟨N, fun k hk n hn => ?_⟩
    have hk_lt : 1 / ((k : ℝ) + 1) < Δ := by
      have h1 : 1 / Δ < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      have h2 : 1 < ((k : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp h1
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)
    have hn_lt : 1 / ((n : ℝ) + 1) < Δ := by
      have h1 : 1 / Δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      have h2 : 1 < ((n : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp h1
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
    rw [Real.dist_eq]
    exact hΔ (by positivity) (by positivity) hk_lt hn_lt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := coareaApprox_cauchy_at_zero S hu (ε / 2) (half_pos hε)
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / Δ)
  let N := max N₁ N₂
  have hseqN : |seq N - L| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
  have hN_lt : 1 / ((N : ℝ) + 1) < Δ := by
    have h1 : 1 / Δ < (N : ℝ) + 1 :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast Nat.le_succ_of_le (le_max_right N₁ N₂))
    have h2 : 1 < ((N : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp h1
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by linarith)
  refine ⟨Δ, hΔ_pos, fun {δ} hδ hδ_lt => ?_⟩
  have h1 := hΔ hδ (by positivity : 0 < 1 / ((N : ℝ) + 1)) hδ_lt hN_lt
  have htri := abs_add_le (coareaApprox S δ hδ u hu - seq N) (seq N - L)
  have hsum : (coareaApprox S δ hδ u hu - seq N) + (seq N - L) = coareaApprox S δ hδ u hu - L := by ring
  rw [hsum] at htri
  linarith

/-- Canonical `δ → 0⁺` coarea limit `lim_{δ → 0⁺} Ĩ_δ(u)` for `u ∈ C⁰(ℝ^{m+2})`. -/
noncomputable def coareaAmbientLimit {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (u : (Fin (m + 2) → ℝ) → ℝ) (hu : Continuous u) : ℝ :=
  Classical.choose (exists_coareaAmbientLimit S hu)

lemma coareaAmbientLimit_spec {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) :
    ∀ ε : ℝ, 0 < ε →
      ∃ Δ : ℝ, 0 < Δ ∧
        ∀ {δ : ℝ} (hδ : 0 < δ), δ < Δ →
          |coareaApprox S δ hδ u hu - coareaAmbientLimit S u hu| < ε :=
  Classical.choose_spec (exists_coareaAmbientLimit S hu)

lemma coareaAmbientLimit_unique {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) {L : ℝ}
    (hL : ∀ ε : ℝ, 0 < ε →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ {δ : ℝ} (hδ : 0 < δ), δ < Δ → |coareaApprox S δ hδ u hu - L| < ε) :
    coareaAmbientLimit S u hu = L := by
  by_contra hne
  have hpos : 0 < |coareaAmbientLimit S u hu - L| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |coareaAmbientLimit S u hu - L| / 3
  obtain ⟨Δ₁, hΔ₁_pos, hΔ₁⟩ := coareaAmbientLimit_spec S hu ε (by dsimp [ε]; positivity)
  obtain ⟨Δ₂, hΔ₂_pos, hΔ₂⟩ := hL ε (by dsimp [ε]; positivity)
  let δ := min Δ₁ Δ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hΔ₁_pos hΔ₂_pos)
  have h1 := hΔ₁ hδ (lt_of_lt_of_le (half_lt_self (lt_min hΔ₁_pos hΔ₂_pos)) (min_le_left _ _))
  have h2 := hΔ₂ hδ (lt_of_lt_of_le (half_lt_self (lt_min hΔ₁_pos hΔ₂_pos)) (min_le_right _ _))
  have htri := abs_add_le
    (coareaAmbientLimit S u hu - coareaApprox S δ hδ u hu)
    (coareaApprox S δ hδ u hu - L)
  rw [abs_sub_comm (coareaAmbientLimit S u hu) (coareaApprox S δ hδ u hu)] at htri
  have hsum :
      (coareaAmbientLimit S u hu - coareaApprox S δ hδ u hu) + (coareaApprox S δ hδ u hu - L) =
        coareaAmbientLimit S u hu - L := by ring
  rw [hsum] at htri
  dsimp [ε] at h1 h2
  linarith

lemma coareaAmbientLimit_add {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {u v : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v) :
    coareaAmbientLimit S (fun y => u y + v y) (pcont_add hu hv) =
      coareaAmbientLimit S u hu + coareaAmbientLimit S v hv := by
  refine coareaAmbientLimit_unique S (pcont_add hu hv) (fun ε hε => ?_)
  obtain ⟨Δ₁, hΔ₁_pos, hΔ₁⟩ := coareaAmbientLimit_spec S hu (ε / 2) (half_pos hε)
  obtain ⟨Δ₂, hΔ₂_pos, hΔ₂⟩ := coareaAmbientLimit_spec S hv (ε / 2) (half_pos hε)
  refine ⟨min Δ₁ Δ₂, lt_min hΔ₁_pos hΔ₂_pos, fun {δ} hδ hδ_lt => ?_⟩
  have hadd : coareaApprox S δ hδ (fun y => u y + v y) (pcont_add hu hv) =
      coareaApprox S δ hδ u hu + coareaApprox S δ hδ v hv := by
    unfold coareaApprox
    have hcu := continuous_coareaDensity S hδ hu
    have hcv := continuous_coareaDensity S hδ hv
    rw [(sphereRiemannianIntegral m).eval_congr _ (pcont_add hcu hcv)
      (fun p => by unfold coareaDensity; ring),
      (sphereRiemannianIntegral m).map_add _ _ hcu hcv (hab := pcont_add hcu hcv)]
  rw [hadd]
  have h1 := hΔ₁ hδ (lt_of_lt_of_le hδ_lt (min_le_left _ _))
  have h2 := hΔ₂ hδ (lt_of_lt_of_le hδ_lt (min_le_right _ _))
  have htri := abs_add_le
    (coareaApprox S δ hδ u hu - coareaAmbientLimit S u hu)
    (coareaApprox S δ hδ v hv - coareaAmbientLimit S v hv)
  have hsum :
      (coareaApprox S δ hδ u hu - coareaAmbientLimit S u hu) +
        (coareaApprox S δ hδ v hv - coareaAmbientLimit S v hv) =
      coareaApprox S δ hδ u hu + coareaApprox S δ hδ v hv -
        (coareaAmbientLimit S u hu + coareaAmbientLimit S v hv) := by ring
  rw [hsum] at htri
  linarith

lemma coareaAmbientLimit_const_mul {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (c : ℝ) {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) :
    coareaAmbientLimit S (fun y => c * u y) (pcont_const_mul c hu) =
      c * coareaAmbientLimit S u hu := by
  refine coareaAmbientLimit_unique S (pcont_const_mul c hu) (fun ε hε => ?_)
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := coareaAmbientLimit_spec S hu (ε / (|c| + 1)) (by positivity)
  refine ⟨Δ, hΔ_pos, fun {δ} hδ hδ_lt => ?_⟩
  have hcm : coareaApprox S δ hδ (fun y => c * u y) (pcont_const_mul c hu) =
      c * coareaApprox S δ hδ u hu := by
    unfold coareaApprox
    have hcu := continuous_coareaDensity S hδ hu
    rw [(sphereRiemannianIntegral m).eval_congr _ (pcont_const_mul c hcu)
      (fun p => by unfold coareaDensity; ring),
      (sphereRiemannianIntegral m).map_const_mul c _ hcu (hcf := pcont_const_mul c hcu)]
  rw [hcm]
  have h1 := hΔ hδ hδ_lt
  have hsub : c * coareaApprox S δ hδ u hu - c * coareaAmbientLimit S u hu =
      c * (coareaApprox S δ hδ u hu - coareaAmbientLimit S u hu) := by ring
  rw [hsub, abs_mul]
  calc |c| * |coareaApprox S δ hδ u hu - coareaAmbientLimit S u hu|
      ≤ (|c| + 1) * |coareaApprox S δ hδ u hu - coareaAmbientLimit S u hu| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

lemma coareaAmbientLimit_mono {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {u v : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ p : UnitSphere (m + 1), u p.1 ≤ v p.1) :
    coareaAmbientLimit S u hu ≤ coareaAmbientLimit S v hv := by
  by_contra hnot
  rw [not_le] at hnot
  let ε := (coareaAmbientLimit S u hu - coareaAmbientLimit S v hv) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨Δ₁, hΔ₁_pos, hΔ₁⟩ := coareaAmbientLimit_spec S hu ε hε
  obtain ⟨Δ₂, hΔ₂_pos, hΔ₂⟩ := coareaAmbientLimit_spec S hv ε hε
  let δ := min Δ₁ Δ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hΔ₁_pos hΔ₂_pos)
  have h1 := abs_lt.mp (hΔ₁ hδ (lt_of_lt_of_le (half_lt_self (lt_min hΔ₁_pos hΔ₂_pos)) (min_le_left _ _)))
  have h2 := abs_lt.mp (hΔ₂ hδ (lt_of_lt_of_le (half_lt_self (lt_min hΔ₁_pos hΔ₂_pos)) (min_le_right _ _)))
  have hle : coareaApprox S δ hδ u hu ≤ coareaApprox S δ hδ v hv := by
    unfold coareaApprox
    refine (sphereRiemannianIntegral m).mono
      (continuous_coareaDensity S hδ hu) (continuous_coareaDensity S hδ hv) (fun p => ?_)
    unfold coareaDensity
    exact mul_le_mul_of_nonneg_left (huv p)
      (mul_nonneg (coareaBump_nonneg hδ _) (Real.sqrt_nonneg _))
  dsimp [ε] at h1 h2
  linarith

/-- Any continuous ambient `u : ℝ^{m+2} → ℝ` vanishing on `S.carrierSet` has zero coarea limit. -/
lemma coareaAmbientLimit_eq_zero_of_eq_zero_on_carrier {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u)
    (hzero : ∀ p : S.carrier, u p.1 = 0) :
    coareaAmbientLimit S u hu = 0 := by
  have hδ₀ : 0 < collarHalfWidth S := (collarHalfWidth_spec S).1
  obtain ⟨δ₁, V₀, hδ₁_pos, hV₀_pos, hV_bounds⟩ := exists_coarea_uniform_vol_bounds S
  refine coareaAmbientLimit_unique S hu (fun ε hε => ?_)
  let V_max : ℝ := 3 * V₀
  have hVmax_pos : 0 < V_max := by dsimp [V_max]; positivity
  let η : ℝ := ε / (2 * V_max)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let K_far : Set (UnitSphere (m + 1)) := {p : UnitSphere (m + 1) | η ≤ |u p.1|}
  have hK_closed : IsClosed K_far :=
    isClosed_le continuous_const ((hu.comp (continuous_unitSphere_val (m + 1))).abs)
  have hK_compact : IsCompact K_far := hK_closed.isCompact
  have hs₀_ex : ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ p : UnitSphere (m + 1), |S.Phi.val p.1| < s₀ → |u p.1| < η := by
    by_cases hKne : K_far.Nonempty
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hK_compact.exists_isMinOn hKne
        ((S.Phi.continuous_val.comp (continuous_unitSphere_val (m + 1))).abs.continuousOn)
      have hq₀_ne : S.Phi.val q₀.1 ≠ 0 := by
        intro h0
        have hu0 : u q₀.1 = 0 := hzero ⟨q₀.1, ⟨q₀.2, h0⟩⟩
        have hge : η ≤ |u q₀.1| := hq₀_mem
        rw [hu0, abs_zero] at hge
        linarith
      refine ⟨|S.Phi.val q₀.1|, abs_pos.mpr hq₀_ne, fun p hp => ?_⟩
      by_contra hnot
      rw [not_lt] at hnot
      have hmin : |S.Phi.val q₀.1| ≤ |S.Phi.val p.1| := hq₀_min (show p ∈ K_far from hnot)
      linarith
    · refine ⟨1, zero_lt_one, fun p _ => ?_⟩
      by_contra hnot
      rw [not_lt] at hnot
      exact hKne ⟨p, hnot⟩
  obtain ⟨s₀, hs₀_pos, hs₀_band⟩ := hs₀_ex
  have hGu_cont : Continuous (fun p : UnitSphere (m + 1) =>
      Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * |u p.1|) :=
    pcont_mul
      (Real.continuous_sqrt.comp
        ((continuous_sphereGradNormSq_ambient S.Phi).comp (continuous_unitSphere_val (m + 1))))
      ((hu.comp (continuous_unitSphere_val (m + 1))).abs)
  obtain ⟨p_max, _, hp_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨unitSphereNorthPole (m + 1), trivial⟩ hGu_cont.continuousOn
  let G_max : ℝ := Real.sqrt (vecNormSq (sphereGradientVec S.Phi p_max.1)) * |u p_max.1| + 1
  have hGmax_pos : 0 < G_max :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) zero_lt_one
  let Vol_sp : ℝ := (sphereRiemannianIntegral m).eval (fun _ => 1) (pcont_const 1)
  have hVol_sp_pos : 0 < Vol_sp := sphereRiemannianIntegral_vol_pos m
  let K_tail : ℝ := (54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * Vol_sp + 1
  have hKtail_pos : 0 < K_tail := by dsimp [K_tail]; positivity
  let Δ : ℝ := min 1 (min δ₁ ((ε / 2) / K_tail))
  have hΔ_pos : 0 < Δ := lt_min zero_lt_one (lt_min hδ₁_pos (by positivity))
  refine ⟨Δ, hΔ_pos, fun {δ} hδ hδ_lt => ?_⟩
  rw [sub_zero]
  have hδ_le1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδ_lt (min_le_left _ _))
  have hδ_le_δ₁ : δ ≤ δ₁ :=
    le_of_lt (lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_tail : δ < (ε / 2) / K_tail :=
    lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  let R_const : ℝ := (54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * δ ^ 2
  have hc_u := continuous_coareaDensity S hδ hu
  have hc_1 := continuous_coareaDensity S hδ (pcont_const 1)
  have hc_dom : Continuous (fun p : UnitSphere (m + 1) =>
      η * coareaDensity S δ (fun _ => 1) p + R_const) :=
    pcont_add (pcont_const_mul η hc_1) (pcont_const R_const)
  have hpt : ∀ p : UnitSphere (m + 1),
      |coareaDensity S δ u p| ≤ η * coareaDensity S δ (fun _ => 1) p + R_const := by
    intro p
    have hw_nn : 0 ≤ coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
        Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) :=
      mul_nonneg (coareaBump_nonneg hδ _) (Real.sqrt_nonneg _)
    have hR_nn : 0 ≤ R_const := by dsimp [R_const]; positivity
    have hη_nn : 0 ≤ η * coareaDensity S δ (fun _ => 1) p :=
      mul_nonneg (le_of_lt hη_pos)
        (mul_nonneg hw_nn zero_le_one)
    by_cases hp : |S.Phi.val p.1| < s₀
    · have hu_lt : |u p.1| ≤ η := le_of_lt (hs₀_band p hp)
      unfold coareaDensity
      rw [abs_mul, abs_of_nonneg hw_nn]
      have h1 : coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
          Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * |u p.1| ≤
          η * (coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
            Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * 1) := by
        nlinarith
      linarith
    · rw [not_lt] at hp
      have hbump_le := coareaBump_le_outside_band hδ₀ hδ hs₀_pos hp
      have hGu_le : Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * |u p.1| ≤ G_max := by
        have hm := hp_max (show p ∈ Set.univ from trivial)
        dsimp [G_max] at *; linarith
      have habs_le_R : |coareaDensity S δ u p| ≤ R_const := by
        unfold coareaDensity
        rw [abs_mul, abs_mul, abs_of_nonneg (coareaBump_nonneg hδ _),
          abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        dsimp [R_const]
        calc coareaBump (collarHalfWidth S) δ (S.Phi.val p.1) *
              (Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) * |u p.1|)
            ≤ ((54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * δ ^ 2) * G_max :=
              mul_le_mul hbump_le hGu_le (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
                (by positivity)
          _ = (54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * δ ^ 2 := by ring
      exact le_trans habs_le_R (le_add_of_nonneg_left hη_nn)
  have hint := (sphereRiemannianIntegral m).abs_eval_le hc_u hc_dom hpt
  rw [(sphereRiemannianIntegral m).map_add _ _ (pcont_const_mul η hc_1) (pcont_const R_const)
      (hab := hc_dom),
    (sphereRiemannianIntegral m).map_const_mul η _ hc_1 (hcf := pcont_const_mul η hc_1),
    (sphereRiemannianIntegral m).eval_const R_const] at hint
  change |coareaApprox S δ hδ u hu| ≤
    η * coareaApprox S δ hδ (fun _ => 1) (pcont_const 1) + R_const * Vol_sp at hint
  have h1_le : η * coareaApprox S δ hδ (fun _ => 1) (pcont_const 1) ≤ ε / 2 := by
    have hv := (hV_bounds hδ hδ_le_δ₁).2
    calc η * coareaApprox S δ hδ (fun _ => 1) (pcont_const 1)
        ≤ (ε / (2 * V_max)) * V_max := mul_le_mul_of_nonneg_left hv (le_of_lt hη_pos)
      _ = ε / 2 := by field_simp [ne_of_gt hVmax_pos]
  have h2_lt : R_const * Vol_sp < ε / 2 := by
    have hsq_le : δ ^ 2 ≤ δ := by nlinarith
    calc R_const * Vol_sp
        = ((54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * Vol_sp) * δ ^ 2 := by
          dsimp [R_const]; ring
      _ ≤ K_tail * δ := by
          have hK_nn : 0 ≤ (54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * Vol_sp := by positivity
          calc ((54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * Vol_sp) * δ ^ 2
              ≤ ((54 * (collarHalfWidth S) ^ 4 / s₀ ^ 3) * G_max * Vol_sp) * δ :=
                mul_le_mul_of_nonneg_left hsq_le hK_nn
            _ ≤ K_tail * δ := mul_le_mul_of_nonneg_right (by dsimp [K_tail]; linarith) (le_of_lt hδ)
      _ < K_tail * ((ε / 2) / K_tail) := mul_lt_mul_of_pos_left hδ_tail hKtail_pos
      _ = ε / 2 := mul_div_cancel₀ _ (ne_of_gt hKtail_pos)
  linarith

/-- Tietze extension chosen for a continuous function `f : S.carrier → ℝ`. -/
noncomputable def tietzeExtendCarrier {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (f : S.carrier → ℝ) (hf : Continuous f) : C(Fin (m + 2) → ℝ, ℝ) :=
  Classical.choose
    (ContinuousMap.exists_restrict_eq (isClosed_carrierSet_of_minimal S) ⟨f, hf⟩)

lemma tietzeExtendCarrier_eq {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (f : S.carrier → ℝ) (hf : Continuous f) (p : S.carrier) :
    tietzeExtendCarrier S f hf p.1 = f p := by
  have hspec := Classical.choose_spec
    (ContinuousMap.exists_restrict_eq (isClosed_carrierSet_of_minimal S) ⟨f, hf⟩)
  exact ContinuousMap.congr_fun hspec p

/-- Evaluation of the intrinsic Riemannian surface integral on `S.carrier` via Tietze extension
and the `δ → 0⁺` coarea limit. -/
noncomputable def minimalSurfaceIntegralEval {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (f : S.carrier → ℝ) (hf : Continuous f) : ℝ :=
  coareaAmbientLimit S (tietzeExtendCarrier S f hf) (tietzeExtendCarrier S f hf).continuous

/-- Extension independence: for ANY continuous ambient `u : ℝ^{m+2} → ℝ` agreeing with `f` on
`S.carrier`, `minimalSurfaceIntegralEval S f hf = coareaAmbientLimit S u hu`. -/
lemma minimalSurfaceIntegralEval_eq_ambient {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {f : S.carrier → ℝ} (hf : Continuous f)
    {u : (Fin (m + 2) → ℝ) → ℝ} (hu : Continuous u)
    (heq : ∀ p : S.carrier, f p = u p.1) :
    minimalSurfaceIntegralEval S f hf = coareaAmbientLimit S u hu := by
  unfold minimalSurfaceIntegralEval
  let F := tietzeExtendCarrier S f hf
  have hzero : coareaAmbientLimit S (fun y => F y + (-1 : ℝ) * u y)
      (pcont_add F.continuous (pcont_const_mul (-1) hu)) = 0 :=
    coareaAmbientLimit_eq_zero_of_eq_zero_on_carrier S
      (pcont_add F.continuous (pcont_const_mul (-1) hu))
      (fun p => by rw [tietzeExtendCarrier_eq S f hf p, heq p]; ring)
  rw [coareaAmbientLimit_add S F.continuous (pcont_const_mul (-1) hu),
    coareaAmbientLimit_const_mul S (-1) hu] at hzero
  linarith

/-- **Constructed Intrinsic Coarea Riemannian Surface Measure on `S : EmbeddedMinimalSphereHypersurface m`**. -/
noncomputable def minimalSurfaceRiemannianIntegral {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    SurfaceIntegralFunctional S.carrier where
  int := fun f => minimalSurfaceIntegralEval S f.1 f.2
  map_add_sub := fun f g => by
    let F := tietzeExtendCarrier S f.1 f.2
    let G := tietzeExtendCarrier S g.1 g.2
    exact (minimalSurfaceIntegralEval_eq_ambient S (f.2.add g.2) (pcont_add F.continuous G.continuous)
      (fun p => by
        show f.1 p + g.1 p = F p.1 + G p.1
        rw [tietzeExtendCarrier_eq, tietzeExtendCarrier_eq])).trans
      (coareaAmbientLimit_add S F.continuous G.continuous)
  map_const_mul_sub := fun c f => by
    let F := tietzeExtendCarrier S f.1 f.2
    exact (minimalSurfaceIntegralEval_eq_ambient S (continuous_const.mul f.2)
      (pcont_const_mul c F.continuous)
      (fun p => by
        show c * f.1 p = c * F p.1
        rw [tietzeExtendCarrier_eq])).trans
      (coareaAmbientLimit_const_mul S c F.continuous)
  nonneg_of_pointwise_sub := fun f hnn => by
    let F := tietzeExtendCarrier S f.1 f.2
    have hmax_c : Continuous (fun y => max (0 : ℝ) (F y)) := continuous_const.max F.continuous
    have heq := minimalSurfaceIntegralEval_eq_ambient S f.2 hmax_c
      (fun p => by
        rw [tietzeExtendCarrier_eq]
        exact (max_eq_right (hnn p)).symm)
    have h0 : coareaAmbientLimit S (fun _ => (0 : ℝ)) (pcont_const 0) = 0 :=
      coareaAmbientLimit_eq_zero_of_eq_zero_on_carrier S (pcont_const 0) (fun _ => rfl)
    calc (0 : ℝ) = coareaAmbientLimit S (fun _ => (0 : ℝ)) (pcont_const 0) := h0.symm
      _ ≤ coareaAmbientLimit S (fun y => max (0 : ℝ) (F y)) hmax_c :=
          coareaAmbientLimit_mono S (pcont_const 0) hmax_c (fun _ => le_max_left _ _)
      _ = minimalSurfaceIntegralEval S f.1 f.2 := heq.symm

lemma minimalSurfaceRiemannianIntegral_ambient_eq {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (u : (Fin (m + 2) → ℝ) → ℝ) (hu : Continuous u) :
    (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => u p.1)
      (hu.comp continuous_subtype_val) = coareaAmbientLimit S u hu :=
  minimalSurfaceIntegralEval_eq_ambient S (hu.comp continuous_subtype_val) hu (fun _ => rfl)

/-- **Positive Riemannian Volume (`0 < Vol(S)`)** for every `S : EmbeddedMinimalSphereHypersurface m`. -/
theorem minimalSurfaceRiemannianIntegral_vol_pos {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    0 < (minimalSurfaceRiemannianIntegral S).eval (fun _ => 1) (pcont_const 1) := by
  have heq : (minimalSurfaceRiemannianIntegral S).eval (fun _ => 1) (pcont_const 1) =
      coareaAmbientLimit S (fun _ => 1) (pcont_const 1) :=
    minimalSurfaceIntegralEval_eq_ambient S (pcont_const 1) (pcont_const 1) (fun _ => rfl)
  rw [heq]
  obtain ⟨δ₁, V₀, hδ₁_pos, hV₀_pos, hV_bounds⟩ := exists_coarea_uniform_vol_bounds S
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := coareaAmbientLimit_spec S (pcont_const 1) (V₀ / 2) (half_pos hV₀_pos)
  let δ := min δ₁ Δ / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₁_pos hΔ_pos)
  have h1 := (hV_bounds hδ (le_of_lt (lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hΔ_pos))
    (min_le_left _ _)))).1
  have h2 := abs_lt.mp (hΔ hδ (lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hΔ_pos))
    (min_le_right _ _)))
  linarith

/-! ## Section 4: Strict Positivity and Faithfulness of `minimalSurfaceRiemannianIntegral` -/

/-- Smooth Gaussian ambient test function `φ_α(y) = exp(-α |y - x₀|²)`. -/
noncomputable def gaussTest {d : ℕ} (x₀ : Fin d → ℝ) (α : ℝ) (y : Fin d → ℝ) : ℝ :=
  Real.exp (-α * vecNormSq (fun i => y i - x₀ i))

noncomputable def gaussTestGrad {d : ℕ} (x₀ : Fin d → ℝ) (α : ℝ) (y : Fin d → ℝ) (b : Fin d) : ℝ :=
  (-2 * α * (y b - x₀ b)) * gaussTest x₀ α y

lemma gaussTest_pos {d : ℕ} (x₀ : Fin d → ℝ) (α : ℝ) (y : Fin d → ℝ) :
    0 < gaussTest x₀ α y :=
  Real.exp_pos _

lemma gaussTest_continuous {d : ℕ} (x₀ : Fin d → ℝ) (α : ℝ) :
    Continuous (gaussTest x₀ α) := by
  unfold gaussTest
  refine Real.continuous_exp.comp (pcont_const_mul (-α) ?_)
  exact continuous_finsetSum Finset.univ (fun i _ =>
    ((continuous_apply i).sub continuous_const).pow 2)

lemma gaussTest_hasContPartialsOn {d : ℕ} (U : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : ℝ) :
    HasContPartialsOn U (gaussTest x₀ α) (gaussTestGrad x₀ α) := by
  have hdiff_c : ∀ i : Fin d, ContinuousOn (fun y : Fin d → ℝ => y i - x₀ i) U :=
    fun i => ((continuous_apply i).sub continuous_const).continuousOn
  have hdiff_p : ∀ i : Fin d,
      HasContPartialsOn U (fun y : Fin d → ℝ => y i - x₀ i)
        (fun _ b => (if b = i then (1 : ℝ) else 0) - 0) :=
    fun i => (HasContPartialsOn.coord U i).sub (HasContPartialsOn.const U (x₀ i))
  have hsq_p : HasContPartialsOn U
      (fun y : Fin d → ℝ => ∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i))
      (fun y b => ∑ i : Fin d,
        (((if b = i then (1 : ℝ) else 0) - 0) * (y i - x₀ i) +
          (y i - x₀ i) * ((if b = i then (1 : ℝ) else 0) - 0))) :=
    HasContPartialsOn.finsetSum Finset.univ (fun i _ =>
      (hdiff_p i).mul (hdiff_c i) (hdiff_c i) (hdiff_p i))
  have hsq_c : ContinuousOn (fun y : Fin d → ℝ => ∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i)) U :=
    continuousOn_finsetSum Finset.univ (fun i _ => (hdiff_c i).mul (hdiff_c i))
  have harg_p := (HasContPartialsOn.const U (-α)).mul continuousOn_const hsq_c hsq_p
  have harg_c : ContinuousOn
      (fun y : Fin d → ℝ => (-α) * ∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i)) U :=
    continuousOn_const.mul hsq_c
  have hexp_p := HasContPartialsOn.comp_real harg_c harg_p Real.continuous_exp Real.hasDerivAt_exp
  have hF_eq : (fun y : Fin d → ℝ =>
      Real.exp ((-α) * ∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i))) = gaussTest x₀ α := by
    funext y; unfold gaussTest vecNormSq
    congr 2; exact Finset.sum_congr rfl (fun i _ => (sq _).symm)
  have hg_eq : (fun (y : Fin d → ℝ) (b : Fin d) =>
      Real.exp ((-α) * ∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i)) *
        (0 * (∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i)) +
          (-α) * ∑ i : Fin d,
            (((if b = i then (1 : ℝ) else 0) - 0) * (y i - x₀ i) +
              (y i - x₀ i) * ((if b = i then (1 : ℝ) else 0) - 0)))) =
      gaussTestGrad x₀ α := by
    funext y b
    have h1 : Real.exp ((-α) * ∑ i : Fin d, (y i - x₀ i) * (y i - x₀ i)) = gaussTest x₀ α y :=
      congrFun hF_eq y
    rw [h1]
    have hsum_b :
        (∑ i : Fin d,
          (((if b = i then (1 : ℝ) else 0) - 0) * (y i - x₀ i) +
            (y i - x₀ i) * ((if b = i then (1 : ℝ) else 0) - 0))) =
        2 * (y b - x₀ b) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have hoff : ∑ i ∈ Finset.univ.erase b,
          (((if b = i then (1 : ℝ) else 0) - 0) * (y i - x₀ i) +
            (y i - x₀ i) * ((if b = i then (1 : ℝ) else 0) - 0)) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hne : b ≠ i := Ne.symm (Finset.ne_of_mem_erase hi)
        simp [hne]
      rw [hoff, add_zero]; simp; ring
    rw [hsum_b]; unfold gaussTestGrad; ring
  rw [hF_eq, hg_eq] at hexp_p
  exact hexp_p

/-- Pointwise lower bound on `coareaBump δ₀ δ s` when `|s| ≤ (δ₀² / 2) * δ`, `0 < δ ≤ 1`, `0 < δ₀ ≤ 1/2`. -/
lemma coareaBump_lower_bound_of_small {δ₀ δ s : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 2)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hs_le : |s| ≤ (δ₀ ^ 2 / 2) * δ) :
    (Real.exp (-1) / (1 + Real.exp 1) ^ 2) * (1 / δ₀ ^ 2) ≤ coareaBump δ₀ δ s := by
  have hs_half : |s| ≤ δ₀ / 2 := by
    have hd2 : δ₀ ^ 2 ≤ δ₀ * (1 / 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hδ₀_le (le_of_lt hδ₀_pos)
    nlinarith
  have hs_lt : |s| < δ₀ := lt_of_le_of_lt hs_half (half_lt_self hδ₀_pos)
  unfold coareaBump
  rw [if_pos hs_lt]
  have hs_sq : s ^ 2 ≤ δ₀ ^ 2 / 4 := by
    have hq : (δ₀ / 2) ^ 2 = δ₀ ^ 2 / 4 := by ring
    rw [← hq, ← sq_abs]
    nlinarith [hs_half, abs_nonneg s]
  have hD_ge : δ₀ ^ 2 / 2 ≤ δ₀ ^ 2 - s ^ 2 := by linarith [sq_nonneg δ₀]
  have hD_pos : 0 < δ₀ ^ 2 - s ^ 2 :=
    lt_of_lt_of_le (half_pos (sq_pos_of_pos hδ₀_pos)) hD_ge
  let u := collarWarp δ₀ s / δ
  have hu_le1 : |u| ≤ 1 := by
    dsimp [u]; unfold collarWarp
    rw [div_div, abs_div, abs_of_pos (mul_pos hD_pos hδ_pos)]
    refine (div_le_one (mul_pos hD_pos hδ_pos)).mpr ?_
    exact le_trans hs_le (mul_le_mul_of_nonneg_right hD_ge (le_of_lt hδ_pos))
  have hu_b := abs_le.mp hu_le1
  have hld_ge : Real.exp (-1) / (1 + Real.exp 1) ^ 2 ≤ logisticDeriv u := by
    unfold logisticDeriv
    have hnum : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu_b.2])
    have hden : (1 + Real.exp (-u)) ^ 2 ≤ (1 + Real.exp 1) ^ 2 := by
      have h1 : 1 + Real.exp (-u) ≤ 1 + Real.exp 1 := by
        linarith [Real.exp_le_exp.mpr (by linarith [hu_b.1] : -u ≤ 1)]
      exact pow_le_pow_left₀ (by positivity) h1 2
    exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hwd_ge : 1 / δ₀ ^ 2 ≤ collarWarpDeriv δ₀ s := by
    unfold collarWarpDeriv
    have hnum : δ₀ ^ 2 ≤ δ₀ ^ 2 + s ^ 2 := by linarith [sq_nonneg s]
    have hden : (δ₀ ^ 2 - s ^ 2) ^ 2 ≤ (δ₀ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hD_pos) (by linarith [sq_nonneg s]) 2
    calc 1 / δ₀ ^ 2 = δ₀ ^ 2 / (δ₀ ^ 2) ^ 2 := by field_simp [ne_of_gt hδ₀_pos]
      _ ≤ (δ₀ ^ 2 + s ^ 2) / (δ₀ ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg (δ₀ ^ 2))
      _ ≤ (δ₀ ^ 2 + s ^ 2) / (δ₀ ^ 2 - s ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left (add_nonneg (sq_nonneg δ₀) (sq_nonneg s))
            (sq_pos_of_pos hD_pos) hden
  have hinv_ge1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le1
  have hld_c_nn : 0 ≤ Real.exp (-1) / (1 + Real.exp 1) ^ 2 := by positivity
  have hinv_nn : 0 ≤ 1 / δ := le_of_lt (one_div_pos.mpr hδ_pos)
  have hwd_c_nn : 0 ≤ 1 / δ₀ ^ 2 := one_div_nonneg.mpr (sq_nonneg δ₀)
  calc (Real.exp (-1) / (1 + Real.exp 1) ^ 2) * (1 / δ₀ ^ 2)
      = 1 * (Real.exp (-1) / (1 + Real.exp 1) ^ 2) * (1 / δ₀ ^ 2) := by ring
    _ ≤ (1 / δ) * logisticDeriv u * collarWarpDeriv δ₀ s :=
        mul_le_mul (mul_le_mul hinv_ge1 hld_ge hld_c_nn hinv_nn)
          hwd_ge hwd_c_nn (mul_nonneg hinv_nn (le_trans hld_c_nn hld_ge))

/-- Strict positivity at any point `p₀ : S.carrier`: every continuous `g ≥ 0` on `S.carrier`
with `0 < g p₀` satisfies `0 < ∫_S g dσ_S`. -/
theorem minimalSurfaceRiemannianIntegral_pos_of_pos_at {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (p₀ : S.carrier) {g : S.carrier → ℝ} (hg : Continuous g)
    (hnn : ∀ p : S.carrier, 0 ≤ g p) (hpos : 0 < g p₀) :
    0 < (minimalSurfaceRiemannianIntegral S).eval g hg := by
  let x₀ : Fin (m + 2) → ℝ := p₀.1
  have hx₀1 : vecNormSq x₀ = 1 := p₀.2.1
  have hx₀0 : S.Phi.val x₀ = 0 := p₀.2.2
  obtain ⟨hδ₀_pos, hδ₀_le, hgmin_pos, hcollar⟩ := collarHalfWidth_spec S
  let c₀ : ℝ := g p₀ / 2
  have hc₀_pos : 0 < c₀ := half_pos hpos
  let G_ext := tietzeExtendCarrier S g hg
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    Metric.continuousAt_iff.mp (G_ext.continuous.continuousAt (x := x₀)) c₀ hc₀_pos
  let r₀ : ℝ := min 1 (η₀ / 2)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (half_pos hη₀_pos)
  have hg_near : ∀ p : S.carrier,
      vecNormSq (fun i => p.1 i - x₀ i) < r₀ ^ 2 → c₀ ≤ g p := by
    intro p hp_sq
    have hcoord_le : ∀ i : Fin (m + 2), |p.1 i - x₀ i| ≤ r₀ := by
      intro i
      have hi : (p.1 i - x₀ i) ^ 2 ≤ vecNormSq (fun j => p.1 j - x₀ j) := by
        unfold vecNormSq
        exact Finset.single_le_sum (fun j _ => sq_nonneg (p.1 j - x₀ j)) (Finset.mem_univ i)
      have h1 : |p.1 i - x₀ i| ^ 2 < r₀ ^ 2 := by
        rw [sq_abs]; exact lt_of_le_of_lt hi hp_sq
      nlinarith [abs_nonneg (p.1 i - x₀ i)]
    have hdist_le : dist p.1 x₀ ≤ r₀ :=
      (dist_pi_le_iff (le_of_lt hr₀_pos)).mpr (fun i => by simpa [Real.dist_eq] using hcoord_le i)
    have hdist_lt : dist p.1 x₀ < η₀ :=
      lt_of_le_of_lt hdist_le (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀_pos))
    have hlt := hη₀ hdist_lt
    have hp₀_ext : G_ext x₀ = g p₀ := tietzeExtendCarrier_eq S g hg p₀
    rw [Real.dist_eq, tietzeExtendCarrier_eq S g hg p, hp₀_ext] at hlt
    have hb := abs_lt.mp hlt
    dsimp [c₀] at hb ⊢
    linarith [hb.1]
  have hdom_carrier : ∀ {α : ℝ}, 0 < α → ∀ p : S.carrier,
      gaussTest x₀ α p.1 ≤ (1 / c₀) * g p + Real.exp (-α * r₀ ^ 2) := by
    intro α hα p
    have hexp_nn : 0 ≤ Real.exp (-α * r₀ ^ 2) := le_of_lt (Real.exp_pos _)
    have hg_term_nn : 0 ≤ (1 / c₀) * g p := mul_nonneg (by positivity) (hnn p)
    by_cases hlt : vecNormSq (fun i => p.1 i - x₀ i) < r₀ ^ 2
    · have hgc : c₀ ≤ g p := hg_near p hlt
      have h1_le : 1 ≤ (1 / c₀) * g p := by
        calc (1 : ℝ) = (1 / c₀) * c₀ := (one_div_mul_cancel (ne_of_gt hc₀_pos)).symm
          _ ≤ (1 / c₀) * g p := mul_le_mul_of_nonneg_left hgc (by positivity)
      have hgauss_le1 : gaussTest x₀ α p.1 ≤ 1 := by
        unfold gaussTest; rw [← Real.exp_zero]; refine Real.exp_le_exp.mpr ?_
        have hvn : 0 ≤ vecNormSq (fun i => p.1 i - x₀ i) :=
          Finset.sum_nonneg (fun i _ => sq_nonneg _)
        nlinarith
      linarith
    · rw [not_lt] at hlt
      have hgauss_tail : gaussTest x₀ α p.1 ≤ Real.exp (-α * r₀ ^ 2) := by
        unfold gaussTest; refine Real.exp_le_exp.mpr (by nlinarith)
      linarith
  let C_col : Set (UnitSphere (m + 1)) :=
    {p : UnitSphere (m + 1) | |S.Phi.val p.1| ≤ collarHalfWidth S}
  have hC_compact : IsCompact C_col :=
    (isClosed_le ((S.Phi.continuous_val.comp (continuous_unitSphere_val (m + 1))).abs)
      continuous_const).isCompact
  let q₀ : UnitSphere (m + 1) := ⟨x₀, hx₀1⟩
  have hq₀_col : q₀ ∈ C_col := by
    show |S.Phi.val x₀| ≤ collarHalfWidth S
    rw [hx₀0, abs_zero]; exact le_of_lt hδ₀_pos
  have hB_reg := ambient_basic_hasContPartialsOn S.Phi
  have hnu := hB_reg.2.2.1
  have hdnu_c : ∀ a b : Fin (m + 2),
      ContinuousOn (fun y => ambientUnitNormalDeriv S.Phi y a b) (regularOpenSet S.Phi) := by
    intro a b; unfold ambientUnitNormalDeriv
    exact (((hB_reg.1 a).2.grad_contOn b |>.mul hB_reg.2.1.1).sub
      ((hB_reg.1 a).1.mul (hB_reg.2.1.2.grad_contOn b))).div (hB_reg.2.1.1.pow 2)
      (fun y hy => pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr hy)))
  have hsp_c : ∀ b a : Fin (m + 2),
      ContinuousOn (fun y : Fin (m + 2) → ℝ => sphereProj y b a) (regularOpenSet S.Phi) := by
    intro b a; unfold sphereProj
    exact (continuous_const.sub ((continuous_apply b).mul (continuous_apply a))).continuousOn
  let E₁ : (Fin (m + 2) → ℝ) → ℝ := fun y =>
    |∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
      (y b - x₀ b) * sphereUnitNormalVec S.Phi y a * sphereProj y b a|
  let E₂ : (Fin (m + 2) → ℝ) → ℝ := fun y =>
    |∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
      ambientUnitNormalDeriv S.Phi y a b * sphereProj y b a|
  have hE_col : ContinuousOn (fun p : UnitSphere (m + 1) => 2 * E₁ p.1 + E₂ p.1) C_col := by
    have hc1 : ContinuousOn E₁ (regularOpenSet S.Phi) :=
      (continuousOn_finsetSum Finset.univ (fun a _ =>
        continuousOn_finsetSum Finset.univ (fun b _ =>
          ((((continuous_apply b).sub continuous_const).continuousOn.mul (hnu a).1).mul
            (hsp_c b a))))).abs
    have hc2 : ContinuousOn E₂ (regularOpenSet S.Phi) :=
      (continuousOn_finsetSum Finset.univ (fun a _ =>
        continuousOn_finsetSum Finset.univ (fun b _ =>
          (hdnu_c a b).mul (hsp_c b a)))).abs
    exact ((continuousOn_const.mul hc1).add hc2).comp
      (continuous_unitSphere_val (m + 1)).continuousOn (fun p hp => (hcollar p hp).1)
  obtain ⟨q_max, _, hq_max⟩ := hC_compact.exists_isMaxOn ⟨q₀, hq₀_col⟩ hE_col
  let K₀ : ℝ := (2 * E₁ q_max.1 + E₂ q_max.1) + 1
  have hK₀_pos : 0 < K₀ := by
    dsimp [K₀, E₁, E₂]; exact add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  -- Lipschitz bound `|Φ(p)| ≤ L₁ * ρ` on `UnitSphere (m + 1)`:
  have hPhi_lip_ex : ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (p : UnitSphere (m + 1)) {ρ : ℝ}, 0 < ρ →
        vecNormSq (fun i => p.1 i - x₀ i) ≤ ρ ^ 2 → |S.Phi.val p.1| ≤ L₁ * ρ := by
    let box3 : Set (Fin (m + 2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-3 : ℝ) 3)
    have hbox3_compact : IsCompact box3 := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hbox3_ne : box3.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
    have hLk_ex : ∀ k : Fin (m + 2), ∃ Lk : ℝ, 0 ≤ Lk ∧ ∀ z ∈ box3, |S.Phi.grad z k| ≤ Lk := by
      intro k
      obtain ⟨zk, _, hzk⟩ := hbox3_compact.exists_isMaxOn hbox3_ne
        (((continuous_apply k).comp S.Phi.grad_continuous).abs.continuousOn)
      exact ⟨|S.Phi.grad zk k|, abs_nonneg _, fun z hz => hzk hz⟩
    choose Lk hLk using hLk_ex
    refine ⟨(∑ k : Fin (m + 2), Lk k) + 1,
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun k _ => (hLk k).1)) zero_lt_one,
      fun p {ρ} hρ hp_ball => ?_⟩
    have hp_coord : ∀ k : Fin (m + 2), |p.1 k - x₀ k| ≤ ρ := by
      intro k
      have hk : (p.1 k - x₀ k) ^ 2 ≤ vecNormSq (fun i => p.1 i - x₀ i) := by
        unfold vecNormSq
        exact Finset.single_le_sum (fun i _ => sq_nonneg (p.1 i - x₀ i)) (Finset.mem_univ k)
      have h1 : |p.1 k - x₀ k| ^ 2 ≤ ρ ^ 2 := by rw [sq_abs]; exact le_trans hk hp_ball
      nlinarith [abs_nonneg (p.1 k - x₀ k)]
    have hunit_coord : ∀ (q : UnitSphere (m + 1)) (j : Fin (m + 2)), |q.1 j| ≤ 1 := by
      intro q j
      have hle : (q.1 j) ^ 2 ≤ vecNormSq q.1 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : |q.1 j| ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [sq_abs]; linarith [q.2]
      nlinarith [abs_nonneg (q.1 j)]
    have hp_le2 : ∀ k : Fin (m + 2), |p.1 k - x₀ k| ≤ 2 := by
      intro k
      linarith [abs_sub (p.1 k) (x₀ k), hunit_coord p k, hunit_coord q₀ k]
    obtain ⟨ξ, hξ_box, _, hdiff⟩ := exists_coord_mvt_box
      (twiceDiff_val_hasContPartialsOn S.Phi Set.univ)
      (x := x₀) (y := p.1) (r := 2) (fun _ _ => trivial) hp_le2
    rw [hx₀0, sub_zero] at hdiff
    rw [hdiff]
    have hξ_in3 : ∀ k : Fin (m + 2), ξ k ∈ box3 := by
      intro k j _
      have h1 : |ξ k j - x₀ j| ≤ 2 := le_trans (hξ_box k j) (hp_le2 j)
      have h2 : |x₀ j| ≤ 1 := hunit_coord q₀ j
      have hb1 := abs_le.mp h1; have hb2 := abs_le.mp h2
      exact ⟨by linarith, by linarith⟩
    calc |∑ k : Fin (m + 2), S.Phi.grad (ξ k) k * (p.1 k - x₀ k)|
        ≤ ∑ k : Fin (m + 2), |S.Phi.grad (ξ k) k * (p.1 k - x₀ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (m + 2), |S.Phi.grad (ξ k) k| * |p.1 k - x₀ k| :=
          Finset.sum_congr rfl (fun k _ => abs_mul _ _)
      _ ≤ ∑ k : Fin (m + 2), Lk k * ρ :=
          Finset.sum_le_sum (fun k _ =>
            mul_le_mul ((hLk k).2 (ξ k) (hξ_in3 k)) (hp_coord k) (abs_nonneg _) (hLk k).1)
      _ = (∑ k : Fin (m + 2), Lk k) * ρ := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ k : Fin (m + 2), Lk k) + 1) * ρ :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hρ)
  obtain ⟨L₁, hL₁_pos, hPhi_lip⟩ := hPhi_lip_ex
  let C₂ : ℝ := 2 * (collarHalfWidth S) ^ 2 * K₀ / collarGradMin S + 1
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  let c₁ : ℝ := min (min 1 (collarHalfWidth S / 2)) (1 / (2 * C₂))
  have hc₁_pos : 0 < c₁ := lt_min (lt_min zero_lt_one (half_pos hδ₀_pos)) (by positivity)
  have hc₁_le1 : c₁ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₁_le_C : c₁ ≤ 1 / (2 * C₂) := min_le_right _ _
  let ρ₀ : ℝ := min 1 ((collarHalfWidth S) ^ 2 / (2 * L₁))
  have hρ₀_pos : 0 < ρ₀ := lt_min zero_lt_one (by positivity)
  have hρ₀_le1 : ρ₀ ≤ 1 := min_le_left _ _
  have hρ₀_le_L : ρ₀ ≤ (collarHalfWidth S) ^ 2 / (2 * L₁) := min_le_right _ _
  obtain ⟨C_sp, K, hCsp_pos, _, hball_sp⟩ := sphereRiemannianIntegral_ball_lower_bound m
  let c_bump : ℝ := (Real.exp (-1) / (1 + Real.exp 1) ^ 2) * (1 / (collarHalfWidth S) ^ 2)
  have hcbump_pos : 0 < c_bump := by dsimp [c_bump]; positivity
  let C₃ : ℝ := (1 / 2) * C_sp * (c_bump * collarGradMin S * Real.exp (-1)) * (ρ₀ * c₁) ^ K
  have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  let Vol_S : ℝ := (minimalSurfaceRiemannianIntegral S).eval (fun _ => 1) (pcont_const 1)
  have hVolS_pos : 0 < Vol_S := minimalSurfaceRiemannianIntegral_vol_pos S
  let B_exp : ℝ := (r₀ ^ 2 / ((K : ℝ) + 1)) ^ (K + 1)
  have hBexp_pos : 0 < B_exp := by dsimp [B_exp]; positivity
  let α : ℝ := max 1 (((2 * Vol_S / C₃) + 1) / B_exp)
  have hα_ge1 : 1 ≤ α := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  let δ_α : ℝ := c₁ / α
  have hδα_pos : 0 < δ_α := div_pos hc₁_pos hα_pos
  have hδα_le1 : δ_α ≤ 1 := le_trans (div_le_self (le_of_lt hc₁_pos) hα_ge1) hc₁_le1
  have hφ_c : Continuous (gaussTest x₀ α) := gaussTest_continuous x₀ α
  have hφ_p : HasContPartialsOn (regularOpenSet S.Phi) (gaussTest x₀ α) (gaussTestGrad x₀ α) :=
    gaussTest_hasContPartialsOn (regularOpenSet S.Phi) x₀ α
  -- Step A: `(1 / 2) * Ĩ_{δ_α}(φ_α) ≤ I_S(φ_α)`:
  have hIS_φ_ge :
      (1 / 2 : ℝ) * coareaApprox S δ_α hδα_pos (gaussTest x₀ α) hφ_c ≤
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => gaussTest x₀ α p.1)
          (hφ_c.comp continuous_subtype_val) := by
    rw [minimalSurfaceRiemannianIntegral_ambient_eq S (gaussTest x₀ α) hφ_c]
    have hε_half : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ δ_α →
        (1 / 2 : ℝ) * coareaApprox S δ_α hδα_pos (gaussTest x₀ α) hφ_c ≤
          coareaApprox S ε hε (gaussTest x₀ α) hφ_c := by
      intro ε hε hεδ
      have hst := (coareaApprox_normal_stokes_bounds S hφ_c hφ_p hε hεδ).2
        (K_B := K₀ * α) (by positivity) (fun p hp => by
          refine ⟨le_of_lt (gaussTest_pos x₀ α p.1), ?_⟩
          have hsplit :
              (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                (gaussTestGrad x₀ α p.1 b * sphereUnitNormalVec S.Phi p.1 a +
                  gaussTest x₀ α p.1 * ambientUnitNormalDeriv S.Phi p.1 a b) *
                sphereProj p.1 b a) =
              gaussTest x₀ α p.1 *
                ((-2 * α) * (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                    (p.1 b - x₀ b) * sphereUnitNormalVec S.Phi p.1 a * sphereProj p.1 b a) +
                  (∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                    ambientUnitNormalDeriv S.Phi p.1 a b * sphereProj p.1 b a)) := by
            unfold gaussTestGrad
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun b _ => by ring)
          have htri := abs_add_le
            ((-2 * α) * ∑ a, ∑ b, (p.1 b - x₀ b) * sphereUnitNormalVec S.Phi p.1 a * sphereProj p.1 b a)
            (∑ a, ∑ b, ambientUnitNormalDeriv S.Phi p.1 a b * sphereProj p.1 b a)
          have habs2 : |-2 * α| = 2 * α := by
            rw [neg_mul, abs_neg, abs_of_pos (mul_pos two_pos hα_pos)]
          rw [abs_mul, habs2] at htri
          change _ ≤ 2 * α * E₁ p.1 + E₂ p.1 at htri
          have hmax_p : 2 * E₁ p.1 + E₂ p.1 ≤ K₀ := by
            have hm := hq_max hp; dsimp [K₀] at *; linarith
          have hE_nn : 0 ≤ E₂ p.1 := abs_nonneg _
          have hlin : 2 * α * E₁ p.1 + E₂ p.1 ≤ K₀ * α := by
            calc 2 * α * E₁ p.1 + E₂ p.1
                ≤ 2 * α * E₁ p.1 + α * E₂ p.1 := by nlinarith
              _ = (2 * E₁ p.1 + E₂ p.1) * α := by ring
              _ ≤ K₀ * α := mul_le_mul_of_nonneg_right hmax_p (le_of_lt hα_pos)
          have hcomb := le_trans htri hlin
          calc |∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                  (gaussTestGrad x₀ α p.1 b * sphereUnitNormalVec S.Phi p.1 a +
                    gaussTest x₀ α p.1 * ambientUnitNormalDeriv S.Phi p.1 a b) *
                  sphereProj p.1 b a|
              = gaussTest x₀ α p.1 *
                  |(-2 * α) * (∑ a, ∑ b, (p.1 b - x₀ b) * sphereUnitNormalVec S.Phi p.1 a * sphereProj p.1 b a) +
                    (∑ a, ∑ b, ambientUnitNormalDeriv S.Phi p.1 a b * sphereProj p.1 b a)| := by
                rw [hsplit, abs_mul, abs_of_pos (gaussTest_pos x₀ α p.1)]
            _ ≤ gaussTest x₀ α p.1 * (K₀ * α) :=
                mul_le_mul_of_nonneg_left hcomb (le_of_lt (gaussTest_pos x₀ α p.1))
            _ = K₀ * α * gaussTest x₀ α p.1 := by ring)
      have hcoeff : (2 * (collarHalfWidth S) ^ 2 * (K₀ * α) / collarGradMin S) * δ_α ≤ 1 / 2 := by
        have h1 : (2 * (collarHalfWidth S) ^ 2 * (K₀ * α) / collarGradMin S) * δ_α =
            (2 * (collarHalfWidth S) ^ 2 * K₀ / collarGradMin S) * c₁ := by
          dsimp [δ_α]; field_simp [ne_of_gt hα_pos, ne_of_gt hgmin_pos]
        rw [h1]
        calc (2 * (collarHalfWidth S) ^ 2 * K₀ / collarGradMin S) * c₁
            ≤ C₂ * c₁ := mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (le_of_lt hc₁_pos)
          _ ≤ C₂ * (1 / (2 * C₂)) := mul_le_mul_of_nonneg_left hc₁_le_C (le_of_lt hC₂_pos)
          _ = 1 / 2 := by field_simp [ne_of_gt hC₂_pos]
      have hnn_int : 0 ≤ coareaApprox S δ_α hδα_pos (gaussTest x₀ α) hφ_c :=
        coareaApprox_nonneg S hδα_pos hφ_c (fun p => le_of_lt (gaussTest_pos x₀ α p.1))
      have habs := abs_le.mp (le_trans hst (mul_le_mul_of_nonneg_right hcoeff hnn_int))
      linarith
    by_contra hnot
    rw [not_le] at hnot
    let η := ((1 / 2 : ℝ) * coareaApprox S δ_α hδα_pos (gaussTest x₀ α) hφ_c -
        coareaAmbientLimit S (gaussTest x₀ α) hφ_c) / 2
    obtain ⟨Δ, hΔ_pos, hΔ⟩ := coareaAmbientLimit_spec S hφ_c η (by dsimp [η]; linarith)
    let ε := min δ_α Δ / 2
    have hε : 0 < ε := half_pos (lt_min hδα_pos hΔ_pos)
    have h1 := hε_half hε (le_of_lt (lt_of_lt_of_le (half_lt_self (lt_min hδα_pos hΔ_pos))
      (min_le_left _ _)))
    have h2 := abs_lt.mp (hΔ hε (lt_of_lt_of_le (half_lt_self (lt_min hδα_pos hΔ_pos))
      (min_le_right _ _)))
    dsimp [η] at h2
    linarith
  -- Step B: Lower bound `(1 / 2) * Ĩ_{δ_α}(φ_α) ≥ C₃ / α ^ K`:
  let ρ_α : ℝ := ρ₀ * δ_α
  have hρα_pos : 0 < ρ_α := mul_pos hρ₀_pos hδα_pos
  have hρα_le1 : ρ_α ≤ 1 := by
    calc ρ_α ≤ 1 * 1 := mul_le_mul hρ₀_le1 hδα_le1 (le_of_lt hδα_pos) zero_le_one
      _ = 1 := mul_one 1
  have hball_low :
      C₃ / α ^ K ≤ (1 / 2 : ℝ) * coareaApprox S δ_α hδα_pos (gaussTest x₀ α) hφ_c := by
    have hsp := hball_sp q₀ (ρ := ρ_α) (c := c_bump * collarGradMin S * Real.exp (-1))
      hρα_pos hρα_le1 (by positivity)
      (continuous_coareaDensity S hδα_pos hφ_c)
      (fun p => mul_nonneg (mul_nonneg (coareaBump_nonneg hδα_pos _) (Real.sqrt_nonneg _))
        (le_of_lt (gaussTest_pos x₀ α p.1)))
      (fun p hp_ball => by
        unfold coareaDensity
        have hs_le : |S.Phi.val p.1| ≤ ((collarHalfWidth S) ^ 2 / 2) * δ_α := by
          calc |S.Phi.val p.1| ≤ L₁ * (ρ₀ * δ_α) := hPhi_lip p hρα_pos hp_ball
            _ ≤ L₁ * (((collarHalfWidth S) ^ 2 / (2 * L₁)) * δ_α) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hρ₀_le_L (le_of_lt hδα_pos)) (le_of_lt hL₁_pos)
            _ = ((collarHalfWidth S) ^ 2 / 2) * δ_α := by field_simp [ne_of_gt hL₁_pos]
        have hs_col : |S.Phi.val p.1| ≤ collarHalfWidth S := by
          have hd2 : (collarHalfWidth S) ^ 2 ≤ collarHalfWidth S * (1 / 2) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hδ₀_le (le_of_lt hδ₀_pos)
          nlinarith
        have hG_ge : collarGradMin S ≤ Real.sqrt (vecNormSq (sphereGradientVec S.Phi p.1)) :=
          (hcollar p hs_col).2
        have hbump_ge : c_bump ≤ coareaBump (collarHalfWidth S) δ_α (S.Phi.val p.1) :=
          coareaBump_lower_bound_of_small hδ₀_pos hδ₀_le hδα_pos hδα_le1 hs_le
        have hφ_ge : Real.exp (-1) ≤ gaussTest x₀ α p.1 := by
          unfold gaussTest
          refine Real.exp_le_exp.mpr ?_
          have hα_ρ2 : α * ρ_α ^ 2 ≤ 1 := by
            have hrc_le1 : (ρ₀ * c₁) ^ 2 ≤ 1 := by
              have hrc : ρ₀ * c₁ ≤ 1 := by
                calc ρ₀ * c₁ ≤ 1 * 1 := mul_le_mul hρ₀_le1 hc₁_le1 (le_of_lt hc₁_pos) zero_le_one
                  _ = 1 := mul_one 1
              nlinarith [mul_pos hρ₀_pos hc₁_pos]
            have heq : α * ρ_α ^ 2 = (ρ₀ * c₁) ^ 2 / α := by
              dsimp [ρ_α, δ_α]; field_simp [ne_of_gt hα_pos]
            rw [heq]
            exact (div_le_one hα_pos).mpr (le_trans hrc_le1 hα_ge1)
          have h1 : α * vecNormSq (fun i => p.1 i - x₀ i) ≤ α * ρ_α ^ 2 :=
            mul_le_mul_of_nonneg_left hp_ball (le_of_lt hα_pos)
          linarith
        exact mul_le_mul (mul_le_mul hbump_ge hG_ge (le_of_lt hgmin_pos)
          (le_trans (le_of_lt hcbump_pos) hbump_ge))
          hφ_ge (le_of_lt (Real.exp_pos (-1)))
          (mul_nonneg (le_trans (le_of_lt hcbump_pos) hbump_ge) (Real.sqrt_nonneg _)))
    have heq_c3 : (1 / 2 : ℝ) * (C_sp * (c_bump * collarGradMin S * Real.exp (-1)) * ρ_α ^ K) =
        C₃ / α ^ K := by
      dsimp [C₃, ρ_α, δ_α]
      have hrac : ρ₀ * (c₁ / α) = (ρ₀ * c₁) / α := (mul_div_assoc ρ₀ c₁ α).symm
      rw [hrac, div_pow]
      ring
    unfold coareaApprox
    rw [← heq_c3]
    exact mul_le_mul_of_nonneg_left hsp (by norm_num : (0 : ℝ) ≤ 1 / 2)
  -- Step C: Compare `C₃ / α ^ K` against `exp(-α r₀²) * Vol_S` using `pow_div_le_exp`:
  have htail_lt : Real.exp (-α * r₀ ^ 2) * Vol_S < (1 / 2 : ℝ) * (C₃ / α ^ K) := by
    have hexp_ge : (2 * Vol_S / C₃) * α ^ K < Real.exp (α * r₀ ^ 2) := by
      have hp := pow_div_le_exp (v := α * r₀ ^ 2) (by positivity) (K + 1)
      have hfactor : (α * r₀ ^ 2 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) = (B_exp * α) * α ^ K := by
        dsimp [B_exp]; push_cast
        rw [mul_div_assoc, mul_pow, pow_succ]
        ring
      rw [hfactor] at hp
      have hBα : 2 * Vol_S / C₃ < B_exp * α := by
        have hge : ((2 * Vol_S / C₃) + 1) / B_exp ≤ α := le_max_right _ _
        have hmul := (div_le_iff₀ hBexp_pos).mp hge
        linarith
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hBα (pow_pos hα_pos K)) hp
    have hexp_neg : Real.exp (-α * r₀ ^ 2) = 1 / Real.exp (α * r₀ ^ 2) := by
      rw [neg_mul, Real.exp_neg, one_div]
    rw [hexp_neg]
    have hden_pos : 0 < Real.exp (α * r₀ ^ 2) := Real.exp_pos _
    have hαK_pos : 0 < α ^ K := pow_pos hα_pos K
    have hcross : Vol_S * (2 * α ^ K) < C₃ * Real.exp (α * r₀ ^ 2) := by
      have h1 := mul_lt_mul_of_pos_left hexp_ge hC₃_pos
      have hsimp : C₃ * ((2 * Vol_S / C₃) * α ^ K) = Vol_S * (2 * α ^ K) := by
        field_simp [ne_of_gt hC₃_pos]
      rw [hsimp] at h1
      exact h1
    calc (1 / Real.exp (α * r₀ ^ 2)) * Vol_S
        = Vol_S / Real.exp (α * r₀ ^ 2) := by ring
      _ < (C₃ / (2 * α ^ K)) := by
          rw [div_lt_div_iff₀ hden_pos (by positivity)]
          exact hcross
      _ = (1 / 2 : ℝ) * (C₃ / α ^ K) := by ring
  -- Step D: Combine domination on `S.carrier` with Steps A–C:
  have hc_φ_car : Continuous (fun p : S.carrier => gaussTest x₀ α p.1) :=
    hφ_c.comp continuous_subtype_val
  have hc_dom_car : Continuous (fun p : S.carrier => (1 / c₀) * g p + Real.exp (-α * r₀ ^ 2)) :=
    pcont_add (pcont_const_mul (1 / c₀) hg) (pcont_const _)
  have hint_dom := (minimalSurfaceRiemannianIntegral S).mono hc_φ_car hc_dom_car
    (hdom_carrier hα_pos)
  rw [(minimalSurfaceRiemannianIntegral S).map_add _ _
      (pcont_const_mul (1 / c₀) hg) (pcont_const _) (hab := hc_dom_car),
    (minimalSurfaceRiemannianIntegral S).map_const_mul (1 / c₀) g hg
      (hcf := pcont_const_mul (1 / c₀) hg),
    (minimalSurfaceRiemannianIntegral S).eval_const] at hint_dom
  change (minimalSurfaceRiemannianIntegral S).eval _ hc_φ_car ≤
    (1 / c₀) * (minimalSurfaceRiemannianIntegral S).eval g hg +
      Real.exp (-α * r₀ ^ 2) * Vol_S at hint_dom
  have hpos_div : 0 < (1 / c₀) * (minimalSurfaceRiemannianIntegral S).eval g hg := by
    have hchain : C₃ / α ^ K ≤
        (1 / c₀) * (minimalSurfaceRiemannianIntegral S).eval g hg +
          Real.exp (-α * r₀ ^ 2) * Vol_S :=
      le_trans hball_low (le_trans hIS_φ_ge hint_dom)
    have hsub_ge :
        C₃ / α ^ K - Real.exp (-α * r₀ ^ 2) * Vol_S ≤
          (1 / c₀) * (minimalSurfaceRiemannianIntegral S).eval g hg :=
      sub_le_iff_le_add.mpr hchain
    have hc3_half_pos : 0 < (1 / 2 : ℝ) * (C₃ / α ^ K) :=
      mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hC₃_pos (pow_pos hα_pos K))
    have hhalf_lt_sub :
        (1 / 2 : ℝ) * (C₃ / α ^ K) < C₃ / α ^ K - Real.exp (-α * r₀ ^ 2) * Vol_S := by
      calc (1 / 2 : ℝ) * (C₃ / α ^ K)
          < (1 / 2 : ℝ) * (C₃ / α ^ K) + ((1 / 2 : ℝ) * (C₃ / α ^ K) - Real.exp (-α * r₀ ^ 2) * Vol_S) :=
            lt_add_of_pos_right _ (sub_pos.mpr htail_lt)
        _ = C₃ / α ^ K - Real.exp (-α * r₀ ^ 2) * Vol_S := by ring
    exact lt_trans hc3_half_pos (lt_of_lt_of_le hhalf_lt_sub hsub_ge)
  exact pos_of_mul_pos_right hpos_div (by positivity)

/-- **Faithfulness of `minimalSurfaceRiemannianIntegral S`**:
any continuous `g ≥ 0` on `S.carrier` with `∫_S g dσ_S = 0` vanishes at every point of `S.carrier`. -/
theorem minimalSurfaceRiemannianIntegral_faithful {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (g : S.carrier → ℝ) (hg : Continuous g)
    (hnn : ∀ p : S.carrier, 0 ≤ g p)
    (hzero : (minimalSurfaceRiemannianIntegral S).eval g hg = 0) :
    ∀ p : S.carrier, g p = 0 := by
  intro p₀
  rcases eq_or_lt_of_le (hnn p₀) with h0 | hgt
  · exact h0.symm
  · exfalso
    have hpos := minimalSurfaceRiemannianIntegral_pos_of_pos_at S p₀ hg hnn hgt
    linarith

lemma minimalSurface_sq_integral_pos_of_exists_ne_zero {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {g : S.carrier → ℝ} (hg : Continuous g) (hne : ∃ p : S.carrier, g p ≠ 0) :
    0 < (minimalSurfaceRiemannianIntegral S).eval (fun p => (g p) ^ 2) (pcont_sq hg) := by
  obtain ⟨p₀, hp₀⟩ := hne
  exact minimalSurfaceRiemannianIntegral_pos_of_pos_at S p₀ (pcont_sq hg)
    (fun _ => sq_nonneg _) (sq_pos_of_ne_zero hp₀)

/-! ## Section 5: Smooth Plateau Cutoff and Intrinsic Tangential Stokes Theorem on `S` -/

/-- Globally `C¹` 1D plateau cutoff `η_{s₀}(s) = bell1DPrim (3 - 2 (s / s₀)²)` equal to `1` on
`{|s| ≤ s₀}` and `0` on `{2 s₀ ≤ |s|}`. -/
noncomputable def plateauCutoff (s₀ s : ℝ) : ℝ :=
  bell1DPrim (3 - 2 * (s / s₀) ^ 2)

noncomputable def plateauCutoffDeriv (s₀ s : ℝ) : ℝ :=
  bell1D (3 - 2 * (s / s₀) ^ 2) * (-4 * s / s₀ ^ 2)

lemma hasDerivAt_plateauCutoff {s₀ : ℝ} (hs₀ : 0 < s₀) (s : ℝ) :
    HasDerivAt (plateauCutoff s₀) (plateauCutoffDeriv s₀ s) s := by
  have harg : HasDerivAt (fun x : ℝ => 3 - 2 * (x / s₀) ^ 2) (-4 * s / s₀ ^ 2) s := by
    have h1 : HasDerivAt (fun x : ℝ => x / s₀) (1 / s₀) s := phd_div_const (hasDerivAt_id' s) s₀
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x / s₀) ^ 2) (2 * (2 * (s / s₀) * (1 / s₀))) s :=
      phd_const_mul 2 (phd_sq h1)
    refine (phd_sub (hasDerivAt_const s (3 : ℝ)) h2).congr_deriv ?_
    field_simp [ne_of_gt hs₀]; ring
  exact HasDerivAt.comp s (hasDerivAt_bell1DPrim (3 - 2 * (s / s₀) ^ 2)) harg

lemma continuous_plateauCutoffDeriv (s₀ : ℝ) :
    Continuous (plateauCutoffDeriv s₀) := by
  unfold plateauCutoffDeriv
  have harg_c : Continuous (fun s : ℝ => 3 - 2 * (s / s₀) ^ 2) :=
    pcont_sub (pcont_const 3)
      (pcont_const_mul 2 (pcont_sq (pcont_div_const continuous_id s₀)))
  have hlin_c : Continuous (fun s : ℝ => -4 * s / s₀ ^ 2) :=
    pcont_div_const (pcont_const_mul (-4) continuous_id) (s₀ ^ 2)
  exact pcont_mul (continuous_bell1D.comp harg_c) hlin_c

lemma plateauCutoff_eq_one_of_le {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : |s| ≤ s₀) :
    plateauCutoff s₀ s = 1 ∧ plateauCutoffDeriv s₀ s = 0 := by
  have hsq : (s / s₀) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hs₀), ← sq_abs]
    nlinarith [abs_nonneg s]
  have hge1 : 1 ≤ 3 - 2 * (s / s₀) ^ 2 := by linarith
  have habs_ge1 : 1 ≤ |3 - 2 * (s / s₀) ^ 2| :=
    le_trans hge1 (le_abs_self _)
  refine ⟨?_, ?_⟩
  · unfold plateauCutoff bell1DPrim
    rw [if_neg (by linarith), if_pos hge1]
  · unfold plateauCutoffDeriv
    rw [bell1D_eq_zero_of_ge habs_ge1, zero_mul]

lemma plateauCutoff_eq_zero_of_ge {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 2 * s₀ ≤ |s|) :
    plateauCutoff s₀ s = 0 ∧ plateauCutoffDeriv s₀ s = 0 := by
  have hsq : 4 ≤ (s / s₀) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs₀)]
    have h1 : (2 * s₀) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_abs] at h1
    linarith
  have hle_neg1 : 3 - 2 * (s / s₀) ^ 2 ≤ -1 := by linarith
  have habs_ge1 : 1 ≤ |3 - 2 * (s / s₀) ^ 2| := by
    rw [abs_of_neg (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · unfold plateauCutoff bell1DPrim
    rw [if_pos hle_neg1]
  · unfold plateauCutoffDeriv
    rw [bell1D_eq_zero_of_ge habs_ge1, zero_mul]

/-- **Intrinsic Tangential Stokes Theorem on Any Open Neighborhood `U ⊇ S.carrierSet`**:
for every open set `U ⊆ ℝ^{m+2}` containing `S.carrierSet` and every `C¹` vector field `W` on `U`
tangent to `S` on `S.carrier`, `∫_S div_S W dσ_S = 0`. -/
theorem minimalSurfaceRiemannianIntegral_stokes_open {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {U : Set (Fin (m + 2) → ℝ)} (hU : IsOpen U) (hsub : S.carrierSet ⊆ U)
    (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (hDW : ∀ i : Fin (m + 2), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j))
    (hW_tan : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2), tangentialProjectorEntry S.Phi x i j * W x j) = W x i) :
    let hDiv_cont : Continuous (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1) := by
      have hP := (ambient_basic_hasContPartialsOn S.Phi).2.2.2
      have hΩ_sub : S.carrierSet ⊆ U ∩ regularOpenSet S.Phi :=
        fun x hx => ⟨hsub hx, S.hRegular x hx.1 hx.2⟩
      have hc : ContinuousOn (fun y => tangentialDivExpr S.Phi DW y) (U ∩ regularOpenSet S.Phi) := by
        unfold tangentialDivExpr
        exact continuousOn_finsetSum Finset.univ (fun i _ =>
          continuousOn_finsetSum Finset.univ (fun j _ =>
            ((hP i j).1.mono Set.inter_subset_right).mul
              (((hDW i).grad_contOn j).mono Set.inter_subset_left)))
      exact hc.comp_continuous continuous_subtype_val (fun p => hΩ_sub p.2)
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1) hDiv_cont = 0 := by
  intro hDiv_cont
  let δ₀ := collarHalfWidth S
  obtain ⟨hδ₀_pos, _, _, hcollar⟩ := collarHalfWidth_spec S
  -- Step 1: Find `s_U > 0` (`2 * s_U ≤ δ₀`) so `{p ∈ S^{m+1} | |Φ(p)| ≤ 2 s_U} ⊆ U`:
  let K_out : Set (UnitSphere (m + 1)) :=
    ((Subtype.val : UnitSphere (m + 1) → Fin (m + 2) → ℝ) ⁻¹' U)ᶜ
  have hK_closed : IsClosed K_out :=
    (hU.preimage (continuous_unitSphere_val (m + 1))).isClosed_compl
  have hK_compact : IsCompact K_out := hK_closed.isCompact
  have hsU_ex : ∃ s_U : ℝ, 0 < s_U ∧ 2 * s_U ≤ δ₀ ∧
      ∀ p : UnitSphere (m + 1), |S.Phi.val p.1| ≤ 2 * s_U → p.1 ∈ U := by
    by_cases hKne : K_out.Nonempty
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hK_compact.exists_isMinOn hKne
        ((S.Phi.continuous_val.comp (continuous_unitSphere_val (m + 1))).abs.continuousOn)
      have hq₀_ne : S.Phi.val q₀.1 ≠ 0 := by
        intro h0
        have hmem_U : q₀.1 ∈ U := hsub ⟨q₀.2, h0⟩
        exact hq₀_mem hmem_U
      let s_U := min (δ₀ / 2) (|S.Phi.val q₀.1| / 4)
      refine ⟨s_U, lt_min (half_pos hδ₀_pos) (by positivity),
        by have h1 : s_U ≤ δ₀ / 2 := min_le_left _ _; linarith, fun p hp => ?_⟩
      by_contra hnot_U
      have hmin : |S.Phi.val q₀.1| ≤ |S.Phi.val p.1| := hq₀_min (show p ∈ K_out from hnot_U)
      have h2 : |S.Phi.val p.1| ≤ |S.Phi.val q₀.1| / 2 := by
        have hs2 : s_U ≤ |S.Phi.val q₀.1| / 4 := min_le_right _ _
        linarith
      have hpos_q : 0 < |S.Phi.val q₀.1| := abs_pos.mpr hq₀_ne
      linarith
    · refine ⟨δ₀ / 2, half_pos hδ₀_pos, by linarith, fun p _ => ?_⟩
      by_contra hnot_U
      exact hKne ⟨p, hnot_U⟩
  obtain ⟨s_U, hsU_pos, hsU_le, hsU_in_U⟩ := hsU_ex
  -- Step 2: Build the `C¹` ambient open cover `Ω = Ω₁ ∪ Ω₂` of `UnitSphere (m + 1)`:
  let Ω₁ : Set (Fin (m + 2) → ℝ) := U ∩ regularOpenSet S.Phi
  have hΩ₁ : IsOpen Ω₁ := hU.inter (isOpen_regularOpenSet S.Phi)
  let Ω₂ : Set (Fin (m + 2) → ℝ) := {y | 2 * s_U < |S.Phi.val y|}
  have hΩ₂ : IsOpen Ω₂ := isOpen_lt continuous_const S.Phi.continuous_val.abs
  let Ω : Set (Fin (m + 2) → ℝ) := Ω₁ ∪ Ω₂
  have hΩ : IsOpen Ω := hΩ₁.union hΩ₂
  have hcov_sp : ∀ p : UnitSphere (m + 1), p.1 ∈ Ω := by
    intro p
    by_cases hp : |S.Phi.val p.1| ≤ 2 * s_U
    · exact Or.inl ⟨hsU_in_U p hp, (hcollar p (le_trans hp hsU_le)).1⟩
    · rw [not_le] at hp; exact Or.inr hp
  -- Step 3: Cut off `W` by `plateauCutoff s_U (Φ(y))` and project tangentially:
  have hW_c : ∀ c : Fin (m + 2), ContinuousOn (fun y => W y c) U :=
    fun c => (hDW c).continuousOn_of_isOpen hU
  let W_cut : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
    fun y c => plateauCutoff s_U (S.Phi.val y) * W y c
  let DW_cut : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y c b =>
      (plateauCutoffDeriv s_U (S.Phi.val y) * S.Phi.grad y b) * W y c +
        plateauCutoff s_U (S.Phi.val y) * DW y c b
  have hWcut_glued : ∀ c : Fin (m + 2),
      ContinuousOn (fun y => W_cut y c) Ω ∧
        HasContPartialsOn Ω (fun y => W_cut y c) (fun y b => DW_cut y c b) := by
    intro c
    have hg := collarKernel_mul_hasContPartialsOn S.Phi hΩ₁
      (s₀ := 2 * s_U) (continuous_plateauCutoffDeriv s_U) (hasDerivAt_plateauCutoff hsU_pos)
      (fun s hs => plateauCutoff_eq_zero_of_ge hsU_pos hs)
      ((hW_c c).mono Set.inter_subset_left) ((hDW c).mono Set.inter_subset_left)
    exact ⟨hg.2.1, hg.2.2⟩
  let V_cut : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
    fun y a => ∑ c : Fin (m + 2), tangentialProjectorEntry S.Phi y a c * W_cut y c
  let DV_cut : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
    fun y a b =>
      ∑ c : Fin (m + 2),
        (ambientProjectorDeriv S.Phi y a c b * W_cut y c +
          tangentialProjectorEntry S.Phi y a c * DW_cut y c b)
  let divPV_cut : (Fin (m + 2) → ℝ) → ℝ :=
    fun y => ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
      tangentialProjectorEntry S.Phi y a b * DV_cut y a b
  have hB_reg := ambient_basic_hasContPartialsOn S.Phi
  have hP := hB_reg.2.2.2
  have hVcut_Ω₁ : ∀ a : Fin (m + 2),
      ContinuousOn (fun y => V_cut y a) Ω₁ ∧
        HasContPartialsOn Ω₁ (fun y => V_cut y a) (fun y b => DV_cut y a b) := by
    intro a
    refine ⟨continuousOn_finsetSum Finset.univ (fun c _ =>
      ((hP a c).1.mono Set.inter_subset_right).mul
        ((hWcut_glued c).1.mono Set.subset_union_left)),
      HasContPartialsOn.finsetSum Finset.univ (fun c _ =>
        (((hP a c).2.mono Set.inter_subset_right).mul
          ((hP a c).1.mono Set.inter_subset_right)
          ((hWcut_glued c).1.mono Set.subset_union_left)
          ((hWcut_glued c).2.mono Set.subset_union_left)))⟩
  have hVcut_Ω₂ : ∀ y ∈ Ω₂,
      (∀ c : Fin (m + 2), W_cut y c = 0) ∧
      (∀ c b : Fin (m + 2), DW_cut y c b = 0) ∧
      (∀ a : Fin (m + 2), V_cut y a = 0) ∧
      (∀ a b : Fin (m + 2), DV_cut y a b = 0) ∧
      divPV_cut y = 0 := by
    intro y hy
    have hz := plateauCutoff_eq_zero_of_ge hsU_pos (le_of_lt hy)
    have h1 : ∀ c : Fin (m + 2), W_cut y c = 0 := fun c => by dsimp [W_cut]; rw [hz.1, zero_mul]
    have h2 : ∀ c b : Fin (m + 2), DW_cut y c b = 0 := fun c b => by
      dsimp [DW_cut]; rw [hz.1, hz.2]; ring
    have h3 : ∀ a : Fin (m + 2), V_cut y a = 0 := fun a =>
      Finset.sum_eq_zero (fun c _ => by rw [h1 c, mul_zero])
    have h4 : ∀ a b : Fin (m + 2), DV_cut y a b = 0 := fun a b =>
      Finset.sum_eq_zero (fun c _ => by rw [h1 c, h2 c b]; ring)
    have h5 : divPV_cut y = 0 :=
      Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by rw [h4 a b, mul_zero]))
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Step 4: Continuity of `divPV_cut` on `UnitSphere (m + 1)` and Tietze extension `U_div`:
  have hdP_c : ∀ a c b : Fin (m + 2),
      ContinuousOn (fun y => ambientProjectorDeriv S.Phi y a c b) (regularOpenSet S.Phi) :=
    fun a c b => (hP a c).2.grad_contOn b
  have hdivPV_Ω₁ : ContinuousOn divPV_cut Ω₁ :=
    continuousOn_finsetSum Finset.univ (fun a _ =>
      continuousOn_finsetSum Finset.univ (fun b _ =>
        ((hP a b).1.mono Set.inter_subset_right).mul
          (continuousOn_finsetSum Finset.univ (fun c _ =>
            (((hdP_c a c b).mono Set.inter_subset_right).mul
              ((hWcut_glued c).1.mono Set.subset_union_left)).add
            (((hP a c).1.mono Set.inter_subset_right).mul
              (((hWcut_glued c).2.grad_contOn b).mono Set.subset_union_left))))))
  have hdivPV_Ω₂ : ContinuousOn divPV_cut Ω₂ :=
    continuousOn_const.congr (fun y hy => (hVcut_Ω₂ y hy).2.2.2.2)
  have hdivPV_Ω : ContinuousOn divPV_cut Ω :=
    continuousOn_of_open_cover hΩ₁ hΩ₂ (Set.Subset.refl _) hdivPV_Ω₁ hdivPV_Ω₂
  have hdivPV_sp : Continuous (fun p : UnitSphere (m + 1) => divPV_cut p.1) :=
    hdivPV_Ω.comp_continuous (continuous_unitSphere_val (m + 1)) hcov_sp
  let U_div : C(Fin (m + 2) → ℝ, ℝ) :=
    Classical.choose
      (ContinuousMap.exists_restrict_eq (isClosed_unitSphereSet (m + 1)) ⟨_, hdivPV_sp⟩)
  have hU_div_sp : ∀ p : UnitSphere (m + 1), U_div p.1 = divPV_cut p.1 := by
    have hspec := Classical.choose_spec
      (ContinuousMap.exists_restrict_eq (isClosed_unitSphereSet (m + 1)) ⟨_, hdivPV_sp⟩)
    exact fun p => ContinuousMap.congr_fun hspec p
  -- Step 5: For EVERY `δ > 0`, `coareaApprox S δ hδ U_div = 0` identically by spherical Stokes!
  have happrox_zero : ∀ {δ : ℝ} (hδ : 0 < δ),
      coareaApprox S δ hδ U_div U_div.continuous = 0 := by
    intro δ hδ
    let G_fn : (Fin (m + 2) → ℝ) → ℝ :=
      fun y => Real.sqrt (vecNormSq (sphereGradientVec S.Phi y))
    let dG_fn : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
      fun y b =>
        (∑ r : Fin (m + 2), 2 * sphereGradientVec S.Phi y r * ambientSphereGradDeriv S.Phi y r b) /
          (2 * G_fn y)
    let F : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ :=
      fun y a => coareaBump δ₀ δ (S.Phi.val y) * (G_fn y * V_cut y a)
    let DF : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ :=
      fun y a b =>
        (coareaBumpDeriv δ₀ δ (S.Phi.val y) * S.Phi.grad y b) * (G_fn y * V_cut y a) +
          coareaBump δ₀ δ (S.Phi.val y) *
            (dG_fn y b * V_cut y a + G_fn y * DV_cut y a b)
    have hF_Ω₁ : ∀ a : Fin (m + 2),
        HasContPartialsOn Ω₁ (fun y => F y a) (fun y b => DF y a b) := by
      intro a
      have hbump_p : HasContPartialsOn Ω₁ (fun y => coareaBump δ₀ δ (S.Phi.val y))
          (fun y b => coareaBumpDeriv δ₀ δ (S.Phi.val y) * S.Phi.grad y b) :=
        HasContPartialsOn.comp_real S.Phi.continuous_val.continuousOn
          (twiceDiff_val_hasContPartialsOn S.Phi Ω₁)
          (continuous_coareaBumpDeriv hδ₀_pos hδ) (hasDerivAt_coareaBump hδ₀_pos hδ)
      have hbump_c : ContinuousOn (fun y => coareaBump δ₀ δ (S.Phi.val y)) Ω₁ :=
        ((continuous_coareaBump hδ₀_pos hδ).comp S.Phi.continuous_val).continuousOn
      have hGV_p : HasContPartialsOn Ω₁ (fun y => G_fn y * V_cut y a)
          (fun y b => dG_fn y b * V_cut y a + G_fn y * DV_cut y a b) :=
        (hB_reg.2.1.2.mono Set.inter_subset_right).mul
          (hB_reg.2.1.1.mono Set.inter_subset_right)
          (hVcut_Ω₁ a).1 (hVcut_Ω₁ a).2
      have hGV_c : ContinuousOn (fun y => G_fn y * V_cut y a) Ω₁ :=
        (hB_reg.2.1.1.mono Set.inter_subset_right).mul (hVcut_Ω₁ a).1
      exact hbump_p.mul hbump_c hGV_c hGV_p
    have hF_Ω₂ : ∀ a : Fin (m + 2),
        HasContPartialsOn Ω₂ (fun y => F y a) (fun y b => DF y a b) := by
      intro a
      refine (HasContPartialsOn.const Ω₂ 0).congr_open hΩ₂
        (fun y hy => ?_) (fun y hy b => ?_)
      · dsimp [F]; rw [(hVcut_Ω₂ y hy).2.2.1 a]; ring
      · dsimp [DF]; rw [(hVcut_Ω₂ y hy).2.2.1 a, (hVcut_Ω₂ y hy).2.2.2.1 a b]; ring
    have hF_Ω : ∀ a : Fin (m + 2),
        HasContPartialsOn Ω (fun y => F y a) (fun y b => DF y a b) :=
      fun a => HasContPartialsOn.of_open_cover hΩ₁ hΩ₂ (Set.Subset.refl _) (hF_Ω₁ a) (hF_Ω₂ a)
    have hF_cont : ∀ a : Fin (m + 2), ContinuousOn (fun y => F y a) Ω :=
      fun a => (hF_Ω a).continuousOn_of_isOpen hΩ
    have hF_tan : ∀ p : UnitSphere (m + 1), (∑ a : Fin (m + 2), F p.1 a * p.1 a) = 0 := by
      intro p
      by_cases hp : |S.Phi.val p.1| ≤ 2 * s_U
      · have hreg : 0 < vecNormSq (sphereGradientVec S.Phi p.1) :=
          (hcollar p (le_trans hp hsU_le)).1
        obtain ⟨hPsym, hPx, _, _, _⟩ := tangentialProjector_basic_props S.Phi p.2 hreg
        have hVx : (∑ a : Fin (m + 2), V_cut p.1 a * p.1 a) = 0 := by
          dsimp [V_cut]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun c _ => ?_)
          have hp_c : (∑ a : Fin (m + 2), tangentialProjectorEntry S.Phi p.1 a c * W_cut p.1 c * p.1 a) =
              W_cut p.1 c * (∑ a : Fin (m + 2), tangentialProjectorEntry S.Phi p.1 c a * p.1 a) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun a _ => by rw [hPsym a c]; ring)
          rw [hp_c, hPx c, mul_zero]
        have hpt : ∀ a : Fin (m + 2),
            F p.1 a * p.1 a = (coareaBump δ₀ δ (S.Phi.val p.1) * G_fn p.1) * (V_cut p.1 a * p.1 a) :=
          fun _ => by dsimp [F]; ring
        simp_rw [hpt, ← Finset.mul_sum, hVx, mul_zero]
      · rw [not_le] at hp
        refine Finset.sum_eq_zero (fun a _ => ?_)
        dsimp [F]; rw [(hVcut_Ω₂ p.1 hp).2.2.1 a]; ring
    have hstokes := sphereRiemannianIntegral_stokes m hΩ hcov_sp hF_cont hF_Ω hF_tan
    unfold coareaApprox
    rw [(sphereRiemannianIntegral m).eval_congr
      (continuous_coareaDensity S hδ U_div.continuous)
      (continuous_sphereDiv hcov_sp hF_Ω) (fun p => ?_)]
    · exact hstokes
    · rw [coareaDensity, hU_div_sp p]
      by_cases hp : |S.Phi.val p.1| ≤ 2 * s_U
      · have hreg : 0 < vecNormSq (sphereGradientVec S.Phi p.1) :=
          (hcollar p (le_trans hp hsU_le)).1
        have htan_id := pointwise_coarea_tangential_div_eq S.Phi p.2 hreg
          (W_cut p.1) (DW_cut p.1)
          (coareaBump δ₀ δ (S.Phi.val p.1)) (coareaBumpDeriv δ₀ δ (S.Phi.val p.1))
        unfold sphereDiv
        have hcongr :
            (∑ a : Fin (m + 2), ∑ b : Fin (m + 2), DF p.1 a b * sphereProj p.1 b a) =
              ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
                ((coareaBumpDeriv δ₀ δ (S.Phi.val p.1) * S.Phi.grad p.1 b * G_fn p.1 +
                    coareaBump δ₀ δ (S.Phi.val p.1) * dG_fn p.1 b) * V_cut p.1 a +
                  coareaBump δ₀ δ (S.Phi.val p.1) * G_fn p.1 * DV_cut p.1 a b) *
                sphereProj p.1 b a :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by dsimp [DF]; ring))
        rw [hcongr]
        exact htan_id.symm
      · rw [not_le] at hp
        have hz := hVcut_Ω₂ p.1 hp
        rw [hz.2.2.2.2, mul_zero]
        unfold sphereDiv
        symm
        refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        dsimp [DF]; rw [hz.2.2.1 a, hz.2.2.2.1 a b]; ring
  -- Step 6: Pass to `δ → 0⁺` and restrict `U_div` to `S.carrier`:
  have hlim_zero : coareaAmbientLimit S U_div U_div.continuous = 0 :=
    coareaAmbientLimit_unique S U_div.continuous (fun ε hε =>
      ⟨1, zero_lt_one, fun {δ} hδ _ => by rw [happrox_zero hδ, sub_zero, abs_zero]; exact hε⟩)
  have hcarrier_eq : ∀ p : S.carrier, tangentialDivExpr S.Phi DW p.1 = U_div p.1 := by
    intro p
    let x : Fin (m + 2) → ℝ := p.1
    have hx1 : vecNormSq x = 1 := p.2.1
    have hx0 : S.Phi.val x = 0 := p.2.2
    have hU_eq : U_div x = divPV_cut x := hU_div_sp ⟨x, hx1⟩
    refine Eq.trans ?_ hU_eq.symm
    have hplat := plateauCutoff_eq_one_of_le hsU_pos
      (s := S.Phi.val x) (by rw [hx0, abs_zero]; exact le_of_lt hsU_pos)
    have hW_eq : ∀ c : Fin (m + 2), W_cut x c = W x c := fun c => by
      dsimp [W_cut]; rw [hplat.1, one_mul]
    have hDW_eq : ∀ c b : Fin (m + 2), DW_cut x c b = DW x c b := fun c b => by
      dsimp [DW_cut]; rw [hplat.1, hplat.2]; ring
    have hDV_eq : ∀ a b : Fin (m + 2),
        DV_cut x a b =
          ∑ c : Fin (m + 2),
            (ambientProjectorDeriv S.Phi x a c b * W x c +
              tangentialProjectorEntry S.Phi x a c * DW x c b) :=
      fun a b => Finset.sum_congr rfl (fun c _ => by rw [hW_eq c, hDW_eq c b])
    have hdiv_eq : divPV_cut x =
        ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          tangentialProjectorEntry S.Phi x a b *
            (∑ c : Fin (m + 2),
              (ambientProjectorDeriv S.Phi x a c b * W x c +
                tangentialProjectorEntry S.Phi x a c * DW x c b)) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hDV_eq a b]))
    have hproj_id := pointwise_projected_tangentialDiv_eq_on_carrier S.Phi hx1
      (S.hRegular x hx1 hx0) (W x) (DW x) (hW_tan x hx1 hx0)
    show tangentialDivExpr S.Phi DW x = divPV_cut x
    unfold tangentialDivExpr
    exact hproj_id.symm.trans hdiv_eq.symm
  exact (minimalSurfaceIntegralEval_eq_ambient S hDiv_cont U_div.continuous hcarrier_eq).trans
    hlim_zero

/-- **Intrinsic Tangential Stokes Theorem on `regularOpenSet S.Phi`** (`∫_S div_S W dσ_S = 0`). -/
theorem minimalSurfaceRiemannianIntegral_stokes {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (W : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (DW : (Fin (m + 2) → ℝ) → Fin (m + 2) → Fin (m + 2) → ℝ)
    (hDW : ∀ i : Fin (m + 2),
      HasContPartialsOn (regularOpenSet S.Phi) (fun y => W y i) (fun y j => DW y i j))
    (hW_tan : ∀ x : Fin (m + 2) → ℝ, vecNormSq x = 1 → S.Phi.val x = 0 →
      ∀ i : Fin (m + 2),
        (∑ j : Fin (m + 2), tangentialProjectorEntry S.Phi x i j * W x j) = W x i) :
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1)
      (continuous_tangentialDivExpr_on_carrier S hDW) = 0 := by
  have hst := minimalSurfaceRiemannianIntegral_stokes_open S
    (isOpen_regularOpenSet S.Phi) (fun x hx => S.hRegular x hx.1 hx.2) W DW hDW hW_tan
  dsimp only at hst
  rw [(minimalSurfaceRiemannianIntegral S).eval_congr _ _ (fun _ => rfl)]
  exact hst

/-! ## Section 6: Green's First Identity and True Variational First Eigenvalue `trueFirstEigenvalue S` -/

/-- **Intrinsic Green's First Identity on `S`**:
`∫_S ⟨∇_S f, ∇_S h⟩ dσ_S + ∫_S f Δ_S h dσ_S = 0` for all `C²` ambient functions `f, h`. -/
theorem minimalSurface_green_first_identity {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (f h : TwiceDiffAmbientFunction (m + 2)) :
    have hg_cont : ∀ (q : TwiceDiffAmbientFunction (m + 2)) (i : Fin (m + 2)),
        Continuous (fun p : S.carrier => tangentialGradVec S.Phi q p.1 i) :=
      fun q i => continuous_on_carrier_of_regularOpenSet S
        (tangentialGradVec_hasContPartialsOn S.Phi q i).1
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier =>
        ∑ i : Fin (m + 2),
          tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi h p.1 i)
      (continuous_finsetSum Finset.univ (fun i _ => pcont_mul (hg_cont f i) (hg_cont h i))) +
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier => f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi h p.1)
      (pcont_mul (f.continuous_val.comp continuous_subtype_val)
        (continuous_laplaceBeltrami_on_carrier S h)) = 0 := by
  intro hg_cont
  have hc1 : Continuous (fun p : S.carrier =>
      ∑ i : Fin (m + 2),
        tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi h p.1 i) :=
    continuous_finsetSum Finset.univ (fun i _ => pcont_mul (hg_cont f i) (hg_cont h i))
  have hc2 : Continuous (fun p : S.carrier =>
      f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi h p.1) :=
    pcont_mul (f.continuous_val.comp continuous_subtype_val)
      (continuous_laplaceBeltrami_on_carrier S h)
  obtain ⟨DW, hDW_p, hDW_id⟩ := pointwise_green_divergence_identity S f h
  have hst := minimalSurfaceRiemannianIntegral_stokes S
    (fun y i => f.val y * tangentialGradVec S.Phi h y i) DW hDW_p
    (fun x hx1 hx0 i => (hDW_id x hx1 hx0).1 i)
  have hcongr :
      (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier => tangentialDivExpr S.Phi DW p.1)
        (continuous_tangentialDivExpr_on_carrier S hDW_p) =
      (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          (∑ i : Fin (m + 2),
            tangentialGradVec S.Phi f p.1 i * tangentialGradVec S.Phi h p.1 i) +
          f.val p.1 * minimalSurfaceLaplaceBeltrami S.Phi h p.1)
        (pcont_add hc1 hc2) :=
    (minimalSurfaceRiemannianIntegral S).eval_congr _ (pcont_add hc1 hc2)
      (fun p => (hDW_id p.1 p.2.1 p.2.2).2)
  rw [hcongr, (minimalSurfaceRiemannianIntegral S).map_add _ _ hc1 hc2 (hab := pcont_add hc1 hc2)]
    at hst
  exact hst

/-- Mean-zero property `∫_S x_i dσ_S = 0` and individual Dirichlet-energy identity
`∫_S |∇_S x_i|² dσ_S = m ∫_S x_i² dσ_S` of ambient coordinates on any minimal hypersurface `S`. -/
lemma minimalSurface_coord_mean_zero_and_energy {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) (i : Fin (m + 2)) :
    let hcoord_c : Continuous (fun p : S.carrier => p.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    let hgrad_c : Continuous (fun p : S.carrier =>
        vecNormSq (tangentialGradVec S.Phi (ambientCoordFunction i) p.1)) :=
      continuous_vecNormSq_of_coord (fun k =>
        continuous_on_carrier_of_regularOpenSet S
          (tangentialGradVec_hasContPartialsOn S.Phi (ambientCoordFunction i) k).1)
    (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 i) hcoord_c = 0 ∧
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi (ambientCoordFunction i) p.1))
      hgrad_c =
    (m : ℝ) * (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier => (p.1 i) ^ 2) (pcont_sq hcoord_c) := by
  intro hcoord_c hgrad_c
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast S.hDim
    linarith
  constructor
  · have hgr := minimalSurface_green_first_identity S
      (ambientConstOneFunction (m + 2)) (ambientCoordFunction i)
    dsimp only at hgr
    have hg0 : ∀ p : S.carrier,
        (∑ k : Fin (m + 2),
          tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 k *
            tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k) = 0 := by
      intro p
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hz : tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 k = 0 := by
        unfold tangentialGradVec ambientConstOneFunction; simp
      rw [hz, zero_mul]
    have hg1_c : Continuous (fun p : S.carrier =>
        ∑ k : Fin (m + 2),
          tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 k *
            tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k) :=
      continuous_finsetSum Finset.univ (fun k _ =>
        pcont_mul
          (continuous_on_carrier_of_regularOpenSet S
            (tangentialGradVec_hasContPartialsOn S.Phi (ambientConstOneFunction (m + 2)) k).1)
          (continuous_on_carrier_of_regularOpenSet S
            (tangentialGradVec_hasContPartialsOn S.Phi (ambientCoordFunction i) k).1))
    have h1 : (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          ∑ k : Fin (m + 2),
            tangentialGradVec S.Phi (ambientConstOneFunction (m + 2)) p.1 k *
              tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k) hg1_c = 0 := by
      rw [(minimalSurfaceRiemannianIntegral S).eval_congr hg1_c (pcont_const 0) hg0,
        (minimalSurfaceRiemannianIntegral S).map_zero]
    have hpt : ∀ p : S.carrier,
        (ambientConstOneFunction (m + 2)).val p.1 *
          minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1 =
        -(m : ℝ) * p.1 i := by
      intro p
      have htak := takahashi_coordinate_eigenvalue_identity S.Phi i p.1
      change 1 * minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1 = -(m : ℝ) * p.1 i
      have hval : (ambientCoordFunction i).val p.1 = p.1 i := rfl
      rw [hval] at htak
      linarith
    have hg2_c : Continuous (fun p : S.carrier =>
        (ambientConstOneFunction (m + 2)).val p.1 *
          minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1) :=
      pcont_mul ((ambientConstOneFunction (m + 2)).continuous_val.comp continuous_subtype_val)
        (continuous_laplaceBeltrami_on_carrier S (ambientCoordFunction i))
    have h2 : (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          (ambientConstOneFunction (m + 2)).val p.1 *
            minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1) hg2_c =
        -(m : ℝ) * (minimalSurfaceRiemannianIntegral S).eval (fun p => p.1 i) hcoord_c := by
      rw [(minimalSurfaceRiemannianIntegral S).eval_congr hg2_c
        (pcont_const_mul (-(m : ℝ)) hcoord_c) hpt,
        (minimalSurfaceRiemannianIntegral S).map_const_mul (-(m : ℝ)) _ hcoord_c
          (hcf := pcont_const_mul (-(m : ℝ)) hcoord_c)]
    rw [h1, h2, zero_add] at hgr
    exact (mul_eq_zero.mp hgr).resolve_left (neg_ne_zero.mpr hm_ne)
  · have hgr := minimalSurface_green_first_identity S
      (ambientCoordFunction i) (ambientCoordFunction i)
    dsimp only at hgr
    have hg_ii_c : Continuous (fun p : S.carrier =>
        ∑ k : Fin (m + 2),
          tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k *
            tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k) :=
      continuous_finsetSum Finset.univ (fun k _ =>
        pcont_mul
          (continuous_on_carrier_of_regularOpenSet S
            (tangentialGradVec_hasContPartialsOn S.Phi (ambientCoordFunction i) k).1)
          (continuous_on_carrier_of_regularOpenSet S
            (tangentialGradVec_hasContPartialsOn S.Phi (ambientCoordFunction i) k).1))
    have h1 : (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          ∑ k : Fin (m + 2),
            tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k *
              tangentialGradVec S.Phi (ambientCoordFunction i) p.1 k) hg_ii_c =
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi (ambientCoordFunction i) p.1))
          hgrad_c :=
      (minimalSurfaceRiemannianIntegral S).eval_congr hg_ii_c hgrad_c
        (fun p => by unfold vecNormSq; exact Finset.sum_congr rfl (fun k _ => (sq _).symm))
    have hpt : ∀ p : S.carrier,
        (ambientCoordFunction i).val p.1 *
          minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1 =
        -(m : ℝ) * (p.1 i) ^ 2 := by
      intro p
      let x : Fin (m + 2) → ℝ := p.1
      have htak := takahashi_coordinate_eigenvalue_identity S.Phi i x
      have hval : (ambientCoordFunction i).val x = x i := rfl
      have hlb : minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) x =
          -(m : ℝ) * x i := by rw [hval] at htak; linarith
      show (ambientCoordFunction i).val x *
        minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) x = -(m : ℝ) * (x i) ^ 2
      rw [hval, hlb]; ring
    have hg_lb_c : Continuous (fun p : S.carrier =>
        (ambientCoordFunction i).val p.1 *
          minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1) :=
      pcont_mul ((ambientCoordFunction i).continuous_val.comp continuous_subtype_val)
        (continuous_laplaceBeltrami_on_carrier S (ambientCoordFunction i))
    have h2 : (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          (ambientCoordFunction i).val p.1 *
            minimalSurfaceLaplaceBeltrami S.Phi (ambientCoordFunction i) p.1) hg_lb_c =
        -(m : ℝ) * (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => (p.1 i) ^ 2) (pcont_sq hcoord_c) := by
      rw [(minimalSurfaceRiemannianIntegral S).eval_congr hg_lb_c
        (pcont_const_mul (-(m : ℝ)) (pcont_sq hcoord_c)) hpt,
        (minimalSurfaceRiemannianIntegral S).map_const_mul (-(m : ℝ)) _ (pcont_sq hcoord_c)
          (hcf := pcont_const_mul (-(m : ℝ)) (pcont_sq hcoord_c))]
    rw [h1, h2] at hgr
    linarith

/-- Set of Rayleigh quotients `(∫_S |∇_S u|² dσ_S) / (∫_S u² dσ_S)` over mean-zero `C¹` trial
functions `u` on `regularOpenSet S.Phi` with `0 < ∫_S u² dσ_S`. -/
def rayleighQuotientSet {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) : Set ℝ :=
  {q : ℝ | ∃ (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (huCont : ContinuousOn u (regularOpenSet S.Phi))
    (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du),
    (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => u p.1)
      (continuous_on_carrier_of_regularOpenSet S huCont) = 0 ∧
    0 < (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
      (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ∧
    q = (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier =>
            vecNormSq (fun i => ∑ j : Fin (m + 2),
              tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
          (continuous_tangentialGradNormSq_on_carrier S hdu) /
        (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
          (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont))}

/-- **True Variational First Positive Laplace-Beltrami Eigenvalue `λ₁(S)`**:
`trueFirstEigenvalue S = inf { (∫_S |∇_S u|² dσ_S) / (∫_S u² dσ_S) | u ∈ C¹, ∫_S u dσ_S = 0, ∫_S u² dσ_S > 0 }`. -/
noncomputable def trueFirstEigenvalue {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) : ℝ :=
  sInf (rayleighQuotientSet S)

lemma nonneg_of_mem_rayleighQuotientSet {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    {q : ℝ} (hq : q ∈ rayleighQuotientSet S) : 0 ≤ q := by
  rcases hq with ⟨u, du, huCont, hdu, _, hL2_pos, rfl⟩
  have hnum_nn : 0 ≤ (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier =>
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
      (continuous_tangentialGradNormSq_on_carrier S hdu) :=
    (minimalSurfaceRiemannianIntegral S).nonneg_of_pointwise _ _
      (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact div_nonneg hnum_nn (le_of_lt hL2_pos)

lemma bddBelow_rayleighQuotientSet {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    BddBelow (rayleighQuotientSet S) :=
  ⟨0, fun _ hq => nonneg_of_mem_rayleighQuotientSet S hq⟩

lemma dim_mem_rayleighQuotientSet {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    (m : ℝ) ∈ rayleighQuotientSet S := by
  obtain ⟨x₀, hx₀⟩ := S.hConnected.nonempty
  have hne_coord : ∃ i : Fin (m + 2), x₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : vecNormSq x₀ = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hall i]; ring)
    linarith [hx₀.1]
  obtain ⟨i₀, hi₀⟩ := hne_coord
  let f := ambientCoordFunction i₀
  have hf_cont : ContinuousOn f.val (regularOpenSet S.Phi) := f.continuous_val.continuousOn
  have hf_p : HasContPartialsOn (regularOpenSet S.Phi) f.val f.grad :=
    twiceDiff_val_hasContPartialsOn f (regularOpenSet S.Phi)
  obtain ⟨hmean, henergy⟩ := minimalSurface_coord_mean_zero_and_energy S i₀
  have hL2_pos : 0 < (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier => (f.val p.1) ^ 2)
      (pcont_sq (continuous_on_carrier_of_regularOpenSet S hf_cont)) :=
    minimalSurface_sq_integral_pos_of_exists_ne_zero S
      (continuous_on_carrier_of_regularOpenSet S hf_cont)
      ⟨⟨x₀, hx₀⟩, hi₀⟩
  have hgrad_f_c : Continuous (fun p : S.carrier =>
      vecNormSq (tangentialGradVec S.Phi f p.1)) :=
    continuous_vecNormSq_of_coord (fun k =>
      continuous_on_carrier_of_regularOpenSet S
        (tangentialGradVec_hasContPartialsOn S.Phi f k).1)
  refine ⟨f.val, f.grad, hf_cont, hf_p, ?_, hL2_pos, ?_⟩
  · exact ((minimalSurfaceRiemannianIntegral S).eval_congr _ _ (fun _ => rfl)).trans hmean
  · have hnum_eq :
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier =>
            vecNormSq (fun i => ∑ j : Fin (m + 2),
              tangentialProjectorEntry S.Phi p.1 i j * f.grad p.1 j))
          (continuous_tangentialGradNormSq_on_carrier S hf_p) =
        (m : ℝ) * (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => (f.val p.1) ^ 2)
          (pcont_sq (continuous_on_carrier_of_regularOpenSet S hf_cont)) := by
      have h1 : (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier =>
            vecNormSq (fun i => ∑ j : Fin (m + 2),
              tangentialProjectorEntry S.Phi p.1 i j * f.grad p.1 j))
          (continuous_tangentialGradNormSq_on_carrier S hf_p) =
        (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier => vecNormSq (tangentialGradVec S.Phi f p.1)) hgrad_f_c :=
        (minimalSurfaceRiemannianIntegral S).eval_congr
          (continuous_tangentialGradNormSq_on_carrier S hf_p) hgrad_f_c (fun _ => rfl)
      have h2_eq :
          (minimalSurfaceRiemannianIntegral S).eval
            (fun p : S.carrier => (p.1 i₀) ^ 2)
            (pcont_sq ((continuous_apply i₀).comp continuous_subtype_val)) =
          (minimalSurfaceRiemannianIntegral S).eval
            (fun p : S.carrier => (f.val p.1) ^ 2)
            (pcont_sq (continuous_on_carrier_of_regularOpenSet S hf_cont)) :=
        (minimalSurfaceRiemannianIntegral S).eval_congr
          (pcont_sq ((continuous_apply i₀).comp continuous_subtype_val))
          (pcont_sq (continuous_on_carrier_of_regularOpenSet S hf_cont)) (fun _ => rfl)
      exact h1.trans (henergy.trans (congrArg ((m : ℝ) * ·) h2_eq))
    rw [hnum_eq, mul_div_cancel_right₀ (m : ℝ) (ne_of_gt hL2_pos)]

theorem trueFirstEigenvalue_nonneg {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    0 ≤ trueFirstEigenvalue S :=
  le_csInf ⟨(m : ℝ), dim_mem_rayleighQuotientSet S⟩
    (fun _ hq => nonneg_of_mem_rayleighQuotientSet S hq)

/-- **Takahashi Variational Upper Bound (`trueFirstEigenvalue S ≤ m`)** for every
`S : EmbeddedMinimalSphereHypersurface m`. -/
theorem trueFirstEigenvalue_le_dim {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) :
    trueFirstEigenvalue S ≤ (m : ℝ) :=
  csInf_le (bddBelow_rayleighQuotientSet S) (dim_mem_rayleighQuotientSet S)

/-- **Unconditional Variational Rayleigh-Ritz Inequality (`trueFirstEigenvalue S * ∫_S u² ≤ ∫_S |∇_S u|²`)**
for every mean-zero `C¹` trial function `u` on `regularOpenSet S.Phi`. -/
theorem trueFirstEigenvalue_rayleigh_ritz {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m)
    (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (huCont : ContinuousOn u (regularOpenSet S.Phi))
    (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du)
    (hmean : (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => u p.1)
      (continuous_on_carrier_of_regularOpenSet S huCont) = 0) :
    trueFirstEigenvalue S *
      (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
        (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ≤
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier =>
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
      (continuous_tangentialGradNormSq_on_carrier S hdu) := by
  let L2 := (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
    (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont))
  let Dir := (minimalSurfaceRiemannianIntegral S).eval
    (fun p : S.carrier =>
      vecNormSq (fun i => ∑ j : Fin (m + 2),
        tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
    (continuous_tangentialGradNormSq_on_carrier S hdu)
  have hL2_nn : 0 ≤ L2 :=
    (minimalSurfaceRiemannianIntegral S).nonneg_of_pointwise _ _ (fun _ => sq_nonneg _)
  have hDir_nn : 0 ≤ Dir :=
    (minimalSurfaceRiemannianIntegral S).nonneg_of_pointwise _ _
      (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rcases eq_or_lt_of_le hL2_nn with hL2_zero | hL2_pos
  · change trueFirstEigenvalue S * L2 ≤ Dir
    rw [← hL2_zero, mul_zero]; exact hDir_nn
  · have hmem : Dir / L2 ∈ rayleighQuotientSet S :=
      ⟨u, du, huCont, hdu, hmean, hL2_pos, rfl⟩
    have hle : trueFirstEigenvalue S ≤ Dir / L2 :=
      csInf_le (bddBelow_rayleighQuotientSet S) hmem
    exact (le_div_iff₀ hL2_pos).mp hle


end TruthMines.YauMinimalHypersurfaceEigenvalue
