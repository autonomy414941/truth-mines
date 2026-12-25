module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.CoareaMeasure
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.MinimalHypersurfaceCalculus

/-!
# Constructed Coarea Riemannian Surface Measure and First Eigenvalue
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma isClosed_unitSphereSet (d : ℕ) :
    IsClosed {y : Fin (d + 1) → ℝ | vecNormSq y = 1} :=
  isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2))
    continuous_const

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
    · rw [ite_eq_left hp]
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
    · rw [ite_eq_right hp]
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
    · rw [ite_eq_left hp, abs_mul, abs_neg]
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
    · rw [ite_eq_right hp, abs_zero]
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
    · rw [ite_eq_left hp, abs_mul, abs_neg]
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
    · rw [ite_eq_right hp, abs_zero]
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

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
