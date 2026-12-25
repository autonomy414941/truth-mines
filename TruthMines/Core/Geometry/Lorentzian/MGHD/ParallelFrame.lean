module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Along
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
public import TruthMines.Core.Geometry.Lorentzian.NormalCausality.Timelike
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry
public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import TruthMines.Core.Geometry.Lorentzian.MGHD.IsometryRigidity

/-!
# Parallel transport along smooth curves and geodesic families

Using `Jacobi.alongRate` and the parameter-dependent smooth local ODE flow
(`ODE.exists_localFlow`, `ODE.LocalFlow.contDiffOn_flow`), we construct native
parallel transport along any smooth curve defined on an open interval, with:

- global existence and uniqueness by linearity rescaling of the local flow,
- linearity (`LinearEquiv`), cocycle law, and metric/time-orientation preservation,
- equivariance under local isometries (`IsometryRigidity`),
- joint `C^∞` parameter dependence along smooth curve families (in particular
  `GeodesicFlow.maximalGeodesic`).
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle Metric
open scoped ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section

section LinearODE

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Rescaled local flow for a time- and parameter-dependent linear ODE
`w'(t) = A(t, p) (w(t))` on an open interval around `t₀`. -/
theorem exists_linear_ode_flow
    {A : ℝ × P → E →L[ℝ] E} {I : Set ℝ} {t₀ : ℝ} {p₀ : P} {ρ₀ : ℝ}
    (oI : IsOpen I) (ht₀ : t₀ ∈ I) (hρ₀ : 0 < ρ₀)
    (hA : ContDiffOn ℝ ∞ A (I ×ˢ ball p₀ ρ₀)) :
    ∃ (τ ρ : ℝ) (_ : 0 < τ) (_ : 0 < ρ)
      (Φ : ℝ → ℝ → E → P → E),
      Ioo (t₀ - τ) (t₀ + τ) ⊆ I ∧
      ball p₀ ρ ⊆ ball p₀ ρ₀ ∧
      (∀ {t t₁ : ℝ} {p : P} (x : E),
        t ∈ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ →
        HasDerivAt (fun s => Φ s t₁ x p) (A (t, p) (Φ t t₁ x p)) t) ∧
      (∀ {t₁ : ℝ} {p : P} (x : E),
        t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ → Φ t₁ t₁ x p = x) ∧
      (∀ {t t₁ : ℝ} {p : P} {a b : ℝ} {w : ℝ → E},
        Ioo a b ⊆ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo a b → p ∈ ball p₀ ρ →
        (∀ s ∈ Ioo a b, HasDerivAt w (A (s, p) (w s)) s) →
        t ∈ Ioo a b → w t = Φ t t₁ (w t₁) p) ∧
      (∀ {t t₁ : ℝ} {p : P} (a b : ℝ) (x y : E),
        t ∈ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ →
        Φ t t₁ (a • x + b • y) p = a • Φ t t₁ x p + b • Φ t t₁ y p) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × P => Φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Ioo (t₀ - τ) (t₀ + τ) ×ˢ Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ ×ˢ ball p₀ ρ) := by
  let v : ℝ × E × P → E := fun q => A (q.1, q.2.2) q.2.1
  let U : Set (ℝ × E × P) := {q | q.1 ∈ I ∧ q.2.2 ∈ ball p₀ ρ₀}
  have oU : IsOpen U := (oI.preimage continuous_fst).inter
    (isOpen_ball.preimage (continuous_snd.comp continuous_snd))
  have hv_inf : ContDiffOn ℝ ∞ v U := by
    have hA' : ContDiffOn ℝ ∞ (fun q : ℝ × E × P => A (q.1, q.2.2)) U :=
      hA.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun _ h => ⟨h.1, h.2⟩)
    exact hA'.clm_apply (contDiff_snd.fst.contDiffOn)
  have hmem : (t₀, (0 : E), p₀) ∈ U := ⟨ht₀, mem_ball_self hρ₀⟩
  obtain ⟨F, _, _, _⟩ := TruthMines.Core.Analysis.ODE.exists_localFlow oU (hv_inf.of_le (by simp)) hmem
  let τ := F.timeRadius
  let ρ := F.pRadius
  let r := F.xRadius
  have hτ : 0 < τ := F.timeRadius_pos
  have hρ : 0 < ρ := F.pRadius_pos
  have hr : 0 < r := F.xRadius_pos
  have ht₀_mem : t₀ ∈ Ioo (t₀ - τ) (t₀ + τ) := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have hIsub : Ioo (t₀ - τ) (t₀ + τ) ⊆ I := fun t ht =>
    (F.mem_domain ht ht₀_mem (mem_ball_self hr) (mem_ball_self hρ)).1
  have hρsub : ball p₀ ρ ⊆ ball p₀ ρ₀ := fun p hp =>
    (F.mem_domain ht₀_mem ht₀_mem (mem_ball_self hr) hp).2
  let lamOf (x : E) : ℝ := r / (2 * (‖x‖ + 1))
  have hlam_pos (x : E) : 0 < lamOf x := by dsimp [lamOf]; positivity
  have hlam_mem (x : E) : lamOf x • x ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hlam_pos x).le]
    dsimp [lamOf]
    have hpos : 0 < 2 * (‖x‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [norm_nonneg x]
  let Φ (t t₁ : ℝ) (x : E) (p : P) : E := (lamOf x)⁻¹ • F.flow t t₁ (lamOf x • x) p
  have huniq_scale {t₁ a b : ℝ} {p : P} {w : ℝ → E}
      (hsub : Ioo a b ⊆ Ioo (t₀ - τ) (t₀ + τ)) (ht₁ : t₁ ∈ Ioo a b) (hp : p ∈ ball p₀ ρ)
      (hw : ∀ s ∈ Ioo a b, HasDerivAt w (A (s, p) (w s)) s)
      {lam : ℝ} (hlam : 0 < lam) (hlx : lam • w t₁ ∈ ball (0 : E) r)
      {t : ℝ} (ht : t ∈ Ioo a b) :
      w t = lam⁻¹ • F.flow t t₁ (lam • w t₁) p := by
    have heq := F.eqOn_of_hasDerivAt oU (hv_inf.of_le (by simp)) hsub ht₁ hlx hp
      (γ := fun s => lam • w s)
      (fun s hs => ⟨by simpa [v, map_smul, Pi.smul_def] using (hw s hs).const_smul lam,
        show (s, lam • w s, p) ∈ U from ⟨hIsub (hsub hs), hρsub hp⟩⟩)
      rfl ht
    calc w t = lam⁻¹ • (lam • w t) := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      _ = lam⁻¹ • F.flow t t₁ (lam • w t₁) p := by exact congrArg (lam⁻¹ • ·) heq
  have hscale {t t₁ : ℝ} {p : P} (x : E) {lam : ℝ} (hlam : 0 < lam)
      (hlx : lam • x ∈ ball (0 : E) r)
      (ht : t ∈ Ioo (t₀ - τ) (t₀ + τ)) (ht₁ : t₁ ∈ Ioo (t₀ - τ) (t₀ + τ)) (hp : p ∈ ball p₀ ρ) :
      Φ t t₁ x p = lam⁻¹ • F.flow t t₁ (lam • x) p := by
    have hd : ∀ s ∈ Ioo (t₀ - τ) (t₀ + τ),
        HasDerivAt (fun u => Φ u t₁ x p) (A (s, p) (Φ s t₁ x p)) s := by
      intro s hs
      have h := F.hasDerivAt_flow hs ht₁ (hlam_mem x) hp
      have h' := h.const_smul (lamOf x)⁻¹
      change HasDerivAt (fun u => (lamOf x)⁻¹ • F.flow u t₁ (lamOf x • x) p) _ s at h'
      simpa [Φ, v, map_smul] using h'
    have hinit : Φ t₁ t₁ x p = x := by
      simp [Φ, F.flow_init ht₁ (hlam_mem x) hp, smul_smul, inv_mul_cancel₀ (hlam_pos x).ne']
    have := huniq_scale Subset.rfl ht₁ hp hd hlam (by rwa [hinit]) ht
    rwa [hinit] at this
  have hderiv : ∀ {t t₁ : ℝ} {p : P} (x : E),
      t ∈ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ →
      HasDerivAt (fun s => Φ s t₁ x p) (A (t, p) (Φ t t₁ x p)) t := by
    intro t t₁ p x ht ht₁ hp
    have h := F.hasDerivAt_flow ht ht₁ (hlam_mem x) hp
    have h' := h.const_smul (lamOf x)⁻¹
    change HasDerivAt (fun s => (lamOf x)⁻¹ • F.flow s t₁ (lamOf x • x) p) _ t at h'
    simpa [Φ, v, map_smul] using h'
  have hinit : ∀ {t₁ : ℝ} {p : P} (x : E),
      t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ → Φ t₁ t₁ x p = x := by
    intro t₁ p x ht₁ hp
    simp [Φ, F.flow_init ht₁ (hlam_mem x) hp, smul_smul, inv_mul_cancel₀ (hlam_pos x).ne']
  have huniq : ∀ {t t₁ : ℝ} {p : P} {a b : ℝ} {w : ℝ → E},
      Ioo a b ⊆ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo a b → p ∈ ball p₀ ρ →
      (∀ s ∈ Ioo a b, HasDerivAt w (A (s, p) (w s)) s) →
      t ∈ Ioo a b → w t = Φ t t₁ (w t₁) p := by
    intro t t₁ p a b w hsub ht₁ hp hw ht
    exact huniq_scale hsub ht₁ hp hw (hlam_pos (w t₁)) (hlam_mem (w t₁)) ht
  have hlin : ∀ {t t₁ : ℝ} {p : P} (a b : ℝ) (x y : E),
      t ∈ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ →
      Φ t t₁ (a • x + b • y) p = a • Φ t t₁ x p + b • Φ t t₁ y p := by
    intro t t₁ p a b x y ht ht₁ hp
    let w : ℝ → E := fun s => a • Φ s t₁ x p + b • Φ s t₁ y p
    have hw : ∀ s ∈ Ioo (t₀ - τ) (t₀ + τ), HasDerivAt w (A (s, p) (w s)) s := by
      intro s hs
      have hx := (hderiv x hs ht₁ hp).const_smul a
      have hy := (hderiv y hs ht₁ hp).const_smul b
      have hxy := hx.add hy
      change HasDerivAt (fun s => a • Φ s t₁ x p + b • Φ s t₁ y p) _ s at hxy
      simpa [w, map_add, map_smul] using hxy
    have hwt₁ : w t₁ = a • x + b • y := by simp [w, hinit x ht₁ hp, hinit y ht₁ hp]
    simpa [w, hwt₁] using (huniq Subset.rfl ht₁ hp hw ht).symm
  have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × P => Φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ioo (t₀ - τ) (t₀ + τ) ×ˢ Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ ×ˢ ball p₀ ρ) := by
    have hFsm := F.contDiffOn_flow (by simp) le_rfl oU hv_inf
    intro q hq
    rcases q with ⟨t, t₁, x, p⟩
    rcases hq with ⟨ht, ht₁, _, hp⟩
    let lam : ℝ := r / (2 * (‖x‖ + 2))
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hball_maps : ∀ y ∈ ball x 1, lam • y ∈ ball (0 : E) r := by
      intro y hy
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
      have hyn : ‖y‖ ≤ ‖x‖ + 1 := by
        have := norm_sub_norm_le y x
        linarith [mem_ball.mp hy, dist_eq_norm y x]
      dsimp [lam]
      have hpos : 0 < 2 * (‖x‖ + 2) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith [norm_nonneg x]
    let g : ℝ × ℝ × E × P → E := fun q => lam⁻¹ • F.flow q.1 q.2.1 (lam • q.2.2.1) q.2.2.2
    let W : Set (ℝ × ℝ × E × P) :=
      Ioo (t₀ - τ) (t₀ + τ) ×ˢ Ioo (t₀ - τ) (t₀ + τ) ×ˢ ball x 1 ×ˢ ball p₀ ρ
    have oW : IsOpen W := isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball))
    have hqW : (t, t₁, x, p) ∈ W := ⟨ht, ht₁, mem_ball_self one_pos, hp⟩
    have hlin_map : ContDiff ℝ ∞ (fun q : ℝ × ℝ × E × P => (q.1, q.2.1, lam • q.2.2.1, q.2.2.2)) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (((contDiff_const.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).prodMk
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    have hg_sm : ContDiffOn ℝ ∞ g W :=
      (hFsm.comp hlin_map.contDiffOn fun q hq =>
        ⟨hq.1, hq.2.1, hball_maps q.2.2.1 hq.2.2.1, hq.2.2.2⟩).const_smul lam⁻¹
    have heq : (fun q : ℝ × ℝ × E × P => Φ q.1 q.2.1 q.2.2.1 q.2.2.2) =ᶠ[𝓝 (t, t₁, x, p)] g :=
      Filter.mem_of_superset (oW.mem_nhds hqW) fun q hq =>
        hscale q.2.2.1 hlam (hball_maps q.2.2.1 hq.2.2.1) hq.1 hq.2.1 hq.2.2.2
    exact (hg_sm.contDiffAt (oW.mem_nhds hqW) |>.congr_of_eventuallyEq heq).contDiffWithinAt
  exact ⟨τ, ρ, hτ, hρ, Φ, hIsub, hρsub, hderiv, hinit, huniq, hlin, hsm⟩

end LinearODE

section ManifoldParallel

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
local notation "I₀" => 𝓘(ℝ, E)
local notation "ConnM" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- Native parallel transport predicate along a curve `γ` on a domain `J`:
`V` is a smooth tangent field along `γ` with vanishing `Jacobi.alongRate`. -/
def IsParallelOn (D : ConnM) (γ : ℝ → M)
    (V : (t : ℝ) → TangentSpace I₀ (γ t)) (J : Set ℝ) : Prop :=
  Jacobi.SmoothOn γ V J ∧ ∀ t ∈ J, Jacobi.alongRate D γ V t = 0

/-- Chart characterization of parallel transport along a smooth curve on an open set. -/
theorem isParallelOn_iff_chart (D : ConnM) {γ : ℝ → M} {V : (t : ℝ) → TangentSpace I₀ (γ t)}
    {J : Set ℝ} (oJ : IsOpen J) (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    (hV : Jacobi.SmoothOn γ V J) :
    IsParallelOn D γ V J ↔
      ∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ t ∈ J, γ t ∈ c.source →
          HasDerivAt (GeodesicExponential.chartField c γ V)
            (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
              (GeodesicExponential.chartField c γ V t)
              (GeodesicExponential.chartVelocity c γ t)) t := by
  constructor
  · rintro ⟨_, hpar⟩ c hc t ht hsrc
    have hgt := hg.contMDiffAt (oJ.mem_nhds ht)
    have hVt := hV.contMDiffAt (oJ.mem_nhds ht)
    have hsm := Jacobi.chartField_smoothAt c hc hsrc hVt
    have hrate := Jacobi.alongRate_chart D c hc hsrc hgt hVt
    have hz_rate : GeodesicExponential.chartField c γ (Jacobi.alongRate D γ V) t = 0 := by
      simp [GeodesicExponential.chartField, hpar t ht]
    rw [hz_rate] at hrate
    have hz : GeodesicExponential.chartField c γ (fun _ => (0 : TangentSpace I₀ _)) t = 0 := by
      simp [GeodesicExponential.chartField]
    have heq : deriv (GeodesicExponential.chartField c γ V) t =
        -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (GeodesicExponential.chartField c γ V t)
          (GeodesicExponential.chartVelocity c γ t) := by
      exact eq_neg_of_add_eq_zero_left hrate.symm
    rw [← heq]
    exact (hsm.differentiableAt (by simp)).hasDerivAt
  · intro h
    refine ⟨hV, fun t ht => ?_⟩
    let c := chartAt E (γ t)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hsrc : γ t ∈ c.source := mem_chart_source E _
    have hgt := hg.contMDiffAt (oJ.mem_nhds ht)
    have hVt := hV.contMDiffAt (oJ.mem_nhds ht)
    have hrate := Jacobi.alongRate_chart D c hc hsrc hgt hVt
    have hd := (h c hc t ht hsrc).deriv
    have hz : GeodesicExponential.chartField c γ (Jacobi.alongRate D γ V) t = 0 := by
      rw [hrate, hd, neg_add_cancel]
    exact (AtlasChart.deriv_invertible c hc hsrc).injective (show (mvfderiv I₀ c (γ t)) (Jacobi.alongRate D γ V t) = (mvfderiv I₀ c (γ t)) 0 by rw [map_zero]; exact hz)

private theorem local_chart_parallel_flow
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {γ : ℝ × P → M} {W : Set (ℝ × P)} (oW : IsOpen W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × P) I₀ ∞ γ W)
    {t₀ : ℝ} {p₀ : P} (hmem : (t₀, p₀) ∈ W) :
    let c := chartAt E (γ (t₀, p₀))
    ∃ (τ ρ : ℝ) (_ : 0 < τ) (_ : 0 < ρ)
      (Φ : ℝ → ℝ → E → P → E),
      Ioo (t₀ - τ) (t₀ + τ) ×ˢ ball p₀ ρ ⊆ W ∧
      (∀ q ∈ Ioo (t₀ - τ) (t₀ + τ) ×ˢ ball p₀ ρ, γ q ∈ c.source) ∧
      (∀ {t t₁ : ℝ} {p : P} (x : E),
        t ∈ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ →
        HasDerivAt (fun s => Φ s t₁ x p)
          (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ (t, p))
            (Φ t t₁ x p) (GeodesicExponential.chartVelocity c (fun r => γ (r, p)) t)) t) ∧
      (∀ {t₁ : ℝ} {p : P} (x : E),
        t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ → Φ t₁ t₁ x p = x) ∧
      (∀ {t t₁ : ℝ} {p : P} {a b : ℝ} {w : ℝ → E},
        Ioo a b ⊆ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo a b → p ∈ ball p₀ ρ →
        (∀ s ∈ Ioo a b, HasDerivAt w
          (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ (s, p))
            (w s) (GeodesicExponential.chartVelocity c (fun r => γ (r, p)) s)) s) →
        t ∈ Ioo a b → w t = Φ t t₁ (w t₁) p) ∧
      (∀ {t t₁ : ℝ} {p : P} (a b : ℝ) (x y : E),
        t ∈ Ioo (t₀ - τ) (t₀ + τ) → t₁ ∈ Ioo (t₀ - τ) (t₀ + τ) → p ∈ ball p₀ ρ →
        Φ t t₁ (a • x + b • y) p = a • Φ t t₁ x p + b • Φ t t₁ y p) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × P => Φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Ioo (t₀ - τ) (t₀ + τ) ×ˢ Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ ×ˢ ball p₀ ρ) := by
  intro c
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc₀ : γ (t₀, p₀) ∈ c.source := mem_chart_source E _
  have oW' : IsOpen (W ∩ γ ⁻¹' c.source) :=
    hγ.continuousOn.isOpen_inter_preimage oW c.open_source
  obtain ⟨ε₀, hε₀, hbox⟩ := Metric.isOpen_iff.1 oW' (t₀, p₀) ⟨hmem, hsrc₀⟩
  let I₁ := Ioo (t₀ - ε₀ / 2) (t₀ + ε₀ / 2)
  have hI₁sub : I₁ ×ˢ ball p₀ (ε₀ / 2) ⊆ W ∩ γ ⁻¹' c.source := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    apply hbox
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (lt_trans (mem_ball.mp hp) (half_lt_self hε₀))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let yMap : ℝ × P → E := fun q => c (γ q)
  have hy_sm : ContDiffOn ℝ ∞ yMap (I₁ ×ˢ ball p₀ (ε₀ / 2)) := by
    intro q hq
    have hq' := hI₁sub hq
    have hγq := hγ.contMDiffAt (oW.mem_nhds hq'.1)
    have hcq := contMDiffAt_of_mem_maximalAtlas hc hq'.2
    exact (hcq.comp q hγq).contDiffAt.contDiffWithinAt
  have hvel_eq : ∀ q ∈ I₁ ×ˢ ball p₀ (ε₀ / 2),
      GeodesicExponential.chartVelocity c (fun r => γ (r, q.2)) q.1 =
        fderiv ℝ yMap q ((1 : ℝ), (0 : P)) := by
    intro q hq
    have hq' := hI₁sub hq
    have hγr : ContMDiffAt 𝓘(ℝ, ℝ) I₀ ∞ (fun r => γ (r, q.2)) q.1 :=
      (hγ.contMDiffAt (oW.mem_nhds hq'.1)).comp q.1
        (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    have hd1 : HasDerivAt (fun r => yMap (r, q.2))
        (GeodesicExponential.chartVelocity c (fun r => γ (r, q.2)) q.1) q.1 :=
      chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hq'.2) hγr
    have hd2 : HasDerivAt (fun r => yMap (r, q.2)) (fderiv ℝ yMap q ((1 : ℝ), (0 : P))) q.1 := by
      have hf := ((hy_sm.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ => (r, q.2)) ((1 : ℝ), (0 : P)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact hf.comp_hasDerivAt q.1 hline
    exact hd1.unique hd2
  let Γ : E → E →L[ℝ] E →L[ℝ] E :=
    fun y => AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm y)
  have hΓ_sm : ContDiffOn ℝ ∞ Γ c.target :=
    GeodesicExponential.chartSymbol_smooth (Module.finBasis ℝ E) c hc D hreg
  let A : ℝ × P → E →L[ℝ] E := fun q =>
    -(Γ (yMap q)).flip (fderiv ℝ yMap q ((1 : ℝ), (0 : P)))
  have hA_sm : ContDiffOn ℝ ∞ A (I₁ ×ˢ ball p₀ (ε₀ / 2)) := by
    have hΓy : ContDiffOn ℝ ∞ (fun q => Γ (yMap q)) (I₁ ×ˢ ball p₀ (ε₀ / 2)) :=
      hΓ_sm.comp hy_sm fun q hq => c.map_source (hI₁sub hq).2
    have hdy : ContDiffOn ℝ ∞ (fun q => fderiv ℝ yMap q ((1 : ℝ), (0 : P)))
        (I₁ ×ˢ ball p₀ (ε₀ / 2)) :=
      (hy_sm.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_ball) (by simp)).clm_apply contDiffOn_const
    have hpw (w : E) : ContDiffOn ℝ ∞ (fun q => A q w) (I₁ ×ˢ ball p₀ (ε₀ / 2)) := by
      have h1 : ContDiffOn ℝ ∞ (fun q => -(Γ (yMap q) w (fderiv ℝ yMap q ((1 : ℝ), (0 : P)))))
          (I₁ ×ˢ ball p₀ (ε₀ / 2)) :=
        ((hΓy.clm_apply (contDiffOn_const (c := w))).clm_apply hdy).neg
      exact h1
    exact contDiffOn_clm_apply.2 hpw
  have ht₀I₁ : t₀ ∈ I₁ := ⟨by linarith, by linarith⟩
  obtain ⟨τ, ρ, hτ, hρ, Φ, hτsub, hρsub, hderiv, hinit, huniq, hlin, hsm⟩ :=
    exists_linear_ode_flow isOpen_Ioo ht₀I₁ (half_pos hε₀) hA_sm
  have hA_eq : ∀ q ∈ Ioo (t₀ - τ) (t₀ + τ) ×ˢ ball p₀ ρ, ∀ w : E,
      A q w = -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ q) w
        (GeodesicExponential.chartVelocity c (fun r => γ (r, q.2)) q.1) := by
    intro q hq w
    have hq1 : q ∈ I₁ ×ˢ ball p₀ (ε₀ / 2) := ⟨hτsub hq.1, hρsub hq.2⟩
    have hsrc : γ q ∈ c.source := (hI₁sub hq1).2
    rw [hvel_eq q hq1]
    change -(AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (c.symm (c (γ q))) w
      (fderiv ℝ yMap q ((1 : ℝ), (0 : P)))) = _
    rw [c.left_inv hsrc]
  refine ⟨τ, ρ, hτ, hρ, Φ,
    fun q hq => (hI₁sub ⟨hτsub hq.1, hρsub hq.2⟩).1,
    fun q hq => (hI₁sub ⟨hτsub hq.1, hρsub hq.2⟩).2,
    fun {t t₁ p} x ht ht₁ hp => by simpa [hA_eq (t, p) ⟨ht, hp⟩] using hderiv x ht ht₁ hp,
    hinit,
    fun {t t₁ p a b w} hsub ht₁ hp hw ht => huniq hsub ht₁ hp
      (fun s hs => by simpa [hA_eq (s, p) ⟨hsub hs, hp⟩] using hw s hs) ht,
    hlin, hsm⟩

/-- Uniqueness of parallel fields along a smooth curve on an open interval. -/
theorem isParallelOn_unique
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {V W : (t : ℝ) → TangentSpace I₀ (γ t)}
    (hV : IsParallelOn D γ V J) (hW : IsParallelOn D γ W J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (heq : V t₀ = W t₀) :
    ∀ t ∈ J, V t = W t := by
  let S : Set ℝ := {t ∈ J | V t = W t}
  have hS_closed : IsClosed {t : J | V t.1 = W t.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨s, hsJ⟩ hsNe
    let c := chartAt E (γ s)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hsrc : γ s ∈ c.source := mem_chart_source E _
    have hneE : GeodesicExponential.chartField c γ V s ≠ GeodesicExponential.chartField c γ W s :=
      fun he => hsNe ((AtlasChart.deriv_invertible c hc hsrc).injective he)
    have hVc := (Jacobi.chartField_smoothAt c hc hsrc (hV.1.contMDiffAt (oJ.mem_nhds hsJ))).continuousAt
    have hWc := (Jacobi.chartField_smoothAt c hc hsrc (hW.1.contMDiffAt (oJ.mem_nhds hsJ))).continuousAt
    have hgs := (hg.contMDiffAt (oJ.mem_nhds hsJ)).continuousAt
    have hne_ev : ∀ᶠ r in 𝓝 s,
        GeodesicExponential.chartField c γ V r ≠ GeodesicExponential.chartField c γ W r := by
      obtain ⟨O₁, O₂, hO₁, hO₂, hm₁, hm₂, hdisj⟩ := t2_separation hneE
      filter_upwards [hVc (hO₁.mem_nhds hm₁), hWc (hO₂.mem_nhds hm₂)] with r h1 h2 he
      exact Set.disjoint_left.mp hdisj h1 (he ▸ h2)
    have hO : {r : ℝ | GeodesicExponential.chartField c γ V r ≠ GeodesicExponential.chartField c γ W r} ∩
        γ ⁻¹' c.source ∈ 𝓝 s :=
      Filter.inter_mem hne_ev (hgs.preimage_mem_nhds (c.open_source.mem_nhds hsrc))
    obtain ⟨U, hUsub, oU, hsU⟩ := _root_.mem_nhds_iff.1 hO
    refine ⟨Subtype.val ⁻¹' U, ?_, oU.preimage continuous_subtype_val, hsU⟩
    rintro ⟨r, _⟩ hr heq
    exact (hUsub hr).1 (by change mvfderiv I₀ c (γ r) (V r) = mvfderiv I₀ c (γ r) (W r); rw [heq])
  let γP : ℝ × ℝ → M := fun q => γ q.1
  have hγP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₀ ∞ γP (J ×ˢ univ) :=
    hg.comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)
  have oJP : IsOpen (J ×ˢ (univ : Set ℝ)) := oJ.prod isOpen_univ
  have hS_open : IsOpen {t : J | V t.1 = W t.1} := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨s, hsJ⟩ hsEq
    obtain ⟨τ, ρ, hτ, hρ, Φ, hsub, hsrc, _, _, huniq, _, _⟩ :=
      local_chart_parallel_flow D hreg oJP hγP ⟨hsJ, mem_univ 0⟩
    let c := chartAt E (γ s)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hVc := (isParallelOn_iff_chart D oJ hg hV.1).1 hV c hc
    have hWc := (isParallelOn_iff_chart D oJ hg hW.1).1 hW c hc
    have hIsub : Ioo (s - τ) (s + τ) ⊆ J := fun t ht => (hsub (show (t, (0 : ℝ)) ∈ _ from ⟨ht, mem_ball_self hρ⟩)).1
    have hsrcI : ∀ t ∈ Ioo (s - τ) (s + τ), γ t ∈ c.source := fun t ht => hsrc (t, 0) ⟨ht, mem_ball_self hρ⟩
    have hsI : s ∈ Ioo (s - τ) (s + τ) := ⟨by linarith, by linarith⟩
    refine ⟨Subtype.val ⁻¹' Ioo (s - τ) (s + τ), ?_, isOpen_Ioo.preimage continuous_subtype_val, hsI⟩
    rintro ⟨t, _⟩ ht
    have hv_eq := huniq Subset.rfl hsI (mem_ball_self hρ)
      (fun r hr => hVc r (hIsub hr) (hsrcI r hr)) ht
    have hw_eq := huniq Subset.rfl hsI (mem_ball_self hρ)
      (fun r hr => hWc r (hIsub hr) (hsrcI r hr)) ht
    have hinit_eq : GeodesicExponential.chartField c γ V s =
        GeodesicExponential.chartField c γ W s := by
      change mvfderiv I₀ c (γ s) (V s) = mvfderiv I₀ c (γ s) (W s); rw [hsEq]
    have hfeq : GeodesicExponential.chartField c γ V t =
        GeodesicExponential.chartField c γ W t := by
      rw [hv_eq, hw_eq, hinit_eq]
    exact (AtlasChart.deriv_invertible c hc (hsrcI t ht)).injective hfeq
  have hclopen : IsClopen {t : J | V t.1 = W t.1} := ⟨hS_closed, hS_open⟩
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp ordJ.isPreconnected
  have hne : {t : J | V t.1 = W t.1}.Nonempty := ⟨⟨t₀, ht₀⟩, heq⟩
  intro t ht
  have hall := hclopen.eq_univ hne
  have : (⟨t, ht⟩ : J) ∈ {x : J | V x.1 = W x.1} := by rw [hall]; exact mem_univ _
  exact this

/-- Global existence of parallel transport along any smooth curve on an open interval. -/
theorem parallelTransport_exists
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (v₀ : TangentSpace I₀ (γ t₀)) :
    ∃ V : (t : ℝ) → TangentSpace I₀ (γ t), IsParallelOn D γ V J ∧ V t₀ = v₀ := by
  let Reach : Set ℝ :=
    {t ∈ J | ∃ (K : Set ℝ), IsOpen K ∧ K.OrdConnected ∧ K ⊆ J ∧ t₀ ∈ K ∧ t ∈ K ∧
      ∃ V : (s : ℝ) → TangentSpace I₀ (γ s), IsParallelOn D γ V K ∧ V t₀ = v₀}
  let γP : ℝ × ℝ → M := fun q => γ q.1
  have hγP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₀ ∞ γP (J ×ˢ univ) :=
    hg.comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)
  have oJP : IsOpen (J ×ˢ (univ : Set ℝ)) := oJ.prod isOpen_univ
  have hlocal_ext : ∀ {s : ℝ}, s ∈ J →
      ∃ τ > 0, Ioo (s - τ) (s + τ) ⊆ J ∧
        ∀ {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo (s - τ) (s + τ)) (w₀ : TangentSpace I₀ (γ s₁)),
          ∃ W : (r : ℝ) → TangentSpace I₀ (γ r),
            IsParallelOn D γ W (Ioo (s - τ) (s + τ)) ∧ W s₁ = w₀ := by
    intro s hsJ
    obtain ⟨τ, ρ, hτ, hρ, Φ, hsub, hsrc, hderiv, hinit, _, _, hsm⟩ :=
      local_chart_parallel_flow D hreg oJP hγP ⟨hsJ, mem_univ 0⟩
    let c := chartAt E (γ s)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hIsub : Ioo (s - τ) (s + τ) ⊆ J := fun t ht => (hsub (show (t, (0 : ℝ)) ∈ _ from ⟨ht, mem_ball_self hρ⟩)).1
    have hsrcI : ∀ t ∈ Ioo (s - τ) (s + τ), γ t ∈ c.source := fun t ht => hsrc (t, 0) ⟨ht, mem_ball_self hρ⟩
    refine ⟨τ, hτ, hIsub, fun {s₁} hsI w₀ => ?_⟩
    let x₀ : E := mvfderiv I₀ c (γ s₁) w₀
    let W : (r : ℝ) → TangentSpace I₀ (γ r) := fun r => AtlasChart.field c (Φ r s₁ x₀ 0) (γ r)
    have hW_sm : Jacobi.SmoothOn γ W (Ioo (s - τ) (s + τ)) := by
      intro r hr
      apply ContMDiffAt.contMDiffWithinAt
      have hγr := hg.contMDiffAt (oJ.mem_nhds (hIsub hr))
      have hcr : ContMDiffAt I₀ I₀ ∞ (c : M → E) (γ r) := contMDiffAt_of_mem_maximalAtlas hc (hsrcI r hr)
      have hΦr : ContDiffAt ℝ ∞ (fun t => Φ t s₁ x₀ 0) r := by
        have h1 := hsm.contDiffAt ((isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball))).mem_nhds
          (⟨hr, hsI, mem_univ x₀, mem_ball_self hρ⟩ : (r, s₁, x₀, (0 : ℝ)) ∈ Ioo (s - τ) (s + τ) ×ˢ Ioo (s - τ) (s + τ) ×ˢ univ ×ˢ ball 0 ρ))
        exact h1.comp r (contDiffAt_id.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_const)))
      apply Jacobi.smoothAt_of_chartField hγr
      let d := chartAt E (γ r)
      have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
      have hγd := (contMDiffAt_of_mem_maximalAtlas hd (mem_chart_source E (γ r))).comp r hγr
      have htr : ContDiffAt ℝ ∞ (fun y : E => fderiv ℝ (fun z => d (c.symm z)) y) (c (γ r)) := by
        have hcd : ContDiffAt ℝ ∞ (fun z => d (c.symm z)) (c (γ r)) :=
          ((contMDiffAt_of_mem_maximalAtlas hd (by rw [c.left_inv (hsrcI r hr)]; exact mem_chart_source E (γ r))).comp
            (c (γ r)) (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source (hsrcI r hr)))).contDiffAt
        exact hcd.fderiv_right (by simp)
      have hcr_d : ContDiffAt ℝ ∞ (fun t => c (γ t)) r := (hcr.comp r hγr).contDiffAt
      have heq : GeodesicExponential.chartField d γ W =ᶠ[𝓝 r]
          fun t => fderiv ℝ (fun z => d (c.symm z)) (c (γ t)) (Φ t s₁ x₀ 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        change mvfderiv I₀ d (γ t) (AtlasChart.field c (Φ t s₁ x₀ 0) (γ t)) = _
        rw [← GeodesicExponential.transition_velocity c d hc (hsrcI t ht)]
        congr 1
        exact AtlasChart.push_field c hc (Φ t s₁ x₀ 0) (hsrcI t ht)
      exact ((htr.comp r hcr_d).clm_apply hΦr).congr_of_eventuallyEq heq
    have hW_par : IsParallelOn D γ W (Ioo (s - τ) (s + τ)) := by
      refine ⟨hW_sm, fun r hr => ?_⟩
      have hγr := hg.contMDiffAt (oJ.mem_nhds (hIsub hr))
      have hWr := hW_sm.contMDiffAt (isOpen_Ioo.mem_nhds hr)
      have hrate := Jacobi.alongRate_chart D c hc (hsrcI r hr) hγr hWr
      have hcf_ev : GeodesicExponential.chartField c γ W =ᶠ[𝓝 r] fun t => Φ t s₁ x₀ 0 :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun t ht => by
          change mvfderiv I₀ c (γ t) (AtlasChart.field c (Φ t s₁ x₀ 0) (γ t)) = _
          exact AtlasChart.push_field c hc (Φ t s₁ x₀ 0) (hsrcI t ht)
      have hd : deriv (GeodesicExponential.chartField c γ W) r =
          -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ r) (Φ r s₁ x₀ 0)
            (GeodesicExponential.chartVelocity c γ r) := by
        rw [hcf_ev.deriv_eq]
        exact (hderiv x₀ hr hsI (mem_ball_self hρ)).deriv
      have hcf_r : GeodesicExponential.chartField c γ W r = Φ r s₁ x₀ 0 := by
        change mvfderiv I₀ c (γ r) (AtlasChart.field c (Φ r s₁ x₀ 0) (γ r)) = _
        exact AtlasChart.push_field c hc (Φ r s₁ x₀ 0) (hsrcI r hr)
      have hz : GeodesicExponential.chartField c γ (Jacobi.alongRate D γ W) r = 0 := by
        rw [hrate, hd, hcf_r, neg_add_cancel]
      exact (AtlasChart.deriv_invertible c hc (hsrcI r hr)).injective (by
        change mvfderiv I₀ c (γ r) (Jacobi.alongRate D γ W r) = mvfderiv I₀ c (γ r) 0
        rw [map_zero]; exact hz)
    have hW_init : W s₁ = w₀ := by
      apply (AtlasChart.deriv_invertible c hc (hsrcI s₁ hsI)).injective
      change mvfderiv I₀ c (γ s₁) (AtlasChart.field c (Φ s₁ s₁ x₀ 0) (γ s₁)) = x₀
      exact (AtlasChart.push_field c hc _ (hsrcI s₁ hsI)).trans (hinit x₀ hsI (mem_ball_self hρ))
    exact ⟨W, hW_par, hW_init⟩
  have hglue : ∀ {K₁ K₂ : Set ℝ} {V₁ V₂ : (s : ℝ) → TangentSpace I₀ (γ s)},
      IsOpen K₁ → K₁.OrdConnected → K₁ ⊆ J → IsParallelOn D γ V₁ K₁ →
      IsOpen K₂ → K₂.OrdConnected → K₂ ⊆ J → IsParallelOn D γ V₂ K₂ →
      (∃ s ∈ K₁ ∩ K₂, V₁ s = V₂ s) →
      ∃ V : (s : ℝ) → TangentSpace I₀ (γ s), IsParallelOn D γ V (K₁ ∪ K₂) ∧
        (∀ s ∈ K₁, V s = V₁ s) ∧ (∀ s ∈ K₂, V s = V₂ s) := by
    classical
    intro K₁ K₂ V₁ V₂ oK₁ ord₁ sub₁ hV₁ oK₂ ord₂ sub₂ hV₂ ⟨s₀, ⟨hs₁, hs₂⟩, hseq⟩
    have hagree : ∀ s ∈ K₁ ∩ K₂, V₁ s = V₂ s :=
      isParallelOn_unique D hreg (oK₁.inter oK₂) (ord₁.inter ord₂) (hg.mono (inter_subset_left.trans sub₁))
        ⟨hV₁.1.mono inter_subset_left, fun s hs => hV₁.2 s hs.1⟩
        ⟨hV₂.1.mono inter_subset_right, fun s hs => hV₂.2 s hs.2⟩
        ⟨hs₁, hs₂⟩ hseq
    let V : (s : ℝ) → TangentSpace I₀ (γ s) := fun s => if s ∈ K₁ then V₁ s else V₂ s
    have h1 : ∀ s ∈ K₁, V s = V₁ s := fun s hs => by simp [V, hs]
    have h2 : ∀ s ∈ K₂, V s = V₂ s := fun s hs => by
      by_cases h : s ∈ K₁
      · simp [V, h, hagree s ⟨h, hs⟩]
      · simp [V, h]
    refine ⟨V, ⟨?_, ?_⟩, h1, h2⟩
    · intro s hs
      rcases hs with hs | hs
      · have hev : Jacobi.fieldLift γ V =ᶠ[𝓝 s] Jacobi.fieldLift γ V₁ :=
          Filter.mem_of_superset (oK₁.mem_nhds hs) fun r hr => by simp [Jacobi.fieldLift, h1 r hr]
        exact ((hV₁.1.contMDiffAt (oK₁.mem_nhds hs)).congr_of_eventuallyEq hev).contMDiffWithinAt
      · have hev : Jacobi.fieldLift γ V =ᶠ[𝓝 s] Jacobi.fieldLift γ V₂ :=
          Filter.mem_of_superset (oK₂.mem_nhds hs) fun r hr => by simp [Jacobi.fieldLift, h2 r hr]
        exact ((hV₂.1.contMDiffAt (oK₂.mem_nhds hs)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · intro s hs
      rcases hs with hs | hs
      · have hcf : GeodesicExponential.chartField (chartAt E (γ s)) γ V =ᶠ[𝓝 s]
            GeodesicExponential.chartField (chartAt E (γ s)) γ V₁ :=
          Filter.mem_of_superset (oK₁.mem_nhds hs) fun r hr => by simp [GeodesicExponential.chartField, h1 r hr]
        have heq_rate : Jacobi.alongRate D γ V s = Jacobi.alongRate D γ V₁ s := by
          unfold Jacobi.alongRate
          dsimp only
          rw [hcf.deriv_eq, hcf.self_of_nhds]
        rw [heq_rate, hV₁.2 s hs]
      · have hcf : GeodesicExponential.chartField (chartAt E (γ s)) γ V =ᶠ[𝓝 s]
            GeodesicExponential.chartField (chartAt E (γ s)) γ V₂ :=
          Filter.mem_of_superset (oK₂.mem_nhds hs) fun r hr => by simp [GeodesicExponential.chartField, h2 r hr]
        have heq_rate : Jacobi.alongRate D γ V s = Jacobi.alongRate D γ V₂ s := by
          unfold Jacobi.alongRate
          dsimp only
          rw [hcf.deriv_eq, hcf.self_of_nhds]
        rw [heq_rate, hV₂.2 s hs]
  have hReach_open : IsOpen {t : J | t.1 ∈ Reach} := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨s, hsJ⟩ ⟨_, K, oK, ordK, subK, ht₀K, hsK, V, hV, hV0⟩
    obtain ⟨τ, hτ, hIsub, hloc⟩ := hlocal_ext hsJ
    obtain ⟨W, hW, hWs⟩ := hloc ⟨by linarith, by linarith⟩ (V s)
    obtain ⟨U, hUpar, hU1, _⟩ := hglue oK ordK subK hV isOpen_Ioo ordConnected_Ioo hIsub hW
      ⟨s, ⟨hsK, ⟨by linarith, by linarith⟩⟩, hWs.symm⟩
    have hKunion_ord : (K ∪ Ioo (s - τ) (s + τ)).OrdConnected :=
      isPreconnected_iff_ordConnected.1
        (ordK.isPreconnected.union s hsK ⟨by linarith, by linarith⟩ ordConnected_Ioo.isPreconnected)
    refine ⟨Subtype.val ⁻¹' Ioo (s - τ) (s + τ), ?_, isOpen_Ioo.preimage continuous_subtype_val,
      ⟨by linarith, by linarith⟩⟩
    rintro ⟨t, htJ⟩ htI
    exact ⟨htJ, K ∪ Ioo (s - τ) (s + τ), oK.union isOpen_Ioo, hKunion_ord,
      union_subset subK hIsub, Or.inl ht₀K, Or.inr htI, U, hUpar, by rw [hU1 t₀ ht₀K, hV0]⟩
  have hReach_closed : IsClosed {t : J | t.1 ∈ Reach} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨s, hsJ⟩ hsNot
    obtain ⟨τ, hτ, hIsub, hloc⟩ := hlocal_ext hsJ
    refine ⟨Subtype.val ⁻¹' Ioo (s - τ) (s + τ), ?_, isOpen_Ioo.preimage continuous_subtype_val,
      ⟨by linarith, by linarith⟩⟩
    rintro ⟨t, _⟩ htI ⟨_, K, oK, ordK, subK, ht₀K, htK, V, hV, hV0⟩
    obtain ⟨W, hW, hWt⟩ := hloc htI (V t)
    obtain ⟨U, hUpar, hU1, _⟩ := hglue oK ordK subK hV isOpen_Ioo ordConnected_Ioo hIsub hW
      ⟨t, ⟨htK, htI⟩, hWt.symm⟩
    have hKunion_ord : (K ∪ Ioo (s - τ) (s + τ)).OrdConnected :=
      (ordK.isPreconnected.union t htK htI ordConnected_Ioo.isPreconnected).ordConnected
    exact hsNot ⟨hsJ, K ∪ Ioo (s - τ) (s + τ), oK.union isOpen_Ioo, hKunion_ord,
      union_subset subK hIsub, Or.inl ht₀K, Or.inr ⟨by linarith, by linarith⟩,
      U, hUpar, by rw [hU1 t₀ ht₀K, hV0]⟩
  have hReach_ne : {t : J | t.1 ∈ Reach}.Nonempty := by
    obtain ⟨τ, hτ, hIsub, hloc⟩ := hlocal_ext ht₀
    have ht₀I : t₀ ∈ Ioo (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
    obtain ⟨W, hW, hW0⟩ := hloc ht₀I v₀
    exact ⟨⟨t₀, ht₀⟩, ht₀, Ioo (t₀ - τ) (t₀ + τ), isOpen_Ioo, ordConnected_Ioo, hIsub, ht₀I, ht₀I, W, hW, hW0⟩
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp ordJ.isPreconnected
  have hAll : ∀ t ∈ J, t ∈ Reach := fun t ht => by
    have hall := (show IsClopen {x : J | x.1 ∈ Reach} from ⟨hReach_closed, hReach_open⟩).eq_univ hReach_ne
    have : (⟨t, ht⟩ : J) ∈ {x : J | x.1 ∈ Reach} := by rw [hall]; exact mem_univ _
    exact this
  classical
  let wit (t : ℝ) (ht : t ∈ J) := hAll t ht
  let Vglob (t : ℝ) : TangentSpace I₀ (γ t) :=
    if h : t ∈ J then
      (wit t h).2.choose_spec.2.2.2.2.2.choose t
    else 0
  have hagree_wit : ∀ {t : ℝ} (ht : t ∈ J) {K : Set ℝ} {V : (s : ℝ) → TangentSpace I₀ (γ s)},
      IsOpen K → K.OrdConnected → K ⊆ J → t₀ ∈ K → IsParallelOn D γ V K → V t₀ = v₀ →
      ∀ s ∈ K, s ∈ J → Vglob s = V s := by
    intro t ht K V oK ordK subK ht₀K hV hV0 s hsK hsJ
    have hK' := (wit s hsJ).2.choose_spec
    let K' := (wit s hsJ).2.choose
    let V' := hK'.2.2.2.2.2.choose
    have hV'spec := hK'.2.2.2.2.2.choose_spec
    have hV'eq : Vglob s = V' s := by simp only [Vglob, dite_eq_left hsJ]; rfl
    rw [hV'eq]
    exact isParallelOn_unique D hreg (hK'.1.inter oK) (hK'.2.1.inter ordK)
      (hg.mono (inter_subset_left.trans hK'.2.2.1))
      ⟨hV'spec.1.1.mono inter_subset_left, fun r hr => hV'spec.1.2 r hr.1⟩
      ⟨hV.1.mono inter_subset_right, fun r hr => hV.2 r hr.2⟩
      ⟨hK'.2.2.2.1, ht₀K⟩ (by rw [hV'spec.2, hV0]) s ⟨hK'.2.2.2.2.1, hsK⟩
  have hVglob_sm : Jacobi.SmoothOn γ Vglob J := by
    intro s hsJ
    have hK' := (wit s hsJ).2.choose_spec
    let V' := hK'.2.2.2.2.2.choose
    have hV'spec := hK'.2.2.2.2.2.choose_spec
    have hev : Jacobi.fieldLift γ Vglob =ᶠ[𝓝 s] Jacobi.fieldLift γ V' :=
      Filter.mem_of_superset (hK'.1.mem_nhds hK'.2.2.2.2.1) fun r hr => by
        have h := hagree_wit hsJ hK'.1 hK'.2.1 hK'.2.2.1 hK'.2.2.2.1 hV'spec.1 hV'spec.2 r hr (hK'.2.2.1 hr)
        change TotalSpace.mk' E (γ r) (Vglob r) = TotalSpace.mk' E (γ r) (V' r)
        rw [h]
    exact ((hV'spec.1.1.contMDiffAt (hK'.1.mem_nhds hK'.2.2.2.2.1)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hVglob_par : IsParallelOn D γ Vglob J := by
    refine ⟨hVglob_sm, fun s hsJ => ?_⟩
    have hK' := (wit s hsJ).2.choose_spec
    let K' := (wit s hsJ).2.choose
    let V' := hK'.2.2.2.2.2.choose
    have hV'spec := hK'.2.2.2.2.2.choose_spec
    have hcf : GeodesicExponential.chartField (chartAt E (γ s)) γ Vglob =ᶠ[𝓝 s]
        GeodesicExponential.chartField (chartAt E (γ s)) γ V' :=
      Filter.mem_of_superset (hK'.1.mem_nhds hK'.2.2.2.2.1) fun r hr => by
        have h := hagree_wit hsJ hK'.1 hK'.2.1 hK'.2.2.1 hK'.2.2.2.1 hV'spec.1 hV'spec.2 r hr (hK'.2.2.1 hr)
        change mvfderiv I₀ (chartAt E (γ s)) (γ r) (Vglob r) = mvfderiv I₀ (chartAt E (γ s)) (γ r) (V' r)
        rw [h]
    have heq_rate : Jacobi.alongRate D γ Vglob s = Jacobi.alongRate D γ V' s := by
      unfold Jacobi.alongRate
      dsimp only
      rw [hcf.deriv_eq, hcf.self_of_nhds]
    rw [heq_rate, hV'spec.1.2 s hK'.2.2.2.2.1]
  have hVglob_0 : Vglob t₀ = v₀ := by
    have hK' := (wit t₀ ht₀).2.choose_spec
    let V' := hK'.2.2.2.2.2.choose
    have hV'spec := hK'.2.2.2.2.2.choose_spec
    have hV'eq : Vglob t₀ = V' t₀ := by simp only [Vglob, dite_eq_left ht₀]; rfl
    exact hV'eq.trans hV'spec.2
  exact ⟨Vglob, hVglob_par, hVglob_0⟩


/-- Parallel transport along a smooth curve `γ` on an open interval `J`,
from `t₀ ∈ J` to `t₁ ∈ J`. -/
def parallelTransport
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ : ℝ → M) {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (v₀ : TangentSpace I₀ (γ t₀)) :
    TangentSpace I₀ (γ t₁) :=
  (parallelTransport_exists D hreg oJ ordJ hg ht₀ v₀).choose t₁

theorem parallelTransport_isParallel
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ : ℝ → M) {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (v₀ : TangentSpace I₀ (γ t₀)) :
    IsParallelOn D γ (fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ v₀ (t₁ := t)) J :=
  (parallelTransport_exists D hreg oJ ordJ hg ht₀ v₀).choose_spec.1

theorem parallelTransport_self
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ : ℝ → M) {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (v₀ : TangentSpace I₀ (γ t₀)) :
    parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₀) v₀ = v₀ :=
  (parallelTransport_exists D hreg oJ ordJ hg ht₀ v₀).choose_spec.2

theorem parallelTransport_eq_of_isParallelOn
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {V : (t : ℝ) → TangentSpace I₀ (γ t)} (hV : IsParallelOn D γ V J)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) :
    parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₁) (V t₀) = V t₁ :=
  isParallelOn_unique D hreg oJ ordJ hg
    (parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ (V t₀)) hV ht₀
    (parallelTransport_self D hreg γ oJ ordJ hg ht₀ (V t₀)) t₁ ht₁

theorem parallelTransport_comp
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ : ℝ → M) {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J)
    (v₀ : TangentSpace I₀ (γ t₀)) :
    parallelTransport D hreg γ oJ ordJ hg ht₁ (t₁ := t₂)
        (parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₁) v₀) =
      parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₂) v₀ :=
  parallelTransport_eq_of_isParallelOn D hreg oJ ordJ hg
    (parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ v₀) ht₁ ht₂

private theorem isParallelOn_add
    (D : ConnM) {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {V W : (t : ℝ) → TangentSpace I₀ (γ t)}
    (hV : IsParallelOn D γ V J) (hW : IsParallelOn D γ W J) :
    IsParallelOn D γ (fun t => V t + W t) J := by
  have hsm : Jacobi.SmoothOn γ (fun t => V t + W t) J := fun t ht => by
    apply ContMDiffAt.contMDiffWithinAt
    let d := chartAt E (γ t)
    have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hγt := hg.contMDiffAt (oJ.mem_nhds ht)
    have hvd := Jacobi.chartField_smoothAt d hd (mem_chart_source E _) (hV.1.contMDiffAt (oJ.mem_nhds ht))
    have hwd := Jacobi.chartField_smoothAt d hd (mem_chart_source E _) (hW.1.contMDiffAt (oJ.mem_nhds ht))
    apply Jacobi.smoothAt_of_chartField hγt
    have heq : GeodesicExponential.chartField d γ (fun s => V s + W s) =
        fun s => GeodesicExponential.chartField d γ V s + GeodesicExponential.chartField d γ W s := by
      funext s; exact map_add (mvfderiv I₀ d (γ s)) (V s) (W s)
    rw [heq]; exact hvd.add hwd
  have hVc := (isParallelOn_iff_chart D oJ hg hV.1).1 hV
  have hWc := (isParallelOn_iff_chart D oJ hg hW.1).1 hW
  refine (isParallelOn_iff_chart D oJ hg hsm).2 fun c hc t ht hsrc => ?_
  have hdv := hVc c hc t ht hsrc
  have hdw := hWc c hc t ht hsrc
  have heq : GeodesicExponential.chartField c γ (fun s => V s + W s) =
      fun s => GeodesicExponential.chartField c γ V s + GeodesicExponential.chartField c γ W s := by
    funext s; exact map_add (mvfderiv I₀ c (γ s)) (V s) (W s)
  rw [heq]
  have hlin :
      -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (GeodesicExponential.chartField c γ V t + GeodesicExponential.chartField c γ W t)
          (GeodesicExponential.chartVelocity c γ t) =
        -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (GeodesicExponential.chartField c γ V t) (GeodesicExponential.chartVelocity c γ t) +
        -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (GeodesicExponential.chartField c γ W t) (GeodesicExponential.chartVelocity c γ t) := by
    simp only [map_add, add_apply]; abel
  rw [hlin]; exact hdv.add hdw

private theorem isParallelOn_smul
    (D : ConnM) {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J) (a : ℝ)
    {V : (t : ℝ) → TangentSpace I₀ (γ t)}
    (hV : IsParallelOn D γ V J) :
    IsParallelOn D γ (fun t => a • V t) J := by
  have hsm : Jacobi.SmoothOn γ (fun t => a • V t) J := fun t ht => by
    apply ContMDiffAt.contMDiffWithinAt
    let d := chartAt E (γ t)
    have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hγt := hg.contMDiffAt (oJ.mem_nhds ht)
    have hvd := Jacobi.chartField_smoothAt d hd (mem_chart_source E _) (hV.1.contMDiffAt (oJ.mem_nhds ht))
    apply Jacobi.smoothAt_of_chartField hγt
    have heq : GeodesicExponential.chartField d γ (fun s => a • V s) =
        fun s => a • GeodesicExponential.chartField d γ V s := by
      funext s; exact map_smul (mvfderiv I₀ d (γ s)) a (V s)
    rw [heq]; exact hvd.const_smul a
  have hVc := (isParallelOn_iff_chart D oJ hg hV.1).1 hV
  refine (isParallelOn_iff_chart D oJ hg hsm).2 fun c hc t ht hsrc => ?_
  have hdv := hVc c hc t ht hsrc
  have heq : GeodesicExponential.chartField c γ (fun s => a • V s) =
      fun s => a • GeodesicExponential.chartField c γ V s := by
    funext s; exact map_smul (mvfderiv I₀ c (γ s)) a (V s)
  rw [heq]
  have hlin :
      -AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (a • GeodesicExponential.chartField c γ V t) (GeodesicExponential.chartVelocity c γ t) =
        a • (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
          (GeodesicExponential.chartField c γ V t) (GeodesicExponential.chartVelocity c γ t)) := by
    simp only [map_smul, smul_apply, smul_neg]
  rw [hlin]; exact hdv.const_smul a

/-- Parallel transport as a linear equivalence between tangent spaces. -/
def parallelTransportEquiv
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ : ℝ → M) {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) :
    TangentSpace I₀ (γ t₀) ≃ₗ[ℝ] TangentSpace I₀ (γ t₁) where
  toFun := parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₁)
  invFun := parallelTransport D hreg γ oJ ordJ hg ht₁ (t₁ := t₀)
  left_inv v := by
    rw [parallelTransport_comp D hreg γ oJ ordJ hg ht₀ ht₁ ht₀ v,
      parallelTransport_self D hreg γ oJ ordJ hg ht₀ v]
  right_inv v := by
    rw [parallelTransport_comp D hreg γ oJ ordJ hg ht₁ ht₀ ht₁ v,
      parallelTransport_self D hreg γ oJ ordJ hg ht₁ v]
  map_add' u v := by
    let U := fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t) u
    let V := fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t) v
    have hpar := isParallelOn_add D oJ hg
      (parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ u)
      (parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ v)
    have h0 : U t₀ + V t₀ = u + v := by
      simp only [U, V, parallelTransport_self D hreg γ oJ ordJ hg ht₀]
    simpa [U, V, h0] using parallelTransport_eq_of_isParallelOn D hreg oJ ordJ hg hpar ht₀ ht₁
  map_smul' a v := by
    let V := fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t) v
    have hpar := isParallelOn_smul D oJ hg a (parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ v)
    have h0 : a • V t₀ = a • v := by simp only [V, parallelTransport_self D hreg γ oJ ordJ hg ht₀]
    simpa [V, h0] using parallelTransport_eq_of_isParallelOn D hreg oJ ordJ hg hpar ht₀ ht₁

/-- Parallel transport along a smooth curve preserves any compatible Lorentzian metric. -/
theorem parallelTransport_preserves_metric
    {G : LorentzianMetric I₀ M}
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J)
    (u v : TangentSpace I₀ (γ t₀)) :
    G.form (γ t₁)
        (parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₁) u)
        (parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₁) v) =
      G.form (γ t₀) u v := by
  let U := fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t) u
  let V := fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t) v
  have hU := parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ u
  have hV := parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ v
  have hderiv : ∀ t ∈ J, HasDerivAt (fun s => G.form (γ s) (U s) (V s)) 0 t := fun t ht => by
    have h := Jacobi.metric_along_deriv G.toPseudoRiemannianMetric D met (hg.contMDiffAt (oJ.mem_nhds ht))
      (hU.1.contMDiffAt (oJ.mem_nhds ht)) (hV.1.contMDiffAt (oJ.mem_nhds ht))
    simpa [hU.2 t ht, hV.2 t ht] using h
  have hconst := oJ.is_const_of_deriv_eq_zero ordJ.isPreconnected
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hderiv t ht).deriv) ht₁ ht₀
  simpa [U, V, parallelTransport_self D hreg γ oJ ordJ hg ht₀] using hconst

/-- Parallel transport along a smooth curve preserves the future timelike cone. -/
theorem parallelTransport_preserves_futureTimelike
    {G : LorentzianMetric I₀ M} (T : TimeOrientation G)
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (ordJ : J.OrdConnected)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J)
    {v : TangentSpace I₀ (γ t₀)} (hv : T.FutureTimelikeAt (γ t₀) v) :
    T.FutureTimelikeAt (γ t₁) (parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t₁) v) := by
  let V := fun t => parallelTransport D hreg γ oJ ordJ hg ht₀ (t₁ := t) v
  have hV := parallelTransport_isParallel D hreg γ oJ ordJ hg ht₀ v
  have hnorm (t : ℝ) (ht : t ∈ J) : G.form (γ t) (V t) (V t) < 0 := by
    rw [parallelTransport_preserves_metric D hreg met oJ ordJ hg ht₀ ht v v]
    exact hv.1
  let f (t : ℝ) : ℝ := G.form (γ t) (T.field (γ t)) (V t)
  have hf_cont : ContinuousOn f J := fun t ht => by
    let c := chartAt E (γ t)
    have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hp : γ t ∈ c.source := mem_chart_source E _
    have hγc : ContinuousAt (fun s => c (γ s)) t :=
      ((contMDiffAt_of_mem_maximalAtlas hc hp).comp t (hg.contMDiffAt (oJ.mem_nhds ht))).continuousAt
    have hTc : ContinuousAt (fun s => GeodesicExponential.chartField c γ (fun r => T.field (γ r)) s) t := by
      have hγ_cont : ContinuousAt γ t := (hg.contMDiffAt (oJ.mem_nhds ht)).continuousAt
      have h1 : ContinuousAt (fun s => TotalSpace.mk' E (γ s) (T.field (γ s))) t :=
        T.continuous.continuousAt.comp hγ_cont
      let htr := trivializationAt E (TangentSpace I₀) (γ t)
      have hbase : TotalSpace.mk' E (γ t) (T.field (γ t)) ∈ htr.source := by
        rw [htr.mem_source]
        exact mem_baseSet_trivializationAt E (TangentSpace I₀) (γ t)
      have h2 : ContinuousAt (fun z : TotalSpace E (TangentSpace I₀) => (htr z).2)
          (TotalSpace.mk' E (γ t) (T.field (γ t))) :=
        continuousAt_snd.comp (htr.continuousOn_toFun.continuousAt (htr.open_source.mem_nhds hbase))
      exact (ContinuousAt.comp (g := fun z : TotalSpace E (TangentSpace I₀) => (htr z).2)
        (f := fun s : ℝ => TotalSpace.mk' E (γ s) (T.field (γ s))) h2 h1).congr
        (Filter.mem_of_superset (hγ_cont.preimage_mem_nhds (c.open_source.mem_nhds hp)) fun s hs => by
          have hs_base : γ s ∈ htr.baseSet := hs
          have htr_eq := AtlasConnection.mvfderiv_chart_trivialization (γ t) (γ s) hs
          change (htr (TotalSpace.mk' E (γ s) (T.field (γ s)))).2 =
            mvfderiv I₀ (chartAt E (γ t)) (γ s) (T.field (γ s))
          rw [htr_eq, Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hs_base])
    have hVc : ContinuousAt (fun s => GeodesicExponential.chartField c γ V s) t :=
      (Jacobi.chartField_smoothAt c hc hp (hV.1.contMDiffAt (oJ.mem_nhds ht))).continuousAt
    have hBc : ContinuousAt (fun s => AtlasChart.metricInChart G.toPseudoRiemannianMetric c (c (γ s))) t :=
      ContinuousAt.comp (g := AtlasChart.metricInChart G.toPseudoRiemannianMetric c)
        (f := fun s => c (γ s))
        ((AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c hc).continuousOn.continuousAt
          (c.open_target.mem_nhds (c.map_source hp))) hγc
    have hev : f =ᶠ[𝓝 t] fun s =>
        AtlasChart.metricInChart G.toPseudoRiemannianMetric c (c (γ s))
          (GeodesicExponential.chartField c γ (fun r => T.field (γ r)) s)
          (GeodesicExponential.chartField c γ V s) :=
      Filter.mem_of_superset
        ((hg.contMDiffAt (oJ.mem_nhds ht)).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp))
        fun s hs => (Jacobi.chart_metric_pair G.toPseudoRiemannianMetric c hc hs _ _).symm
    exact (((hBc.clm_apply hTc).clm_apply hVc).congr hev.symm).continuousWithinAt
  have hf_ne : ∀ t ∈ J, f t ≠ 0 := fun t ht hz => by
    have hnz : V t ≠ 0 := fun h0 => by
      have := hnorm t ht; simp [h0] at this
    have hpos := ObserverFrame.positive_perpendicular G (T.timelike (γ t)) hnz hz
    linarith [hnorm t ht]
  have hf0 : f t₀ < 0 := by
    change G.form (γ t₀) (T.field (γ t₀)) (V t₀) < 0
    simpa [V, parallelTransport_self D hreg γ oJ ordJ hg ht₀] using hv.2
  have hneg : f t₁ < 0 := by
    by_contra hge
    have hpos : 0 < f t₁ := lt_of_le_of_ne (le_of_not_gt hge) (hf_ne t₁ ht₁).symm
    have hconn := ordJ.isPreconnected.image f hf_cont
    have h0mem : (0 : ℝ) ∈ f '' J :=
      hconn.ordConnected.out ⟨t₀, ht₀, rfl⟩ ⟨t₁, ht₁, rfl⟩ ⟨hf0.le, hpos.le⟩
    obtain ⟨t, ht, hft⟩ := h0mem
    exact hf_ne t ht hft
  exact ⟨hnorm t₁ ht₁, hneg⟩

private theorem chart_transition_smooth_at
    {c₁ c₂ : OpenPartialHomeomorph M E}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : P → M} {U : Set P} (oU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, P) I₀ ∞ γ U)
    (h₁ : ∀ p ∈ U, γ p ∈ c₁.source)
    (h₂ : ∀ p ∈ U, γ p ∈ c₂.source) :
    ContDiffOn ℝ ∞ (fun q : P × E => mvfderiv I₀ c₂ (γ q.1) (AtlasChart.field c₁ q.2 (γ q.1)))
      (U ×ˢ univ) := by
  have htr : ContDiffOn ℝ ∞ (fun y : E => fderiv ℝ (fun z => c₂ (c₁.symm z)) y)
      (c₁.target ∩ c₁.symm ⁻¹' c₂.source) := by
    have oT : IsOpen (c₁.target ∩ c₁.symm ⁻¹' c₂.source) :=
      c₁.continuousOn_symm.isOpen_inter_preimage c₁.open_target c₂.open_source
    have hsm : ContDiffOn ℝ ∞ (fun z : E => c₂ (c₁.symm z)) (c₁.target ∩ c₁.symm ⁻¹' c₂.source) := by
      intro z hz
      exact ((contMDiffAt_of_mem_maximalAtlas hc₂ hz.2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc₁ hz.1)).contDiffAt.contDiffWithinAt
    exact hsm.fderiv_of_isOpen oT (by simp)
  have hc₁γ : ContDiffOn ℝ ∞ (fun p : P => c₁ (γ p)) U := fun p hp =>
    ((contMDiffAt_of_mem_maximalAtlas hc₁ (h₁ p hp)).comp p (hγ.contMDiffAt (oU.mem_nhds hp))).contDiffAt.contDiffWithinAt
  have hmap : MapsTo (fun p : P => c₁ (γ p)) U (c₁.target ∩ c₁.symm ⁻¹' c₂.source) := fun p hp =>
    ⟨c₁.map_source (h₁ p hp), by change c₁.symm (c₁ (γ p)) ∈ c₂.source; rw [c₁.left_inv (h₁ p hp)]; exact h₂ p hp⟩
  have hL : ContDiffOn ℝ ∞ (fun q : P × E => fderiv ℝ (fun z => c₂ (c₁.symm z)) (c₁ (γ q.1)) q.2)
      (U ×ˢ univ) :=
    ((htr.comp hc₁γ hmap).comp contDiff_fst.contDiffOn (fun _ hq => hq.1)).clm_apply contDiff_snd.contDiffOn
  refine hL.congr fun q hq => ?_
  have hsrc1 := h₁ q.1 hq.1
  have hsrc2 := h₂ q.1 hq.1
  have hmd1 := (contMDiffAt_symm_of_mem_maximalAtlas hc₁ (c₁.map_source hsrc1)).mdifferentiableAt (by simp)
  have hsrc2' : c₁.symm (c₁ (γ q.1)) ∈ c₂.source := by rw [c₁.left_inv hsrc1]; exact hsrc2
  have hmd2 := (contMDiffAt_of_mem_maximalAtlas hc₂ hsrc2').mdifferentiableAt (by simp)
  have hch := mfderiv_comp_apply (c₁ (γ q.1)) hmd2 hmd1 q.2
  have hfv := AtlasChart.field_eq_inverse_derivative c₁ hc₁ (c₁.map_source hsrc1) q.2
  rw [c₁.left_inv hsrc1] at hfv hch
  rw [← hfv] at hch
  change mvfderiv I₀ c₂ (γ q.1) (AtlasChart.field c₁ q.2 (γ q.1)) =
    fderiv ℝ (fun z => c₂ (c₁.symm z)) (c₁ (γ q.1)) q.2
  have hmf : mvfderiv I₀ (c₂ ∘ c₁.symm) (c₁ (γ q.1)) = fderiv ℝ (fun z => c₂ (c₁.symm z)) (c₁ (γ q.1)) :=
    mfderiv_eq_fderiv
  rw [← hmf]
  exact hch.symm

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Smooth composition of a chart-transitioned local parallel flow with a smooth
parallel transport map. Extracted so Lean checks it with an opaque `T₁`. -/
private theorem chart_flow_comp_smooth
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {I₂ I₀' : Set ℝ} {Unew : Set P} {tm : ℝ}
    {T₁ : ℝ × ℝ × E × P → E} {tm_dom : Set (ℝ × ℝ × E × P)}
    (hsm1 : ContDiffOn ℝ ∞ T₁ tm_dom)
    (htm_map : ∀ q ∈ I₂ ×ˢ I₀' ×ˢ (univ : Set E) ×ˢ Unew, (tm, q.2.1, q.2.2.1, q.2.2.2) ∈ tm_dom)
    {tr : P × E → E} (htr_sm : ContDiffOn ℝ ∞ tr (Unew ×ˢ univ))
    {Φ : ℝ → ℝ → E → P → E} {Φ_dom : Set (ℝ × ℝ × E × P)}
    (hsm2 : ContDiffOn ℝ ∞ (fun q => Φ q.1 q.2.1 q.2.2.1 q.2.2.2) Φ_dom)
    (hΦ_map : ∀ q ∈ I₂ ×ˢ I₀' ×ˢ (univ : Set E) ×ˢ Unew,
      (q.1, tm, tr (q.2.2.2, T₁ (tm, q.2.1, q.2.2.1, q.2.2.2)), q.2.2.2) ∈ Φ_dom) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × E × P =>
        Φ q.1 tm (tr (q.2.2.2, T₁ (tm, q.2.1, q.2.2.1, q.2.2.2))) q.2.2.2)
      (I₂ ×ˢ I₀' ×ˢ univ ×ˢ Unew) := by
  have hT₁_mid : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × P => T₁ (tm, q.2.1, q.2.2.1, q.2.2.2))
      (I₂ ×ˢ I₀' ×ˢ univ ×ˢ Unew) :=
    hsm1.comp
      (contDiff_const.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))).contDiffOn
      htm_map
  have hmid_sm : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × E × P => tr (q.2.2.2, T₁ (tm, q.2.1, q.2.2.1, q.2.2.2)))
      (I₂ ×ˢ I₀' ×ˢ univ ×ˢ Unew) :=
    htr_sm.comp
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.prodMk hT₁_mid)
      (fun q hq => ⟨hq.2.2.2, mem_univ _⟩)
  exact hsm2.comp
    (contDiff_fst.contDiffOn.prodMk (contDiffOn_const.prodMk
      (hmid_sm.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)))
    hΦ_map

theorem parallelTransport_smooth_param
    (D : ConnM) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {γ : ℝ × P → M} {W : Set (ℝ × P)} (oW : IsOpen W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × P) I₀ ∞ γ W)
    {t₀ t₁ : ℝ} {p₀ : P} (hseg : uIcc t₀ t₁ ×ˢ ({p₀} : Set P) ⊆ W) :
    open Classical in
    ∃ (J I₀' I₁' : Set ℝ) (U : Set P)
      (oJ : IsOpen J) (ordJ : J.OrdConnected) (hJU : J ×ˢ U ⊆ W),
      IsOpen I₀' ∧ IsOpen I₁' ∧ IsOpen U ∧
      t₀ ∈ I₀' ∧ t₁ ∈ I₁' ∧ I₀' ⊆ J ∧ I₁' ⊆ J ∧ p₀ ∈ U ∧
      (∀ q ∈ I₀' ×ˢ U, γ q ∈ (chartAt E (γ (t₀, p₀))).source) ∧
      (∀ q ∈ I₁' ×ˢ U, γ q ∈ (chartAt E (γ (t₁, p₀))).source) ∧
      ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ × E × P =>
          if h : q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.2 ∈ U then
            mvfderiv I₀ (chartAt E (γ (t₁, p₀))) (γ (q.1, q.2.2.2))
              (parallelTransport D hreg (fun r => γ (r, q.2.2.2)) oJ ordJ
                (hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
                  (fun _r hr => hJU ⟨hr, h.2.2⟩))
                h.2.1 (t₁ := q.1)
                (AtlasChart.field (chartAt E (γ (t₀, p₀))) q.2.2.1 (γ (q.2.1, q.2.2.2))))
          else 0)
        (I₁' ×ˢ I₀' ×ˢ univ ×ˢ U) := by
  classical
  let c₀ := chartAt E (γ (t₀, p₀))
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  let seg (s : ℝ) : ℝ := (1 - s) * t₀ + s * t₁
  have hseg_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : seg s ∈ uIcc t₀ t₁ := by
    rw [mem_uIcc]
    by_cases h : t₀ ≤ t₁
    · exact Or.inl ⟨by dsimp [seg]; nlinarith [hs.1, hs.2], by dsimp [seg]; nlinarith [hs.1, hs.2]⟩
    · exact Or.inr ⟨by dsimp [seg]; nlinarith [hs.1, hs.2], by dsimp [seg]; nlinarith [hs.1, hs.2]⟩
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  let Good (s : ℝ) : Prop :=
    ∃ (c : OpenPartialHomeomorph M E) (_ : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
      (J I₀' I' : Set ℝ) (U : Set P) (oJ : IsOpen J) (ordJ : J.OrdConnected) (hJU : J ×ˢ U ⊆ W),
      IsOpen I₀' ∧ IsOpen I' ∧ IsOpen U ∧
      t₀ ∈ I₀' ∧ seg s ∈ I' ∧ I₀' ⊆ J ∧ I' ⊆ J ∧ p₀ ∈ U ∧
      (∀ q ∈ I₀' ×ˢ U, γ q ∈ c₀.source) ∧
      (∀ q ∈ I' ×ˢ U, γ q ∈ c.source) ∧
      ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ × E × P =>
          if h : q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.2 ∈ U then
            mvfderiv I₀ c (γ (q.1, q.2.2.2))
              (parallelTransport D hreg (fun r => γ (r, q.2.2.2)) oJ ordJ
                (hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
                  (fun r hr => hJU ⟨hr, h.2.2⟩))
                h.2.1 (t₁ := q.1)
                (AtlasChart.field c₀ q.2.2.1 (γ (q.2.1, q.2.2.2))))
          else 0)
        (I' ×ˢ I₀' ×ˢ univ ×ˢ U)
  have hflow_eq_pt : ∀ {c : OpenPartialHomeomorph M E} (_ : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
      {J I' : Set ℝ} {U : Set P} (oJ : IsOpen J) (ordJ : J.OrdConnected)
      {a b : ℝ} {Φ : ℝ → ℝ → E → P → E}
      (hI'eq : I' = Ioo a b) (hI'J : I' ⊆ J) (hJU : J ×ˢ U ⊆ W),
      (∀ q ∈ I' ×ˢ U, γ q ∈ c.source) →
      (∀ {t t₁' : ℝ} {p : P} (x : E),
        t ∈ I' → t₁' ∈ I' → p ∈ U →
        HasDerivAt (fun r => Φ r t₁' x p)
          (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ (t, p))
            (Φ t t₁' x p) (GeodesicExponential.chartVelocity c (fun r => γ (r, p)) t)) t) →
      (∀ {t₁' : ℝ} {p : P} (x : E), t₁' ∈ I' → p ∈ U → Φ t₁' t₁' x p = x) →
      (∀ {t t₁' : ℝ} {p : P} {lo hi : ℝ} {w : ℝ → E},
        Ioo lo hi ⊆ I' → t₁' ∈ Ioo lo hi → p ∈ U →
        (∀ r ∈ Ioo lo hi, HasDerivAt w
          (-AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ (r, p))
            (w r) (GeodesicExponential.chartVelocity c (fun r' => γ (r', p)) r)) r) →
        t ∈ Ioo lo hi → w t = Φ t t₁' (w t₁') p) →
      ∀ {t t₁' : ℝ} {p : P} (x : E) (ht : t ∈ I') (ht₁' : t₁' ∈ I') (hp : p ∈ U),
        mvfderiv I₀ c (γ (t, p))
          (parallelTransport D hreg (fun r => γ (r, p)) oJ ordJ
            (hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
              (fun r hr => hJU ⟨hr, hp⟩))
            (hI'J ht₁') (t₁ := t) (AtlasChart.field c x (γ (t₁', p)))) = Φ t t₁' x p := by
    intro c hc J I' U oJ ordJ a b Φ hI'eq hI'J hJU hsrc _ hinit huniq t t₁' p x ht ht₁' hp
    let γp (r : ℝ) : M := γ (r, p)
    have hγp : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γp J :=
      hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn (fun r hr => hJU ⟨hr, hp⟩)
    have hpar := parallelTransport_isParallel D hreg γp oJ ordJ hγp (hI'J ht₁')
      (AtlasChart.field c x (γ (t₁', p)))
    have hchart := (isParallelOn_iff_chart D oJ hγp hpar.1).1 hpar
    have h0 := huniq (hI'eq ▸ Subset.rfl) (hI'eq ▸ ht₁') hp
      (fun r hr => hchart c hc r (hI'J (hI'eq.symm ▸ hr)) (hsrc (r, p) ⟨hI'eq.symm ▸ hr, hp⟩))
      (hI'eq ▸ ht)
    have hv0 : GeodesicExponential.chartField c γp
        (fun r => parallelTransport D hreg γp oJ ordJ hγp (hI'J ht₁') (t₁ := r)
          (AtlasChart.field c x (γ (t₁', p)))) t₁' = x := by
      change mvfderiv I₀ c (γ (t₁', p)) (parallelTransport D hreg γp oJ ordJ hγp (hI'J ht₁') (t₁ := t₁')
        (AtlasChart.field c x (γ (t₁', p)))) = x
      rw [parallelTransport_self D hreg γp oJ ordJ hγp (hI'J ht₁')]
      exact AtlasChart.push_field c hc x (hsrc (t₁', p) ⟨ht₁', hp⟩)
    rw [hv0] at h0; exact h0
  have hGood0 : Good 0 := by
    have h0W : (t₀, p₀) ∈ W := hseg ⟨by simp, rfl⟩
    obtain ⟨τ, ρ, hτ, hρ, Φ, hsub, hsrc, hderiv, hinit, huniq, _, hsm⟩ :=
      local_chart_parallel_flow D hreg oW hγ h0W
    let I' := Ioo (t₀ - τ) (t₀ + τ)
    refine ⟨c₀, hc₀, I', I', I', ball p₀ ρ, isOpen_Ioo, ordConnected_Ioo, hsub,
      isOpen_Ioo, isOpen_Ioo, isOpen_ball,
      ⟨by linarith, by linarith⟩, by dsimp [seg]; constructor <;> linarith,
      Subset.rfl, Subset.rfl, mem_ball_self hρ, hsrc, hsrc, ?_⟩
    refine hsm.congr fun q hq => ?_
    have hmem : q.1 ∈ I' ∧ q.2.1 ∈ I' ∧ q.2.2.2 ∈ ball p₀ ρ := ⟨hq.1, hq.2.1, hq.2.2.2⟩
    simp only [dite_eq_left hmem]
    exact hflow_eq_pt hc₀ isOpen_Ioo ordConnected_Ioo rfl Subset.rfl hsub hsrc
      hderiv hinit huniq q.2.2.1 hq.1 hq.2.1 hq.2.2.2
  have hOpen : IsOpen {s : Icc (0 : ℝ) 1 | Good s.1} := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨s, hs⟩ ⟨c, hc, J, I₀', I', U, oJ, ordJ, hJU, oI₀', oI', oU, ht₀I, hsI, hI₀J, hI'J, hp₀U, hsrc0, hsrc, hsm⟩
    refine ⟨Subtype.val ⁻¹' (seg ⁻¹' I'), fun s' hs' => ?_,
      (oI'.preimage hseg_cont).preimage continuous_subtype_val, hsI⟩
    exact ⟨c, hc, J, I₀', I', U, oJ, ordJ, hJU, oI₀', oI', oU, ht₀I, hs', hI₀J, hI'J, hp₀U, hsrc0, hsrc, hsm⟩
  have hClosed : IsClosed {s : Icc (0 : ℝ) 1 | Good s.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨s, hs⟩ hnot
    have hsW : (seg s, p₀) ∈ W := hseg ⟨hseg_mem hs, rfl⟩
    obtain ⟨τ, ρ, hτ, hρ, Φ, hsub, hsrc2, hderiv, hinit, huniq, _, hsm2⟩ :=
      local_chart_parallel_flow D hreg oW hγ hsW
    let I₂ := Ioo (seg s - τ) (seg s + τ)
    let c₂ := chartAt E (γ (seg s, p₀))
    have hc₂ : c₂ ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
    refine ⟨Subtype.val ⁻¹' (seg ⁻¹' I₂), fun s' hs' hGs' => ?_,
      (isOpen_Ioo.preimage hseg_cont).preimage continuous_subtype_val,
      ⟨by linarith, by linarith⟩⟩
    obtain ⟨c₁, hc₁, J₁, I₀', I₁, U₁, oJ₁, ordJ₁, hJU₁, oI₀', oI₁, oU₁, ht₀I, hs'I₁, hI₀J₁, hI₁J₁, hp₀U₁, hsrc0, hsrc1, hsm1⟩ := hGs'
    let tm : ℝ := seg s'.1
    have htm_ov : tm ∈ I₁ ∩ I₂ := ⟨hs'I₁, hs'⟩
    let Jnew : Set ℝ := J₁ ∪ I₂
    have oJnew : IsOpen Jnew := oJ₁.union isOpen_Ioo
    have ordJnew : Jnew.OrdConnected :=
      isPreconnected_iff_ordConnected.1
        (ordJ₁.isPreconnected.union tm (hI₁J₁ htm_ov.1) htm_ov.2 ordConnected_Ioo.isPreconnected)
    let Unew : Set P := U₁ ∩ ball p₀ ρ
    have oUnew : IsOpen Unew := oU₁.inter isOpen_ball
    have hJUnew : Jnew ×ˢ Unew ⊆ W := by
      rintro ⟨r, p⟩ ⟨hr, hp⟩
      rcases hr with hr1 | hr2
      · exact hJU₁ ⟨hr1, hp.1⟩
      · exact hsub ⟨hr2, hp.2⟩
    have htr_sm : ContDiffOn ℝ ∞
        (fun q : P × E => mvfderiv I₀ c₂ (γ (tm, q.1)) (AtlasChart.field c₁ q.2 (γ (tm, q.1))))
        (Unew ×ˢ univ) :=
      chart_transition_smooth_at hc₁ hc₂ oUnew
        (hγ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
          (fun p hp => hJUnew ⟨Or.inr htm_ov.2, hp⟩))
        (fun p hp => hsrc1 (tm, p) ⟨htm_ov.1, hp.1⟩)
        (fun p hp => hsrc2 (tm, p) ⟨htm_ov.2, hp.2⟩)
    let T₁ (q : ℝ × ℝ × E × P) : E :=
      if h : q.1 ∈ J₁ ∧ q.2.1 ∈ J₁ ∧ q.2.2.2 ∈ U₁ then
        mvfderiv I₀ c₁ (γ (q.1, q.2.2.2))
          (parallelTransport D hreg (fun r => γ (r, q.2.2.2)) oJ₁ ordJ₁
            (hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
              (fun r hr => hJU₁ ⟨hr, h.2.2⟩))
            h.2.1 (t₁ := q.1) (AtlasChart.field c₀ q.2.2.1 (γ (q.2.1, q.2.2.2))))
      else 0
    let gcomp (q : ℝ × ℝ × E × P) : E :=
      Φ q.1 tm (mvfderiv I₀ c₂ (γ (tm, q.2.2.2))
        (AtlasChart.field c₁ (T₁ (tm, q.2.1, q.2.2.1, q.2.2.2)) (γ (tm, q.2.2.2)))) q.2.2.2
    have hgcomp_sm : ContDiffOn ℝ ∞ gcomp (I₂ ×ˢ I₀' ×ˢ univ ×ˢ Unew) :=
      chart_flow_comp_smooth hsm1 (fun q hq => ⟨htm_ov.1, hq.2.1, mem_univ _, hq.2.2.2.1⟩)
        htr_sm hsm2 (fun q hq => ⟨hq.1, htm_ov.2, mem_univ _, hq.2.2.2.2⟩)
    refine hnot ⟨c₂, hc₂, Jnew, I₀', I₂, Unew, oJnew, ordJnew, hJUnew, oI₀', isOpen_Ioo, oUnew,
      ht₀I, ⟨by linarith, by linarith⟩, hI₀J₁.trans subset_union_left, subset_union_right,
      ⟨hp₀U₁, mem_ball_self hρ⟩,
      fun q hq => hsrc0 q ⟨hq.1, hq.2.1⟩, fun q hq => hsrc2 q ⟨hq.1, hq.2.2⟩,
      hgcomp_sm.congr fun q hq => ?_⟩
    have hmem : q.1 ∈ Jnew ∧ q.2.1 ∈ Jnew ∧ q.2.2.2 ∈ Unew :=
      ⟨Or.inr hq.1, Or.inl (hI₀J₁ hq.2.1), hq.2.2.2⟩
    simp only [dite_eq_left hmem]
    let γp (r : ℝ) : M := γ (r, q.2.2.2)
    have hγp_new : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γp Jnew :=
      hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn (fun r hr => hJUnew ⟨hr, hq.2.2.2⟩)
    have hγp_1 : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γp J₁ := hγp_new.mono subset_union_left
    let hv0 := AtlasChart.field c₀ q.2.2.1 (γ (q.2.1, q.2.2.2))
    have hcoc := parallelTransport_comp D hreg γp oJnew ordJnew hγp_new
      (Or.inl (hI₀J₁ hq.2.1)) (Or.inr htm_ov.2) (Or.inr hq.1) hv0
    have hrestrict : parallelTransport D hreg γp oJnew ordJnew hγp_new (Or.inl (hI₀J₁ hq.2.1)) (t₁ := tm) hv0 =
        parallelTransport D hreg γp oJ₁ ordJ₁ hγp_1 (hI₀J₁ hq.2.1) (t₁ := tm) hv0 := by
      have hpar := parallelTransport_isParallel D hreg γp oJnew ordJnew hγp_new (Or.inl (hI₀J₁ hq.2.1)) hv0
      have hpar1 : IsParallelOn D γp
          (fun r => parallelTransport D hreg γp oJnew ordJnew hγp_new (Or.inl (hI₀J₁ hq.2.1)) (t₁ := r) hv0) J₁ :=
        ⟨hpar.1.mono subset_union_left, fun r hr => hpar.2 r (Or.inl hr)⟩
      simpa [parallelTransport_self] using
        (parallelTransport_eq_of_isParallelOn D hreg oJ₁ ordJ₁ hγp_1 hpar1 (hI₀J₁ hq.2.1) (hI₁J₁ htm_ov.1)).symm
    have hT₁_eq : T₁ (tm, q.2.1, q.2.2.1, q.2.2.2) =
        mvfderiv I₀ c₁ (γ (tm, q.2.2.2))
          (parallelTransport D hreg γp oJ₁ ordJ₁ hγp_1 (hI₀J₁ hq.2.1) (t₁ := tm) hv0) := by
      have hm1 : tm ∈ J₁ ∧ q.2.1 ∈ J₁ ∧ q.2.2.2 ∈ U₁ := ⟨hI₁J₁ htm_ov.1, hI₀J₁ hq.2.1, hq.2.2.2.1⟩
      dsimp only [T₁]; rw [dite_eq_left hm1]
    have hfield_id : AtlasChart.field c₁ (T₁ (tm, q.2.1, q.2.2.1, q.2.2.2)) (γ (tm, q.2.2.2)) =
        parallelTransport D hreg γp oJnew ordJnew hγp_new (Or.inl (hI₀J₁ hq.2.1)) (t₁ := tm) hv0 := by
      rw [hT₁_eq, hrestrict]
      exact (AtlasChart.deriv_invertible c₁ hc₁ (hsrc1 (tm, q.2.2.2) ⟨htm_ov.1, hq.2.2.2.1⟩)).injective
        (AtlasChart.push_field c₁ hc₁ _ (hsrc1 (tm, q.2.2.2) ⟨htm_ov.1, hq.2.2.2.1⟩))
    have hfield_id2 : AtlasChart.field c₂
        (mvfderiv I₀ c₂ (γ (tm, q.2.2.2))
          (AtlasChart.field c₁ (T₁ (tm, q.2.1, q.2.2.1, q.2.2.2)) (γ (tm, q.2.2.2))))
        (γ (tm, q.2.2.2)) =
        parallelTransport D hreg γp oJnew ordJnew hγp_new (Or.inl (hI₀J₁ hq.2.1)) (t₁ := tm) hv0 := by
      rw [hfield_id]
      exact (AtlasChart.deriv_invertible c₂ hc₂ (hsrc2 (tm, q.2.2.2) ⟨htm_ov.2, hq.2.2.2.2⟩)).injective
        (AtlasChart.push_field c₂ hc₂ _ (hsrc2 (tm, q.2.2.2) ⟨htm_ov.2, hq.2.2.2.2⟩))
    have hstep := hflow_eq_pt hc₂ oJnew ordJnew rfl subset_union_right hJUnew
      (fun r hr => hsrc2 r ⟨hr.1, hr.2.2⟩) (fun x ht ht1 hp => hderiv x ht ht1 hp.2) (fun x ht hp => hinit x ht hp.2)
      (fun hsub ht₁' hp => huniq hsub ht₁' hp.2)
      (mvfderiv I₀ c₂ (γ (tm, q.2.2.2))
        (AtlasChart.field c₁ (T₁ (tm, q.2.1, q.2.2.1, q.2.2.2)) (γ (tm, q.2.2.2))))
      hq.1 htm_ov.2 hq.2.2.2
    rw [hfield_id2, hcoc] at hstep
    simpa only [gcomp, γp, hv0] using hstep
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc 0 1).isPreconnected
  have hAll := (show IsClopen {s : Icc (0 : ℝ) 1 | Good s.1} from ⟨hClosed, hOpen⟩).eq_univ
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, hGood0⟩
  have hG1 : Good 1 := by
    have : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Icc (0 : ℝ) 1) ∈ {s : Icc (0 : ℝ) 1 | Good s.1} := by
      rw [hAll]; exact mem_univ _
    exact this
  obtain ⟨c, hc, J, I₀', I₁', U, oJ, ordJ, hJU, oI₀', oI₁', oU, ht₀I, ht₁I, hI₀J, hI₁J, hp₀U, hsrc0, hsrc, hsm⟩ := hG1
  have ht₁_eq : seg 1 = t₁ := by dsimp [seg]; ring
  rw [ht₁_eq] at ht₁I
  let c₁ := chartAt E (γ (t₁, p₀))
  have hc₁ : c₁ ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have oW1 : IsOpen (W ∩ γ ⁻¹' c₁.source) :=
    hγ.continuousOn.isOpen_inter_preimage oW c₁.open_source
  obtain ⟨ε₁, hε₁, hbox₁⟩ := Metric.isOpen_iff.1 oW1 (t₁, p₀) ⟨hJU ⟨hI₁J ht₁I, hp₀U⟩, mem_chart_source E _⟩
  let I₁'' := I₁' ∩ Ioo (t₁ - ε₁ / 2) (t₁ + ε₁ / 2)
  let U'' := U ∩ ball p₀ (ε₁ / 2)
  have oI₁'' : IsOpen I₁'' := oI₁'.inter isOpen_Ioo
  have oU'' : IsOpen U'' := oU.inter isOpen_ball
  have hsrc1'' : ∀ q ∈ I₁'' ×ˢ U'', γ q ∈ c₁.source := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    refine (hbox₁ ?_).2
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (lt_trans (mem_ball.mp hp.2) (half_lt_self hε₁))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
  have htr_end := chart_transition_smooth_at hc hc₁ (oI₁''.prod oU'')
    (hγ.mono fun q hq => hJU ⟨hI₁J hq.1.1, hq.2.1⟩)
    (fun q hq => hsrc q ⟨hq.1.1, hq.2.1⟩)
    hsrc1''
  refine ⟨J, I₀', I₁'', U'', oJ, ordJ, fun q hq => hJU ⟨hq.1, hq.2.1⟩, oI₀', oI₁'', oU'',
    ht₀I, ⟨ht₁I, ⟨by linarith, by linarith⟩⟩, hI₀J, inter_subset_left.trans hI₁J,
    ⟨hp₀U, mem_ball_self (half_pos hε₁)⟩,
    fun q hq => hsrc0 q ⟨hq.1, hq.2.1⟩,
    hsrc1'', ?_⟩
  let S_end : Set (ℝ × ℝ × E × P) := I₁'' ×ˢ I₀' ×ˢ univ ×ˢ U''
  have hfst_end : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × E × P => (q.1, q.2.2.2)) S_end :=
    (contDiff_fst.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hsm_end : ContDiffOn ℝ ∞ _ S_end :=
    hsm.mono (fun (q : ℝ × ℝ × E × P) hq => ⟨hq.1.1, hq.2.1, mem_univ _, hq.2.2.2.1⟩)
  have hcomp := htr_end.comp (hfst_end.prodMk hsm_end)
    (fun (q : ℝ × ℝ × E × P) hq => ⟨⟨hq.1, hq.2.2.2⟩, mem_univ _⟩)
  refine hcomp.congr fun q hq => ?_
  have hm : q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.2 ∈ U := ⟨hI₁J hq.1.1, hI₀J hq.2.1, hq.2.2.2.1⟩
  have hm' : q.1 ∈ J ∧ q.2.1 ∈ J ∧ q.2.2.2 ∈ U'' := ⟨hI₁J hq.1.1, hI₀J hq.2.1, hq.2.2.2⟩
  dsimp only [S_end, hfst_end, hsm_end] at *
  simp only [Function.comp_apply, dite_eq_left hm']
  congr 1
  have hv_eq := (AtlasChart.deriv_invertible c hc (hsrc (q.1, q.2.2.2) ⟨hq.1.1, hq.2.2.2.1⟩)).injective
    (AtlasChart.push_field c hc (mvfderiv I₀ c (γ (q.1, q.2.2.2))
      (parallelTransport D hreg (fun r => γ (r, q.2.2.2)) oJ ordJ
        (hγ.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn (fun r hr => hJU ⟨hr, hq.2.2.2.1⟩))
        (hI₀J hq.2.1) (t₁ := q.1) (AtlasChart.field c₀ q.2.2.1 (γ (q.2.1, q.2.2.2)))))
      (hsrc (q.1, q.2.2.2) ⟨hq.1.1, hq.2.2.2.1⟩))
  rw [dite_eq_left hm]
  simpa only [c₀] using hv_eq.symm

/-- Smooth local isometries preserve parallel vector fields along smooth curves. -/
theorem localIsometry_preserves_parallel
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold I₀ ∞ N] [T2Space N]
    {G : LorentzianMetric I₀ M} {H : LorentzianMetric I₀ N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : ConnM) (DN : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ γ J)
    (into : MapsTo γ J e.source)
    {V : (t : ℝ) → TangentSpace I₀ (γ t)}
    (hV : IsParallelOn DM γ V J) :
    IsParallelOn DN (e ∘ γ) (fun t => mfderiv I₀ I₀ (e : M → N) (γ t) (V t)) J := by
  have he_sm : ContMDiffOn I₀ I₀ ∞ (e : M → N) e.source := iso.1
  have heγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₀ ∞ (e ∘ γ) J := he_sm.comp hg into
  have hsm_out : Jacobi.SmoothOn (e ∘ γ) (fun t => mfderiv I₀ I₀ (e : M → N) (γ t) (V t)) J := fun t ht => by
    apply ContMDiffAt.contMDiffWithinAt
    have hVt := hV.1.contMDiffAt (oJ.mem_nhds ht)
    have htm := (he_sm.contMDiffAt (e.open_source.mem_nhds (into ht))).contMDiffAt_tangentMap (X := TotalSpace.mk' E (γ t) (V t)) (m := ∞) (by simp)
    exact htm.comp t hVt
  have hVc := (isParallelOn_iff_chart DM oJ hg hV.1).1 hV
  refine (isParallelOn_iff_chart DN oJ heγ_sm hsm_out).2 fun c hc t ht hsrc => ?_
  · let c' : OpenPartialHomeomorph M E := e.trans c
    have hc' : c' ∈ IsManifold.maximalAtlas I₀ ∞ M :=
      OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c'
        (fun x hx => ((contMDiffAt_of_mem_maximalAtlas hc hx.2).comp x
          (iso.1.contMDiffAt (e.open_source.mem_nhds hx.1))).contMDiffWithinAt)
        (fun y hy => ((iso.2.1.contMDiffAt (e.open_target.mem_nhds hy.2)).comp y
          (contMDiffAt_symm_of_mem_maximalAtlas hc hy.1)).contMDiffWithinAt)
    have hsrc' : γ t ∈ c'.source := ⟨into ht, hsrc⟩
    have hhd := hVc c' hc' t ht hsrc'
    have hcf_eq : GeodesicExponential.chartField c (e ∘ γ)
        (fun s => mfderiv I₀ I₀ (e : M → N) (γ s) (V s)) =ᶠ[𝓝 t]
        GeodesicExponential.chartField c' γ V :=
      Filter.mem_of_superset (Filter.inter_mem (oJ.mem_nhds ht)
        ((hg.contMDiffAt (oJ.mem_nhds ht)).continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hsrc')))
        fun s hs => by
          have hd_e := (iso.1.contMDiffAt (e.open_source.mem_nhds hs.2.1)).mdifferentiableAt (by simp)
          have hd_c := (contMDiffAt_of_mem_maximalAtlas hc hs.2.2).mdifferentiableAt (by simp)
          exact (mfderiv_comp_apply (γ s) hd_c hd_e (V s)).symm
    have hvel_eq : GeodesicExponential.chartVelocity c (e ∘ γ) t =
        GeodesicExponential.chartVelocity c' γ t := by
      have hd_e : MDifferentiableAt I₀ I₀ (e : M → N) (γ t) :=
        (iso.1.contMDiffAt (e.open_source.mem_nhds hsrc'.1)).mdifferentiableAt (by simp)
      have hd_c : MDifferentiableAt I₀ I₀ (c : N → E) (e (γ t)) :=
        (contMDiffAt_of_mem_maximalAtlas hc hsrc'.2).mdifferentiableAt (by simp)
      have hd_γ := (hg.contMDiffAt (oJ.mem_nhds ht)).mdifferentiableAt (by simp)
      have hcv : curveVelocity (e ∘ γ) t = mfderiv I₀ I₀ (e : M → N) (γ t) (curveVelocity γ t) :=
        mfderiv_comp_apply t hd_e hd_γ (1 : ℝ)
      change mfderiv I₀ I₀ (c : N → E) (e (γ t)) (curveVelocity (e ∘ γ) t) =
        mfderiv I₀ I₀ ((c : N → E) ∘ (e : M → N)) (γ t) (curveVelocity γ t)
      rw [hcv, ← mfderiv_comp_apply (γ t) hd_c hd_e (curveVelocity γ t)]
    have hΓ_eq (u w : E) :
        AtlasChart.connectionSymbol (Module.finBasis ℝ E) c DN (e (γ t)) u w =
          AtlasChart.connectionSymbol (Module.finBasis ℝ E) c' DM (γ t) u w := by
      let b := Module.finBasis ℝ E
      have hpush_f (a : E) :
          pushField e (AtlasChart.field c' a) =ᶠ[𝓝 (e (γ t))] AtlasChart.field c a := by
        filter_upwards [(e.open_target.inter c.open_source).mem_nhds ⟨e.map_source hsrc'.1, hsrc'.2⟩]
          with q hq
        have hp : e.symm q ∈ c'.source := ⟨e.map_target hq.1, by simpa [e.right_inv hq.1] using hq.2⟩
        have hpush := AtlasChart.push_field c' hc' a hp
        have hde := (iso.1.contMDiffAt (e.open_source.mem_nhds hp.1)).mdifferentiableAt (by simp)
        have hdc := (contMDiffAt_of_mem_maximalAtlas hc hq.2).mdifferentiableAt (by simp)
        have hch := mfderiv_comp_apply (e.symm q) (by rwa [e.right_inv hq.1]) hde (AtlasChart.field c' a (e.symm q))
        have hres : mfderiv I₀ I₀ (c : N → E) q (pushField e (AtlasChart.field c' a) q) = a := by
          have heq_q : e (e.symm q) = q := e.right_inv hq.1
          rw [heq_q] at hch
          exact hch.symm.trans hpush
        exact (AtlasChart.deriv_invertible c hc hq.2).injective (hres.trans (AtlasChart.push_field c hc a hq.2).symm)
      have hconn_eq (i j : Fin (Module.finrank ℝ E)) :
          mvfderiv I₀ c (e (γ t)) (DN (AtlasChart.field c (b j)) (e (γ t)) (AtlasChart.field c (b i) (e (γ t)))) =
          mvfderiv I₀ c' (γ t) (DM (AtlasChart.field c' (b j)) (γ t) (AtlasChart.field c' (b i) (γ t))) := by
        have hpre := localIsometry_preserves_connection iso DM DN hGM htM hHN htN hsrc'.1
          (AtlasChart.field c' (b j)) (AtlasChart.field_mdifferentiable c' hc' (b j) hsrc')
          (AtlasChart.field c' (b i) (γ t))
        have hd_e := (iso.1.contMDiffAt (e.open_source.mem_nhds hsrc'.1)).mdifferentiableAt (by simp)
        have hd_c := (contMDiffAt_of_mem_maximalAtlas hc hsrc'.2).mdifferentiableAt (by simp)
        have hbi : mfderiv I₀ I₀ (e : M → N) (γ t) (AtlasChart.field c' (b i) (γ t)) = AtlasChart.field c (b i) (e (γ t)) := by
          have hself := (hpush_f (b i)).self_of_nhds
          change mfderiv I₀ I₀ (e : M → N) (e.symm (e (γ t))) (AtlasChart.field c' (b i) (e.symm (e (γ t)))) =
            AtlasChart.field c (b i) (e (γ t)) at hself
          have hlr : e.symm (e (γ t)) = γ t := e.left_inv hsrc'.1
          have hcast : ∀ q : M, q = γ t →
              (mfderiv I₀ I₀ (e : M → N) q (AtlasChart.field c' (b i) q) = AtlasChart.field c (b i) (e (γ t))) →
              mfderiv I₀ I₀ (e : M → N) (γ t) (AtlasChart.field c' (b i) (γ t)) = AtlasChart.field c (b i) (e (γ t)) := by
            rintro _ rfl h; exact h
          exact hcast _ hlr hself
        have hmd1 := pushField_mdiffAt iso hsrc'.1 (AtlasChart.field_mdifferentiable c' hc' (b j) hsrc')
        have hmd2 := AtlasChart.field_mdifferentiable c hc (b j) hsrc'.2
        have hDN_eq : DN (pushField e (AtlasChart.field c' (b j))) (e (γ t)) =
            DN (AtlasChart.field c (b j)) (e (γ t)) :=
          DN.isCovariantDerivativeOn.congr_of_eventuallyEq hmd1 hmd2 Filter.univ_mem (hpush_f (b j))
        rw [hbi, hDN_eq] at hpre
        have hch := mfderiv_comp_apply (γ t) hd_c hd_e (DM (AtlasChart.field c' (b j)) (γ t) (AtlasChart.field c' (b i) (γ t)))
        change mvfderiv I₀ (c : N → E) (e (γ t)) _ = mvfderiv I₀ ((c : N → E) ∘ (e : M → N)) (γ t) _
        rw [← hpre]; exact hch.symm
      have hdecomp_u : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
      have hdecomp_w : w = ∑ j, b.repr w j • b j := (b.sum_repr w).symm
      rw [hdecomp_u, hdecomp_w]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun j _ => congrArg (b.repr w j • ·)
        (Finset.sum_congr rfl fun i _ => congrArg (b.repr u i • ·) ?_)
      rw [AtlasChart.connectionSymbol_basis, AtlasChart.connectionSymbol_basis]
      exact hconn_eq j i
    rw [hcf_eq.self_of_nhds, hvel_eq]
    change HasDerivAt _ (-(AtlasChart.connectionSymbol (Module.finBasis ℝ E) c DN (e (γ t)) _ _)) t
    rw [hΓ_eq]
    exact hhd.congr_of_eventuallyEq hcf_eq

end ManifoldParallel

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
