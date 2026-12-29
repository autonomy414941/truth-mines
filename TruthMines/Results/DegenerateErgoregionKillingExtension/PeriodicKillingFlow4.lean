module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.Calculus4

/-!
# Spatial differentials and isometries of periodic Killing flows

The collar and ergoregion arguments share the same finite isometry theorem.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- Differentiate the spatial derivative of a smooth flow by exchanging time
and space derivatives. The time derivative need only be known at the given time. -/
lemma flow_hasDerivAt_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set ℝ} (hT_open : IsOpen T) {W : Set E} (hW_open : IsOpen W) {Ψ : ℝ → E → E}
    (hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => Ψ p.1 p.2)
      (T ×ˢ W))
    {x₀ : E} (hx₀ : x₀ ∈ W) (u : E) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (ev : E →L[ℝ] ℝ) {X : E → ℝ}
    (hX : ∀ z ∈ W, HasDerivAt (fun s => ev (Ψ s z)) (X z) t₀) :
    HasDerivAt (fun s => ev (fderiv ℝ (Ψ s) x₀ u)) (fderiv ℝ X x₀ u) t₀ := by
  let G : ℝ × E → ℝ := fun p => ev (Ψ p.1 p.2)
  have hDom_open : IsOpen (T ×ˢ W) := hT_open.prod hW_open
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (T ×ˢ W) :=
    (ev.contDiff).comp_contDiffOn hΨ_smooth
  have hdfG_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ G) (T ×ˢ W) :=
    hG_cd.fderiv_of_isOpen hDom_open (by simp)
  have hdfG_diff : DifferentiableAt ℝ (fderiv ℝ G) (t₀, x₀) :=
    ((hdfG_cd.contDiffAt (hDom_open.mem_nhds ⟨ht₀, hx₀⟩)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_diff : ∀ s ∈ T, ∀ y ∈ W, DifferentiableAt ℝ (Ψ s) y := by
    intro s hs y hy
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × E => Ψ p.1 p.2) (s, y) :=
      hΨ_smooth.contDiffAt (hDom_open.mem_nhds ⟨hs, hy⟩)
    exact ((hp.comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((1 : ℝ), (0 : E)) ((0 : ℝ), u) =
      fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((0 : ℝ), u) ((1 : ℝ), (0 : E)) := by
    refine second_derivative_symmetric_of_eventually (f := G) ?_ hdfG_diff.hasFDerivAt _ _
    filter_upwards [hDom_open.mem_nhds ⟨ht₀, hx₀⟩] with p hp
    exact (((hG_cd.contDiffAt (hDom_open.mem_nhds hp)).of_le
      (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hlhs : HasDerivAt (fun s : ℝ => fderiv ℝ G (s, x₀) ((0 : ℝ), u))
      (fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((1 : ℝ), (0 : E)) ((0 : ℝ), u)) t₀ := by
    have hin : HasDerivAt (fun s : ℝ => (s, x₀)) ((1 : ℝ), (0 : E)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    have hcomp1 := HasFDerivAt.comp_hasDerivAt t₀ (l := fderiv ℝ G)
      (f := fun s : ℝ => (s, x₀)) hdfG_diff.hasFDerivAt hin
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt t₀ hcomp1
  have hlhs_eq : (fun s : ℝ => ev (fderiv ℝ (Ψ s) x₀ u)) =ᶠ[𝓝 t₀]
      fun s : ℝ => fderiv ℝ G (s, x₀) ((0 : ℝ), u) := by
    filter_upwards [hT_open.mem_nhds ht₀] with s hs
    have hG_at : DifferentiableAt ℝ G (s, x₀) :=
      ((hG_cd.contDiffAt (hDom_open.mem_nhds ⟨hs, hx₀⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin_y : HasFDerivAt (fun z : E => (s, z))
        (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const s x₀).prodMk (hasFDerivAt_id x₀)
    have hc1 : HasFDerivAt (fun z : E => ev (Ψ s z))
        ((fderiv ℝ G (s, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      hG_at.hasFDerivAt.comp x₀ hin_y
    have hc2 : HasFDerivAt (fun z : E => ev (Ψ s z))
        (ev.comp (fderiv ℝ (Ψ s) x₀)) x₀ :=
      ev.hasFDerivAt.comp x₀ (hΨ_diff s hs x₀ hx₀).hasFDerivAt
    exact congr_arg (fun T : E →L[ℝ] ℝ => T u) (hc2.unique hc1)
  have hrhs : fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((0 : ℝ), u) ((1 : ℝ), (0 : E)) =
      fderiv ℝ X x₀ u := by
    have hin_z : HasFDerivAt (fun z : E => (t₀, z))
        (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hc1 : HasFDerivAt (fun z : E => fderiv ℝ G (t₀, z) ((1 : ℝ), (0 : E)))
        (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).comp
          (fderiv ℝ (fderiv ℝ G) (t₀, x₀))).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).hasFDerivAt.comp (t₀, x₀)
        hdfG_diff.hasFDerivAt).comp x₀ hin_z
    have hev_X : (fun z : E => fderiv ℝ G (t₀, z) ((1 : ℝ), (0 : E))) =ᶠ[𝓝 x₀]
        X := by
      filter_upwards [hW_open.mem_nhds hx₀] with z hz
      have hG_z : DifferentiableAt ℝ G (t₀, z) :=
        ((hG_cd.contDiffAt (hDom_open.mem_nhds ⟨ht₀, hz⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hd_z : HasDerivAt (fun s : ℝ => ev (Ψ s z))
          (fderiv ℝ G (t₀, z) ((1 : ℝ), (0 : E))) t₀ :=
        HasFDerivAt.comp_hasDerivAt t₀ (l := G) (f := fun s : ℝ => (s, z))
          hG_z.hasFDerivAt ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z))
      exact hd_z.unique (hX z hz)
    exact (congrArg (fun L : E →L[ℝ] ℝ => L u)
      (hc1.congr_of_eventuallyEq hev_X.symm).fderiv).symm
  rw [hsymm, hrhs] at hlhs
  exact hlhs.congr_of_eventuallyEq hlhs_eq

/-- Time derivative of a spatial Jacobian on an open time-space box. -/
lemma flow_hasDerivAt_jacobian4
    {T : Set ℝ} {W : Set Vec4} {Φ : ℝ → Vec4 → Vec4} {Z : VecField4}
    (hT : IsOpen T) (hW : IsOpen W)
    (hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2) (T ×ˢ W))
    {x : Vec4} (hx : x ∈ W) {t : ℝ} (ht : t ∈ T)
    (hgen : ∀ z ∈ W, ∀ i, HasDerivAt (fun s => Φ s z i) (Z z i) t) (i j : Fin 4) :
    HasDerivAt (fun s => jacobianMat4 (Φ s) x i j) (pderiv4 j (fun z => Z z i) x) t := by
  have hd := flow_hasDerivAt_fderiv hT hW (Ψ := Φ) hcd hx (basisVec4 j) ht (coordCLM4 i)
    (X := fun z => Z z i) (fun z hz => hgen z hz i)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hT.mem_nhds ht] with s hs
  have hdΦ : DifferentiableAt ℝ (Φ s) x :=
    (((hcd.contDiffAt ((hT.prod hW).mem_nhds ⟨hs, hx⟩)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
  exact jacobianMat4_eq_fderiv_apply hdΦ i j

/-- Complete `2π`-periodic stationary Killing flow `Φ : ℝ → ℝ⁴ → ℝ⁴` generated by `Z` on `U`
(without the global effectiveness side-condition `effective_period`, which propagates automatically
from an effective sub-domain upon gluing). -/
structure IsPeriodicKillingFlow4
    (Z : VecField4) (Φ : ℝ → Vec4 → Vec4) (g : Sym2Field4) (U : Set Vec4) : Prop where
  killing : IsKillingField4 Z g U
  commutes_stationary : ∀ x ∈ U, lieBracket4 stationaryVec4 Z x = 0
  flow_smooth : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (Set.univ ×ˢ U)
  flow_maps : ∀ θ : ℝ, ∀ x ∈ U, Φ θ x ∈ U
  flow_zero : ∀ x ∈ U, Φ 0 x = x
  flow_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, Φ (θ₁ + θ₂) x = Φ θ₁ (Φ θ₂ x)
  flow_stationary : ∀ θ s : ℝ, ∀ x ∈ U, Φ θ (stationaryFlow4 s x) = stationaryFlow4 s (Φ θ x)
  flow_generator : ∀ x ∈ U, ∀ μ : Fin 4, deriv (fun θ => Φ θ x μ) 0 = Z x μ
  flow_period : ∀ x ∈ U, Φ (2 * Real.pi) x = x

lemma IsEffectivePeriodicKillingFlow4.toIsPeriodicKillingFlow4
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (h : IsEffectivePeriodicKillingFlow4 Z Φ g U) :
    IsPeriodicKillingFlow4 Z Φ g U where
  killing := h.killing
  commutes_stationary := h.commutes_stationary
  flow_smooth := h.flow_smooth
  flow_maps := h.flow_maps
  flow_zero := h.flow_zero
  flow_add := h.flow_add
  flow_stationary := h.flow_stationary
  flow_generator := h.flow_generator
  flow_period := h.flow_period

lemma IsPeriodicKillingFlow4.hasDerivAt_flow
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (h : IsPeriodicKillingFlow4 Z Φ g U)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => Φ s x μ) (Z (Φ θ x) μ) θ := by
  let y : Vec4 := Φ θ x
  have hy : y ∈ U := h.flow_maps θ x hx
  have hopen_prod : IsOpen (Set.univ ×ˢ U : Set (ℝ × Vec4)) := isOpen_univ.prod hU
  have hp_mem : ((0 : ℝ), y) ∈ (Set.univ ×ˢ U : Set (ℝ × Vec4)) := ⟨trivial, hy⟩
  have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2 μ) (0, y) :=
    (h.flow_smooth μ).contDiffAt (hopen_prod.mem_nhds hp_mem)
  have hcd_0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => Φ τ y μ) 0 :=
    hcd_at.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hdiff_0 : DifferentiableAt ℝ (fun τ : ℝ => Φ τ y μ) 0 :=
    (hcd_0.of_le (by simp)).differentiableAt one_ne_zero
  have hhd_0 : HasDerivAt (fun τ : ℝ => Φ τ y μ) (Z y μ) 0 := by
    rw [← h.flow_generator y hy μ]
    exact hdiff_0.hasDerivAt
  let g_sub : ℝ → ℝ := fun s : ℝ => s - θ
  have hsub : HasDerivAt g_sub 1 θ := by
    have h0 : HasDerivAt (fun s : ℝ => (1 : ℝ) * s + (-θ)) ((1 : ℝ) * 1) θ :=
      ((hasDerivAt_id θ).const_mul (1 : ℝ)).add_const (-θ)
    convert h0 using 1
    · ext s; dsimp [g_sub]; ring
    · ring
  have hhd_0' : HasDerivAt (fun τ : ℝ => Φ τ y μ) (Z y μ) (g_sub θ) := by
    dsimp [g_sub]; rw [sub_self]; exact hhd_0
  have hcomp := HasDerivAt.comp θ hhd_0' hsub
  have hfun_eq : ((fun τ : ℝ => Φ τ y μ) ∘ g_sub) = (fun s : ℝ => Φ s x μ) := by
    ext s
    dsimp [Function.comp_def, g_sub, y]
    rw [← h.flow_add (s - θ) θ x hx, sub_add_cancel]
  rw [hfun_eq, mul_one] at hcomp
  exact hcomp

/-- Time derivative at `s = 0` of the spatial Jacobian `fderiv ℝ (Φ s) y₀` of a complete periodic
Killing flow equals `fderiv ℝ Z y₀`. -/
lemma IsPeriodicKillingFlow4.hasDerivAt_fderiv_zero
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U : Set Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g U)
    (hU_open : IsOpen U) {y₀ : Vec4} (hy₀ : y₀ ∈ U) (u : Vec4) (σ : Fin 4) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (Φ s) y₀ u σ)
      (∑ μ : Fin 4, u μ * pderiv4 μ (fun z => Z z σ) y₀) 0 := by
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  rw [← fderiv_apply_eq_sum_pderiv4 (fun z => Z z σ) y₀ u]
  refine flow_hasDerivAt_fderiv isOpen_univ hU_open (Ψ := Φ) hΦ_smooth hy₀ u (mem_univ 0)
    (coordCLM4 σ) (X := fun z => Z z σ) ?_
  intro z hz
  have hd := hflow.hasDerivAt_flow hU_open hz 0 σ
  rw [hflow.flow_zero z hz] at hd
  exact hd

/-- Finite isometry property `(Φ α)^* g = g` (in bilinear-form form) for any complete periodic
Killing flow `IsPeriodicKillingFlow4 Z Φ g U`. -/
lemma IsPeriodicKillingFlow4.isometry
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4} {U Ω : Set Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g U)
    (hg : IsSmoothLorentzianMetric4 g Ω) (hU_open : IsOpen U) (hU_sub : U ⊆ Ω)
    (α : ℝ) {x : Vec4} (hx : x ∈ U) (v w : Vec4) :
    bilinForm4 (g (Φ α x)) (fderiv ℝ (Φ α) x v) (fderiv ℝ (Φ α) x w) =
      bilinForm4 (g x) v w := by
  have hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  have hΦ_diff : ∀ β : ℝ, ∀ y ∈ U, DifferentiableAt ℝ (Φ β) y := by
    intro β y hy
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ p.1 p.2) (β, y) :=
      hΦ_smooth.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hy⟩)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => Φ β z) y :=
      hp.comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (hcomp.of_le (by simp)).differentiableAt one_ne_zero
  let H : ℝ → ℝ := fun β =>
    bilinForm4 (g (Φ β x)) (fderiv ℝ (Φ β) x v) (fderiv ℝ (Φ β) x w)
  have hH_deriv : ∀ β₀ : ℝ, HasDerivAt H 0 β₀ := by
    intro β₀
    let y₀ : Vec4 := Φ β₀ x
    have hy₀ : y₀ ∈ U := hflow.flow_maps β₀ x hx
    have hy₀_Ω : y₀ ∈ Ω := hU_sub hy₀
    let v₀ : Vec4 := fderiv ℝ (Φ β₀) x v
    let w₀ : Vec4 := fderiv ℝ (Φ β₀) x w
    have hH_shift : (fun s : ℝ => H (β₀ + s)) =ᶠ[nhds 0]
        fun s : ℝ => bilinForm4 (g (Φ s y₀))
          (fderiv ℝ (Φ s) y₀ v₀) (fderiv ℝ (Φ s) y₀ w₀) := by
      refine Filter.Eventually.of_forall fun s => ?_
      have hev_y : Φ (β₀ + s) =ᶠ[nhds x] fun z => Φ s (Φ β₀ z) := by
        filter_upwards [hU_open.mem_nhds hx] with z hz
        rw [add_comm β₀ s, hflow.flow_add s β₀ z hz]
      have hfd_eq : fderiv ℝ (Φ (β₀ + s)) x =
          (fderiv ℝ (Φ s) y₀).comp (fderiv ℝ (Φ β₀) x) := by
        have h1 : HasFDerivAt (fun z => Φ s (Φ β₀ z))
            ((fderiv ℝ (Φ s) y₀).comp (fderiv ℝ (Φ β₀) x)) x :=
          (hΦ_diff s y₀ hy₀).hasFDerivAt.comp x (hΦ_diff β₀ x hx).hasFDerivAt
        exact (h1.congr_of_eventuallyEq hev_y).fderiv
      have hy_eq : Φ (β₀ + s) x = Φ s y₀ := by
        rw [add_comm β₀ s, hflow.flow_add s β₀ x hx]
      dsimp only [H]
      rw [hy_eq, hfd_eq]
      rfl
    have hfd_zero : ∀ u : Vec4, fderiv ℝ (Φ 0) y₀ u = u := by
      intro u
      have hev0 : Φ 0 =ᶠ[nhds y₀] id := by
        filter_upwards [hU_open.mem_nhds hy₀] with z hz
        exact hflow.flow_zero z hz
      have h1 : HasFDerivAt (Φ 0) (ContinuousLinearMap.id ℝ Vec4) y₀ :=
        (hasFDerivAt_id y₀).congr_of_eventuallyEq hev0
      rw [h1.fderiv]; rfl
    have hΦ0_y : Φ 0 y₀ = y₀ := hflow.flow_zero y₀ hy₀
    have hg_deriv : ∀ a b : Fin 4,
        HasDerivAt (fun s : ℝ => g (Φ s y₀) a b)
          (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z a b) y₀) 0 := by
      intro a b
      have hg_diff : DifferentiableAt ℝ (fun z => g z a b) y₀ :=
        (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hy₀_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc := hasDerivAt_comp_vec4_curve (by rwa [hΦ0_y])
        (fun ρ => hflow.hasDerivAt_flow hU_open hy₀ 0 ρ)
      rwa [hΦ0_y] at hc
    have hsum_deriv : HasDerivAt
        (fun s : ℝ => bilinForm4 (g (Φ s y₀))
          (fderiv ℝ (Φ s) y₀ v₀) (fderiv ℝ (Φ s) y₀ w₀))
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α' : Fin 4, v₀ α' * pderiv4 α' (fun z => Z z μ) y₀) * g y₀ μ ν * w₀ ν +
           v₀ μ * (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z μ ν) y₀) * w₀ ν +
           v₀ μ * g y₀ μ ν * (∑ α' : Fin 4, w₀ α' * pderiv4 α' (fun z => Z z ν) y₀))) 0 := by
      unfold bilinForm4
      refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
      have h1 := hflow.hasDerivAt_fderiv_zero hU_open hy₀ v₀ μ
      have h2 := hg_deriv μ ν
      have h3 := hflow.hasDerivAt_fderiv_zero hU_open hy₀ w₀ ν
      have h12 := h1.fun_mul h2
      have h123 := h12.fun_mul h3
      convert h123 using 1
      simp only [hfd_zero v₀, hfd_zero w₀, hΦ0_y]
      ring
    have hlie0 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α' : Fin 4, v₀ α' * pderiv4 α' (fun z => Z z μ) y₀) * g y₀ μ ν * w₀ ν +
           v₀ μ * (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z μ ν) y₀) * w₀ ν +
           v₀ μ * g y₀ μ ν * (∑ α' : Fin 4, w₀ α' * pderiv4 α' (fun z => Z z ν) y₀))) = 0 := by
      have halg :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            ((∑ α' : Fin 4, v₀ α' * pderiv4 α' (fun z => Z z μ) y₀) * g y₀ μ ν * w₀ ν +
             v₀ μ * (∑ ρ : Fin 4, Z y₀ ρ * pderiv4 ρ (fun z => g z μ ν) y₀) * w₀ ν +
             v₀ μ * g y₀ μ ν * (∑ α' : Fin 4, w₀ α' * pderiv4 α' (fun z => Z z ν) y₀))) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, v₀ μ * lieDerivMetric4 Z g y₀ μ ν * w₀ ν := by
        unfold lieDerivMetric4
        simp only [Fin.sum_univ_four]; ring
      rw [halg]
      simp [hflow.killing.killing y₀ hy₀]
    rw [hlie0] at hsum_deriv
    have h0 := hsum_deriv.congr_of_eventuallyEq hH_shift
    let g_sub : ℝ → ℝ := fun t => t - β₀
    have hg_sub : HasDerivAt g_sub 1 β₀ := (hasDerivAt_id' β₀).sub_const β₀
    have h0' : HasDerivAt (fun s : ℝ => H (β₀ + s)) 0 (g_sub β₀) := by
      dsimp [g_sub]; simpa [sub_self] using h0
    have hcomp := h0'.comp β₀ hg_sub
    have hfn : ((fun s : ℝ => H (β₀ + s)) ∘ fun t : ℝ => t - β₀) = H := by
      ext t; dsimp; ring_nf
    rwa [hfn, zero_mul] at hcomp
  have hH0 : H 0 = bilinForm4 (g x) v w := by
    dsimp [H]
    have hev0 : Φ 0 =ᶠ[nhds x] id := by
      filter_upwards [hU_open.mem_nhds hx] with z hz
      exact hflow.flow_zero z hz
    have h1 : HasFDerivAt (Φ 0) (ContinuousLinearMap.id ℝ Vec4) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hev0
    rw [hflow.flow_zero x hx, h1.fderiv]
    rfl
  exact (is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
    (fun s => (hH_deriv s).deriv) α 0).trans hH0

end TruthMines.DegenerateErgoregionKillingExtension
