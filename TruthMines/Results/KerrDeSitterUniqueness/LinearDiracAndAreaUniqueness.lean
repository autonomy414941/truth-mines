module

public import TruthMines.Results.KerrDeSitterUniqueness.StaticAndConnectedRigidity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chiral Linear Dirac / Log-Modulus Uniqueness (`(S7)–(S8)`, Theorems 1–3) and Hyperbolic Routhian Horizon Area-Density Uniqueness (Theorem 4)

Formalizes the four external-audit structural theorems for `N = 2` stationary axisymmetric
Einstein–de Sitter black holes (`Ric(g) = Λ g`, `Λ > 0`):

1. **Theorem 1 — Gradient-Free Half-Plane Petrov Type-D Uniqueness & Infinitesimal Non-Bifurcation**:
   - `half_plane_gradient_free_typeD_uniqueness`: from `(S8)` for `|v|² = |(Q - 1) ρ^{1/2} E^{1/3}|²`,
     `0 < Q_r` (`Re Q > 0`) and `0 < W` on `{p ∈ (a₁, b₁) × (a₂, b₂) | 0 < |v(p)|²}` with
     `|v|²|_{∂D} = 0` force `|v|² ≡ 0` across `[a₁, b₁] × [a₂, b₂]` with **zero gradient bound**;
   - `infinitesimal_non_bifurcation_dirichlet`: every Dirichlet solution `δv|_{∂D} = 0` of the
     linearized Type-D operator `Δ_μ δv = 5 e^{2a} W δv` (`0 < μ`, `0 < W`) vanishes identically.
2. **Theorem 2 — Complex Weyl Gauss–Bonnet & Petrov Mean-Value Laws**:
   - `weyl_re_gauss_bonnet_mean_value`: `∫_D e^{2a} Re E = (Λ / 3) ∫_D e^{2a}`;
   - `petrov_qr_mean_value_and_halfspace_uniqueness`: `∫_D (Q_r - 1) e^{2a} W = 0` and
     `(∀ p ∈ D, Q_r p ≤ 1) ⟹ ∀ p ∈ D, Q_r p = 1`.
3. **Theorem 3 — Phase-Rotated `(S7)` Integral Criterion**:
   - `phase_rotated_s7_integral_uniqueness`: integrating `Re(∂̄_μ(c X₊ conj v))` over
     `[a₁, b₁] × [a₂, b₂]` with `v|_{∂D} = 0` forces `v ≡ 0` whenever
     `Re(e^{iϑ} R₊) < 0` and `Re(e^{iϑ} conj R₋) ≤ 0` (allowing `Re Q ≤ 0` and `Q = 0`).
4. **Theorem 4 — Hyperbolic Routhian Geodesic Convexity & 1D Horizon Area-Density Uniqueness**:
   - `routhian_geodesic_second_deriv`: proves strict geodesic convexity of `2 Λ e^{2 k(s) - u(s)}`
     along `ℝ_k × ℍ²` geodesics (`k'' = 0`, `u'' = -e^{-2u} (Y')²`);
   - `routhian_variation_weightedDivergence_eq` & `horizon_area_density_relative_entropy_uniqueness`:
     proves the exact `log`-free first-variation divergence identity `div_μ J₁ = (U₁ V₁) F'(0)` and
     deduces strict negativity `H_ent < 0` for distinct solutions and `F'(0) ≡ 0` under matching
     1D horizon area densities (`H_ent = 0`).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Theorem 1 — Gradient-Free Half-Plane Uniqueness (`(S8)`) and Infinitesimal Non-Bifurcation -/

/-- **Theorem 1A — Gradient-Free Half-Plane Petrov Type-D Uniqueness (`E ≠ 0 ∧ Re Q > 0 ⟹ Q ≡ 1`)**:
On `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`), let `normSqV` (`|v|²`) be continuous,
nonnegative, and zero on `∂([a₁, b₁] × [a₂, b₂])`, and `C²` on the open positivity locus
`V₊ = {p ∈ (a₁, b₁) × (a₂, b₂) | 0 < normSqV p}` where `0 < Q_r p`, `0 < W p`, and `(S8)` holds:
`|v|² Δ_μ(|v|²) - |∇(|v|²)|_μ² = |v|⁴ [(-2 Q_i ⟨∇|v|²/|v|², ∇τ⟩_μ + Q_r |∇τ|_μ²) / (2 (Q_r² + Q_i²)) + 10 e^{2a} Q_r W]`.
Then `normSqV p = 0` at every `p ∈ [a₁, b₁] × [a₂, b₂]`—requiring **zero gradient bound**. -/
theorem half_plane_gradient_free_typeD_uniqueness
    (μ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {normSqV Qr Qi a W tau : OrbitPlane → ℝ}
    (hCont : ContinuousOn normSqV (orbitRect a₁ b₁ a₂ b₂))
    (hNonneg : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 ≤ normSqV p)
    (hBnd : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → normSqV p = 0)
    (hC2 : ContDiffOn ℝ 2 normSqV {p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ | 0 < normSqV p})
    (hS8 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < normSqV p →
      0 < Qr p ∧ 0 < W p ∧
      normSqV p * conformalLaplacian μ normSqV p - conformalDot μ normSqV normSqV p =
        (normSqV p) ^ 2 *
          ((-2 * Qi p * (conformalDot μ normSqV tau p / normSqV p) +
              Qr p * conformalDot μ tau tau p) /
            (2 * ((Qr p) ^ 2 + (Qi p) ^ 2)) +
            10 * Real.exp (2 * a p) * Qr p * W p)) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, normSqV p = 0 := by
  let D := orbitRect a₁ b₁ a₂ b₂
  have hD_comp : IsCompact D := orbitRect_isCompact a₁ b₁ a₂ b₂
  have hD_ne : D.Nonempty := ⟨(a₁, a₂), ⟨⟨le_rfl, h₁.le⟩, ⟨le_rfl, h₂.le⟩⟩⟩
  rcases hD_comp.exists_isMaxOn hD_ne hCont with ⟨pₘ, hpₘD, hpₘMax⟩
  suffices hpm0 : normSqV pₘ ≤ 0 by
    intro p hp
    exact le_antisymm ((hpₘMax hp).trans hpm0) (hNonneg p hp)
  by_contra hpos
  push Not at hpos
  have hnot_bnd : ¬ (pₘ.1 = a₁ ∨ pₘ.1 = b₁ ∨ pₘ.2 = a₂ ∨ pₘ.2 = b₂) := by
    intro hb
    linarith [hBnd pₘ hpₘD hb]
  push Not at hnot_bnd
  have hpₘ_oo : pₘ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ :=
    ⟨⟨lt_of_le_of_ne hpₘD.1.1 (Ne.symm hnot_bnd.1), lt_of_le_of_ne hpₘD.1.2 hnot_bnd.2.1⟩,
     ⟨lt_of_le_of_ne hpₘD.2.1 (Ne.symm hnot_bnd.2.2.1), lt_of_le_of_ne hpₘD.2.2 hnot_bnd.2.2.2⟩⟩
  let Vpos : Set OrbitPlane := {p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ | 0 < normSqV p}
  have hO_oo : IsOpen (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := isOpen_Ioo.prod isOpen_Ioo
  have hVpos_open : IsOpen Vpos := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hqD : q ∈ D := ⟨Ioo_subset_Icc_self hq.1.1, Ioo_subset_Icc_self hq.1.2⟩
    have hca : ContinuousAt normSqV q :=
      (hCont.mono (fun r hr => ⟨Ioo_subset_Icc_self hr.1, Ioo_subset_Icc_self hr.2⟩) q hq.1).continuousAt
        (hO_oo.mem_nhds hq.1)
    filter_upwards [hO_oo.mem_nhds hq.1, hca.eventually (lt_mem_nhds hq.2)] with r hr1 hr2
    exact ⟨hr1, hr2⟩
  have hpₘV : pₘ ∈ Vpos := ⟨hpₘ_oo, hpos⟩
  have hVc2 : ContDiffAt ℝ 2 normSqV pₘ := hC2.contDiffAt (hVpos_open.mem_nhds hpₘV)
  let gx : ℝ → ℝ := fun t => normSqV (t, pₘ.2)
  let gy : ℝ → ℝ := fun t => normSqV (pₘ.1, t)
  have hgx_c2 : ContDiffAt ℝ 2 gx pₘ.1 :=
    hVc2.comp pₘ.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hgy_c2 : ContDiffAt ℝ 2 gy pₘ.2 :=
    hVc2.comp pₘ.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hgx_max : ∀ t ∈ Icc a₁ b₁, gx t ≤ gx pₘ.1 :=
    fun t ht => hpₘMax (a := (t, pₘ.2)) ⟨ht, hpₘD.2⟩
  have hgy_max : ∀ t ∈ Icc a₂ b₂, gy t ≤ gy pₘ.2 :=
    fun t ht => hpₘMax (a := (pₘ.1, t)) ⟨hpₘD.1, ht⟩
  have hx_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
    hpₘ_oo.1.1 hpₘ_oo.1.2 hgx_c2 hgx_max
  have hy_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
    hpₘ_oo.2.1 hpₘ_oo.2.2 hgy_c2 hgy_max
  have hgx_d1_ev : deriv gx =ᶠ[𝓝 pₘ.1] fun t => dxConformal normSqV (t, pₘ.2) := by
    have hopen_x : IsOpen {t : ℝ | (t, pₘ.2) ∈ Vpos} :=
      hVpos_open.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen_x.mem_nhds hpₘV] with t htV
    exact (hasDerivAt_slice_first
      ((hC2.contDiffAt (hVpos_open.mem_nhds htV)).differentiableAt (by decide))).deriv
  have hgy_d1_ev : deriv gy =ᶠ[𝓝 pₘ.2] fun t => dyConformal normSqV (pₘ.1, t) := by
    have hopen_y : IsOpen {t : ℝ | (pₘ.1, t) ∈ Vpos} :=
      hVpos_open.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen_y.mem_nhds hpₘV] with t htV
    exact (hasDerivAt_slice_second
      ((hC2.contDiffAt (hVpos_open.mem_nhds htV)).differentiableAt (by decide))).deriv
  have hdx_zero : dxConformal normSqV pₘ = 0 := by
    have h := hgx_d1_ev.self_of_nhds
    dsimp only at h
    rw [Prod.mk.eta] at h
    linarith [hx_test.1]
  have hdy_zero : dyConformal normSqV pₘ = 0 := by
    have h := hgy_d1_ev.self_of_nhds
    dsimp only at h
    rw [Prod.mk.eta] at h
    linarith [hy_test.1]
  have hdxx_le : dxConformal (dxConformal normSqV) pₘ ≤ 0 := by
    have hd2 := hgx_d1_ev.deriv_eq
    have hdx_diff : DifferentiableAt ℝ (dxConformal normSqV) (pₘ.1, pₘ.2) := by
      rw [Prod.mk.eta]
      exact ((contDiffOn_dxConformal (k := 1) hVpos_open hC2).contDiffAt
        (hVpos_open.mem_nhds hpₘV)).differentiableAt (by decide)
    have hsl := (hasDerivAt_slice_first hdx_diff).deriv
    rw [Prod.mk.eta] at hsl
    linarith [hx_test.2]
  have hdyy_le : dyConformal (dyConformal normSqV) pₘ ≤ 0 := by
    have hd2 := hgy_d1_ev.deriv_eq
    have hdy_diff : DifferentiableAt ℝ (dyConformal normSqV) (pₘ.1, pₘ.2) := by
      rw [Prod.mk.eta]
      exact ((contDiffOn_dyConformal (k := 1) hVpos_open hC2).contDiffAt
        (hVpos_open.mem_nhds hpₘV)).differentiableAt (by decide)
    have hsl := (hasDerivAt_slice_second hdy_diff).deriv
    rw [Prod.mk.eta] at hsl
    linarith [hy_test.2]
  have hLap_le : conformalLaplacian μ normSqV pₘ ≤ 0 := by
    unfold conformalLaplacian
    have h1 : μ⁻¹ ^ 2 * dxConformal (dxConformal normSqV) pₘ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdxx_le
    linarith
  have hdot_VV : conformalDot μ normSqV normSqV pₘ = 0 := by
    unfold conformalDot
    rw [hdx_zero, hdy_zero]
    ring
  have hdot_Vtau : conformalDot μ normSqV tau pₘ = 0 := by
    unfold conformalDot
    rw [hdx_zero, hdy_zero]
    ring
  have hdot_tautau_nn : 0 ≤ conformalDot μ tau tau pₘ := by
    unfold conformalDot
    have h1 : 0 ≤ μ⁻¹ ^ 2 * (dxConformal tau pₘ * dxConformal tau pₘ) :=
      mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have h2 : 0 ≤ dyConformal tau pₘ * dyConformal tau pₘ := mul_self_nonneg _
    linarith
  rcases hS8 pₘ hpₘ_oo hpos with ⟨hQrp, hWp, hpde⟩
  rw [hdot_VV, hdot_Vtau, sub_zero, zero_div, mul_zero, zero_add] at hpde
  have hLHS_le : normSqV pₘ * conformalLaplacian μ normSqV pₘ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos.le hLap_le
  have hQ2_pos : 0 < 2 * ((Qr pₘ) ^ 2 + (Qi pₘ) ^ 2) := by
    have : 0 < (Qr pₘ) ^ 2 := sq_pos_of_pos hQrp
    have : 0 ≤ (Qi pₘ) ^ 2 := sq_nonneg _
    linarith
  have htau_term_nn : 0 ≤ Qr pₘ * conformalDot μ tau tau pₘ / (2 * ((Qr pₘ) ^ 2 + (Qi pₘ) ^ 2)) :=
    div_nonneg (mul_nonneg hQrp.le hdot_tautau_nn) hQ2_pos.le
  have h10_pos : 0 < 10 * Real.exp (2 * a pₘ) * Qr pₘ * W pₘ := by
    have : 0 < Real.exp (2 * a pₘ) := Real.exp_pos _
    positivity
  have hRHS_pos :
      0 < (normSqV pₘ) ^ 2 *
        (Qr pₘ * conformalDot μ tau tau pₘ / (2 * ((Qr pₘ) ^ 2 + (Qi pₘ) ^ 2)) +
          10 * Real.exp (2 * a pₘ) * Qr pₘ * W pₘ) :=
    mul_pos (sq_pos_of_pos hpos) (by linarith)
  linarith

/-- **Theorem 1B — All-Spin Infinitesimal Non-Bifurcation (`Δ_μ δv = 5 e^{2a} W δv ⟹ δv ≡ 0`)**:
Every continuous Dirichlet perturbation `δv` on `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`)
vanishing on `∂([a₁, b₁] × [a₂, b₂])` that is `C²` on `(a₁, b₁) × (a₂, b₂)` and solves the
linearized Type-D Schrödinger equation `Δ_μ δv = 5 e^{2a} W δv` on `(a₁, b₁) × (a₂, b₂)`
with `0 < W` on `(a₁, b₁) × (a₂, b₂)` (allowing singular boundary blow-up of `W = W_L` on `∂D`)
vanishes identically across `[a₁, b₁] × [a₂, b₂]`. -/
theorem infinitesimal_non_bifurcation_dirichlet
    (μ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {δv a W : OrbitPlane → ℝ}
    (hCont : ContinuousOn δv (orbitRect a₁ b₁ a₂ b₂))
    (hδv : ContDiffOn ℝ 2 δv (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hW_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < W p)
    (hDir : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → δv p = 0)
    (hPDE : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ δv p = 5 * Real.exp (2 * a p) * W p * δv p) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, δv p = 0 := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let D_oo := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO_oo : IsOpen D_oo := isOpen_Ioo.prod isOpen_Ioo
  have hD_comp : IsCompact D := orbitRect_isCompact a₁ b₁ a₂ b₂
  have hD_ne : D.Nonempty := ⟨(a₁, a₂), ⟨⟨le_rfl, h₁.le⟩, ⟨le_rfl, h₂.le⟩⟩⟩
  have hmax_nonpos : ∀ f : OrbitPlane → ℝ,
      ContinuousOn f D → ContDiffOn ℝ 2 f D_oo →
      (∀ p ∈ D, (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → f p = 0) →
      (∀ p ∈ D_oo, conformalLaplacian μ f p = 5 * Real.exp (2 * a p) * W p * f p) →
      ∀ p ∈ D, f p ≤ 0 := by
    intro f hfC hf2 hfDir hfPDE
    rcases hD_comp.exists_isMaxOn hD_ne hfC with ⟨pₘ, hpₘD, hpₘMax⟩
    suffices hpm : f pₘ ≤ 0 from fun p hp => (hpₘMax hp).trans hpm
    by_contra hpos
    push Not at hpos
    have hnb : ¬ (pₘ.1 = a₁ ∨ pₘ.1 = b₁ ∨ pₘ.2 = a₂ ∨ pₘ.2 = b₂) := fun hb => by
      linarith [hfDir pₘ hpₘD hb]
    push Not at hnb
    have hpₘ_oo : pₘ ∈ D_oo :=
      ⟨⟨lt_of_le_of_ne hpₘD.1.1 (Ne.symm hnb.1), lt_of_le_of_ne hpₘD.1.2 hnb.2.1⟩,
       ⟨lt_of_le_of_ne hpₘD.2.1 (Ne.symm hnb.2.2.1), lt_of_le_of_ne hpₘD.2.2 hnb.2.2.2⟩⟩
    have hfc2 : ContDiffAt ℝ 2 f pₘ := hf2.contDiffAt (hO_oo.mem_nhds hpₘ_oo)
    let gx : ℝ → ℝ := fun t => f (t, pₘ.2)
    let gy : ℝ → ℝ := fun t => f (pₘ.1, t)
    have hgx_c2 : ContDiffAt ℝ 2 gx pₘ.1 :=
      hfc2.comp pₘ.1 (contDiff_id.prodMk contDiff_const).contDiffAt
    have hgy_c2 : ContDiffAt ℝ 2 gy pₘ.2 :=
      hfc2.comp pₘ.2 (contDiff_const.prodMk contDiff_id).contDiffAt
    have hx_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
      hpₘ_oo.1.1 hpₘ_oo.1.2 hgx_c2 (fun t ht => hpₘMax (a := (t, pₘ.2)) ⟨ht, hpₘD.2⟩)
    have hy_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
      hpₘ_oo.2.1 hpₘ_oo.2.2 hgy_c2 (fun t ht => hpₘMax (a := (pₘ.1, t)) ⟨hpₘD.1, ht⟩)
    have hgx_d1_ev : deriv gx =ᶠ[𝓝 pₘ.1] fun t => dxConformal f (t, pₘ.2) := by
      have hopen_x : IsOpen {t : ℝ | (t, pₘ.2) ∈ D_oo} :=
        hO_oo.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hopen_x.mem_nhds hpₘ_oo] with t htU
      exact (hasDerivAt_slice_first
        ((hf2.contDiffAt (hO_oo.mem_nhds htU)).differentiableAt (by decide))).deriv
    have hgy_d1_ev : deriv gy =ᶠ[𝓝 pₘ.2] fun t => dyConformal f (pₘ.1, t) := by
      have hopen_y : IsOpen {t : ℝ | (pₘ.1, t) ∈ D_oo} :=
        hO_oo.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen_y.mem_nhds hpₘ_oo] with t htU
      exact (hasDerivAt_slice_second
        ((hf2.contDiffAt (hO_oo.mem_nhds htU)).differentiableAt (by decide))).deriv
    have hdxx_le : dxConformal (dxConformal f) pₘ ≤ 0 := by
      have hd2 := hgx_d1_ev.deriv_eq
      have hdx_diff : DifferentiableAt ℝ (dxConformal f) (pₘ.1, pₘ.2) := by
        rw [Prod.mk.eta]
        exact ((contDiffOn_dxConformal (k := 1) hO_oo hf2).contDiffAt
          (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
      have hsl := (hasDerivAt_slice_first hdx_diff).deriv
      rw [Prod.mk.eta] at hsl
      linarith [hx_test.2]
    have hdyy_le : dyConformal (dyConformal f) pₘ ≤ 0 := by
      have hd2 := hgy_d1_ev.deriv_eq
      have hdy_diff : DifferentiableAt ℝ (dyConformal f) (pₘ.1, pₘ.2) := by
        rw [Prod.mk.eta]
        exact ((contDiffOn_dyConformal (k := 1) hO_oo hf2).contDiffAt
          (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
      have hsl := (hasDerivAt_slice_second hdy_diff).deriv
      rw [Prod.mk.eta] at hsl
      linarith [hy_test.2]
    have hLap_le : conformalLaplacian μ f pₘ ≤ 0 := by
      unfold conformalLaplacian
      have h1 : μ⁻¹ ^ 2 * dxConformal (dxConformal f) pₘ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdxx_le
      linarith
    have hRHS_pos : 0 < 5 * Real.exp (2 * a pₘ) * W pₘ * f pₘ := by
      have : 0 < Real.exp (2 * a pₘ) := Real.exp_pos _
      have := hW_pos pₘ hpₘ_oo
      positivity
    linarith [hfPDE pₘ hpₘ_oo]
  have hle := hmax_nonpos δv hCont hδv hDir hPDE
  have hneg_lap : ∀ p ∈ D_oo,
      conformalLaplacian μ (fun q => -δv q) p = 5 * Real.exp (2 * a p) * W p * (-δv p) := by
    intro p hp
    have hdir_neg (v : OrbitPlane) (g : OrbitPlane → ℝ) :
        directional v (fun q => -g q) = fun q => -directional v g q := by
      funext q; unfold directional; rw [fderiv_fun_neg]; rfl
    have hlap : conformalLaplacian μ (fun q => -δv q) p = -conformalLaplacian μ δv p := by
      unfold conformalLaplacian dxConformal dyConformal
      rw [hdir_neg, hdir_neg, hdir_neg, hdir_neg]; ring
    rw [hlap, hPDE p hp]; ring
  have hge := hmax_nonpos (fun q => -δv q) hCont.neg hδv.neg
    (fun p hp hb => by simp [hDir p hp hb]) hneg_lap
  intro p hp
  linarith [hle p hp, hge p hp]

/-! ### 2. Theorem 2 — Complex Weyl Gauss–Bonnet Mean Value and Petrov Half-Space Uniqueness -/

/-- **Theorem 2A — Global `N = 2` Weyl Gauss–Bonnet Mean-Value Law**:
For any `C²` conformal factor `a` on `[a₁, b₁] × [a₂, b₂]` with matched (or `ℤ₂ × ℤ₂` Neumann)
normal boundary derivatives satisfying `e^{2a} Re E = (Λ / 3) e^{2a} + Δ_μ a`,
`∫_D e^{2a} Re E = (Λ / 3) ∫_D e^{2a}`. -/
theorem weyl_re_gauss_bonnet_mean_value
    (μ Λ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {a ReE : OrbitPlane → ℝ}
    (ha : ContDiffOn ℝ 2 a U)
    (_hReE : ContinuousOn ReE (orbitRect a₁ b₁ a₂ b₂))
    (hEqA : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      Real.exp (2 * a p) * ReE p =
        (Λ / 3) * Real.exp (2 * a p) + conformalLaplacian μ a p)
    (hNx : ∀ y ∈ Icc a₂ b₂, dxConformal a (b₁, y) = dxConformal a (a₁, y))
    (hNy : ∀ x ∈ Icc a₁ b₁, dyConformal a (x, b₂) = dyConformal a (x, a₂)) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, Real.exp (2 * a p) * ReE p) =
      (Λ / 3) * (∫ p in orbitRect a₁ b₁ a₂ b₂, Real.exp (2 * a p)) := by
  let D := orbitRect a₁ b₁ a₂ b₂
  have ha_cont : ContinuousOn a D := ha.continuousOn.mono hSub
  have hexp_cont : ContinuousOn (fun p => (Λ / 3) * Real.exp (2 * a p)) D :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ha_cont))
  have hLap_cont : ContinuousOn (conformalLaplacian μ a) D := by
    unfold conformalLaplacian
    have hcx := (contDiffOn_dxConformal (k := 0) hO
      (contDiffOn_dxConformal (k := 1) hO ha)).continuousOn.mono hSub
    have hcy := (contDiffOn_dyConformal (k := 0) hO
      (contDiffOn_dyConformal (k := 1) hO ha)).continuousOn.mono hSub
    exact (continuousOn_const.mul hcx).add hcy
  have hi₁ : IntegrableOn (fun p => (Λ / 3) * Real.exp (2 * a p)) D volume :=
    hexp_cont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  have hi₂ : IntegrableOn (conformalLaplacian μ a) D volume :=
    hLap_cont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  rw [setIntegral_congr_fun (orbitRect_measurableSet a₁ b₁ a₂ b₂) hEqA,
      integral_add hi₁ hi₂,
      rect_conformalLaplacian_integral_eq_zero μ h₁ h₂ hO hSub ha hNx hNy,
      add_zero, integral_const_mul]

/-- **Theorem 2B — Petrov Mean-Value Theorem and Half-Space Uniqueness (`Re Q ≤ 1 ⟹ Re Q ≡ 1`)**:
When `E ≠ 0` on `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`) so `logAbsE = ln|E|` is `C²` with
homogeneous Neumann boundary conditions and the interior Gauss–Bonnet balance holds on
`(a₁, b₁) × (a₂, b₂)` (allowing singular boundary blow-up of `WL = Λ + (3/4)|∇ ln ρ|_{h₂}²` on `∂D`),
`∫_{(a₁, b₁) × (a₂, b₂)} (Q_r - 1) e^{2a} W_L = 0`; consequently,
`Q_r ≤ 1` and `0 < W_L` on `(a₁, b₁) × (a₂, b₂)` force `Q_r ≡ 1` across `[a₁, b₁] × [a₂, b₂]`. -/
theorem petrov_qr_mean_value_and_halfspace_uniqueness
    (μ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {a logAbsE K Qr WL : OrbitPlane → ℝ}
    (ha : ContDiffOn ℝ 2 a U) (hlogE : ContDiffOn ℝ 2 logAbsE U)
    (hQr_cont : ContinuousOn Qr (orbitRect a₁ b₁ a₂ b₂))
    (hWL_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < WL p)
    (hGauss : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalLaplacian μ a p = -Real.exp (2 * a p) * K p)
    (hBianchiGB : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      K p * Real.exp (2 * a p) - (1 / 3) * conformalLaplacian μ logAbsE p =
        (Qr p - 1) * Real.exp (2 * a p) * WL p)
    (hNxA : ∀ y ∈ Icc a₂ b₂, dxConformal a (a₁, y) = 0 ∧ dxConformal a (b₁, y) = 0)
    (hNyA : ∀ x ∈ Icc a₁ b₁, dyConformal a (x, a₂) = 0 ∧ dyConformal a (x, b₂) = 0)
    (hNxE : ∀ y ∈ Icc a₂ b₂, dxConformal logAbsE (a₁, y) = 0 ∧ dxConformal logAbsE (b₁, y) = 0)
    (hNyE : ∀ x ∈ Icc a₁ b₁, dyConformal logAbsE (x, a₂) = 0 ∧ dyConformal logAbsE (x, b₂) = 0) :
    ((∫ p in Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, (Qr p - 1) * Real.exp (2 * a p) * WL p) = 0) ∧
    ((∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, Qr p ≤ 1) →
      ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, Qr p = 1) := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let D_oo := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  let Υ : OrbitPlane → ℝ := fun p => a p + (1 / 3) * logAbsE p
  have hΥ2 : ContDiffOn ℝ 2 Υ U := ha.add (contDiffOn_const.mul hlogE)
  have hdx_lin : ∀ p ∈ U, dxConformal Υ p = dxConformal a p + (1 / 3) * dxConformal logAbsE p := by
    intro p hp
    have had : DifferentiableAt ℝ a p := (ha.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    have hed : DifferentiableAt ℝ logAbsE p :=
      (hlogE.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    unfold dxConformal Υ
    rw [directional_add_real (directions 0) had ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hed),
      directional_mul_real (directions 0) (differentiableAt_const (1 / 3 : ℝ)) hed,
      directional_const]
    ring
  have hdy_lin : ∀ p ∈ U, dyConformal Υ p = dyConformal a p + (1 / 3) * dyConformal logAbsE p := by
    intro p hp
    have had : DifferentiableAt ℝ a p := (ha.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    have hed : DifferentiableAt ℝ logAbsE p :=
      (hlogE.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    unfold dyConformal Υ
    rw [directional_add_real (directions 1) had ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hed),
      directional_mul_real (directions 1) (differentiableAt_const (1 / 3 : ℝ)) hed,
      directional_const]
    ring
  have hLapΥ_cont : ContinuousOn (conformalLaplacian μ Υ) D := by
    unfold conformalLaplacian
    have hcx := (contDiffOn_dxConformal (k := 0) hO
      (contDiffOn_dxConformal (k := 1) hO hΥ2)).continuousOn.mono hSub
    have hcy := (contDiffOn_dyConformal (k := 0) hO
      (contDiffOn_dyConformal (k := 1) hO hΥ2)).continuousOn.mono hSub
    exact (continuousOn_const.mul hcx).add hcy
  have hLapΥ_eq_oo : EqOn (conformalLaplacian μ Υ)
      (fun p => (1 - Qr p) * Real.exp (2 * a p) * WL p) D_oo := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpU : p ∈ U := hSub hpD
    have hdx_ev : dxConformal Υ =ᶠ[𝓝 p] fun q => dxConformal a q + (1 / 3) * dxConformal logAbsE q := by
      filter_upwards [hO.mem_nhds hpU] with q hq using hdx_lin q hq
    have hdy_ev : dyConformal Υ =ᶠ[𝓝 p] fun q => dyConformal a q + (1 / 3) * dyConformal logAbsE q := by
      filter_upwards [hO.mem_nhds hpU] with q hq using hdy_lin q hq
    have hdxa : DifferentiableAt ℝ (dxConformal a) p :=
      ((contDiffOn_dxConformal (k := 1) hO ha).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdxe : DifferentiableAt ℝ (dxConformal logAbsE) p :=
      ((contDiffOn_dxConformal (k := 1) hO hlogE).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdya : DifferentiableAt ℝ (dyConformal a) p :=
      ((contDiffOn_dyConformal (k := 1) hO ha).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdye : DifferentiableAt ℝ (dyConformal logAbsE) p :=
      ((contDiffOn_dyConformal (k := 1) hO hlogE).contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    unfold conformalLaplacian
    change μ⁻¹ ^ 2 * directional (directions 0) (dxConformal Υ) p +
      directional (directions 1) (dyConformal Υ) p = _
    rw [directional_congr (directions 0) hdx_ev,
      directional_congr (directions 1) hdy_ev,
      directional_add_real (directions 0) hdxa ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hdxe),
      directional_mul_real (directions 0) (differentiableAt_const (1 / 3 : ℝ)) hdxe,
      directional_const,
      directional_add_real (directions 1) hdya ((differentiableAt_const (1 / 3 : ℝ)).fun_mul hdye),
      directional_mul_real (directions 1) (differentiableAt_const (1 / 3 : ℝ)) hdye,
      directional_const]
    have htor := torus_conformal_upsilon_laplacian
      (conformalLaplacian μ a p) (conformalLaplacian μ logAbsE p)
      (Real.exp (2 * a p)) (K p) (Qr p) (WL p)
      (hGauss p hp) (hBianchiGB p hp)
    unfold conformalLaplacian at htor
    unfold dxConformal dyConformal at htor ⊢
    linarith
  have hInt1m := rect_conformalLaplacian_integral_eq_zero μ h₁.le h₂.le hO hSub hΥ2
    (fun y hy => by
      have ha₁ : (a₁, y) ∈ U := hSub ⟨⟨le_rfl, h₁.le⟩, hy⟩
      have hb₁ : (b₁, y) ∈ U := hSub ⟨⟨h₁.le, le_rfl⟩, hy⟩
      rw [hdx_lin (a₁, y) ha₁, hdx_lin (b₁, y) hb₁,
        (hNxA y hy).1, (hNxA y hy).2, (hNxE y hy).1, (hNxE y hy).2])
    (fun x hx => by
      have ha₂ : (x, a₂) ∈ U := hSub ⟨hx, ⟨le_rfl, h₂.le⟩⟩
      have hb₂ : (x, b₂) ∈ U := hSub ⟨hx, ⟨h₂.le, le_rfl⟩⟩
      rw [hdy_lin (x, a₂) ha₂, hdy_lin (x, b₂) hb₂,
        (hNyA x hx).1, (hNyA x hx).2, (hNyE x hx).1, (hNyE x hx).2])
  have hIntQm1 : (∫ p in D_oo, (Qr p - 1) * Real.exp (2 * a p) * WL p) = 0 := by
    have hcongr_neg : EqOn (fun p => (Qr p - 1) * Real.exp (2 * a p) * WL p)
        (fun p => -conformalLaplacian μ Υ p) D_oo := fun p hp => by
      dsimp only
      linarith [hLapΥ_eq_oo hp]
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr_neg,
      integral_neg, setIntegral_Ioo_prod_eq_orbitRect, hInt1m, neg_zero]
  refine ⟨hIntQm1, fun hQr_le => ?_⟩
  have hLapΥ_nn : ∀ q ∈ D, 0 ≤ conformalLaplacian μ Υ q :=
    continuousOn_orbitRect_nonneg_of_Ioo_nonneg h₁ h₂ hLapΥ_cont fun q hq => by
      have heq : conformalLaplacian μ Υ q = (1 - Qr q) * Real.exp (2 * a q) * WL q :=
        hLapΥ_eq_oo hq
      rw [heq]
      have h1 : 0 ≤ 1 - Qr q := sub_nonneg.mpr (hQr_le q hq)
      have h2 : 0 < Real.exp (2 * a q) := Real.exp_pos _
      have h3 : 0 < WL q := hWL_pos q hq
      positivity
  have hLapΥ_zero := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
    h₁ h₂ hLapΥ_cont hLapΥ_nn hInt1m
  have hQr_oo : ∀ p ∈ D_oo, Qr p = 1 := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have heq : conformalLaplacian μ Υ p = (1 - Qr p) * Real.exp (2 * a p) * WL p :=
      hLapΥ_eq_oo hp
    have hz : (1 - Qr p) * Real.exp (2 * a p) * WL p = 0 := by
      rw [← heq]
      exact hLapΥ_zero p hpD
    have hWL_ne : WL p ≠ 0 := (hWL_pos p hp).ne'
    have hexp_ne : Real.exp (2 * a p) ≠ 0 := (Real.exp_pos _).ne'
    have h1m : 1 - Qr p = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hWL_ne)).resolve_right hexp_ne)
    linarith
  exact continuousOn_orbitRect_eq_of_Ioo_eq h₁ h₂ hQr_cont continuousOn_const hQr_oo

/-! ### 3. Theorem 3 — Phase-Rotated `(S7)` Integral Criterion -/

/-- **Theorem 3 — Phase-Rotated `(S7)` Integral Criterion**:
On `[a₁, b₁] × [a₂, b₂]` (`0 < μ`, `a₁ < b₁`, `a₂ < b₂`), let `(c, Xp, v)` satisfy the
`(S7)` antiholomorphic product identity
`Re(∂̄_μ(c X₊ conj v)) = w₁ ‖v‖² Re(e^{iϑ} R₊) + w₂ ‖X₊‖² Re(e^{iϑ} conj R₋)`
with Dirichlet boundary vanishing `v|_{∂D} = 0`, `0 < w₁`, `0 ≤ w₂`,
`Re(e^{iϑ} R₊) < 0`, and `Re(e^{iϑ} conj R₋) ≤ 0`. Then `v ≡ 0` across `[a₁, b₁] × [a₂, b₂]`
(valid even where `Re Q ≤ 0` or `Q = 0`). -/
theorem phase_rotated_s7_integral_uniqueness
    {μ a₁ b₁ a₂ b₂ : ℝ} (_hμ : 0 < μ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {c Xp v Rp Rm : OrbitPlane → ℂ} {ϑ w₁ w₂ : OrbitPlane → ℝ}
    (hFre : ContDiffOn ℝ 1 (fun p => (c p * Xp p * starRingEnd ℂ (v p)).re) U)
    (hFim : ContDiffOn ℝ 1 (fun p => (c p * Xp p * starRingEnd ℂ (v p)).im) U)
    (hv_cont : ContinuousOn v (orbitRect a₁ b₁ a₂ b₂))
    (hXp_cont : ContinuousOn Xp (orbitRect a₁ b₁ a₂ b₂))
    (hRp_cont : ContinuousOn Rp (orbitRect a₁ b₁ a₂ b₂))
    (hRm_cont : ContinuousOn Rm (orbitRect a₁ b₁ a₂ b₂))
    (hϑ_cont : ContinuousOn ϑ (orbitRect a₁ b₁ a₂ b₂))
    (hw₁_cont : ContinuousOn w₁ (orbitRect a₁ b₁ a₂ b₂))
    (hw₂_cont : ContinuousOn w₂ (orbitRect a₁ b₁ a₂ b₂))
    (hv_bnd : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → v p = 0)
    (hDbar : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (dbarConformal μ (fun q => c q * Xp q * starRingEnd ℂ (v q)) p).re =
        w₁ p * Complex.normSq (v p) *
            (Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re +
          w₂ p * Complex.normSq (Xp p) *
            (Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re)
    (hw_pos : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 < w₁ p ∧ 0 ≤ w₂ p)
    (hPhase : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re < 0 ∧
      (Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re ≤ 0) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, v p = 0 := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let F : OrbitPlane → ℂ := fun p => c p * Xp p * starRingEnd ℂ (v p)
  let wD : Fin 2 → OrbitPlane → ℝ
    | 0 => fun _ => -(1 / 2 : ℝ) * μ⁻¹
    | 1 => fun _ => (1 / 2 : ℝ)
  let GD : Fin 2 → OrbitPlane → ℝ
    | 0 => fun p => (F p).re
    | 1 => fun p => (F p).im
  have hwF₀ : ContDiffOn ℝ 1 (fun p => wD 0 p * GD 0 p) U := contDiffOn_const.mul hFre
  have hwF₁ : ContDiffOn ℝ 1 (fun p => wD 1 p * GD 1 p) U := contDiffOn_const.mul hFim
  have hInt0 := rect_weightedDivergence_integral_eq_zero h₁.le h₂.le hO hSub hwF₀ hwF₁
    (fun y hy => by
      have ha₁ : v (a₁, y) = 0 := hv_bnd (a₁, y) ⟨⟨le_rfl, h₁.le⟩, hy⟩ (Or.inl rfl)
      have hb₁ : v (b₁, y) = 0 := hv_bnd (b₁, y) ⟨⟨h₁.le, le_rfl⟩, hy⟩ (Or.inr (Or.inl rfl))
      dsimp only [wD, GD, F]
      rw [ha₁, hb₁, map_zero, mul_zero, mul_zero])
    (fun x hx => by
      have ha₂ : v (x, a₂) = 0 := hv_bnd (x, a₂) ⟨hx, ⟨le_rfl, h₂.le⟩⟩ (Or.inr (Or.inr (Or.inl rfl)))
      have hb₂ : v (x, b₂) = 0 := hv_bnd (x, b₂) ⟨hx, ⟨h₂.le, le_rfl⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))
      dsimp only [wD, GD, F]
      rw [ha₂, hb₂, map_zero, mul_zero, mul_zero])
  let H : OrbitPlane → ℝ := fun p =>
    w₁ p * Complex.normSq (v p) *
        (-(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re) +
      w₂ p * Complex.normSq (Xp p) *
        (-(Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re)
  have hdiv_eq : EqOn (weightedDivergence directions wD GD) H D := by
    intro p hp
    have hpU : p ∈ U := hSub hp
    have hdre : DifferentiableAt ℝ (fun q => (F q).re) p :=
      (hFre.contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdim : DifferentiableAt ℝ (fun q => (F q).im) p :=
      (hFim.contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    unfold weightedDivergence wD GD
    rw [Fin.sum_univ_two]
    simp only [smul_eq_mul]
    change directional (directions 0) (fun q => -(1 / 2 : ℝ) * μ⁻¹ * (F q).re) p +
        directional (directions 1) (fun q => (1 / 2 : ℝ) * (F q).im) p = H p
    rw [directional_mul_real (directions 0) (differentiableAt_const _) hdre,
        directional_const, zero_mul, zero_add,
        directional_mul_real (directions 1) (differentiableAt_const _) hdim,
        directional_const, zero_mul, zero_add]
    have hdbar_re : (dbarConformal μ F p).re =
        (1 / 2) * (μ⁻¹ * dxConformal (fun q => (F q).re) p -
          dyConformal (fun q => (F q).im) p) := by
      unfold dbarConformal
      simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    have hEq := hDbar p hp
    change (dbarConformal μ F p).re = _ at hEq
    rw [hdbar_re] at hEq
    unfold dxConformal dyConformal at hEq
    dsimp only [H]
    linarith
  rw [setIntegral_congr_fun (orbitRect_measurableSet a₁ b₁ a₂ b₂) hdiv_eq] at hInt0
  have hexp_cont : ContinuousOn (fun p => Complex.exp (Complex.I * (ϑ p : ℂ))) D :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hϑ_cont))
  have hH_cont : ContinuousOn H D := by
    have hv_ns : ContinuousOn (fun p => Complex.normSq (v p)) D :=
      Complex.continuous_normSq.comp_continuousOn hv_cont
    have hXp_ns : ContinuousOn (fun p => Complex.normSq (Xp p)) D :=
      Complex.continuous_normSq.comp_continuousOn hXp_cont
    have hp1 : ContinuousOn (fun p => -(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re) D :=
      (Complex.continuous_re.comp_continuousOn (hexp_cont.mul hRp_cont)).neg
    have hp2 : ContinuousOn
        (fun p => -(Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re) D :=
      (Complex.continuous_re.comp_continuousOn
        (hexp_cont.mul (Complex.continuous_conj.comp_continuousOn hRm_cont))).neg
    exact ((hw₁_cont.mul hv_ns).mul hp1).add ((hw₂_cont.mul hXp_ns).mul hp2)
  have hH_nn : ∀ p ∈ D, 0 ≤ H p := by
    intro p hp
    dsimp only [H]
    have hw1 := (hw_pos p hp).1
    have hw2 := (hw_pos p hp).2
    have hph1 : 0 < -(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re :=
      neg_pos.mpr (hPhase p hp).1
    have hph2 : 0 ≤ -(Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re :=
      neg_nonneg.mpr (hPhase p hp).2
    have hns1 : 0 ≤ Complex.normSq (v p) := Complex.normSq_nonneg _
    have hns2 : 0 ≤ Complex.normSq (Xp p) := Complex.normSq_nonneg _
    positivity
  have hH_zero := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁ h₂ hH_cont hH_nn hInt0
  intro p hp
  have hz := hH_zero p hp
  dsimp only [H] at hz
  have hw1 := (hw_pos p hp).1
  have hw2 := (hw_pos p hp).2
  have hph1 : 0 < -(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re :=
    neg_pos.mpr (hPhase p hp).1
  have hph2 : 0 ≤ -(Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re :=
    neg_nonneg.mpr (hPhase p hp).2
  have hns1 : 0 ≤ Complex.normSq (v p) := Complex.normSq_nonneg _
  have hns2 : 0 ≤ Complex.normSq (Xp p) := Complex.normSq_nonneg _
  have hterm2_nn : 0 ≤ w₂ p * Complex.normSq (Xp p) *
      (-(Complex.exp (Complex.I * (ϑ p : ℂ)) * starRingEnd ℂ (Rm p)).re) := by positivity
  have hterm1_nn : 0 ≤ w₁ p * Complex.normSq (v p) *
      (-(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re) := by positivity
  have hterm1_zero : (w₁ p * -(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re) *
      Complex.normSq (v p) = 0 := by linarith
  have hc_pos : 0 < w₁ p * -(Complex.exp (Complex.I * (ϑ p : ℂ)) * Rp p).re :=
    mul_pos hw1 hph1
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm1_zero).resolve_left hc_pos.ne')

/-! ### 4. Theorem 4 — Hyperbolic Routhian Geodesic Convexity and 1D Horizon Area-Density Uniqueness -/

/-- **Theorem 4A — Strict Geodesic Convexity of the Hyperbolic Routhian Potential**:
Along any 1-parameter `ℝ_k × ℍ²` geodesic interpolation `(k(s), u(s), Y(s))` solving
`k''(s) = 0` and `u''(s) = -e^{-2 u(s)} (Y'(s))²` (`0 < Λ`), the cosmological Routhian
potential `2 Λ e^{2 k(s) - u(s)}` has second derivative
`2 Λ e^{2 k(s) - u(s)} ((2 k'(s) - u'(s))² + e^{-2 u(s)} (Y'(s))²) ≥ 0`,
which vanishes if and only if `2 k'(s) = u'(s) ∧ Y'(s) = 0`. -/
theorem routhian_geodesic_second_deriv
    {Λ s : ℝ} (hΛ : 0 < Λ) {k u Y : ℝ → ℝ}
    (hk : HasDerivAt k (deriv k s) s)
    (hk2 : HasDerivAt (deriv k) 0 s)
    (hu : HasDerivAt u (deriv u s) s)
    (hu2 : HasDerivAt (deriv u) (-Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) s) :
    HasDerivAt (fun t => 2 * Λ * Real.exp (2 * k t - u t))
      (2 * Λ * (2 * deriv k s - deriv u s) * Real.exp (2 * k s - u s)) s ∧
    HasDerivAt (fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))
      (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s ∧
    0 ≤ 2 * Λ * Real.exp (2 * k s - u s) *
      ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) ∧
    (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) = 0 ↔
      2 * deriv k s = deriv u s ∧ deriv Y s = 0) := by
  have hexp : HasDerivAt (fun t => Real.exp (2 * k t - u t))
      (Real.exp (2 * k s - u s) * (2 * deriv k s - deriv u s)) s :=
    ((hk.const_mul 2).sub hu).exp
  have hd1 : HasDerivAt (fun t => 2 * Λ * Real.exp (2 * k t - u t))
      (2 * Λ * (2 * deriv k s - deriv u s) * Real.exp (2 * k s - u s)) s := by
    convert hexp.const_mul (2 * Λ) using 1
    ring
  have hlin2 : HasDerivAt (fun t => 2 * deriv k t - deriv u t)
      (2 * (0 : ℝ) - (-Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s :=
    (hk2.const_mul 2).sub hu2
  have hd2_raw := (hlin2.mul hexp).const_mul (2 * Λ)
  have hd2 : HasDerivAt
      (fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))
      (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s := by
    have hfun : (fun t => 2 * Λ * ((2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))) =
        fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t) := by
      funext t; ring
    rw [← hfun]
    convert hd2_raw using 1
    ring
  have hc1 : 0 < 2 * Λ * Real.exp (2 * k s - u s) := by
    have : 0 < Real.exp (2 * k s - u s) := Real.exp_pos _
    positivity
  have hc2 : 0 < Real.exp (-(2 * u s)) := Real.exp_pos _
  have hnn : 0 ≤ 2 * Λ * Real.exp (2 * k s - u s) *
      ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) := by
    have : 0 ≤ (2 * deriv k s - deriv u s) ^ 2 := sq_nonneg _
    have : 0 ≤ Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    positivity
  refine ⟨hd1, hd2, hnn, ?_⟩
  constructor
  · intro hz
    have hsum0 : (2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left hc1.ne'
    have hs1 := sq_nonneg (2 * deriv k s - deriv u s)
    have hs2 : 0 ≤ Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    have h1 : (2 * deriv k s - deriv u s) ^ 2 = 0 := by linarith
    have h2 : Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1),
           sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hc2.ne')⟩
  · rintro ⟨hku, hY0⟩
    rw [hku, sub_self, hY0]
    ring

/-- **Theorem 4B — Universal Pointwise Routhian First-Variation Divergence Identity**:
`div_μ J₁ = (U₁ V₁) F'(0) - 2 δk (U₁ eq_V + V₁ eq_U) + 2 U₁ u̇₀ eq_V + Ẏ₀ eq_Y`. -/
theorem routhian_variation_weightedDivergence_eq
    (μ Λ : ℝ) {U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU₁ : ContDiffAt ℝ 2 U₁ p) (hV₁ : ContDiffAt ℝ 2 V₁ p)
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hdk : ContDiffAt ℝ 2 dk p)
    (hdu₀ : DifferentiableAt ℝ du₀ p) (hdY₀ : DifferentiableAt ℝ dY₀ p)
    (hU₁_ne : U₁ p ≠ 0) (hV₁_ne : V₁ p ≠ 0) :
    weightedDivergence directions (conformalWeights μ)
        (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) p =
      (U₁ p * V₁ p) * routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p -
        2 * dk p * (U₁ p * conformalEqV μ Λ U₁ V₁ a₁f Y₁ p +
          V₁ p * conformalEqU μ Λ U₁ V₁ a₁f Y₁ p) +
        2 * U₁ p * du₀ p * conformalEqV μ Λ U₁ V₁ a₁f Y₁ p +
        dY₀ p * conformalEqY μ U₁ V₁ Y₁ p := by
  have hUV : ContDiffAt ℝ 2 (fun q => U₁ q * V₁ q) p := hU₁.mul hV₁
  have hU₁d : DifferentiableAt ℝ U₁ p := hU₁.differentiableAt (by decide)
  have hV₁d : DifferentiableAt ℝ V₁ p := hV₁.differentiableAt (by decide)
  have hUVd : DifferentiableAt ℝ (fun q => U₁ q * V₁ q) p := hU₁d.fun_mul hV₁d
  have hdkd : DifferentiableAt ℝ dk p := hdk.differentiableAt (by decide)
  have hdir_diff (v : OrbitPlane) {g : OrbitPlane → ℝ} (hg : ContDiffAt ℝ 2 g p) :
      DifferentiableAt ℝ (directional v g) p :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p
      (hg.fderiv_right (m := 1) (by norm_num))).differentiableAt (by decide)
  have hd_dkx : DifferentiableAt ℝ (dxConformal dk) p := hdir_diff (directions 0) hdk
  have hd_dky : DifferentiableAt ℝ (dyConformal dk) p := hdir_diff (directions 1) hdk
  have hd_UVx : DifferentiableAt ℝ (dxConformal (fun q => U₁ q * V₁ q)) p := hdir_diff (directions 0) hUV
  have hd_UVy : DifferentiableAt ℝ (dyConformal (fun q => U₁ q * V₁ q)) p := hdir_diff (directions 1) hUV
  have hd_Vx : DifferentiableAt ℝ (dxConformal V₁) p := hdir_diff (directions 0) hV₁
  have hd_Vy : DifferentiableAt ℝ (dyConformal V₁) p := hdir_diff (directions 1) hV₁
  have hd_Yx : DifferentiableAt ℝ (dxConformal Y₁) p := hdir_diff (directions 0) hY₁
  have hd_Yy : DifferentiableAt ℝ (dyConformal Y₁) p := hdir_diff (directions 1) hY₁
  have hV3_ne : (V₁ p) ^ 3 ≠ 0 := pow_ne_zero 3 hV₁_ne
  have hwY_d : DifferentiableAt ℝ (fun q => U₁ q / (V₁ q) ^ 3) p := by
    have hV3d : DifferentiableAt ℝ (fun q => (V₁ q) ^ 3) p := by
      have h : (fun q => (V₁ q) ^ 3) = fun q => (V₁ q * V₁ q) * V₁ q := funext fun _ => by ring
      rw [h]; exact (hV₁d.fun_mul hV₁d).fun_mul hV₁d
    have hinv : DifferentiableAt ℝ (fun q => ((V₁ q) ^ 3)⁻¹) p :=
      ((hasDerivAt_inv hV3_ne).comp_hasFDerivAt p hV3d.hasFDerivAt).differentiableAt
    have hdiv : (fun q => U₁ q / (V₁ q) ^ 3) = fun q => U₁ q * ((V₁ q) ^ 3)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [hdiv]
    exact hU₁d.fun_mul hinv
  have hArea := conformal_areaEigen_of_eqV_eqU (a := a₁f) (Y := Y₁) μ Λ hU₁ hV₁ hU₁_ne hV₁_ne
  have hf₀_eq : (fun q => conformalWeights μ 0 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 q) =
      fun q => μ⁻¹ ^ 2 * ((((2 * (U₁ q * V₁ q)) * dxConformal dk q -
        (2 * dk q) * dxConformal (fun r => U₁ r * V₁ r) q) +
        ((2 * U₁ q) * du₀ q) * dxConformal V₁ q) +
        dY₀ q * ((U₁ q / (V₁ q) ^ 3) * dxConformal Y₁ q)) := by
    funext q; unfold conformalWeights routhianVariationFlux; ring
  have hf₁_eq : (fun q => conformalWeights μ 1 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 q) =
      fun q => ((((2 * (U₁ q * V₁ q)) * dyConformal dk q -
        (2 * dk q) * dyConformal (fun r => U₁ r * V₁ r) q) +
        ((2 * U₁ q) * du₀ q) * dyConformal V₁ q) +
        dY₀ q * ((U₁ q / (V₁ q) ^ 3) * dyConformal Y₁ q)) := by
    funext q; unfold conformalWeights routhianVariationFlux; ring
  unfold weightedDivergence
  rw [Fin.sum_univ_two]
  simp only [smul_eq_mul]
  rw [hf₀_eq, hf₁_eq]
  have h2UV : DifferentiableAt ℝ (fun q => 2 * (U₁ q * V₁ q)) p :=
    (differentiableAt_const 2).fun_mul hUVd
  have h2dk : DifferentiableAt ℝ (fun q => 2 * dk q) p :=
    (differentiableAt_const 2).fun_mul hdkd
  have h2Udu : DifferentiableAt ℝ (fun q => (2 * U₁ q) * du₀ q) p :=
    ((differentiableAt_const 2).fun_mul hU₁d).fun_mul hdu₀
  have hYx_w : DifferentiableAt ℝ (fun q => (U₁ q / (V₁ q) ^ 3) * dxConformal Y₁ q) p :=
    hwY_d.fun_mul hd_Yx
  have hYy_w : DifferentiableAt ℝ (fun q => (U₁ q / (V₁ q) ^ 3) * dyConformal Y₁ q) p :=
    hwY_d.fun_mul hd_Yy
  rw [directional_mul_real (directions 0) (differentiableAt_const (μ⁻¹ ^ 2))
        ((((h2UV.fun_mul hd_dkx).fun_sub (h2dk.fun_mul hd_UVx)).fun_add (h2Udu.fun_mul hd_Vx)).fun_add (hdY₀.fun_mul hYx_w)),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 0)
        (((h2UV.fun_mul hd_dkx).fun_sub (h2dk.fun_mul hd_UVx)).fun_add (h2Udu.fun_mul hd_Vx)) (hdY₀.fun_mul hYx_w),
      directional_add_real (directions 0)
        ((h2UV.fun_mul hd_dkx).fun_sub (h2dk.fun_mul hd_UVx)) (h2Udu.fun_mul hd_Vx),
      directional_sub_real (directions 0) (h2UV.fun_mul hd_dkx) (h2dk.fun_mul hd_UVx),
      directional_mul_real (directions 0) h2UV hd_dkx,
      directional_mul_real (directions 0) (differentiableAt_const 2) hUVd,
      directional_mul_real (directions 0) h2dk hd_UVx,
      directional_mul_real (directions 0) (differentiableAt_const 2) hdkd,
      directional_mul_real (directions 0) h2Udu hd_Vx,
      directional_mul_real (directions 0) ((differentiableAt_const 2).fun_mul hU₁d) hdu₀,
      directional_mul_real (directions 0) (differentiableAt_const 2) hU₁d,
      directional_mul_real (directions 0) hdY₀ hYx_w,
      directional_const,
      directional_add_real (directions 1)
        (((h2UV.fun_mul hd_dky).fun_sub (h2dk.fun_mul hd_UVy)).fun_add (h2Udu.fun_mul hd_Vy)) (hdY₀.fun_mul hYy_w),
      directional_add_real (directions 1)
        ((h2UV.fun_mul hd_dky).fun_sub (h2dk.fun_mul hd_UVy)) (h2Udu.fun_mul hd_Vy),
      directional_sub_real (directions 1) (h2UV.fun_mul hd_dky) (h2dk.fun_mul hd_UVy),
      directional_mul_real (directions 1) h2UV hd_dky,
      directional_mul_real (directions 1) (differentiableAt_const 2) hUVd,
      directional_mul_real (directions 1) h2dk hd_UVy,
      directional_mul_real (directions 1) (differentiableAt_const 2) hdkd,
      directional_mul_real (directions 1) h2Udu hd_Vy,
      directional_mul_real (directions 1) ((differentiableAt_const 2).fun_mul hU₁d) hdu₀,
      directional_mul_real (directions 1) (differentiableAt_const 2) hU₁d,
      directional_mul_real (directions 1) hdY₀ hYy_w,
      directional_const]
  have hLapUV : μ⁻¹ ^ 2 * directional (directions 0) (dxConformal (fun r => U₁ r * V₁ r)) p +
      directional (directions 1) (dyConformal (fun r => U₁ r * V₁ r)) p =
    U₁ p * conformalEqV μ Λ U₁ V₁ a₁f Y₁ p +
      V₁ p * conformalEqU μ Λ U₁ V₁ a₁f Y₁ p -
      2 * Λ * Real.exp (2 * a₁f p) * (U₁ p * V₁ p) := by
    unfold conformalLaplacian at hArea
    unfold dxConformal dyConformal at hArea ⊢
    linarith
  have heqY_def : μ⁻¹ ^ 2 * directional (directions 0)
        (fun q => (U₁ q / (V₁ q) ^ 3) * dxConformal Y₁ q) p +
      directional (directions 1) (fun q => (U₁ q / (V₁ q) ^ 3) * dyConformal Y₁ q) p =
    conformalEqY μ U₁ V₁ Y₁ p := rfl
  -- Combine into `routhianFirstVarResidual` and `conformalEqV`:
  unfold routhianFirstVarResidual conformalEqV conformalLaplacian conformalDot
  unfold dxConformal dyConformal at hLapUV heqY_def ⊢
  -- Express `dxx(UV)` and `dxx(wY Yx)` via `hLapUV` and `heqY_def`:
  have hLapUV' : directional (directions 1)
      (directional (directions 1) (fun r => U₁ r * V₁ r)) p =
    U₁ p * (μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) V₁) p +
        directional (directions 1) (directional (directions 1) V₁) p +
        (μ⁻¹ ^ 2 * (directional (directions 0) U₁ p * directional (directions 0) V₁ p) +
          directional (directions 1) U₁ p * directional (directions 1) V₁ p) / U₁ p +
        (μ⁻¹ ^ 2 * (directional (directions 0) Y₁ p * directional (directions 0) Y₁ p) +
          directional (directions 1) Y₁ p * directional (directions 1) Y₁ p) /
          (2 * (V₁ p) ^ 3) +
        Λ * Real.exp (2 * a₁f p) * V₁ p) +
      V₁ p * conformalEqU μ Λ U₁ V₁ a₁f Y₁ p -
      2 * Λ * Real.exp (2 * a₁f p) * (U₁ p * V₁ p) -
      μ⁻¹ ^ 2 * directional (directions 0)
        (directional (directions 0) (fun r => U₁ r * V₁ r)) p := by
    unfold conformalEqV conformalLaplacian conformalDot dxConformal dyConformal at hLapUV
    linarith
  have heqY_def' : directional (directions 1)
      (fun q => (U₁ q / (V₁ q) ^ 3) * directional (directions 1) Y₁ q) p =
    conformalEqY μ U₁ V₁ Y₁ p -
      μ⁻¹ ^ 2 * directional (directions 0)
        (fun q => (U₁ q / (V₁ q) ^ 3) * directional (directions 0) Y₁ q) p := by
    linarith
  rw [hLapUV', heqY_def']
  field_simp [hU₁_ne, hV₁_ne]
  ring

/-- **Theorem 4C — Global 1D Horizon Area-Density Monotonicity and Uniqueness**:
For any `C²` conformal solution `(U₁, V₁, a₁f, Y₁)` of `(eq_V, eq_U, eq_Y) = 0` on
`U = (a₁, b₁) × (a₂, b₂)` (`0 < U₁`, `0 < V₁`) and variation `(dk, du₀, dY₀)` with
`F'(0) ≤ 0` everywhere on `U` whose shrunk-rectangle Routhian flux converges to `Hent`
as `δ → 0⁺`:
1. If `∃ p ∈ U, F'(0)(p) < 0`, then `Hent < 0` (`∑_{i=b,c} κ_i¹ ∫_{H_i} ln(dA_i² / dA_i¹) dA_i¹ < 0`);
2. If `Hent = 0` (matching 1D horizon area densities on both horizons), then `F'(0) ≡ 0` on `U`. -/
theorem horizon_area_density_relative_entropy_uniqueness
    {μ Λ a₁ b₁ a₂ b₂ : ℝ} (_hμ : μ ≠ 0)
    {U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ} {Hent : ℝ}
    (hU₁ : ContDiffOn ℝ 2 U₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hV₁ : ContDiffOn ℝ 2 V₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hY₁ : ContDiffOn ℝ 2 Y₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdk : ContDiffOn ℝ 2 dk (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdu₀ : ContDiffOn ℝ 1 du₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdY₀ : ContDiffOn ℝ 1 dY₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (_ha₁f : ContinuousOn a₁f (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hUV_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < U₁ p ∧ 0 < V₁ p)
    (heqV : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqV μ Λ U₁ V₁ a₁f Y₁ p = 0)
    (heqU : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqU μ Λ U₁ V₁ a₁f Y₁ p = 0)
    (heqY : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqY μ U₁ V₁ Y₁ p = 0)
    (hFp_nonpos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p ≤ 0)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
      (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀)) (𝓝[>] 0) (𝓝 Hent)) :
    ((∃ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p < 0) → Hent < 0) ∧
    (Hent = 0 →
      ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p = 0) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU₁_c1 : ContDiffOn ℝ 1 U₁ U := hU₁.of_le (by norm_num)
  have hV₁_c1 : ContDiffOn ℝ 1 V₁ U := hV₁.of_le (by norm_num)
  have hdk_c1 : ContDiffOn ℝ 1 dk U := hdk.of_le (by norm_num)
  have hUV_c2 : ContDiffOn ℝ 2 (fun q => U₁ q * V₁ q) U := hU₁.mul hV₁
  have hwY_c1 : ContDiffOn ℝ 1 (fun q => U₁ q / (V₁ q) ^ 3) U :=
    hU₁_c1.div (hV₁_c1.pow 3) (fun q hq => pow_ne_zero 3 (hUV_pos q hq).2.ne')
  have hwF₀ : ContDiffOn ℝ 1
      (fun p => conformalWeights μ 0 p * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 p) U := by
    unfold conformalWeights routhianVariationFlux
    exact contDiffOn_const.mul
      ((((((contDiffOn_const.mul (hU₁_c1.mul hV₁_c1)).mul (contDiffOn_dxConformal (k := 1) hO hdk)).sub
          ((contDiffOn_const.mul hdk_c1).mul (contDiffOn_dxConformal (k := 1) hO hUV_c2))).add
        (((contDiffOn_const.mul hU₁_c1).mul hdu₀).mul (contDiffOn_dxConformal (k := 1) hO hV₁))).add
        ((hwY_c1.mul hdY₀).mul (contDiffOn_dxConformal (k := 1) hO hY₁))))
  have hwF₁ : ContDiffOn ℝ 1
      (fun p => conformalWeights μ 1 p * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 p) U := by
    unfold conformalWeights routhianVariationFlux
    exact contDiffOn_const.mul
      ((((((contDiffOn_const.mul (hU₁_c1.mul hV₁_c1)).mul (contDiffOn_dyConformal (k := 1) hO hdk)).sub
          ((contDiffOn_const.mul hdk_c1).mul (contDiffOn_dyConformal (k := 1) hO hUV_c2))).add
        (((contDiffOn_const.mul hU₁_c1).mul hdu₀).mul (contDiffOn_dyConformal (k := 1) hO hV₁))).add
        ((hwY_c1.mul hdY₀).mul (contDiffOn_dyConformal (k := 1) hO hY₁))))
  let DivJ : OrbitPlane → ℝ :=
    weightedDivergence directions (conformalWeights μ) (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀)
  have hDiv_eq : ∀ p ∈ U,
      DivJ p = (U₁ p * V₁ p) * routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p := by
    intro p hp
    have h := routhian_variation_weightedDivergence_eq μ Λ
      (hU₁.contDiffAt (hO.mem_nhds hp)) (hV₁.contDiffAt (hO.mem_nhds hp))
      (hY₁.contDiffAt (hO.mem_nhds hp)) (hdk.contDiffAt (hO.mem_nhds hp))
      ((hdu₀.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide))
      ((hdY₀.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide))
      (hUV_pos p hp).1.ne' (hUV_pos p hp).2.ne' (a₁f := a₁f)
    rw [heqV p hp, heqU p hp, heqY p hp] at h
    dsimp only [DivJ]
    linarith
  let G : OrbitPlane → ℝ := fun p => -DivJ p
  have hG_cont : ContinuousOn G U := by
    have hdiv_sum : DivJ = fun p =>
        dxConformal (fun q => conformalWeights μ 0 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 q) p +
          dyConformal (fun q => conformalWeights μ 1 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 q) p := by
      funext p; unfold DivJ weightedDivergence dxConformal dyConformal; rw [Fin.sum_univ_two]; rfl
    dsimp only [G]
    rw [hdiv_sum]
    exact ((contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn).neg
  have hG_nn : ∀ p ∈ U, 0 ≤ G p := by
    intro p hp
    dsimp only [G]
    rw [hDiv_eq p hp]
    have hUVp : 0 < U₁ p * V₁ p := mul_pos (hUV_pos p hp).1 (hUV_pos p hp).2
    have hFp := hFp_nonpos p hp
    nlinarith
  -- Key subrectangle bound: for every interior point `p ∈ U`, picking `R₀` containing `p` gives `∫_{R₀} G ≤ -Hent`:
  have hSubRectBound : ∀ p ∈ U, ∃ δ₀ > 0,
      a₁ + δ₀ < b₁ - δ₀ ∧ a₂ + δ₀ < b₂ - δ₀ ∧
      p ∈ orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀) ∧
      orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀) ⊆ U ∧
      (∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q) ≤ -Hent := by
    intro p hp
    let δ₀ : ℝ := min (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)) / 2
    have hδ₀_pos : 0 < δ₀ := by
      dsimp only [δ₀]
      exact half_pos (lt_min (lt_min (sub_pos.mpr hp.1.1) (sub_pos.mpr hp.1.2))
        (lt_min (sub_pos.mpr hp.2.1) (sub_pos.mpr hp.2.2)))
    have hx1 : 2 * δ₀ ≤ p.1 - a₁ := by
      dsimp only [δ₀]
      linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_left (p.1 - a₁) (b₁ - p.1)]
    have hx2 : 2 * δ₀ ≤ b₁ - p.1 := by
      dsimp only [δ₀]
      linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_right (p.1 - a₁) (b₁ - p.1)]
    have hy1 : 2 * δ₀ ≤ p.2 - a₂ := by
      dsimp only [δ₀]
      linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_left (p.2 - a₂) (b₂ - p.2)]
    have hy2 : 2 * δ₀ ≤ b₂ - p.2 := by
      dsimp only [δ₀]
      linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_right (p.2 - a₂) (b₂ - p.2)]
    let R₀ := orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀)
    have h₁₀ : a₁ + δ₀ < b₁ - δ₀ := by linarith
    have h₂₀ : a₂ + δ₀ < b₂ - δ₀ := by linarith
    have hpR₀ : p ∈ R₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hR₀_sub : R₀ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    refine ⟨δ₀, hδ₀_pos, h₁₀, h₂₀, hpR₀, hR₀_sub, ?_⟩
    have hneg_tendsto : Tendsto
        (fun δ => -shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
          (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) δ) (𝓝[>] 0) (𝓝 (-Hent)) :=
      hFlux.neg
    refine ge_of_tendsto hneg_tendsto ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds hδ₀_pos)] with δ hδ_pos hδ_lt
    change 0 < δ at hδ_pos
    change δ < δ₀ at hδ_lt
    let Rδ := orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)
    have hR₀_sub_Rδ : R₀ ⊆ Rδ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_sub : Rδ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_int : IntegrableOn G Rδ volume :=
      (hG_cont.mono hRδ_sub).integrableOn_compact (orbitRect_isCompact _ _ _ _)
    have hmono : (∫ q in R₀, G q) ≤ ∫ q in Rδ, G q := by
      refine setIntegral_mono_set hRδ_int ?_ hR₀_sub_Rδ.eventuallyLE
      exact (ae_restrict_iff' (orbitRect_measurableSet _ _ _ _)).mpr
        (Filter.Eventually.of_forall fun q hq => hG_nn q (hRδ_sub hq))
    have hdiv_flux := shrunkRect_weightedDivergence_integral_eq_flux hδ_pos
      (by linarith) (by linarith) hwF₀ hwF₁
    have hIntG_eq : (∫ q in Rδ, G q) =
        -shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
          (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) δ := by
      dsimp only [G, DivJ]
      rw [integral_neg, hdiv_flux]
    linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hpU, hFp_neg⟩
    rcases hSubRectBound p hpU with ⟨δ₀, _, h₁₀, h₂₀, hpR₀, hR₀_sub, hBound⟩
    have hGp_pos : 0 < G p := by
      dsimp only [G]
      rw [hDiv_eq p hpU]
      have hUVp : 0 < U₁ p * V₁ p := mul_pos (hUV_pos p hpU).1 (hUV_pos p hpU).2
      nlinarith
    have hIntPos : 0 < ∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q := by
      have hInt_nn : 0 ≤ ∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q :=
        setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hG_nn q (hR₀_sub hq))
      refine lt_of_le_of_ne hInt_nn ?_
      intro h0
      have hz := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
        (hG_cont.mono hR₀_sub) (fun q hq => hG_nn q (hR₀_sub hq)) h0.symm p hpR₀
      linarith
    linarith
  · intro hHent0 p hpU
    rcases hSubRectBound p hpU with ⟨δ₀, _, h₁₀, h₂₀, hpR₀, hR₀_sub, hBound⟩
    rw [hHent0, neg_zero] at hBound
    have hInt_nn : 0 ≤ ∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q :=
      setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hG_nn q (hR₀_sub hq))
    have hInt0 : (∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q) = 0 :=
      le_antisymm hBound hInt_nn
    have hz := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
      (hG_cont.mono hR₀_sub) (fun q hq => hG_nn q (hR₀_sub hq)) hInt0 p hpR₀
    dsimp only [G] at hz
    rw [hDiv_eq p hpU] at hz
    have hUV_ne : U₁ p * V₁ p ≠ 0 := (mul_pos (hUV_pos p hpU).1 (hUV_pos p hpU).2).ne'
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hUV_ne

end TruthMines.Results.KerrDeSitterUniqueness
end
