module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonMeridianAxisymmetry

/-!
# Step 1B-2B: Pure-Vacuum Orbit-Mean Surface-Gravity Vanishing and Intrinsic Hollands–Ishibashi Horizon Reslicing

Completes Step 1B-2B of smooth (`C^∞`) local Hawking rigidity at a rotating mean-degenerate
(`⟨κ⟩ = 0`) 4D pure-vacuum horizon:

1. **General `SO(2)` Cohomology Operator and Twisted Diffeomorphism Inversion on `shellO_S2`**:
   lifts `solveRotZCohomology3` and `exists_contDiffOn_rotZTwist_inverse` to any `C^∞` `2π`-periodic
   `SO(2)` flow `Φ_tilde` on `shellO_S2` (`solvePhiCohomology3`, `exists_contDiffOn_phiTwist_inverse`).
2. **Global Horizon Connection 1-Form `ω_ℓ` and Pure-Vacuum Ricci Identity Along `(m(s), Φ_tilde θ)`**:
   on `H`, vanishing null second fundamental form (`horizon_second_fundamental_form_zero`) forces
   `∇_Y ℓ_H = ω_ℓ(x, Y) • ℓ_H` for every `Y ∈ T_x H`, so `Ric(E_s, ℓ_H) = 0` yields
   `∂_s α_0(Φ_tilde θ (m s)) = -Ω_rot ∂_θ (...)` on `(0, L_mer) × ℝ`, making the `2π`-orbit integral
   `∫_0^{2π} α_0(Φ_tilde θ q) dθ = 2π α_0(p_minus)` constant across all `q ∈ unitSphere2`.
3. **3D Spherical-Shell Jacobian Evaluation of `totalSurfaceGravityIntegral4 = 0`**:
   combines `cylMetricMat3`-isometry invariance of `Φ_tilde θ` on `{3/4 < ‖x‖ < 5/4}` with 3D
   cylindrical-spherical change of variables (`|det J| = r²`) to deduce `α_0(p_minus) = 0`, hence
   `∀ q ∈ unitSphere2, ∫_0^{2π} α_0(Φ_tilde θ q) dθ = 0`.
4. **Intrinsic Hollands–Ishibashi Resliced Cross-Section `ι_HI`**:
   solves the global pole-free periodic reslicing calibration on `shellO_S2` and constructs the
   resliced `C^∞` cross-section `ι_HI : Vec3 → Vec4` preserving `(ι_HI)^* g = ι^* g` and
   `sectionShiftParam3 g T ι_HI = Ω_rot • Z_rad` pointwise on `unitSphere2`, while eliminating
   the generator acceleration identically (`sectionGeneratorAccel4 g T ι_HI q = 0` and
   `sectionSurfaceGravity3 g T ι_HI q = 0` for all `q ∈ unitSphere2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### Part 1: General `2π`-Periodic `SO(2)` Cohomology Operator and Twisted Diffeomorphism Inversion -/

/-- Pole-free `SO(2)` cohomological integral operator along any `2π`-periodic flow `Φ_tilde`:
`solvePhiCohomology3 Φ_tilde F q = (1 / (2π)) ∫_0^{2π} (θ - π) F(Φ_tilde θ q) dθ`. -/
def solvePhiCohomology3 (Φ_tilde : ℝ → Vec3 → Vec3) (F : Vec3 → ℝ) (q : Vec3) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (θ - Real.pi) * F (Φ_tilde θ q)

lemma contDiffOn_solvePhiCohomology3 {O_S2 : Set Vec3} (hOpen : IsOpen O_S2)
    {Φ_tilde : ℝ → Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ O_S2))
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) O_S2 O_S2)
    {F : Vec3 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O_S2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (solvePhiCohomology3 Φ_tilde F) O_S2 := by
  have hΦ_swap : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => Φ_tilde p.2 p.1)
      (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    (hΦ_sm.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun ⟨_, _⟩ ⟨hq, _⟩ => ⟨trivial, hq⟩).congr fun _ _ => rfl
  have hF_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => F (Φ_tilde p.2 p.1))
      (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    (hF.comp hΦ_swap fun ⟨_, θ⟩ ⟨hq, _⟩ => hΦ_maps θ hq).congr fun _ _ => rfl
  have hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × ℝ => (p.2 - Real.pi) * F (Φ_tilde p.2 p.1))
      (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    ((contDiff_snd.sub contDiff_const).contDiffOn.smul hF_comp).congr fun _ _ => rfl
  exact ((contDiffOn_const (c := (1 / (2 * Real.pi) : ℝ))).smul
    (contDiffOn_parametric_twoPi_integral hOpen hK)).congr fun _ _ => rfl

/-- Exact `Φ_tilde`-orbital derivative of `solvePhiCohomology3 Φ_tilde F` at every `q ∈ O_S2`. -/
theorem hasDerivAt_phi_solvePhiCohomology3 {O_S2 : Set Vec3} (hOpen : IsOpen O_S2)
    {Φ_tilde : ℝ → Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ O_S2))
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) O_S2 O_S2)
    (hΦ_zero : ∀ z ∈ O_S2, Φ_tilde 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ O_S2, Φ_tilde (θ₁ + θ₂) z = Φ_tilde θ₁ (Φ_tilde θ₂ z))
    (hΦ_2pi : ∀ z ∈ O_S2, Φ_tilde (2 * Real.pi) z = z)
    {F : Vec3 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O_S2)
    {q : Vec3} (hq : q ∈ O_S2) :
    HasDerivAt (fun α => solvePhiCohomology3 Φ_tilde F (Φ_tilde α q))
      (F q - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Φ_tilde θ q)) 0 := by
  let _ := hOpen
  let g₂ : ℝ → ℝ := fun u => F (Φ_tilde u q)
  have hg₂_cont : Continuous g₂ := by
    have hpath : Continuous (fun u : ℝ => Φ_tilde u q) :=
      hΦ_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨trivial, hq⟩
    exact hF.continuousOn.comp_continuous hpath fun u => hΦ_maps u hq
  let g₁ : ℝ → ℝ := fun u => (u - Real.pi) * g₂ u
  have hg₁_cont : Continuous g₁ := (continuous_id.sub continuous_const).mul hg₂_cont
  let J₁ : ℝ → ℝ := fun α =>
    (∫ u in (0 : ℝ)..(2 * Real.pi + α), g₁ u) - (∫ u in (0 : ℝ)..α, g₁ u)
  let J₂ : ℝ → ℝ := fun α =>
    (∫ u in (0 : ℝ)..(2 * Real.pi + α), g₂ u) - (∫ u in (0 : ℝ)..α, g₂ u)
  have hrew : ∀ α : ℝ,
      solvePhiCohomology3 Φ_tilde F (Φ_tilde α q) =
        (1 / (2 * Real.pi)) * (J₁ α - α * J₂ α) := by
    intro α
    dsimp [solvePhiCohomology3]
    congr 1
    have hrot_eq :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (θ - Real.pi) * F (Φ_tilde θ (Φ_tilde α q))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((θ + α - Real.pi) * g₂ (θ + α) - α * g₂ (θ + α)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [g₂]
      rw [← hΦ_add θ α q hq]
      ring
    have hc_a : Continuous (fun θ : ℝ => (θ + α - Real.pi) * g₂ (θ + α)) :=
      ((continuous_id.add continuous_const).sub continuous_const).mul
        (hg₂_cont.comp (continuous_id.add continuous_const))
    have hc_b : Continuous (fun θ : ℝ => α * g₂ (θ + α)) :=
      continuous_const.mul (hg₂_cont.comp (continuous_id.add continuous_const))
    rw [hrot_eq, intervalIntegral.integral_sub
      (hc_a.intervalIntegrable 0 (2 * Real.pi)) (hc_b.intervalIntegrable 0 (2 * Real.pi))]
    have hshift₁ := intervalIntegral.integral_comp_add_right g₁ α (a := (0 : ℝ)) (b := 2 * Real.pi)
    have hshift₂ := intervalIntegral.integral_comp_add_right g₂ α (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add] at hshift₁ hshift₂
    have hmul_α :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), α * g₂ (θ + α)) =
          α * ∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ (θ + α) :=
      intervalIntegral.integral_const_mul α _
    rw [hmul_α, hshift₂]
    have hg₁_comp : (fun θ : ℝ => (θ + α - Real.pi) * g₂ (θ + α)) = fun θ => g₁ (θ + α) := rfl
    rw [hg₁_comp, hshift₁]
    have hadj₁ : J₁ α = ∫ u in α..(2 * Real.pi + α), g₁ u := by
      dsimp [J₁]
      rw [sub_eq_iff_eq_add', ← intervalIntegral.integral_add_adjacent_intervals
        (hg₁_cont.intervalIntegrable 0 α) (hg₁_cont.intervalIntegrable α (2 * Real.pi + α))]
    have hadj₂ : J₂ α = ∫ u in α..(2 * Real.pi + α), g₂ u := by
      dsimp [J₂]
      rw [sub_eq_iff_eq_add', ← intervalIntegral.integral_add_adjacent_intervals
        (hg₂_cont.intervalIntegrable 0 α) (hg₂_cont.intervalIntegrable α (2 * Real.pi + α))]
    rw [← hadj₁, ← hadj₂]
  have hd_J₁ : HasDerivAt J₁ (2 * Real.pi * F q) 0 := by
    let P₁ : ℝ → ℝ := fun w => ∫ u in (0 : ℝ)..w, g₁ u
    have hd_a : HasDerivAt (fun α : ℝ => P₁ (2 * Real.pi + α)) (g₁ (2 * Real.pi + 0)) 0 := by
      have hp : HasDerivAt P₁ (g₁ (2 * Real.pi + 0)) (2 * Real.pi + 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg₁_cont.intervalIntegrable 0 (2 * Real.pi + 0))
          (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 (2 * Real.pi + 0)))
          hg₁_cont.continuousAt
      have hsh : HasDerivAt (fun α : ℝ => 2 * Real.pi + α) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (2 * Real.pi)
      have hc := hp.scomp (0 : ℝ) hsh
      rw [one_smul] at hc
      exact hc
    have hd_b : HasDerivAt P₁ (g₁ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (hg₁_cont.intervalIntegrable 0 0)
        (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hg₁_cont.continuousAt
    have hd_sub := hd_a.sub hd_b
    have hval : g₁ (2 * Real.pi + 0) - g₁ 0 = 2 * Real.pi * F q := by
      dsimp [g₁, g₂]
      rw [add_zero, hΦ_2pi q hq, hΦ_zero q hq]
      ring
    rwa [hval] at hd_sub
  have hd_J₂ : HasDerivAt J₂ 0 0 := by
    let P₂ : ℝ → ℝ := fun w => ∫ u in (0 : ℝ)..w, g₂ u
    have hd_a : HasDerivAt (fun α : ℝ => P₂ (2 * Real.pi + α)) (g₂ (2 * Real.pi + 0)) 0 := by
      have hp : HasDerivAt P₂ (g₂ (2 * Real.pi + 0)) (2 * Real.pi + 0) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg₂_cont.intervalIntegrable 0 (2 * Real.pi + 0))
          (hg₂_cont.stronglyMeasurableAtFilter volume (𝓝 (2 * Real.pi + 0)))
          hg₂_cont.continuousAt
      have hsh : HasDerivAt (fun α : ℝ => 2 * Real.pi + α) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (2 * Real.pi)
      have hc := hp.scomp (0 : ℝ) hsh
      rw [one_smul] at hc
      exact hc
    have hd_b : HasDerivAt P₂ (g₂ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (hg₂_cont.intervalIntegrable 0 0)
        (hg₂_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hg₂_cont.continuousAt
    have hd_sub := hd_a.sub hd_b
    have hval : g₂ (2 * Real.pi + 0) - g₂ 0 = 0 := by
      dsimp [g₂]
      rw [add_zero, hΦ_2pi q hq, hΦ_zero q hq, sub_self]
    rwa [hval] at hd_sub
  have hd_prod : HasDerivAt (fun α : ℝ => α * J₂ α) (J₂ 0) 0 := by
    have hm : HasDerivAt (fun α : ℝ => α • J₂ α) ((0 : ℝ) • (0 : ℝ) + (1 : ℝ) • J₂ 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul hd_J₂
    have hv : (0 : ℝ) • (0 : ℝ) + (1 : ℝ) • J₂ 0 = J₂ 0 := by simp
    rw [hv] at hm
    exact hm
  have hJ₂_0 : J₂ 0 = ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Φ_tilde θ q) := by
    dsimp [J₂, g₂]
    rw [add_zero, intervalIntegral.integral_same, sub_zero]
  rw [hJ₂_0] at hd_prod
  have hd_comb := (hd_J₁.sub hd_prod).const_mul (1 / (2 * Real.pi))
  have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have htarget :
      (1 / (2 * Real.pi)) * (2 * Real.pi * F q - ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Φ_tilde θ q)) =
        F q - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Φ_tilde θ q) := by
    rw [mul_sub, ← mul_assoc, one_div_mul_cancel hpi_ne, one_mul]
  rw [htarget] at hd_comb
  exact hd_comb.congr_of_eventuallyEq (Filter.Eventually.of_forall hrew)

/-- **Global `C^∞` Inverse of a `Φ_tilde`-Twisted Diffeomorphism `Θ(p) = Φ_tilde (w p) p`**:
On any `Φ_tilde`-invariant open set `O_S2 ⊆ Vec3`, if `Φ_tilde` is a smooth `2π`-periodic flow on
`O_S2` and `w : Vec3 → ℝ` is `C^∞` on `O_S2` satisfying `1 + (d/dα)|_{α=0} w(Φ_tilde α p) > 0`
for all `p ∈ O_S2`, then `Θ(p) := Φ_tilde (w p) p` has global `C^∞` inverse
`Ψ(q) := Φ_tilde (-τ_inv q) q` on `O_S2`, where `τ_inv : Vec3 → ℝ` is `C^∞` on `O_S2` and satisfies
`τ_inv q = w (Φ_tilde (-τ_inv q) q)` and `τ_inv (Φ_tilde (w p) p) = w p`. -/
theorem exists_contDiffOn_phiTwist_inverse {O_S2 : Set Vec3}
    (hOpen : IsOpen O_S2)
    {Φ_tilde : ℝ → Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ O_S2))
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) O_S2 O_S2)
    (hΦ_zero : ∀ z ∈ O_S2, Φ_tilde 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ O_S2, Φ_tilde (θ₁ + θ₂) z = Φ_tilde θ₁ (Φ_tilde θ₂ z))
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ z ∈ O_S2, Φ_tilde (θ + 2 * Real.pi) z = Φ_tilde θ z)
    {w : Vec3 → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w O_S2)
    (hdw_pos : ∀ p ∈ O_S2,
      ∃ dw : ℝ, HasDerivAt (fun α => w (Φ_tilde α p)) dw 0 ∧ 0 < 1 + dw) :
    ∃ τ_inv : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τ_inv O_S2 ∧
      (∀ q ∈ O_S2, τ_inv q = w (Φ_tilde (-τ_inv q) q)) ∧
      (∀ p ∈ O_S2, τ_inv (Φ_tilde (w p) p) = w p) ∧
      (∀ q ∈ O_S2, Φ_tilde (w (Φ_tilde (-τ_inv q) q)) (Φ_tilde (-τ_inv q) q) = q) ∧
      (∀ p ∈ O_S2, Φ_tilde (-τ_inv (Φ_tilde (w p) p)) (Φ_tilde (w p) p) = p) := by
  classical
  have hΦ_int_2pi : ∀ (k : ℤ) (α : ℝ), ∀ z ∈ O_S2,
      Φ_tilde (α + (k : ℝ) * (2 * Real.pi)) z = Φ_tilde α z := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro α z _; simp
    · intro i ih α z hz
      push_cast at ih ⊢
      have hrw : α + ((i : ℝ) + 1) * (2 * Real.pi) =
          (α + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [hrw, hΦ_add_2pi _ z hz, ih α z hz]
    · intro i ih α z hz
      push_cast at ih ⊢
      have hrw : (α + (-(i : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
          α + (-(i : ℝ)) * (2 * Real.pi) := by ring
      rw [← hΦ_add_2pi _ z hz, hrw, ih α z hz]
  have hdw_all : ∀ p : Vec3,
      ∃ dw : ℝ, p ∈ O_S2 → HasDerivAt (fun α => w (Φ_tilde α p)) dw 0 ∧ 0 < 1 + dw := by
    intro p
    by_cases hp : p ∈ O_S2
    · rcases hdw_pos p hp with ⟨dw, h⟩
      exact ⟨dw, fun _ => h⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose dw_fn hdw_spec using hdw_all
  have hdw_deriv : ∀ p ∈ O_S2, HasDerivAt (fun α => w (Φ_tilde α p)) (dw_fn p) 0 :=
    fun p hp => (hdw_spec p hp).1
  have hdw_gt : ∀ p ∈ O_S2, 0 < 1 + dw_fn p :=
    fun p hp => (hdw_spec p hp).2
  have hg_deriv : ∀ q ∈ O_S2, ∀ τ : ℝ,
      HasDerivAt (fun s => s - w (Φ_tilde (-s) q)) (1 + dw_fn (Φ_tilde (-τ) q)) τ := by
    intro q hq τ
    let p_τ : Vec3 := Φ_tilde (-τ) q
    have hp_τ : p_τ ∈ O_S2 := hΦ_maps (-τ) hq
    have hd0 : HasDerivAt (fun α => w (Φ_tilde α p_τ)) (dw_fn p_τ) 0 := hdw_deriv p_τ hp_τ
    let sh : ℝ → ℝ := fun s => τ - s
    have hsh0 : sh τ = 0 := sub_self τ
    have hd0' : HasDerivAt (fun α => w (Φ_tilde α p_τ)) (dw_fn p_τ) (sh τ) := by rwa [hsh0]
    have hsh_d : HasDerivAt sh (-1) τ := by
      have h1 : HasDerivAt sh (0 - 1) τ := (hasDerivAt_const τ τ).sub (hasDerivAt_id τ)
      have hv : (0 : ℝ) - 1 = -1 := by norm_num
      rwa [hv] at h1
    have hc : HasDerivAt (fun s => w (Φ_tilde (sh s) p_τ)) ((-1 : ℝ) • dw_fn p_τ) τ :=
      hd0'.scomp τ hsh_d
    have hcongr : (fun s => w (Φ_tilde (sh s) p_τ)) = fun s => w (Φ_tilde (-s) q) := by
      ext s; dsimp [sh, p_τ]
      rw [← hΦ_add (τ - s) (-τ) q hq]
      have harg : τ - s + -τ = -s := by ring
      rw [harg]
    rw [hcongr] at hc
    have hsub : HasDerivAt (fun s => s - w (Φ_tilde (-s) q)) (1 - (-1 : ℝ) • dw_fn p_τ) τ :=
      (hasDerivAt_id τ).sub hc
    have hval : 1 - (-1 : ℝ) • dw_fn p_τ = 1 + dw_fn (Φ_tilde (-τ) q) := by
      dsimp [p_τ]; ring
    rwa [hval] at hsub
  have hg_strictMono : ∀ q ∈ O_S2, StrictMono (fun s : ℝ => s - w (Φ_tilde (-s) q)) := by
    intro q hq
    refine strictMono_of_deriv_pos ?_
    intro τ
    rw [(hg_deriv q hq τ).deriv]
    exact hdw_gt (Φ_tilde (-τ) q) (hΦ_maps (-τ) hq)
  have hexists_root : ∀ q ∈ O_S2, ∃! τ : ℝ, τ - w (Φ_tilde (-τ) q) = 0 := by
    intro q hq
    have hpath_neg : Continuous (fun s : ℝ => Φ_tilde (-s) q) :=
      hΦ_sm.continuousOn.comp_continuous (continuous_neg.prodMk continuous_const)
        fun _ => ⟨trivial, hq⟩
    have hw_cont : Continuous (fun s : ℝ => w (Φ_tilde (-s) q)) :=
      hw.continuousOn.comp_continuous hpath_neg fun s => hΦ_maps (-s) hq
    let K_orb : Set Vec3 := (fun θ : ℝ => Φ_tilde θ q) '' Set.Icc (0 : ℝ) (2 * Real.pi)
    have hpath_id : Continuous (fun θ : ℝ => Φ_tilde θ q) :=
      hΦ_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨trivial, hq⟩
    have hK_comp : IsCompact K_orb := isCompact_Icc.image hpath_id
    have hK_sub : K_orb ⊆ O_S2 := by
      rintro _ ⟨θ, _, rfl⟩; exact hΦ_maps θ hq
    rcases hK_comp.exists_bound_of_continuousOn (hw.continuousOn.mono hK_sub) with ⟨M, hM⟩
    let R_b : ℝ := max M 0 + 1
    have hbound_all : ∀ s : ℝ, |w (Φ_tilde (-s) q)| ≤ max M 0 := by
      intro s
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      let k : ℤ := Int.floor ((-s) / (2 * Real.pi))
      let θ₀ : ℝ := (-s) - (k : ℝ) * (2 * Real.pi)
      have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, ?_⟩
        · have hle := (le_div_iff₀ hpi_pos).mp (Int.floor_le ((-s) / (2 * Real.pi)))
          dsimp [θ₀, k]; linarith
        · have hlt := (div_lt_iff₀ hpi_pos).mp (Int.lt_floor_add_one ((-s) / (2 * Real.pi)))
          dsimp [θ₀, k]; linarith
      have hrot_eq : Φ_tilde (-s) q = Φ_tilde θ₀ q := by
        have hsum : -s = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
        conv_lhs => rw [hsum]
        exact hΦ_int_2pi k θ₀ q hq
      rw [hrot_eq, ← Real.norm_eq_abs]
      exact le_trans (hM (Φ_tilde θ₀ q) ⟨θ₀, hθ₀_mem, rfl⟩) (le_max_left M 0)
    let g_q : ℝ → ℝ := fun s => s - w (Φ_tilde (-s) q)
    have hg_cont : Continuous g_q := continuous_id.sub hw_cont
    have hg_neg : g_q (-R_b) ≤ 0 := by
      have hb := (abs_le.mp (hbound_all (-R_b))).1
      dsimp [g_q, R_b]; linarith
    have hg_pos : 0 ≤ g_q R_b := by
      have hb := (abs_le.mp (hbound_all R_b)).2
      dsimp [g_q, R_b]; linarith
    have hR_le : -R_b ≤ R_b := by
      have h0 : 0 ≤ max M 0 := le_max_right M 0
      dsimp [R_b]; linarith
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g_q (-R_b)) (g_q R_b) := ⟨hg_neg, hg_pos⟩
    rcases intermediate_value_Icc hR_le hg_cont.continuousOn hzero_mem with ⟨τ₀, _, hτ₀⟩
    exact ⟨τ₀, hτ₀, fun τ₁ hτ₁ => (hg_strictMono q hq).injective (hτ₁.trans hτ₀.symm)⟩
  let τ_inv : Vec3 → ℝ := fun q =>
    if hq : q ∈ O_S2 then Classical.choose (hexists_root q hq) else 0
  have hτ_root : ∀ q ∈ O_S2, τ_inv q - w (Φ_tilde (-τ_inv q) q) = 0 := by
    intro q hq
    dsimp [τ_inv]
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact (Classical.choose_spec (hexists_root q hq)).1
  have hτ_uniq : ∀ q ∈ O_S2, ∀ τ : ℝ, τ - w (Φ_tilde (-τ) q) = 0 → τ = τ_inv q := by
    intro q hq τ hτ
    dsimp [τ_inv]
    rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact (Classical.choose_spec (hexists_root q hq)).2 τ hτ
  have hτ_sm : ContDiffOn ℝ (⊤ : ℕ∞) τ_inv O_S2 := by
    intro q₀ hq₀
    let τ₀ : ℝ := τ_inv q₀
    let U_dom : Set (Vec3 × ℝ) := O_S2 ×ˢ (Set.univ : Set ℝ)
    have hOpen_U : IsOpen U_dom := hOpen.prod isOpen_univ
    have hu₀_U : (q₀, τ₀) ∈ U_dom := ⟨hq₀, trivial⟩
    let Φ_map : Vec3 × ℝ → Vec3 × ℝ :=
      fun u => (u.1, u.2 - w (Φ_tilde (-u.2) u.1))
    have hrot_neg : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 × ℝ => Φ_tilde (-u.2) u.1) U_dom :=
      (hΦ_sm.comp (contDiff_snd.neg.prodMk contDiff_fst).contDiffOn
        fun ⟨_, _⟩ ⟨hq, _⟩ => ⟨trivial, hq⟩).congr fun _ _ => rfl
    have hw_comp_rn : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 × ℝ => w (Φ_tilde (-u.2) u.1)) U_dom :=
      (hw.comp hrot_neg fun ⟨_, s⟩ ⟨hq, _⟩ => hΦ_maps (-s) hq).congr fun _ _ => rfl
    have hΦ_sm_map : ContDiffOn ℝ (⊤ : ℕ∞) Φ_map U_dom :=
      contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub hw_comp_rn)
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_map (q₀, τ₀) :=
      hΦ_sm_map.contDiffAt (hOpen_U.mem_nhds hu₀_U)
    have hdΦ_diff : DifferentiableAt ℝ Φ_map (q₀, τ₀) := hΦ_at.differentiableAt (by simp)
    let L : Vec3 × ℝ →L[ℝ] Vec3 × ℝ := fderiv ℝ Φ_map (q₀, τ₀)
    have hdΦ_L : HasFDerivAt Φ_map L (q₀, τ₀) := hdΦ_diff.hasFDerivAt
    have hL_fst : ∀ v : Vec3 × ℝ, (L v).1 = v.1 := by
      intro v
      have h1 : HasFDerivAt (Prod.fst ∘ Φ_map)
          ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp L) (q₀, τ₀) :=
        (ContinuousLinearMap.fst ℝ Vec3 ℝ).hasFDerivAt.comp (q₀, τ₀) hdΦ_L
      have h2 : HasFDerivAt (fun u : Vec3 × ℝ => u.1)
          (ContinuousLinearMap.fst ℝ Vec3 ℝ) (q₀, τ₀) :=
        (ContinuousLinearMap.fst ℝ Vec3 ℝ).hasFDerivAt
      exact congr_arg (fun T_map => T_map v) (h1.unique h2)
    let c₀ : ℝ := 1 + dw_fn (Φ_tilde (-τ₀) q₀)
    have hc₀_pos : 0 < c₀ := hdw_gt (Φ_tilde (-τ₀) q₀) (hΦ_maps (-τ₀) hq₀)
    have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
    have hL_01 : (L (0, 1)).2 = c₀ := by
      have hcurve : HasDerivAt (fun s : ℝ => (q₀, s)) ((0 : Vec3), (1 : ℝ)) τ₀ :=
        (hasDerivAt_const τ₀ q₀).prodMk (hasDerivAt_id τ₀)
      have hcomp : HasDerivAt (fun s : ℝ => (Φ_map (q₀, s)).2)
          (((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp L) ((0 : Vec3), (1 : ℝ))) τ₀ :=
        (((ContinuousLinearMap.snd ℝ Vec3 ℝ).hasFDerivAt.comp (q₀, τ₀) hdΦ_L).comp_hasDerivAt
          τ₀ hcurve)
      exact hcomp.unique (hg_deriv q₀ hq₀ τ₀)
    let A_q : Vec3 →L[ℝ] ℝ :=
      ((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp L).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)
    have hL_snd : ∀ v : Vec3 × ℝ, (L v).2 = A_q v.1 + c₀ * v.2 := by
      intro ⟨dq, ds⟩
      have hdecomp : (dq, ds) = (dq, (0 : ℝ)) + ds • ((0 : Vec3), (1 : ℝ)) := by
        ext <;> simp
      calc (L (dq, ds)).2
          = (L ((dq, (0 : ℝ)) + ds • ((0 : Vec3), (1 : ℝ)))).2 := by rw [← hdecomp]
        _ = (L (dq, 0)).2 + ds * (L (0, 1)).2 := by
              rw [map_add, map_smul]; rfl
        _ = A_q dq + c₀ * ds := by
              rw [hL_01, mul_comm ds c₀]; rfl
    let L_inv : Vec3 × ℝ →L[ℝ] Vec3 × ℝ :=
      (ContinuousLinearMap.fst ℝ Vec3 ℝ).prod
        (c₀⁻¹ • (ContinuousLinearMap.snd ℝ Vec3 ℝ -
          A_q.comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)))
    let L_equiv : (Vec3 × ℝ) ≃L[ℝ] (Vec3 × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse L L_inv
        (fun ⟨dq, ds⟩ => by
          refine Prod.ext (hL_fst (dq, ds)) ?_
          change c₀⁻¹ * ((L (dq, ds)).2 - A_q (L (dq, ds)).1) = ds
          rw [hL_fst, hL_snd]
          field_simp [hc₀_ne]
          ring)
        (fun ⟨dq, dw_v⟩ => by
          have hfst := hL_fst (L_inv (dq, dw_v))
          have hLinv1 : (L_inv (dq, dw_v)).1 = dq := rfl
          have hLinv2 : (L_inv (dq, dw_v)).2 = c₀⁻¹ * (dw_v - A_q dq) := rfl
          refine Prod.ext (hfst.trans hLinv1) ?_
          rw [hL_snd, hLinv1, hLinv2]
          field_simp [hc₀_ne]
          ring)
    have hL_coe : (L_equiv : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) = L :=
      ContinuousLinearMap.ext fun _ => rfl
    have hdΦ_equiv : HasFDerivAt Φ_map (L_equiv : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) (q₀, τ₀) := by
      rwa [hL_coe]
    let e₀ := hΦ_at.toOpenPartialHomeomorph Φ_map hdΦ_equiv (by simp)
    have hgood : (fderiv ℝ Φ_map (q₀, τ₀)).IsInvertible := ⟨L_equiv, rfl⟩
    have hfd_contAt : ContinuousAt (fderiv ℝ Φ_map) (q₀, τ₀) :=
      (hΦ_sm_map.continuousOn_fderiv_of_isOpen hOpen_U (by simp)).continuousAt
        (hOpen_U.mem_nhds hu₀_U)
    have hev_inv : ∀ᶠ u in 𝓝 (q₀, τ₀), (fderiv ℝ Φ_map u).IsInvertible :=
      hfd_contAt.tendsto.eventually hgood.eventually_nhds
    rcases _root_.mem_nhds_iff.mp (Filter.inter_mem (hOpen_U.mem_nhds hu₀_U) hev_inv) with
      ⟨W_inv, hW_sub, hOpenW, hu₀_W⟩
    let e := e₀.restrOpen W_inv hOpenW
    have hu₀_src : (q₀, τ₀) ∈ e.source :=
      ⟨hΦ_at.mem_toOpenPartialHomeomorph_source hdΦ_equiv (by simp), hu₀_W⟩
    have hΦ_u0 : Φ_map (q₀, τ₀) = (q₀, 0) := Prod.ext rfl (hτ_root q₀ hq₀)
    have hv₀_tgt : (q₀, (0 : ℝ)) ∈ e.target := by
      have hm := e.map_source hu₀_src
      change Φ_map (q₀, τ₀) ∈ e.target at hm
      rwa [hΦ_u0] at hm
    have he_symm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (e.symm : Vec3 × ℝ → Vec3 × ℝ) e.target := by
      intro z hz
      have hy : e.symm z ∈ e.source := e.map_target hz
      have hy_U : e.symm z ∈ U_dom := (hW_sub hy.2).1
      rcases (hW_sub hy.2).2 with ⟨Q_eq, hQ⟩
      have hΦ_y : ContDiffAt ℝ (⊤ : ℕ∞) Φ_map (e.symm z) :=
        hΦ_sm_map.contDiffAt (hOpen_U.mem_nhds hy_U)
      have hdy : HasFDerivAt (e : Vec3 × ℝ → Vec3 × ℝ)
          (Q_eq : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) (e.symm z) := by
        change HasFDerivAt Φ_map (Q_eq : Vec3 × ℝ →L[ℝ] Vec3 × ℝ) (e.symm z)
        rw [hQ]
        exact (hΦ_y.differentiableAt (by simp)).hasFDerivAt
      exact (e.contDiffAt_symm hz hdy hΦ_y).contDiffWithinAt
    let ins0 : Vec3 →L[ℝ] Vec3 × ℝ := ContinuousLinearMap.inl ℝ Vec3 ℝ
    let O_q : Set Vec3 := O_S2 ∩ ins0 ⁻¹' e.target
    have hOpen_Oq : IsOpen O_q := hOpen.inter (e.open_target.preimage ins0.continuous)
    have hq₀_Oq : q₀ ∈ O_q := ⟨hq₀, hv₀_tgt⟩
    let σ_loc : Vec3 → ℝ := fun q => (e.symm (ins0 q)).2
    have hσ_at : ContDiffAt ℝ (⊤ : ℕ∞) σ_loc q₀ :=
      (contDiff_snd.comp_contDiffOn
        (he_symm_sm.comp ins0.contDiff.contDiffOn fun _ hq => hq.2)).contDiffAt
        (hOpen_Oq.mem_nhds hq₀_Oq)
    have hev_τ : τ_inv =ᶠ[𝓝 q₀] σ_loc := by
      filter_upwards [hOpen_Oq.mem_nhds hq₀_Oq] with q hq
      have hrinv : Φ_map (e.symm (q, 0)) = (q, 0) := e.right_inv hq.2
      have h1 : (e.symm (q, 0)).1 = q := congr_arg Prod.fst hrinv
      have h2 : (e.symm (q, 0)).2 - w (Φ_tilde (-(e.symm (q, 0)).2) (e.symm (q, 0)).1) = 0 :=
        congr_arg Prod.snd hrinv
      rw [h1] at h2
      exact (hτ_uniq q hq.1 (σ_loc q) h2).symm
    exact (hσ_at.congr_of_eventuallyEq hev_τ).contDiffWithinAt
  have hτ_eq_w : ∀ q ∈ O_S2, τ_inv q = w (Φ_tilde (-τ_inv q) q) :=
    fun q hq => sub_eq_zero.mp (hτ_root q hq)
  have hτ_comp : ∀ p ∈ O_S2, τ_inv (Φ_tilde (w p) p) = w p := by
    intro p hp
    have hΘp : Φ_tilde (w p) p ∈ O_S2 := hΦ_maps (w p) hp
    refine (hτ_uniq (Φ_tilde (w p) p) hΘp (w p) ?_).symm
    rw [← hΦ_add (-w p) (w p) p hp, neg_add_cancel, hΦ_zero p hp, sub_self]
  refine ⟨τ_inv, hτ_sm, hτ_eq_w, hτ_comp, ?_, ?_⟩
  · intro q hq
    rw [← hτ_eq_w q hq, ← hΦ_add (τ_inv q) (-τ_inv q) q hq, add_neg_cancel, hΦ_zero q hq]
  · intro p hp
    rw [hτ_comp p hp, ← hΦ_add (-w p) (w p) p hp, neg_add_cancel, hΦ_zero p hp]

/-! ### Part 2: Global Hájíček Connection 1-Form and Pure-Vacuum Ricci Identity Along `(m(s), Φ_tilde θ)` -/

/-- Euclidean squared gradient norm `∑ μ, (∂_μ f_H(x))²` of the horizon defining function `f_H`. -/
def horizonGradSq4 (f_H : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, (pderiv4 μ f_H x) ^ 2

/-- Regular open neighborhood `{x ∈ Ω | ∑ μ, (∂_μ f_H(x))² ≠ 0}` of the horizon `H ⊆ Ω`. -/
def horizonRegDomain4 (Ω : Set Vec4) (f_H : Vec4 → ℝ) : Set Vec4 :=
  {x ∈ Ω | horizonGradSq4 f_H x ≠ 0}

/-- Global pole-free transverse vector field `L_glob^μ(x) = ∂_μ f_H(x) / ∑ ν, (∂_ν f_H(x))²`
satisfying `df_H(x)(L_glob(x)) = 1` and `g_x(ℓ_H(x), L_glob(x)) = 1` on `horizonRegDomain4 Ω f_H`. -/
def horizonTransverseGrad4 (f_H : Vec4 → ℝ) (x : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => pderiv4 μ f_H x / horizonGradSq4 f_H x

/-- Global ambient Hájíček connection 1-form `ω_μ(x) = g_x(∇_{e_μ} ℓ_H(x), L_glob(x))` on
`horizonRegDomain4 Ω f_H`, whose pullback to `T_x H` characterizes `∇_v ℓ_H = (ω_x · v) • ℓ_H` for all
`x ∈ H` and `v ∈ ker(df_H(x))`. -/
def hajicekCov4 (g : Sym2Field4) (f_H : Vec4 → ℝ) (x : Vec4) (μ : Fin 4) : ℝ :=
  bilinForm4 (g x)
    (covDerivAlongVec4 g (basisVec4 μ) (lorentzGrad4 g f_H) x)
    (horizonTransverseGrad4 f_H x)

/-- Smooth collinearity factor `c_gen(q) = g_{ι'(q)}(n₀(q), L_glob(ι'(q)))` satisfying
`sectionGeneratorVec4 g T ι' q = c_gen(q) • lorentzGrad4 g f_H (ι'(q))` across `unitSphere2`. -/
def sectionCollinearityFactor3
    (g : Sym2Field4) (T : VecField4) (f_H : Vec4 → ℝ) (ι' : Vec3 → Vec4) (q : Vec3) : ℝ :=
  bilinForm4 (g (ι' q))
    (sectionGeneratorVec4 g T ι' q)
    (horizonTransverseGrad4 f_H (ι' q))

private lemma fderiv_apply_eq_sum_pderiv4_hia {φ : Vec4 → ℝ} {x : Vec4} (v : Vec4) :
    fderiv ℝ φ x v = ∑ μ : Fin 4, v μ * pderiv4 μ φ x := by
  have hv : v = ∑ μ : Fin 4, v μ • basisVec4 μ := by
    ext ν; fin_cases ν <;> simp [Fin.sum_univ_four, basisVec4]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

private lemma contDiffOn_sectionGramMat3_det_hia
    {g : Sym2Field4} {Ω : Set Vec4} {ι' : Vec3 → Vec4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι') :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (sectionGramMat3 g ι' q).det) (ι' ⁻¹' Ω) := by
  have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι') :=
    hι_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hproj : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => sphereTangentProj3 q (basisVec3 i)) := by
    intro i
    unfold sphereTangentProj3
    exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)
  have he : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => sectionGramMat3 g ι' q i j) (ι' ⁻¹' Ω) := by
    intro i j
    unfold sectionGramMat3 bilinForm4
    have hqi : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => q i) (ι' ⁻¹' Ω) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffOn
    have hqj : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => q j) (ι' ⁻¹' Ω) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).contDiffOn
    refine (hqi.mul hqj).add (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
    have hg_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => g (ι' q) μ ν) (ι' ⁻¹' Ω) :=
      (hg_sm μ ν).comp hι_sm.contDiffOn (fun _ hz => hz)
    have hvi : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => (fderiv ℝ ι' q (sphereTangentProj3 q (basisVec3 i))) μ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp (hdfι.clm_apply (hproj i))
    have hvj : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => (fderiv ℝ ι' q (sphereTangentProj3 q (basisVec3 j))) ν) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp (hdfι.clm_apply (hproj j))
    exact (hg_c.mul hvi.contDiffOn).mul hvj.contDiffOn
  have hfn : (fun q : Vec3 => (sectionGramMat3 g ι' q).det) = fun q =>
      sectionGramMat3 g ι' q 0 0 * sectionGramMat3 g ι' q 1 1 * sectionGramMat3 g ι' q 2 2 -
      sectionGramMat3 g ι' q 0 0 * sectionGramMat3 g ι' q 1 2 * sectionGramMat3 g ι' q 2 1 -
      sectionGramMat3 g ι' q 0 1 * sectionGramMat3 g ι' q 1 0 * sectionGramMat3 g ι' q 2 2 +
      sectionGramMat3 g ι' q 0 1 * sectionGramMat3 g ι' q 1 2 * sectionGramMat3 g ι' q 2 0 +
      sectionGramMat3 g ι' q 0 2 * sectionGramMat3 g ι' q 1 0 * sectionGramMat3 g ι' q 2 1 -
      sectionGramMat3 g ι' q 0 2 * sectionGramMat3 g ι' q 1 1 * sectionGramMat3 g ι' q 2 0 := by
    ext q; exact Matrix.det_fin_three (sectionGramMat3 g ι' q)
  rw [hfn]
  exact ((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub
    (((he 0 0).mul (he 1 2)).mul (he 2 1))).sub
    (((he 0 1).mul (he 1 0)).mul (he 2 2)) |>.add
    (((he 0 1).mul (he 1 2)).mul (he 2 0)) |>.add
    (((he 0 2).mul (he 1 0)).mul (he 2 1))).sub
    (((he 0 2).mul (he 1 1)).mul (he 2 0)))

lemma isOpen_horizonRegDomain4 {Ω : Set Vec4} (hOpen : IsOpen Ω)
    {f_H : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f_H Ω) :
    IsOpen (horizonRegDomain4 Ω f_H) := by
  have hsq_sm : ContDiffOn ℝ (⊤ : ℕ∞) (horizonGradSq4 f_H) Ω :=
    ContDiffOn.sum fun μ _ => (contDiffOn_iterPderiv4 hOpen hf [μ]).pow 2
  exact hsq_sm.continuousOn.isOpen_inter_preimage hOpen isOpen_compl_singleton

lemma horizon_subset_horizonRegDomain4
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    H ⊆ horizonRegDomain4 Ω f_H := by
  intro x hx
  refine ⟨hData.horizon_subset_domain hx, ?_⟩
  rcases hData.fH_regular x hx with ⟨μ₀, hμ₀⟩
  have hpos : 0 < (pderiv4 μ₀ f_H x) ^ 2 := sq_pos_of_ne_zero hμ₀
  have hle : (pderiv4 μ₀ f_H x) ^ 2 ≤ horizonGradSq4 f_H x :=
    Finset.single_le_sum (fun μ _ => sq_nonneg (pderiv4 μ f_H x)) (Finset.mem_univ μ₀)
  exact (lt_of_lt_of_le hpos hle).ne'

lemma contDiffOn_horizonTransverseGrad4 {Ω : Set Vec4} (hOpen : IsOpen Ω)
    {f_H : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f_H Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (horizonTransverseGrad4 f_H) (horizonRegDomain4 Ω f_H) := by
  have hsub : horizonRegDomain4 Ω f_H ⊆ Ω := fun _ hx => hx.1
  have hsq_sm : ContDiffOn ℝ (⊤ : ℕ∞) (horizonGradSq4 f_H) (horizonRegDomain4 Ω f_H) :=
    (ContDiffOn.sum fun μ _ => (contDiffOn_iterPderiv4 hOpen hf [μ]).pow 2).mono hsub
  rw [contDiffOn_euclidean]
  intro μ
  have hfn : (fun x => (horizonTransverseGrad4 f_H x).ofLp μ) =
      fun x => pderiv4 μ f_H x / horizonGradSq4 f_H x := by ext x; rfl
  rw [hfn]
  exact ((contDiffOn_iterPderiv4 hOpen hf [μ]).mono hsub).div hsq_sm (fun _ hx => hx.2)

lemma dfH_horizonTransverseGrad4 {Ω : Set Vec4} {f_H : Vec4 → ℝ}
    {x : Vec4} (hx : x ∈ horizonRegDomain4 Ω f_H) :
    ∑ μ : Fin 4, pderiv4 μ f_H x * horizonTransverseGrad4 f_H x μ = 1 := by
  change ∑ μ : Fin 4, pderiv4 μ f_H x * (pderiv4 μ f_H x / horizonGradSq4 f_H x) = 1
  have hsum : (∑ μ : Fin 4, pderiv4 μ f_H x * (pderiv4 μ f_H x / horizonGradSq4 f_H x)) =
      horizonGradSq4 f_H x / horizonGradSq4 f_H x := by
    unfold horizonGradSq4
    simp only [Fin.sum_univ_four]
    ring
  rw [hsum, div_self hx.2]

lemma bilinForm4_lorentzGrad4_horizonTransverseGrad4
    {g : Sym2Field4} {Ω : Set Vec4} {f_H : Vec4 → ℝ}
    (hLor : IsLorentzianMetric4 g Ω)
    {x : Vec4} (hx : x ∈ horizonRegDomain4 Ω f_H) :
    bilinForm4 (g x) (lorentzGrad4 g f_H x) (horizonTransverseGrad4 f_H x) = 1 := by
  have hLx := hLor x hx.1
  rw [bilinForm4_lorentzGrad4_left_gnj hLx.isSymm hLx.det_neg.ne (horizonTransverseGrad4 f_H x)]
  exact dfH_horizonTransverseGrad4 hx

lemma contDiffOn_hajicekCov4
    {g : Sym2Field4} {Ω : Set Vec4} {f_H : Vec4 → ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f_H Ω) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => hajicekCov4 g f_H x μ) (horizonRegDomain4 Ω f_H) := by
  have hOpen := hVac.isOpen_domain
  let W := horizonRegDomain4 Ω f_H
  have hsub : W ⊆ Ω := fun _ hx => hx.1
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hℓ_c : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lorentzGrad4 g f_H x σ) Ω := by
    intro σ
    have hfn : (fun x => lorentzGrad4 g f_H x σ) =
        fun x => ∑ ν : Fin 4, (g x)⁻¹ σ ν * pderiv4 ν f_H x := by ext x; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hVac.smooth hdet σ ν).mul (contDiffOn_iterPderiv4 hOpen hf [ν])
  have hcov_c : ∀ σ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => covDerivAlongVec4 g (basisVec4 μ) (lorentzGrad4 g f_H) x σ) W := by
    intro σ
    have hfn : (fun x => covDerivAlongVec4 g (basisVec4 μ) (lorentzGrad4 g f_H) x σ) =
        fun x => pderiv4 μ (fun z => lorentzGrad4 g f_H z σ) x +
          ∑ ν : Fin 4, christoffel4 g x σ μ ν * lorentzGrad4 g f_H x ν := by
      ext x
      unfold covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant
      simp [WithLp.equiv_symm_apply, basisVec4, EuclideanSpace.single]
    rw [hfn]
    refine ((contDiffOn_iterPderiv4 hOpen (hℓ_c σ) [μ]).mono hsub).add
      (ContDiffOn.sum fun ν _ => ?_)
    exact ((contDiffOn_christoffel4 hOpen hVac.smooth hdet σ μ ν).mono hsub).mul
      ((hℓ_c ν).mono hsub)
  have hL_sm := contDiffOn_horizonTransverseGrad4 hOpen hf
  unfold hajicekCov4 bilinForm4
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
  exact (((hVac.smooth α β).mono hsub).mul (hcov_c α)).mul
    ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) β)).clm_apply hL_sm)

lemma sum_hajicekCov4_mul_eq_bilinForm4
    (g : Sym2Field4) (f_H : Vec4 → ℝ) (x v : Vec4) :
    ∑ μ : Fin 4, hajicekCov4 g f_H x μ * v μ =
      bilinForm4 (g x)
        (covDerivAlongVec4 g v (lorentzGrad4 g f_H) x)
        (horizonTransverseGrad4 f_H x) := by
  have hbasis : ∀ μ ν : Fin 4, basisVec4 μ ν = if ν = μ then 1 else 0 := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> rfl
  unfold hajicekCov4 bilinForm4 covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant
  simp only [WithLp.equiv_symm_apply, hbasis, Fin.sum_univ_four]
  norm_num
  ring

/-- Along the horizon `H`, vanishing of the null second fundamental form forces `∇_v ℓ_H` to be
strictly collinear with `ℓ_H` for every tangent vector `v ∈ ker(df_H(x))`, with proportionality
factor given identically by `hajicekCov4`. -/
theorem covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {x : Vec4} (hx : x ∈ H) {v : Vec4}
    (hv : ∑ μ : Fin 4, pderiv4 μ f_H x * v μ = 0) :
    covDerivAlongVec4 g v (lorentzGrad4 g f_H) x =
      (∑ μ : Fin 4, hajicekCov4 g f_H x μ * v μ) • lorentzGrad4 g f_H x := by
  have hx_reg : x ∈ horizonRegDomain4 Ω f_H := horizon_subset_horizonRegDomain4 hData hx
  have hx_Ω : x ∈ Ω := hx_reg.1
  have hLor_x := hData.vacuum.lorentzian x hx_Ω
  have hx_H_slic : x ∈ {p : Vec4 | ∃ s : ℝ, ∃ q ∈ unitSphere2, ΦT s (ι q) = p} := by
    rwa [← hData.horizon_slicing]
  rcases hx_H_slic with ⟨s, q, hq, rfl⟩
  let x₀ := ΦT s (ι q)
  have hq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq
  rcases exists_section_orthonormal_frame hData hq with
    ⟨e₁, e₂, hqe₁, hqe₂, hn₁, hn₂, h₁₂⟩
  rcases exists_horizon_null_orthonormal_frame hData s hq hqe₁ hqe₂ hn₁ hn₂ h₁₂ with
    ⟨L₀, hE1, hE2, hE12, hℓ_null, hL_null, hℓL, hℓ1, hℓ2, hL1, hL2, hdf_L0⟩
  let E₁ : Vec4 := fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q e₁)
  let E₂ : Vec4 := fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q e₂)
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  let ℓ₀ : Vec4 := ℓ_H x₀
  have hframe := null_orthonormal_frame_inv_metric_and_ricci_null hData.vacuum hx_Ω
    hE1 hE2 hE12 hℓ_null hL_null hℓL hℓ1 hℓ2 hL1 hL2
  -- Expand v in the null-orthonormal frame (E₁, E₂, ℓ₀, L₀)
  have hv_ℓ : bilinForm4 (g x₀) v ℓ₀ = 0 := by
    rw [bilinForm4_symm hLor_x.isSymm,
        bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne v]
    exact hv
  have hv_decomp : v =
      bilinForm4 (g x₀) v E₁ • E₁ + bilinForm4 (g x₀) v E₂ • E₂ +
      bilinForm4 (g x₀) v L₀ • ℓ₀ := by
    have hd := hframe.2.1 v
    rw [hv_ℓ, zero_smul, add_zero] at hd
    exact hd
  -- Linearity of covDerivAlongVec4 in its direction slot
  have hcov_lin : ∀ (a₁ a₂ a₃ : ℝ) (u₁ u₂ u₃ : Vec4),
      covDerivAlongVec4 g (a₁ • u₁ + a₂ • u₂ + a₃ • u₃) ℓ_H x₀ =
        a₁ • covDerivAlongVec4 g u₁ ℓ_H x₀ +
        a₂ • covDerivAlongVec4 g u₂ ℓ_H x₀ +
        a₃ • covDerivAlongVec4 g u₃ ℓ_H x₀ := by
    intro a₁ a₂ a₃ u₁ u₂ u₃
    ext σ
    unfold covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
      Fin.sum_univ_four]
    ring
  -- Vanishing of g(∇_{E_a} ℓ_H, E_b) via stationary_flow_preserves_hessian_lorentzGrad_fH
  have hB_zero : ∀ {a b : Vec3}, @inner ℝ Vec3 _ q a = 0 → @inner ℝ Vec3 _ q b = 0 →
      bilinForm4 (g x₀)
        (covDerivAlongVec4 g (fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q a)) ℓ_H x₀)
        (fderiv ℝ (ΦT s) (ι q) (fderiv ℝ ι q b)) = 0 := by
    intro a b hqa hqb
    rw [stationary_flow_preserves_hessian_lorentzGrad_fH hData s hq_Ω
          (fderiv ℝ ι q a) (fderiv ℝ ι q b)]
    exact horizon_second_fundamental_form_zero hData hq hqa hqb
  have hgeo_ℓ : covDerivAlongVec4 g ℓ₀ ℓ_H x₀ =
      (bilinForm4 (g x₀) (covDerivVec4 g ℓ_H ℓ_H x₀) L₀ /
        (∑ μ : Fin 4, pderiv4 μ f_H x₀ * L₀ μ)) • ℓ₀ :=
    (horizon_lorentzGrad_geodesic_and_orthog_hessian hData hx).2 L₀
      (by rw [hdf_L0]; exact one_ne_zero)
  let W_v : Vec4 := covDerivAlongVec4 g v ℓ_H x₀
  have hW_ℓ : bilinForm4 (g x₀) W_v ℓ₀ = 0 :=
    (horizon_lorentzGrad_geodesic_and_orthog_hessian hData hx).1 v hv
  have hW_E1 : bilinForm4 (g x₀) W_v E₁ = 0 := by
    dsimp only [W_v]
    conv_lhs => rw [hv_decomp]
    rw [hcov_lin, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        hB_zero hqe₁ hqe₁, hB_zero hqe₂ hqe₁, hgeo_ℓ, bilinForm4_smul_left, hℓ1]
    ring
  have hW_E2 : bilinForm4 (g x₀) W_v E₂ = 0 := by
    dsimp only [W_v]
    conv_lhs => rw [hv_decomp]
    rw [hcov_lin, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        hB_zero hqe₁ hqe₂, hB_zero hqe₂ hqe₂, hgeo_ℓ, bilinForm4_smul_left, hℓ2]
    ring
  have hW_col : W_v = bilinForm4 (g x₀) W_v L₀ • ℓ₀ := by
    have hd := hframe.2.1 W_v
    rw [hW_E1, hW_E2, hW_ℓ, zero_smul, zero_smul, zero_smul, zero_add, zero_add, add_zero] at hd
    exact hd
  have hpair_Lglob :
      ∑ μ : Fin 4, hajicekCov4 g f_H x₀ μ * v μ = bilinForm4 (g x₀) W_v L₀ := by
    rw [sum_hajicekCov4_mul_eq_bilinForm4]
    change bilinForm4 (g x₀) W_v (horizonTransverseGrad4 f_H x₀) = _
    conv_lhs => rw [hW_col]
    rw [bilinForm4_smul_left,
        bilinForm4_lorentzGrad4_horizonTransverseGrad4 hData.vacuum.lorentzian hx_reg, mul_one]
  rw [← hpair_Lglob] at hW_col
  exact hW_col

/-- Stationary isometry invariance of the Hájíček connection 1-form `hajicekCov4` restricted to
`T_x H = ker(df_H(x))` under `(ΦT s)_*`. -/
theorem stationary_flow_preserves_hajicekCov4_on_horizon
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (s : ℝ) {x : Vec4} (hx : x ∈ H) {v : Vec4}
    (hv : ∑ μ : Fin 4, pderiv4 μ f_H x * v μ = 0) :
    (∑ μ : Fin 4, hajicekCov4 g f_H (ΦT s x) μ * (fderiv ℝ (ΦT s) x v) μ) =
      ∑ μ : Fin 4, hajicekCov4 g f_H x μ * v μ := by
  have hOpen := hData.vacuum.isOpen_domain
  have hx_reg : x ∈ horizonRegDomain4 Ω f_H := horizon_subset_horizonRegDomain4 hData hx
  have hx_Ω : x ∈ Ω := hx_reg.1
  have hxs_H : ΦT s x ∈ H := by
    rw [hData.horizon_def] at hx ⊢
    exact ⟨hData.flow_mapsTo s hx.1, by rw [hData.fH_stationary s x hx.1, hx.2]⟩
  have hxs_Ω : ΦT s x ∈ Ω := hData.flow_mapsTo s hx_Ω
  have hLor_x := hData.vacuum.lorentzian x hx_Ω
  have hLor_xs := hData.vacuum.lorentzian (ΦT s x) hxs_Ω
  have hΦs_diff : DifferentiableAt ℝ (ΦT s) x :=
    ((stationary_flow_contDiffOn hData s).contDiffAt (hOpen.mem_nhds hx_Ω)).differentiableAt
      (by simp)
  have hvs_orth : ∑ μ : Fin 4, pderiv4 μ f_H (ΦT s x) * (fderiv ℝ (ΦT s) x v) μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_xs.isSymm hLor_xs.det_neg.ne,
        ← stationary_flow_preserves_lorentzGrad_fH hData s hx_Ω,
        bilinForm4_pullbackSym2_4_eq hΦs_diff,
        stationary_flow_isometry hData s x hx_Ω,
        bilinForm4_lorentzGrad4_left_gnj hLor_x.isSymm hLor_x.det_neg.ne]
    exact hv
  have hpair_L :
      bilinForm4 (g (ΦT s x))
        (lorentzGrad4 g f_H (ΦT s x))
        (fderiv ℝ (ΦT s) x (horizonTransverseGrad4 f_H x)) = 1 := by
    rw [← stationary_flow_preserves_lorentzGrad_fH hData s hx_Ω,
        bilinForm4_pullbackSym2_4_eq hΦs_diff,
        stationary_flow_isometry hData s x hx_Ω]
    exact bilinForm4_lorentzGrad4_horizonTransverseGrad4 hData.vacuum.lorentzian hx_reg
  calc (∑ μ : Fin 4, hajicekCov4 g f_H (ΦT s x) μ * (fderiv ℝ (ΦT s) x v) μ)
      = (∑ μ : Fin 4, hajicekCov4 g f_H (ΦT s x) μ * (fderiv ℝ (ΦT s) x v) μ) *
          bilinForm4 (g (ΦT s x))
            (lorentzGrad4 g f_H (ΦT s x))
            (fderiv ℝ (ΦT s) x (horizonTransverseGrad4 f_H x)) := by
          rw [hpair_L, mul_one]
    _ = bilinForm4 (g (ΦT s x))
          (covDerivAlongVec4 g (fderiv ℝ (ΦT s) x v) (lorentzGrad4 g f_H) (ΦT s x))
          (fderiv ℝ (ΦT s) x (horizonTransverseGrad4 f_H x)) := by
          rw [covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon hData hxs_H hvs_orth,
              bilinForm4_smul_left]
    _ = bilinForm4 (g x)
          (covDerivAlongVec4 g v (lorentzGrad4 g f_H) x)
          (horizonTransverseGrad4 f_H x) :=
          stationary_flow_preserves_hessian_lorentzGrad_fH hData s hx_Ω
            v (horizonTransverseGrad4 f_H x)
    _ = ∑ μ : Fin 4, hajicekCov4 g f_H x μ * v μ :=
          (sum_hajicekCov4_mul_eq_bilinForm4 g f_H x v).symm

/-- Exact Lie-commutation `[T, ℓ_H] = 0` on `Ω` derived from `ΦT`-invariance of `ℓ_H = lorentzGrad4 g f_H`. -/
lemma lieBracket4_stationary_lorentzGrad_eq_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {p : Vec4} (hp : p ∈ Ω) (σ : Fin 4) :
    fderiv ℝ (fun z => T z σ) p (lorentzGrad4 g f_H p) =
      fderiv ℝ (fun z => lorentzGrad4 g f_H z σ) p (T p) := by
  have hOpen := hData.vacuum.isOpen_domain
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  have hℓ_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ℓ_H z σ) Ω := by
    have hfn : (fun z => ℓ_H z σ) =
        fun z => ∑ ν : Fin 4, (g z)⁻¹ σ ν * pderiv4 ν f_H z := by ext z; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g σ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  -- Differentiate s ↦ ℓ_H (ΦT s p) σ at s = 0
  have hΦ_p_d : HasDerivAt (fun s : ℝ => ΦT s p) (T p) 0 := by
    refine hasDerivAt_vec4_of_coords fun μ => hData.flow_generator p hp μ
  have hrhs_d : HasDerivAt (fun s : ℝ => ℓ_H (ΦT s p) σ)
      (fderiv ℝ (fun z => ℓ_H z σ) p (T p)) 0 := by
    have hf : HasFDerivAt (fun z => ℓ_H z σ) (fderiv ℝ (fun z => ℓ_H z σ) p) (ΦT 0 p) := by
      rw [hData.flow_zero p hp]
      exact ((hℓ_c.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun s => ΦT s p) 0 hf hΦ_p_d
  -- Differentiate s ↦ (fderiv ℝ (ΦT s) p (ℓ_H p)) σ at s = 0 via mixed partials on ℝ × Ω
  let F : ℝ × Vec4 → ℝ := fun w => ΦT w.1 w.2 σ
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ Ω) :=
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hData.smooth_flow_T
  have hOpen_U : IsOpen ((Set.univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hOpen
  have h0p_U : ((0 : ℝ), p) ∈ (Set.univ : Set ℝ) ×ˢ Ω := ⟨trivial, hp⟩
  have hF_c2 : ContDiffAt ℝ 2 F ((0 : ℝ), p) :=
    (hF_sm.contDiffAt (hOpen_U.mem_nhds h0p_U)).of_le (by simp)
  have hsymm := hF_c2.isSymmSndFDerivAt (by norm_num)
    ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), ℓ_H p)
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ), p) :=
    (hF_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hds_lhs : ∀ s : ℝ,
      fderiv ℝ F (s, p) (0, ℓ_H p) = (fderiv ℝ (ΦT s) p (ℓ_H p)) σ := by
    intro s
    have hsp_U : (s, p) ∈ (Set.univ : Set ℝ) ×ˢ Ω := ⟨trivial, hp⟩
    have hdF : DifferentiableAt ℝ F (s, p) :=
      (hF_sm.contDiffAt (hOpen_U.mem_nhds hsp_U)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => (s, p + t • ℓ_H p))
        ((0 : ℝ), ℓ_H p) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => p + t • ℓ_H p) (ℓ_H p) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) p).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (ℓ_H p))
        dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
      exact (hasDerivAt_const (0 : ℝ) s).prodMk hlin
    have h1 : HasDerivAt (fun t : ℝ => F (s, p + t • ℓ_H p))
        (fderiv ℝ F (s, p) (0, ℓ_H p)) 0 := by
      have hf0 : HasFDerivAt F (fderiv ℝ F (s, p)) ((s, p + (0 : ℝ) • ℓ_H p)) := by
        simp only [zero_smul, add_zero]
        exact hdF.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun t => (s, p + t • ℓ_H p)) 0 hf0 hline
    have hΦs_d : DifferentiableAt ℝ (ΦT s) p :=
      ((stationary_flow_contDiffOn hData s).contDiffAt (hOpen.mem_nhds hp)).differentiableAt
        (by simp)
    have hlin2 : HasDerivAt (fun t : ℝ => p + t • ℓ_H p) (ℓ_H p) 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) p).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (ℓ_H p))
      dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
    have h2 : HasDerivAt (fun t : ℝ => ΦT s (p + t • ℓ_H p) σ)
        ((fderiv ℝ (ΦT s) p (ℓ_H p)) σ) 0 := by
      have hΦs0 : HasFDerivAt (ΦT s) (fderiv ℝ (ΦT s) p) (p + (0 : ℝ) • ℓ_H p) := by
        simp only [zero_smul, add_zero]
        exact hΦs_d.hasFDerivAt
      exact hasDerivAt_vec4_coord
        (HasFDerivAt.comp_hasDerivAt (f := fun t => p + t • ℓ_H p) 0 hΦs0 hlin2) σ
    exact h1.unique h2
  have hdt_ev : (fun t : ℝ => fderiv ℝ F (0, p + t • ℓ_H p) (1, 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => T (p + t • ℓ_H p) σ := by
    have hlin_c : Continuous (fun t : ℝ => p + t • ℓ_H p) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hlin_c.continuousAt.preimage_mem_nhds
      (hOpen.mem_nhds (by simpa using hp))] with t ht_Ω
    have h0t_U : ((0 : ℝ), p + t • ℓ_H p) ∈ (Set.univ : Set ℝ) ×ˢ Ω := ⟨trivial, ht_Ω⟩
    have hdF : DifferentiableAt ℝ F (0, p + t • ℓ_H p) :=
      (hF_sm.contDiffAt (hOpen_U.mem_nhds h0t_U)).differentiableAt (by simp)
    have hemb : HasDerivAt (fun s : ℝ => (s, p + t • ℓ_H p)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (p + t • ℓ_H p))
    have h1 : HasDerivAt (fun s : ℝ => F (s, p + t • ℓ_H p))
        (fderiv ℝ F (0, p + t • ℓ_H p) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p + t • ℓ_H p)) 0
        hdF.hasFDerivAt hemb
    exact h1.unique (hData.flow_generator (p + t • ℓ_H p) ht_Ω σ)
  have hlhs_2 : HasDerivAt (fun s : ℝ => fderiv ℝ F (s, p) (0, ℓ_H p))
      (fderiv ℝ (fderiv ℝ F) (0, p) (1, 0) (0, ℓ_H p)) 0 := by
    let ev0 : (ℝ × Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ℓ_H p)
    have hc1 : HasFDerivAt (fun w : ℝ × Vec4 => fderiv ℝ F w (0, ℓ_H p))
        (ev0.comp (fderiv ℝ (fderiv ℝ F) (0, p))) (0, p) :=
      ev0.hasFDerivAt.comp (0, p) hfd_d.hasFDerivAt
    have hemb : HasDerivAt (fun s : ℝ => (s, p)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p)
    exact HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p)) 0 hc1 hemb
  have hrhs_2 : HasDerivAt (fun t : ℝ => fderiv ℝ F (0, p + t • ℓ_H p) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (0, p) (0, ℓ_H p) (1, 0)) 0 := by
    let ev1 : (ℝ × Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))
    have hc1 : HasFDerivAt (fun w : ℝ × Vec4 => fderiv ℝ F w (1, 0))
        (ev1.comp (fderiv ℝ (fderiv ℝ F) (0, p))) ((0 : ℝ), p + (0 : ℝ) • ℓ_H p) := by
      simp only [zero_smul, add_zero]
      exact ev1.hasFDerivAt.comp (0, p) hfd_d.hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ => p + t • ℓ_H p) (ℓ_H p) 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) p).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (ℓ_H p))
      dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
    have hemb : HasDerivAt (fun t : ℝ => ((0 : ℝ), p + t • ℓ_H p))
        ((0 : ℝ), ℓ_H p) 0 :=
      (hasDerivAt_const (0 : ℝ) 0).prodMk hlin
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => ((0 : ℝ), p + t • ℓ_H p)) 0 hc1 hemb
  have hT_d : HasDerivAt (fun t : ℝ => T (p + t • ℓ_H p) σ)
      (fderiv ℝ (fun z => T z σ) p (ℓ_H p)) 0 := by
    have hTc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z σ) Ω :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hData.smooth_T
    have hf : HasFDerivAt (fun z => T z σ) (fderiv ℝ (fun z => T z σ) p)
        (p + (0 : ℝ) • ℓ_H p) := by
      simp only [zero_smul, add_zero]
      exact ((hTc.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ => p + t • ℓ_H p) (ℓ_H p) 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) p).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (ℓ_H p))
      dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => p + t • ℓ_H p) 0 hf hlin
  have heq_T : fderiv ℝ (fderiv ℝ F) (0, p) (0, ℓ_H p) (1, 0) =
      fderiv ℝ (fun z => T z σ) p (ℓ_H p) :=
    (hrhs_2.congr_of_eventuallyEq hdt_ev.symm).unique hT_d
  have hfn_eq : (fun s : ℝ => fderiv ℝ F (s, p) (0, ℓ_H p)) =
      fun s : ℝ => ℓ_H (ΦT s p) σ := by
    ext s
    rw [hds_lhs s, stationary_flow_preserves_lorentzGrad_fH hData s hp]
  rw [hfn_eq] at hlhs_2
  have heq_ℓ : fderiv ℝ (fderiv ℝ F) (0, p) (1, 0) (0, ℓ_H p) =
      fderiv ℝ (fun z => ℓ_H z σ) p (T p) :=
    hlhs_2.unique hrhs_d
  exact heq_T.symm.trans (hsymm.symm.trans heq_ℓ)

/-- Universal Hájíček formula for `sectionGeneratorAccel4` and `sectionSurfaceGravity3` on any
smooth spacelike transverse horizon section `ι' : Vec3 → Vec4` whose slicing-normalized generator
is collinear with `lorentzGrad4 g f_H` along `unitSphere2`:
1. `sectionCollinearityFactor3 g T f_H ι'` is `C^∞` on an open neighborhood of `unitSphere2` and
   nowhere vanishing on `unitSphere2`, with `n₀(q) = c_gen(q) • ℓ_H(ι'(q))`;
2. `sectionGeneratorAccel4 g T ι' q = (sectionSurfaceGravity3 g T ι' q) • sectionGeneratorVec4 g T ι' q`;
3. `sectionSurfaceGravity3 g T ι' q = (∑ μ, hajicekCov4 g f_H (ι' q) μ * n₀(q)^μ) - (fderiv ℝ c_gen q u_s(q)) / c_gen(q)`. -/
theorem sectionGeneratorAccel4_and_surfaceGravity_of_collinear
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {ι' : Vec3 → Vec4}
    (hι'_sm : ContDiff ℝ (⊤ : ℕ∞) ι')
    (hι'_maps : MapsTo ι' unitSphere2 H)
    (hι'_space : ∀ q ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι' q)) (fderiv ℝ ι' q u))
    (hι'_trans : ∀ q ∈ unitSphere2,
      T (ι' q) ∉ (fderiv ℝ ι' q) '' {u : Vec3 | @inner ℝ Vec3 _ q u = 0})
    (hι'_col : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι' q = c • lorentzGrad4 g f_H (ι' q)) :
    let c_gen : Vec3 → ℝ := sectionCollinearityFactor3 g T f_H ι'
    (∃ W_reg : Set Vec3,
      IsOpen W_reg ∧
      unitSphere2 ⊆ W_reg ∧
      (∀ z ∈ W_reg, c_gen z ≠ 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c_gen W_reg ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (sectionSurfaceGravity3 g T ι') W_reg) ∧
    (∀ q ∈ unitSphere2,
      c_gen q ≠ 0 ∧
      sectionGeneratorVec4 g T ι' q = c_gen q • lorentzGrad4 g f_H (ι' q) ∧
      sectionGeneratorAccel4 g T ι' q =
        (sectionSurfaceGravity3 g T ι' q) • sectionGeneratorVec4 g T ι' q ∧
      sectionSurfaceGravity3 g T ι' q =
        (∑ μ : Fin 4, hajicekCov4 g f_H (ι' q) μ * sectionGeneratorVec4 g T ι' q μ) -
          (fderiv ℝ c_gen q (sectionShiftParam3 g T ι' q)) / c_gen q) := by
  intro c_gen
  have hOpen := hData.vacuum.isOpen_domain
  have hOpen_reg : IsOpen (horizonRegDomain4 Ω f_H) :=
    isOpen_horizonRegDomain4 hOpen hData.smooth_fH
  have hOpen_pre_reg : IsOpen (ι' ⁻¹' (horizonRegDomain4 Ω f_H)) :=
    hOpen_reg.preimage hι'_sm.continuous
  have hdet_cont : ContinuousOn (fun z : Vec3 => (sectionGramMat3 g ι' z).det)
      (ι' ⁻¹' (horizonRegDomain4 Ω f_H)) :=
    ((contDiffOn_sectionGramMat3_det_hia hData.vacuum.smooth hι'_sm).mono
      (fun _ hz => hz.1)).continuousOn
  let W₀ : Set Vec3 :=
    {z ∈ ι' ⁻¹' (horizonRegDomain4 Ω f_H) | (sectionGramMat3 g ι' z).det ≠ 0}
  have hOpen_W₀ : IsOpen W₀ :=
    hdet_cont.isOpen_inter_preimage hOpen_pre_reg isOpen_compl_singleton
  have hS2_W₀ : unitSphere2 ⊆ W₀ := by
    intro q hq
    have hq_reg : ι' q ∈ horizonRegDomain4 Ω f_H :=
      horizon_subset_horizonRegDomain4 hData (hι'_maps hq)
    have hLor_q := hData.vacuum.lorentzian (ι' q) hq_reg.1
    exact ⟨hq_reg, (sectionGramMat3_det_pos hq hLor_q.isSymm (hι'_space q hq)).ne'⟩
  have hdfι' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι') :=
    hι'_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hus_sm₀ : ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftParam3 g T ι') W₀ :=
    contDiffOn_sectionShiftParam3 (U₃ := W₀)
      (fun _ hz => hz.1.1) (fun _ hz => hz.2)
      hData.vacuum.smooth hData.smooth_T hι'_sm
  have hn_sm₀ : ContDiffOn ℝ (⊤ : ℕ∞) (sectionGeneratorVec4 g T ι') W₀ :=
    (hData.smooth_T.comp hι'_sm.contDiffOn (fun _ (hz : _ ∈ W₀) => hz.1.1)).sub
      (hdfι'.contDiffOn.clm_apply hus_sm₀)
  have hL_comp₀ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => horizonTransverseGrad4 f_H (ι' z)) W₀ :=
    (contDiffOn_horizonTransverseGrad4 hOpen hData.smooth_fH).comp hι'_sm.contDiffOn
      (fun _ (hz : _ ∈ W₀) => hz.1)
  have hc_sm₀ : ContDiffOn ℝ (⊤ : ℕ∞) c_gen W₀ := by
    dsimp [c_gen]
    unfold sectionCollinearityFactor3 bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have hg_c := (hData.vacuum.smooth μ ν).comp hι'_sm.contDiffOn
      (fun _ (hz : _ ∈ W₀) => hz.1.1)
    exact (hg_c.mul ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hn_sm₀)).mul
      ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hL_comp₀)
  have hn_ne_S2 : ∀ q ∈ unitSphere2, sectionGeneratorVec4 g T ι' q ≠ 0 := by
    intro q hq
    have hLor_q := hData.vacuum.lorentzian (ι' q) (hS2_W₀ hq).1.1
    exact (sectionGeneratorVec4_orthog_and_ne_zero hq hLor_q.isSymm
      (hι'_space q hq) (hι'_trans q hq)).2.2
  have hc_col_S2 : ∀ q ∈ unitSphere2,
      c_gen q ≠ 0 ∧ sectionGeneratorVec4 g T ι' q = c_gen q • lorentzGrad4 g f_H (ι' q) := by
    intro q hq
    rcases hι'_col q hq with ⟨c₀, hc₀_ne, hn_eq⟩
    have hq_reg : ι' q ∈ horizonRegDomain4 Ω f_H := (hS2_W₀ hq).1
    have hval : c_gen q = c₀ := by
      dsimp [c_gen, sectionCollinearityFactor3]
      rw [hn_eq, bilinForm4_smul_left,
          bilinForm4_lorentzGrad4_horizonTransverseGrad4 hData.vacuum.lorentzian hq_reg, mul_one]
    rw [hval]
    exact ⟨hc₀_ne, hn_eq⟩
  let W₁ : Set Vec3 := {z ∈ W₀ | sectionGeneratorVec4 g T ι' z ≠ 0}
  have hOpen_W₁ : IsOpen W₁ :=
    hn_sm₀.continuousOn.isOpen_inter_preimage hOpen_W₀ isOpen_compl_singleton
  let W_reg : Set Vec3 := {z ∈ W₁ | c_gen z ≠ 0}
  have hOpen_W : IsOpen W_reg :=
    (hc_sm₀.mono (fun _ hz => hz.1)).continuousOn.isOpen_inter_preimage hOpen_W₁ isOpen_compl_singleton
  have hS2_W : unitSphere2 ⊆ W_reg := fun q hq =>
    ⟨⟨hS2_W₀ hq, hn_ne_S2 q hq⟩, (hc_col_S2 q hq).1⟩
  have hW_sub₀ : W_reg ⊆ W₀ := fun _ hz => hz.1.1
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  -- Smoothness of sectionGeneratorAccel4 and sectionSurfaceGravity3 on W_reg
  have hacc_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionGeneratorAccel4 g T ι') W_reg := by
    rw [contDiffOn_euclidean]
    intro σ
    have hTσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => T x σ) Ω :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hData.smooth_T
    have hdfTσ : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun x : Vec4 => T x σ)) Ω :=
      hTσ_sm.fderiv_of_isOpen hOpen (by simp)
    have ht1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => fderiv ℝ (fun x : Vec4 => T x σ) (ι' z) (sectionGeneratorVec4 g T ι' z))
        W_reg :=
      (hdfTσ.comp hι'_sm.contDiffOn (fun _ (hz : _ ∈ W_reg) => hz.1.1.1.1)).clm_apply
        (hn_sm₀.mono hW_sub₀)
    have hnσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ) W₀ :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hn_sm₀
    have hdfnσ : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ)) W₀ :=
      hnσ_sm.fderiv_of_isOpen hOpen_W₀ (by simp)
    have ht2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ) z
          (sectionShiftParam3 g T ι' z)) W_reg :=
      (hdfnσ.mono hW_sub₀).clm_apply (hus_sm₀.mono hW_sub₀)
    have ht3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => ∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (ι' z) σ μ ν * sectionGeneratorVec4 g T ι' z μ *
            sectionGeneratorVec4 g T ι' z ν) W_reg := by
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
      have hΓ := (contDiffOn_christoffel4 hOpen hData.vacuum.smooth hdet_g σ μ ν).comp
        hι'_sm.contDiffOn (fun _ (hz : _ ∈ W_reg) => hz.1.1.1.1)
      have hnμ := ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hn_sm₀).mono hW_sub₀
      have hnν := ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hn_sm₀).mono hW_sub₀
      exact (hΓ.mul hnμ).mul hnν
    exact (ht1.sub ht2).add ht3
  have hα_sm : ContDiffOn ℝ (⊤ : ℕ∞) (sectionSurfaceGravity3 g T ι') W_reg := by
    have hn_W : ContDiffOn ℝ (⊤ : ℕ∞) (sectionGeneratorVec4 g T ι') W_reg := hn_sm₀.mono hW_sub₀
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => @inner ℝ Vec4 _ (sectionGeneratorVec4 g T ι' z)
          (sectionGeneratorAccel4 g T ι' z)) W_reg :=
      hn_W.inner ℝ hacc_sm
    have hden : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec3 => @inner ℝ Vec4 _ (sectionGeneratorVec4 g T ι' z)
          (sectionGeneratorVec4 g T ι' z)) W_reg :=
      hn_W.inner ℝ hn_W
    have hden_ne : ∀ z ∈ W_reg,
        @inner ℝ Vec4 _ (sectionGeneratorVec4 g T ι' z) (sectionGeneratorVec4 g T ι' z) ≠ 0 := by
      intro z hz
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz.1.2)
    refine (hnum.div hden hden_ne).congr fun z _ => ?_
    change @inner ℝ Vec4 _ (sectionGeneratorVec4 g T ι' z) (sectionGeneratorAccel4 g T ι' z) /
        ‖sectionGeneratorVec4 g T ι' z‖ ^ 2 =
      @inner ℝ Vec4 _ (sectionGeneratorVec4 g T ι' z) (sectionGeneratorAccel4 g T ι' z) /
        @inner ℝ Vec4 _ (sectionGeneratorVec4 g T ι' z) (sectionGeneratorVec4 g T ι' z)
    rw [real_inner_self_eq_norm_sq]
  refine ⟨⟨W_reg, hOpen_W, hS2_W, fun _ hz => hz.2, hc_sm₀.mono hW_sub₀, hα_sm⟩, ?_⟩
  -- Pointwise formula on unitSphere2
  intro q hq
  rcases hc_col_S2 q hq with ⟨hcq_ne, hnq_col⟩
  have hq_W₀ : q ∈ W₀ := hS2_W₀ hq
  have hp_H : ι' q ∈ H := hι'_maps hq
  have hp_Ω : ι' q ∈ Ω := hq_W₀.1.1
  have hLor_q := hData.vacuum.lorentzian (ι' q) hp_Ω
  let p : Vec4 := ι' q
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  let n0 : Vec4 := sectionGeneratorVec4 g T ι' q
  let us : Vec3 := sectionShiftParam3 g T ι' q
  have hqus : @inner ℝ Vec3 _ q us = 0 :=
    (sectionGeneratorVec4_orthog_and_ne_zero hq hLor_q.isSymm
      (hι'_space q hq) (hι'_trans q hq)).1
  -- Evaluate fderiv ℝ (fun w => sectionGeneratorVec4 g T ι' w σ) q us along unitSphere2 curve β
  let β : ℝ → Vec3 := fun s => (Real.sqrt (1 + s ^ 2 * ‖us‖ ^ 2))⁻¹ • (q + s • us)
  have hβ_0 : β 0 = q := by simp [β]
  have hβ_S2 : ∀ s : ℝ, β s ∈ unitSphere2 := by
    intro s
    have hpos : 0 < 1 + s ^ 2 * ‖us‖ ^ 2 := by positivity
    have hsq : ‖q + s • us‖ ^ 2 = 1 + s ^ 2 * ‖us‖ ^ 2 := by
      have hq1 : ‖q‖ = 1 := hq
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, hqus,
          show @inner ℝ Vec3 _ us q = 0 by rw [real_inner_comm, hqus],
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hq1]
      ring
    have hnorm : ‖q + s • us‖ = Real.sqrt (1 + s ^ 2 * ‖us‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    change ‖β s‖ = 1
    dsimp only [β]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hpos), hnorm,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
  have hβ_deriv : HasDerivAt β us 0 := by
    have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖us‖ ^ 2) 0 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (‖us‖ ^ 2)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add h1
      dsimp only [id_eq] at h2
      convert h2 using 1; ring
    have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * ‖us‖ ^ 2)) 0 0 := by
      have hs := hpoly.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * ‖us‖ ^ 2) ≠ 0)
      convert hs using 1; ring
    have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * ‖us‖ ^ 2))⁻¹) 0 0 := by
      have hi := hsqrt.inv (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖us‖ ^ 2) ≠ 0)
      convert hi using 1; ring
    have hlin : HasDerivAt (fun s : ℝ => q + s • us) us 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const us)
      dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
    have hsm := hinv.smul hlin
    change HasDerivAt β
      ((Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖us‖ ^ 2))⁻¹ • us + (0 : ℝ) • (q + (0 : ℝ) • us)) 0 at hsm
    have hval : ((Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖us‖ ^ 2))⁻¹ • us +
        (0 : ℝ) • (q + (0 : ℝ) • us)) = us := by simp
    rwa [hval] at hsm
  have hℓ_sm : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => ℓ_H z σ) Ω := by
    intro σ
    have hfn : (fun z : Vec4 => ℓ_H z σ) =
        fun z => ∑ ν : Fin 4, (g z)⁻¹ σ ν * pderiv4 ν f_H z := by ext z; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g σ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  have hdn_us : ∀ σ : Fin 4,
      fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ) q us =
        (fderiv ℝ c_gen q us) * ℓ_H p σ +
          c_gen q * fderiv ℝ (fun z : Vec4 => ℓ_H z σ) p (fderiv ℝ ι' q us) := by
    intro σ
    have hnσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ) W₀ :=
      (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hn_sm₀
    have h1 : HasDerivAt (fun s : ℝ => sectionGeneratorVec4 g T ι' (β s) σ)
        (fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ) q us) 0 := by
      have hf : HasFDerivAt (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ)
          (fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι' w σ) q) (β 0) := by
        rw [hβ_0]
        exact ((hnσ_sm.contDiffAt (hOpen_W₀.mem_nhds hq_W₀)).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := β) 0 hf hβ_deriv
    have hc_β : HasDerivAt (fun s : ℝ => c_gen (β s)) (fderiv ℝ c_gen q us) 0 := by
      have hf : HasFDerivAt c_gen (fderiv ℝ c_gen q) (β 0) := by
        rw [hβ_0]
        exact ((hc_sm₀.contDiffAt (hOpen_W₀.mem_nhds hq_W₀)).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := β) 0 hf hβ_deriv
    have hι_β : HasDerivAt (fun s : ℝ => ι' (β s)) (fderiv ℝ ι' q us) 0 := by
      have hf : HasFDerivAt ι' (fderiv ℝ ι' q) (β 0) := by
        rw [hβ_0]; exact (hι'_sm.differentiable (by simp) q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := β) 0 hf hβ_deriv
    have hℓ_β : HasDerivAt (fun s : ℝ => ℓ_H (ι' (β s)) σ)
        (fderiv ℝ (fun z : Vec4 => ℓ_H z σ) p (fderiv ℝ ι' q us)) 0 := by
      have hf : HasFDerivAt (fun z : Vec4 => ℓ_H z σ)
          (fderiv ℝ (fun z : Vec4 => ℓ_H z σ) p) (ι' (β 0)) := by
        rw [hβ_0]
        exact (((hℓ_sm σ).contDiffAt (hOpen.mem_nhds hp_Ω)).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s => ι' (β s)) 0 hf hι_β
    have hmul := hc_β.fun_mul hℓ_β
    rw [hβ_0] at hmul
    have hfn_eq : (fun s : ℝ => sectionGeneratorVec4 g T ι' (β s) σ) =
        fun s : ℝ => c_gen (β s) * ℓ_H (ι' (β s)) σ := by
      ext s
      rw [(hc_col_S2 (β s) (hβ_S2 s)).2]
      rfl
    rw [hfn_eq] at h1
    exact h1.unique hmul
  -- Combine with [T, ℓ_H] = 0 and covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon
  have hn0_orth : ∑ μ : Fin 4, pderiv4 μ f_H p * n0 μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_q.isSymm hLor_q.det_neg.ne n0]
    change bilinForm4 (g p) (ℓ_H p) (sectionGeneratorVec4 g T ι' q) = 0
    rw [hnq_col, bilinForm4_smul_right]
    have hnull : bilinForm4 (g p) (ℓ_H p) (ℓ_H p) = gradNormSq4 g f_H p := by
      rw [bilinForm4_lorentzGrad4_left_gnj hLor_q.isSymm hLor_q.det_neg.ne (ℓ_H p)]
      dsimp only [ℓ_H, lorentzGrad4, gradNormSq4]
      simp only [WithLp.equiv_symm_apply]
      have hginv_symm : ∀ μ ν : Fin 4, (g p)⁻¹ ν μ = (g p)⁻¹ μ ν := fun μ ν => by
        have hs := hLor_q.isSymm.inv
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hs μ) ν
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hginv_symm μ ν]; ring
    rw [hnull, hData.fH_null p hp_H, mul_zero]
  let κ_q : ℝ :=
    (∑ μ : Fin 4, hajicekCov4 g f_H p μ * n0 μ) - (fderiv ℝ c_gen q us) / c_gen q
  have hacc_eq : sectionGeneratorAccel4 g T ι' q = κ_q • n0 := by
    have hcov_eq := covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon hData hp_H hn0_orth
    ext σ
    unfold sectionGeneratorAccel4
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
    have hdT_n : fderiv ℝ (fun z => T z σ) p n0 =
        c_gen q * fderiv ℝ (fun z => ℓ_H z σ) p (T p) := by
      dsimp only [n0]
      rw [hnq_col, map_smul, smul_eq_mul, lieBracket4_stationary_lorentzGrad_eq_zero hData hp_Ω σ]
    have hdℓ_lin : fderiv ℝ (fun z => ℓ_H z σ) p (T p) -
        fderiv ℝ (fun z => ℓ_H z σ) p (fderiv ℝ ι' q us) =
        fderiv ℝ (fun z => ℓ_H z σ) p n0 := by
      rw [← map_sub]; rfl
    have hdf_n0 : fderiv ℝ (fun z => ℓ_H z σ) p n0 =
        ∑ μ : Fin 4, n0 μ * pderiv4 μ (fun z => ℓ_H z σ) p :=
      fderiv_apply_eq_sum_pderiv4_hia n0
    have hcov_σ := congr_arg (fun v : Vec4 => v σ) hcov_eq
    unfold covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant at hcov_σ
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul] at hcov_σ
    have hΓ_n0 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g p σ μ ν * n0 μ * n0 ν) =
          c_gen q * ∑ μ : Fin 4, n0 μ * ∑ ν : Fin 4, christoffel4 g p σ μ ν * ℓ_H p ν := by
      have hn0_ν : ∀ ν : Fin 4, n0 ν = c_gen q * ℓ_H p ν := fun ν => by
        dsimp only [n0, ℓ_H, p]; rw [hnq_col]; rfl
      conv_lhs =>
        arg 2; ext μ; arg 2; ext ν; rw [hn0_ν ν]
      simp only [Fin.sum_univ_four]; ring
    change fderiv ℝ (fun z => T z σ) p n0 -
        fderiv ℝ (fun w => sectionGeneratorVec4 g T ι' w σ) q us +
        (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g p σ μ ν * n0 μ * n0 ν) = κ_q * n0 σ
    rw [hdT_n, hdn_us σ, hΓ_n0]
    have hcomb :
        c_gen q * fderiv ℝ (fun z => ℓ_H z σ) p (T p) -
          (fderiv ℝ c_gen q us * ℓ_H p σ +
            c_gen q * fderiv ℝ (fun z => ℓ_H z σ) p (fderiv ℝ ι' q us)) +
          c_gen q * (∑ μ : Fin 4, n0 μ * ∑ ν : Fin 4, christoffel4 g p σ μ ν * ℓ_H p ν) =
        c_gen q * (∑ μ : Fin 4, n0 μ *
          (pderiv4 μ (fun z => ℓ_H z σ) p + ∑ ν : Fin 4, christoffel4 g p σ μ ν * ℓ_H p ν)) -
          fderiv ℝ c_gen q us * ℓ_H p σ := by
      have hl := hdℓ_lin.trans hdf_n0
      have h1 : fderiv ℝ (fun z => ℓ_H z σ) p (T p) =
          fderiv ℝ (fun z => ℓ_H z σ) p (fderiv ℝ ι' q us) +
            ∑ μ : Fin 4, n0 μ * pderiv4 μ (fun z => ℓ_H z σ) p := by linarith
      rw [h1]
      simp only [Fin.sum_univ_four]; ring
    rw [hcomb]
    dsimp only [ℓ_H, p]
    rw [hcov_σ]
    have hn0_σ : n0 σ = c_gen q * lorentzGrad4 g f_H (ι' q) σ := by
      dsimp only [n0]; rw [hnq_col]; rfl
    rw [hn0_σ]
    dsimp only [κ_q, p]
    field_simp [hcq_ne]
  have hsg_eq : sectionSurfaceGravity3 g T ι' q = κ_q := by
    unfold sectionSurfaceGravity3
    change (@inner ℝ Vec4 _ n0 (sectionGeneratorAccel4 g T ι' q)) / ‖n0‖ ^ 2 = κ_q
    rw [hacc_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn_ne_S2 q hq)))]
  refine ⟨hcq_ne, hnq_col, ?_, hsg_eq⟩
  rw [hsg_eq]; exact hacc_eq

/-- Frobenius tangency: the Lie bracket `[X, Y]` of two smooth vector fields annihilated by `df_H`
on `horizonRegDomain4 Ω f_H` is also annihilated by `df_H`. -/
private lemma horizon_tangent_lieBracket4_orthog
    {Ω : Set Vec4} (hOpen : IsOpen Ω) {f_H : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f_H Ω)
    {X Y : VecField4}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (horizonRegDomain4 Ω f_H))
    (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y (horizonRegDomain4 Ω f_H))
    (hX_orth : ∀ x ∈ horizonRegDomain4 Ω f_H, ∑ μ : Fin 4, pderiv4 μ f_H x * X x μ = 0)
    (hY_orth : ∀ x ∈ horizonRegDomain4 Ω f_H, ∑ μ : Fin 4, pderiv4 μ f_H x * Y x μ = 0)
    {p₀ : Vec4} (hp₀ : p₀ ∈ horizonRegDomain4 Ω f_H) :
    ∑ μ : Fin 4, pderiv4 μ f_H p₀ * (lieBracket4 X Y p₀) μ = 0 := by
  let W := horizonRegDomain4 Ω f_H
  have hOpen_W : IsOpen W := isOpen_horizonRegDomain4 hOpen hf
  have hpf_d : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 μ f_H) p₀ := fun μ =>
    (((contDiffOn_iterPderiv4 hOpen hf [μ]).contDiffAt (hOpen.mem_nhds hp₀.1)).differentiableAt
      (by simp))
  have hXd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => X z μ) p₀ := fun μ =>
    ((((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hX).contDiffAt
      (hOpen_W.mem_nhds hp₀)).differentiableAt (by simp))
  have hYd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => Y z μ) p₀ := fun μ =>
    ((((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hY).contDiffAt
      (hOpen_W.mem_nhds hp₀)).differentiableAt (by simp))
  have hzero_deriv : ∀ (A : VecField4) (v : Vec4),
      (∀ μ : Fin 4, DifferentiableAt ℝ (fun z => A z μ) p₀) →
      (∀ x ∈ W, ∑ μ : Fin 4, pderiv4 μ f_H x * A x μ = 0) →
      ∑ ν : Fin 4, v ν *
        (∑ μ : Fin 4,
          (pderiv4 ν (pderiv4 μ f_H) p₀ * A p₀ μ +
           pderiv4 μ f_H p₀ * pderiv4 ν (fun z => A z μ) p₀)) = 0 := by
    intro A v hAd hA_zero
    let φ : Vec4 → ℝ := fun z => ∑ μ : Fin 4, pderiv4 μ f_H z * A z μ
    have hφ_ev : φ =ᶠ[𝓝 p₀] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen_W.mem_nhds hp₀] with z hz using hA_zero z hz
    have hf0 : fderiv ℝ φ p₀ v = 0 := by
      rw [hφ_ev.fderiv_eq]; simp
    rw [fderiv_apply_eq_sum_pderiv4_hia v] at hf0
    have hp_φ : ∀ ν : Fin 4,
        pderiv4 ν φ p₀ =
          ∑ μ : Fin 4,
            (pderiv4 ν (pderiv4 μ f_H) p₀ * A p₀ μ +
             pderiv4 μ f_H p₀ * pderiv4 ν (fun z => A z μ) p₀) := by
      intro ν
      have hsum_hd : HasFDerivAt φ
          (∑ μ : Fin 4, (fderiv ℝ (fun z => pderiv4 μ f_H z * A z μ) p₀)) p₀ := by
        have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 4))) fun μ _ =>
          ((hpf_d μ).fun_mul (hAd μ)).hasFDerivAt
        simpa [φ, Finset.sum_fn] using hs
      unfold pderiv4
      rw [hsum_hd.fderiv, _root_.sum_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hm := ((hpf_d μ).hasFDerivAt.mul (hAd μ).hasFDerivAt).fderiv
      change fderiv ℝ ((pderiv4 μ f_H) * (fun z => A z μ)) p₀ (basisVec4 ν) = _
      rw [hm]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      unfold pderiv4
      ring
    simp_rw [hp_φ] at hf0
    exact hf0
  have h1 := hzero_deriv Y (X p₀) hYd hY_orth
  have h2 := hzero_deriv X (Y p₀) hXd hX_orth
  have hcomm : ∀ ν μ : Fin 4,
      pderiv4 ν (pderiv4 μ f_H) p₀ = pderiv4 μ (pderiv4 ν f_H) p₀ :=
    fun ν μ => pderiv4_comm_of_contDiffOn hOpen hf hp₀.1 ν μ
  unfold lieBracket4
  simp only [WithLp.equiv_symm_apply, Fin.sum_univ_four] at h1 h2 ⊢
  rw [hcomm 1 0, hcomm 2 0, hcomm 3 0, hcomm 2 1, hcomm 3 1, hcomm 3 2] at h1 h2
  linarith only [h1, h2]

/-- Curvature commutator of `lorentzGrad4 g f_H` along any two horizon-tangent vector fields
`X, Y` (`df_H(X) = df_H(Y) = 0` on `horizonRegDomain4 Ω f_H`) equals the 2-form curl of
`hajicekCov4` times `ℓ_H`. -/
private lemma covDerivVec4_comm_lorentzGrad_on_horizon_eq_curl
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {X Y : VecField4}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (horizonRegDomain4 Ω f_H))
    (hY : ContDiffOn ℝ (⊤ : ℕ∞) Y (horizonRegDomain4 Ω f_H))
    (hX_orth : ∀ x ∈ horizonRegDomain4 Ω f_H, ∑ μ : Fin 4, pderiv4 μ f_H x * X x μ = 0)
    (hY_orth : ∀ x ∈ horizonRegDomain4 Ω f_H, ∑ μ : Fin 4, pderiv4 μ f_H x * Y x μ = 0)
    {p₀ : Vec4} (hp₀ : p₀ ∈ H) :
    let ℓ_H := lorentzGrad4 g f_H
    covDerivVec4 g X (covDerivVec4 g Y ℓ_H) p₀ -
      covDerivVec4 g Y (covDerivVec4 g X ℓ_H) p₀ -
      covDerivVec4 g (lieBracket4 X Y) ℓ_H p₀ =
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
       pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) * X p₀ μ * Y p₀ ν) • ℓ_H p₀ := by
  intro ℓ_H
  have hOpen := hData.vacuum.isOpen_domain
  let W := horizonRegDomain4 Ω f_H
  have hOpen_W : IsOpen W := isOpen_horizonRegDomain4 hOpen hData.smooth_fH
  have hp₀_W : p₀ ∈ W := horizon_subset_horizonRegDomain4 hData hp₀
  have hW_sub : W ⊆ Ω := fun _ hz => hz.1
  have hdet_g : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  have hℓ_c : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ℓ_H x σ) Ω := by
    intro σ
    have hfn : (fun x => ℓ_H x σ) =
        fun x => ∑ ν : Fin 4, (g x)⁻¹ σ ν * pderiv4 ν f_H x := by ext x; rfl
    rw [hfn]
    exact ContDiffOn.sum fun ν _ =>
      (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_g σ ν).mul
        (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
  have hA_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => hajicekCov4 g f_H z μ) W :=
    fun μ => contDiffOn_hajicekCov4 hData.vacuum hData.smooth_fH μ
  -- Differentiate covDerivVec4 g B ℓ_H along A(p₀) ∈ ker(df_H(p₀)) using horizon vanishing
  have hcov_step : ∀ (A B : VecField4),
      ContDiffOn ℝ (⊤ : ℕ∞) B W →
      (∀ x ∈ W, ∑ μ : Fin 4, pderiv4 μ f_H x * A x μ = 0) →
      (∀ x ∈ W, ∑ μ : Fin 4, pderiv4 μ f_H x * B x μ = 0) →
      covDerivVec4 g A (covDerivVec4 g B ℓ_H) p₀ =
        (fderiv ℝ (fun z => ∑ ν : Fin 4, hajicekCov4 g f_H z ν * B z ν) p₀ (A p₀) +
         (∑ μ : Fin 4, hajicekCov4 g f_H p₀ μ * A p₀ μ) *
         (∑ ν : Fin 4, hajicekCov4 g f_H p₀ ν * B p₀ ν)) • ℓ_H p₀ := by
    intro A B hB hA_o hB_o
    let ω_B : Vec4 → ℝ := fun z => ∑ ν : Fin 4, hajicekCov4 g f_H z ν * B z ν
    have hωB_sm : ContDiffOn ℝ (⊤ : ℕ∞) ω_B W :=
      ContDiffOn.sum fun ν _ =>
        (hA_sm ν).mul ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hB)
    let Δ_B : VecField4 := fun z => covDerivVec4 g B ℓ_H z - ω_B z • ℓ_H z
    have hΔB_sm : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Δ_B z σ) W := by
      intro σ
      have hcov_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec4 g B ℓ_H z σ) W := by
        have hfn : (fun z => covDerivVec4 g B ℓ_H z σ) =
            fun z => ∑ μ : Fin 4, B z μ *
              (pderiv4 μ (fun w => ℓ_H w σ) z + ∑ ν : Fin 4, christoffel4 g z σ μ ν * ℓ_H z ν) := by
          ext z; rfl
        rw [hfn]
        refine ContDiffOn.sum fun μ _ => ?_
        have hBμ := (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hB
        have hdℓ := (contDiffOn_iterPderiv4 hOpen (hℓ_c σ) [μ]).mono hW_sub
        have hΓs : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z => ∑ ν : Fin 4, christoffel4 g z σ μ ν * ℓ_H z ν) W :=
          ContDiffOn.sum fun ν _ =>
            ((contDiffOn_christoffel4 hOpen hData.vacuum.smooth hdet_g σ μ ν).mono hW_sub).mul
              ((hℓ_c ν).mono hW_sub)
        exact hBμ.mul (hdℓ.add hΓs)
      have hfn2 : (fun z => Δ_B z σ) = fun z => covDerivVec4 g B ℓ_H z σ - ω_B z * ℓ_H z σ := by
        ext z; rfl
      rw [hfn2]
      exact hcov_sm.sub (hωB_sm.mul ((hℓ_c σ).mono hW_sub))
    have hΔB_zero_H : ∀ z ∈ H ∩ W, Δ_B z = 0 := by
      intro z ⟨hzH, hzW⟩
      dsimp only [Δ_B, ω_B, covDerivVec4]
      rw [covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon hData hzH (hB_o z hzW), sub_self]
    have hΔB_p₀ : Δ_B p₀ = 0 := hΔB_zero_H p₀ ⟨hp₀, hp₀_W⟩
    have hdf_ΔB : ∀ σ : Fin 4, fderiv ℝ (fun z => Δ_B z σ) p₀ (A p₀) = 0 := by
      intro σ
      exact fderiv_eq_zero_of_zero_on_horizon_and_orthog hData hp₀
        (((hΔB_sm σ).contDiffAt (hOpen_W.mem_nhds hp₀_W)).differentiableAt (by simp))
        (hOpen_W.mem_nhds hp₀_W)
        (fun z hz => by rw [hΔB_zero_H z hz]; simp)
        (hA_o p₀ hp₀_W)
    have hcov_A : covDerivAlongVec4 g (A p₀) ℓ_H p₀ =
        (∑ μ : Fin 4, hajicekCov4 g f_H p₀ μ * A p₀ μ) • ℓ_H p₀ :=
      covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon hData hp₀ (hA_o p₀ hp₀_W)
    have hωB_d : DifferentiableAt ℝ ω_B p₀ :=
      (hωB_sm.contDiffAt (hOpen_W.mem_nhds hp₀_W)).differentiableAt (by simp)
    have hℓ_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => ℓ_H z σ) p₀ := fun σ =>
      (((hℓ_c σ).contDiffAt (hOpen.mem_nhds hp₀_W.1)).differentiableAt (by simp))
    have hcov_B_eq : ∀ (z : Vec4) (α : Fin 4),
        covDerivVec4 g B ℓ_H z α = Δ_B z α + ω_B z * ℓ_H z α := by
      intro z α; dsimp [Δ_B]; change covDerivVec4 g B ℓ_H z α =
        (covDerivVec4 g B ℓ_H z α - ω_B z * ℓ_H z α) + ω_B z * ℓ_H z α; ring
    ext σ
    have hdf_B_σ :
        (∑ μ : Fin 4, A p₀ μ * pderiv4 μ (fun z => covDerivVec4 g B ℓ_H z σ) p₀) =
          fderiv ℝ (fun z => covDerivVec4 g B ℓ_H z σ) p₀ (A p₀) :=
      (fderiv_apply_eq_sum_pderiv4_hia (A p₀)).symm
    have hdf_prod :
        fderiv ℝ (fun z => covDerivVec4 g B ℓ_H z σ) p₀ (A p₀) =
          (fderiv ℝ ω_B p₀ (A p₀)) * ℓ_H p₀ σ +
          ω_B p₀ * (∑ μ : Fin 4, A p₀ μ * pderiv4 μ (fun z => ℓ_H z σ) p₀) := by
      have hfn : (fun z => covDerivVec4 g B ℓ_H z σ) =
          fun z => Δ_B z σ + ω_B z * ℓ_H z σ := by ext z; exact hcov_B_eq z σ
      rw [hfn]
      have hd1 : DifferentiableAt ℝ (fun z => Δ_B z σ) p₀ :=
        (((hΔB_sm σ).contDiffAt (hOpen_W.mem_nhds hp₀_W)).differentiableAt (by simp))
      have hd2 : DifferentiableAt ℝ (fun z => ω_B z * ℓ_H z σ) p₀ := hωB_d.fun_mul (hℓ_d σ)
      have hadd := (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
      change fderiv ℝ ((fun z => Δ_B z σ) + (fun z => ω_B z * ℓ_H z σ)) p₀ (A p₀) = _
      rw [hadd, _root_.add_apply, hdf_ΔB σ, zero_add]
      have hmul := (hωB_d.hasFDerivAt.mul (hℓ_d σ).hasFDerivAt).fderiv
      change fderiv ℝ (ω_B * (fun z => ℓ_H z σ)) p₀ (A p₀) = _
      rw [hmul]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [fderiv_apply_eq_sum_pderiv4_hia (A p₀)]
      ring
    have hcov_A_σ := congr_arg (fun v : Vec4 => v σ) hcov_A
    unfold covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant at hcov_A_σ
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul] at hcov_A_σ
    change covDerivAlongVec4 g (A p₀) (covDerivVec4 g B ℓ_H) p₀ σ = _
    unfold covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
    have hsplit_sum :
        (∑ μ : Fin 4, A p₀ μ *
          (pderiv4 μ (fun z => covDerivVec4 g B ℓ_H z σ) p₀ +
           ∑ ν : Fin 4, christoffel4 g p₀ σ μ ν * covDerivVec4 g B ℓ_H p₀ ν)) =
        (∑ μ : Fin 4, A p₀ μ * pderiv4 μ (fun z => covDerivVec4 g B ℓ_H z σ) p₀) +
        ω_B p₀ * (∑ μ : Fin 4, A p₀ μ * ∑ ν : Fin 4, christoffel4 g p₀ σ μ ν * ℓ_H p₀ ν) := by
      have hB_p0 : ∀ ν : Fin 4, covDerivVec4 g B ℓ_H p₀ ν = ω_B p₀ * ℓ_H p₀ ν := by
        intro ν; rw [hcov_B_eq p₀ ν, hΔB_p₀]; simp
      simp_rw [hB_p0]
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_sum, hdf_B_σ, hdf_prod]
    have hjoin :
        fderiv ℝ ω_B p₀ (A p₀) * ℓ_H p₀ σ +
          ω_B p₀ * (∑ μ : Fin 4, A p₀ μ * pderiv4 μ (fun z => ℓ_H z σ) p₀) +
          ω_B p₀ * (∑ μ : Fin 4, A p₀ μ * ∑ ν : Fin 4, christoffel4 g p₀ σ μ ν * ℓ_H p₀ ν) =
        fderiv ℝ ω_B p₀ (A p₀) * ℓ_H p₀ σ +
          ω_B p₀ * (∑ μ : Fin 4, A p₀ μ *
            (pderiv4 μ (fun z => ℓ_H z σ) p₀ +
             ∑ ν : Fin 4, christoffel4 g p₀ σ μ ν * ℓ_H p₀ ν)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hjoin, hcov_A_σ]
    dsimp only [ω_B]; ring
  have hXY := hcov_step X Y hY hX_orth hY_orth
  have hYX := hcov_step Y X hX hY_orth hX_orth
  have hbr_orth := horizon_tangent_lieBracket4_orthog hOpen hData.smooth_fH
    hX hY hX_orth hY_orth hp₀_W
  have hbr : covDerivVec4 g (lieBracket4 X Y) ℓ_H p₀ =
      (∑ μ : Fin 4, hajicekCov4 g f_H p₀ μ * (lieBracket4 X Y p₀) μ) • ℓ_H p₀ :=
    covDerivAlongVec4_lorentzGrad_eq_hajicek_on_horizon hData hp₀ hbr_orth
  rw [hXY, hYX, hbr, ← sub_smul, ← sub_smul]
  congr 1
  -- Expand Cartan exterior derivative identity for ω = hajicekCov4 g f_H
  have hAd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => hajicekCov4 g f_H z ν) p₀ := fun ν =>
    (((hA_sm ν).contDiffAt (hOpen_W.mem_nhds hp₀_W)).differentiableAt (by simp))
  have hXd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => X z ν) p₀ := fun ν =>
    ((((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hX).contDiffAt
      (hOpen_W.mem_nhds hp₀_W)).differentiableAt (by simp))
  have hYd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => Y z ν) p₀ := fun ν =>
    ((((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) ν)).clm_apply hY).contDiffAt
      (hOpen_W.mem_nhds hp₀_W)).differentiableAt (by simp))
  have hcartan : ∀ (U V : VecField4),
      (∀ ν : Fin 4, DifferentiableAt ℝ (fun z => V z ν) p₀) →
      fderiv ℝ (fun z => ∑ ν : Fin 4, hajicekCov4 g f_H z ν * V z ν) p₀ (U p₀) =
        ∑ μ : Fin 4, U p₀ μ *
          ∑ ν : Fin 4,
            (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ * V p₀ ν +
             hajicekCov4 g f_H p₀ ν * pderiv4 μ (fun z => V z ν) p₀) := by
    intro U V hVd
    rw [fderiv_apply_eq_sum_pderiv4_hia (U p₀)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    have hsum_hd : HasFDerivAt (fun z => ∑ ν : Fin 4, hajicekCov4 g f_H z ν * V z ν)
        (∑ ν : Fin 4, fderiv ℝ (fun z => hajicekCov4 g f_H z ν * V z ν) p₀) p₀ := by
      have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 4))) fun ν _ =>
        ((hAd ν).fun_mul (hVd ν)).hasFDerivAt
      simpa [Finset.sum_fn] using hs
    unfold pderiv4
    rw [hsum_hd.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hm := ((hAd ν).hasFDerivAt.mul (hVd ν).hasFDerivAt).fderiv
    change fderiv ℝ ((fun z => hajicekCov4 g f_H z ν) * (fun z => V z ν)) p₀ (basisVec4 μ) = _
    rw [hm]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hcartan X Y hYd, hcartan Y X hXd]
  unfold lieBracket4
  simp only [WithLp.equiv_symm_apply, Fin.sum_univ_four]
  ring

/-- **Pure-Vacuum Horizon Ricci Curl Identity**:
At every `q₀ ∈ unitSphere2` and for every `u ∈ T_{q₀} S²`, the pure-vacuum Einstein equation
`Ric(ℓ_H(ι q₀), dι_{q₀} u) = 0` forces the 2-form curl `d(hajicekCov4)(ℓ_H(ι q₀), dι_{q₀} u) = 0`. -/
theorem pure_vacuum_hajicek_curl_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q₀ : Vec3} (hq₀ : q₀ ∈ unitSphere2)
    {u : Vec3} (hqu : @inner ℝ Vec3 _ q₀ u = 0) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) (ι q₀) -
       pderiv4 ν (fun z => hajicekCov4 g f_H z μ) (ι q₀)) *
      (lorentzGrad4 g f_H (ι q₀)) μ * (fderiv ℝ ι q₀ u) ν = 0 := by
  have hOpen := hData.vacuum.isOpen_domain
  let p₀ : Vec4 := ι q₀
  have hp₀_H : p₀ ∈ H := hData.section_mapsTo hq₀
  have hp₀_W : p₀ ∈ horizonRegDomain4 Ω f_H := horizon_subset_horizonRegDomain4 hData hp₀_H
  have hp₀_Ω : p₀ ∈ Ω := hp₀_W.1
  have hLor₀ := hData.vacuum.lorentzian p₀ hp₀_Ω
  have hSymm_Ω : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
  have hdet_Ω : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
  let W := horizonRegDomain4 Ω f_H
  have hOpen_W : IsOpen W := isOpen_horizonRegDomain4 hOpen hData.smooth_fH
  have hW_sub : W ⊆ Ω := fun _ hz => hz.1
  let ℓ_H : VecField4 := lorentzGrad4 g f_H
  let ℓ₀ : Vec4 := ℓ_H p₀
  -- Prove curl(ℓ₀, E₁) = 0 for the first vector E₁ of ANY orthonormal frame (e₁, e₂) of T_{q₀} S²
  have hframe_curl : ∀ {e₁ e₂ : Vec3},
      @inner ℝ Vec3 _ q₀ e₁ = 0 →
      @inner ℝ Vec3 _ q₀ e₂ = 0 →
      quadForm4 (g p₀) (fderiv ℝ ι q₀ e₁) = 1 →
      quadForm4 (g p₀) (fderiv ℝ ι q₀ e₂) = 1 →
      bilinForm4 (g p₀) (fderiv ℝ ι q₀ e₁) (fderiv ℝ ι q₀ e₂) = 0 →
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
         pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) *
        ℓ₀ μ * (fderiv ℝ ι q₀ e₁) ν = 0 := by
    intro e₁ e₂ hqe₁ hqe₂ hn₁ hn₂ h₁₂
    rcases exists_horizon_null_orthonormal_frame hData 0 hq₀ hqe₁ hqe₂ hn₁ hn₂ h₁₂ with
      ⟨L₀, hE1_0, hE2_0, hE12_0, hℓ_null_0, hL_null_0, hℓL_0, hℓ1_0, hℓ2_0, hL1_0, hL2_0, _⟩
    have hΦ0_eq : ΦT 0 p₀ = p₀ := hData.flow_zero p₀ hp₀_Ω
    have hΦ0_id : fderiv ℝ (ΦT 0) p₀ = ContinuousLinearMap.id ℝ Vec4 := by
      have hev : ΦT 0 =ᶠ[𝓝 p₀] id := by
        filter_upwards [hOpen.mem_nhds hp₀_Ω] with z hz using hData.flow_zero z hz
      rw [hev.fderiv_eq, fderiv_id]
    let E₁ : Vec4 := fderiv ℝ ι q₀ e₁
    let E₂ : Vec4 := fderiv ℝ ι q₀ e₂
    change quadForm4 (g (ΦT 0 p₀)) (ℓ_H (ΦT 0 p₀)) = 0 at hℓ_null_0
    change quadForm4 (g (ΦT 0 p₀)) L₀ = 0 at hL_null_0
    change bilinForm4 (g (ΦT 0 p₀)) (ℓ_H (ΦT 0 p₀)) L₀ = 1 at hℓL_0
    change bilinForm4 (g (ΦT 0 p₀)) (ℓ_H (ΦT 0 p₀)) (fderiv ℝ (ΦT 0) p₀ E₁) = 0 at hℓ1_0
    change bilinForm4 (g (ΦT 0 p₀)) (ℓ_H (ΦT 0 p₀)) (fderiv ℝ (ΦT 0) p₀ E₂) = 0 at hℓ2_0
    change bilinForm4 (g (ΦT 0 p₀)) L₀ (fderiv ℝ (ΦT 0) p₀ E₁) = 0 at hL1_0
    change bilinForm4 (g (ΦT 0 p₀)) L₀ (fderiv ℝ (ΦT 0) p₀ E₂) = 0 at hL2_0
    rw [hΦ0_eq] at hℓ_null_0 hL_null_0 hℓL_0 hℓ1_0 hℓ2_0 hL1_0 hL2_0
    rw [hΦ0_id] at hℓ1_0 hℓ2_0 hL1_0 hL2_0
    simp only [ContinuousLinearMap.id_apply] at hℓ1_0 hℓ2_0 hL1_0 hL2_0
    have hinv_entry := (null_orthonormal_frame_inv_metric_and_ricci_null hData.vacuum hp₀_Ω
      hn₁ hn₂ h₁₂ hℓ_null_0 hL_null_0 hℓL_0 hℓ1_0 hℓ2_0 hL1_0 hL2_0).1
    have hsymm_R := riemann4_algebraic_symmetries hOpen hData.vacuum.smooth hSymm_Ω hdet_Ω hp₀_Ω
    -- Project vector fields onto ker(df_H) on W = horizonRegDomain4 Ω f_H
    let L_glob := horizonTransverseGrad4 f_H
    have hLglob_sm := contDiffOn_horizonTransverseGrad4 hOpen hData.smooth_fH
    have hℓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_H Ω := by
      rw [contDiffOn_euclidean]; intro σ
      have hfn : (fun z => (ℓ_H z).ofLp σ) =
          fun z => ∑ ν : Fin 4, (g z)⁻¹ σ ν * pderiv4 ν f_H z := by ext z; rfl
      rw [hfn]
      exact ContDiffOn.sum fun ν _ =>
        (contDiffOn_matrix4_inv hData.vacuum.smooth hdet_Ω σ ν).mul
          (contDiffOn_iterPderiv4 hOpen hData.smooth_fH [ν])
    let projH : VecField4 → VecField4 :=
      fun V x => V x - (∑ μ : Fin 4, pderiv4 μ f_H x * V x μ) • L_glob x
    have hproj_sm : ∀ {V : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) V W →
        ContDiffOn ℝ (⊤ : ℕ∞) (projH V) W := by
      intro V hV
      have hdfV : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ μ : Fin 4, pderiv4 μ f_H x * V x μ) W :=
        ContDiffOn.sum fun μ _ =>
          ((contDiffOn_iterPderiv4 hOpen hData.smooth_fH [μ]).mono hW_sub).mul
            ((contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hV)
      exact hV.sub (hdfV.smul hLglob_sm)
    have hproj_orth : ∀ (V : VecField4), ∀ x ∈ W,
        ∑ μ : Fin 4, pderiv4 μ f_H x * (projH V x) μ = 0 := by
      intro V x hx
      have hdfL := dfH_horizonTransverseGrad4 hx
      dsimp only [projH]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc ∑ μ : Fin 4, pderiv4 μ f_H x *
              (V x μ - (∑ ν : Fin 4, pderiv4 ν f_H x * V x ν) * L_glob x μ)
          = (∑ μ : Fin 4, pderiv4 μ f_H x * V x μ) -
              (∑ ν : Fin 4, pderiv4 ν f_H x * V x ν) *
              (∑ μ : Fin 4, pderiv4 μ f_H x * L_glob x μ) := by
            simp only [Fin.sum_univ_four]; ring
        _ = 0 := by dsimp [L_glob]; rw [hdfL, mul_one, sub_self]
    let X₁ : VecField4 := projH (fun _ => E₁)
    let X₂ : VecField4 := projH (fun _ => E₂)
    let X_ℓ : VecField4 := projH ℓ_H
    have hX₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) X₁ W := hproj_sm contDiffOn_const
    have hX₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) X₂ W := hproj_sm contDiffOn_const
    have hXℓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) X_ℓ W := hproj_sm (hℓ_sm.mono hW_sub)
    have hX₁_p0 : X₁ p₀ = E₁ := by
      have hdf0 : ∑ μ : Fin 4, pderiv4 μ f_H p₀ * E₁ μ = 0 := by
        rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne E₁]; exact hℓ1_0
      dsimp [X₁, projH]; rw [hdf0, zero_smul, sub_zero]
    have hX₂_p0 : X₂ p₀ = E₂ := by
      have hdf0 : ∑ μ : Fin 4, pderiv4 μ f_H p₀ * E₂ μ = 0 := by
        rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne E₂]; exact hℓ2_0
      dsimp [X₂, projH]; rw [hdf0, zero_smul, sub_zero]
    have hXℓ_p0 : X_ℓ p₀ = ℓ₀ := by
      have hdf0 : ∑ μ : Fin 4, pderiv4 μ f_H p₀ * ℓ₀ μ = 0 := by
        rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne ℓ₀]
        exact hℓ_null_0
      dsimp [X_ℓ, projH, ℓ₀]; rw [hdf0, zero_smul, sub_zero]
    -- Helper relating bilinForm4 (g p₀) Z (commutator X Y ℓ_H) to riemannLow4
    have hcomm_low : ∀ (X Y : VecField4) (Z : Vec4),
        ContDiffOn ℝ (⊤ : ℕ∞) X W →
        ContDiffOn ℝ (⊤ : ℕ∞) Y W →
        bilinForm4 (g p₀) Z
          (covDerivVec4 g X (covDerivVec4 g Y ℓ_H) p₀ -
           covDerivVec4 g Y (covDerivVec4 g X ℓ_H) p₀ -
           covDerivVec4 g (lieBracket4 X Y) ℓ_H p₀) =
        ∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          riemannLow4 g p₀ τ ρ μ ν * Z τ * ℓ₀ ρ * X p₀ μ * Y p₀ ν := by
      intro X Y Z hX hY
      have hriem : ∀ σ : Fin 4,
          (covDerivVec4 g X (covDerivVec4 g Y ℓ_H) p₀ -
           covDerivVec4 g Y (covDerivVec4 g X ℓ_H) p₀ -
           covDerivVec4 g (lieBracket4 X Y) ℓ_H p₀) σ =
          ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            riemann4 g p₀ σ ρ μ ν * ℓ₀ ρ * X p₀ μ * Y p₀ ν :=
        fun σ => covDerivVec4_comm_eq_riemann4 hOpen_W
          (fun a b => (hData.vacuum.smooth a b).mono hW_sub)
          hX hY (hℓ_sm.mono hW_sub) (fun z hz => hdet_Ω z hz.1) hp₀_W σ
      unfold bilinForm4 riemannLow4
      simp_rw [hriem]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
      ring
    -- Term 2 vanishes: R(E₂, ℓ₀, E₂, E₁) = 0
    have hTerm2 :
        ∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          riemannLow4 g p₀ τ ρ μ ν * E₂ τ * ℓ₀ ρ * E₂ μ * E₁ ν = 0 := by
      have hc := hcomm_low X₂ X₁ E₂ hX₂_sm hX₁_sm
      rw [hX₂_p0, hX₁_p0,
          covDerivVec4_comm_lorentzGrad_on_horizon_eq_curl hData hX₂_sm hX₁_sm
            (hproj_orth _) (hproj_orth _) hp₀_H,
          bilinForm4_smul_right,
          bilinForm4_symm hLor₀.isSymm E₂ ℓ₀, hℓ2_0, mul_zero] at hc
      exact hc.symm
    -- Term 3 equals curl(ℓ₀, E₁): R(L₀, ℓ₀, ℓ₀, E₁) = curl(ℓ₀, E₁)
    have hTerm3 :
        (∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          riemannLow4 g p₀ τ ρ μ ν * L₀ τ * ℓ₀ ρ * ℓ₀ μ * E₁ ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
           pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) * ℓ₀ μ * E₁ ν := by
      have hc := hcomm_low X_ℓ X₁ L₀ hXℓ_sm hX₁_sm
      rw [covDerivVec4_comm_lorentzGrad_on_horizon_eq_curl hData hXℓ_sm hX₁_sm
            (hproj_orth _) (hproj_orth _) hp₀_H,
          hXℓ_p0, hX₁_p0,
          bilinForm4_smul_right,
          bilinForm4_symm hLor₀.isSymm L₀ ℓ₀, hℓL_0, mul_one] at hc
      exact hc.symm
    -- Expand 0 = Ric(ℓ₀, E₁) in the null-orthonormal frame (E₁, E₂, ℓ₀, L₀)
    have hR_inv : ∀ σ ρ μ ν : Fin 4,
        riemann4 g p₀ σ ρ μ ν = ∑ τ : Fin 4, (g p₀)⁻¹ σ τ * riemannLow4 g p₀ τ ρ μ ν := by
      intro σ ρ μ ν
      unfold riemannLow4
      have hmul_inv : (g p₀)⁻¹ * g p₀ = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLor₀.det_neg.ne)
      calc riemann4 g p₀ σ ρ μ ν
          = ∑ lam : Fin 4, ((g p₀)⁻¹ * g p₀) σ lam * riemann4 g p₀ lam ρ μ ν := by
            rw [hmul_inv]; simp [Matrix.one_apply]
        _ = ∑ τ : Fin 4, (g p₀)⁻¹ σ τ * ∑ lam : Fin 4, g p₀ τ lam * riemann4 g p₀ lam ρ μ ν := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    have hric0 : ∑ ρ : Fin 4, ∑ ν : Fin 4, ricci4 g p₀ ρ ν * ℓ₀ ρ * E₁ ν = 0 := by
      convert Finset.sum_const_zero with ρ _
      convert Finset.sum_const_zero with ν _
      rw [hData.vacuum.ricci_zero p₀ hp₀_Ω ρ ν, zero_mul, zero_mul]
    unfold ricci4 Coordinate.ricci at hric0
    simp_rw [hR_inv, hinv_entry] at hric0
    -- Term 1 (E₁ * E₁) vanishes by skew-symmetry in last two indices (μ, ν)
    have hTerm1 :
        ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          E₁ σ * E₁ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν = 0 := by
      convert Finset.sum_const_zero with ρ _
      have hinner :
          (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            E₁ σ * E₁ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) =
          -(∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            E₁ σ * E₁ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hsymm_R.2.1 τ ρ ν σ]; ring
      linarith
    -- Term 4 (L₀ σ * ℓ₀ τ) vanishes by skew-symmetry in first two indices (τ, ρ)
    have hTerm4 :
        ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν = 0 := by
      have hreord :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) =
          (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
            L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      rw [hreord]
      convert Finset.sum_const_zero with ν _
      convert Finset.sum_const_zero with σ _
      have hinner :
          (∑ ρ : Fin 4, ∑ τ : Fin 4,
            L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) =
          -(∑ ρ : Fin 4, ∑ τ : Fin 4,
            L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hsymm_R.2.2.1 ρ τ σ ν]; ring
      linarith
    have hreord_quad : ∀ (A B : Vec4),
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          A σ * B τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) =
        (∑ τ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          riemannLow4 g p₀ τ ρ μ ν * B τ * ℓ₀ ρ * A μ * E₁ ν) := by
      intro A B
      have hc1 : ∀ ρ : Fin 4,
          (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            A σ * B τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) =
          (∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            riemannLow4 g p₀ τ ρ μ ν * B τ * ℓ₀ ρ * A μ * E₁ ν) := by
        intro ρ
        have ha : ∀ ν : Fin 4,
            (∑ σ : Fin 4, ∑ τ : Fin 4,
              A σ * B τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) =
            (∑ τ : Fin 4, ∑ μ : Fin 4,
              riemannLow4 g p₀ τ ρ μ ν * B τ * ℓ₀ ρ * A μ * E₁ ν) := by
          intro ν
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun μ _ => ?_
          ring
        simp_rw [ha]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_comm
      simp_rw [hc1]
      exact Finset.sum_comm
    have hTerm2_reord := hreord_quad E₂ E₂
    have hTerm3_reord := hreord_quad ℓ₀ L₀
    have hsplit :
        (∑ ρ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, ∑ τ : Fin 4,
            (E₁ σ * E₁ τ + E₂ σ * E₂ τ + ℓ₀ σ * L₀ τ + L₀ σ * ℓ₀ τ) *
              riemannLow4 g p₀ τ ρ σ ν) * ℓ₀ ρ * E₁ ν) =
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          E₁ σ * E₁ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) +
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          E₂ σ * E₂ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) +
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          ℓ₀ σ * L₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) +
        (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          L₀ σ * ℓ₀ τ * riemannLow4 g p₀ τ ρ σ ν * ℓ₀ ρ * E₁ ν) := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    rw [hsplit, hTerm1, hTerm2_reord, hTerm2, hTerm3_reord, hTerm3, hTerm4] at hric0
    linarith
  -- Extend from an orthonormal basis (e₁, e₂) of T_{q₀} S² to arbitrary u ∈ T_{q₀} S²
  rcases exists_section_orthonormal_frame hData hq₀ with
    ⟨e₁, e₂, hqe₁, hqe₂, hn₁, hn₂, h₁₂⟩
  have hc₁ : ∑ μ : Fin 4, ∑ ν : Fin 4,
      (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
       pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) *
      ℓ₀ μ * (fderiv ℝ ι q₀ e₁) ν = 0 :=
    hframe_curl hqe₁ hqe₂ hn₁ hn₂ h₁₂
  have hc₂ : ∑ μ : Fin 4, ∑ ν : Fin 4,
      (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
       pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) *
      ℓ₀ μ * (fderiv ℝ ι q₀ e₂) ν = 0 :=
    hframe_curl hqe₂ hqe₁ hn₂ hn₁ (by rw [bilinForm4_symm hLor₀.isSymm]; exact h₁₂)
  have hlin_ind : ∀ a₁ a₂ : ℝ, a₁ • e₁ + a₂ • e₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro a₁ a₂ h0
    have hpush := congr_arg (fderiv ℝ ι q₀) h0
    rw [map_add, map_smul, map_smul, map_zero] at hpush
    have hb1 := congr_arg (fun w => bilinForm4 (g p₀) w (fderiv ℝ ι q₀ e₁)) hpush
    have hb2 := congr_arg (fun w => bilinForm4 (g p₀) w (fderiv ℝ ι q₀ e₂)) hpush
    have hz1 : bilinForm4 (g p₀) 0 (fderiv ℝ ι q₀ e₁) = 0 := by unfold bilinForm4; simp
    have hz2 : bilinForm4 (g p₀) 0 (fderiv ℝ ι q₀ e₂) = 0 := by unfold bilinForm4; simp
    rw [bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left, hz1] at hb1
    rw [bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left, hz2] at hb2
    change a₁ * quadForm4 (g p₀) (fderiv ℝ ι q₀ e₁) +
      a₂ * bilinForm4 (g p₀) (fderiv ℝ ι q₀ e₂) (fderiv ℝ ι q₀ e₁) = 0 at hb1
    change a₁ * bilinForm4 (g p₀) (fderiv ℝ ι q₀ e₁) (fderiv ℝ ι q₀ e₂) +
      a₂ * quadForm4 (g p₀) (fderiv ℝ ι q₀ e₂) = 0 at hb2
    rw [hn₁, bilinForm4_symm hLor₀.isSymm (fderiv ℝ ι q₀ e₂), h₁₂] at hb1
    rw [h₁₂, hn₂] at hb2
    exact ⟨by linarith, by linarith⟩
  rcases tangent_vec3_mem_span_of_lin_indep hq₀ hqe₁ hqe₂ hqu hlin_ind with ⟨a₁, a₂, hu_eq⟩
  rw [hu_eq, map_add, map_smul, map_smul]
  have hlin_comb :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
         pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) *
        ℓ₀ μ * (a₁ • fderiv ℝ ι q₀ e₁ + a₂ • fderiv ℝ ι q₀ e₂) ν) =
      a₁ * (∑ μ : Fin 4, ∑ ν : Fin 4,
        (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
         pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) *
        ℓ₀ μ * (fderiv ℝ ι q₀ e₁) ν) +
      a₂ * (∑ μ : Fin 4, ∑ ν : Fin 4,
        (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) p₀ -
         pderiv4 ν (fun z => hajicekCov4 g f_H z μ) p₀) *
        ℓ₀ μ * (fderiv ℝ ι q₀ e₂) ν) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  dsimp only [p₀, ℓ₀, ℓ_H] at hc₁ hc₂ hlin_comb
  rw [hlin_comb, hc₁, hc₂]; ring

/-- Universal 2D pullback curl identity for a smooth 1-form `A` along `Ψ : ℝ × ℝ → Vec4`. -/
private lemma pullback_oneForm_curl_identity
    {W : Set Vec4} (hOpen_W : IsOpen W)
    {A : Vec4 → Fin 4 → ℝ} (hA : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ) W)
    {Ψ : ℝ × ℝ → Vec4} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hΨ_mem : ∀ p : ℝ × ℝ, Ψ p ∈ W)
    (a₀ b₀ : ℝ) :
    let Ψ_a : ℝ × ℝ → Vec4 := fun p => fderiv ℝ Ψ p (1, 0)
    let Ψ_b : ℝ × ℝ → Vec4 := fun p => fderiv ℝ Ψ p (0, 1)
    HasDerivAt (fun a : ℝ => ∑ ν : Fin 4, A (Ψ (a, b₀)) ν * Ψ_b (a, b₀) ν)
      ((∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 μ (fun z => A z ν) (Ψ (a₀, b₀)) * Ψ_a (a₀, b₀) μ * Ψ_b (a₀, b₀) ν) +
       (∑ ν : Fin 4, A (Ψ (a₀, b₀)) ν *
          (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (1, 0) (0, 1)) ν)) a₀ ∧
    HasDerivAt (fun b : ℝ => ∑ μ : Fin 4, A (Ψ (a₀, b)) μ * Ψ_a (a₀, b) μ)
      ((∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 ν (fun z => A z μ) (Ψ (a₀, b₀)) * Ψ_a (a₀, b₀) μ * Ψ_b (a₀, b₀) ν) +
       (∑ μ : Fin 4, A (Ψ (a₀, b₀)) μ *
          (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (0, 1) (1, 0)) μ)) b₀ ∧
    (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (0, 1) (1, 0)) := by
  intro Ψ_a Ψ_b
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ (a₀, b₀) :=
    (hΨ.contDiffAt).of_le (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (0, 1) (1, 0) :=
    hΨ_c2.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hdfΨ_d : DifferentiableAt ℝ (fderiv ℝ Ψ) (a₀, b₀) :=
    (hΨ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (a₀, b₀)
  have hemb_a : HasDerivAt (fun a : ℝ => (a, b₀)) ((1 : ℝ), (0 : ℝ)) a₀ :=
    (hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ b₀)
  have hemb_b : HasDerivAt (fun b : ℝ => (a₀, b)) ((0 : ℝ), (1 : ℝ)) b₀ :=
    (hasDerivAt_const b₀ a₀).prodMk (hasDerivAt_id b₀)
  have hΨ_da : HasDerivAt (fun a : ℝ => Ψ (a, b₀)) (Ψ_a (a₀, b₀)) a₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun a => (a, b₀)) a₀
      (hΨ.differentiable (by simp) (a₀, b₀)).hasFDerivAt hemb_a
  have hΨ_db : HasDerivAt (fun b : ℝ => Ψ (a₀, b)) (Ψ_b (a₀, b₀)) b₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun b => (a₀, b)) b₀
      (hΨ.differentiable (by simp) (a₀, b₀)).hasFDerivAt hemb_b
  let ev01 : (ℝ × ℝ →L[ℝ] Vec4) →L[ℝ] Vec4 :=
    ContinuousLinearMap.apply ℝ Vec4 ((0 : ℝ), (1 : ℝ))
  let ev10 : (ℝ × ℝ →L[ℝ] Vec4) →L[ℝ] Vec4 :=
    ContinuousLinearMap.apply ℝ Vec4 ((1 : ℝ), (0 : ℝ))
  have hΨb_da : HasDerivAt (fun a : ℝ => Ψ_b (a, b₀))
      (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (1, 0) (0, 1)) a₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun a => (a, b₀)) a₀
      (ev01.hasFDerivAt.comp (a₀, b₀) hdfΨ_d.hasFDerivAt) hemb_a
  have hΨa_db : HasDerivAt (fun b : ℝ => Ψ_a (a₀, b))
      (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (0, 1) (1, 0)) b₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun b => (a₀, b)) b₀
      (ev10.hasFDerivAt.comp (a₀, b₀) hdfΨ_d.hasFDerivAt) hemb_b
  have hAd : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => A z α) (Ψ (a₀, b₀)) := fun α =>
    (((hA α).contDiffAt (hOpen_W.mem_nhds (hΨ_mem (a₀, b₀)))).differentiableAt (by simp))
  -- First derivative wrt a at a₀
  have hda_sum :
      HasDerivAt (fun a : ℝ => ∑ ν : Fin 4, A (Ψ (a, b₀)) ν * Ψ_b (a, b₀) ν)
        ((∑ μ : Fin 4, ∑ ν : Fin 4,
            pderiv4 μ (fun z => A z ν) (Ψ (a₀, b₀)) * Ψ_a (a₀, b₀) μ * Ψ_b (a₀, b₀) ν) +
         (∑ ν : Fin 4, A (Ψ (a₀, b₀)) ν *
            (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (1, 0) (0, 1)) ν)) a₀ := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 4))) fun ν _ => by
      have hA_a : HasDerivAt (fun a : ℝ => A (Ψ (a, b₀)) ν)
          (fderiv ℝ (fun z => A z ν) (Ψ (a₀, b₀)) (Ψ_a (a₀, b₀))) a₀ :=
        HasFDerivAt.comp_hasDerivAt (f := fun a => Ψ (a, b₀)) a₀ (hAd ν).hasFDerivAt hΨ_da
      exact hA_a.fun_mul (hasDerivAt_vec4_coord hΨb_da ν)
    have hfn : (∑ ν : Fin 4, fun a : ℝ => A (Ψ (a, b₀)) ν * Ψ_b (a, b₀) ν) =
        fun a : ℝ => ∑ ν : Fin 4, A (Ψ (a, b₀)) ν * Ψ_b (a, b₀) ν := by
      ext a; simp [Finset.sum_apply]
    rw [hfn] at hs
    refine hs.congr_deriv ?_
    simp_rw [fderiv_apply_eq_sum_pderiv4_hia (Ψ_a (a₀, b₀))]
    simp only [Fin.sum_univ_four]; ring
  -- Second derivative wrt b at b₀
  have hdb_sum :
      HasDerivAt (fun b : ℝ => ∑ μ : Fin 4, A (Ψ (a₀, b)) μ * Ψ_a (a₀, b) μ)
        ((∑ μ : Fin 4, ∑ ν : Fin 4,
            pderiv4 ν (fun z => A z μ) (Ψ (a₀, b₀)) * Ψ_a (a₀, b₀) μ * Ψ_b (a₀, b₀) ν) +
         (∑ μ : Fin 4, A (Ψ (a₀, b₀)) μ *
            (fderiv ℝ (fderiv ℝ Ψ) (a₀, b₀) (0, 1) (1, 0)) μ)) b₀ := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 4))) fun μ _ => by
      have hA_b : HasDerivAt (fun b : ℝ => A (Ψ (a₀, b)) μ)
          (fderiv ℝ (fun z => A z μ) (Ψ (a₀, b₀)) (Ψ_b (a₀, b₀))) b₀ :=
        HasFDerivAt.comp_hasDerivAt (f := fun b => Ψ (a₀, b)) b₀ (hAd μ).hasFDerivAt hΨ_db
      exact hA_b.fun_mul (hasDerivAt_vec4_coord hΨa_db μ)
    have hfn : (∑ μ : Fin 4, fun b : ℝ => A (Ψ (a₀, b)) μ * Ψ_a (a₀, b) μ) =
        fun b : ℝ => ∑ μ : Fin 4, A (Ψ (a₀, b)) μ * Ψ_a (a₀, b) μ := by
      ext b; simp [Finset.sum_apply]
    rw [hfn] at hs
    refine hs.congr_deriv ?_
    simp_rw [fderiv_apply_eq_sum_pderiv4_hia (Ψ_b (a₀, b₀))]
    simp only [Fin.sum_univ_four]; ring
  exact ⟨hda_sum, hdb_sum, hsymm⟩

/-- **Constancy of the `2π`-Orbit Surface-Gravity Integral Across `unitSphere2`**:
Under pure-vacuum Einstein equations, `∫_0^{2π} α_0(Φ_tilde θ q) dθ = 2π α_0(p_minus)` for all
`q ∈ unitSphere2`. -/
theorem orbit_integral_sectionSurfaceGravity3_eq_twoPi_pole
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    {p_minus : Vec3} {m m' : ℝ → Vec3} {L_mer : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hp_minus : p_minus ∈ unitSphere2)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2)
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2)
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hZ_S2 : ∀ q ∈ unitSphere2,
      Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
      @inner ℝ Vec3 _ q (Z_rad q) = 0)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hZ_minus : Z_rad p_minus = 0)
    (hΦ_minus : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus)
    (hm_sm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hm_0 : m 0 = p_minus)
    (hm_geo : ∀ s : ℝ, m s ∈ unitSphere2 ∧ @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧ HasDerivAt m (m' s) s)
    (hsurj_S2 : ∀ q ∈ unitSphere2,
      ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q) :
    ∀ q ∈ unitSphere2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), sectionSurfaceGravity3 g T ι (Φ_tilde θ q)) =
        2 * Real.pi * sectionSurfaceGravity3 g T ι p_minus := by
  have hOpen := hData.vacuum.isOpen_domain
  let W := horizonRegDomain4 Ω f_H
  have hOpen_W : IsOpen W := isOpen_horizonRegDomain4 hOpen hData.smooth_fH
  have hA_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => hajicekCov4 g f_H z μ) W :=
    fun μ => contDiffOn_hajicekCov4 hData.vacuum hData.smooth_fH μ
  have hcol : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q) :=
    fun _ hq => (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1
  have hsg_info := sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hData.smooth_section hData.section_mapsTo hData.section_spacelike hData.slicing_transverse hcol
  rcases hsg_info.1 with ⟨W_reg, hOpen_Wreg, hS2_Wreg, hc_ne_Wreg, hc_sm_Wreg, hα_sm_Wreg⟩
  let c_gen : Vec3 → ℝ := sectionCollinearityFactor3 g T f_H ι
  have hsg_pt := hsg_info.2
  have hus_eq : ∀ z ∈ unitSphere2, sectionShiftParam3 g T ι z = Ω_rot • Z_rad z := by
    intro z hz
    rw [(hZ_S2 z hz).1, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
  -- Step A: For every z ∈ unitSphere2, ∫_0^{2π} α_0(Φ_tilde θ z) dθ = ∫_0^{2π} (A(ι(Φ_tilde θ z)) · n₀(Φ_tilde θ z)) dθ
  have horbit_eq_hajicek : ∀ z ∈ unitSphere2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), sectionSurfaceGravity3 g T ι (Φ_tilde θ z)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ μ : Fin 4, hajicekCov4 g f_H (ι (Φ_tilde θ z)) μ *
            sectionGeneratorVec4 g T ι (Φ_tilde θ z) μ) := by
    intro z hz
    have hz_sh : z ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hz
    have hpath_cont : Continuous (fun θ : ℝ => Φ_tilde θ z) :=
      hΦ_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨trivial, hz_sh⟩
    have hα_cont : Continuous (fun θ : ℝ => sectionSurfaceGravity3 g T ι (Φ_tilde θ z)) :=
      hα_sm_Wreg.continuousOn.comp_continuous hpath_cont
        fun θ => hS2_Wreg (hΦ_S2 θ hz)
    let log_c : ℝ → ℝ := fun θ => (Ω_rot / 2) * Real.log ((c_gen (Φ_tilde θ z)) ^ 2)
    have hlog_deriv : ∀ θ : ℝ,
        HasDerivAt log_c
          ((fderiv ℝ c_gen (Φ_tilde θ z) (sectionShiftParam3 g T ι (Φ_tilde θ z))) /
            c_gen (Φ_tilde θ z)) θ := by
      intro θ
      have hθ_S2 : Φ_tilde θ z ∈ unitSphere2 := hΦ_S2 θ hz
      have hθ_Wreg : Φ_tilde θ z ∈ W_reg := hS2_Wreg hθ_S2
      have hc_ne : c_gen (Φ_tilde θ z) ≠ 0 := hc_ne_Wreg _ hθ_Wreg
      have hc_d : HasDerivAt (fun s : ℝ => c_gen (Φ_tilde s z))
          (fderiv ℝ c_gen (Φ_tilde θ z) (Z_rad (Φ_tilde θ z))) θ :=
        HasFDerivAt.comp_hasDerivAt (f := fun s => Φ_tilde s z) θ
          ((hc_sm_Wreg.contDiffAt (hOpen_Wreg.mem_nhds hθ_Wreg)).differentiableAt
            (by simp)).hasFDerivAt
          (hΦ_deriv θ z hz_sh)
      have hsq_d : HasDerivAt (fun s : ℝ => (c_gen (Φ_tilde s z)) ^ 2)
          (2 * c_gen (Φ_tilde θ z) *
            fderiv ℝ c_gen (Φ_tilde θ z) (Z_rad (Φ_tilde θ z))) θ := by
        have hp := hc_d.fun_pow 2
        convert hp using 1; ring
      have hl_d := (hsq_d.log (pow_ne_zero 2 hc_ne)).const_mul (Ω_rot / 2)
      change HasDerivAt log_c _ θ at hl_d
      refine hl_d.congr_deriv ?_
      rw [hus_eq (Φ_tilde θ z) hθ_S2, map_smul, smul_eq_mul]
      field_simp [hc_ne]
    have hrem_cont : Continuous (fun θ : ℝ =>
        (fderiv ℝ c_gen (Φ_tilde θ z) (sectionShiftParam3 g T ι (Φ_tilde θ z))) /
          c_gen (Φ_tilde θ z)) := by
      have hdf_c : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ c_gen) W_reg :=
        hc_sm_Wreg.fderiv_of_isOpen hOpen_Wreg (by simp)
      have hZ_cont : Continuous (fun θ : ℝ => Ω_rot • Z_rad (Φ_tilde θ z)) :=
        (continuous_const : Continuous fun _ : ℝ => Ω_rot).smul
          (hZ_sm.continuousOn.comp_continuous hpath_cont fun θ => hΦ_maps θ hz_sh)
      have hnum_c : Continuous (fun θ : ℝ =>
          fderiv ℝ c_gen (Φ_tilde θ z) (Ω_rot • Z_rad (Φ_tilde θ z))) :=
        Continuous.clm_apply
          (hdf_c.continuousOn.comp_continuous hpath_cont fun θ => hS2_Wreg (hΦ_S2 θ hz))
          hZ_cont
      have hden_c : Continuous (fun θ : ℝ => c_gen (Φ_tilde θ z)) :=
        hc_sm_Wreg.continuousOn.comp_continuous hpath_cont fun θ => hS2_Wreg (hΦ_S2 θ hz)
      have hdiv_c : Continuous (fun θ : ℝ =>
          (fderiv ℝ c_gen (Φ_tilde θ z) (Ω_rot • Z_rad (Φ_tilde θ z))) / c_gen (Φ_tilde θ z)) :=
        hnum_c.div hden_c fun θ => hc_ne_Wreg _ (hS2_Wreg (hΦ_S2 θ hz))
      refine hdiv_c.congr fun θ => ?_
      rw [hus_eq (Φ_tilde θ z) (hΦ_S2 θ hz)]
    have hrem_int_zero :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (fderiv ℝ c_gen (Φ_tilde θ z) (sectionShiftParam3 g T ι (Φ_tilde θ z))) /
            c_gen (Φ_tilde θ z)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ => hlog_deriv θ) (hrem_cont.intervalIntegrable 0 (2 * Real.pi))]
      dsimp [log_c]
      rw [hΦ_2pi z hz_sh, hΦ_zero z hz_sh, sub_self]
    have hpt_eq : ∀ θ : ℝ,
        sectionSurfaceGravity3 g T ι (Φ_tilde θ z) +
          (fderiv ℝ c_gen (Φ_tilde θ z) (sectionShiftParam3 g T ι (Φ_tilde θ z))) /
            c_gen (Φ_tilde θ z) =
        ∑ μ : Fin 4, hajicekCov4 g f_H (ι (Φ_tilde θ z)) μ *
          sectionGeneratorVec4 g T ι (Φ_tilde θ z) μ := by
      intro θ
      have h4 := (hsg_pt (Φ_tilde θ z) (hΦ_S2 θ hz)).2.2.2
      linarith
    have hint_add := intervalIntegral.integral_add
      (hα_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hrem_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (sectionSurfaceGravity3 g T ι (Φ_tilde θ z) +
           (fderiv ℝ c_gen (Φ_tilde θ z) (sectionShiftParam3 g T ι (Φ_tilde θ z))) /
             c_gen (Φ_tilde θ z))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ μ : Fin 4, hajicekCov4 g f_H (ι (Φ_tilde θ z)) μ *
            sectionGeneratorVec4 g T ι (Φ_tilde θ z) μ) :=
      intervalIntegral.integral_congr fun θ _ => hpt_eq θ
    rw [hint_add, hrem_int_zero, add_zero] at hcongr
    exact hcongr
  -- Step B: Define the smooth surface Ψ₂(θ, s) = ι (Φ_tilde θ (m s)) : ℝ × ℝ → W
  let Ψ₂ : ℝ × ℝ → Vec4 := fun p => ι (Φ_tilde p.1 (m p.2))
  have hΨ₂_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ₂ := by
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1, m p.2)) :=
      contDiff_fst.prodMk (hm_sm.comp contDiff_snd)
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₂ Set.univ :=
      hData.smooth_section.comp_contDiffOn
        (hΦ_sm.comp harg.contDiffOn
          fun q _ => ⟨trivial, unitSphere2_subset_shellO_S2 (hm_geo q.2).1⟩)
    exact contDiff_iff_contDiffAt.mpr fun _ => hc.contDiffAt Filter.univ_mem
  have hΨ₂_H : ∀ p : ℝ × ℝ, Ψ₂ p ∈ H := fun p =>
    hData.section_mapsTo (hΦ_S2 p.1 (hm_geo p.2).1)
  have hΨ₂_W : ∀ p : ℝ × ℝ, Ψ₂ p ∈ W := fun p =>
    horizon_subset_horizonRegDomain4 hData (hΨ₂_H p)
  have hΦt_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 := fun θ =>
    hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨trivial, hq⟩)
  -- Partial derivatives of Ψ₂(θ, s)
  have hΨ₂_dθ : ∀ θ s : ℝ,
      fderiv ℝ Ψ₂ (θ, s) (1, 0) =
        fderiv ℝ ι (Φ_tilde θ (m s)) (Z_rad (Φ_tilde θ (m s))) := by
    intro θ s
    have hms_sh := unitSphere2_subset_shellO_S2 (hm_geo s).1
    have hemb : HasDerivAt (fun α : ℝ => (α, s)) ((1 : ℝ), (0 : ℝ)) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ s)
    have h1 : HasDerivAt (fun α : ℝ => Ψ₂ (α, s)) (fderiv ℝ Ψ₂ (θ, s) (1, 0)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun α => (α, s)) θ
        (hΨ₂_sm.differentiable (by simp) (θ, s)).hasFDerivAt hemb
    have h2 : HasDerivAt (fun α : ℝ => ι (Φ_tilde α (m s)))
        (fderiv ℝ ι (Φ_tilde θ (m s)) (Z_rad (Φ_tilde θ (m s)))) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun α => Φ_tilde α (m s)) θ
        (hData.smooth_section.differentiable (by simp) (Φ_tilde θ (m s))).hasFDerivAt
        (hΦ_deriv θ (m s) hms_sh)
    exact h1.unique h2
  have hΨ₂_ds : ∀ θ s : ℝ,
      fderiv ℝ Ψ₂ (θ, s) (0, 1) =
        fderiv ℝ ι (Φ_tilde θ (m s)) (fderiv ℝ (Φ_tilde θ) (m s) (m' s)) := by
    intro θ s
    have hms_sh := unitSphere2_subset_shellO_S2 (hm_geo s).1
    have hemb : HasDerivAt (fun τ : ℝ => (θ, τ)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
    have h1 : HasDerivAt (fun τ : ℝ => Ψ₂ (θ, τ)) (fderiv ℝ Ψ₂ (θ, s) (0, 1)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun τ => (θ, τ)) s
        (hΨ₂_sm.differentiable (by simp) (θ, s)).hasFDerivAt hemb
    have hΦ_d : HasDerivAt (fun τ : ℝ => Φ_tilde θ (m τ))
        (fderiv ℝ (Φ_tilde θ) (m s) (m' s)) s :=
      HasFDerivAt.comp_hasDerivAt (f := m) s
        (((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hms_sh)).differentiableAt
          (by simp)).hasFDerivAt
        (hm_geo s).2.2
    have h2 : HasDerivAt (fun τ : ℝ => ι (Φ_tilde θ (m τ)))
        (fderiv ℝ ι (Φ_tilde θ (m s)) (fderiv ℝ (Φ_tilde θ) (m s) (m' s))) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun τ => Φ_tilde θ (m τ)) s
        (hData.smooth_section.differentiable (by simp) (Φ_tilde θ (m s))).hasFDerivAt hΦ_d
    exact h1.unique h2
  -- Step C: Pull back along Ψ₁(v, s) = ΦT v (Ψ₂ (θ, s)) at v = 0 for fixed θ
  let H_n : ℝ → ℝ → ℝ := fun s θ =>
    ∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ, s)) μ *
      sectionGeneratorVec4 g T ι (Φ_tilde θ (m s)) μ
  let H_m : ℝ → ℝ → ℝ := fun s θ =>
    ∑ ν : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ, s)) ν *
      (fderiv ℝ Ψ₂ (θ, s) (0, 1)) ν
  let dθ_Hm : ℝ → ℝ → ℝ := fun s θ =>
    deriv (fun α : ℝ => H_m s α) θ
  have hHn_pde : ∀ s₀ θ₀ : ℝ,
      HasDerivAt (fun s : ℝ => H_n s θ₀) (-Ω_rot * dθ_Hm s₀ θ₀) s₀ ∧
      HasDerivAt (fun α : ℝ => H_m s₀ α) (dθ_Hm s₀ θ₀) θ₀ := by
    intro s₀ θ₀
    -- 1. Pullback along Ψ₂ at (θ₀, s₀)
    have hcurl₂ := pullback_oneForm_curl_identity hOpen_W hA_sm hΨ₂_sm hΨ₂_W θ₀ s₀
    have hdθ_Hm_has : HasDerivAt (fun α : ℝ => H_m s₀ α) _ θ₀ := hcurl₂.1
    have hdθ_eq : dθ_Hm s₀ θ₀ = _ := hdθ_Hm_has.deriv
    -- 2. Pullback along Ψ₁_θ(v, s) = ΦT v (Ψ₂ (θ₀, s)) at (0, s₀)
    let Ψ₁ : ℝ × ℝ → Vec4 := fun p => ΦT p.1 (Ψ₂ (θ₀, p.2))
    have hΨ₁_on : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₁ Set.univ := by
      have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1, Ψ₂ (θ₀, p.2))) Set.univ :=
        contDiff_fst.contDiffOn.prodMk
          ((hΨ₂_sm.comp (contDiff_const.prodMk contDiff_snd)).contDiffOn)
      exact hData.smooth_flow_T.comp harg fun p _ => ⟨trivial, (hΨ₂_W (θ₀, p.2)).1⟩
    have hΨ₁_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ₁ :=
      contDiff_iff_contDiffAt.mpr fun p => hΨ₁_on.contDiffAt Filter.univ_mem
    have hΨ₁_H : ∀ p : ℝ × ℝ, Ψ₁ p ∈ H := by
      intro p
      have h0 : Ψ₂ (θ₀, p.2) ∈ H := hΨ₂_H (θ₀, p.2)
      rw [hData.horizon_def] at h0 ⊢
      exact ⟨hData.flow_mapsTo p.1 h0.1, by rw [hData.fH_stationary p.1 _ h0.1, h0.2]⟩
    have hΨ₁_W : ∀ p : ℝ × ℝ, Ψ₁ p ∈ W := fun p =>
      horizon_subset_horizonRegDomain4 hData (hΨ₁_H p)
    have hΨ₁_dv0 : ∀ s : ℝ, fderiv ℝ Ψ₁ (0, s) (1, 0) = T (Ψ₂ (θ₀, s)) := by
      intro s
      have hemb : HasDerivAt (fun v : ℝ => (v, s)) ((1 : ℝ), (0 : ℝ)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
      have h1 : HasDerivAt (fun v : ℝ => Ψ₁ (v, s)) (fderiv ℝ Ψ₁ (0, s) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun v => (v, s)) 0
          (hΨ₁_sm.differentiable (by simp) (0, s)).hasFDerivAt hemb
      have h2 : HasDerivAt (fun v : ℝ => ΦT v (Ψ₂ (θ₀, s))) (T (Ψ₂ (θ₀, s))) 0 :=
        hasDerivAt_vec4_of_coords fun σ => hData.flow_generator _ (hΨ₂_W (θ₀, s)).1 σ
      exact h1.unique h2
    have hΨ₁_ds : ∀ v s : ℝ,
        fderiv ℝ Ψ₁ (v, s) (0, 1) =
          fderiv ℝ (ΦT v) (Ψ₂ (θ₀, s)) (fderiv ℝ Ψ₂ (θ₀, s) (0, 1)) := by
      intro v s
      have hemb : HasDerivAt (fun τ : ℝ => (v, τ)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s v).prodMk (hasDerivAt_id s)
      have h1 : HasDerivAt (fun τ : ℝ => Ψ₁ (v, τ)) (fderiv ℝ Ψ₁ (v, s) (0, 1)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun τ => (v, τ)) s
          (hΨ₁_sm.differentiable (by simp) (v, s)).hasFDerivAt hemb
      have hΨ₂_τ : HasDerivAt (fun τ : ℝ => Ψ₂ (θ₀, τ)) (fderiv ℝ Ψ₂ (θ₀, s) (0, 1)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun τ => (θ₀, τ)) s
          (hΨ₂_sm.differentiable (by simp) (θ₀, s)).hasFDerivAt
          ((hasDerivAt_const s θ₀).prodMk (hasDerivAt_id s))
      have hΦv_d : DifferentiableAt ℝ (ΦT v) (Ψ₂ (θ₀, s)) :=
        (((stationary_flow_contDiffOn hData v).contDiffAt
          (hOpen.mem_nhds (hΨ₂_W (θ₀, s)).1)).differentiableAt (by simp))
      have h2 : HasDerivAt (fun τ : ℝ => ΦT v (Ψ₂ (θ₀, τ)))
          (fderiv ℝ (ΦT v) (Ψ₂ (θ₀, s)) (fderiv ℝ Ψ₂ (θ₀, s) (0, 1))) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun τ => Ψ₂ (θ₀, τ)) s hΦv_d.hasFDerivAt hΨ₂_τ
      exact h1.unique h2
    have hΨ₁_0 : ∀ s : ℝ, Ψ₁ (0, s) = Ψ₂ (θ₀, s) := fun s =>
      hData.flow_zero _ (hΨ₂_W (θ₀, s)).1
    have hΨ₁_ds0 : fderiv ℝ Ψ₁ (0, s₀) (0, 1) = fderiv ℝ Ψ₂ (θ₀, s₀) (0, 1) := by
      rw [hΨ₁_ds 0 s₀]
      have hev : ΦT 0 =ᶠ[𝓝 (Ψ₂ (θ₀, s₀))] id := by
        filter_upwards [hOpen.mem_nhds (hΨ₂_W (θ₀, s₀)).1] with z hz using hData.flow_zero z hz
      rw [hev.fderiv_eq, fderiv_id]; rfl
    have hcurl₁ := pullback_oneForm_curl_identity hOpen_W hA_sm hΨ₁_sm hΨ₁_W 0 s₀
    -- Show v ↦ ∑ ν, A(Ψ₁(v, s₀)) ν * (∂_s Ψ₁(v, s₀)) ν is constant in v!
    have hds_orth : ∑ μ : Fin 4, pderiv4 μ f_H (Ψ₂ (θ₀, s₀)) *
        (fderiv ℝ Ψ₂ (θ₀, s₀) (0, 1)) μ = 0 := by
      have hq₀ : Φ_tilde θ₀ (m s₀) ∈ unitSphere2 := hΦ_S2 θ₀ (hm_geo s₀).1
      have htan₀ : @inner ℝ Vec3 _ (Φ_tilde θ₀ (m s₀))
          (fderiv ℝ (Φ_tilde θ₀) (m s₀) (m' s₀)) = 0 :=
        hΦ_tan θ₀ (hm_geo s₀).1 (hm_geo s₀).2.1
      have hLor₀ := hData.vacuum.lorentzian (Ψ₂ (θ₀, s₀)) (hΨ₂_W (θ₀, s₀)).1
      rw [← bilinForm4_lorentzGrad4_left_gnj hLor₀.isSymm hLor₀.det_neg.ne]
      rcases hsg_pt (Φ_tilde θ₀ (m s₀)) hq₀ with ⟨hc_ne, hn_col, _, _⟩
      have horth_n := (sectionGeneratorVec4_orthog_and_ne_zero hq₀ hLor₀.isSymm
        (hData.section_spacelike _ hq₀) (hData.slicing_transverse _ hq₀)).2.1 _ htan₀
      rw [hΨ₂_ds θ₀ s₀]
      dsimp only [Ψ₂]
      rw [hn_col, bilinForm4_smul_left] at horth_n
      exact (mul_eq_zero.mp horth_n).resolve_left hc_ne
    have hv_const : ∀ v : ℝ,
        (∑ ν : Fin 4, hajicekCov4 g f_H (Ψ₁ (v, s₀)) ν *
          (fderiv ℝ Ψ₁ (v, s₀) (0, 1)) ν) = H_m s₀ θ₀ := by
      intro v
      rw [hΨ₁_ds v s₀]
      exact stationary_flow_preserves_hajicekCov4_on_horizon hData v
        (hΨ₂_H (θ₀, s₀)) hds_orth
    have hdv_zero :
        ((∑ μ : Fin 4, ∑ ν : Fin 4,
            pderiv4 μ (fun z => hajicekCov4 g f_H z ν) (Ψ₁ (0, s₀)) *
              (fderiv ℝ Ψ₁ (0, s₀) (1, 0)) μ * (fderiv ℝ Ψ₁ (0, s₀) (0, 1)) ν) +
         (∑ ν : Fin 4, hajicekCov4 g f_H (Ψ₁ (0, s₀)) ν *
            (fderiv ℝ (fderiv ℝ Ψ₁) (0, s₀) (1, 0) (0, 1)) ν)) = 0 := by
      have hc0 : HasDerivAt (fun _ : ℝ => H_m s₀ θ₀) 0 0 := hasDerivAt_const 0 (H_m s₀ θ₀)
      have h1 := hcurl₁.1
      have hfn : (fun v : ℝ => ∑ ν : Fin 4, hajicekCov4 g f_H (Ψ₁ (v, s₀)) ν *
          (fderiv ℝ Ψ₁ (v, s₀) (0, 1)) ν) = fun _ : ℝ => H_m s₀ θ₀ := by
        ext v; exact hv_const v
      rw [hfn] at h1
      exact h1.unique hc0
    -- Derivative of s ↦ A(Ψ₂(θ₀, s)) · T(Ψ₂(θ₀, s)) at s₀
    have hds_AT : HasDerivAt
        (fun s : ℝ => ∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ₀, s)) μ * T (Ψ₂ (θ₀, s)) μ)
        (-(∑ μ : Fin 4, ∑ ν : Fin 4,
            (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) (Ψ₂ (θ₀, s₀)) -
             pderiv4 ν (fun z => hajicekCov4 g f_H z μ) (Ψ₂ (θ₀, s₀))) *
            T (Ψ₂ (θ₀, s₀)) μ * (fderiv ℝ Ψ₂ (θ₀, s₀) (0, 1)) ν)) s₀ := by
      have h2 := hcurl₁.2.1
      have hfn : (fun s : ℝ => ∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₁ (0, s)) μ *
          (fderiv ℝ Ψ₁ (0, s) (1, 0)) μ) =
          fun s : ℝ => ∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ₀, s)) μ * T (Ψ₂ (θ₀, s)) μ := by
        ext s; rw [hΨ₁_0 s, hΨ₁_dv0 s]
      rw [hfn] at h2
      refine h2.congr_deriv ?_
      dsimp only at hdv_zero ⊢
      rw [hcurl₁.2.2] at hdv_zero
      rw [hΨ₁_0 s₀, hΨ₁_dv0 s₀, hΨ₁_ds0] at hdv_zero ⊢
      simp only [Fin.sum_univ_four] at hdv_zero ⊢
      linarith only [hdv_zero]
    -- Derivative of s ↦ A(Ψ₂(θ₀, s)) · dι(Z_rad)(Ψ₂(θ₀, s)) at s₀
    have hds_AZ := hcurl₂.2.1
    -- Combine H_n s θ₀ = A·T - Ω_rot * (A·dι(Z_rad))
    have hHn_split : ∀ s : ℝ,
        H_n s θ₀ =
          (∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ₀, s)) μ * T (Ψ₂ (θ₀, s)) μ) -
          Ω_rot * (∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ₀, s)) μ *
            (fderiv ℝ Ψ₂ (θ₀, s) (1, 0)) μ) := by
      intro s
      have hqs : Φ_tilde θ₀ (m s) ∈ unitSphere2 := hΦ_S2 θ₀ (hm_geo s).1
      rw [hΨ₂_dθ θ₀ s]
      dsimp only [H_n, Ψ₂, sectionGeneratorVec4, sectionShiftVec4]
      rw [hus_eq _ hqs, map_smul]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hcomb_d := hds_AT.fun_sub (hds_AZ.const_mul Ω_rot)
    have hfn_Hn : (fun s : ℝ =>
        (∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ₀, s)) μ * T (Ψ₂ (θ₀, s)) μ) -
        Ω_rot * (∑ μ : Fin 4, hajicekCov4 g f_H (Ψ₂ (θ₀, s)) μ *
          (fderiv ℝ Ψ₂ (θ₀, s) (1, 0)) μ)) = fun s : ℝ => H_n s θ₀ := by
      ext s; exact (hHn_split s).symm
    rw [hfn_Hn] at hcomb_d
    -- Invoke pure_vacuum_hajicek_curl_zero at q₀ = Φ_tilde θ₀ (m s₀), u = d(Φ_tilde θ₀)(m' s₀)
    have hq₀ : Φ_tilde θ₀ (m s₀) ∈ unitSphere2 := hΦ_S2 θ₀ (hm_geo s₀).1
    have htan₀ : @inner ℝ Vec3 _ (Φ_tilde θ₀ (m s₀))
        (fderiv ℝ (Φ_tilde θ₀) (m s₀) (m' s₀)) = 0 :=
      hΦ_tan θ₀ (hm_geo s₀).1 (hm_geo s₀).2.1
    have hv_curl := pure_vacuum_hajicek_curl_zero hData hq₀ htan₀
    rcases hsg_pt (Φ_tilde θ₀ (m s₀)) hq₀ with ⟨_, hn_col, _, _⟩
    have hn_curl :
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) (Ψ₂ (θ₀, s₀)) -
           pderiv4 ν (fun z => hajicekCov4 g f_H z μ) (Ψ₂ (θ₀, s₀))) *
          (sectionGeneratorVec4 g T ι (Φ_tilde θ₀ (m s₀))) μ *
          (fderiv ℝ Ψ₂ (θ₀, s₀) (0, 1)) ν = 0 := by
      rw [hΨ₂_ds θ₀ s₀]
      dsimp only [Ψ₂]
      rw [hn_col]
      have hsc :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) (ι (Φ_tilde θ₀ (m s₀))) -
             pderiv4 ν (fun z => hajicekCov4 g f_H z μ) (ι (Φ_tilde θ₀ (m s₀)))) *
            (c_gen (Φ_tilde θ₀ (m s₀)) • lorentzGrad4 g f_H (ι (Φ_tilde θ₀ (m s₀)))) μ *
            (fderiv ℝ ι (Φ_tilde θ₀ (m s₀)) (fderiv ℝ (Φ_tilde θ₀) (m s₀) (m' s₀))) ν) =
          c_gen (Φ_tilde θ₀ (m s₀)) *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (pderiv4 μ (fun z => hajicekCov4 g f_H z ν) (ι (Φ_tilde θ₀ (m s₀))) -
             pderiv4 ν (fun z => hajicekCov4 g f_H z μ) (ι (Φ_tilde θ₀ (m s₀)))) *
            (lorentzGrad4 g f_H (ι (Φ_tilde θ₀ (m s₀)))) μ *
            (fderiv ℝ ι (Φ_tilde θ₀ (m s₀)) (fderiv ℝ (Φ_tilde θ₀) (m s₀) (m' s₀))) ν) := by
        simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hsc, hv_curl, mul_zero]
    have hn_vec : ∀ μ : Fin 4,
        (sectionGeneratorVec4 g T ι (Φ_tilde θ₀ (m s₀))) μ =
          T (Ψ₂ (θ₀, s₀)) μ - Ω_rot * (fderiv ℝ Ψ₂ (θ₀, s₀) (1, 0)) μ := by
      intro μ
      rw [hΨ₂_dθ θ₀ s₀]
      dsimp only [Ψ₂, sectionGeneratorVec4, sectionShiftVec4]
      rw [hus_eq _ hq₀, map_smul]
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨hcomb_d.congr_deriv ?_, ?_⟩
    · rw [hdθ_eq, ← hcurl₂.2.2]
      simp_rw [hn_vec] at hn_curl
      simp only [Fin.sum_univ_four] at hn_curl ⊢
      linarith only [hn_curl]
    · rw [hdθ_eq]; exact hdθ_Hm_has
  -- Step D: Continuity of H_n, H_m, and dθ_Hm on ℝ × ℝ, Leibniz differentiation, and 2π-periodicity
  have hHm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => H_m p.1 p.2) := by
    dsimp [H_m]
    have hswap : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2, p.1)) :=
      contDiff_snd.prodMk contDiff_fst
    have hΨ_sw : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Ψ₂ (p.2, p.1)) := hΨ₂_sm.comp hswap
    have hdfΨ_sw : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ Ψ₂ (p.2, p.1) (0, 1)) :=
      ((hΨ₂_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hswap).clm_apply contDiff_const
    refine ContDiff.sum fun ν _ => ?_
    have hA_c : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => hajicekCov4 g f_H (Ψ₂ (p.2, p.1)) ν) :=
      contDiff_iff_contDiffAt.mpr fun p =>
        ((hA_sm ν).comp hΨ_sw.contDiffOn (fun q _ => hΨ₂_W (q.2, q.1))).contDiffAt Filter.univ_mem
    exact hA_c.mul ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp hdfΨ_sw)
  have hdθ_Hm_cont : Continuous (fun p : ℝ × ℝ => dθ_Hm p.1 p.2) := by
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => H_m q.1 q.2) p (0, 1)) :=
      (hHm_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    refine hdf.continuous.congr fun ⟨s, θ⟩ => ?_
    have hemb : HasDerivAt (fun α : ℝ => (s, α)) ((0 : ℝ), (1 : ℝ)) θ :=
      (hasDerivAt_const θ s).prodMk (hasDerivAt_id θ)
    have h1 : HasDerivAt (fun α : ℝ => H_m s α)
        (fderiv ℝ (fun q : ℝ × ℝ => H_m q.1 q.2) (s, θ) (0, 1)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun α => (s, α)) θ
        (hHm_sm.differentiable (by simp) (s, θ)).hasFDerivAt hemb
    exact h1.deriv.symm
  have hHn_cont : Continuous (fun p : ℝ × ℝ => H_n p.1 p.2) := by
    dsimp [H_n]
    have hswap : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) := continuous_snd.prodMk continuous_fst
    have hΨ_c : Continuous (fun p : ℝ × ℝ => Ψ₂ (p.2, p.1)) := hΨ₂_sm.continuous.comp hswap
    have hpt_c : Continuous (fun p : ℝ × ℝ => Φ_tilde p.2 (m p.1)) :=
      hΦ_sm.continuousOn.comp_continuous
        (continuous_snd.prodMk (hm_sm.continuous.comp continuous_fst))
        fun p => ⟨trivial, unitSphere2_subset_shellO_S2 (hm_geo p.1).1⟩
    have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
      hData.smooth_section.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hn_c : Continuous (fun p : ℝ × ℝ => sectionGeneratorVec4 g T ι (Φ_tilde p.2 (m p.1))) := by
      have hT_c : Continuous (fun p : ℝ × ℝ => T (ι (Φ_tilde p.2 (m p.1)))) :=
        hData.smooth_T.continuousOn.comp_continuous (hData.smooth_section.continuous.comp hpt_c)
          fun p => (hΨ₂_W (p.2, p.1)).1
      have hZ_c : Continuous (fun p : ℝ × ℝ => Ω_rot • Z_rad (Φ_tilde p.2 (m p.1))) :=
        (continuous_const : Continuous fun _ : ℝ × ℝ => Ω_rot).smul
          (hZ_sm.continuousOn.comp_continuous hpt_c
            fun p => hΦ_maps p.2 (unitSphere2_subset_shellO_S2 (hm_geo p.1).1))
      have hs_c : Continuous (fun p : ℝ × ℝ =>
          fderiv ℝ ι (Φ_tilde p.2 (m p.1)) (Ω_rot • Z_rad (Φ_tilde p.2 (m p.1)))) :=
        Continuous.clm_apply (hdfι.continuous.comp hpt_c) hZ_c
      refine (hT_c.sub hs_c).congr fun p => ?_
      dsimp [sectionGeneratorVec4, sectionShiftVec4]
      rw [hus_eq _ (hΦ_S2 p.2 (hm_geo p.1).1)]
    refine continuous_finsetSum Finset.univ fun μ _ => ?_
    have hA_c : Continuous (fun p : ℝ × ℝ => hajicekCov4 g f_H (Ψ₂ (p.2, p.1)) μ) :=
      (hA_sm μ).continuousOn.comp_continuous hΨ_c fun p => hΨ₂_W (p.2, p.1)
    exact hA_c.mul ((EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.comp hn_c)
  -- Periodicity H_m s (2π) = H_m s 0 for every s ∈ ℝ
  have hHm_2pi : ∀ s : ℝ, H_m s (2 * Real.pi) = H_m s 0 := by
    intro s
    have hms_sh := unitSphere2_subset_shellO_S2 (hm_geo s).1
    have hΨ_eq : Ψ₂ (2 * Real.pi, s) = Ψ₂ (0, s) := by
      dsimp [Ψ₂]; rw [hΦ_2pi (m s) hms_sh, hΦ_zero (m s) hms_sh]
    have hds_eq : fderiv ℝ Ψ₂ (2 * Real.pi, s) (0, 1) = fderiv ℝ Ψ₂ (0, s) (0, 1) := by
      have hev : (fun τ : ℝ => Ψ₂ (2 * Real.pi, τ)) = fun τ : ℝ => Ψ₂ (0, τ) := by
        ext τ
        have hmτ_sh := unitSphere2_subset_shellO_S2 (hm_geo τ).1
        dsimp [Ψ₂]; rw [hΦ_2pi (m τ) hmτ_sh, hΦ_zero (m τ) hmτ_sh]
      have hemb1 : HasDerivAt (fun τ : ℝ => (2 * Real.pi, τ)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s (2 * Real.pi)).prodMk (hasDerivAt_id s)
      have hemb0 : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
      have h1 : HasDerivAt (fun τ : ℝ => Ψ₂ (2 * Real.pi, τ))
          (fderiv ℝ Ψ₂ (2 * Real.pi, s) (0, 1)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun τ => (2 * Real.pi, τ)) s
          (hΨ₂_sm.differentiable (by simp) (2 * Real.pi, s)).hasFDerivAt hemb1
      have h0 : HasDerivAt (fun τ : ℝ => Ψ₂ (0, τ))
          (fderiv ℝ Ψ₂ (0, s) (0, 1)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun τ => (0, τ)) s
          (hΨ₂_sm.differentiable (by simp) (0, s)).hasFDerivAt hemb0
      rw [hev] at h1
      exact h1.unique h0
    dsimp [H_m]
    rw [hΨ_eq, hds_eq]
  -- Differentiate I_mer(s) := ∫ θ in 0..(2π), H_n s θ and show I_mer'(s) = 0
  let I_mer : ℝ → ℝ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), H_n s θ
  have hI_deriv_zero : ∀ s₀ : ℝ, HasDerivAt I_mer 0 s₀ := by
    intro s₀
    let K_box : Set (ℝ × ℝ) := Metric.closedBall s₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K_box := (isCompact_closedBall s₀ 1).prod isCompact_Icc
    let F'_fn : ℝ → ℝ → ℝ := fun s θ => -Ω_rot * dθ_Hm s θ
    have hF'_cont : Continuous (fun p : ℝ × ℝ => F'_fn p.1 p.2) :=
      continuous_const.mul hdθ_Hm_cont
    rcases hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn with ⟨C_b, hC_b⟩
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := 0) (b := 2 * Real.pi)
      (F := H_n) (F' := F'_fn) (x₀ := s₀) (s := Metric.closedBall s₀ 1)
      (bound := fun _ : ℝ => C_b)
      (Metric.closedBall_mem_nhds s₀ zero_lt_one)
      (Filter.Eventually.of_forall fun x =>
        (hHn_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hHn_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ hθ x hx => by
        rw [Set.uIoc_of_le h2pi_nn] at hθ
        exact hC_b (x, θ) ⟨hx, le_of_lt hθ.1, hθ.2⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ x _ => (hHn_pde x θ).1)).2
    have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), F'_fn s₀ θ) = 0 := by
      dsimp [F'_fn]
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun θ _ => (hHn_pde s₀ θ).2)
            ((hdθ_Hm_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
              0 (2 * Real.pi)),
          hHm_2pi s₀, sub_self, mul_zero]
    rwa [hint_zero] at hdom
  have hI_const : ∀ s : ℝ, I_mer s = I_mer 0 := fun s =>
    is_const_of_deriv_eq_zero (fun τ => (hI_deriv_zero τ).differentiableAt)
      (fun τ => (hI_deriv_zero τ).deriv) s 0
  have hI_zero_val : I_mer 0 = 2 * Real.pi * sectionSurfaceGravity3 g T ι p_minus := by
    have hpt0 : ∀ θ : ℝ, H_n 0 θ = sectionSurfaceGravity3 g T ι p_minus := by
      intro θ
      dsimp [H_n, Ψ₂]
      rw [hm_0, hΦ_minus θ]
      have hsg0 := (hsg_pt p_minus hp_minus).2.2.2
      rw [hus_eq p_minus hp_minus, hZ_minus, smul_zero, map_zero, zero_div, sub_zero] at hsg0
      exact hsg0.symm
    dsimp [I_mer]
    simp_rw [hpt0, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  -- Step E: Conclude for every q ∈ unitSphere2 via global surjectivity (s₀, θ₁)
  intro q hq
  rcases hsurj_S2 q hq with ⟨s₀, _, θ₁, _, rfl⟩
  have hms₀ : m s₀ ∈ unitSphere2 := (hm_geo s₀).1
  have hms₀_sh : m s₀ ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hms₀
  -- Shift invariance of ∫_0^{2π} α_0(Φ_tilde θ (Φ_tilde θ₁ (m s₀))) dθ
  have hshift_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        sectionSurfaceGravity3 g T ι (Φ_tilde θ (Φ_tilde θ₁ (m s₀)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        sectionSurfaceGravity3 g T ι (Φ_tilde θ (m s₀)) := by
    let g_α : ℝ → ℝ := fun θ => sectionSurfaceGravity3 g T ι (Φ_tilde θ (m s₀))
    have hg_cont : Continuous g_α :=
      hα_sm_Wreg.continuousOn.comp_continuous
        (hΦ_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ => ⟨trivial, hms₀_sh⟩)
        fun θ => hS2_Wreg (hΦ_S2 θ hms₀)
    have hrew :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          sectionSurfaceGravity3 g T ι (Φ_tilde θ (Φ_tilde θ₁ (m s₀)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g_α (θ + θ₁) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp [g_α]; rw [← hΦ_add θ θ₁ (m s₀) hms₀_sh]
    rw [hrew]
    have hsh := intervalIntegral.integral_comp_add_right g_α θ₁ (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add] at hsh
    rw [hsh]
    -- Periodicity of g_α: ∫_{θ₁}^{2π + θ₁} g_α = ∫_0^{2π} g_α
    let J_α : ℝ → ℝ := fun α => ∫ u in α..(2 * Real.pi + α), g_α u
    have hJ_deriv : ∀ α : ℝ, HasDerivAt J_α 0 α := by
      intro α
      let P_α : ℝ → ℝ := fun w => ∫ u in (0 : ℝ)..w, g_α u
      have hadj : ∀ β : ℝ, J_α β = P_α (2 * Real.pi + β) - P_α β := by
        intro β
        dsimp [J_α, P_α]
        rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 β) (hg_cont.intervalIntegrable β (2 * Real.pi + β))]
      have hd_a : HasDerivAt (fun β : ℝ => P_α (2 * Real.pi + β)) (g_α (2 * Real.pi + α)) α := by
        have hp : HasDerivAt P_α (g_α (2 * Real.pi + α)) (2 * Real.pi + α) :=
          intervalIntegral.integral_hasDerivAt_right
            (hg_cont.intervalIntegrable 0 (2 * Real.pi + α))
            (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (2 * Real.pi + α)))
            hg_cont.continuousAt
        have hc := hp.scomp α ((hasDerivAt_id α).const_add (2 * Real.pi))
        rw [one_smul] at hc
        exact hc
      have hd_b : HasDerivAt P_α (g_α α) α :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable 0 α)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 α))
          hg_cont.continuousAt
      have hd_sub : HasDerivAt J_α (g_α (2 * Real.pi + α) - g_α α) α :=
        (hd_a.fun_sub hd_b).congr_of_eventuallyEq (Filter.Eventually.of_forall hadj)
      have hval : g_α (2 * Real.pi + α) - g_α α = 0 := by
        dsimp [g_α]; rw [add_comm (2 * Real.pi) α, hΦ_add_2pi α (m s₀) hms₀_sh, sub_self]
      rwa [hval] at hd_sub
    have hJ_eq : J_α θ₁ = J_α 0 :=
      is_const_of_deriv_eq_zero (fun α => (hJ_deriv α).differentiableAt)
        (fun α => (hJ_deriv α).deriv) θ₁ 0
    dsimp [J_α] at hJ_eq
    rw [add_zero] at hJ_eq
    exact hJ_eq
  rw [hshift_int, horbit_eq_hajicek (m s₀) hms₀]
  change I_mer s₀ = _
  rw [hI_const s₀, hI_zero_val]

/-! ### Part 3: 3D Spherical-Shell Jacobian Proof of `α_0(p_minus) = 0` and Vanishing Orbit-Mean Surface Gravity -/

/-- Exact matrix proportionality `cylMetricMat3 g ι x = (‖x‖ ^ 2)⁻¹ • sectionGramMat3 g ι (radProjS2 x)`
for every `x ≠ 0` in `Vec3`. -/
lemma cylMetricMat3_eq_smul_sectionGramMat3
    {g : Sym2Field4} {ι : Vec3 → Vec4} (hι : ContDiff ℝ (⊤ : ℕ∞) ι)
    {x : Vec3} (hx : x ≠ 0) :
    cylMetricMat3 g ι x = (‖x‖ ^ 2)⁻¹ • sectionGramMat3 g ι (radProjS2 x) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_ne : ‖x‖ ≠ 0 := hnorm_pos.ne'
  have hentry_bilin : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3),
      M i j = bilin3 M (basisVec3 i) (basisVec3 j) := by
    intro M i j
    fin_cases i <;> fin_cases j <;>
      simp [bilin3, basisVec3, EuclideanSpace.single]
  have hd_π : DifferentiableAt ℝ radProjS2 x :=
    ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hd_ι : DifferentiableAt ℝ ι (radProjS2 x) :=
    hι.differentiable (by simp) (radProjS2 x)
  have hdf_basis : ∀ i : Fin 3,
      fderiv ℝ (ι ∘ radProjS2) x (basisVec3 i) =
        ‖x‖⁻¹ • fderiv ℝ ι (radProjS2 x) (sphereTangentProj3 (radProjS2 x) (basisVec3 i)) := by
    intro i
    rw [fderiv_comp x hd_ι hd_π, ContinuousLinearMap.comp_apply, fderiv_radProjS2 hx (basisVec3 i),
        map_smul]
    congr 2
    dsimp [radProjS2, sphereTangentProj3]
    rw [real_inner_smul_left, smul_smul]
    congr 2
    field_simp [hnorm_ne]
  have hinner_basis : ∀ i : Fin 3, @inner ℝ Vec3 _ x (basisVec3 i) = x i := by
    intro i
    rw [vec3_inner_eq_sum]
    fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
  ext i j
  rw [hentry_bilin (cylMetricMat3 g ι x) i j,
      bilin3_cylMetricMat3_eq hι hx (basisVec3 i) (basisVec3 j),
      hinner_basis i, hinner_basis j, hdf_basis i, hdf_basis j,
      bilinForm4_smul_left, bilinForm4_smul_right]
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold sectionGramMat3
  have hrad_coord : ∀ k : Fin 3, radProjS2 x k = ‖x‖⁻¹ * x k := fun _ => rfl
  rw [hrad_coord i, hrad_coord j]
  field_simp [hnorm_ne]

lemma cylMetricMat3_det_eq_and_sqrt
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {x : Vec3} (hx : x ≠ 0) :
    (cylMetricMat3 g ι x).det = (‖x‖ ^ 6)⁻¹ * (sectionGramMat3 g ι (radProjS2 x)).det ∧
    0 < (cylMetricMat3 g ι x).det ∧
    Real.sqrt (cylMetricMat3 g ι x).det =
      (‖x‖ ^ 3)⁻¹ * sectionAreaDensity3 g ι (radProjS2 x) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 hx
  have hLor_q := hData.vacuum.lorentzian (ι (radProjS2 x)) (hData.section_mapsTo_domain hq_S2)
  have hdet_S2_pos : 0 < (sectionGramMat3 g ι (radProjS2 x)).det :=
    sectionGramMat3_det_pos hq_S2 hLor_q.isSymm (hData.section_spacelike _ hq_S2)
  have hdet_eq : (cylMetricMat3 g ι x).det =
      (‖x‖ ^ 6)⁻¹ * (sectionGramMat3 g ι (radProjS2 x)).det := by
    rw [cylMetricMat3_eq_smul_sectionGramMat3 hData.smooth_section hx, Matrix.det_smul,
        Fintype.card_fin]
    congr 1
    field_simp [hnorm_pos.ne']
  have hdet_pos : 0 < (cylMetricMat3 g ι x).det := by
    rw [hdet_eq]
    exact mul_pos (inv_pos.mpr (pow_pos hnorm_pos 6)) hdet_S2_pos
  have hsqrt : Real.sqrt (cylMetricMat3 g ι x).det =
      (‖x‖ ^ 3)⁻¹ * sectionAreaDensity3 g ι (radProjS2 x) := by
    rw [hdet_eq, Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hnorm_pos.le 6))]
    congr 1
    have h6 : (‖x‖ ^ 6)⁻¹ = ((‖x‖ ^ 3)⁻¹) ^ 2 := by
      field_simp [hnorm_pos.ne']
    rw [h6, Real.sqrt_sq (inv_nonneg.mpr (pow_nonneg hnorm_pos.le 3))]
  exact ⟨hdet_eq, hdet_pos, hsqrt⟩

/-- Homogeneous radial extension `Φ_rad θ x = ‖x‖ • Φ_tilde θ (radProjS2 x)` of `Φ_tilde` on
`shellO_S2`, agreeing identically with `Φ_tilde` on `unitSphere2` while commuting strictly with
`radProjS2` everywhere on `shellO_S2`. -/
def radialPeriodicFlow3 (Φ_tilde : ℝ → Vec3 → Vec3) (θ : ℝ) (x : Vec3) : Vec3 :=
  ‖x‖ • Φ_tilde θ (radProjS2 x)

lemma radialPeriodicFlow3_properties
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w) :
    let Φ_rad := radialPeriodicFlow3 Φ_tilde
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_rad) ((Set.univ : Set ℝ) ×ˢ shellO_S2) ∧
    (∀ θ : ℝ, ∀ q ∈ unitSphere2, Φ_rad θ q = Φ_tilde θ q) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2, ‖Φ_rad θ x‖ = ‖x‖) ∧
    (∀ θ : ℝ, MapsTo (Φ_rad θ) shellO_S2 shellO_S2) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2, radProjS2 (Φ_rad θ x) = Φ_tilde θ (radProjS2 x)) ∧
    (∀ x ∈ shellO_S2, Φ_rad 0 x = x) ∧
    (∀ θ₁ θ₂ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ₁ + θ₂) x = Φ_rad θ₁ (Φ_rad θ₂ x)) ∧
    (∀ x ∈ shellO_S2, Φ_rad (2 * Real.pi) x = x) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ + 2 * Real.pi) x = Φ_rad θ x) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Φ_rad s x) (‖x‖ • Z_rad (Φ_tilde θ (radProjS2 x))) θ) ∧
    (∀ θ : ℝ, ∀ x ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_rad θ x))
        (fderiv ℝ (Φ_rad θ) x u) (fderiv ℝ (Φ_rad θ) x w) =
        bilin3 (cylMetricMat3 g ι x) u w) := by
  intro Φ_rad
  have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := by
    intro x hx h0
    have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hpos_sh : ∀ x ∈ shellO_S2, 0 < ‖x‖ := fun x hx => lt_trans (by norm_num) hx.1
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_rad) ((Set.univ : Set ℝ) ×ˢ shellO_S2) := by
    have hnorm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => ‖p.2‖)
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (contDiffOn_norm_vec3 hnz_sh).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
    have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, radProjS2 p.2))
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      contDiff_fst.contDiffOn.prodMk
        ((contDiffOn_radProjS2 hnz_sh).comp contDiff_snd.contDiffOn (fun _ hp => hp.2))
    refine (hnorm_sm.smul (hΦ_sm.comp hrad_sm fun p hp =>
      ⟨trivial, unitSphere2_subset_shellO_S2 (radProjS2_mem_unitSphere2 (hnz_sh p.2 hp.2))⟩)).congr
      fun _ _ => rfl
  have heq_S2 : ∀ θ : ℝ, ∀ q ∈ unitSphere2, Φ_rad θ q = Φ_tilde θ q := by
    intro θ q hq
    have hn : ‖q‖ = 1 := hq
    dsimp [Φ_rad, radialPeriodicFlow3]
    rw [hn, radProjS2_eq_self hq, one_smul]
  have hnorm : ∀ θ : ℝ, ∀ x ∈ shellO_S2, ‖Φ_rad θ x‖ = ‖x‖ := by
    intro θ x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    have h1 : ‖Φ_tilde θ (radProjS2 x)‖ = 1 := hΦ_S2 θ hq
    dsimp [Φ_rad, radialPeriodicFlow3]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos_sh x hx), h1, mul_one]
  have hmaps : ∀ θ : ℝ, MapsTo (Φ_rad θ) shellO_S2 shellO_S2 := by
    intro θ x hx
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖Φ_rad θ x‖; rw [hnorm θ x hx]; exact hx.1
    · change ‖Φ_rad θ x‖ < (3 / 2 : ℝ); rw [hnorm θ x hx]; exact hx.2
  have hrad_comm : ∀ θ : ℝ, ∀ x ∈ shellO_S2, radProjS2 (Φ_rad θ x) = Φ_tilde θ (radProjS2 x) := by
    intro θ x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    dsimp [Φ_rad, radialPeriodicFlow3]
    rw [radProjS2_smul_pos (hpos_sh x hx), radProjS2_eq_self (hΦ_S2 θ hq)]
  have hzero : ∀ x ∈ shellO_S2, Φ_rad 0 x = x := by
    intro x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    dsimp [Φ_rad, radialPeriodicFlow3]
    rw [hΦ_zero _ (unitSphere2_subset_shellO_S2 hq)]
    dsimp [radProjS2]
    rw [smul_smul, mul_inv_cancel₀ (hpos_sh x hx).ne', one_smul]
  have hadd : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ₁ + θ₂) x = Φ_rad θ₁ (Φ_rad θ₂ x) := by
    intro θ₁ θ₂ x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    calc Φ_rad (θ₁ + θ₂) x
        = ‖x‖ • Φ_tilde (θ₁ + θ₂) (radProjS2 x) := rfl
      _ = ‖Φ_rad θ₂ x‖ • Φ_tilde θ₁ (radProjS2 (Φ_rad θ₂ x)) := by
          rw [hnorm θ₂ x hx, hrad_comm θ₂ x hx,
              hΦ_add θ₁ θ₂ _ (unitSphere2_subset_shellO_S2 hq)]
      _ = Φ_rad θ₁ (Φ_rad θ₂ x) := rfl
  have h2pi : ∀ x ∈ shellO_S2, Φ_rad (2 * Real.pi) x = x := by
    intro x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    dsimp [Φ_rad, radialPeriodicFlow3]
    rw [hΦ_2pi _ (unitSphere2_subset_shellO_S2 hq)]
    dsimp [radProjS2]
    rw [smul_smul, mul_inv_cancel₀ (hpos_sh x hx).ne', one_smul]
  have hadd_2pi : ∀ θ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ + 2 * Real.pi) x = Φ_rad θ x := by
    intro θ x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    dsimp [Φ_rad, radialPeriodicFlow3]
    rw [hΦ_add_2pi θ _ (unitSphere2_subset_shellO_S2 hq)]
  have hderiv : ∀ θ : ℝ, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Φ_rad s x) (‖x‖ • Z_rad (Φ_tilde θ (radProjS2 x))) θ := by
    intro θ x hx
    have hq : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hnz_sh x hx)
    exact (hΦ_deriv θ _ (unitSphere2_subset_shellO_S2 hq)).const_smul ‖x‖
  -- Prove cylMetricMat3 isometry of Φ_rad θ on shellO_S2
  have hiso : ∀ θ : ℝ, ∀ x ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_rad θ x))
        (fderiv ℝ (Φ_rad θ) x u) (fderiv ℝ (Φ_rad θ) x w) =
        bilin3 (cylMetricMat3 g ι x) u w := by
    intro θ x hx u w
    have hx_ne : x ≠ 0 := hnz_sh x hx
    have hΦx_sh : Φ_rad θ x ∈ shellO_S2 := hmaps θ hx
    have hΦx_ne : Φ_rad θ x ≠ 0 := hnz_sh _ hΦx_sh
    have hΦθ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_rad θ) shellO_S2 :=
      (hsm.comp ((contDiff_const (c := θ)).prodMk contDiff_id).contDiffOn
        (fun _ hz => ⟨trivial, hz⟩)).congr fun _ _ => rfl
    have hΦθ_d : DifferentiableAt ℝ (Φ_rad θ) x :=
      (hΦθ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hx)).differentiableAt (by simp)
    -- 1. Radial inner product invariance: ⟨Φ_rad θ x, fderiv (Φ_rad θ) x v⟩ = ⟨x, v⟩
    have hinner_inv : ∀ v : Vec3,
        @inner ℝ Vec3 _ (Φ_rad θ x) (fderiv ℝ (Φ_rad θ) x v) = @inner ℝ Vec3 _ x v := by
      intro v
      let γ : ℝ → Vec3 := fun s => x + s • v
      have hγ_0 : γ 0 = x := by simp [γ]
      have hγ_d : HasDerivAt γ v 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
        dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
      have hΦγ_d : HasDerivAt (fun s : ℝ => Φ_rad θ (γ s)) (fderiv ℝ (Φ_rad θ) x v) 0 := by
        have hf : HasFDerivAt (Φ_rad θ) (fderiv ℝ (Φ_rad θ) x) (γ 0) := by
          rw [hγ_0]; exact hΦθ_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (f := γ) 0 hf hγ_d
      have h1 := hΦγ_d.inner ℝ hΦγ_d
      have h2 := hγ_d.inner ℝ hγ_d
      rw [hγ_0] at h1 h2
      have hev_sq : (fun s : ℝ => @inner ℝ Vec3 _ (Φ_rad θ (γ s)) (Φ_rad θ (γ s))) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ => @inner ℝ Vec3 _ (γ s) (γ s) := by
        filter_upwards [hγ_d.continuousAt.preimage_mem_nhds
          (isOpen_shellO_S2.mem_nhds (by simpa [hγ_0] using hx))] with s hs
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm θ (γ s) hs]
      have hun := (h1.congr_of_eventuallyEq hev_sq.symm).unique h2
      have hc1 : @inner ℝ Vec3 _ (fderiv ℝ (Φ_rad θ) x v) (Φ_rad θ x) =
          @inner ℝ Vec3 _ (Φ_rad θ x) (fderiv ℝ (Φ_rad θ) x v) := real_inner_comm _ _
      have hc2 : @inner ℝ Vec3 _ v x = @inner ℝ Vec3 _ x v := real_inner_comm _ _
      linarith only [hun, hc1, hc2]
    -- 2. Angular pushforward: fderiv (ι ∘ radProjS2) (Φ_rad θ x) (fderiv (Φ_rad θ) x v) = fderiv ι (Φ_tilde θ q) (fderiv (Φ_tilde θ) q (fderiv radProjS2 x v))
    let q : Vec3 := radProjS2 x
    have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hx_ne
    have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
    have hΦt_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 :=
      (hΦ_sm.comp ((contDiff_const (c := θ)).prodMk contDiff_id).contDiffOn
        (fun _ hz => ⟨trivial, hz⟩)).congr fun _ _ => rfl
    have hΦt_d : DifferentiableAt ℝ (Φ_tilde θ) q :=
      (hΦt_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
    have hπ_d_x : DifferentiableAt ℝ radProjS2 x :=
      ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hx_ne)).differentiableAt (by simp)
    have hπ_d_Φx : DifferentiableAt ℝ radProjS2 (Φ_rad θ x) :=
      ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hΦx_ne)).differentiableAt (by simp)
    have hang_push : ∀ v : Vec3,
        fderiv ℝ (ι ∘ radProjS2) (Φ_rad θ x) (fderiv ℝ (Φ_rad θ) x v) =
          fderiv ℝ ι (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q (fderiv ℝ radProjS2 x v)) := by
      intro v
      have h1 : fderiv ℝ (ι ∘ radProjS2) (Φ_rad θ x) (fderiv ℝ (Φ_rad θ) x v) =
          fderiv ℝ ((ι ∘ radProjS2) ∘ Φ_rad θ) x v := by
        rw [fderiv_comp x ((hData.smooth_section.differentiable (by simp) _).comp _ hπ_d_Φx) hΦθ_d,
            ContinuousLinearMap.comp_apply]
      have hev : ((ι ∘ radProjS2) ∘ Φ_rad θ) =ᶠ[𝓝 x] (ι ∘ (Φ_tilde θ ∘ radProjS2)) := by
        filter_upwards [isOpen_shellO_S2.mem_nhds hx] with z hz
        dsimp only [Function.comp_apply]
        rw [hrad_comm θ z hz]
      rw [h1, hev.fderiv_eq,
          fderiv_comp x (hData.smooth_section.differentiable (by simp) _) (hΦt_d.comp x hπ_d_x),
          fderiv_comp x hΦt_d hπ_d_x]
      rfl
    have hdx_push : ∀ v : Vec3,
        fderiv ℝ (ι ∘ radProjS2) x v = fderiv ℝ ι q (fderiv ℝ radProjS2 x v) := by
      intro v
      rw [fderiv_comp x (hData.smooth_section.differentiable (by simp) _) hπ_d_x]
      rfl
    have hu_tan : @inner ℝ Vec3 _ q (fderiv ℝ radProjS2 x u) = 0 :=
      inner_radProjS2_fderiv_radProjS2_eq_zero hx_ne u
    have hw_tan : @inner ℝ Vec3 _ q (fderiv ℝ radProjS2 x w) = 0 :=
      inner_radProjS2_fderiv_radProjS2_eq_zero hx_ne w
    have hΦu_tan : @inner ℝ Vec3 _ (Φ_tilde θ q)
        (fderiv ℝ (Φ_tilde θ) q (fderiv ℝ radProjS2 x u)) = 0 :=
      hΦ_tan θ hq_S2 hu_tan
    have hΦw_tan : @inner ℝ Vec3 _ (Φ_tilde θ q)
        (fderiv ℝ (Φ_tilde θ) q (fderiv ℝ radProjS2 x w)) = 0 :=
      hΦ_tan θ hq_S2 hw_tan
    rw [bilin3_cylMetricMat3_eq hData.smooth_section hΦx_ne,
        bilin3_cylMetricMat3_eq hData.smooth_section hx_ne,
        hinner_inv u, hinner_inv w, hnorm θ x hx,
        hrad_comm θ x hx, hang_push u, hang_push w, hdx_push u, hdx_push w]
    dsimp only [q]
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
          (hΦ_S2 θ hq_S2) hΦu_tan hΦw_tan,
        hΦ_iso θ q hq_sh,
        bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_S2 hu_tan hw_tan]
  exact ⟨hsm, heq_S2, hnorm, hmaps, hrad_comm, hzero, hadd, h2pi, hadd_2pi, hderiv, hiso⟩

/-- **Vanishing of the Pole Surface Gravity and All `2π`-Orbit Surface-Gravity Integrals**:
Combining `orbit_integral_sectionSurfaceGravity3_eq_twoPi_pole` with 3D spherical-shell Jacobian
integration of `hData.zero_mean_surface_gravity` proves `sectionSurfaceGravity3 g T ι p_minus = 0`
and `∀ q ∈ unitSphere2, ∫_0^{2π} α_0(Φ_tilde θ q) dθ = 0`. -/
theorem orbit_integral_sectionSurfaceGravity3_eq_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    {p_minus : Vec3} {m m' : ℝ → Vec3} {L_mer : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hp_minus : p_minus ∈ unitSphere2)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2)
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2)
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hZ_S2 : ∀ q ∈ unitSphere2,
      Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
      @inner ℝ Vec3 _ q (Z_rad q) = 0)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    (hZ_minus : Z_rad p_minus = 0)
    (hΦ_minus : ∀ θ : ℝ, Φ_tilde θ p_minus = p_minus)
    (hm_sm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hm_0 : m 0 = p_minus)
    (hm_geo : ∀ s : ℝ, m s ∈ unitSphere2 ∧ @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧ HasDerivAt m (m' s) s)
    (hsurj_S2 : ∀ q ∈ unitSphere2,
      ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q) :
    sectionSurfaceGravity3 g T ι p_minus = 0 ∧
    (∀ q ∈ unitSphere2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), sectionSurfaceGravity3 g T ι (Φ_tilde θ q)) = 0) := by
  have horbit_const := orbit_integral_sectionSurfaceGravity3_eq_twoPi_pole hData
    hΩ_ne hp_minus hΦ_sm hZ_sm hΦ_maps hΦ_S2 hΦ_zero hΦ_add hΦ_2pi hΦ_add_2pi hΦ_deriv
    hZ_S2 hΦ_tan hZ_minus hΦ_minus hm_sm hm_0 hm_geo hsurj_S2
  have hrad := radialPeriodicFlow3_properties hData hΦ_sm hΦ_S2 hΦ_zero hΦ_add hΦ_2pi
    hΦ_add_2pi hΦ_deriv hΦ_tan hΦ_iso
  rcases hrad with ⟨hΦr_sm, _, hΦr_norm, hΦr_maps, hΦr_rad, hΦr_zero, hΦr_add, _, _, _, hΦr_iso⟩
  let Φ_rad := radialPeriodicFlow3 Φ_tilde
  -- Coordinate isomorphism ev3 : (Fin 3 → ℝ) ≃L[ℝ] Vec3
  let ev3 : (Fin 3 → ℝ) ≃L[ℝ] Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let A_pi : Set (Fin 3 → ℝ) := {u : Fin 3 → ℝ | (3 / 4 : ℝ) < ‖ev3 u‖ ∧ ‖ev3 u‖ < 5 / 4}
  let K_pi : Set (Fin 3 → ℝ) := {u : Fin 3 → ℝ | (3 / 4 : ℝ) ≤ ‖ev3 u‖ ∧ ‖ev3 u‖ ≤ 5 / 4}
  let sh_pi : Set (Fin 3 → ℝ) := {u : Fin 3 → ℝ | (1 / 2 : ℝ) < ‖ev3 u‖ ∧ ‖ev3 u‖ < 3 / 2}
  have hOpen_A : IsOpen A_pi :=
    (isOpen_lt continuous_const (continuous_norm.comp ev3.continuous)).inter
      (isOpen_lt (continuous_norm.comp ev3.continuous) continuous_const)
  have hMeas_A : MeasurableSet A_pi := hOpen_A.measurableSet
  have hA_sub_K : A_pi ⊆ K_pi := fun _ hu => ⟨hu.1.le, hu.2.le⟩
  have hK_sub_sh : K_pi ⊆ sh_pi := fun _ hu =>
    ⟨lt_of_lt_of_le (by norm_num) hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  have hA_sub_sh : A_pi ⊆ sh_pi := Subset.trans hA_sub_K hK_sub_sh
  have hev3_sh : ∀ u ∈ sh_pi, ev3 u ∈ shellO_S2 := fun _ hu => hu
  have hev3_nz : ∀ u ∈ sh_pi, ev3 u ≠ 0 := by
    intro u hu h0
    have h1 : (1 / 2 : ℝ) < ‖ev3 u‖ := hu.1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hK_comp : IsCompact K_pi := by
    have hClosed_K : IsClosed K_pi :=
      (isClosed_le continuous_const (continuous_norm.comp ev3.continuous)).inter
        (isClosed_le (continuous_norm.comp ev3.continuous) continuous_const)
    let K_vec : Set Vec3 := Metric.closedBall (0 : Vec3) 2
    have hK_img : K_pi ⊆ ev3.symm '' K_vec := by
      intro u hu
      refine ⟨ev3 u, ?_, ev3.symm_apply_apply u⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hu.2]
    exact ((isCompact_closedBall (0 : Vec3) 2).image ev3.symm.continuous).of_isClosed_subset
      hClosed_K hK_img
  -- Smoothness/continuity of sectionSurfaceGravity3 and ρ_pi on sh_pi
  have hcol : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q) :=
    fun _ hq => (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1
  rcases (sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hData.smooth_section hData.section_mapsTo hData.section_spacelike
    hData.slicing_transverse hcol).1 with ⟨W_reg, _, hS2_Wreg, _, _, hα_sm_Wreg⟩
  have hrad_cont_sh : ContinuousOn (fun u : Fin 3 → ℝ => radProjS2 (ev3 u)) sh_pi :=
    ((contDiffOn_radProjS2 (U := shellO_S2) fun x hx => by
        intro h0; have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1
        rw [h0, norm_zero] at h1; norm_num at h1).continuousOn).comp
      ev3.continuous.continuousOn hev3_sh
  have hα_S2_cont : ContinuousOn (sectionSurfaceGravity3 g T ι) unitSphere2 :=
    hα_sm_Wreg.continuousOn.mono hS2_Wreg
  let ρ_pi : (Fin 3 → ℝ) → ℝ := fun u =>
    Real.sqrt (cylMetricMat3 g ι (ev3 u)).det
  have hρ_eq : ∀ u ∈ sh_pi,
      ρ_pi u = (‖ev3 u‖ ^ 3)⁻¹ * sectionAreaDensity3 g ι (radProjS2 (ev3 u)) :=
    fun u hu => (cylMetricMat3_det_eq_and_sqrt hData (hev3_nz u hu)).2.2
  have harea_cont_S2 : ContinuousOn (sectionAreaDensity3 g ι) unitSphere2 := by
    unfold sectionAreaDensity3
    have hS2_pre : unitSphere2 ⊆ ι ⁻¹' Ω := fun _ hq => hData.section_mapsTo_domain hq
    exact Real.continuous_sqrt.comp_continuousOn
      ((contDiffOn_sectionGramMat3_det_hia hData.vacuum.smooth hData.smooth_section).continuousOn.mono
        hS2_pre)
  have hρ_cont_sh : ContinuousOn ρ_pi sh_pi := by
    have hnorm_inv : ContinuousOn (fun u : Fin 3 → ℝ => (‖ev3 u‖ ^ 3)⁻¹) sh_pi :=
      ((continuous_norm.comp ev3.continuous).pow 3).continuousOn.inv₀
        fun u hu => pow_ne_zero 3 (norm_ne_zero_iff.mpr (hev3_nz u hu))
    have harea_sh : ContinuousOn (fun u : Fin 3 → ℝ => sectionAreaDensity3 g ι (radProjS2 (ev3 u))) sh_pi :=
      harea_cont_S2.comp hrad_cont_sh fun u hu => radProjS2_mem_unitSphere2 (hev3_nz u hu)
    exact (hnorm_inv.mul harea_sh).congr fun u hu => hρ_eq u hu
  -- Step 1: Rotate A_pi by Φ_pi θ and average over θ ∈ [0, 2π]
  let Φ_pi : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun θ u => ev3.symm (Φ_rad θ (ev3 u))
  let g_fn : (Fin 3 → ℝ) → ℝ := fun u =>
    sectionSurfaceGravity3 g T ι (radProjS2 (ev3 u)) * ρ_pi u
  have hΦ_pi_jacobian : ∀ θ : ℝ,
      (∫ u in A_pi, g_fn u) =
        ∫ u in A_pi,
          sectionSurfaceGravity3 g T ι (Φ_tilde θ (radProjS2 (ev3 u))) * ρ_pi u := by
    intro θ
    have hΦr_θ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_rad θ) shellO_S2 :=
      (hΦr_sm.comp ((contDiff_const (c := θ)).prodMk contDiff_id).contDiffOn
        (fun _ hz => ⟨trivial, hz⟩)).congr fun _ _ => rfl
    have hOpen_sh : IsOpen sh_pi :=
      isOpen_shellO_S2.preimage ev3.continuous
    have hΦpi_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_pi θ) sh_pi :=
      ev3.symm.contDiff.comp_contDiffOn
        (hΦr_θ_sm.comp ev3.contDiff.contDiffOn hev3_sh)
    have hΦpi_maps : MapsTo (Φ_pi θ) A_pi A_pi := by
      intro u hu
      have hu_sh : ev3 u ∈ shellO_S2 := hA_sub_sh hu
      dsimp [A_pi, Φ_pi]
      rw [ev3.apply_symm_apply, hΦr_norm θ (ev3 u) hu_sh]
      exact hu
    have hΦpi_inv : ∀ α : ℝ, ∀ u ∈ sh_pi, Φ_pi (-α) (Φ_pi α u) = u := by
      intro α u hu
      dsimp [Φ_pi, Φ_rad]
      rw [ev3.apply_symm_apply, ← hΦr_add (-α) α (ev3 u) hu, neg_add_cancel,
          hΦr_zero (ev3 u) hu, ev3.symm_apply_apply]
    have hΦpi_inj : InjOn (Φ_pi θ) A_pi := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have h1 := congr_arg (Φ_pi (-θ)) hEq
      rwa [hΦpi_inv θ u₁ (hA_sub_sh hu₁), hΦpi_inv θ u₂ (hA_sub_sh hu₂)] at h1
    have hΦpi_img : Φ_pi θ '' A_pi = A_pi := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hΦpi_maps hu
      · intro hv
        have hu_A : Φ_pi (-θ) v ∈ A_pi := by
          have hv_sh : ev3 v ∈ shellO_S2 := hA_sub_sh hv
          dsimp [A_pi, Φ_pi]
          rw [ev3.apply_symm_apply, hΦr_norm (-θ) (ev3 v) hv_sh]
          exact hv
        refine ⟨Φ_pi (-θ) v, hu_A, ?_⟩
        have h := hΦpi_inv (-θ) v (hA_sub_sh hv)
        rwa [neg_neg] at h
    have hΦpi_fderiv : ∀ u ∈ A_pi,
        HasFDerivWithinAt (Φ_pi θ) (fderiv ℝ (Φ_pi θ) u) A_pi u := fun u hu =>
      ((hΦpi_sm.contDiffAt (hOpen_sh.mem_nhds (hA_sub_sh hu))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    -- Relate |(fderiv (Φ_pi θ) u).det| * ρ_pi (Φ_pi θ u) = ρ_pi u via cylMetricMat3 isometry
    have hdet_ρ : ∀ u ∈ A_pi,
        |(fderiv ℝ (Φ_pi θ) u).det| * ρ_pi (Φ_pi θ u) = ρ_pi u := by
      intro u hu
      let x := ev3 u
      have hx_sh : x ∈ shellO_S2 := hA_sub_sh hu
      let b_pi := Pi.basisFun ℝ (Fin 3)
      let L_u := fderiv ℝ (Φ_pi θ) u
      let J_mat : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b_pi b_pi L_u.toLinearMap
      have hJ_det : J_mat.det = L_u.det := LinearMap.det_toMatrix b_pi L_u.toLinearMap
      have hΦr_d : DifferentiableAt ℝ (Φ_rad θ) x :=
        (hΦr_θ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hx_sh)).differentiableAt (by simp)
      have hLu_eq : L_u = ev3.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (Φ_rad θ) x).comp ev3.toContinuousLinearMap) := by
        have hcomp1 : DifferentiableAt ℝ (ev3.symm ∘ Φ_rad θ) (ev3 u) :=
          ev3.symm.differentiableAt.comp (ev3 u) hΦr_d
        change fderiv ℝ ((ev3.symm ∘ Φ_rad θ) ∘ ev3) u = _
        rw [fderiv_comp u hcomp1 ev3.differentiableAt,
            fderiv_comp (ev3 u) ev3.symm.differentiableAt hΦr_d,
            ev3.fderiv, ev3.symm.fderiv]
        ext v; rfl
      have hev3_b : ∀ j : Fin 3, ev3 (b_pi j) = basisVec3 j := by
        intro j; ext k; fin_cases j <;> fin_cases k <;>
          simp [ev3, b_pi, basisVec3, EuclideanSpace.single]
      have hJ_entry : ∀ i j : Fin 3,
          J_mat i j = (fderiv ℝ (Φ_rad θ) x (basisVec3 j)) i := by
        intro i j
        have h1 : J_mat i j = L_u (b_pi j) i := by
          dsimp [J_mat, b_pi]; simp
        rw [h1, hLu_eq]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hev3_b j]
        rfl
      have hgram_eq :
          J_mat.transpose * cylMetricMat3 g ι (Φ_rad θ x) * J_mat = cylMetricMat3 g ι x := by
        ext a b
        have hlhs : (J_mat.transpose * cylMetricMat3 g ι (Φ_rad θ x) * J_mat) a b =
            bilin3 (cylMetricMat3 g ι (Φ_rad θ x))
              (fderiv ℝ (Φ_rad θ) x (basisVec3 a))
              (fderiv ℝ (Φ_rad θ) x (basisVec3 b)) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hJ_entry]
          unfold bilin3
          simp only [Fin.sum_univ_three]; ring
        have hrhs : cylMetricMat3 g ι x a b =
            bilin3 (cylMetricMat3 g ι x) (basisVec3 a) (basisVec3 b) := by
          fin_cases a <;> fin_cases b <;>
            simp [bilin3, basisVec3, EuclideanSpace.single]
        rw [hlhs, hrhs, hΦr_iso θ x hx_sh]
      have hdet_mul := congr_arg Matrix.det hgram_eq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_mul
      have hJ_sq : (L_u.det) ^ 2 * (cylMetricMat3 g ι (Φ_rad θ x)).det =
          (cylMetricMat3 g ι x).det := by
        rw [← hJ_det, sq]; linarith only [hdet_mul]
      dsimp [ρ_pi, Φ_pi, L_u]
      rw [ev3.apply_symm_apply]
      change |L_u.det| * Real.sqrt (cylMetricMat3 g ι (Φ_rad θ x)).det =
        Real.sqrt (cylMetricMat3 g ι x).det
      rw [← Real.sqrt_sq_eq_abs L_u.det, ← Real.sqrt_mul (sq_nonneg L_u.det), hJ_sq]
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) hMeas_A hΦpi_fderiv hΦpi_inj g_fn
    rw [hΦpi_img] at hjac
    rw [hjac]
    refine MeasureTheory.setIntegral_congr_fun hMeas_A fun u hu => ?_
    simp only [smul_eq_mul]
    dsimp [g_fn]
    have hu_sh : ev3 u ∈ shellO_S2 := hA_sub_sh hu
    have hrad_Φ : radProjS2 (ev3 (Φ_pi θ u)) = Φ_tilde θ (radProjS2 (ev3 u)) := by
      dsimp [Φ_pi]; rw [ev3.apply_symm_apply, hΦr_rad θ (ev3 u) hu_sh]
    rw [hrad_Φ]
    have hdet_u := hdet_ρ u hu
    calc |(fderiv ℝ (Φ_pi θ) u).det| *
          (sectionSurfaceGravity3 g T ι (Φ_tilde θ (radProjS2 (ev3 u))) * ρ_pi (Φ_pi θ u))
      _ = sectionSurfaceGravity3 g T ι (Φ_tilde θ (radProjS2 (ev3 u))) *
            (|(fderiv ℝ (Φ_pi θ) u).det| * ρ_pi (Φ_pi θ u)) := by ring
      _ = sectionSurfaceGravity3 g T ι (Φ_tilde θ (radProjS2 (ev3 u))) * ρ_pi u := by
            rw [hdet_u]
  -- Average hΦ_pi_jacobian over θ ∈ Ioc 0 (2π) and swap integrals via setIntegral_prod
  have havg_eq :
      (∫ u in A_pi, g_fn u) =
        sectionSurfaceGravity3 g T ι p_minus * (∫ u in A_pi, ρ_pi u) := by
    let F_prod : ℝ × (Fin 3 → ℝ) → ℝ :=
      fun p => sectionSurfaceGravity3 g T ι (Φ_tilde p.1 (radProjS2 (ev3 p.2))) * ρ_pi p.2
    let I_θ : Set ℝ := Ioc (0 : ℝ) (2 * Real.pi)
    let K_θ : Set ℝ := Icc (0 : ℝ) (2 * Real.pi)
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hF_cont_K : ContinuousOn F_prod (K_θ ×ˢ K_pi) := by
      have harg : ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => (p.1, radProjS2 (ev3 p.2)))
          (K_θ ×ˢ K_pi) :=
        continuous_fst.continuousOn.prodMk
          (hrad_cont_sh.comp continuous_snd.continuousOn (fun _ hp => hK_sub_sh hp.2))
      have hΦ_c : ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => Φ_tilde p.1 (radProjS2 (ev3 p.2)))
          (K_θ ×ˢ K_pi) :=
        hΦ_sm.continuousOn.comp harg fun p hp =>
          ⟨trivial, unitSphere2_subset_shellO_S2
            (radProjS2_mem_unitSphere2 (hev3_nz p.2 (hK_sub_sh hp.2)))⟩
      have hα_c : ContinuousOn
          (fun p : ℝ × (Fin 3 → ℝ) => sectionSurfaceGravity3 g T ι (Φ_tilde p.1 (radProjS2 (ev3 p.2))))
          (K_θ ×ˢ K_pi) :=
        hα_S2_cont.comp hΦ_c fun p hp =>
          hΦ_S2 p.1 (radProjS2_mem_unitSphere2 (hev3_nz p.2 (hK_sub_sh hp.2)))
      have hρ_c : ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => ρ_pi p.2) (K_θ ×ˢ K_pi) :=
        hρ_cont_sh.comp continuous_snd.continuousOn (fun _ hp => hK_sub_sh hp.2)
      exact hα_c.mul hρ_c
    have hF_int : IntegrableOn F_prod (I_θ ×ˢ A_pi) (volume.prod volume) :=
      (hF_cont_K.integrableOn_compact (isCompact_Icc.prod hK_comp)).mono_set
        (prod_mono Ioc_subset_Icc_self hA_sub_K)
    have hswap1 := MeasureTheory.setIntegral_prod F_prod hF_int
    let F_sw : (Fin 3 → ℝ) × ℝ → ℝ := fun p => F_prod (p.2, p.1)
    have hFsw_cont_K : ContinuousOn F_sw (K_pi ×ˢ K_θ) :=
      hF_cont_K.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun _ hp => ⟨hp.2, hp.1⟩
    have hFsw_int : IntegrableOn F_sw (A_pi ×ˢ I_θ) (volume.prod volume) :=
      (hFsw_cont_K.integrableOn_compact (hK_comp.prod isCompact_Icc)).mono_set
        (prod_mono hA_sub_K Ioc_subset_Icc_self)
    have hswap2 := MeasureTheory.setIntegral_prod F_sw hFsw_int
    -- MeasurePreserving Prod.swap equates ∫ in I_θ ×ˢ A_pi, F_prod with ∫ in A_pi ×ˢ I_θ, F_sw
    have hprod_eq :
        (∫ z in I_θ ×ˢ A_pi, F_prod z ∂(volume.prod volume)) =
          ∫ w in A_pi ×ˢ I_θ, F_sw w ∂(volume.prod volume) := by
      let e_comm : (Fin 3 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.prodComm
      have hpre : Prod.swap ⁻¹' (I_θ ×ˢ A_pi) = A_pi ×ˢ I_θ := by
        ext ⟨u, θ⟩; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
      have h1 := MeasureTheory.MeasurePreserving.setIntegral_preimage_emb
        (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure (Fin 3 → ℝ)))
          (ν := (volume : Measure ℝ)))
        e_comm.measurableEmbedding F_prod (I_θ ×ˢ A_pi)
      rw [hpre] at h1
      exact h1.symm
    -- Evaluate LHS: ∫ θ in I_θ, ∫ u in A_pi, F_prod (θ, u) = 2π * ∫ u in A_pi, g_fn u
    have hlhs_val :
        (∫ θ in I_θ, ∫ u in A_pi, F_prod (θ, u)) =
          (2 * Real.pi) * (∫ u in A_pi, g_fn u) := by
      have hcongr : ∀ θ : ℝ,
          (∫ u in A_pi, F_prod (θ, u)) = ∫ u in A_pi, g_fn u := fun θ => (hΦ_pi_jacobian θ).symm
      dsimp [I_θ]
      simp_rw [hcongr, ← intervalIntegral.integral_of_le h2pi_pos.le,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    -- Evaluate RHS: ∫ u in A_pi, ∫ θ in I_θ, F_sw (u, θ) = 2π * α_0(p_minus) * ∫ u in A_pi, ρ_pi u
    have hrhs_val :
        (∫ u in A_pi, ∫ θ in I_θ, F_sw (u, θ)) =
          (2 * Real.pi) * sectionSurfaceGravity3 g T ι p_minus * (∫ u in A_pi, ρ_pi u) := by
      have hpt : ∀ u ∈ A_pi,
          (∫ θ in I_θ, F_sw (u, θ)) =
            ((2 * Real.pi) * sectionSurfaceGravity3 g T ι p_minus) * ρ_pi u := by
        intro u hu
        have hq : radProjS2 (ev3 u) ∈ unitSphere2 :=
          radProjS2_mem_unitSphere2 (hev3_nz u (hA_sub_sh hu))
        dsimp [F_sw, F_prod, I_θ]
        rw [← intervalIntegral.integral_of_le h2pi_pos.le,
            intervalIntegral.integral_mul_const, horbit_const _ hq]
      rw [MeasureTheory.setIntegral_congr_fun hMeas_A hpt, MeasureTheory.integral_const_mul]
    have hcomb := (hswap1.symm.trans (hprod_eq.trans hswap2)).symm
    rw [hlhs_val, hrhs_val] at hcomb
    have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
    exact mul_left_cancel₀ h2pi_ne (by linarith)
  -- Step 2: 3D spherical chart ψ_sph : B_box → A_pi evaluates ∫_{A_pi} F(radProjS2(ev3 u)) * ρ_pi u
  let B_box : Set (Fin 3 → ℝ) :=
    {w : Fin 3 → ℝ |
      w 0 ∈ Ioo (3 / 4 : ℝ) (5 / 4) ∧
      w 1 ∈ Ioo (-1 : ℝ) 1 ∧
      w 2 ∈ Ioo (0 : ℝ) (2 * Real.pi)}
  have hOpen_B : IsOpen B_box :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).inter
    (((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)).inter
     ((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const)))
  have hMeas_B : MeasurableSet B_box := hOpen_B.measurableSet
  let ψ_sph : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w => ![w 0 * Real.sqrt (1 - (w 1) ^ 2) * Real.cos (w 2),
               w 0 * Real.sqrt (1 - (w 1) ^ 2) * Real.sin (w 2),
               w 0 * w 1]
  have hψ_ev3 : ∀ w : Fin 3 → ℝ, ev3 (ψ_sph w) = w 0 • sphereChart2 (w 1) (w 2) := by
    intro w; ext i; fin_cases i <;> simp [ev3, ψ_sph, sphereChart2, mkVec3] <;> ring
  -- Derivative & Jacobian determinant |(fderiv ψ_sph w).det| = (w 0) ^ 2 on B_box
  let U_sph : Set (Fin 3 → ℝ) := {w : Fin 3 → ℝ | (w 1) ^ 2 < 1}
  have hOpen_Usph : IsOpen U_sph :=
    isOpen_lt ((continuous_apply 1).pow 2) continuous_const
  have hB_sub_U : B_box ⊆ U_sph := by
    intro w hw
    have hy1 : -1 < w 1 := hw.2.1.1
    have hy2 : w 1 < 1 := hw.2.1.2
    change (w 1) ^ 2 < 1
    nlinarith only [hy1, hy2]
  have hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ_sph U_sph := by
    rw [contDiffOn_pi]
    intro i
    have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Fin 3 → ℝ => w 0) U_sph :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).contDiffOn
    have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Fin 3 → ℝ => w 1) U_sph :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).contDiffOn
    have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Fin 3 → ℝ => w 2) U_sph :=
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).contDiffOn
    have hρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Fin 3 → ℝ => Real.sqrt (1 - (w 1) ^ 2)) U_sph :=
      (contDiffOn_const.sub (hy.pow 2)).sqrt fun w (hw : (w 1) ^ 2 < 1) => by linarith
    fin_cases i
    · exact ((hr.mul hρ).mul (Real.contDiff_cos.comp_contDiffOn hφ)).congr fun _ _ => rfl
    · exact ((hr.mul hρ).mul (Real.contDiff_sin.comp_contDiffOn hφ)).congr fun _ _ => rfl
    · exact (hr.mul hy).congr fun _ _ => rfl
  have hψ_det : ∀ w ∈ B_box, |(fderiv ℝ ψ_sph w).det| = (w 0) ^ 2 := by
    intro w hw
    have hy_sq : (w 1) ^ 2 < 1 := hB_sub_U hw
    have h1my_pos : 0 < 1 - (w 1) ^ 2 := by linarith
    let ρ_y := Real.sqrt (1 - (w 1) ^ 2)
    have hρ_pos : 0 < ρ_y := Real.sqrt_pos.mpr h1my_pos
    have hρ_sq : ρ_y ^ 2 = 1 - (w 1) ^ 2 := Real.sq_sqrt h1my_pos.le
    let b_pi := Pi.basisFun ℝ (Fin 3)
    let J_w : Matrix (Fin 3) (Fin 3) ℝ :=
      LinearMap.toMatrix b_pi b_pi (fderiv ℝ ψ_sph w).toLinearMap
    have hJ_det : J_w.det = (fderiv ℝ ψ_sph w).det :=
      LinearMap.det_toMatrix b_pi (fderiv ℝ ψ_sph w).toLinearMap
    have hψ_d : DifferentiableAt ℝ ψ_sph w :=
      (hψ_sm.contDiffAt (hOpen_Usph.mem_nhds hy_sq)).differentiableAt (by simp)
    -- Partial derivative helper for J_w i j = d/dt|_{t=0} ψ_sph (w + t • b_pi j) i
    have hentry : ∀ (i j : Fin 3),
        HasDerivAt (fun t : ℝ => ψ_sph (w + t • b_pi j) i) (J_w i j) 0 := by
      intro i j
      have hJij : J_w i j = (fderiv ℝ ψ_sph w (b_pi j)) i := by
        dsimp [J_w, b_pi]; simp
      rw [hJij]
      have hline : HasDerivAt (fun t : ℝ => w + t • b_pi j) (b_pi j) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) w).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (b_pi j))
        dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
      have hf : HasFDerivAt (fun u : Fin 3 → ℝ => ψ_sph u i)
          ((ContinuousLinearMap.proj i).comp (fderiv ℝ ψ_sph w)) (w + (0 : ℝ) • b_pi j) := by
        simp only [zero_smul, add_zero]
        exact (ContinuousLinearMap.proj i).hasFDerivAt.comp w hψ_d.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun t => w + t • b_pi j) 0 hf hline
    have hcol0 : ∀ i : Fin 3,
        J_w i 0 = (![ρ_y * Real.cos (w 2), ρ_y * Real.sin (w 2), w 1] : Fin 3 → ℝ) i := by
      intro i
      fin_cases i
      · have h1 := hentry 0 0
        have h2 : HasDerivAt (fun t : ℝ => (w 0 + t) * ρ_y * Real.cos (w 2))
            (ρ_y * Real.cos (w 2)) 0 := by
          have hd := (((hasDerivAt_id (0 : ℝ)).const_add (w 0)).mul_const ρ_y).mul_const
            (Real.cos (w 2))
          dsimp only [id_eq] at hd
          exact hd.congr_deriv (by ring)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 0) 0) =
            fun t : ℝ => (w 0 + t) * ρ_y * Real.cos (w 2) := by
          ext t; simp [ψ_sph, ρ_y, b_pi]
        rw [hfn] at h1; exact h1.unique h2
      · have h1 := hentry 1 0
        have h2 : HasDerivAt (fun t : ℝ => (w 0 + t) * ρ_y * Real.sin (w 2))
            (ρ_y * Real.sin (w 2)) 0 := by
          have hd := (((hasDerivAt_id (0 : ℝ)).const_add (w 0)).mul_const ρ_y).mul_const
            (Real.sin (w 2))
          dsimp only [id_eq] at hd
          exact hd.congr_deriv (by ring)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 0) 1) =
            fun t : ℝ => (w 0 + t) * ρ_y * Real.sin (w 2) := by
          ext t; simp [ψ_sph, ρ_y, b_pi]
        rw [hfn] at h1; exact h1.unique h2
      · have h1 := hentry 2 0
        have h2 : HasDerivAt (fun t : ℝ => (w 0 + t) * w 1) (w 1) 0 := by
          have hd := ((hasDerivAt_id (0 : ℝ)).const_add (w 0)).mul_const (w 1)
          dsimp only [id_eq] at hd
          exact hd.congr_deriv (by ring)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 0) 2) =
            fun t : ℝ => (w 0 + t) * w 1 := by
          ext t; simp [ψ_sph, b_pi]
        rw [hfn] at h1; exact h1.unique h2
    have hcol1 : ∀ i : Fin 3,
        J_w i 1 =
          (![w 0 * (-w 1 / ρ_y) * Real.cos (w 2),
             w 0 * (-w 1 / ρ_y) * Real.sin (w 2),
             w 0] : Fin 3 → ℝ) i := by
      have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (w 1 + t) ^ 2))
          (-w 1 / ρ_y) 0 := by
        have hpoly : HasDerivAt (fun t : ℝ => 1 - (w 1 + t) ^ 2) (-2 * w 1) 0 := by
          have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
            (((hasDerivAt_id (0 : ℝ)).const_add (w 1)).fun_pow 2)
          dsimp only [id_eq] at hd
          exact hd.congr_deriv (by ring)
        have hs := hpoly.sqrt (by rw [add_zero]; exact h1my_pos.ne')
        refine hs.congr_deriv ?_
        dsimp [ρ_y]; rw [add_zero]; field_simp [hρ_pos.ne']
      intro i
      fin_cases i
      · have h1 := hentry 0 1
        have h2 := (hsqrt_d.const_mul (w 0)).mul_const (Real.cos (w 2))
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 1) 0) =
            fun t : ℝ => w 0 * Real.sqrt (1 - (w 1 + t) ^ 2) * Real.cos (w 2) := by
          ext t; simp [ψ_sph, b_pi]
        rw [hfn] at h1; exact h1.unique h2
      · have h1 := hentry 1 1
        have h2 := (hsqrt_d.const_mul (w 0)).mul_const (Real.sin (w 2))
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 1) 1) =
            fun t : ℝ => w 0 * Real.sqrt (1 - (w 1 + t) ^ 2) * Real.sin (w 2) := by
          ext t; simp [ψ_sph, b_pi]
        rw [hfn] at h1; exact h1.unique h2
      · have h1 := hentry 2 1
        have h2 : HasDerivAt (fun t : ℝ => w 0 * (w 1 + t)) (w 0) 0 := by
          have hd := ((hasDerivAt_id (0 : ℝ)).const_add (w 1)).const_mul (w 0)
          dsimp only [id_eq] at hd
          exact hd.congr_deriv (by ring)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 1) 2) =
            fun t : ℝ => w 0 * (w 1 + t) := by
          ext t; simp [ψ_sph, b_pi]
        rw [hfn] at h1; exact h1.unique h2
    have hcol2 : ∀ i : Fin 3,
        J_w i 2 =
          (![-w 0 * ρ_y * Real.sin (w 2),
             w 0 * ρ_y * Real.cos (w 2),
             0] : Fin 3 → ℝ) i := by
      intro i
      fin_cases i
      · have h1 := hentry 0 2
        have hcos_d : HasDerivAt (fun t : ℝ => Real.cos (w 2 + t)) (-Real.sin (w 2)) 0 := by
          have hc := (Real.hasDerivAt_cos (w 2 + 0)).scomp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).const_add (w 2))
          rw [add_zero, one_smul] at hc; exact hc
        have h2 : HasDerivAt (fun t : ℝ => (w 0 * ρ_y) * Real.cos (w 2 + t))
            (-w 0 * ρ_y * Real.sin (w 2)) 0 :=
          (hcos_d.const_mul (w 0 * ρ_y)).congr_deriv (by ring)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 2) 0) =
            fun t : ℝ => (w 0 * ρ_y) * Real.cos (w 2 + t) := by
          ext t; simp [ψ_sph, ρ_y, b_pi]
        rw [hfn] at h1; exact h1.unique h2
      · have h1 := hentry 1 2
        have hsin_d : HasDerivAt (fun t : ℝ => Real.sin (w 2 + t)) (Real.cos (w 2)) 0 := by
          have hs := (Real.hasDerivAt_sin (w 2 + 0)).scomp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).const_add (w 2))
          rw [add_zero, one_smul] at hs; exact hs
        have h2 : HasDerivAt (fun t : ℝ => (w 0 * ρ_y) * Real.sin (w 2 + t))
            (w 0 * ρ_y * Real.cos (w 2)) 0 :=
          (hsin_d.const_mul (w 0 * ρ_y)).congr_deriv (by ring)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 2) 1) =
            fun t : ℝ => (w 0 * ρ_y) * Real.sin (w 2 + t) := by
          ext t; simp [ψ_sph, ρ_y, b_pi]
        rw [hfn] at h1; exact h1.unique h2
      · have h1 := hentry 2 2
        have h2 : HasDerivAt (fun _ : ℝ => w 0 * w 1) 0 0 := hasDerivAt_const 0 (w 0 * w 1)
        have hfn : (fun t : ℝ => ψ_sph (w + t • b_pi 2) 2) = fun _ : ℝ => w 0 * w 1 := by
          ext t; simp [ψ_sph, b_pi]
        rw [hfn] at h1; exact h1.unique h2
    have hdet_val : J_w.det = -(w 0) ^ 2 := by
      rw [Matrix.det_fin_three,
          hcol0 0, hcol0 1, hcol0 2,
          hcol1 0, hcol1 1, hcol1 2,
          hcol2 0, hcol2 1, hcol2 2]
      dsimp
      have hcs := Real.cos_sq_add_sin_sq (w 2)
      field_simp [hρ_pos.ne']
      linear_combination -(w 0) ^ 2 * ((w 1) ^ 2 + ρ_y ^ 2) * hcs - (w 0) ^ 2 * hρ_sq
    rw [← hJ_det, hdet_val, abs_neg, abs_of_nonneg (sq_nonneg (w 0))]
  -- Injectivity and image properties of ψ_sph on B_box
  have hψ_maps : MapsTo ψ_sph B_box A_pi := by
    intro w hw
    have hr_pos : 0 < w 0 := lt_trans (by norm_num) hw.1.1
    have hy_Icc : w 1 ∈ Icc (-1 : ℝ) 1 := ⟨hw.2.1.1.le, hw.2.1.2.le⟩
    have hS2 : ‖sphereChart2 (w 1) (w 2)‖ = 1 := sphereChart2_mem_unitSphere2 hy_Icc (w 2)
    have hnorm : ‖ev3 (ψ_sph w)‖ = w 0 := by
      rw [hψ_ev3 w, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hS2, mul_one]
    exact ⟨by rw [hnorm]; exact hw.1.1, by rw [hnorm]; exact hw.1.2⟩
  have hψ_inj : InjOn ψ_sph B_box := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hr1_pos : 0 < w₁ 0 := lt_trans (by norm_num) hw₁.1.1
    have hr2_pos : 0 < w₂ 0 := lt_trans (by norm_num) hw₂.1.1
    have hS1 : ‖sphereChart2 (w₁ 1) (w₁ 2)‖ = 1 :=
      sphereChart2_mem_unitSphere2 ⟨hw₁.2.1.1.le, hw₁.2.1.2.le⟩ (w₁ 2)
    have hS2 : ‖sphereChart2 (w₂ 1) (w₂ 2)‖ = 1 :=
      sphereChart2_mem_unitSphere2 ⟨hw₂.2.1.1.le, hw₂.2.1.2.le⟩ (w₂ 2)
    have hr_eq : w₁ 0 = w₂ 0 := by
      have hn := congr_arg (fun u => ‖ev3 u‖) hEq
      rw [hψ_ev3 w₁, hψ_ev3 w₂, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hr1_pos, abs_of_pos hr2_pos, hS1, hS2, mul_one, mul_one] at hn
      exact hn
    have hy_eq : w₁ 1 = w₂ 1 := by
      have hc2 := congr_fun hEq 2
      dsimp [ψ_sph] at hc2
      rw [hr_eq] at hc2
      exact mul_left_cancel₀ hr2_pos.ne' hc2
    have h1my_pos : 0 < 1 - (w₂ 1) ^ 2 := by
      have h1 : (w₂ 1) ^ 2 < 1 := hB_sub_U hw₂
      linarith
    have hρ_pos : 0 < Real.sqrt (1 - (w₂ 1) ^ 2) := Real.sqrt_pos.mpr h1my_pos
    have hfactor_ne : w₂ 0 * Real.sqrt (1 - (w₂ 1) ^ 2) ≠ 0 :=
      mul_ne_zero hr2_pos.ne' hρ_pos.ne'
    have hcos_eq : Real.cos (w₁ 2) = Real.cos (w₂ 2) := by
      have hc0 := congr_fun hEq 0
      dsimp [ψ_sph] at hc0
      rw [hr_eq, hy_eq] at hc0
      exact mul_left_cancel₀ hfactor_ne hc0
    have hsin_eq : Real.sin (w₁ 2) = Real.sin (w₂ 2) := by
      have hc1 := congr_fun hEq 1
      dsimp [ψ_sph] at hc1
      rw [hr_eq, hy_eq] at hc1
      exact mul_left_cancel₀ hfactor_ne hc1
    have hφ_eq : w₁ 2 = w₂ 2 := by
      have hdiff_cos : Real.cos ((w₁ 2 - w₂ 2) / 2) ^ 2 = 1 := by
        have h1 : Real.cos (w₁ 2 - w₂ 2) = 1 := by
          rw [Real.cos_sub, hcos_eq, hsin_eq]
          have hcs := Real.cos_sq_add_sin_sq (w₂ 2)
          linarith
        have h2 := Real.cos_two_mul ((w₁ 2 - w₂ 2) / 2)
        have htwo : 2 * ((w₁ 2 - w₂ 2) / 2) = w₁ 2 - w₂ 2 := by ring
        rw [htwo, h1] at h2
        linarith
      have hsin_half_zero : Real.sin ((w₁ 2 - w₂ 2) / 2) = 0 := by
        have hcs := Real.cos_sq_add_sin_sq ((w₁ 2 - w₂ 2) / 2)
        have hs2 : Real.sin ((w₁ 2 - w₂ 2) / 2) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hs2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hneg : (w₂ 2 - w₁ 2) / 2 ∈ Ioo (0 : ℝ) Real.pi :=
          ⟨by linarith [hw₁.2.2.1, hw₂.2.2.2], by linarith [hw₁.2.2.1, hw₂.2.2.2]⟩
        have hpos_sin : 0 < Real.sin ((w₂ 2 - w₁ 2) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi hneg.1 hneg.2
        have hneg_arg : (w₁ 2 - w₂ 2) / 2 = -((w₂ 2 - w₁ 2) / 2) := by ring
        rw [hneg_arg, Real.sin_neg] at hsin_half_zero
        linarith
      · have hpos : (w₁ 2 - w₂ 2) / 2 ∈ Ioo (0 : ℝ) Real.pi :=
          ⟨by linarith [hw₁.2.2.2, hw₂.2.2.1], by linarith [hw₁.2.2.2, hw₂.2.2.1]⟩
        have hpos_sin : 0 < Real.sin ((w₁ 2 - w₂ 2) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi hpos.1 hpos.2
        linarith
    ext i
    fin_cases i
    · exact hr_eq
    · exact hy_eq
    · exact hφ_eq
  -- Complement A_pi \ (ψ_sph '' B_box) is contained in the hyperplane {u | u 1 = 0} of measure 0
  have hae_img : (ψ_sph '' B_box : Set (Fin 3 → ℝ)) =ᵐ[volume] A_pi := by
    rw [MeasureTheory.ae_eq_set]
    have hdiff1 : ψ_sph '' B_box \ A_pi = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨_, hw, hwx⟩, hnot⟩ => hnot (hwx ▸ hψ_maps hw)
    refine ⟨by rw [hdiff1, MeasureTheory.measure_empty], ?_⟩
    let H_sub : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj (1 : Fin 3))
    have hH_ne_top : H_sub ≠ ⊤ := by
      intro htop
      have hmem : (fun _ : Fin 3 => (1 : ℝ)) ∈ H_sub := htop ▸ Submodule.mem_top
      change (1 : ℝ) = 0 at hmem
      norm_num at hmem
    have hH_zero : volume (H_sub : Set (Fin 3 → ℝ)) = 0 :=
      MeasureTheory.Measure.addHaar_submodule volume H_sub hH_ne_top
    refine MeasureTheory.measure_mono_null (t := (H_sub : Set (Fin 3 → ℝ))) ?_ hH_zero
    intro u ⟨hu_A, hu_not⟩
    change u 1 = 0
    by_contra hu1_ne
    let r : ℝ := ‖ev3 u‖
    have hr_Ioo : r ∈ Ioo (3 / 4 : ℝ) (5 / 4) := hu_A
    have hr_pos : 0 < r := lt_trans (by norm_num) hr_Ioo.1
    let q : Vec3 := radProjS2 (ev3 u)
    have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 (hev3_nz u (hA_sub_sh hu_A))
    have hq_sum := unitSphere2_sq_sum hq_S2
    have hq1_ne : q 1 ≠ 0 := by
      have h1 : q 1 = r⁻¹ * u 1 := rfl
      rw [h1]; exact mul_ne_zero (inv_ne_zero hr_pos.ne') hu1_ne
    let y : ℝ := q 2
    have h1my_pos : 0 < 1 - y ^ 2 := by
      have hsq1 : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero hq1_ne
      have hsq0 : 0 ≤ (q 0) ^ 2 := sq_nonneg (q 0)
      dsimp [y]; linarith
    have hy_Ioo : y ∈ Ioo (-1 : ℝ) 1 := by
      have h1 : y ^ 2 < 1 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    let ρ_y : ℝ := Real.sqrt (1 - y ^ 2)
    have hρ_pos : 0 < ρ_y := Real.sqrt_pos.mpr h1my_pos
    have hρ_sq : ρ_y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1my_pos.le
    let c₀ : ℝ := q 0 / ρ_y
    let s₀ : ℝ := q 1 / ρ_y
    have hcs_sq : c₀ ^ 2 + s₀ ^ 2 = 1 := by
      dsimp [c₀, s₀]
      field_simp [hρ_pos.ne']
      rw [hρ_sq]; dsimp [y]; linarith
    have hc_le : -1 ≤ c₀ ∧ c₀ ≤ 1 := by
      have hs2 : 0 ≤ s₀ ^ 2 := sq_nonneg s₀
      exact ⟨by nlinarith, by nlinarith⟩
    have hs_ne : s₀ ≠ 0 := div_ne_zero hq1_ne hρ_pos.ne'
    have hc_Ioo : -1 < c₀ ∧ c₀ < 1 := by
      have hs_pos : 0 < s₀ ^ 2 := sq_pos_of_ne_zero hs_ne
      have hc2_lt : c₀ ^ 2 < 1 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    let φ : ℝ := if 0 < s₀ then Real.arccos c₀ else 2 * Real.pi - Real.arccos c₀
    have harc_pos : 0 < Real.arccos c₀ := Real.arccos_pos.mpr hc_Ioo.2
    have harc_lt_pi : Real.arccos c₀ < Real.pi := Real.arccos_lt_pi.mpr hc_Ioo.1
    have hφ_Ioo : φ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
      dsimp [φ]
      split_ifs
      · exact ⟨harc_pos, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith, by linarith⟩
    have hcos_φ : Real.cos φ = c₀ := by
      dsimp [φ]
      split_ifs
      · exact Real.cos_arccos hc_le.1 hc_le.2
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hc_le.1 hc_le.2]
    have hsin_φ : Real.sin φ = s₀ := by
      have hsqrt_c : Real.sqrt (1 - c₀ ^ 2) = |s₀| := by
        have h1 : 1 - c₀ ^ 2 = s₀ ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
      dsimp [φ]
      split_ifs with hs_pos
      · rw [Real.sin_arccos, hsqrt_c, abs_of_pos hs_pos]
      · have hs_neg : s₀ < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_ne
        have hsub : 2 * Real.pi - Real.arccos c₀ = -(Real.arccos c₀ - 2 * Real.pi) := by ring
        rw [hsub, Real.sin_neg, Real.sin_sub_two_pi, Real.sin_arccos, hsqrt_c,
            abs_of_neg hs_neg, neg_neg]
    let w : Fin 3 → ℝ := ![r, y, φ]
    have hw_B : w ∈ B_box := ⟨hr_Ioo, hy_Ioo, hφ_Ioo⟩
    have hψ_w : ψ_sph w = u := by
      ext i
      have hq_i : ∀ k : Fin 3, r * q k = u k := by
        intro k
        change r * (r⁻¹ * u k) = u k
        rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      fin_cases i
      · dsimp [ψ_sph, w]
        change r * ρ_y * Real.cos φ = u 0
        rw [hcos_φ]
        dsimp [c₀]
        rw [mul_assoc, mul_div_cancel₀ _ hρ_pos.ne', hq_i 0]
      · dsimp [ψ_sph, w]
        change r * ρ_y * Real.sin φ = u 1
        rw [hsin_φ]
        dsimp [s₀]
        rw [mul_assoc, mul_div_cancel₀ _ hρ_pos.ne', hq_i 1]
      · dsimp [ψ_sph, w, y]
        exact hq_i 2
    exact hu_not ⟨w, hw_B, hψ_w⟩
  -- General spherical-shell integral evaluation formula on A_pi via Fubini on B_box
  have hshell_fubini : ∀ {F : Vec3 → ℝ}, ContinuousOn F unitSphere2 →
      (∫ u in A_pi, F (radProjS2 (ev3 u)) * ρ_pi u) =
        (∫ r in (3 / 4 : ℝ)..(5 / 4), r⁻¹) *
          (∫ y in (-1 : ℝ)..1,
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (sphereChart2 y φ) * sectionAreaDensity3 g ι (sphereChart2 y φ)) := by
    intro F hF_cont
    have hψ_fd : ∀ w ∈ B_box, HasFDerivWithinAt ψ_sph (fderiv ℝ ψ_sph w) B_box w := fun w hw =>
      ((hψ_sm.contDiffAt (hOpen_Usph.mem_nhds (hB_sub_U hw))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    rw [← MeasureTheory.setIntegral_congr_set hae_img,
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
          (μ := volume) hMeas_B hψ_fd hψ_inj]
    have hpt_B : ∀ w ∈ B_box,
        |(fderiv ℝ ψ_sph w).det| •
          (F (radProjS2 (ev3 (ψ_sph w))) * ρ_pi (ψ_sph w)) =
        (w 0)⁻¹ * (F (sphereChart2 (w 1) (w 2)) *
          sectionAreaDensity3 g ι (sphereChart2 (w 1) (w 2))) := by
      intro w hw
      have hr_pos : 0 < w 0 := lt_trans (by norm_num) hw.1.1
      have hS2 : sphereChart2 (w 1) (w 2) ∈ unitSphere2 :=
        sphereChart2_mem_unitSphere2 ⟨hw.2.1.1.le, hw.2.1.2.le⟩ (w 2)
      have hS2_norm : ‖sphereChart2 (w 1) (w 2)‖ = 1 := hS2
      have hw_sh : ψ_sph w ∈ sh_pi := hA_sub_sh (hψ_maps hw)
      have hrad_w : radProjS2 (ev3 (ψ_sph w)) = sphereChart2 (w 1) (w 2) := by
        rw [hψ_ev3 w, radProjS2_smul_pos hr_pos, radProjS2_eq_self hS2]
      have hnorm_w : ‖ev3 (ψ_sph w)‖ = w 0 := by
        rw [hψ_ev3 w, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hS2_norm, mul_one]
      rw [smul_eq_mul, hψ_det w hw, hρ_eq (ψ_sph w) hw_sh, hrad_w, hnorm_w]
      field_simp [hr_pos.ne']
    rw [MeasureTheory.setIntegral_congr_fun hMeas_B hpt_B]
    -- Push B_box ⊆ (Fin 3 → ℝ) to Ioo (3/4) (5/4) ×ˢ (Ioo (-1) 1 ×ˢ Ioo 0 (2π)) ⊆ ℝ × (ℝ × ℝ)
    let e_split : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
    have hmp_split : MeasurePreserving e_split volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasureTheory.MeasurePreserving.id volume).prod
          (MeasureTheory.volume_preserving_finTwoArrow ℝ))
    let Ir : Set ℝ := Ioo (3 / 4 : ℝ) (5 / 4)
    let Iy : Set ℝ := Ioo (-1 : ℝ) 1
    let Iφ : Set ℝ := Ioo (0 : ℝ) (2 * Real.pi)
    have hpre_box : e_split ⁻¹' (Ir ×ˢ (Iy ×ˢ Iφ)) = B_box := by
      ext w
      constructor <;> intro hw <;> exact hw
    let H_3 : ℝ × (ℝ × ℝ) → ℝ :=
      fun p => p.1⁻¹ * (F (sphereChart2 p.2.1 p.2.2) *
        sectionAreaDensity3 g ι (sphereChart2 p.2.1 p.2.2))
    have hpre_int := hmp_split.setIntegral_preimage_emb e_split.measurableEmbedding
      H_3 (Ir ×ˢ (Iy ×ˢ Iφ))
    rw [hpre_box] at hpre_int
    have hcongr_w : ∀ w ∈ B_box,
        (w 0)⁻¹ * (F (sphereChart2 (w 1) (w 2)) *
          sectionAreaDensity3 g ι (sphereChart2 (w 1) (w 2))) = H_3 (e_split w) := by
      intro w _; rfl
    rw [MeasureTheory.setIntegral_congr_fun hMeas_B hcongr_w, hpre_int]
    -- Iterated Fubini on ℝ × (ℝ × ℝ)
    let Kr : Set ℝ := Icc (3 / 4 : ℝ) (5 / 4)
    let Ky : Set ℝ := Icc (-1 : ℝ) 1
    let Kφ : Set ℝ := Icc (0 : ℝ) (2 * Real.pi)
    let G_2 : ℝ × ℝ → ℝ :=
      fun q => F (sphereChart2 q.1 q.2) * sectionAreaDensity3 g ι (sphereChart2 q.1 q.2)
    have hG2_cont : ContinuousOn G_2 (Ky ×ˢ Kφ) := by
      have hsc_c : ContinuousOn (fun q : ℝ × ℝ => sphereChart2 q.1 q.2) (Ky ×ˢ Kφ) :=
        continuous_sphereChart2.continuousOn
      have hsc_mem : ∀ q ∈ Ky ×ˢ Kφ, sphereChart2 q.1 q.2 ∈ unitSphere2 :=
        fun q hq => sphereChart2_mem_unitSphere2 hq.1 q.2
      exact (hF_cont.comp hsc_c hsc_mem).mul (harea_cont_S2.comp hsc_c hsc_mem)
    have hH3_cont : ContinuousOn H_3 (Kr ×ˢ (Ky ×ˢ Kφ)) := by
      have hr_inv : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.1⁻¹) (Kr ×ˢ (Ky ×ˢ Kφ)) :=
        continuous_fst.continuousOn.inv₀ fun p hp => (lt_of_lt_of_le (by norm_num) hp.1.1).ne'
      exact hr_inv.mul (hG2_cont.comp continuous_snd.continuousOn fun _ hp => hp.2)
    have hH3_int : IntegrableOn H_3 (Ir ×ˢ (Iy ×ˢ Iφ)) (volume.prod volume) :=
      (hH3_cont.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hG2_int : IntegrableOn G_2 (Iy ×ˢ Iφ) (volume.prod volume) :=
      (hG2_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    change (∫ z in Ir ×ˢ (Iy ×ˢ Iφ), H_3 z ∂(volume.prod volume)) = _
    rw [MeasureTheory.setIntegral_prod H_3 hH3_int]
    have hpull_r : ∀ r : ℝ,
        (∫ q in Iy ×ˢ Iφ, H_3 (r, q)) =
          r⁻¹ * (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G_2 (y, φ)) := by
      intro r
      dsimp [H_3]
      change (∫ q in Iy ×ˢ Iφ, r⁻¹ * G_2 q ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_prod G_2 hG2_int]
      congr 1
      rw [MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc),
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc),
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp_rw [hpull_r]
    rw [MeasureTheory.integral_mul_const,
        MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc),
        ← intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)]
  -- Step 3: Apply hshell_fubini to F = sectionSurfaceGravity3 and F = 1
  have hg_int_zero : (∫ u in A_pi, g_fn u) = 0 := by
    dsimp [g_fn]
    rw [hshell_fubini hα_S2_cont]
    change (∫ r in (3 / 4 : ℝ)..(5 / 4), r⁻¹) * totalSurfaceGravityIntegral4 g T ι = 0
    rw [hData.zero_mean_surface_gravity, mul_zero]
  have hρ_int_pos : 0 < ∫ u in A_pi, ρ_pi u := by
    have h1 : (∫ u in A_pi, ρ_pi u) =
        ∫ u in A_pi, (fun _ : Vec3 => (1 : ℝ)) (radProjS2 (ev3 u)) * ρ_pi u := by
      simp only [one_mul]
    rw [h1, hshell_fubini continuousOn_const]
    simp only [one_mul]
    -- Positivity of ∫ r in 3/4..5/4, r⁻¹
    have hr_int_pos : 0 < ∫ r in (3 / 4 : ℝ)..(5 / 4), r⁻¹ := by
      have hr_cont : ContinuousOn (fun r : ℝ => r⁻¹) (Icc (3 / 4 : ℝ) (5 / 4)) :=
        continuousOn_id.inv₀ fun r hr => (lt_of_lt_of_le (by norm_num) hr.1).ne'
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)
        (intervalIntegrable_const (c := (4 / 5 : ℝ)))
        (hr_cont.intervalIntegrable_of_Icc (by norm_num))
        (fun r hr => by
          have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
          change (4 / 5 : ℝ) ≤ r⁻¹
          rw [le_inv_comm₀ (by norm_num) hr_pos]
          linarith [hr.2])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    -- Positivity of ∫ y in -1..1, ∫ φ in 0..2π, sectionAreaDensity3 g ι (sphereChart2 y φ)
    have harea_pos_S2 : ∀ q ∈ unitSphere2, 0 < sectionAreaDensity3 g ι q := by
      intro q hq
      have hLor_q := hData.vacuum.lorentzian (ι q) (hData.section_mapsTo_domain hq)
      exact Real.sqrt_pos.mpr
        (sectionGramMat3_det_pos hq hLor_q.isSymm (hData.section_spacelike q hq))
    rcases isCompact_unitSphere2.exists_isMinOn ⟨p_minus, hp_minus⟩ harea_cont_S2 with
      ⟨q_min, hq_min_S2, hq_min_le⟩
    let m₀ : ℝ := sectionAreaDensity3 g ι q_min
    have hm₀_pos : 0 < m₀ := harea_pos_S2 q_min hq_min_S2
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsc_area_cont : ContinuousOn
        (fun p : ℝ × ℝ => sectionAreaDensity3 g ι (sphereChart2 p.1 p.2))
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      harea_cont_S2.comp continuous_sphereChart2.continuousOn
        fun p hp => sphereChart2_mem_unitSphere2 hp.1 p.2
    let R_2 : Set (ℝ × ℝ) := Ioc (-1 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)
    have hMeas_R2 : MeasurableSet R_2 := measurableSet_Ioc.prod measurableSet_Ioc
    have hR2_sub : R_2 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
      prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hsc_R2_int : IntegrableOn
        (fun p : ℝ × ℝ => sectionAreaDensity3 g ι (sphereChart2 p.1 p.2))
        R_2 (volume.prod volume) :=
      (hsc_area_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hR2_sub
    have hconst_R2_int : IntegrableOn (fun _ : ℝ × ℝ => m₀) R_2 (volume.prod volume) :=
      (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hR2_sub
    have hmono_R2 :
        (∫ _ in R_2, m₀ ∂(volume.prod volume)) ≤
          ∫ p in R_2, sectionAreaDensity3 g ι (sphereChart2 p.1 p.2) ∂(volume.prod volume) :=
      MeasureTheory.setIntegral_mono_on hconst_R2_int hsc_R2_int hMeas_R2 fun p hp =>
        hq_min_le (sphereChart2_mem_unitSphere2 (Ioc_subset_Icc_self hp.1) p.2)
    have hprod_area :
        (∫ p in R_2, sectionAreaDensity3 g ι (sphereChart2 p.1 p.2) ∂(volume.prod volume)) =
          ∫ y in (-1 : ℝ)..1,
            ∫ φ in (0 : ℝ)..(2 * Real.pi), sectionAreaDensity3 g ι (sphereChart2 y φ) := by
      dsimp [R_2]
      rw [MeasureTheory.setIntegral_prod _ hsc_R2_int,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    have hprod_const :
        (∫ _ in R_2, m₀ ∂(volume.prod volume)) = 2 * ((2 * Real.pi) * m₀) := by
      dsimp [R_2]
      rw [MeasureTheory.setIntegral_prod _ hconst_R2_int,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      simp only [← intervalIntegral.integral_of_le h2pi_pos.le,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have harea_int_pos :
        0 < ∫ y in (-1 : ℝ)..1,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), sectionAreaDensity3 g ι (sphereChart2 y φ) := by
      rw [← hprod_area]
      rw [hprod_const] at hmono_R2
      have hpos_m : 0 < 2 * ((2 * Real.pi) * m₀) := by positivity
      linarith
    exact mul_pos hr_int_pos harea_int_pos
  rw [hg_int_zero] at havg_eq
  have hpole_zero : sectionSurfaceGravity3 g T ι p_minus = 0 :=
    (mul_eq_zero.mp havg_eq.symm).resolve_right hρ_int_pos.ne'
  refine ⟨hpole_zero, fun q hq => ?_⟩
  rw [horbit_const q hq, hpole_zero, mul_zero]

/-! ### Part 4. Hollands–Ishibashi section reslicing to identically zero surface gravity (`α_HI ≡ 0`) -/

/-- Step 4.1a: Calibrated `SO(2)` cohomological potential `F_cal` and twist angle `w` on
`shellO_S2` along `Φ_rad = radialPeriodicFlow3 Φ_tilde` solving
`(d/dα)|_0 F_cal(Φ_rad α x) = Ω_rot⁻¹ * α(radProjS2 x)` with unit exponential orbit average and
`(d/dα)|_0 w(Φ_rad α x) = exp(-F_cal x) - 1`. -/
lemma exists_hi_calibrated_potential
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    (horbit_zero : ∀ q ∈ unitSphere2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), sectionSurfaceGravity3 g T ι (Φ_tilde θ q)) = 0) :
    let Φ_rad := radialPeriodicFlow3 Φ_tilde
    ∃ (F_cal w : Vec3 → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) F_cal shellO_S2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w shellO_S2 ∧
      (∀ x ∈ shellO_S2,
        HasDerivAt (fun α => F_cal (Φ_rad α x))
          (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι (radProjS2 x)) 0) ∧
      (∀ x ∈ shellO_S2,
        HasDerivAt (fun α => w (Φ_rad α x)) (Real.exp (-F_cal x) - 1) 0) := by
  intro Φ_rad_let
  rcases radialPeriodicFlow3_properties hData hΦ_sm hΦ_S2 hΦ_zero hΦ_add hΦ_2pi
    hΦ_add_2pi hΦ_deriv hΦ_tan hΦ_iso with
    ⟨hΦr_sm_raw, _, _, hΦr_maps_raw, hΦr_rad_raw, hΦr_zero_raw,
     hΦr_add_raw, hΦr_2pi_raw, hΦr_add_2pi_raw, _, _⟩
  obtain ⟨Φ_rad, hΦr_def⟩ : ∃ Φ_rad : ℝ → Vec3 → Vec3, Φ_rad = radialPeriodicFlow3 Φ_tilde :=
    ⟨_, rfl⟩
  have hΦr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_rad) ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
    hΦr_def ▸ hΦr_sm_raw
  have hΦr_maps : ∀ θ : ℝ, MapsTo (Φ_rad θ) shellO_S2 shellO_S2 := hΦr_def ▸ hΦr_maps_raw
  have hΦr_rad : ∀ θ : ℝ, ∀ x ∈ shellO_S2, radProjS2 (Φ_rad θ x) = Φ_tilde θ (radProjS2 x) :=
    hΦr_def ▸ hΦr_rad_raw
  have hΦr_zero : ∀ x ∈ shellO_S2, Φ_rad 0 x = x := hΦr_def ▸ hΦr_zero_raw
  have hΦr_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ₁ + θ₂) x = Φ_rad θ₁ (Φ_rad θ₂ x) :=
    hΦr_def ▸ hΦr_add_raw
  have hΦr_2pi : ∀ x ∈ shellO_S2, Φ_rad (2 * Real.pi) x = x := hΦr_def ▸ hΦr_2pi_raw
  have hΦr_add_2pi : ∀ θ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ + 2 * Real.pi) x = Φ_rad θ x :=
    hΦr_def ▸ hΦr_add_2pi_raw
  have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := by
    intro x hx h0
    have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hcol : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q) :=
    fun _ hq => (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1
  rcases (sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hData.smooth_section hData.section_mapsTo hData.section_spacelike
    hData.slicing_transverse hcol).1 with ⟨W_reg, _, hS2_Wreg, _, _, hα_sm_Wreg⟩
  obtain ⟨α_sh, hα_sh_def⟩ :
      ∃ α_sh : Vec3 → ℝ, ∀ x, α_sh x = sectionSurfaceGravity3 g T ι (radProjS2 x) :=
    ⟨_, fun _ => rfl⟩
  have hα_sh_sm : ContDiffOn ℝ (⊤ : ℕ∞) α_sh shellO_S2 :=
    (hα_sm_Wreg.comp (contDiffOn_radProjS2 hnz_sh)
      fun x hx => hS2_Wreg (radProjS2_mem_unitSphere2 (hnz_sh x hx))).congr
      fun x _ => hα_sh_def x
  have hα_sh_orbit : ∀ x ∈ shellO_S2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), α_sh (Φ_rad θ x)) = 0 := by
    intro x hx
    have hcongr : ∀ θ : ℝ, α_sh (Φ_rad θ x) =
        sectionSurfaceGravity3 g T ι (Φ_tilde θ (radProjS2 x)) := by
      intro θ; rw [hα_sh_def, hΦr_rad θ x hx]
    simp_rw [hcongr]
    exact horbit_zero (radProjS2 x) (radProjS2_mem_unitSphere2 (hnz_sh x hx))
  obtain ⟨F₀, hF₀_def⟩ :
      ∃ F₀ : Vec3 → ℝ, ∀ x, F₀ x = Ω_rot⁻¹ * solvePhiCohomology3 Φ_rad α_sh x :=
    ⟨_, fun _ => rfl⟩
  have hF₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) F₀ shellO_S2 :=
    ((contDiffOn_const (c := Ω_rot⁻¹)).smul
      (contDiffOn_solvePhiCohomology3 isOpen_shellO_S2 hΦr_sm hΦr_maps hα_sh_sm)).congr
      fun x _ => hF₀_def x
  have hF₀_deriv : ∀ x ∈ shellO_S2,
      HasDerivAt (fun α => F₀ (Φ_rad α x)) (Ω_rot⁻¹ * α_sh x) 0 := by
    intro x hx
    have hd := hasDerivAt_phi_solvePhiCohomology3 isOpen_shellO_S2
      hΦr_sm hΦr_maps hΦr_zero hΦr_add hΦr_2pi hα_sh_sm hx
    rw [hα_sh_orbit x hx, mul_zero, sub_zero] at hd
    have hd2 := hd.const_mul Ω_rot⁻¹
    have hfn : (fun α : ℝ => Ω_rot⁻¹ * solvePhiCohomology3 Φ_rad α_sh (Φ_rad α x)) =
        fun α : ℝ => F₀ (Φ_rad α x) := by ext α; rw [hF₀_def]
    rwa [hfn] at hd2
  obtain ⟨I_exp, hI_def⟩ : ∃ I_exp : Vec3 → ℝ, ∀ x,
      I_exp x = (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ (Φ_rad θ x)) :=
    ⟨_, fun _ => rfl⟩
  have hI_sm : ContDiffOn ℝ (⊤ : ℕ∞) I_exp shellO_S2 := by
    have hΦr_swap : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => Φ_rad p.2 p.1)
        (shellO_S2 ×ˢ (Set.univ : Set ℝ)) :=
      (hΦr_sm.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
        fun ⟨_, _⟩ ⟨hx, _⟩ => ⟨trivial, hx⟩).congr fun _ _ => rfl
    have hF₀_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => F₀ (Φ_rad p.2 p.1))
        (shellO_S2 ×ˢ (Set.univ : Set ℝ)) :=
      (hF₀_sm.comp hΦr_swap fun ⟨_, θ⟩ ⟨hx, _⟩ => hΦr_maps θ hx).congr fun _ _ => rfl
    have hexp_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × ℝ => Real.exp (-F₀ (Φ_rad p.2 p.1)))
        (shellO_S2 ×ˢ (Set.univ : Set ℝ)) :=
      (Real.contDiff_exp.comp_contDiffOn hF₀_comp.neg).congr fun _ _ => rfl
    exact ((contDiffOn_const (c := (1 / (2 * Real.pi) : ℝ))).smul
      (contDiffOn_parametric_twoPi_integral isOpen_shellO_S2 hexp_comp)).congr
      fun x _ => hI_def x
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg_x_cont : ∀ x ∈ shellO_S2,
      Continuous (fun θ : ℝ => Real.exp (-F₀ (Φ_rad θ x))) := by
    intro x hx
    have hpath : Continuous (fun θ : ℝ => Φ_rad θ x) :=
      hΦr_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨trivial, hx⟩
    have hF_c : Continuous (fun θ : ℝ => -F₀ (Φ_rad θ x)) :=
      (hF₀_sm.continuousOn.comp_continuous hpath fun θ => hΦr_maps θ hx).neg
    exact Real.continuous_exp.comp hF_c
  have hI_pos : ∀ x ∈ shellO_S2, 0 < I_exp x := by
    intro x hx
    have hg_cont := hg_x_cont x hx
    rcases isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr h2pi_pos.le⟩ hg_cont.continuousOn with
      ⟨θ_m, _, hmin⟩
    have hm_pos : 0 < Real.exp (-F₀ (Φ_rad θ_m x)) := Real.exp_pos _
    have hmono := intervalIntegral.integral_mono_on (μ := volume) h2pi_pos.le
      (intervalIntegrable_const (c := Real.exp (-F₀ (Φ_rad θ_m x))))
      (hg_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      fun θ hθ => hmin hθ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ (Φ_rad θ x)) :=
      lt_of_lt_of_le (mul_pos h2pi_pos hm_pos) hmono
    rw [hI_def]
    exact mul_pos (by positivity) hint_pos
  have hI_inv : ∀ α : ℝ, ∀ x ∈ shellO_S2, I_exp (Φ_rad α x) = I_exp x := by
    intro α x hx
    let g_x : ℝ → ℝ := fun θ => Real.exp (-F₀ (Φ_rad θ x))
    have hg_cont : Continuous g_x := hg_x_cont x hx
    rw [hI_def (Φ_rad α x), hI_def x]
    congr 1
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ (Φ_rad θ (Φ_rad α x)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g_x (θ + α) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [g_x]; rw [← hΦr_add θ α x hx]
    rw [hcongr]
    have hshift := intervalIntegral.integral_comp_add_right g_x α (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_add] at hshift
    rw [hshift]
    have hadj₁ := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 α)
      (hg_cont.intervalIntegrable (μ := volume) α (2 * Real.pi + α))
    have hadj₂ := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hg_cont.intervalIntegrable (μ := volume) (2 * Real.pi) (2 * Real.pi + α))
    have hper : (∫ u in (0 : ℝ)..α, g_x u) = ∫ v in (2 * Real.pi)..(2 * Real.pi + α), g_x v := by
      have h1 : (∫ u in (0 : ℝ)..α, g_x u) = ∫ u in (0 : ℝ)..α, g_x (u + 2 * Real.pi) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        dsimp only [g_x]; rw [hΦr_add_2pi u x hx]
      have h2 := intervalIntegral.integral_comp_add_right g_x (2 * Real.pi) (a := (0 : ℝ)) (b := α)
      rw [zero_add, add_comm α (2 * Real.pi)] at h2
      exact h1.trans h2
    linarith only [hadj₁, hadj₂, hper]
  obtain ⟨F_cal, hFcal_def⟩ :
      ∃ F_cal : Vec3 → ℝ, ∀ x, F_cal x = F₀ x + Real.log (I_exp x) :=
    ⟨_, fun _ => rfl⟩
  have hFcal_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_cal shellO_S2 :=
    (hF₀_sm.add (Real.contDiffOn_log.comp hI_sm fun x hx => (hI_pos x hx).ne')).congr
      fun x _ => hFcal_def x
  have hFcal_deriv : ∀ x ∈ shellO_S2,
      HasDerivAt (fun α => F_cal (Φ_rad_let α x))
        (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι (radProjS2 x)) 0 := by
    intro x hx
    have hd := (hF₀_deriv x hx).add (hasDerivAt_const (0 : ℝ) (Real.log (I_exp x)))
    rw [add_zero, hα_sh_def] at hd
    have hfn : (fun α : ℝ => F_cal (Φ_rad_let α x)) =
        fun α : ℝ => F₀ (Φ_rad α x) + Real.log (I_exp x) := by
      ext α; dsimp only [Φ_rad_let]; rw [← hΦr_def, hFcal_def, hI_inv α x hx]
    rwa [hfn]
  have hFcal_mean : ∀ x ∈ shellO_S2,
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-F_cal (Φ_rad θ x)) = 1 := by
    intro x hx
    have hIx_pos := hI_pos x hx
    have hpt : ∀ θ : ℝ,
        Real.exp (-F_cal (Φ_rad θ x)) = (I_exp x)⁻¹ * Real.exp (-F₀ (Φ_rad θ x)) := by
      intro θ
      rw [hFcal_def, hI_inv θ x hx, neg_add, Real.exp_add,
          Real.exp_neg (Real.log (I_exp x)), Real.exp_log hIx_pos, mul_comm]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    have hdef : (1 / (2 * Real.pi)) * ((I_exp x)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-F₀ (Φ_rad θ x))) =
        (I_exp x)⁻¹ * I_exp x := by
      rw [hI_def x]; ring
    rw [hdef, inv_mul_cancel₀ hIx_pos.ne']
  obtain ⟨G_w, hGw_def⟩ :
      ∃ G_w : Vec3 → ℝ, ∀ z, G_w z = Real.exp (-F_cal z) - 1 := ⟨_, fun _ => rfl⟩
  have hGw_sm : ContDiffOn ℝ (⊤ : ℕ∞) G_w shellO_S2 :=
    ((Real.contDiff_exp.comp_contDiffOn hFcal_sm.neg).sub contDiffOn_const).congr
      fun z _ => hGw_def z
  obtain ⟨w, hw_def⟩ :
      ∃ w : Vec3 → ℝ, w = solvePhiCohomology3 Φ_rad G_w := ⟨_, rfl⟩
  have hw_sm : ContDiffOn ℝ (⊤ : ℕ∞) w shellO_S2 :=
    hw_def ▸ contDiffOn_solvePhiCohomology3 isOpen_shellO_S2 hΦr_sm hΦr_maps hGw_sm
  have hw_deriv : ∀ x ∈ shellO_S2,
      HasDerivAt (fun α => w (Φ_rad_let α x)) (Real.exp (-F_cal x) - 1) 0 := by
    intro x hx
    have hd := hasDerivAt_phi_solvePhiCohomology3 isOpen_shellO_S2
      hΦr_sm hΦr_maps hΦr_zero hΦr_add hΦr_2pi hGw_sm hx
    rw [← hw_def] at hd
    have hint_Gw : (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), G_w (Φ_rad θ x)) = 0 := by
      have hg_cont : Continuous (fun θ : ℝ => Real.exp (-F_cal (Φ_rad θ x))) := by
        have hpath : Continuous (fun θ : ℝ => Φ_rad θ x) :=
          hΦr_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
            fun _ => ⟨trivial, hx⟩
        have hFc : Continuous (fun θ : ℝ => -F_cal (Φ_rad θ x)) :=
          (hFcal_sm.continuousOn.comp_continuous hpath fun θ => hΦr_maps θ hx).neg
        exact Real.continuous_exp.comp hFc
      simp_rw [hGw_def]
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
          mul_sub, hFcal_mean x hx]
      have h2pi_ne : 2 * Real.pi ≠ 0 := h2pi_pos.ne'
      field_simp [h2pi_ne]; ring
    rw [hint_Gw, sub_zero, hGw_def x] at hd
    have hfn : (fun α : ℝ => w (Φ_rad_let α x)) = fun α : ℝ => w (Φ_rad α x) := by
      ext α; dsimp only [Φ_rad_let]; rw [hΦr_def]
    rwa [hfn]
  exact ⟨F_cal, w, hFcal_sm, hw_sm, hFcal_deriv, hw_deriv⟩

/-- Step 4.1b: `2π`-equivariant radial twist diffeomorphism `Ψ = Θ⁻¹ : shellO_S2 → shellO_S2`
solving the Hollands–Ishibashi orbital calibration equations
`(d/dθ)|_0 F_cal(Φ_tilde θ q) = α(q) / Ω_rot` and
`1 - dτ_inv_p(Z_rad p) = exp(F_cal(Ψ p))` globally across `unitSphere2` (including both poles). -/
lemma exists_hi_calibrated_twist_diffeo
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q)
    (hΦ_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    (horbit_zero : ∀ q ∈ unitSphere2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), sectionSurfaceGravity3 g T ι (Φ_tilde θ q)) = 0) :
    ∃ (F_cal w τ_inv τ_HI : Vec3 → ℝ) (Ψ Θ : Vec3 → Vec3),
      ContDiffOn ℝ (⊤ : ℕ∞) F_cal shellO_S2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w shellO_S2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) τ_inv shellO_S2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) τ_HI shellO_S2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ shellO_S2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Θ shellO_S2 ∧
      (∀ x ∈ shellO_S2, τ_HI x = Ω_rot⁻¹ * τ_inv x) ∧
      (∀ x ∈ shellO_S2, ‖Ψ x‖ = ‖x‖ ∧ ‖Θ x‖ = ‖x‖) ∧
      MapsTo Ψ shellO_S2 shellO_S2 ∧
      MapsTo Θ shellO_S2 shellO_S2 ∧
      MapsTo Ψ unitSphere2 unitSphere2 ∧
      MapsTo Θ unitSphere2 unitSphere2 ∧
      (∀ x ∈ shellO_S2, Θ (Ψ x) = x ∧ Ψ (Θ x) = x ∧ τ_inv x = w (Ψ x) ∧ τ_inv (Θ x) = w x) ∧
      (∀ p ∈ unitSphere2, Ψ p = Φ_tilde (-τ_inv p) p) ∧
      (∀ q ∈ unitSphere2, Θ q = Φ_tilde (w q) q) ∧
      (∀ q ∈ unitSphere2,
        HasDerivAt (fun θ => F_cal (Φ_tilde θ q))
          (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι q) 0) ∧
      (∀ q ∈ unitSphere2,
        HasDerivAt (fun θ => Θ (Φ_tilde θ q))
          (Real.exp (-F_cal q) • Z_rad (Θ q)) 0) ∧
      (∀ p ∈ unitSphere2,
        1 - fderiv ℝ τ_inv p (Z_rad p) = Real.exp (F_cal (Ψ p))) ∧
      (∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
        fderiv ℝ Ψ p u =
          fderiv ℝ (Φ_tilde (-τ_inv p)) p u - (fderiv ℝ τ_inv p u) • Z_rad (Ψ p)) := by
  have _ := hΩ_ne
  rcases radialPeriodicFlow3_properties hData hΦ_sm hΦ_S2 hΦ_zero hΦ_add hΦ_2pi
    hΦ_add_2pi hΦ_deriv hΦ_tan hΦ_iso with
    ⟨hΦr_sm_raw, hΦr_S2_raw, hΦr_norm_raw, hΦr_maps_raw, _, hΦr_zero_raw,
     hΦr_add_raw, _, hΦr_add_2pi_raw, hΦr_deriv_raw, _⟩
  rcases exists_hi_calibrated_potential hData hΦ_sm hΦ_S2 hΦ_zero hΦ_add hΦ_2pi
    hΦ_add_2pi hΦ_deriv hΦ_tan hΦ_iso horbit_zero with
    ⟨F_cal, w, hFcal_sm, hw_sm, hFcal_deriv_raw, hw_deriv_raw⟩
  obtain ⟨Φ_rad, hΦr_def⟩ : ∃ Φ_rad : ℝ → Vec3 → Vec3, Φ_rad = radialPeriodicFlow3 Φ_tilde :=
    ⟨_, rfl⟩
  have hΦr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_rad) ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
    hΦr_def ▸ hΦr_sm_raw
  have hΦr_S2 : ∀ θ : ℝ, ∀ q ∈ unitSphere2, Φ_rad θ q = Φ_tilde θ q := hΦr_def ▸ hΦr_S2_raw
  have hΦr_norm : ∀ θ : ℝ, ∀ x ∈ shellO_S2, ‖Φ_rad θ x‖ = ‖x‖ := hΦr_def ▸ hΦr_norm_raw
  have hΦr_maps : ∀ θ : ℝ, MapsTo (Φ_rad θ) shellO_S2 shellO_S2 := hΦr_def ▸ hΦr_maps_raw
  have hΦr_zero : ∀ x ∈ shellO_S2, Φ_rad 0 x = x := hΦr_def ▸ hΦr_zero_raw
  have hΦr_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ₁ + θ₂) x = Φ_rad θ₁ (Φ_rad θ₂ x) :=
    hΦr_def ▸ hΦr_add_raw
  have hΦr_add_2pi : ∀ θ : ℝ, ∀ x ∈ shellO_S2, Φ_rad (θ + 2 * Real.pi) x = Φ_rad θ x :=
    hΦr_def ▸ hΦr_add_2pi_raw
  have hΦr_deriv : ∀ θ : ℝ, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Φ_rad s x) (‖x‖ • Z_rad (Φ_tilde θ (radProjS2 x))) θ :=
    hΦr_def ▸ hΦr_deriv_raw
  have hFcal_deriv : ∀ x ∈ shellO_S2,
      HasDerivAt (fun α => F_cal (Φ_rad α x))
        (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι (radProjS2 x)) 0 := hΦr_def ▸ hFcal_deriv_raw
  have hw_deriv : ∀ x ∈ shellO_S2,
      HasDerivAt (fun α => w (Φ_rad α x)) (Real.exp (-F_cal x) - 1) 0 := hΦr_def ▸ hw_deriv_raw
  have hnz_sh : ∀ x ∈ shellO_S2, x ≠ 0 := by
    intro x hx h0
    have h1 : (1 / 2 : ℝ) < ‖x‖ := hx.1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hdw_pos : ∀ x ∈ shellO_S2,
      ∃ dw : ℝ, HasDerivAt (fun α => w (Φ_rad α x)) dw 0 ∧ 0 < 1 + dw := by
    intro x hx
    refine ⟨Real.exp (-F_cal x) - 1, hw_deriv x hx, ?_⟩
    have h1 : 1 + (Real.exp (-F_cal x) - 1) = Real.exp (-F_cal x) := by ring
    rw [h1]; exact Real.exp_pos _
  rcases exists_contDiffOn_phiTwist_inverse isOpen_shellO_S2
    hΦr_sm hΦr_maps hΦr_zero hΦr_add hΦr_add_2pi hw_sm hdw_pos with
    ⟨τ_inv, hτ_sm, hτ_eq_w, hτ_Θ_eq, hΘ_Ψ, hΨ_Θ⟩
  obtain ⟨τ_HI, hτHI_def⟩ :
      ∃ τ_HI : Vec3 → ℝ, ∀ x, τ_HI x = Ω_rot⁻¹ * τ_inv x := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ_def_all⟩ :
      ∃ Ψ : Vec3 → Vec3, ∀ x, Ψ x = Φ_rad (-τ_inv x) x := ⟨_, fun _ => rfl⟩
  obtain ⟨Θ, hΘ_def_all⟩ :
      ∃ Θ : Vec3 → Vec3, ∀ y, Θ y = Φ_rad (w y) y := ⟨_, fun _ => rfl⟩
  have hτHI_sm : ContDiffOn ℝ (⊤ : ℕ∞) τ_HI shellO_S2 :=
    ((contDiffOn_const (c := Ω_rot⁻¹)).smul hτ_sm).congr fun x _ => hτHI_def x
  have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ shellO_S2 :=
    (hΦr_sm.comp (hτ_sm.neg.prodMk contDiffOn_id)
      fun _ hx => ⟨trivial, hx⟩).congr fun x _ => hΨ_def_all x
  have hΘ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Θ shellO_S2 :=
    (hΦr_sm.comp (hw_sm.prodMk contDiffOn_id)
      fun _ hx => ⟨trivial, hx⟩).congr fun y _ => hΘ_def_all y
  have hnorms : ∀ x ∈ shellO_S2, ‖Ψ x‖ = ‖x‖ ∧ ‖Θ x‖ = ‖x‖ := fun x hx =>
    ⟨by rw [hΨ_def_all]; exact hΦr_norm (-τ_inv x) x hx,
     by rw [hΘ_def_all]; exact hΦr_norm (w x) x hx⟩
  have hΨ_maps_sh : MapsTo Ψ shellO_S2 shellO_S2 := fun x hx => by
    rw [hΨ_def_all]; exact hΦr_maps (-τ_inv x) hx
  have hΘ_maps_sh : MapsTo Θ shellO_S2 shellO_S2 := fun x hx => by
    rw [hΘ_def_all]; exact hΦr_maps (w x) hx
  have hΨ_maps_S2 : MapsTo Ψ unitSphere2 unitSphere2 := by
    intro p hp
    change ‖Ψ p‖ = 1
    rw [(hnorms p (unitSphere2_subset_shellO_S2 hp)).1]; exact hp
  have hΘ_maps_S2 : MapsTo Θ unitSphere2 unitSphere2 := by
    intro q hq
    change ‖Θ q‖ = 1
    rw [(hnorms q (unitSphere2_subset_shellO_S2 hq)).2]; exact hq
  have hΨ_S2_eq : ∀ p ∈ unitSphere2, Ψ p = Φ_tilde (-τ_inv p) p := fun p hp => by
    rw [hΨ_def_all]; exact hΦr_S2 (-τ_inv p) p hp
  have hΘ_S2_eq : ∀ q ∈ unitSphere2, Θ q = Φ_tilde (w q) q := fun q hq => by
    rw [hΘ_def_all]; exact hΦr_S2 (w q) q hq
  have hΘΨ_inv : ∀ x ∈ shellO_S2, Θ (Ψ x) = x := fun x hx => by
    rw [hΨ_def_all, hΘ_def_all]; exact hΘ_Ψ x hx
  have hΨΘ_inv : ∀ x ∈ shellO_S2, Ψ (Θ x) = x := fun x hx => by
    rw [hΘ_def_all, hΨ_def_all]; exact hΨ_Θ x hx
  have hτ_w_Ψ : ∀ x ∈ shellO_S2, τ_inv x = w (Ψ x) := fun x hx => by
    rw [hΨ_def_all]; exact hτ_eq_w x hx
  have hτ_Θ_w : ∀ x ∈ shellO_S2, τ_inv (Θ x) = w x := fun x hx => by
    rw [hΘ_def_all]; exact hτ_Θ_eq x hx
  have hFcal_S2_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun θ => F_cal (Φ_tilde θ q))
        (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι q) 0 := by
    intro q hq
    have hd := hFcal_deriv q (unitSphere2_subset_shellO_S2 hq)
    rw [radProjS2_eq_self hq] at hd
    have hfn : (fun θ : ℝ => F_cal (Φ_rad θ q)) = fun θ : ℝ => F_cal (Φ_tilde θ q) := by
      funext θ; rw [hΦr_S2 θ q hq]
    rwa [← hfn]
  have hΘ_orbit_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun θ => Θ (Φ_tilde θ q))
        (Real.exp (-F_cal q) • Z_rad (Θ q)) 0 := by
    intro q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hw_q_d : HasDerivAt (fun θ => w (Φ_tilde θ q)) (Real.exp (-F_cal q) - 1) 0 := by
      have hd := hw_deriv q hq_sh
      have hfn : (fun θ : ℝ => w (Φ_rad θ q)) = fun θ : ℝ => w (Φ_tilde θ q) := by
        funext θ; rw [hΦr_S2 θ q hq]
      rwa [← hfn]
    let σ_q : ℝ → ℝ := fun θ => w (Φ_tilde θ q) + θ
    have hσ_0 : σ_q 0 = w q := by
      dsimp [σ_q]; rw [hΦ_zero q hq_sh, add_zero]
    have hσ_d : HasDerivAt σ_q (Real.exp (-F_cal q)) 0 :=
      (hw_q_d.add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hγ_d : HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde (σ_q 0) q)) (σ_q 0) :=
      hΦ_deriv (σ_q 0) q hq_sh
    have hcomp : HasDerivAt (fun θ => Φ_tilde (σ_q θ) q)
        (Real.exp (-F_cal q) • Z_rad (Θ q)) 0 := by
      have hc := hγ_d.scomp (0 : ℝ) hσ_d
      rw [hσ_0, ← hΘ_S2_eq q hq] at hc
      exact hc
    have hfn : (fun θ : ℝ => Φ_tilde (σ_q θ) q) = fun θ : ℝ => Θ (Φ_tilde θ q) := by
      funext θ
      have hθ_S2 : Φ_tilde θ q ∈ unitSphere2 := hΦ_S2 θ hq
      rw [hΘ_S2_eq (Φ_tilde θ q) hθ_S2]
      exact hΦ_add (w (Φ_tilde θ q)) θ q hq_sh
    rwa [← hfn]
  have hτ_inv_Z : ∀ p ∈ unitSphere2,
      1 - fderiv ℝ τ_inv p (Z_rad p) = Real.exp (F_cal (Ψ p)) := by
    intro p hp
    let q : Vec3 := Ψ p
    have hq_S2 : q ∈ unitSphere2 := hΨ_maps_S2 hp
    have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
    have hΘq_eq : Θ q = p := hΘΨ_inv p hp_sh
    have hγ_0 : Θ (Φ_tilde 0 q) = p := by rw [hΦ_zero q hq_sh, hΘq_eq]
    have hτ_d : DifferentiableAt ℝ τ_inv p :=
      (hτ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
    have hτ_hf : HasFDerivAt τ_inv (fderiv ℝ τ_inv p) (Θ (Φ_tilde 0 q)) := by
      rw [hγ_0]; exact hτ_d.hasFDerivAt
    have hd_lhs : HasDerivAt (fun θ => τ_inv (Θ (Φ_tilde θ q)))
        (fderiv ℝ τ_inv p (Real.exp (-F_cal q) • Z_rad p)) 0 := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun θ => Θ (Φ_tilde θ q)) 0
        hτ_hf (hΘ_orbit_deriv q hq_S2)
      rwa [hΘq_eq] at hc
    have hd_rhs : HasDerivAt (fun θ => w (Φ_tilde θ q)) (Real.exp (-F_cal q) - 1) 0 := by
      have hd := hw_deriv q hq_sh
      have hfn : (fun θ : ℝ => w (Φ_rad θ q)) = fun θ : ℝ => w (Φ_tilde θ q) := by
        funext θ; rw [hΦr_S2 θ q hq_S2]
      rwa [← hfn]
    have hfn_eq : (fun θ : ℝ => τ_inv (Θ (Φ_tilde θ q))) = fun θ : ℝ => w (Φ_tilde θ q) := by
      funext θ
      exact hτ_Θ_w (Φ_tilde θ q) (unitSphere2_subset_shellO_S2 (hΦ_S2 θ hq_S2))
    rw [hfn_eq] at hd_lhs
    have heq := hd_lhs.unique hd_rhs
    rw [map_smul, smul_eq_mul] at heq
    have hexp_mul : Real.exp (F_cal q) * Real.exp (-F_cal q) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : Real.exp (F_cal q) * (Real.exp (-F_cal q) * fderiv ℝ τ_inv p (Z_rad p)) =
        Real.exp (F_cal q) * (Real.exp (-F_cal q) - 1) :=
      congr_arg (fun r => Real.exp (F_cal q) * r) heq
    have h1 : Real.exp (F_cal q) * (Real.exp (-F_cal q) * fderiv ℝ τ_inv p (Z_rad p)) =
        fderiv ℝ τ_inv p (Z_rad p) := by
      rw [← mul_assoc, hexp_mul, one_mul]
    have h2 : Real.exp (F_cal q) * (Real.exp (-F_cal q) - 1) = 1 - Real.exp (F_cal q) := by
      rw [mul_sub, hexp_mul, mul_one]
    linarith only [hmul, h1, h2]
  have hfderiv_Ψ_tan : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      fderiv ℝ Ψ p u =
        fderiv ℝ (Φ_tilde (-τ_inv p)) p u - (fderiv ℝ τ_inv p u) • Z_rad (Ψ p) := by
    intro p hp u hpu
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
    have hp_ne : p ≠ 0 := hnz_sh p hp_sh
    have hp_norm : ‖p‖ = 1 := hp
    let θ₀ : ℝ := -τ_inv p
    have hOpen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      isOpen_univ.prod isOpen_shellO_S2
    have hmem_nhds_prod : ((Set.univ : Set ℝ) ×ˢ shellO_S2) ∈ 𝓝 (θ₀, p) :=
      hOpen_prod.mem_nhds (x := (θ₀, p)) ⟨trivial, hp_sh⟩
    have hG_d : DifferentiableAt ℝ (Function.uncurry Φ_rad) (θ₀, p) :=
      (hΦr_sm.contDiffAt hmem_nhds_prod).differentiableAt (by simp)
    have hmem_nhds_sh : shellO_S2 ∈ 𝓝 p := isOpen_shellO_S2.mem_nhds hp_sh
    have hτ_d : DifferentiableAt ℝ τ_inv p :=
      (hτ_sm.contDiffAt hmem_nhds_sh).differentiableAt (by simp)
    have hLG_10 : fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p) ((1 : ℝ), (0 : Vec3)) = Z_rad (Ψ p) := by
      have hline : HasDerivAt (fun t : ℝ => (θ₀ + t, p)) ((1 : ℝ), (0 : Vec3)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add θ₀).prodMk (hasDerivAt_const (0 : ℝ) p)
      have h1 : HasDerivAt (fun t : ℝ => Function.uncurry Φ_rad (θ₀ + t, p))
          (fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p) ((1 : ℝ), (0 : Vec3))) 0 := by
        have hf : HasFDerivAt (Function.uncurry Φ_rad)
            (fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p)) (θ₀ + 0, p) := by
          rw [add_zero]; exact hG_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (f := fun t => (θ₀ + t, p)) 0 hf hline
      have h2 : HasDerivAt (fun t : ℝ => Φ_rad (θ₀ + t) p) (Z_rad (Ψ p)) 0 := by
        have hd := (hΦr_deriv (θ₀ + 0) p hp_sh).scomp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add θ₀)
        rw [add_zero, one_smul, hp_norm, radProjS2_eq_self hp, one_smul] at hd
        change HasDerivAt (fun t : ℝ => Φ_rad (θ₀ + t) p) (Z_rad (Φ_tilde θ₀ p)) 0 at hd
        rwa [← hΨ_S2_eq p hp] at hd
      exact h1.unique h2
    have hLG_0u : fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p) ((0 : ℝ), u) =
        fderiv ℝ (Φ_tilde θ₀) p u := by
      have hinj : HasFDerivAt (fun x : Vec3 => (θ₀, x))
          ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3)) p :=
        (hasFDerivAt_const θ₀ p).prodMk (hasFDerivAt_id p)
      have hcomp := hG_d.hasFDerivAt.comp p hinj
      have hΦr_fd : fderiv ℝ (Φ_rad θ₀) p u =
          fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p) ((0 : ℝ), u) := by
        change fderiv ℝ (Function.uncurry Φ_rad ∘ fun x : Vec3 => (θ₀, x)) p u = _
        rw [hcomp.fderiv]; rfl
      rw [← hΦr_fd]
      let line_u : ℝ → Vec3 := fun s => p + s • u
      have hline_0 : line_u 0 = p := by simp [line_u]
      have hline_d : HasDerivAt line_u u 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u)
        dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
      have hΦr_θ_d : DifferentiableAt ℝ (Φ_rad θ₀) p := hcomp.differentiableAt
      have hd1 : HasDerivAt (fun s : ℝ => Φ_rad θ₀ (line_u s)) (fderiv ℝ (Φ_rad θ₀) p u) 0 := by
        have hf : HasFDerivAt (Φ_rad θ₀) (fderiv ℝ (Φ_rad θ₀) p) (line_u 0) := by
          rw [hline_0]; exact hΦr_θ_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (f := line_u) 0 hf hline_d
      have hnorm_d0 : HasDerivAt (fun s : ℝ => ‖line_u s‖) 0 0 := by
        let N : ℝ → ℝ := fun s => @inner ℝ Vec3 _ (line_u s) (line_u s)
        have hN_d : HasDerivAt N 0 0 := by
          have hd := hline_d.inner ℝ hline_d
          have hup : @inner ℝ Vec3 _ u p = 0 := by rw [real_inner_comm]; exact hpu
          rw [hline_0] at hd
          simp only [hpu, hup, add_zero] at hd
          exact hd
        have hN_0 : N 0 = 1 := by
          dsimp [N]; rw [hline_0, real_inner_self_eq_norm_sq, hp_norm, one_pow]
        have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (N s)) 0 0 :=
          (hN_d.sqrt (by rw [hN_0]; norm_num)).congr_deriv (by norm_num)
        have hfn_n : (fun s : ℝ => Real.sqrt (N s)) = fun s : ℝ => ‖line_u s‖ := by
          funext s; dsimp [N]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        rwa [hfn_n] at hsq
      have hrad_d : HasDerivAt (fun s : ℝ => radProjS2 (line_u s)) u 0 := by
        have hπ_d : DifferentiableAt ℝ radProjS2 p :=
          ((contDiffOn_radProjS2 hnz_sh).contDiffAt hmem_nhds_sh).differentiableAt (by simp)
        have hf : HasFDerivAt radProjS2 (fderiv ℝ radProjS2 p) (line_u 0) := by
          rw [hline_0]; exact hπ_d.hasFDerivAt
        have hc := HasFDerivAt.comp_hasDerivAt (f := line_u) 0 hf hline_d
        have hval : fderiv ℝ radProjS2 p u = u := by
          rw [fderiv_radProjS2 hp_ne u, hp_norm, hpu]
          simp
        rwa [hval] at hc
      have hΦt_d : DifferentiableAt ℝ (Φ_tilde θ₀) p :=
        (((hΦ_sm.comp ((contDiff_const (c := θ₀)).prodMk contDiff_id).contDiffOn
          fun _ hx => ⟨trivial, hx⟩).contDiffAt hmem_nhds_sh).differentiableAt (by simp))
      have hΦt_rad_d : HasDerivAt (fun s : ℝ => Φ_tilde θ₀ (radProjS2 (line_u s)))
          (fderiv ℝ (Φ_tilde θ₀) p u) 0 := by
        have hf : HasFDerivAt (Φ_tilde θ₀) (fderiv ℝ (Φ_tilde θ₀) p) (radProjS2 (line_u 0)) := by
          rw [hline_0, radProjS2_eq_self hp]; exact hΦt_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (f := fun s => radProjS2 (line_u s)) 0 hf hrad_d
      have hd2 : HasDerivAt (fun s : ℝ => Φ_rad θ₀ (line_u s))
          (fderiv ℝ (Φ_tilde θ₀) p u) 0 := by
        have hsm := hnorm_d0.smul hΦt_rad_d
        rw [hline_0, hp_norm, zero_smul, one_smul, add_zero] at hsm
        have hfn_r : ((fun s : ℝ => ‖line_u s‖) • fun s => Φ_tilde θ₀ (radProjS2 (line_u s))) =
            fun s : ℝ => Φ_rad θ₀ (line_u s) := by
          funext s; rw [hΦr_def]; rfl
        rwa [hfn_r] at hsm
      exact hd1.unique hd2
    have hpair : HasFDerivAt (fun x : Vec3 => (-τ_inv x, x))
        ((-(fderiv ℝ τ_inv p)).prod (ContinuousLinearMap.id ℝ Vec3)) p :=
      hτ_d.hasFDerivAt.neg.prodMk (hasFDerivAt_id p)
    have hG_hf : HasFDerivAt (Function.uncurry Φ_rad)
        (fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p)) (-τ_inv p, p) := hG_d.hasFDerivAt
    have hΨ_fd := (HasFDerivAt.comp (f := fun x : Vec3 => (-τ_inv x, x)) p hG_hf hpair).fderiv
    have hΨ_eq_G : Ψ = Function.uncurry Φ_rad ∘ fun x : Vec3 => (-τ_inv x, x) := by
      funext x; exact hΨ_def_all x
    conv_lhs => rw [hΨ_eq_G, hΨ_fd]
    change fderiv ℝ (Function.uncurry Φ_rad) (θ₀, p) (-(fderiv ℝ τ_inv p u), u) = _
    have hsplit : ((-(fderiv ℝ τ_inv p u), u) : ℝ × Vec3) =
        (-(fderiv ℝ τ_inv p u)) • ((1 : ℝ), (0 : Vec3)) + ((0 : ℝ), u) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hLG_10, hLG_0u, neg_smul, add_comm, sub_eq_add_neg]
  exact ⟨F_cal, w, τ_inv, τ_HI, Ψ, Θ,
    hFcal_sm, hw_sm, hτ_sm, hτHI_sm, hΨ_sm, hΘ_sm,
    fun x _ => hτHI_def x, hnorms, hΨ_maps_sh, hΘ_maps_sh, hΨ_maps_S2, hΘ_maps_S2,
    fun x hx => ⟨hΘΨ_inv x hx, hΨΘ_inv x hx, hτ_w_Ψ x hx, hτ_Θ_w x hx⟩,
    hΨ_S2_eq, hΘ_S2_eq, hFcal_S2_deriv, hΘ_orbit_deriv, hτ_inv_Z, hfderiv_Ψ_tan⟩

/-- Step 4.2: Smooth global cutoff extension `ι_HI : Vec3 → Vec4` agreeing with
`x ↦ ΦT (τ_HI x) (ι (Ψ x))` on an open shell neighborhood `U_HI ⊆ shellO_S2` of `unitSphere2`. -/
lemma exists_global_resliced_section_map
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {p_minus : Vec3} (hp_minus : p_minus ∈ unitSphere2)
    {τ_HI : Vec3 → ℝ} {Ψ : Vec3 → Vec3}
    (hτHI_sm : ContDiffOn ℝ (⊤ : ℕ∞) τ_HI shellO_S2)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ shellO_S2)
    (hΨ_norm : ∀ x ∈ shellO_S2, ‖Ψ x‖ = ‖x‖) :
    ∃ (U_HI : Set Vec3) (ι_HI : Vec3 → Vec4),
      IsOpen U_HI ∧
      unitSphere2 ⊆ U_HI ∧
      U_HI ⊆ shellO_S2 ∧
      ContDiff ℝ (⊤ : ℕ∞) ι_HI ∧
      (∀ x ∈ U_HI, ι (Ψ x) ∈ Ω ∧ ι_HI x = ΦT (τ_HI x) (ι (Ψ x))) := by
  classical
  have hOpen_Ω := hData.vacuum.isOpen_domain
  let W_Ω : Set Vec3 := shellO_S2 ∩ (ι ⁻¹' Ω)
  have hOpen_W : IsOpen W_Ω :=
    isOpen_shellO_S2.inter (hOpen_Ω.preimage hData.smooth_section.continuous)
  have hS2_W : unitSphere2 ⊆ W_Ω := fun q hq =>
    ⟨unitSphere2_subset_shellO_S2 hq, hData.section_mapsTo_domain hq⟩
  -- Finite open ball subcover of compact unitSphere2 inside W_Ω gives radial thickness δ₀ > 0
  have hrad_ball : ∀ q : Vec3, ∃ r : ℝ, 0 < r ∧ (q ∈ unitSphere2 → Metric.ball q r ⊆ W_Ω) := by
    intro q
    by_cases hq : q ∈ unitSphere2
    · rcases Metric.isOpen_iff.mp hOpen_W q (hS2_W hq) with ⟨r, hr, hsub⟩
      exact ⟨r, hr, fun _ => hsub⟩
    · exact ⟨1, by norm_num, fun h => (hq h).elim⟩
  choose r_fn hr_pos hr_sub using hrad_ball
  rcases isCompact_unitSphere2.elim_finite_subcover
    (fun q : unitSphere2 => Metric.ball (q : Vec3) (r_fn q / 2))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (by have := hr_pos x; positivity)⟩)
    with ⟨s_fin, hs_cov⟩
  have hs_ne : s_fin.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hs_cov hp_minus) with ⟨q₀, hq₀_s, _⟩
    exact ⟨q₀, hq₀_s⟩
  let δ₁ : ℝ := s_fin.inf' hs_ne (fun q => r_fn q / 2)
  let δ : ℝ := min (1 / 8 : ℝ) (δ₁ / 2)
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (half_pos ((Finset.lt_inf'_iff hs_ne).mpr
      fun q _ => by have := hr_pos q; positivity))
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have h2δ_le_δ₁ : 2 * δ ≤ δ₁ := by
    have h : δ ≤ δ₁ / 2 := min_le_right _ _
    linarith
  -- Every x with |‖x‖ - 1| < 2 * δ lies in W_Ω = shellO_S2 ∩ (ι ⁻¹' Ω)
  have hmem_W_of_dist : ∀ x : Vec3, |‖x‖ - 1| < 2 * δ → x ∈ W_Ω := by
    intro x hx_lt
    have hx_abs := abs_lt.mp hx_lt
    have hx_pos : 0 < ‖x‖ := by linarith [hx_abs.1, hδ_le_eighth]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    have hq_S2 : radProjS2 x ∈ unitSphere2 := radProjS2_mem_unitSphere2 hx_ne
    rcases Set.mem_iUnion₂.mp (hs_cov hq_S2) with ⟨q₀, hq₀_s, hq_in_ball⟩
    have hδ₁_le : δ₁ ≤ r_fn q₀ / 2 := Finset.inf'_le _ hq₀_s
    have hdist_x_rad : dist x (radProjS2 x) = |‖x‖ - 1| := by
      rw [dist_eq_norm]
      have hdiff : x - radProjS2 x = (1 - ‖x‖⁻¹) • x := by
        dsimp [radProjS2]; rw [sub_smul, one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc |1 - ‖x‖⁻¹| * ‖x‖
        _ = |1 - ‖x‖⁻¹| * |‖x‖| := by rw [abs_of_pos hx_pos]
        _ = |(1 - ‖x‖⁻¹) * ‖x‖| := (abs_mul _ _).symm
        _ = |‖x‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hx_pos.ne']
    have hdist_lt : dist x (q₀ : Vec3) < r_fn q₀ := by
      have h1 : dist (radProjS2 x) (q₀ : Vec3) < r_fn q₀ / 2 := Metric.mem_ball.mp hq_in_ball
      calc dist x (q₀ : Vec3)
        _ ≤ dist x (radProjS2 x) + dist (radProjS2 x) (q₀ : Vec3) := dist_triangle _ _ _
        _ < 2 * δ + r_fn q₀ / 2 := by rw [hdist_x_rad]; linarith
        _ ≤ r_fn q₀ := by linarith
    exact hr_sub q₀ q₀.2 (Metric.mem_ball.mpr hdist_lt)
  -- Open shell sets V_out = {|‖x‖ - 1| < 2δ} and U_HI = {|‖x‖ - 1| < δ}
  let V_out : Set Vec3 := {x : Vec3 | |‖x‖ - 1| < 2 * δ}
  let U_HI : Set Vec3 := {x : Vec3 | |‖x‖ - 1| < δ}
  let V_ext : Set Vec3 := {x : Vec3 | 3 * δ / 2 < |‖x‖ - 1|}
  have hcont_abs_norm : Continuous (fun x : Vec3 => |‖x‖ - 1|) :=
    continuous_abs.comp (continuous_norm.sub continuous_const)
  have hOpen_Vout : IsOpen V_out := isOpen_lt hcont_abs_norm continuous_const
  have hOpen_UHI : IsOpen U_HI := isOpen_lt hcont_abs_norm continuous_const
  have hOpen_Vext : IsOpen V_ext := isOpen_lt continuous_const hcont_abs_norm
  have hS2_UHI : unitSphere2 ⊆ U_HI := by
    intro q hq
    have hn : ‖q‖ = 1 := hq
    change |‖q‖ - 1| < δ
    rw [hn, sub_self, abs_zero]
    exact hδ_pos
  have hUHI_sub_Vout : U_HI ⊆ V_out := fun x (hx : |‖x‖ - 1| < δ) =>
    lt_trans hx (by linarith)
  have hVout_sub_sh : V_out ⊆ shellO_S2 := fun x hx => (hmem_W_of_dist x hx).1
  have hΨ_Vout_W : ∀ x ∈ V_out, Ψ x ∈ W_Ω := by
    intro x hx
    apply hmem_W_of_dist (Ψ x)
    rw [hΨ_norm x (hVout_sub_sh hx)]
    exact hx
  -- Smooth bump b : ContDiffBump (1 : ℝ) with rIn = δ, rOut = 3 * δ / 2 composed with ‖x‖
  let b : ContDiffBump (1 : ℝ) := ⟨δ, 3 * δ / 2, hδ_pos, by linarith⟩
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (b : ℝ → ℝ) :=
    contDiff_const.contDiffBump contDiff_const contDiff_const contDiff_id
  let F_raw : Vec3 → Vec4 := fun x => ΦT (τ_HI x) (ι (Ψ x))
  have hFraw_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_raw V_out := by
    have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => (τ_HI x, ι (Ψ x))) V_out :=
      (hτHI_sm.mono hVout_sub_sh).prodMk
        (hData.smooth_section.comp_contDiffOn (hΨ_sm.mono hVout_sub_sh))
    exact (hData.smooth_flow_T.comp hpair fun x hx => ⟨trivial, (hΨ_Vout_W x hx).2⟩).congr
      fun _ _ => rfl
  let ι_HI : Vec3 → Vec4 := fun x =>
    if |‖x‖ - 1| < 2 * δ then (b ‖x‖) • F_raw x else 0
  have hvnz_Vout : ∀ x ∈ V_out, x ≠ 0 := by
    intro x hx h0
    have h1 := (hVout_sub_sh hx).1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hχ_Vout : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => b ‖x‖) V_out :=
    hb_sm.comp_contDiffOn (contDiffOn_norm_vec3 hvnz_Vout)
  have hιHI_Vout : ContDiffOn ℝ (⊤ : ℕ∞) ι_HI V_out :=
    (hχ_Vout.smul hFraw_sm).congr fun x (hx : |‖x‖ - 1| < 2 * δ) => by
      dsimp [ι_HI]; simp only [hx, ↓reduceIte]
  have hιHI_Vext : ContDiffOn ℝ (⊤ : ℕ∞) ι_HI V_ext := by
    refine (contDiffOn_const (c := (0 : Vec4))).congr fun x (hx : 3 * δ / 2 < |‖x‖ - 1|) => ?_
    dsimp [ι_HI]
    split_ifs with hlt
    · have hge : b.rOut ≤ dist ‖x‖ (1 : ℝ) := by
        rw [Real.dist_eq]; dsimp [b]; linarith
      rw [b.zero_of_le_dist hge, zero_smul]
    · rfl
  have hιHI_sm : ContDiff ℝ (⊤ : ℕ∞) ι_HI := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |‖x‖ - 1| < 2 * δ
    · exact hιHI_Vout.contDiffAt (hOpen_Vout.mem_nhds hx)
    · have hx_ext : x ∈ V_ext := by
        change 3 * δ / 2 < |‖x‖ - 1|
        have hge : 2 * δ ≤ |‖x‖ - 1| := not_lt.mp hx
        linarith
      exact hιHI_Vext.contDiffAt (hOpen_Vext.mem_nhds hx_ext)
  refine ⟨U_HI, ι_HI, hOpen_UHI, hS2_UHI, Subset.trans hUHI_sub_Vout hVout_sub_sh, hιHI_sm, ?_⟩
  intro x hx
  have hx_Vout : |‖x‖ - 1| < 2 * δ := hUHI_sub_Vout hx
  refine ⟨(hΨ_Vout_W x hx_Vout).2, ?_⟩
  dsimp [ι_HI, F_raw]
  simp only [hx_Vout, ↓reduceIte]
  have hb_one : b ‖x‖ = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    dsimp [b]
    exact le_of_lt hx
  rw [hb_one, one_smul]

/-- Chain-rule formula for `(ΦT t)_* (T y) = T (ΦT t y)` and the Fréchet derivative of
`x ↦ ΦT (τ_fn x) (Y_fn x)` along `Ω`. -/
lemma stationary_flow_comp_fderiv
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (t : ℝ) {y : Vec4} (hy : y ∈ Ω) :
    fderiv ℝ (ΦT t) y (T y) = T (ΦT t y) ∧
    ∀ {U : Set Vec3}, IsOpen U → ∀ {p : Vec3}, p ∈ U →
      ∀ {τ_fn : Vec3 → ℝ} {Y_fn : Vec3 → Vec4},
        ContDiffOn ℝ (⊤ : ℕ∞) τ_fn U →
        ContDiffOn ℝ (⊤ : ℕ∞) Y_fn U →
        τ_fn p = t → Y_fn p = y →
        ∀ u : Vec3,
          fderiv ℝ (fun x => ΦT (τ_fn x) (Y_fn x)) p u =
            fderiv ℝ (ΦT t) y ((fderiv ℝ τ_fn p u) • T y + fderiv ℝ Y_fn p u) := by
  have hOpen_Ω := hData.vacuum.isOpen_domain
  have hgen_vec : ∀ z ∈ Ω, HasDerivAt (fun s => ΦT s z) (T z) 0 := by
    intro z hz
    have hv : ∀ v : Vec4, v = ∑ σ : Fin 4, v σ • basisVec4 σ := by
      intro v; ext μ; fin_cases μ <;> simp [Fin.sum_univ_four, basisVec4]
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 4)))
      (A := fun (σ : Fin 4) (s : ℝ) => (ΦT s z σ) • basisVec4 σ)
      (fun σ _ => (hData.flow_generator z hz σ).smul_const (basisVec4 σ))
    have hfn : (fun s : ℝ => ∑ σ : Fin 4, (ΦT s z σ) • basisVec4 σ) = fun s => ΦT s z := by
      funext s; exact (hv (ΦT s z)).symm
    rw [hv (T z)]
    simpa [Finset.sum_fn, hfn] using hsum
  have hΦt_d : DifferentiableAt ℝ (ΦT t) y :=
    ((stationary_flow_contDiffOn hData t).contDiffAt
      (hOpen_Ω.mem_nhds hy)).differentiableAt (by simp)
  have hpush_T : fderiv ℝ (ΦT t) y (T y) = T (ΦT t y) := by
    have hf1 : HasFDerivAt (ΦT t) (fderiv ℝ (ΦT t) y) (ΦT 0 y) := by
      rw [hData.flow_zero y hy]; exact hΦt_d.hasFDerivAt
    have hd1 : HasDerivAt (fun s => ΦT t (ΦT s y)) (fderiv ℝ (ΦT t) y (T y)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => ΦT s y) 0 hf1 (hgen_vec y hy)
    have hd2 : HasDerivAt (fun s => ΦT s (ΦT t y)) (T (ΦT t y)) 0 :=
      hgen_vec (ΦT t y) (hData.flow_mapsTo t hy)
    have hcomm : (fun s : ℝ => ΦT t (ΦT s y)) = fun s : ℝ => ΦT s (ΦT t y) := by
      funext s
      rw [← hData.flow_add t s y hy, add_comm t s, hData.flow_add s t y hy]
    rw [hcomm] at hd1
    exact hd1.unique hd2
  refine ⟨hpush_T, ?_⟩
  intro U hOpen_U p hp τ_fn Y_fn hτ_sm hY_sm hτ_p hY_p u
  have hOpen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hOpen_Ω
  have hGT_d : DifferentiableAt ℝ (Function.uncurry ΦT) (t, y) :=
    (hData.smooth_flow_T.contDiffAt
      (hOpen_prod.mem_nhds (x := (t, y)) ⟨trivial, hy⟩)).differentiableAt (by simp)
  have hGT_10 : fderiv ℝ (Function.uncurry ΦT) (t, y) ((1 : ℝ), (0 : Vec4)) = T (ΦT t y) := by
    have hline : HasDerivAt (fun s : ℝ => (t + s, y)) ((1 : ℝ), (0 : Vec4)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const (0 : ℝ) y)
    have hd1 : HasDerivAt (fun s : ℝ => Function.uncurry ΦT (t + s, y))
        (fderiv ℝ (Function.uncurry ΦT) (t, y) ((1 : ℝ), (0 : Vec4))) 0 := by
      have hf : HasFDerivAt (Function.uncurry ΦT)
          (fderiv ℝ (Function.uncurry ΦT) (t, y)) (t + 0, y) := by
        rw [add_zero]; exact hGT_d.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s => (t + s, y)) 0 hf hline
    have hd2 : HasDerivAt (fun s : ℝ => ΦT (t + s) y) (T (ΦT t y)) 0 := by
      have hd := hgen_vec (ΦT t y) (hData.flow_mapsTo t hy)
      have hfn : (fun s : ℝ => ΦT s (ΦT t y)) = fun s : ℝ => ΦT (t + s) y := by
        funext s; rw [← hData.flow_add s t y hy, add_comm s t]
      rwa [hfn] at hd
    exact hd1.unique hd2
  have hGT_0w : ∀ w : Vec4,
      fderiv ℝ (Function.uncurry ΦT) (t, y) ((0 : ℝ), w) = fderiv ℝ (ΦT t) y w := by
    intro w
    have hinj : HasFDerivAt (fun z : Vec4 => (t, z))
        ((0 : Vec4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec4)) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    have hcomp := hGT_d.hasFDerivAt.comp y hinj
    have hfd : fderiv ℝ (ΦT t) y w =
        fderiv ℝ (Function.uncurry ΦT) (t, y) ((0 : ℝ), w) := by
      change fderiv ℝ (Function.uncurry ΦT ∘ Prod.mk t) y w = _
      rw [hcomp.fderiv]; rfl
    exact hfd.symm
  have hτ_d : DifferentiableAt ℝ τ_fn p :=
    (hτ_sm.contDiffAt (hOpen_U.mem_nhds hp)).differentiableAt (by simp)
  have hY_d : DifferentiableAt ℝ Y_fn p :=
    (hY_sm.contDiffAt (hOpen_U.mem_nhds hp)).differentiableAt (by simp)
  have hpair : HasFDerivAt (fun x : Vec3 => (τ_fn x, Y_fn x))
      ((fderiv ℝ τ_fn p).prod (fderiv ℝ Y_fn p)) p :=
    hτ_d.hasFDerivAt.prodMk hY_d.hasFDerivAt
  have hGT_at : HasFDerivAt (Function.uncurry ΦT)
      (fderiv ℝ (Function.uncurry ΦT) (t, y)) (τ_fn p, Y_fn p) := by
    rw [hτ_p, hY_p]; exact hGT_d.hasFDerivAt
  have hcomp_all := (hGT_at.comp p hpair).fderiv
  change fderiv ℝ ((Function.uncurry ΦT) ∘ fun x => (τ_fn x, Y_fn x)) p u = _
  rw [hcomp_all]
  change fderiv ℝ (Function.uncurry ΦT) (t, y) (fderiv ℝ τ_fn p u, fderiv ℝ Y_fn p u) = _
  have hsplit : ((fderiv ℝ τ_fn p u, fderiv ℝ Y_fn p u) : ℝ × Vec4) =
      (fderiv ℝ τ_fn p u) • ((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), fderiv ℝ Y_fn p u) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, hGT_10, hGT_0w, ← hpush_T, ← map_smul, ← map_add]

/-- Step 4.3: First-order tangent Fréchet derivative, induced Riemannian metric invariance
(`sectionGramMat3 g ι_HI = sectionGramMat3 g ι`), shift invariance
(`sectionShiftParam3 g T ι_HI = sectionShiftParam3 g T ι`), and explicit resliced null generator
scaling (`n_HI(p) = exp(F_cal(Ψ p)) • (ΦT (τ_HI p))_* (n₀(Ψ p))`) across `unitSphere2`. -/
lemma resliced_section_fderiv_and_gram_shift_generator
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hZ_push : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Z_rad (Φ_tilde θ q) = fderiv ℝ (Φ_tilde θ) q (Z_rad q))
    (hZ_S2 : ∀ q ∈ unitSphere2,
      Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
      @inner ℝ Vec3 _ q (Z_rad q) = 0)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    {F_cal τ_inv τ_HI : Vec3 → ℝ} {Ψ : Vec3 → Vec3}
    (hτHI_sm : ContDiffOn ℝ (⊤ : ℕ∞) τ_HI shellO_S2)
    (hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ shellO_S2)
    (hτHI_def : ∀ x ∈ shellO_S2, τ_HI x = Ω_rot⁻¹ * τ_inv x)
    (hΨ_maps_S2 : MapsTo Ψ unitSphere2 unitSphere2)
    (hΨ_S2_eq : ∀ p ∈ unitSphere2, Ψ p = Φ_tilde (-τ_inv p) p)
    (hτ_inv_Z : ∀ p ∈ unitSphere2,
      1 - fderiv ℝ τ_inv p (Z_rad p) = Real.exp (F_cal (Ψ p)))
    (hfderiv_Ψ_tan : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      fderiv ℝ Ψ p u =
        fderiv ℝ (Φ_tilde (-τ_inv p)) p u - (fderiv ℝ τ_inv p u) • Z_rad (Ψ p))
    {U_HI : Set Vec3} {ι_HI : Vec3 → Vec4}
    (hOpen_UHI : IsOpen U_HI) (hS2_UHI : unitSphere2 ⊆ U_HI) (hUHI_sh : U_HI ⊆ shellO_S2)
    (hιHI_eq : ∀ x ∈ U_HI, ι (Ψ x) ∈ Ω ∧ ι_HI x = ΦT (τ_HI x) (ι (Ψ x))) :
    MapsTo ι_HI unitSphere2 H ∧
    (∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      fderiv ℝ ι_HI p u =
        fderiv ℝ (ΦT (τ_HI p)) (ι (Ψ p))
          ((fderiv ℝ τ_HI p u) • sectionGeneratorVec4 g T ι (Ψ p) +
            fderiv ℝ ι (Ψ p) (fderiv ℝ (Φ_tilde (-τ_inv p)) p u))) ∧
    (∀ p ∈ unitSphere2, ∀ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ p u₁ = 0 → @inner ℝ Vec3 _ p u₂ = 0 →
        bilinForm4 (g (ι_HI p)) (fderiv ℝ ι_HI p u₁) (fderiv ℝ ι_HI p u₂) =
          bilinForm4 (g (ι p)) (fderiv ℝ ι p u₁) (fderiv ℝ ι p u₂)) ∧
    (∀ p ∈ unitSphere2, sectionGramMat3 g ι_HI p = sectionGramMat3 g ι p) ∧
    (∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι_HI p)) (fderiv ℝ ι_HI p u)) ∧
    (∀ p ∈ unitSphere2, sectionShiftParam3 g T ι_HI p = sectionShiftParam3 g T ι p) ∧
    (∀ p ∈ unitSphere2,
      sectionGeneratorVec4 g T ι_HI p =
        Real.exp (F_cal (Ψ p)) •
          fderiv ℝ (ΦT (τ_HI p)) (ι (Ψ p)) (sectionGeneratorVec4 g T ι (Ψ p))) ∧
    (∀ p ∈ unitSphere2,
      sectionGeneratorVec4 g T ι_HI p =
        (Real.exp (F_cal (Ψ p)) * sectionCollinearityFactor3 g T f_H ι (Ψ p)) •
          lorentzGrad4 g f_H (ι_HI p)) ∧
    (∀ p ∈ unitSphere2,
      T (ι_HI p) ∉ (fderiv ℝ ι_HI p) '' {u : Vec3 | @inner ℝ Vec3 _ p u = 0}) := by
  have hOpen_Ω := hData.vacuum.isOpen_domain
  have hτ_sm_sh : ContDiffOn ℝ (⊤ : ℕ∞) τ_inv shellO_S2 :=
    ((contDiffOn_const (c := Ω_rot)).smul hτHI_sm).congr fun x hx => by
      change τ_inv x = Ω_rot * τ_HI x
      rw [hτHI_def x hx, ← mul_assoc, mul_inv_cancel₀ hΩ_ne, one_mul]
  have hus_Z : ∀ q ∈ unitSphere2, sectionShiftParam3 g T ι q = Ω_rot • Z_rad q := by
    intro q hq
    rw [(hZ_S2 q hq).1, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
  have hmaps_H : MapsTo ι_HI unitSphere2 H := by
    intro p hp
    have hq_S2 : Ψ p ∈ unitSphere2 := hΨ_maps_S2 hp
    have hιq_H : ι (Ψ p) ∈ H := hData.section_mapsTo hq_S2
    rw [(hιHI_eq p (hS2_UHI hp)).2]
    rw [hData.horizon_def] at hιq_H ⊢
    exact ⟨hData.flow_mapsTo (τ_HI p) hιq_H.1,
           by rw [hData.fH_stationary (τ_HI p) _ hιq_H.1, hιq_H.2]⟩
  -- Golden tangent Fréchet derivative formula for ι_HI
  have hfd_golden : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      fderiv ℝ ι_HI p u =
        fderiv ℝ (ΦT (τ_HI p)) (ι (Ψ p))
          ((fderiv ℝ τ_HI p u) • sectionGeneratorVec4 g T ι (Ψ p) +
            fderiv ℝ ι (Ψ p) (fderiv ℝ (Φ_tilde (-τ_inv p)) p u)) := by
    intro p hp u hpu
    let q : Vec3 := Ψ p
    have hq_S2 : q ∈ unitSphere2 := hΨ_maps_S2 hp
    have hp_UHI : p ∈ U_HI := hS2_UHI hp
    have hp_sh : p ∈ shellO_S2 := hUHI_sh hp_UHI
    have hιq_Ω : ι q ∈ Ω := (hιHI_eq p hp_UHI).1
    have hev : ι_HI =ᶠ[𝓝 p] fun x => ΦT (τ_HI x) (ι (Ψ x)) := by
      filter_upwards [hOpen_UHI.mem_nhds hp_UHI] with x hx using (hιHI_eq x hx).2
    rw [hev.fderiv_eq]
    have hY_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ι (Ψ x)) U_HI :=
      hData.smooth_section.comp_contDiffOn (hΨ_sm.mono hUHI_sh)
    have hcomp_T := (stationary_flow_comp_fderiv hData (τ_HI p) hιq_Ω).2
      hOpen_UHI hp_UHI (hτHI_sm.mono hUHI_sh) hY_sm rfl rfl u
    rw [hcomp_T]
    congr 1
    have hΨ_d : DifferentiableAt ℝ Ψ p :=
      (hΨ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
    have hι_d : DifferentiableAt ℝ ι q :=
      hData.smooth_section.differentiable (by simp) q
    have hY_fd : fderiv ℝ (fun x => ι (Ψ x)) p u = fderiv ℝ ι q (fderiv ℝ Ψ p u) := by
      change fderiv ℝ (ι ∘ Ψ) p u = _
      rw [fderiv_comp p hι_d hΨ_d]; rfl
    rw [hY_fd, hfderiv_Ψ_tan p hp u hpu]
    have hτ_rel : fderiv ℝ τ_inv p u = Ω_rot * fderiv ℝ τ_HI p u := by
      have hτ_d : DifferentiableAt ℝ τ_inv p :=
        (hτ_sm_sh.contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
      have hev_τ : τ_HI =ᶠ[𝓝 p] fun x => Ω_rot⁻¹ * τ_inv x := by
        filter_upwards [isOpen_shellO_S2.mem_nhds hp_sh] with x hx using hτHI_def x hx
      rw [hev_τ.fderiv_eq]
      have hfd_mul : fderiv ℝ (fun x => Ω_rot⁻¹ * τ_inv x) p u = Ω_rot⁻¹ * fderiv ℝ τ_inv p u := by
        have hd := (hτ_d.hasFDerivAt.const_mul Ω_rot⁻¹).fderiv
        rw [hd]; rfl
      rw [hfd_mul, ← mul_assoc, mul_inv_cancel₀ hΩ_ne, one_mul]
    have hTq_split : T (ι q) = sectionGeneratorVec4 g T ι q +
        Ω_rot • fderiv ℝ ι q (Z_rad q) := by
      have h1 : T (ι q) = sectionGeneratorVec4 g T ι q + sectionShiftVec4 g T ι q := by
        unfold sectionGeneratorVec4; abel
      rw [h1]; unfold sectionShiftVec4
      rw [hus_Z q hq_S2, map_smul]
    rw [hTq_split, hτ_rel, map_sub, map_smul, smul_add, smul_smul, mul_comm (fderiv ℝ τ_HI p u) Ω_rot]
    abel
  -- Induced metric invariance on T_p S²
  have hmetric_inv : ∀ p ∈ unitSphere2, ∀ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ p u₁ = 0 → @inner ℝ Vec3 _ p u₂ = 0 →
        bilinForm4 (g (ι_HI p)) (fderiv ℝ ι_HI p u₁) (fderiv ℝ ι_HI p u₂) =
          bilinForm4 (g (ι p)) (fderiv ℝ ι p u₁) (fderiv ℝ ι p u₂) := by
    intro p hp u₁ u₂ hu₁ hu₂
    let q : Vec3 := Ψ p
    have hq_S2 : q ∈ unitSphere2 := hΨ_maps_S2 hp
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
    have hιq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq_S2
    have hLor_q := hData.vacuum.lorentzian (ι q) hιq_Ω
    have hΦt_d : DifferentiableAt ℝ (ΦT (τ_HI p)) (ι q) :=
      ((stationary_flow_contDiffOn hData (τ_HI p)).contDiffAt
        (hOpen_Ω.mem_nhds hιq_Ω)).differentiableAt (by simp)
    rw [hfd_golden p hp u₁ hu₁, hfd_golden p hp u₂ hu₂,
        (hιHI_eq p (hS2_UHI hp)).2,
        bilinForm4_pullbackSym2_4_eq hΦt_d,
        stationary_flow_isometry hData (τ_HI p) (ι q) hιq_Ω]
    let nq : Vec4 := sectionGeneratorVec4 g T ι q
    let w₁ : Vec3 := fderiv ℝ (Φ_tilde (-τ_inv p)) p u₁
    let w₂ : Vec3 := fderiv ℝ (Φ_tilde (-τ_inv p)) p u₂
    have hw₁_tan : @inner ℝ Vec3 _ q w₁ = 0 := by
      dsimp [q, w₁]; rw [hΨ_S2_eq p hp]; exact hΦ_tan (-τ_inv p) hp hu₁
    have hw₂_tan : @inner ℝ Vec3 _ q w₂ = 0 := by
      dsimp [q, w₂]; rw [hΨ_S2_eq p hp]; exact hΦ_tan (-τ_inv p) hp hu₂
    have hn_null : bilinForm4 (g (ι q)) nq nq = 0 :=
      (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).2
    have hn_orth : ∀ w : Vec3, @inner ℝ Vec3 _ q w = 0 →
        bilinForm4 (g (ι q)) nq (fderiv ℝ ι q w) = 0 :=
      (sectionGeneratorVec4_orthog_and_ne_zero hq_S2 hLor_q.isSymm
        (hData.section_spacelike q hq_S2) (hData.slicing_transverse q hq_S2)).2.1
    rw [bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_left, bilinForm4_smul_right, hn_null,
        bilinForm4_smul_left, hn_orth w₂ hw₂_tan,
        bilinForm4_symm hLor_q.isSymm (fderiv ℝ ι q w₁) _,
        bilinForm4_smul_left, hn_orth w₁ hw₁_tan]
    simp only [mul_zero, add_zero, zero_add]
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_S2 hw₁_tan hw₂_tan,
        ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp hu₁ hu₂]
    dsimp [q, w₁, w₂]
    rw [hΨ_S2_eq p hp]
    exact hΦ_iso (-τ_inv p) p hp_sh u₁ u₂
  have hgram_eq : ∀ p ∈ unitSphere2, sectionGramMat3 g ι_HI p = sectionGramMat3 g ι p := by
    intro p hp
    ext i j
    unfold sectionGramMat3
    rw [hmetric_inv p hp _ _
      (inner_sphereTangentProj3_self hp (basisVec3 i))
      (inner_sphereTangentProj3_self hp (basisVec3 j))]
  have hspace_HI : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι_HI p)) (fderiv ℝ ι_HI p u) := by
    intro p hp u hpu hu_ne
    unfold quadForm4
    rw [hmetric_inv p hp u u hpu hpu]
    exact hData.section_spacelike p hp u hpu hu_ne
  -- Shift pairing g(T, dι_HI u) = g(T, dι u) and sectionShiftParam3 invariance
  have hT_pair : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
      bilinForm4 (g (ι_HI p)) (T (ι_HI p)) (fderiv ℝ ι_HI p u) =
        bilinForm4 (g (ι p)) (T (ι p)) (fderiv ℝ ι p u) := by
    intro p hp u hpu
    let q : Vec3 := Ψ p
    have hq_S2 : q ∈ unitSphere2 := hΨ_maps_S2 hp
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
    have hιq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq_S2
    have hιp_Ω : ι p ∈ Ω := hData.section_mapsTo_domain hp
    have hLor_q := hData.vacuum.lorentzian (ι q) hιq_Ω
    have hLor_p := hData.vacuum.lorentzian (ι p) hιp_Ω
    have hΦt_d : DifferentiableAt ℝ (ΦT (τ_HI p)) (ι q) :=
      ((stationary_flow_contDiffOn hData (τ_HI p)).contDiffAt
        (hOpen_Ω.mem_nhds hιq_Ω)).differentiableAt (by simp)
    have hT_push := (stationary_flow_comp_fderiv hData (τ_HI p) hιq_Ω).1
    rw [hfd_golden p hp u hpu, (hιHI_eq p (hS2_UHI hp)).2, ← hT_push,
        bilinForm4_pullbackSym2_4_eq hΦt_d,
        stationary_flow_isometry hData (τ_HI p) (ι q) hιq_Ω]
    let nq : Vec4 := sectionGeneratorVec4 g T ι q
    let np : Vec4 := sectionGeneratorVec4 g T ι p
    let w_u : Vec3 := fderiv ℝ (Φ_tilde (-τ_inv p)) p u
    have hwu_tan : @inner ℝ Vec3 _ q w_u = 0 := by
      dsimp [q, w_u]; rw [hΨ_S2_eq p hp]; exact hΦ_tan (-τ_inv p) hp hpu
    have hZq_tan : @inner ℝ Vec3 _ q (Z_rad q) = 0 := (hZ_S2 q hq_S2).2
    have hZp_tan : @inner ℝ Vec3 _ p (Z_rad p) = 0 := (hZ_S2 p hp).2
    have hTq_eq : T (ι q) = nq + Ω_rot • fderiv ℝ ι q (Z_rad q) := by
      have h1 : T (ι q) = nq + sectionShiftVec4 g T ι q := by
        dsimp [nq]; unfold sectionGeneratorVec4; abel
      rw [h1]; unfold sectionShiftVec4; rw [hus_Z q hq_S2, map_smul]
    have hTp_eq : T (ι p) = np + Ω_rot • fderiv ℝ ι p (Z_rad p) := by
      have h1 : T (ι p) = np + sectionShiftVec4 g T ι p := by
        dsimp [np]; unfold sectionGeneratorVec4; abel
      rw [h1]; unfold sectionShiftVec4; rw [hus_Z p hp, map_smul]
    have hnq_null : bilinForm4 (g (ι q)) nq nq = 0 :=
      (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).2
    have hnq_orth := (sectionGeneratorVec4_orthog_and_ne_zero hq_S2 hLor_q.isSymm
      (hData.section_spacelike q hq_S2) (hData.slicing_transverse q hq_S2)).2.1
    have hnp_orth := (sectionGeneratorVec4_orthog_and_ne_zero hp hLor_p.isSymm
      (hData.section_spacelike p hp) (hData.slicing_transverse p hp)).2.1
    rw [hTq_eq, hTp_eq,
        bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
        bilinForm4_smul_right, hnq_null, hnq_orth w_u hwu_tan,
        bilinForm4_symm hLor_q.isSymm (Ω_rot • fderiv ℝ ι q (Z_rad q)) _,
        bilinForm4_smul_left, bilinForm4_smul_right, hnq_orth (Z_rad q) hZq_tan,
        bilinForm4_add_left, hnp_orth u hpu,
        bilinForm4_smul_left, bilinForm4_smul_left]
    simp only [mul_zero, add_zero, zero_add]
    congr 1
    have hZq_push : Z_rad q = fderiv ℝ (Φ_tilde (-τ_inv p)) p (Z_rad p) := by
      dsimp [q]; rw [hΨ_S2_eq p hp]; exact hZ_push (-τ_inv p) p hp_sh
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_S2 hZq_tan hwu_tan,
        ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp hZp_tan hpu]
    rw [hZq_push]
    dsimp [q, w_u]
    rw [hΨ_S2_eq p hp]
    exact hΦ_iso (-τ_inv p) p hp_sh (Z_rad p) u
  have hshift_eq : ∀ p ∈ unitSphere2,
      sectionShiftParam3 g T ι_HI p = sectionShiftParam3 g T ι p := by
    intro p hp
    unfold sectionShiftParam3
    have hb_eq : (fun j : Fin 3 =>
        bilinForm4 (g (ι_HI p)) (T (ι_HI p))
          (fderiv ℝ ι_HI p (sphereTangentProj3 p (basisVec3 j)))) =
      fun j : Fin 3 =>
        bilinForm4 (g (ι p)) (T (ι p))
          (fderiv ℝ ι p (sphereTangentProj3 p (basisVec3 j))) := by
      funext j
      exact hT_pair p hp _ (inner_sphereTangentProj3_self hp (basisVec3 j))
    rw [hgram_eq p hp, hb_eq]
  -- Resliced null generator formula & collinearity with lorentzGrad4 g f_H
  have hgen_HI : ∀ p ∈ unitSphere2,
      sectionGeneratorVec4 g T ι_HI p =
        Real.exp (F_cal (Ψ p)) •
          fderiv ℝ (ΦT (τ_HI p)) (ι (Ψ p)) (sectionGeneratorVec4 g T ι (Ψ p)) := by
    intro p hp
    have hq_S2 : Ψ p ∈ unitSphere2 := hΨ_maps_S2 hp
    have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
    have hιq_Ω : ι (Ψ p) ∈ Ω := hData.section_mapsTo_domain hq_S2
    have hZp_tan : @inner ℝ Vec3 _ p (Z_rad p) = 0 := (hZ_S2 p hp).2
    have hus_tan : @inner ℝ Vec3 _ p (sectionShiftParam3 g T ι p) = 0 := by
      rw [hus_Z p hp, real_inner_smul_right, hZp_tan, mul_zero]
    change T (ι_HI p) - fderiv ℝ ι_HI p (sectionShiftParam3 g T ι_HI p) = _
    rw [hshift_eq p hp, hfd_golden p hp _ hus_tan,
        (hιHI_eq p (hS2_UHI hp)).2,
        ← (stationary_flow_comp_fderiv hData (τ_HI p) hιq_Ω).1]
    have hTq_eq : T (ι (Ψ p)) = sectionGeneratorVec4 g T ι (Ψ p) +
        Ω_rot • fderiv ℝ ι (Ψ p) (Z_rad (Ψ p)) := by
      have h1 : T (ι (Ψ p)) = sectionGeneratorVec4 g T ι (Ψ p) +
          sectionShiftVec4 g T ι (Ψ p) := by
        unfold sectionGeneratorVec4; abel
      rw [h1]; unfold sectionShiftVec4; rw [hus_Z (Ψ p) hq_S2, map_smul]
    have hτHI_us : fderiv ℝ τ_HI p (sectionShiftParam3 g T ι p) =
        fderiv ℝ τ_inv p (Z_rad p) := by
      rw [hus_Z p hp, map_smul, smul_eq_mul]
      have hτ_d : DifferentiableAt ℝ τ_inv p :=
        (hτ_sm_sh.contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
      have hev_τ : τ_HI =ᶠ[𝓝 p] fun x => Ω_rot⁻¹ * τ_inv x := by
        filter_upwards [isOpen_shellO_S2.mem_nhds hp_sh] with x hx using hτHI_def x hx
      rw [hev_τ.fderiv_eq]
      have hfd_mul : fderiv ℝ (fun x => Ω_rot⁻¹ * τ_inv x) p (Z_rad p) =
          Ω_rot⁻¹ * fderiv ℝ τ_inv p (Z_rad p) := by
        rw [(hτ_d.hasFDerivAt.const_mul Ω_rot⁻¹).fderiv]; rfl
      rw [hfd_mul, ← mul_assoc, mul_inv_cancel₀ hΩ_ne, one_mul]
    have hL_us : fderiv ℝ (Φ_tilde (-τ_inv p)) p (sectionShiftParam3 g T ι p) =
        Ω_rot • Z_rad (Ψ p) := by
      rw [hus_Z p hp, map_smul]
      congr 1
      rw [hΨ_S2_eq p hp]; exact (hZ_push (-τ_inv p) p hp_sh).symm
    rw [hTq_eq, hτHI_us, hL_us, map_smul, ← map_sub]
    have hdiff_vec : (sectionGeneratorVec4 g T ι (Ψ p) +
          Ω_rot • fderiv ℝ ι (Ψ p) (Z_rad (Ψ p))) -
        ((fderiv ℝ τ_inv p (Z_rad p)) • sectionGeneratorVec4 g T ι (Ψ p) +
          Ω_rot • fderiv ℝ ι (Ψ p) (Z_rad (Ψ p))) =
        Real.exp (F_cal (Ψ p)) • sectionGeneratorVec4 g T ι (Ψ p) := by
      rw [← hτ_inv_Z p hp, sub_smul, one_smul]
      abel
    rw [hdiff_vec, map_smul]
  have hcol : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q) :=
    fun _ hq => (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1
  have hsg₀ := (sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hData.smooth_section hData.section_mapsTo hData.section_spacelike
    hData.slicing_transverse hcol).2
  have hgen_HI_grad : ∀ p ∈ unitSphere2,
      sectionGeneratorVec4 g T ι_HI p =
        (Real.exp (F_cal (Ψ p)) * sectionCollinearityFactor3 g T f_H ι (Ψ p)) •
          lorentzGrad4 g f_H (ι_HI p) := by
    intro p hp
    have hq_S2 : Ψ p ∈ unitSphere2 := hΨ_maps_S2 hp
    have hιq_Ω : ι (Ψ p) ∈ Ω := hData.section_mapsTo_domain hq_S2
    rw [hgen_HI p hp, (hsg₀ (Ψ p) hq_S2).2.1, map_smul,
        stationary_flow_preserves_lorentzGrad_fH hData (τ_HI p) hιq_Ω,
        ← (hιHI_eq p (hS2_UHI hp)).2, smul_smul]
  have htrans_HI : ∀ p ∈ unitSphere2,
      T (ι_HI p) ∉ (fderiv ℝ ι_HI p) '' {u : Vec3 | @inner ℝ Vec3 _ p u = 0} := by
    intro p hp ⟨u, (hpu : @inner ℝ Vec3 _ p u = 0), hTu⟩
    have hq_S2 : Ψ p ∈ unitSphere2 := hΨ_maps_S2 hp
    have hp_H : ι_HI p ∈ H := hmaps_H hp
    have hp_Ω : ι_HI p ∈ Ω := hData.horizon_subset_domain hp_H
    have hLor_p := hData.vacuum.lorentzian (ι_HI p) hp_Ω
    have hus_tan : @inner ℝ Vec3 _ p (sectionShiftParam3 g T ι_HI p) = 0 := by
      rw [hshift_eq p hp, hus_Z p hp, real_inner_smul_right, (hZ_S2 p hp).2, mul_zero]
    let v_diff : Vec3 := u - sectionShiftParam3 g T ι_HI p
    have hv_tan : @inner ℝ Vec3 _ p v_diff = 0 := by
      dsimp [v_diff]; rw [inner_sub_right, hpu, hus_tan, sub_zero]
    have hgen_eq_v : sectionGeneratorVec4 g T ι_HI p = fderiv ℝ ι_HI p v_diff := by
      dsimp [v_diff]; rw [map_sub]; unfold sectionGeneratorVec4 sectionShiftVec4
      rw [← hTu]
    have hquad_zero : quadForm4 (g (ι_HI p)) (sectionGeneratorVec4 g T ι_HI p) = 0 := by
      unfold quadForm4
      rw [hgen_HI_grad p hp, bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_lorentzGrad4_left_gnj hLor_p.isSymm hLor_p.det_neg.ne]
      have hnull : ∑ μ : Fin 4, pderiv4 μ f_H (ι_HI p) * (lorentzGrad4 g f_H (ι_HI p)) μ =
          gradNormSq4 g f_H (ι_HI p) := by
        unfold gradNormSq4
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hl : (lorentzGrad4 g f_H (ι_HI p)) μ =
            ∑ ν : Fin 4, (g (ι_HI p))⁻¹ μ ν * pderiv4 ν f_H (ι_HI p) := rfl
        rw [hl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ => by ring
      rw [hnull, hData.fH_null _ hp_H, mul_zero, mul_zero]
    have hv_zero : v_diff = 0 := by
      by_contra hv_ne
      have hpos := hspace_HI p hp v_diff hv_tan hv_ne
      rw [← hgen_eq_v, hquad_zero] at hpos
      exact lt_irrefl 0 hpos
    have hgen_zero : sectionGeneratorVec4 g T ι_HI p = 0 := by
      rw [hgen_eq_v, hv_zero, map_zero]
    rw [hgen_HI_grad p hp] at hgen_zero
    have hc_ne : Real.exp (F_cal (Ψ p)) * sectionCollinearityFactor3 g T f_H ι (Ψ p) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (hsg₀ (Ψ p) hq_S2).1
    have hℓ_zero : lorentzGrad4 g f_H (ι_HI p) = 0 :=
      (smul_eq_zero.mp hgen_zero).resolve_left hc_ne
    have hp_reg : ι_HI p ∈ horizonRegDomain4 Ω f_H :=
      horizon_subset_horizonRegDomain4 hData hp_H
    have h1 := bilinForm4_lorentzGrad4_horizonTransverseGrad4 hData.vacuum.lorentzian hp_reg
    have h0s : (0 : Vec4) = (0 : ℝ) • (0 : Vec4) := (zero_smul ℝ _).symm
    rw [hℓ_zero, h0s, bilinForm4_smul_left, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨hmaps_H, hfd_golden, hmetric_inv, hgram_eq, hspace_HI, hshift_eq,
    hgen_HI, hgen_HI_grad, htrans_HI⟩

/-- Step 4.4: Identical vanishing of the slicing-normalized surface gravity and 4D Levi-Civita
generator covariant acceleration (`sectionSurfaceGravity3 g T ι_HI ≡ 0` and
`sectionGeneratorAccel4 g T ι_HI ≡ 0`) across all of `unitSphere2` (including both poles). -/
lemma resliced_section_zero_surface_gravity_and_accel
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3} {Ω_rot : ℝ}
    (hΩ_ne : Ω_rot ≠ 0)
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hZ_S2 : ∀ q ∈ unitSphere2,
      Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
      @inner ℝ Vec3 _ q (Z_rad q) = 0)
    {F_cal τ_HI : Vec3 → ℝ} {Ψ Θ : Vec3 → Vec3}
    (hΨ_maps_S2 : MapsTo Ψ unitSphere2 unitSphere2)
    (hΘ_maps_S2 : MapsTo Θ unitSphere2 unitSphere2)
    (hΘΨ_S2 : ∀ x ∈ shellO_S2, Θ (Ψ x) = x ∧ Ψ (Θ x) = x)
    (hFcal_S2_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun θ => F_cal (Φ_tilde θ q))
        (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι q) 0)
    (hΘ_orbit_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun θ => Θ (Φ_tilde θ q))
        (Real.exp (-F_cal q) • Z_rad (Θ q)) 0)
    {ι_HI : Vec3 → Vec4}
    (hιHI_sm : ContDiff ℝ (⊤ : ℕ∞) ι_HI)
    (hιHI_S2_eq : ∀ p ∈ unitSphere2, ι_HI p = ΦT (τ_HI p) (ι (Ψ p)))
    (hmaps_H : MapsTo ι_HI unitSphere2 H)
    (hspace_HI : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 → u ≠ 0 →
      0 < quadForm4 (g (ι_HI p)) (fderiv ℝ ι_HI p u))
    (htrans_HI : ∀ p ∈ unitSphere2,
      T (ι_HI p) ∉ (fderiv ℝ ι_HI p) '' {u : Vec3 | @inner ℝ Vec3 _ p u = 0})
    (hshift_eq : ∀ p ∈ unitSphere2, sectionShiftParam3 g T ι_HI p = sectionShiftParam3 g T ι p)
    (hgen_HI : ∀ p ∈ unitSphere2,
      sectionGeneratorVec4 g T ι_HI p =
        Real.exp (F_cal (Ψ p)) •
          fderiv ℝ (ΦT (τ_HI p)) (ι (Ψ p)) (sectionGeneratorVec4 g T ι (Ψ p)))
    (hgen_HI_grad : ∀ p ∈ unitSphere2,
      sectionGeneratorVec4 g T ι_HI p =
        (Real.exp (F_cal (Ψ p)) * sectionCollinearityFactor3 g T f_H ι (Ψ p)) •
          lorentzGrad4 g f_H (ι_HI p)) :
    ∀ p ∈ unitSphere2,
      sectionSurfaceGravity3 g T ι_HI p = 0 ∧
      sectionGeneratorAccel4 g T ι_HI p = 0 := by
  have hus_Z : ∀ q ∈ unitSphere2, sectionShiftParam3 g T ι q = Ω_rot • Z_rad q := by
    intro q hq
    rw [(hZ_S2 q hq).1, smul_smul, mul_inv_cancel₀ hΩ_ne, one_smul]
  have hcol₀ : ∀ q ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q) :=
    fun _ hq => (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1
  have hsg₀_all := sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hData.smooth_section hData.section_mapsTo hData.section_spacelike
    hData.slicing_transverse hcol₀
  rcases hsg₀_all.1 with ⟨W_reg₀, hOpen_W₀, hS2_W₀, _, hc₀_sm, _⟩
  have hsg₀ := hsg₀_all.2
  have hcol_HI : ∀ p ∈ unitSphere2,
      ∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι_HI p = c • lorentzGrad4 g f_H (ι_HI p) := by
    intro p hp
    exact ⟨Real.exp (F_cal (Ψ p)) * sectionCollinearityFactor3 g T f_H ι (Ψ p),
      mul_ne_zero (Real.exp_ne_zero _) (hsg₀ (Ψ p) (hΨ_maps_S2 hp)).1,
      hgen_HI_grad p hp⟩
  have hsg_HI_all := sectionGeneratorAccel4_and_surfaceGravity_of_collinear hData
    hιHI_sm hmaps_H hspace_HI htrans_HI hcol_HI
  rcases hsg_HI_all.1 with ⟨W_reg_HI, hOpen_WHI, hS2_WHI, _, hcHI_sm, _⟩
  have hsg_HI := hsg_HI_all.2
  let c₀ : Vec3 → ℝ := sectionCollinearityFactor3 g T f_H ι
  let c_HI : Vec3 → ℝ := sectionCollinearityFactor3 g T f_H ι_HI
  have hcHI_eq_S2 : ∀ z ∈ unitSphere2, c_HI z = Real.exp (F_cal (Ψ z)) * c₀ (Ψ z) := by
    intro z hz
    change bilinForm4 (g (ι_HI z)) (sectionGeneratorVec4 g T ι_HI z)
        (horizonTransverseGrad4 f_H (ι_HI z)) =
      Real.exp (F_cal (Ψ z)) * c₀ (Ψ z)
    rw [hgen_HI_grad z hz, bilinForm4_smul_left,
        bilinForm4_lorentzGrad4_horizonTransverseGrad4 hData.vacuum.lorentzian
          (horizon_subset_horizonRegDomain4 hData (hmaps_H hz)),
        mul_one]
  intro p hp
  let q : Vec3 := Ψ p
  have hq_S2 : q ∈ unitSphere2 := hΨ_maps_S2 hp
  have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
  have hp_sh : p ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp
  have hΘq_eq : Θ q = p := (hΘΨ_S2 p hp_sh).1
  -- Differentiate c_HI (Θ (Φ_tilde β q)) = exp (F_cal (Φ_tilde β q)) * c₀ (Φ_tilde β q) at β = 0
  have hγ_0 : Θ (Φ_tilde 0 q) = p := by rw [hΦ_zero q hq_sh, hΘq_eq]
  have hcHI_d : DifferentiableAt ℝ c_HI p :=
    (hcHI_sm.contDiffAt (hOpen_WHI.mem_nhds (hS2_WHI hp))).differentiableAt (by simp)
  have hcHI_hf : HasFDerivAt c_HI (fderiv ℝ c_HI p) (Θ (Φ_tilde 0 q)) := by
    rw [hγ_0]; exact hcHI_d.hasFDerivAt
  have hd_lhs : HasDerivAt (fun β => c_HI (Θ (Φ_tilde β q)))
      (fderiv ℝ c_HI p (Real.exp (-F_cal q) • Z_rad p)) 0 := by
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun β => Θ (Φ_tilde β q)) 0
      hcHI_hf (hΘ_orbit_deriv q hq_S2)
    rwa [hΘq_eq] at hc
  have hexp_d : HasDerivAt (fun β => Real.exp (F_cal (Φ_tilde β q)))
      (Real.exp (F_cal q) * (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι q)) 0 := by
    have hd := (hFcal_S2_deriv q hq_S2).exp
    rwa [hΦ_zero q hq_sh] at hd
  have hc₀_d_q : DifferentiableAt ℝ c₀ q :=
    (hc₀_sm.contDiffAt (hOpen_W₀.mem_nhds (hS2_W₀ hq_S2))).differentiableAt (by simp)
  have hc₀_orbit_d : HasDerivAt (fun β => c₀ (Φ_tilde β q))
      (fderiv ℝ c₀ q (Z_rad q)) 0 := by
    have hf : HasFDerivAt c₀ (fderiv ℝ c₀ q) (Φ_tilde 0 q) := by
      rw [hΦ_zero q hq_sh]; exact hc₀_d_q.hasFDerivAt
    have h1 := hΦ_deriv 0 q hq_sh
    rw [hΦ_zero q hq_sh] at h1
    exact HasFDerivAt.comp_hasDerivAt (f := fun β => Φ_tilde β q) 0 hf h1
  have hd_rhs : HasDerivAt (fun β => Real.exp (F_cal (Φ_tilde β q)) * c₀ (Φ_tilde β q))
      ((Real.exp (F_cal q) * (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι q)) * c₀ q +
        Real.exp (F_cal q) * fderiv ℝ c₀ q (Z_rad q)) 0 := by
    have hp_d := hexp_d.mul hc₀_orbit_d
    rwa [hΦ_zero q hq_sh] at hp_d
  have hfn_c : (fun β => c_HI (Θ (Φ_tilde β q))) =
      fun β => Real.exp (F_cal (Φ_tilde β q)) * c₀ (Φ_tilde β q) := by
    funext β
    have hβ_S2 : Φ_tilde β q ∈ unitSphere2 := hΦ_S2 β hq_S2
    have hΘβ_S2 : Θ (Φ_tilde β q) ∈ unitSphere2 := hΘ_maps_S2 hβ_S2
    rw [hcHI_eq_S2 _ hΘβ_S2, (hΘΨ_S2 _ (unitSphere2_subset_shellO_S2 hβ_S2)).2]
  rw [hfn_c] at hd_lhs
  have hderiv_eq := hd_lhs.unique hd_rhs
  rw [map_smul, smul_eq_mul] at hderiv_eq
  -- Relate (fderiv c_HI p (u_s_HI p)) / c_HI p to exp (F_cal q) * (α_0 q + (fderiv c₀ q (u_s q)) / c₀ q)
  have hc₀_q_ne : c₀ q ≠ 0 := (hsg₀ q hq_S2).1
  have hexp_pos : Real.exp (F_cal q) ≠ 0 := Real.exp_ne_zero _
  have hexp_prod : Real.exp (F_cal q) * Real.exp (-F_cal q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog_term :
      (fderiv ℝ c_HI p (sectionShiftParam3 g T ι_HI p)) / c_HI p =
        Real.exp (F_cal q) *
          (sectionSurfaceGravity3 g T ι q +
            (fderiv ℝ c₀ q (sectionShiftParam3 g T ι q)) / c₀ q) := by
    rw [hshift_eq p hp, hus_Z p hp, hus_Z q hq_S2, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hcHI_eq_S2 p hp]
    have hnum_eq : Ω_rot * fderiv ℝ c_HI p (Z_rad p) =
        (Real.exp (F_cal q)) ^ 2 *
          (sectionSurfaceGravity3 g T ι q * c₀ q + Ω_rot * fderiv ℝ c₀ q (Z_rad q)) := by
      calc Ω_rot * fderiv ℝ c_HI p (Z_rad p)
        _ = Ω_rot * Real.exp (F_cal q) * (Real.exp (-F_cal q) * fderiv ℝ c_HI p (Z_rad p)) := by
              linear_combination -Ω_rot * fderiv ℝ c_HI p (Z_rad p) * hexp_prod
        _ = Ω_rot * Real.exp (F_cal q) *
              ((Real.exp (F_cal q) * (Ω_rot⁻¹ * sectionSurfaceGravity3 g T ι q)) * c₀ q +
                Real.exp (F_cal q) * fderiv ℝ c₀ q (Z_rad q)) := by rw [hderiv_eq]
        _ = (Real.exp (F_cal q)) ^ 2 *
              (sectionSurfaceGravity3 g T ι q * c₀ q + Ω_rot * fderiv ℝ c₀ q (Z_rad q)) := by
              field_simp [hΩ_ne]
    change (Ω_rot * fderiv ℝ c_HI p (Z_rad p)) / (Real.exp (F_cal q) * c₀ q) = _
    rw [hnum_eq]
    field_simp [hc₀_q_ne, hexp_pos]
  -- Relate Hájiček pairing at ι_HI p to exp (F_cal q) * Hájiček pairing at ι q
  have hιq_H : ι q ∈ H := hData.section_mapsTo hq_S2
  have hιq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq_S2
  have hLor_q := hData.vacuum.lorentzian (ι q) hιq_Ω
  have hnq_ker : ∑ μ : Fin 4, pderiv4 μ f_H (ι q) * (sectionGeneratorVec4 g T ι q) μ = 0 := by
    rw [← bilinForm4_lorentzGrad4_left_gnj hLor_q.isSymm hLor_q.det_neg.ne]
    have hnull := (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).2
    unfold quadForm4 at hnull
    rw [(hsg₀ q hq_S2).2.1, bilinForm4_smul_left, bilinForm4_smul_right] at hnull
    have hℓ_null : bilinForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) (lorentzGrad4 g f_H (ι q)) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hc₀_q_ne)).resolve_left hc₀_q_ne
    rw [(hsg₀ q hq_S2).2.1, bilinForm4_smul_right, hℓ_null, mul_zero]
  have hhaj_term :
      (∑ μ : Fin 4, hajicekCov4 g f_H (ι_HI p) μ * sectionGeneratorVec4 g T ι_HI p μ) =
        Real.exp (F_cal q) *
          (∑ μ : Fin 4, hajicekCov4 g f_H (ι q) μ * sectionGeneratorVec4 g T ι q μ) := by
    have hcomp_smul : ∀ μ : Fin 4,
        sectionGeneratorVec4 g T ι_HI p μ =
          Real.exp (F_cal q) *
            (fderiv ℝ (ΦT (τ_HI p)) (ι q) (sectionGeneratorVec4 g T ι q)) μ := by
      intro μ; rw [hgen_HI p hp]; rfl
    simp_rw [hcomp_smul]
    rw [hιHI_S2_eq p hp]
    have hpull : (∑ μ : Fin 4, hajicekCov4 g f_H (ΦT (τ_HI p) (ι q)) μ *
          (Real.exp (F_cal q) *
            (fderiv ℝ (ΦT (τ_HI p)) (ι q) (sectionGeneratorVec4 g T ι q)) μ)) =
        Real.exp (F_cal q) *
          (∑ μ : Fin 4, hajicekCov4 g f_H (ΦT (τ_HI p) (ι q)) μ *
            (fderiv ℝ (ΦT (τ_HI p)) (ι q) (sectionGeneratorVec4 g T ι q)) μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, stationary_flow_preserves_hajicekCov4_on_horizon hData (τ_HI p) hιq_H hnq_ker]
  have hα_HI_zero : sectionSurfaceGravity3 g T ι_HI p = 0 := by
    rw [(hsg_HI p hp).2.2.2, hhaj_term, hlog_term]
    dsimp only [c₀]
    rw [(hsg₀ q hq_S2).2.2.2]
    ring
  refine ⟨hα_HI_zero, ?_⟩
  rw [(hsg_HI p hp).2.2.1, hα_HI_zero, zero_smul]

/-- **Step 1B-2B Main Theorem (Hollands–Ishibashi Resliced Zero-Surface-Gravity Axisymmetric Section)**:
Every smooth (`C^∞`) 4D stationary pure-vacuum rotating mean-degenerate `S²` horizon component
`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι` admits a smoothly resliced compact `S²`
cross-section `ι_HI : Vec3 → Vec4` (`ContDiff ℝ ⊤ ι_HI`) together with the global pole-free
`2π`-periodic radial axial isometry flow `(Φ_tilde, Z_rad, Ω_rot ≠ 0)` and meridian decomposition
`(p_minus, p_plus, e₁, e₂, m, m', J_perp, R_jac, L_mer, E_minus, E_plus)` such that:
1. `RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI` holds on `(Ω, H, f_H)`;
2. `sectionSurfaceGravity3 g T ι_HI q = 0` and `sectionGeneratorAccel4 g T ι_HI q = 0`
   **identically at every `q ∈ unitSphere2`** (including both poles `p_minus, p_plus`);
3. `sectionGramMat3 g ι_HI q = sectionGramMat3 g ι q` on `unitSphere2`,
   `cylMetricMat3 g ι_HI x = cylMetricMat3 g ι x` for all `x ≠ 0`, and
   `sectionShiftParam3 g T ι_HI q = sectionShiftParam3 g T ι q = Ω_rot • Z_rad q` on `unitSphere2`;
4. `Φ_tilde` has minimal period `2π` on `unitSphere2`
   (`∀ θ ∈ Ioo 0 (2π), ∃ q ∈ unitSphere2, Φ_tilde θ q ≠ q`) and satisfies the complete meridian
   axisymmetric decomposition for `ι_HI` (including pole normal charts `E_minus, E_plus`). -/
theorem exists_hollands_ishibashi_resliced_section
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (ι_HI : Vec3 → Vec4)
      (Φ_tilde : ℝ → Vec3 → Vec3) (Z_rad : Vec3 → Vec3)
      (Ω_rot : ℝ) (p_minus p_plus e₁ e₂ : Vec3)
      (m m' J_perp : ℝ → Vec3) (R_jac : ℝ → ℝ) (L_mer : ℝ)
      (E_minus E_plus : ℝ × ℝ → Vec3),
      RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI ∧
      (∀ q ∈ unitSphere2,
        sectionSurfaceGravity3 g T ι_HI q = 0 ∧
        sectionGeneratorAccel4 g T ι_HI q = 0) ∧
      (∀ q ∈ unitSphere2, sectionGramMat3 g ι_HI q = sectionGramMat3 g ι q) ∧
      (∀ x : Vec3, x ≠ 0 → cylMetricMat3 g ι_HI x = cylMetricMat3 g ι x) ∧
      (∀ q ∈ unitSphere2, sectionShiftParam3 g T ι_HI q = sectionShiftParam3 g T ι q) ∧
      Ω_rot ≠ 0 ∧
      0 < L_mer ∧
      p_minus ∈ unitSphere2 ∧
      p_plus ∈ unitSphere2 ∧
      p_plus ≠ p_minus ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2 ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ‖Φ_tilde θ q‖ = ‖q‖) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2) ∧
      (∀ q ∈ shellO_S2, Φ_tilde 0 q = q) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q)) ∧
      (∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ unitSphere2, Φ_tilde θ q ≠ q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Z_rad (Φ_tilde θ q) = fderiv ℝ (Φ_tilde θ) q (Z_rad q)) ∧
      (∀ q ∈ unitSphere2,
        Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι_HI q ∧
        @inner ℝ Vec3 _ q (Z_rad q) = 0) ∧
      (∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
        @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
        bilin3 (cylMetricMat3 g ι_HI (Φ_tilde θ q))
          (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
          bilin3 (cylMetricMat3 g ι_HI q) u w) ∧
      Z_rad p_minus = 0 ∧
      Z_rad p_plus = 0 ∧
      (∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus) ∧
      @inner ℝ Vec3 _ p_minus e₁ = 0 ∧
      @inner ℝ Vec3 _ p_minus e₂ = 0 ∧
      quadForm4 (g (ι_HI p_minus)) (fderiv ℝ ι_HI p_minus e₁) = 1 ∧
      quadForm4 (g (ι_HI p_minus)) (fderiv ℝ ι_HI p_minus e₂) = 1 ∧
      bilinForm4 (g (ι_HI p_minus)) (fderiv ℝ ι_HI p_minus e₁) (fderiv ℝ ι_HI p_minus e₂) = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) m ∧
      ContDiff ℝ (⊤ : ℕ∞) m' ∧
      ContDiff ℝ (⊤ : ℕ∞) J_perp ∧
      ContDiff ℝ (⊤ : ℕ∞) R_jac ∧
      m 0 = p_minus ∧
      m' 0 = e₁ ∧
      J_perp 0 = e₂ ∧
      m L_mer = p_plus ∧
      (∀ s : ℝ,
        m s ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧
        @inner ℝ Vec3 _ (m s) (J_perp s) = 0 ∧
        bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (m' s) = 1 ∧
        bilin3 (cylMetricMat3 g ι_HI (m s)) (J_perp s) (J_perp s) = 1 ∧
        bilin3 (cylMetricMat3 g ι_HI (m s)) (m' s) (J_perp s) = 0 ∧
        HasDerivAt m (m' s) s ∧
        ∀ k : Fin 3,
          HasDerivAt (fun τ => (m' τ) k)
            (-(∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 (cylMetricMat3 g ι_HI) (m s) k i j * m' s i * m' s j)) s) ∧
      (∀ s : ℝ, Z_rad (m s) = R_jac s • J_perp s) ∧
      (∀ θ s : ℝ,
        Z_rad (Φ_tilde θ (m s)) = R_jac s • (fderiv ℝ (Φ_tilde θ) (m s) (J_perp s))) ∧
      R_jac 0 = 0 ∧
      R_jac L_mer = 0 ∧
      HasDerivAt R_jac 1 0 ∧
      HasDerivAt R_jac (-1) L_mer ∧
      (∀ s ∈ Ioo 0 L_mer, 0 < R_jac s) ∧
      (∀ s : ℝ, m (-s) = Φ_tilde Real.pi (m s) ∧ R_jac (-s) = - R_jac s) ∧
      (∀ s : ℝ,
        m (L_mer + s) = Φ_tilde Real.pi (m (L_mer - s)) ∧
        R_jac (L_mer - s) = - R_jac (L_mer + s)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) E_minus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) E_plus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15} ∧
      E_minus (0, 0) = p_minus ∧
      E_plus (0, 0) = p_plus ∧
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 15 →
        E_minus p ∈ unitSphere2 ∧ E_plus p ∈ unitSphere2) ∧
      (∀ ρ θ : ℝ, ρ ^ 2 < 15 →
        E_minus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m ρ) ∧
        E_plus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m (L_mer - ρ))) ∧
      (∀ q ∈ unitSphere2,
        ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q) := by
  rcases exists_meridian_axisymmetric_decomposition hData with
    ⟨Φ_tilde, Z_rad, Ω_rot, p_minus, p_plus, e₁, e₂,
     m, m', J_perp, R_jac, L_mer, E_minus, E_plus,
     hΩ_ne, hL_pos, hp_minus, hp_plus, hp_ne_poles,
     hΦ_sm, hZ_sm, hΦ_norm, hΦ_maps, hΦ_S2, hΦ_zero, hΦ_add, hΦ_2pi, hΦ_add_2pi,
     hΦ_deriv, hZ_push, hZ_S2, hΦ_tan, hΦ_iso,
     hZ_minus, hZ_plus, hΦ_poles,
     hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂,
     hm_sm, hm'_sm, hJ_sm, hR_sm,
     hm_0, hm'_0, hJ_0, hm_L,
     hm_frame, hZ_along_m, hZ_along_rot,
     hR_0, hR_L, hR_d0, hR_dL, hR_pos_Ioo,
     hodd_minus, hodd_plus,
     hEm_sm, hEp_sm, hEm_00, hEp_00, hE_S2, hE_polar, hsurj_S2⟩
  have horbit_zero : ∀ q ∈ unitSphere2,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), sectionSurfaceGravity3 g T ι (Φ_tilde θ q)) = 0 :=
    (orbit_integral_sectionSurfaceGravity3_eq_zero hData hΩ_ne hp_minus hΦ_sm hZ_sm
      hΦ_maps hΦ_S2 hΦ_zero hΦ_add hΦ_2pi hΦ_add_2pi hΦ_deriv hZ_S2 hΦ_tan hΦ_iso
      hZ_minus (fun θ => (hΦ_poles θ).1) hm_sm hm_0
      (fun s => ⟨(hm_frame s).1, (hm_frame s).2.1, (hm_frame s).2.2.2.2.2.2.1⟩)
      hsurj_S2).2
  rcases exists_hi_calibrated_twist_diffeo hData hΩ_ne hΦ_sm hΦ_S2 hΦ_zero hΦ_add
    hΦ_2pi hΦ_add_2pi hΦ_deriv hΦ_tan hΦ_iso horbit_zero with
    ⟨F_cal, _, τ_inv, τ_HI, Ψ, Θ,
     _, _, _, hτHI_sm, hΨ_sm, _,
     hτHI_def, hnorms, _, _, hΨ_maps_S2, hΘ_maps_S2,
     hinv_sh, hΨ_S2_eq, _,
     hFcal_S2_deriv, hΘ_orbit_deriv, hτ_inv_Z, hfderiv_Ψ_tan⟩
  rcases exists_global_resliced_section_map hData hp_minus hτHI_sm hΨ_sm
    (fun x hx => (hnorms x hx).1) with
    ⟨U_HI, ι_HI, hOpen_UHI, hS2_UHI, hUHI_sh, hιHI_sm, hιHI_eq⟩
  rcases resliced_section_fderiv_and_gram_shift_generator hData hΩ_ne hZ_push hZ_S2
    hΦ_tan hΦ_iso hτHI_sm hΨ_sm hτHI_def hΨ_maps_S2 hΨ_S2_eq hτ_inv_Z hfderiv_Ψ_tan
    hOpen_UHI hS2_UHI hUHI_sh hιHI_eq with
    ⟨hmaps_H, hfd_golden, hmetric_inv, hgram_eq, hspace_HI, hshift_eq,
     hgen_HI, hgen_HI_grad, htrans_HI⟩
  have hzero_α_acc := resliced_section_zero_surface_gravity_and_accel hData hΩ_ne
    hΦ_S2 hΦ_zero hΦ_deriv hZ_S2 hΨ_maps_S2 hΘ_maps_S2
    (fun x hx => ⟨(hinv_sh x hx).1, (hinv_sh x hx).2.1⟩)
    hFcal_S2_deriv hΘ_orbit_deriv hιHI_sm
    (fun p hp => (hιHI_eq p (hS2_UHI hp)).2)
    hmaps_H hspace_HI htrans_HI hshift_eq hgen_HI hgen_HI_grad
  have hcyl_eq : ∀ x : Vec3, x ≠ 0 → cylMetricMat3 g ι_HI x = cylMetricMat3 g ι x := by
    intro x hx
    rw [cylMetricMat3_eq_smul_sectionGramMat3 hιHI_sm hx,
        cylMetricMat3_eq_smul_sectionGramMat3 hData.smooth_section hx,
        hgram_eq (radProjS2 x) (radProjS2_mem_unitSphere2 hx)]
  -- Remaining RotatingMeanDegenerateHorizonData4 fields for ι_HI
  have hιHI_S2_eq : ∀ p ∈ unitSphere2, ι_HI p = ΦT (τ_HI p) (ι (Ψ p)) :=
    fun p hp => (hιHI_eq p (hS2_UHI hp)).2
  have hslicing_HI : H = {x : Vec4 | ∃ s : ℝ, ∃ p ∈ unitSphere2, ΦT s (ι_HI p) = x} := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ {z : Vec4 | ∃ s₀ : ℝ, ∃ q ∈ unitSphere2, ΦT s₀ (ι q) = z} :=
        hData.horizon_slicing ▸ hx
      rcases hx' with ⟨s₀, q, hq_S2, rfl⟩
      let p : Vec3 := Θ q
      have hp_S2 : p ∈ unitSphere2 := hΘ_maps_S2 hq_S2
      have hΨp : Ψ p = q := (hinv_sh q (unitSphere2_subset_shellO_S2 hq_S2)).2.1
      refine ⟨s₀ - τ_HI p, p, hp_S2, ?_⟩
      rw [hιHI_S2_eq p hp_S2, hΨp,
          ← hData.flow_add (s₀ - τ_HI p) (τ_HI p) (ι q) (hData.section_mapsTo_domain hq_S2),
          sub_add_cancel]
    · rintro ⟨s, p, hp_S2, rfl⟩
      have hp_H : ι_HI p ∈ H := hmaps_H hp_S2
      rw [hData.horizon_def] at hp_H ⊢
      exact ⟨hData.flow_mapsTo s hp_H.1,
             by rw [hData.fH_stationary s _ hp_H.1, hp_H.2]⟩
  have hbij_HI : ∀ s₁ s₂ : ℝ, ∀ p₁ ∈ unitSphere2, ∀ p₂ ∈ unitSphere2,
      ΦT s₁ (ι_HI p₁) = ΦT s₂ (ι_HI p₂) → s₁ = s₂ ∧ p₁ = p₂ := by
    intro s₁ s₂ p₁ hp₁ p₂ hp₂ hEq
    have hq₁ : Ψ p₁ ∈ unitSphere2 := hΨ_maps_S2 hp₁
    have hq₂ : Ψ p₂ ∈ unitSphere2 := hΨ_maps_S2 hp₂
    rw [hιHI_S2_eq p₁ hp₁, hιHI_S2_eq p₂ hp₂,
        ← hData.flow_add s₁ (τ_HI p₁) _ (hData.section_mapsTo_domain hq₁),
        ← hData.flow_add s₂ (τ_HI p₂) _ (hData.section_mapsTo_domain hq₂)] at hEq
    rcases hData.slicing_bijective (s₁ + τ_HI p₁) (s₂ + τ_HI p₂) (Ψ p₁) hq₁ (Ψ p₂) hq₂ hEq with
      ⟨hs_eq, hΨ_eq⟩
    have hp_eq : p₁ = p₂ := by
      have h1 := congr_arg Θ hΨ_eq
      rwa [(hinv_sh p₁ (unitSphere2_subset_shellO_S2 hp₁)).1,
           (hinv_sh p₂ (unitSphere2_subset_shellO_S2 hp₂)).1] at h1
    subst hp_eq
    exact ⟨by linarith, rfl⟩
  have hinj_HI : InjOn ι_HI unitSphere2 := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 : ΦT 0 (ι_HI p₁) = ΦT 0 (ι_HI p₂) := by rw [hEq]
    exact (hbij_HI 0 0 p₁ hp₁ p₂ hp₂ h0).2
  -- Null second fundamental form of ℓ_H vanishes on T(ι_HI '' S²), giving non_expanding
  have hnonexp_HI : ∀ p ∈ unitSphere2, ∀ E₁ E₂ : Vec4,
      E₁ ∈ (fderiv ℝ ι_HI p) '' {u : Vec3 | @inner ℝ Vec3 _ p u = 0} →
      E₂ ∈ (fderiv ℝ ι_HI p) '' {u : Vec3 | @inner ℝ Vec3 _ p u = 0} →
      quadForm4 (g (ι_HI p)) E₁ = 1 →
      quadForm4 (g (ι_HI p)) E₂ = 1 →
      bilinForm4 (g (ι_HI p)) E₁ E₂ = 0 →
      bilinForm4 (g (ι_HI p)) (covDerivAlongVec4 g E₁ (lorentzGrad4 g f_H) (ι_HI p)) E₁ +
        bilinForm4 (g (ι_HI p)) (covDerivAlongVec4 g E₂ (lorentzGrad4 g f_H) (ι_HI p)) E₂ = 0 := by
    have hB_zero : ∀ p ∈ unitSphere2, ∀ u : Vec3, @inner ℝ Vec3 _ p u = 0 →
        bilinForm4 (g (ι_HI p))
          (covDerivAlongVec4 g (fderiv ℝ ι_HI p u) (lorentzGrad4 g f_H) (ι_HI p))
          (fderiv ℝ ι_HI p u) = 0 := by
      intro p hp u hpu
      let q : Vec3 := Ψ p
      have hq_S2 : q ∈ unitSphere2 := hΨ_maps_S2 hp
      have hιq_H : ι q ∈ H := hData.section_mapsTo hq_S2
      have hιq_Ω : ι q ∈ Ω := hData.section_mapsTo_domain hq_S2
      have hLor_q := hData.vacuum.lorentzian (ι q) hιq_Ω
      have hOpen_Ω := hData.vacuum.isOpen_domain
      have hSymm_Ω : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hData.vacuum.lorentzian z hz).isSymm
      have hdet_Ω : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hData.vacuum.lorentzian z hz).det_neg.ne
      rw [hfd_golden p hp u hpu, hιHI_S2_eq p hp,
          stationary_flow_preserves_hessian_lorentzGrad_fH hData (τ_HI p) hιq_Ω]
      let ℓ_H := lorentzGrad4 g f_H
      let w_u : Vec3 := fderiv ℝ (Φ_tilde (-τ_inv p)) p u
      have hwu_tan : @inner ℝ Vec3 _ q w_u = 0 := by
        dsimp [q, w_u]; rw [hΨ_S2_eq p hp]; exact hΦ_tan (-τ_inv p) hp hpu
      rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).1 with
        ⟨cq, _, hnq_eq⟩
      let a_u : ℝ := fderiv ℝ τ_HI p u * cq
      have hvec_eq : (fderiv ℝ τ_HI p u) • sectionGeneratorVec4 g T ι q + fderiv ℝ ι q w_u =
          a_u • ℓ_H (ι q) + fderiv ℝ ι q w_u := by
        rw [hnq_eq, smul_smul]
      rw [hvec_eq]
      -- Linearity of covDerivAlongVec4 g V ℓ_H (ι q) in V
      have hcov_lin : ∀ (c₁ : ℝ) (V₁ V₂ : Vec4),
          covDerivAlongVec4 g (c₁ • V₁ + V₂) ℓ_H (ι q) =
            c₁ • covDerivAlongVec4 g V₁ ℓ_H (ι q) + covDerivAlongVec4 g V₂ ℓ_H (ι q) := by
        intro c₁ V₁ V₂
        unfold covDerivAlongVec4 covDerivVec10_4 Coordinate.covariant
        ext σ
        simp only [WithLp.equiv_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => by ring
      have hℓ_ker : ∑ μ : Fin 4, pderiv4 μ f_H (ι q) * (ℓ_H (ι q)) μ = 0 := by
        rw [← bilinForm4_lorentzGrad4_left_gnj hLor_q.isSymm hLor_q.det_neg.ne]
        have hnull := (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).2
        unfold quadForm4 at hnull
        rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).1 with
          ⟨c', hc'_ne, hn'⟩
        rw [hn', bilinForm4_smul_left, bilinForm4_smul_right] at hnull
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left hc'_ne)).resolve_left hc'_ne)
      have hwu_ker : ∑ μ : Fin 4, pderiv4 μ f_H (ι q) * (fderiv ℝ ι q w_u) μ = 0 := by
        rw [← bilinForm4_lorentzGrad4_left_gnj hLor_q.isSymm hLor_q.det_neg.ne]
        have horth := (sectionGeneratorVec4_orthog_and_ne_zero hq_S2 hLor_q.isSymm
          (hData.section_spacelike q hq_S2) (hData.slicing_transverse q hq_S2)).2.1 w_u hwu_tan
        rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq_S2).1 with
          ⟨c', hc'_ne, hn'⟩
        rw [hn', bilinForm4_smul_left] at horth
        exact (mul_eq_zero.mp horth).resolve_left hc'_ne
      have h_orth_ℓ := (horizon_lorentzGrad_geodesic_and_orthog_hessian hData hιq_H).1
      rw [hcov_lin, bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
          bilinForm4_smul_left, bilinForm4_smul_right, h_orth_ℓ (ℓ_H (ι q)) hℓ_ker,
          bilinForm4_smul_left,
          bilinForm4_covDerivAlongVec4_lorentzGrad4_symm hOpen_Ω hData.vacuum.smooth
            hData.smooth_fH hSymm_Ω hdet_Ω hιq_Ω (ℓ_H (ι q)) (fderiv ℝ ι q w_u),
          h_orth_ℓ (fderiv ℝ ι q w_u) hwu_ker,
          bilinForm4_smul_right, h_orth_ℓ (fderiv ℝ ι q w_u) hwu_ker,
          horizon_second_fundamental_form_zero hData hq_S2 hwu_tan hwu_tan]
      simp
    rintro p hp E₁ E₂ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ _ _ _
    rw [hB_zero p hp u₁ hu₁, hB_zero p hp u₂ hu₂, add_zero]
  have hzmsg_HI : totalSurfaceGravityIntegral4 g T ι_HI = 0 := by
    unfold totalSurfaceGravityIntegral4
    have h1 : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          sectionSurfaceGravity3 g T ι_HI (sphereChart2 y φ) *
            sectionAreaDensity3 g ι_HI (sphereChart2 y φ)) = 0 := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have h2 : ∀ φ : ℝ,
          sectionSurfaceGravity3 g T ι_HI (sphereChart2 y φ) *
            sectionAreaDensity3 g ι_HI (sphereChart2 y φ) = 0 := by
        intro φ
        rw [(hzero_α_acc _ (sphereChart2_mem_unitSphere2 hy φ)).1, zero_mul]
      simp_rw [h2, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  have hData_HI : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι_HI :=
    { vacuum := hData.vacuum
      smooth_T := hData.smooth_T
      killing_T := hData.killing_T
      smooth_flow_T := hData.smooth_flow_T
      flow_mapsTo := hData.flow_mapsTo
      flow_zero := hData.flow_zero
      flow_add := hData.flow_add
      flow_generator := hData.flow_generator
      smooth_fH := hData.smooth_fH
      horizon_def := hData.horizon_def
      fH_stationary := hData.fH_stationary
      fH_regular := hData.fH_regular
      fH_null := hData.fH_null
      smooth_section := hιHI_sm
      section_mapsTo := hmaps_H
      section_inj := hinj_HI
      section_spacelike := hspace_HI
      horizon_slicing := hslicing_HI
      slicing_bijective := hbij_HI
      slicing_transverse := htrans_HI
      non_expanding := hnonexp_HI
      rotating := hData.rotating
      zero_mean_surface_gravity := hzmsg_HI }
  -- Minimal period 2π of Φ_tilde on unitSphere2 via polar normal chart E_minus at (0, 0)
  have hΦ_min_S2 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ unitSphere2, Φ_tilde θ q ≠ q := by
    intro θ₀ hθ₀
    by_contra hno
    have hfix_all : ∀ q ∈ unitSphere2, Φ_tilde θ₀ q = q := fun q hq =>
      by_contra fun hne => hno ⟨q, hq, hne⟩
    let D_15 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15}
    have hOpen_D15 : IsOpen D_15 :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have h00_D15 : ((0 : ℝ), (0 : ℝ)) ∈ D_15 := by change (0 : ℝ) ^ 2 + 0 ^ 2 < 15; norm_num
    have hEm_d : DifferentiableAt ℝ E_minus (0, 0) :=
      (hEm_sm.contDiffAt (hOpen_D15.mem_nhds (x := ((0 : ℝ), (0 : ℝ))) h00_D15)).differentiableAt
        (by simp)
    let L_E := fderiv ℝ E_minus (0, 0)
    let v₁ : Vec3 := L_E (1, 0)
    let v₂ : Vec3 := L_E (0, 1)
    have hrad_deriv : ∀ θ : ℝ,
        HasDerivAt (fun ρ : ℝ => E_minus (ρ * Real.cos θ, ρ * Real.sin θ))
          (Real.cos θ • v₁ + Real.sin θ • v₂) 0 := by
      intro θ
      have hray : HasDerivAt (fun ρ : ℝ => (ρ * Real.cos θ, ρ * Real.sin θ))
          (Real.cos θ, Real.sin θ) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos θ)).congr_deriv (by ring)).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin θ)).congr_deriv (by ring))
      have hf : HasFDerivAt E_minus L_E ((0 : ℝ) * Real.cos θ, (0 : ℝ) * Real.sin θ) := by
        simp only [zero_mul]; exact hEm_d.hasFDerivAt
      have hc := HasFDerivAt.comp_hasDerivAt
        (f := fun ρ : ℝ => (ρ * Real.cos θ, ρ * Real.sin θ)) 0 hf hray
      have hlin : L_E (Real.cos θ, Real.sin θ) = Real.cos θ • v₁ + Real.sin θ • v₂ := by
        have hsp : ((Real.cos θ, Real.sin θ) : ℝ × ℝ) =
            Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hsp, map_add, map_smul, map_smul]
      rwa [hlin] at hc
    -- At θ = 0, γ_0(ρ) = m ρ near 0, so v₁ = m' 0 = e₁
    have hd0 : HasDerivAt (fun ρ : ℝ => E_minus (ρ * Real.cos 0, ρ * Real.sin 0)) v₁ 0 :=
      (hrad_deriv 0).congr_deriv (by simp)
    have hv₁_eq : v₁ = e₁ := by
      have hev0 : m =ᶠ[𝓝 0] fun ρ : ℝ => E_minus (ρ * Real.cos 0, ρ * Real.sin 0) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
          with ρ hρ
        have hρ15 : ρ ^ 2 < 15 := by nlinarith only [hρ.1, hρ.2]
        rw [(hE_polar ρ 0 hρ15).1, hΦ_zero (m ρ) (unitSphere2_subset_shellO_S2 (hm_frame ρ).1)]
      have hdm : HasDerivAt m e₁ 0 := hm'_0 ▸ (hm_frame 0).2.2.2.2.2.2.1
      exact (hd0.congr_of_eventuallyEq hev0).unique hdm
    -- θ₀ fixes m ρ, so cos θ₀ • v₁ + sin θ₀ • v₂ = v₁
    have hrot1 : Real.cos θ₀ • v₁ + Real.sin θ₀ • v₂ = v₁ := by
      have hd1 := hrad_deriv θ₀
      have hev1 : (fun ρ : ℝ => E_minus (ρ * Real.cos 0, ρ * Real.sin 0)) =ᶠ[𝓝 0]
          fun ρ : ℝ => E_minus (ρ * Real.cos θ₀, ρ * Real.sin θ₀) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
          with ρ hρ
        have hρ15 : ρ ^ 2 < 15 := by nlinarith only [hρ.1, hρ.2]
        rw [(hE_polar ρ θ₀ hρ15).1, (hE_polar ρ 0 hρ15).1,
            hfix_all (m ρ) (hm_frame ρ).1,
            hΦ_zero (m ρ) (unitSphere2_subset_shellO_S2 (hm_frame ρ).1)]
      exact (hd1.congr_of_eventuallyEq hev1).unique hd0
    -- θ₀ fixes Φ_tilde (π/2) (m ρ), so -sin θ₀ • v₁ + cos θ₀ • v₂ = v₂
    have hrot2 : (-Real.sin θ₀) • v₁ + Real.cos θ₀ • v₂ = v₂ := by
      have hd1 : HasDerivAt
          (fun ρ : ℝ =>
            E_minus (ρ * Real.cos (θ₀ + Real.pi / 2), ρ * Real.sin (θ₀ + Real.pi / 2)))
          ((-Real.sin θ₀) • v₁ + Real.cos θ₀ • v₂) 0 :=
        (hrad_deriv (θ₀ + Real.pi / 2)).congr_deriv
          (by rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two])
      have hd2 : HasDerivAt
          (fun ρ : ℝ => E_minus (ρ * Real.cos (Real.pi / 2), ρ * Real.sin (Real.pi / 2))) v₂ 0 :=
        (hrad_deriv (Real.pi / 2)).congr_deriv (by simp)
      have hev2 :
          (fun ρ : ℝ => E_minus (ρ * Real.cos (Real.pi / 2), ρ * Real.sin (Real.pi / 2))) =ᶠ[𝓝 0]
          fun ρ : ℝ =>
            E_minus (ρ * Real.cos (θ₀ + Real.pi / 2), ρ * Real.sin (θ₀ + Real.pi / 2)) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
          with ρ hρ
        have hρ15 : ρ ^ 2 < 15 := by nlinarith only [hρ.1, hρ.2]
        rw [(hE_polar ρ (θ₀ + Real.pi / 2) hρ15).1,
            (hE_polar ρ (Real.pi / 2) hρ15).1,
            hΦ_add θ₀ (Real.pi / 2) (m ρ) (unitSphere2_subset_shellO_S2 (hm_frame ρ).1),
            hfix_all _ (hΦ_S2 (Real.pi / 2) (hm_frame ρ).1)]
      exact (hd1.congr_of_eventuallyEq hev2).unique hd2
    have hhalf_Ioo : θ₀ / 2 ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
    have hsin_half_pos : 0 < Real.sin (θ₀ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hhalf_Ioo.1 hhalf_Ioo.2
    have hcos_lt_one : Real.cos θ₀ < 1 := by
      have h1 := Real.cos_two_mul (θ₀ / 2)
      have htwo : 2 * (θ₀ / 2) = θ₀ := by ring
      rw [htwo] at h1
      have hcs := Real.cos_sq_add_sin_sq (θ₀ / 2)
      nlinarith only [h1, hcs, hsin_half_pos]
    have hdet_rot_pos : 0 < (Real.cos θ₀ - 1) ^ 2 + (Real.sin θ₀) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ₀
      nlinarith only [hcos_lt_one, hcs]
    have he₁_zero : e₁ = 0 := by
      rw [← hv₁_eq]
      ext i
      have hc1 := congr_arg (fun w : Vec3 => w i) hrot1
      have hc2 := congr_arg (fun w : Vec3 => w i) hrot2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc1 hc2
      have hmul0 : ((Real.cos θ₀ - 1) ^ 2 + (Real.sin θ₀) ^ 2) * v₁ i = 0 := by
        linear_combination (Real.cos θ₀ - 1) * hc1 - Real.sin θ₀ * hc2
      exact (mul_eq_zero.mp hmul0).resolve_left hdet_rot_pos.ne'
    rw [he₁_zero, map_zero] at he₁_sq
    unfold quadForm4 bilinForm4 at he₁_sq
    simp at he₁_sq
  -- Transfer christoffel3 and bilinear frame identities from ι to ι_HI via hcyl_eq
  have hsh_nz : ∀ q ∈ shellO_S2, q ≠ 0 := by
    intro q hq h0
    have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1
    rw [h0, norm_zero] at h1; norm_num at h1
  have hchrist_eq : ∀ q ∈ unitSphere2, ∀ k i j : Fin 3,
      christoffel3 (cylMetricMat3 g ι_HI) q k i j =
        christoffel3 (cylMetricMat3 g ι) q k i j := by
    intro q hq k i j
    have hq_ne : q ≠ 0 := hsh_nz q (unitSphere2_subset_shellO_S2 hq)
    have hev_q : cylMetricMat3 g ι_HI =ᶠ[𝓝 q] cylMetricMat3 g ι := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hq_ne] with z hz using hcyl_eq z hz
    have hpderiv_entry : ∀ (a b c : Fin 3),
        pderiv3 a (fun z => cylMetricMat3 g ι_HI z b c) q =
          pderiv3 a (fun z => cylMetricMat3 g ι z b c) q := by
      intro a b c
      unfold pderiv3
      have hev_bc : (fun z => cylMetricMat3 g ι_HI z b c) =ᶠ[𝓝 q]
          fun z => cylMetricMat3 g ι z b c :=
        hev_q.fun_comp (fun M => M b c)
      rw [hev_bc.fderiv_eq]
    unfold christoffel3 Coordinate.christoffel
    rw [hcyl_eq q hq_ne]
    simp_rw [hpderiv_entry]
  refine ⟨ι_HI, Φ_tilde, Z_rad, Ω_rot, p_minus, p_plus, e₁, e₂,
    m, m', J_perp, R_jac, L_mer, E_minus, E_plus,
    hData_HI, hzero_α_acc, hgram_eq, hcyl_eq, hshift_eq,
    hΩ_ne, hL_pos, hp_minus, hp_plus, hp_ne_poles,
    hΦ_sm, hZ_sm, hΦ_norm, hΦ_maps, hΦ_S2, hΦ_zero, hΦ_add, hΦ_2pi, hΦ_add_2pi,
    hΦ_min_S2, hΦ_deriv, hZ_push,
    fun q hq => ⟨by rw [hshift_eq q hq]; exact (hZ_S2 q hq).1, (hZ_S2 q hq).2⟩,
    hΦ_tan,
    fun θ q hq u w => by
      rw [hcyl_eq _ (hsh_nz _ (hΦ_maps θ hq)), hcyl_eq q (hsh_nz q hq)]
      exact hΦ_iso θ q hq u w,
    hZ_minus, hZ_plus, hΦ_poles,
    hpe₁, hpe₂,
    by unfold quadForm4 at he₁_sq ⊢; rwa [hmetric_inv p_minus hp_minus e₁ e₁ hpe₁ hpe₁],
    by unfold quadForm4 at he₂_sq ⊢; rwa [hmetric_inv p_minus hp_minus e₂ e₂ hpe₂ hpe₂],
    by rwa [hmetric_inv p_minus hp_minus e₁ e₂ hpe₁ hpe₂],
    hm_sm, hm'_sm, hJ_sm, hR_sm,
    hm_0, hm'_0, hJ_0, hm_L,
    fun s => ?_,
    hZ_along_m, hZ_along_rot,
    hR_0, hR_L, hR_d0, hR_dL, hR_pos_Ioo,
    hodd_minus, hodd_plus,
    hEm_sm, hEp_sm, hEm_00, hEp_00, hE_S2, hE_polar, hsurj_S2⟩
  have hms_S2 : m s ∈ unitSphere2 := (hm_frame s).1
  have hms_ne : m s ≠ 0 := hsh_nz (m s) (unitSphere2_subset_shellO_S2 hms_S2)
  refine ⟨hms_S2, (hm_frame s).2.1, (hm_frame s).2.2.1, ?_, ?_, ?_,
    (hm_frame s).2.2.2.2.2.2.1, fun k => ?_⟩
  · rw [hcyl_eq (m s) hms_ne]; exact (hm_frame s).2.2.2.1
  · -- Note: in exists_meridian_axisymmetric_decomposition, check whether J_perp norm uses cylMetricMat3 at (m s)!
    rw [hcyl_eq (m s) hms_ne]; exact (hm_frame s).2.2.2.2.1
  · rw [hcyl_eq (m s) hms_ne]; exact (hm_frame s).2.2.2.2.2.1
  · have hode_k := (hm_frame s).2.2.2.2.2.2.2 k
    have hsum_eq : (∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 (cylMetricMat3 g ι_HI) (m s) k i j * m' s i * m' s j) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 (cylMetricMat3 g ι) (m s) k i j * m' s i * m' s j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hchrist_eq (m s) hms_S2 k i j]
    rwa [hsum_eq]

end TruthMines.Results.RotatingDegenerateHawkingRigidity
