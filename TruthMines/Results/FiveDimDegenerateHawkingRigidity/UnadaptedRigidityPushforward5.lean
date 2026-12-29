/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ExitPackaging5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-!
# Diffeomorphism Pushforward from Adapted Reslicing to Original Unadapted 5D Hawking Rigidity

Proves `unadapted_hawking_rigidity_of_adapted_killing_K5`: whenever an unadapted smooth (`C^∞`)
5D stationary pure-vacuum mean-degenerate rotating horizon collar
`D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂` with irrational rotation slope
`Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)` admits an adapted Gaussian-null reslicing
`hRes : IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ` and a subcollar radius
`0 < r₂ ≤ r₁` on which `horizonNullGen5` is Killing for `g̃ = pullbackSym2_5 Φ g`, pushing
`(horizonNullGen5, torusGen1_5, torusGen2_5, rotT2_5 · 0, rotT2_5 0 ·)` forward along `(Φ, Ψ)`
onto the open `T`-invariant collar `V = {y ∈ U | |S.r_fn (proj4 (Ψ y))| < r₂} ⊆ S.collarDomain5`
yields the complete existential conclusion of
`Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity` on `(S.collarDomain5, g)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Real Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Jacobian Chain Rule, Inverse Diffeomorphism Identities, and Vector Pushforward -/

/-- Diffeomorphism pushforward `(Φ_* X)(y) = dΦ(Ψ y)(X(Ψ y))` on `ℝ⁵`. -/
def pushVecField5 (Φ Ψ : Vec5 → Vec5) (X : VecField5) : VecField5 :=
  fun y =>
    (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun σ =>
      ∑ α : Fin 5, jacobianMat5 Φ (Ψ y) σ α * X (Ψ y) α

lemma jacobianMat5_congr_nhds {F₁ F₂ : Vec5 → Vec5} {x : Vec5}
    (hev : F₁ =ᶠ[𝓝 x] F₂) :
    jacobianMat5 F₁ x = jacobianMat5 F₂ x := by
  ext σ α
  have hσ : (fun z => proj5CLM σ (F₁ z)) =ᶠ[𝓝 x] fun z => proj5CLM σ (F₂ z) :=
    hev.mono fun _ hz => congr_arg (proj5CLM σ) hz
  exact Coordinate.partialAlong_congr_nhds basisVec5 hσ α

lemma jacobianMat5_id (x : Vec5) :
    jacobianMat5 (fun z : Vec5 => z) x = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext σ α
  change Coordinate.partialAlong basisVec5 α (proj5CLM σ) x = _
  unfold Coordinate.partialAlong
  rw [(proj5CLM σ).fderiv]
  simp [proj5CLM, basisVec5, EuclideanSpace.single, Matrix.one_apply]

private lemma jacobianMat5_comp_of_open {Ω₁ Ω₂ : Set Vec5} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {F G : Vec5 → Vec5} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω₁) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G Ω₂)
    (hm : MapsTo F Ω₁ Ω₂) {x : Vec5} (hx : x ∈ Ω₁) :
    jacobianMat5 (fun z => G (F z)) x = jacobianMat5 G (F x) * jacobianMat5 F x := by
  ext σ α
  rw [Matrix.mul_apply]
  have hGσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => proj5CLM σ (G w)) Ω₂ :=
    (proj5CLM σ).contDiff.comp_contDiffOn hG
  have hch := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
    hΩ₁ hΩ₂ hF hm hGσ hx α
  change Coordinate.partialAlong basisVec5 α (fun z => (proj5CLM σ (G (F z)))) x = _
  rw [hch]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

lemma jacobianMat5_left_right_inv {Ω₁ Ω₂ : Set Vec5} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    {Φ Ψ : Vec5 → Vec5}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω₁) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω₂)
    (hmΦ : MapsTo Φ Ω₁ Ω₂) (hmΨ : MapsTo Ψ Ω₂ Ω₁)
    (hleft : ∀ x ∈ Ω₁, Ψ (Φ x) = x) (hright : ∀ y ∈ Ω₂, Φ (Ψ y) = y) :
    (∀ x ∈ Ω₁, jacobianMat5 Ψ (Φ x) * jacobianMat5 Φ x = 1) ∧
    (∀ y ∈ Ω₂, jacobianMat5 Φ (Ψ y) * jacobianMat5 Ψ y = 1) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hev : (fun z => Ψ (Φ z)) =ᶠ[𝓝 x] fun z => z := by
      filter_upwards [hΩ₁.mem_nhds hx] with z hz using hleft z hz
    rw [← jacobianMat5_comp_of_open hΩ₁ hΩ₂ hΦ hΨ hmΦ hx, jacobianMat5_congr_nhds hev, jacobianMat5_id]
  · have hev : (fun w => Φ (Ψ w)) =ᶠ[𝓝 y] fun w => w := by
      filter_upwards [hΩ₂.mem_nhds hy] with w hw using hright w hw
    rw [← jacobianMat5_comp_of_open hΩ₂ hΩ₁ hΨ hΦ hmΨ hy, jacobianMat5_congr_nhds hev, jacobianMat5_id]

lemma contDiffOn_pushVecField5 {Ω₁ Ω₂ : Set Vec5} (hΩ₁ : IsOpen Ω₁)
    {Φ Ψ : Vec5 → Vec5} {X : VecField5}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω₁) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ Ω₂)
    (hmΨ : MapsTo Ψ Ω₂ Ω₁) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X Ω₁) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pushVecField5 Φ Ψ X) Ω₂ := by
  let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hpi : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec5 => fun σ : Fin 5 => pushVecField5 Φ Ψ X y σ) Ω₂ := by
    rw [contDiffOn_pi]
    intro σ
    dsimp [pushVecField5]
    exact ContDiffOn.sum (s := (Finset.univ : Finset (Fin 5))) fun α _ =>
      ((Coordinate.smooth_jacobian_entry basisVec5 proj5CLM hΩ₁ hΦ σ α).comp hΨ hmΨ).mul
        (((proj5CLM α).contDiff.comp_contDiffOn hX).comp hΨ hmΨ)
  exact e5.symm.contDiff.comp_contDiffOn hpi

/-! ### 2. Smooth Flow Generators, Flow-Isometry Killing Criterion, Commuting-Flow Lie Brackets, and Geodesic Identity -/

lemma hasDerivAt_jacobianMat5_flow_zero {V : Set Vec5} (hOpenV : IsOpen V)
    {ΦZ : ℝ → Vec5 → Vec5} {Z : VecField5}
    (hΦZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ V))
    (hgen : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ θ y σ) (Z y σ) 0)
    {y : Vec5} (hy : y ∈ V) (σ α : Fin 5) :
    HasDerivAt (fun θ => jacobianMat5 (ΦZ θ) y σ α) (pderiv5 α (fun z => Z z σ) y) 0 := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hOpenV
  let P : ℝ × Vec5 → ℝ := fun p => proj5CLM σ (ΦZ p.1 p.2)
  have hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.univ ×ˢ V) :=
    (proj5CLM σ).contDiff.comp_contDiffOn hΦZ
  obtain ⟨hP1_sm, hP1_comm⟩ := contDiffOn_and_partial_none_iterPderiv5 hOpenV hP_sm [α]
  have hd_at : DifferentiableAt ℝ
      (fun p : ℝ × Vec5 => iterPderiv5 [α] (fun z => P (p.1, z)) p.2) (0, y) :=
    (hP1_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)).differentiableAt (by simp)
  have hd1 := hasDerivAt_partialAlong_paramBasis5_none hd_at
  have hcomm := hP1_comm 0 y hy
  have hev_Z : (fun z => Coordinate.partialAlong paramBasis5 none P (0, z)) =ᶠ[𝓝 y]
      fun z => Z z σ := by
    filter_upwards [hOpenV.mem_nhds hy] with z hz
    have hdP : DifferentiableAt ℝ P (0, z) :=
      (hP_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
    exact (hasDerivAt_partialAlong_paramBasis5_none hdP).unique (hgen z hz σ)
  have hval : Coordinate.partialAlong paramBasis5 none
      (fun p : ℝ × Vec5 => iterPderiv5 [α] (fun z => P (p.1, z)) p.2) (0, y) =
      pderiv5 α (fun z => Z z σ) y := by
    rw [hcomm]
    exact Coordinate.partialAlong_congr_nhds basisVec5 hev_Z α
  rw [hval] at hd1
  exact hd1

lemma isKillingField5_of_smooth_flow_isometry {V : Set Vec5} (hOpenV : IsOpen V)
    {g : Sym2Field5} (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) V)
    {ΦZ : ℝ → Vec5 → Vec5} {Z : VecField5}
    (hΦZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ V))
    (hzero : ∀ y ∈ V, ΦZ 0 y = y)
    (hgen : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ θ y σ) (Z y σ) 0)
    (hiso : ∀ θ : ℝ, ∀ y ∈ V, pullbackSym2_5 (ΦZ θ) g y = g y) :
    IsKillingField5 Z g V := by
  intro y hy μ ν
  have hJ0 : jacobianMat5 (ΦZ 0) y = 1 := by
    have hev : ΦZ 0 =ᶠ[𝓝 y] fun z => z := by
      filter_upwards [hOpenV.mem_nhds hy] with z hz using hzero z hz
    rw [jacobianMat5_congr_nhds hev, jacobianMat5_id]
  have hΦ0 : ΦZ 0 y = y := hzero y hy
  have hγ_d : HasDerivAt (fun θ : ℝ => ΦZ θ y) (Z y) 0 :=
    hasDerivAt_vec5_of_coords fun σ => hgen y hy σ
  have hg_d : ∀ α β : Fin 5,
      HasDerivAt (fun θ : ℝ => g (ΦZ θ y) α β)
        (∑ σ : Fin 5, Z y σ * pderiv5 σ (fun z => g z α β) y) 0 := by
    intro α β
    have hdf : DifferentiableAt ℝ (fun z => g z α β) (ΦZ 0 y) := by
      rw [hΦ0]; exact ((hg α β).contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec5 (γ := fun θ : ℝ => ΦZ θ y) hdf hγ_d
    rwa [hΦ0] at hc
  have hJ_d : ∀ α β : Fin 5,
      HasDerivAt (fun θ : ℝ => jacobianMat5 (ΦZ θ) y α β)
        (pderiv5 β (fun z => Z z α) y) 0 :=
    fun α β => hasDerivAt_jacobianMat5_flow_zero hOpenV hΦZ hgen hy α β
  have hpb_entry : ∀ θ : ℝ,
      pullbackSym2_5 (ΦZ θ) g y μ ν =
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (ΦZ θ y) α β * jacobianMat5 (ΦZ θ) y α μ * jacobianMat5 (ΦZ θ) y β ν :=
    fun θ => Coordinate.pullback_entry (g (ΦZ θ y)) (jacobianMat5 (ΦZ θ) y) μ ν
  have hd_lhs : HasDerivAt (fun θ : ℝ => pullbackSym2_5 (ΦZ θ) g y μ ν) 0 0 := by
    have hfn : (fun θ : ℝ => pullbackSym2_5 (ΦZ θ) g y μ ν) = fun _ => g y μ ν := by
      ext θ; exact congr_fun (congr_fun (hiso θ y hy) μ) ν
    rw [hfn]; exact hasDerivAt_const 0 (g y μ ν)
  have hd_rhs : HasDerivAt
      (fun θ : ℝ =>
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (ΦZ θ y) α β * jacobianMat5 (ΦZ θ) y α μ * jacobianMat5 (ΦZ θ) y β ν)
      (lieDerivMetric5 Z g y μ ν) 0 := by
    have hd_sum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun α _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun β _ =>
        ((hg_d α β).mul (hJ_d α μ)).mul (hJ_d β ν)
    refine hd_sum.congr_deriv ?_
    have hJ0_entry : ∀ α β : Fin 5,
        jacobianMat5 (ΦZ 0) y α β = if α = β then 1 else 0 := by
      intro α β; rw [hJ0]; rfl
    simp_rw [Pi.mul_apply, hΦ0, hJ0_entry]
    let Dg : Fin 5 → Fin 5 → ℝ := fun α β =>
      ∑ σ : Fin 5, Z y σ * pderiv5 σ (fun z => g z α β) y
    let DJ : Fin 5 → Fin 5 → ℝ := fun α β =>
      pderiv5 β (fun z => Z z α) y
    change (∑ α : Fin 5, ∑ β : Fin 5,
        ((Dg α β * (if α = μ then 1 else 0) + g y α β * DJ α μ) * (if β = ν then 1 else 0) +
          g y α β * (if α = μ then 1 else 0) * DJ β ν)) =
      Dg μ ν + (∑ σ : Fin 5, g y σ ν * DJ σ μ) + (∑ σ : Fin 5, g y μ σ * DJ σ ν)
    have hinner : ∀ α : Fin 5,
        (∑ β : Fin 5,
          ((Dg α β * (if α = μ then 1 else 0) + g y α β * DJ α μ) * (if β = ν then 1 else 0) +
            g y α β * (if α = μ then 1 else 0) * DJ β ν)) =
          Dg α ν * (if α = μ then 1 else 0) + g y α ν * DJ α μ +
            (if α = μ then 1 else 0) * ∑ β : Fin 5, g y α β * DJ β ν := by
      intro α
      rw [Finset.sum_add_distrib]
      have h1 : (∑ β : Fin 5,
          (Dg α β * (if α = μ then 1 else 0) + g y α β * DJ α μ) * (if β = ν then 1 else 0)) =
          Dg α ν * (if α = μ then 1 else 0) + g y α ν * DJ α μ := by simp
      have h2 : (∑ β : Fin 5, g y α β * (if α = μ then 1 else 0) * DJ β ν) =
          (if α = μ then 1 else 0) * ∑ β : Fin 5, g y α β * DJ β ν := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have ha1 : (∑ α : Fin 5, Dg α ν * (if α = μ then 1 else 0)) = Dg μ ν := by simp
    have ha3 : (∑ α : Fin 5, (if α = μ then 1 else 0) * ∑ β : Fin 5, g y α β * DJ β ν) =
        ∑ β : Fin 5, g y μ β * DJ β ν := by simp
    rw [ha1, ha3]
  rw [funext hpb_entry] at hd_lhs
  exact hd_rhs.unique hd_lhs

lemma lieBracket5_eq_zero_of_commuting_flows {V : Set Vec5} (hOpenV : IsOpen V)
    {ΦX ΦZ : ℝ → Vec5 → Vec5} {X Z : VecField5}
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X V)
    (hΦZ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ V))
    (hX_zero : ∀ y ∈ V, ΦX 0 y = y)
    (hZ_zero : ∀ y ∈ V, ΦZ 0 y = y)
    (hZ_maps : ∀ θ : ℝ, MapsTo (ΦZ θ) V V)
    (hX_gen : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun s => ΦX s y σ) (X y σ) 0)
    (hZ_gen : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ θ y σ) (Z y σ) 0)
    (hcomm : ∀ s θ : ℝ, ∀ y ∈ V, ΦX s (ΦZ θ y) = ΦZ θ (ΦX s y)) :
    ∀ y ∈ V, lieBracket5 X Z y = 0 := by
  intro y hy
  have hΦZ_each : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (ΦZ θ) V := fun θ =>
    hΦZ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨trivial, hz⟩
  have hpush_X : ∀ θ : ℝ, ∀ σ : Fin 5,
      X (ΦZ θ y) σ = ∑ μ : Fin 5, jacobianMat5 (ΦZ θ) y σ μ * X y μ := by
    intro θ σ
    have hyθ : ΦZ θ y ∈ V := hZ_maps θ hy
    have hd_lhs : HasDerivAt (fun s => ΦX s (ΦZ θ y) σ) (X (ΦZ θ y) σ) 0 := hX_gen (ΦZ θ y) hyθ σ
    have hγ_X : HasDerivAt (fun s : ℝ => ΦX s y) (X y) 0 :=
      hasDerivAt_vec5_of_coords fun μ => hX_gen y hy μ
    have hdf : DifferentiableAt ℝ (fun z => proj5CLM σ (ΦZ θ z)) (ΦX 0 y) := by
      rw [hX_zero y hy]
      exact (((proj5CLM σ).contDiff.comp_contDiffOn (hΦZ_each θ)).contDiffAt
        (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    have hd_rhs0 := hasDerivAt_comp_vec5 (γ := fun s : ℝ => ΦX s y) hdf hγ_X
    rw [hX_zero y hy] at hd_rhs0
    have hfn : (fun s : ℝ => ΦX s (ΦZ θ y) σ) = fun s : ℝ => proj5CLM σ (ΦZ θ (ΦX s y)) := by
      ext s; exact congr_arg (fun v : Vec5 => v σ) (hcomm s θ y hy)
    rw [hfn] at hd_lhs
    rw [hd_lhs.unique hd_rhs0]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  ext σ
  have hγ_Z : HasDerivAt (fun θ : ℝ => ΦZ θ y) (Z y) 0 :=
    hasDerivAt_vec5_of_coords fun μ => hZ_gen y hy μ
  have hd_X_comp : HasDerivAt (fun θ : ℝ => X (ΦZ θ y) σ)
      (∑ μ : Fin 5, Z y μ * pderiv5 μ (fun z => X z σ) y) 0 := by
    have hdf : DifferentiableAt ℝ (fun z => proj5CLM σ (X z)) (ΦZ 0 y) := by
      rw [hZ_zero y hy]
      exact (((proj5CLM σ).contDiff.comp_contDiffOn hX_sm).contDiffAt
        (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec5 (γ := fun θ : ℝ => ΦZ θ y) hdf hγ_Z
    rwa [hZ_zero y hy] at hc
  have hd_J_sum : HasDerivAt (fun θ : ℝ => ∑ μ : Fin 5, jacobianMat5 (ΦZ θ) y σ μ * X y μ)
      (∑ μ : Fin 5, pderiv5 μ (fun z => Z z σ) y * X y μ) 0 :=
    HasDerivAt.fun_sum fun μ _ =>
      (hasDerivAt_jacobianMat5_flow_zero hOpenV hΦZ hZ_gen hy σ μ).mul_const (X y μ)
  rw [funext fun θ => hpush_X θ σ] at hd_X_comp
  have heq := hd_J_sum.unique hd_X_comp
  unfold lieBracket5
  simp only [WithLp.equiv_symm_apply, PiLp.zero_apply, Finset.sum_sub_distrib]
  have hrew : (∑ μ : Fin 5, X y μ * pderiv5 μ (fun z => Z z σ) y) =
      ∑ μ : Fin 5, pderiv5 μ (fun z => Z z σ) y * X y μ :=
    Finset.sum_congr rfl fun μ _ => mul_comm _ _
  rw [hrew, heq, sub_self]

lemma covDerivVec5_self_eq_zero_of_killing_and_grad_norm_zero
    {V : Set Vec5} (hOpenV : IsOpen V)
    {g : Sym2Field5} {K : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) V)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) K V)
    (hKill : IsKillingField5 K g V)
    {y : Vec5} (hy : y ∈ V)
    (hSymm : (g y).IsSymm) (hdet : (g y).det ≠ 0)
    (hgrad0 : ∀ ν : Fin 5, pderiv5 ν (killingNorm5 K g) y = 0) :
    covDerivVec5 g K K y = 0 := by
  have hg_diff : ∀ μ ρ : Fin 5, DifferentiableAt ℝ (fun z => g z μ ρ) y :=
    fun μ ρ => ((hg μ ρ).contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
  have hK_diff : ∀ μ : Fin 5, DifferentiableAt ℝ (fun z => K z μ) y :=
    fun μ => (((proj5CLM μ).contDiff.comp_contDiffOn hK).contDiffAt
      (hOpenV.mem_nhds hy)).differentiableAt (by simp)
  have hgs : ∀ a b : Fin 5, g y a b = g y b a :=
    fun a b => congr_fun (congr_fun hSymm b) a
  have hΓ_lower : ∀ ν μ ρ : Fin 5,
      (∑ σ : Fin 5, g y ν σ * christoffel5 g y σ μ ρ) =
        (1 / 2 : ℝ) *
          (pderiv5 μ (fun z => g z ρ ν) y + pderiv5 ρ (fun z => g z μ ν) y -
            pderiv5 ν (fun z => g z μ ρ) y) := by
    intro ν μ ρ
    unfold christoffel5 Coordinate.christoffel
    exact Coordinate.contract_half_inverse (g y) hdet _ ν
  have hnorm_deriv : ∀ ν : Fin 5,
      pderiv5 ν (killingNorm5 K g) y =
        ∑ μ : Fin 5, ∑ ρ : Fin 5,
          (pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ +
            g y μ ρ * pderiv5 ν (fun z => K z μ) y * K y ρ +
            g y μ ρ * K y μ * pderiv5 ν (fun z => K z ρ) y) := by
    intro ν
    have hkn_fn : killingNorm5 K g =
        fun z : Vec5 => ∑ μ : Fin 5, ∑ ρ : Fin 5, g z μ ρ * K z μ * K z ρ := rfl
    rw [hkn_fn]
    unfold pderiv5
    rw [Coordinate.partialAlong_sum basisVec5 Finset.univ
      (f := fun μ z => ∑ ρ : Fin 5, g z μ ρ * K z μ * K z ρ)
      (fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
        ((hg_diff μ ρ).mul (hK_diff μ)).mul (hK_diff ρ))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Coordinate.partialAlong_sum basisVec5 Finset.univ
      (f := fun ρ z => g z μ ρ * K z μ * K z ρ)
      (fun ρ _ => ((hg_diff μ ρ).mul (hK_diff μ)).mul (hK_diff ρ))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Coordinate.partialAlong_mul basisVec5 (f₁ := fun z => g z μ ρ * K z μ) (f₂ := fun z => K z ρ)
          ((hg_diff μ ρ).mul (hK_diff μ)) (hK_diff ρ),
        Coordinate.partialAlong_mul basisVec5 (f₁ := fun z => g z μ ρ) (f₂ := fun z => K z μ)
          (hg_diff μ ρ) (hK_diff μ)]
    ring
  have hlow_zero : ∀ ν : Fin 5, (∑ σ : Fin 5, g y ν σ * covDerivVec5 g K K y σ) = 0 := by
    intro ν
    have hK_lie : (∑ ρ : Fin 5, K y ρ * lieDerivMetric5 K g y ρ ν) = 0 := by
      simp [hKill y hy _ ν]
    have hgn := hgrad0 ν
    rw [hnorm_deriv ν] at hgn
    unfold lieDerivMetric5 at hK_lie
    unfold covDerivVec5 covDerivAlongVec5 covDerivVec10_5 Coordinate.covariant
    simp only [WithLp.equiv_symm_apply]
    have hsub : (∑ σ : Fin 5, g y ν σ *
        ∑ μ : Fin 5, K y μ * (pderiv5 μ (fun z => K z σ) y +
          ∑ ρ : Fin 5, christoffel5 g y σ μ ρ * K y ρ)) =
        (∑ σ : Fin 5, ∑ μ : Fin 5, g y ν σ * K y μ * pderiv5 μ (fun z => K z σ) y) +
        (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ *
          (∑ σ : Fin 5, g y ν σ * christoffel5 g y σ μ ρ)) := by
      simp only [Fin.sum_univ_five]
      ring
    rw [hsub]
    simp_rw [hΓ_lower]
    have ht1 : (∑ σ : Fin 5, ∑ μ : Fin 5, g y ν σ * K y μ * pderiv5 μ (fun z => K z σ) y) =
        ∑ ρ : Fin 5, K y ρ * ∑ σ : Fin 5, g y σ ν * pderiv5 ρ (fun z => K z σ) y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by rw [hgs ν σ]; ring
    have ht2 : (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ *
          ((1 / 2 : ℝ) * (pderiv5 μ (fun z => g z ρ ν) y + pderiv5 ρ (fun z => g z μ ν) y -
            pderiv5 ν (fun z => g z μ ρ) y))) =
        (∑ ρ : Fin 5, K y ρ * ∑ μ : Fin 5, K y μ * pderiv5 μ (fun z => g z ρ ν) y) -
        (1 / 2 : ℝ) * ∑ μ : Fin 5, ∑ ρ : Fin 5, pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ := by
      have ha : (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ * pderiv5 μ (fun z => g z ρ ν) y) =
          ∑ ρ : Fin 5, K y ρ * ∑ μ : Fin 5, K y μ * pderiv5 μ (fun z => g z ρ ν) y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
      have hb : (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ * pderiv5 ρ (fun z => g z μ ν) y) =
          ∑ ρ : Fin 5, K y ρ * ∑ μ : Fin 5, K y μ * pderiv5 μ (fun z => g z ρ ν) y :=
        Finset.sum_congr rfl fun μ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ρ _ => by ring
      have hsplit : (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ *
          ((1 / 2 : ℝ) * (pderiv5 μ (fun z => g z ρ ν) y + pderiv5 ρ (fun z => g z μ ν) y -
            pderiv5 ν (fun z => g z μ ρ) y))) =
          (1 / 2 : ℝ) * (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ * pderiv5 μ (fun z => g z ρ ν) y) +
          (1 / 2 : ℝ) * (∑ μ : Fin 5, ∑ ρ : Fin 5, K y μ * K y ρ * pderiv5 ρ (fun z => g z μ ν) y) -
          (1 / 2 : ℝ) * (∑ μ : Fin 5, ∑ ρ : Fin 5, pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hsplit, ha, hb]
      ring
    have ht3 : (∑ μ : Fin 5, ∑ ρ : Fin 5,
          (pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ +
            g y μ ρ * pderiv5 ν (fun z => K z μ) y * K y ρ +
            g y μ ρ * K y μ * pderiv5 ν (fun z => K z ρ) y)) =
        (∑ μ : Fin 5, ∑ ρ : Fin 5, pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ) +
        2 * (∑ ρ : Fin 5, K y ρ * ∑ σ : Fin 5, g y ρ σ * pderiv5 ν (fun z => K z σ) y) := by
      have hc1 : (∑ μ : Fin 5, ∑ ρ : Fin 5, g y μ ρ * pderiv5 ν (fun z => K z μ) y * K y ρ) =
          ∑ ρ : Fin 5, K y ρ * ∑ σ : Fin 5, g y ρ σ * pderiv5 ν (fun z => K z σ) y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by rw [hgs σ ρ]; ring
      have hc2 : (∑ μ : Fin 5, ∑ ρ : Fin 5, g y μ ρ * K y μ * pderiv5 ν (fun z => K z ρ) y) =
          ∑ ρ : Fin 5, K y ρ * ∑ σ : Fin 5, g y ρ σ * pderiv5 ν (fun z => K z σ) y :=
        Finset.sum_congr rfl fun ρ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      have hsplit : (∑ μ : Fin 5, ∑ ρ : Fin 5,
          (pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ +
            g y μ ρ * pderiv5 ν (fun z => K z μ) y * K y ρ +
            g y μ ρ * K y μ * pderiv5 ν (fun z => K z ρ) y)) =
          (∑ μ : Fin 5, ∑ ρ : Fin 5, pderiv5 ν (fun z => g z μ ρ) y * K y μ * K y ρ) +
          (∑ μ : Fin 5, ∑ ρ : Fin 5, g y μ ρ * pderiv5 ν (fun z => K z μ) y * K y ρ) +
          (∑ μ : Fin 5, ∑ ρ : Fin 5, g y μ ρ * K y μ * pderiv5 ν (fun z => K z ρ) y) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hsplit, hc1, hc2]
      ring
    have hK_split : (∑ ρ : Fin 5, K y ρ *
        ((∑ σ : Fin 5, K y σ * pderiv5 σ (fun z => g z ρ ν) y) +
         (∑ σ : Fin 5, g y σ ν * pderiv5 ρ (fun z => K z σ) y) +
         (∑ σ : Fin 5, g y ρ σ * pderiv5 ν (fun z => K z σ) y))) =
        (∑ ρ : Fin 5, K y ρ * ∑ μ : Fin 5, K y μ * pderiv5 μ (fun z => g z ρ ν) y) +
        (∑ ρ : Fin 5, K y ρ * ∑ σ : Fin 5, g y σ ν * pderiv5 ρ (fun z => K z σ) y) +
        (∑ ρ : Fin 5, K y ρ * ∑ σ : Fin 5, g y ρ σ * pderiv5 ν (fun z => K z σ) y) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hK_split] at hK_lie
    rw [ht3] at hgn
    rw [ht1, ht2]
    linarith
  let w : Fin 5 → ℝ := fun σ => covDerivVec5 g K K y σ
  have hmul0 : (g y).mulVec w = 0 := by
    ext ν; simpa [Matrix.mulVec, dotProduct, w] using hlow_zero ν
  have hw0 : w = 0 := by
    calc
      w = (1 : Matrix (Fin 5) (Fin 5) ℝ).mulVec w := (Matrix.one_mulVec w).symm
      _ = ((g y)⁻¹ * g y).mulVec w := by
        rw [Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.mpr hdet)]
      _ = (g y)⁻¹.mulVec ((g y).mulVec w) := (Matrix.mulVec_mulVec w (g y)⁻¹ (g y)).symm
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  ext σ
  exact congr_fun hw0 σ

/-! ### 3. Adapted Reslicing Horizon Row, Zero Surface Gravity Gradient, and Full `Claim 2` Pushforward -/

lemma ambient_horizon_row_eq_radialDir5_of_reslicing
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    {U : Set Vec5} {Φ Ψ : Vec5 → Vec5}
    (hRes : IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ)
    {x : Vec5} (hx : x ∈ S.horizonSet5) (ν : Fin 5) :
    pullbackSym2_5 Φ g x 0 ν = S.radialDir5 x ν := by
  let gRes := pullbackSym2_5 Φ g
  have hx_sub1 : x ∈ S.subcollarSet5 r₁ := by
    refine ⟨hx.1, ?_⟩
    rw [hx.2, abs_zero]; exact hRes.hr₁_pos
  have hSymm : (gRes x).IsSymm := (hRes.adapted_vacuum.lorentzian x hx_sub1).isSymm
  have hL0K : bilinForm5 (gRes x) (horizonNullGen5 x) (S.radialDir5 x) = 1 := by
    rw [bilinForm5_symm hSymm, hRes.adapted_gaussian_null_gauge x hx_sub1 (horizonNullGen5 x)]
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single]
  have hrow : ∀ i : Fin 4, gRes x 0 ⟨i.1 + 1, by omega⟩ = S.gradR4 (proj4 x) i := by
    intro i
    let W := embed4_5 0 (S.tangentProj4 (proj4 x) (basisVec4 i))
    have hW0 : W 0 = 0 := by simp [W, embed4_5]
    have hWorth : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 W) = 0 := by
      simpa [W, proj4_embed4_5] using S.inner_gradR4_tangentProj4 hx.1 (basisVec4 i)
    have h0 := hRes.adapted_null_normal x hx W hW0 hWorth
    have hWeq : W = basisVec5 ⟨i.1 + 1, by omega⟩ + (- S.gradR4 (proj4 x) i) • S.radialDir5 x := by
      ext σ
      fin_cases σ <;> fin_cases i <;>
        simp [W, CompactT2HorizonShell3.tangentProj4, CompactT2HorizonShell3.radialDir5,
          PiLp.inner_apply, basisVec4, basisVec5, embed4_5, EuclideanSpace.single] <;> ring
    have hexp : bilinForm5 (gRes x) (horizonNullGen5 x) W =
        gRes x 0 ⟨i.1 + 1, by omega⟩ - S.gradR4 (proj4 x) i := by
      rw [hWeq]
      have hb : ∀ u v : Vec5, bilinForm5 (gRes x) u v = bilinForm5 (gRes x) v u :=
        fun u v => bilinForm5_symm hSymm u v
      rw [hb, bilinForm5_add_left, bilinForm5_smul_left,
          hb (basisVec5 ⟨i.1 + 1, by omega⟩) (horizonNullGen5 x),
          hb (S.radialDir5 x) (horizonNullGen5 x), hL0K]
      fin_cases i <;>
        simp [bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single] <;>
        ring
    linarith
  fin_cases ν
  · have h := hRes.adapted_generator_null x hx
    have h00 : gRes x 0 0 = 0 := by
      simpa [quadForm5, bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single] using h
    simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using h00
  · exact hrow 0
  · exact hrow 1
  · exact hrow 2
  · exact hrow 3

lemma pderiv5_gRes00_eq_zero_of_reslicing
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    {U : Set Vec5} {Φ Ψ : Vec5 → Vec5}
    (hRes : IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ) :
    ∀ x ∈ S.horizonSet5, ∀ μ : Fin 5, pderiv5 μ (fun z => pullbackSym2_5 Φ g z 0 0) x = 0 := by
  let S₁ := S.restrictRadius r₁ hRes.hr₁_pos hRes.hr₁_le
  let gRes := pullbackSym2_5 Φ g
  have hOpenBox := isOpen_collarBeltBox5 S₁
  have hOpenDom : IsOpen S₁.collarDomain5 := S₁.isOpen_collarDomain5
  have hr0_b : (0 : ℝ) ∈ Ioo (-S₁.r₀) S₁.r₀ := ⟨neg_lt_zero.mpr S₁.hr₀, S₁.hr₀⟩
  have hbelt : ∀ z ∈ collarBeltBox5 S₁, z 1 = 0 →
      ∀ μ : Fin 5, pderiv5 μ (fun u => gRes u 0 0) (collarBeltChart5 S₁ z) = 0 := by
    intro z hz hz1
    let x := collarBeltChart5 S₁ z
    let J := jacobianMat5 (collarBeltChart5 S₁) z
    have hdetJ : J.det ≠ 0 := jacobianMat5_collarBeltChart5_det_ne_zero S₁ hz hz1
    have hg_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => gRes u 0 0) S₁.collarDomain5 :=
      hRes.adapted_vacuum.smooth 0 0
    have hgΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => gRes (collarBeltChart5 S₁ w) 0 0)
        (collarBeltBox5 S₁) :=
      hg_sm.comp (contDiffOn_collarBeltChart5 S₁) (mapsTo_collarBeltChart5 S₁)
    have hpb_zero : ∀ α : Fin 5, pderiv5 α (fun w => gRes (collarBeltChart5 S₁ w) 0 0) z = 0 := by
      intro α
      by_cases hα : α = 1
      · subst hα
        have hch := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
          hOpenBox hOpenDom (contDiffOn_collarBeltChart5 S₁) (mapsTo_collarBeltChart5 S₁)
          hg_sm hz 1
        have hxh1 : x ∈ S₁.horizonSet5 := collarBeltChart5_mem_horizonSet5 S₁ hz hz1
        have hxh : x ∈ S.horizonSet5 := by
          rwa [CompactT2HorizonShell3.restrictRadius_horizonSet5] at hxh1
        have hcol1 : ∀ m : Fin 5,
            Coordinate.jacobian basisVec5 proj5CLM (collarBeltChart5 S₁) z m 1 = S.radialDir5 x m := by
          intro m
          exact congr_arg (fun v : Vec5 => v m) (colJ5_collarBeltChart5_one S₁ hz)
        have h0_grav := hRes.zero_horizon_surface_gravity x hxh
        unfold CompactT2HorizonShell3.horizonSurfaceGravity5 at h0_grav
        change Coordinate.partialAlong basisVec5 1 (fun w => gRes (collarBeltChart5 S₁ w) 0 0) z = 0
        rw [hch]
        simp_rw [hcol1]
        change (∑ m : Fin 5, S.radialDir5 x m * pderiv5 m (fun u => gRes u 0 0) x) = 0
        linarith
      · have hd1 := hasDerivAt_along_basis5 hOpenBox hgΦ_sm hz α
        have hev0 : (fun t : ℝ => gRes (collarBeltChart5 S₁ (z + t • basisVec5 α)) 0 0) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => (0 : ℝ) := by
          have hcont : Continuous fun t : ℝ => z + t • basisVec5 α :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hnhds : {t : ℝ | z + t • basisVec5 α ∈ collarBeltBox5 S₁} ∈ 𝓝 (0 : ℝ) :=
            hcont.continuousAt.preimage_mem_nhds (by simpa using hOpenBox.mem_nhds hz)
          filter_upwards [hnhds] with t ht
          have h1 : (z + t • basisVec5 α) 1 = 0 := by
            fin_cases α <;> first | exact absurd rfl hα | simp [hz1, basisVec5, EuclideanSpace.single]
          have hxh1 : collarBeltChart5 S₁ (z + t • basisVec5 α) ∈ S₁.horizonSet5 :=
            collarBeltChart5_mem_horizonSet5 S₁ ht h1
          have hxh : collarBeltChart5 S₁ (z + t • basisVec5 α) ∈ S.horizonSet5 := by
            rwa [CompactT2HorizonShell3.restrictRadius_horizonSet5] at hxh1
          dsimp only [gRes]
          rw [ambient_horizon_row_eq_radialDir5_of_reslicing hRes hxh 0]
          simp [CompactT2HorizonShell3.radialDir5, embed4_5]
        exact hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
    let row : Matrix (Fin 1) (Fin 5) ℝ := fun _ μ => pderiv5 μ (fun u => gRes u 0 0) x
    have hrowJ : row * J = 0 := by
      ext _ α
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hch := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
        hOpenBox hOpenDom (contDiffOn_collarBeltChart5 S₁) (mapsTo_collarBeltChart5 S₁)
        hg_sm hz α
      have h0 : Coordinate.partialAlong basisVec5 α
          (fun w => gRes (collarBeltChart5 S₁ w) 0 0) z = 0 := hpb_zero α
      rw [hch] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    intro μ
    have hrow0 : row = 0 := by
      calc
        row = row * (J * J⁻¹) := by
          rw [Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdetJ), Matrix.mul_one]
        _ = (row * J) * J⁻¹ := (Matrix.mul_assoc row J J⁻¹).symm
        _ = 0 := by rw [hrowJ, Matrix.zero_mul]
    exact congr_fun (congr_fun hrow0 0) μ
  intro x hx μ
  have hx1 : x ∈ S₁.horizonSet5 := by
    rwa [CompactT2HorizonShell3.restrictRadius_horizonSet5]
  have hp_cont : ContinuousOn (fun u => pderiv5 μ (fun z => gRes z 0 0) u) S₁.collarDomain5 :=
    (contDiffOn_pderiv5 hOpenDom (hRes.adapted_vacuum.smooth 0 0) μ).continuousOn
  obtain ⟨y, hy_Icc, θ₁, _, θ₂, _, hch_q⟩ := S₁.chart_surj_section (proj4 x) hx1.1 hx1.2
  let γ_t : ℝ → Vec5 := fun t => embed4_5 (x 0) (S₁.chart ((1 - t) * y) θ₁ θ₂)
  have hγ0 : γ_t 0 = x := by
    dsimp [γ_t]; rw [sub_zero, one_mul, hch_q, embed4_5_proj4]
  have hγ_cont : Continuous γ_t :=
    contDiff_embed4_5.continuous.comp
      (continuous_const.prodMk
        (S₁.cont_chart.comp
          (((continuous_const.sub continuous_id).mul continuous_const).prodMk
            (continuous_const.prodMk continuous_const))))
  have hlim : Tendsto ((fun u => pderiv5 μ (fun z => gRes z 0 0) u) ∘ γ_t)
      (𝓝[>] (0 : ℝ)) (𝓝 (pderiv5 μ (fun z => gRes z 0 0) x)) := by
    have hcAt : ContinuousAt (fun u => pderiv5 μ (fun z => gRes z 0 0) u) (γ_t 0) := by
      rw [hγ0]; exact hp_cont.continuousAt (hOpenDom.mem_nhds hx1.1)
    simpa [hγ0] using (hcAt.comp hγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hev0 : ((fun u => pderiv5 μ (fun z => gRes z 0 0) u) ∘ γ_t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hy_t : (1 - t) * y ∈ Ioo (-1 : ℝ) 1 := by
      have habs : |y| ≤ 1 := abs_le.mpr hy_Icc
      refine abs_lt.mp ?_
      rw [abs_mul, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
      calc
        (1 - t) * |y| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left habs (by linarith [ht.2])
        _ < 1 := by linarith [ht.1]
    let z_t := mkVec5 (x 0) 0 ((1 - t) * y) θ₁ θ₂
    have hz_t : z_t ∈ collarBeltBox5 S₁ := ⟨by simpa [z_t] using hr0_b, hy_t⟩
    have hΦ_t : collarBeltChart5 S₁ z_t = γ_t t := by simp [collarBeltChart5, z_t, γ_t]
    rw [Function.comp_apply, ← hΦ_t]
    exact hbelt z_t hz_t (by simp [z_t]) μ
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)

private lemma pullbackSym2_5_u_shift_eq_of_killing_K
    {S : CompactT2HorizonShell3} {gRes : Sym2Field5} {r₂ : ℝ}
    (hgRes : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => gRes z μ ν) (S.subcollarSet5 r₂))
    (hKill_K : IsKillingField5 horizonNullGen5 gRes (S.subcollarSet5 r₂)) :
    ∀ s : ℝ, ∀ x ∈ S.subcollarSet5 r₂,
      pullbackSym2_5 (fun z => z + s • basisVec5 0) gRes x = gRes x := by
  have hOpen2 : IsOpen (S.subcollarSet5 r₂) := isOpen_subcollarDomain5 S r₂
  have hmaps_u : ∀ τ : ℝ, MapsTo (fun z : Vec5 => z + τ • basisVec5 0)
      (S.subcollarSet5 r₂) (S.subcollarSet5 r₂) := by
    intro τ z ⟨hzU, hzr⟩
    have hpr : proj4 (z + τ • basisVec5 0) = proj4 z := by
      ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
    refine ⟨?_, ?_⟩
    · change proj4 (z + τ • basisVec5 0) ∈ S.U_shell; rwa [hpr]
    · rwa [hpr]
  intro s x hx
  have hJ_tr : jacobianMat5 (fun z : Vec5 => z + s • basisVec5 0) x = 1 := by
    ext σ α
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec5 => proj5CLM σ (z + s • basisVec5 0)) :=
      (proj5CLM σ).contDiff.comp (contDiff_id.add contDiff_const)
    have hd1 := hasDerivAt_along_basis5 isOpen_univ hsm.contDiffOn (mem_univ x) α
    have hfn : (fun t : ℝ => proj5CLM σ ((x + t • basisVec5 α) + s • basisVec5 0)) =
        fun t : ℝ => (x σ + s * basisVec5 0 σ) + t * basisVec5 α σ := by
      ext t; simp [proj5CLM]; ring
    have hd2 : HasDerivAt (fun t : ℝ => (x σ + s * basisVec5 0 σ) + t * basisVec5 α σ)
        (basisVec5 α σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec5 α σ)).const_add
        (x σ + s * basisVec5 0 σ)
    rw [hfn] at hd1
    have hval := hd1.unique hd2
    change Coordinate.partialAlong basisVec5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x = _
    have hval' : pderiv5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x = basisVec5 α σ := hval
    rw [show Coordinate.partialAlong basisVec5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x =
        pderiv5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x from rfl, hval']
    simp [basisVec5, EuclideanSpace.single, Matrix.one_apply]
  have hg_const : gRes (x + s • basisVec5 0) = gRes x := by
    ext μ ν
    let φ : ℝ → ℝ := fun τ => gRes (x + τ • basisVec5 0) μ ν
    have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ 0 τ := by
      intro τ
      have hxτ : x + τ • basisVec5 0 ∈ S.subcollarSet5 r₂ := hmaps_u τ hx
      have hdf : DifferentiableAt ℝ (fun z => gRes z μ ν) (x + τ • basisVec5 0) :=
        ((hgRes μ ν).contDiffAt (hOpen2.mem_nhds hxτ)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun u : ℝ => x + u • basisVec5 0) (basisVec5 0) τ := by
        have h1 := (hasDerivAt_id τ).smul_const (basisVec5 0)
        rw [one_smul] at h1
        exact h1.const_add x
      have hc := hasDerivAt_comp_vec5 (γ := fun u : ℝ => x + u • basisVec5 0) hdf hγ
      have hK0 := hKill_K (x + τ • basisVec5 0) hxτ μ ν
      rw [lieDerivMetric5_horizonNullGen5_eq] at hK0
      refine hc.congr_deriv ?_
      have h0_val : ∀ μ_1 : Fin 5, basisVec5 0 μ_1 = if μ_1 = 0 then 1 else 0 := by
        intro μ_1; simp [basisVec5, EuclideanSpace.single]
      simp_rw [h0_val]
      simpa using hK0
    have hconst := is_const_of_deriv_eq_zero (fun τ => (hφ_deriv τ).differentiableAt)
      (fun τ => (hφ_deriv τ).deriv) s 0
    simpa [φ] using hconst
  unfold pullbackSym2_5
  rw [hJ_tr, hg_const]
  simp

private lemma isDegenerateKillingHorizon5_of_reslicing_pushforward
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ r₂ : ℝ}
    {U V : Set Vec5} {Φ Ψ : Vec5 → Vec5} {K : VecField5}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hRes : IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ)
    (hOpenV : IsOpen V) (hV_sub_U : V ⊆ U) (hV_sub_dom : V ⊆ S.collarDomain5)
    (hH_sub_V : S.horizonSet5 ⊆ V)
    (hmΨ_V : MapsTo Ψ V (S.subcollarSet5 r₂))
    (hright_V : ∀ y ∈ V, Φ (Ψ y) = y)
    (hΨ_V : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V)
    (hg_V_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) V)
    (hgRes_U2_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pullbackSym2_5 Φ g z μ ν) (S.subcollarSet5 r₂))
    (hg_eq_pb : ∀ y ∈ U, g y = (jacobianMat5 Ψ y).transpose * pullbackSym2_5 Φ g (Ψ y) * jacobianMat5 Ψ y)
    (hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K V)
    (hKill_K : IsKillingField5 K g V)
    (hK_pos_prop : ∀ y ∈ S.horizonSet5, ∃ c : ℝ, 0 < c ∧ K y = c • horizonNullGen5 y)
    (hJΨ_K : ∀ y ∈ V, ∀ α : Fin 5, (∑ σ : Fin 5, jacobianMat5 Ψ y α σ * K y σ) = (if α = 0 then 1 else 0))
    (hkn_eq : ∀ y ∈ V, killingNorm5 K g y = pullbackSym2_5 Φ g (Ψ y) 0 0) :
    IsDegenerateKillingHorizon5 g K V S.horizonSet5 := by
  let U₂ : Set Vec5 := S.subcollarSet5 r₂
  have hOpenU2 : IsOpen U₂ := isOpen_subcollarDomain5 S r₂
  let f : Vec5 → ℝ := fun y => S.r_fn (proj4 (Ψ y))
  have hf0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec5 => S.r_fn (proj4 z)) U₂ :=
    (S.smooth_r.comp contDiff_proj4.contDiffOn fun _ h => h).mono fun _ h => h.1
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f V := hf0_sm.comp hΨ_V hmΨ_V
  have hdf_eq_gK : ∀ y ∈ S.horizonSet5, ∀ ν : Fin 5,
      (∑ μ : Fin 5, g y μ ν * K y μ) = pderiv5 ν f y := by
    intro y hy ν
    have hyV : y ∈ V := hH_sub_V hy
    have hx_hor : Ψ y ∈ S.horizonSet5 := hRes.horizon_mapsTo_Ψ hy
    have hch := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
      hOpenV hOpenU2 hΨ_V hmΨ_V hf0_sm hyV ν
    have hdf0 : ∀ α : Fin 5,
        Coordinate.partialAlong basisVec5 α (fun z => S.r_fn (proj4 z)) (Ψ y) =
          pullbackSym2_5 Φ g (Ψ y) 0 α := fun α => by
      change pderiv5 α (fun z => S.r_fn (proj4 z)) (Ψ y) = pullbackSym2_5 Φ g (Ψ y) 0 α
      rw [pderiv5_r_fn_proj4 S hx_hor.1 α,
          ambient_horizon_row_eq_radialDir5_of_reslicing hRes hx_hor α]
    change _ = Coordinate.partialAlong basisVec5 ν f y
    rw [hch]
    simp_rw [hdf0]
    rw [hg_eq_pb y (hV_sub_U hyV)]
    have hrew : (∑ μ : Fin 5,
        ((jacobianMat5 Ψ y).transpose * pullbackSym2_5 Φ g (Ψ y) * jacobianMat5 Ψ y) μ ν * K y μ) =
        ∑ α : Fin 5, ∑ β : Fin 5,
          (∑ μ : Fin 5, jacobianMat5 Ψ y α μ * K y μ) *
            pullbackSym2_5 Φ g (Ψ y) α β * jacobianMat5 Ψ y β ν := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
      ring
    rw [hrew]
    simp_rw [hJΨ_K y hyV]
    dsimp only [jacobianMat5]
    simp [Fin.sum_univ_five]
    ring
  have hK_ne : ∀ y ∈ S.horizonSet5, K y ≠ 0 := by
    intro y hy h0
    obtain ⟨c, hc_pos, hKy⟩ := hK_pos_prop y hy
    rw [h0] at hKy
    have h1 := congr_arg (fun v : Vec5 => v 0) hKy
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single] at h1
    linarith
  have hgrad_kn_zero : ∀ y ∈ S.horizonSet5, ∀ μ : Fin 5, pderiv5 μ (killingNorm5 K g) y = 0 := by
    intro y hy μ
    have hyV : y ∈ V := hH_sub_V hy
    have hx_hor : Ψ y ∈ S.horizonSet5 := hRes.horizon_mapsTo_Ψ hy
    have hev : killingNorm5 K g =ᶠ[𝓝 y] fun z => pullbackSym2_5 Φ g (Ψ z) 0 0 := by
      filter_upwards [hOpenV.mem_nhds hyV] with z hz using hkn_eq z hz
    unfold pderiv5
    rw [Coordinate.partialAlong_congr_nhds basisVec5 hev μ,
        Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
          hOpenV hOpenU2 hΨ_V hmΨ_V (hgRes_U2_sm 0 0) hyV μ]
    have hp0 : ∀ m : Fin 5,
        Coordinate.partialAlong basisVec5 m (fun z => pullbackSym2_5 Φ g z 0 0) (Ψ y) = 0 :=
      fun m => pderiv5_gRes00_eq_zero_of_reslicing hRes (Ψ y) hx_hor m
    simp [hp0]
  refine
    { isOpen_domain := hOpenV
      subset_domain := hH_sub_V
      nonempty_horizon := by
        obtain ⟨q, hq, hq0, _, _⟩ := S.principal_orbit_exists
        exact ⟨embed4_5 0 q, by simpa [CompactT2HorizonShell3.horizonSet5] using ⟨hq, hq0⟩⟩
      embedded_null_hypersurface := ⟨f, hf_sm, ?_, ?_, ?_, ?_⟩
      smooth_K := hK_sm
      killing_K := hKill_K
      generator_nonvanishing := hK_ne
      null_on_horizon := fun y hy => by
        rw [hkn_eq y (hH_sub_V hy),
            ambient_horizon_row_eq_radialDir5_of_reslicing hRes (hRes.horizon_mapsTo_Ψ hy) 0]
        simp [CompactT2HorizonShell3.radialDir5, embed4_5]
      zero_surface_gravity := hgrad_kn_zero
      affinely_geodesic := fun y hy =>
        covDerivVec5_self_eq_zero_of_killing_and_grad_norm_zero hOpenV hg_V_sm hK_sm hKill_K
          (hH_sub_V hy)
          (D.vacuum.lorentzian y (hV_sub_dom (hH_sub_V hy))).isSymm
          (ne_of_lt (D.vacuum.lorentzian y (hV_sub_dom (hH_sub_V hy))).det_neg)
          (hgrad_kn_zero y hy) }
  · ext y
    change y ∈ S.horizonSet5 ↔ y ∈ V ∧ S.r_fn (proj4 (Ψ y)) = 0
    refine ⟨fun hy => ⟨hH_sub_V hy, (hRes.horizon_mapsTo_Ψ hy).2⟩, fun ⟨hyV, hr0⟩ => ?_⟩
    have hx_hor : Ψ y ∈ S.horizonSet5 := ⟨(hmΨ_V hyV).1, hr0⟩
    have hy_eq : Φ (Ψ y) = y := hright_V y hyV
    rw [← hy_eq]
    exact hRes.horizon_mapsTo_Φ hx_hor
  · intro y hy
    by_contra hall
    push Not at hall
    have hdet : (g y).det ≠ 0 :=
      ne_of_lt (D.vacuum.lorentzian y (hV_sub_dom (hH_sub_V hy))).det_neg
    have hSymm_y : (g y).IsSymm :=
      (D.vacuum.lorentzian y (hV_sub_dom (hH_sub_V hy))).isSymm
    let kv : Fin 5 → ℝ := fun μ => K y μ
    have hmul0 : (g y).mulVec kv = 0 := by
      ext ν
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hgs : ∀ μ : Fin 5, g y ν μ = g y μ ν :=
        fun μ => congr_fun (congr_fun hSymm_y μ) ν
      simp_rw [hgs]
      rw [hdf_eq_gK y hy ν, hall ν]
    have hkv0 : kv = 0 := by
      calc
        kv = (1 : Matrix (Fin 5) (Fin 5) ℝ).mulVec kv := (Matrix.one_mulVec kv).symm
        _ = ((g y)⁻¹ * g y).mulVec kv := by
          rw [Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.mpr hdet)]
        _ = (g y)⁻¹.mulVec ((g y).mulVec kv) := (Matrix.mulVec_mulVec kv (g y)⁻¹ (g y)).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    refine hK_ne y hy ?_
    ext σ; exact congr_fun hkv0 σ
  · intro y hy
    have hyV : y ∈ V := hH_sub_V hy
    have hdet : (g y).det ≠ 0 :=
      ne_of_lt (D.vacuum.lorentzian y (hV_sub_dom hyV)).det_neg
    have hmul_inv : (g y)⁻¹ * g y = 1 :=
      Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.mpr hdet)
    unfold gradNormSq5
    simp_rw [← hdf_eq_gK y hy]
    have hSymm_y : (g y).IsSymm := (D.vacuum.lorentzian y (hV_sub_dom hyV)).isSymm
    have hgs : ∀ a b : Fin 5, g y a b = g y b a :=
      fun a b => congr_fun (congr_fun hSymm_y b) a
    have hinv_col : ∀ ρ ν : Fin 5,
        (∑ μ : Fin 5, (g y)⁻¹ μ ν * g y ρ μ) = (1 : Matrix (Fin 5) (Fin 5) ℝ) ν ρ := by
      intro ρ ν
      have hinv_sym : ((g y)⁻¹).IsSymm := hSymm_y.inv
      have his : ∀ a b : Fin 5, (g y)⁻¹ a b = (g y)⁻¹ b a :=
        fun a b => congr_fun (congr_fun hinv_sym b) a
      have hm := congr_fun (congr_fun hmul_inv ν) ρ
      rw [Matrix.mul_apply] at hm
      rw [← hm]
      exact Finset.sum_congr rfl fun μ _ => by rw [his μ ν, hgs ρ μ]
    calc
      (∑ μ : Fin 5, ∑ ν : Fin 5,
          (g y)⁻¹ μ ν * (∑ ρ : Fin 5, g y ρ μ * K y ρ) * (∑ τ : Fin 5, g y τ ν * K y τ))
        = ∑ ν : Fin 5, (∑ ρ : Fin 5, (∑ μ : Fin 5, (g y)⁻¹ μ ν * g y ρ μ) * K y ρ) *
            (∑ τ : Fin 5, g y τ ν * K y τ) := by
          simp only [Fin.sum_univ_five]; ring
      _ = ∑ ν : Fin 5, K y ν * (∑ τ : Fin 5, g y τ ν * K y τ) := by
          simp_rw [hinv_col, Matrix.one_apply]
          simp
      _ = killingNorm5 K g y := by
          unfold killingNorm5 quadForm5 bilinForm5
          simp only [Fin.sum_univ_five]; ring
      _ = 0 := by
          rw [hkn_eq y hyV,
              ambient_horizon_row_eq_radialDir5_of_reslicing hRes (hRes.horizon_mapsTo_Ψ hy) 0]
          simp [CompactT2HorizonShell3.radialDir5, embed4_5]
  · intro y hy
    exact ⟨1, one_ne_zero, fun ν => by rw [one_mul]; exact hdf_eq_gK y hy ν⟩

/-- **Diffeomorphism Pushforward Theorem for `Claim 2`**:
Once `IsKillingField5 horizonNullGen5 (pullbackSym2_5 Φ g) (S.subcollarSet5 r₂)` (`0 < r₂ ≤ r₁`)
is established on an adapted Gaussian-null reslicing `IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ`
with `Ω₁ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)`, pushing `(horizonNullGen5, torusGen1_5, torusGen2_5)` and
`rotT2_5` forward through `(Φ, Ψ)` onto `V = {y ∈ U | |S.r_fn (proj4 (Ψ y))| < r₂}` yields the
complete existential conclusion of
`Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity` on `(S.collarDomain5, g)`. -/
theorem unadapted_hawking_rigidity_of_adapted_killing_K5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ r₁ r₂ : ℝ}
    {U : Set Vec5} {Φ Ψ : Vec5 → Vec5}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁))
    (hRes : IsAdaptedGaussianNullReslicing5 S g Ω₁ Ω₂ r₁ U Φ Ψ)
    (hr₂_pos : 0 < r₂) (hr₂_le : r₂ ≤ r₁)
    (hKill_K_adapt : IsKillingField5 horizonNullGen5 (pullbackSym2_5 Φ g) (S.subcollarSet5 r₂)) :
    ∃ (V : Set Vec5) (K Z₁ Z₂ : VecField5) (ΦZ₁ ΦZ₂ : ℝ → Vec5 → Vec5),
      V ⊆ S.collarDomain5 ∧
      S.horizonSet5 ⊆ V ∧
      (∀ s : ℝ, MapsTo (stationaryFlow5 Ω₁ Ω₂ s) V V) ∧
      (∀ x ∈ S.horizonSet5, ∃ c : ℝ, 0 < c ∧ K x = c • horizonNullGen5 x) ∧
      IsDegenerateKillingHorizon5 g K V S.horizonSet5 ∧
      IsEffectivePeriodicKillingFlow5 g
        (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z₁ ΦZ₁ V S.horizonSet5 ∧
      IsEffectivePeriodicKillingFlow5 g
        (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z₂ ΦZ₂ V S.horizonSet5 ∧
      (∀ θ₁ θ₂ : ℝ, ∀ x ∈ V, ΦZ₁ θ₁ (ΦZ₂ θ₂ x) = ΦZ₂ θ₂ (ΦZ₁ θ₁ x)) ∧
      (∀ θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi), ∀ θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi),
        (θ₁ ≠ 0 ∨ θ₂ ≠ 0) → ∃ x ∈ S.horizonSet5, ΦZ₁ θ₁ (ΦZ₂ θ₂ x) ≠ x) ∧
      (∀ x ∈ V,
        lieBracket5 Z₁ Z₂ x = 0 ∧
        lieBracket5 K Z₁ x = 0 ∧
        lieBracket5 K Z₂ x = 0 ∧
        K x = stationaryGen5 Ω₁ Ω₂ x - Ω₁ • Z₁ x - Ω₂ • Z₂ x) := by
  let gRes : Sym2Field5 := pullbackSym2_5 Φ g
  let U₁ : Set Vec5 := S.subcollarSet5 r₁
  let U₂ : Set Vec5 := S.subcollarSet5 r₂
  have hOpenU : IsOpen U := hRes.isOpen_target
  have hOpenU1 : IsOpen U₁ := isOpen_subcollarDomain5 S r₁
  have hOpenU2 : IsOpen U₂ := isOpen_subcollarDomain5 S r₂
  have hU2_sub1 : U₂ ⊆ U₁ := fun _ ⟨hx, hxr⟩ => ⟨hx, lt_of_lt_of_le hxr hr₂_le⟩
  let V : Set Vec5 := U ∩ Ψ ⁻¹' U₂
  have hOpenV : IsOpen V :=
    hRes.smooth_Ψ.continuousOn.isOpen_inter_preimage hOpenU hOpenU2
  have hV_sub_U : V ⊆ U := fun _ h => h.1
  have hV_sub_dom : V ⊆ S.collarDomain5 := hV_sub_U.trans hRes.target_subset
  have hH_sub_U2 : S.horizonSet5 ⊆ U₂ := horizonSet5_subset_subcollarDomain5 S hr₂_pos
  have hH_sub_V : S.horizonSet5 ⊆ V := fun y hy =>
    ⟨hRes.horizon_subset_target hy, hH_sub_U2 (hRes.horizon_mapsTo_Ψ hy)⟩
  have hmΦ_V : MapsTo Φ U₂ V := fun x hx =>
    ⟨hRes.mapsTo_Φ (hU2_sub1 hx), by change Ψ (Φ x) ∈ U₂; rwa [hRes.left_inv x (hU2_sub1 hx)]⟩
  have hmΨ_V : MapsTo Ψ V U₂ := fun _ hy => hy.2
  have hleft_V : ∀ x ∈ U₂, Ψ (Φ x) = x := fun x hx => hRes.left_inv x (hU2_sub1 hx)
  have hright_V : ∀ y ∈ V, Φ (Ψ y) = y := fun y hy => hRes.right_inv y hy.1
  obtain ⟨hJ_ΨΦ, hJ_ΦΨ⟩ := jacobianMat5_left_right_inv hOpenU1 hOpenU
    hRes.smooth_Φ hRes.smooth_Ψ hRes.mapsTo_Φ hRes.mapsTo_Ψ hRes.left_inv hRes.right_inv
  have hg_V_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) V :=
    fun μ ν => (D.vacuum.smooth μ ν).mono hV_sub_dom
  have hgRes_U2_sm : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => gRes z μ ν) U₂ :=
    fun μ ν => (hRes.adapted_vacuum.smooth μ ν).mono hU2_sub1
  -- `g = pullbackSym2_5 Ψ gRes` on `U`:
  have hg_eq_pb : ∀ y ∈ U,
      g y = (jacobianMat5 Ψ y).transpose * gRes (Ψ y) * jacobianMat5 Ψ y := by
    intro y hy
    have hmul := hJ_ΦΨ y hy
    have hmT : (jacobianMat5 Ψ y).transpose * (jacobianMat5 Φ (Ψ y)).transpose = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    dsimp [gRes, pullbackSym2_5]
    rw [hRes.right_inv y hy]
    calc
      g y = 1 * g y * 1 := by simp
      _ = ((jacobianMat5 Ψ y).transpose * (jacobianMat5 Φ (Ψ y)).transpose) * g y *
            (jacobianMat5 Φ (Ψ y) * jacobianMat5 Ψ y) := by rw [hmT, hmul]
      _ = (jacobianMat5 Ψ y).transpose *
            ((jacobianMat5 Φ (Ψ y)).transpose * g y * jacobianMat5 Φ (Ψ y)) *
            jacobianMat5 Ψ y := by simp [Matrix.mul_assoc]
  -- Adapted `T²`-invariance on `U₂`:
  let S₁ := S.restrictRadius r₁ hRes.hr₁_pos hRes.hr₁_le
  have hsub_S1 : subcollarDomain5 S₁ r₂ = U₂ := by
    ext x
    change (x ∈ U₁ ∧ |S.r_fn (proj4 x)| < r₂) ↔ x ∈ U₂
    exact ⟨fun ⟨hx1, hr2⟩ => ⟨hx1.1, hr2⟩, fun hx2 => ⟨hU2_sub1 hx2, hx2.2⟩⟩
  have hKill_s_S1 : IsKillingField5 (torusLinGen5 Ω₁ Ω₂) gRes (subcollarDomain5 S₁ r₂) := by
    intro x hx μ ν
    have hx2 : x ∈ U₂ := by rwa [← hsub_S1]
    have hT := hRes.adapted_killing_T x (hU2_sub1 hx2) μ ν
    have hK := hKill_K_adapt x hx2 μ ν
    rw [lieDerivMetric5_horizonNullGen5_eq] at hK
    rw [lieDerivMetric5_stationaryGen5_split, hK, zero_add] at hT
    exact hT
  obtain ⟨hKill_Z1_S1, hKill_Z2_S1⟩ :=
    isKillingField5_torusGen12_of_irrational S₁ hRes.adapted_vacuum.smooth hΩ₁ hIrr hKill_s_S1
  rw [hsub_S1] at hKill_Z1_S1 hKill_Z2_S1
  have hiso_rot1 : ∀ θ : ℝ, ∀ x ∈ U₂, pullbackSym2_5 (rotT2_5 θ 0) gRes x = gRes x := by
    intro θ x hx
    have hZ1_eq : torusLinGen5 1 0 = torusGen1_5 := by ext z σ; simp [torusLinGen5]
    have h := pullbackSym2_5_torusLinFlow5_eq_of_isKilling hOpenU2 hgRes_U2_sm 1 0
      (fun τ => mapsTo_rotT2_5_subcollarDomain5 S r₂ (1 * τ) (0 * τ))
      (by rwa [hZ1_eq]) θ x hx
    have hfn : torusLinFlow5 1 0 θ = rotT2_5 θ 0 := by ext z σ; simp [torusLinFlow5]
    rwa [hfn] at h
  have hiso_rot2 : ∀ θ : ℝ, ∀ x ∈ U₂, pullbackSym2_5 (rotT2_5 0 θ) gRes x = gRes x := by
    intro θ x hx
    have hZ2_eq : torusLinGen5 0 1 = torusGen2_5 := by ext z σ; simp [torusLinGen5]
    have h := pullbackSym2_5_torusLinFlow5_eq_of_isKilling hOpenU2 hgRes_U2_sm 0 1
      (fun τ => mapsTo_rotT2_5_subcollarDomain5 S r₂ (0 * τ) (1 * τ))
      (by rwa [hZ2_eq]) θ x hx
    have hfn : torusLinFlow5 0 1 θ = rotT2_5 0 θ := by ext z σ; simp [torusLinFlow5]
    rwa [hfn] at h
  have hiso_u : ∀ s : ℝ, ∀ x ∈ U₂,
      pullbackSym2_5 (fun z => z + s • basisVec5 0) gRes x = gRes x :=
    pullbackSym2_5_u_shift_eq_of_killing_K hgRes_U2_sm hKill_K_adapt
  -- Stationary equivariance of `Ψ` and invariance of `V`:
  have hstat_V : ∀ s : ℝ, MapsTo (stationaryFlow5 Ω₁ Ω₂ s) V V := by
    intro s y hy
    let x := Ψ y
    have hx2 : x ∈ U₂ := hmΨ_V hy
    have hx1 : x ∈ U₁ := hU2_sub1 hx2
    let x' := stationaryFlow5 Ω₁ Ω₂ s x
    have hx'2 : x' ∈ U₂ := mapsTo_stationaryFlow5_subcollarDomain5 S r₂ Ω₁ Ω₂ s hx2
    have heq_y : stationaryFlow5 Ω₁ Ω₂ s y = Φ x' := by
      dsimp [x', x]
      conv_lhs => rw [← hright_V y hy]
      rw [← hRes.stationary_equivariant s (Ψ y) hx1]
    rw [heq_y]
    exact hmΦ_V hx'2
  have hΨ_stat : ∀ s : ℝ, ∀ y ∈ V,
      Ψ (stationaryFlow5 Ω₁ Ω₂ s y) = stationaryFlow5 Ω₁ Ω₂ s (Ψ y) := by
    intro s y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hx'2 : stationaryFlow5 Ω₁ Ω₂ s (Ψ y) ∈ U₂ :=
      mapsTo_stationaryFlow5_subcollarDomain5 S r₂ Ω₁ Ω₂ s hx2
    have heq_y : stationaryFlow5 Ω₁ Ω₂ s y = Φ (stationaryFlow5 Ω₁ Ω₂ s (Ψ y)) := by
      conv_lhs => rw [← hright_V y hy]
      rw [← hRes.stationary_equivariant s (Ψ y) (hU2_sub1 hx2)]
    rw [heq_y, hleft_V _ hx'2]
  -- Define pushed-forward vector fields and conjugated flows:
  let K : VecField5 := pushVecField5 Φ Ψ horizonNullGen5
  let Z₁ : VecField5 := pushVecField5 Φ Ψ torusGen1_5
  let Z₂ : VecField5 := pushVecField5 Φ Ψ torusGen2_5
  let ΦK : ℝ → Vec5 → Vec5 := fun s y => Φ (Ψ y + s • basisVec5 0)
  let ΦZ₁ : ℝ → Vec5 → Vec5 := fun θ y => Φ (rotT2_5 θ 0 (Ψ y))
  let ΦZ₂ : ℝ → Vec5 → Vec5 := fun θ y => Φ (rotT2_5 0 θ (Ψ y))
  have hΦ_U2 : ContDiffOn ℝ (⊤ : ℕ∞) Φ U₂ := hRes.smooth_Φ.mono hU2_sub1
  have hΨ_V : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V := hRes.smooth_Ψ.mono hV_sub_U
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K V :=
    contDiffOn_pushVecField5 hOpenU2 hΦ_U2 hΨ_V hmΨ_V contDiffOn_const
  have hZ1_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z₁ V := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) torusGen1_5 := by
      have hfn : torusGen1_5 = torusLinGen5 1 0 := by ext z σ; simp [torusLinGen5]
      rw [hfn]; exact contDiff_torusLinGen5 1 0
    exact contDiffOn_pushVecField5 hOpenU2 hΦ_U2 hΨ_V hmΨ_V hc.contDiffOn
  have hZ2_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z₂ V := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) torusGen2_5 := by
      have hfn : torusGen2_5 = torusLinGen5 0 1 := by ext z σ; simp [torusLinGen5]
      rw [hfn]; exact contDiff_torusLinGen5 0 1
    exact contDiffOn_pushVecField5 hOpenU2 hΦ_U2 hΨ_V hmΨ_V hc.contDiffOn
  have hΦK_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦK) (Set.univ ×ˢ V) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec5 => Ψ p.2 + p.1 • basisVec5 0) (Set.univ ×ˢ V) :=
      (hΨ_V.comp contDiff_snd.contDiffOn fun _ hp => hp.2).add
        (contDiff_fst.contDiffOn.smul contDiffOn_const)
    refine hΦ_U2.comp harg fun ⟨s, y⟩ ⟨_, hy⟩ => ?_
    obtain ⟨hyU, hyr⟩ := hmΨ_V hy
    have hpr : proj4 (Ψ y + s • basisVec5 0) = proj4 (Ψ y) := by
      ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
    refine ⟨?_, ?_⟩
    · change proj4 (Ψ y + s • basisVec5 0) ∈ S.U_shell; rwa [hpr]
    · rwa [hpr]
  have hΦZ1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ₁) (Set.univ ×ˢ V) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec5 => rotT2_5 p.1 0 (Ψ p.2)) (Set.univ ×ˢ V) :=
      contDiff_rotT2_5.comp_contDiffOn
        (contDiff_fst.contDiffOn.prodMk
          (contDiffOn_const.prodMk (hΨ_V.comp contDiff_snd.contDiffOn fun _ hp => hp.2)))
    exact hΦ_U2.comp harg fun ⟨θ, y⟩ ⟨_, hy⟩ =>
      mapsTo_rotT2_5_subcollarDomain5 S r₂ θ 0 (hmΨ_V hy)
  have hΦZ2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ₂) (Set.univ ×ˢ V) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec5 => rotT2_5 0 p.1 (Ψ p.2)) (Set.univ ×ˢ V) :=
      contDiff_rotT2_5.comp_contDiffOn
        (contDiffOn_const.prodMk
          (contDiff_fst.contDiffOn.prodMk (hΨ_V.comp contDiff_snd.contDiffOn fun _ hp => hp.2)))
    exact hΦ_U2.comp harg fun ⟨θ, y⟩ ⟨_, hy⟩ =>
      mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ (hmΨ_V hy)
  -- Universal conjugation pullback helper on `V`:
  have hpb_conj : ∀ (F : Vec5 → Vec5),
      ContDiffOn ℝ (⊤ : ℕ∞) F U₂ →
      MapsTo F U₂ U₂ →
      (∀ x ∈ U₂, pullbackSym2_5 F gRes x = gRes x) →
      ∀ y ∈ V, pullbackSym2_5 (fun z => Φ (F (Ψ z))) g y = g y := by
    intro F hF_sm hF_maps hF_iso y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hFx2 : F (Ψ y) ∈ U₂ := hF_maps hx2
    have hJ1 := jacobianMat5_comp_of_open hOpenV hOpenU2 hΨ_V hF_sm hmΨ_V hy
    have hJ2 := jacobianMat5_comp_of_open hOpenV hOpenU2
      (hF_sm.comp hΨ_V hmΨ_V) hΦ_U2 (fun z hz => hF_maps (hmΨ_V hz)) hy
    have hcomp_eq : (F ∘ Ψ) = (fun z => F (Ψ z)) := rfl
    rw [hcomp_eq] at hJ2
    rw [hJ1] at hJ2
    unfold pullbackSym2_5
    change (jacobianMat5 (fun z => Φ (F (Ψ z))) y).transpose * g (Φ (F (Ψ y))) *
        jacobianMat5 (fun z => Φ (F (Ψ z))) y = g y
    rw [hJ2]
    have hF_eq := hF_iso (Ψ y) hx2
    dsimp [pullbackSym2_5, gRes] at hF_eq
    calc
      (jacobianMat5 Φ (F (Ψ y)) * (jacobianMat5 F (Ψ y) * jacobianMat5 Ψ y)).transpose *
          g (Φ (F (Ψ y))) *
          (jacobianMat5 Φ (F (Ψ y)) * (jacobianMat5 F (Ψ y) * jacobianMat5 Ψ y))
        = (jacobianMat5 Ψ y).transpose *
            ((jacobianMat5 F (Ψ y)).transpose *
              ((jacobianMat5 Φ (F (Ψ y))).transpose * g (Φ (F (Ψ y))) *
                jacobianMat5 Φ (F (Ψ y))) *
              jacobianMat5 F (Ψ y)) *
            jacobianMat5 Ψ y := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (jacobianMat5 Ψ y).transpose * gRes (Ψ y) * jacobianMat5 Ψ y := by rw [hF_eq]; rfl
      _ = g y := (hg_eq_pb y hy.1).symm
  -- Universal generator derivative helper for `s ↦ Φ (γ s)` at `s = 0`:
  have hgen_conj : ∀ (X : VecField5) (γ : Vec5 → ℝ → Vec5),
      (∀ x ∈ U₂, γ x 0 = x) →
      (∀ x ∈ U₂, ∀ σ : Fin 5, HasDerivAt (fun s => γ x s σ) (X x σ) 0) →
      ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun s => Φ (γ (Ψ y) s) σ) (pushVecField5 Φ Ψ X y σ) 0 := by
    intro X γ hγ0 hγ_d y hy σ
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hγ_vec : HasDerivAt (γ (Ψ y)) (X (Ψ y)) 0 :=
      hasDerivAt_vec5_of_coords fun α => hγ_d (Ψ y) hx2 α
    have hdf : DifferentiableAt ℝ (fun z => proj5CLM σ (Φ z)) (γ (Ψ y) 0) := by
      rw [hγ0 (Ψ y) hx2]
      exact (((proj5CLM σ).contDiff.comp_contDiffOn hΦ_U2).contDiffAt
        (hOpenU2.mem_nhds hx2)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec5 (γ := γ (Ψ y)) hdf hγ_vec
    rw [hγ0 (Ψ y) hx2] at hc
    refine hc.congr_deriv ?_
    dsimp [pushVecField5]
    exact Finset.sum_congr rfl fun α _ => mul_comm _ _
  have hgen_K : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun s => ΦK s y σ) (K y σ) 0 :=
    hgen_conj horizonNullGen5 (fun x s => x + s • basisVec5 0)
      (fun x _ => by simp)
      (fun x _ α => by
        simpa [horizonNullGen5, smul_eq_mul] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec5 0 α)).const_add (x α))
  have hgen_Z1 : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ₁ θ y σ) (Z₁ y σ) 0 :=
    hgen_conj torusGen1_5 (fun x θ => rotT2_5 θ 0 x)
      (fun x _ => rotT2_5_zero x)
      (fun x _ α => by
        have h := hasDerivAt_torusLinFlow5_zero 1 0 x α
        have hZ1 : torusLinGen5 1 0 x α = torusGen1_5 x α := by simp [torusLinGen5]
        have hF1 : (fun θ => torusLinFlow5 1 0 θ x α) = fun θ => rotT2_5 θ 0 x α := by
          ext θ; simp [torusLinFlow5]
        rwa [hF1, hZ1] at h)
  have hgen_Z2 : ∀ y ∈ V, ∀ σ : Fin 5, HasDerivAt (fun θ => ΦZ₂ θ y σ) (Z₂ y σ) 0 :=
    hgen_conj torusGen2_5 (fun x θ => rotT2_5 0 θ x)
      (fun x _ => rotT2_5_zero x)
      (fun x _ α => by
        have h := hasDerivAt_torusLinFlow5_zero 0 1 x α
        have hZ2 : torusLinGen5 0 1 x α = torusGen2_5 x α := by simp [torusLinGen5]
        have hF2 : (fun θ => torusLinFlow5 0 1 θ x α) = fun θ => rotT2_5 0 θ x α := by
          ext θ; simp [torusLinFlow5]
        rwa [hF2, hZ2] at h)
  -- Flow isometries & Killing fields `K, Z₁, Z₂` on `V`:
  have hiso_ΦK : ∀ s : ℝ, ∀ y ∈ V, pullbackSym2_5 (ΦK s) g y = g y := fun s =>
    hpb_conj (fun z => z + s • basisVec5 0)
      (contDiff_id.add contDiff_const).contDiffOn
      (fun z ⟨hzU, hzr⟩ => by
        have hpr : proj4 (z + s • basisVec5 0) = proj4 z := by
          ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
        exact ⟨by change proj4 _ ∈ S.U_shell; rwa [hpr], by rwa [hpr]⟩)
      (hiso_u s)
  have hiso_ΦZ1 : ∀ θ : ℝ, ∀ y ∈ V, pullbackSym2_5 (ΦZ₁ θ) g y = g y := fun θ =>
    hpb_conj (rotT2_5 θ 0)
      (contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffOn
      (mapsTo_rotT2_5_subcollarDomain5 S r₂ θ 0)
      (hiso_rot1 θ)
  have hiso_ΦZ2 : ∀ θ : ℝ, ∀ y ∈ V, pullbackSym2_5 (ΦZ₂ θ) g y = g y := fun θ =>
    hpb_conj (rotT2_5 0 θ)
      (contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffOn
      (mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ)
      (hiso_rot2 θ)
  have hΦK_zero : ∀ y ∈ V, ΦK 0 y = y := fun y hy => by
    dsimp [ΦK]; rw [zero_smul, add_zero]; exact hright_V y hy
  have hΦZ1_zero : ∀ y ∈ V, ΦZ₁ 0 y = y := fun y hy => by
    dsimp [ΦZ₁]; rw [rotT2_5_zero]; exact hright_V y hy
  have hΦZ2_zero : ∀ y ∈ V, ΦZ₂ 0 y = y := fun y hy => by
    dsimp [ΦZ₂]; rw [rotT2_5_zero]; exact hright_V y hy
  have hΦZ1_maps : ∀ θ : ℝ, MapsTo (ΦZ₁ θ) V V := fun θ _ hy =>
    hmΦ_V (mapsTo_rotT2_5_subcollarDomain5 S r₂ θ 0 (hmΨ_V hy))
  have hΦZ2_maps : ∀ θ : ℝ, MapsTo (ΦZ₂ θ) V V := fun θ _ hy =>
    hmΦ_V (mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ (hmΨ_V hy))
  have hKill_K : IsKillingField5 K g V :=
    isKillingField5_of_smooth_flow_isometry hOpenV hg_V_sm hΦK_sm hΦK_zero hgen_K hiso_ΦK
  have hKill_Z1 : IsKillingField5 Z₁ g V :=
    isKillingField5_of_smooth_flow_isometry hOpenV hg_V_sm hΦZ1_sm hΦZ1_zero hgen_Z1 hiso_ΦZ1
  have hKill_Z2 : IsKillingField5 Z₂ g V :=
    isKillingField5_of_smooth_flow_isometry hOpenV hg_V_sm hΦZ2_sm hΦZ2_zero hgen_Z2 hiso_ΦZ2
  -- Commutation of flows:
  have hcomm_Z1_Z2 : ∀ θ₁ θ₂ : ℝ, ∀ y ∈ V, ΦZ₁ θ₁ (ΦZ₂ θ₂ y) = ΦZ₂ θ₂ (ΦZ₁ θ₁ y) := by
    intro θ₁ θ₂ y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    dsimp [ΦZ₁, ΦZ₂]
    rw [hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ₂ hx2),
        hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ θ₁ 0 hx2),
        ← rotT2_5_add, ← rotT2_5_add]
    simp [add_comm]
  have hcomm_K_Z1 : ∀ s θ : ℝ, ∀ y ∈ V, ΦK s (ΦZ₁ θ y) = ΦZ₁ θ (ΦK s y) := by
    intro s θ y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hxs2 : Ψ y + s • basisVec5 0 ∈ U₂ := by
      have hpr : proj4 (Ψ y + s • basisVec5 0) = proj4 (Ψ y) := by
        ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
      exact ⟨by change proj4 _ ∈ S.U_shell; rw [hpr]; exact hx2.1, by rw [hpr]; exact hx2.2⟩
    dsimp [ΦK, ΦZ₁]
    rw [hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ θ 0 hx2), hleft_V _ hxs2]
    congr 1
    ext σ
    fin_cases σ <;> simp [rotT2_5, embed4_5, proj4, mkVec4, basisVec5, EuclideanSpace.single]
  have hcomm_K_Z2 : ∀ s θ : ℝ, ∀ y ∈ V, ΦK s (ΦZ₂ θ y) = ΦZ₂ θ (ΦK s y) := by
    intro s θ y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hxs2 : Ψ y + s • basisVec5 0 ∈ U₂ := by
      have hpr : proj4 (Ψ y + s • basisVec5 0) = proj4 (Ψ y) := by
        ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
      exact ⟨by change proj4 _ ∈ S.U_shell; rw [hpr]; exact hx2.1, by rw [hpr]; exact hx2.2⟩
    dsimp [ΦK, ΦZ₂]
    rw [hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ hx2), hleft_V _ hxs2]
    congr 1
    ext σ
    fin_cases σ <;> simp [rotT2_5, embed4_5, proj4, mkVec4, basisVec5, EuclideanSpace.single]
  have hcomm_T_Z1 : ∀ s θ : ℝ, ∀ y ∈ V,
      stationaryFlow5 Ω₁ Ω₂ s (ΦZ₁ θ y) = ΦZ₁ θ (stationaryFlow5 Ω₁ Ω₂ s y) := by
    intro s θ y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hr2 : rotT2_5 θ 0 (Ψ y) ∈ U₂ := mapsTo_rotT2_5_subcollarDomain5 S r₂ θ 0 hx2
    dsimp [ΦZ₁]
    rw [← hRes.stationary_equivariant s _ (hU2_sub1 hr2),
        stationaryFlow5_comm_rotT2_5 Ω₁ Ω₂ s θ 0 (Ψ y),
        hΨ_stat s y hy]
  have hcomm_T_Z2 : ∀ s θ : ℝ, ∀ y ∈ V,
      stationaryFlow5 Ω₁ Ω₂ s (ΦZ₂ θ y) = ΦZ₂ θ (stationaryFlow5 Ω₁ Ω₂ s y) := by
    intro s θ y hy
    have hx2 : Ψ y ∈ U₂ := hmΨ_V hy
    have hr2 : rotT2_5 0 θ (Ψ y) ∈ U₂ := mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ hx2
    dsimp [ΦZ₂]
    rw [← hRes.stationary_equivariant s _ (hU2_sub1 hr2),
        stationaryFlow5_comm_rotT2_5 Ω₁ Ω₂ s 0 θ (Ψ y),
        hΨ_stat s y hy]
  -- Generator of `stationaryFlow5 Ω₁ Ω₂`:
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) (stationaryGen5 Ω₁ Ω₂) := by
    have hfn : stationaryGen5 Ω₁ Ω₂ = fun z => horizonNullGen5 z + torusLinGen5 Ω₁ Ω₂ z := by
      ext z σ; simp [stationaryGen5, torusLinGen5, add_assoc]
    rw [hfn]; exact contDiff_const.add (contDiff_torusLinGen5 Ω₁ Ω₂)
  have hgen_T : ∀ z : Vec5, ∀ σ : Fin 5,
      HasDerivAt (fun s => stationaryFlow5 Ω₁ Ω₂ s z σ) (stationaryGen5 Ω₁ Ω₂ z σ) 0 := by
    intro z σ
    fin_cases σ
    · change HasDerivAt (fun s : ℝ => z 0 + s) (1 + Ω₁ * 0 + Ω₂ * 0) 0
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
    · have h := hasDerivAt_torusLinFlow5_zero Ω₁ Ω₂ z 1
      have hfn : (fun s => torusLinFlow5 Ω₁ Ω₂ s z 1) =
          fun s => stationaryFlow5 Ω₁ Ω₂ s z 1 := by
        ext s; simp [torusLinFlow5, stationaryFlow5, rotT2_5, embed4_5, mul_comm]
      rw [hfn] at h
      simpa [stationaryGen5, torusLinGen5, horizonNullGen5, basisVec5, EuclideanSpace.single] using h
    · have h := hasDerivAt_torusLinFlow5_zero Ω₁ Ω₂ z 2
      have hfn : (fun s => torusLinFlow5 Ω₁ Ω₂ s z 2) =
          fun s => stationaryFlow5 Ω₁ Ω₂ s z 2 := by
        ext s; simp [torusLinFlow5, stationaryFlow5, rotT2_5, embed4_5, mul_comm]
      rw [hfn] at h
      simpa [stationaryGen5, torusLinGen5, horizonNullGen5, basisVec5, EuclideanSpace.single] using h
    · have h := hasDerivAt_torusLinFlow5_zero Ω₁ Ω₂ z 3
      have hfn : (fun s => torusLinFlow5 Ω₁ Ω₂ s z 3) =
          fun s => stationaryFlow5 Ω₁ Ω₂ s z 3 := by
        ext s; simp [torusLinFlow5, stationaryFlow5, rotT2_5, embed4_5, mul_comm]
      rw [hfn] at h
      simpa [stationaryGen5, torusLinGen5, horizonNullGen5, basisVec5, EuclideanSpace.single] using h
    · have h := hasDerivAt_torusLinFlow5_zero Ω₁ Ω₂ z 4
      have hfn : (fun s => torusLinFlow5 Ω₁ Ω₂ s z 4) =
          fun s => stationaryFlow5 Ω₁ Ω₂ s z 4 := by
        ext s; simp [torusLinFlow5, stationaryFlow5, rotT2_5, embed4_5, mul_comm]
      rw [hfn] at h
      simpa [stationaryGen5, torusLinGen5, horizonNullGen5, basisVec5, EuclideanSpace.single] using h
  have hT_zero : ∀ z : Vec5, stationaryFlow5 Ω₁ Ω₂ 0 z = z := by
    intro z; simp [stationaryFlow5, rotT2_4_zero, embed4_5_proj4]
  -- Lie brackets `[Z₁, Z₂] = 0`, `[K, Z₁] = 0`, `[K, Z₂] = 0`, `[T, Z₁] = 0`, `[T, Z₂] = 0`:
  have hbr_Z1_Z2 := lieBracket5_eq_zero_of_commuting_flows hOpenV hZ1_sm hΦZ2_sm
    hΦZ1_zero hΦZ2_zero hΦZ2_maps hgen_Z1 hgen_Z2 hcomm_Z1_Z2
  have hbr_K_Z1 := lieBracket5_eq_zero_of_commuting_flows hOpenV hK_sm hΦZ1_sm
    hΦK_zero hΦZ1_zero hΦZ1_maps hgen_K hgen_Z1 hcomm_K_Z1
  have hbr_K_Z2 := lieBracket5_eq_zero_of_commuting_flows hOpenV hK_sm hΦZ2_sm
    hΦK_zero hΦZ2_zero hΦZ2_maps hgen_K hgen_Z2 hcomm_K_Z2
  have hbr_T_Z1 := lieBracket5_eq_zero_of_commuting_flows hOpenV hT_sm.contDiffOn hΦZ1_sm
    (fun y _ => hT_zero y) hΦZ1_zero hΦZ1_maps (fun y _ => hgen_T y) hgen_Z1 hcomm_T_Z1
  have hbr_T_Z2 := lieBracket5_eq_zero_of_commuting_flows hOpenV hT_sm.contDiffOn hΦZ2_sm
    (fun y _ => hT_zero y) hΦZ2_zero hΦZ2_maps (fun y _ => hgen_T y) hgen_Z2 hcomm_T_Z2
  -- Decomposition `K = T - Ω₁ • Z₁ - Ω₂ • Z₂` on `V`:
  have hK_decomp : ∀ y ∈ V, K y = stationaryGen5 Ω₁ Ω₂ y - Ω₁ • Z₁ y - Ω₂ • Z₂ y := by
    intro y hy
    ext σ
    have hd_lhs := hgen_conj (stationaryGen5 Ω₁ Ω₂) (fun x s => stationaryFlow5 Ω₁ Ω₂ s x)
      (fun x _ => hT_zero x) (fun x _ => hgen_T x) y hy σ
    have hd_rhs : HasDerivAt (fun s => stationaryFlow5 Ω₁ Ω₂ s y σ)
        (stationaryGen5 Ω₁ Ω₂ y σ) 0 := hgen_T y σ
    have hfn : (fun s => Φ (stationaryFlow5 Ω₁ Ω₂ s (Ψ y)) σ) =
        fun s => stationaryFlow5 Ω₁ Ω₂ s y σ := by
      ext s
      rw [hRes.stationary_equivariant s (Ψ y) (hU2_sub1 (hmΨ_V hy)), hright_V y hy]
    rw [hfn] at hd_lhs
    have heq := hd_lhs.unique hd_rhs
    have hpush_T : pushVecField5 Φ Ψ (stationaryGen5 Ω₁ Ω₂) y σ =
        K y σ + Ω₁ * Z₁ y σ + Ω₂ * Z₂ y σ := by
      dsimp [pushVecField5, K, Z₁, Z₂, stationaryGen5]
      simp only [Fin.sum_univ_five]
      ring
    rw [hpush_T] at heq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  -- Positive proportionality `K y = c • horizonNullGen5 y` (`c > 0`) on `S.horizonSet5`:
  have hK_pos_prop : ∀ y ∈ S.horizonSet5, ∃ c : ℝ, 0 < c ∧ K y = c • horizonNullGen5 y := by
    intro y hy
    let x := Ψ y
    have hx_hor : x ∈ S.horizonSet5 := hRes.horizon_mapsTo_Ψ hy
    have hx1 : x ∈ U₁ := (hU2_sub1 (hH_sub_U2 hx_hor))
    let c : ℝ := pderiv5 0 (fun z => Φ z 0) x
    have hc_pos : 0 < c := hRes.horizon_generator_pos_scale x hx_hor
    refine ⟨c, hc_pos, ?_⟩
    have hconst_t : ∀ t : ℝ, x + t • basisVec5 0 ∈ S.horizonSet5 := by
      intro t
      have hpr : proj4 (x + t • basisVec5 0) = proj4 x := by
        ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
      exact ⟨by rw [hpr]; exact hx_hor.1, by rw [hpr]; exact hx_hor.2⟩
    have hspat : ∀ j : Fin 4,
        pderiv5 0 (fun z => proj5CLM ⟨j.1 + 1, by omega⟩ (Φ z)) x = 0 := by
      intro j
      let μj : Fin 5 := ⟨j.1 + 1, by omega⟩
      have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => proj5CLM μj (Φ z)) U₁ :=
        (proj5CLM μj).contDiff.comp_contDiffOn hRes.smooth_Φ
      have hd1 := hasDerivAt_along_basis5 hOpenU1 hsm hx1 0
      have hfn : (fun t : ℝ => proj5CLM μj (Φ (x + t • basisVec5 0))) =
          fun _ : ℝ => proj4 x j := by
        ext t
        have hfix := hRes.horizon_generator_fixing (x + t • basisVec5 0) (hconst_t t)
        have hpr : proj4 (x + t • basisVec5 0) = proj4 x := by
          ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
        rw [hpr] at hfix
        have hi := congr_arg (fun v : Vec4 => v j) hfix
        fin_cases j <;> simpa [μj, proj4, mkVec4, proj5CLM] using hi
      rw [hfn] at hd1
      exact hd1.unique (hasDerivAt_const 0 (proj4 x j))
    ext σ
    have hKy : K y σ = pderiv5 0 (fun z => proj5CLM σ (Φ z)) x := by
      dsimp [K, pushVecField5, horizonNullGen5]
      simp [basisVec5, EuclideanSpace.single]
      rfl
    rw [hKy]
    fin_cases σ
    · simp [c, proj5CLM, horizonNullGen5, basisVec5, EuclideanSpace.single]
    · simpa [horizonNullGen5, basisVec5, EuclideanSpace.single] using hspat 0
    · simpa [horizonNullGen5, basisVec5, EuclideanSpace.single] using hspat 1
    · simpa [horizonNullGen5, basisVec5, EuclideanSpace.single] using hspat 2
    · simpa [horizonNullGen5, basisVec5, EuclideanSpace.single] using hspat 3
  -- Faithfulness of `T²` on `S.horizonSet5`:
  have hT2_faithful :
      ∀ θ₁ ∈ Ico (0 : ℝ) (2 * Real.pi), ∀ θ₂ ∈ Ico (0 : ℝ) (2 * Real.pi),
        (θ₁ ≠ 0 ∨ θ₂ ≠ 0) → ∃ y ∈ S.horizonSet5, ΦZ₁ θ₁ (ΦZ₂ θ₂ y) ≠ y := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne
    obtain ⟨q, hq_mem, hq_r0, hq12, hq34⟩ := S.principal_orbit_exists
    let x := embed4_5 0 q
    have hx_hor : x ∈ S.horizonSet5 := by
      simpa [x, CompactT2HorizonShell3.horizonSet5] using ⟨hq_mem, hq_r0⟩
    let y := Φ x
    have hy_hor : y ∈ S.horizonSet5 := hRes.horizon_mapsTo_Φ hx_hor
    refine ⟨y, hy_hor, ?_⟩
    intro heq
    have hΨx : Ψ y = x := hleft_V x (hH_sub_U2 hx_hor)
    have hcomb : ΦZ₁ θ₁ (ΦZ₂ θ₂ y) = Φ (rotT2_5 θ₁ θ₂ x) := by
      dsimp [ΦZ₁, ΦZ₂]
      rw [hΨx, hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ₂ (hH_sub_U2 hx_hor)),
          ← rotT2_5_add]
      simp
    rw [hcomb] at heq
    have hrot_eq : rotT2_5 θ₁ θ₂ x = x := by
      have h1 := congr_arg Ψ heq
      rwa [hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ θ₁ θ₂ (hH_sub_U2 hx_hor)), hΨx] at h1
    have hq_rot : rotT2_4 θ₁ θ₂ q = q := by
      simpa [x, rotT2_5, proj4_embed4_5] using congr_arg proj4 hrot_eq
    have h0 := congr_arg (fun v : Vec4 => v 0) hq_rot
    have h1 := congr_arg (fun v : Vec4 => v 1) hq_rot
    have h2 := congr_arg (fun v : Vec4 => v 2) hq_rot
    have h3 := congr_arg (fun v : Vec4 => v 3) hq_rot
    simp only [rotT2_4, mkVec4, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3
    have hsq1 :
        ((Real.cos θ₁ - 1) ^ 2 + (Real.sin θ₁) ^ 2) * ((q 0) ^ 2 + (q 1) ^ 2) = 0 := by
      have e0 : (Real.cos θ₁ - 1) * q 0 - Real.sin θ₁ * q 1 = 0 := by linarith
      have e1 : Real.sin θ₁ * q 0 + (Real.cos θ₁ - 1) * q 1 = 0 := by linarith
      linear_combination ((Real.cos θ₁ - 1) * q 0 - Real.sin θ₁ * q 1) * e0 +
        (Real.sin θ₁ * q 0 + (Real.cos θ₁ - 1) * q 1) * e1
    have hsq2 :
        ((Real.cos θ₂ - 1) ^ 2 + (Real.sin θ₂) ^ 2) * ((q 2) ^ 2 + (q 3) ^ 2) = 0 := by
      have e2 : (Real.cos θ₂ - 1) * q 2 - Real.sin θ₂ * q 3 = 0 := by linarith
      have e3 : Real.sin θ₂ * q 2 + (Real.cos θ₂ - 1) * q 3 = 0 := by linarith
      linear_combination ((Real.cos θ₂ - 1) * q 2 - Real.sin θ₂ * q 3) * e2 +
        (Real.sin θ₂ * q 2 + (Real.cos θ₂ - 1) * q 3) * e3
    have hz1 := (mul_eq_zero.mp hsq1).resolve_right (ne_of_gt hq12)
    have hz2 := (mul_eq_zero.mp hsq2).resolve_right (ne_of_gt hq34)
    have hc1 : Real.cos θ₁ = 1 := by
      have : (Real.cos θ₁ - 1) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (Real.sin θ₁)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp this]
    have hc2 : Real.cos θ₂ = 1 := by
      have : (Real.cos θ₂ - 1) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (Real.sin θ₂)]) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp this]
    have hcos_one_iff : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), Real.cos θ = 1 → θ = 0 := by
      intro θ hθ hc
      by_contra hθ0
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
      have hhalf_pos : 0 < θ / 2 := half_pos hθ_pos
      have hhalf_lt : θ / 2 < Real.pi := by linarith [hθ.2]
      have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
      have hcd : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have h2 : θ = 2 * (θ / 2) := by ring
        conv_lhs => rw [h2, Real.cos_two_mul', Real.cos_sq']
        ring
      nlinarith [sq_pos_of_pos hsin_pos, hc, hcd]
    exact hne.elim (fun h1 => h1 (hcos_one_iff θ₁ hθ₁ hc1))
      (fun h2 => h2 (hcos_one_iff θ₂ hθ₂ hc2))
  -- Killing norm identity `killingNorm5 K g y = gRes (Ψ y) 0 0` on `V`:
  have hJΨ_K : ∀ y ∈ V, ∀ α : Fin 5,
      (∑ σ : Fin 5, jacobianMat5 Ψ y α σ * K y σ) = (if α = 0 then 1 else 0) := by
    intro y hy α
    have hx1 : Ψ y ∈ U₁ := hU2_sub1 (hmΨ_V hy)
    have hmul := hJ_ΨΦ (Ψ y) hx1
    rw [hright_V y hy] at hmul
    have hentry := congr_fun (congr_fun hmul α) 0
    rw [Matrix.mul_apply] at hentry
    have hKy : ∀ σ : Fin 5, K y σ = jacobianMat5 Φ (Ψ y) σ 0 := by
      intro σ; dsimp [K, pushVecField5, horizonNullGen5]
      simp [basisVec5, EuclideanSpace.single]
    simp_rw [hKy]
    simpa [Matrix.one_apply] using hentry
  have hkn_eq : ∀ y ∈ V, killingNorm5 K g y = gRes (Ψ y) 0 0 := by
    intro y hy
    unfold killingNorm5 quadForm5 bilinForm5
    rw [hg_eq_pb y hy.1]
    have hrew : (∑ μ : Fin 5, ∑ ν : Fin 5,
        ((jacobianMat5 Ψ y).transpose * gRes (Ψ y) * jacobianMat5 Ψ y) μ ν * K y μ * K y ν) =
        ∑ α : Fin 5, ∑ β : Fin 5,
          gRes (Ψ y) α β * (∑ μ : Fin 5, jacobianMat5 Ψ y α μ * K y μ) *
            (∑ ν : Fin 5, jacobianMat5 Ψ y β ν * K y ν) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
      ring
    rw [hrew]
    simp_rw [hJΨ_K y hy]
    simp
  have hDegH : IsDegenerateKillingHorizon5 g K V S.horizonSet5 :=
    isDegenerateKillingHorizon5_of_reslicing_pushforward D hRes
      hOpenV hV_sub_U hV_sub_dom hH_sub_V hmΨ_V hright_V hΨ_V
      hg_V_sm hgRes_U2_sm hg_eq_pb hK_sm hKill_K hK_pos_prop hJΨ_K hkn_eq
  -- Assemble `IsEffectivePeriodicKillingFlow5` for `(Z₁, ΦZ₁)` and `(Z₂, ΦZ₂)`:
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hcos2pi : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hrot2pi_1 : ∀ x : Vec5, rotT2_5 (2 * Real.pi) 0 x = x := by
    intro x; ext σ
    fin_cases σ <;> simp [rotT2_5, rotT2_4, embed4_5, proj4, mkVec4, hsin2pi, hcos2pi]
  have hrot2pi_2 : ∀ x : Vec5, rotT2_5 0 (2 * Real.pi) x = x := by
    intro x; ext σ
    fin_cases σ <;> simp [rotT2_5, rotT2_4, embed4_5, proj4, mkVec4, hsin2pi, hcos2pi]
  have hEff1 : IsEffectivePeriodicKillingFlow5 g
      (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z₁ ΦZ₁ V S.horizonSet5 :=
    { isOpen_domain := hOpenV
      horizon_subset := hH_sub_V
      stationary_invariant := hstat_V
      smooth_Z := hZ1_sm
      killing_Z := hKill_Z1
      smooth_flow_Z := hΦZ1_sm
      flow_mapsTo := hΦZ1_maps
      horizon_mapsTo := fun θ _ hy =>
        hRes.horizon_mapsTo_Φ (mapsTo_rotT2_5_horizonSet5 S θ 0 (hRes.horizon_mapsTo_Ψ hy))
      flow_zero := hΦZ1_zero
      flow_add := fun θ₁ θ₂ y hy => by
        dsimp [ΦZ₁]
        rw [hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ θ₂ 0 (hmΨ_V hy)),
            ← rotT2_5_add, add_zero]
      flow_period_two_pi := fun y hy => by
        dsimp [ΦZ₁]; rw [hrot2pi_1]; exact hright_V y hy
      flow_effective_on_horizon := fun θ hθ => by
        obtain ⟨y, hy, hne⟩ := hT2_faithful θ ⟨hθ.1.le, hθ.2⟩ 0
          ⟨le_refl 0, Real.two_pi_pos⟩ (Or.inl hθ.1.ne')
        refine ⟨y, hy, ?_⟩
        have h0 : ΦZ₂ 0 y = y := hΦZ2_zero y (hH_sub_V hy)
        rwa [h0] at hne
      flow_isometry := hiso_ΦZ1
      flow_generator := hgen_Z1
      commutes_with_T := hbr_T_Z1
      flows_commute := hcomm_T_Z1 }
  have hEff2 : IsEffectivePeriodicKillingFlow5 g
      (stationaryGen5 Ω₁ Ω₂) (stationaryFlow5 Ω₁ Ω₂) Z₂ ΦZ₂ V S.horizonSet5 :=
    { isOpen_domain := hOpenV
      horizon_subset := hH_sub_V
      stationary_invariant := hstat_V
      smooth_Z := hZ2_sm
      killing_Z := hKill_Z2
      smooth_flow_Z := hΦZ2_sm
      flow_mapsTo := hΦZ2_maps
      horizon_mapsTo := fun θ _ hy =>
        hRes.horizon_mapsTo_Φ (mapsTo_rotT2_5_horizonSet5 S 0 θ (hRes.horizon_mapsTo_Ψ hy))
      flow_zero := hΦZ2_zero
      flow_add := fun θ₁ θ₂ y hy => by
        dsimp [ΦZ₂]
        rw [hleft_V _ (mapsTo_rotT2_5_subcollarDomain5 S r₂ 0 θ₂ (hmΨ_V hy)),
            ← rotT2_5_add, add_zero]
      flow_period_two_pi := fun y hy => by
        dsimp [ΦZ₂]; rw [hrot2pi_2]; exact hright_V y hy
      flow_effective_on_horizon := fun θ hθ => by
        obtain ⟨y, hy, hne⟩ := hT2_faithful 0 ⟨le_refl 0, Real.two_pi_pos⟩ θ
          ⟨hθ.1.le, hθ.2⟩ (Or.inr hθ.1.ne')
        refine ⟨y, hy, ?_⟩
        have h0 : ΦZ₁ 0 (ΦZ₂ θ y) = ΦZ₂ θ y :=
          hΦZ1_zero (ΦZ₂ θ y) (hΦZ2_maps θ (hH_sub_V hy))
        rwa [h0] at hne
      flow_isometry := hiso_ΦZ2
      flow_generator := hgen_Z2
      commutes_with_T := hbr_T_Z2
      flows_commute := hcomm_T_Z2 }
  exact ⟨V, K, Z₁, Z₂, ΦZ₁, ΦZ₂,
    hV_sub_dom, hH_sub_V, hstat_V, hK_pos_prop, hDegH, hEff1, hEff2,
    hcomm_Z1_Z2, hT2_faithful,
    fun y hy => ⟨hbr_Z1_Z2 y hy, hbr_K_Z1 y hy, hbr_K_Z2 y hy, hK_decomp y hy⟩⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
