/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetsAndCalibration
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-!
# Shared subcollar geometry and torus rotation calculus

The retained definitions and identities describe the actual subcollar,
the torus generators and their linear flows, Lie derivatives,
Killing-field/rotation identities and the irrational Kronecker
promotion used by the original-metric pushforward proof. The final
geometric Claim 2 is proved in NativeHawkingClaim2Packaging5 and
UnadaptedRigidityPushforward5, including its joint commutation and
faithfulness clauses. No independent rational-resonance exit theorem
is asserted here.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Subcollar `U(S, r₁) = {x ∈ S.collarDomain5 | |S.r_fn (proj4 x)| < r₁}` around `S.horizonSet5`. -/
def subcollarDomain5 (S : CompactT2HorizonShell3) (r₁ : ℝ) : Set Vec5 :=
  S.collarDomain5 ∩ {x : Vec5 | |S.r_fn (proj4 x)| < r₁}

/-- Linear combination `c₁ • Z₁ + c₂ • Z₂` of the two canonical `T²` generators on `ℝ⁵`. -/
def torusLinGen5 (c₁ c₂ : ℝ) (x : Vec5) : Vec5 :=
  c₁ • torusGen1_5 x + c₂ • torusGen2_5 x

/-- Linear `1`-parameter rotation flow `θ ↦ rotT2_5 (c₁ * θ) (c₂ * θ)` on `ℝ⁵`. -/
def torusLinFlow5 (c₁ c₂ : ℝ) (θ : ℝ) (x : Vec5) : Vec5 :=
  rotT2_5 (c₁ * θ) (c₂ * θ) x

lemma isOpen_subcollarDomain5 (S : CompactT2HorizonShell3) (r₁ : ℝ) :
    IsOpen (subcollarDomain5 S r₁) := by
  have hr_cont : ContinuousOn (fun x : Vec5 => |S.r_fn (proj4 x)|) S.collarDomain5 :=
    continuous_abs.comp_continuousOn
      (S.smooth_r.continuousOn.comp contDiff_proj4.continuous.continuousOn fun _ hx => hx)
  exact hr_cont.isOpen_inter_preimage S.isOpen_collarDomain5 isOpen_Iio

lemma horizonSet5_subset_subcollarDomain5 (S : CompactT2HorizonShell3) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    S.horizonSet5 ⊆ subcollarDomain5 S r₁ := by
  intro x ⟨hx, hr0⟩
  refine ⟨hx, ?_⟩
  change |S.r_fn (proj4 x)| < r₁
  rw [hr0, abs_zero]; exact hr₁

lemma mapsTo_rotT2_5_subcollarDomain5 (S : CompactT2HorizonShell3) (r₁ ψ₁ ψ₂ : ℝ) :
    MapsTo (rotT2_5 ψ₁ ψ₂) (subcollarDomain5 S r₁) (subcollarDomain5 S r₁) := by
  intro x ⟨hx, hxr⟩
  have hproj : proj4 (rotT2_5 ψ₁ ψ₂ x) = rotT2_4 ψ₁ ψ₂ (proj4 x) := by
    simp [rotT2_5, proj4_embed4_5]
  refine ⟨?_, ?_⟩
  · show proj4 (rotT2_5 ψ₁ ψ₂ x) ∈ S.U_shell
    rw [hproj]; exact S.rot_invariant_shell ψ₁ ψ₂ hx
  · change |S.r_fn (proj4 (rotT2_5 ψ₁ ψ₂ x))| < r₁
    rw [hproj, S.rot_invariant_r ψ₁ ψ₂ (proj4 x) hx]; exact hxr

lemma mapsTo_rotT2_5_horizonSet5 (S : CompactT2HorizonShell3) (ψ₁ ψ₂ : ℝ) :
    MapsTo (rotT2_5 ψ₁ ψ₂) S.horizonSet5 S.horizonSet5 := by
  intro x ⟨hx, hxr⟩
  have hproj : proj4 (rotT2_5 ψ₁ ψ₂ x) = rotT2_4 ψ₁ ψ₂ (proj4 x) := by
    simp [rotT2_5, proj4_embed4_5]
  refine ⟨?_, ?_⟩
  · show proj4 (rotT2_5 ψ₁ ψ₂ x) ∈ S.U_shell
    rw [hproj]; exact S.rot_invariant_shell ψ₁ ψ₂ hx
  · rw [hproj, S.rot_invariant_r ψ₁ ψ₂ (proj4 x) hx]; exact hxr

lemma mapsTo_stationaryFlow5_subcollarDomain5 (S : CompactT2HorizonShell3)
    (r₁ Ω₁ Ω₂ s : ℝ) :
    MapsTo (stationaryFlow5 Ω₁ Ω₂ s) (subcollarDomain5 S r₁) (subcollarDomain5 S r₁) := by
  intro x ⟨hx, hxr⟩
  have hproj : proj4 (stationaryFlow5 Ω₁ Ω₂ s x) = rotT2_4 (s * Ω₁) (s * Ω₂) (proj4 x) := by
    simp [stationaryFlow5, proj4_embed4_5]
  refine ⟨?_, ?_⟩
  · show proj4 (stationaryFlow5 Ω₁ Ω₂ s x) ∈ S.U_shell
    rw [hproj]; exact S.rot_invariant_shell _ _ hx
  · change |S.r_fn (proj4 (stationaryFlow5 Ω₁ Ω₂ s x))| < r₁
    rw [hproj, S.rot_invariant_r _ _ (proj4 x) hx]; exact hxr

lemma contDiff_torusLinGen5 (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (torusLinGen5 c₁ c₂) := by
  let e5 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => fun μ : Fin 5 => torusLinGen5 c₁ c₂ x μ) := by
    rw [contDiff_pi]
    intro μ
    fin_cases μ
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 0)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 0) = fun _ => 0 := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5]
      rw [hfn]; exact contDiff_const
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 1)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 1) = fun x => -c₁ * proj5CLM 2 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 2).contDiff
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 2)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 2) = fun x => c₁ * proj5CLM 1 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 1).contDiff
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 3)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 3) = fun x => -c₂ * proj5CLM 4 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 4).contDiff
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => torusLinGen5 c₁ c₂ x 4)
      have hfn : (fun x : Vec5 => torusLinGen5 c₁ c₂ x 4) = fun x => c₂ * proj5CLM 3 x := by
        ext x; simp [torusLinGen5, torusGen1_5, torusGen2_5, proj5CLM]
      rw [hfn]; exact contDiff_const.mul (proj5CLM 3).contDiff
  exact e5.symm.contDiff.comp hpi

lemma lieDerivMetric5_stationaryGen5_split (Ω₁ Ω₂ : ℝ) (g : Sym2Field5) (x : Vec5)
    (μ ν : Fin 5) :
    lieDerivMetric5 (stationaryGen5 Ω₁ Ω₂) g x μ ν =
      pderiv5 0 (fun z => g z μ ν) x + lieDerivMetric5 (torusLinGen5 Ω₁ Ω₂) g x μ ν := by
  have hdiff_tor : ∀ σ : Fin 5, DifferentiableAt ℝ (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x :=
    fun σ => ((proj5CLM σ).contDiff.comp (contDiff_torusLinGen5 Ω₁ Ω₂)).contDiffAt.differentiableAt (by simp)
  have hpT : ∀ (α σ : Fin 5),
      pderiv5 α (fun z => stationaryGen5 Ω₁ Ω₂ z σ) x =
        pderiv5 α (fun z => torusLinGen5 Ω₁ Ω₂ z σ) x := by
    intro α σ
    have hfn : (fun z : Vec5 => stationaryGen5 Ω₁ Ω₂ z σ) =
        fun z => torusLinGen5 Ω₁ Ω₂ z σ + basisVec5 0 σ := by
      ext z; simp [stationaryGen5, horizonNullGen5, torusLinGen5]; ring
    unfold pderiv5
    rw [hfn, Coordinate.partialAlong_add basisVec5 (hdiff_tor σ) (differentiableAt_const (basisVec5 0 σ)) α,
        Coordinate.partialAlong_const, add_zero]
  have hT_apply : ∀ σ : Fin 5,
      stationaryGen5 Ω₁ Ω₂ x σ = horizonNullGen5 x σ + torusLinGen5 Ω₁ Ω₂ x σ := by
    intro σ; simp [stationaryGen5, torusLinGen5, add_assoc]
  unfold lieDerivMetric5
  simp only [hpT, hT_apply, add_mul, Finset.sum_add_distrib]
  have hK0 : (∑ σ : Fin 5, horizonNullGen5 x σ * pderiv5 σ (fun z => g z μ ν) x) =
      pderiv5 0 (fun z => g z μ ν) x := by
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single]
  rw [hK0]
  ring

lemma contDiff_uncurry_torusLinFlow5 (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (torusLinFlow5 c₁ c₂)) := by
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec5 => (c₁ * p.1, (c₂ * p.1, p.2))) :=
    (contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  exact contDiff_rotT2_5.comp harg

lemma hasDerivAt_torusLinFlow5_zero (c₁ c₂ : ℝ) (y : Vec5) (σ : Fin 5) :
    HasDerivAt (fun θ => torusLinFlow5 c₁ c₂ θ y σ) (torusLinGen5 c₁ c₂ y σ) 0 := by
  have hcos : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.cos (c * h)) 0 0 := fun c => by
    have h1 := (Real.hasDerivAt_cos (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  have hsin : ∀ c : ℝ, HasDerivAt (fun h : ℝ => Real.sin (c * h)) c 0 := fun c => by
    have h1 := (Real.hasDerivAt_sin (c * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul c)
    convert h1 using 1
    · ext h; rfl
    · simp
  fin_cases σ
  · change HasDerivAt (fun _ : ℝ => y 0) (c₁ * 0 + c₂ * 0) 0
    simpa using hasDerivAt_const (0 : ℝ) (y 0)
  · change HasDerivAt (fun h : ℝ => Real.cos (c₁ * h) * y 1 - Real.sin (c₁ * h) * y 2)
      (c₁ * (-y 2) + c₂ * 0) 0
    convert ((hcos c₁).mul_const (y 1)).sub ((hsin c₁).mul_const (y 2)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.sin (c₁ * h) * y 1 + Real.cos (c₁ * h) * y 2)
      (c₁ * (y 1) + c₂ * 0) 0
    convert ((hsin c₁).mul_const (y 1)).add ((hcos c₁).mul_const (y 2)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.cos (c₂ * h) * y 3 - Real.sin (c₂ * h) * y 4)
      (c₁ * 0 + c₂ * (-y 4)) 0
    convert ((hcos c₂).mul_const (y 3)).sub ((hsin c₂).mul_const (y 4)) using 1; ring
  · change HasDerivAt (fun h : ℝ => Real.sin (c₂ * h) * y 3 + Real.cos (c₂ * h) * y 4)
      (c₁ * 0 + c₂ * (y 3)) 0
    convert ((hsin c₂).mul_const (y 3)).add ((hcos c₂).mul_const (y 4)) using 1; ring

lemma pullbackSym2_5_torusLinFlow5_eq_of_isKilling
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (c₁ c₂ : ℝ)
    (hmaps : ∀ θ : ℝ, MapsTo (torusLinFlow5 c₁ c₂ θ) U U)
    (hKill : IsKillingField5 (torusLinGen5 c₁ c₂) g U) :
    ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x = g x := by
  refine pullbackSym2_5_eq_of_isKillingField5 hOpen hg
    (fun θ => ((contDiff_uncurry_torusLinFlow5 c₁ c₂).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn)
    hmaps
    (fun x _ => by simp [torusLinFlow5, rotT2_5_zero])
    (fun s₁ s₂ x => by
      simp only [torusLinFlow5, mul_add]
      exact rotT2_5_add (c₁ * s₁) (c₂ * s₁) (c₁ * s₂) (c₂ * s₂) x)
    (fun y _ σ => hasDerivAt_torusLinFlow5_zero c₁ c₂ y σ)
    (fun y _ σ α => hasDerivAt_jacobian_rotT2_5_zero c₁ c₂ y σ α)
    hKill

lemma isKillingField5_torusLinGen5_of_pullback
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (c₁ c₂ : ℝ)
    (hpb : ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x = g x) :
    IsKillingField5 (torusLinGen5 c₁ c₂) g U := by
  intro x hx μ ν
  have hJ0 : jacobianMat5 (torusLinFlow5 c₁ c₂ 0) x = 1 := by
    ext σ α
    change jacobianMat5 (rotT2_5 (c₁ * 0) (c₂ * 0)) x σ α = (1 : Matrix (Fin 5) (Fin 5) ℝ) σ α
    rw [jacobianMat5_rotT2_5_eq]
    fin_cases σ <;> fin_cases α <;> simp
  have hΦ0 : torusLinFlow5 c₁ c₂ 0 x = x := by simp [torusLinFlow5, rotT2_5_zero]
  have hγ_d : HasDerivAt (fun θ : ℝ => torusLinFlow5 c₁ c₂ θ x) (torusLinGen5 c₁ c₂ x) 0 :=
    hasDerivAt_vec5_of_coords fun σ => hasDerivAt_torusLinFlow5_zero c₁ c₂ x σ
  have hg_d : ∀ α β : Fin 5,
      HasDerivAt (fun θ : ℝ => g (torusLinFlow5 c₁ c₂ θ x) α β)
        (∑ σ : Fin 5, torusLinGen5 c₁ c₂ x σ * pderiv5 σ (fun z => g z α β) x) 0 := by
    intro α β
    have hdf : DifferentiableAt ℝ (fun z => g z α β) (torusLinFlow5 c₁ c₂ 0 x) := by
      rw [hΦ0]; exact ((hg α β).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec5 (γ := fun θ : ℝ => torusLinFlow5 c₁ c₂ θ x) hdf hγ_d
    rwa [hΦ0] at hc
  have hJ_d : ∀ α β : Fin 5,
      HasDerivAt (fun θ : ℝ => jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α β)
        (pderiv5 β (fun z => torusLinGen5 c₁ c₂ z α) x) 0 :=
    fun α β => hasDerivAt_jacobian_rotT2_5_zero c₁ c₂ x α β
  have hpb_entry : ∀ θ : ℝ,
      pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν =
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (torusLinFlow5 c₁ c₂ θ x) α β *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α μ *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x β ν := fun θ =>
    Coordinate.pullback_entry (g (torusLinFlow5 c₁ c₂ θ x))
      (jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x) μ ν
  have hd_lhs : HasDerivAt (fun θ : ℝ => pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν) 0 0 := by
    have hfn : (fun θ : ℝ => pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν) = fun _ => g x μ ν := by
      ext θ; exact congr_fun (congr_fun (hpb θ x hx) μ) ν
    rw [hfn]; exact hasDerivAt_const 0 (g x μ ν)
  have hd_rhs : HasDerivAt
      (fun θ : ℝ =>
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (torusLinFlow5 c₁ c₂ θ x) α β *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α μ *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x β ν)
      (lieDerivMetric5 (torusLinGen5 c₁ c₂) g x μ ν) 0 := by
    have hd_sum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun α _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun β _ =>
        ((hg_d α β).mul (hJ_d α μ)).mul (hJ_d β ν)
    refine hd_sum.congr_deriv ?_
    have hJ0_entry : ∀ α β : Fin 5,
        jacobianMat5 (torusLinFlow5 c₁ c₂ 0) x α β = if α = β then 1 else 0 := by
      intro α β; rw [hJ0]; rfl
    simp_rw [Pi.mul_apply, hΦ0, hJ0_entry]
    let Dg : Fin 5 → Fin 5 → ℝ := fun α β =>
      ∑ σ : Fin 5, torusLinGen5 c₁ c₂ x σ * pderiv5 σ (fun z => g z α β) x
    let DJ : Fin 5 → Fin 5 → ℝ := fun α β =>
      pderiv5 β (fun z => torusLinGen5 c₁ c₂ z α) x
    change (∑ α : Fin 5, ∑ β : Fin 5,
        ((Dg α β * (if α = μ then 1 else 0) + g x α β * DJ α μ) * (if β = ν then 1 else 0) +
          g x α β * (if α = μ then 1 else 0) * DJ β ν)) =
      Dg μ ν + (∑ σ : Fin 5, g x σ ν * DJ σ μ) + (∑ σ : Fin 5, g x μ σ * DJ σ ν)
    have hinner : ∀ α : Fin 5,
        (∑ β : Fin 5,
          ((Dg α β * (if α = μ then 1 else 0) + g x α β * DJ α μ) * (if β = ν then 1 else 0) +
            g x α β * (if α = μ then 1 else 0) * DJ β ν)) =
          Dg α ν * (if α = μ then 1 else 0) + g x α ν * DJ α μ +
            (if α = μ then 1 else 0) * ∑ β : Fin 5, g x α β * DJ β ν := by
      intro α
      rw [Finset.sum_add_distrib]
      have h1 : (∑ β : Fin 5,
          (Dg α β * (if α = μ then 1 else 0) + g x α β * DJ α μ) * (if β = ν then 1 else 0)) =
          Dg α ν * (if α = μ then 1 else 0) + g x α ν * DJ α μ := by
        simp
      have h2 : (∑ β : Fin 5, g x α β * (if α = μ then 1 else 0) * DJ β ν) =
          (if α = μ then 1 else 0) * ∑ β : Fin 5, g x α β * DJ β ν := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      rw [h1, h2]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have ha1 : (∑ α : Fin 5, Dg α ν * (if α = μ then 1 else 0)) = Dg μ ν := by simp
    have ha3 : (∑ α : Fin 5, (if α = μ then 1 else 0) * ∑ β : Fin 5, g x α β * DJ β ν) =
        ∑ β : Fin 5, g x μ β * DJ β ν := by simp
    rw [ha1, ha3]
  have hfn_eq :
      (fun θ : ℝ => pullbackSym2_5 (torusLinFlow5 c₁ c₂ θ) g x μ ν) =
      fun θ : ℝ =>
        ∑ α : Fin 5, ∑ β : Fin 5,
          g (torusLinFlow5 c₁ c₂ θ x) α β *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x α μ *
            jacobianMat5 (torusLinFlow5 c₁ c₂ θ) x β ν := funext hpb_entry
  rw [hfn_eq] at hd_lhs
  exact (hd_rhs.unique hd_lhs)

/-- Kronecker `T²` upgrade: when `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)`, `ℒ_{Ω₁ Z₁ + Ω₂ Z₂} g = 0`
on `subcollarDomain5 S r₁` upgrades to `pullbackSym2_5 (rotT2_5 θ₁ θ₂) g x = g x` for all
`(θ₁, θ₂) ∈ ℝ²`, hence **both** `Z₁` and `Z₂` are Killing vector fields on `subcollarDomain5 S r₁`. -/
lemma isKillingField5_torusGen12_of_irrational
    (S : CompactT2HorizonShell3) {g : Sym2Field5} {Ω₁ Ω₂ r₁ : ℝ}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) S.collarDomain5)
    (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁))
    (hKill_s : IsKillingField5 (torusLinGen5 Ω₁ Ω₂) g (subcollarDomain5 S r₁)) :
    IsKillingField5 torusGen1_5 g (subcollarDomain5 S r₁) ∧
    IsKillingField5 torusGen2_5 g (subcollarDomain5 S r₁) := by
  let U := subcollarDomain5 S r₁
  have hOpenU : IsOpen U := isOpen_subcollarDomain5 S r₁
  have hgU : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U :=
    fun μ ν => (hg μ ν).mono fun _ h => h.1
  have horb_pb : ∀ τ : ℝ, ∀ x ∈ U,
      pullbackSym2_5 (rotT2_5 (τ * Ω₁) (τ * Ω₂)) g x = g x := by
    intro τ x hx
    have h := pullbackSym2_5_torusLinFlow5_eq_of_isKilling hOpenU hgU Ω₁ Ω₂
      (fun θ => mapsTo_rotT2_5_subcollarDomain5 S r₁ _ _) hKill_s τ x hx
    have hfn : torusLinFlow5 Ω₁ Ω₂ τ = rotT2_5 (τ * Ω₁) (τ * Ω₂) := by
      ext z σ; simp [torusLinFlow5, mul_comm]
    rwa [hfn] at h
  have hJ_rot : ∀ θ₁ θ₂ : ℝ, ∀ x : Vec5,
      jacobianMat5 (rotT2_5 θ₁ θ₂) x =
        !![1, 0, 0, 0, 0;
           0, Real.cos θ₁, -Real.sin θ₁, 0, 0;
           0, Real.sin θ₁, Real.cos θ₁, 0, 0;
           0, 0, 0, Real.cos θ₂, -Real.sin θ₂;
           0, 0, 0, Real.sin θ₂, Real.cos θ₂] := by
    intro θ₁ θ₂ x
    simpa [mul_one] using jacobianMat5_rotT2_5_eq θ₁ θ₂ 1 x
  have hall_pb : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, pullbackSym2_5 (rotT2_5 θ₁ θ₂) g x = g x := by
    intro θ₁ θ₂ x hx
    ext μ ν
    let f : ℝ → ℝ → ℝ := fun a b => pullbackSym2_5 (rotT2_5 a b) g x μ ν
    have hf_cont : Continuous (Function.uncurry f) := by
      have hrew : Function.uncurry f = fun p : ℝ × ℝ =>
          ∑ α : Fin 5, ∑ β : Fin 5,
            g (rotT2_5 p.1 p.2 x) α β *
              jacobianMat5 (rotT2_5 p.1 p.2) x α μ *
              jacobianMat5 (rotT2_5 p.1 p.2) x β ν := by
        ext ⟨a, b⟩
        exact Coordinate.pullback_entry (g (rotT2_5 a b x)) (jacobianMat5 (rotT2_5 a b) x) μ ν
      rw [hrew]
      have hrot_c : Continuous (fun p : ℝ × ℝ => rotT2_5 p.1 p.2 x) :=
        contDiff_rotT2_5.continuous.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      have hrot_m : ∀ p : ℝ × ℝ, rotT2_5 p.1 p.2 x ∈ U :=
        fun p => mapsTo_rotT2_5_subcollarDomain5 S r₁ p.1 p.2 hx
      have hJ_c : ∀ α γ : Fin 5,
          Continuous (fun p : ℝ × ℝ => jacobianMat5 (rotT2_5 p.1 p.2) x α γ) := by
        intro α γ
        simp_rw [hJ_rot _ _ x]
        fin_cases α <;> fin_cases γ <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
        all_goals
          first
          | exact continuous_const
          | exact Real.continuous_cos.comp continuous_fst
          | exact Real.continuous_sin.comp continuous_fst
          | exact (Real.continuous_sin.comp continuous_fst).neg
          | exact Real.continuous_cos.comp continuous_snd
          | exact Real.continuous_sin.comp continuous_snd
          | exact (Real.continuous_sin.comp continuous_snd).neg
      exact continuous_finsetSum Finset.univ fun α _ =>
        continuous_finsetSum Finset.univ fun β _ =>
          (((hgU α β).continuousOn.comp_continuous hrot_c hrot_m).mul (hJ_c α μ)).mul (hJ_c β ν)
    have hper1 : ∀ a b : ℝ, f (a + 2 * Real.pi) b = f a b := by
      intro a b
      have hr : rotT2_5 (a + 2 * Real.pi) b = rotT2_5 a b := by
        ext z σ
        have h4 : rotT2_4 (a + 2 * Real.pi) b (proj4 z) = rotT2_4 a b (proj4 z) := by
          rw [show b = b + 0 by ring, rotT2_4_add a b (2 * Real.pi) 0,
              rotT2_4_two_pi_left, rotT2_4_zero, add_zero]
        simp [rotT2_5, h4]
      dsimp [f]; rw [hr]
    have hper2 : ∀ a b : ℝ, f a (b + 2 * Real.pi) = f a b := by
      intro a b
      have hr : rotT2_5 a (b + 2 * Real.pi) = rotT2_5 a b := by
        ext z σ
        have h4 : rotT2_4 a (b + 2 * Real.pi) (proj4 z) = rotT2_4 a b (proj4 z) := by
          rw [show a = a + 0 by ring, rotT2_4_add a b 0 (2 * Real.pi),
              rotT2_4_two_pi_right, rotT2_4_zero, add_zero]
        simp [rotT2_5, h4]
      dsimp [f]; rw [hr]
    have hf00 : f 0 0 = g x μ ν := by
      dsimp [f]
      unfold pullbackSym2_5
      rw [hJ_rot 0 0 x, rotT2_5_zero]
      have hI : !![(1 : ℝ), 0, 0, 0, 0;
                   0, Real.cos 0, -Real.sin 0, 0, 0;
                   0, Real.sin 0, Real.cos 0, 0, 0;
                   0, 0, 0, Real.cos 0, -Real.sin 0;
                   0, 0, 0, Real.sin 0, Real.cos 0] = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      rw [hI]
      simp
    have horb : ∀ τ : ℝ, f (τ * Ω₁) (τ * Ω₂) = f 0 0 := fun τ => by
      rw [hf00]; exact congr_fun (congr_fun (horb_pb τ x hx) μ) ν
    have hval := constant_on_torus2_of_orbit_const hΩ₁ hIrr hf_cont hper1 hper2 horb θ₁ θ₂
    rwa [hf00] at hval
  have hK1 := isKillingField5_torusLinGen5_of_pullback hOpenU hgU 1 0 fun θ y hy => by
    have hfn : torusLinFlow5 1 0 θ = rotT2_5 θ 0 := by ext z σ; simp [torusLinFlow5]
    rw [hfn]; exact hall_pb θ 0 y hy
  have hK2 := isKillingField5_torusLinGen5_of_pullback hOpenU hgU 0 1 fun θ y hy => by
    have hfn : torusLinFlow5 0 1 θ = rotT2_5 0 θ := by ext z σ; simp [torusLinFlow5]
    rw [hfn]; exact hall_pb 0 θ y hy
  have hZ1_eq : torusLinGen5 1 0 = torusGen1_5 := by ext z σ; simp [torusLinGen5]
  have hZ2_eq : torusLinGen5 0 1 = torusGen2_5 := by ext z σ; simp [torusLinGen5]
  rw [hZ1_eq] at hK1
  rw [hZ2_eq] at hK2
  exact ⟨hK1, hK2⟩

lemma pderiv5_r_fn_proj4 (S : CompactT2HorizonShell3)
    {x : Vec5} (hx : x ∈ S.collarDomain5) (ν : Fin 5) :
    pderiv5 ν (fun z => S.r_fn (proj4 z)) x = S.radialDir5 x ν := by
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec5 => S.r_fn (proj4 z)) S.collarDomain5 :=
    S.smooth_r.comp contDiff_proj4.contDiffOn fun _ h => h
  fin_cases ν <;> dsimp only
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 0
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 0))) = fun _ => S.r_fn (proj4 x) := by
      ext t
      have hp : proj4 (x + t • basisVec5 0) = proj4 x := by
        ext i; fin_cases i <;> simp [proj4, mkVec4, basisVec5, EuclideanSpace.single]
      rw [hp]
    rw [hfn] at hd1
    simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using
      hd1.unique (hasDerivAt_const 0 (S.r_fn (proj4 x)))
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 1
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 0) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 0) (basisVec4 0) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 1))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 0) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 2
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 1) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 1) (basisVec4 1) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 1)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 2))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 1) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 3
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 2) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 2) (basisVec4 2) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 2)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 3))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 2) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval
  · have hd1 := hasDerivAt_along_basis5 S.isOpen_collarDomain5 hf_sm hx 4
    have hr_diff : DifferentiableAt ℝ S.r_fn (proj4 x + (0 : ℝ) • basisVec4 3) := by
      simpa using (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => proj4 x + t • basisVec4 3) (basisVec4 3) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 3)
      rw [one_smul] at h1
      simpa using h1.const_add (proj4 x)
    have hc := hasDerivAt_comp_vec4 hr_diff hγ
    have hfn : (fun t : ℝ => S.r_fn (proj4 (x + t • basisVec5 4))) =
        fun t => S.r_fn (proj4 x + t • basisVec4 3) := by
      ext t; congr 1; ext i; fin_cases i <;>
        simp [proj4, mkVec4, basisVec5, basisVec4, EuclideanSpace.single]
    rw [hfn] at hd1
    have hval := hd1.unique hc
    simpa [CompactT2HorizonShell3.radialDir5, CompactT2HorizonShell3.gradR4, embed4_5,
      basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hval

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
