/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.Results.DegenerateErgoregionKillingExtension.Calculus4
public import TruthMines.Results.DegenerateErgoregionKillingExtension.TwistPotentialAndCircularity4
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.ClosedQuasiHorizonExclusion

/-!
# Ernst Twist 1-Form, Kostant Wave Equation, and Null-Frame Twist Algebra

1. Transports `ricci4_pullback_on`, `kostant_killing_second_covDeriv4`, `twistDualVec4`,
   `twistOneForm4`, `pderiv4_twistOneForm4_comm_of_vacuum`, and `sum_leviCivita4_mul_four_eq_det`
   to `Vec4 = EuclideanSpace ℝ (Fin 4)`.
2. Establishes the 4D pure-vacuum stationary Killing wave equation
   `□_g (g(T, T)) = 2 ∑_{a,b,c,d} g^{ab} g^{cd} F_{bc} F_{ad}` (`F_{ab} = (D_a T♭)_b`) and the
   exact null-adapted frame twist contraction formulas
   `Eᵀ ω = (0, -2 F_{23}, X_3 - 2 X F_{13}, -X_2 + 2 X F_{12})`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Matrix Metric Set
open scoped ContDiff Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-! ### 1. Metric-Lowered Covectors, `toLeg4` Transport, and Vacuum Twist / Ricci Pullback -/

/-- Metric-lowered 1-form `(X♭)_α(x) = ∑_μ g_{αμ}(x) X^μ(x)`. -/
def covectorLower4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  ∑ μ : Fin 4, g x α μ * X x μ

/-- Covariant derivative `(D_γ X♭)_δ(x) = ∂_γ (X♭)_δ(x) - ∑_σ Γ^σ_{γδ}(x) (X♭)_σ(x)`. -/
def covDerivCovec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (γ δ : Fin 4) : ℝ :=
  pderiv4 γ (fun y => covectorLower4 g X y δ) x -
    ∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ

/-- Scalar wave operator (d'Alembertian) `□_g f(x) = ∑_{a, b} g^{ab}(x) (D_a df)_b(x)`. -/
def dAlembertian4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, (g x)⁻¹ a b *
    (pderiv4 a (pderiv4 b f) x - ∑ σ : Fin 4, christoffel4 g x σ a b * pderiv4 σ f x)

abbrev LegVec4 : Type := TruthMines.DegenerateErgoregionKillingExtension.Vec4
abbrev LegVec3 : Type := TruthMines.DegenerateErgoregionKillingExtension.Vec3
abbrev LegSym2Field4 : Type := TruthMines.DegenerateErgoregionKillingExtension.Sym2Field4
abbrev LegVecField4 : Type := TruthMines.DegenerateErgoregionKillingExtension.VecField4

def toLeg4 : Vec4 ≃L[ℝ] LegVec4 :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv

def toLeg3 : Vec3 ≃L[ℝ] LegVec3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv

@[simp] lemma toLeg4_apply (x : Vec4) (μ : Fin 4) : toLeg4 x μ = x μ := rfl
@[simp] lemma toLeg4_symm_apply (y : LegVec4) (μ : Fin 4) : toLeg4.symm y μ = y μ := rfl
@[simp] lemma toLeg3_apply (q : Vec3) (i : Fin 3) : toLeg3 q i = q i := rfl
@[simp] lemma toLeg3_symm_apply (u : LegVec3) (i : Fin 3) : toLeg3.symm u i = u i := rfl

lemma toLeg4_basisVec4 (μ : Fin 4) :
    toLeg4 (basisVec4 μ) = TruthMines.DegenerateErgoregionKillingExtension.basisVec4 μ := by
  ext ν
  change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
  simp [Pi.single_apply]

def toLegMetric4 (g : Sym2Field4) : LegSym2Field4 :=
  fun y => g (toLeg4.symm y)

def toLegVecField4 (X : VecField4) : LegVecField4 :=
  fun y => toLeg4 (X (toLeg4.symm y))

lemma leg_pderiv4_comp (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => f (toLeg4.symm y))
      (toLeg4 x) = pderiv4 μ f x := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv4 pderiv4
  by_cases hdf : DifferentiableAt ℝ f x
  · have hcomp : HasFDerivAt (fun y : LegVec4 => f (toLeg4.symm y))
        ((fderiv ℝ f x).comp toLeg4.symm.toContinuousLinearMap) (toLeg4 x) := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (toLeg4.symm (toLeg4 x)) := by
        simpa using hdf.hasFDerivAt
      exact h1.comp (toLeg4 x) toLeg4.symm.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← toLeg4_basisVec4 μ]
    simp
  · have hnot : ¬ DifferentiableAt ℝ (fun y : LegVec4 => f (toLeg4.symm y)) (toLeg4 x) := by
      intro hd; apply hdf
      have h2 := hd.comp x toLeg4.differentiableAt
      convert h2 using 1
      funext z; simp [Function.comp]
    rw [fderiv_zero_of_not_differentiableAt hdf, fderiv_zero_of_not_differentiableAt hnot]
    simp

lemma leg_bilinForm4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 M (toLeg4 u) (toLeg4 v) =
      bilinForm4 M u v := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 bilinForm4
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [toLeg4_apply]; ring

lemma leg_quadForm4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.quadForm4 M (toLeg4 v) = quadForm4 M v :=
  leg_bilinForm4_eq M v v

lemma leg_christoffel4_eq (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.christoffel4 (toLegMetric4 g) (toLeg4 x)
      σ μ ν = christoffel4 g x σ μ ν := by
  have hp : ∀ (a b c : Fin 4),
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 a
        (fun y => toLegMetric4 g y b c) (toLeg4 x) =
      pderiv4 a (fun z => g z b c) x :=
    fun a b c => leg_pderiv4_comp a (fun z => g z b c) x
  have hinv : (toLegMetric4 g (toLeg4 x))⁻¹ = (g x)⁻¹ := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
  unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel4 christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
  rw [hinv]; congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hp μ ν ρ, hp ν μ ρ, hp ρ μ ν]

lemma leg_riemann4_eq (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.riemann4 (toLegMetric4 g) (toLeg4 x)
      σ ρ μ ν = riemann4 g x σ ρ μ ν := by
  have hchr : ∀ (a b c : Fin 4),
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.christoffel4 (toLegMetric4 g) y a b c) =
      (fun y : LegVec4 => christoffel4 g (toLeg4.symm y) a b c) := by
    intro a b c; funext y; simpa using leg_christoffel4_eq g (toLeg4.symm y) a b c
  unfold TruthMines.DegenerateErgoregionKillingExtension.riemann4 riemann4 TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann
  rw [hchr σ ν ρ, hchr σ μ ρ,
    leg_pderiv4_comp μ (fun z => christoffel4 g z σ ν ρ) x,
    leg_pderiv4_comp ν (fun z => christoffel4 g z σ μ ρ) x]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [leg_christoffel4_eq, leg_christoffel4_eq, leg_christoffel4_eq, leg_christoffel4_eq]

lemma leg_ricci4_eq (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.ricci4 (toLegMetric4 g) (toLeg4 x) μ ν =
      ricci4 g x μ ν := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.ricci4 ricci4 TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
  exact Finset.sum_congr rfl fun σ _ => leg_riemann4_eq g x σ μ σ ν

lemma leg_lieDerivMetric4_eq (X : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.lieDerivMetric4
      (toLegVecField4 X) (toLegMetric4 g) (toLeg4 x) μ ν =
      lieDerivMetric4 X g x μ ν := by
  have hgx : toLegMetric4 g (toLeg4 x) = g x := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
  have hxX : ∀ ρ : Fin 4, toLegVecField4 X (toLeg4 x) ρ = X x ρ := by
    intro ρ; dsimp [toLegVecField4]; rw [toLeg4.symm_apply_apply]
  unfold TruthMines.DegenerateErgoregionKillingExtension.lieDerivMetric4 lieDerivMetric4
  rw [hgx]; congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      have hdg : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ρ
          (fun y => toLegMetric4 g y μ ν) (toLeg4 x) = pderiv4 ρ (fun z => g z μ ν) x :=
        leg_pderiv4_comp ρ (fun z => g z μ ν) x
      rw [hxX ρ, hdg]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      have hdX : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
          (fun y => toLegVecField4 X y ρ) (toLeg4 x) = pderiv4 μ (fun z => X z ρ) x :=
        leg_pderiv4_comp μ (fun z => X z ρ) x
      rw [hdX]
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    have hdX : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν
        (fun y => toLegVecField4 X y ρ) (toLeg4 x) = pderiv4 ν (fun z => X z ρ) x :=
      leg_pderiv4_comp ν (fun z => X z ρ) x
    rw [hdX]

lemma leg_covectorLower4_eq (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
      (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) α =
      covectorLower4 g X x α := by
  unfold TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
    covectorLower4 toLegMetric4 toLegVecField4
  rw [toLeg4.symm_apply_apply]
  rfl

lemma leg_covDerivCovec4_eq (g : Sym2Field4) (X : VecField4) (x : Vec4) (γ δ : Fin 4) :
    TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4
      (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) γ δ =
      covDerivCovec4 g X x γ δ := by
  have hlow : ∀ σ : Fin 4,
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
          (toLegMetric4 g) (toLegVecField4 X) y σ) =
      (fun y : LegVec4 => covectorLower4 g X (toLeg4.symm y) σ) := by
    intro σ; funext y; simpa using leg_covectorLower4_eq g X (toLeg4.symm y) σ
  unfold TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4 covDerivCovec4
  rw [hlow δ, leg_pderiv4_comp γ (fun z => covectorLower4 g X z δ) x]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [leg_christoffel4_eq, leg_covectorLower4_eq]

lemma leg_pullbackSym2_4_eq (Φ : Vec4 → Vec4) (g : Sym2Field4) (x : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      (fun y => toLeg4 (Φ (toLeg4.symm y))) (toLegMetric4 g) (toLeg4 x) =
      pullbackSym2_4 Φ g x := by
  have hjac :
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4
        (fun y => toLeg4 (Φ (toLeg4.symm y))) (toLeg4 x) =
        jacobianMat4 Φ x := by
    ext m a; exact leg_pderiv4_comp a (fun z => Φ z m) x
  ext a b
  unfold TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
    pullbackSym2_4 toLegMetric4
  rw [hjac, toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]

lemma toLeg_isLorentzianMatrix4 {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzianMatrix4 M) :
    TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix4 M := by
  obtain ⟨t, htt, hpos⟩ := isLorentzianMatrix4_index_one hM
  refine ⟨hM.isSymm, hM.det_neg, toLeg4 t, ?_, ?_⟩
  · rw [leg_quadForm4_eq]; exact htt
  · intro v htv hv_ne
    let u : Vec4 := toLeg4.symm v
    have hv_eq : v = toLeg4 u := (toLeg4.apply_symm_apply v).symm
    rw [hv_eq] at htv hv_ne ⊢
    rw [leg_quadForm4_eq]
    exact hpos u (by rwa [← leg_bilinForm4_eq]) (fun h0 => hv_ne (by simp [h0]))

lemma toLeg_isSmoothLorentzianMetric4 {g : Sym2Field4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hSm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hLor : IsLorentzianMetric4 g U) :
    TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLorentzianMetric4
      (toLegMetric4 g) (toLeg4 '' U) where
  open_domain := toLeg4.toHomeomorph.isOpenMap U hOpen
  smooth := fun μ ν => by
    have hpre : toLeg4.symm ⁻¹' U = toLeg4 '' U := by
      ext y; constructor
      · intro hy; exact ⟨toLeg4.symm y, hy, toLeg4.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    exact (hSm μ ν).comp toLeg4.symm.contDiff.contDiffOn (by intro y hy; rwa [← hpre] at hy)
  lorentzian := by
    rintro y ⟨x, hx, rfl⟩
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
    exact toLeg_isLorentzianMatrix4 (hLor x hx)

lemma toLeg_satisfiesEinsteinVacuum4 {g : Sym2Field4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U) :
    TruthMines.DegenerateErgoregionKillingExtension.SatisfiesEinsteinVacuum4
      (toLegMetric4 g) (toLeg4 '' U) where
  toIsSmoothLorentzianMetric4 :=
    toLeg_isSmoothLorentzianMetric4 hvac.isOpen_domain hvac.smooth hvac.lorentzian
  ricci_zero := by
    rintro y ⟨x, hx, rfl⟩ μ ν; rw [leg_ricci4_eq]; exact hvac.ricci_zero x hx μ ν

lemma toLeg_isKillingField4 {X : VecField4} {g : Sym2Field4} {U : Set Vec4}
    (hSm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hKill : IsKillingField4 X g U) :
    TruthMines.DegenerateErgoregionKillingExtension.IsKillingField4
      (toLegVecField4 X) (toLegMetric4 g) (toLeg4 '' U) where
  smooth := fun μ =>
    (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff).comp_contDiffOn hSm).comp
      toLeg4.symm.contDiff.contDiffOn (by rintro y ⟨x, hx, rfl⟩; simpa using hx)
  killing := by
    rintro y ⟨x, hx, rfl⟩ μ ν; rw [leg_lieDerivMetric4_eq]; exact hKill x hx μ ν

/-- Diffeomorphism covariance of `ricci4` on `Vec4 = EuclideanSpace ℝ (Fin 4)`. -/
lemma ricci4_pullback_on_e4 {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (i j : Fin 4) :
    ricci4 (pullbackSym2_4 Φ g) x i j =
      ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 g (Φ x) p q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j := by
  let Φ_leg : LegVec4 → LegVec4 := fun y => toLeg4 (Φ (toLeg4.symm y))
  have hU_leg : IsOpen (toLeg4 '' U) := toLeg4.toHomeomorph.isOpenMap U hU
  have hV_leg : IsOpen (toLeg4 '' V) := toLeg4.toHomeomorph.isOpenMap V hV
  have hmaps_leg : MapsTo Φ_leg (toLeg4 '' U) (toLeg4 '' V) := by
    rintro y ⟨z, hz, rfl⟩; dsimp [Φ_leg]; rw [toLeg4.symm_apply_apply]
    exact ⟨Φ z, hmaps hz, rfl⟩
  have hΦ_leg : ContDiffOn ℝ 3 Φ_leg (toLeg4 '' U) := by
    have hpre : ∀ y ∈ toLeg4 '' U, toLeg4.symm y ∈ U := by
      rintro y ⟨z, hz, rfl⟩; simpa using hz
    exact ((toLeg4.contDiff.comp_contDiffOn
      (hΦ.comp toLeg4.symm.contDiff.contDiffOn hpre)).of_le (by simp))
  have hg_leg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun y => toLegMetric4 g y p q) (toLeg4 '' V) := by
    intro p q
    have hpre : ∀ y ∈ toLeg4 '' V, toLeg4.symm y ∈ V := by
      rintro y ⟨z, hz, rfl⟩; simpa using hz
    exact ((hg p q).comp toLeg4.symm.contDiff.contDiffOn hpre).of_le (by simp)
  have hsymm_leg : ∀ y ∈ toLeg4 '' V, (toLegMetric4 g y).IsSymm := by
    rintro y ⟨z, hz, rfl⟩; dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]; exact hg_symm z hz
  have hjac_eq :
      TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg (toLeg4 x) =
        jacobianMat4 Φ x := by
    ext m a; exact leg_pderiv4_comp a (fun z => Φ z m) x
  have hJ_leg : IsUnit
      (TruthMines.DegenerateErgoregionKillingExtension.jacobianMat4 Φ_leg (toLeg4 x)).det := by
    rwa [hjac_eq]
  have hG_leg : IsUnit (toLegMetric4 g (Φ_leg (toLeg4 x))).det := by
    dsimp [toLegMetric4, Φ_leg]; rw [toLeg4.symm_apply_apply, toLeg4.symm_apply_apply]; exact hG
  have h1 := TruthMines.DegenerateErgoregionKillingExtension.ricci4_pullback_on
    hU_leg hV_leg hmaps_leg hΦ_leg hg_leg hsymm_leg ⟨x, hx, rfl⟩ hJ_leg hG_leg i j
  have hpb_fn : TruthMines.DegenerateErgoregionKillingExtension.pullbackSym2_4
      Φ_leg (toLegMetric4 g) = toLegMetric4 (pullbackSym2_4 Φ g) := by
    funext y; simpa [toLegMetric4, Φ_leg] using leg_pullbackSym2_4_eq Φ g (toLeg4.symm y)
  rw [hpb_fn, leg_ricci4_eq, hjac_eq] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hΦx : Φ_leg (toLeg4 x) = toLeg4 (Φ x) := by
    dsimp [Φ_leg]; rw [toLeg4.symm_apply_apply]
  rw [hΦx, leg_ricci4_eq]

/-- Kostant Killing second covariant-derivative identity on `Vec4`:
`D_u F_{ab} = ∑_s R_{baus} X^s` for `F_{ab} = covDerivCovec4 g X x a b`. -/
theorem kostant_killing_second_covDeriv4_e4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_kill : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u a b : Fin 4) :
    pderiv4 u (fun y => covDerivCovec4 g X y a b) x -
      ∑ τ : Fin 4, (christoffel4 g x τ u a * covDerivCovec4 g X x τ b +
                    christoffel4 g x τ u b * covDerivCovec4 g X x a τ) =
    ∑ s : Fin 4, riemannLow4 g x b a u s * X x s := by
  have hleg := TruthMines.DegenerateErgoregionKillingExtension.kostant_killing_second_covDeriv4
    (toLeg_isSmoothLorentzianMetric4 hOpen hg_sm hg_lor)
    (toLeg_isKillingField4 hX_sm hX_kill)
    ⟨x, hx, rfl⟩ u a b
  have hF_fn : ∀ p q : Fin 4,
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.covDerivCovec4
          (toLegMetric4 g) (toLegVecField4 X) y p q) =
      (fun y : LegVec4 => covDerivCovec4 g X (toLeg4.symm y) p q) := by
    intro p q; funext y; simpa using leg_covDerivCovec4_eq g X (toLeg4.symm y) p q
  rw [hF_fn a b, leg_pderiv4_comp u (fun z => covDerivCovec4 g X z a b) x] at hleg
  simp_rw [leg_christoffel4_eq, leg_covDerivCovec4_eq] at hleg
  rw [hleg]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold TruthMines.DegenerateErgoregionKillingExtension.riemannLow4 riemannLow4
  have hgx : toLegMetric4 g (toLeg4 x) = g x := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
  have hXx : toLegVecField4 X (toLeg4 x) s = X x s := by
    dsimp [toLegVecField4]; rw [toLeg4.symm_apply_apply]
  rw [hXx]; congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hgx, leg_riemann4_eq]

/-- Ernst twist dual density `(Dual^X)^α(x) = ∑_{μ,γ,δ} ε_{αμγδ} X♭_μ (D_γ X♭)_δ`. -/
def twistDualVec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  TruthMines.DegenerateErgoregionKillingExtension.twistDualVec4
    (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) α

/-- Ernst twist 1-form `ω^X_σ(x) = -(-det g(x))⁻¹/² ∑_α g_{σα}(x) (Dual^X)^α(x)`. -/
def twistOneForm4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (σ : Fin 4) : ℝ :=
  TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
    (toLegMetric4 g) (toLegVecField4 X) (toLeg4 x) σ

lemma contDiffOn_twistOneForm4_e4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hg_lor : IsLorentzianMetric4 g U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_kill : IsKillingField4 X g U)
    (σ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => twistOneForm4 g X x σ) U :=
  (TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_twistOneForm4
    (toLeg_isSmoothLorentzianMetric4 hOpen hg_sm hg_lor)
    (toLeg_isKillingField4 hX_sm hX_kill) σ).comp
    toLeg4.contDiff.contDiffOn (Set.mapsTo_image toLeg4 U)

theorem pderiv4_twistOneForm4_comm_of_vacuum_e4
    {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U)
    (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_kill : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u v : Fin 4) :
    pderiv4 u (fun z => twistOneForm4 g X z v) x =
      pderiv4 v (fun z => twistOneForm4 g X z u) x := by
  have h1 := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_twistOneForm4_comm_of_vacuum
    (toLeg_satisfiesEinsteinVacuum4 hvac)
    (toLeg_isKillingField4 hX_sm hX_kill)
    ⟨x, hx, rfl⟩ u v
  have hfn : ∀ w : Fin 4,
      (fun y : LegVec4 =>
        TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
          (toLegMetric4 g) (toLegVecField4 X) y w) =
      (fun y : LegVec4 => twistOneForm4 g X (toLeg4.symm y) w) := by
    intro w; funext y; unfold twistOneForm4; simp
  rw [hfn v, hfn u] at h1
  rw [← leg_pderiv4_comp u (fun z => twistOneForm4 g X z v) x,
      ← leg_pderiv4_comp v (fun z => twistOneForm4 g X z u) x]
  exact h1

lemma twistOneForm4_self_contraction_eq_zero_e4
    {g : Sym2Field4} (X : VecField4) {x : Vec4} (hsymm : (g x).IsSymm) :
    (∑ σ : Fin 4, X x σ * twistOneForm4 g X x σ) = 0 := by
  have hsymm_leg : (toLegMetric4 g (toLeg4 x)).IsSymm := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]; exact hsymm
  have h := TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4_self_contraction_eq_zero
    (g := toLegMetric4 g) (toLegVecField4 X) hsymm_leg
  simpa [twistOneForm4, toLegVecField4] using h

/-! ### 2. Stationary Vacuum Killing Identities, Wave Equation, and Null-Frame Twist Contraction -/

lemma pderiv4_zero_of_stationary_killing {g : Sym2Field4} {U : Set Vec4}
    (hkill : IsKillingField4 stationaryVec4 g U) {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    pderiv4 0 (fun z => g z μ ν) x = 0 := by
  have hk := hkill x hx μ ν
  unfold lieDerivMetric4 at hk
  have hp : ∀ α σ : Fin 4, pderiv4 α (fun z : Vec4 => stationaryVec4 z σ) x = 0 :=
    fun _ _ => by unfold pderiv4 stationaryVec4; simp
  have hb0 : ∀ σ : Fin 4, stationaryVec4 x σ = if σ = 0 then 1 else 0 :=
    fun σ => basisVec4_coord_ite 0 σ
  simp only [hp, mul_zero, add_zero, hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, one_mul, zero_mul] at hk
  linarith

lemma metric_spacetimePoint4_eq_of_stationary_killing {g : Sym2Field4} {U₃ : Set Vec3}
    (hU₃ : IsOpen U₃)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) (stationaryCylinder4 U₃))
    (hkill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 U₃))
    {q : Vec3} (hq : q ∈ U₃) (t : ℝ) :
    g (spacetimePoint4 t q) = g (spacetimePoint4 0 q) := by
  have hOpen : IsOpen (stationaryCylinder4 U₃) := isOpen_stationaryCylinder4_e4 hU₃
  ext μ ν
  let φ : ℝ → ℝ := fun s => g (spacetimePoint4 s q) μ ν
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 U₃ := by
      simpa [stationaryCylinder4] using hq
    have hg_diff : DifferentiableAt ℝ (fun z => g z μ ν) (spacetimePoint4 s q) :=
      (((hg_sm μ ν).contDiffAt (hOpen.mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun u : ℝ => spacetimePoint4 u q) (basisVec4 0) s := by
      have hfn : (fun u : ℝ => spacetimePoint4 u q) =
          fun u : ℝ => spacetimePoint4 0 q + u • basisVec4 0 := by
        funext u; rw [← stationaryFlow4, stationaryFlow4_spacetimePoint4_e4, zero_add]
      rw [hfn]
      simpa using ((hasDerivAt_id s).smul_const (basisVec4 0)).const_add (spacetimePoint4 0 q)
    have hcomp := hg_diff.hasFDerivAt.comp_hasDerivAt s hline
    change HasDerivAt φ (pderiv4 0 (fun z => g z μ ν) (spacetimePoint4 s q)) s at hcomp
    rwa [pderiv4_zero_of_stationary_killing hkill hxs μ ν] at hcomp
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

lemma covDerivCovec4_stationary_eq_half_curl {g : Sym2Field4} {U : Set Vec4}
    (hlor_U : IsLorentzianMetric4 g U) (hkill : IsKillingField4 stationaryVec4 g U)
    {x : Vec4} (hx : x ∈ U) (c d : Fin 4) :
    covDerivCovec4 g stationaryVec4 x c d =
      (1 / 2 : ℝ) * (pderiv4 c (fun z => g z d 0) x - pderiv4 d (fun z => g z c 0) x) := by
  have hlor := hlor_U x hx
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hu
  have hsymm : ∀ a b : Fin 4, g x b a = g x a b := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hlor.isSymm a) b
  have hlow_pt : ∀ (y : Vec4) (δ : Fin 4), covectorLower4 g stationaryVec4 y δ = g y δ 0 := by
    intro y δ; unfold covectorLower4 stationaryVec4
    simp [basisVec4_coord_ite]
  unfold covDerivCovec4
  simp_rw [hlow_pt]
  have hinv_g0 : ∀ ρ : Fin 4,
      (∑ τ : Fin 4, (g x)⁻¹ τ ρ * g x τ 0) = if 0 = ρ then 1 else 0 := by
    intro ρ
    have h1 := congr_fun (congr_fun hmul 0) ρ
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun τ _ => by rw [hsymm 0 τ]; ring
  have hchr : ∑ σ : Fin 4, christoffel4 g x σ c d * g x σ 0 =
      (1 / 2 : ℝ) * (pderiv4 c (fun z => g z d 0) x + pderiv4 d (fun z => g z c 0) x) := by
    unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
    have hp0 := pderiv4_zero_of_stationary_killing hkill hx c d
    have hrew :
        (∑ σ : Fin 4, (1 / 2 : ℝ) * (∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
          (pderiv4 c (fun z => g z d ρ) x + pderiv4 d (fun z => g z c ρ) x -
           pderiv4 ρ (fun z => g z c d) x)) * g x σ 0) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ σ ρ * g x σ 0) *
          (pderiv4 c (fun z => g z d ρ) x + pderiv4 d (fun z => g z c ρ) x -
           pderiv4 ρ (fun z => g z c d) x) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    simp_rw [hinv_g0]
    simp [hp0]
  rw [hchr]; ring

lemma covDerivCovec4_stationary_skew {g : Sym2Field4} {U : Set Vec4}
    (hlor_U : IsLorentzianMetric4 g U) (hkill : IsKillingField4 stationaryVec4 g U)
    {x : Vec4} (hx : x ∈ U) (c d : Fin 4) :
    covDerivCovec4 g stationaryVec4 x d c = -covDerivCovec4 g stationaryVec4 x c d := by
  rw [covDerivCovec4_stationary_eq_half_curl hlor_U hkill hx d c,
      covDerivCovec4_stationary_eq_half_curl hlor_U hkill hx c d]
  ring

lemma pderiv4_killingNorm_stationary_eq_two_F {g : Sym2Field4} {U : Set Vec4}
    (hlor_U : IsLorentzianMetric4 g U) (hkill : IsKillingField4 stationaryVec4 g U)
    {x : Vec4} (hx : x ∈ U) (a : Fin 4) :
    pderiv4 a (killingNorm4 stationaryVec4 g) x = 2 * covDerivCovec4 g stationaryVec4 x a 0 := by
  have hfn : killingNorm4 stationaryVec4 g = fun z => g z 0 0 := by
    funext z; unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
    simp [basisVec4_coord_ite]
  rw [hfn, covDerivCovec4_stationary_eq_half_curl hlor_U hkill hx a 0,
      pderiv4_zero_of_stationary_killing hkill hx a 0]
  ring

/-- **4D Pure-Vacuum Stationary Killing Wave Identity**:
On any pure-vacuum stationary domain `(U, g, T = ∂₀)`,
`□_g (g(T, T)) = 2 ∑_{a, b, c, d} g^{ab} g^{cd} F_{bc} F_{ad}` where
`F_{ab} = covDerivCovec4 g stationaryVec4 x a b`. -/
theorem vacuum_stationary_killingNorm_wave_eq {g : Sym2Field4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U) (hkill : IsKillingField4 stationaryVec4 g U)
    {x : Vec4} (hx : x ∈ U) :
    dAlembertian4 g (killingNorm4 stationaryVec4 g) x =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (g x)⁻¹ a b * (g x)⁻¹ c d *
          covDerivCovec4 g stationaryVec4 x b c * covDerivCovec4 g stationaryVec4 x a d := by
  have hlor := hvac.lorentzian x hx
  have hu_det : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) stationaryVec4 U := contDiffOn_const
  have hp_eq : ∀ b : Fin 4,
      pderiv4 b (killingNorm4 stationaryVec4 g) =ᶠ[𝓝 x]
        fun y => 2 * covDerivCovec4 g stationaryVec4 y b 0 := by
    intro b
    filter_upwards [hvac.isOpen_domain.mem_nhds hx] with y hy
    exact pderiv4_killingNorm_stationary_eq_two_F hvac.lorentzian hkill hy b
  have hF_diff : ∀ b c : Fin 4,
      DifferentiableAt ℝ (fun y => covDerivCovec4 g stationaryVec4 y b c) x := by
    intro b c
    have hdet_U : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hvac.lorentzian z hz).det_neg.ne
    have hXb : ∀ δ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g stationaryVec4 z δ) U :=
      fun δ => ContDiffOn.sum fun μ _ => (hvac.smooth δ μ).mul contDiffOn_const
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivCovec4 g stationaryVec4 z b c) U := by
      unfold covDerivCovec4 pderiv4
      refine ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 b)).contDiff.comp_contDiffOn
        ((hXb c).fderiv_of_isOpen hvac.isOpen_domain (by simp))).sub
        (ContDiffOn.sum fun σ _ =>
          (contDiffOn_christoffel4 hvac.isOpen_domain hvac.smooth hdet_U σ b c).mul (hXb σ))
    exact ((hF_cd.contDiffAt (hvac.isOpen_domain.mem_nhds hx)).of_le (by simp)).differentiableAt
      one_ne_zero
  -- Express `Γ^τ_{a0} = ∑_d g^{τd} F_{ad}`
  have hchr_a0 : ∀ a τ : Fin 4,
      christoffel4 g x τ a 0 = ∑ d : Fin 4, (g x)⁻¹ τ d * covDerivCovec4 g stationaryVec4 x a d := by
    intro a τ
    unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
    rw [mul_comm (1 / 2 : ℝ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [covDerivCovec4_stationary_eq_half_curl hvac.lorentzian hkill hx a d,
        pderiv4_zero_of_stationary_killing hkill hx a d]
    have hsym_ad : pderiv4 a (fun z => g z 0 d) x = pderiv4 a (fun z => g z d 0) x := by
      have hev : (fun z => g z 0 d) =ᶠ[𝓝 x] (fun z => g z d 0) := by
        filter_upwards [hvac.isOpen_domain.mem_nhds hx] with z hz
        simpa [Matrix.transpose_apply] using
          congr_fun (congr_fun (hvac.lorentzian z hz).isSymm d) 0
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hsym_ad]; ring
  -- Second derivative `(D_a dX)_b = 2 R_{0ba0} + 2 ∑_{c, d} g^{cd} F_{bc} F_{ad}`
  have hhess : ∀ a b : Fin 4,
      pderiv4 a (pderiv4 b (killingNorm4 stationaryVec4 g)) x -
        ∑ σ : Fin 4, christoffel4 g x σ a b * pderiv4 σ (killingNorm4 stationaryVec4 g) x =
      2 * riemannLow4 g x 0 b a 0 +
        2 * ∑ c : Fin 4, ∑ d : Fin 4,
          (g x)⁻¹ c d * covDerivCovec4 g stationaryVec4 x b c *
            covDerivCovec4 g stationaryVec4 x a d := by
    intro a b
    have hpa : pderiv4 a (pderiv4 b (killingNorm4 stationaryVec4 g)) x =
        2 * pderiv4 a (fun y => covDerivCovec4 g stationaryVec4 y b 0) x := by
      change fderiv ℝ (pderiv4 b (killingNorm4 stationaryVec4 g)) x (basisVec4 a) =
        2 * fderiv ℝ (fun y => covDerivCovec4 g stationaryVec4 y b 0) x (basisVec4 a)
      rw [(hp_eq b).fderiv_eq]
      have hmul2 := ((hF_diff b 0).hasFDerivAt.const_mul (2 : ℝ)).fderiv
      change fderiv ℝ (fun y => 2 * covDerivCovec4 g stationaryVec4 y b 0) x (basisVec4 a) = _
      rw [hmul2]; simp
    have hkost := kostant_killing_second_covDeriv4_e4
      hvac.isOpen_domain hvac.smooth hvac.lorentzian hT_sm hkill hx a b 0
    have hT0 : ∑ s : Fin 4, riemannLow4 g x 0 b a s * stationaryVec4 x s =
        riemannLow4 g x 0 b a 0 := by
      have hb0 : ∀ s : Fin 4, stationaryVec4 x s = if s = 0 then 1 else 0 :=
        fun s => basisVec4_coord_ite 0 s
      simp [hb0]
    rw [hT0] at hkost
    rw [hpa]
    simp_rw [pderiv4_killingNorm_stationary_eq_two_F hvac.lorentzian hkill hx]
    have hsub_kost : pderiv4 a (fun y => covDerivCovec4 g stationaryVec4 y b 0) x =
        riemannLow4 g x 0 b a 0 +
          ∑ τ : Fin 4, (christoffel4 g x τ a b * covDerivCovec4 g stationaryVec4 x τ 0 +
                        christoffel4 g x τ a 0 * covDerivCovec4 g stationaryVec4 x b τ) := by
      linarith
    rw [hsub_kost]
    simp_rw [hchr_a0 a]
    simp only [Fin.sum_univ_four]
    ring
  unfold dAlembertian4
  simp_rw [hhess, mul_add, Finset.sum_add_distrib]
  have hric_part :
      ∑ a : Fin 4, ∑ b : Fin 4, (g x)⁻¹ a b * (2 * riemannLow4 g x 0 b a 0) = 0 := by
    have hsym_riem := riemann4_algebraic_symmetries hvac.isOpen_domain hvac.smooth
      (fun z hz => (hvac.lorentzian z hz).isSymm)
      (fun z hz => (hvac.lorentzian z hz).det_neg.ne) hx
    have hskew12 := hsym_riem.2.2.1
    have hinv_g : ∀ a σ : Fin 4,
        (∑ b : Fin 4, (g x)⁻¹ a b * g x b σ) = if a = σ then 1 else 0 := by
      intro a σ
      have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu_det) a) σ
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    calc ∑ a : Fin 4, ∑ b : Fin 4, (g x)⁻¹ a b * (2 * riemannLow4 g x 0 b a 0)
        = -2 * ∑ a : Fin 4, ∑ b : Fin 4, (g x)⁻¹ a b * riemannLow4 g x b 0 a 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [hskew12 0 b a 0]; ring
      _ = -2 * ∑ a : Fin 4, ∑ σ : Fin 4,
            (∑ b : Fin 4, (g x)⁻¹ a b * g x b σ) * riemann4 g x σ 0 a 0 := by
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            unfold riemannLow4
            simp only [Fin.sum_univ_four]; ring
      _ = -2 * ricci4 g x 0 0 := by
            congr 1
            unfold ricci4 TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [hinv_g a]
            simp
      _ = 0 := by rw [hvac.ricci_zero x hx 0 0, mul_zero]
  rw [hric_part, zero_add]
  simp only [Fin.sum_univ_four]; ring

/-- Canonical `4 × 4` Gram matrix `G(X)` of the null-adapted frame `(e_0, e_1, e_2, e_3)`:
`G_{00} = X`, `G_{01} = G_{10} = -1`, `G_{22} = G_{33} = 1`, all other entries `0`. -/
def nullAdaptedGram4 (X : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![X, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Inverse `G(X)⁻¹` of `nullAdaptedGram4 X`:
`G⁻¹_{01} = G⁻¹_{10} = -1`, `G⁻¹_{11} = -X`, `G⁻¹_{22} = G⁻¹_{33} = 1`, all other entries `0`. -/
def nullAdaptedGramInv4 (X : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     -1, -X, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma nullAdaptedGram4_mul_inv (X : ℝ) :
    nullAdaptedGram4 X * nullAdaptedGramInv4 X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nullAdaptedGram4, nullAdaptedGramInv4, Matrix.mul_apply, Fin.sum_univ_four]

lemma nullAdaptedGramInv4_mul (X : ℝ) :
    nullAdaptedGramInv4 X * nullAdaptedGram4 X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nullAdaptedGram4, nullAdaptedGramInv4, Matrix.mul_apply, Fin.sum_univ_four]

lemma det_nullAdaptedGram4 (X : ℝ) :
    (nullAdaptedGram4 X).det = -1 := by
  rw [TruthMines.DegenerateErgoregionKillingExtension.det_fin4_expand]
  simp [nullAdaptedGram4]

private lemma sum_pull_four_fubini
    (u : Fin 4 → Fin 4 → ℝ)
    (L : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (gS gA : Fin 4 → ℝ)
    (fBC : Fin 4 → Fin 4 → ℝ) :
    (∑ α : Fin 4, (∑ S : Fin 4, gS S * u S α) *
      ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        L α μ γ δ * (∑ A : Fin 4, u A μ * gA A) *
        (∑ B : Fin 4, ∑ C : Fin 4, u B γ * u C δ * fBC B C)) =
    ∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
      gS S * gA A * fBC B C *
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          L α μ γ δ * u S α * u A μ * u B γ * u C δ) := by
  have hBC : ∀ α μ : Fin 4,
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        L α μ γ δ * (∑ A : Fin 4, u A μ * gA A) *
          (∑ B : Fin 4, ∑ C : Fin 4, u B γ * u C δ * fBC B C)) =
      (∑ A : Fin 4, u A μ * gA A) *
        ∑ B : Fin 4, ∑ C : Fin 4, fBC B C *
          (∑ γ : Fin 4, ∑ δ : Fin 4, L α μ γ δ * u B γ * u C δ) := by
    intro α μ
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hBC]
  have hA : ∀ α : Fin 4,
      (∑ μ : Fin 4, (∑ A : Fin 4, u A μ * gA A) *
        ∑ B : Fin 4, ∑ C : Fin 4, fBC B C *
          (∑ γ : Fin 4, ∑ δ : Fin 4, L α μ γ δ * u B γ * u C δ)) =
      ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, gA A * fBC B C *
        (∑ μ : Fin 4, u A μ * (∑ γ : Fin 4, ∑ δ : Fin 4, L α μ γ δ * u B γ * u C δ)) := by
    intro α
    let M : Fin 4 → Fin 4 → Fin 4 → ℝ := fun μ B C =>
      ∑ γ : Fin 4, ∑ δ : Fin 4, L α μ γ δ * u B γ * u C δ
    change (∑ μ : Fin 4, (∑ A : Fin 4, u A μ * gA A) *
        ∑ B : Fin 4, ∑ C : Fin 4, fBC B C * M μ B C) =
      ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, gA A * fBC B C * (∑ μ : Fin 4, u A μ * M μ B C)
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hA]
  let N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α A B C =>
    ∑ μ : Fin 4, u A μ * (∑ γ : Fin 4, ∑ δ : Fin 4, L α μ γ δ * u B γ * u C δ)
  have hN : ∀ S A B C : Fin 4,
      (∑ α : Fin 4, u S α * N α A B C) =
      ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        L α μ γ δ * u S α * u A μ * u B γ * u C δ := by
    intro S A B C
    dsimp [N]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ => by ring
  simp_rw [← hN]
  calc (∑ α : Fin 4, (∑ S : Fin 4, gS S * u S α) *
        ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, gA A * fBC B C * N α A B C)
      = ∑ S : Fin 4, ∑ α : Fin 4, gS S * u S α *
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, gA A * fBC B C * N α A B C) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_mul]
    _ = ∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
          gS S * gA A * fBC B C * (∑ α : Fin 4, u S α * N α A B C) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ => ?_
          refine Finset.sum_congr rfl fun α _ => by ring

private lemma sum_gram_leviCivita4_eval (X : ℝ) (F_E : Fin 4 → Fin 4 → ℝ)
    (h32 : F_E 3 2 = -F_E 2 3) (h03 : F_E 0 3 = -F_E 3 0)
    (h31 : F_E 3 1 = -F_E 1 3) (h02 : F_E 0 2 = -F_E 2 0)
    (h21 : F_E 2 1 = -F_E 1 2) :
    (-∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
      nullAdaptedGram4 X 0 S * nullAdaptedGram4 X A 0 * F_E B C *
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C = 0) ∧
    (-∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
      nullAdaptedGram4 X 1 S * nullAdaptedGram4 X A 0 * F_E B C *
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C = -2 * F_E 2 3) ∧
    (-∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
      nullAdaptedGram4 X 2 S * nullAdaptedGram4 X A 0 * F_E B C *
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C =
        2 * F_E 3 0 - 2 * X * F_E 1 3) ∧
    (-∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
      nullAdaptedGram4 X 3 S * nullAdaptedGram4 X A 0 * F_E B C *
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C =
        -2 * F_E 2 0 + 2 * X * F_E 1 2) := by
  have hBC_sum : ∀ S A : Fin 4,
      (∑ B : Fin 4, ∑ C : Fin 4,
        nullAdaptedGram4 X A 0 * F_E B C *
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C) =
      nullAdaptedGram4 X A 0 *
        (F_E 0 1 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 0 1 +
         F_E 0 2 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 0 2 +
         F_E 0 3 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 0 3 +
         F_E 1 0 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 1 0 +
         F_E 1 2 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 1 2 +
         F_E 1 3 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 1 3 +
         F_E 2 0 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 2 0 +
         F_E 2 1 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 2 1 +
         F_E 2 3 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 2 3 +
         F_E 3 0 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 3 0 +
         F_E 3 1 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 3 1 +
         F_E 3 2 * TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A 3 2) := by
    intro S A
    simp only [Fin.sum_univ_four,
      show ∀ B : Fin 4, TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B B = 0 by
        intro B; fin_cases S <;> fin_cases A <;> fin_cases B <;>
          simp [TruthMines.DegenerateErgoregionKillingExtension.leviCivita4],
      mul_zero]
    ring
  have hrew : ∀ D : Fin 4,
      (∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
        nullAdaptedGram4 X D S * nullAdaptedGram4 X A 0 * F_E B C *
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C) =
      ∑ S : Fin 4, nullAdaptedGram4 X D S *
        ∑ A : Fin 4, (∑ B : Fin 4, ∑ C : Fin 4,
          nullAdaptedGram4 X A 0 * F_E B C *
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C) := by
    intro D
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => by ring
  simp_rw [hrew, hBC_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Fin.sum_univ_four, nullAdaptedGram4, Matrix.of_apply,
      TruthMines.DegenerateErgoregionKillingExtension.leviCivita4, Fin.isValue]
    norm_num
    try rw [h32]
    try rw [h03]
    try rw [h31]
    try rw [h02]
    try rw [h21]
    ring

/-- **Exact Null-Adapted Frame Contraction of `twistOneForm4`**:
For any `4 × 4` frame matrix `E` with `0 < E.det`, first column `(1, 0, 0, 0)ᵀ`, and
`Eᵀ * g x * E = nullAdaptedGram4 (g x 0 0)`, let
`F_E := Eᵀ * Matrix.of (covDerivCovec4 g stationaryVec4 x) * E`. Then
`(Eᵀ ω)` equals `(0, -2 F_E 2 3, 2 F_E 3 0 - 2 X F_E 1 3, -2 F_E 2 0 + 2 X F_E 1 2)`. -/
lemma twistOneForm4_null_frame_eq {g : Sym2Field4} {x : Vec4}
    {E : Matrix (Fin 4) (Fin 4) ℝ}
    (hE_det_pos : 0 < E.det)
    (hE_col0 : ∀ μ : Fin 4, E μ 0 = if μ = 0 then 1 else 0)
    (hE_gram : Eᵀ * g x * E = nullAdaptedGram4 (g x 0 0))
    (hF_skew : ∀ a b : Fin 4,
      covDerivCovec4 g stationaryVec4 x b a = -covDerivCovec4 g stationaryVec4 x a b) :
    let X : ℝ := g x 0 0
    let F_mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (covDerivCovec4 g stationaryVec4 x)
    let F_E : Matrix (Fin 4) (Fin 4) ℝ := Eᵀ * F_mat * E
    (∑ σ : Fin 4, E σ 0 * twistOneForm4 g stationaryVec4 x σ = 0) ∧
    (∑ σ : Fin 4, E σ 1 * twistOneForm4 g stationaryVec4 x σ = -2 * F_E 2 3) ∧
    (∑ σ : Fin 4, E σ 2 * twistOneForm4 g stationaryVec4 x σ = 2 * F_E 3 0 - 2 * X * F_E 1 3) ∧
    (∑ σ : Fin 4, E σ 3 * twistOneForm4 g stationaryVec4 x σ = -2 * F_E 2 0 + 2 * X * F_E 1 2) := by
  intro X F_mat F_E
  have huE : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det_pos.ne'
  have hE_mul_inv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E huE
  have hE_inv_mul : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E huE
  have hEt_mul_invt : Eᵀ * (E⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hE_inv_mul, Matrix.transpose_one]
  have hinvt_mul_Et : (E⁻¹)ᵀ * Eᵀ = 1 := by
    rw [← Matrix.transpose_mul, hE_mul_inv, Matrix.transpose_one]
  -- Express `g x = (E⁻¹)ᵀ * G * E⁻¹` and `F_mat = (E⁻¹)ᵀ * F_E * E⁻¹`
  let G : Matrix (Fin 4) (Fin 4) ℝ := nullAdaptedGram4 X
  have hg_eq : g x = (E⁻¹)ᵀ * G * E⁻¹ := by
    calc g x = ((E⁻¹)ᵀ * Eᵀ) * g x * (E * E⁻¹) := by
          rw [hinvt_mul_Et, hE_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (E⁻¹)ᵀ * (Eᵀ * g x * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (E⁻¹)ᵀ * G * E⁻¹ := by rw [hE_gram]
  have hF_eq : F_mat = (E⁻¹)ᵀ * F_E * E⁻¹ := by
    dsimp [F_E]
    calc F_mat = ((E⁻¹)ᵀ * Eᵀ) * F_mat * (E * E⁻¹) := by
          rw [hinvt_mul_Et, hE_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (E⁻¹)ᵀ * (Eᵀ * F_mat * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
  -- Express `det (g x) = -(E.det)⁻²`, so `(Real.sqrt (-(g x).det))⁻¹ = E.det`
  have hdet_Einv : (E⁻¹).det = (E.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet_g : (g x).det = -((E.det)⁻¹ ^ 2) := by
    rw [hg_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        det_nullAdaptedGram4 X, hdet_Einv]
    ring
  have hsdet_inv : (Real.sqrt (-(g x).det))⁻¹ = E.det := by
    rw [hdet_g, neg_neg, Real.sqrt_sq (inv_nonneg.mpr hE_det_pos.le), inv_inv]
  have hEt_g : Eᵀ * g x = G * E⁻¹ := by
    rw [hg_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEt_mul_invt, Matrix.one_mul]
  have hTb : ∀ μ : Fin 4,
      covectorLower4 g stationaryVec4 x μ = ∑ A : Fin 4, E⁻¹ A μ * G A 0 := by
    intro μ
    have hlow : covectorLower4 g stationaryVec4 x μ =
        (g x * Matrix.of (fun r (_ : Fin 1) => E r 0)) μ 0 := by
      unfold covectorLower4 stationaryVec4
      simp [Matrix.mul_apply, basisVec4_coord_ite, hE_col0]
    have hE_e0 : ∀ B : Fin 4, (∑ r : Fin 4, E⁻¹ B r * E r 0) = if B = 0 then 1 else 0 := by
      intro B
      have := congr_fun (congr_fun hE_inv_mul B) 0
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    rw [hlow, hg_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hrew :
        (∑ r : Fin 4, (∑ B : Fin 4, (∑ A : Fin 4, E⁻¹ A μ * G A B) * E⁻¹ B r) * E r 0) =
        ∑ A : Fin 4, ∑ B : Fin 4, E⁻¹ A μ * G A B * (∑ r : Fin 4, E⁻¹ B r * E r 0) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [hE_e0]; simp
  have hframe_D : ∀ D : Fin 4,
      (∑ σ : Fin 4, E σ D * twistOneForm4 g stationaryVec4 x σ) =
        -∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
          G D S * G A 0 * F_E B C *
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C := by
    intro D
    have htw_def : ∀ σ : Fin 4,
        twistOneForm4 g stationaryVec4 x σ =
          -(Real.sqrt (-(g x).det))⁻¹ *
            ∑ α : Fin 4, g x σ α *
              ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
                  covectorLower4 g stationaryVec4 x μ *
                  F_mat γ δ := by
      intro σ
      unfold twistOneForm4
      unfold TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
        TruthMines.DegenerateErgoregionKillingExtension.twistDualVec4
      have hgx : toLegMetric4 g (toLeg4 x) = g x := by
        dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
      rw [hgx]
      simp_rw [leg_covectorLower4_eq, leg_covDerivCovec4_eq]
      rfl
    simp_rw [htw_def, hsdet_inv]
    have hEtg_entry : ∀ α : Fin 4,
        (∑ σ : Fin 4, E σ D * g x σ α) = ∑ S : Fin 4, G D S * E⁻¹ S α := by
      intro α
      have := congr_fun (congr_fun hEt_g D) α
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have hF_entry : ∀ γ δ : Fin 4,
        F_mat γ δ = ∑ B : Fin 4, ∑ C : Fin 4, E⁻¹ B γ * E⁻¹ C δ * F_E B C := by
      intro γ δ
      have := congr_fun (congr_fun hF_eq γ) δ
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
      rw [this]
      simp only [Fin.sum_univ_four]; ring
    have hdet_eps : ∀ S A B C : Fin 4,
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
            E⁻¹ S α * E⁻¹ A μ * E⁻¹ B γ * E⁻¹ C δ) =
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C * (E⁻¹).det := by
      intro S A B C
      have h := TruthMines.DegenerateErgoregionKillingExtension.sum_leviCivita4_mul_four_eq_det
        E⁻¹ S A B C
      rw [← h]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    have hpull1 :
        (∑ σ : Fin 4, E σ D * (-E.det * ∑ α : Fin 4, g x σ α *
          ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
              covectorLower4 g stationaryVec4 x μ * F_mat γ δ)) =
        -E.det * ∑ α : Fin 4, (∑ σ : Fin 4, E σ D * g x σ α) *
          ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
              covectorLower4 g stationaryVec4 x μ * F_mat γ δ := by
      let W : Fin 4 → ℝ := fun α =>
        ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
            covectorLower4 g stationaryVec4 x μ * F_mat γ δ
      change (∑ σ : Fin 4, E σ D * (-E.det * ∑ α : Fin 4, g x σ α * W α)) =
        -E.det * ∑ α : Fin 4, (∑ σ : Fin 4, E σ D * g x σ α) * W α
      simp only [Fin.sum_univ_four]; ring
    have hpull2 :
        (∑ α : Fin 4, (∑ S : Fin 4, G D S * E⁻¹ S α) *
          ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
              (∑ A : Fin 4, E⁻¹ A μ * G A 0) *
              (∑ B : Fin 4, ∑ C : Fin 4, E⁻¹ B γ * E⁻¹ C δ * F_E B C)) =
        ∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
          G D S * G A 0 * F_E B C *
            (∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ γ δ *
                E⁻¹ S α * E⁻¹ A μ * E⁻¹ B γ * E⁻¹ C δ) :=
      sum_pull_four_fubini (fun a b => E⁻¹ a b)
        TruthMines.DegenerateErgoregionKillingExtension.leviCivita4
        (fun S => G D S) (fun A => G A 0) (fun B C => F_E B C)
    rw [hpull1]
    simp_rw [hEtg_entry, hTb, hF_entry]
    rw [hpull2]
    simp_rw [hdet_eps, hdet_Einv]
    have hcancel : ∀ r : ℝ, -E.det * (r * (E.det)⁻¹) = -r := fun r => by
      field_simp [hE_det_pos.ne']
    rw [show -E.det * ∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
          G D S * G A 0 * F_E B C *
            (TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C * (E.det)⁻¹) =
        -E.det * ((∑ S : Fin 4, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4,
          G D S * G A 0 * F_E B C *
            TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 S A B C) * (E.det)⁻¹) by
      congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun C _ => by ring]
    exact hcancel _
  have hFE_skew : ∀ B C : Fin 4, F_E C B = -F_E B C := by
    intro B C
    dsimp [F_E, F_mat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ δ : Fin 4, (∑ γ : Fin 4, E γ C * covDerivCovec4 g stationaryVec4 x γ δ) * E δ B
        = ∑ δ : Fin 4, ∑ γ : Fin 4, E γ C * E δ B * (-covDerivCovec4 g stationaryVec4 x δ γ) := by
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ => by rw [hF_skew δ γ]; ring
      _ = -∑ γ : Fin 4, (∑ δ : Fin 4, E δ B * covDerivCovec4 g stationaryVec4 x δ γ) * E γ C := by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun δ _ => by ring
  have hev := sum_gram_leviCivita4_eval X (fun B C => F_E B C)
    (hFE_skew 2 3) (hFE_skew 3 0) (hFE_skew 1 3) (hFE_skew 2 0) (hFE_skew 1 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hframe_D 0]; exact hev.1
  · rw [hframe_D 1]; exact hev.2.1
  · rw [hframe_D 2]; exact hev.2.2.1
  · rw [hframe_D 3]; exact hev.2.2.2

/-- **Null-Adapted Frame Evaluation of the Stationary Vacuum Wave Quadratic Form**:
If `Eᵀ * g x * E = nullAdaptedGram4 (g x 0 0)` with `E.det ≠ 0` and `F_mat` is skew-symmetric, then
`2 ∑_{a,b,c,d} (g x)⁻¹_{ab} (g x)⁻¹_{cd} F_{bc} F_{ad} =
 -4 X (F_E(1,2)² + F_E(1,3)²) + 8 (F_E(1,2) F_E(2,0) + F_E(1,3) F_E(3,0)) + 4 F_E(2,3)² - 4 F_E(1,0)²`. -/
lemma wave_quadratic_null_frame_eq {g : Sym2Field4} {x : Vec4}
    {E : Matrix (Fin 4) (Fin 4) ℝ}
    (hE_det_ne : E.det ≠ 0)
    (hE_gram : Eᵀ * g x * E = nullAdaptedGram4 (g x 0 0))
    (hF_skew : ∀ a b : Fin 4,
      covDerivCovec4 g stationaryVec4 x b a = -covDerivCovec4 g stationaryVec4 x a b) :
    let X : ℝ := g x 0 0
    let F_mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (covDerivCovec4 g stationaryVec4 x)
    let F_E : Matrix (Fin 4) (Fin 4) ℝ := Eᵀ * F_mat * E
    2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (g x)⁻¹ a b * (g x)⁻¹ c d * F_mat b c * F_mat a d) =
    -4 * X * ((F_E 1 2) ^ 2 + (F_E 1 3) ^ 2) +
      8 * (F_E 1 2 * F_E 2 0 + F_E 1 3 * F_E 3 0) +
      4 * (F_E 2 3) ^ 2 - 4 * (F_E 1 0) ^ 2 := by
  intro X F_mat F_E
  have huE : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det_ne
  have hE_mul_inv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E huE
  have hE_inv_mul : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E huE
  have hinvt_mul_Et : (E⁻¹)ᵀ * Eᵀ = 1 := by
    rw [← Matrix.transpose_mul, hE_mul_inv, Matrix.transpose_one]
  let G : Matrix (Fin 4) (Fin 4) ℝ := nullAdaptedGram4 X
  let Ginv : Matrix (Fin 4) (Fin 4) ℝ := nullAdaptedGramInv4 X
  have hg_inv_eq : (g x)⁻¹ = E * Ginv * Eᵀ := by
    have hg_eq : g x = (E⁻¹)ᵀ * G * E⁻¹ := by
      calc g x = ((E⁻¹)ᵀ * Eᵀ) * g x * (E * E⁻¹) := by
            rw [hinvt_mul_Et, hE_mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = (E⁻¹)ᵀ * (Eᵀ * g x * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (E⁻¹)ᵀ * G * E⁻¹ := by rw [hE_gram]
    have hmul : g x * (E * Ginv * Eᵀ) = 1 := by
      rw [hg_eq]
      calc ((E⁻¹)ᵀ * G * E⁻¹) * (E * Ginv * Eᵀ)
          = (E⁻¹)ᵀ * (G * ((E⁻¹ * E) * Ginv)) * Eᵀ := by simp only [Matrix.mul_assoc]
        _ = (E⁻¹)ᵀ * Eᵀ := by
            rw [hE_inv_mul, Matrix.one_mul, nullAdaptedGram4_mul_inv X, Matrix.mul_one]
        _ = 1 := hinvt_mul_Et
    have hug : IsUnit (g x).det := by
      rw [hg_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          det_nullAdaptedGram4 X, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (inv_ne_zero hE_det_ne) (by norm_num)) (inv_ne_zero hE_det_ne))
    calc (g x)⁻¹ = (g x)⁻¹ * (g x * (E * Ginv * Eᵀ)) := by rw [hmul, Matrix.mul_one]
      _ = ((g x)⁻¹ * g x) * (E * Ginv * Eᵀ) := by simp only [Matrix.mul_assoc]
      _ = E * Ginv * Eᵀ := by rw [Matrix.nonsing_inv_mul (g x) hug, Matrix.one_mul]
  have hginv_sym : ∀ a b : Fin 4, (g x)⁻¹ b a = (g x)⁻¹ a b := by
    intro a b
    have hGinv_t : Ginvᵀ = Ginv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ginv, nullAdaptedGramInv4]
    have ht : ((g x)⁻¹)ᵀ = (g x)⁻¹ := by
      rw [hg_inv_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hGinv_t, Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun ht a) b
  have htr1 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (g x)⁻¹ a b * (g x)⁻¹ c d * F_mat b c * F_mat a d) =
      -Matrix.trace (((g x)⁻¹ * F_mat) * ((g x)⁻¹ * F_mat)) := by
    unfold Matrix.trace Matrix.diag
    calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          (g x)⁻¹ a b * (g x)⁻¹ c d * F_mat b c * F_mat a d
        = -∑ a : Fin 4, ∑ c : Fin 4,
            (∑ b : Fin 4, (g x)⁻¹ a b * F_mat b c) *
              (∑ d : Fin 4, (g x)⁻¹ c d * F_mat d a) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp [F_mat]
            rw [hF_skew a d]; ring
      _ = -∑ a : Fin 4, (((g x)⁻¹ * F_mat) * ((g x)⁻¹ * F_mat)) a a := by
            simp only [Matrix.mul_apply]
  have htr2 :
      Matrix.trace (((g x)⁻¹ * F_mat) * ((g x)⁻¹ * F_mat)) =
        Matrix.trace ((Ginv * F_E) * (Ginv * F_E)) := by
    rw [hg_inv_eq]
    have h1 : ((E * Ginv * Eᵀ) * F_mat) * ((E * Ginv * Eᵀ) * F_mat) =
        E * ((Ginv * F_E) * Ginv * (Eᵀ * F_mat)) := by
      dsimp [F_E]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm E]
    dsimp [F_E]; simp only [Matrix.mul_assoc]
  have hFE_skew : ∀ B C : Fin 4, F_E C B = -F_E B C := by
    intro B C
    dsimp [F_E, F_mat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ δ : Fin 4, (∑ γ : Fin 4, E γ C * covDerivCovec4 g stationaryVec4 x γ δ) * E δ B
        = ∑ δ : Fin 4, ∑ γ : Fin 4, E γ C * E δ B * (-covDerivCovec4 g stationaryVec4 x δ γ) := by
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ => by rw [hF_skew δ γ]; ring
      _ = -∑ γ : Fin 4, (∑ δ : Fin 4, E δ B * covDerivCovec4 g stationaryVec4 x δ γ) * E γ C := by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun δ _ => by ring
  have hFE_diag : ∀ B : Fin 4, F_E B B = 0 := fun B => by linarith [hFE_skew B B]
  rw [htr1, htr2]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Ginv, nullAdaptedGramInv4, Matrix.of_apply,
    Fin.sum_univ_four, Fin.isValue]
  norm_num
  rw [hFE_diag 0, hFE_diag 1, hFE_diag 2, hFE_diag 3,
      hFE_skew 0 1, hFE_skew 0 2, hFE_skew 0 3,
      hFE_skew 2 1, hFE_skew 3 1, hFE_skew 3 2]
  ring

/-! ### 3. Global Temporal Shear `Φ_ϑ` and Spacelike Slice `{0} × S.Q` -/

lemma isLorentzianMatrix4_congruence {M J : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzianMatrix4 M) (hJ_det : J.det ≠ 0) :
    IsLorentzianMatrix4 (Jᵀ * M * J) := by
  have huJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ_det
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J huJ
  have hbilin : ∀ u v : Vec4,
      bilinForm4 (Jᵀ * M * J) u v =
        bilinForm4 M (toLeg4.symm (J.mulVec (toLeg4 u)))
          (toLeg4.symm (J.mulVec (toLeg4 v))) := by
    intro u v
    unfold bilinForm4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      toLeg4_symm_apply, toLeg4_apply, Fin.sum_univ_four]
    ring
  have hquad : ∀ u : Vec4,
      quadForm4 (Jᵀ * M * J) u = quadForm4 M (toLeg4.symm (J.mulVec (toLeg4 u))) :=
    fun u => hbilin u u
  have hpull : ∀ w : Vec4, J.mulVec (J⁻¹.mulVec (toLeg4 w)) = toLeg4 w := by
    intro w; rw [Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    have hMs : ∀ p q : Fin 4, M p q = M q p := fun p q => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM.isSymm q) p
    simp only [Fin.sum_univ_four]
    simp_rw [hMs 0 1, hMs 0 2, hMs 0 3, hMs 1 2, hMs 1 3, hMs 2 3]
    ring
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hJ2 : 0 < J.det ^ 2 := sq_pos_of_ne_zero hJ_det
    nlinarith [hM.det_neg, hJ2]
  · rcases hM.timelike_exists with ⟨t, ht⟩
    refine ⟨toLeg4.symm (J⁻¹.mulVec (toLeg4 t)), ?_⟩
    rw [hquad, toLeg4.apply_symm_apply, hpull]
    simpa using ht
  · rcases hM.spacelike3_exists with ⟨e₁, e₂, e₃, hsp3⟩
    refine ⟨toLeg4.symm (J⁻¹.mulVec (toLeg4 e₁)),
            toLeg4.symm (J⁻¹.mulVec (toLeg4 e₂)),
            toLeg4.symm (J⁻¹.mulVec (toLeg4 e₃)), ?_⟩
    intro c₁ c₂ c₃ hor
    rw [hquad]
    have hlin : J.mulVec (toLeg4 (c₁ • toLeg4.symm (J⁻¹.mulVec (toLeg4 e₁)) +
        c₂ • toLeg4.symm (J⁻¹.mulVec (toLeg4 e₂)) +
        c₃ • toLeg4.symm (J⁻¹.mulVec (toLeg4 e₃)))) =
        toLeg4 (c₁ • e₁ + c₂ • e₂ + c₃ • e₃) := by
      simp only [map_add, map_smul, toLeg4.apply_symm_apply, Matrix.mulVec_add,
        Matrix.mulVec_smul, hpull]
    rw [hlin, toLeg4.symm_apply_apply]
    exact hsp3 c₁ c₂ c₃ hor


end TruthMines.Results.StationaryKillingPrehorizonExclusion
