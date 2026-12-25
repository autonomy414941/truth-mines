/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Arith.Adele.Ray
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CenterCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.DiscreteSpectrum
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.IntrinsicFactorization

/-! # Central characters of actual irreducible unitary representations -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
open scoped InnerProductSpace Classical
open TruthMines.Core.RepresentationTheory
open Matrix NumberField Topology Filter TruthMines.Core.NumberTheory.Arith
open _root_.MeasureTheory TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section Actual
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}


/-- A scalar central action on the genuine Petersson vector gives exactly
the same transformation law of its actual fixed-split-character function. -/
theorem fixedCusp_centralLaw_of_scalarAction
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ→*Circle) (f : squareCuspWithCharacter χ μ)
    (ω : Idele K→*Circle)
    (hact : ∀ t,cuspHilbertAction μ (Nat.succ_pos n) χ (scalarAdelicGL (n+1) t)
      (cuspidalPeterssonVector χ μ f)=(ω t:ℂ)•cuspidalPeterssonVector χ μ f)
    (t : Idele K) (g : AdelicGL (n+1) K) :
    f.val.val.val (scalarAdelicGL (n+1) t*g)=(ω t:ℂ)*f.val.val.val g := by
  obtain ⟨h,hh,he⟩ := cuspHilbertAction_intertwines (Nat.succ_pos n) χ μ f (scalarAdelicGL (n+1) t)
  have hhf : h=(ω t:ℂ)•f := by
    apply centralCuspToL2_injective (Nat.succ_pos n) χ μ
    have hh' := congrArg Subtype.val (he.trans (hact t))
    change centralCuspToL2 χ μ h=(ω t:ℂ)•centralCuspToL2 χ μ f at hh'
    rw [map_smul]; exact hh'
  have hcomm : Commute (scalarAdelicGL (n+1) t) g := GeneralLinearGroup.scalar_commute _ _
  rw [hcomm.eq,←hh g,hhf]
  rfl

/-- Actual central operators on a nonzero irreducible cuspidal constituent
are given by a genuine continuous unitary character of the full idele group. -/
theorem cuspConstituent_hasCentralCharacter
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ→*Circle) (hc : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R→R≤S→R≠⊥→R=S)
    (hS₀ : S≠⊥) :
    ∃ ω : Idele K→*Circle,Continuous ω ∧
      HasCentralAction (E:=S) (cuspidalSummandAction μ χ S hS) (scalarAdelicGL (n+1)) ω := by
  let hn := Nat.succ_pos n
  let : CompleteSpace S := S.isClosed.completeSpace_coe
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
    (fun he=>hS₀ (ClosedSubmodule.toSubmodule_injective he))
  have hj : Continuous (scalarAdelicGL (K:=K) (n+1)) :=
    (continuous_scalar_units _).comp Idele.continuous_unitsEquiv
  exact exists_continuous_centralCharacter (E:=S) (cuspidalSummandAction μ χ S hS)
    (closedAction_unitary (cuspHilbertAction μ hn χ) S hS (cuspHilbertAction_unitary μ hn χ))
    (closedAction_continuous (cuspHilbertAction μ hn χ) S hS (cuspHilbertAction_strongContinuous μ hn χ hc))
    (cuspConstituent_cyclic μ hn χ S hS hmin)
    (scalarAdelicGL (n+1)) hj (fun _ _=>GeneralLinearGroup.scalar_commute _ _)

/-- Rational scalar matrices act trivially on genuine rationally
invariant nonzero functions. -/
theorem fullCentralCharacter_principal_of_nonzero
    {φ : AdelicGL (n+1) K→ℂ} (ω : Idele K→*Circle)
    (hφ : IsLeftRationalGLInvariant φ) (hnon : ∃ g,φ g≠0)
    (hω : ∀ t g,φ (scalarAdelicGL (n+1) t*g)=(ω t:ℂ)*φ g)
    (a : Kˣ) : ω (Idele.diag a)=1 := by
  obtain ⟨g,hg⟩ := hnon
  apply Circle.ext
  have hrat : scalarAdelicGL (n+1) (Idele.diag a)=rationalGL (n+1) K (Gn.scalar (n+1) a) := by
    change Gn.scalar (n+1) (Idele.unitsEquiv (Idele.diag a))=Gn.map (algebraMap K (Adele K)) (Gn.scalar (n+1) a)
    rw [Gn.map_scalar]; rfl
  have h := hω (Idele.diag a) g
  rw [hrat,hφ] at h
  exact mul_right_cancel₀ hg (h.symm.trans (one_mul _).symm)

/-- The scalar at one place is the actual embedding of the local scalar. -/
theorem scalarAdelicGL_single (v : Place K) (u : v.Completionˣ) :
    scalarAdelicGL (n+1) (Idele.single v u)=
      placeGLEmbed (n+1) v (Gn.scalar (n+1) u) := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval (n+1) w (scalarAdelicGL (n+1) (Idele.single v u))=
    adelicGLEval (n+1) w (placeGLEmbed (n+1) v (Gn.scalar (n+1) u))
  have he (t : Idele K) : adelicGLEval (n+1) w (scalarAdelicGL (n+1) t)=Gn.scalar (n+1) (t w) := by
    change Gn.map (Adele.eval w).toRingHom (Gn.scalar (n+1) (Idele.unitsEquiv t))=_
    rw [Gn.map_scalar]
    rfl
  rw [he]
  rcases eq_or_ne w v with rfl | hw
  · rw [Idele.single_same,adelicGLEval_placeGLEmbed_same]
  · rw [Idele.single_ne hw,adelicGLEval_placeGLEmbed_ne (n+1) hw,map_one]

/-- The actual Whittaker functional preserves the scalar transformation law. -/
theorem globalWhittakerCoeff_central
    {φ : AdelicGL (n+1) K→ℂ} (ω : Idele K→*Circle)
    (hω : ∀ t g,φ (scalarAdelicGL (n+1) t*g)=(ω t:ℂ)*φ g)
    (t : Idele K) (g : AdelicGL (n+1) K) :
    globalWhittakerCoeff φ (scalarAdelicGL (n+1) t*g)=
      (ω t:ℂ)*globalWhittakerCoeff φ g := by
  unfold globalWhittakerCoeff
  rw [←integral_const_mul]
  apply setIntegral_congr_fun (PatternUnipotent.measurableSet_fundamentalDomain (Pattern.full (n+1)) K)
  intro u _
  dsimp only
  have hcomm : Commute (scalarAdelicGL (n+1) t) u.val := GeneralLinearGroup.scalar_commute _ _
  rw [←mul_assoc,hcomm.eq.symm,mul_assoc,hω]
  ring

/-- The unordered actual parameter suffices to compare the normalized
intrinsic factors, since the Hecke equations depend only on Euler
coefficients and not an enumeration of their roots. -/
theorem intrinsicWhittaker_factor_eq_of_parameter_eq
    (v : FinPlace K) (α β : Fin (n+1)→ℂˣ)
    (ha : SatakeParameter.ofInducingValues α=SatakeParameter.ofInducingValues β)
    (W V : FinitePlaceGL (n+1) v→ℂ)
    (hψ : IsConductorZero v (StandardCharacter.standardGenericCharacter (n:=n+1) v))
    (hW : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) W)
    (hV : IsSphericalWhittaker v (StandardCharacter.standardGenericCharacter v) V)
    (hw : HasMinusculeEigenvalues v α W) (hv : HasMinusculeEigenvalues v β V)
    (hw1 : W 1=1) (hv1 : V 1=1) : W=V := by
  have hv' : HasMinusculeEigenvalues v α V := by
    intro I g
    simpa only [minusculeEulerCoefficient,ha] using hv I g
  exact hW.eq_of_one_eq v hV hψ α hw hv' (hw1.trans hv1.symm)

/-- Every actual local normalized factor recovers the restriction of the
full central character at that place. This uses genuine nonzero global
Whittaker values and avoids any choice of rational central exponents. -/
theorem globalWhittaker_factor_centerValue
    (v : FinPlace K) (W : AdelicGL (n+1) K→ℂ)
    (ω : Idele K→*Circle) (U : FinitePlaceGL (n+1) v→ℂ)
    (hnon : ∃ g,W g≠0)
    (hω : ∀ t g,W (scalarAdelicGL (n+1) t*g)=(ω t:ℂ)*W g)
    (hfac : ∀ g : AdelicGL (n+1) K,adelicGLEval (n+1) (.fin v) g=1 →
      ∀ x : FinitePlaceGL (n+1) v,
      W (g*placeGLEmbed (n+1) (.fin v) x)=W g*U x)
    (u : (Place.fin v).Completionˣ) :
    U (Gn.scalar (n+1) u)=(ω (Idele.single (.fin v) u):ℂ) := by
  obtain ⟨g,hg⟩ := hnon
  let g₀ := clearFinitePlaces {v} g
  have hg₀ : adelicGLEval (n+1) (.fin v) g₀=1 := by simp [g₀]
  have hdecomp : g₀*placeGLEmbed (n+1) (.fin v) (adelicGLEval (n+1) (.fin v) g)=g := by
    have he : insert v (∅ : Set (FinPlace K))={v} := by ext w; simp
    simpa only [g₀,he,clearFinitePlaces_empty] using
      clearFinitePlaces_insert_mul (∅ : Set (FinPlace K)) g (v:=v) (by simp)
  have hne₀ : W g₀≠0 := by
    intro hz
    have h := hfac g₀ hg₀ (adelicGLEval (n+1) (.fin v) g)
    rw [hdecomp,hz,zero_mul] at h
    exact hg h
  have h := hfac g₀ hg₀ (Gn.scalar (n+1) u)
  have hcomm : Commute (scalarAdelicGL (n+1) (Idele.single (.fin v) u)) g₀ :=
    GeneralLinearGroup.scalar_commute _ _
  rw [←scalarAdelicGL_single,hcomm.eq.symm,hω] at h
  exact mul_left_cancel₀ hne₀ (h.symm.trans (mul_comm _ _))


/-- Continuous unitary characters trivial on the principal ideles agree
globally if they agree on each local factor at almost all finite places.
Use the existing actual idele subgroup weak approximation theorem. -/
theorem fullCentralCharacter_eq_of_eventually_good
    (ω₁ ω₂ : Idele K→*Circle) (h₁ : Continuous ω₁) (h₂ : Continuous ω₂)
    (hp₁ : ∀ a : Kˣ,ω₁ (Idele.diag a)=1) (hp₂ : ∀ a : Kˣ,ω₂ (Idele.diag a)=1)
    (h : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ u : (Place.fin v).Completionˣ,ω₁ (Idele.single (.fin v) u)=ω₂ (Idele.single (.fin v) u)) :
    ω₁=ω₂ := by
  let H := ω₁.eqLocus ω₂
  have hH : IsClosed (H : Set (Idele K)) := isClosed_eq h₁ h₂
  have hd : Idele.diag.range≤H := by
    rintro _ ⟨a,rfl⟩
    change ω₁ (Idele.diag a)=ω₂ (Idele.diag a)
    rw [hp₁,hp₂]
  have he : ∀ᶠ w : Place K in Filter.cofinite,(Idele.single w).range≤H := by
    apply Place.eventually_iff_fin.mpr
    filter_upwards [h] with v hv x hx
    obtain ⟨u,rfl⟩ := hx
    exact hv u
  have htop := Idele.eq_top hH hd he
  apply MonoidHom.ext
  intro t
  have ht : t∈H := htop.symm ▸ (show t∈(⊤:Subgroup (Idele K)) from trivial)
  exact ht

end Actual
end TruthMines.Core.NumberTheory.Automorphic.Global
end
