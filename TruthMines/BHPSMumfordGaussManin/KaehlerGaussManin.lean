module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Intrinsic Algebraic de Rham Cohomology and Katz–Oda Gauss–Manin Connections

This file builds the foundational algebraic de Rham and Katz–Oda Gauss–Manin infrastructure
directly on top of Mathlib's `KaehlerDifferential` (`Ω[S⁄K]`):

1. `AlgebraicDeRhamH1 K S`: the genuine first algebraic de Rham cohomology module
   `Ω[S⁄K] ⧸ LinearMap.range (KaehlerDifferential.D K S).toLinearMap` of a `K`-algebra `S`.
2. `RingDeriv`, `IsDerivationLift`, and `IsKaehlerLieDerivative`: ring derivations (free of
   `Algebra ℤ` / `Module ℤ` diamond issues across `RatFunc`, `Polynomial`, and `AdjoinRoot`),
   the intrinsic Lie derivative along a lift `δS` of a base derivation `dK`, uniqueness via
   `KaehlerDifferential.span_range_derivation`, existence on any smooth relative curve
   (`Ω[S⁄K] ≃ₗ[S] S`), descent to `AlgebraicDeRhamH1 K S`, and Cartan's magic formula proving
   canonical independence of both the lift `δS` and the differential generator.
3. `AlgebraicConnection`, `FilteredConnectionModule`, and `FilteredConnectionIso`: filtered
   modules with connection over a differential ring `(K, dK)`, horizontal morphisms, coordinate
   matrix models, Kummer radical extensions, and Fuchsian residue obstructions.
-/

@[expose] public noncomputable section

namespace TruthMines.BHPSMumfordGaussManin

open Polynomial KaehlerDifferential

/-! ## 1. Genuine Algebraic de Rham `H¹_dR(S / K)` via `KaehlerDifferential` -/

/-- The `K`-submodule of exact relative Kähler 1-forms `im(d : S → Ω[S⁄K])`. -/
abbrev ExactKaehlerSubmodule (K S : Type*) [CommRing K] [CommRing S] [Algebra K S] :
    Submodule K Ω[S⁄K] :=
  LinearMap.range (KaehlerDifferential.D K S).toLinearMap

/-- The genuine first algebraic de Rham cohomology `H¹_dR(S / K) = Ω¹_{S/K} / d(S)` of an affine
`K`-algebra `S`, built directly from Mathlib's `KaehlerDifferential K S`. -/
abbrev AlgebraicDeRhamH1 (K S : Type*) [CommRing K] [CommRing S] [Algebra K S] : Type _ :=
  Ω[S⁄K] ⧸ ExactKaehlerSubmodule K S

/-- The algebraic de Rham cohomology class `[ω] ∈ H¹_dR(S / K)` of a relative 1-form `ω ∈ Ω[S⁄K]`. -/
def deRhamClass {K S : Type*} [CommRing K] [CommRing S] [Algebra K S] (ω : Ω[S⁄K]) :
    AlgebraicDeRhamH1 K S :=
  Submodule.Quotient.mk ω

@[simp]
theorem deRhamClass_D_eq_zero {K S : Type*} [CommRing K] [CommRing S] [Algebra K S] (s : S) :
    deRhamClass (K := K) (KaehlerDifferential.D K S s) = 0 := by
  rw [deRhamClass, Submodule.Quotient.mk_eq_zero]
  exact ⟨s, rfl⟩

theorem deRhamClass_eq_iff {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (ω₁ ω₂ : Ω[S⁄K]) :
    deRhamClass (K := K) ω₁ = deRhamClass (K := K) ω₂ ↔
      ∃ s : S, ω₁ - ω₂ = KaehlerDifferential.D K S s := by
  rw [deRhamClass, deRhamClass, Submodule.Quotient.eq]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.symm⟩

/-! ## 2. Intrinsic Katz–Oda Gauss–Manin Connection via Derivation Lifts & Cartan's Formula -/

/-- A ring derivation (`ℤ`-derivation) on a commutative ring `R`, packaged via `AddMonoidHom`
so it works seamlessly across `RatFunc`, `Polynomial`, and `AdjoinRoot` without `Algebra ℤ`
typeclass diamonds. -/
structure RingDeriv (R : Type*) [CommRing R] where
  toAddHom : R →+ R
  leibniz : ∀ a b : R, toAddHom (a * b) = a * toAddHom b + b * toAddHom a

instance {R : Type*} [CommRing R] : DFunLike (RingDeriv R) R (fun _ => R) where
  coe d := d.toAddHom
  coe_injective d₁ d₂ h := by
    cases d₁
    cases d₂
    congr
    exact DFunLike.coe_injective h

namespace RingDeriv

variable {R : Type*} [CommRing R] (d : RingDeriv R)

@[simp] theorem coe_toAddHom : ⇑d.toAddHom = d := rfl
@[simp] theorem map_zero : d 0 = 0 := d.toAddHom.map_zero
@[simp] theorem map_add (a b : R) : d (a + b) = d a + d b := d.toAddHom.map_add a b
@[simp] theorem map_neg (a : R) : d (-a) = -d a := d.toAddHom.map_neg a
@[simp] theorem map_sub (a b : R) : d (a - b) = d a - d b := d.toAddHom.map_sub a b
theorem map_mul (a b : R) : d (a * b) = a * d b + b * d a := d.leibniz a b

@[simp]
theorem map_one : d 1 = 0 := by
  have h := d.map_mul 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

@[simp]
theorem map_natCast (n : ℕ) : d (n : R) = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp]
theorem map_intCast (n : ℤ) : d (n : R) = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp

theorem map_pow (d : RingDeriv R) (a : R) : ∀ n : ℕ, d (a ^ n) = (n : R) * a ^ (n - 1) * d a
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, RingDeriv.map_mul, map_pow d a (n + 1)]
    push_cast
    have hpow : a ^ (n + 1) = a ^ n * a := pow_succ a n
    rw [hpow]
    ring

theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) :=
  _root_.map_sum d.toAddHom f s

end RingDeriv

/-- `δS : RingDeriv S` lifts a base derivation `dK : RingDeriv K` along `algebraMap K S`. -/
structure IsDerivationLift {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (dK : RingDeriv K) (δS : RingDeriv S) : Prop where
  map_algebraMap : ∀ c : K, δS (algebraMap K S c) = algebraMap K S (dK c)

/-- `L : Ω[S⁄K] →+ Ω[S⁄K]` is the Lie derivative on relative Kähler 1-forms associated to a
lift `δS : RingDeriv S` of `dK`. -/
structure IsKaehlerLieDerivative {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (δS : RingDeriv S) (L : Ω[S⁄K] →+ Ω[S⁄K]) : Prop where
  map_D : ∀ s : S, L (KaehlerDifferential.D K S s) = KaehlerDifferential.D K S (δS s)
  leibniz_smul : ∀ (s : S) (ω : Ω[S⁄K]), L (s • ω) = (δS s) • ω + s • (L ω)

/-- Because `Ω[S⁄K]` is generated over `S` by `im(D K S)`, the Lie derivative `L` associated to
a lift `δS` is uniquely determined. -/
theorem isKaehlerLieDerivative_unique {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (δS : RingDeriv S) {L₁ L₂ : Ω[S⁄K] →+ Ω[S⁄K]}
    (h₁ : IsKaehlerLieDerivative (K := K) δS L₁)
    (h₂ : IsKaehlerLieDerivative (K := K) δS L₂) :
    L₁ = L₂ := by
  refine AddMonoidHom.ext fun ω => ?_
  have htop : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D K S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
  · rintro _ ⟨s, rfl⟩
    rw [h₁.map_D, h₂.map_D]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro s x _ hx
    rw [h₁.leibniz_smul, h₂.leibniz_smul, hx]

/-- An algebraic connection on a `K`-module `M` along a base derivation `dK : RingDeriv K`. -/
structure AlgebraicConnection (K : Type*) [CommRing K]
    (dK : RingDeriv K) (M : Type*) [AddCommGroup M] [Module K M] where
  nabla : M →+ M
  leibniz : ∀ (c : K) (m : M), nabla (c • m) = (dK c) • m + c • (nabla m)

/-- Descent of a Kähler Lie derivative `L` to an algebraic connection on `AlgebraicDeRhamH1 K S`. -/
def katzOdaConnectionOfLieDeriv {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (dK : RingDeriv K) (δS : RingDeriv S)
    (hlift : IsDerivationLift dK δS)
    (L : Ω[S⁄K] →+ Ω[S⁄K]) (hL : IsKaehlerLieDerivative (K := K) δS L) :
    AlgebraicConnection K dK (AlgebraicDeRhamH1 K S) where
  nabla := QuotientAddGroup.lift (ExactKaehlerSubmodule K S).toAddSubgroup
    ((Submodule.mkQ (ExactKaehlerSubmodule K S)).toAddMonoidHom.comp L)
    (by
      rintro _ ⟨s, rfl⟩
      change deRhamClass (K := K) (L (KaehlerDifferential.D K S s)) = 0
      rw [hL.map_D]
      exact deRhamClass_D_eq_zero (δS s))
  leibniz := by
    intro c η
    rcases Submodule.Quotient.mk_surjective _ η with ⟨ω, rfl⟩
    have hcs : c • ω = (algebraMap K S c) • ω := by
      rw [← IsScalarTower.algebraMap_smul S c ω]
    change deRhamClass (K := K) (L (c • ω)) =
      (dK c) • deRhamClass (K := K) ω + c • deRhamClass (K := K) (L ω)
    rw [hcs, hL.leibniz_smul, hlift.map_algebraMap]
    change deRhamClass (K := K) ((algebraMap K S (dK c)) • ω) +
        deRhamClass (K := K) ((algebraMap K S c) • L ω) =
      (dK c) • deRhamClass (K := K) ω + c • deRhamClass (K := K) (L ω)
    rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    rfl

@[simp]
theorem katzOdaConnectionOfLieDeriv_apply {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (dK : RingDeriv K) (δS : RingDeriv S)
    (hlift : IsDerivationLift dK δS)
    (L : Ω[S⁄K] →+ Ω[S⁄K]) (hL : IsKaehlerLieDerivative (K := K) δS L) (ω : Ω[S⁄K]) :
    (katzOdaConnectionOfLieDeriv dK δS hlift L hL).nabla (deRhamClass ω) = deRhamClass (L ω) :=
  rfl

/-- Cartan's magic formula in relative dimension 1 (`e : Ω[S⁄K] ≃ₗ[S] S`): any two lifts `δ₁, δ₂`
of the same base derivation `dK` induce the **exact same** Katz–Oda Gauss–Manin connection on
`AlgebraicDeRhamH1 K S`. -/
theorem katzOdaConnection_independent_of_lift {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (e : Ω[S⁄K] ≃ₗ[S] S)
    (dK : RingDeriv K)
    {δ₁ δ₂ : RingDeriv S}
    (hδ₁ : IsDerivationLift dK δ₁) (hδ₂ : IsDerivationLift dK δ₂)
    {L₁ L₂ : Ω[S⁄K] →+ Ω[S⁄K]}
    (hL₁ : IsKaehlerLieDerivative (K := K) δ₁ L₁)
    (hL₂ : IsKaehlerLieDerivative (K := K) δ₂ L₂) :
    (katzOdaConnectionOfLieDeriv dK δ₁ hδ₁ L₁ hL₁).nabla =
      (katzOdaConnectionOfLieDeriv dK δ₂ hδ₂ L₂ hL₂).nabla := by
  let vLin : S →ₗ[K] S :=
    { toFun := fun s => δ₁ s - δ₂ s
      map_add' := fun a b => by
        rw [RingDeriv.map_add, RingDeriv.map_add]
        abel
      map_smul' := fun c s => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [RingDeriv.map_mul, RingDeriv.map_mul, hδ₁.map_algebraMap, hδ₂.map_algebraMap]
        ring }
  let vDer : Derivation K S S :=
    { toLinearMap := vLin
      map_one_eq_zero' := by
        change δ₁ 1 - δ₂ 1 = 0
        simp
      leibniz' := fun a b => by
        change δ₁ (a * b) - δ₂ (a * b) = a • (δ₁ b - δ₂ b) + b • (δ₁ a - δ₂ a)
        rw [RingDeriv.map_mul, RingDeriv.map_mul]
        simp only [smul_eq_mul]
        ring }
  let ι_v : Ω[S⁄K] →ₗ[S] S := vDer.liftKaehlerDifferential
  have hι_D : ∀ s : S, ι_v (KaehlerDifferential.D K S s) = δ₁ s - δ₂ s :=
    Derivation.liftKaehlerDifferential_comp_D vDer
  have hwedge_zero : ∀ (s : S) (ω : Ω[S⁄K]),
      (δ₁ s - δ₂ s) • ω = (ι_v ω) • KaehlerDifferential.D K S s := by
    intro s ω
    apply e.injective
    rw [e.map_smul, e.map_smul, ← hι_D s, smul_eq_mul, smul_eq_mul]
    have hω : ω = (e ω) • e.symm 1 := by
      apply e.injective
      simp
    have hDs : KaehlerDifferential.D K S s = (e (KaehlerDifferential.D K S s)) • e.symm 1 := by
      apply e.injective
      simp
    have hι_ω : ι_v ω = e ω * ι_v (e.symm 1) := by
      conv_lhs => rw [hω]
      rw [ι_v.map_smul, smul_eq_mul]
    have hι_Ds : ι_v (KaehlerDifferential.D K S s) =
        e (KaehlerDifferential.D K S s) * ι_v (e.symm 1) := by
      conv_lhs => rw [hDs]
      rw [ι_v.map_smul, smul_eq_mul]
    rw [hι_ω, hι_Ds]
    ring
  have hCartan : ∀ ω : Ω[S⁄K], L₁ ω - L₂ ω = KaehlerDifferential.D K S (ι_v ω) := by
    intro ω
    have htop : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D K S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
    · rintro _ ⟨s, rfl⟩
      rw [hL₁.map_D, hL₂.map_D, hι_D, map_sub]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, map_add, map_add, ← hx, ← hy]
      abel
    · intro s x _ hx
      rw [hL₁.leibniz_smul, hL₂.leibniz_smul, map_smul, smul_eq_mul,
        (KaehlerDifferential.D K S).leibniz]
      have hsub :
          ((δ₁ s) • x + s • L₁ x) - ((δ₂ s) • x + s • L₂ x) =
            (δ₁ s - δ₂ s) • x + s • (L₁ x - L₂ x) := by
        rw [sub_smul, smul_sub]
        abel
      rw [hsub, hx, hwedge_zero s x, add_comm]
  refine AddMonoidHom.ext fun η => ?_
  rcases Submodule.Quotient.mk_surjective _ η with ⟨ω, rfl⟩
  change deRhamClass (K := K) (L₁ ω) = deRhamClass (K := K) (L₂ ω)
  rw [deRhamClass_eq_iff]
  exact ⟨ι_v ω, hCartan ω⟩

/-- Existence of the unique Kähler Lie derivative `L` on any smooth relative curve
(`e : Ω[S⁄K] ≃ₗ[S] S`) for a given lift `δS : RingDeriv S` of `dK`. -/
def mkCurveLieDerivative {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (e : Ω[S⁄K] ≃ₗ[S] S)
    (dK : RingDeriv K) (δS : RingDeriv S)
    (hlift : IsDerivationLift dK δS) :
    { L : Ω[S⁄K] →+ Ω[S⁄K] // IsKaehlerLieDerivative (K := K) δS L } := by
  let ω₀ : Ω[S⁄K] := e.symm 1
  let dω : Derivation K S S := e.toLinearMap.compDer (KaehlerDifferential.D K S)
  have hdω_apply : ∀ s : S, dω s = e (KaehlerDifferential.D K S s) := fun _ => rfl
  let commLin : S →ₗ[K] S :=
    { toFun := fun s => dω (δS s) - δS (dω s)
      map_add' := fun a b => by
        rw [RingDeriv.map_add, map_add, map_add, RingDeriv.map_add]
        abel
      map_smul' := fun c s => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        have hc_zero : dω (algebraMap K S c) = 0 := Derivation.map_algebraMap dω c
        have hdc_zero : dω (algebraMap K S (dK c)) = 0 := Derivation.map_algebraMap dω (dK c)
        rw [RingDeriv.map_mul δS, Derivation.leibniz dω]
        simp only [smul_eq_mul, hc_zero, mul_zero, add_zero]
        rw [map_add dω, Derivation.leibniz dω, Derivation.leibniz dω,
          RingDeriv.map_mul δS, hlift.map_algebraMap, hc_zero, hdc_zero]
        simp only [smul_eq_mul, mul_zero, add_zero]
        ring }
  let commDer : Derivation K S S :=
    { toLinearMap := commLin
      map_one_eq_zero' := by
        change dω (δS 1) - δS (dω 1) = 0
        simp
      leibniz' := fun a b => by
        change dω (δS (a * b)) - δS (dω (a * b)) =
          a • (dω (δS b) - δS (dω b)) + b • (dω (δS a) - δS (dω a))
        rw [RingDeriv.map_mul δS, Derivation.leibniz dω]
        simp only [smul_eq_mul]
        rw [map_add dω, Derivation.leibniz dω, Derivation.leibniz dω,
          RingDeriv.map_add δS, RingDeriv.map_mul δS, RingDeriv.map_mul δS]
        simp only [smul_eq_mul]
        ring }
  let κ : S := commDer.liftKaehlerDifferential ω₀
  have hκ : ∀ s : S, dω (δS s) - δS (dω s) = κ * dω s := by
    intro s
    have hs : KaehlerDifferential.D K S s = (dω s) • ω₀ := by
      apply e.injective
      simp [ω₀, hdω_apply]
    have hcomp : commDer.liftKaehlerDifferential (KaehlerDifferential.D K S s) =
        dω (δS s) - δS (dω s) :=
      Derivation.liftKaehlerDifferential_comp_D commDer s
    rw [← hcomp, hs, map_smul]
    change (dω s) * κ = κ * (dω s)
    ring
  let L : Ω[S⁄K] →+ Ω[S⁄K] :=
    { toFun := fun ω => (δS (e ω) + κ * (e ω)) • ω₀
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, RingDeriv.map_add, mul_add, ← add_smul]
        congr 1
        abel }
  refine ⟨L, ?_⟩
  refine ⟨?_, ?_⟩
  · intro s
    apply e.injective
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul, ω₀,
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    change δS (dω s) + κ * dω s = dω (δS s)
    have hκs := hκ s
    linear_combination -hκs
  · intro s ω
    apply e.injective
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul, map_add, ω₀,
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, RingDeriv.map_mul]
    ring

/-! ## 3. Filtered Modules with Connection, Matrix Models, and Horizontal Maps -/

/-- A filtered module `(M, F_fil, ∇)` over a differential ring `(K, dK)`, representing a
Hodge-filtered algebraic de Rham / Gauss–Manin module. -/
structure FilteredConnectionModule (K : Type*) [CommRing K]
    (dK : RingDeriv K) where
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [moduleK : Module K Carrier]
  conn : AlgebraicConnection K dK Carrier
  hodgeFil : Submodule K Carrier

attribute [instance] FilteredConnectionModule.addCommGroup
attribute [instance] FilteredConnectionModule.moduleK

/-- A horizontal (`∇`-intertwining) `K`-linear morphism between modules with connection. -/
structure HorizontalMap {K : Type*} [CommRing K] {dK : RingDeriv K}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (C₁ : AlgebraicConnection K dK M₁) (C₂ : AlgebraicConnection K dK M₂) where
  toLinearMap : M₁ →ₗ[K] M₂
  comm_nabla : ∀ m : M₁, C₂.nabla (toLinearMap m) = toLinearMap (C₁.nabla m)

/-- A filtered Gauss–Manin isomorphism: a `K`-linear equivalence intertwining the connections `∇`
and identifying the designated Hodge filtration subspaces (`Φ(F_source) = F_target`). -/
structure FilteredConnectionIso {K : Type*} [CommRing K] {dK : RingDeriv K}
    (M₁ M₂ : FilteredConnectionModule K dK) where
  equiv : M₁.Carrier ≃ₗ[K] M₂.Carrier
  comm_nabla : ∀ m : M₁.Carrier, M₂.conn.nabla (equiv m) = equiv (M₁.conn.nabla m)
  map_hodgeFil : Submodule.map equiv.toLinearMap M₁.hodgeFil = M₂.hodgeFil

/-- Symmetry of filtered Gauss–Manin isomorphism. -/
def FilteredConnectionIso.symm {K : Type*} [CommRing K] {dK : RingDeriv K}
    {M₁ M₂ : FilteredConnectionModule K dK} (e : FilteredConnectionIso M₁ M₂) :
    FilteredConnectionIso M₂ M₁ where
  equiv := e.equiv.symm
  comm_nabla m := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply, ← e.comm_nabla, e.equiv.apply_symm_apply]
  map_hodgeFil := by
    rw [← e.map_hodgeFil]
    ext x
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.equiv x, ⟨x, hx, rfl⟩, e.equiv.symm_apply_apply x⟩

/-- Transitivity of filtered Gauss–Manin isomorphism. -/
def FilteredConnectionIso.trans {K : Type*} [CommRing K] {dK : RingDeriv K}
    {M₁ M₂ M₃ : FilteredConnectionModule K dK}
    (e₁₂ : FilteredConnectionIso M₁ M₂) (e₂₃ : FilteredConnectionIso M₂ M₃) :
    FilteredConnectionIso M₁ M₃ where
  equiv := e₁₂.equiv.trans e₂₃.equiv
  comm_nabla m := by
    change M₃.conn.nabla (e₂₃.equiv (e₁₂.equiv m)) = e₂₃.equiv (e₁₂.equiv (M₁.conn.nabla m))
    rw [e₂₃.comm_nabla, e₁₂.comm_nabla]
  map_hodgeFil := by
    have hcomp : (e₁₂.equiv.trans e₂₃.equiv).toLinearMap =
        e₂₃.equiv.toLinearMap.comp e₁₂.equiv.toLinearMap := rfl
    rw [hcomp, Submodule.map_comp, e₁₂.map_hodgeFil, e₂₃.map_hodgeFil]

/-- Coordinate connection on `Fin n → K` with connection matrix `A : Matrix (Fin n) (Fin n) K`,
where `∇(e_j) = ∑_i A_{i,j} e_i`, so on coordinate vectors `∇(v)_i = dK(v_i) + (A *ᵥ v)_i`. -/
def matrixConnection {K : Type*} [CommRing K]
    (dK : RingDeriv K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    AlgebraicConnection K dK (Fin n → K) where
  nabla :=
    { toFun := fun v i => dK (v i) + ∑ j : Fin n, A i j * v j
      map_zero' := by
        ext i
        simp
      map_add' := fun v w => by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
        abel }
  leibniz := fun c v => by
    ext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      RingDeriv.map_mul, Pi.add_apply]
    have hsum : (∑ j : Fin n, A i j * (c * v j)) = c * ∑ j : Fin n, A i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring

/-! ## 4. Standard Derivation `d/dX` on `RatFunc ℚ` -/

/-- The quotient-rule expression `(p' * q - p * q') / q^2` in `RatFunc ℚ`. -/
def ratFuncQuotDeriv (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q)) /
  (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 2

theorem ratFuncQuotDeriv_wd {p₁ q₁ p₂ q₂ : ℚ[X]} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : p₁ * q₂ = p₂ * q₁) :
    ratFuncQuotDeriv p₁ q₁ = ratFuncQuotDeriv p₂ q₂ := by
  have hd : Polynomial.derivative (p₁ * q₂) = Polynomial.derivative (p₂ * q₁) :=
    congrArg Polynomial.derivative heq
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
  have hq₁' : algebraMap ℚ[X] (RatFunc ℚ) q₁ ≠ 0 := RatFunc.algebraMap_ne_zero hq₁
  have hq₂' : algebraMap ℚ[X] (RatFunc ℚ) q₂ ≠ 0 := RatFunc.algebraMap_ne_zero hq₂
  have heq' : algebraMap ℚ[X] (RatFunc ℚ) p₁ * algebraMap ℚ[X] (RatFunc ℚ) q₂ =
      algebraMap ℚ[X] (RatFunc ℚ) p₂ * algebraMap ℚ[X] (RatFunc ℚ) q₁ := by
    simpa [map_mul] using congrArg (algebraMap ℚ[X] (RatFunc ℚ)) heq
  have hd' :
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p₁) * algebraMap ℚ[X] (RatFunc ℚ) q₂ +
      algebraMap ℚ[X] (RatFunc ℚ) p₁ * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q₂) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p₂) * algebraMap ℚ[X] (RatFunc ℚ) q₁ +
      algebraMap ℚ[X] (RatFunc ℚ) p₂ * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q₁) := by
    simpa [map_add, map_mul] using congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hd
  unfold ratFuncQuotDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hq₁') (pow_ne_zero 2 hq₂')]
  linear_combination
    (algebraMap ℚ[X] (RatFunc ℚ) q₁ * algebraMap ℚ[X] (RatFunc ℚ) q₂) * hd' -
    (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q₂) * algebraMap ℚ[X] (RatFunc ℚ) q₁ +
      algebraMap ℚ[X] (RatFunc ℚ) q₂ * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q₁)) *
      heq'

theorem ratFuncQuotDeriv_mul (f g : RatFunc ℚ) :
    ratFuncQuotDeriv (f * g).num (f * g).denom =
      f * ratFuncQuotDeriv g.num g.denom + g * ratFuncQuotDeriv f.num f.denom := by
  have hf := RatFunc.denom_ne_zero f
  have hg := RatFunc.denom_ne_zero g
  have hfg := RatFunc.denom_ne_zero (f * g)
  have hrel := RatFunc.num_denom_mul f g
  rw [ratFuncQuotDeriv_wd hfg (mul_ne_zero hf hg) hrel]
  let fn := algebraMap ℚ[X] (RatFunc ℚ) f.num
  let fd := algebraMap ℚ[X] (RatFunc ℚ) f.denom
  let gn := algebraMap ℚ[X] (RatFunc ℚ) g.num
  let gd := algebraMap ℚ[X] (RatFunc ℚ) g.denom
  have hf_eq : f = fn / fd := (RatFunc.num_div_denom f).symm
  have hg_eq : g = gn / gd := (RatFunc.num_div_denom g).symm
  have hfd : fd ≠ 0 := RatFunc.algebraMap_ne_zero hf
  have hgd : gd ≠ 0 := RatFunc.algebraMap_ne_zero hg
  rw [show f * ratFuncQuotDeriv g.num g.denom + g * ratFuncQuotDeriv f.num f.denom =
    (fn / fd) * ratFuncQuotDeriv g.num g.denom + (gn / gd) * ratFuncQuotDeriv f.num f.denom by
    rw [← hf_eq, ← hg_eq]]
  unfold ratFuncQuotDeriv
  simp only [map_add, map_mul, Polynomial.derivative_mul]
  change ((algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) * gn +
      fn * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative g.num)) * (fd * gd) -
      fn * gn * (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom) * gd +
      fd * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative g.denom))) / (fd * gd) ^ 2 =
    (fn / fd) * ((algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative g.num) * gd -
      gn * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative g.denom)) / gd ^ 2) +
    (gn / gd) * ((algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) * fd -
      fn * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom)) / fd ^ 2)
  field_simp [hfd, hgd]
  ring

/-- The additive map underlying `ratFuncDeriv`. -/
def ratFuncDerivAddHom : RatFunc ℚ →+ RatFunc ℚ where
  toFun f := ratFuncQuotDeriv f.num f.denom
  map_zero' := by
    simp [ratFuncQuotDeriv, RatFunc.num_zero, RatFunc.denom_zero]
  map_add' f g := by
    have hf := RatFunc.denom_ne_zero f
    have hg := RatFunc.denom_ne_zero g
    have hfg := RatFunc.denom_ne_zero (f + g)
    have hrel := RatFunc.num_denom_add f g
    rw [ratFuncQuotDeriv_wd hfg (mul_ne_zero hf hg) hrel]
    unfold ratFuncQuotDeriv
    have hf' : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hf
    have hg' : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hg
    simp only [map_add, map_mul, Polynomial.derivative_mul]
    field_simp [hf', hg']
    ring

/-- The canonical derivation `d/dX` on `RatFunc ℚ`. -/
def ratFuncDeriv : RingDeriv (RatFunc ℚ) where
  toAddHom := ratFuncDerivAddHom
  leibniz := ratFuncQuotDeriv_mul

@[simp]
theorem ratFuncDeriv_algebraMap (p : ℚ[X]) :
    ratFuncDeriv (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p) := by
  change ratFuncQuotDeriv (algebraMap ℚ[X] (RatFunc ℚ) p).num
    (algebraMap ℚ[X] (RatFunc ℚ) p).denom = _
  simp [ratFuncQuotDeriv, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

theorem ratFuncDeriv_div (p q : ℚ[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      ratFuncQuotDeriv p q := by
  let f := algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q
  have hrel : f.num * q = p * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  exact ratFuncQuotDeriv_wd (RatFunc.denom_ne_zero f) hq hrel

@[simp]
theorem ratFuncDeriv_X : ratFuncDeriv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]

@[simp]
theorem ratFuncDeriv_C (c : ℚ) : ratFuncDeriv (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ratFuncDeriv_algebraMap, Polynomial.derivative_C, map_zero]


/-! ## 5. Matrix Gauge Equivalence, Block-Triangular Inverses, and Kronecker Sums -/

/-- A gauge matrix `P` satisfying `P' + B * P = P * A` induces a horizontal linear map
`v ↦ P *ᵥ v` from `matrixConnection dK A` to `matrixConnection dK B`. -/
def horizontalMapOfMatrixGauge {K : Type*} [CommRing K] (dK : RingDeriv K)
    {m n : ℕ} (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (P : Matrix (Fin n) (Fin m) K)
    (hgauge : ∀ (i : Fin n) (j : Fin m),
      dK (P i j) + ∑ k : Fin n, B i k * P k j = ∑ k : Fin m, P i k * A k j) :
    HorizontalMap (matrixConnection dK A) (matrixConnection dK B) where
  toLinearMap := Matrix.mulVecLin P
  comm_nabla v := by
    ext i
    change dK (∑ j : Fin m, P i j * v j) + ∑ k : Fin n, B i k * (∑ j : Fin m, P k j * v j) =
      ∑ k : Fin m, P i k * (dK (v k) + ∑ j : Fin m, A k j * v j)
    rw [RingDeriv.map_sum]
    have h1 : (∑ j : Fin m, dK (P i j * v j)) =
        (∑ j : Fin m, P i j * dK (v j)) + ∑ j : Fin m, dK (P i j) * v j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RingDeriv.map_mul]
      ring
    have h2 : (∑ k : Fin n, B i k * (∑ j : Fin m, P k j * v j)) =
        ∑ j : Fin m, (∑ k : Fin n, B i k * P k j) * v j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have h3 : (∑ k : Fin m, P i k * (dK (v k) + ∑ j : Fin m, A k j * v j)) =
        (∑ j : Fin m, P i j * dK (v j)) + ∑ j : Fin m, (∑ k : Fin m, P i k * A k j) * v j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, h3, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, hgauge i j]

/-- The matrix representing a horizontal map between coordinate matrix connections. -/
def matrixOfHorizontalMap {K : Type*} [CommRing K] {dK : RingDeriv K}
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin n) (Fin n) K}
    (Φ : HorizontalMap (matrixConnection dK A) (matrixConnection dK B)) :
    Matrix (Fin n) (Fin m) K :=
  fun i j => Φ.toLinearMap (Pi.single j 1) i

theorem gauge_eq_of_horizontalMap {K : Type*} [CommRing K] {dK : RingDeriv K}
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin n) (Fin n) K}
    (Φ : HorizontalMap (matrixConnection dK A) (matrixConnection dK B))
    (i : Fin n) (j : Fin m) :
    dK (matrixOfHorizontalMap Φ i j) + ∑ k : Fin n, B i k * matrixOfHorizontalMap Φ k j =
      ∑ k : Fin m, matrixOfHorizontalMap Φ i k * A k j := by
  have hcomm := congrFun (Φ.comm_nabla (Pi.single j (1 : K))) i
  have hlhs : (matrixConnection dK B).nabla (Φ.toLinearMap (Pi.single j 1)) i =
      dK (matrixOfHorizontalMap Φ i j) + ∑ k : Fin n, B i k * matrixOfHorizontalMap Φ k j := rfl
  have hrhs_vec : (matrixConnection dK A).nabla (Pi.single j 1) =
      ∑ k : Fin m, (A k j) • (Pi.single k (1 : K)) := by
    ext r
    change dK ((Pi.single j (1 : K) : Fin m → K) r) +
        ∑ s : Fin m, A r s * (Pi.single j (1 : K) : Fin m → K) s =
      (∑ k : Fin m, (A k j) • (Pi.single k (1 : K) : Fin m → K)) r
    have hd0 : dK ((Pi.single j (1 : K) : Fin m → K) r) = 0 := by
      by_cases hr : r = j
      · subst hr; simp
      · simp [Pi.single_eq_of_ne hr]
    rw [hd0, zero_add, Finset.sum_eq_single j]
    · simp [Finset.sum_apply, Pi.single_apply]
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hlhs, hrhs_vec, map_sum] at hcomm
  rw [hcomm, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  change A k j * matrixOfHorizontalMap Φ i k = matrixOfHorizontalMap Φ i k * A k j
  ring

theorem horizontalMap_eq_zero_of_matrix_eq_zero {K : Type*} [CommRing K] {dK : RingDeriv K}
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin n) (Fin n) K}
    (Φ : HorizontalMap (matrixConnection dK A) (matrixConnection dK B))
    (hM : matrixOfHorizontalMap Φ = 0) :
    Φ.toLinearMap = 0 := by
  ext j i
  change matrixOfHorizontalMap Φ i j = 0
  rw [hM]
  rfl

/-- An invertible matrix gauge `P` (`P * P_inv = 1`, `P_inv * P = 1`) preserving a submodule `F`
in both directions gives a `FilteredConnectionIso`. -/
def filteredConnectionIsoOfMatrixGauge {K : Type*} [CommRing K] (dK : RingDeriv K)
    {n : ℕ} (A B P P_inv : Matrix (Fin n) (Fin n) K)
    (F : Submodule K (Fin n → K))
    (hPP : P * P_inv = 1) (hPinvP : P_inv * P = 1)
    (hgauge : ∀ i j : Fin n,
      dK (P i j) + ∑ k : Fin n, B i k * P k j = ∑ k : Fin n, P i k * A k j)
    (hF : ∀ v ∈ F, P.mulVec v ∈ F)
    (hFinv : ∀ v ∈ F, P_inv.mulVec v ∈ F) :
    FilteredConnectionIso
      ⟨Fin n → K, matrixConnection dK A, F⟩
      ⟨Fin n → K, matrixConnection dK B, F⟩ where
  equiv :=
    { toLinearMap := Matrix.mulVecLin P
      invFun := Matrix.mulVecLin P_inv
      left_inv := fun v => by
        change P_inv.mulVec (P.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
      right_inv := fun v => by
        change P.mulVec (P_inv.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec] }
  comm_nabla := (horizontalMapOfMatrixGauge dK A B P hgauge).comm_nabla
  map_hodgeFil := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hF v hv
    · intro w hw
      refine ⟨P_inv.mulVec w, hFinv w hw, ?_⟩
      change P.mulVec (P_inv.mulVec w) = w
      rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]

/-- Scalar gauge twist by a unit `s : Kˣ` with logarithmic derivative `dK s = a * s` identifies
`matrixConnection dK A` with `matrixConnection dK (A - a • 1)` while preserving every submodule. -/
def scalarUnitGaugeIso {K : Type*} [CommRing K] (dK : RingDeriv K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (F : Submodule K (Fin n → K))
    (s : Kˣ) (a : K) (hs : dK (s : K) = a * (s : K)) :
    FilteredConnectionIso
      ⟨Fin n → K, matrixConnection dK A, F⟩
      ⟨Fin n → K, matrixConnection dK (A - a • (1 : Matrix (Fin n) (Fin n) K)), F⟩ := by
  let P : Matrix (Fin n) (Fin n) K := (s : K) • (1 : Matrix (Fin n) (Fin n) K)
  let P_inv : Matrix (Fin n) (Fin n) K := ((↑s⁻¹ : K)) • (1 : Matrix (Fin n) (Fin n) K)
  refine filteredConnectionIsoOfMatrixGauge dK A (A - a • 1) P P_inv F ?_ ?_ ?_ ?_ ?_
  · rw [smul_mul_smul_comm, Units.mul_inv, one_smul, one_mul]
  · rw [smul_mul_smul_comm, Units.inv_mul, one_smul, one_mul]
  · intro i j
    have hPij : dK (P i j) = if i = j then a * (s : K) else 0 := by
      by_cases hij : i = j
      · subst hij; simp [P, hs]
      · simp [P, hij]
    have hsum1 : (∑ k : Fin n, (A - a • (1 : Matrix (Fin n) (Fin n) K)) i k * P k j) =
        ((A i j - if i = j then a else 0) * (s : K)) := by
      rw [Finset.sum_eq_single j]
      · simp [P, Matrix.one_apply]
      · intro k _ hk; simp [P, Matrix.one_apply_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsum2 : (∑ k : Fin n, P i k * A k j) = (s : K) * A i j := by
      rw [Finset.sum_eq_single i]
      · simp [P]
      · intro k _ hk; simp [P, Matrix.one_apply_ne (Ne.symm hk)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hPij, hsum1, hsum2]
    split_ifs <;> ring
  · intro v hv
    have hPv : P.mulVec v = (s : K) • v := by
      simp [P, Matrix.smul_mulVec]
    rw [hPv]
    exact F.smul_mem (s : K) hv
  · intro v hv
    have hPv : P_inv.mulVec v = (↑s⁻¹ : K) • v := by
      simp [P_inv, Matrix.smul_mulVec]
    rw [hPv]
    exact F.smul_mem (↑s⁻¹ : K) hv

/-- The rank-4 first-half Hodge filtration `{ v : Fin 8 → K | ∀ i ≥ 4, v i = 0 }`. -/
def firstHalfSubmodule8 (K : Type*) [CommRing K] : Submodule K (Fin 8 → K) where
  carrier := { v | ∀ i : Fin 8, 4 ≤ i.val → v i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  smul_mem' := fun c _ ha i hi => by simp [ha i hi]

theorem mulVec_mem_firstHalfSubmodule8 {K : Type*} [CommRing K]
    (P : Matrix (Fin 8) (Fin 8) K)
    (hLL : ∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P i j = 0)
    {v : Fin 8 → K} (hv : v ∈ firstHalfSubmodule8 K) :
    P.mulVec v ∈ firstHalfSubmodule8 K := by
  intro i hi
  change ∑ j : Fin 8, P i j * v j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < 4
  · rw [hLL i j hi hj, zero_mul]
  · rw [hv j (Nat.le_of_not_lt hj), mul_zero]

/-- Upper-left `4 × 4` block of an `8 × 8` matrix. -/
def upperLeft4 {K : Type*} (P : Matrix (Fin 8) (Fin 8) K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => P ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

/-- Upper-right `4 × 4` block of an `8 × 8` matrix. -/
def upperRight4 {K : Type*} (P : Matrix (Fin 8) (Fin 8) K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => P ⟨i.val, by omega⟩ ⟨j.val + 4, by omega⟩

/-- Lower-right `4 × 4` block of an `8 × 8` matrix. -/
def lowerRight4 {K : Type*} (P : Matrix (Fin 8) (Fin 8) K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => P ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩

/-- Explicit block-upper-triangular inverse of an `8 × 8` matrix `P` with zero lower-left `4 × 4`
block, built from the `4 × 4` inverses `R₁₁` of `upperLeft4 P` and `R₂₂` of `lowerRight4 P`. -/
def assembleBlockUpper8 {K : Type*} [CommRing K]
    (R₁₁ R₁₂ R₂₂ : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 8) (Fin 8) K :=
  fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then R₁₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else R₁₂ ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩
    else
      if hj : j.val < 4 then 0
      else R₂₂ ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩

theorem assembleBlockUpper8_lowerLeft_zero {K : Type*} [CommRing K]
    (R₁₁ R₁₂ R₂₂ : Matrix (Fin 4) (Fin 4) K)
    (i j : Fin 8) (hi : 4 ≤ i.val) (hj : j.val < 4) :
    assembleBlockUpper8 R₁₁ R₁₂ R₂₂ i j = 0 := by
  have hni : ¬ i.val < 4 := by omega
  simp [assembleBlockUpper8, hni, hj]

private theorem fin8_sum_split {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    (∑ k : Fin 8, f k) =
      (∑ a : Fin 4, f ⟨a.val, by omega⟩) + (∑ b : Fin 4, f ⟨b.val + 4, by omega⟩) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd]
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [h3, Nat.reduceAdd]
  abel

theorem blockUpper8_mul_inv {K : Type*} [CommRing K]
    (P : Matrix (Fin 8) (Fin 8) K)
    (hLL : ∀ i j : Fin 8, 4 ≤ i.val → j.val < 4 → P i j = 0)
    (R₁₁ R₂₂ : Matrix (Fin 4) (Fin 4) K)
    (h11R : upperLeft4 P * R₁₁ = 1) (hR11 : R₁₁ * upperLeft4 P = 1)
    (h22R : lowerRight4 P * R₂₂ = 1) (hR22 : R₂₂ * lowerRight4 P = 1) :
    let P_inv := assembleBlockUpper8 R₁₁ (-(R₁₁ * upperRight4 P * R₂₂)) R₂₂
    P * P_inv = 1 ∧ P_inv * P = 1 := by
  intro P_inv
  let R₁₂ : Matrix (Fin 4) (Fin 4) K := -(R₁₁ * upperRight4 P * R₂₂)
  have hPinv_def : P_inv = assembleBlockUpper8 R₁₁ R₁₂ R₂₂ := rfl
  constructor
  · ext i j
    change ∑ k : Fin 8, P i k * P_inv k j = (1 : Matrix (Fin 8) (Fin 8) K) i j
    rw [fin8_sum_split]
    by_cases hi : i.val < 4
    · by_cases hj : j.val < 4
      · have hs1 : (∑ a : Fin 4, P i ⟨a.val, by omega⟩ * P_inv ⟨a.val, by omega⟩ j) =
            (upperLeft4 P * R₁₁) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : a.val < 4 := a.isLt
          simp [hPinv_def, assembleBlockUpper8, ha, hj, upperLeft4]
        have hs2 : (∑ b : Fin 4, P i ⟨b.val + 4, by omega⟩ * P_inv ⟨b.val + 4, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnb : ¬ (b.val + 4 < 4) := by omega
          simp [hPinv_def, assembleBlockUpper8, hnb, hj]
        rw [hs1, hs2, add_zero, h11R]
        simp [Matrix.one_apply, Fin.ext_iff]
      · have hs1 : (∑ a : Fin 4, P i ⟨a.val, by omega⟩ * P_inv ⟨a.val, by omega⟩ j) =
            (upperLeft4 P * R₁₂) ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : a.val < 4 := a.isLt
          simp [hPinv_def, assembleBlockUpper8, ha, hj, upperLeft4]
        have hs2 : (∑ b : Fin 4, P i ⟨b.val + 4, by omega⟩ * P_inv ⟨b.val + 4, by omega⟩ j) =
            (upperRight4 P * R₂₂) ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hnb : ¬ (b.val + 4 < 4) := by omega
          have hbj : b.val + 4 - 4 = b.val := by omega
          simp [hPinv_def, assembleBlockUpper8, hnb, hj, hbj, upperRight4]
        have hcancel : upperLeft4 P * R₁₂ + upperRight4 P * R₂₂ = 0 := by
          dsimp [R₁₂]
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h11R, Matrix.one_mul,
            neg_add_cancel]
        have hij_ne : i ≠ j := by intro h; subst h; exact hj hi
        rw [hs1, hs2, ← Matrix.add_apply, hcancel, Matrix.zero_apply, Matrix.one_apply_ne hij_ne]
    · have h4i : 4 ≤ i.val := Nat.le_of_not_lt hi
      have hs1 : (∑ a : Fin 4, P i ⟨a.val, by omega⟩ * P_inv ⟨a.val, by omega⟩ j) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hLL i ⟨a.val, by omega⟩ h4i a.isLt, zero_mul]
      rw [hs1, zero_add]
      by_cases hj : j.val < 4
      · have hs2 : (∑ b : Fin 4, P i ⟨b.val + 4, by omega⟩ * P_inv ⟨b.val + 4, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnb : ¬ (b.val + 4 < 4) := by omega
          simp [hPinv_def, assembleBlockUpper8, hnb, hj]
        have hij_ne : i ≠ j := by intro h; subst h; exact hi hj
        rw [hs2, Matrix.one_apply_ne hij_ne]
      · have hs2 : (∑ b : Fin 4, P i ⟨b.val + 4, by omega⟩ * P_inv ⟨b.val + 4, by omega⟩ j) =
            (lowerRight4 P * R₂₂) ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hnb : ¬ (b.val + 4 < 4) := by omega
          have hbj : b.val + 4 - 4 = b.val := by omega
          have hi4 : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := by ext; simp; omega
          simp [hPinv_def, assembleBlockUpper8, hnb, hj, hbj, lowerRight4, hi4]
        rw [hs2, h22R]
        have heq_iff : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨j.val - 4, by omega⟩ ↔ i = j := by
          simp [Fin.ext_iff]; omega
        simp [Matrix.one_apply, heq_iff]
  · ext i j
    change ∑ k : Fin 8, P_inv i k * P k j = (1 : Matrix (Fin 8) (Fin 8) K) i j
    rw [fin8_sum_split]
    by_cases hi : i.val < 4
    · by_cases hj : j.val < 4
      · have hs1 : (∑ a : Fin 4, P_inv i ⟨a.val, by omega⟩ * P ⟨a.val, by omega⟩ j) =
            (R₁₁ * upperLeft4 P) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : a.val < 4 := a.isLt
          simp [hPinv_def, assembleBlockUpper8, hi, ha, upperLeft4]
        have hs2 : (∑ b : Fin 4, P_inv i ⟨b.val + 4, by omega⟩ * P ⟨b.val + 4, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          have hb4 : 4 ≤ (⟨b.val + 4, by omega⟩ : Fin 8).val := by simp
          rw [hLL ⟨b.val + 4, by omega⟩ j hb4 hj, mul_zero]
        rw [hs1, hs2, add_zero, hR11]
        simp [Matrix.one_apply, Fin.ext_iff]
      · have hs1 : (∑ a : Fin 4, P_inv i ⟨a.val, by omega⟩ * P ⟨a.val, by omega⟩ j) =
            (R₁₁ * upperRight4 P) ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : a.val < 4 := a.isLt
          have hj4 : (⟨j.val - 4 + 4, by omega⟩ : Fin 8) = j := by ext; simp; omega
          simp [hPinv_def, assembleBlockUpper8, hi, ha, upperRight4, hj4]
        have hs2 : (∑ b : Fin 4, P_inv i ⟨b.val + 4, by omega⟩ * P ⟨b.val + 4, by omega⟩ j) =
            (R₁₂ * lowerRight4 P) ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hnb : ¬ (b.val + 4 < 4) := by omega
          have hbj : b.val + 4 - 4 = b.val := by omega
          have hj4 : (⟨j.val - 4 + 4, by omega⟩ : Fin 8) = j := by ext; simp; omega
          simp [hPinv_def, assembleBlockUpper8, hi, hnb, hbj, lowerRight4, hj4]
        have hcancel : R₁₁ * upperRight4 P + R₁₂ * lowerRight4 P = 0 := by
          dsimp [R₁₂]
          rw [Matrix.neg_mul, Matrix.mul_assoc, hR22, Matrix.mul_one, add_neg_cancel]
        have hij_ne : i ≠ j := by intro h; subst h; exact hj hi
        rw [hs1, hs2, ← Matrix.add_apply, hcancel, Matrix.zero_apply, Matrix.one_apply_ne hij_ne]
    · by_cases hj : j.val < 4
      · have hs1 : (∑ a : Fin 4, P_inv i ⟨a.val, by omega⟩ * P ⟨a.val, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have ha : a.val < 4 := a.isLt
          simp [hPinv_def, assembleBlockUpper8, hi, ha]
        have hs2 : (∑ b : Fin 4, P_inv i ⟨b.val + 4, by omega⟩ * P ⟨b.val + 4, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          have hb4 : 4 ≤ (⟨b.val + 4, by omega⟩ : Fin 8).val := by simp
          rw [hLL ⟨b.val + 4, by omega⟩ j hb4 hj, mul_zero]
        have hij_ne : i ≠ j := by intro h; subst h; exact hi hj
        rw [hs1, hs2, add_zero, Matrix.one_apply_ne hij_ne]
      · have hs1 : (∑ a : Fin 4, P_inv i ⟨a.val, by omega⟩ * P ⟨a.val, by omega⟩ j) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have ha : a.val < 4 := a.isLt
          simp [hPinv_def, assembleBlockUpper8, hi, ha]
        have hs2 : (∑ b : Fin 4, P_inv i ⟨b.val + 4, by omega⟩ * P ⟨b.val + 4, by omega⟩ j) =
            (R₂₂ * lowerRight4 P) ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hnb : ¬ (b.val + 4 < 4) := by omega
          have hbj : b.val + 4 - 4 = b.val := by omega
          have hj4 : (⟨j.val - 4 + 4, by omega⟩ : Fin 8) = j := by ext; simp; omega
          simp [hPinv_def, assembleBlockUpper8, hi, hnb, hbj, lowerRight4, hj4]
        rw [hs1, zero_add, hs2, hR22]
        have heq_iff : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨j.val - 4, by omega⟩ ↔ i = j := by
          simp [Fin.ext_iff]; omega
        simp [Matrix.one_apply, heq_iff]

/-- Explicit `8 × 8` Kronecker sum `A₁ ⊗ I₂ ⊗ I₂ + I₂ ⊗ A₂ ⊗ I₂ + I₂ ⊗ I₂ ⊗ A₃` representing
the tensor product connection on `V₁ ⊗ V₂ ⊗ V₃` in lexicographic basis `4*b₀ + 2*b₁ + b₂`. -/
def kroneckerSum3 {K : Type*} [CommRing K]
    (A₁ A₂ A₃ : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 8) (Fin 8) K :=
  fun i j =>
    let i₀ : Fin 2 := ⟨i.val / 4, by omega⟩
    let i₁ : Fin 2 := ⟨(i.val / 2) % 2, by omega⟩
    let i₂ : Fin 2 := ⟨i.val % 2, by omega⟩
    let j₀ : Fin 2 := ⟨j.val / 4, by omega⟩
    let j₁ : Fin 2 := ⟨(j.val / 2) % 2, by omega⟩
    let j₂ : Fin 2 := ⟨j.val % 2, by omega⟩
    (if i₁ = j₁ ∧ i₂ = j₂ then A₁ i₀ j₀ else 0) +
    (if i₀ = j₀ ∧ i₂ = j₂ then A₂ i₁ j₁ else 0) +
    (if i₀ = j₀ ∧ i₁ = j₁ then A₃ i₂ j₂ else 0)

/-! ## 6. Kummer Radical Extensions `K[T] / (Tⁿ - u)` -/

/-- The Kummer radical extension ring `K[T] ⧸ (Tⁿ - u)` over `K`. -/
abbrev KummerRing (K : Type*) [CommRing K] (n : ℕ) (u : K) : Type _ :=
  K[X] ⧸ Ideal.span ({X ^ n - C u} : Set K[X])

/-- The canonical `n`-th root generator `T mod (Tⁿ - u)` in `KummerRing K n u`. -/
def kummerRoot (K : Type*) [CommRing K] (n : ℕ) (u : K) : KummerRing K n u :=
  Ideal.Quotient.mk (Ideal.span ({X ^ n - C u} : Set K[X])) X

theorem kummerRoot_pow (K : Type*) [CommRing K] (n : ℕ) (u : K) :
    (kummerRoot K n u) ^ n = algebraMap K (KummerRing K n u) u := by
  have hzero : Ideal.Quotient.mk (Ideal.span ({X ^ n - C u} : Set K[X])) (X ^ n - C u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_pow] at hzero
  exact sub_eq_zero.mp hzero

theorem kummerRing_nontrivial {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) (u : K) :
    Nontrivial (KummerRing K n u) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h10
  have hmem : (1 : K[X]) ∈ Ideal.span ({X ^ n - C u} : Set K[X]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h10
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hmonic : (X ^ n - C u : K[X]).Monic := Polynomial.monic_X_pow_sub_C u (by omega)
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact one_ne_zero hq
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_one, hmonic.natDegree_mul' hq0,
    Polynomial.natDegree_X_pow_sub_C] at hdeg
  omega

/-- When `n > 0` and `u ≠ 0` in a field `K`, `kummerRoot K n u` is an explicit unit in
`KummerRing K n u`. -/
def kummerRootUnit {K : Type*} [Field K] (n : ℕ) (u : K) (hn : 0 < n) (hu : u ≠ 0) :
    (KummerRing K n u)ˣ where
  val := kummerRoot K n u
  inv := algebraMap K (KummerRing K n u) u⁻¹ * (kummerRoot K n u) ^ (n - 1)
  val_inv := by
    have hpow : kummerRoot K n u * (kummerRoot K n u) ^ (n - 1) = (kummerRoot K n u) ^ n := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    calc kummerRoot K n u * (algebraMap K (KummerRing K n u) u⁻¹ * (kummerRoot K n u) ^ (n - 1))
        = algebraMap K (KummerRing K n u) u⁻¹ * (kummerRoot K n u * (kummerRoot K n u) ^ (n - 1)) := by ring
      _ = algebraMap K (KummerRing K n u) u⁻¹ * (kummerRoot K n u) ^ n := by rw [hpow]
      _ = algebraMap K (KummerRing K n u) (u⁻¹ * u) := by rw [kummerRoot_pow, ← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hu, map_one]
  inv_val := by
    have hpow : (kummerRoot K n u) ^ (n - 1) * kummerRoot K n u = (kummerRoot K n u) ^ n := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    calc (algebraMap K (KummerRing K n u) u⁻¹ * (kummerRoot K n u) ^ (n - 1)) * kummerRoot K n u
        = algebraMap K (KummerRing K n u) u⁻¹ * ((kummerRoot K n u) ^ (n - 1) * kummerRoot K n u) := by ring
      _ = algebraMap K (KummerRing K n u) (u⁻¹ * u) := by rw [hpow, kummerRoot_pow, ← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hu, map_one]

/-- Coefficient-wise application of a base derivation `dK : RingDeriv K` to `K[X]` (underlying map). -/
def polyCoeffDerivFun {K : Type*} [CommRing K] (dK : RingDeriv K) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (dK (p.coeff i))

theorem coeff_polyCoeffDerivFun {K : Type*} [CommRing K]
    (dK : RingDeriv K) (p : K[X]) (k : ℕ) :
    (polyCoeffDerivFun dK p).coeff k = dK (p.coeff k) := by
  unfold polyCoeffDerivFun
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Polynomial.coeff_monomial, hik]
    · intro hk'; exact absurd hk hk'
  · rw [Finset.sum_eq_zero]
    · have hlt : p.natDegree < k := by
        rw [Finset.mem_range] at hk
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, RingDeriv.map_zero]
    · intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [Polynomial.coeff_monomial, hik]

/-- Coefficient-wise application of a base derivation `dK : RingDeriv K` to `K[X]`. -/
def polyCoeffDeriv {K : Type*} [CommRing K] (dK : RingDeriv K) : K[X] →+ K[X] where
  toFun := polyCoeffDerivFun dK
  map_zero' := by
    ext k
    simp [coeff_polyCoeffDerivFun]
  map_add' p q := by
    ext k
    simp [coeff_polyCoeffDerivFun]

@[simp]
theorem coeff_polyCoeffDeriv {K : Type*} [CommRing K] (dK : RingDeriv K) (p : K[X]) (k : ℕ) :
    (polyCoeffDeriv dK p).coeff k = dK (p.coeff k) :=
  coeff_polyCoeffDerivFun dK p k

theorem polyCoeffDeriv_mul {K : Type*} [CommRing K] (dK : RingDeriv K) (p q : K[X]) :
    polyCoeffDeriv dK (p * q) = p * polyCoeffDeriv dK q + q * polyCoeffDeriv dK p := by
  ext k
  simp only [coeff_polyCoeffDeriv, Polynomial.coeff_add, Polynomial.coeff_mul,
    RingDeriv.map_sum, RingDeriv.map_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

@[simp]
theorem polyCoeffDeriv_C {K : Type*} [CommRing K] (dK : RingDeriv K) (c : K) :
    polyCoeffDeriv dK (C c) = C (dK c) := by
  ext k
  rcases k with _ | k <;> simp [coeff_polyCoeffDeriv]

@[simp]
theorem polyCoeffDeriv_X_pow {K : Type*} [CommRing K] (dK : RingDeriv K) (n : ℕ) :
    polyCoeffDeriv dK (X ^ n) = 0 := by
  ext k
  rw [coeff_polyCoeffDeriv, Polynomial.coeff_X_pow]
  split_ifs <;> simp

/-- Total derivation on `K[X]` extending `dK` on coefficients and sending `X ↦ x'`. -/
def polyTotalDeriv {K : Type*} [CommRing K] (dK : RingDeriv K) (x' : K[X]) : RingDeriv K[X] where
  toAddHom :=
    { toFun := fun p => polyCoeffDeriv dK p + Polynomial.derivative p * x'
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [map_add, add_mul]
        abel }
  leibniz p q := by
    change polyCoeffDeriv dK (p * q) + Polynomial.derivative (p * q) * x' =
      p * (polyCoeffDeriv dK q + Polynomial.derivative q * x') +
      q * (polyCoeffDeriv dK p + Polynomial.derivative p * x')
    rw [polyCoeffDeriv_mul, Polynomial.derivative_mul]
    ring

/-- The lifted derivation on `KummerRing K n u = K[T] / (Tⁿ - u)` sending `T ↦ (u' / (n u)) T`. -/
def kummerDeriv {K : Type*} [Field K] (dK : RingDeriv K)
    (n : ℕ) (u : K) (hn_char : (n : K) ≠ 0) (hu : u ≠ 0) :
    RingDeriv (KummerRing K n u) := by
  let f : K[X] := X ^ n - C u
  let I : Ideal K[X] := Ideal.span ({f} : Set K[X])
  let x' : K[X] := C (dK u / ((n : K) * u)) * X
  let D : RingDeriv K[X] := polyTotalDeriv dK x'
  have hDf : D f = C (dK u / u) * f := by
    change polyCoeffDeriv dK (X ^ n - C u) + Polynomial.derivative (X ^ n - C u) * x' =
      C (dK u / u) * (X ^ n - C u)
    rw [map_sub, polyCoeffDeriv_X_pow, polyCoeffDeriv_C, zero_sub,
      map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    have hpow : (X : K[X]) ^ (n - 1) * X = X ^ n := by
      cases n with
      | zero => exact absurd (by simp : ((0 : ℕ) : K) = 0) hn_char
      | succ k => simp [pow_succ]
    have hC1 : C (n : K) * (X : K[X]) ^ (n - 1) * x' = C (dK u / u) * X ^ n := by
      calc C (n : K) * (X : K[X]) ^ (n - 1) * (C (dK u / ((n : K) * u)) * X)
          = (C (n : K) * C (dK u / ((n : K) * u))) * ((X : K[X]) ^ (n - 1) * X) := by ring
        _ = C ((n : K) * (dK u / ((n : K) * u))) * X ^ n := by rw [← map_mul, hpow]
        _ = C (dK u / u) * X ^ n := by
          congr 1
          field_simp [hn_char, hu]
    rw [hC1]
    have hC2 : C (dK u / u) * C u = C (dK u) := by
      rw [← map_mul, div_mul_cancel₀ _ hu]
    calc -C (dK u) + C (dK u / u) * X ^ n
        = C (dK u / u) * X ^ n - C (dK u / u) * C u := by rw [hC2]; ring
      _ = C (dK u / u) * (X ^ n - C u) := by ring
  let qHom : KummerRing K n u →+ KummerRing K n u :=
    QuotientAddGroup.lift I.toAddSubgroup
      ((Ideal.Quotient.mk I).toAddMonoidHom.comp D.toAddHom)
      (by
        intro p hp
        change Ideal.Quotient.mk I (D p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hp
        rcases hp with ⟨g, rfl⟩
        rw [D.map_mul, hDf]
        refine Ideal.add_mem I (Ideal.mul_mem_right _ I (Ideal.subset_span rfl)) ?_
        have hmul : g * (C (dK u / u) * f) = f * (C (dK u / u) * g) := by ring
        rw [hmul]
        exact Ideal.mem_span_singleton.mpr ⟨C (dK u / u) * g, rfl⟩)
  exact
    { toAddHom := qHom
      leibniz := fun a b => by
        rcases Ideal.Quotient.mk_surjective a with ⟨pa, rfl⟩
        rcases Ideal.Quotient.mk_surjective b with ⟨pb, rfl⟩
        change Ideal.Quotient.mk I (D (pa * pb)) =
          Ideal.Quotient.mk I pa * Ideal.Quotient.mk I (D pb) +
          Ideal.Quotient.mk I pb * Ideal.Quotient.mk I (D pa)
        rw [D.map_mul, map_add, map_mul, map_mul] }

theorem kummerDeriv_isLift {K : Type*} [Field K] (dK : RingDeriv K)
    (n : ℕ) (u : K) (hn_char : (n : K) ≠ 0) (hu : u ≠ 0) :
    IsDerivationLift dK (kummerDeriv dK n u hn_char hu) where
  map_algebraMap c := by
    let I : Ideal K[X] := Ideal.span ({X ^ n - C u} : Set K[X])
    have hc : algebraMap K (KummerRing K n u) c = Ideal.Quotient.mk I (C c) := rfl
    have hdc : algebraMap K (KummerRing K n u) (dK c) = Ideal.Quotient.mk I (C (dK c)) := rfl
    rw [hc, hdc]
    change Ideal.Quotient.mk I (polyCoeffDeriv dK (C c) + Polynomial.derivative (C c) * _) =
      Ideal.Quotient.mk I (C (dK c))
    simp

theorem kummerDeriv_root {K : Type*} [Field K] (dK : RingDeriv K)
    (n : ℕ) (u : K) (hn_char : (n : K) ≠ 0) (hu : u ≠ 0) :
    kummerDeriv dK n u hn_char hu (kummerRoot K n u) =
      algebraMap K (KummerRing K n u) (dK u / ((n : K) * u)) * kummerRoot K n u := by
  let I : Ideal K[X] := Ideal.span ({X ^ n - C u} : Set K[X])
  change Ideal.Quotient.mk I
      (polyCoeffDeriv dK X + Polynomial.derivative X * (C (dK u / ((n : K) * u)) * X)) =
    Ideal.Quotient.mk I (C (dK u / ((n : K) * u))) * Ideal.Quotient.mk I X
  have hX : polyCoeffDeriv dK X = 0 := by
    simpa using polyCoeffDeriv_X_pow dK 1
  rw [hX, zero_add, Polynomial.derivative_X, one_mul, map_mul]

theorem ringDeriv_unit_zpow {R : Type*} [CommRing R] (d : RingDeriv R)
    (s : Rˣ) (a : R) (hs : d (s : R) = a * (s : R)) :
    ∀ m : ℤ, d ((↑(s ^ m) : R)) = (m : R) * a * (↑(s ^ m) : R) := by
  have h_nat : ∀ k : ℕ, d ((s : R) ^ k) = (k : R) * a * (s : R) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, RingDeriv.map_mul, ih, hs]
      push_cast
      ring
  have h_inv : d ((↑s⁻¹ : R)) = -a * (↑s⁻¹ : R) := by
    have h1 : d ((s : R) * (↑s⁻¹ : R)) = 0 := by simp
    rw [RingDeriv.map_mul, hs] at h1
    calc d ((↑s⁻¹ : R))
        = ((↑s⁻¹ : R) * (s : R)) * d ((↑s⁻¹ : R)) := by simp
      _ = (↑s⁻¹ : R) * ((s : R) * d ((↑s⁻¹ : R)) + (↑s⁻¹ : R) * (a * (s : R))) -
          a * ((↑s⁻¹ : R) * ((s : R) * (↑s⁻¹ : R))) := by ring
      _ = (↑s⁻¹ : R) * 0 - a * ((↑s⁻¹ : R) * 1) := by rw [h1]; simp
      _ = -a * (↑s⁻¹ : R) := by ring
  have h_inv_nat : ∀ r : ℕ, d ((↑s⁻¹ : R) ^ r) = (r : R) * (-a) * (↑s⁻¹ : R) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, RingDeriv.map_mul, ih, h_inv]
      push_cast
      ring
  intro m
  cases m with
  | ofNat k =>
    simpa [Units.val_pow_eq_pow_val] using h_nat k
  | negSucc k =>
    have hns : (↑(s ^ Int.negSucc k) : R) = (↑s⁻¹ : R) ^ (k + 1) := by
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hns, h_inv_nat (k + 1), Int.cast_negSucc]
    push_cast
    ring

/-! ## 7. Upper-Triangular Fuchsian Residue Obstruction over `RatFunc ℚ` -/

/-- Double-induction intertwining vanishing lemma: if `B₀` and `G₀` are upper-triangular matrices
over a field `F` and `B₀ i i + c ≠ G₀ j j` for all `(i, j)`, then `(B₀ + c • 1) * N₀ = N₀ * G₀`
forces `N₀ = 0`. -/
theorem matrix_eq_zero_of_upperTriangular_shift {F : Type*} [Field F]
    {n m : ℕ} (B₀ : Matrix (Fin n) (Fin n) F) (G₀ : Matrix (Fin m) (Fin m) F)
    (N₀ : Matrix (Fin n) (Fin m) F) (c : F)
    (hB : ∀ i i' : Fin n, i' < i → B₀ i i' = 0)
    (hG : ∀ j j' : Fin m, j' < j → G₀ j j' = 0)
    (hdisj : ∀ (i : Fin n) (j : Fin m), B₀ i i + c ≠ G₀ j j)
    (hinter : (B₀ + c • (1 : Matrix (Fin n) (Fin n) F)) * N₀ = N₀ * G₀) :
    N₀ = 0 := by
  have hcol : ∀ col : ℕ, ∀ j : Fin m, j.val = col → ∀ i : Fin n, N₀ i j = 0 := by
    intro col
    induction col using Nat.strong_induction_on with
    | h col ih_col =>
      intro j hj
      have hrow : ∀ rem : ℕ, ∀ i : Fin n, n - 1 - i.val = rem → N₀ i j = 0 := by
        intro rem
        induction rem using Nat.strong_induction_on with
        | h rem ih_rem =>
          intro i hi
          have hentry := congrFun (congrFun hinter i) j
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero] at hentry
          have hlhs : (∑ i' : Fin n, (B₀ i i' + if i = i' then c else 0) * N₀ i' j) =
              (B₀ i i + c) * N₀ i j := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hi'
              rcases lt_or_gt_of_ne hi' with hlt | hgt
              · have hne : i ≠ i' := ne_of_gt hlt
                simp [hB i i' hlt, hne]
              · have hrem' : n - 1 - i'.val < rem := by
                  have := i'.isLt
                  omega
                rw [ih_rem (n - 1 - i'.val) hrem' i' rfl, mul_zero]
            · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
          have hrhs : (∑ j' : Fin m, N₀ i j' * G₀ j' j) = N₀ i j * G₀ j j := by
            rw [Finset.sum_eq_single j]
            · intro j' _ hj'
              rcases lt_or_gt_of_ne hj' with hlt | hgt
              · have hcol' : j'.val < col := by
                  rw [← hj]
                  exact hlt
                rw [ih_col j'.val hcol' j' rfl i, zero_mul]
              · rw [hG j' j hgt, mul_zero]
            · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
          rw [hlhs, hrhs] at hentry
          have hdiff : (B₀ i i + c - G₀ j j) * N₀ i j = 0 := by
            linear_combination hentry
          exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hdisj i j))
      intro i
      exact hrow (n - 1 - i.val) i rfl
  ext i j
  exact hcol j.val j rfl i

private theorem poly_factor_X_pow :
    ∀ {p : ℚ[X]}, p ≠ 0 → ∃ (a : ℕ) (p₀ : ℚ[X]), p = X ^ a * p₀ ∧ p₀.eval 0 ≠ 0 := by
  suffices h : ∀ d : ℕ, ∀ {p : ℚ[X]}, p.natDegree = d → p ≠ 0 →
      ∃ (a : ℕ) (p₀ : ℚ[X]), p = X ^ a * p₀ ∧ p₀.eval 0 ≠ 0 by
    intro p hp
    exact h p.natDegree rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hd hp
    by_cases h0 : p.eval 0 = 0
    · have hdvd : X ∣ p := by
        simpa using (Polynomial.dvd_iff_isRoot (p := p) (a := (0 : ℚ))).mpr h0
      rcases hdvd with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hp
      have hdeg : q.natDegree < d := by
        rw [← hd, Polynomial.natDegree_X_mul hq0]
        omega
      rcases ih q.natDegree hdeg rfl hq0 with ⟨a, p₀, rfl, hp₀⟩
      refine ⟨a + 1, p₀, ?_, hp₀⟩
      rw [pow_succ']
      ring
    · exact ⟨0, p, by simp, h0⟩

private theorem matrix_poly_factor_X_pow {n m : ℕ}
    (U : Matrix (Fin n) (Fin m) ℚ[X]) (i₁ : Fin n) (j₁ : Fin m) (hU : U i₁ j₁ ≠ 0) :
    ∃ (b : ℕ) (U₀ : Matrix (Fin n) (Fin m) ℚ[X]),
      (∀ i j, U i j = X ^ b * U₀ i j) ∧ (∃ i₀ j₀, (U₀ i₀ j₀).eval 0 ≠ 0) := by
  suffices h : ∀ d : ℕ, ∀ (W : Matrix (Fin n) (Fin m) ℚ[X]),
      (W i₁ j₁).natDegree = d → W i₁ j₁ ≠ 0 →
      ∃ (b : ℕ) (U₀ : Matrix (Fin n) (Fin m) ℚ[X]),
        (∀ i j, W i j = X ^ b * U₀ i j) ∧ (∃ i₀ j₀, (U₀ i₀ j₀).eval 0 ≠ 0) by
    exact h (U i₁ j₁).natDegree U rfl hU
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hd hW
    by_cases hall : ∀ i j, (W i j).eval 0 = 0
    · have hdvd : ∀ i j, ∃ q : ℚ[X], W i j = X * q := by
        intro i j
        have h0 : (X - C (0 : ℚ)) ∣ W i j := Polynomial.dvd_iff_isRoot.mpr (hall i j)
        rw [map_zero, sub_zero] at h0
        rcases h0 with ⟨q, hq⟩
        exact ⟨q, hq⟩
      let W' : Matrix (Fin n) (Fin m) ℚ[X] := fun i j => Classical.choose (hdvd i j)
      have hW'_eq : ∀ i j, W i j = X * W' i j := fun i j => Classical.choose_spec (hdvd i j)
      have hW'1 : W' i₁ j₁ ≠ 0 := by
        intro h0
        apply hW
        rw [hW'_eq, h0, mul_zero]
      have hdeg : (W' i₁ j₁).natDegree < d := by
        rw [← hd, hW'_eq i₁ j₁, Polynomial.natDegree_X_mul hW'1]
        omega
      rcases ih (W' i₁ j₁).natDegree hdeg W' rfl hW'1 with ⟨b, U₀, hU₀, hex⟩
      refine ⟨b + 1, U₀, fun i j => ?_, hex⟩
      rw [hW'_eq i j, hU₀ i j, pow_succ']
      ring
    · have hex : ∃ i₀ j₀, (W i₀ j₀).eval 0 ≠ 0 := by
        by_contra hno
        apply hall
        intro i j
        by_contra hij
        exact hno ⟨i, j, hij⟩
      exact ⟨0, W, fun _ _ => by simp, hex⟩

private theorem X_mul_derivative_X_pow (k : ℕ) :
    (X : ℚ[X]) * Polynomial.derivative (X ^ k : ℚ[X]) = C (k : ℚ) * X ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.derivative_X_pow, pow_succ']
    push_cast
    ring

/-- Fuchsian residue obstruction over `RatFunc ℚ`: if `G` and `B` have simple poles at `X = 0`
with upper-triangular residue matrices `G₀, B₀` whose diagonal entries never differ by an integer
(`B₀ i i + (z : ℚ) ≠ G₀ j j` for all `z : ℤ`), then every horizontal morphism
`(Fin m → RatFunc ℚ, ∇_G) → (Fin n → RatFunc ℚ, ∇_B)` is identically zero. -/
theorem horizontalMap_eq_zero_of_fuchsian_residue_obstruction
    {m n : ℕ} (G : Matrix (Fin m) (Fin m) (RatFunc ℚ)) (B : Matrix (Fin n) (Fin n) (RatFunc ℚ))
    (q_G q_B : ℚ[X]) (hq_G : q_G.eval 0 ≠ 0) (hq_B : q_B.eval 0 ≠ 0)
    (P_G : Matrix (Fin m) (Fin m) ℚ[X]) (P_B : Matrix (Fin n) (Fin n) ℚ[X])
    (hG_pole : ∀ r s,
      algebraMap ℚ[X] (RatFunc ℚ) (X * q_G) * G r s = algebraMap ℚ[X] (RatFunc ℚ) (P_G r s))
    (hB_pole : ∀ i k,
      algebraMap ℚ[X] (RatFunc ℚ) (X * q_B) * B i k = algebraMap ℚ[X] (RatFunc ℚ) (P_B i k))
    (hG_tri : ∀ r s : Fin m, s < r → (P_G r s).eval 0 = 0)
    (hB_tri : ∀ i k : Fin n, k < i → (P_B i k).eval 0 = 0)
    (hdisj : ∀ (z : ℤ) (i : Fin n) (j : Fin m),
      (P_B i i).eval 0 / q_B.eval 0 + (z : ℚ) ≠ (P_G j j).eval 0 / q_G.eval 0)
    (Φ : HorizontalMap (matrixConnection ratFuncDeriv G) (matrixConnection ratFuncDeriv B)) :
    Φ.toLinearMap = 0 := by
  apply horizontalMap_eq_zero_of_matrix_eq_zero Φ
  let M := matrixOfHorizontalMap Φ
  by_contra hM_ne
  have hex : ∃ i₁ j₁, M i₁ j₁ ≠ 0 := by
    by_contra hno
    apply hM_ne
    ext i j
    by_contra hij
    exact hno ⟨i, j, hij⟩
  rcases hex with ⟨i₁, j₁, hM₁⟩
  let S : Finset (Fin n × Fin m) := Finset.univ
  let D : ℚ[X] := ∏ p ∈ S, (M p.1 p.2).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => RatFunc.denom_ne_zero (M p.1 p.2)
  let D_rest : Fin n → Fin m → ℚ[X] := fun i j => ∏ p ∈ S.erase (i, j), (M p.1 p.2).denom
  have hD_split : ∀ i j, (M i j).denom * D_rest i j = D := fun i j =>
    Finset.mul_prod_erase S (fun p => (M p.1 p.2).denom) (Finset.mem_univ (i, j))
  let U : Matrix (Fin n) (Fin m) ℚ[X] := fun i j => (M i j).num * D_rest i j
  have hM_eq : ∀ i j,
      M i j = algebraMap ℚ[X] (RatFunc ℚ) (U i j) / algebraMap ℚ[X] (RatFunc ℚ) D := by
    intro i j
    have hrest_ne : D_rest i j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => RatFunc.denom_ne_zero (M p.1 p.2)
    have hrest_rf : algebraMap ℚ[X] (RatFunc ℚ) (D_rest i j) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hrest_ne
    rw [← hD_split i j, map_mul, map_mul, mul_div_mul_right _ _ hrest_rf, RatFunc.num_div_denom]
  have hU₁ : U i₁ j₁ ≠ 0 := by
    intro h0
    apply hM₁
    rw [hM_eq i₁ j₁, h0, map_zero, zero_div]
  rcases poly_factor_X_pow hD_ne with ⟨a, D₀, hD_fac, hD₀_eval⟩
  rcases matrix_poly_factor_X_pow U i₁ j₁ hU₁ with ⟨b, U₀, hU_fac, ⟨i₀, j₀, hU₀_eval⟩⟩
  let G₀ : Matrix (Fin m) (Fin m) ℚ := fun r s => (P_G r s).eval 0 / q_G.eval 0
  let B₀ : Matrix (Fin n) (Fin n) ℚ := fun i k => (P_B i k).eval 0 / q_B.eval 0
  let N₀ : Matrix (Fin n) (Fin m) ℚ := fun i j => (U₀ i j).eval 0 / D₀.eval 0
  have hN₀_ne : N₀ ≠ 0 := by
    intro hN0
    have hval := congrFun (congrFun hN0 i₀) j₀
    change (U₀ i₀ j₀).eval 0 / D₀.eval 0 = 0 at hval
    exact div_ne_zero hU₀_eval hD₀_eval hval
  have hB₀_tri : ∀ i k : Fin n, k < i → B₀ i k = 0 := fun i k hki => by
    simp [B₀, hB_tri i k hki]
  have hG₀_tri : ∀ r s : Fin m, s < r → G₀ r s = 0 := fun r s hsr => by
    simp [G₀, hG_tri r s hsr]
  have hinter :
      (B₀ + (((b : ℤ) - (a : ℤ) : ℤ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * N₀ = N₀ * G₀ := by
    ext i j
    have hgauge := gauge_eq_of_horizontalMap Φ i j
    change ratFuncDeriv (M i j) + ∑ k : Fin n, B i k * M k j =
      ∑ k : Fin m, M i k * G k j at hgauge
    have hqG_ne : q_G ≠ 0 := fun h => hq_G (by simp [h])
    have hqB_ne : q_B ≠ 0 := fun h => hq_B (by simp [h])
    have hX_rf : algebraMap ℚ[X] (RatFunc ℚ) X ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
    have hqG_rf : algebraMap ℚ[X] (RatFunc ℚ) q_G ≠ 0 := RatFunc.algebraMap_ne_zero hqG_ne
    have hqB_rf : algebraMap ℚ[X] (RatFunc ℚ) q_B ≠ 0 := RatFunc.algebraMap_ne_zero hqB_ne
    have hD_rf : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
    have hderiv_ij : ratFuncDeriv (M i j) = ratFuncQuotDeriv (U i j) D := by
      rw [hM_eq i j, ratFuncDeriv_div _ _ hD_ne]
    let numDeriv : ℚ[X] :=
      X * (Polynomial.derivative (U i j) * D - U i j * Polynomial.derivative D)
    let lhsPoly : ℚ[X] :=
      q_B * q_G * numDeriv + q_G * D * (∑ k : Fin n, P_B i k * U k j)
    let rhsPoly : ℚ[X] :=
      q_B * D * (∑ k : Fin m, U i k * P_G k j)
    have hpoly_rf : algebraMap ℚ[X] (RatFunc ℚ) lhsPoly = algebraMap ℚ[X] (RatFunc ℚ) rhsPoly := by
      have h1 : algebraMap ℚ[X] (RatFunc ℚ) (q_B * q_G * numDeriv) =
          algebraMap ℚ[X] (RatFunc ℚ) (X * q_B * q_G * D ^ 2) * ratFuncDeriv (M i j) := by
        rw [hderiv_ij]
        unfold ratFuncQuotDeriv numDeriv
        simp only [map_mul, map_sub, map_pow]
        field_simp [hD_rf]
      have h2 : algebraMap ℚ[X] (RatFunc ℚ) (q_G * D * ∑ k : Fin n, P_B i k * U k j) =
          algebraMap ℚ[X] (RatFunc ℚ) (X * q_B * q_G * D ^ 2) * (∑ k : Fin n, B i k * M k j) := by
        rw [Finset.mul_sum]
        simp only [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hBk : B i k = algebraMap ℚ[X] (RatFunc ℚ) (P_B i k) /
            (algebraMap ℚ[X] (RatFunc ℚ) X * algebraMap ℚ[X] (RatFunc ℚ) q_B) := by
          rw [eq_div_iff (mul_ne_zero hX_rf hqB_rf)]
          have hp := hB_pole i k
          rw [map_mul] at hp
          linear_combination hp
        rw [hBk, hM_eq k j]
        simp only [map_pow]
        field_simp [hX_rf, hqB_rf, hD_rf]
      have h3 : algebraMap ℚ[X] (RatFunc ℚ) rhsPoly =
          algebraMap ℚ[X] (RatFunc ℚ) (X * q_B * q_G * D ^ 2) * (∑ k : Fin m, M i k * G k j) := by
        unfold rhsPoly
        rw [Finset.mul_sum]
        simp only [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hGk : G k j = algebraMap ℚ[X] (RatFunc ℚ) (P_G k j) /
            (algebraMap ℚ[X] (RatFunc ℚ) X * algebraMap ℚ[X] (RatFunc ℚ) q_G) := by
          rw [eq_div_iff (mul_ne_zero hX_rf hqG_rf)]
          have hp := hG_pole k j
          rw [map_mul] at hp
          linear_combination hp
        rw [hGk, hM_eq i k]
        simp only [map_pow]
        field_simp [hX_rf, hqG_rf, hD_rf]
      have hsum_eq := congrArg (fun z => algebraMap ℚ[X] (RatFunc ℚ) (X * q_B * q_G * D ^ 2) * z) hgauge
      rw [mul_add] at hsum_eq
      change algebraMap ℚ[X] (RatFunc ℚ) (q_B * q_G * numDeriv + q_G * D * ∑ k : Fin n, P_B i k * U k j) = _
      rw [map_add, h1, h2, h3, hsum_eq]
    have hpoly : lhsPoly = rhsPoly := RatFunc.algebraMap_injective ℚ hpoly_rf
    let coreDeriv : ℚ[X] :=
      (C (b : ℚ) - C (a : ℚ)) * (U₀ i j * D₀) +
      X * (Polynomial.derivative (U₀ i j) * D₀ - U₀ i j * Polynomial.derivative D₀)
    have hnum_fac : numDeriv = X ^ (a + b) * coreDeriv := by
      unfold numDeriv coreDeriv
      rw [hU_fac i j, hD_fac, Polynomial.derivative_mul, Polynomial.derivative_mul]
      calc X * ((Polynomial.derivative (X ^ b) * U₀ i j + X ^ b * Polynomial.derivative (U₀ i j)) *
              (X ^ a * D₀) -
              (X ^ b * U₀ i j) * (Polynomial.derivative (X ^ a) * D₀ + X ^ a * Polynomial.derivative D₀))
          = X ^ a * ((X * Polynomial.derivative (X ^ b)) * U₀ i j * D₀) -
            X ^ b * ((X * Polynomial.derivative (X ^ a)) * U₀ i j * D₀) +
            (X ^ a * X ^ b) * (X * (Polynomial.derivative (U₀ i j) * D₀ - U₀ i j * Polynomial.derivative D₀)) := by ring
        _ = X ^ a * ((C (b : ℚ) * X ^ b) * U₀ i j * D₀) -
            X ^ b * ((C (a : ℚ) * X ^ a) * U₀ i j * D₀) +
            (X ^ a * X ^ b) * (X * (Polynomial.derivative (U₀ i j) * D₀ - U₀ i j * Polynomial.derivative D₀)) := by
          rw [X_mul_derivative_X_pow b, X_mul_derivative_X_pow a]
        _ = X ^ (a + b) * ((C (b : ℚ) - C (a : ℚ)) * (U₀ i j * D₀) +
            X * (Polynomial.derivative (U₀ i j) * D₀ - U₀ i j * Polynomial.derivative D₀)) := by
          rw [pow_add]
          ring
    let lhsReduced : ℚ[X] :=
      q_B * q_G * coreDeriv + q_G * D₀ * (∑ k : Fin n, P_B i k * U₀ k j)
    let rhsReduced : ℚ[X] :=
      q_B * D₀ * (∑ k : Fin m, U₀ i k * P_G k j)
    have hlhs_fac : lhsPoly = X ^ (a + b) * lhsReduced := by
      unfold lhsPoly lhsReduced
      have hsumU : (∑ k : Fin n, P_B i k * U k j) = X ^ b * (∑ k : Fin n, P_B i k * U₀ k j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hU_fac k j]; ring
      rw [hnum_fac, hD_fac, hsumU, pow_add]
      ring
    have hrhs_fac : rhsPoly = X ^ (a + b) * rhsReduced := by
      unfold rhsPoly rhsReduced
      have hsumU : (∑ k : Fin m, U i k * P_G k j) = X ^ b * (∑ k : Fin m, U₀ i k * P_G k j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hU_fac i k]; ring
      rw [hD_fac, hsumU, pow_add]
      ring
    rw [hlhs_fac, hrhs_fac] at hpoly
    have hXpow_ne : (X ^ (a + b) : ℚ[X]) ≠ 0 := pow_ne_zero (a + b) Polynomial.X_ne_zero
    have hred : lhsReduced = rhsReduced := mul_left_cancel₀ hXpow_ne hpoly
    have heval := congrArg (Polynomial.eval 0) hred
    simp only [lhsReduced, rhsReduced, coreDeriv, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero,
      Polynomial.eval_finsetSum] at heval
    change (∑ k : Fin n, (B₀ i k + (((b : ℤ) - (a : ℤ) : ℤ) : ℚ) * (if i = k then 1 else 0)) * N₀ k j) =
      ∑ k : Fin m, N₀ i k * G₀ k j
    have hlhs_split :
        (∑ k : Fin n, (B₀ i k + (((b : ℤ) - (a : ℤ) : ℤ) : ℚ) * (if i = k then 1 else 0)) * N₀ k j) =
        ((b : ℚ) - (a : ℚ)) * N₀ i j + ∑ k : Fin n, B₀ i k * N₀ k j := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    rw [hlhs_split]
    have hden_ne : q_B.eval 0 * q_G.eval 0 * (D₀.eval 0) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq_B hq_G) (pow_ne_zero 2 hD₀_eval)
    apply mul_left_cancel₀ hden_ne
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have ht1 : q_B.eval 0 * q_G.eval 0 * (D₀.eval 0) ^ 2 * (((b : ℚ) - (a : ℚ)) * N₀ i j) =
        q_B.eval 0 * q_G.eval 0 * (((b : ℚ) - (a : ℚ)) * ((U₀ i j).eval 0 * D₀.eval 0)) := by
      dsimp [N₀]; field_simp [hD₀_eval]
    have ht2 : (∑ k : Fin n, q_B.eval 0 * q_G.eval 0 * (D₀.eval 0) ^ 2 * (B₀ i k * N₀ k j)) =
        q_G.eval 0 * D₀.eval 0 * (∑ k : Fin n, (P_B i k).eval 0 * (U₀ k j).eval 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [B₀, N₀]; field_simp [hq_B, hD₀_eval]
    have ht3 : (∑ k : Fin m, q_B.eval 0 * q_G.eval 0 * (D₀.eval 0) ^ 2 * (N₀ i k * G₀ k j)) =
        q_B.eval 0 * D₀.eval 0 * (∑ k : Fin m, (U₀ i k).eval 0 * (P_G k j).eval 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [G₀, N₀]; field_simp [hq_G, hD₀_eval]
    rw [ht1, ht2, ht3, heval]
  exact hN₀_ne (matrix_eq_zero_of_upperTriangular_shift B₀ G₀ N₀ (((b : ℤ) - (a : ℤ) : ℤ) : ℚ)
    hB₀_tri hG₀_tri (fun i j => hdisj ((b : ℤ) - (a : ℤ)) i j) hinter)

end TruthMines.BHPSMumfordGaussManin
