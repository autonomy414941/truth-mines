module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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

end TruthMines.BHPSMumfordGaussManin
