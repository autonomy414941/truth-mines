module

public import TruthMines.Core.NumberTheory.Transcendence.Curves.Algebra
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Intrinsic Algebraic de Rham Cohomology and Katz–Oda Gauss–Manin Connections

This module builds the Katz–Oda Gauss–Manin connection for affine `K`-algebras `S` with free
rank-1 relative Kähler differentials (`e : Ω[S⁄K] ≃ₗ[S] S`, where `Ω²_{S/K} = 0` so all 1-forms
are closed and `Curves.HdR K S = Ω[S⁄K] ⧸ im(d)` computes `H¹_dR(S / K)`), directly on top of
`TruthMines.Core.NumberTheory.Transcendence.Curves.HdR`, Mathlib's `KaehlerDifferential`
(`Ω[S⁄K]`), and `Derivation ℤ`:

1. `classOf_eq_iff`: difference quotient lemma for `Curves.HdR K S` (reusing `Curves.classOf_D`
   and `Curves.classOf_eq_zero` from `Transcendence/Curves/Algebra.lean`).
2. `IsDerivationLift` (defined via Mathlib's `DifferentialAlgebra`) and `IsKaehlerLieDerivative`:
   the intrinsic Lie derivative on relative Kähler 1-forms along a lift `δS : Derivation ℤ S S` of
   a base derivation `dK : Derivation ℤ K K`, uniqueness via
   `KaehlerDifferential.span_range_derivation`, existence whenever `Ω[S⁄K]` is free of rank 1
   (`e : Ω[S⁄K] ≃ₗ[S] S`), descent to `Curves.HdR K S`, and Cartan's magic formula proving
   canonical independence of the chosen derivation lift.
3. `AlgebraicConnection`, `FilteredConnectionModule`, `HorizontalMap`, `FilteredConnectionIso`,
   and `matrixConnection`: filtered modules with connection, horizontal morphisms, coordinate
   matrix connections, and gauge-equivalence API.
4. `polyCoeffDeriv`, `polyTotalDeriv`, `derivation_unit_zpow`, and `localizationDeriv`:
   coefficientwise/total polynomial derivations, logarithmic unit power rule, and universal
   extension of `Derivation ℤ R R` to any localization `IsLocalization M S`.

## References

- N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.DeRham

open Polynomial KaehlerDifferential TruthMines.Core.NumberTheory.Transcendence

/-! ## 1. Quotient Lemma for Curve Algebraic de Rham `Curves.HdR K S` -/

theorem classOf_eq_iff {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (ω₁ ω₂ : Ω[S⁄K]) :
    Curves.classOf K S ω₁ = Curves.classOf K S ω₂ ↔
      ∃ s : S, ω₁ - ω₂ = KaehlerDifferential.D K S s := by
  rw [← sub_eq_zero, ← map_sub, Curves.classOf_eq_zero]
  exact exists_congr fun _ => eq_comm

/-! ## 2. Intrinsic Katz–Oda Gauss–Manin Connection via Derivation Lifts & Cartan's Formula -/

/-- `δS : Derivation ℤ S S` lifts a base derivation `dK : Derivation ℤ K K` along `algebraMap K S`,
defined via Mathlib's `DifferentialAlgebra` for the supplied derivations. -/
abbrev IsDerivationLift {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (dK : Derivation ℤ K K) (δS : Derivation ℤ S S) : Prop :=
  @DifferentialAlgebra K S _ _ _ ⟨dK⟩ ⟨δS⟩

theorem IsDerivationLift.mk {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {dK : Derivation ℤ K K} {δS : Derivation ℤ S S}
    (h : ∀ c : K, δS (algebraMap K S c) = algebraMap K S (dK c)) :
    IsDerivationLift dK δS :=
  @DifferentialAlgebra.mk K S _ _ _ ⟨dK⟩ ⟨δS⟩ h

theorem IsDerivationLift.map_algebraMap {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    {dK : Derivation ℤ K K} {δS : Derivation ℤ S S} (h : IsDerivationLift dK δS) (c : K) :
    δS (algebraMap K S c) = algebraMap K S (dK c) :=
  h.deriv_algebraMap c

/-- `L : Ω[S⁄K] →+ Ω[S⁄K]` is the Lie derivative on relative Kähler 1-forms associated to a
lift `δS : Derivation ℤ S S` of `dK`. -/
structure IsKaehlerLieDerivative {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (δS : Derivation ℤ S S) (L : Ω[S⁄K] →+ Ω[S⁄K]) : Prop where
  map_D : ∀ s : S, L (KaehlerDifferential.D K S s) = KaehlerDifferential.D K S (δS s)
  leibniz_smul : ∀ (s : S) (ω : Ω[S⁄K]), L (s • ω) = (δS s) • ω + s • (L ω)

/-- Because `Ω[S⁄K]` is generated over `S` by `im(D K S)`, the Lie derivative `L` associated to
a lift `δS` is uniquely determined. -/
theorem isKaehlerLieDerivative_unique {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (δS : Derivation ℤ S S) {L₁ L₂ : Ω[S⁄K] →+ Ω[S⁄K]}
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

/-- An algebraic connection on a `K`-module `M` along a base derivation `dK : Derivation ℤ K K`. -/
structure AlgebraicConnection (K : Type*) [CommRing K]
    (dK : Derivation ℤ K K) (M : Type*) [AddCommGroup M] [Module K M] where
  nabla : M →+ M
  leibniz : ∀ (c : K) (m : M), nabla (c • m) = (dK c) • m + c • (nabla m)

/-- Descent of a Kähler Lie derivative `L` to an algebraic connection on `Curves.HdR K S`
for a `K`-algebra `S` with free rank-1 Kähler differentials `e : Ω[S⁄K] ≃ₗ[S] S`
(where `Ω²_{S/K} = 0`, so all 1-forms are closed and `Curves.HdR K S` computes `H¹_dR(S / K)`;
Katz–Oda, 1968). -/
def katzOdaConnectionOfLieDeriv {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (_e : Ω[S⁄K] ≃ₗ[S] S)
    (dK : Derivation ℤ K K) (δS : Derivation ℤ S S)
    (hlift : IsDerivationLift dK δS)
    (L : Ω[S⁄K] →+ Ω[S⁄K]) (hL : IsKaehlerLieDerivative (K := K) δS L) :
    AlgebraicConnection K dK (Curves.HdR K S) where
  nabla := QuotientAddGroup.lift (LinearMap.range (KaehlerDifferential.D K S).toLinearMap).toAddSubgroup
    ((Curves.classOf K S).toAddMonoidHom.comp L)
    (by
      rintro _ ⟨s, rfl⟩
      change Curves.classOf K S (L (KaehlerDifferential.D K S s)) = 0
      rw [hL.map_D]
      exact Curves.classOf_D (δS s))
  leibniz := by
    intro c η
    rcases Submodule.Quotient.mk_surjective _ η with ⟨ω, rfl⟩
    have hcs : c • ω = (algebraMap K S c) • ω := by
      rw [← IsScalarTower.algebraMap_smul S c ω]
    change Curves.classOf K S (L (c • ω)) =
      (dK c) • Curves.classOf K S ω + c • Curves.classOf K S (L ω)
    rw [hcs, hL.leibniz_smul, hlift.map_algebraMap]
    change Curves.classOf K S ((algebraMap K S (dK c)) • ω) +
        Curves.classOf K S ((algebraMap K S c) • L ω) =
      (dK c) • Curves.classOf K S ω + c • Curves.classOf K S (L ω)
    rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    rfl

@[simp]
theorem katzOdaConnectionOfLieDeriv_apply {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (e : Ω[S⁄K] ≃ₗ[S] S)
    (dK : Derivation ℤ K K) (δS : Derivation ℤ S S)
    (hlift : IsDerivationLift dK δS)
    (L : Ω[S⁄K] →+ Ω[S⁄K]) (hL : IsKaehlerLieDerivative (K := K) δS L) (ω : Ω[S⁄K]) :
    (katzOdaConnectionOfLieDeriv e dK δS hlift L hL).nabla (Curves.classOf K S ω) =
      Curves.classOf K S (L ω) :=
  rfl

/-- Cartan's magic formula for free rank-1 relative Kähler differentials (`e : Ω[S⁄K] ≃ₗ[S] S`):
any two lifts `δ₁, δ₂` of the same base derivation `dK` induce the exact same Katz–Oda
Gauss–Manin connection on `Curves.HdR K S`. -/
theorem katzOdaConnection_independent_of_lift {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (e : Ω[S⁄K] ≃ₗ[S] S)
    (dK : Derivation ℤ K K)
    {δ₁ δ₂ : Derivation ℤ S S}
    (hδ₁ : IsDerivationLift dK δ₁) (hδ₂ : IsDerivationLift dK δ₂)
    {L₁ L₂ : Ω[S⁄K] →+ Ω[S⁄K]}
    (hL₁ : IsKaehlerLieDerivative (K := K) δ₁ L₁)
    (hL₂ : IsKaehlerLieDerivative (K := K) δ₂ L₂) :
    (katzOdaConnectionOfLieDeriv e dK δ₁ hδ₁ L₁ hL₁).nabla =
      (katzOdaConnectionOfLieDeriv e dK δ₂ hδ₂ L₂ hL₂).nabla := by
  let vLin : S →ₗ[K] S :=
    { toFun := fun s => δ₁ s - δ₂ s
      map_add' := fun a b => by
        rw [map_add, map_add]
        abel
      map_smul' := fun c s => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [δ₁.leibniz, δ₂.leibniz, hδ₁.map_algebraMap, hδ₂.map_algebraMap]
        simp only [smul_eq_mul]
        ring }
  let vDer : Derivation K S S :=
    { toLinearMap := vLin
      map_one_eq_zero' := by
        change δ₁ 1 - δ₂ 1 = 0
        simp
      leibniz' := fun a b => by
        change δ₁ (a * b) - δ₂ (a * b) = a • (δ₁ b - δ₂ b) + b • (δ₁ a - δ₂ a)
        rw [δ₁.leibniz, δ₂.leibniz]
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
  change Curves.classOf K S (L₁ ω) = Curves.classOf K S (L₂ ω)
  rw [classOf_eq_iff]
  exact ⟨ι_v ω, hCartan ω⟩

/-- Existence of the unique Kähler Lie derivative `L` on any relative algebra with free rank-1
Kähler differentials (`e : Ω[S⁄K] ≃ₗ[S] S`) for a given lift `δS : Derivation ℤ S S` of `dK`. -/
def mkCurveLieDerivative {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
    (e : Ω[S⁄K] ≃ₗ[S] S)
    (dK : Derivation ℤ K K) (δS : Derivation ℤ S S)
    (hlift : IsDerivationLift dK δS) :
    { L : Ω[S⁄K] →+ Ω[S⁄K] // IsKaehlerLieDerivative (K := K) δS L } := by
  let ω₀ : Ω[S⁄K] := e.symm 1
  let dω : Derivation K S S := e.toLinearMap.compDer (KaehlerDifferential.D K S)
  have hdω_apply : ∀ s : S, dω s = e (KaehlerDifferential.D K S s) := fun _ => rfl
  let commLin : S →ₗ[K] S :=
    { toFun := fun s => dω (δS s) - δS (dω s)
      map_add' := fun a b => by
        rw [map_add, map_add, map_add, map_add]
        abel
      map_smul' := fun c s => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        have hc_zero : dω (algebraMap K S c) = 0 := Derivation.map_algebraMap dω c
        have hdc_zero : dω (algebraMap K S (dK c)) = 0 := Derivation.map_algebraMap dω (dK c)
        rw [δS.leibniz, Derivation.leibniz dω]
        simp only [smul_eq_mul, hc_zero, mul_zero, add_zero]
        rw [map_add dω, Derivation.leibniz dω, Derivation.leibniz dω,
          δS.leibniz, hlift.map_algebraMap, hc_zero, hdc_zero]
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
        rw [δS.leibniz, Derivation.leibniz dω]
        simp only [smul_eq_mul]
        rw [map_add dω, Derivation.leibniz dω, Derivation.leibniz dω,
          map_add δS, δS.leibniz, δS.leibniz]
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
        simp only [map_add, mul_add, ← add_smul]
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
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, δS.leibniz]
    ring

/-! ## 3. Filtered Modules with Connection, Matrix Models, and Horizontal Morphisms -/

/-- A filtered module `(M, F_fil, ∇)` over a differential ring `(K, dK)`, representing a
Hodge-filtered algebraic de Rham / Gauss–Manin module. -/
structure FilteredConnectionModule (K : Type*) [CommRing K]
    (dK : Derivation ℤ K K) where
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [moduleK : Module K Carrier]
  conn : AlgebraicConnection K dK Carrier
  hodgeFil : Submodule K Carrier

attribute [instance] FilteredConnectionModule.addCommGroup
attribute [instance] FilteredConnectionModule.moduleK

/-- A horizontal (`∇`-intertwining) `K`-linear morphism between modules with connection. -/
structure HorizontalMap {K : Type*} [CommRing K] {dK : Derivation ℤ K K}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (C₁ : AlgebraicConnection K dK M₁) (C₂ : AlgebraicConnection K dK M₂) where
  toLinearMap : M₁ →ₗ[K] M₂
  comm_nabla : ∀ m : M₁, C₂.nabla (toLinearMap m) = toLinearMap (C₁.nabla m)

/-- A filtered Gauss–Manin isomorphism: a `K`-linear equivalence intertwining the connections `∇`
and identifying the designated Hodge filtration subspaces (`Φ(F_source) = F_target`). -/
structure FilteredConnectionIso {K : Type*} [CommRing K] {dK : Derivation ℤ K K}
    (M₁ M₂ : FilteredConnectionModule K dK) where
  equiv : M₁.Carrier ≃ₗ[K] M₂.Carrier
  comm_nabla : ∀ m : M₁.Carrier, M₂.conn.nabla (equiv m) = equiv (M₁.conn.nabla m)
  map_hodgeFil : Submodule.map equiv.toLinearMap M₁.hodgeFil = M₂.hodgeFil

/-- Symmetry of filtered Gauss–Manin isomorphism. -/
def FilteredConnectionIso.symm {K : Type*} [CommRing K] {dK : Derivation ℤ K K}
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
def FilteredConnectionIso.trans {K : Type*} [CommRing K] {dK : Derivation ℤ K K}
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
    (dK : Derivation ℤ K K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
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
      dK.leibniz, Pi.add_apply]
    have hsum : (∑ j : Fin n, A i j * (c * v j)) = c * ∑ j : Fin n, A i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring

/-- The rank-`g` first-half coordinate subspace `{ v : Fin (2 * g) → K | ∀ i ≥ g, v i = 0 }`. -/
def firstHalfSubmodule (K : Type*) [CommRing K] (g : ℕ) : Submodule K (Fin (2 * g) → K) where
  carrier := { v | ∀ i : Fin (2 * g), g ≤ i.val → v i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  smul_mem' := fun c _ ha i hi => by simp [ha i hi]

/-- A gauge matrix `P` satisfying `P' + B * P = P * A` induces a horizontal linear map
`v ↦ P *ᵥ v` from `matrixConnection dK A` to `matrixConnection dK B`. -/
def horizontalMapOfMatrixGauge {K : Type*} [CommRing K] (dK : Derivation ℤ K K)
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
    rw [map_sum]
    have h1 : (∑ j : Fin m, dK (P i j * v j)) =
        (∑ j : Fin m, P i j * dK (v j)) + ∑ j : Fin m, dK (P i j) * v j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dK.leibniz]
      simp only [smul_eq_mul]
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
def matrixOfHorizontalMap {K : Type*} [CommRing K] {dK : Derivation ℤ K K}
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin n) (Fin n) K}
    (Φ : HorizontalMap (matrixConnection dK A) (matrixConnection dK B)) :
    Matrix (Fin n) (Fin m) K :=
  fun i j => Φ.toLinearMap (Pi.single j 1) i

theorem gauge_eq_of_horizontalMap {K : Type*} [CommRing K] {dK : Derivation ℤ K K}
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

/-- An invertible matrix gauge `P` (`P * P_inv = 1`, `P_inv * P = 1`) preserving a submodule `F`
in both directions gives a `FilteredConnectionIso`. -/
def filteredConnectionIsoOfMatrixGauge {K : Type*} [CommRing K] (dK : Derivation ℤ K K)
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

/-! ## 4. Polynomial and Unit Derivation Helpers (Built on Mathlib `Derivation.mapCoeffs`) -/

/-- Coefficient-wise application of `dA : Derivation R A A` to `A[X]`, built directly from
Mathlib's `Derivation.mapCoeffs`. -/
def polyCoeffDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) : Derivation R A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer dA.mapCoeffs

@[simp]
theorem coeff_polyCoeffDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (p : A[X]) (k : ℕ) :
    (polyCoeffDeriv dA p).coeff k = dA (p.coeff k) := rfl

@[simp]
theorem polyCoeffDeriv_C {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (c : A) :
    polyCoeffDeriv dA (C c) = C (dA c) := by
  ext k
  rcases k with _ | k <;> simp

@[simp]
theorem polyCoeffDeriv_X_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (n : ℕ) :
    polyCoeffDeriv dA (X ^ n) = 0 := by
  ext k
  rw [coeff_polyCoeffDeriv, Polynomial.coeff_X_pow]
  split_ifs <;> simp

@[simp]
theorem polyCoeffDeriv_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) :
    polyCoeffDeriv dA (X : A[X]) = 0 := by
  simpa using polyCoeffDeriv_X_pow dA 1

/-- Total `R`-derivation on `A[X]` extending `dA` on coefficients and sending `X ↦ x'`. -/
def polyTotalDeriv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (x' : A[X]) : Derivation R A[X] A[X] :=
  polyCoeffDeriv dA + x' • (Polynomial.derivative' (R := A)).restrictScalars R

@[simp]
theorem polyTotalDeriv_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (x' p : A[X]) :
    polyTotalDeriv dA x' p = polyCoeffDeriv dA p + x' * Polynomial.derivative p := rfl

@[simp]
theorem polyTotalDeriv_C {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (x' : A[X]) (c : A) :
    polyTotalDeriv dA x' (C c) = C (dA c) := by
  simp [polyTotalDeriv_apply]

@[simp]
theorem polyTotalDeriv_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dA : Derivation R A A) (x' : A[X]) :
    polyTotalDeriv dA x' X = x' := by
  simp [polyTotalDeriv_apply]

/-- Logarithmic derivative rule for integer powers of a unit `s : Rˣ` satisfying `d s = a * s`. -/
theorem derivation_unit_zpow {R : Type*} [CommRing R] (d : Derivation ℤ R R)
    (s : Rˣ) (a : R) (hs : d (s : R) = a * (s : R)) :
    ∀ m : ℤ, d ((↑(s ^ m) : R)) = (m : R) * a * (↑(s ^ m) : R) := by
  have h_nat : ∀ k : ℕ, d ((s : R) ^ k) = (k : R) * a * (s : R) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, d.leibniz, ih, hs]
      simp only [smul_eq_mul]
      push_cast
      ring
  have h_inv : d ((↑s⁻¹ : R)) = -a * (↑s⁻¹ : R) := by
    have h1 : d ((s : R) * (↑s⁻¹ : R)) = 0 := by simp
    rw [d.leibniz, hs] at h1
    simp only [smul_eq_mul] at h1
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
      rw [pow_succ, d.leibniz, ih, h_inv]
      simp only [smul_eq_mul]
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

/-- Any `ℤ`-derivation `dR : Derivation ℤ R R` lifts uniquely to any localization `S` at a
submonoid `M` via the quotient rule (without restricting `M` to non-zero-divisors). -/
def localizationDeriv {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (dR : Derivation ℤ R R) :
    { dS : Derivation ℤ S S //
      (∀ r : R, dS (algebraMap R S r) = algebraMap R S (dR r)) ∧
      (∀ (z : S) (r : R) (s : M),
        z * algebraMap R S s.1 = algebraMap R S r →
        dS z * algebraMap R S s.1 + z * algebraMap R S (dR s.1) = algebraMap R S (dR r)) } := by
  let φ := algebraMap R S
  let D : S → S := fun z =>
    let p := (IsLocalization.surj M z).choose
    (φ (dR p.1) - z * φ (dR p.2.1)) * ↑(IsLocalization.map_units S p.2).unit⁻¹
  have hchar : ∀ (z : S) (r : R) (s : M), z * φ s.1 = φ r →
      D z * φ s.1 + z * φ (dR s.1) = φ (dR r) := by
    intro z r s hz
    let p := (IsLocalization.surj M z).choose
    have hp : z * φ p.2.1 = φ p.1 := (IsLocalization.surj M z).choose_spec
    have heq_S : φ (p.1 * s.1) = φ (r * p.2.1) := by
      rw [map_mul, map_mul, ← hp, ← hz]
      ring
    rcases (IsLocalization.eq_iff_exists M S).mp heq_S with ⟨c, hc⟩
    have hd_c := congrArg dR hc
    rw [dR.leibniz c.1 (p.1 * s.1), dR.leibniz c.1 (r * p.2.1)] at hd_c
    simp only [smul_eq_mul] at hd_c
    have hd_cS := congrArg φ hd_c
    simp only [map_add, map_mul] at hd_cS
    have heq_S' : φ p.1 * φ s.1 = φ r * φ p.2.1 := by simpa only [map_mul] using heq_S
    have hmul_c : φ c.1 * φ (dR (p.1 * s.1)) = φ c.1 * φ (dR (r * p.2.1)) := by
      linear_combination hd_cS - φ (dR c.1) * heq_S'
    have hd_prod : φ (dR (p.1 * s.1)) = φ (dR (r * p.2.1)) :=
      (IsLocalization.map_units S c).mul_left_cancel hmul_c
    rw [dR.leibniz, dR.leibniz] at hd_prod
    simp only [smul_eq_mul, map_add, map_mul, ← hp, ← hz] at hd_prod
    have hD_mul : D z * φ p.2.1 = φ (dR p.1) - z * φ (dR p.2.1) := by
      let u := (IsLocalization.map_units S p.2).unit
      change ((φ (dR p.1) - z * φ (dR p.2.1)) * ↑u⁻¹) * (u : S) = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hmul_p : (D z * φ s.1 + z * φ (dR s.1)) * φ p.2.1 = φ (dR r) * φ p.2.1 := by
      calc (D z * φ s.1 + z * φ (dR s.1)) * φ p.2.1
          = (D z * φ p.2.1) * φ s.1 + z * φ p.2.1 * φ (dR s.1) := by ring
        _ = (φ (dR p.1) - z * φ (dR p.2.1)) * φ s.1 + z * φ p.2.1 * φ (dR s.1) := by rw [hD_mul]
        _ = φ (dR r) * φ p.2.1 := by linear_combination hd_prod
    exact (IsLocalization.map_units S p.2).mul_right_cancel hmul_p
  have hmap : ∀ r : R, D (φ r) = φ (dR r) := by
    intro r
    have h1 := hchar (φ r) r 1 (by simp)
    simpa using h1
  have hadd : ∀ z₁ z₂ : S, D (z₁ + z₂) = D z₁ + D z₂ := by
    intro z₁ z₂
    rcases IsLocalization.surj M z₁ with ⟨⟨r₁, s₁⟩, h₁⟩
    rcases IsLocalization.surj M z₂ with ⟨⟨r₂, s₂⟩, h₂⟩
    dsimp only [] at h₁ h₂
    have h12 : (z₁ + z₂) * φ (s₁ * s₂).1 = φ (r₁ * s₂.1 + r₂ * s₁.1) := by
      rw [Submonoid.coe_mul, map_mul, map_add, map_mul, map_mul]
      change (z₁ + z₂) * (φ s₁.1 * φ s₂.1) = φ r₁ * φ s₂.1 + φ r₂ * φ s₁.1
      rw [← h₁, ← h₂]
      ring
    have hc12 := hchar (z₁ + z₂) (r₁ * s₂.1 + r₂ * s₁.1) (s₁ * s₂) h12
    have hc1 := hchar z₁ r₁ s₁ h₁
    have hc2 := hchar z₂ r₂ s₂ h₂
    have heq : D (z₁ + z₂) * φ (s₁ * s₂).1 = (D z₁ + D z₂) * φ (s₁ * s₂).1 := by
      have hd_mul : φ (dR (s₁ * s₂).1) = φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1) := by
        rw [Submonoid.coe_mul, dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      have hd_rhs : φ (dR (r₁ * s₂.1 + r₂ * s₁.1)) =
          φ r₁ * φ (dR s₂.1) + φ s₂.1 * φ (dR r₁) +
          (φ r₂ * φ (dR s₁.1) + φ s₁.1 * φ (dR r₂)) := by
        rw [map_add, dR.leibniz, dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      rw [hd_mul, hd_rhs] at hc12
      change D (z₁ + z₂) * φ (s₁ * s₂).1 + (z₁ + z₂) * (φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1)) =
        φ r₁ * φ (dR s₂.1) + φ s₂.1 * φ (dR r₁) +
          (φ r₂ * φ (dR s₁.1) + φ s₁.1 * φ (dR r₂)) at hc12
      rw [← h₁, ← h₂] at hc12
      rw [Submonoid.coe_mul, map_mul] at hc12 ⊢
      linear_combination hc12 - φ s₂.1 * hc1 - φ s₁.1 * hc2
    exact (IsLocalization.map_units S (s₁ * s₂)).mul_right_cancel heq
  have hmul : ∀ z₁ z₂ : S, D (z₁ * z₂) = z₁ * D z₂ + z₂ * D z₁ := by
    intro z₁ z₂
    rcases IsLocalization.surj M z₁ with ⟨⟨r₁, s₁⟩, h₁⟩
    rcases IsLocalization.surj M z₂ with ⟨⟨r₂, s₂⟩, h₂⟩
    dsimp only [] at h₁ h₂
    have h12 : (z₁ * z₂) * φ (s₁ * s₂).1 = φ (r₁ * r₂) := by
      rw [Submonoid.coe_mul, map_mul, map_mul]
      change (z₁ * z₂) * (φ s₁.1 * φ s₂.1) = φ r₁ * φ r₂
      rw [← h₁, ← h₂]
      ring
    have hc12 := hchar (z₁ * z₂) (r₁ * r₂) (s₁ * s₂) h12
    have hc1 := hchar z₁ r₁ s₁ h₁
    have hc2 := hchar z₂ r₂ s₂ h₂
    have heq : D (z₁ * z₂) * φ (s₁ * s₂).1 = (z₁ * D z₂ + z₂ * D z₁) * φ (s₁ * s₂).1 := by
      have hd_mul : φ (dR (s₁ * s₂).1) = φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1) := by
        rw [Submonoid.coe_mul, dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      have hd_rhs : φ (dR (r₁ * r₂)) = φ r₁ * φ (dR r₂) + φ r₂ * φ (dR r₁) := by
        rw [dR.leibniz]
        simp only [smul_eq_mul, map_add, map_mul]
      rw [hd_mul, hd_rhs] at hc12
      change D (z₁ * z₂) * φ (s₁ * s₂).1 + (z₁ * z₂) * (φ s₁.1 * φ (dR s₂.1) + φ s₂.1 * φ (dR s₁.1)) =
        φ r₁ * φ (dR r₂) + φ r₂ * φ (dR r₁) at hc12
      rw [← h₁, ← h₂] at hc12
      rw [Submonoid.coe_mul, map_mul] at hc12 ⊢
      linear_combination hc12 - z₁ * φ s₁.1 * hc2 - z₂ * φ s₂.1 * hc1
    exact (IsLocalization.map_units S (s₁ * s₂)).mul_right_cancel heq
  let dAdd : S →+ S :=
    { toFun := D
      map_zero' := by simpa using hmap 0
      map_add' := hadd }
  let dS : Derivation ℤ S S :=
    Derivation.mk' dAdd.toIntLinearMap fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul]
      exact hmul a b
  exact ⟨dS, hmap, hchar⟩

end TruthMines.Core.AlgebraicGeometry.DeRham
