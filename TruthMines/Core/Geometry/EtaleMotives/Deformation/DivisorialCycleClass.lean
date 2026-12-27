/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CohomologicalStandardConjectures
public import TruthMines.Core.Geometry.EtaleMotives.GeometricChowChern
public import TruthMines.Core.Geometry.EtaleMotives.ProEtalePicardKummer

/-! # Genuine Picard–Chow–Kummer Divisorial Cycle Classes and Concrete Standard Conjecture `D¹`

Bridges the Fulton diagonal rational and numerical Chow packages
(`RationalChowRing`, `NumericalChowRing`, `CohomologicalStandardConjectures`)
with the genuine pro-étale Kummer and geometric Galois-invariant first Chern
classes (`ProEtalePicardKummer`, `ProEtaleLineBundleClass`, `GeometricChowChern`)
on actual smooth integral locally-factorial `Scheme`s `s : X ⟶ Spec k` over an
arbitrary field `k` of any characteristic `p ≥ 0`:

1. **Generic-Point Dimension & Codimension-One Index Identification**:
   Combines `smoothFundamental_degree` with `fundamentalCycle_of_integral` to
   prove `(CycleDimensionFunction.ofField s).dim (genericPoint X) = (d : ℤ)` on
   every integral smooth `k`-scheme of relative dimension `d`, canonically
   identifying `PicardChow.TopMinusOneChow (.ofField s)` with
   `ChowGroup (.ofField s) ((d : ℤ) - 1)` and its rationalization with
   `RationalCodimGroup s d 1`.
2. **Universe-Polymorphic Pro-Étale Finite, Integral, and Rational Tate First Chern Classes**:
   Transports `PicardChow.picardChowAddEquiv`, `PicardDescent.picardAddEquivProEtaleH1`,
   `PicardDescent.picardFiniteKummer`, and the integral/rational pro-étale Kummer
   connecting maps directly to `ChowGroup (.ofField s) ((d : ℤ) - 1)`, proving:
   - the exact `ℓ^n`-divisibility kernel theorem
     `codimOneFiniteProEtaleChern ... c = 0 ↔ ∃ b, l^n • b = c`;
   - the injective mod-`ℓ^n` Kummer cycle class
     `CH_{d - 1}(X) / ℓ^n ↪ H^2(X_proét, μ_{ℓ^n})` with exact image
     `ker(H^2(X_proét, μ_{ℓ^n}) → H^2(X_proét, 𝔾_m)[ℓ^n])`;
   - finite-reduction and localization compatibility of
     `codimOneIntegralTateChern` and `codimOneRationalTateChern`.
3. **Geometric Galois-Invariant `ℚ_ℓ`-Adic Cycle Class & Zero-Parameter `D¹`**:
   Transports `PicardChow.rationalGeometricChowChern` to a concrete `ℚ`-linear
   cycle-class map on `RationalCodimGroup f d 1` landing inside
   `geometricTateInvariants K Ω f l 2 1 ⊆ RationalEllAdicCohomology (geometricScheme K Ω f) l 2`,
   proves the self-base-change isomorphism `Y ≅ geometricScheme K K f` on
   `CoeffCohomology`, and instantiates `SatisfiesStandardConjectureDAt` at `r = 1`
   with this concrete Picard–Chow–Kummer `ℚ_ℓ`-adic cycle class with *zero*
   uninterpreted `cl` parameter. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section SmoothGenericDimension
-- Keep standard transparency so typeclass search never unfolds ChowGroup or Sheaf.H.

/-- Canonical additive equivalence transporting `ChowGroup δ` along an equality
of integer cycle dimensions. -/
def chowGroupIndexEquiv {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    (δ : CycleDimensionFunction X) {p q : ℤ} (h : p = q) :
    ChowGroup δ p ≃+ ChowGroup δ q :=
  h ▸ AddEquiv.refl (ChowGroup δ p)

@[simp] theorem chowGroupIndexEquiv_symm {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    (δ : CycleDimensionFunction X) {p q : ℤ} (h : p = q) :
    (chowGroupIndexEquiv δ h).symm = chowGroupIndexEquiv δ h.symm := by
  cases h; rfl

/-- Canonical `ℚ`-linear equivalence transporting `RationalChowGroup δ` along
an equality of integer cycle dimensions. -/
def rationalChowGroupIndexEquiv {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    (δ : CycleDimensionFunction X) {p q : ℤ} (h : p = q) :
    RationalChowGroup δ p ≃ₗ[ℚ] RationalChowGroup δ q :=
  h ▸ LinearEquiv.refl ℚ (RationalChowGroup δ p)

@[simp] theorem rationalChowGroupIndexEquiv_tmul {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (δ : CycleDimensionFunction X)
    {p q : ℤ} (h : p = q) (a : ℚ) (c : ChowGroup δ p) :
    rationalChowGroupIndexEquiv δ h (a ⊗ₜ[ℤ] c) =
      a ⊗ₜ[ℤ] chowGroupIndexEquiv δ h c := by
  cases h; rfl

@[simp] theorem rationalChowGroupIndexEquiv_symm {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (δ : CycleDimensionFunction X)
    {p q : ℤ} (h : p = q) :
    (rationalChowGroupIndexEquiv δ h).symm = rationalChowGroupIndexEquiv δ h.symm := by
  cases h; rfl

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable [LocallyOfFiniteType s] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
variable (d : ℕ) [SmoothOfRelativeDimension d s]

/-- On an integral smooth `k`-scheme of relative dimension `d`, the true
residue-field dimension function `.ofField s` evaluates to `d` at `genericPoint X`. -/
theorem ofField_genericPoint_dim :
    (CycleDimensionFunction.ofField s).dim (genericPoint X) = (d : ℤ) := by
  have hmem := smoothFundamental_degree s d
  have hne : fundamentalCycle X (genericPoint X) ≠ 0 := by
    simp [fundamentalCycle_of_integral X (genericPoint X)]
  exact (mem_degreeCycles (.ofField s) (d : ℤ) (fundamentalCycle X)).mp hmem (genericPoint X) hne

theorem ofField_codimOne_index_eq :
    (CycleDimensionFunction.ofField s).dim (genericPoint X) - 1 = (d : ℤ) - (1 : ℤ) := by
  rw [ofField_genericPoint_dim s d]

/-- Canonical identification of `PicardChow.TopMinusOneChow (.ofField s)` with
the codimension-one integral Chow group `ChowGroup (.ofField s) ((d : ℤ) - 1)`. -/
def topMinusOneChowEquiv :
    PicardChow.TopMinusOneChow (.ofField s) ≃+ ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) :=
  chowGroupIndexEquiv (.ofField s) (ofField_codimOne_index_eq s d)

/-- Canonical `ℚ`-linear identification of the rationalized `TopMinusOneChow`
with `RationalCodimGroup s d 1`. -/
def rationalTopMinusOneEquiv :
    RationalChowGroup (.ofField s)
      ((CycleDimensionFunction.ofField s).dim (genericPoint X) - 1) ≃ₗ[ℚ]
      RationalCodimGroup s d 1 :=
  rationalChowGroupIndexEquiv (.ofField s) (ofField_codimOne_index_eq s d)

@[simp] theorem rationalTopMinusOneEquiv_tmul (a : ℚ)
    (c : PicardChow.TopMinusOneChow (.ofField s)) :
    rationalTopMinusOneEquiv s d (a ⊗ₜ[ℤ] c) =
      a ⊗ₜ[ℤ] topMinusOneChowEquiv s d c :=
  rationalChowGroupIndexEquiv_tmul (.ofField s) (ofField_codimOne_index_eq s d) a c

@[simp] theorem rationalTopMinusOneEquiv_symm_tmul (a : ℚ)
    (c : ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ))) :
    (rationalTopMinusOneEquiv s d).symm (a ⊗ₜ[ℤ] c) =
      a ⊗ₜ[ℤ] (topMinusOneChowEquiv s d).symm c := by
  change (rationalChowGroupIndexEquiv (.ofField s) (ofField_codimOne_index_eq s d)).symm
      (a ⊗ₜ[ℤ] c) =
    a ⊗ₜ[ℤ] (chowGroupIndexEquiv (.ofField s) (ofField_codimOne_index_eq s d)).symm c
  rw [rationalChowGroupIndexEquiv_symm, chowGroupIndexEquiv_symm,
      rationalChowGroupIndexEquiv_tmul]

end SmoothGenericDimension

section PolymorphicModKummer

/-- Polymorphic composition `g ∘ e : A →+ C` of `g : B →+ C` with `e : A ≃+ B`,
compiled once over abstract `AddZeroClass` types so the kernel never compares
deep `AddMonoid` vs `AddZeroClass` paths on reducible `ChowGroup (.ofField s)`. -/
def compAddEquivRight {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]
    (g : B →+ C) (e : A ≃+ B) : A →+ C where
  toFun a := g (e a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]

/-- Polymorphic composition `e ∘ g : A →+ C` of `e : B ≃+ C` with `g : A →+ B`. -/
def compAddEquivLeft {A B C : Type*} [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]
    (e : B ≃+ C) (g : A →+ B) : A →+ C where
  toFun a := e (g a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]

/-- Polymorphic `R`-linear composition `g ∘ e : A →ₗ[R] C` of `g : B →ₗ[R] C`
with `e : A ≃ₗ[R] B` over abstract `R`-modules. -/
def compLinearEquivRight {R A B C : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C]
    (g : B →ₗ[R] C) (e : A ≃ₗ[R] B) : A →ₗ[R] C where
  toFun a := g (e a)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by rw [RingHom.id_apply, map_smul, map_smul]

/-- Polymorphic mod-`m` quotient homomorphism `A ⧸ mA →+ B`, defined over
abstract abelian groups so the kernel never unfolds reducible Chow groups. -/
def modNsmulQuotientLift {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (φ : A →+ B) (hker : ∀ a : A, φ a = 0 ↔ ∃ b : A, m • b = a) :
    A ⧸ (nsmulAddMonoidHom m : A →+ A).range →+ B :=
  QuotientAddGroup.lift (nsmulAddMonoidHom m : A →+ A).range φ
    (fun a ha ↦ φ.mem_ker.mpr ((hker a).mpr ha))

theorem modNsmulQuotientLift_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (φ : A →+ B) (hker : ∀ a : A, φ a = 0 ↔ ∃ b : A, m • b = a) :
    Function.Injective (modNsmulQuotientLift m φ hker) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  exact (QuotientAddGroup.eq_zero_iff _).mpr ((hker a).mp hc)

theorem modNsmulQuotientLift_exact {P A B C : Type*}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup B] [AddZeroClass C]
    (m : ℕ) (E : P ≃+ A)
    (φ₀ : P ⧸ (nsmulAddMonoidHom m : P →+ P).range →+ B)
    (φ : A →+ B) (hker : ∀ a : A, φ a = 0 ↔ ∃ b : A, m • b = a)
    (hcompat : ∀ p : P, φ (E p) = φ₀ (QuotientAddGroup.mk' _ p))
    (ψ : B →+ C) (hexact : ∀ b : B, ψ b = 0 ↔ ∃ q₀, φ₀ q₀ = b)
    (b : B) :
    ψ b = 0 ↔ ∃ q, modNsmulQuotientLift m φ hker q = b := by
  rw [hexact b]
  constructor
  · rintro ⟨q₀, rfl⟩
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₀
    exact ⟨QuotientAddGroup.mk' _ (E p), hcompat p⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    refine ⟨QuotientAddGroup.mk' _ (E.symm a), ?_⟩
    have h := (hcompat (E.symm a)).symm
    rw [E.apply_symm_apply] at h
    exact h

private theorem integralProEtaleKummerConnecting_localize_aux (Y₀ : Scheme.{u})
    (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(Y₀, ⊤)))
    (x : (gmProEtaleSheaf Y₀).H 1) :
    Sheaf.H.map (integralToRationalTateSheaf Y₀ l) 2
        (integralProEtaleKummerConnecting Y₀ l hl hu 1 x) =
      rationalProEtaleKummerConnecting Y₀ l hl hu 1 x := rfl

end PolymorphicModKummer

section ProEtaleDivisorialChern
-- Keep standard transparency so typeclass search never unfolds ChowGroup or Sheaf.H.

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable [LocallyOfFiniteType s] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
variable (d : ℕ) [SmoothOfRelativeDimension d s]
variable (hUF : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))

/-- Canonical Picard–Chow additive equivalence between `sitePicardGroup X.sheaf`
and the codimension-one integral Chow group `ChowGroup (.ofField s) ((d : ℤ) - 1)`
on a locally-factorial integral smooth `k`-scheme of relative dimension `d`. -/
def codimOnePicardEquiv :
    (sitePicardGroup X.sheaf : Type _) ≃+ ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) :=
  (PicardChow.picardChowAddEquiv (.ofField s) hUF).trans (topMinusOneChowEquiv s d)

/-- Canonical identification of `ChowGroup (.ofField s) ((d : ℤ) - 1)` with
pro-étale multiplicative-group cohomology `(gmProEtaleSheaf X).H 1` via
pro-étale Hilbert 90 and the Picard–Chow isomorphism. -/
def codimOneProEtaleH1Equiv :
    ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) ≃+ (gmProEtaleSheaf X).H 1 :=
  (codimOnePicardEquiv s d hUF).symm.trans (PicardDescent.picardAddEquivProEtaleH1 X)

theorem codimOneProEtaleH1Equiv_apply (c : ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ))) :
    codimOneProEtaleH1Equiv s d hUF c =
      PicardDescent.picardProEtaleHom X ((codimOnePicardEquiv s d hUF).symm c) := rfl

/-- Genuine finite pro-étale Kummer cycle class
`CH_{d - 1}(X) →+ H^2(X_proét, μ_{ℓ^n})`. -/
def codimOneFiniteProEtaleChern (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X, ⊤))) (n : ℕ) :
    ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) →+ (muProEtaleSheaf X (l ^ n)).H 2 :=
  compAddEquivRight (finiteProEtaleKummerConnecting X l hl hu n 1)
    (codimOneProEtaleH1Equiv s d hUF)

/-- **Exact Pro-Étale Kummer Divisibility Kernel Theorem on `CH_{d - 1}(X)`**:
A codimension-one integral Chow class vanishes in `H^2(X_proét, μ_{ℓ^n})` if and
only if it is an `ℓ^n`-multiple in `ChowGroup (.ofField s) ((d : ℤ) - 1)`. -/
theorem codimOneFiniteProEtaleChern_eq_zero_iff (l : ℕ) (hl : 0 < l)
    (hu : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    (c : ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ))) :
    codimOneFiniteProEtaleChern s d hUF l hl hu n c = 0 ↔
      ∃ b : ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)), l ^ n • b = c := by
  let E := codimOnePicardEquiv s d hUF
  change PicardDescent.picardFiniteKummer X l hl hu n (E.symm c) = 0 ↔ _
  rw [PicardDescent.picardFiniteKummer_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨E b, ?_⟩
    rw [← map_nsmul, hb, E.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    exact ⟨E.symm b, (map_nsmul E.symm (l ^ n) b).symm⟩

/-- Injective mod-`ℓ^n` pro-étale Kummer cycle class
`CH_{d - 1}(X) / ℓ^n →+ H^2(X_proét, μ_{ℓ^n})`. -/
def codimOneFiniteProEtaleMod (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X, ⊤))) (n : ℕ) :
    ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) ⧸ (nsmulAddMonoidHom (l ^ n)).range →+
      (muProEtaleSheaf X (l ^ n)).H 2 :=
  modNsmulQuotientLift (l ^ n) (codimOneFiniteProEtaleChern s d hUF l hl hu n)
    (codimOneFiniteProEtaleChern_eq_zero_iff s d hUF l hl hu n)

theorem codimOneFiniteProEtaleMod_injective (l : ℕ) (hl : 0 < l)
    (hu : IsUnit (l : Γ(X, ⊤))) (n : ℕ) :
    Function.Injective (codimOneFiniteProEtaleMod s d hUF l hl hu n) :=
  modNsmulQuotientLift_injective (l ^ n) (codimOneFiniteProEtaleChern s d hUF l hl hu n)
    (codimOneFiniteProEtaleChern_eq_zero_iff s d hUF l hl hu n)

/-- Exactness of the pro-étale Kummer sequence on `CH_{d - 1}(X) / ℓ^n`:
the image of `codimOneFiniteProEtaleMod` in `H^2(X_proét, μ_{ℓ^n})` is precisely
the kernel of `PicardDescent.kummerTorsionMap` into `H^2(X_proét, 𝔾_m)[ℓ^n]`. -/
theorem codimOneFiniteProEtaleMod_exact (l : ℕ) (hl : 0 < l)
    (hu : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    (a : (muProEtaleSheaf X (l ^ n)).H 2) :
    PicardDescent.kummerTorsionMap X l hl hu n a = 0 ↔
      ∃ c, codimOneFiniteProEtaleMod s d hUF l hl hu n c = a :=
  modNsmulQuotientLift_exact (l ^ n) (codimOnePicardEquiv s d hUF)
    (PicardDescent.picardFiniteKummerMod X l hl hu n)
    (codimOneFiniteProEtaleChern s d hUF l hl hu n)
    (codimOneFiniteProEtaleChern_eq_zero_iff s d hUF l hl hu n)
    (fun p ↦ by
      let E := codimOnePicardEquiv s d hUF
      change PicardDescent.picardFiniteKummer X l hl hu n (E.symm (E p)) =
        PicardDescent.picardFiniteKummer X l hl hu n p
      rw [E.symm_apply_apply])
    (PicardDescent.kummerTorsionMap X l hl hu n)
    (PicardDescent.picardKummer_shortExact X l hl hu n).2.1 a

/-- Genuine integral `ℤ_ℓ(1)` pro-étale first Chern class on `CH_{d - 1}(X)`,
landing in `(integralTateSheaf X l).H 2`. -/
def codimOneIntegralTateChern (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X, ⊤))) :
    ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) →+ (integralTateSheaf X l).H 2 :=
  compAddEquivRight (integralProEtaleKummerConnecting X l hl hu 1)
    (codimOneProEtaleH1Equiv s d hUF)

/-- Genuine rational `ℚ_ℓ(1)` pro-étale first Chern class on `CH_{d - 1}(X)`,
landing in `(rationalTateSheaf X l).H 2`. -/
def codimOneRationalTateChern (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : Γ(X, ⊤))) :
    ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ)) →+ (rationalTateSheaf X l).H 2 :=
  compAddEquivRight (rationalProEtaleKummerConnecting X l hl hu 1)
    (codimOneProEtaleH1Equiv s d hUF)

theorem codimOneIntegralTateChern_reduce (l : ℕ) (hl : 0 < l)
    (hu : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    (c : ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ))) :
    Sheaf.H.map (limit.π (finiteMuDiagram X l) (op n)) 2
        (codimOneIntegralTateChern s d hUF l hl hu c) =
      codimOneFiniteProEtaleChern s d hUF l hl hu n c :=
  integralKummerConnecting_reduce X l hl hu n 1 _

theorem codimOneIntegralTateChern_localize (l : ℕ) (hl : 0 < l)
    (hu : IsUnit (l : Γ(X, ⊤)))
    (c : ChowGroup (.ofField s) ((d : ℤ) - (1 : ℤ))) :
    Sheaf.H.map (integralToRationalTateSheaf X l) 2
        (codimOneIntegralTateChern s d hUF l hl hu c) =
      codimOneRationalTateChern s d hUF l hl hu c :=
  integralProEtaleKummerConnecting_localize_aux X l hl hu (codimOneProEtaleH1Equiv s d hUF c)

theorem codimOneIntegralTateChern_lineBundle (l : ℕ) (hl : 0 < l)
    (hu : IsUnit (l : Γ(X, ⊤))) (M : SiteLineBundle X.sheaf) :
    codimOneIntegralTateChern s d hUF l hl hu
        (topMinusOneChowEquiv s d
          (lineBundleChowClass (.ofField s)
            ((locallyInhabited_frame_iff_scheme M.1).1 M.2))) =
      integralLineBundleChern M.1 ((locallyInhabited_frame_iff_scheme M.1).1 M.2) l hl hu := by
  let E := codimOnePicardEquiv s d hUF
  have hmk : topMinusOneChowEquiv s d
      (lineBundleChowClass (.ofField s) ((locallyInhabited_frame_iff_scheme M.1).1 M.2)) =
      E (sitePicardGroupMk X.sheaf M) := rfl
  rw [hmk]
  change integralProEtaleKummerConnecting X l hl hu 1
      ((PicardDescent.picardAddEquivProEtaleH1 X) (E.symm (E (sitePicardGroupMk X.sheaf M)))) = _
  rw [E.symm_apply_apply, PicardDescent.picardAddEquivProEtaleH1_mk]
  rfl

end ProEtaleDivisorialChern

section GeometricAdicDivisorialCycleClass
-- Keep standard transparency so typeclass search never unfolds ChowGroup or Sheaf.H.

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of K))

/-- Polymorphic `R`-linear restriction of scalars of an `S`-linear map `g : M →ₗ[S] N`,
proved without unfolding concrete cohomology types. -/
def restrictScalarsLinearMap (R : Type*) {S M N : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    (g : M →ₗ[S] N) :
    RestrictScalars R S M →ₗ[R] RestrictScalars R S N where
  toFun x := (RestrictScalars.addEquiv R S N).symm
    (g (RestrictScalars.addEquiv R S M x))
  map_add' x y := by
    rw [map_add, map_add, map_add]
  map_smul' r x := by
    rw [RingHom.id_apply, RestrictScalars.addEquiv_map_smul, map_smul,
      RestrictScalars.addEquiv_symm_map_algebraMap_smul]

theorem restrictScalarsLinearMap_injective (R : Type*) {S M N : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    {g : M →ₗ[S] N} (hg : Function.Injective g) :
    Function.Injective (restrictScalarsLinearMap R g) :=
  (RestrictScalars.addEquiv R S N).symm.injective.comp
    (hg.comp (RestrictScalars.addEquiv R S M).injective)

theorem addEquiv_restrictScalarsLinearMap_apply (R : Type*) {S M N : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    (g : M →ₗ[S] N) (x : RestrictScalars R S M) :
    RestrictScalars.addEquiv R S N (restrictScalarsLinearMap R g x) =
      g (RestrictScalars.addEquiv R S M x) :=
  (RestrictScalars.addEquiv R S N).apply_symm_apply _

/-- `ℚ`-linear inclusion of the twist-one Galois invariants
`geometricTateInvariants K Ω f l 2 1` into the ambient geometric `ℚ_ℓ`-adic
cohomology `RationalEllAdicCohomology (geometricScheme K Ω f) l (2 * 1)`. -/
def geometricTateInvariantsInclusion :
    RestrictScalars ℚ ℚ_[l] ↥(geometricTateInvariants K Ω f l 2 1) →ₗ[ℚ]
      RestrictScalars ℚ ℚ_[l] (RationalEllAdicCohomology (geometricScheme K Ω f) l (2 * 1)) :=
  restrictScalarsLinearMap ℚ (geometricTateInvariants K Ω f l 2 1).subtype

theorem geometricTateInvariantsInclusion_injective :
    Function.Injective (geometricTateInvariantsInclusion K Ω l f) :=
  restrictScalarsLinearMap_injective ℚ Subtype.val_injective

section SmoothIntegralDivisorial

variable [LocallyOfFiniteType f] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
variable (d : ℕ) [SmoothOfRelativeDimension d f]
variable (hUF : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))

/-- Concrete `ℚ`-linear geometric first Chern class on `RationalCodimGroup f d 1`
landing in the twist-one Galois-invariant submodule
`geometricTateInvariants K Ω f l 2 1`. -/
def rationalCodimOneGeometricChern :
    RationalCodimGroup f d 1 →ₗ[ℚ]
      RestrictScalars ℚ ℚ_[l] ↥(geometricTateInvariants K Ω f l 2 1) :=
  compLinearEquivRight
    (PicardChow.rationalGeometricChowChern K Ω l f (.ofField f) hUF)
    (rationalTopMinusOneEquiv f d).symm

theorem rationalCodimOneGeometricChern_tmul (a : ℚ)
    (c : ChowGroup (.ofField f) ((d : ℤ) - (1 : ℤ))) :
    rationalCodimOneGeometricChern K Ω l f d hUF (a ⊗ₜ[ℤ] c) =
      (algebraMap ℚ ℚ_[l] a) •
        PicardChow.geometricChowChern K Ω l f (.ofField f) hUF
          ((topMinusOneChowEquiv f d).symm c) := by
  change PicardChow.rationalGeometricChowChern K Ω l f (.ofField f) hUF
      ((rationalTopMinusOneEquiv f d).symm (a ⊗ₜ[ℤ] c)) = _
  rw [rationalTopMinusOneEquiv_symm_tmul, PicardChow.rationalGeometricChowChern_tmul]

/-- Concrete `ℚ`-linear geometric `ℚ_ℓ`-adic divisorial cycle-class map
`CH^1(Y)_ℚ →ₗ[ℚ] H^2(Y ×_K Ω, ℚ_ℓ)` constructed via Picard–Chow + pro-étale
Kummer theory, with *zero* uninterpreted cycle-class parameter. -/
def rationalCodimOneAdicCycleClass :
    RationalCodimGroup f d 1 →ₗ[ℚ]
      RestrictScalars ℚ ℚ_[l]
        (RationalEllAdicCohomology (geometricScheme K Ω f) l (2 * 1)) :=
  (geometricTateInvariantsInclusion K Ω l f).comp
    (rationalCodimOneGeometricChern K Ω l f d hUF)

/-- Every divisor cycle class in `H^2(Y ×_K Ω, ℚ_ℓ)` is invariant under the
cyclotomic twist-one absolute Galois representation `Gal(Ω / K)`. -/
theorem rationalCodimOneAdicCycleClass_mem_invariants
    (z : RationalCodimGroup f d 1) :
    RestrictScalars.addEquiv ℚ ℚ_[l] _
        (rationalCodimOneAdicCycleClass K Ω l f d hUF z) ∈
      geometricTateInvariants K Ω f l 2 1 := by
  change RestrictScalars.addEquiv ℚ ℚ_[l] _
      (restrictScalarsLinearMap ℚ (geometricTateInvariants K Ω f l 2 1).subtype
        (rationalCodimOneGeometricChern K Ω l f d hUF z)) ∈ _
  rw [addEquiv_restrictScalarsLinearMap_apply]
  exact (RestrictScalars.addEquiv ℚ ℚ_[l] _
    (rationalCodimOneGeometricChern K Ω l f d hUF z)).2

theorem rationalCodimOneAdicCycleClass_eq_zero_iff
    (z : RationalCodimGroup f d 1) :
    rationalCodimOneAdicCycleClass K Ω l f d hUF z = 0 ↔
      rationalCodimOneGeometricChern K Ω l f d hUF z = 0 := by
  constructor
  · intro h
    apply geometricTateInvariantsInclusion_injective K Ω l f
    rw [map_zero]
    exact h
  · intro h
    change geometricTateInvariantsInclusion K Ω l f
      (rationalCodimOneGeometricChern K Ω l f d hUF z) = 0
    rw [h, map_zero]

end SmoothIntegralDivisorial

section ProperGeometricDivisorialD

variable [IsProper f] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
variable (d : ℕ) [SmoothOfRelativeDimension d f]
variable (hUF : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))

/-- Grothendieck's Divisorial Standard Conjecture `D¹(Y)` over an arbitrary base
field `K` (`Ω / K` a separable closure, `ℓ ≠ char K`), formulated directly with
the genuine Picard–Chow–Kummer `ℚ_ℓ`-adic cycle class
`rationalCodimOneAdicCycleClass K Ω l f d hUF` and Fulton diagonal numerical
equivalence `mkNumericalCodim f d 1`. -/
def SatisfiesGeometricDivisorialD : Prop :=
  ∀ z : RationalCodimGroup f d 1,
    rationalCodimOneAdicCycleClass K Ω l f d hUF z = 0 ↔
      mkNumericalCodim f d 1 z = 0

end ProperGeometricDivisorialD

end GeometricAdicDivisorialCycleClass

section SelfGeometricBaseChange
-- Keep standard transparency so typeclass search never unfolds ChowGroup or Sheaf.H.

theorem fieldSpecMap_self (K : Type u) [Field K] :
    fieldSpecMap K K = 𝟙 (Spec (CommRingCat.of K)) := by
  have h : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := by
    ext x; rfl
  change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _
  rw [h, Spec.map_id]

/-- Canonical lift `Y ⟶ Y ×_{Spec K} Spec K = geometricScheme K K f`. -/
def selfGeometricLift (K : Type u) [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) : Y ⟶ geometricScheme K K f :=
  pullback.lift (𝟙 Y) f (by rw [fieldSpecMap_self, Category.id_comp, Category.comp_id])

@[simp] theorem selfGeometricLift_fst (K : Type u) [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) :
    selfGeometricLift K f ≫ pullback.fst f (fieldSpecMap K K) = 𝟙 Y :=
  pullback.lift_fst _ _ _

@[simp] theorem selfGeometricLift_snd (K : Type u) [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) :
    selfGeometricLift K f ≫ pullback.snd f (fieldSpecMap K K) = f :=
  pullback.lift_snd _ _ _

@[simp] theorem fst_selfGeometricLift (K : Type u) [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of K)) :
    pullback.fst f (fieldSpecMap K K) ≫ selfGeometricLift K f =
      𝟙 (geometricScheme K K f) := by
  apply pullback.hom_ext
  · rw [Category.assoc, selfGeometricLift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, selfGeometricLift_snd, Category.id_comp]
    calc pullback.fst f (fieldSpecMap K K) ≫ f
        = pullback.snd f (fieldSpecMap K K) ≫ fieldSpecMap K K := pullback.condition
      _ = pullback.snd f (fieldSpecMap K K) ≫ 𝟙 _ :=
          congrArg (pullback.snd f (fieldSpecMap K K) ≫ ·) (fieldSpecMap_self K)
      _ = pullback.snd f (fieldSpecMap K K) := Category.comp_id _

/-- Canonical `R`-linear isomorphism between `CoeffCohomology R (geometricScheme K K f) n`
and `CoeffCohomology R Y n` induced by `selfGeometricLift K f`. -/
def selfGeometricCohomEquiv (K : Type u) [Field K]
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of K)) (n : ℕ) :
    CoeffCohomology R (geometricScheme K K f) n ≃ₗ[R] CoeffCohomology R Y n :=
  LinearEquiv.ofLinearMap
    (cohomPullback R (selfGeometricLift K f) n)
    (cohomPullback R (pullback.fst f (fieldSpecMap K K)) n)
    (by
      ext x
      change cohomPullback R (selfGeometricLift K f) n
          (cohomPullback R (pullback.fst f (fieldSpecMap K K)) n x) = x
      rw [← cohomPullback_comp, selfGeometricLift_fst, cohomPullback_id])
    (by
      ext x
      change cohomPullback R (pullback.fst f (fieldSpecMap K K)) n
          (cohomPullback R (selfGeometricLift K f) n x) = x
      rw [← cohomPullback_comp, fst_selfGeometricLift, cohomPullback_id])

section NativeSeparablyClosedDivisorialD

variable (K : Type) [Field K] [IsSepClosure K K]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : K)]
variable {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of K))
variable [IsProper f] [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
variable (d : ℕ) [SmoothOfRelativeDimension d f]
variable (hUF : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))

/-- Concrete additive divisorial `ℚ_ℓ`-adic cycle-class homomorphism
`CH^1(Y)_ℚ →+ CoeffCohomology ℚ_[l] Y (2 * 1)` on a smooth proper integral
locally-factorial scheme over a separably closed field `K`, obtained by
transporting `rationalCodimOneAdicCycleClass K K l f d hUF` across
`selfGeometricCohomEquiv`. -/
def codimOneNativeAdicCycleClass :
    RationalCodimGroup f d 1 →+ CoeffCohomology ℚ_[l] Y (2 * 1) :=
  compAddEquivLeft
    ((RestrictScalars.addEquiv ℚ ℚ_[l]
        (RationalEllAdicCohomology (geometricScheme K K f) l (2 * 1))).trans
      (selfGeometricCohomEquiv K ℚ_[l] f (2 * 1)).toAddEquiv)
    (rationalCodimOneAdicCycleClass K K l f d hUF).toAddMonoidHom

theorem codimOneNativeAdicCycleClass_eq_zero_iff (z : RationalCodimGroup f d 1) :
    codimOneNativeAdicCycleClass K l f d hUF z = 0 ↔
      rationalCodimOneAdicCycleClass K K l f d hUF z = 0 := by
  let E := (RestrictScalars.addEquiv ℚ ℚ_[l]
      (RationalEllAdicCohomology (geometricScheme K K f) l (2 * 1))).trans
    (selfGeometricCohomEquiv K ℚ_[l] f (2 * 1)).toAddEquiv
  change E (rationalCodimOneAdicCycleClass K K l f d hUF z) = 0 ↔ _
  exact ⟨fun h ↦ E.injective (h.trans (map_zero E).symm),
    fun h ↦ (congrArg E h).trans (map_zero E)⟩

/-- **Concrete Zero-Parameter Instantiation of `SatisfiesStandardConjectureDAt`**:
Over a separably closed field `K`, `SatisfiesStandardConjectureDAt ℚ_[l] f d 1`
applied to the genuine Picard–Chow–Kummer cycle class
`codimOneNativeAdicCycleClass K l f d hUF` is equivalent to
`SatisfiesGeometricDivisorialD K K l f d hUF`. -/
theorem satisfiesStandardConjectureDAt_codimOne_iff_geometric :
    SatisfiesStandardConjectureDAt ℚ_[l] f d 1
        (codimOneNativeAdicCycleClass K l f d hUF) ↔
      SatisfiesGeometricDivisorialD K K l f d hUF := by
  constructor
  · intro h z
    exact (codimOneNativeAdicCycleClass_eq_zero_iff K l f d hUF z).symm.trans (h z)
  · intro h z
    exact (codimOneNativeAdicCycleClass_eq_zero_iff K l f d hUF z).trans (h z)

end NativeSeparablyClosedDivisorialD

end SelfGeometricBaseChange

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
