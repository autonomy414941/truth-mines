module

public import TruthMines.Core.NumberTheory.PadicHodge.GaloisHilbert90
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.ContinuousExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Representation
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# The continuous Kummer isomorphism

The coefficient representation is the actual group of n-th roots of unity
in a separable closure. The connecting class of a unit is represented by
the cocycle σ ↦ σ(b)/b, where b is any n-th root. Hilbert 90 and the
fixed-field theorem identify the kernel and prove surjectivity.

Reference: Sharifi, *Group and Galois Cohomology*, Proposition 2.5.4
and Lemma 2.5.8.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open CategoryTheory groupCohomology ShortComplex Rep Representation
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Galois automorphisms restrict to the subgroup of roots of unity. -/
instance rootsOfUnityGaloisAction (n : ℕ) :
    MulDistribMulAction (Gal(L/K)) (rootsOfUnity n L) where
  smul g a := ⟨g • (a : Lˣ), by
    rw [mem_rootsOfUnity, ← smul_pow', (mem_rootsOfUnity _ _).1 a.prop, smul_one]⟩
  one_smul a := Subtype.ext (one_smul _ _)
  mul_smul g h a := Subtype.ext (mul_smul _ _ _)
  smul_one g := Subtype.ext (smul_one _)
  smul_mul g a b := Subtype.ext (smul_mul' _ _ _)

omit [IsGalois K L] in
@[simp]
theorem rootsOfUnity_galois_smul_val (n : ℕ) (g : Gal(L/K)) (a : rootsOfUnity n L) :
    ((g • a : rootsOfUnity n L) : Lˣ) = g • (a : Lˣ) := rfl

/-- The integral-linear representation on roots of unity. -/
abbrev rootsRep (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Rep ℤ (Gal(L/K)) :=
  Rep.ofMulDistribMulAction _ (rootsOfUnity n L)

theorem roots_rep_orbit_locallyConstant (n : ℕ) (a : rootsRep K L n) :
    IsLocallyConstant (fun g : Gal(L/K) => (rootsRep K L n).ρ g a) := by
  apply IsLocallyConstant.desc _ (fun b : rootsRep K L n => ((show rootsOfUnity n L from b) : Lˣ)) _
    Subtype.val_injective
  exact galois_unit_orbit_locallyConstant ((show rootsOfUnity n L from a) : Lˣ)

/-- The natural inclusion of base-field units. -/
abbrev baseUnits : Kˣ →* Lˣ := Units.map (algebraMap K L : K →* L)

omit [IsGalois K L] in
theorem baseUnits_injective : Function.Injective (baseUnits (K := K) (L := L)) :=
  Units.map_injective (algebraMap K L).injective

omit [IsGalois K L] in
@[simp]
theorem galois_smul_baseUnits (g : Gal(L/K)) (a : Kˣ) :
    g • baseUnits (L := L) a = baseUnits (L := L) a := by
  apply Units.ext
  exact g.commutes (a : K)

/-- The invariant units in a Galois extension are exactly those from the base. -/
theorem exists_baseUnits_of_fixed (b : Lˣ) (h : ∀ g : Gal(L/K), g • b = b) :
    ∃ a : Kˣ, baseUnits a = b := by
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := L)
    (b : L)).2 (fun g => congrArg Units.val (h g))
  have hne : a ≠ 0 := by
    intro e
    exact b.ne_zero (by simpa [e] using ha.symm)
  exact ⟨Units.mk0 a hne, Units.ext ha⟩

theorem exists_unit_pow_eq [IsSepClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (a : Lˣ) :
    ∃ b : Lˣ, b ^ n = a := by
  let : NeZero (n : L) := ⟨hn⟩
  obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq (a : L) n
  have hne : b ≠ 0 := by
    intro e
    have hn' : n ≠ 0 := fun h => hn (by simp [h])
    exact a.ne_zero (by simpa [e, hn'] using hb.symm)
  exact ⟨Units.mk0 b hne, Units.ext hb⟩

/-- The root cocycle in the actual root-of-unity coefficient group. -/
def rootCocycleFun (n : ℕ) (b : Lˣ)
    (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n) (g : Gal(L/K)) : rootsOfUnity n L :=
  ⟨g • b / b, by rw [mem_rootsOfUnity, div_pow, ← smul_pow', hb, div_self']⟩

omit [IsGalois K L] in
@[simp]
theorem rootCocycleFun_val (n : ℕ) (b : Lˣ) (hb : ∀ g : Gal(L/K), g • b^n = b^n) (g : Gal(L/K)) :
    (rootCocycleFun n b hb g : Lˣ) = g • b / b := rfl

omit [IsGalois K L] in
theorem rootCocycleFun_cocycle (n : ℕ) (b : Lˣ) (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n) :
    IsMulCocycle₁ (rootCocycleFun n b hb) := by
  intro g h
  apply Subtype.ext
  simp only [rootCocycleFun_val, rootsOfUnity_galois_smul_val, Subgroup.coe_mul,
    mul_smul, smul_div']
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem rootCocycleFun_locallyConstant (n : ℕ) (b : Lˣ) (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n) :
    IsLocallyConstant (rootCocycleFun n b hb) :=
  IsLocallyConstant.desc _ Subtype.val ((galois_unit_orbit_locallyConstant b).div
    (IsLocallyConstant.const b)) Subtype.val_injective

/-- Inhomogeneous continuous cocycle associated with a root. -/
def rootCocycle (n : ℕ) (b : Lˣ) (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n) :
    locallyConstantCocycles (rootsRep K L n) :=
  ⟨cocyclesOfIsMulCocycle₁ (rootCocycleFun_cocycle n b hb),
    (rootCocycleFun_locallyConstant n b hb).comp Additive.ofMul⟩

/-- The class of a root cocycle. -/
def rootClass (n : ℕ) (b : Lˣ) (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n) :
    continuousClasses (rootsRep K L n) :=
  continuousClassMk _ (rootCocycle n b hb)

/-- Identify the actual roots-of-unity representation with the kernel of the
existing multiplication endomorphism on the unit representation. -/
def rootsTorsionAddEquiv (n : ℕ) :
    (rootsRep K L n) ≃+ repTorsion (Rep.ofAlgebraAutOnUnits K L) n where
  toFun a := ⟨Additive.ofMul (show rootsOfUnity n L from a).val, by
    change (show rootsOfUnity n L from a).val ^ n = 1
    exact (mem_rootsOfUnity _ _).1 (show rootsOfUnity n L from a).prop⟩
  invFun b := Additive.ofMul ⟨b.val.toMul, (mem_rootsOfUnity _ _).2 b.prop⟩
  left_inv a := rfl
  right_inv b := rfl
  map_add' a b := rfl

/-- The root-of-unity and multiplication-kernel representations agree equivariantly. -/
def rootsTorsionIso (n : ℕ) :
    rootsRep K L n ≅ repTorsion (Rep.ofAlgebraAutOnUnits K L) n :=
  Rep.mkIso (.mk (rootsTorsionAddEquiv (K := K) (L := L) n).toIntLinearEquiv
    (fun g => by ext a; rfl))

/-- The actual Kummer short complex, with the existing multiplication sequence
transported to the roots-of-unity coefficient representation. -/
def unitKummerSequence (n : ℕ) : ShortComplex (Rep ℤ (Gal(L/K))) :=
  ShortComplex.mk ((rootsTorsionIso (K := K) (L := L) n).hom ≫
    (multiplicationSequence (Rep.ofAlgebraAutOnUnits K L) n).f)
    (multiplicationSequence (Rep.ofAlgebraAutOnUnits K L) n).g (by
      rw [Category.assoc, (multiplicationSequence (Rep.ofAlgebraAutOnUnits K L) n).zero]
      simp)

/-- Base-field units are precisely the invariants of the unit representation. -/
def baseUnitsEquivInvariants : Additive Kˣ ≃+ (Rep.ofAlgebraAutOnUnits K L).ρ.invariants := by
  let f : Additive Kˣ →+ (Rep.ofAlgebraAutOnUnits K L).ρ.invariants := {
    toFun := fun a => ⟨Additive.ofMul (baseUnits (L := L) a.toMul),
      fun g => galois_smul_baseUnits g a.toMul⟩
    map_zero' := by apply Subtype.ext; exact map_one (baseUnits (K := K) (L := L))
    map_add' := fun a b => by apply Subtype.ext; exact map_mul (baseUnits (K := K) (L := L)) _ _ }
  apply AddEquiv.ofBijective f
  constructor
  · intro a b h
    exact baseUnits_injective (congrArg Subtype.val h)
  · intro b
    obtain ⟨a,ha⟩ := exists_baseUnits_of_fixed b.val.toMul (fun g => b.prop g)
    exact ⟨Additive.ofMul a, Subtype.ext ha⟩

section Kummer

variable [IsSepClosed L] (n : ℕ) (hn : (n : L) ≠ 0)

-- Use the ambient cohomology submodule's scalar action on classes.
local instance (priority := high) : Module ℤ (continuousClasses (rootsRep K L n)) :=
  (continuousClasses (rootsRep K L n)).module

omit [IsGalois K L] in
/-- Exactness of the Kummer sequence follows from the standard multiplication
short exact sequence and surjectivity of powers in a separably closed field. -/
theorem unitKummerSequence_shortExact (hzero : (n : L) ≠ 0) : (unitKummerSequence (K := K) (L := L) n).ShortExact := by
  let S := multiplicationSequence (Rep.ofAlgebraAutOnUnits K L) n
  have hs : Function.Surjective (fun a : Rep.ofAlgebraAutOnUnits K L => n • a) := by
    intro a
    obtain ⟨b,hb⟩ := exists_unit_pow_eq n hzero a.toMul
    exact ⟨Additive.ofMul b,hb⟩
  let e : unitKummerSequence (K := K) (L := L) n ≅ S :=
    ShortComplex.isoMk (rootsTorsionIso n) (Iso.refl _) (Iso.refl _)
      (by simp [unitKummerSequence, S]) (by simp [unitKummerSequence, S])
  exact ShortComplex.shortExact_of_iso e.symm
    (multiplicationSequence_shortExact (Rep.ofAlgebraAutOnUnits K L) n hs)

/-- A choice of root used to calculate the canonical connecting homomorphism. -/
def chosenRoot (a : Kˣ) : Lˣ :=
  (exists_unit_pow_eq n hn (baseUnits a)).choose

omit [IsGalois K L] in
theorem chosenRoot_pow (a : Kˣ) :
    chosenRoot (L := L) n hn a ^ n = baseUnits a :=
  (exists_unit_pow_eq n hn (baseUnits a)).choose_spec

omit [IsGalois K L] in
theorem chosenRoot_fixed (a : Kˣ) (g : Gal(L/K)) :
    g • chosenRoot (L := L) n hn a ^ n = chosenRoot (L := L) n hn a ^ n := by
  rw [chosenRoot_pow, galois_smul_baseUnits]

/-- The Kummer homomorphism is the existing native continuous connecting
homomorphism on the actual multiplication short exact sequence. -/
def kummerConnecting : Additive Kˣ →ₗ[ℤ] nativeH1 (rootsRep K L n) :=
  (nativeConnecting (unitKummerSequence_shortExact (K := K) (L := L) n hn)
    (roots_rep_orbit_locallyConstant n) units_rep_orbit_locallyConstant).comp
      (baseUnitsEquivInvariants (K := K) (L := L)).toIntLinearEquiv.toLinearMap

/-- The same canonical connecting homomorphism in continuous inhomogeneous classes. -/
def kummerClasses : Additive Kˣ →ₗ[ℤ] continuousClasses (rootsRep K L n) :=
  (discreteH1Comparison _ (roots_rep_orbit_locallyConstant n)).toLinearMap.comp
    (kummerConnecting n hn)

/-- The native connecting homomorphism is calculated by the root cocycle for
any choice of lift in the multiplication sequence. -/
theorem kummerClasses_apply_of_root (a : Kˣ) (b : Lˣ) (hb : b^n = baseUnits a)
    (hfix : ∀ g : Gal(L/K), g • b^n = b^n) :
    kummerClasses (K := K) n hn (Additive.ofMul a) = rootClass n b hfix := by
  let S := unitKummerSequence (K := K) (L := L) n
  let hS := unitKummerSequence_shortExact (K := K) (L := L) n hn
  let e := discreteH1Comparison (rootsRep K L n) (roots_rep_orbit_locallyConstant n)
  let z : S.X₃.ρ.invariants := baseUnitsEquivInvariants (K := K) (L := L) (Additive.ofMul a)
  apply Subtype.ext
  change (e (nativeConnecting hS (roots_rep_orbit_locallyConstant n)
    units_rep_orbit_locallyConstant z)).val = _
  change (e (e.symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  have hy : S.g.hom (Additive.ofMul b) = (z : S.X₃) := hb
  have hx : S.f.hom ∘ ((rootCocycle n b hfix).val : Gal(L/K) → rootsRep K L n) =
      d₀₁ S.X₂ (Additive.ofMul b) := by funext g; rfl
  change groupCohomology.δ hS 0 1 rfl ((H0Iso S.X₃).inv z) =
    H1π _ (rootCocycle n b hfix).val
  rw [δ₀_apply hS z (Additive.ofMul b) hy _ hx]
  rfl

/-- The subgroup of n-th powers in additive notation. -/
def unitPowerSubmodule (K : Type) [Field K] (n : ℕ) : Submodule ℤ (Additive Kˣ) :=
  LinearMap.range (LinearMap.lsmul ℤ (Additive Kˣ) (n : ℤ))

theorem ker_kummerConnecting : LinearMap.ker (kummerConnecting (K := K) n hn) =
    unitPowerSubmodule K n := by
  ext a
  let S := unitKummerSequence (K := K) (L := L) n
  let hS := unitKummerSequence_shortExact (K := K) (L := L) n hn
  let β := baseUnitsEquivInvariants (K := K) (L := L)
  let d := nativeConnecting hS (roots_rep_orbit_locallyConstant n) units_rep_orbit_locallyConstant
  have h0 := (nativeConnecting_exact hS (roots_rep_orbit_locallyConstant n)
    units_rep_orbit_locallyConstant units_rep_orbit_locallyConstant).1
  have hβ (c : Additive Kˣ) : (invariantsFunctor ℤ (Gal(L/K))).map S.g (β c) = β (n • c) := by
    rw [map_nsmul]
    rfl
  change d (β a) = 0 ↔ ∃ c : Additive Kˣ, (n : ℤ) • c = a
  constructor
  · intro ha
    obtain ⟨c,hc⟩ := (h0 (β a)).1 ha
    obtain ⟨b,rfl⟩ := β.surjective c
    exact ⟨b,(Nat.cast_smul_eq_nsmul ℤ n b).trans
      (β.injective ((hβ b).symm.trans hc))⟩
  · rintro ⟨b,hb⟩
    have hb' : n • b = a := (Nat.cast_smul_eq_nsmul ℤ n b).symm.trans hb
    exact (h0 _).2 ⟨β b,(hβ b).trans (congrArg β hb')⟩

theorem kummerConnecting_surjective : Function.Surjective (kummerConnecting (K := K) n hn) := by
  intro x
  let S := unitKummerSequence (K := K) (L := L) n
  let hS := unitKummerSequence_shortExact (K := K) (L := L) n hn
  let β := baseUnitsEquivInvariants (K := K) (L := L)
  have h1 := (nativeConnecting_exact hS (roots_rep_orbit_locallyConstant n)
    units_rep_orbit_locallyConstant units_rep_orbit_locallyConstant).2.1
  obtain ⟨z,hz⟩ := (h1 x).1 (nativeH1_units_eq_zero (nativeCoeffMap S.f x))
  obtain ⟨a,rfl⟩ := β.surjective z
  exact ⟨a,hz⟩

/-- The canonical continuous Kummer isomorphism for any separably closed
Galois extension of the base and every invertible exponent. -/
def kummerEquiv :
    (Additive Kˣ ⧸ unitPowerSubmodule K n) ≃ₗ[ℤ] nativeH1 (rootsRep K L n) :=
  (Submodule.quotEquivOfEq _ _ (ker_kummerConnecting n hn).symm).trans
    ((kummerConnecting n hn).quotKerEquivOfSurjective (kummerConnecting_surjective n hn))

@[simp]
theorem kummerEquiv_mk (a : Additive Kˣ) :
    kummerEquiv (K := K) n hn (Submodule.Quotient.mk a) = kummerConnecting n hn a := by
  simp [kummerEquiv]

end Kummer

end TruthMines.Core.NumberTheory.PadicHodge
