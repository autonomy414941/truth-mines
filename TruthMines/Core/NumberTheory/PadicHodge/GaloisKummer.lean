module

public import TruthMines.Core.NumberTheory.PadicHodge.GaloisHilbert90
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

open CategoryTheory groupCohomology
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

theorem rootClass_eq_of_pow_eq (n : ℕ) {b c : Lˣ}
    (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n)
    (hc : ∀ g : Gal(L/K), g • c ^ n = c ^ n) (h : b ^ n = c ^ n) :
    rootClass n b hb = rootClass n c hc := by
  let z : rootsOfUnity n L := ⟨b / c, by rw [mem_rootsOfUnity, div_pow, h, div_self']⟩
  apply Subtype.ext
  apply (H1π_eq_iff _ _).2
  refine ⟨Additive.ofMul z, ?_⟩
  funext g
  apply Subtype.ext
  change g • (b / c) / (b / c) = (g • b / b) / (g • c / c)
  rw [smul_div']
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem rootClass_mul (n : ℕ) (b c : Lˣ)
    (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n)
    (hc : ∀ g : Gal(L/K), g • c ^ n = c ^ n)
    (hbc : ∀ g : Gal(L/K), g • (b*c) ^ n = (b*c) ^ n) :
    rootClass n (b*c) hbc = rootClass n b hb + rootClass n c hc := by
  have e : rootCocycle n (b*c) hbc = rootCocycle n b hb + rootCocycle n c hc := by
    apply Subtype.ext
    ext g
    apply Subtype.ext
    change g • (b*c) / (b*c) = (g • b / b) * (g • c / c)
    rw [smul_mul']
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  exact (congrArg (continuousClassMk _) e).trans (map_add _ _ _)

theorem rootClass_eq_zero_iff (n : ℕ) (b : Lˣ)
    (hb : ∀ g : Gal(L/K), g • b ^ n = b ^ n) :
    rootClass n b hb = 0 ↔ ∃ a : Kˣ, (baseUnits a : Lˣ) ^ n = b ^ n := by
  constructor
  · intro h
    have hz := (H1π_eq_zero_iff (rootCocycle n b hb).val).1 (congrArg Subtype.val h)
    obtain ⟨z,hz⟩ := hz
    let ζ : rootsOfUnity n L := z
    let u := b / (ζ : Lˣ)
    have hu (g : Gal(L/K)) : g • u = u := by
      have hh := congrArg (fun f : Gal(L/K) → rootsRep K L n => ((show rootsOfUnity n L from f g) : Lˣ)) hz
      change g • (ζ : Lˣ) / (ζ : Lˣ) = g • b / b at hh
      change g • (b / ζ.val) = b / ζ.val
      rw [smul_div']
      calc
        g • b / (g • (ζ : Lˣ)) =
            (g • b / b) / (g • (ζ : Lˣ) / (ζ : Lˣ)) * (b / ζ.val) := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        _ = b / ζ.val := by rw [hh, div_self', one_mul]
    obtain ⟨a,ha⟩ := exists_baseUnits_of_fixed u hu
    refine ⟨a, ?_⟩
    rw [ha, show u = b / ζ.val from rfl, div_pow,
      (mem_rootsOfUnity _ _).1 ζ.prop, div_one]
  · rintro ⟨a,ha⟩
    let c := baseUnits (L := L) a
    have hc (g : Gal(L/K)) : g • c ^ n = c ^ n := by
      rw [smul_pow', galois_smul_baseUnits]
    rw [rootClass_eq_of_pow_eq n hb hc ha.symm]
    apply Subtype.ext
    apply (H1π_eq_zero_iff _).2
    refine ⟨0, ?_⟩
    funext g
    apply Subtype.ext
    rw [map_zero]
    change (1 : Lˣ) = g • c / c
    rw [show g • c = c from galois_smul_baseUnits g a, div_self']

section Kummer

variable [IsSepClosed L] (n : ℕ) (hn : (n : L) ≠ 0)

-- Keep the scalar action of the ambient cohomology module on the submodule of classes.
local instance (priority := high) : Module ℤ (continuousClasses (rootsRep K L n)) :=
  (continuousClasses (rootsRep K L n)).module

/-- A choice of root used solely to realize the canonical connecting map. -/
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

/-- Kummer connecting homomorphism, represented in continuous classes. -/
def kummerClasses : Additive Kˣ →ₗ[ℤ] continuousClasses (rootsRep K L n) := by
  let f : Additive Kˣ →+ continuousClasses (rootsRep K L n) := {
    toFun := fun a => rootClass n (chosenRoot n hn a.toMul) (chosenRoot_fixed n hn a.toMul)
    map_zero' := (rootClass_eq_zero_iff _ _ _).2 ⟨1, by rw [chosenRoot_pow]; simp⟩
    map_add' := fun a b => by
      let u := chosenRoot n hn a.toMul
      let v := chosenRoot n hn b.toMul
      have huv : (u*v)^n = baseUnits (L := L) (a.toMul*b.toMul) := by
        rw [mul_pow, show u^n = baseUnits a.toMul from chosenRoot_pow n hn _,
          show v^n = baseUnits b.toMul from chosenRoot_pow n hn _, map_mul]
      have hfix (g : Gal(L/K)) : g • (u*v)^n = (u*v)^n := by
        rw [huv, galois_smul_baseUnits]
      change rootClass n (chosenRoot n hn (a+b).toMul) _ = _
      rw [rootClass_eq_of_pow_eq n _ hfix (by rw [chosenRoot_pow, huv]; rfl)]
      exact rootClass_mul n u v _ _ hfix
  }
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro r a
  rw [RingHom.id_apply]
  exact (map_zsmul f r a).trans
    (int_smul_eq_zsmul (continuousClasses (rootsRep K L n)).module r (f a)).symm

theorem kummerClasses_apply_of_root (a : Kˣ) (b : Lˣ) (hb : b^n = baseUnits a)
    (hfix : ∀ g : Gal(L/K), g • b^n = b^n) :
    kummerClasses (K := K) n hn (Additive.ofMul a) = rootClass n b hfix :=
  rootClass_eq_of_pow_eq n _ _ ((chosenRoot_pow n hn a).trans hb.symm)

theorem kummerClasses_eq_zero_iff (a : Kˣ) :
    kummerClasses (K := K) n hn (Additive.ofMul a) = 0 ↔ ∃ c : Kˣ, c^n = a := by
  change rootClass (K := K) n (chosenRoot n hn a) _ = 0 ↔ _
  rw [rootClass_eq_zero_iff]
  simp only [chosenRoot_pow, ← map_pow]
  exact exists_congr (fun c => baseUnits_injective.eq_iff)

theorem kummerClasses_surjective : Function.Surjective (kummerClasses (K := K) n hn) := by
  intro x
  obtain ⟨z,hz,hx⟩ := (mem_continuousClasses_iff _ _).1 x.prop
  let f : Gal(L/K) → Lˣ := fun g => (show rootsOfUnity n L from z g).val
  have hf : IsMulCocycle₁ f := by
    intro g h
    exact congrArg Subtype.val
      ((isMulCocycle₁_of_mem_cocycles₁ _ z.prop) g h)
  obtain ⟨b,hb⟩ := continuous_hilbert90 f (hz.comp fun t : rootsRep K L n => (show rootsOfUnity n L from t).val) hf
  have hfix (g : Gal(L/K)) : g • b^n = b^n := by
    have e : (f g)^n = 1 := (mem_rootsOfUnity _ _).1 (show rootsOfUnity n L from z g).prop
    rw [← hb g, div_pow, ← smul_pow', div_eq_one] at e
    exact e
  obtain ⟨a,ha⟩ := exists_baseUnits_of_fixed (b^n) hfix
  refine ⟨Additive.ofMul a, ?_⟩
  rw [kummerClasses_apply_of_root n hn a b ha.symm hfix]
  apply Subtype.ext
  have e : (rootCocycle n b hfix).val = z := by
    ext g
    apply Subtype.ext
    exact hb g
  exact (congrArg (H1π _) e).trans hx

/-- The Kummer homomorphism with actual native continuous cohomology as codomain. -/
def kummerConnecting : Additive Kˣ →ₗ[ℤ] nativeH1 (rootsRep K L n) := by
  exact (discreteH1Comparison _ (roots_rep_orbit_locallyConstant n)).symm.toLinearMap.comp
    (kummerClasses n hn)

/-- The subgroup of n-th powers in additive notation. -/
def unitPowerSubmodule (K : Type) [Field K] (n : ℕ) : Submodule ℤ (Additive Kˣ) :=
  LinearMap.range (LinearMap.lsmul ℤ (Additive Kˣ) (n : ℤ))

theorem ker_kummerConnecting : LinearMap.ker (kummerConnecting (K := K) n hn) =
    unitPowerSubmodule K n := by
  ext a
  change kummerConnecting (K := K) n hn a = 0 ↔ ∃ c : Additive Kˣ, (n : ℤ) • c = a
  change (discreteH1Comparison _ (roots_rep_orbit_locallyConstant n)).symm
    (kummerClasses n hn a) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  change kummerClasses (K := K) n hn (Additive.ofMul a.toMul) = 0 ↔ _
  rw [kummerClasses_eq_zero_iff]
  rfl

theorem kummerConnecting_surjective : Function.Surjective (kummerConnecting (K := K) n hn) :=
  (discreteH1Comparison _ (roots_rep_orbit_locallyConstant n)).symm.surjective.comp
    (kummerClasses_surjective n hn)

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
