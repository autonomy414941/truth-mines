module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TruthMines.Core.NumberTheory.ClassGroups.RadicandDensity
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Arch
public import TruthMines.Core.NumberTheory.Arith.CFT.Dual
public import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal
public import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite
import TruthMines.Core.NumberTheory.Arith.CFT.Spec
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Global class field theory bridge to everywhere-unramified abelian extensions

For every number field `K : IntermediateField ℚ ℂ`, this module uses the unconditional global
class field theory correspondence (`CFT.Full` from
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory`) to establish the exact
Hilbert class field bijection between subgroups of `ClassGroup (𝓞 K)` with quotient isomorphic to
a finite abelian group `H` and unmarked everywhere-unramified (at all finite and archimedean places)
Galois `H`-extensions `L : IntermediateField ℚ ℂ` of `K`.

Specializing via the canonical embedding `imagQuadIntermediateField hd : IntermediateField ℚ ℂ` of
`ImagQuadField d = QuadraticAlgebra ℚ d 0` (`d < 0`, mapping `√d` to `i √|d|`), for every finite
commutative group `H` and every `d : ℤ` we obtain:

* `imagQuadClassSurjCount H d = Fintype.card (H ≃* H) * imagQuadUnramifiedExtCount H d`,
* `Tendsto (imagQuadSurjMoment H) atTop (𝓝 1)` holds if and only if the average number of unmarked
  everywhere-unramified `H`-extensions across `d ∈ imagQuadRadicands X` converges to `1 / |Aut(H)|`
  (equivalently, the total count divided by `X` converges to `3 / (π ^ 2 * |Aut(H)|)`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.ClassGroups

open Filter Topology
open TruthMines.Core.NumberTheory
open scoped Classical IsMulCommutative

/-! ### Section 1: Surjection kernel orbits on finite commutative groups -/

/-- For a subgroup `N ≤ C` whose quotient `C ⧸ N` is isomorphic to `H`, surjective homomorphisms
`f : C →* H` with `f.ker = N` are in bijection with `H ≃* H`. -/
noncomputable def surjKerFiberEquivAut {C H : Type*} [CommGroup C] [CommGroup H]
    (N : Subgroup C) (e₀ : (C ⧸ N) ≃* H) :
    {f : C →* H // Function.Surjective f ∧ f.ker = N} ≃ (H ≃* H) where
  toFun f :=
    let liftHom : (C ⧸ N) →* H := QuotientGroup.lift N f.1 (le_of_eq f.2.2.symm)
    have hbij : Function.Bijective liftHom := by
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_one]
        intro q hq
        obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N q
        change (c : C ⧸ N) = 1
        rw [QuotientGroup.eq_one_iff, ← f.2.2]
        exact hq
      · intro y
        obtain ⟨c, rfl⟩ := f.2.1 y
        exact ⟨QuotientGroup.mk' N c, rfl⟩
    e₀.symm.trans (MulEquiv.ofBijective liftHom hbij)
  invFun α :=
    ⟨α.toMonoidHom.comp (e₀.toMonoidHom.comp (QuotientGroup.mk' N)),
      α.surjective.comp (e₀.surjective.comp (QuotientGroup.mk'_surjective N)), by
        ext c
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.map_eq_one_iff]
        exact QuotientGroup.eq_one_iff c⟩
  left_inv f := by
    apply Subtype.ext
    ext c
    simp
  right_inv α := by
    ext y
    obtain ⟨q, rfl⟩ := e₀.surjective y
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N q
    simp

/-- For finite commutative groups `C` and `H`, the number of surjective homomorphisms `C →* H`
equals `|Aut(H)|` times the number of subgroups `N ≤ C` with `C ⧸ N ≃* H`. -/
theorem surjCount_eq_aut_card_mul_card_quotientIso (C H : Type*)
    [CommGroup C] [Finite C] [CommGroup H] [Fintype H] :
    surjCount C H =
      Fintype.card (H ≃* H) * Nat.card {N : Subgroup C // Nonempty ((C ⧸ N) ≃* H)} := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have _ : Finite (C →* H) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let _ : Fintype (C →* H) := Fintype.ofFinite (C →* H)
  let QSub := {N : Subgroup C // Nonempty ((C ⧸ N) ≃* H)}
  let _ : Fintype QSub := Fintype.ofFinite QSub
  let kerMap : {f : C →* H // Function.Surjective f} → QSub := fun f =>
    ⟨f.1.ker, ⟨QuotientGroup.quotientKerEquivOfSurjective f.1 f.2⟩⟩
  have hsigma :
      surjCount C H = Nat.card (Σ N : QSub, {f : {f : C →* H // Function.Surjective f} // kerMap f = N}) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv kerMap).symm
  let _ : ∀ N : QSub, Fintype {f : {f : C →* H // Function.Surjective f} // kerMap f = N} :=
    fun _ => Fintype.ofFinite _
  rw [hsigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ N : QSub,
      Fintype.card {f : {f : C →* H // Function.Surjective f} // kerMap f = N} =
        Fintype.card (H ≃* H) := by
    intro ⟨N, hN⟩
    obtain ⟨e₀⟩ := hN
    let eFib : {f : {f : C →* H // Function.Surjective f} // kerMap f = ⟨N, ⟨e₀⟩⟩} ≃
        {f : C →* H // Function.Surjective f ∧ f.ker = N} :=
      { toFun := fun g => ⟨g.1.1, g.1.2, congrArg Subtype.val g.2⟩
        invFun := fun g => ⟨⟨g.1, g.2.1⟩, Subtype.ext g.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr (eFib.trans (surjKerFiberEquivAut N e₀))
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card]
  rfl

/-! ### Section 2: Canonical `ℂ`-embedding of `ImagQuadField d` (`d < 0`) -/

/-- Canonical upper-half-plane square root `i √|d| ∈ ℂ` of a negative integer `d < 0`. -/
noncomputable def imagQuadComplexRoot (d : ℤ) : ℂ :=
  Complex.I * ((Real.sqrt ((-d : ℤ) : ℝ) : ℝ) : ℂ)

/-- For `d < 0`, `(i √|d|)^2 = d` in `ℂ`. -/
theorem imagQuadComplexRoot_mul_self {d : ℤ} (hd : d < 0) :
    imagQuadComplexRoot d * imagQuadComplexRoot d =
      (d : ℚ) • (1 : ℂ) + (0 : ℚ) • imagQuadComplexRoot d := by
  have hnn : (0 : ℝ) ≤ ((-d : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ -d := by omega
    exact_mod_cast this
  have hsq : Real.sqrt ((-d : ℤ) : ℝ) * Real.sqrt ((-d : ℤ) : ℝ) = -(d : ℝ) := by
    rw [Real.mul_self_sqrt hnn, Int.cast_neg]
  unfold imagQuadComplexRoot
  have hlhs :
      (Complex.I * ((Real.sqrt ((-d : ℤ) : ℝ) : ℝ) : ℂ)) *
        (Complex.I * ((Real.sqrt ((-d : ℤ) : ℝ) : ℝ) : ℂ)) = (d : ℂ) := by
    calc
      (Complex.I * ((Real.sqrt ((-d : ℤ) : ℝ) : ℝ) : ℂ)) *
          (Complex.I * ((Real.sqrt ((-d : ℤ) : ℝ) : ℝ) : ℂ))
        = (Complex.I * Complex.I) *
            (((Real.sqrt ((-d : ℤ) : ℝ) * Real.sqrt ((-d : ℤ) : ℝ) : ℝ) : ℂ)) := by
          push_cast; ring
      _ = (-1 : ℂ) * ((-(d : ℝ) : ℝ) : ℂ) := by
          rw [Complex.I_mul_I, hsq]
      _ = (d : ℂ) := by push_cast; ring
  rw [hlhs, zero_smul, add_zero, Algebra.smul_def, mul_one]
  norm_cast

/-- Canonical `ℚ`-algebra embedding `ImagQuadField d →ₐ[ℚ] ℂ` sending `ω = √d` to `i √|d|`. -/
noncomputable def imagQuadToComplex {d : ℤ} (hd : d < 0) : ImagQuadField d →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨imagQuadComplexRoot d, imagQuadComplexRoot_mul_self hd⟩

/-- Canonical realization of `ℚ(√d)` (`d < 0`) as an `IntermediateField ℚ ℂ`. -/
noncomputable def imagQuadIntermediateField {d : ℤ} (hd : d < 0) : IntermediateField ℚ ℂ :=
  let _ := imagQuadField_fact hd
  (imagQuadToComplex hd).fieldRange

/-- Canonical `ℚ`-algebra isomorphism between `ImagQuadField d` and `imagQuadIntermediateField hd`. -/
noncomputable def imagQuadAlgEquiv {d : ℤ} (hd : d < 0) :
    let _ := imagQuadField_fact hd
    ImagQuadField d ≃ₐ[ℚ] imagQuadIntermediateField hd :=
  let _ := imagQuadField_fact hd
  AlgEquiv.ofInjectiveField (imagQuadToComplex hd)

/-- `imagQuadIntermediateField hd` is a `NumberField` for every `d < 0`. -/
instance imagQuadIntermediateField_numberField {d : ℤ} (hd : d < 0) :
    NumberField (imagQuadIntermediateField hd) := by
  let _ := imagQuadField_fact hd
  let _ := imagQuadField_numberField hd
  exact
    { to_charZero := inferInstance
      to_finiteDimensional :=
        Module.Finite.equiv (imagQuadAlgEquiv hd).toLinearEquiv }

/-- Canonical ideal class-group isomorphism between `𝓞 (ImagQuadField d)` and
`𝓞 (imagQuadIntermediateField hd)`. -/
noncomputable def imagQuadClassGroupEquiv {d : ℤ} (hd : d < 0) :
    let _ := imagQuadField_fact hd
    ClassGroup (NumberField.RingOfIntegers (ImagQuadField d)) ≃*
      ClassGroup (NumberField.RingOfIntegers (imagQuadIntermediateField hd)) :=
  let _ := imagQuadField_fact hd
  ClassGroup.mulEquiv
    (NumberField.RingOfIntegers.mapRingEquiv (imagQuadAlgEquiv hd).toRingEquiv)

/-! ### Section 3: Unconditional global CFT Hilbert class field correspondence -/

/-- Subgroup of everywhere-unramified (at all finite and archimedean places) continuous Galois
characters of a number field `K : IntermediateField ℚ ℂ`. -/
def unramGalChars (K : IntermediateField ℚ ℂ) [NumberField K] :
    Subgroup (Arith.CFT.GalChar K) where
  carrier := {χ | (∀ v : Arith.FinPlace K, χ.IsUnramified v) ∧
    ∀ (g : Transcendence.GQ) (hg : Arith.archConj g ∈ Transcendence.GK K),
      χ ⟨Arith.archConj g, hg⟩ = 1}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := fun {χ η} hχ hη =>
    ⟨fun v g hg => by
      have h1 : χ g = 1 := (Arith.CFT.Char.mem_ker χ).mp (hχ.1 v hg)
      have h2 : η g = 1 := (Arith.CFT.Char.mem_ker η).mp (hη.1 v hg)
      exact (Arith.CFT.Char.mem_ker (χ * η)).mpr
        (by rw [Arith.CFT.Char.mul_apply, h1, h2, mul_one]),
     fun g hg => by
      rw [Arith.CFT.Char.mul_apply, hχ.2 g hg, hη.2 g hg, mul_one]⟩
  inv_mem' := fun {χ} hχ =>
    ⟨fun v g hg => by
      have h1 : χ g = 1 := (Arith.CFT.Char.mem_ker χ).mp (hχ.1 v hg)
      exact (Arith.CFT.Char.mem_ker χ⁻¹).mpr
        (by rw [Arith.CFT.Char.inv_apply, h1, inv_one]),
     fun g hg => by
      rw [Arith.CFT.Char.inv_apply, hχ.2 g hg, inv_one]⟩

@[simp] theorem mem_unramGalChars_iff {K : IntermediateField ℚ ℂ} [NumberField K]
    {χ : Arith.CFT.GalChar K} :
    χ ∈ unramGalChars K ↔
      (∀ v : Arith.FinPlace K, χ.IsUnramified v) ∧
      (∀ (g : Transcendence.GQ) (hg : Arith.archConj g ∈ Transcendence.GK K),
        χ ⟨Arith.archConj g, hg⟩ = 1) := Iff.rfl

/-- Under global reciprocity, a Galois character `χ` is unramified at `v : FinPlace K` if and only
if its associated Hecke character `χ.hecke` is unramified at `v`. -/
private theorem isUnramified_iff_hecke_unramified [Arith.CFT.Reciprocity]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (χ : Arith.CFT.GalChar K) (v : Arith.FinPlace K) :
    χ.IsUnramified v ↔ χ.hecke.Unramified v := by
  have : Fact (v.resPrime : ℕ).Prime := ⟨v.resPrime.2⟩
  have hmatch := (χ.match_hecke).unramified_iff (Arith.pointAt v)
  rw [Arith.finPlace_pointAt v] at hmatch
  rw [hmatch]
  unfold Arith.CFT.Char.IsUnramified Arith.inertiaGroup Arith.inertiaAt
  constructor
  · intro hle g hg
    exact hle ⟨g, hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    exact h g hg

/-- Under global reciprocity, a Galois character `χ` is trivial on every complex conjugation fixing
`K` if and only if `χ.hecke.parity v = 1` at every archimedean place `v` of `K`. -/
private theorem archUnramified_iff_hecke_parity [Arith.CFT.Reciprocity]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (χ : Arith.CFT.GalChar K) :
    (∀ (g : Transcendence.GQ) (hg : Arith.archConj g ∈ Transcendence.GK K),
      χ ⟨Arith.archConj g, hg⟩ = 1) ↔
    ∀ v : NumberField.InfinitePlace K, χ.hecke.parity v = 1 := by
  constructor
  · intro harch v
    by_cases hr : v.IsReal
    · obtain ⟨g, hg⟩ := Arith.archEmb_surjective K v.embedding
      have hreal_emb : NumberField.ComplexEmbedding.IsReal (Arith.archEmb K g) := by
        rw [hg]
        exact NumberField.InfinitePlace.isReal_iff.mp hr
      have hg_mem : Arith.archConj g ∈ Transcendence.GK K :=
        (Arith.archConj_mem_GK_iff K g).mpr hreal_emb
      have hmk : NumberField.InfinitePlace.mk (Arith.archEmb K g) = v := by
        rw [hg, NumberField.InfinitePlace.mk_embedding]
      have hpar := (χ.match_hecke).parity g hg_mem
      rw [hmk] at hpar
      rw [hpar]
      exact harch g hg_mem
    · exact χ.hecke.parity_complex (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hr)
  · intro hpar g hg
    rw [← (χ.match_hecke).parity g hg]
    exact hpar (NumberField.InfinitePlace.mk (Arith.archEmb K g))

/-- For any number field `K`, a Hecke character `ψ : Hecke K` vanishes on `Idele.level ∅` if and
only if it is unramified at every finite place and has trivial parity at every archimedean place. -/
private theorem level_empty_le_hecke_ker_iff {K : IntermediateField ℚ ℂ} [NumberField K]
    (ψ : Arith.CFT.Hecke K) :
    Arith.Idele.level ∅ ≤ ψ.ker ↔
      (∀ v : Arith.FinPlace K, ψ.Unramified v) ∧
      (∀ v : NumberField.InfinitePlace K, ψ.parity v = 1) := by
  constructor
  · intro hle
    refine ⟨fun v x hx => ?_, fun v => ?_⟩
    · have hmem : Arith.Idele.single (.fin v) x ∈ Arith.Idele.level (∅ : Set (Arith.Place K)) :=
        (Arith.Idele.single_mem_level x).mpr fun _ => hx
      exact hle hmem
    · change ψ.component (.inf v) (-1) = 1
      have hmem : Arith.Idele.single (.inf v) (-1) ∈ Arith.Idele.level (∅ : Set (Arith.Place K)) :=
        (Arith.Idele.single_mem_level (-1)).mpr fun _ => by simp
      exact hle hmem
  · rintro ⟨hunram, hpar⟩ x hx
    refine Arith.Idele.mem_of_single (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker) fun w => ?_
    cases w with
    | fin v =>
      have hxv : x (.fin v) ∈ (Arith.Place.fin v).subgroup :=
        Arith.Idele.mem_level.mp hx (.fin v) (Set.notMem_empty _)
      exact hunram v (x (.fin v)) hxv
    | inf v =>
      change ψ.component (.inf v) (x (.inf v)) = 1
      rw [ψ.component_inf v (x (.inf v))]
      split_ifs
      · rfl
      · exact hpar v

/-- Helper lifting an everywhere-unramified Hecke character on any number field `K` to
`ClassGroup (𝓞 K) →* (↥qbar)ˣ`. -/
private noncomputable def heckeToClassChar {K : IntermediateField ℚ ℂ} [NumberField K]
    (ψ : Arith.CFT.Hecke K)
    (hψ : (∀ v : Arith.FinPlace K, ψ.Unramified v) ∧
      (∀ v : NumberField.InfinitePlace K, ψ.parity v = 1)) :
    ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ :=
  have hker : (Arith.Idele.classMap (K := K)).ker ≤ ψ.toChar.toUnits.ker := by
    rw [Arith.Idele.ker_classMap, Arith.CFT.Char.ker_toUnits]
    exact sup_le ((level_empty_le_hecke_ker_iff ψ).mpr hψ) ψ.le_ker_diag
  Arith.Idele.classMap.liftOfSurjective Arith.Idele.classMap_surjective ⟨ψ.toChar.toUnits, hker⟩

private theorem heckeToClassChar_classMap {K : IntermediateField ℚ ℂ} [NumberField K]
    (ψ : Arith.CFT.Hecke K)
    (hψ : (∀ v : Arith.FinPlace K, ψ.Unramified v) ∧
      (∀ v : NumberField.InfinitePlace K, ψ.parity v = 1))
    (x : Arith.Idele K) :
    ((heckeToClassChar ψ hψ (Arith.Idele.classMap x) : (↥Transcendence.qbar)ˣ) :
      Transcendence.qbar) = ψ x := by
  have heq := DFunLike.congr_fun
    (congrArg Subtype.val
      ((Arith.Idele.classMap.liftOfSurjective Arith.Idele.classMap_surjective).symm_apply_apply
        ⟨ψ.toChar.toUnits, by
          rw [Arith.Idele.ker_classMap, Arith.CFT.Char.ker_toUnits]
          exact sup_le ((level_empty_le_hecke_ker_iff ψ).mpr hψ) ψ.le_ker_diag⟩)) x
  exact congrArg Units.val heq

/-- Helper pulling back a character of `ClassGroup (𝓞 K)` to an everywhere-unramified Hecke
character of `K`. -/
private noncomputable def classCharToHecke {K : IntermediateField ℚ ℂ} [NumberField K]
    (φ : ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ) :
    Arith.CFT.Hecke K where
  toMonoidHom := (Units.coeHom Transcendence.qbar).comp (φ.comp Arith.Idele.classMap)
  isOpen_ker :=
    Subgroup.isOpen_mono
      (fun x hx => by
        change ((φ (Arith.Idele.classMap x) : (↥Transcendence.qbar)ˣ) : Transcendence.qbar) = 1
        have hcm : Arith.Idele.classMap x = 1 := by
          rw [← MonoidHom.mem_ker, Arith.Idele.ker_classMap]
          exact Subgroup.mem_sup_left hx
        rw [hcm, map_one, Units.val_one])
      (Arith.Idele.isOpen_level ∅)
  principal := fun a => by
    change ((φ (Arith.Idele.classMap (Arith.Idele.diag a)) : (↥Transcendence.qbar)ˣ) :
      Transcendence.qbar) = 1
    rw [Arith.Idele.classMap_diag, map_one, Units.val_one]

private theorem classCharToHecke_everywhere_unramified {K : IntermediateField ℚ ℂ} [NumberField K]
    (φ : ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ) :
    (∀ v : Arith.FinPlace K, (classCharToHecke φ).Unramified v) ∧
      (∀ v : NumberField.InfinitePlace K, (classCharToHecke φ).parity v = 1) := by
  refine (level_empty_le_hecke_ker_iff (classCharToHecke φ)).mp (fun x hx => ?_)
  change ((φ (Arith.Idele.classMap x) : (↥Transcendence.qbar)ˣ) : Transcendence.qbar) = 1
  have hcm : Arith.Idele.classMap x = 1 := by
    rw [← MonoidHom.mem_ker, Arith.Idele.ker_classMap]
    exact Subgroup.mem_sup_left hx
  rw [hcm, map_one, Units.val_one]

/-- Unconditional global CFT isomorphism between everywhere-unramified Galois characters of any
number field `K : IntermediateField ℚ ℂ` and characters of `ClassGroup (𝓞 K)`. -/
private noncomputable def unramGalCharEquivClassChar {K : IntermediateField ℚ ℂ} [NumberField K] :
    unramGalChars K ≃* (ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ) := by
  haveI : Arith.CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  refine
    { toFun := fun χ =>
        heckeToClassChar χ.1.hecke
          ⟨fun v => (isUnramified_iff_hecke_unramified χ.1 v).mp (χ.2.1 v),
           (archUnramified_iff_hecke_parity χ.1).mp χ.2.2⟩
      invFun := fun φ =>
        ⟨(classCharToHecke φ).galois,
          ⟨fun v => by
            rw [isUnramified_iff_hecke_unramified, Arith.CFT.Hecke.hecke_galois]
            exact (classCharToHecke_everywhere_unramified φ).1 v,
           (archUnramified_iff_hecke_parity (classCharToHecke φ).galois).mpr fun v => by
            rw [Arith.CFT.Hecke.hecke_galois]
            exact (classCharToHecke_everywhere_unramified φ).2 v⟩⟩
      left_inv := fun χ => by
        apply Subtype.ext
        dsimp only
        have hEq : classCharToHecke
            (heckeToClassChar χ.1.hecke
              ⟨fun v => (isUnramified_iff_hecke_unramified χ.1 v).mp (χ.2.1 v),
               (archUnramified_iff_hecke_parity χ.1).mp χ.2.2⟩) = χ.1.hecke :=
          Arith.CFT.Hecke.ext fun x =>
            heckeToClassChar_classMap χ.1.hecke
              ⟨fun v => (isUnramified_iff_hecke_unramified χ.1 v).mp (χ.2.1 v),
               (archUnramified_iff_hecke_parity χ.1).mp χ.2.2⟩ x
        rw [hEq]
        exact Arith.CFT.GalChar.galois_hecke χ.1
      right_inv := fun φ =>
        MonoidHom.ext fun c => by
          obtain ⟨x, rfl⟩ := Arith.Idele.classMap_surjective c
          apply Units.ext
          rw [heckeToClassChar_classMap]
          change (classCharToHecke φ).galois.hecke x = _
          rw [Arith.CFT.Hecke.hecke_galois]
          rfl
      map_mul' := fun χ₁ χ₂ =>
        MonoidHom.ext fun c => by
          obtain ⟨x, rfl⟩ := Arith.Idele.classMap_surjective c
          apply Units.ext
          change (heckeToClassChar (χ₁ * χ₂).1.hecke _ (Arith.Idele.classMap x) :
            Transcendence.qbar) =
            (heckeToClassChar χ₁.1.hecke _ (Arith.Idele.classMap x) :
              Transcendence.qbar) *
            (heckeToClassChar χ₂.1.hecke _ (Arith.Idele.classMap x) :
              Transcendence.qbar)
          rw [heckeToClassChar_classMap, heckeToClassChar_classMap, heckeToClassChar_classMap]
          change (χ₁.1 * χ₂.1).hecke x = χ₁.1.hecke x * χ₂.1.hecke x
          rw [Arith.CFT.GalChar.hecke_mul, Arith.CFT.Hecke.mul_apply] }

/-- The Hilbert class field kernel in `GK K`, defined as the intersection of the kernels of all
everywhere-unramified (at finite and archimedean places) Galois characters of `K`. -/
noncomputable def hilbertKer (K : IntermediateField ℚ ℂ) [NumberField K] :
    Subgroup (Transcendence.GK K) :=
  ⨅ χ : unramGalChars K, χ.1.ker

instance hilbertKer_normal (K : IntermediateField ℚ ℂ) [NumberField K] :
    (hilbertKer K).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

/-- For every number field `K : IntermediateField ℚ ℂ`, `unramGalChars K` is finite. -/
theorem finite_unramGalChars {K : IntermediateField ℚ ℂ} [NumberField K] :
    Finite (unramGalChars K) := by
  have hcard_pos :
      0 < Nat.card (ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ) := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_pos
  have _ : Finite (ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ) :=
    (Nat.card_pos_iff.mp hcard_pos).2
  exact Finite.of_equiv _ (unramGalCharEquivClassChar (K := K)).symm.toEquiv

/-- For every number field `K : IntermediateField ℚ ℂ`, `hilbertKer K` is an open subgroup of
`GK K`. -/
theorem isOpen_hilbertKer {K : IntermediateField ℚ ℂ} [NumberField K] :
    IsOpen (hilbertKer K : Set (Transcendence.GK K)) := by
  have _ : Finite (unramGalChars K) := finite_unramGalChars
  have hset : (hilbertKer K : Set (Transcendence.GK K)) = ⋂ χ : unramGalChars K, (χ.1.ker : Set _) := by
    ext g
    simp [hilbertKer]
  rw [hset]
  exact isOpen_iInter_of_finite fun χ => χ.1.isOpen_ker

/-- `GK K ⧸ hilbertKer K` is commutative. -/
instance hilbertQuot_isMulCommutative (K : IntermediateField ℚ ℂ) [NumberField K] :
    IsMulCommutative (Transcendence.GK K ⧸ hilbertKer K) :=
  IsMulCommutative.of_comm fun a b => by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective (hilbertKer K) a
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective (hilbertKer K) b
    rw [← map_mul, ← map_mul]
    apply QuotientGroup.eq.mpr
    unfold hilbertKer
    rw [Subgroup.mem_iInf]
    intro χ
    have hunit : χ.1.toUnits ((g₁ * g₂)⁻¹ * (g₂ * g₁)) = 1 := by
      simp only [map_mul, map_inv]
      rw [mul_comm (χ.1.toUnits g₂) (χ.1.toUnits g₁), inv_mul_cancel]
    exact (Arith.CFT.Char.mem_ker χ.1).mpr (congrArg Units.val hunit)

/-- A Galois character `χ : GalChar K` vanishes on `hilbertKer K` if and only if `χ` is unramified
at every finite and archimedean place of `K`. -/
theorem hilbertKer_le_ker_iff {K : IntermediateField ℚ ℂ} [NumberField K]
    (χ : Arith.CFT.GalChar K) :
    hilbertKer K ≤ χ.ker ↔ χ ∈ unramGalChars K := by
  constructor
  · intro hle
    refine ⟨fun v g hg => ?_, fun g hg => ?_⟩
    · apply hle
      unfold hilbertKer
      rw [Subgroup.mem_iInf]
      intro χ₀
      exact χ₀.2.1 v hg
    · exact (Arith.CFT.Char.mem_ker χ).mp <| hle <| by
        unfold hilbertKer
        rw [Subgroup.mem_iInf]
        intro χ₀
        exact (Arith.CFT.Char.mem_ker χ₀.1).mpr (χ₀.2.2 g hg)
  · intro hχ
    exact iInf_le (fun χ₀ : unramGalChars K => χ₀.1.ker) ⟨χ, hχ⟩

/-- Existence of an unconditional group isomorphism between the maximal everywhere-unramified
abelian Galois quotient `GK K ⧸ hilbertKer K` of any number field `K : IntermediateField ℚ ℂ` and
`ClassGroup (𝓞 K)`, deduced via global CFT character duality. -/
theorem nonempty_hilbertQuot_mulEquiv_classGroup {K : IntermediateField ℚ ℂ} [NumberField K] :
    Nonempty ((Transcendence.GK K ⧸ hilbertKer K) ≃* ClassGroup (NumberField.RingOfIntegers K)) := by
  have hopen : IsOpen (hilbertKer K : Set (Transcendence.GK K)) := isOpen_hilbertKer
  have _ : DiscreteTopology (Transcendence.GK K ⧸ hilbertKer K) :=
    QuotientGroup.discreteTopology_iff.mpr hopen
  have _ : Finite (Transcendence.GK K ⧸ hilbertKer K) := finite_of_compact_of_discrete
  let annEquivUnram : Arith.CFT.Char.ann (hilbertKer K) ≃* unramGalChars K :=
    { toFun := fun χ => ⟨χ.1, (hilbertKer_le_ker_iff χ.1).mp χ.2⟩
      invFun := fun χ => ⟨χ.1, (hilbertKer_le_ker_iff χ.1).mpr χ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let dualEquiv :
      ((Transcendence.GK K ⧸ hilbertKer K) →* (↥Transcendence.qbar)ˣ) ≃*
        (ClassGroup (NumberField.RingOfIntegers K) →* (↥Transcendence.qbar)ˣ) :=
    (Arith.CFT.Char.dualEquiv hopen).trans
      (annEquivUnram.trans (unramGalCharEquivClassChar (K := K)))
  obtain ⟨eQ⟩ :=
    CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (Transcendence.GK K ⧸ hilbertKer K) Transcendence.qbar
  obtain ⟨eC⟩ :=
    CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (ClassGroup (NumberField.RingOfIntegers K)) Transcendence.qbar
  exact ⟨eQ.symm.trans (dualEquiv.trans eC)⟩

/-! ### Section 4: Everywhere-unramified Galois `H`-extensions and surjection moment equivalence -/

/-- Predicate that `L : IntermediateField ℚ ℂ` is an everywhere-unramified (at all finite and
archimedean places) finite Galois extension of `K` inside `ℂ` whose Galois group `Gal(L/K)` is
isomorphic to `H`. Because `K` and `L` are subfields of `ℂ`, two extensions are identified
precisely when they are equal as subfields of `ℂ` (i.e., unmarked extensions without a chosen
isomorphism `Gal(L/K) ≃* H`). -/
def IsUnramifiedGaloisExtIso (K : IntermediateField ℚ ℂ) [NumberField K]
    (H : Type*) [Group H] (L : IntermediateField ℚ ℂ) : Prop :=
  ∃ (_ : NumberField L) (hKL : K ≤ L) (_ : (GKrel K L).Normal),
    (∀ (v : Arith.FinPlace K) (w : Arith.FinPlace L),
      w.comap (inc hKL) = v → w.relE (inc hKL) = 1) ∧
    (∀ (g : Transcendence.GQ) (hg : Arith.archConj g ∈ Transcendence.GK K),
      ⟨Arith.archConj g, hg⟩ ∈ GKrel K L) ∧
    (letI := incAlg hKL; Nonempty (Gal(L/K) ≃* H))

/-- Number of unmarked everywhere-unramified Galois extensions `L : IntermediateField ℚ ℂ` of `K`
with `Gal(L/K) ≃* H`. -/
noncomputable def unramifiedExtCount (K : IntermediateField ℚ ℂ) [NumberField K]
    (H : Type*) [Group H] : ℕ :=
  Nat.card {L : IntermediateField ℚ ℂ // IsUnramifiedGaloisExtIso K H L}

/-- Number of unmarked everywhere-unramified Galois extensions `L : IntermediateField ℚ ℂ` of
`imagQuadIntermediateField hd` (`d < 0`) with `Gal(L / ℚ(√d)) ≃* H` (and `0` for `d ≥ 0`). -/
noncomputable def imagQuadUnramifiedExtCount (H : Type) [CommGroup H] (d : ℤ) : ℕ :=
  if hd : d < 0 then
    unramifiedExtCount (imagQuadIntermediateField hd) H
  else 0

/-- Exact bijection between unmarked everywhere-unramified abelian `H`-extensions of any number field
`K` inside `ℂ` and subgroups `M ≤ GK K ⧸ hilbertKer K` with quotient isomorphic to `H`. -/
private noncomputable def unramifiedExtEquivHilbertSubgroups {K : IntermediateField ℚ ℂ} [NumberField K]
    (H : Type*) [CommGroup H] :
    {L : IntermediateField ℚ ℂ // IsUnramifiedGaloisExtIso K H L} ≃
      {M : Subgroup (Transcendence.GK K ⧸ hilbertKer K) //
        Nonempty (((Transcendence.GK K ⧸ hilbertKer K) ⧸ M) ≃* H)} := by
  let π : Transcendence.GK K →* Transcendence.GK K ⧸ hilbertKer K := QuotientGroup.mk' (hilbertKer K)
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective (hilbertKer K)
  have hπ_ker : π.ker = hilbertKer K := QuotientGroup.ker_mk' (hilbertKer K)
  have hopen_hilb : IsOpen (hilbertKer K : Set (Transcendence.GK K)) := isOpen_hilbertKer
  have hhilb_le : ∀ L : {L : IntermediateField ℚ ℂ // IsUnramifiedGaloisExtIso K H L},
      hilbertKer K ≤ GKrel K L.1 := by
    intro ⟨L, hNF, hKL, hNorm, hunram, harch, ⟨eGal⟩⟩
    let _ : NumberField L := hNF
    let _ : (GKrel K L).Normal := hNorm
    let eQuot : (Transcendence.GK K ⧸ GKrel K L) ≃* H :=
      (galRelEquiv hKL).toMulEquiv.trans eGal
    have _ : IsMulCommutative (Transcendence.GK K ⧸ GKrel K L) :=
      IsMulCommutative.of_comm fun q₁ q₂ =>
        eQuot.injective (by rw [map_mul, map_mul, mul_comm])
    have hU_open : IsOpen (GKrel K L : Set (Transcendence.GK K)) := isOpen_GKrel
    have _ : DiscreteTopology (Transcendence.GK K ⧸ GKrel K L) :=
      QuotientGroup.discreteTopology_iff.mpr hU_open
    have _ : Finite (Transcendence.GK K ⧸ GKrel K L) := finite_of_compact_of_discrete
    have _ : (GKrel K L).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hinert : ∀ v : Arith.FinPlace K, Arith.inertiaGroup v ≤ GKrel K L := by
      intro v
      have _ : Fact (v.resPrime : ℕ).Prime := ⟨v.resPrime.2⟩
      let w : Arith.FinPlace L := Arith.Local.finPlace L (Arith.pointAt v)
      have hw : w.comap (inc hKL) = v :=
        (Arith.Local.comap_finPlace (Arith.pointAt v) hKL).trans (Arith.finPlace_pointAt v)
      exact (Arith.inertiaGroup_le_GKrel_iff hKL hw).mpr (hunram v w hw)
    intro g hg
    by_contra hgU
    obtain ⟨χ, hU_ker, hχg⟩ := Arith.CFT.Char.separates hU_open hgU
    have hχ_unram : χ ∈ unramGalChars K :=
      ⟨fun v => (hinert v).trans hU_ker,
       fun g₀ hg₀ => (Arith.CFT.Char.mem_ker χ).mp (hU_ker (harch g₀ hg₀))⟩
    have hχ_one : χ g = 1 := ((hilbertKer_le_ker_iff χ).mpr hχ_unram) hg
    exact hχg hχ_one
  have hhilb_comap : ∀ M : Subgroup (Transcendence.GK K ⧸ hilbertKer K),
      hilbertKer K ≤ M.comap π := fun M g hg => by
    change (g : Transcendence.GK K ⧸ hilbertKer K) ∈ M
    rw [(QuotientGroup.eq_one_iff g).mpr hg]
    exact M.one_mem
  have hquotEquiv : ∀ (M : Subgroup (Transcendence.GK K ⧸ hilbertKer K)),
      haveI : (M.comap π).Normal :=
        ⟨fun n hn g => by
          change π (g * n * g⁻¹) ∈ M
          rw [map_mul, map_mul, map_inv, mul_comm (π g) (π n), mul_assoc, mul_inv_cancel, mul_one]
          exact hn⟩
      (Transcendence.GK K ⧸ M.comap π) ≃* ((Transcendence.GK K ⧸ hilbertKer K) ⧸ M) := by
    intro M
    haveI : (M.comap π).Normal :=
      ⟨fun n hn g => by
        change π (g * n * g⁻¹) ∈ M
        rw [map_mul, map_mul, map_inv, mul_comm (π g) (π n), mul_assoc, mul_inv_cancel, mul_one]
        exact hn⟩
    let f : Transcendence.GK K →* (Transcendence.GK K ⧸ hilbertKer K) ⧸ M :=
      (QuotientGroup.mk' M).comp π
    have hf_surj : Function.Surjective f := (QuotientGroup.mk'_surjective M).comp hπ_surj
    have hf_ker : f.ker = M.comap π := by
      ext g
      change QuotientGroup.mk' M (π g) = 1 ↔ π g ∈ M
      exact QuotientGroup.eq_one_iff (π g)
    exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  refine
    { toFun := fun L =>
        let hNF : NumberField L.1 := L.2.choose
        let hKL : K ≤ L.1 := L.2.choose_spec.choose
        let hNorm : (GKrel K L.1).Normal := L.2.choose_spec.choose_spec.choose
        let eGal := L.2.choose_spec.choose_spec.choose_spec.2.2.some
        letI : NumberField L.1 := hNF
        letI : (GKrel K L.1).Normal := hNorm
        let M : Subgroup (Transcendence.GK K ⧸ hilbertKer K) := (GKrel K L.1).map π
        haveI : (M.comap π).Normal :=
          ⟨fun n hn g => by
            change π (g * n * g⁻¹) ∈ M
            rw [map_mul, map_mul, map_inv, mul_comm (π g) (π n), mul_assoc, mul_inv_cancel, mul_one]
            exact hn⟩
        have hcomap : M.comap π = GKrel K L.1 :=
          Subgroup.comap_map_eq_self (by rw [hπ_ker]; exact hhilb_le L)
        ⟨M, ⟨(hquotEquiv M).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq hcomap).trans
            ((galRelEquiv hKL).toMulEquiv.trans eGal))⟩⟩
      invFun := fun M =>
        let eM := M.2.some
        let U : Subgroup (Transcendence.GK K) := M.1.comap π
        have hhilb_U : hilbertKer K ≤ U := hhilb_comap M.1
        have hU_open : IsOpen (U : Set (Transcendence.GK K)) :=
          Subgroup.isOpen_mono hhilb_U hopen_hilb
        haveI hU_norm : U.Normal :=
          ⟨fun n hn g => by
            change π (g * n * g⁻¹) ∈ M.1
            rw [map_mul, map_mul, map_inv, mul_comm (π g) (π n), mul_assoc, mul_inv_cancel, mul_one]
            exact hn⟩
        let hex := exists_GKrel_eq U hU_open
        let L₀ : IntermediateField ℚ ℂ := hex.choose
        have hNF : NumberField L₀ := hex.choose_spec.1
        have hKL : K ≤ L₀ := hex.choose_spec.2.1
        have hGK : GKrel K L₀ = U := hex.choose_spec.2.2
        have hNormL : (GKrel K L₀).Normal := by rw [hGK]; exact hU_norm
        ⟨L₀, hNF, hKL, hNormL,
          ⟨fun v w hw => by
            let _ : NumberField L₀ := hNF
            refine (Arith.inertiaGroup_le_GKrel_iff hKL hw).mp ?_
            rw [hGK]
            refine le_trans ?_ hhilb_U
            intro g hg
            unfold hilbertKer
            rw [Subgroup.mem_iInf]
            intro χ₀
            exact χ₀.2.1 v hg,
           fun g₀ hg₀ => by
            rw [hGK]
            exact hhilb_U (by
              unfold hilbertKer
              rw [Subgroup.mem_iInf]
              intro χ₀
              exact (Arith.CFT.Char.mem_ker χ₀.1).mpr (χ₀.2.2 g₀ hg₀)),
           by
            let _ : NumberField L₀ := hNF
            let _ : (GKrel K L₀).Normal := hNormL
            exact ⟨(galRelEquiv hKL).symm.toMulEquiv.trans
              ((QuotientGroup.quotientMulEquivOfEq hGK).trans ((hquotEquiv M.1).trans eM))⟩⟩⟩
      left_inv := fun L => by
        apply Subtype.ext
        dsimp only
        let _ : NumberField L.1 := L.2.choose
        have hKL₀ : K ≤ L.1 := L.2.choose_spec.choose
        let U : Subgroup (Transcendence.GK K) := ((GKrel K L.1).map π).comap π
        have hU_eq : U = GKrel K L.1 :=
          Subgroup.comap_map_eq_self (by rw [hπ_ker]; exact hhilb_le L)
        have hU_open : IsOpen (U : Set (Transcendence.GK K)) :=
          Subgroup.isOpen_mono (hhilb_comap ((GKrel K L.1).map π)) hopen_hilb
        let hex := exists_GKrel_eq U hU_open
        let L₁ : IntermediateField ℚ ℂ := hex.choose
        let _ : NumberField L₁ := hex.choose_spec.1
        have hKL₁ : K ≤ L₁ := hex.choose_spec.2.1
        have hGK₁ : GKrel K L₁ = GKrel K L.1 := hex.choose_spec.2.2.trans hU_eq
        exact le_antisymm
          ((GKrel_le_iff hKL₀).mp hGK₁.symm.le)
          ((GKrel_le_iff hKL₁).mp hGK₁.le)
      right_inv := fun M => by
        apply Subtype.ext
        dsimp only
        have hU_open : IsOpen ((M.1.comap π : Subgroup (Transcendence.GK K)) : Set (Transcendence.GK K)) :=
          Subgroup.isOpen_mono (hhilb_comap M.1) hopen_hilb
        let hex := exists_GKrel_eq (M.1.comap π) hU_open
        rw [hex.choose_spec.2.2]
        exact Subgroup.map_comap_eq_self_of_surjective hπ_surj M.1 }

/-- For every number field `K : IntermediateField ℚ ℂ` and every finite commutative group `H`,
`surjCount (ClassGroup (𝓞 K)) H = |Aut(H)| * unramifiedExtCount K H`. -/
theorem surjCount_classGroup_eq_aut_mul_unramifiedExtCount
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (H : Type*) [CommGroup H] [Fintype H] :
    surjCount (ClassGroup (NumberField.RingOfIntegers K)) H =
      Fintype.card (H ≃* H) * unramifiedExtCount K H := by
  obtain ⟨eHilb⟩ := nonempty_hilbertQuot_mulEquiv_classGroup (K := K)
  have _ : Finite (Transcendence.GK K ⧸ hilbertKer K) :=
    Finite.of_equiv _ eHilb.symm.toEquiv
  rw [← surjCount_congr eHilb (MulEquiv.refl H),
    surjCount_eq_aut_card_mul_card_quotientIso (Transcendence.GK K ⧸ hilbertKer K) H]
  congr 1
  exact Nat.card_congr (unramifiedExtEquivHilbertSubgroups H).symm

/-- Exact global CFT identity for imaginary quadratic fields: for every finite commutative group `H`
and every integer `d`, the number of surjections `Cl(𝓞_{ℚ(√d)}) →* H` equals `|Aut(H)|` times the
number of unmarked everywhere-unramified Galois `H`-extensions of `ℚ(√d)` inside `ℂ`. -/
theorem imagQuadClassSurjCount_eq_aut_mul_unramifiedExtCount
    (H : Type) [CommGroup H] [Fintype H] (d : ℤ) :
    imagQuadClassSurjCount H d =
      Fintype.card (H ≃* H) * imagQuadUnramifiedExtCount H d := by
  by_cases hd : d < 0
  · unfold imagQuadClassSurjCount imagQuadUnramifiedExtCount
    rw [dite_eq_left hd, dite_eq_left hd]
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    rw [surjCount_congr (imagQuadClassGroupEquiv hd) (MulEquiv.refl H)]
    exact surjCount_classGroup_eq_aut_mul_unramifiedExtCount H
  · unfold imagQuadClassSurjCount imagQuadUnramifiedExtCount
    rw [dite_eq_right hd, dite_eq_right hd, mul_zero]

/-- Sample-average CFT equivalence: for every finite commutative group `H`, the surjection moment
`imagQuadSurjMoment H X` converges to `1` if and only if the average number of unmarked
everywhere-unramified `H`-extensions per imaginary quadratic field converges to `1 / |Aut(H)|`. -/
theorem tendsto_imagQuadSurjMoment_iff_unramifiedExt_mean
    (H : Type) [CommGroup H] [Fintype H] :
    Tendsto (imagQuadSurjMoment H) atTop (𝓝 (1 : ℝ)) ↔
      Tendsto
        (fun X : ℕ =>
          (∑ d ∈ imagQuadRadicands X, (imagQuadUnramifiedExtCount H d : ℝ)) /
            ((imagQuadRadicands X).card : ℝ))
        atTop (𝓝 (1 / (Fintype.card (H ≃* H) : ℝ))) := by
  have haut_pos : (0 : ℝ) < (Fintype.card (H ≃* H) : ℝ) := by
    have _ : Inhabited (H ≃* H) := ⟨MulEquiv.refl H⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hfun :
      imagQuadSurjMoment H =
        fun X : ℕ =>
          (Fintype.card (H ≃* H) : ℝ) *
            ((∑ d ∈ imagQuadRadicands X, (imagQuadUnramifiedExtCount H d : ℝ)) /
              ((imagQuadRadicands X).card : ℝ)) := by
    funext X
    unfold imagQuadSurjMoment
    simp_rw [imagQuadClassSurjCount_eq_aut_mul_unramifiedExtCount H, Nat.cast_mul,
      ← Finset.mul_sum, mul_div_assoc]
  rw [hfun]
  constructor
  · intro h
    have hdiv := h.const_mul ((Fintype.card (H ≃* H) : ℝ)⁻¹)
    have hlim : (Fintype.card (H ≃* H) : ℝ)⁻¹ * 1 = 1 / (Fintype.card (H ≃* H) : ℝ) := by ring
    rw [hlim] at hdiv
    refine hdiv.congr fun X => ?_
    rw [← mul_assoc, inv_mul_cancel₀ haut_pos.ne', one_mul]
  · intro h
    have hmul := h.const_mul (Fintype.card (H ≃* H) : ℝ)
    rwa [mul_one_div_cancel haut_pos.ne'] at hmul

/-- Discriminant-cutoff CFT equivalence: for every finite commutative group `H`,
`imagQuadSurjMoment H X → 1` holds if and only if the total count of unmarked
everywhere-unramified `H`-extensions over `|disc(ℚ(√d))| ≤ X` divided by `X` converges to
`3 / (π ^ 2 * |Aut(H)|)`. -/
theorem tendsto_imagQuadSurjMoment_iff_unramifiedExt_total
    (H : Type) [CommGroup H] [Fintype H] :
    Tendsto (imagQuadSurjMoment H) atTop (𝓝 (1 : ℝ)) ↔
      Tendsto
        (fun X : ℕ =>
          (∑ d ∈ imagQuadRadicands X, (imagQuadUnramifiedExtCount H d : ℝ)) / (X : ℝ))
        atTop (𝓝 (3 / (Real.pi ^ 2 * (Fintype.card (H ≃* H) : ℝ)))) := by
  rw [tendsto_imagQuadSurjMoment_iff_total_asymptotic H]
  have haut_pos : (0 : ℝ) < (Fintype.card (H ≃* H) : ℝ) := by
    have _ : Inhabited (H ≃* H) := ⟨MulEquiv.refl H⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hfun : ∀ X : ℕ,
      (∑ d ∈ imagQuadRadicands X, (imagQuadClassSurjCount H d : ℝ)) / (X : ℝ) =
        (Fintype.card (H ≃* H) : ℝ) *
          ((∑ d ∈ imagQuadRadicands X, (imagQuadUnramifiedExtCount H d : ℝ)) / (X : ℝ)) := by
    intro X
    simp_rw [imagQuadClassSurjCount_eq_aut_mul_unramifiedExtCount H, Nat.cast_mul,
      ← Finset.mul_sum, mul_div_assoc]
  simp_rw [hfun]
  constructor
  · intro h
    have hdiv := h.const_mul ((Fintype.card (H ≃* H) : ℝ)⁻¹)
    have hlim :
        (Fintype.card (H ≃* H) : ℝ)⁻¹ * (3 / Real.pi ^ 2) =
          3 / (Real.pi ^ 2 * (Fintype.card (H ≃* H) : ℝ)) := by
      field_simp [haut_pos.ne']
    rw [hlim] at hdiv
    refine hdiv.congr fun X => ?_
    rw [← mul_assoc, inv_mul_cancel₀ haut_pos.ne', one_mul]
  · intro h
    have hmul := h.const_mul (Fintype.card (H ≃* H) : ℝ)
    have hlim :
        (Fintype.card (H ≃* H) : ℝ) * (3 / (Real.pi ^ 2 * (Fintype.card (H ≃* H) : ℝ))) =
          3 / Real.pi ^ 2 := by
      field_simp [haut_pos.ne']
    rwa [hlim] at hmul

end TruthMines.Core.NumberTheory.ClassGroups
