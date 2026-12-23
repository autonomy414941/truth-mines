module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.Specification
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.CyclicBasis
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.PolynomialNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.ClassMatch
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteMatrixConjDescent
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.ResidueReduction
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The principal-congruence Shintani norm

The principal-congruence case of Scholze's Proposition 2.1 at every
unramified finite place of a Galois number-field extension. The norm-root
construction works on the finite quotients, in the role of Lemma 2.2.
The normalized orbit weights and the depth reduction square are exact.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IsLocalRing Matrix Module MulAction NumberField Polynomial
open scoped BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

section FiniteCoefficients

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite R] [Finite S]
variable [Fintype ι] [Nonempty ι]

private theorem normClassesFromCyclicCoefficients (n d : ℕ)
    (σ : S ≃ₐ[R] S) (hσ : σ ^ d = 1) (b : Basis ι R S)
    (hN : ∀ (p : S[X]), p.Monic → ∀ (hσp : p.map σ.toRingHom = p) (u : (AdjoinRoot p)ˣ),
      monicUnitAut σ.toRingEquiv p hσp u = u →
        ∃ c : (AdjoinRoot p)ˣ, twistedNorm (monicUnitAut σ.toRingEquiv p hσp) d c = u)
    (hi : Function.Injective (algebraMap R S))
    (hfix : ∀ x : S, σ x = x → ∃ r : R, algebraMap R S r = x) :
    let F := glCoefficients n σ
    let i := GeneralLinearGroup.map (n := Fin n) (algebraMap R S)
    ∃ e : Quotient (twistedSetoid F d) ≃ ConjClasses (GeneralLinearGroup (Fin n) R),
      (∀ (X : fixedGroup (F ^ d)) (Y : GeneralLinearGroup (Fin n) R),
        e (Quotient.mk _ X) = ConjClasses.mk Y ↔ IsConj (twistedNorm F d X) (i Y)) ∧
      ∀ X : fixedGroup (F ^ d), ∃ Y : GeneralLinearGroup (Fin n) R,
        e (Quotient.mk _ X) = ConjClasses.mk Y ∧
        Nonempty (twistedCentralizer F d X ≃* Subgroup.centralizer ({Y} : Set _)) ∧
        (Nat.card {Z // (twistedSetoid F d).r X Z} : ℚ) /
          Nat.card (GeneralLinearGroup (Fin n) S) =
        (Nat.card (ConjClasses.mk Y).carrier : ℚ) /
          Nat.card (GeneralLinearGroup (Fin n) R) := by
  let F := glCoefficients n σ
  let i := GeneralLinearGroup.map (n := Fin n) (algebraMap R S)
  have hF : F ^ d = 1 := by
    change (glCoefficients n σ) ^ d = _
    rw [← map_pow, hσ, map_one]
  let : Finite (GeneralLinearGroup (Fin n) R) := Finite.of_injective Units.val Units.val_injective
  let : Finite (GeneralLinearGroup (Fin n) S) := Finite.of_injective Units.val Units.val_injective
  have hfix' (a : S) : σ a = a ↔ ∃ b : R, algebraMap R S b = a := by
    exact ⟨hfix a, by rintro ⟨r,rfl⟩; exact σ.commutes r⟩
  let e := matrixFixedGroupEquivOfScalar (algebraMap R S) hi F σ.toRingEquiv
    (glCoefficients_entry n σ) hfix'
  have hfixGL (x : GeneralLinearGroup (Fin n) S) : F x = x ↔ ∃ y, i y = x := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := e.surjective ⟨x,h⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (e y).property
  have hReflect (A B : GeneralLinearGroup (Fin n) R) : IsConj (i A) (i B) → IsConj A B :=
    isConj_generalLinear_of_isConj_map_of_basis b A B
  exact intrinsicCyclicNormClasses F d hF i (glMap_injective _ hi n) hfixGL hReflect
    (central_matrix_norm_of_monicNorm σ d hN)

end FiniteCoefficients

section LocalNorm

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

set_option maxHeartbeats 600000 in
/-- Shared arithmetic input for norms in the full matrix algebra and in
arbitrary finite orders: the genuine equivariant normal basis, fixed
coefficient descent, and the surjective unit norm in each fixed monic algebra. -/
theorem actualCongruenceArithmeticNormInputs
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (m : ℕ) (hm : 0 < m) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let V := integers v.place.Completion
    let W := integers w.place.Completion
    let I := maximalIdeal V ^ m
    let R := V ⧸ I
    let S := W ⧸ I.map (algebraMap V W)
    let D := stabilizer Gal(L/K) (Place.fin w)
    let g₀ : D := ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let d := w.relF (algebraMap K L)
    let act : D →* (S ≃ₐ[R] S) := (quotientFrobHom I).comp (actualIntegerFrobHom hw)
    let σ := act g₀
    ∃ b : Basis D R S, (∀ a c, act a (b c) = b (a * c)) ∧ σ ^ d = 1 ∧
      Function.Injective (algebraMap R S) ∧
      (∀ x : S, σ x = x → ∃ r : R, algebraMap R S r = x) ∧
      ∀ (p : S[X]), p.Monic → ∀ (hσp : p.map σ.toRingHom = p) (u : (AdjoinRoot p)ˣ),
        monicUnitAut σ.toRingEquiv p hσp u = u →
          ∃ c : (AdjoinRoot p)ˣ, twistedNorm (monicUnitAut σ.toRingEquiv p hσp) d c = u := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional v.place.Completion w.place.Completion := Place.mapAlgebra_finite _ hw
  let V := integers v.place.Completion
  let W := integers w.place.Completion
  let I := maximalIdeal V ^ m
  let J := I.map (algebraMap V W)
  let R := V ⧸ I
  let S := W ⧸ J
  let k := res v.place.Completion
  let l := res w.place.Completion
  let D := stabilizer Gal(L/K) (Place.fin w)
  let g₀ : D := ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let act : D →* (S ≃ₐ[R] S) := (quotientFrobHom I).comp (actualIntegerFrobHom hw)
  let σ := act g₀
  have hJ : J = maximalIdeal W ^ m :=
    map_maximalIdeal_pow_of_full_residue_degree (actual_unramified_full_residue_degree hw he) m
  have hgd : g₀ ^ d = 1 := arithmeticFrob_pow_relF hw he hg
  have hσ : σ ^ d = 1 := by change (act g₀)^d = _; rw [← map_pow, hgd, map_one]
  let : Fintype D := Fintype.ofFinite _
  let : Fintype k := Fintype.ofFinite _
  let : Module.Finite k l := Module.Finite.of_finite
  let : Algebra.IsAlgebraic k l := Algebra.IsAlgebraic.of_finite k l
  let : Finite S := by
    change Finite (W ⧸ J)
    rw [hJ]
    exact actual_finite_congruence_ring w m
  have hBasis : ∃ b : Basis D R S, ∀ a c, act a (b c) = b (a * c) :=
    exists_actual_congruence_normal_basis (K := K) (L := L) (v := v) (w := w) hw he m
  let b := hBasis.choose
  have hb := hBasis.choose_spec
  have hEnum := bijective_arithmeticFrob_powers (K := K) (L := L) (v := v) (w := w) hw he hg
  have hCyc := cyclic_normalBasis_trace_fixed (R := R) (S := S) (G := D) act b hb g₀ d hEnum
  let t := hCyc.2.1.choose
  have ht := hCyc.2.1.choose_spec
  have hle : J ≤ maximalIdeal W := by rw [hJ]; exact Ideal.pow_le_self hm.ne'
  let q : S →+* l := Ideal.Quotient.factor hle
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨z,rfl⟩ := residue_surjective x
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  have hqker (x : S) (hx : q x = 0) : IsNilpotent x := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨m, ?_⟩
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hJ]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) m
  have hqF (z : S) : q (σ z) = FiniteField.frobeniusAlgEquivOfAlgebraic k l (q z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx := actualIntegerFrob_residue hw hg x
    rw [Nat.card_eq_fintype_card] at hx
    exact hx
  have hd : Module.finrank k l = d := actual_residue_finrank hw
  have hσR : σ.toRingEquiv ^ d = 1 := by
    apply RingEquiv.ext
    intro z
    have h := DFunLike.congr_fun hσ z
    rw [RingAut.coe_pow]
    rw [AlgEquiv.coe_pow] at h
    exact h
  have hn : σ.toRingEquiv ^ Module.finrank k l = 1 := by rw [hd]; exact hσR
  have htn : ∑ j ∈ Finset.range (Module.finrank k l), (σ.toRingEquiv ^ j) t = 1 := by
    rw [hd]
    exact ht
  refine ⟨b, hb, hσ, hCyc.1, hCyc.2.2, ?_⟩
  intro p hp hs u hu
  change ∃ c : (AdjoinRoot p)ˣ, twistedNorm (monicUnitAut σ.toRingEquiv p hs) d c = u
  rw [← hd]
  exact monicNilpotentNorm_surjective (S := S) (k := k) (L := l) q hq hqker
    σ.toRingEquiv hn hqF t htn p hp hs u hu

set_option maxHeartbeats 600000 in
/-- Full principal-congruence-level norm correspondence, with intrinsic
identification of classes, stabilizer isomorphism and exact weights. -/
theorem principalCongruenceNormStatement_proof
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) :
    principalCongruenceNormStatement hw hg n m := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional v.place.Completion w.place.Completion := Place.mapAlgebra_finite _ hw
  let V := integers v.place.Completion
  let W := integers w.place.Completion
  let I := maximalIdeal V ^ m
  let J := I.map (algebraMap V W)
  let R := V ⧸ I
  let S := W ⧸ J
  let D := stabilizer Gal(L/K) (Place.fin w)
  let g₀ : D := ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let d := w.relF (algebraMap K L)
  let act : D →* (S ≃ₐ[R] S) := (quotientFrobHom I).comp (actualIntegerFrobHom hw)
  let σ := act g₀
  let F : MulAut (GeneralLinearGroup (Fin n) S) := glCoefficients n σ
  change 0 < m → w.relE (algebraMap K L) = 1 → _
  intro hm he
  have hJ : J = maximalIdeal W ^ m :=
    map_maximalIdeal_pow_of_full_residue_degree (actual_unramified_full_residue_degree hw he) m
  obtain ⟨b, _, hσ, hi, hfix, hN⟩ := actualCongruenceArithmeticNormInputs hw he hg m hm
  have hF : F ^ d = 1 := by change (glCoefficients n σ)^d = _; rw [← map_pow, hσ, map_one]
  let : Fintype D := Fintype.ofFinite _
  let : Finite R := actual_finite_congruence_ring v m
  let : Finite S := by
    change Finite (W ⧸ J)
    rw [hJ]
    exact actual_finite_congruence_ring w m
  exact ⟨hJ, hF, normClassesFromCyclicCoefficients n d σ hσ b hN hi hfix⟩

end LocalNorm

section Reduction

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

abbrev CongruenceRing (v : FinPlace K) (m : ℕ) :=
  integers v.place.Completion ⧸ maximalIdeal (integers v.place.Completion) ^ m

abbrev RelativeCongruenceRing
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) (m : ℕ) :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  integers w.place.Completion ⧸
    (maximalIdeal (integers v.place.Completion) ^ m).map
      (algebraMap (integers v.place.Completion) (integers w.place.Completion))

/-- The genuine arithmetic automorphism of the relative congruence GL. -/
def principalCongruenceFrob
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) :
    MulAut (GeneralLinearGroup (Fin n) (RelativeCongruenceRing hw m)) :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  glCoefficients n (quotientFrob (maximalIdeal (integers v.place.Completion) ^ m)
    (actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩))

/-- Canonical quotient by a shallower maximal-ideal power. -/
def congruenceReduce (v : FinPlace K) {r s : ℕ} (h : r ≤ s) :
    CongruenceRing v s →+* CongruenceRing v r :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

/-- The same native integral subgroup used for depth-one reduction,
now reduced modulo a positive power of the maximal ideal. -/
def reduceIntegralGroupAtDepth (n : ℕ) (v : FinPlace K) (m : ℕ) :
    finitePlaceIntegralSubgroup n v →* GeneralLinearGroup (Fin n) (CongruenceRing v m) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal (integers v.place.Completion) ^ m))).comp
    (Minuscule.finitePlaceIntegralEquiv n v).symm.toMonoidHom

/-- The genuine positive-depth reduction is onto the finite general linear group. -/
theorem reduceIntegralGroupAtDepth_surjective (n : ℕ) (v : FinPlace K) (m : ℕ) (hm : 0 < m) :
    Function.Surjective (reduceIntegralGroupAtDepth n v m) := by
  let O := integers v.place.Completion
  let I := maximalIdeal O ^ m
  let : Nontrivial (O ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top
      (Ideal.pow_le_self hm.ne'))
  let : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact (glMap_surjective_of_local (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective n).comp
    (Minuscule.finitePlaceIntegralEquiv n v).symm.surjective

/-- Identification of the native integral group modulo its principal
congruence subgroup with the finite matrix group in the norm theorem. -/
def integralPrincipalQuotientEquiv (n : ℕ) (v : FinPlace K) (m : ℕ) (hm : 0 < m) :
    (finitePlaceIntegralSubgroup n v ⧸ (reduceIntegralGroupAtDepth n v m).ker) ≃*
      GeneralLinearGroup (Fin n) (CongruenceRing v m) :=
  QuotientGroup.quotientKerEquivOfSurjective (reduceIntegralGroupAtDepth n v m)
    (reduceIntegralGroupAtDepth_surjective n v m hm)

/-- The coefficientwise reduction on the genuine relative congruence ring. -/
def relativeCongruenceReduce
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v) {r s : ℕ} (h : r ≤ s) :
    RelativeCongruenceRing hw s →+* RelativeCongruenceRing hw r :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  Ideal.Quotient.factor (Ideal.map_mono (Ideal.pow_le_pow_right h))

/-- Reduction and arithmetic Frobenius commute entry by entry. -/
theorem principalCongruenceFrob_reduce
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n : ℕ)
    {r s : ℕ} (h : r ≤ s) (X : GeneralLinearGroup (Fin n) (RelativeCongruenceRing hw s)) :
    GeneralLinearGroup.map (relativeCongruenceReduce hw h) (principalCongruenceFrob hw hg n s X) =
      principalCongruenceFrob hw hg n r (GeneralLinearGroup.map (relativeCongruenceReduce hw h) X) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  apply Units.ext
  apply Matrix.ext
  intro i j
  let J (m : ℕ) := (maximalIdeal (integers v.place.Completion) ^ m).map
    (algebraMap (integers v.place.Completion) (integers w.place.Completion))
  have hij (z : integers w.place.Completion ⧸ J s) :
      relativeCongruenceReduce hw h (quotientFrob (maximalIdeal (integers v.place.Completion) ^ s)
        (actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩) z) =
      quotientFrob (maximalIdeal (integers v.place.Completion) ^ r)
        (actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩)
          (relativeCongruenceReduce hw h z) := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  exact hij (X i j)

variable [IsGalois K L]

/-- The intrinsic finite norm equivalence at any positive level. -/
def principalCongruenceNorm
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal)
    (n m : ℕ) (hm : 0 < m) :
    Quotient (twistedSetoid (principalCongruenceFrob hw hg n m) (w.relF (algebraMap K L))) ≃
      ConjClasses (GeneralLinearGroup (Fin n) (CongruenceRing v m)) :=
  (principalCongruenceNormStatement_proof hw hg n m hm he).2.2.choose

/-- An ordinary base conjugacy class is the norm class precisely when
its scalar extension is conjugate to the ordered Frobenius product. -/
theorem principalCongruenceNorm_eq_mk_iff
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal)
    (n m : ℕ) (hm : 0 < m)
    (X : fixedGroup ((principalCongruenceFrob hw hg n m) ^ w.relF (algebraMap K L)))
    (Y : GeneralLinearGroup (Fin n) (CongruenceRing v m)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    principalCongruenceNorm hw he hg n m hm (Quotient.mk _ X) = ConjClasses.mk Y ↔
      IsConj (twistedNorm (principalCongruenceFrob hw hg n m) (w.relF (algebraMap K L)) X)
        (GeneralLinearGroup.map (algebraMap (CongruenceRing v m) (RelativeCongruenceRing hw m)) Y) :=
  (principalCongruenceNormStatement_proof hw hg n m hm he).2.2.choose_spec.1 X Y

/-- The chosen norm equivalence has matching ordinary and twisted
stabilizers and the same normalized class mass. -/
theorem principalCongruenceNorm_matching
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) (hm : 0 < m)
    (X : fixedGroup ((principalCongruenceFrob hw hg n m) ^ w.relF (algebraMap K L))) :
    ∃ Y : GeneralLinearGroup (Fin n) (CongruenceRing v m),
      principalCongruenceNorm hw he hg n m hm (Quotient.mk _ X) = ConjClasses.mk Y ∧
      Nonempty (twistedCentralizer (principalCongruenceFrob hw hg n m) (w.relF (algebraMap K L)) X ≃*
        Subgroup.centralizer ({Y} : Set (GeneralLinearGroup (Fin n) (CongruenceRing v m)))) ∧
      (Nat.card {Z // (twistedSetoid (principalCongruenceFrob hw hg n m)
          (w.relF (algebraMap K L))).r X Z} : ℚ) /
        Nat.card (GeneralLinearGroup (Fin n) (RelativeCongruenceRing hw m)) =
      (Nat.card (ConjClasses.mk Y).carrier : ℚ) /
        Nat.card (GeneralLinearGroup (Fin n) (CongruenceRing v m)) :=
  (principalCongruenceNormStatement_proof hw hg n m hm he).2.2.choose_spec.2 X

/-- Norm classes commute with passage to every shallower positive level. -/
theorem principalCongruenceNorm_reduce
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n : ℕ)
    {r s : ℕ} (hr : 0 < r) (h : r ≤ s)
    (x : Quotient (twistedSetoid (principalCongruenceFrob hw hg n s) (w.relF (algebraMap K L)))) :
    principalCongruenceNorm hw he hg n r hr
      (twistedClassMap (principalCongruenceFrob hw hg n s) (principalCongruenceFrob hw hg n r)
        (GeneralLinearGroup.map (relativeCongruenceReduce hw h))
        (principalCongruenceFrob_reduce hw hg n h) (w.relF (algebraMap K L)) x) =
      ConjClasses.map (GeneralLinearGroup.map (congruenceReduce v h))
        (principalCongruenceNorm hw he hg n s (hr.trans_le h) x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R (m : ℕ) := CongruenceRing v m
  let S (m : ℕ) := RelativeCongruenceRing hw m
  let i₁ := GeneralLinearGroup.map (n := Fin n) (algebraMap (R s) (S s))
  let i₂ := GeneralLinearGroup.map (n := Fin n) (algebraMap (R r) (S r))
  have hs (Y : GeneralLinearGroup (Fin n) (R s)) :
      GeneralLinearGroup.map (relativeCongruenceReduce hw h) (i₁ Y) =
      i₂ (GeneralLinearGroup.map (congruenceReduce v h) Y) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hscalar (x : R s) :
        relativeCongruenceReduce hw h (algebraMap (R s) (S s) x) =
          algebraMap (R r) (S r) (congruenceReduce v h x) := by
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    exact hscalar (Y i j)
  exact normClassMap_natural _ _ _ _ (principalCongruenceFrob_reduce hw hg n h) _ i₁ i₂ hs
    (principalCongruenceNorm hw he hg n s (hr.trans_le h))
    (principalCongruenceNorm hw he hg n r hr)
    (principalCongruenceNorm_eq_mk_iff hw he hg n s (hr.trans_le h))
    (principalCongruenceNorm_eq_mk_iff hw he hg n r hr) x

end Reduction

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
