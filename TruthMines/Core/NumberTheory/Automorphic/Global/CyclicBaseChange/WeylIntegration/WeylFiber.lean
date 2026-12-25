/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TwistedOrbit

/-!
# Weyl multiplicity of a regular norm-orbit map

The fiber has exactly the cardinality of the genuine rational Weyl
group. The proof works on actual rational conjugacy and right cosets,
using the injectivity of cyclic norms on twisted conjugacy classes.
-/

@[expose] public section
noncomputable section

open Matrix Set
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

section Algebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)
local notation "N" => fun u : B => Subgroup.normalizer (rationalTorus u : Set B)

private theorem conj_commute_iff (g x y : B) :
    Commute (g*x*g⁻¹) (g*y*g⁻¹) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ Commute x y
  constructor
  · intro h
    apply (MulAut.conj g).injective
    rw [map_mul,map_mul]
    exact h.eq
  · intro h
    change _ * _ = _ * _
    rw [← map_mul,← map_mul,h.eq]

/-- The conjugate of a regular norm point by a rational torus normalizer
is again an actual point of the same norm-image torus. -/
def conjugateNormPoint (σ : Gal(E/F)) (u : B) (t : normImageTorus σ u)
    (g : N u) : normImageTorus σ u := by
  refine ⟨g.val*t.val*g.val⁻¹,(Subgroup.mem_normalizer_iff.mp g.prop t.val).mp t.prop.1,?_,?_⟩
  · simpa only [Units.val_mul,Matrix.GeneralLinearGroup.coe_inv,Matrix.charpoly_units_conj]
      using t.prop.2.1
  · refine ⟨twistedOrbitValue σ (normLift t) (φ g.val),?_⟩
    rw [cyclicNorm_twistedOrbitValue,normLift_spec,map_mul,map_mul,map_inv]

theorem conjugateNormPoint_eq_iff (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t : normImageTorus σ u) (g h : N u) :
    conjugateNormPoint σ u t g = conjugateNormPoint σ u t h ↔
      g.val⁻¹*h.val ∈ rationalTorus u := by
  rw [← rationalTorus_eq_of_mem hu t.prop.2.1 t.prop.1,
    ← conj_eq_iff_inv_mul_mem_rationalTorus]
  exact Subtype.ext_iff

theorem normalizer_of_conj_normPoint (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t t' : normImageTorus σ u) (g : B) (hg : g*t.val*g⁻¹ = t'.val) : g ∈ N u := by
  have ht := rationalTorus_eq_of_mem hu t.prop.2.1 t.prop.1
  have ht' := rationalTorus_eq_of_mem hu t'.prop.2.1 t'.prop.1
  apply Subgroup.mem_normalizer_iff.mpr
  intro z
  calc
    z ∈ rationalTorus u ↔ z ∈ rationalTorus t.val := by rw [ht]
    _ ↔ g*z*g⁻¹ ∈ rationalTorus (g*t.val*g⁻¹) := by
      rw [Subgroup.mem_centralizer_singleton_iff,Subgroup.mem_centralizer_singleton_iff]
      exact (conj_commute_iff g z t.val).symm
    _ ↔ g*z*g⁻¹ ∈ rationalTorus u := by rw [hg,ht']

/-- The rational Weyl group parametrizes exactly the norm points rationally
conjugate to a fixed regular norm point in the same torus. -/
def weylConjugateNormPointEquiv (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t : normImageTorus σ u) :
    rationalWeylGroup u ≃ {t' : normImageTorus σ u // IsConj t.val t'.val} := by
  classical
  let f : rationalWeylGroup u → {t' : normImageTorus σ u // IsConj t.val t'.val} := fun q =>
    let g : N u := Quotient.out q
    ⟨conjugateNormPoint σ u t g,isConj_iff.mpr ⟨g.val,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro q r he
    let g : N u := Quotient.out q
    let h : N u := Quotient.out r
    have hconj : conjugateNormPoint σ u t g = conjugateNormPoint σ u t h :=
      congrArg Subtype.val he
    have hmem := (conjugateNormPoint_eq_iff σ u hu t g h).mp hconj
    have hq : (g : rationalWeylGroup u) = q := Quotient.out_eq' q
    have hr : (h : rationalWeylGroup u) = r := Quotient.out_eq' r
    rw [← hq,← hr,QuotientGroup.eq]
    exact hmem
  · intro y
    obtain ⟨g,hg⟩ := isConj_iff.mp y.prop
    let h : N u := ⟨g,normalizer_of_conj_normPoint σ u hu t y.val g hg⟩
    let q : rationalWeylGroup u := h
    let h' : N u := Quotient.out q
    refine ⟨q,Subtype.ext ?_⟩
    have he : (h' : rationalWeylGroup u) = h := Quotient.out_eq' q
    have hm : h'⁻¹*h ∈ (rationalTorus u).subgroupOf (N u) := QuotientGroup.eq.mp he
    have hmem : h'.val⁻¹*h.val ∈ rationalTorus u := hm
    change conjugateNormPoint σ u t h' = y.val
    rw [(conjugateNormPoint_eq_iff σ u hu t h' h).mpr hmem]
    exact Subtype.ext hg

variable [FiniteDimensional F E] [Infinite F]

theorem exists_orbit_preimage_of_isConj (σ : Gal(E/F)) (u : B)
    (hC : ∀ t : normImageTorus σ u,
      twistedCentralizer σ n (normLift t) = (rationalTorus u).map φ)
    (x : normOrbitDomain σ u) (t : normImageTorus σ u) (ht : IsConj x.1.val t.val) :
    ∃ q : G ⧸ (rationalTorus u).map φ, normOrbitMap σ u (t,q) = normOrbitMap σ u x := by
  have htx : IsConj (cyclicNorm σ n (normLift t)) (cyclicNorm σ n (normOrbitMap σ u x)) := by
    rw [normLift_spec]
    have h₁ := (rationalConj_iff_extension (E:=E) _ _).mpr ht.symm
    have h₂ : IsConj (φ x.1.val) (cyclicNorm σ n (normOrbitMap σ u x)) :=
      isConj_iff.mpr ⟨Quotient.out x.2,(normOrbitMap_norm σ u x).symm⟩
    exact h₁.trans h₂
  obtain ⟨g,hg⟩ := (cyclicNorm_isConj_iff_twistedConj σ n _ _).mp htx
  refine ⟨(g⁻¹ : G),?_⟩
  rw [normOrbitMap_mk σ u t (hC t)]
  simpa only [twistedOrbitValue,inv_inv] using hg

/-- The fiber over any value in a torus-orbit image is exactly one point
for each conjugate norm parameter, and thus has Weyl cardinality. -/
def normOrbitFiberEquiv (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (hC : ∀ t : normImageTorus σ u,
      twistedCentralizer σ n (normLift t) = (rationalTorus u).map φ)
    (x : normOrbitDomain σ u) :
    {y : normOrbitDomain σ u // normOrbitMap σ u y = normOrbitMap σ u x} ≃ rationalWeylGroup u := by
  let f : {y : normOrbitDomain σ u // normOrbitMap σ u y = normOrbitMap σ u x} →
      {t : normImageTorus σ u // IsConj x.1.val t.val} :=
    fun y => ⟨y.val.1,isConj_of_normOrbitMap_eq σ x y.val y.prop.symm⟩
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨⟨t,q⟩,h⟩ ⟨⟨t',q'⟩,h'⟩ he
      have ht : t = t' := congrArg Subtype.val he
      subst t'
      have hq := normOrbitMap_injective_fiber σ u t (hC t) (h.trans h'.symm)
      subst q'
      rfl
    · intro t
      obtain ⟨q,hq⟩ := exists_orbit_preimage_of_isConj σ u hC x t.val t.prop
      exact ⟨⟨(t.val,q),hq⟩,Subtype.ext rfl⟩
  exact (Equiv.ofBijective f hb).trans (weylConjugateNormPointEquiv σ u hu x.1).symm

end Algebra

section NativeLocal

open NumberField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
variable {v : FinPlace K} {w : FinPlace L}
variable (hw : w.place.comap (algebraMap K L) = v.place)
variable {n : ℕ}
local notation "Fv" => v.place.Completion
local notation "Ew" => w.place.Completion
local notation "Bv" => GeneralLinearGroup (Fin n) Fv
local notation "D" => MulAction.stabilizer Gal(L/K) w.place
local notation "φw" => GeneralLinearGroup.map (Place.map (algebraMap K L) hw)

/-- For actual finite-place cyclic extensions, the stabilizer hypothesis
used in the algebraic orbit-fiber argument is a theorem, by the existing
regular exact-norm centralizer comparison. -/
theorem exactNormLift_centralizer (s : D) (hs : Subgroup.zpowers s = ⊤)
    (u : Bv) (hu : u.val.charpoly.Separable) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    ∀ t : normImageTorus σ u,
      twistedCentralizer σ n (normLift t) = (rationalTorus u).map φw := by
  let := Place.mapAlgebra (algebraMap K L) hw
  dsimp only
  intro t
  rw [← rationalTorus_eq_of_mem hu t.prop.2.1 t.prop.1]
  exact regularCentralizer_eq_baseMap hw s hs t.val (normLift t) t.prop.2.1 (normLift_spec t)

/-- The exact Weyl multiplicity for actual cyclically twisted conjugation
over a finite local completion, including the ramified case. -/
def nativeNormOrbitFiberEquiv (s : D) (hs : Subgroup.zpowers s = ⊤)
    (u : Bv) (hu : u.val.charpoly.Separable) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    ∀ x : normOrbitDomain σ u,
      {y : normOrbitDomain σ u // normOrbitMap σ u y = normOrbitMap σ u x} ≃ rationalWeylGroup u := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let := Place.mapAlgebra_finite (algebraMap K L) hw
  dsimp only
  intro x
  exact normOrbitFiberEquiv _ u hu (exactNormLift_centralizer hw s hs u hu) x

end NativeLocal

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
