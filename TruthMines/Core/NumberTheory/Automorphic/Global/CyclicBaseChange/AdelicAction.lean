/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Adele.GaloisDescent
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixFixed
public import TruthMines.Core.MeasureTheory.InverseCoset
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The global cyclic action and norm on actual adelic GL

The Galois action is obtained from the native adele-ring automorphisms.
Its fixed adelic GL consists precisely of the embedded base-field
adelic GL, and it preserves the rational subgroup. Consequently it acts
on the genuine automorphic left quotient. Both the rational matrix norm
and local ordered matrix products commute with the adelic evaluations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix NumberField Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]

/-- Entrywise extension on the actual adelic general linear group. -/
def adelicGLMap [NumberField F] (n : ℕ) : AdelicGL n F →* AdelicGL n E :=
  GeneralLinearGroup.map (Adele.mapRing (algebraMap F E))

theorem adelicGLMap_injective [NumberField F] (n : ℕ) : Function.Injective (adelicGLMap (F:=F) (E:=E) n) :=
  glMap_injective _ (Adele.mapRing_injective (algebraMap F E)) n

/-- The Galois group acts on the actual adelic general linear group. -/
def adelicGalois (n : ℕ) : Gal(E/F) →* MulAut (AdelicGL n E) :=
  (glCoefficients (k:=ℤ) (L:=Adele E) n).comp
    { toFun := fun σ => (Adele.galRingAut σ).toIntAlgEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun σ τ => by rw [map_mul]; rfl }

@[simp] theorem adelicGalois_entry (σ : Gal(E/F)) {n : ℕ}
    (g : AdelicGL n E) (i j : Fin n) :
    adelicGalois n σ g i j = Adele.galRingAut σ (g i j) := rfl

theorem continuous_adelicGalois (σ : Gal(E/F)) (n : ℕ) :
    Continuous (adelicGalois n σ) :=
  Units.continuous_map (continuous_id.matrix_map (Adele.continuous_mapRing σ.toRingHom))

/-- A continuous action by group automorphisms gives a topological group
isomorphism for each acting element; continuity of the inverse uses its
inverse in the acting group. -/
def continuousMulEquivOfAction {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    (ρ : Γ →* MulAut G) (hc : ∀ τ, Continuous (ρ τ)) (σ : Γ) : G ≃ₜ* G where
  __ := ρ σ
  continuous_toFun := hc σ
  continuous_invFun := by
    change Continuous ((ρ σ).symm : G → G)
    rw [show (ρ σ).symm = ρ σ⁻¹ from (map_inv ρ σ).symm]
    exact hc σ⁻¹

/-- The actual Galois action as a topological group automorphism. -/
def adelicGaloisHomeomorph (σ : Gal(E/F)) (n : ℕ) : AdelicGL n E ≃ₜ* AdelicGL n E :=
  continuousMulEquivOfAction (adelicGalois n) (fun τ => continuous_adelicGalois τ n) σ

/-- Equivariance of the rational diagonal for the true Galois action. -/
theorem adelicGalois_rationalGL (σ : Gal(E/F)) (n : ℕ)
    (g : GeneralLinearGroup (Fin n) E) :
    adelicGalois n σ (rationalGL n E g) =
      rationalGL n E (glCoefficients n σ g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Adele.mapRing_algebraMap σ.toRingHom (g i j)

/-- Compatibility of a local component with the Galois action. -/
theorem adelicGalois_eval (σ : Gal(E/F)) (n : ℕ) (v : Place E)
    (g : AdelicGL n E) :
    adelicGLEval n v (adelicGalois n σ g) =
      GeneralLinearGroup.map (Place.map σ.toRingHom rfl)
        (adelicGLEval n (v.comap σ.toRingHom) g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

/-- At any place, including a split place, evaluation of the adelic
ordered norm is the ordered product of the transported local components.
The order of the factors is retained; no commutativity is assumed. -/
theorem adelicGLEval_twistedNorm (σ : Gal(E/F)) (n m : ℕ) (v : Place E)
    (g : AdelicGL n E) :
    adelicGLEval n v (twistedNorm (adelicGalois n σ) m g) =
      ((List.range m).map (fun j =>
        GeneralLinearGroup.map (Place.map (σ ^ j).toRingHom rfl)
          (adelicGLEval n (v.comap (σ ^ j).toRingHom) g))).prod := by
  induction m with
  | zero => simp [twistedNorm]
  | succ m ih =>
      rw [twistedNorm,map_mul,ih,List.range_succ,List.map_append,List.prod_append]
      simp only [List.map_singleton,List.prod_cons,List.prod_nil,mul_one]
      rw [← map_pow,adelicGalois_eval]

/-- The actual local general linear group automorphism induced by a field
automorphism fixing the given place. -/
def placeGalois (σ : Gal(E/F)) (n : ℕ) (v : Place E)
    (h : v.comap σ.toRingHom = v) : MulAut (PlaceGL n v) :=
  glCoefficients (k:=ℤ) n (Place.mapEquiv σ.toRingEquiv h).toIntAlgEquiv

/-- At a fixed place (in particular at the inert places of a cyclic
extension), the ordinary ordered norm is exactly the norm for the actual
completion automorphism. -/
theorem adelicGLEval_twistedNorm_fixed (σ : Gal(E/F)) (n m : ℕ) (v : Place E)
    (h : v.comap σ.toRingHom = v) (g : AdelicGL n E) :
    adelicGLEval n v (twistedNorm (adelicGalois n σ) m g) =
      twistedNorm (placeGalois σ n v h) m (adelicGLEval n v g) := by
  apply twistedNorm_map_intertwining
  intro x
  apply Units.ext
  ext i j
  exact Adele.mapRing_apply_of σ.toRingHom h (x i j)

/-- The adelic ordered norm of a rational matrix is the rational diagonal
of the rational ordered norm. This is the actual global norm bridge, not
a formula for a finite residue quotient. -/
theorem adelicGalois_norm_rational (σ : Gal(E/F)) (n : ℕ)
    (g : GeneralLinearGroup (Fin n) E) :
    twistedNorm (adelicGalois n σ) (orderOf σ) (rationalGL n E g) =
      rationalGL n E (cyclicNorm σ n g) := by
  exact (twistedNorm_map_intertwining (rationalGL n E)
    (glCoefficients n σ) (adelicGalois n σ)
      (fun a => (adelicGalois_rationalGL σ n a).symm) _ _).symm

/-- Unconditional Galois descent for the actual adelic general linear group. -/
theorem adelicGL_mem_range_iff_galFixed [NumberField F] [IsGalois F E] (n : ℕ) (g : AdelicGL n E) :
    g ∈ Set.range (adelicGLMap (F:=F) (E:=E) n) ↔
      ∀ σ : Gal(E/F), adelicGalois n σ g = g := by
  classical
  constructor
  · rintro ⟨a,rfl⟩ σ
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact Adele.galRingAut_mapRing σ (a i j)
  · intro hg
    let f := Adele.mapRing (algebraMap F E)
    have hf (h : AdelicGL n E) (hh : ∀ σ : Gal(E/F), adelicGalois n σ h = h) :
        ∀ i j, h i j ∈ Set.range f := by
      intro i j
      apply (Adele.mem_range_mapRing_iff_galFixed _).mpr
      intro σ
      simpa only [adelicGalois_entry] using congrArg (fun a : AdelicGL n E => a i j) (hh σ)
    exact (TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.mem_range_map f
      (Adele.mapRing_injective (algebraMap F E)) g).mpr
      ⟨hf g hg,hf g⁻¹ (fun σ => by rw [map_inv,hg σ])⟩

/-- Galois preserves the rational subgroup itself, not just its elements
in one direction. -/
theorem adelicGalois_map_rationalRange (σ : Gal(E/F)) (n : ℕ) :
    (rationalGL n E).range.map (adelicGalois n σ).toMonoidHom = (rationalGL n E).range := by
  rw [← MonoidHom.range_comp,show (adelicGalois n σ).toMonoidHom.comp (rationalGL n E) =
    (rationalGL n E).comp (glCoefficients n σ).toMonoidHom from
      MonoidHom.ext (adelicGalois_rationalGL σ n),MonoidHom.range_comp,
    (glCoefficients n σ).toMonoidHom.range_eq_top.mpr (glCoefficients n σ).surjective,
    Subgroup.map_top]

/-- Genuine automorphic left quotient, in the inverse-coset presentation
of the existing rational subgroup. -/
abbrev automorphicQuotient (n : ℕ) (E : Type*) [Field E] [NumberField E] :=
  AdelicGL n E ⧸ (rationalGL n E).range

/-- The native action of the Galois group by ambient group automorphisms. -/
@[instance_reducible] def galAmbientAction (n : ℕ) : MulAction (Gal(E/F)) (AdelicGL n E) :=
  MulAction.compHom _ (adelicGalois n)

/-- The invariant rational subgroup gives the Mathlib quotient action. -/
@[instance_reducible] def galQuotientMulAction (n : ℕ) :
    MulAction (Gal(E/F)) (automorphicQuotient n E) := by
  letI := galAmbientAction (F:=F) (E:=E) n
  letI : MulAction.QuotientAction (Gal(E/F)) (rationalGL n E).range := ⟨by
    intro σ a a' h
    change (adelicGalois n σ a)⁻¹ * adelicGalois n σ a' ∈ (rationalGL n E).range
    rw [← map_inv,← map_mul,← adelicGalois_map_rationalRange σ n]
    exact ⟨_,h,rfl⟩⟩
  infer_instance

/-- The Galois action descends to the genuine global automorphic quotient. -/
def galQuotientMap (σ : Gal(E/F)) (n : ℕ) :
    automorphicQuotient n E → automorphicQuotient n E :=
  letI := galQuotientMulAction (F:=F) (E:=E) n
  (σ • ·)

@[simp] theorem galQuotientMap_apply (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    galQuotientMap σ n (inverseCoset (rationalGL n E).range a) =
      inverseCoset (rationalGL n E).range (adelicGalois n σ a) := by
  change QuotientGroup.mk (adelicGalois n σ a⁻¹) = QuotientGroup.mk (adelicGalois n σ a)⁻¹
  rw [map_inv]

/-- Actual global quotient Galois action, with Mathlib's group action laws. -/
def galQuotientAction (n : ℕ) : Gal(E/F) →* Equiv.Perm (automorphicQuotient n E) :=
  letI := galQuotientMulAction (F:=F) (E:=E) n
  MulAction.toPermHom _ _

theorem continuous_galQuotientMap (σ : Gal(E/F)) (n : ℕ) :
    Continuous (galQuotientMap σ n) := by
  apply (QuotientGroup.isQuotientMap_mk (rationalGL n E).range).continuous_iff.mpr
  have he : galQuotientMap σ n ∘ QuotientGroup.mk =
      inverseCoset (rationalGL n E).range ∘ (adelicGalois n σ) ∘ Inv.inv := by
    funext g
    change galQuotientMap σ n (QuotientGroup.mk g) =
      inverseCoset _ (adelicGalois n σ g⁻¹)
    simpa only [inverseCoset,inv_inv] using galQuotientMap_apply σ n g⁻¹
  rw [he]
  exact (continuous_inverseCoset _).comp ((continuous_adelicGalois σ n).comp continuous_inv)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
