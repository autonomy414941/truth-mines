/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Adele.GaloisDescent
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice
public import TruthMines.Core.MeasureTheory.InverseCoset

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
  Units.map_injective (Matrix.map_injective (Adele.mapRing_injective (algebraMap F E)))

/-- The Galois group acts on the actual adelic general linear group. -/
def adelicGalois (n : ℕ) : Gal(E/F) →* MulAut (AdelicGL n E) where
  toFun σ := Units.mapEquiv ((Adele.galRingAut σ).mapMatrix.toMulEquiv)
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Adele.galRingAut (1 : Gal(E/F)) (g i j) = g i j
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro g
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Adele.galRingAut (σ*τ) (g i j) = Adele.galRingAut σ (Adele.galRingAut τ (g i j))
    rw [map_mul]
    rfl

@[simp] theorem adelicGalois_entry (σ : Gal(E/F)) {n : ℕ}
    (g : AdelicGL n E) (i j : Fin n) :
    adelicGalois n σ g i j = Adele.galRingAut σ (g i j) := rfl

theorem continuous_adelicGalois (σ : Gal(E/F)) (n : ℕ) :
    Continuous (adelicGalois n σ) :=
  Units.continuous_map (continuous_id.matrix_map (Adele.continuous_mapRing σ.toRingHom))

/-- The actual Galois action as a topological group automorphism. -/
def adelicGaloisHomeomorph (σ : Gal(E/F)) (n : ℕ) : AdelicGL n E ≃ₜ* AdelicGL n E where
  __ := adelicGalois n σ
  continuous_toFun := continuous_adelicGalois σ n
  continuous_invFun := by
    change Continuous ((adelicGalois n σ).symm : AdelicGL n E → AdelicGL n E)
    have he : (adelicGalois n σ).symm = adelicGalois n σ⁻¹ := (map_inv (adelicGalois n) σ).symm
    rw [he]
    exact continuous_adelicGalois σ⁻¹ n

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
  Units.mapEquiv ((Place.mapEquiv σ.toRingEquiv h).mapMatrix.toMulEquiv)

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
    choose a ha using hf g hg
    choose b hb using hf g⁻¹ (fun σ => by rw [map_inv,hg σ])
    let A : Matrix (Fin n) (Fin n) (Adele F) := Matrix.of a
    let B : Matrix (Fin n) (Fin n) (Adele F) := Matrix.of b
    have hA : A.map f = g.val := Matrix.ext ha
    have hB : B.map f = g⁻¹.val := Matrix.ext hb
    have hAB : A * B = 1 := by
      apply Matrix.map_injective (Adele.mapRing_injective (algebraMap F E))
      change (A*B).map f = (1 : Matrix (Fin n) (Fin n) (Adele F)).map f
      rw [Matrix.map_mul,hA,hB,Units.mul_inv,Matrix.map_one f (map_zero f) (map_one f)]
    have hBA : B * A = 1 := by
      apply Matrix.map_injective (Adele.mapRing_injective (algebraMap F E))
      change (B*A).map f = (1 : Matrix (Fin n) (Fin n) (Adele F)).map f
      rw [Matrix.map_mul,hA,hB,Units.inv_mul,Matrix.map_one f (map_zero f) (map_one f)]
    exact ⟨⟨A,B,hAB,hBA⟩,Units.ext hA⟩

/-- Genuine automorphic left quotient, in the inverse-coset presentation
of the existing rational subgroup. -/
abbrev automorphicQuotient (n : ℕ) (E : Type*) [Field E] [NumberField E] :=
  AdelicGL n E ⧸ (rationalGL n E).range

/-- The Galois action descends to the genuine global automorphic quotient. -/
def galQuotientMap (σ : Gal(E/F)) (n : ℕ) :
    automorphicQuotient n E → automorphicQuotient n E :=
  descend (rationalGL n E).range
    (fun a => inverseCoset (rationalGL n E).range (adelicGalois n σ a)) (by
      intro u a
      obtain ⟨g,hg⟩ := u.property
      rw [map_mul,← hg,adelicGalois_rationalGL]
      let u' : (rationalGL n E).range := ⟨rationalGL n E (glCoefficients n σ g),⟨_,rfl⟩⟩
      exact inverseCoset_subgroup_mul (rationalGL n E).range u' _)

@[simp] theorem galQuotientMap_apply (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    galQuotientMap σ n (inverseCoset (rationalGL n E).range a) =
      inverseCoset (rationalGL n E).range (adelicGalois n σ a) :=
  descend_inverseCoset _ _ _ _

/-- Actual global quotient Galois action, with group law on all cosets. -/
def galQuotientAction (n : ℕ) : Gal(E/F) →* Equiv.Perm (automorphicQuotient n E) where
  toFun σ :=
    { toFun := galQuotientMap σ n
      invFun := galQuotientMap σ⁻¹ n
      left_inv := by
        intro q
        obtain ⟨a,rfl⟩ := inverseCoset_surj (rationalGL n E).range q
        rw [galQuotientMap_apply,galQuotientMap_apply,← MulAut.mul_apply,← map_mul,
          inv_mul_cancel,map_one,MulAut.one_apply]
      right_inv := by
        intro q
        obtain ⟨a,rfl⟩ := inverseCoset_surj (rationalGL n E).range q
        rw [galQuotientMap_apply,galQuotientMap_apply,← MulAut.mul_apply,← map_mul,
          mul_inv_cancel,map_one,MulAut.one_apply] }
  map_one' := by
    apply Equiv.ext
    intro q
    obtain ⟨a,rfl⟩ := inverseCoset_surj (rationalGL n E).range q
    simp only [Equiv.Perm.one_def,Equiv.refl_apply,Equiv.coe_fn_mk]
    rw [galQuotientMap_apply,map_one,MulAut.one_apply]
  map_mul' σ τ := by
    apply Equiv.ext
    intro q
    obtain ⟨a,rfl⟩ := inverseCoset_surj (rationalGL n E).range q
    simp only [Equiv.Perm.mul_apply,Equiv.coe_fn_mk]
    rw [galQuotientMap_apply,galQuotientMap_apply,galQuotientMap_apply,map_mul,MulAut.mul_apply]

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
