-- SPDX-License-Identifier: MIT
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TruthMines.Core.NumberTheory.Arith.CFT.BaseChange
public import TruthMines.Core.NumberTheory.Arith.CFT.Dual
public import TruthMines.Core.NumberTheory.Arith.CFT.NormCharacter
public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
public import TruthMines.Core.NumberTheory.Arith.Artin.EulerInduction
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.CFT.GalMatch

/-! # Hecke norm-kernel and the all-place abelian Artin projection

Pure class-field-character arithmetic extracted from the global
automorphic base-change API; it does not use principal series,
Satake parameters or Rankin–Selberg theory. The established
namespace and public names are retained. The former BaseChange
module reexports this interface, and both automorphic and elliptic
Euler projections use the same local polynomial argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Filter Topology NumberField Polynomial
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical BigOperators IsMulCommutative

/-- Subgroup of finite-order Hecke characters of `F` whose idèle-norm base change to `L` is
trivial. Generalizes `CFT.Descent.ann χ` (defined for cyclic kernel fields `L = χ.H`) to arbitrary
extensions `e : F ≤ L`. -/
def heckeBaseChangeKer {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) : Subgroup (CFT.Hecke F) :=
  (CFT.Hecke.baseChangeHom (inc e)).ker

@[simp] theorem mem_heckeBaseChangeKer {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (e : F ≤ L) {ψ : CFT.Hecke F} :
    ψ ∈ heckeBaseChangeKer e ↔ ψ.baseChange (inc e) = 1 := Iff.rfl

/-- Agreement with `CFT.Descent.ann χ` when `L = χ.H` is the cyclic kernel field of `χ`. -/
theorem heckeBaseChangeKer_eq_descentAnn
    {F : IntermediateField ℚ ℂ} [NumberField F] (χ : CFT.GalChar F) :
    heckeBaseChangeKer χ.le_H = CFT.Descent.ann χ := by
  ext ψ
  exact (CFT.Descent.mem_ann (χ := χ) (ψ := ψ)).symm

theorem galChar_mem_ann_GKrel_iff {F L : IntermediateField ℚ ℂ}
    (e : F ≤ L) (χ : CFT.GalChar F) :
    χ ∈ CFT.Char.ann (GKrel F L) ↔ χ.baseChange e = 1 := by
  rw [CFT.Char.mem_ann]
  constructor
  · intro h
    exact CFT.Char.ext fun g =>
      h (show Subgroup.inclusion (GK_antitone e) g ∈ GKrel F L from g.prop)
  · intro h g hg
    exact DFunLike.congr_fun h ⟨g.1, hg⟩

/-- Artin-reciprocity identification between Galois characters of `F` trivial on `GKrel F L` and
`heckeBaseChangeKer e` for any extension `e : F ≤ L`. -/
def annGKrelEquivHeckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L] (e : F ≤ L) :
    CFT.Char.ann (GKrel F L) ≃* heckeBaseChangeKer e := by
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  refine
    { toFun := fun χ => ⟨CFT.GalChar.hecke χ.1, ?_⟩
      invFun := fun ψ => ⟨ψ.1.galois, ?_⟩
      left_inv := fun χ => Subtype.ext (CFT.GalChar.galois_hecke χ.1)
      right_inv := fun ψ => Subtype.ext ψ.1.hecke_galois
      map_mul' := fun a b => Subtype.ext (CFT.GalChar.hecke_mul a.1 b.1) }
  · rw [mem_heckeBaseChangeKer, ← CFT.GalChar.hecke_baseChange χ.1 e,
      (galChar_mem_ann_GKrel_iff e χ.1).mp χ.2, CFT.GalChar.hecke_one]
  · rw [galChar_mem_ann_GKrel_iff e]
    apply CFT.GalChar.injective_hecke
    rw [CFT.GalChar.hecke_baseChange ψ.1.galois e, ψ.1.hecke_galois,
      (mem_heckeBaseChangeKer e).mp ψ.2, CFT.GalChar.hecke_one]

/-- **Global Artin-reciprocity isomorphism for the Hecke base-change kernel**:
for any finite Galois extension `e : F ≤ L` (abelian or non-abelian), characters of `Gal(L/F)`
correspond canonically and multiplicatively to finite-order Hecke characters of `F` trivial under
base change to `L`. -/
def galCharEquivHeckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    letI := incAlg e
    (Gal(L/F) →* (↥qbar)ˣ) ≃* heckeBaseChangeKer e := by
  let := incAlg e
  haveI : (GKrel F L).Normal := (normal_GKrel_iff e).mpr inferInstance
  exact (galRelEquiv e).symm.monoidHomCongrLeft.trans
    ((CFT.Char.dualEquiv isOpen_GKrel).trans (annGKrelEquivHeckeBaseChangeKer e))

/-- For any finite Galois extension `e : F ≤ L` (abelian or non-abelian), the cardinality of
`heckeBaseChangeKer e` equals the cardinality of the abelianization `Abelianization Gal(L/F)`. -/
theorem card_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    letI := incAlg e
    Nat.card (heckeBaseChangeKer e) = Nat.card (Abelianization Gal(L/F)) := by
  let := incAlg e
  have : Finite (Abelianization Gal(L/F)) :=
    Finite.of_surjective (Abelianization.of : Gal(L/F) →* Abelianization Gal(L/F))
      QuotientGroup.mk_surjective
  rw [← Nat.card_congr (galCharEquivHeckeBaseChangeKer e).toEquiv,
    Nat.card_congr (Abelianization.lift (G := Gal(L/F)) (A := (↥qbar)ˣ)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Abelianization Gal(L/F)) qbar]

/-- For any finite Galois extension `e : F ≤ L` (abelian or non-abelian), `heckeBaseChangeKer e` is
finite. -/
theorem finite_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    Finite (heckeBaseChangeKer e) := by
  let := incAlg e
  have : Finite (Abelianization Gal(L/F)) :=
    Finite.of_surjective (Abelianization.of : Gal(L/F) →* Abelianization Gal(L/F))
      QuotientGroup.mk_surjective
  apply Nat.finite_of_card_ne_zero
  rw [card_heckeBaseChangeKer e]
  exact Nat.card_pos.ne'

noncomputable instance fintypeHeckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L] :
    Fintype (heckeBaseChangeKer e) :=
  @Fintype.ofFinite (heckeBaseChangeKer e) (finite_heckeBaseChangeKer e)

/-- When `Gal(L/F)` is abelian, `Nat.card (heckeBaseChangeKer e) = Module.finrank F L`. -/
theorem card_heckeBaseChangeKer_of_abelian
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)] :
    letI := incAlg e
    Nat.card (heckeBaseChangeKer e) = Module.finrank F L := by
  let := incAlg e
  let _ : CommGroup Gal(L/F) := { (inferInstance : Group Gal(L/F)) with mul_comm := mul_comm }
  rw [card_heckeBaseChangeKer e, Nat.card_congr Abelianization.equivOfComm.symm.toEquiv,
    IsGalois.card_aut_eq_finrank F L]

@[simp] theorem card_fintype_heckeBaseChangeKer_of_abelian
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)] :
    letI := incAlg e
    Fintype.card (heckeBaseChangeKer e) = Module.finrank F L := by
  let := incAlg e
  rw [← Nat.card_eq_fintype_card, card_heckeBaseChangeKer_of_abelian e]

private theorem localPoly_ind_one_eq_prod_heckeBaseChangeKer
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F) :
    (∏ w ∈ Artin.above e v, (1 - X ^ w.relF (inc e) : Polynomial qbar)) =
      ∏ χ : heckeBaseChangeKer e, (1 - C (χ.1.euler v) * X) := by
  let := incAlg e
  have : CFT.Full := ExtendedRiemannHypothesis.classFieldTheory
  let γ : heckeBaseChangeKer e → CFT.GalChar F := fun χ => χ.1.galois
  have hγ_bc : ∀ χ : heckeBaseChangeKer e, (γ χ).baseChange e = (1 : CFT.GalChar L) := by
    intro χ
    apply CFT.GalChar.injective_hecke
    rw [CFT.GalChar.hecke_baseChange (γ χ) e, χ.1.hecke_galois,
      (mem_heckeBaseChangeKer e).mp χ.2, CFT.GalChar.hecke_one]
  have hγ_inj : Function.Injective γ := fun a b hab =>
    Subtype.ext (CFT.heckeEquiv.symm.injective hab)
  have hchar :
      (((1 : CFT.GalChar L).toArtin).ind e).character =
        ∑ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)), ((γ χ).toArtin).character := by
    rw [Artin.character_ind_sum e γ (1 : CFT.GalChar L) hγ_bc hγ_inj
      (card_fintype_heckeBaseChangeKer_of_abelian e)]
    ext g
    rw [Finset.sum_apply, Finset.sum_apply]
    simp [CFT.Char.toArtin_character]
  have hmult := (Artin.isMultiplicative_localPoly v).of_sum
    (Finset.univ : Finset (heckeBaseChangeKer e)) (fun χ => (γ χ).toArtin) hchar
  have hlhs :
      (((1 : CFT.GalChar L).toArtin).ind e).localPoly v =
        ∏ w ∈ Artin.above e v, (1 - X ^ w.relF (inc e) : Polynomial qbar) := by
    rw [Artin.localPoly_ind e v ((1 : CFT.GalChar L).toArtin)]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hone : (1 : CFT.GalChar L).atPrime w = 1 := by
      have hm : CFT.Match (1 : CFT.GalChar L) (1 : CFT.Hecke L) := CFT.Match.one
      rw [← hm.euler_eq_atPrime w, CFT.Hecke.euler_one]
    rw [Artin.localPoly_char, hone, C_1, one_mul,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hrhs :
      (∏ χ ∈ (Finset.univ : Finset (heckeBaseChangeKer e)), ((γ χ).toArtin).localPoly v) =
        ∏ χ : heckeBaseChangeKer e, (1 - C (χ.1.euler v) * X) := by
    refine Finset.prod_congr rfl fun χ _ => ?_
    rw [Artin.localPoly_char, ← (CFT.Hecke.match_galois χ.1).euler_eq_atPrime v]
  exact hlhs.symm.trans (hmult.trans hrhs)

/-- The all-place linear-factor form of abelian Artin projection.
This allows arbitrary complex scalars and does not discard the
ramified places: a ramified character has local Euler value zero.
It is the scalar-substituted native induced-trivial polynomial. -/
theorem localEulerLinearFactor_projection
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (e : F ≤ L) [letI := incAlg e; IsGalois F L]
    [letI := incAlg e; IsMulCommutative Gal(L/F)]
    (v : FinPlace F) (α : ℂ) :
    (∏ w ∈ Artin.above e v,
        (1 - C (α ^ w.relF (inc e)) * X ^ w.relF (inc e) : Polynomial ℂ)) =
      ∏ χ : heckeBaseChangeKer e,
        (1 - C (((χ.1.euler v : qbar) : ℂ) * α) * X : Polynomial ℂ) := by
  have hbase_qbar := localPoly_ind_one_eq_prod_heckeBaseChangeKer e v
  have hbase_C := congrArg (Polynomial.map (algebraMap qbar ℂ)) hbase_qbar
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C] at hbase_C
  have hcomp := congrArg (fun P : Polynomial ℂ => P.comp (C α * X)) hbase_C
  rw [Polynomial.prod_comp, Polynomial.prod_comp] at hcomp
  have hl :
      (∏ w ∈ Artin.above e v,
          ((1 - X ^ w.relF (inc e) : Polynomial ℂ).comp (C α * X))) =
        ∏ w ∈ Artin.above e v,
          (1 - C (α ^ w.relF (inc e)) * X ^ w.relF (inc e) : Polynomial ℂ) := by
    refine Finset.prod_congr rfl fun w _ => ?_
    simp [Polynomial.sub_comp, Polynomial.pow_comp, mul_pow, C_pow]
  have hr :
      (∏ χ : heckeBaseChangeKer e,
          ((1 - C ((χ.1.euler v : qbar) : ℂ) * X : Polynomial ℂ).comp (C α * X))) =
        ∏ χ : heckeBaseChangeKer e,
          (1 - C (((χ.1.euler v : qbar) : ℂ) * α) * X : Polynomial ℂ) := by
    refine Finset.prod_congr rfl fun χ _ => ?_
    simp [Polynomial.sub_comp, Polynomial.mul_comp, mul_assoc]
  exact hl.symm.trans (hcomp.trans hr)

end TruthMines.Core.NumberTheory.Automorphic
