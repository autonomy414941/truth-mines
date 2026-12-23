import CasselsFiniteCharacterBrauerScratch
import CasselsIdeleClassDescentScratch
import CasselsActualIdeleSequenceScratch
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

set_option autoImplicit false
noncomputable section

namespace CasselsActualCyclicIdeleBocksteinScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsActualIdeleSequenceScratch CasselsIdeleClassH90Scratch
open CasselsFiniteTateCharacterScratch CasselsFiniteCharacterBrauerScratch
open CasselsBrauerBocksteinScratch CasselsCyclicCarryNormKernelScratch
open CasselsBarH2CarryClassScratch CasselsCyclicCarryScratch
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

def ideleScalar (x : Idele K) : ideleRep K L :=
  Additive.ofMul (Idele.map (algebraMap K L) x)

theorem ideleScalar_fixed (x : Idele K) (g : Gal(L/K)) :
    (ideleRep K L).ρ g (ideleScalar (L := L) x) = ideleScalar (L := L) x :=
  congrArg Additive.ofMul (Idele.smul_map g x)

def classScalar (x : Idele K) : classRep K L :=
  Additive.ofMul (projection L (Idele.map (algebraMap K L) x))

theorem classScalar_fixed (x : Idele K) (g : Gal(L/K)) :
    (classRep K L).ρ g (classScalar (L := L) x) = classScalar (L := L) x := by
  change Additive.ofMul (g • projection L (Idele.map (algebraMap K L) x)) = _
  rw [← projection_smul,Idele.smul_map]
  rfl

variable (χ : Gal(L/K) →* qbarˣ)

local instance : NeZero (Nat.card Gal(L/K)) := ⟨Nat.card_pos.ne'⟩

def ideleCharacterClass (x : Idele K) : H2 (ideleRep K L) :=
  (characterBrauer Gal(L/K) (ideleRep K L) (ideleScalar (L := L) x)
    (ideleScalar_fixed x) (finiteRationalCharacter χ)).toAdd

def classCharacterClass (x : Idele K) : H2 (classRep K L) :=
  (characterBrauer Gal(L/K) (classRep K L) (classScalar (L := L) x)
    (classScalar_fixed x) (finiteRationalCharacter χ)).toAdd

theorem map_ideleCharacterClass (x : Idele K) :
    ((groupCohomology.functor ℤ Gal(L/K) 2).map (classRepMap (K := K) (L := L)))
      (ideleCharacterClass χ x) = classCharacterClass χ x := by
  let G := Gal(L/K)
  let A := ideleRep K L
  let B := classRep K L
  let p : A ⟶ B := classRepMap
  let a : A := ideleScalar x
  let b : B := classScalar x
  have hCoef : p.hom a = b := rfl
  have hb (g : G) : B.ρ g (p.hom a) = p.hom a := by
    rw [hCoef]
    exact classScalar_fixed x g
  let φ := finiteRationalCharacter χ
  change groupCohomology.map (MonoidHom.id G) p 2
    (characterBrauer G A a (ideleScalar_fixed x) φ).toAdd =
      (characterBrauer G B b (classScalar_fixed x) φ).toAdd
  have e := characterBrauer_restrict G (H := G) (A := A) (B := B) (MonoidHom.id G) p
    φ a (ideleScalar_fixed x) hb
  refine e.trans ?_
  change (characterBrauer G B b (classScalar_fixed x) φ).toAdd = _
  rfl

theorem classCharacterClass_pow (x : Idele K) (m : ℕ) :
    classCharacterClass χ (x^m) = m • classCharacterClass χ x := by
  let A := classRep K L
  let q := rootExponent (Nat.card Gal(L/K)) χ (finite_root_pow χ)
  have hL := characterBrauer_eq_carry A q (classScalar (L := L) (x^m)) (classScalar_fixed (x^m))
  have hR := characterBrauer_eq_carry A q (classScalar (L := L) x) (classScalar_fixed x)
  change classCharacterClass χ (x^m) = _ at hL
  change classCharacterClass χ x = _ at hR
  rw [hL,hR,← map_nsmul]
  congr 1
  apply cocycles₂_ext
  intro s t
  have h : classScalar (L := L) (x^m) = m • classScalar (L := L) x := by
    change Additive.ofMul (projection L (Idele.map (algebraMap K L) (x^m))) =
      Additive.ofMul ((projection L (Idele.map (algebraMap K L) x))^m)
    rw [map_pow,map_pow]
  change exponentCarry (q s).toAdd (q t).toAdd • classScalar (L := L) (x^m) =
    m • (exponentCarry (q s).toAdd (q t).toAdd • classScalar (L := L) x)
  rw [h]
  simpa only [natCast_zsmul] using
    (smul_comm (exponentCarry (q s).toAdd (q t).toAdd) (m : ℤ) (classScalar (L := L) x))

private theorem class_sum_norm (y : Idele L) :
    letI := AlgEquiv.fintype K L
    (∑ g : Gal(L/K), (classRep K L).ρ g
      (show Additive (Classes L) from Additive.ofMul (projection L y))) =
      classScalar (L := L) (Idele.normMap (algebraMap K L) y) := by
  letI := AlgEquiv.fintype K L
  change (∑ g : Gal(L/K), Additive.ofMul (g • projection L y)) = _
  rw [← ofMul_prod]
  apply congrArg Additive.ofMul
  change _ = projection L (Idele.map (algebraMap K L) (Idele.normMap (algebraMap K L) y))
  rw [Idele.map_normMap,map_prod]
  simp only [projection_smul]

/-- Actual cyclic idele-class carry classes have the principal-times-
norm criterion, via the native bar complex rather than a chosen
periodic resolution. -/
theorem classCharacterClass_zero_iff (hχ : Function.Injective χ) (x : Idele K) :
    classCharacterClass χ x = 0 ↔
      x ∈ (Idele.diag (K := K)).range ⊔ (Idele.normMap (algebraMap K L)).range := by
  letI := AlgEquiv.fintype K L
  let A := classRep K L
  let F := classMap (K := K) (L := L)
  let P := projection K
  have hF : Function.Injective F := classMap_injective
  change (characterBrauer _ A (classScalar (L := L) x) (classScalar_fixed x)
    (finiteRationalCharacter χ)).toAdd = 0 ↔ _
  rw [finite_characterBrauer_zero_iff_norm A χ hχ]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range
      (show Additive (Classes L) from y).toMul
    have hu' : (show Additive (Classes L) from Additive.ofMul (projection L u)) = y :=
      congrArg Additive.ofMul hu
    rw [← hu',class_sum_norm] at hy
    have he := Additive.ofMul.injective hy
    change F (P (Idele.normMap (algebraMap K L) u)) = F (P x) at he
    have hq := hF he
    have hp : x / Idele.normMap (algebraMap K L) u ∈ (Idele.diag (K := K)).range := by
      apply (projection_eq_one_iff _).1
      rw [map_div,hq,div_self']
    let S := (Idele.diag (K := K)).range ⊔ (Idele.normMap (algebraMap K L)).range
    have h := S.mul_mem (Subgroup.mem_sup_left hp)
      (Subgroup.mem_sup_right ⟨u,rfl⟩)
    simpa only [div_mul_cancel] using h
  · intro h
    obtain ⟨p,hp,_,⟨u,rfl⟩,he⟩ := Subgroup.mem_sup_of_normal_left.1 h
    refine ⟨Additive.ofMul (projection L u),(class_sum_norm u).trans ?_⟩
    apply congrArg Additive.ofMul
    change F (P (Idele.normMap (algebraMap K L) u)) = F (P x)
    rw [← he,map_mul,(projection_eq_one_iff _).2 hp]
    exact congrArg F (one_mul (P (Idele.normMap (algebraMap K L) u))).symm

section Arithmetic

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable {B : IntermediateField ℚ ℂ} [NumberField B]

local instance : CFT.Full := classFieldTheory
local instance : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
local instance : Descent.Counts := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep

/-- The matched Hecke character cuts out exactly the actual global
principal-times-norm subgroup. Uses the already proved Core CFT. -/
theorem hecke_ker_eq_cyclicNorms (ψ : GalChar B) :
    ψ.hecke.ker = Descent.norms ψ := by
  apply le_antisymm _ (Hecke.mem_ann.1 (Descent.matched_mem ψ.match_hecke))
  intro x hx
  by_contra hn
  have ho : IsOpen (Descent.norms ψ : Set (Idele B)) :=
    Subgroup.isOpen_mono le_sup_right (NormBound.assemblyStep B ψ.H).isOpen
  letI : (Descent.norms ψ).FiniteIndex := ⟨(NormBound.assemblyStep B ψ.H).index.1⟩
  obtain ⟨η,hη,hx'⟩ := Hecke.separates ho le_sup_left hn
  obtain ⟨j,hj⟩ := Descent.exists_match_pow (Hecke.mem_ann.mpr hη) ψ.match_hecke
  have h := (match_iff _ _).mp hj
  rw [GalChar.hecke_pow] at h
  exact hx' (by rw [← h,Hecke.pow_apply,(Hecke.mem_ker ψ.hecke).1 hx,one_pow])

/-- An actual base idele realizes the full order of a matched
character, including when the cut-out field is the base field. -/
theorem exists_idele_full_hecke_order (ψ : GalChar B) :
    ∃ x : Idele B, orderOf (ψ.hecke x) = orderOf ψ := by
  let η := ψ.hecke.toChar
  have hF : η.ker.FiniteIndex := by
    change ψ.hecke.ker.FiniteIndex
    rw [hecke_ker_eq_cyclicNorms]
    exact ⟨(NormBound.assemblyStep B ψ.H).index.1⟩
  letI : IsCyclic (Idele B ⧸ η.ker) := η.isCyclic_quotient hF
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Idele B ⧸ η.ker)
  let f := QuotientGroup.lift η.ker η.toMonoidHom le_rfl
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).2
    intro a
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective η.ker a
    exact (QuotientGroup.eq_one_iff (N := η.ker) z).2
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective η.ker g
  refine ⟨x,?_⟩
  change orderOf (f (QuotientGroup.mk' η.ker x)) = _
  rw [orderOf_injective f hf,hg,← Subgroup.index,← η.orderOf_eq hF]
  exact (Hecke.orderOf_toChar ψ.hecke).trans ψ.match_hecke.orderOf

/-- Idèles supply a full-order class in the actual H² of the
idèle-class group for any cut-out cyclic number field. -/
theorem full_order_class_of_idele (ψ : GalChar B) (x : Idele B)
    (hx : orderOf (ψ.hecke x) = orderOf ψ) :
    addOrderOf (classCharacterClass (characterOnCutout ψ) x) = Module.finrank B ψ.H := by
  let z := classCharacterClass (characterOnCutout ψ) x
  rw [ψ.finrank_H,← hx]
  apply Nat.dvd_antisymm
  all_goals
    first
    | apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [← classCharacterClass_pow,classCharacterClass_zero_iff _ (characterOnCutout_injective ψ)]
      change x^orderOf (ψ.hecke x) ∈ Descent.norms ψ
      rw [← hecke_ker_eq_cyclicNorms,Hecke.mem_ker,map_pow,pow_orderOf_eq_one]
    | apply orderOf_dvd_of_pow_eq_one
      have h := addOrderOf_nsmul_eq_zero z
      change addOrderOf z • classCharacterClass (characterOnCutout ψ) x = 0 at h
      rw [← classCharacterClass_pow,classCharacterClass_zero_iff _ (characterOnCutout_injective ψ)] at h
      change x^addOrderOf z ∈ Descent.norms ψ at h
      rwa [← hecke_ker_eq_cyclicNorms,Hecke.mem_ker,map_pow] at h

end Arithmetic

#print axioms map_ideleCharacterClass
#print axioms classCharacterClass_zero_iff
#print axioms hecke_ker_eq_cyclicNorms
#print axioms exists_idele_full_hecke_order
#print axioms full_order_class_of_idele

end CasselsActualCyclicIdeleBocksteinScratch
