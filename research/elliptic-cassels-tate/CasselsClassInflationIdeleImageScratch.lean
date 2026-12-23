import CasselsNativeAuxiliaryCyclicScratch
import CasselsClassBocksteinTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsClassInflationIdeleImageScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open CasselsActualIdeleSequenceScratch CasselsIdeleClassTowerScratch
open CasselsBrauerBocksteinScratch CasselsFiniteTateCharacterScratch
open CasselsActualCyclicIdeleBocksteinScratch CasselsClassBocksteinTowerScratch
open CasselsGlobalIdeleClassH2SizeScratch CasselsNativeClassKernelScratch
open CasselsNativeAuxiliaryCyclicScratch
open scoped Classical

local instance : CFT.Full := classFieldTheory

variable {K C M W : IntermediateField ℚ ℂ}
variable [NumberField K] [NumberField C]

private theorem restrictRel_to_smaller [NumberField M] [NumberField W] (h₁ : K ≤ M) (h₂ : M ≤ W)
    [(GKrel K M).Normal] [(GKrel K W).Normal]
    (g : GK K) :
    letI := incAlg h₁
    letI := incAlg h₂
    letI := incAlg (h₁.trans h₂)
    letI := tower_inc h₁ h₂
    letI := galoisRel h₁
    AlgEquiv.restrictNormalHom M (restrictRel (h₁.trans h₂) g) = restrictRel h₁ g := by
  letI := incAlg h₁
  letI := incAlg h₂
  letI := incAlg (h₁.trans h₂)
  letI := tower_inc h₁ h₂
  letI := galoisRel h₁
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  change ((AlgEquiv.restrictNormalHom M (restrictRel (h₁.trans h₂) g) a : M) : ℂ) =
    ((restrictRel h₁ g a : M) : ℂ)
  have ha := AlgEquiv.restrictNormal_commutes (restrictRel (h₁.trans h₂) g) M a
  have hb := congrArg (fun t : W => (t : ℂ)) ha
  change ((AlgEquiv.restrictNormalHom M (restrictRel (h₁.trans h₂) g) a : M) : ℂ) =
    ((restrictRel (h₁.trans h₂) g (inc h₂ a) : W) : ℂ) at hb
  rw [hb,coe_restrictRel,coe_restrictRel]
  rfl

private theorem restrictRel_from_overfield [NumberField W] (h₁ : K ≤ C) (h₂ : C ≤ W)
    [(GKrel C W).Normal] [(GKrel K W).Normal]
    (g : GK C) :
    letI := incAlg h₁
    letI := incAlg h₂
    letI := incAlg (h₁.trans h₂)
    letI := tower_inc h₁ h₂
    (restrictRel h₂ g).restrictScalars K =
      restrictRel (h₁.trans h₂) (Subgroup.inclusion (GK_antitone h₁) g) := by
  letI := incAlg h₁
  letI := incAlg h₂
  letI := incAlg (h₁.trans h₂)
  letI := tower_inc h₁ h₂
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  change ((restrictRel h₂ g a : W) : ℂ) =
    ((restrictRel (h₁.trans h₂) (Subgroup.inclusion (GK_antitone h₁) g) a : W) : ℂ)
  rw [coe_restrictRel,coe_restrictRel]
  rfl

private def charOnL (χ : GalChar K) [NumberField W]
    [(GKrel K W).Normal] (h : K ≤ W) (h' : χ.H ≤ W) :
    letI := incAlg h
    Gal(W/K) →* qbarˣ :=
  (χ.onRel h h').toHomUnits

private theorem charOnL_inflation (χ : GalChar K) [NumberField W]
    [(GKrel K W).Normal] (h' : χ.H ≤ W) :
    letI := incAlg h'
    letI := incAlg (χ.le_H.trans h')
    letI := tower_inc χ.le_H h'
    charOnL χ (χ.le_H.trans h') h' =
      (characterOnCutout χ).comp (AlgEquiv.restrictNormalHom χ.H) := by
  letI := incAlg h'
  letI := incAlg (χ.le_H.trans h')
  letI := tower_inc χ.le_H h'
  apply MonoidHom.ext
  intro g
  obtain ⟨g,rfl⟩ := restrictRel_surjective (χ.le_H.trans h') g
  apply Units.ext
  change χ.onRel (χ.le_H.trans h') h' (restrictRel (χ.le_H.trans h') g) =
    (characterOnCutout χ (AlgEquiv.restrictNormalHom χ.H (restrictRel (χ.le_H.trans h') g))).val
  rw [restrictRel_to_smaller χ.le_H h',Char.onRel_restrictRel,characterOnCutout_apply]
  rfl

private abbrev Upper (h : K ≤ C) (χ : GalChar K) := (χ.baseChange h).H

private theorem upper_le (h : K ≤ C) (χ : GalChar K) : χ.H ≤ Upper h χ := by
  change χ.H ≤ (χ.baseChange h).H
  rw [χ.baseChange_H h]
  exact le_sup_right

private theorem upper_normal (h : K ≤ C) [(GKrel K C).Normal] (χ : GalChar K) :
    (GKrel K (Upper h χ)).Normal := by
  change (GKrel K (χ.baseChange h).H).Normal
  rw [χ.baseChange_H h,GKrel_sup]
  infer_instance

private theorem charOnL_restriction (h : K ≤ C) [(GKrel K C).Normal] (χ : GalChar K) :
    letI := incAlg h
    letI := incAlg (h.trans (χ.baseChange h).le_H)
    letI := tower_inc h (χ.baseChange h).le_H
    letI := upper_normal h χ
    (charOnL χ (h.trans (χ.baseChange h).le_H) (upper_le h χ)).comp
      (AlgEquiv.restrictScalarsHom K) = characterOnCutout (χ.baseChange h) := by
  letI := incAlg h
  letI := incAlg (h.trans (χ.baseChange h).le_H)
  letI := tower_inc h (χ.baseChange h).le_H
  letI := upper_normal h χ
  let η := χ.baseChange h
  apply MonoidHom.ext
  intro g
  obtain ⟨g,rfl⟩ := restrictRel_surjective η.le_H g
  apply Units.ext
  change χ.onRel (h.trans η.le_H) (upper_le h χ)
    ((restrictRel η.le_H g).restrictScalars K) = (characterOnCutout η (restrictRel η.le_H g)).val
  rw [restrictRel_from_overfield h η.le_H,Char.onRel_restrictRel,characterOnCutout_apply]
  rfl

section AbstractCriterion

variable (B D E W' : Type) [Field B] [Field D] [Field E] [Field W']
variable [NumberField B] [NumberField D] [NumberField E] [NumberField W']
variable [Algebra B D] [Algebra B E] [Algebra B W'] [Algebra D W'] [Algebra E W']
variable [IsScalarTower B D W'] [IsScalarTower B E W']
variable [IsGalois B D] [IsGalois B E] [IsGalois B W'] [IsGalois D W'] [IsGalois E W']

/-- The actual inflation image for a given finite Galois tower is
covered by the map induced by the idèle-to-class projection. -/
def ClassInflationIsIdelic : Prop :=
  ∀ a : H2 (classRep B D), ∃ u : H2 (ideleRep B W'),
    toClassH2 B W' u = (HInfRes (classRep B W') (kernelOnAut B D W') 2).f
      ((towerLowerIso B D W' 2).hom a)

private theorem classInflation_idele_of_carry
    (χW : Gal(W'/B) →* qbarˣ)
    (χE : Gal(E/B) →* qbarˣ)
    (χD : Gal(W'/D) →* qbarˣ)
    (hE : χE.comp (quotientOnAut B E W') = χW)
    (hD : χW.comp (AlgEquiv.restrictScalarsHom B) = χD)
    (x : Idele B)
    (hOrd : addOrderOf (classCharacterClass χE x) = Module.finrank B D)
    (hZero : classCharacterClass χD (Idele.map (algebraMap B D) x) = 0) :
    ClassInflationIsIdelic B D W' := by
  intro a
  let z := ideleCharacterClass χW x
  have hz : toClassH2 B W' z = classCharacterClass χW x := map_ideleCharacterClass χW x
  let S := HInfRes (classRep B W') (kernelOnAut B D W') 2
  let u₀ := classCharacterClass χE x
  let T := HInfRes (classRep B W') (kernelOnAut B E W') 2
  let J := towerLowerIso B E W' 2
  let j := T.f.hom.toAddMonoidHom.comp J.hom.hom.toAddMonoidHom
  have hI : j u₀ = toClassH2 B W' z :=
    (classCharacterClass_inflates B E W' χE x).trans
      ((congrArg (fun k : Gal(W'/B) →* qbarˣ => classCharacterClass k x) hE).trans hz.symm)
  have hOrder : addOrderOf (toClassH2 B W' z) = Module.finrank B D := by
    rw [← hI]
    have he : Function.Injective J.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    have hT : Function.Injective T.f := (class_tower_H2_exact B E W').1
    rw [addOrderOf_injective j (hT.comp he)]
    exact hOrd
  have hRest : S.g (toClassH2 B W' z) = 0 := by
    let I := towerUpperIso B D W' 2
    have hI' : Function.Injective I.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    refine hI' ?_
    change I.hom (S.g _) = I.hom 0
    rw [map_zero,hz]
    refine (classCharacterClass_restricts B D W' χW x).trans ?_
    exact (congrArg (fun k : Gal(W'/D) →* qbarˣ =>
      classCharacterClass k (Idele.map (algebraMap B D) x)) hD).trans hZero
  exact class_inflation_is_idele_of_full_order B D W' z hRest hOrder.ge
    ((towerLowerIso B D W' 2).hom a)

end AbstractCriterion

private theorem classCharacterClass_baseChange_zero
    (h : K ≤ C) (χ : GalChar K) :
    letI := incAlg h
    orderOf χ ∣ Module.finrank K C →
    ∀ x : Idele K, classCharacterClass (characterOnCutout (χ.baseChange h))
      (Idele.map (algebraMap K C) x) = 0 := by
  letI := incAlg h
  intro ho x
  let η := χ.baseChange h
  rw [classCharacterClass_zero_iff _ (characterOnCutout_injective η)]
  change Idele.map (algebraMap K C) x ∈ Descent.norms η
  rw [← hecke_ker_eq_cyclicNorms,Hecke.mem_ker]
  change (χ.baseChange h).hecke (Idele.map (algebraMap K C) x) = 1
  rw [GalChar.hecke_baseChange,Hecke.baseChange_apply]
  change χ.hecke (Idele.normMap (algebraMap K C) (Idele.map (algebraMap K C) x)) = 1
  rw [Idele.normMap_map,map_pow]
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply dvd_trans _ ho
  apply orderOf_dvd_of_pow_eq_one
  have hpow : (χ.hecke ^ orderOf χ) = 1 := by
    rw [← GalChar.hecke_pow,pow_orderOf_eq_one,GalChar.hecke_one]
  simpa only [Hecke.pow_apply,Hecke.one_apply] using DFunLike.congr_fun hpow x

set_option maxHeartbeats 400000 in
/-- All classes inflated from a given finite Galois level are represented
by actual idèle cocycles after a single finite compositum. The extra
field is constructed unconditionally from the order of the base
Galois group. This is the global arithmetic step for removing the
scalar degree-three obstruction. -/
theorem exists_classInflation_idele_on_compositum (h : K ≤ C) [(GKrel K C).Normal] :
    letI := incAlg h
    letI := galoisRel h
    ∃ χ : GalChar K,
      let W := Upper h χ
      letI := incAlg (h.trans (χ.baseChange h).le_H)
      letI := tower_inc h (χ.baseChange h).le_H
      letI := upper_normal h χ
      letI := galoisRel (h.trans (χ.baseChange h).le_H)
      orderOf χ = Module.finrank K C ∧ ClassInflationIsIdelic K C W := by
  letI := incAlg h
  letI := galoisRel h
  let n := Module.finrank K C
  let : NeZero n := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨χ,hχ⟩ := exists_galChar_order K n
  let η := χ.baseChange h
  let W := Upper h χ
  let M := χ.H
  let hW := h.trans η.le_H
  let hM := upper_le h χ
  letI := incAlg hW
  letI := tower_inc h η.le_H
  letI := upper_normal h χ
  letI := galoisRel hW
  letI : Algebra M W := incAlg hM
  letI : IsScalarTower K M W := tower_inc χ.le_H hM
  letI : IsGalois M W := IsGalois.tower_top_of_isGalois K M W
  let χW := charOnL χ hW hM
  obtain ⟨x,hx⟩ := exists_idele_full_hecke_order χ
  have eM : (characterOnCutout χ).comp (quotientOnAut K M W) = χW :=
    (charOnL_inflation χ hM).symm
  have eC : χW.comp (AlgEquiv.restrictScalarsHom K) = characterOnCutout η :=
    charOnL_restriction h χ
  have hOrd : addOrderOf (classCharacterClass (characterOnCutout χ) x) = Module.finrank K C :=
    (full_order_class_of_idele χ x hx).trans (χ.finrank_H.trans hχ)
  have hRest₀ := classCharacterClass_baseChange_zero h χ (hχ ▸ dvd_refl n) x
  refine ⟨χ,hχ,?_⟩
  exact classInflation_idele_of_carry K C M W χW (characterOnCutout χ) (characterOnCutout η)
    eM eC x hOrd hRest₀

#print axioms exists_classInflation_idele_on_compositum

end CasselsClassInflationIdeleImageScratch
