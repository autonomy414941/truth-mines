module

public import TruthMines.Results.AvramovComplexityCodepth.MinimalGenerators
public import TruthMines.Core.RingTheory.LocalHomological.ResidueComparison
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Regular.Category

@[expose] public noncomputable section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor

variable {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Tensor the terms of a fixed cochain complex with a coefficient module.
This is the ordinary termwise tensor complex. -/
abbrev coefficientTensor (K : Cpx R) : ModuleCat.{u} R ⥤ Cpx R where
  obj M := ((tensorRight M).mapHomologicalComplex (.up ℤ)).obj K
  map f := { f := fun i => K.X i ◁ f
             comm' := by
                intro i j _
                exact whisker_exchange (K.d i j) f }
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro i
    change K.X i ◁ 𝟙 M = 𝟙 _
    simp
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro i
    change K.X i ◁ (f ≫ g) = (K.X i ◁ f) ≫ (K.X i ◁ g)
    simp

theorem coefficientTensor_smul_id (K : Cpx R) (M : ModuleCat.{u} R) (r : R) :
    (coefficientTensor K).map (r • 𝟙 M) = r • 𝟙 ((coefficientTensor K).obj M) := by
  apply HomologicalComplex.hom_ext
  intro i
  change K.X i ◁ (r • 𝟙 M) = _
  simp [HomologicalComplex.smul_f_apply, MonoidalLinear.whiskerLeft_smul]

instance (K : Cpx R) : (coefficientTensor K).PreservesZeroMorphisms where
  map_zero := by
    intro M N
    apply HomologicalComplex.hom_ext
    intro i
    change K.X i ◁ (0 : M ⟶ N) = 0
    simp

/-- Flatness in each degree gives the actual degreewise short exact
sequence of tensor complexes. -/
theorem coefficientTensor_shortExact (K : Cpx R) (hK : ∀ i, Module.Flat R (K.X i))
    (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact) :
    (S.map (coefficientTensor K)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  letI := hK i
  change (S.map (tensorLeft (K.X i))).ShortExact
  exact hs.map_of_exact _

variable [IsLocalRing R] [IsNoetherianRing R]

/-- Every actual Koszul term is flat, including the zero terms outside
the connective support. -/
theorem koszul_flat (G : MaximalGenerators R) (i : ℤ) :
    Module.Flat R (G.complex.obj.X i) := by
  by_cases hi : 0 < i
  · letI := ModuleCat.subsingleton_of_isZero (G.complex.zero i hi)
    infer_instance
  · have h : embeddingDownNat.f (-i).toNat = i := by
      change -(((-i).toNat : ℕ) : ℤ) = i
      omega
    letI := G.chain_free (-i).toNat
    letI : Module.Free R (G.complex.obj.X i) :=
      Module.Free.of_equiv (G.chain.extendXIso embeddingDownNat h).symm.toLinearEquiv
    infer_instance

/-- The wedge homotopy kills multiplication by every maximal-ideal
generator, even after attaching an arbitrary coefficient module. -/
theorem coefficient_homology_annihilated (G : MaximalGenerators R) (M : ModuleCat.{u} R)
    (i : ℤ) :
    maximalIdeal R ≤ Module.annihilator R
      (((coefficientTensor G.complex.obj).obj M).homology i) := by
  rw [← G.generates, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  let v := Pi.basisFun R (Fin G.e) j
  let F := tensorRight M
  let h := F.mapHomotopy (G.complexHomotopy v)
  have e := h.homologyMap_eq i
  have hm : (F.mapHomologicalComplex (.up ℤ)).map (G.covector v • 𝟙 G.complex.obj) =
      G.covector v • 𝟙 ((coefficientTensor G.complex.obj).obj M) := by
    apply HomologicalComplex.hom_ext
    intro l
    change (G.covector v • 𝟙 (G.complex.obj.X l)) ▷ M = _
    simp [HomologicalComplex.smul_f_apply, MonoidalLinear.smul_whiskerRight]
  rw [hm, Functor.map_zero, homologyMap_scalar, homologyMap_zero, G.covector_basis j] at e
  apply Module.mem_annihilator.mpr
  intro z
  have ez := congrArg (fun f : ((coefficientTensor G.complex.obj).obj M).homology i ⟶ _ =>
    f.hom z) e
  simpa [F, ModuleCat.hom_smul, ModuleCat.hom_id] using ez

/-- A regular scalar quotient increases the range in which nonzero
Koszul homology can occur by one. Iterating gives the required half of
grade sensitivity. No depth equality is assumed. -/
theorem homology_zero_of_regular_length (G : MaximalGenerators R)
    (rs : List R) (M : ModuleCat.{u} R) (hreg : RingTheory.Sequence.IsRegular M rs)
    (hm : ∀ x ∈ rs, x ∈ maximalIdeal R) :
    ∀ i : ℕ, G.e < i + rs.length →
      IsZero (((coefficientTensor G.complex.obj).obj M).homology (-(i:ℤ))) := by
  induction rs generalizing M with
  | nil =>
    intro i hi
    let K := (coefficientTensor G.complex.obj).obj M
    have hz : IsZero (K.X (-(i:ℤ))) :=
      by
        change IsZero ((tensorRight M).obj (G.complex.obj.X (-(i:ℤ))))
        exact Functor.map_isZero (tensorRight M) (G.complex_zero_lower (-(i:ℤ)) (by simp at hi; omega))
    exact ((HomologicalComplex.exactAt_iff K _).2
      (ShortComplex.exact_of_isZero_X₂ (K.sc _) hz)).isZero_homology
  | cons x rs ih =>
    intro i hi
    obtain ⟨hx, hreg'⟩ := (RingTheory.Sequence.isRegular_cons_iff M x rs).mp hreg
    have hxm := hm x (by simp)
    let S := M.smulShortComplex x
    let F := coefficientTensor G.complex.obj
    let T := S.map F
    have hs : T.ShortExact :=
      coefficientTensor_shortExact G.complex.obj (koszul_flat G) S hx.smulShortComplex_shortExact
    have hz : IsZero (T.X₃.homology (-((i+1:ℕ):ℤ))) :=
      ih S.X₃ hreg' (fun y hy => hm y (by simp [hy])) (i+1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi)
    have hf : homologyMap T.f (-(i:ℤ)) = 0 := by
      change homologyMap ((coefficientTensor G.complex.obj).map (x • 𝟙 M)) (-(i:ℤ)) = 0
      rw [coefficientTensor_smul_id, homologyMap_scalar]
      apply ModuleCat.hom_ext
      ext z
      exact Module.mem_annihilator.mp (coefficient_homology_annihilated G M _ hxm) z
    have hrel : (ComplexShape.up ℤ).Rel (-((i+1:ℕ):ℤ)) (-(i:ℤ)) := by
      change -((i+1:ℕ):ℤ)+1=-(i:ℤ)
      omega
    have hδ : hs.δ _ _ hrel = 0 := hz.eq_of_src _ _
    letI := (hs.homology_exact₁ _ _ hrel).mono_g hδ
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_mono (homologyMap T.f (-(i:ℤ)))).1
    rw [hf]
    change 𝟙 (((coefficientTensor G.complex.obj).obj M).homology (-(i:ℤ))) ≫ 0 = 0 ≫ 0
    simp

/-- Tensoring the coefficient complex with its ring unit recovers the
original complex, not just its homology. -/
def coefficientTensor_unitIso (K : Cpx R) :
    (coefficientTensor K).obj (ModuleCat.of R R) ≅ K :=
  (NatIso.mapHomologicalComplex (rightUnitorNatIso (ModuleCat R)) (.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso (ModuleCat R) (.up ℤ)).app K

/-- Zeroth Koszul homology is nonzero. If it were zero, the incoming
differential would be surjective, hence also surjective after residue
tensor; minimality makes that residue differential zero, with nonzero
target. -/
theorem koszul_homology_zero_nontrivial (G : MaximalGenerators R) :
    ¬ IsZero (G.complex.obj.homology 0) := by
  intro hz
  let K := G.complex.obj
  let k := ModuleCat.of R (ResidueField R)
  have he : K.ExactAt 0 := (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr hz
  have hnext : (ComplexShape.up ℤ).next 0 = 1 :=
    (ComplexShape.up ℤ).next_eq' (by simp)
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 :=
    (ComplexShape.up ℤ).prev_eq' (by simp)
  have hg : (K.sc 0).g = 0 := by
    change K.d 0 ((ComplexShape.up ℤ).next 0) = 0
    rw [hnext]
    exact (G.complex.zero 1 (by omega)).eq_of_tgt _ _
  have hep := ((HomologicalComplex.exactAt_iff K 0).mp he).epi_f hg
  change Epi (K.d ((ComplexShape.up ℤ).prev 0) 0) at hep
  rw [hprev] at hep
  letI := hep
  haveI : Epi (K.d (-1) 0 ▷ k) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact LinearMap.rTensor_surjective k ((ModuleCat.epi_iff_surjective _).mp hep)
  have hd : K.d (-1) 0 ▷ k = 0 :=
    extend_whiskerRight_zero G.chain k G.differential_residue_zero (-1) 0
  have hz' : IsZero (K.X 0 ⊗ k) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_epi (K.d (-1) 0 ▷ k)).1
    rw [hd]
    simp
  let e := (whiskerRightIso (G.chain.extendXIso embeddingDownNat
    (show embeddingDownNat.f 0 = 0 from rfl) ≪≫
      (exteriorPower.zeroEquiv R (Fin G.e → R)).toModuleIso) k) ≪≫ λ_ k
  letI : Subsingleton k := ModuleCat.subsingleton_of_isZero (hz'.of_iso e.symm)
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

theorem koszul_homology_zero_of_regular_length (G : MaximalGenerators R)
    (rs : List R) (hreg : RingTheory.Sequence.IsRegular (ModuleCat.of R R) rs)
    (hm : ∀ x ∈ rs, x ∈ maximalIdeal R) (i : ℕ) (hi : G.e < i + rs.length) :
    IsZero (G.complex.obj.homology (-(i:ℤ))) := by
  have hz := homology_zero_of_regular_length G rs (ModuleCat.of R R) hreg hm i hi
  exact hz.of_iso (((homologyFunctor (ModuleCat R) (.up ℤ) (-(i:ℤ))).mapIso
    (coefficientTensor_unitIso G.complex.obj)).symm)

/-- The homology of the actual maximal-ideal Koszul complex vanishes in
degrees greater than embedding dimension minus genuine local depth.
The proof uses only the regular-sequence characterization of native
depth; it does not assume grade sensitivity. -/
theorem depth_witness_koszul_vanish (G : MaximalGenerators R) :
    ∃ t : ℕ, IsLocalRing.depth (ModuleCat.of R R) = t ∧ t ≤ G.e ∧
      ∀ i : ℕ, G.e-t < i → IsZero (G.complex.obj.homology (-(i:ℤ))) := by
  have hlen :
      ∀ rs : List R, RingTheory.Sequence.IsRegular (ModuleCat.of R R) rs →
        (∀ x ∈ rs, x ∈ maximalIdeal R) → rs.length ≤ G.e := by
    intro rs hr hm
    by_contra! h
    apply koszul_homology_zero_nontrivial G
    simpa using koszul_homology_zero_of_regular_length G rs hr hm 0 (by simpa using h)
  have hbound : IsLocalRing.depth (ModuleCat.of R R) ≤ (G.e : ℕ∞) := by
    rw [IsLocalRing.depth_eq_sSup_length_isRegular]
    apply sSup_le
    rintro _ ⟨rs, hreg, hm, rfl⟩
    exact_mod_cast hlen rs hreg hm
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (hbound.trans_lt (by simp)))
  have ht' : t ≤ G.e := by
    rw [← ht] at hbound
    exact_mod_cast hbound
  refine ⟨t, ht.symm, ht', ?_⟩
  intro i hi
  by_cases hie : i ≤ G.e
  · by_contra hz
    have h' : IsLocalRing.depth (ModuleCat.of R R) ≤ ((G.e-i : ℕ) : ℕ∞) := by
      rw [IsLocalRing.depth_eq_sSup_length_isRegular]
      apply sSup_le
      rintro _ ⟨rs, hreg, hm, rfl⟩
      have hr : rs.length ≤ G.e-i := by
        by_contra! h
        exact hz (koszul_homology_zero_of_regular_length G rs hreg hm i (by omega))
      exact_mod_cast hr
    rw [← ht] at h'
    have hb : t ≤ G.e-i := by exact_mod_cast h'
    omega
  · have hj : G.e < i := Nat.lt_of_not_ge hie
    have hz := G.complex_zero_lower (-(i:ℤ)) (by omega)
    exact ((HomologicalComplex.exactAt_iff G.complex.obj _).2
      (ShortComplex.exact_of_isZero_X₂ (G.complex.obj.sc _) hz)).isZero_homology

end TruthMines.Results.AvramovComplexityCodepth
