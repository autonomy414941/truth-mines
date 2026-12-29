module

public import TruthMines.Core.RingTheory.LocalHomological.KoszulLength
public import TruthMines.Core.RingTheory.LocalHomological.LengthTheory
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing Module Finset
open ComplexTensor HomologyBasics

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- For a three-term exact complex of modules the length of the middle
one is bounded by the sum of the two outside lengths. This uses the
actual image and kernel, and does not presume either map is monic. -/
theorem enat_length_of_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.Exact) :
    Module.length R S.X₂ ≤ Module.length R S.X₁+Module.length R S.X₃ := by
  let f := S.f.hom
  let g := S.g.hom
  have hker := LinearMap.ker_rangeRestrict g
  have h := Module.length_eq_add_of_exact (LinearMap.ker g.rangeRestrict).subtype
      g.rangeRestrict (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict _)
      (LinearMap.exact_subtype_ker_map _)
  rw [hker] at h
  rw [h]
  apply add_le_add
  · have he : LinearMap.range f = LinearMap.ker g := hS.moduleCat_range_eq_ker
    rw [← he]
    exact Module.length_le_of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  · exact Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)

/-- The same inequality in real lengths when the outside lengths are
finite. -/
theorem real_length_of_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.Exact)
    (h₁ : Module.length R S.X₁ ≠ ⊤) (h₃ : Module.length R S.X₃ ≠ ⊤) :
    ((Module.length R S.X₂).toNat:ℝ) ≤
      ((Module.length R S.X₁).toNat:ℝ)+((Module.length R S.X₃).toNat:ℝ) := by
  have ht : Module.length R S.X₁+Module.length R S.X₃ ≠ ⊤ := ne_of_lt (ENat.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h₁,lt_top_iff_ne_top.2 h₃⟩)
  have hn := ENat.toNat_le_toNat (enat_length_of_exact S hS) ht
  rw [ENat.toNat_add h₁ h₃] at hn
  exact_mod_cast hn

/-- Length inequalities from the native long exact homology sequence,
separate from any particular tensor totalization. -/
def homLength (K : Cpx R) (i : ℤ) : ℝ :=
  ((Module.length R (K.homology (-i))).toNat:ℝ)

theorem homLength_triangle (S : ShortComplex (Cpx R)) (hs : S.ShortExact) (i : ℤ)
    (hA : ∀ j, Module.length R (S.X₁.homology j) ≠ ⊤)
    (hB : ∀ j, Module.length R (S.X₂.homology j) ≠ ⊤)
    (hC : ∀ j, Module.length R (S.X₃.homology j) ≠ ⊤) :
    homLength S.X₂ i ≤ homLength S.X₁ i+homLength S.X₃ i ∧
      homLength S.X₁ i ≤ homLength S.X₃ (i+1)+homLength S.X₂ i ∧
      homLength S.X₃ i ≤ homLength S.X₂ i+homLength S.X₁ (i-1) := by
  unfold homLength
  let T₂ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (HomologicalComplex.homologyMap S.f (-i))
      (HomologicalComplex.homologyMap S.g (-i))
      (by rw [← HomologicalComplex.homologyMap_comp,S.zero,HomologicalComplex.homologyMap_zero])
  have h₁₂ : (ComplexShape.up ℤ).Rel (-(i+1)) (-i) := by
    simp [ComplexShape.up_Rel] <;> omega
  let T₁ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (hs.δ (-(i+1)) (-i) h₁₂)
      (HomologicalComplex.homologyMap S.f (-i)) (hs.δ_comp _ _ _)
  have h₂₃ : (ComplexShape.up ℤ).Rel (-i) (-(i-1)) := by
    simp [ComplexShape.up_Rel] <;> omega
  let T₃ : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (HomologicalComplex.homologyMap S.g (-i))
      (hs.δ (-i) (-(i-1)) h₂₃) (hs.comp_δ _ _ _)
  have hT₂ : T₂.Exact := hs.homology_exact₂ (-i)
  have hT₁ : T₁.Exact := hs.homology_exact₁ _ _ h₁₂
  have hT₃ : T₃.Exact := hs.homology_exact₃ _ _ h₂₃
  have h2 := real_length_of_exact T₂ hT₂ (hA (-i)) (hC (-i))
  have h1 := real_length_of_exact T₁ hT₁ (hC (-(i+1))) (hB (-i))
  have h3 := real_length_of_exact T₃ hT₃ (hB (-i)) (hA (-(i-1)))
  exact ⟨h2,h1,h3⟩

namespace MaximalGenerators

variable (G : MaximalGenerators R)

/-- The Koszul complex is degreewise finite free, with the honest
exterior powers and ordinary finite free ranks. -/
def freeComplex : FiniteFreeComplex R where
  toFiniteComplex := G.complex
  rank n := Module.finrank R (G.chain.X n)
  termIso n := by
    letI := G.chain_free n
    letI := G.chain_finite n
    exact G.chain.extendXIso embeddingDownNat (show embeddingDownNat.f n=-(n:ℤ) from rfl) ≪≫
      (Module.finBasis R (G.chain.X n)).repr.toModuleIso

theorem length_iso (i : ℤ) (K L : FiniteComplex R) (e : K.obj ≅ L.obj) :
    G.length K i=G.length L i := by
  unfold length
  exact_mod_cast congrArg ENat.toNat
    (((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i)).mapIso
      ((leftFunctor G.complex.obj).mapIso e)).toLinearEquiv.length_eq)

theorem length_negative (i : ℤ) (K : FiniteComplex R) (hi : i<0) : G.length K i=0 := by
  let T := tensor G.complex.obj K.obj
  have hz : IsZero (T.X (-i)) := tensor_zero G.complex K (-i) (by omega)
  have he : T.ExactAt (-i) :=
    (HomologicalComplex.exactAt_iff T (-i)).2 (ShortComplex.exact_of_isZero_X₂ (T.sc (-i)) hz)
  letI : Subsingleton (T.homology (-i)) := ModuleCat.subsingleton_of_isZero he.isZero_homology
  change ((Module.length R (T.homology (-i))).toNat:ℝ)=0
  simp [Module.length_eq_zero]

theorem length_shift (i : ℤ) (K : FiniteComplex R) (a : ℕ) :
    G.length (K.shift a) i=G.length K (i-a) := by
  let e := (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i)).mapIso
    (CochainComplex.mapBifunctorShift₂Iso G.complex.obj K.obj (curriedTensor (ModuleCat R)) (a:ℤ)) ≪≫
      shiftHomologyIso (tensor G.complex.obj K.obj) (a:ℤ) (-i)
  let e' := e ≪≫ eqToIso (congrArg (fun j : ℤ => (tensor G.complex.obj K.obj).homology j)
    (show -i+(a:ℤ)=-(i-(a:ℤ)) by omega))
  unfold length
  exact_mod_cast congrArg ENat.toNat e'.toLinearEquiv.length_eq

theorem length_sum {I : Type} [Fintype I] (i : ℤ) (K : I → FiniteComplex R) :
    G.length (FiniteComplex.sum K) i = ∑ j, G.length (K j) i := by
  let e := (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i)).mapIso
      (sumRightIso G.complex K) ≪≫
      sumHomologyIso (fun j => finiteTensor G.complex (K j)) (-i) ≪≫
      ModuleCat.biproductIsoPi _
  have he := e.toLinearEquiv.length_eq
  change Module.length R ((tensor G.complex.obj (FiniteComplex.sum K).obj).homology (-i)) =
    Module.length R (∀ j : I, (tensor G.complex.obj (K j).obj).homology (-i)) at he
  rw [Module.length_pi_of_fintype] at he
  unfold length
  rw [he, ENat.toNat_sum (fun j _ => G.tensor_homology_length_ne_top (K j) (-i)), Nat.cast_sum]

theorem length_localIso (i : ℤ) (K L : FiniteComplex R) (f : K.obj ⟶ L.obj)
    (hf : ∀ j, -i-1≤j → IsIso (f.f j)) : G.length K i=G.length L i := by
  let e := localHomologyIso (map (𝟙 G.complex.obj) f) (-i)
    (fun j hj => localIsoLeft G.complex f (-i-1) hf j hj)
  unfold length
  exact_mod_cast congrArg ENat.toNat e.toLinearEquiv.length_eq

theorem length_acyclic (i : ℤ) (K : FiniteComplex R)
    (hK : ∀ j, IsZero (K.obj.homology j)) : G.length K i=0 := by
  letI : Subsingleton ((tensor G.complex.obj K.obj).homology (-i)) :=
    ModuleCat.subsingleton_of_isZero (tensor_acyclic G.freeComplex K hK (-i))
  simp [length, Module.length_eq_zero]

theorem length_triangle (i : ℤ) (K L M : FiniteComplex R)
    (f : K.obj ⟶ L.obj) (g : L.obj ⟶ M.obj) (h : f≫g=0)
    (s : ∀ j, ((ShortComplex.mk f g h).map (HomologicalComplex.eval _ _ j)).Splitting) :
    G.length L i ≤ G.length K i+G.length M i ∧
      G.length K i ≤ G.length M (i+1)+G.length L i ∧
      G.length M i ≤ G.length L i+G.length K (i-1) := by
  let S := (ShortComplex.mk f g h).map (leftFunctor G.complex.obj)
  have hs : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (fun j => (splitLeft G.complex.obj _ s j).shortExact)
  change homLength S.X₂ i ≤ homLength S.X₁ i+homLength S.X₃ i ∧
      homLength S.X₁ i ≤ homLength S.X₃ (i+1)+homLength S.X₂ i ∧
      homLength S.X₃ i ≤ homLength S.X₂ i+homLength S.X₁ (i-1)
  exact homLength_triangle S hs i
    (G.tensor_homology_length_ne_top K) (G.tensor_homology_length_ne_top L)
    (G.tensor_homology_length_ne_top M)

theorem length_splitAdd (i : ℤ) (K L M : FiniteComplex R)
    (f : K.obj ⟶ L.obj) (g : L.obj ⟶ M.obj) (h : f≫g=0)
    (s : (ShortComplex.mk f g h).Splitting) :
    G.length L i = G.length K i+G.length M i := by
  let S := (ShortComplex.mk f g h).map
    (leftFunctor G.complex.obj ⋙ HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i))
  have hs := s.map (leftFunctor G.complex.obj ⋙ HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i))
  have he : Function.Exact S.f.hom S.g.hom := by
    rw [LinearMap.exact_iff]
    exact hs.shortExact.exact.moduleCat_range_eq_ker.symm
  letI : Mono S.f := hs.mono_f
  letI : Epi S.g := hs.epi_g
  have heq := Module.length_eq_add_of_exact S.f.hom S.g.hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) he
  change Module.length R ((tensor G.complex.obj L.obj).homology (-i)) =
    Module.length R ((tensor G.complex.obj K.obj).homology (-i))+
    Module.length R ((tensor G.complex.obj M.obj).homology (-i)) at heq
  unfold length
  rw [heq, ENat.toNat_add (G.tensor_homology_length_ne_top K (-i))
    (G.tensor_homology_length_ne_top M (-i)), Nat.cast_add]

/-- The actual Koszul homology length defines the initial length theory. -/
def baseTheory : LengthTheory R where
  value := fun i K => G.length K i
  nonneg := fun i K => G.length_nonneg K i
  negative := G.length_negative
  iso := G.length_iso
  shift := G.length_shift
  sum := G.length_sum
  localIso := G.length_localIso
  acyclic := G.length_acyclic
  triangle := G.length_triangle
  splitAdd := G.length_splitAdd

end MaximalGenerators

end TruthMines.Core.RingTheory.LocalHomological
