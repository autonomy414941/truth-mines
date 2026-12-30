module

public import TruthMines.Core.RingTheory.LocalHomological.ComplexSum
public import TruthMines.Core.RingTheory.LocalHomological.ComplexTruncation
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory Pretriangulated
open HomologicalComplex ComplexShape
open ComplexTensor

universe u

variable {R : Type u} [CommRing R]

/-- A connective finite free complex, with its genuine finite free
identifications in each nonpositive degree. -/
structure FiniteFreeComplex (R : Type u) [CommRing R] extends FiniteComplex R where
  rank : ℕ → ℕ
  termIso (n : ℕ) : obj.X (-(n:ℤ)) ≅ FiniteComplex.freeModule R (rank n)

open scoped TensorProduct

theorem free_of_zero (M : ModuleCat.{u} R) (h : IsZero M) : Module.Free R M := by
  letI := ModuleCat.subsingleton_of_isZero h
  infer_instance

theorem freeComplex_term (K : FiniteFreeComplex R) (i : ℤ) : Module.Free R (K.obj.X i) := by
  by_cases h : 0 < i
  · exact free_of_zero _ (K.zero i h)
  · have he : -(((-i).toNat:ℕ):ℤ)=i := by omega
    rw [← he]
    exact Module.Free.of_equiv (K.termIso (-i).toNat).toLinearEquiv.symm

theorem free_tensor (K L : Cpx R) (hK : ∀ i, Module.Free R (K.X i))
    (hL : ∀ i, Module.Free R (L.X i)) (n : ℤ) :
    Module.Free R ((tensor K L).X n) := by
  let I := {p : ℤ × ℤ // p.1+p.2=n}
  let Z : I → ModuleCat.{u} R := fun p => K.X p.1.1 ⊗ L.X p.1.2
  letI (p : I) : Module.Free R (Z p) := by
    letI := hK p.1.1
    letI := hL p.1.2
    change Module.Free R ((K.X p.1.1) ⊗[R] (L.X p.1.2))
    infer_instance
  change Module.Free R (∐ Z : ModuleCat R)
  exact Module.Free.of_equiv (ModuleCat.coprodIsoDirectSum Z).toLinearEquiv.symm

namespace HomologyBasics

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A cochain map which is an isomorphism in three neighboring degrees
induces an isomorphism of homology in the middle degree. -/
def localHomologyIso {K L : Cpx R} (f : K ⟶ L) (i : ℤ)
    (hf : ∀ j, i-1 ≤ j → IsIso (f.f j)) :
    K.homology i ≅ L.homology i := by
  let g := (HomologicalComplex.shortComplexFunctor _ _ i).map f
  letI : IsIso g.τ₁ := hf _ (by rw [ComplexShape.prev_eq' (.up ℤ) (show (ComplexShape.up ℤ).Rel (i-1) i by simp [ComplexShape.up_Rel])])
  letI : IsIso g.τ₂ := hf i (by omega)
  letI : IsIso g.τ₃ := hf _ (by rw [ComplexShape.next_eq' (.up ℤ) (show (ComplexShape.up ℤ).Rel i (i+1) by simp [ComplexShape.up_Rel])]; omega)
  letI : IsIso g := ShortComplex.isIso_of_isIso g
  exact (ShortComplex.homologyFunctor (ModuleCat R)).mapIso (asIso g)

/-- Native cochain shift changes the actual homology index, with signs
handled by the existing shift sequence. -/
def shiftHomologyIso (K : Cpx R) (a i : ℤ) :
    (K⟦a⟧).homology i ≅ K.homology (i+a) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) 0).shiftIso a i (i+a) (by omega)).app K

/-- The homology of a finite biproduct is the actual finite biproduct of
homologies. -/
def sumHomologyIso {I : Type} [Fintype I] (K : I → FiniteComplex R) (i : ℤ) :
    (FiniteComplex.sum K).obj.homology i ≅ ⨁ (fun j => (K j).obj.homology i) :=
  Functor.mapBiproduct (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) i) _

theorem sum_homology_zero {I : Type} [Fintype I] (K : I → FiniteComplex R) (i : ℤ)
    (hK : ∀ j, IsZero ((K j).obj.homology i)) :
    IsZero ((FiniteComplex.sum K).obj.homology i) := by
  let e := sumHomologyIso K i ≪≫ ModuleCat.biproductIsoPi _
  letI (j : I) := ModuleCat.subsingleton_of_isZero (hK j)
  exact (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstance : Subsingleton (∀ j : I, (K j).obj.homology i))).of_iso e

/-- The actual free point factor has zero homology in tensor with an
acyclic complex, in every shifted degree. -/
theorem freeSingle_tensor_acyclic (W : FiniteComplex R)
    (hW : ∀ i, IsZero (W.obj.homology i)) (m a : ℕ) (i : ℤ) :
    IsZero ((tensor ((FiniteComplex.single (FiniteComplex.freeModule R m)).shift a).obj W.obj).homology i) := by
  let P := FiniteComplex.single (FiniteComplex.freeModule R m)
  let e := CochainComplex.mapBifunctorShift₁Iso P.obj W.obj (curriedTensor (ModuleCat R)) (a:ℤ)
  apply IsZero.of_iso _ ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) i).mapIso e)
  apply IsZero.of_iso _ (shiftHomologyIso (tensor P.obj W.obj) (a:ℤ) i)
  exact (sum_homology_zero (fun _ : Fin m => W) _ (fun _ => hW _)).of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (i+a)).mapIso
      (freeSingleTensorIso W m))

/-- Tensor with a finite free point module in a specified degree kills
the homology of an acyclic right factor. -/
theorem term_tensor_acyclic (P : FiniteFreeComplex R) (W : FiniteComplex R)
    (hW : ∀ i, IsZero (W.obj.homology i)) (a : ℕ) (i : ℤ) :
    IsZero ((tensor ((FiniteComplex.single (P.obj.X (-(a:ℤ)))).shift a).obj W.obj).homology i) := by
  let e := (_root_.CategoryTheory.shiftFunctor (Cpx R) (a:ℤ)).mapIso
    ((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).mapIso (P.termIso a))
  exact (freeSingle_tensor_acyclic W hW (P.rank a) a i).of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) i).mapIso
      ((rightFunctor W.obj).mapIso e))

set_option maxHeartbeats 600000 in
/-- The genuine tensor totalization by a connective finite free complex
preserves acyclicity. The proof uses only finite brutal cuts in each
degree, not a convergence assumption on an unbounded spectral sequence. -/
theorem tensor_acyclic (P : FiniteFreeComplex R) (W : FiniteComplex R)
    (hW : ∀ i, IsZero (W.obj.homology i)) (i : ℤ) :
    IsZero ((tensor P.obj W.obj).homology i) := by
  let K := P.toFiniteComplex
  have hcut : ∀ n : ℕ, ∀ j : ℤ, IsZero ((tensor (K.cut n).obj W.obj).homology j) := by
    intro n
    induction n with
    | zero =>
      intro j
      exact (term_tensor_acyclic P W hW 0 j).of_iso
        ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) j).mapIso
          ((rightFunctor W.obj).mapIso (K.cutZeroIso)))
    | succ n ih =>
      intro j
      let S := (K.cutSequence n).map (rightFunctor W.obj)
      have hs : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S
        (fun l => (splitRight W.obj (K.cutSequence n) (K.cutSequence_split n) l).shortExact)
      have hA : IsZero (S.X₁.homology j) := (ih j).of_iso
        ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) j).mapIso
          ((rightFunctor W.obj).mapIso (K.cutSequence_leftIso n)))
      have hC : IsZero (S.X₃.homology j) := (term_tensor_acyclic P W hW (n+1) j).of_iso
        ((HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) j).mapIso
          ((rightFunctor W.obj).mapIso (K.cutSequence_rightIso n)))
      have hz := (hs.homology_exact₂ j).isZero_X₂ (hA.eq_of_src _ _) (hC.eq_of_tgt _ _)
      exact hz
  let n := (1-i).toNat
  let f := map (K.cutMap n) (𝟙 W.obj)
  have hf : ∀ j, i-1 ≤ j → IsIso (f.f j) := by
    intro j hj
    exact localIsoRight W (K.cutMap n) (-(n:ℤ)) (K.cutMap_isIso n)
      j (by dsimp [n]; omega)
  exact (hcut n i).of_iso (localHomologyIso f i hf).symm

end HomologyBasics

namespace FiniteComplex

open CochainComplex

/-- Mapping cones of the finite connective complexes stay in this domain. -/
def cone {K L : FiniteComplex R} (f : K.obj ⟶ L.obj) : FiniteComplex R where
  obj := mappingCone f
  finite i := by
    let e := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
    exact (Module.Finite.equiv_iff e.toLinearEquiv).mpr inferInstance
  zero i hi := (mappingCone.isZero_X_iff f i).2 ⟨K.zero _ (by omega),L.zero _ hi⟩

/-- The standard cone triangle is split in each individual degree. -/
def coneSequence {K L : FiniteComplex R} (f : K.obj ⟶ L.obj) : ShortComplex (Cpx R) :=
  ShortComplex.mk (mappingCone.inr f) (mappingCone.triangle f).mor₃
    (mappingCone.inr_triangleδ f)

def coneSequence_split {K L : FiniteComplex R} (f : K.obj ⟶ L.obj) (i : ℤ) :
    ((coneSequence f).map (HomologicalComplex.eval _ _ i)).Splitting := by
  let e := K.obj.shiftFunctorObjXIso (1:ℤ) i (i+1) rfl
  let g : (mappingCone f).X i ⟶ (K.obj⟦(1:ℤ)⟧).X i := (mappingCone.triangle f).mor₃.f i
  let a := (mappingCone.inl f).v (i+1) i (by omega)
  let b := (mappingCone.inr f).f i
  let s : (K.obj⟦(1:ℤ)⟧).X i ⟶ (mappingCone f).X i := (-e.hom) ≫ a
  let r := (mappingCone.snd f).v i i (add_zero i)
  have ha : a ≫ g = -e.inv := mappingCone.inl_v_triangle_mor₃_f f (i+1) i (by omega)
  have hb : b ≫ g = 0 := mappingCone.inr_f_triangle_mor₃_f f i
  have har : a ≫ r=0 := mappingCone.inl_v_snd_v f (i+1) i (by omega)
  have hbr : b ≫ r=𝟙 _ := mappingCone.inr_f_snd_v f i
  refine ⟨r, s, hbr, ?_, ?_⟩
  · change s ≫ g = 𝟙 _
    change ((-e.hom) ≫ a) ≫ g = 𝟙 _
    rw [Category.assoc,ha]
    simp [Preadditive.neg_comp,Preadditive.comp_neg]
  · change r ≫ b + g ≫ s = 𝟙 _
    apply mappingCone.ext_from f (i+1) i (by omega)
    · change a ≫ (r ≫ b + g ≫ s) = a ≫ 𝟙 _
      rw [Preadditive.comp_add, ← Category.assoc a r, har, ← Category.assoc a g,ha]
      simp [s, Preadditive.neg_comp, Preadditive.comp_neg]
    · change b ≫ (r ≫ b + g ≫ s) = b ≫ 𝟙 _
      rw [Preadditive.comp_add, ← Category.assoc b r, hbr, ← Category.assoc b g,hb]
      simp

/-- If f is a quasi-isomorphism, its genuine mapping cone has zero
homology. This is obtained directly from the native derived-category
distinguished triangle and the localization of quasi-isomorphisms. -/
theorem cone_acyclic {K L : FiniteComplex R} (f : K.obj ⟶ L.obj)
    [QuasiIso f] (i : ℤ) : IsZero ((cone f).obj.homology i) := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  let T := (DerivedCategory.Qh (C := ModuleCat R)).mapTriangle.obj (mappingCone.triangleh f)
  have hT : T ∈ distTriang _ := DerivedCategory.Qh.map_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have hm : IsIso T.mor₁ := by
    change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f))
    rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
    exact inferInstance
  have hz := Triangle.isZero₃_of_isIso₁ T hT hm
  have h' : IsZero (((DerivedCategory.homologyFunctor (ModuleCat R) i).obj T.obj₃)) :=
    (DerivedCategory.homologyFunctor (ModuleCat R) i).map_isZero hz
  let e := (DerivedCategory.homologyFunctor (ModuleCat R) i).mapIso
    ((DerivedCategory.quotientCompQhIso (ModuleCat R)).app (mappingCone f)) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app (mappingCone f)
  exact h'.of_iso e.symm

end FiniteComplex

end TruthMines.Core.RingTheory.LocalHomological
