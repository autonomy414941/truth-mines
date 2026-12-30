module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

abbrev Cpx (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{u} R) ℤ

/-- The actual connective cochain complexes with degreewise finite modules;
the cochain index is minus the homological index. -/
structure FiniteComplex (R : Type u) [CommRing R] where
  obj : Cpx R
  finite (i : ℤ) : Module.Finite R (obj.X i)
  zero (i : ℤ) (hi : 0 < i) : IsZero (obj.X i)

attribute [instance] FiniteComplex.finite

namespace ComplexTensor

abbrev tensor (K L : Cpx R) : Cpx R := HomologicalComplex.tensorObj K L

abbrev inclusion (K L : Cpx R) (i j n : ℤ) (h : i+j=n) :
    K.X i ⊗ L.X j ⟶ (tensor K L).X n :=
  HomologicalComplex.ιTensorObj K L i j n h

abbrev map {K L K' L' : Cpx R} (f : K ⟶ K') (g : L ⟶ L') :
    tensor K L ⟶ tensor K' L' := HomologicalComplex.tensorHom f g

theorem summand_zero_left (K L : Cpx R) (i j : ℤ)
    (h : IsZero (K.X i)) : IsZero (K.X i ⊗ L.X j) :=
  Functor.map_isZero ((curriedTensor (ModuleCat R)).flip.obj (L.X j)) h

theorem summand_zero_right (K L : Cpx R) (i j : ℤ)
    (h : IsZero (L.X j)) : IsZero (K.X i ⊗ L.X j) :=
  Functor.map_isZero ((curriedTensor (ModuleCat R)).obj (K.X i)) h

/-- The upper support bound on native tensor totalizations. -/
theorem tensor_upper_zero (K L : Cpx R) (a b : ℤ)
    (hK : ∀ i, a < i → IsZero (K.X i))
    (hL : ∀ i, b < i → IsZero (L.X i)) (n : ℤ) (hn : a+b<n) :
    IsZero ((tensor K L).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i+j=n at hij
  by_cases hi : a < i
  · exact (summand_zero_left K L i j (hK i hi)).eq_of_src _ _
  · exact (summand_zero_right K L i j (hL j (by omega))).eq_of_src _ _

/-- Positive degrees vanish in the genuine tensor totalization. -/
theorem tensor_zero (K L : FiniteComplex R) (n : ℤ) (hn : 0 < n) :
    IsZero ((tensor K.obj L.obj).X n) := by
  exact tensor_upper_zero K.obj L.obj 0 0 K.zero L.zero n (by simpa using hn)

/-- The coproduct in total degree n has finitely many possibly nonzero
summands. This finite coproduct maps onto the actual Mathlib tensor term. -/
theorem tensor_finite (K L : FiniteComplex R) (n : ℤ) :
    Module.Finite R ((tensor K.obj L.obj).X n) := by
  by_cases hn : 0 < n
  · letI := ModuleCat.subsingleton_of_isZero (tensor_zero K L n hn)
    infer_instance
  let I := Fin ((-n).toNat+1)
  let Z : I → ModuleCat.{u} R := fun a =>
    K.obj.X (-(a.val:ℤ)) ⊗ L.obj.X (n+a.val)
  letI (a : I) : Module.Finite R (Z a) := by
    change Module.Finite R ((K.obj.X (-(a.val:ℤ))) ⊗[R] (L.obj.X (n+a.val)))
    infer_instance
  letI : Module.Finite R (∐ Z : ModuleCat R) :=
    (Module.Finite.equiv_iff (ModuleCat.coprodIsoDirectSum Z).toLinearEquiv).mpr inferInstance
  let f : (∐ Z : ModuleCat R) ⟶ (tensor K.obj L.obj).X n :=
    Sigma.desc (fun a => inclusion K.obj L.obj (-(a.val:ℤ)) (n+a.val) n (by omega))
  haveI : Epi f := ⟨fun g h hgh => by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i+j=n at hij
    by_cases hi : 0 < i
    · exact (summand_zero_left K.obj L.obj i j (K.zero i hi)).eq_of_src _ _
    by_cases hj : 0 < j
    · exact (summand_zero_right K.obj L.obj i j (L.zero j hj)).eq_of_src _ _
    have hex : ∃ a : I, -(a.val:ℤ)=i ∧ n+(a.val:ℤ)=j := by
      refine ⟨⟨(-i).toNat, by change (-i).toNat < (-n).toNat+1; omega⟩, ?_, ?_⟩
      · change -(((-i).toNat:ℕ):ℤ)=i
        omega
      · change n+(((-i).toNat:ℕ):ℤ)=j
        omega
    obtain ⟨a,ha,hb⟩ := hex
    subst i
    subst j
    have he := congrArg (fun t => Sigma.ι Z a ≫ t) hgh
    dsimp [f] at he
    simp only [← Category.assoc, Sigma.ι_comp_desc] at he
    exact he⟩
  exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)

/-- Finite connective complexes are closed under the genuine tensor
product, with all degreewise finiteness and support proved. -/
def finiteTensor (K L : FiniteComplex R) : FiniteComplex R :=
  ⟨tensor K.obj L.obj,tensor_finite K L,tensor_zero K L⟩

end ComplexTensor

namespace FiniteComplex

/-- A single finite module in actual degree zero. -/
def single (M : ModuleCat.{u} R) [Module.Finite R M] : FiniteComplex R where
  obj := (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).obj M
  finite i := by
    by_cases hi : i=0
    · exact (Module.Finite.equiv_iff
        (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 M i hi).toLinearEquiv).mpr inferInstance
    · letI := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)
      infer_instance
  zero i hi := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i (by omega)

/-- A positive shift of a connective cochain complex places it in lower
cochain degrees, and preserves degreewise finiteness. -/
def shift (K : FiniteComplex R) (a : ℕ) : FiniteComplex R where
  obj := K.obj⟦(a:ℤ)⟧
  finite i := (Module.Finite.equiv_iff
    (K.obj.shiftFunctorObjXIso (a:ℤ) i (i+(a:ℤ)) rfl).toLinearEquiv).mpr inferInstance
  zero i hi := (K.zero _ (by omega)).of_iso
    (K.obj.shiftFunctorObjXIso (a:ℤ) i (i+(a:ℤ)) rfl)

end FiniteComplex

end TruthMines.Core.RingTheory.LocalHomological
