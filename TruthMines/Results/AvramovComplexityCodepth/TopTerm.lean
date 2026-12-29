module

public import TruthMines.Results.AvramovComplexityCodepth.ProductCuts
public import TruthMines.Core.RingTheory.LocalHomological.Iteration
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public noncomputable section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open TruthMines.Core.CategoryTheory
open scoped TensorProduct Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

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

/-- The top term of the total complex is the actual tensor of its two
top terms; all other coproduct summands vanish. -/
def tensorTopIso (K L : Cpx R) (a b : ℤ)
    (hK : ∀ i, a < i → IsZero (K.X i))
    (hL : ∀ i, b < i → IsZero (L.X i)) :
    (tensor K L).X (a+b) ≅ K.X a ⊗ L.X b where
  hom := componentProjection K L a b (a+b) rfl
  inv := inclusion K L a b (a+b) rfl
  hom_inv_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i+j=a+b at hij
    by_cases hi : a < i
    · exact (summand_zero_left K L i j (hK i hi)).eq_of_src _ _
    by_cases hj : b < j
    · exact (summand_zero_right K L i j (hL j hj)).eq_of_src _ _
    have hi' : i=a := by omega
    have hj' : j=b := by omega
    subst i
    subst j
    simp
  inv_hom_id := inclusion_componentProjection_self K L a b (a+b) rfl

theorem minimalComplex_koszul (G : MaximalGenerators R) : MinimalComplex G.complex.obj := by
  intro i j
  apply maximalImage_of_residueZero
  change ModuleCat.of R (ResidueField R) ◁ G.complex.obj.d i j = 0
  apply (cancel_mono (β_ (ModuleCat.of R (ResidueField R)) _).hom).1
  rw [BraidedCategory.braiding_naturality_right, zero_comp]
  have h : G.complex.obj.d i j ▷ ModuleCat.of R (ResidueField R) = 0 := extend_whiskerRight_zero G.chain (ModuleCat.of R (ResidueField R))
    G.differential_residue_zero i j
  rw [h, comp_zero]

/-- A minimal complex at its top degree has homology surjecting onto
the residue tensor of the top term. This lower bound is sufficient:
no equality assumption about lower-degree cycles is needed. -/
theorem topHomology_rank_le (T : Cpx R) (i : ℤ)
    (hT : MinimalComplex T) (hf : Module.Free R (T.X i))
    (hfin : Module.Finite R (T.X i))
    (hz : IsZero (T.X (i+1))) :
    (Module.finrank R (T.X i) : ℕ∞) ≤ Module.length R (T.homology i) := by
  let M := T.X i
  let S := maximalIdeal R • (⊤ : Submodule R M)
  let q := ModuleCat.ofHom S.mkQ
  have hq : Epi q := (ModuleCat.epi_iff_surjective q).mpr (Submodule.mkQ_surjective S)
  letI := hq
  letI : IsIso (T.iCycles i) := T.isIso_iCycles i (i+1) (by simp) (hz.eq_of_tgt _ _)
  have hd : T.d (i-1) i ≫ q=0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hT _ _ x)
  let g := (T.sc i).descHomology (T.iCycles i ≫ q) (by
    change (T.sc i).toCycles ≫ T.iCycles i ≫ q = 0
    have hp : (up ℤ).prev i=i-1 := by simp
    change T.toCycles ((up ℤ).prev i) i ≫ T.iCycles i ≫ q = 0
    rw [hp, T.toCycles_i_assoc, hd])
  have hg : T.homologyπ i ≫ g = T.iCycles i ≫ q := (T.sc i).π_descHomology _ _
  letI : Epi g := epi_of_epi_fac hg
  have hlen := Module.length_le_of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp inferInstance)
  let k := ResidueField R
  letI := hf
  letI := hfin
  let e := TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)
  have hlen' : Module.length R (M ⧸ S) = Module.finrank R M := by
    rw [← e.length_eq]
    change Module.length R (k ⊗[R] M) = _
    rw [Module.length_eq_of_surjective (R := k) residue_surjective,
      Module.length_eq_finrank, Module.finrank_baseChange]
  exact hlen'.symm ▸ hlen

theorem tailProduct_upper (X : FiniteMod R) (A : FiniteComplex R) (a : ℤ)
    (hA : ∀ i, a < i → IsZero (A.obj.X i)) (ns : List ℕ) (i : ℤ)
    (hi : a-(ns.sum:ℤ) < i) : IsZero ((tailProduct X A ns).obj.X i) := by
  induction ns generalizing A a with
  | nil => exact hA i (by simpa using hi)
  | cons n ns ih =>
    apply ih (finiteTensor (resolutionTail X n) A) (-(n:ℤ)+a)
    · exact tensor_upper_zero _ _ _ _
        (fun j hj => CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ)))
          (-(n:ℤ)) j hj) hA
    · simp only [List.sum_cons, Nat.cast_add] at hi
      omega

theorem tailProduct_topRank (X : FiniteMod R) (A : FiniteComplex R) (a : ℤ)
    (hA : ∀ i, a < i → IsZero (A.obj.X i)) (hfree : ∀ i, Module.Free R (A.obj.X i))
    (ns : List ℕ) :
    Module.finrank R ((tailProduct X A ns).obj.X (a-(ns.sum:ℤ))) =
      (ns.map X.rank).prod * Module.finrank R (A.obj.X a) := by
  induction ns generalizing A a with
  | nil =>
    simp only [tailProduct,List.sum_nil,List.map_nil,List.prod_nil,Nat.cast_zero,one_mul]
    exact congrArg (fun i : ℤ => Module.finrank R (A.obj.X i)) (sub_zero a)
  | cons n ns ih =>
    have he : a-((n::ns).sum:ℤ)=(-(n:ℤ)+a)-(ns.sum:ℤ) := by
      simp only [List.sum_cons, Nat.cast_add]; omega
    rw [he]
    change Module.finrank R ((tailProduct X (finiteTensor (resolutionTail X n) A) ns).obj.X
      ((-(n:ℤ)+a)-(ns.sum:ℤ))) = _
    rw [ih _ _ (tensor_upper_zero _ _ _ _
      (fun j hj => CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ)))
        (-(n:ℤ)) j hj) hA) (free_tensor _ _ (resolutionTail_free X n) hfree)]
    let e := tensorTopIso (resolutionTail X n).obj A.obj (-(n:ℤ)) a
      (fun j hj => CochainComplex.isZero_of_isStrictlyLE (brutalLE X.freeCpx.obj (-(n:ℤ)))
        (-(n:ℤ)) j hj) hA
    change (ns.map X.rank).prod * Module.finrank R ((tensor (resolutionTail X n).obj A.obj).X (-(n:ℤ)+a)) = _
    rw [e.toLinearEquiv.finrank_eq]
    letI := resolutionTail_free X n (-(n:ℤ))
    letI := hfree a
    change (ns.map X.rank).prod * Module.finrank R (((resolutionTail X n).obj.X (-(n:ℤ))) ⊗[R] (A.obj.X a)) = _
    rw [Module.finrank_tensorProduct]
    have hn : Module.finrank R ((resolutionTail X n).obj.X (-(n:ℤ))) = X.rank n := by
      change Module.finrank R ((brutalLE X.freeCpx.obj (-(n:ℤ))).X (-(n:ℤ))) = _
      rw [(brutalLE_XIso X.freeCpx.obj (-(n:ℤ)) (-(n:ℤ)) le_rfl).toLinearEquiv.finrank_eq,
        (X.freeCpx.termIso n).toLinearEquiv.finrank_eq]
      simp [Module.finrank_finsupp_self]
      rfl
    rw [hn]
    simp [mul_assoc, mul_left_comm]

abbrev unitFree (R : Type u) [CommRing R] := unitCpx R

theorem unit_free (i : ℤ) : Module.Free R ((unitFree R).obj.X i) := by
  by_cases h : i=0
  · subst i
    exact Module.Free.of_equiv (singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).toLinearEquiv.symm
  · exact free_of_zero _ (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of R R) i h)

theorem unit_minimal : MinimalComplex (unitFree R).obj := by
  intro i j
  have hz : (unitFree R).obj.d i j=0 := HomologicalComplex.single_obj_d _ _ _ _ _
  rw [hz]
  exact maximalImage_zero _ _

theorem initial_length_lower (G : MaximalGenerators R) (X : FiniteMod R) (ns : List ℕ) :
    ((ns.map (bettiSeq X)).prod) ≤ G.baseTheory.value (ns.sum:ℤ) (tailProduct X (unitFree R) ns) := by
  let A := tailProduct X (unitFree R) ns
  let T := tensor G.complex.obj A.obj
  let i : ℤ := -(ns.sum:ℤ)
  have hA : ∀ j, i < j → IsZero (A.obj.X j) := fun j hj =>
    tailProduct_upper X (unitFree R) 0 (unitFree R).zero ns j (by simpa [i] using hj)
  have hfree := tailProduct_free X (unitFree R) unit_free ns
  have hgt := tensorTopIso G.complex.obj A.obj 0 i G.complex.zero hA
  have hG : Module.finrank R (G.complex.obj.X 0)=1 := by
    let e := G.chain.extendXIso embeddingDownNat (show embeddingDownNat.f 0=0 from rfl) ≪≫
      (exteriorPower.zeroEquiv R (Fin G.e → R)).toModuleIso
    exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self R)
  have hrank : Module.finrank R (T.X i)= (ns.map X.rank).prod := by
    have he : T.X i ≅ G.complex.obj.X 0 ⊗ A.obj.X i := eqToIso (by rw [zero_add]) ≪≫ hgt
    rw [he.toLinearEquiv.finrank_eq]
    letI : Module.Free R (G.complex.obj.X 0) := freeComplex_term G.freeComplex 0
    letI := hfree i
    change Module.finrank R ((G.complex.obj.X 0) ⊗[R] (A.obj.X i)) = _
    rw [Module.finrank_tensorProduct, hG, one_mul]
    have h := tailProduct_topRank X (unitFree R) 0 (unitFree R).zero unit_free ns
    have h' : Module.finrank R (A.obj.X i)=(ns.map X.rank).prod * Module.finrank R ((unitFree R).obj.X 0) := by
      have hr : (0:ℤ)-(ns.sum:ℤ)=i := by dsimp [i]; omega
      rw [hr] at h
      exact h
    rw [h']
    have hu : Module.finrank R ((unitFree R).obj.X 0)=1 :=
      (singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).toLinearEquiv.finrank_eq.trans (Module.finrank_self R)
    rw [hu, mul_one]
  have h := topHomology_rank_le T i
    (minimalComplex_tensor _ _ (minimalComplex_koszul G) (tailProduct_minimal X _ unit_minimal ns))
    (free_tensor _ _ (freeComplex_term G.freeComplex) hfree i) (tensor_finite G.complex A i)
    (tensor_upper_zero _ _ 0 i G.complex.zero hA (i+1) (by omega))
  rw [hrank] at h
  have h' : (ns.map X.rank).prod ≤ (Module.length R (T.homology i)).toNat := by
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat h (G.tensor_homology_length_ne_top A i)
  change _ ≤ ((Module.length R (T.homology i)).toNat:ℝ)
  have he : (ns.map (bettiSeq X)).prod=((ns.map X.rank).prod:ℝ) := by
    simpa only [List.map_map, Function.comp_def, bettiSeq] using
      (Nat.cast_list_prod (R:=ℝ) (ns.map X.rank)).symm
  rw [he]
  exact_mod_cast h'

end TruthMines.Results.AvramovComplexityCodepth
