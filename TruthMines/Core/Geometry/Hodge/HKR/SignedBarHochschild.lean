module

public import TruthMines.Core.Geometry.Hodge.HKR.SignedBarResolution
public import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The classical signed Hochschild chain complex

Compare the scalar extension of the actual two-sided bar resolution with
the genuine coefficient tensor complexes of Weibel §9.1.1 and §9.1.3.
Evaluate the signed differential on literal tensor words; the final face
moves the last factor onto the coefficient. The comparison computes the
existing native relative Hochschild homology in every degree over a field.
-/

@[expose] public section

noncomputable section

universe u

namespace TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology HomologicalComplex
open scoped TensorProduct ChangeOfRings Simplicial
open TruthMines.Core.Geometry.Hodge.Hochschild

variable {k : Type u} [CommRing k] (B : CommAlgCat.{u} k)

section ScalarComparison

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (f : R →+* S) (g : S →+* T) {h : R →+* T} (e : g.comp f = h)

/-- Composition of native scalar extensions, with a specified composite ring map. -/
def iteratedExtensionIso (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M) ≅
      (ModuleCat.extendScalars h).obj M := by
  subst h
  exact (ModuleCat.extendScalarsComp f g).symm.app M

set_option backward.isDefEq.respectTransparency false in
theorem iteratedExtensionIso_tmul (M : ModuleCat.{u} R) (t : T) (s : S) (m : M) :
    (iteratedExtensionIso f g e M).hom (t ⊗ₜ[S,g] (s ⊗ₜ[R,f] m)) =
      (t * g s) ⊗ₜ[R,h] m := by
  subst h
  let J := (ModuleCat.extendScalarsComp f g).app M
  apply (ModuleCat.mono_iff_injective J.hom).mp (inferInstance : Mono J.hom)
  have lin : (t * g s) ⊗ₜ[R,g.comp f] m =
      (t * g s) • ((1 : T) ⊗ₜ[R,g.comp f] m :
        (ModuleCat.extendScalars (g.comp f)).obj M) := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  have tmulBalance :
      (t ⊗ₜ[S,g] (s ⊗ₜ[R,f] m) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) =
        (t * g s) • ((1 : T) ⊗ₜ[S,g] ((1 : S) ⊗ₜ[R,f] m) :
          (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) := by
    let V := (ModuleCat.extendScalars f).obj M
    let v : V := (1 : S) ⊗ₜ[R,f] m
    have hv : s • v = s ⊗ₜ[R,f] m :=
      (ModuleCat.ExtendScalars.smul_tmul (M := M) f s 1 m).trans
        (congrArg (fun x : S => x ⊗ₜ[R,f] m) (mul_one s))
    let T' := (ModuleCat.restrictScalars g).obj (ModuleCat.of T T)
    have bal : (t ⊗ₜ[S,g] (s • v) : (ModuleCat.extendScalars g).obj V) =
        (g s * t) ⊗ₜ[S,g] v := by
      have e := TensorProduct.smul_tmul (R := S) (M := T') (N := V) s
        (show T' from t) v
      exact e.symm
    calc
      _ = t ⊗ₜ[S,g] (s • v) := congrArg (fun x : V => t ⊗ₜ[S,g] x) hv.symm
      _ = (g s * t) ⊗ₜ[S,g] v := bal
      _ = (t * g s) ⊗ₜ[S,g] v :=
        congrArg (fun x : T => x ⊗ₜ[S,g] v) (mul_comm (g s) t)
      _ = _ := ((ModuleCat.ExtendScalars.smul_tmul (M := V) g (t * g s) 1 v).trans
        (congrArg (fun x : T => x ⊗ₜ[S,g] v) (mul_one (t * g s)))).symm
  have unit : J.hom ((1 : T) ⊗ₜ[R,g.comp f] m) =
      (1 : T) ⊗ₜ[S,g] ((1 : S) ⊗ₜ[R,f] m) :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m
  change J.hom (J.inv _) = J.hom _
  calc
    _ = _ := congrArg
      (fun j : (ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g).obj M ⟶
          (ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g).obj M =>
        j (t ⊗ₜ[S,g] (s ⊗ₜ[R,f] m))) J.inv_hom_id
    _ = _ := by
      rw [lin, map_smul, unit]
      exact tmulBalance

end ScalarComparison

abbrev envelopeMultiplication : (envelopeAlg B) →+* B := multiplication k B

theorem multiplication_comp_structure :
    (envelopeMultiplication B).comp (algebraMap k (envelopeAlg B)) = algebraMap k B :=
  RingHom.ext fun x => (Algebra.TensorProduct.lmul' (S := B) k).commutes x

abbrev envelopeExtension : ModuleCat.{u} (envelopeAlg B) ⥤ ModuleCat.{u} B :=
  ModuleCat.extendScalars (envelopeMultiplication B)

local instance envelopeExtensionAdditive : (envelopeExtension B).Additive :=
  (ModuleCat.extendRestrictScalarsAdj (envelopeMultiplication B)).left_adjoint_additive

abbrev scalarBarComplex : ChainComplex (ModuleCat.{u} B) ℕ :=
  ((envelopeExtension B).mapHomologicalComplex (ComplexShape.down ℕ)).obj (barComplex B)

/-- In degree n the genuine scalar extension of the bar is the usual
Hochschild chain module, with one coefficient copy and n interior copies. -/
def scalarBarLevelIso (n : ℕ) :
    (scalarBarComplex B).X n ≅ leftTensorModule B (interior B n) :=
  (envelopeExtension B).mapIso (barLevelModuleIso B n) ≪≫
    iteratedExtensionIso (algebraMap k (envelopeAlg B)) (envelopeMultiplication B)
      (multiplication_comp_structure B) (ModuleCat.of k (interior B n)) ≪≫
    (algebraTensorModuleIso B (interior B n)).toModuleIso

/-- Tensor word in the actual interior tensor algebra. -/
def interiorWord (n : ℕ) (a : Fin n → B) : interior B n :=
  ∏ j, (Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) ⟨j⟩).hom (a j)

/-- Word in degree n of the two-sided bar, with both endpoints present. -/
def barWord (n : ℕ) (a : Fin (n + 2) → B) : (barAlgebra B).obj (op ⦋n⦌) :=
  ∏ j, (barFactor B (op ⦋n⦌) ⟨j⟩).hom (a j)

/-- Word in the classical Hochschild chain module, with coefficient slot 0. -/
def hochschildWord (n : ℕ) (a : Fin (n + 1) → B) : leftTensorModule B (interior B n) :=
  a 0 ⊗ₜ[k] interiorWord B n (fun j => a j.succ)

def collapseEndpoints (n : ℕ) (a : Fin (n + 2) → B) : Fin (n + 1) → B :=
  Fin.cons (a 0 * a (Fin.last (n + 1))) (fun j => a j.succ.castSucc)

theorem interior_comp_levelTensorIso (n : ℕ) :
    interiorApp B n ≫ (levelTensorIso B n).hom =
      (CommAlgCat.binaryCofan (envelopeAlg B) (interior B n)).inr :=
  (levelCofanIsColimit B n).comp_coconePointUniqueUpToIso_hom _ ⟨WalkingPair.right⟩

set_option backward.isDefEq.respectTransparency false in
theorem levelTensorIso_barWord (n : ℕ) (a : Fin (n + 2) → B) :
    (levelTensorIso B n).hom.hom (barWord B n a) =
      (a 0 ⊗ₜ[k] a (Fin.last (n + 1))) ⊗ₜ[k]
        interiorWord B n (fun j => a j.succ.castSucc) := by
  let P := levelTensorIso B n
  let C := CommAlgCat.binaryCofan (envelopeAlg B) (interior B n)
  have first : barFactor B (op ⦋n⦌) (firstIndex _) ≫ P.hom =
      (CommAlgCat.binaryCofan B B).inl ≫ C.inl := by
    rw [← endpointApp_inl, Category.assoc, endpoint_comp_levelTensorIso]
  have last : barFactor B (op ⦋n⦌) (lastIndex _) ≫ P.hom =
      (CommAlgCat.binaryCofan B B).inr ≫ C.inl := by
    rw [← endpointApp_inr, Category.assoc, endpoint_comp_levelTensorIso]
  have inside (j : Fin n) :
      barFactor B (op ⦋n⦌) (interiorIndex n ⟨j⟩) ≫ P.hom =
        Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) ⟨j⟩ ≫ C.inr := by
    rw [← interiorApp_factor, Category.assoc, interior_comp_levelTensorIso]
  have evalFirst : P.hom.hom ((barFactor B (op ⦋n⦌) (firstIndex _)).hom (a 0)) =
      C.inl.hom (a 0 ⊗ₜ[k] (1 : B)) :=
    congrArg (fun f : B ⟶ C.pt => f.hom (a 0)) first
  have evalLast : P.hom.hom ((barFactor B (op ⦋n⦌) (lastIndex _)).hom (a (Fin.last (n+1)))) =
      C.inl.hom ((1 : B) ⊗ₜ[k] a (Fin.last (n+1))) :=
    congrArg (fun f : B ⟶ C.pt => f.hom (a (Fin.last (n+1)))) last
  have evalInside (j : Fin n) :
      P.hom.hom ((barFactor B (op ⦋n⦌) (interiorIndex n ⟨j⟩)).hom (a j.succ.castSucc)) =
        C.inr.hom ((Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) ⟨j⟩).hom
          (a j.succ.castSucc)) :=
    congrArg (fun f : B ⟶ C.pt => f.hom (a j.succ.castSucc)) (inside j)
  change P.hom.hom (∏ j : Fin (n+2), (barFactor B (op ⦋n⦌) ⟨j⟩).hom (a j)) = _
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_castSucc]
  simp only [map_mul, map_prod]
  have commIndex (j : Fin n) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
  have lastIndexEq : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
  simp_rw [commIndex, lastIndexEq]
  change P.hom.hom ((barFactor B _ (firstIndex _)).hom (a 0)) *
    ((∏ j : Fin n, P.hom.hom ((barFactor B _ (interiorIndex n ⟨j⟩)).hom
      (a j.succ.castSucc))) *
      P.hom.hom ((barFactor B _ (lastIndex _)).hom (a (Fin.last (n+1))))) = _
  simp only [evalFirst, evalLast, evalInside, ← mul_assoc]
  rw [← map_prod C.inr.hom, mul_right_comm, ← map_mul]
  let p : envelopeAlg B := (a 0 ⊗ₜ[k] (1 : B)) * ((1 : B) ⊗ₜ[k] a (Fin.last (n+1)))
  change (p ⊗ₜ[k] (1 : interior B n)) *
      ((1 : envelopeAlg B) ⊗ₜ[k] interiorWord B n (fun j => a j.succ.castSucc)) = _
  have ep : p = (show envelopeAlg B from a 0 ⊗ₜ[k] a (Fin.last (n+1))) :=
    (Algebra.TensorProduct.tmul_mul_tmul (a 0) (1 : B) (1 : B) (a (Fin.last (n+1)))).trans
      (by simp)
  rw [ep]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

set_option backward.isDefEq.respectTransparency false in
theorem barLevelModuleIso_word (n : ℕ) (a : Fin (n + 2) → B) :
    (barLevelModuleIso B n).hom (barWord B n a) =
      (show envelopeAlg B from a 0 ⊗ₜ[k] a (Fin.last (n + 1))) ⊗ₜ[k,algebraMap k (envelopeAlg B)]
        interiorWord B n (fun j => a j.succ.castSucc) := by
  let e := algebraTensorModuleIso (envelopeAlg B) (interior B n)
  apply e.injective
  change e (e.symm ((levelTensorIso B n).hom.hom (barWord B n a))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (levelTensorIso_barWord B n a).trans
    (algebraTensorModuleIso_tmul (envelopeAlg B) (interior B n)
      (a 0 ⊗ₜ[k] a (Fin.last (n + 1))) _).symm

set_option backward.isDefEq.respectTransparency false in
theorem scalarBarLevelIso_word (n : ℕ) (a : Fin (n + 2) → B) :
    (scalarBarLevelIso B n).hom ((1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B]
      (show (barComplex B).X n from barWord B n a)) =
      hochschildWord B n (collapseEndpoints B n a) := by
  let e := algebraTensorModuleIso B (interior B n)
  let j := iteratedExtensionIso (algebraMap k (envelopeAlg B)) (envelopeMultiplication B)
    (multiplication_comp_structure B) (ModuleCat.of k (interior B n))
  let s : envelopeAlg B := a 0 ⊗ₜ[k] a (Fin.last (n+1))
  let v := interiorWord B n (fun j => a j.succ.castSucc)
  change e (j.hom ((envelopeExtension B).map (barLevelModuleIso B n).hom
    ((1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B] (show (barComplex B).X n from barWord B n a)))) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  calc
    _ = e (j.hom ((1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B]
        (s ⊗ₜ[k,algebraMap k (envelopeAlg B)] v))) :=
      congrArg (fun x : extendedModule (envelopeAlg B) (interior B n) =>
        e (j.hom ((1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B] x)))
        (barLevelModuleIso_word B n a)
    _ = e ((1 * envelopeMultiplication B s) ⊗ₜ[k,algebraMap k B] v) :=
      congrArg e (iteratedExtensionIso_tmul (algebraMap k (envelopeAlg B))
        (envelopeMultiplication B) (multiplication_comp_structure B) (ModuleCat.of k (interior B n))
        1 s v)
    _ = (1 * envelopeMultiplication B s) ⊗ₜ[k] v :=
      algebraTensorModuleIso_tmul B (interior B n) _ v
    _ = _ := by
      change (1 * (Algebra.TensorProduct.lmul' (S := B) k)
        (a 0 ⊗ₜ[k] a (Fin.last (n+1)))) ⊗ₜ[k] v = _
      rw [one_mul, Algebra.TensorProduct.lmul'_apply_tmul]
      rfl


/-- Omitting the (i+1)-st source factor splits the face-index fold. -/
theorem cut_delta_succAbove (n : ℕ) (i j : Fin (n + 2)) :
    cut (SimplexCategory.δ i).toOrderHom (i.succ.succAbove j) = j := by
  apply Fin.ext
  by_cases h : j.val ≤ i.val
  · rw [Fin.succAbove_of_castSucc_lt i.succ j (by exact Nat.lt_succ_of_le h)]
    rw [cut_delta_val]
    exact ite_eq_left h
  · rw [Fin.succAbove_of_le_castSucc i.succ j (by exact Nat.succ_le_of_lt (Nat.lt_of_not_ge h))]
    rw [cut_delta_val]
    rw [ite_eq_right (show ¬ j.succ.val ≤ i.val from fun e =>
      h (Nat.le_trans (Nat.le_succ j.val) e))]
    exact Nat.add_sub_cancel _ _

theorem cut_delta_hit (n : ℕ) (i : Fin (n + 2)) :
    cut (SimplexCategory.δ i).toOrderHom i.succ = i := by
  apply Fin.ext
  rw [cut_delta_val]
  rw [ite_eq_right (show ¬ i.succ.val ≤ i.val by exact Nat.not_succ_le_self _)]
  exact Nat.add_sub_cancel _ _

abbrev barFace (n : ℕ) (i : Fin (n + 2)) : (barComplex B).X (n + 1) ⟶ (barComplex B).X n :=
  (barBimoduleAugmented B).left.map (SimplexCategory.δ i).op

set_option backward.isDefEq.respectTransparency false in
/-- Before identifying the two endpoints with the coefficient algebra,
each bar face multiplies exactly the two adjacent tensor factors. -/
theorem barFace_word (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 3) → B) :
    barFace B n i (barWord B (n + 1) a) =
      barWord B n (Fin.contractNth i.castSucc (· * ·) a) := by
  let f := (barAlgebra B).map (SimplexCategory.δ i).op
  let F (j : Fin (n + 2)) := (barFactor B (op ⦋n⦌) ⟨j⟩).hom
  have onFactor (j : Fin (n + 3)) :
      f.hom ((barFactor B (op ⦋n+1⦌) ⟨j⟩).hom (a j)) =
        F (cut (SimplexCategory.δ i).toOrderHom j) (a j) :=
    congrArg (fun m : B ⟶ (barAlgebra B).obj (op ⦋n⦌) => m.hom (a j))
      (barFactor_map B (SimplexCategory.δ i).op ⟨j⟩)
  change f.hom (∏ j : Fin (n+3), (barFactor B (op ⦋n+1⦌) ⟨j⟩).hom (a j)) =
    ∏ j, F j (Fin.contractNth i.castSucc (· * ·) a j)
  rw [map_prod]
  simp_rw [onFactor]
  rw [Fin.prod_univ_succAbove (fun j : Fin (n+3) =>
    F (cut (SimplexCategory.δ i).toOrderHom j) (a j)) i.succ]
  rw [Fin.prod_univ_succAbove (fun j : Fin (n+2) =>
    F j (Fin.contractNth i.castSucc (· * ·) a j)) i]
  simp_rw [cut_delta_hit, cut_delta_succAbove]
  rw [Fin.prod_univ_succAbove (fun j : Fin (n+2) => F j (a (i.succ.succAbove j))) i]
  rw [Fin.succAbove_of_castSucc_lt i.succ i (by exact Nat.lt_succ_self _)]
  rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, map_mul, ← mul_assoc,
    mul_comm (F i (a i.succ)) (F i (a i.castSucc))]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  let r := i.succAbove j
  change F r (a (i.succ.succAbove r)) = F r (Fin.contractNth i.castSucc (· * ·) a r)
  rcases lt_trichotomy r.val i.val with (hlt | heq | hgt)
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt,
      Fin.succAbove_of_castSucc_lt i.succ r (by exact Nat.lt_succ_of_lt hlt)]
  · exact (Fin.succAbove_ne i j (Fin.ext heq)).elim
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt,
      Fin.succAbove_of_le_castSucc i.succ r (by exact Nat.succ_le_of_lt hgt)]

def cyclicFaceWord (n : ℕ) (a : Fin (n + 2) → B) : Fin (n + 1) → B :=
  Fin.cons (a (Fin.last (n + 1)) * a 0) (fun j => a j.succ.castSucc)

/-- The standard Hochschild faces: all adjacent products followed by
the cyclic product of the last factor with the coefficient. -/
def standardFaceWord (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 2) → B) : Fin (n + 1) → B :=
  Fin.lastCases (cyclicFaceWord B n a)
    (fun j => Fin.contractNth j.castSucc (· * ·) a) i

theorem contractNth_snoc_castSucc (n : ℕ) (i j : Fin (n + 1)) (a : Fin (n + 2) → B) :
    Fin.contractNth i.castSucc.castSucc (· * ·) (Fin.snoc a (1 : B)) j.castSucc =
      Fin.contractNth i.castSucc (· * ·) a j := by
  have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
  simp only [Fin.contractNth, Fin.val_castSucc, hj, Fin.snoc_castSucc]

theorem contractNth_snoc_last_of_castSucc (n : ℕ) (i : Fin (n + 1)) (a : Fin (n + 2) → B) :
    Fin.contractNth i.castSucc.castSucc (· * ·) (Fin.snoc a (1 : B)) (Fin.last (n+1)) = 1 := by
  rw [Fin.contractNth_apply_of_gt _ _ _ _ (by exact i.isLt)]
  exact Fin.snoc_last _ _

theorem contractNth_snoc_at_last (n : ℕ) (a : Fin (n + 2) → B) :
    Fin.contractNth (Fin.last (n+1)).castSucc (· * ·) (Fin.snoc a (1 : B)) = a := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.snoc_castSucc]
    rw [show (Fin.last (n+1)).succ = Fin.last (n+2) from Fin.ext rfl, Fin.snoc_last, mul_one]
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by exact i.isLt), Fin.snoc_castSucc]

theorem collapse_snoc (n : ℕ) (a : Fin (n + 1) → B) :
    collapseEndpoints B n (Fin.snoc a (1 : B)) = a := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [collapseEndpoints, Fin.cons_zero, Fin.snoc_apply_zero, Fin.snoc_last, mul_one]
  · rw [collapseEndpoints, Fin.cons_succ, Fin.snoc_castSucc]

/-- Folding the extra trailing unit before identifying the endpoints
produces the classical cyclic face, rather than a last adjacent face in
the coefficient tensor alone. -/
theorem collapse_bar_face (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 2) → B) :
    collapseEndpoints B n (Fin.contractNth i.castSucc (· * ·) (Fin.snoc a (1 : B))) =
      standardFaceWord B n i a := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [contractNth_snoc_at_last, standardFaceWord, Fin.lastCases_last]
    simp only [collapseEndpoints, cyclicFaceWord, mul_comm (a 0)]
  · rw [standardFaceWord, Fin.lastCases_castSucc]
    funext r
    refine Fin.cases ?_ (fun j' => ?_) r
    · rw [collapseEndpoints, Fin.cons_zero, contractNth_snoc_last_of_castSucc, mul_one]
      exact contractNth_snoc_castSucc B n j 0 a
    · rw [collapseEndpoints, Fin.cons_succ, contractNth_snoc_castSucc]

/-- Chain differential expressed on the classical tensor modules. -/
def classicalD (n : ℕ) : leftTensorModule B (interior B (n+1)) ⟶ leftTensorModule B (interior B n) :=
  (scalarBarLevelIso B (n+1)).inv ≫ (scalarBarComplex B).d (n+1) n ≫
    (scalarBarLevelIso B n).hom

/-- The genuine chain complex of classical Hochschild tensors. -/
def classicalHochschildComplex : ChainComplex (ModuleCat.{u} B) ℕ :=
  ChainComplex.of (fun n => leftTensorModule B (interior B n)) (classicalD B) (fun n => by
    simp only [classicalD, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((scalarBarComplex B).d (n+2) (n+1)),
      HomologicalComplex.d_comp_d, zero_comp, comp_zero])

/-- Chain-level comparison with the extension of the genuine two-sided bar. -/
def scalarBarClassicalIso : scalarBarComplex B ≅ classicalHochschildComplex B :=
  HomologicalComplex.Hom.isoOfComponents (scalarBarLevelIso B) (fun i j h => by
    change j + 1 = i at h
    subst i
    simp only [classicalHochschildComplex, ChainComplex.of_d, classicalD, Iso.hom_inv_id_assoc])

set_option backward.isDefEq.respectTransparency false in
theorem scalarFace_word (n : ℕ) (i : Fin (n+2)) (a : Fin (n+2) → B) :
    (scalarBarLevelIso B n).hom ((envelopeExtension B).map (barFace B n i)
        ((scalarBarLevelIso B (n+1)).inv (hochschildWord B (n+1) a))) =
      hochschildWord B n (standardFaceWord B n i a) := by
  let e := scalarBarLevelIso B (n+1)
  let w : (scalarBarComplex B).X (n+1) :=
    (1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B]
      (show (barComplex B).X (n+1) from barWord B (n+1) (Fin.snoc a 1))
  have hw : e.hom w = hochschildWord B (n+1) a :=
    (scalarBarLevelIso_word B (n+1) (Fin.snoc a 1)).trans
      (congrArg (hochschildWord B (n+1)) (collapse_snoc B (n+1) a))
  change (scalarBarLevelIso B n).hom ((envelopeExtension B).map (barFace B n i)
        (e.inv (hochschildWord B (n+1) a))) = _
  rw [← hw]
  have he : e.inv (e.hom w) = w := congrArg
    (fun f : (scalarBarComplex B).X (n+1) ⟶ (scalarBarComplex B).X (n+1) => f w) e.hom_inv_id
  rw [he]
  change (scalarBarLevelIso B n).hom ((envelopeExtension B).map (barFace B n i)
    ((1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B] (show (barComplex B).X (n+1) from
      barWord B (n+1) (Fin.snoc a 1)))) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  exact (congrArg (fun x : (barComplex B).X n =>
    (scalarBarLevelIso B n).hom ((1 : B) ⊗ₜ[envelopeAlg B,envelopeMultiplication B] x))
    (barFace_word B n i (Fin.snoc a 1))).trans
      ((scalarBarLevelIso_word B n _).trans
        (congrArg (hochschildWord B n) (collapse_bar_face B n i a)))

set_option backward.isDefEq.respectTransparency false in
/-- The differential is the signed Hochschild sum on pure tensor words,
including the cyclic final face with sign (-1)^(n+1). -/
theorem classicalHochschild_d_word (n : ℕ) (a : Fin (n + 2) → B) :
    (classicalHochschildComplex B).d (n + 1) n (hochschildWord B (n + 1) a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildWord B n (standardFaceWord B n i a) := by
  change (ChainComplex.of.d (fun j => leftTensorModule B (interior B j))
    (classicalD B) (n+1) n) (hochschildWord B (n+1) a) = _
  rw [ChainComplex.of_d]
  unfold classicalD
  change (scalarBarLevelIso B n).hom ((envelopeExtension B).map
    ((barComplex B).d (n+1) n) ((scalarBarLevelIso B (n+1)).inv
      (hochschildWord B (n+1) a))) = _
  have ds : (barComplex B).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • barFace B n i :=
    AlternatingFaceMapComplex.obj_d_eq _ n
  rw [ds]
  simp only [Functor.map_sum, Functor.map_zsmul]
  change (scalarBarLevelIso B n).hom.hom
      ((∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • ((envelopeExtension B).map (barFace B n i))).hom
        ((scalarBarLevelIso B (n+1)).inv (hochschildWord B (n+1) a))) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl (fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (scalarFace_word B n i a))

/-- Weibel's ordinary signed Hochschild chain complex computes native
relative Hochschild homology in every degree over a field. -/
def classicalHochschildHomology {K : Type u} [Field K] (A : CommAlgCat.{u} K) (n : ℕ) :
    relative K A n ≅ (classicalHochschildComplex A).homology n :=
  signedBarHomology A n ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).mapIso (scalarBarClassicalIso A)


open PiTensorProduct

/-- The native finite tensor product of the interior factors. -/
abbrev interiorPiAlg (n : ℕ) : CommAlgCat.{u} k :=
  CommAlgCat.of k (⨂[k] _ : Fin n, B)

def interiorToPi (n : ℕ) : interior B n ⟶ interiorPiAlg B n :=
  Limits.Sigma.desc (fun j : ULift.{u} (Fin n) =>
    CommAlgCat.ofHom (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => B) j.down))

def interiorMultilinear (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => B) (interior B n) :=
  (MultilinearMap.mkPiAlgebra k (Fin n) (interior B n)).compLinearMap (fun j =>
    (Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) ⟨j⟩).hom.toLinearMap)

theorem interiorMultilinear_apply (n : ℕ) (a : Fin n → B) :
    interiorMultilinear B n a = interiorWord B n a := rfl

def interiorFromPi (n : ℕ) : interiorPiAlg B n ⟶ interior B n :=
  CommAlgCat.ofHom (PiTensorProduct.liftAlgHom (interiorMultilinear B n)
    (by
      change interiorWord B n (1 : Fin n → B) = 1
      simp only [interiorWord, Pi.one_apply, map_one, Finset.prod_const_one])
    (by
      intro x y
      change interiorWord B n (x * y) = interiorWord B n x * interiorWord B n y
      simp only [interiorWord, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]))

theorem interiorFromPi_tprod (n : ℕ) (a : Fin n → B) :
    (interiorFromPi B n).hom (PiTensorProduct.tprod k a) = interiorWord B n a := by
  exact (PiTensorProduct.lift.tprod _).trans (interiorMultilinear_apply B n a)

theorem interiorFromPi_single (n : ℕ) (j : Fin n) (a : B) :
    (interiorFromPi B n).hom (PiTensorProduct.singleAlgHom j a) =
      (Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) ⟨j⟩).hom a := by
  rw [PiTensorProduct.singleAlgHom_apply, interiorFromPi_tprod, interiorWord]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.mulSingle_eq_of_ne h]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem interiorToPi_single (n : ℕ) (j : Fin n) (a : B) :
    (interiorToPi B n).hom ((Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) ⟨j⟩).hom a) =
      PiTensorProduct.singleAlgHom j a :=
  congrArg (fun m : B ⟶ interiorPiAlg B n => m.hom a)
    (Limits.Sigma.ι_comp_desc (fun j' : ULift.{u} (Fin n) =>
      CommAlgCat.ofHom (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => B) j'.down))
      (ULift.up j))

set_option backward.isDefEq.respectTransparency false in
/-- Coproduct indexing in the resolution agrees with the ordinary
iterated tensor product and its genuine multilinear words. -/
def interiorPiIso (n : ℕ) : interior B n ≅ interiorPiAlg B n where
  hom := interiorToPi B n
  inv := interiorFromPi B n
  hom_inv_id := by
    exact Limits.Sigma.hom_ext _ _ (fun j => by
      apply CommAlgCat.hom_ext
      ext a
      change (interiorFromPi B n).hom ((interiorToPi B n).hom
        ((Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) j).hom a)) =
          (Limits.Sigma.ι (fun _ : ULift.{u} (Fin n) => B) j).hom a
      cases j
      rw [interiorToPi_single, interiorFromPi_single])
  inv_hom_id := by
    apply CommAlgCat.hom_ext
    apply PiTensorProduct.algHom_ext
    intro j
    ext a
    change (interiorToPi B n).hom ((interiorFromPi B n).hom
      (PiTensorProduct.singleAlgHom j a)) = PiTensorProduct.singleAlgHom j a
    rw [interiorFromPi_single, interiorToPi_single]

theorem interiorPiIso_word (n : ℕ) (a : Fin n → B) :
    (interiorPiIso B n).hom.hom (interiorWord B n a) = PiTensorProduct.tprod k a :=
  (congrArg (interiorPiIso B n).hom.hom (interiorFromPi_tprod B n a).symm).trans
    (congrArg (fun f : interiorPiAlg B n ⟶ interiorPiAlg B n => f.hom (PiTensorProduct.tprod k a))
      (interiorPiIso B n).inv_hom_id)


abbrev algebraGroundModule : CommAlgCat.{u} k ⥤ ModuleCat.{u} k :=
  forget₂ (CommAlgCat k) (AlgCat k) ⋙ forget₂ (AlgCat k) (ModuleCat.{u} k)

/-- The degree of the classical complex is the literal tensor of the
coefficient with the native finite Pi tensor of the other factors. -/
def classicalPiLevelIso (n : ℕ) :
    (classicalHochschildComplex B).X n ≅ leftTensorModule B (interiorPiAlg B n) :=
  (algebraTensorModuleIso B (interior B n)).symm.toModuleIso ≪≫
    (ModuleCat.extendScalars (algebraMap k B)).mapIso
      ((algebraGroundModule (k := k)).mapIso (interiorPiIso B n)) ≪≫
    (algebraTensorModuleIso B (interiorPiAlg B n)).toModuleIso

set_option backward.isDefEq.respectTransparency false in
theorem classicalPiLevelIso_word (n : ℕ) (a : Fin (n + 1) → B) :
    (classicalPiLevelIso B n).hom (hochschildWord B n a) =
      a 0 ⊗ₜ[k] (show interiorPiAlg B n from PiTensorProduct.tprod k (fun j => a j.succ)) := by
  let e := algebraTensorModuleIso B (interior B n)
  let e' := algebraTensorModuleIso B (interiorPiAlg B n)
  let i := (algebraGroundModule (k := k)).mapIso (interiorPiIso B n)
  let w := interiorWord B n (fun j => a j.succ)
  let w' : interiorPiAlg B n := PiTensorProduct.tprod k (fun j => a j.succ)
  have w₁ : e.symm (hochschildWord B n a) = a 0 ⊗ₜ[k,algebraMap k B] w :=
    e.symm_apply_eq.mpr (algebraTensorModuleIso_tmul B (interior B n) _ w).symm
  have w₂ : i.hom w = w' := interiorPiIso_word B n (fun j => a j.succ)
  change e' ((ModuleCat.extendScalars (algebraMap k B)).map i.hom
    (e.symm (hochschildWord B n a))) = _
  rw [w₁, ModuleCat.ExtendScalars.map_tmul, w₂]
  exact algebraTensorModuleIso_tmul B (interiorPiAlg B n) _ w'

set_option backward.isDefEq.respectTransparency false in
/-- The usual coefficient tensor pure words determine every map out of
a classical Hochschild chain module. -/
theorem classicalHochschild_word_ext (n : ℕ) {M : ModuleCat.{u} B}
    {f g : (classicalHochschildComplex B).X n ⟶ M}
    (h : ∀ a : Fin (n + 1) → B, f (hochschildWord B n a) = g (hochschildWord B n a)) : f = g := by
  let P := interiorPiAlg B n
  let T := ModuleCat.of k P
  let j := classicalPiLevelIso B n
  let e := (algebraTensorModuleIso B P)
  let q : (ModuleCat.extendScalars (algebraMap k B)).obj T ≅ (classicalHochschildComplex B).X n :=
    e.toModuleIso ≪≫ j.symm
  have hword (a : Fin n → B) :
      q.hom ((1 : B) ⊗ₜ[k,algebraMap k B] (show T from PiTensorProduct.tprod k a)) =
        hochschildWord B n (Fin.cons 1 a) := by
    change j.toLinearEquiv.symm (e ((1 : B) ⊗ₜ[k,algebraMap k B]
      (show P from PiTensorProduct.tprod k a))) = _
    refine j.toLinearEquiv.symm_apply_eq.mpr ?_
    exact (algebraTensorModuleIso_tmul B P 1 (PiTensorProduct.tprod k a)).trans
      (classicalPiLevelIso_word B n (Fin.cons 1 a)).symm
  apply (cancel_epi q.hom).1
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap k B)
  apply (adj.homEquiv T M).injective
  apply ModuleCat.hom_ext
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  change (adj.homEquiv T M (q.hom ≫ f)) (PiTensorProduct.tprod k a) =
    (adj.homEquiv T M (q.hom ≫ g)) (PiTensorProduct.tprod k a)
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change f (q.hom ((1 : B) ⊗ₜ[k,algebraMap k B] (show T from PiTensorProduct.tprod k a))) =
    g (q.hom ((1 : B) ⊗ₜ[k,algebraMap k B] (show T from PiTensorProduct.tprod k a)))
  rw [hword]
  exact h _

set_option backward.isDefEq.respectTransparency false in
/-- On literal tensors in the native finite tensor power the differential is
the full alternating sum, with the last factor acting on the coefficient. -/
theorem classicalHochschild_d_tprod (n : ℕ) (a : Fin (n + 2) → B) :
    (classicalPiLevelIso B n).hom
      ((classicalHochschildComplex B).d (n + 1) n ((classicalPiLevelIso B (n + 1)).inv
        (a 0 ⊗ₜ[k] (show interiorPiAlg B (n + 1) from PiTensorProduct.tprod k (fun j => a j.succ))))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((standardFaceWord B n i a) 0 ⊗ₜ[k]
          (show interiorPiAlg B n from PiTensorProduct.tprod k (fun j => standardFaceWord B n i a j.succ))
          : leftTensorModule B (interiorPiAlg B n)) := by
  let e := classicalPiLevelIso B (n + 1)
  have h : e.inv
      (a 0 ⊗ₜ[k] (show interiorPiAlg B (n + 1) from PiTensorProduct.tprod k (fun j => a j.succ))) =
        hochschildWord B (n + 1) a :=
    e.toLinearEquiv.symm_apply_eq.mpr (classicalPiLevelIso_word B (n + 1) a).symm
  change (classicalPiLevelIso B n).hom ((classicalHochschildComplex B).d (n + 1) n
    (e.inv (a 0 ⊗ₜ[k] (show interiorPiAlg B (n + 1) from PiTensorProduct.tprod k (fun j => a j.succ))))) = _
  rw [h, classicalHochschild_d_word]
  change (classicalPiLevelIso B n).hom.hom (∑ i : Fin (n + 2),
    (-1 : ℤ) ^ (i : ℕ) • hochschildWord B n (standardFaceWord B n i a)) = _
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (classicalPiLevelIso_word B n (standardFaceWord B n i a))

end TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
