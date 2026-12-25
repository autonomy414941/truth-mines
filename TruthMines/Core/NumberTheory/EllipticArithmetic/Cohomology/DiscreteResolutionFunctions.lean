/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTwo

/-!
# Evaluation of the genuine homogeneous continuous resolution on tuples

For a discrete group, every nested function is continuous. The native
resolution identifies with functions on finite tuples, and its differential
is the alternating sum of coordinate deletions.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar ContinuousClassAdd

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Unfold the shared native tuple evaluator by one coordinate. -/
theorem resolutionEval_succ (A : TopRep.{u} k G) (n : ℕ)
    (f : resolutionX A (n+1)) (v : Fin (n+1) → G) :
    resolutionEval A (n+1) f v =
      resolutionEval A n (f (v 0)) (Fin.tail v) := rfl

theorem resolutionEval_smul (A : TopRep.{u} k G) (n : ℕ)
    (c : k) (f : resolutionX A n) (v : Fin n → G) :
    resolutionEval A n (c • f) v = c • resolutionEval A n f v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionEval_succ, resolutionEval_succ]
    exact ih _ _

/-- Evaluation commutes with the native resolution map. -/
theorem resolutionEval_map {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {A : TopRep.{u} k G} {B : TopRep.{u} k H}
    (φ : H →ₜ* G) (f : res φ A ⟶ B) (n : ℕ) (a : resolutionX A n)
    (v : Fin n → H) :
    resolutionEval B n ((resolutionMap φ f n).hom a) v =
      f.hom (resolutionEval A n a (φ ∘ v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionEval_succ, resolutionMap_succ, resolutionEval_succ]
    change resolutionEval B n ((resolutionMap φ f n).hom (a (φ (v 0))))
      (Fin.tail v) = _
    exact ih _ _

/-- Invariant native homogeneous cochains are equivariant in all tuple
coordinates simultaneously. -/
theorem invariantTupleEval_mul (A : TopRep.{u} k G) (n : ℕ)
    (f : (homogeneousCochains A).X n) (g : G) (v : Fin (n+1) → G) :
    resolutionEval A (n+1) f.val (fun i => g*v i) =
      A.ρ g (resolutionEval A (n+1) f.val v) := by
  have h := congrArg (fun z : resolutionX A (n+1) =>
    resolutionEval A (n+1) z (fun i => g*v i)) (f.prop g)
  rw [resolutionEval_action] at h
  simpa only [inv_mul_cancel_left] using h.symm

/-- Evaluation at normalized partial products in the native invariant
homogeneous cochains. -/
def resolutionToInhom (A : TopRep.{u} k G) (n : ℕ) :
    (homogeneousCochains A).X n →ₗ[k] ((Fin n → G) → A) where
  toFun f v := resolutionEval A (n+1) f.val (Fin.partialProd v)
  map_add' f g := funext (fun _v => resolutionEval_add A (n+1) f.val g.val _)
  map_smul' c f := funext (fun _v => resolutionEval_smul A (n+1) c f.val _)

/-- Simultaneous evaluation on a tuple is continuous when the group
is locally compact, using the actual compact-open function topology. -/
theorem resolutionEval_continuous [LocallyCompactSpace G]
    (A : TopRep.{u} k G) (n : ℕ) :
    Continuous (fun z : resolutionX A n × (Fin n → G) =>
      resolutionEval A n z.1 z.2) := by
  have h := continuous_eval.comp
    (((resolutionHomeomorph A n).continuous.comp continuous_fst).prodMk continuous_snd)
  change Continuous (fun z : resolutionX A n × (Fin n → G) =>
    resolutionHomeomorph A n z.1 z.2) at h
  simpa only [resolutionHomeomorph_apply] using h

section Discrete

variable [DiscreteTopology G]

/-- On a discrete group, currying an arbitrary tuple function gives a term
of the genuine iterated continuous resolution. -/
def resolutionTuplePack (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) : resolutionX A n :=
  (resolutionHomeomorph A n).symm ⟨f, continuous_of_discreteTopology⟩

@[simp] theorem resolutionEval_pack (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) (v : Fin n → G) :
    resolutionEval A n (resolutionTuplePack A n f) v = f v := by
  rw [← resolutionHomeomorph_apply]
  change (resolutionHomeomorph A n)
    ((resolutionHomeomorph A n).symm ⟨f, continuous_of_discreteTopology⟩) v = f v
  rw [Homeomorph.apply_symm_apply]
  rfl

@[simp] theorem resolutionTuplePack_eval (A : TopRep.{u} k G) (n : ℕ)
    (f : resolutionX A n) :
    resolutionTuplePack A n (resolutionEval A n f) = f := by
  apply resolutionEval_injective
  funext v
  exact resolutionEval_pack A n _ _

/-- The canonical linear identification in every resolution degree. -/
def resolutionTupleEquiv (A : TopRep.{u} k G) (n : ℕ) :
    resolutionX A n ≃ₗ[k] ((Fin n → G) → A) where
  toFun := resolutionEval A n
  invFun := resolutionTuplePack A n
  left_inv := resolutionTuplePack_eval A n
  right_inv f := funext (resolutionEval_pack A n f)
  map_add' f g := funext (resolutionEval_add A n f g)
  map_smul' c f := funext (resolutionEval_smul A n c f)

/-- In a discrete group every inhomogeneous cochain reconstructs a
genuine continuous invariant homogeneous cochain. -/
def resolutionFromInhom (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) : (homogeneousCochains A).X n := by
  let a : resolutionX A (n+1) := resolutionTuplePack A (n+1)
    (fun v => A.ρ (v 0) (f (fun i => (v i.castSucc)⁻¹ * v i.succ)))
  refine ⟨a, fun g => ?_⟩
  apply resolutionEval_injective
  funext v
  rw [resolutionEval_action]
  simp only [a, resolutionEval_pack]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  change (((A.ρ g) * (A.ρ (g⁻¹*v 0))) _) = _
  rw [← map_mul, mul_inv_cancel_left]

@[simp] theorem resolutionFromInhom_eval (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) (v : Fin (n+1) → G) :
    resolutionEval A (n+1) (resolutionFromInhom A n f).val v =
      A.ρ (v 0) (f (fun i => (v i.castSucc)⁻¹ * v i.succ)) := by
  unfold resolutionFromInhom
  change resolutionEval A (n+1) (resolutionTuplePack A (n+1)
    (fun w => A.ρ (w 0) (f (fun i => (w i.castSucc)⁻¹ * w i.succ)))) v = _
  exact resolutionEval_pack A (n+1) (fun w => A.ρ (w 0)
    (f (fun i => (w i.castSucc)⁻¹ * w i.succ))) v

/-- The normalized homogeneous-to-inhomogeneous map is a linear
equivalence in every degree for a discrete group. -/
def resolutionInhomEquiv (A : TopRep.{u} k G) (n : ℕ) :
    (homogeneousCochains A).X n ≃ₗ[k] ((Fin n → G) → A) := by
  refine { resolutionToInhom A n with
    invFun := resolutionFromInhom A n
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply resolutionEval_injective
    funext v
    rw [resolutionFromInhom_eval]
    change A.ρ (v 0) (resolutionEval A (n+1) f.val
      (Fin.partialProd (fun i => (v i.castSucc)⁻¹ * v i.succ))) = _
    have h := invariantTupleEval_mul A n f (v 0)
      (Fin.partialProd (fun i => (v i.castSucc)⁻¹ * v i.succ))
    change resolutionEval A (n+1) f.val
      (v 0 • Fin.partialProd (fun i => (v i.castSucc)⁻¹ * v i.succ)) = _ at h
    rw [Fin.partialProd_left_inv] at h
    exact h.symm
  · intro f
    funext v
    change resolutionEval A (n+1) (resolutionFromInhom A n f).val
      (Fin.partialProd v) = f v
    rw [resolutionFromInhom_eval]
    simp [Fin.partialProd_right_inv]

omit [DiscreteTopology G] in
/-- The actual native homogeneous differential becomes the usual
inhomogeneous alternating formula. -/
theorem resolutionToInhom_d (A : TopRep.{u} k G) (n : ℕ)
    (f : (homogeneousCochains A).X n) (v : Fin (n+1) → G) :
    resolutionToInhom A (n+1) ((homogeneousCochains A).d n (n+1) f) v =
      A.ρ (v 0) (resolutionToInhom A n f (fun i => v i.succ)) +
        ∑ j : Fin (n+1), (-1 : k)^((j : ℕ)+1) •
          resolutionToInhom A n f (Fin.contractNth j (·*·) v) := by
  change resolutionEval A (n+2)
    (((homogeneousCochains A).d n (n+1) f).val) (Fin.partialProd v) = _
  rw [TopRep.homogeneousCochains.d_apply]
  rw [resolutionEval_d]
  simp only [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  · have hv : Fin.partialProd v ∘ (0 : Fin (n+2)).succAbove =
        fun j => v 0 * Fin.partialProd (Fin.tail v) j := by
      funext j
      simpa only [Function.comp_apply, Fin.zero_succAbove] using
        Fin.partialProd_succ' v j
    change resolutionEval A (n+1) f.val (Fin.partialProd v ∘ (0 : Fin (n+2)).succAbove) = _
    rw [hv, invariantTupleEval_mul]
    rfl
  · apply Finset.sum_congr rfl
    intro j hj
    change (-1 : k)^((j : ℕ)+1) • resolutionEval A (n+1) f.val
      (Fin.partialProd v ∘ j.succ.succAbove) = _
    rw [← Fin.partialProd_contractNth]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] in
/-- Partial products commute with every group homomorphism. -/
theorem map_partialProd {H : Type u} [Group H] (φ : G →* H) {n : ℕ}
    (v : Fin n → G) (i : Fin (n+1)) :
    φ (Fin.partialProd v i) = Fin.partialProd (φ ∘ v) i := by
  induction i using Fin.inductionOn with
  | zero => simp
  | succ i ih =>
    rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]
    rfl

omit [DiscreteTopology G] in
/-- The evaluation equivalence commutes with the native continuous
cochain map and the ordinary inhomogeneous cochain formula. -/
theorem resolutionToInhom_map {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {A : TopRep.{u} k G} {B : TopRep.{u} k H}
    (φ : H →ₜ* G) (f : res φ A ⟶ B) (n : ℕ)
    (a : (homogeneousCochains A).X n) (v : Fin n → H) :
    resolutionToInhom B n ((ContinuousCohomology.cochainsMap φ f).f n a) v =
      f.hom (resolutionToInhom A n a (φ ∘ v)) := by
  change resolutionEval B (n+1) ((resolutionMap φ f (n+1)).hom a.val)
    (Fin.partialProd v) = _
  rw [resolutionEval_map]
  congr 2
  funext j
  exact map_partialProd (φ : H →* G) v j

end Discrete

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
