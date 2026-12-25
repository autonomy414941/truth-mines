/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Evaluation of the genuine homogeneous continuous resolution on tuples

For a discrete group, every nested function is continuous. The native
resolution identifies with functions on finite tuples, and its differential
is the alternating sum of coordinate deletions.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Evaluation of an iterated continuous function on a tuple. -/
def resolutionTupleEval (A : TopRep.{u} k G) :
    (n : ℕ) → resolutionX A n → (Fin n → G) → A
  | 0, f, _ => f
  | n+1, f, v => resolutionTupleEval A n (f (v 0)) (Fin.tail v)

@[simp] theorem resolutionTupleEval_zero (A : TopRep.{u} k G)
    (a : A) (v : Fin 0 → G) :
    resolutionTupleEval A 0 a v = a := rfl

@[simp] theorem resolutionTupleEval_succ (A : TopRep.{u} k G) (n : ℕ)
    (f : resolutionX A (n+1)) (v : Fin (n+1) → G) :
    resolutionTupleEval A (n+1) f v =
      resolutionTupleEval A n (f (v 0)) (Fin.tail v) := rfl

theorem resolutionTupleEval_injective (A : TopRep.{u} k G) (n : ℕ) :
    Function.Injective (resolutionTupleEval A n) := by
  induction n with
  | zero =>
    intro f g h
    exact congrFun h (fun i => Fin.elim0 i)
  | succ n ih =>
    intro f g h
    apply ContinuousMap.ext
    intro x
    apply ih
    funext v
    simpa only [resolutionTupleEval_succ, Fin.cons_zero, Fin.tail_cons] using
      congrFun h (Fin.cons x v)

theorem resolutionTupleEval_add (A : TopRep.{u} k G) (n : ℕ)
    (f g : resolutionX A n) (v : Fin n → G) :
    resolutionTupleEval A n (f+g) v =
      resolutionTupleEval A n f v + resolutionTupleEval A n g v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionTupleEval_succ, resolutionTupleEval_succ, resolutionTupleEval_succ]
    exact ih _ _ _

theorem resolutionTupleEval_smul (A : TopRep.{u} k G) (n : ℕ)
    (c : k) (f : resolutionX A n) (v : Fin n → G) :
    resolutionTupleEval A n (c • f) v = c • resolutionTupleEval A n f v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionTupleEval_succ, resolutionTupleEval_succ]
    exact ih _ _

theorem resolutionTupleEval_action (A : TopRep.{u} k G) (n : ℕ)
    (g : G) (f : resolutionX A n) (v : Fin n → G) :
    resolutionTupleEval A n ((resolutionX A n).ρ g f) v =
      A.ρ g (resolutionTupleEval A n f (fun i => g⁻¹ * v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionTupleEval_succ, resolutionTupleEval_succ]
    change resolutionTupleEval A n ((resolutionX A n).ρ g (f (g⁻¹*v 0)))
      (Fin.tail v) = _
    exact ih _ _

/-- The recursive differential in the actual homogeneous resolution
is the alternating deletion operator in tuple coordinates. -/
theorem resolutionTupleEval_d (A : TopRep.{u} k G) (n : ℕ)
    (f : resolutionX A n) (v : Fin (n+1) → G) :
    resolutionTupleEval A (n+1) ((d A n).hom f) v =
      ∑ i : Fin (n+1), (-1 : k)^(i : ℕ) •
        resolutionTupleEval A n f (v ∘ i.succAbove) := by
  induction n with
  | zero =>
    simp [d_zero]
  | succ n ih =>
    rw [resolutionTupleEval_succ, hom_d_succ]
    change resolutionTupleEval A (n+1) (f - (d A n).hom (f (v 0)))
      (Fin.tail v) = _
    rw [sub_eq_add_neg, resolutionTupleEval_add, ← neg_one_smul k, resolutionTupleEval_smul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have h0 : v ∘ (0 : Fin (n+2)).succAbove = Fin.tail v := by
      funext i
      simp [Fin.tail]
    rw [h0, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, Fin.val_succ, pow_succ, mul_comm (-1 : k),
      resolutionTupleEval_succ]
    have hv : v ∘ i.succ.succAbove =
        Fin.cons (v 0) ((Fin.tail v) ∘ i.succAbove) := by
      rw [← Fin.cons_self_tail v, Fin.cons_comp_succ_succAbove]
      rfl
    rw [hv, Fin.cons_zero, Fin.tail_cons]

/-- Evaluation commutes with the native resolution map. -/
theorem resolutionTupleEval_map {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {A : TopRep.{u} k G} {B : TopRep.{u} k H}
    (φ : H →ₜ* G) (f : res φ A ⟶ B) (n : ℕ) (a : resolutionX A n)
    (v : Fin n → H) :
    resolutionTupleEval B n ((resolutionMap φ f n).hom a) v =
      f.hom (resolutionTupleEval A n a (φ ∘ v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionTupleEval_succ, resolutionMap_succ, resolutionTupleEval_succ]
    change resolutionTupleEval B n ((resolutionMap φ f n).hom (a (φ (v 0))))
      (Fin.tail v) = _
    exact ih _ _

/-- Invariant native homogeneous cochains are equivariant in all tuple
coordinates simultaneously. -/
theorem invariantTupleEval_mul (A : TopRep.{u} k G) (n : ℕ)
    (f : (homogeneousCochains A).X n) (g : G) (v : Fin (n+1) → G) :
    resolutionTupleEval A (n+1) f.val (fun i => g*v i) =
      A.ρ g (resolutionTupleEval A (n+1) f.val v) := by
  have h := congrArg (fun z : resolutionX A (n+1) =>
    resolutionTupleEval A (n+1) z (fun i => g*v i)) (f.prop g)
  rw [resolutionTupleEval_action] at h
  simpa only [inv_mul_cancel_left] using h.symm

/-- Evaluation at normalized partial products in the native invariant
homogeneous cochains. -/
def resolutionToInhom (A : TopRep.{u} k G) (n : ℕ) :
    (homogeneousCochains A).X n →ₗ[k] ((Fin n → G) → A) where
  toFun f v := resolutionTupleEval A (n+1) f.val (Fin.partialProd v)
  map_add' f g := funext (fun _v => resolutionTupleEval_add A (n+1) f.val g.val _)
  map_smul' c f := funext (fun _v => resolutionTupleEval_smul A (n+1) c f.val _)

/-- Simultaneous evaluation on a tuple is continuous when the group
is locally compact, using the actual compact-open function topology. -/
theorem resolutionTupleEval_continuous [LocallyCompactSpace G]
    (A : TopRep.{u} k G) (n : ℕ) :
    Continuous (fun z : resolutionX A n × (Fin n → G) =>
      resolutionTupleEval A n z.1 z.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    have he : Continuous (fun z : resolutionX A (n+1) × (Fin (n+1) → G) =>
      z.1 (z.2 0)) := by
      exact continuous_eval.comp (continuous_fst.prodMk
        ((continuous_apply 0).comp continuous_snd))
    have ht : Continuous (fun z : resolutionX A (n+1) × (Fin (n+1) → G) =>
      Fin.tail z.2) :=
      continuous_pi (fun i => (continuous_apply i.succ).comp continuous_snd)
    exact ih.comp (he.prodMk ht)

section Discrete

variable [DiscreteTopology G]

/-- On a discrete group, currying an arbitrary tuple function gives a term
of the genuine iterated continuous resolution. -/
def resolutionTuplePack (A : TopRep.{u} k G) :
    (n : ℕ) → ((Fin n → G) → A) → resolutionX A n
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => ⟨fun x => resolutionTuplePack A n (fun v => f (Fin.cons x v)),
      continuous_of_discreteTopology⟩

@[simp] theorem resolutionTupleEval_pack (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) (v : Fin n → G) :
    resolutionTupleEval A n (resolutionTuplePack A n f) v = f v := by
  induction n with
  | zero =>
    change f (fun i => Fin.elim0 i) = f v
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [resolutionTupleEval_succ]
    change resolutionTupleEval A n (resolutionTuplePack A n
      (fun w => f (Fin.cons (v 0) w))) (Fin.tail v) = f v
    rw [ih, Fin.cons_self_tail]

@[simp] theorem resolutionTuplePack_eval (A : TopRep.{u} k G) (n : ℕ)
    (f : resolutionX A n) :
    resolutionTuplePack A n (resolutionTupleEval A n f) = f := by
  apply resolutionTupleEval_injective
  funext v
  exact resolutionTupleEval_pack A n _ _

/-- The canonical linear identification in every resolution degree. -/
def resolutionTupleEquiv (A : TopRep.{u} k G) (n : ℕ) :
    resolutionX A n ≃ₗ[k] ((Fin n → G) → A) where
  toFun := resolutionTupleEval A n
  invFun := resolutionTuplePack A n
  left_inv := resolutionTuplePack_eval A n
  right_inv f := funext (resolutionTupleEval_pack A n f)
  map_add' f g := funext (resolutionTupleEval_add A n f g)
  map_smul' c f := funext (resolutionTupleEval_smul A n c f)

/-- In a discrete group every inhomogeneous cochain reconstructs a
genuine continuous invariant homogeneous cochain. -/
def resolutionFromInhom (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) : (homogeneousCochains A).X n := by
  let a : resolutionX A (n+1) := resolutionTuplePack A (n+1)
    (fun v => A.ρ (v 0) (f (fun i => (v i.castSucc)⁻¹ * v i.succ)))
  refine ⟨a, fun g => ?_⟩
  apply resolutionTupleEval_injective
  funext v
  rw [resolutionTupleEval_action]
  simp only [a, resolutionTupleEval_pack]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  change (((A.ρ g) * (A.ρ (g⁻¹*v 0))) _) = _
  rw [← map_mul, mul_inv_cancel_left]

@[simp] theorem resolutionFromInhom_eval (A : TopRep.{u} k G) (n : ℕ)
    (f : (Fin n → G) → A) (v : Fin (n+1) → G) :
    resolutionTupleEval A (n+1) (resolutionFromInhom A n f).val v =
      A.ρ (v 0) (f (fun i => (v i.castSucc)⁻¹ * v i.succ)) := by
  unfold resolutionFromInhom
  change resolutionTupleEval A (n+1) (resolutionTuplePack A (n+1)
    (fun w => A.ρ (w 0) (f (fun i => (w i.castSucc)⁻¹ * w i.succ)))) v = _
  exact resolutionTupleEval_pack A (n+1) (fun w => A.ρ (w 0)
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
    apply resolutionTupleEval_injective
    funext v
    rw [resolutionFromInhom_eval]
    change A.ρ (v 0) (resolutionTupleEval A (n+1) f.val
      (Fin.partialProd (fun i => (v i.castSucc)⁻¹ * v i.succ))) = _
    have h := invariantTupleEval_mul A n f (v 0)
      (Fin.partialProd (fun i => (v i.castSucc)⁻¹ * v i.succ))
    change resolutionTupleEval A (n+1) f.val
      (v 0 • Fin.partialProd (fun i => (v i.castSucc)⁻¹ * v i.succ)) = _ at h
    rw [Fin.partialProd_left_inv] at h
    exact h.symm
  · intro f
    funext v
    change resolutionTupleEval A (n+1) (resolutionFromInhom A n f).val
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
  change resolutionTupleEval A (n+2)
    (((homogeneousCochains A).d n (n+1) f).val) (Fin.partialProd v) = _
  rw [TopRep.homogeneousCochains.d_apply]
  rw [resolutionTupleEval_d, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  · have hv : Fin.partialProd v ∘ (0 : Fin (n+2)).succAbove =
        fun j => v 0 * Fin.partialProd (Fin.tail v) j := by
      funext j
      simpa only [Function.comp_apply, Fin.zero_succAbove] using
        Fin.partialProd_succ' v j
    rw [hv, invariantTupleEval_mul]
    rfl
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Fin.val_succ, ← Fin.partialProd_contractNth]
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
  change resolutionTupleEval B (n+1) ((resolutionMap φ f (n+1)).hom a.val)
    (Fin.partialProd v) = _
  rw [resolutionTupleEval_map]
  congr 2
  funext j
  exact map_partialProd (φ : H →* G) v j

end Discrete

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
