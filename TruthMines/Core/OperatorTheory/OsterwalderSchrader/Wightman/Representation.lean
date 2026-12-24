module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.AffineContinuity

/-!
# The Poincare representation of the reconstructed Hilbert space

Covariance of the genuine distribution kernel preserves the full
polynomial Gram form. The resulting isometries extend to the same
completed physical Hilbert space, with inverses and the action law.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap Topology

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger Filter

variable {W : DistributionFamily} (d : Axioms W)

def positivity : PositiveData W := d.toPositiveData

noncomputable def actPolynomial (g : Poincare) : Polynomial →ₗ[ℂ] Polynomial :=
  realize (fun x => basis (x.act g))

@[simp] theorem actPolynomial_single (g : Poincare) (x : Word) (a : ℂ) :
    actPolynomial g (Finsupp.single x a) = Finsupp.single (x.act g) a := by
  simp [actPolynomial, basis]

@[simp] theorem actPolynomial_basis (g : Poincare) (x : Word) :
    actPolynomial g (basis x) = basis (x.act g) := by simp [basis]

include d in
theorem evaluate_act (g : Poincare) (x : Word) :
    evaluate W (x.act g) = evaluate W x := d.covariance g _ _

include d in
theorem kernel_act (g : Poincare) (x y : Word) :
    kernel W (x.act g) (y.act g) = kernel W x y := by
  unfold kernel
  rw [← Word.act_adjoint, ← Word.act_tensor, evaluate_act d]

include d in
theorem pair_act (g : Poincare) (p q : Polynomial) :
    pair W (actPolynomial g p) (actPolynomial g q) = pair W p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr =>
      rw [map_add, pair_add_left, pair_add_left, hp, hr]
  | single x a =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q r hq hr =>
          rw [map_add, pair_add_right, pair_add_right, hq, hr]
      | single y b =>
          simp [kernel_act d]

theorem actPolynomial_comp (g h : Poincare) :
    (actPolynomial g).comp (actPolynomial h) = actPolynomial (g.comp h) := by
  apply Finsupp.lhom_ext
  intro x a
  simp [Word.act_comp]

@[simp] theorem actPolynomial_inverse (g : Poincare) (p : Polynomial) :
    actPolynomial g (actPolynomial g.inverse p) = p := by
  have he : (actPolynomial g).comp (actPolynomial g.inverse) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro x a
    simp
  exact LinearMap.congr_fun he p

@[simp] theorem actPolynomial_inverse' (g : Poincare) (p : Polynomial) :
    actPolynomial g.inverse (actPolynomial g p) = p := by
  have he : (actPolynomial g.inverse).comp (actPolynomial g) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro x a
    simp
  exact LinearMap.congr_fun he p

theorem norm_act (g : Poincare) (p : Polynomial) :
    ‖quantize (positivity d) (actPolynomial g p)‖ = ‖quantize (positivity d) p‖ := by
  have he := congrArg (RCLike.re (K := ℂ)) (pair_act d g p p)
  have h : ‖quantize (positivity d) (actPolynomial g p)‖^2 =
      ‖quantize (positivity d) p‖^2 := by
    simpa only [← inner_quantize (positivity d), inner_self_eq_norm_sq] using he
  nlinarith [norm_nonneg (quantize (positivity d) (actPolynomial g p)),
    norm_nonneg (quantize (positivity d) p)]

/-- Extension of the Gram-preserving actual transformations from the
dense polynomial image, with no a priori Hilbert representation assumed. -/
def actionIsometry (g : Poincare) : Hilbert (positivity d) →ₗᵢ[ℂ] Hilbert (positivity d) :=
  ((quantize (positivity d)).comp (actPolynomial g)).extendOfIsometry
    (denseRange_quantize (positivity d)) (norm_act d g)

@[simp] theorem actionIsometry_quantize (g : Poincare) (p : Polynomial) :
    actionIsometry d g (quantize (positivity d) p) =
      quantize (positivity d) (actPolynomial g p) :=
  LinearMap.extendOfIsometry_eq _ _ _ p

theorem actionIsometry_comp (g h : Poincare) (z : Hilbert (positivity d)) :
    actionIsometry d g (actionIsometry d h z) = actionIsometry d (g.comp h) z := by
  refine (denseRange_quantize (positivity d)).induction_on
    (p := fun z => actionIsometry d g (actionIsometry d h z) = actionIsometry d (g.comp h) z)
    z (isClosed_eq ((actionIsometry d g).continuous.comp (actionIsometry d h).continuous)
      (actionIsometry d (g.comp h)).continuous) ?_
  intro p
  simp only [actionIsometry_quantize]
  rw [← LinearMap.comp_apply (actPolynomial g) (actPolynomial h), actPolynomial_comp]

theorem actionIsometry_inverse (g : Poincare) (z : Hilbert (positivity d)) :
    actionIsometry d g (actionIsometry d g.inverse z) = z := by
  refine (denseRange_quantize (positivity d)).induction_on
    (p := fun z => actionIsometry d g (actionIsometry d g.inverse z) = z)
    z (isClosed_eq ((actionIsometry d g).continuous.comp (actionIsometry d g.inverse).continuous)
      continuous_id) ?_
  intro p
  simp

/-- The actual unitary action on the entire reconstructed space. -/
def unitary (g : Poincare) : Hilbert (positivity d) ≃ₗᵢ[ℂ] Hilbert (positivity d) :=
  LinearIsometryEquiv.ofSurjective (actionIsometry d g)
    (fun z => ⟨actionIsometry d g.inverse z, actionIsometry_inverse d g z⟩)

@[simp] theorem unitary_quantize (g : Poincare) (p : Polynomial) :
    unitary d g (quantize (positivity d) p) =
      quantize (positivity d) (actPolynomial g p) :=
  actionIsometry_quantize d g p

theorem unitary_comp (g h : Poincare) (z : Hilbert (positivity d)) :
    unitary d g (unitary d h z) = unitary d (g.comp h) z :=
  actionIsometry_comp d g h z

theorem unitary_inverse (g : Poincare) (z : Hilbert (positivity d)) :
    unitary d g (unitary d g.inverse z) = z :=
  actionIsometry_inverse d g z

@[simp] theorem unitary_identity (z : Hilbert (positivity d)) :
    unitary d Poincare.identity z = z := by
  have he : actPolynomial Poincare.identity = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro x a
    have h : x.act Poincare.identity = x := by
      rcases x with ⟨n,f⟩
      change Word.mk n (actTest Poincare.identity n f) = Word.mk n f
      rw [actTest_identity]
    simp [h]
  refine (denseRange_quantize (positivity d)).induction_on
    (p := fun z => unitary d Poincare.identity z = z)
    z (isClosed_eq (unitary d Poincare.identity).continuous continuous_id) ?_
  intro p
  simp [he]

theorem actPolynomial_left (g : Poincare) (x : Word) :
    (actPolynomial g).comp (leftMultiply x) =
      (leftMultiply (x.act g)).comp (actPolynomial g) := by
  apply Finsupp.lhom_ext
  intro y b
  simp [Word.act_tensor]

/-- Transform the common invariant operator domain, not a bounded
extension of a field. -/
def unitaryDomain (g : Poincare) : Domain (positivity d) →ₗ[ℂ] Domain (positivity d) :=
  ((unitary d g).toLinearEquiv.toLinearMap.comp (Domain (positivity d)).subtype).codRestrict _
    (fun v => by
      obtain ⟨p, rfl⟩ := domainVector_surjective (positivity d) v
      exact ⟨actPolynomial g p, (unitary_quantize d g p).symm⟩)

@[simp] theorem unitaryDomain_vector (g : Poincare) (p : Polynomial) :
    unitaryDomain d g (domainVector (positivity d) p) =
      domainVector (positivity d) (actPolynomial g p) :=
  Subtype.ext (unitary_quantize d g p)

theorem field_covariance (g : Poincare) (x : Word) (v : Domain (positivity d)) :
    unitaryDomain d g (field (positivity d) x v) =
      field (positivity d) (x.act g) (unitaryDomain d g v) := by
  obtain ⟨p,rfl⟩ := domainVector_surjective (positivity d) v
  simp only [field_domainVector, unitaryDomain_vector]
  exact congrArg (domainVector (positivity d)) (LinearMap.congr_fun (actPolynomial_left g x) p)

@[simp] theorem unitary_vacuum (g : Poincare) :
    unitary d g (vacuum (positivity d) : Hilbert (positivity d)) =
      (vacuum (positivity d) : Hilbert (positivity d)) := by
  change unitary d g (quantize (positivity d) (basis vacuumWord)) = _
  simp [vacuum, wordVector]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
