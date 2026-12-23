module

public import TruthMines.HodgeChernLifting.NormalForm
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Ring

/-!
# The finite flat algebra of the relative chart

We identify the test-algebra points functorially by giving explicit
images of a fixed family of generators. No choice of square roots
or of a branch after a ramified base change is involved.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module TrivSqZeroExt

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Fintype ι]

/-- The split thickening with tangent basis indexed by ι. -/
abbrev ChartAlgebra (A ι : Type*) [CommRing A] := TrivSqZeroExt A (ι → A)

/-- The representing algebra is finite free, including over a nonreduced
parameter ring. -/
theorem chart_finite_flat (A ι : Type*) [CommRing A] [Nontrivial A] [Fintype ι] :
    Module.Finite A (ChartAlgebra A ι) ∧ Module.Free A (ChartAlgebra A ι) ∧
      Module.Flat A (ChartAlgebra A ι) ∧
      finrank A (ChartAlgebra A ι) = Fintype.card ι + 1 := by
  let e : (A × (ι → A)) ≃ₗ[A] ChartAlgebra A ι :=
    { toFun p := (p.1,p.2)
      invFun q := (q.fst,q.snd)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  have := Module.Free.of_equiv e
  refine ⟨Module.Finite.equiv e, inferInstance, Module.Flat.of_free, ?_⟩
  rw [← e.finrank_eq, finrank_prod, finrank_self, finrank_pi, add_comm]

variable [DecidableEq ι]

/-- The nilpotent generators. -/
def parameter (A : Type*) [CommRing A] (i : ι) : ChartAlgebra A ι :=
  inr (basisVec A i)

omit [Fintype ι] in
theorem parameter_product (φ : ChartAlgebra A ι →ₐ[A] B) (i j : ι) :
    φ (parameter A i) * φ (parameter A j) = 0 := by
  rw [← map_mul, parameter, parameter, inr_mul_inr, map_zero]

private def vectorMap (A : Type*) [CommRing A] [Algebra A B] (t : ι → B) :
    (ι → A) →ₗ[A] B where
  toFun a := ∑ i, a i • t i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

omit [DecidableEq ι] in
private theorem vectorMap_zero (t : ι → B) (ht : ∀ i j, t i * t j = 0)
    (a b : ι → A) : vectorMap A t a * vectorMap A t b = 0 := by
  simp only [vectorMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ht, smul_zero, Finset.sum_const_zero]

/-- The generators classify all maps of the split thickening. -/
theorem parameter_universal (A : Type*) [CommRing A] [Algebra A B]
    (t : ι → B) (ht : ∀ i j, t i * t j = 0) :
    ∃! φ : ChartAlgebra A ι →ₐ[A] B, ∀ i, φ (parameter A i) = t i := by
  let φ : ChartAlgebra A ι →ₐ[A] B :=
    liftEquivOfComm ⟨vectorMap A t, vectorMap_zero t ht⟩
  have hf (i : ι) : φ (parameter A i) = t i := by
    unfold φ parameter
    rw [liftEquivOfComm_apply, lift_apply_inr]
    simp [vectorMap, basisVec, ite_smul]
  refine ⟨φ,hf,?_⟩
  intro ψ hg
  apply TrivSqZeroExt.algHom_ext
  intro a
  rw [pi_eq_sum_univ a, inr_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ψ (inr (a i • basisVec A i)) = φ (inr (a i • basisVec A i))
  rw [inr_smul, map_smul, map_smul]
  exact congrArg (fun b => a i • b) ((hg i).trans (hf i).symm)

namespace Frame

variable {U W κ : Type*} [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [Fintype κ] [IsLocalRing B] [IsLocalRing A] [IsLocalHom (algebraMap A B)]
  {C : Frame A U W ι} {x : U} {w : ι → U} {h : κ → U}

/-- Infinitesimal solutions in the specified chart. -/
def points (C : Frame A U W ι) (x : U) (w : ι → U) (h : κ → U)
    (B : Type*) [CommRing B] [IsLocalRing B] [Algebra A B] :=
  {q : (ι → B) × (κ → B) // (∀ i, q.1 i ∈ maximalIdeal B) ∧
    (∀ p, q.2 p ∈ maximalIdeal B) ∧ C.curvature B (point A x w h q.1 q.2) = 0}

/-- Identification with the points of the same finite free algebra
for every test ring. The coordinates are the images of the generators,
so the identification commutes with local homomorphisms. -/
def normalForm.pointsEquiv (H : C.normalForm x w) (hh : C.transverse h) :
    (ChartAlgebra A ι →ₐ[A] B) ≃ C.points x w h B := by
  let f : (ChartAlgebra A ι →ₐ[A] B) → C.points x w h B := fun φ => by
    have ht (i : ι) : φ (parameter A i) ∈ maximalIdeal B :=
      (inferInstance : (maximalIdeal B).IsPrime).mem_of_pow_mem 2
        (by rw [pow_two, parameter_product]; exact Ideal.zero_mem _)
    have hy (p : κ) : (0 : κ → B) p ∈ maximalIdeal B := Ideal.zero_mem _
    exact ⟨(fun i => φ (parameter A i),0), ht,hy,
      (H h hh _ _ ht hy).mpr ⟨rfl,parameter_product φ⟩⟩
  apply Equiv.ofBijective f
  apply (Function.bijective_iff_existsUnique f).mpr
  rintro ⟨⟨t,y⟩,ht,hy,he⟩
  obtain ⟨hy',ht'⟩ := (H h hh t y ht hy).mp he
  subst y
  obtain ⟨φ,hφ,hu⟩ := parameter_universal A t ht'
  refine ⟨φ,Subtype.ext (Prod.ext (funext hφ) rfl),?_⟩
  intro ψ hψ
  exact hu ψ (congrFun (congrArg (fun q => q.val.1) hψ))

theorem normalForm.pointsEquiv_apply (H : C.normalForm x w) (hh : C.transverse h)
    (φ : ChartAlgebra A ι →ₐ[A] B) :
    (H.pointsEquiv hh φ).val = (fun i => φ (parameter A i), 0) := rfl

end Frame
end TruthMines.HodgeChernLifting
