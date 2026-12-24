module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahPrincipalParts
public import TruthMines.Core.Geometry.Hodge.HKR.ExplicitHKRWord
public import Mathlib.LinearAlgebra.TensorPower.Basic

/-! # The right tensor powers in the geometric Atiyah exponential

On a chart the intermediate target in Căldăraru's bar comparison is
the first jet algebra tensored over the **right** endpoint with the honest
tensor power of the cotangent module. Exterior projection comes afterwards.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct BigOperators
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar ExplicitHKRDetail

universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Actual order-`n` tensor powers of the cotangent module, before alternation. -/
abbrev cotangentTensor (n : ℕ) := (⨂[A]^n) Ω[A⁄k]

/-- The independent tensor of the differentiated interior letters of a bar word. -/
def tensorDifferentials {n : ℕ} (y : Fin n → A) : cotangentTensor A n :=
  PiTensorProduct.tprod A (fun i => KaehlerDifferential.D k A (y i))

/-- Exterior projection of the actual tensor powers, with no division by a factorial. -/
def tensorToExterior (n : ℕ) : cotangentTensor A n →ₗ[A] (⋀[A]^n Ω[A⁄k]) :=
  PiTensorProduct.lift (exteriorPower.ιMulti A n).toMultilinearMap

@[simp] theorem tensorToExterior_differentials {n : ℕ} (y : Fin n → A) :
    tensorToExterior A n (tensorDifferentials A y) =
      exteriorPower.ιMulti A n (fun i => KaehlerDifferential.D k A (y i)) := by
  simp [tensorToExterior, tensorDifferentials]

/-- The second projection of the first infinitesimal diagonal neighborhood. -/
def rightJetEntry : A →+* principalParts k A :=
  (Ideal.Quotient.mk _).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Envelope k A).toRingHom

local instance rightJetAlgebra : Algebra A (principalParts k A) :=
  (rightJetEntry A).toAlgebra

-- Suppress the unrelated default module action inherited from the left endpoint.
local instance rightJetModule : Module A (principalParts k A) :=
  @Algebra.toModule A (principalParts k A) _ _ (rightJetAlgebra A)

local instance rightJetDistrib : DistribMulAction A (principalParts k A) :=
  (rightJetModule A).toDistribMulAction

local instance rightJetSMul : SMul A (principalParts k A) := (rightJetAlgebra A).toSMul

/-- Ordinary (J\otimes_{A,2}(\Omega^1)^{\otimes n}); the endpoint is part of the definition. -/
abbrev jetTensor (n : ℕ) := principalParts k A ⊗[A] cotangentTensor A n

/-- Evaluate the comparison on a bar word before diagonal augmentation. -/
def jetTensorWord {n : ℕ} (l r : A) (y : Fin n → A) : jetTensor A n :=
  (Ideal.Quotient.mk _ (l ⊗ₜ[k] r)) ⊗ₜ[A] tensorDifferentials A y

/-- Balancing a differentiated interior tensor moves the scalar specifically
to the right endpoint and not to the left one. -/
theorem rightEndpoint_balance {n : ℕ} (l r a : A) (t : cotangentTensor A n) :
    (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) (l ⊗ₜ[k] r)) ⊗ₜ[A] (a • t) =
      (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) (l ⊗ₜ[k] (r * a))) ⊗ₜ[A] t := by
  have move {M : Type u} [AddCommGroup M] [Module A M] (s : A) (p : M) :
      p ⊗ₜ[A] (s • t) = (s • p) ⊗ₜ[A] t := (TensorProduct.smul_tmul s p t).symm
  rw [move]
  congr 1
  change Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) ((1 : A) ⊗ₜ[k] a) *
    Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) (l ⊗ₜ[k] r) = _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm a r]

/-- The endpoint discrepancy is exactly the prescribed sign of the conormal
inclusion, before projecting or contracting any differential. -/
theorem jetTensorWord_endpoint_difference {n : ℕ} (a : A) (y : Fin n → A) :
    jetTensorWord A a 1 y - jetTensorWord A 1 a y =
      (conormalInclusion k A (KaehlerDifferential.D k A a)) ⊗ₜ[A] tensorDifferentials A y := by
  unfold jetTensorWord
  rw [← TensorProduct.sub_tmul, conormalInclusion_D, map_sub]

private def omittedJetWord {n : ℕ} (y : Fin (n + 1) → A) (i : Fin (n + 1)) :
    jetTensor A n := jetTensorWord A 1 (y i) (fun j => y (i.succAbove j))

private theorem middleJetWord {n : ℕ} (y : Fin (n + 1) → A) (j : Fin n) :
    jetTensorWord A 1 1 (Fin.contractNth j.castSucc (· * ·) y) =
      omittedJetWord A y j.castSucc + omittedJetWord A y j.succ := by
  have h := DifferentialFaces.omitted_middle_multilinear A
    (PiTensorProduct.tprod A (s := fun _ : Fin n => Ω[A⁄k])) 1 y j
  simp only [one_smul, one_mul] at h
  unfold omittedJetWord jetTensorWord tensorDifferentials
  rw [h, TensorProduct.tmul_add, rightEndpoint_balance, rightEndpoint_balance, one_mul, one_mul]
  rfl

/-- On every bordered bar word the signed sum of evaluated faces is the
first conormal differential tensored with the remaining independent
differentials. This is the uncontracted recursion of Proposition 4.4. -/
theorem jetTensorWord_boundary {n : ℕ} (y : Fin (n + 1) → A)
    (F : Fin (n + 2) → jetTensor A n)
    (h₀ : F 0 = jetTensorWord A (y 0) 1 (fun j => y j.succ))
    (hm : ∀ j : Fin n, F j.succ.castSucc =
      jetTensorWord A 1 1 (Fin.contractNth j.castSucc (· * ·) y))
    (hl : F (Fin.last (n+1)) = jetTensorWord A 1 (y (Fin.last n)) (fun j => y j.castSucc)) :
    ∑ j : Fin (n + 2), (-1 : ℤ)^j.val • F j =
      conormalInclusion k A (KaehlerDifferential.D k A (y 0)) ⊗ₜ[A]
        tensorDifferentials A (fun j => y j.succ) := by
  classical
  let T := omittedJetWord A y
  let δ := jetTensorWord A (y 0) 1 (fun j => y j.succ) -
    jetTensorWord A 1 (y 0) (fun j => y j.succ)
  let U (i : Fin (n+2)) := Fin.lastCases (motive := fun _ => jetTensor A n) 0 T i +
    Fin.cases (motive := fun _ => jetTensor A n) 0 T i
  have h : ∀ i, F i = (if i = 0 then δ else 0) + U i := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hn : Fin.last (n+1) ≠ 0 := fun e => by have := congrArg Fin.val e; simp at this
      rw [ite_eq_right hn, zero_add, hl]
      unfold U
      rw [Fin.lastCases_last, zero_add, ← Fin.succ_last, Fin.cases_succ]
      simp only [T, omittedJetWord, Fin.succAbove_last_apply]
    · refine Fin.cases ?_ (fun j => ?_) i
      · change F 0 = (if (0 : Fin (n+2)) = 0 then δ else 0) + U 0
        rw [ite_eq_left rfl, h₀]
        change _ = δ + (Fin.lastCases (motive := fun _ => jetTensor A n) 0 T
          (0 : Fin (n+1)).castSucc + Fin.cases (motive := fun _ => jetTensor A n) 0 T 0)
        rw [Fin.lastCases_castSucc, Fin.cases_zero, add_zero]
        simp only [T, δ, omittedJetWord, Fin.succAbove_zero, sub_add_cancel]
      · have hn : j.succ.castSucc ≠ 0 := fun e => by have := congrArg Fin.val e; simp at this
        rw [ite_eq_right hn, zero_add, hm, middleJetWord]
        unfold U
        rw [Fin.lastCases_castSucc, ← Fin.succ_castSucc, Fin.cases_succ]
        exact add_comm _ _
  have hδ : (∑ j : Fin (n+2), (-1 : ℤ)^j.val • (if j = 0 then δ else 0)) = δ := by
    rw [Finset.sum_eq_single (0 : Fin (n+2))]
    · simp
    · intros b _ hb; simp [hb]
    · simp
  simp_rw [h, smul_add]
  rw [Finset.sum_add_distrib, hδ, show (∑ j, (-1 : ℤ)^j.val • U j) = 0 from
    FiniteWords.signed_telescoping T, add_zero]
  exact jetTensorWord_endpoint_difference A (y 0) _

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
