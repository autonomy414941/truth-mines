/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartColoredTrace
public import TruthMines.Core.Probability.FreeProbability.WishartConnectedCumulants
public import TruthMines.Core.Probability.FreeProbability.GUEWordFluctuations

/-! # Ordinary joint classical cumulants of words in independent rectangular Wishart matrices -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
open TruthMines.Core.Probability.FreeProbability IncidenceAlgebra
variable {α β ι : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

def doubleFiberEquiv (l : α→β) (b : β) :
    (fiberSet l {b} ⊕ fiberSet l {b}) ≃ fiberSet (l∘doubleProject) {b} where
  toFun i := match i with
    | .inl a => ⟨.inl a.val,(mem_fiberSet _ _ _).mpr ((mem_fiberSet l {b} a.val).mp a.property)⟩
    | .inr a => ⟨.inr a.val,(mem_fiberSet _ _ _).mpr ((mem_fiberSet l {b} a.val).mp a.property)⟩
  invFun i := match h : i.val with
    | .inl a => .inl ⟨a,by have h' := i.property; simpa [h,doubleProject,Function.comp_def] using h'⟩
    | .inr a => .inr ⟨a,by have h' := i.property; simpa [h,doubleProject,Function.comp_def] using h'⟩
  left_inv i := by cases i <;> rfl
  right_inv i := by
    rcases i with ⟨i,hi⟩
    cases i <;> rfl

abbrev DoubleWordPositions (n : β→ℕ) := WordPositions n⊕WordPositions n

def doubleWordLabel (n : β→ℕ) : DoubleWordPositions n→β := wordBoundaryLabel n∘doubleProject
def doubleWordBoundary (n : β→ℕ) : Perm (DoubleWordPositions n) := doubleBoundary (wordBoundaryPerm n)
def doubleWordColor (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) : DoubleWordPositions n→ι :=
  wordBoundaryColor n c∘doubleProject

theorem doubleWordLabel_surj (n : β→ℕ) (hn : ∀ b,0<n b) : Function.Surjective (doubleWordLabel n) :=
  fun b=>let ⟨i,hi⟩ := wordBoundaryLabel_surj n hn b; ⟨.inl i,hi⟩

theorem doubleWordLabel_step (n : β→ℕ) (i : DoubleWordPositions n) :
    doubleWordLabel n (doubleWordBoundary n i)=doubleWordLabel n i := by
  cases i <;> rfl

theorem doubleWordLabel_sameCycle (n : β→ℕ) (i j : DoubleWordPositions n) :
    doubleWordLabel n i=doubleWordLabel n j ↔ (doubleWordBoundary n).SameCycle i j := by
  unfold doubleWordLabel doubleWordBoundary
  rw [doubleBoundary_sameCycle]
  exact wordBoundary_sameCycle n _ _

def doubleWordFiberEquiv (n : β→ℕ) (b : β) :
    (Fin (n b)⊕Fin (n b)) ≃ fiberSet (doubleWordLabel n) {b} :=
  (Equiv.sumCongr (wordFiberEquiv n b) (wordFiberEquiv n b)).trans (doubleFiberEquiv (wordBoundaryLabel n) b)

theorem doubleWordFiber_step (n : β→ℕ) (b : β) (i : Fin (n b)⊕Fin (n b)) :
    (fiberPerm (doubleWordBoundary n) (doubleWordLabel n) (doubleWordLabel_step n) {b})
      (doubleWordFiberEquiv n b i)=doubleWordFiberEquiv n b (doubleBoundary (finRotate (n b)) i) := by
  cases i <;> rfl

def coloredWishMatrix (N M : ℕ) (z : ι×(Fin N×Fin M)→ℂ) (c : ι) :
    Matrix (Fin N) (Fin N) ℂ := wishartMatrix N M (fun j=>z (c,j))

def unscaledWishMatrix (N M : ℕ) (z : ι×(Fin N×Fin M)→ℂ) (c : ι) :
    Matrix (Fin N) (Fin N) ℂ := (rectangularMatrix N M (fun j=>z (c,j))) *
      (rectangularMatrix N M (fun j=>z (c,j)))ᴴ

theorem coloredWishMatrix_eq (N M : ℕ) (z : ι×(Fin N×Fin M)→ℂ) (c : ι) :
    coloredWishMatrix N M z c=(N:ℂ)⁻¹ • unscaledWishMatrix N M z c := rfl

theorem wishPermTrace_scale (N M : ℕ) (δ : Perm α) (c : α→ι) (z : ι×(Fin N×Fin M)→ℂ) :
    permTrace (fun i=>coloredWishMatrix N M z (c i)) δ=
      ((N:ℂ)⁻¹)^(Fintype.card α)*permTrace (fun i=>unscaledWishMatrix N M z (c i)) δ := by
  unfold permTrace
  simp_rw [coloredWishMatrix_eq,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]
  rw [← mul_sum]

theorem wishWordTrace_scale (N M k : ℕ) (hk : 0<k) (c : Fin k→ι) (z : ι×(Fin N×Fin M)→ℂ) :
    (List.ofFn (fun i=>coloredWishMatrix N M z (c i))).prod.trace=
      ((N:ℂ)⁻¹)^k*(List.ofFn (fun i=>unscaledWishMatrix N M z (c i))).prod.trace := by
  have h := wishPermTrace_scale N M (finRotate k) c z
  rw [Fintype.card_fin] at h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [permTrace_finRotate,permTrace_finRotate] at h
  exact h

def wishWordRawPolynomial (N M : ℕ) (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) (b : β) :
    GPoly (ι×(Fin N×Fin M)) :=
  coloredWishBoundaryPolynomial N M (doubleWordBoundary n) (doubleBoundary_alternating (wordBoundaryPerm n))
    (doubleWordLabel n) (doubleWordLabel_step n) (doubleWordColor n c) b

theorem wishWordRawPolynomial_realize (N M : ℕ) (n : β→ℕ) (hn : ∀ b,0<n b)
    (c : ∀ b,Fin (n b)→ι) (b : β) (z : ι×(Fin N×Fin M)→ℂ) :
    realize (wishWordRawPolynomial N M n c b) z=
      (List.ofFn (fun i=>unscaledWishMatrix N M z (c b i))).prod.trace := by
  unfold wishWordRawPolynomial coloredWishBoundaryPolynomial
  rw [coloredWishTracePolynomial_realize]
  have he := coloredWishTraceRaw_relabel N M (doubleWordFiberEquiv n b)
    (doubleBoundary (finRotate (n b))) (fiberPerm (doubleWordBoundary n) (doubleWordLabel n) (doubleWordLabel_step n) {b})
    (doubleBoundary_alternating (finRotate (n b)))
    (fiber_alternating (doubleWordBoundary n) (doubleWordLabel n) (doubleWordLabel_step n)
      (doubleBoundary_alternating (wordBoundaryPerm n)) b)
    (fun i=>by cases i <;> rfl) (doubleWordFiber_step n b)
    (c b∘doubleProject) (fun i=>doubleWordColor n c i.val) (fun i=>by cases i <;> rfl) z
  rw [← he,coloredWishTraceRaw_double]
  change permTrace (fun i=>unscaledWishMatrix N M z (c b i)) (finRotate (n b))=_
  have h (k : ℕ) (hk : 0<k) (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
      permTrace X (finRotate k)=(List.ofFn X).prod.trace := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact permTrace_finRotate k X
  exact h _ (hn b) _

def wishWordPolynomial (N M : ℕ) (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) (b : β) :
    GPoly (ι×(Fin N×Fin M)) := ((N:ℂ)⁻¹)^(n b) • wishWordRawPolynomial N M n c b

theorem wishWordPolynomial_realize (N M : ℕ) (n : β→ℕ) (hn : ∀ b,0<n b)
    (c : ∀ b,Fin (n b)→ι) (b : β) (z : ι×(Fin N×Fin M)→ℂ) :
    realize (wishWordPolynomial N M n c b) z=
      (List.ofFn (fun i=>coloredWishMatrix N M z (c b i))).prod.trace := by
  unfold wishWordPolynomial
  have he : realize (((N:ℂ)⁻¹)^(n b) • wishWordRawPolynomial N M n c b) z=
      ((N:ℂ)⁻¹)^(n b)*realize (wishWordRawPolynomial N M n c b) z := by
    simp [realize,Algebra.smul_def]
  rw [he,wishWordRawPolynomial_realize N M n hn c b z,← wishWordTrace_scale N M (n b) (hn b) (c b) z]

def wishWordJointCumulant (N M : ℕ) (n : β→ℕ) (c : ∀ b,Fin (n b)→ι) : ℂ :=
  ∑ Q : Finpartition (univ : Finset β),mu ℂ Q ⊤ *
    ∏ B∈Q.parts,∫ z,∏ b∈B,(List.ofFn (fun i=>coloredWishMatrix N M z (c b i))).prod.trace
      ∂iidComplexGaussian (ι×(Fin N×Fin M))

theorem wishWordJointCumulant_eq_polynomial (N M : ℕ) (n : β→ℕ) (hn : ∀ b,0<n b)
    (c : ∀ b,Fin (n b)→ι) :
    wishWordJointCumulant N M n c=classicalCumulant expectation (wishWordPolynomial N M n c) univ := by
  unfold wishWordJointCumulant classicalCumulant classicalMomentPart
  apply sum_congr rfl
  intro Q _
  congr 1
  apply prod_congr rfl
  intro B _
  change (∫ z,∏ b∈B,(List.ofFn (fun i=>coloredWishMatrix N M z (c b i))).prod.trace
      ∂iidComplexGaussian (ι×(Fin N×Fin M)))=∫ z,realize (∏ b∈B,wishWordPolynomial N M n c b) z
      ∂iidComplexGaussian (ι×(Fin N×Fin M))
  apply integral_congr_ae
  filter_upwards [] with z
  have h : realize (∏ b∈B,wishWordPolynomial N M n c b) z=
      ∏ b∈B,realize (wishWordPolynomial N M n c b) z := by simp [realize]
  rw [h]
  exact prod_congr rfl (fun b _=>(wishWordPolynomial_realize N M n hn c b z).symm)

end TruthMines.Core.Probability.GaussianWick.Wishart
