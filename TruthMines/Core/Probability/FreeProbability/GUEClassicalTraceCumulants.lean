/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WickClassicalProducts

/-! # Exact connected Wick formula for the classical cumulants of GUE traces -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {α β ι : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

def fiberPerm (γ : Perm α) (l : α→β) (h : ∀ i,l (γ i)=l i) (B : Finset β) :
    Perm (fiberSet l B) :=
  γ.subtypePerm (fun i=>by simp [h i])

def traceBoundaryPolynomial (N : ℕ) (γ : Perm α) (l : α→β) (h : ∀ i,l (γ i)=l i)
    (c : α→ι) (b : β) : GPoly (GUECoordinates ι N) :=
  tracePolynomial N (fiberPerm γ l h {b}) (fun i=>c i.val)

theorem traceBoundaryPolynomial_realize (N : ℕ) (γ : Perm α) (l : α→β) (h : ∀ i,l (γ i)=l i)
    (c : α→ι) (b : β) (z : GUECoordinates ι N→ℂ) :
    realize (traceBoundaryPolynomial N γ l h c b) z=
      permTrace (fun i : fiberSet l {b}=>gueMatrix N z (c i.val)) (fiberPerm γ l h {b}) :=
  by
    unfold traceBoundaryPolynomial
    rw [tracePolynomial_realize]
    congr 1

def fiberAssignments (l : α→β) (N : ℕ) :
    (α→Fin N) ≃ (∀ b : β,↥(fiberSet l {b})→Fin N) where
  toFun x := fun b i=>x i.val
  invFun y := fun i=>y (l i) ⟨i,by simp⟩
  left_inv _ := rfl
  right_inv y := by
    funext b i
    rcases i with ⟨i,hi⟩
    have hb : l i=b := by simpa using hi
    subst b
    rfl

theorem traceBoundary_choice (N : ℕ) (γ : Perm α) (l : α→β)
    (h : ∀ i,l (γ i)=l i) (c : α→ι) (x : α→Fin N) (b : β) :
    (∏ i : fiberSet l {b},(traceLinear N (fiberPerm γ l h {b}) (fun i=>c i.val)
      ((fiberAssignments l N) x b) i).polynomial)=
      groupedProd l (fun i=>(traceLinear N γ c x i).polynomial) {b} := by
  unfold groupedProd
  exact prod_attach (fiberSet l {b}) (fun i=>(traceLinear N γ c x i).polynomial)

theorem traceBoundary_classicalCumulant (N : ℕ) [NeZero N] (γ : Perm α)
    (l : α→β) (hl : Function.Surjective l) (h : ∀ i,l (γ i)=l i) (c : α→ι) :
    classicalCumulant expectation (traceBoundaryPolynomial N γ l h c) univ=
      ∑ P : FullPairing α,if boundaryComponents P l=⊤ then traceTerm N γ c P else 0 := by
  classical
  let p (b : β) (x : ↥(fiberSet l {b})→Fin N) : GPoly (GUECoordinates ι N) :=
    ∏ i : fiberSet l {b},(traceLinear N (fiberPerm γ l h {b}) (fun i=>c i.val) x i).polynomial
  calc
    _ = ∑ y : (∀ b : β,↥(fiberSet l {b})→Fin N),classicalCumulant expectation (fun b=>p b (y b)) univ := by
      unfold traceBoundaryPolynomial tracePolynomial
      convert classicalCumulant_sum_family (φ:=expectation) (δ:=fun b : β=>↥(fiberSet l {b})→Fin N) p using 1
      <;> congr
      funext b
      unfold p
      congr 1
      ext x
      simp
    _ = ∑ x : α→Fin N,classicalCumulant expectation
        (fun b=>groupedProd l (fun i=>(traceLinear N γ c x i).polynomial) {b}) univ := by
      symm
      apply Fintype.sum_equiv (fiberAssignments l N)
      intro x
      congr 1
      funext b
      exact (traceBoundary_choice N γ l h c x b).symm
    _ = _ := by
      simp_rw [classicalCumulant_grouped_wick _ l hl]
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      by_cases hp : boundaryComponents P l=⊤
      · simp only [hp,ite_true]
        exact sum_pairingWeight_trace N P γ c
      · simp [hp]

local instance (P : FullPairing α) (γ : Perm α) : Decidable (WickConnected P γ) := Classical.propDecidable _

theorem traceBoundary_connectedCumulant (N : ℕ) [NeZero N] (γ : Perm α)
    (l : α→β) (hl : Function.Surjective l) [Nonempty β]
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) (c : α→ι) :
    classicalCumulant expectation (traceBoundaryPolynomial N γ l
      (fun i=>((hcycle i (γ i)).mpr ⟨1,by simp⟩).symm) c) univ=
      ∑ P : FullPairing α,if WickConnected P γ then traceTerm N γ c P else 0 := by
  classical
  rw [traceBoundary_classicalCumulant N γ l hl]
  simp_rw [connected_boundary_iff _ γ l hl hcycle]

end TruthMines.Core.Probability.GaussianWick
