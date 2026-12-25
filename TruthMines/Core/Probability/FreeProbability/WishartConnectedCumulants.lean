/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartColoredModel
public import TruthMines.Core.Probability.FreeProbability.GUESecondOrderLimit

/-! # Connected classical cumulants of independent colored Wishart traces -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.Probability.FreeProbability
variable {α β ι : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β] [Fintype ι] [DecidableEq ι]

def wishFiberAssignments (N M : ℕ) (f : α→Bool) (l : α→β) :
    Assignments N M f ≃ (∀ b : β,Assignments N M (fun i : fiberSet l {b}=>f i.val)) where
  toFun x b := ⟨fun i=>x.val i.val,fun i=>x.property i.val⟩
  invFun y := ⟨fun i=>(y (l i)).val ⟨i,by simp⟩,fun i=>(y (l i)).property ⟨i,by simp⟩⟩
  left_inv x := Subtype.ext rfl
  right_inv y := by
    funext b
    apply Subtype.ext
    funext i
    rcases i with ⟨i,hi⟩
    have hb : l i=b := by simpa using hi
    subst b
    rfl

theorem fiber_alternating (γ : Perm α) (l : α→β) (h : ∀ i,l (γ i)=l i) {f : α→Bool}
    (hγ : AlternatingCycle γ f) (b : β) :
    AlternatingCycle (fiberPerm γ l h {b}) (fun i : fiberSet l {b}=>f i.val) :=
  fun i=>hγ i.val

theorem coloredWishLinear_fiber {N M : ℕ} (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (l : α→β) (h : ∀ i,l (γ i)=l i) (c : α→ι) (x : Assignments N M f) (b : β)
    (i : fiberSet l {b}) :
    coloredWishLinear (fiberPerm γ l h {b}) (fiber_alternating γ l h hγ b)
      (fun j=>c j.val) (wishFiberAssignments N M f l x b) i =
        coloredWishLinear γ hγ c x i.val := by
  unfold coloredWishLinear
  have he : edgeCoordinate (fiberPerm γ l h {b}) (fiber_alternating γ l h hγ b)
      (wishFiberAssignments N M f l x b) i = edgeCoordinate γ hγ x i.val := by
    unfold edgeCoordinate
    by_cases hi : f i.val=false
    · rw [dite_eq_left hi,dite_eq_left hi]
      rfl
    · rw [dite_eq_right hi,dite_eq_right hi]
      rfl
  rw [he]

def coloredWishBoundaryPolynomial (N M : ℕ) (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (l : α→β) (h : ∀ i,l (γ i)=l i) (c : α→ι) (b : β) : GPoly (ι×(Fin N×Fin M)) :=
  coloredWishTracePolynomial N M (fiberPerm γ l h {b}) (fiber_alternating γ l h hγ b) (fun i=>c i.val)

theorem coloredWishBoundary_choice (N M : ℕ) (γ : Perm α) {f : α→Bool} (hγ : AlternatingCycle γ f)
    (l : α→β) (h : ∀ i,l (γ i)=l i) (c : α→ι) (x : Assignments N M f) (b : β) :
    (∏ i : fiberSet l {b},(coloredWishLinear (fiberPerm γ l h {b})
      (fiber_alternating γ l h hγ b) (fun j=>c j.val) (wishFiberAssignments N M f l x b) i).polynomial)=
      groupedProd l (fun i=>(coloredWishLinear γ hγ c x i).polynomial) {b} := by
  calc
    _ = ∏ i : fiberSet l {b},(coloredWishLinear γ hγ c x i.val).polynomial := by
      apply prod_congr rfl
      intro i _
      exact congrArg GaussianLinear.polynomial (coloredWishLinear_fiber γ hγ l h c x b i)
    _ = _ := by
      unfold groupedProd
      exact prod_attach (fiberSet l {b}) (fun i=>(coloredWishLinear γ hγ c x i).polynomial)

theorem coloredWishBoundary_classicalCumulant (N M : ℕ) (γ : Perm α) {f : α→Bool}
    (hγ : AlternatingCycle γ f) (l : α→β) (hl : Function.Surjective l)
    (h : ∀ i,l (γ i)=l i) (c : α→ι) :
    classicalCumulant expectation (coloredWishBoundaryPolynomial N M γ hγ l h c) univ=
      ∑ P : FullPairing α,if boundaryComponents P l=⊤ then
        (if colorRespect P c then wishPairTerm N M P γ hγ else 0) else 0 := by
  classical
  let p (b : β) (x : Assignments N M (fun i : fiberSet l {b}=>f i.val)) :=
    ∏ i : fiberSet l {b},(coloredWishLinear (fiberPerm γ l h {b}) (fiber_alternating γ l h hγ b)
      (fun i=>c i.val) x i).polynomial
  calc
    _ = ∑ y : (∀ b : β,Assignments N M (fun i : fiberSet l {b}=>f i.val)),
        classicalCumulant expectation (fun b=>p b (y b)) univ := by
      unfold coloredWishBoundaryPolynomial coloredWishTracePolynomial
      convert classicalCumulant_sum_family (φ:=expectation) (δ:=fun b : β=>Assignments N M
        (fun i : fiberSet l {b}=>f i.val)) p using 1 <;> congr
    _ = ∑ x : Assignments N M f,classicalCumulant expectation
        (fun b=>groupedProd l (fun i=>(coloredWishLinear γ hγ c x i).polynomial) {b}) univ := by
      symm
      apply Fintype.sum_equiv (wishFiberAssignments N M f l)
      intro x
      congr 1
      funext b
      exact (coloredWishBoundary_choice N M γ hγ l h c x b).symm
    _ = _ := by
      simp_rw [classicalCumulant_grouped_wick _ l hl]
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      by_cases hp : boundaryComponents P l=⊤
      · simp only [hp,ite_true]
        exact sum_coloredWishPairingWeight N M P γ hγ c
      · simp [hp]

local instance (P : FullPairing α) (γ : Perm α) : Decidable (WickConnected P γ) := Classical.propDecidable _

theorem coloredWishBoundary_connectedCumulant (N M : ℕ) (γ : Perm α) {f : α→Bool}
    (hγ : AlternatingCycle γ f) (l : α→β) (hl : Function.Surjective l) [Nonempty β]
    (hcycle : ∀ i j,l i=l j ↔ γ.SameCycle i j) (c : α→ι) :
    classicalCumulant expectation (coloredWishBoundaryPolynomial N M γ hγ l
      (fun i=>((hcycle i (γ i)).mpr ⟨1,by simp⟩).symm) c) univ=
      ∑ P : FullPairing α,if WickConnected P γ then
        (if colorRespect P c then wishPairTerm N M P γ hγ else 0) else 0 := by
  classical
  rw [coloredWishBoundary_classicalCumulant N M γ hγ l hl]
  simp_rw [connected_boundary_iff _ γ l hl hcycle]

end TruthMines.Core.Probability.GaussianWick.Wishart
