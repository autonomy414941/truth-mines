/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartColoredModel
public import TruthMines.Core.Probability.FreeProbability.WishartPermutationPairing

/-! # Native rectangular colored trace and reindexing identities -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.GaussianWick.Wishart
open scoped GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {α ι κ : Type*} [LinearOrder α] [Fintype α] [Fintype ι] [DecidableEq ι] [LinearOrder κ] [Fintype κ]

def doubleAssignments (N M : ℕ) : Assignments N M (@doubleSide α) ≃
    ((α→Fin N)×(α→Fin M)) where
  toFun x := (fun i=>row x (.inl i) rfl,fun i=>col x (.inr i) rfl)
  invFun xy := ⟨Sum.elim (Sum.inl ∘ xy.1) (Sum.inr ∘ xy.2),fun i=>by cases i <;> rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact (row_spec x (.inl i) rfl).symm
    | inr i => exact (col_spec x (.inr i) rfl).symm
  right_inv xy := by
    apply Prod.ext
    · funext i
      exact (Sum.inl.inj (row_spec (⟨Sum.elim (Sum.inl ∘ xy.1) (Sum.inr ∘ xy.2),fun i=>by cases i <;> rfl⟩ : Assignments N M (@doubleSide α))
        (.inl i) rfl)).symm
    · funext i
      exact (Sum.inr.inj (col_spec (⟨Sum.elim (Sum.inl ∘ xy.1) (Sum.inr ∘ xy.2),fun i=>by cases i <;> rfl⟩ : Assignments N M (@doubleSide α))
        (.inr i) rfl)).symm

theorem double_edge_row {N M : ℕ} (δ : Perm α) (x : Assignments N M (@doubleSide α)) (i : α) :
    edgeCoordinate (doubleBoundary δ) (doubleBoundary_alternating δ) x (.inl i)=
      ((doubleAssignments N M x).1 i,(doubleAssignments N M x).2 i) := by
  unfold edgeCoordinate
  rw [dite_eq_left (show doubleSide (.inl i)=false from rfl)]
  rfl

theorem double_edge_col {N M : ℕ} (δ : Perm α) (x : Assignments N M (@doubleSide α)) (i : α) :
    edgeCoordinate (doubleBoundary δ) (doubleBoundary_alternating δ) x (.inr i)=
      ((doubleAssignments N M x).1 (δ i),(doubleAssignments N M x).2 i) := by
  unfold edgeCoordinate
  rw [dite_eq_right (by simp [doubleSide] : doubleSide (.inr i)≠false)]
  rfl

theorem coloredWishTraceRaw_double (N M : ℕ) (δ : Perm α) (c : α→ι) (z : ι×(Fin N×Fin M)→ℂ) :
    coloredWishTraceRaw N M (doubleBoundary δ) (doubleBoundary_alternating δ) (c∘doubleProject) z=
      permTrace (fun i=>(rectangularMatrix N M (fun j=>z (c i,j))) *
        (rectangularMatrix N M (fun j=>z (c i,j)))ᴴ) δ := by
  classical
  unfold coloredWishTraceRaw permTrace
  calc
    _ = ∑ xy : (α→Fin N)×(α→Fin M),∏ i : α,
        z (c i,(xy.1 i,xy.2 i))*star (z (c i,(xy.1 (δ i),xy.2 i))) := by
      apply Fintype.sum_equiv (doubleAssignments N M)
      intro x
      rw [Fintype.prod_sum_type,prod_mul_distrib]
      congr 1
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      change (∑ y : α→Fin M,∏ i : α,z (c i,(x i,y i))*star (z (c i,(x (δ i),y i))))=
        ∏ i : α,(rectangularMatrix N M (fun j=>z (c i,j)) *
          (rectangularMatrix N M (fun j=>z (c i,j)))ᴴ) (x i) (x (δ i))
      rw [← Fintype.prod_sum (κ:=fun _ : α=>Fin M) (fun i j=>z (c i,(x i,j))*star (z (c i,(x (δ i),j))))]
      apply prod_congr rfl
      intro i _
      simp [Matrix.mul_apply,rectangularMatrix]

def wishAssignmentRelabel (N M : ℕ) (e : α≃κ) {f : α→Bool} {f' : κ→Bool}
    (hf : ∀ i,f' (e i)=f i) : Assignments N M f ≃ Assignments N M f' where
  toFun x := ⟨x.val∘e.symm,fun i=>by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply,x.property,hf]⟩
  invFun y := ⟨y.val∘e,fun i=>by rw [Function.comp_apply,y.property,hf]⟩
  left_inv x := Subtype.ext (funext (fun i=>by simp))
  right_inv y := Subtype.ext (funext (fun i=>by simp))

theorem wishAssignmentRelabel_apply (N M : ℕ) (e : α≃κ) {f : α→Bool} {f' : κ→Bool}
    (hf : ∀ i,f' (e i)=f i) (x : Assignments N M f) (i : α) :
    (wishAssignmentRelabel N M e hf x).val (e i)=x.val i := by
  simp [wishAssignmentRelabel]

theorem wishAssignmentRelabel_row (N M : ℕ) (e : α≃κ) {f : α→Bool} {f' : κ→Bool}
    (hf : ∀ i,f' (e i)=f i) (x : Assignments N M f) (i : α) (hi : f i=false) :
    row (wishAssignmentRelabel N M e hf x) (e i) (by rw [hf,hi])=row x i hi := by
  apply Sum.inl_injective (β:=Fin M)
  rw [← row_spec,← row_spec,wishAssignmentRelabel_apply]

theorem wishAssignmentRelabel_col (N M : ℕ) (e : α≃κ) {f : α→Bool} {f' : κ→Bool}
    (hf : ∀ i,f' (e i)=f i) (x : Assignments N M f) (i : α) (hi : f i=true) :
    col (wishAssignmentRelabel N M e hf x) (e i) (by rw [hf,hi])=col x i hi := by
  apply Sum.inr_injective (α:=Fin N)
  rw [← col_spec,← col_spec,wishAssignmentRelabel_apply]

theorem wishEdgeRelabel (N M : ℕ) (e : α≃κ) (γ : Perm α) (γ' : Perm κ)
    {f : α→Bool} {f' : κ→Bool} (hγ : AlternatingCycle γ f) (hγ' : AlternatingCycle γ' f')
    (hf : ∀ i,f' (e i)=f i) (he : ∀ i,γ' (e i)=e (γ i)) (x : Assignments N M f) (i : α) :
    edgeCoordinate γ' hγ' (wishAssignmentRelabel N M e hf x) (e i)=edgeCoordinate γ hγ x i := by
  unfold edgeCoordinate
  by_cases hi : f i=false
  · rw [dite_eq_left (by rw [hf,hi]),dite_eq_left hi]
    congr 1
    · exact wishAssignmentRelabel_row N M e hf x i hi
    · apply Sum.inr_injective (α:=Fin N)
      rw [← col_spec,← col_spec,he,wishAssignmentRelabel_apply]
  · rw [dite_eq_right (by rwa [hf]),dite_eq_right hi]
    congr 1
    · apply Sum.inl_injective (β:=Fin M)
      rw [← row_spec,← row_spec,he,wishAssignmentRelabel_apply]
    · exact wishAssignmentRelabel_col N M e hf x i (by cases h : f i <;> simp_all)

theorem coloredWishTraceRaw_relabel (N M : ℕ) (e : α≃κ) (γ : Perm α) (γ' : Perm κ)
    {f : α→Bool} {f' : κ→Bool} (hγ : AlternatingCycle γ f) (hγ' : AlternatingCycle γ' f')
    (hf : ∀ i,f' (e i)=f i) (he : ∀ i,γ' (e i)=e (γ i))
    (c : α→ι) (c' : κ→ι) (hc : ∀ i,c' (e i)=c i) (z : ι×(Fin N×Fin M)→ℂ) :
    coloredWishTraceRaw N M γ hγ c z=coloredWishTraceRaw N M γ' hγ' c' z := by
  unfold coloredWishTraceRaw
  apply Fintype.sum_equiv (wishAssignmentRelabel N M e hf)
  intro x
  apply Fintype.prod_equiv e
  intro i
  rw [hf,hc,wishEdgeRelabel N M e γ γ' hγ hγ' hf he x i]

end TruthMines.Core.Probability.GaussianWick.Wishart
