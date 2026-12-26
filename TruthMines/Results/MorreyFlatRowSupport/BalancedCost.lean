module

public import TruthMines.Results.MorreyFlatRowSupport.WeightedJensen
public import TruthMines.Results.MorreyFlatRowSupport.MinorSpan
public import TruthMines.Results.MorreyFlatRowSupport.FinishTree
import Mathlib.Algebra.BigOperators.Pi

/-! Positive weights balanced in the translated first row and minor have
nonnegative cost against a rank-one convex function vanishing on that plane. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

private def evalAtRow (z : Row) : (Row × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.2 - area x.1 z
  map_add' := by rintro ⟨p,t⟩ ⟨q,s⟩; simp [area]; ring
  map_smul' := by rintro a ⟨p,t⟩; simp [area,smul_eq_mul,RingHom.id_apply]; ring

private theorem eval_line {P K : Set Row} (b z : Row) (i : RowIndex P K) :
    evalAtRow z (minorVector b i) = lineValue b 1 (i.val 0) (i.val 1) z := by
  simp [evalAtRow,minorVector,lineValue,area]; ring

theorem balanced_cost {P K : Set Row} (hP : Convex ℝ P) (hK : Convex ℝ K)
    (ho : IsOpen K) {b : Row} (hb : b ∈ P) (F : Mat₂ → ℝ)
    (hF : RankOneConvexOn (rowCylinder P K) F)
    (zero : ∀ A ∈ rowCylinder P K, A 0 = b → F A = 0)
    (a : RowIndex P K →₀ ℝ) (ha : ∀ i,0 ≤ a i)
    (bal : evalAtoms (minorVector b) a = 0) :
    0 ≤ evalAtoms (fun i : RowIndex P K => F i.val) a := by
  classical
  by_cases az : a = 0
  · simp [az]
  let f (i : a.support) := ForestNode.originalNode b i.val.val i.val.property (a i.val)
    (lt_of_le_of_ne (ha _) (Ne.symm (Finsupp.mem_support_iff.mp i.property)))
  let l := (Finset.univ : Finset a.support).val.map f
  have nonempty : l ≠ 0 := by
    intro h
    have hs : a.support.card = 0 := by simpa [l] using congrArg Multiset.card h
    exact az (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hs))
  have balancing : (l.map ForestNode.value).sum = 0 := by
    funext z
    have hv := congrArg (evalAtRow z) bal
    simp only [evalAtoms,Finsupp.sum,map_sum,map_smul,map_zero,eval_line,smul_eq_mul] at hv
    simpa [l,f,ForestNode.originalNode,ForestNode.value,lineValue,← Finset.sum,
      Multiset.map_map,Function.comp_def,Finset.sum_attach,mul_assoc] using hv
  obtain ⟨x,hx,data,_⟩ := ForestNode.collapse hP hK ho hb l nonempty balancing
  have hroot : F (rows x.p x.q) = 0 := zero _ ⟨x.hp,x.hq⟩ hx
  have wj := x.T.jensen_zero_slice F hF zero
  rw [hroot,mul_zero] at wj
  have u := congrArg Prod.fst data
  have ecost : weightedIntegral F x.μ = evalAtoms (fun i : RowIndex P K => F i.val) a := by
    let cost : AtomicMass →+ ℝ := {
      toFun := weightedIntegral F
      map_zero' := by simp [weightedIntegral]
      map_add' := weightedIntegral_add F }
    have hu := congrArg cost u
    simpa [cost,l,f,ForestNode.originalNode,← Finset.sum,Multiset.map_map,Function.comp_def,
      Finsupp.sum,evalAtoms,Finset.sum_attach,smul_eq_mul] using hu
  exact ecost ▸ wj

end TruthMines.Results.MorreyFlatRowSupport
end
