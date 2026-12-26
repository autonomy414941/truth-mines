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
    have sz : l.card = a.support.card := by
      rw [show l.card = (Finset.univ : Finset a.support).card from Multiset.card_map _ _,
        Finset.card_univ,Fintype.card_coe]
    have hs : a.support.card = 0 := sz.symm.trans (Multiset.card_eq_zero.mpr h)
    exact az (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hs))
  have balancing : (l.map ForestNode.value).sum = 0 := by
    funext z
    have hv := congrArg (evalAtRow z) bal
    simp only [evalAtoms,Finsupp.sum,map_sum,map_smul,map_zero,eval_line,smul_eq_mul] at hv
    rw [show (l.map ForestNode.value).sum = ∑ i, (f i).value from
      ForestNode.sum_indexedNodes f _,Finset.sum_apply]
    change (∑ i : a.support, lineValue b (a i.val) (i.val.val 0) (i.val.val 1) z) = 0
    rw [Finset.sum_coe_sort a.support (fun i => lineValue b (a i) (i.val 0) (i.val 1) z)]
    simpa only [lineValue,one_mul] using hv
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
    change x.μ = (l.map (fun y => (y.μ,y.n))).sum.1 at u
    rw [Multiset.fst_sum,Multiset.map_map] at u
    have hu : x.μ = ∑ i : a.support, (f i).μ := u.trans (ForestNode.sum_indexedNodes f _)
    change cost x.μ = _
    rw [hu,map_sum]
    change (∑ i : a.support, weightedIntegral F (Finsupp.single i.val.val (a i.val))) = _
    simp only [weightedIntegral_single]
    exact Finset.sum_coe_sort a.support (fun i => a i * F i.val)
  exact ecost ▸ wj

end TruthMines.Results.MorreyFlatRowSupport
end
