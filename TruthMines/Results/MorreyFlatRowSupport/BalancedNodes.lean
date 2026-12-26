module

public import TruthMines.Results.MorreyFlatRowSupport.ForestPair
public import TruthMines.Results.MorreyFlatRowSupport.SelectWeightedRows
public import TruthMines.Results.MorreyFlatRowSupport.ForestInduction
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Pi

/-! Selection and finite contraction on a multiset of actual tree roots. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport
namespace ForestNode
variable {P K : Set Row} {b : Row}

/-- If its affine functional vanishes identically, the root is on the
prescribed plane; finite positive root mass is essential. -/
theorem flat_of_value_zero (x : ForestNode P K b) (hv : x.value = 0) : x.p = b := by
  have h (v : Row) : area (x.p-b) v = 0 := by
    have hz := congrFun hv (x.q-v)
    simp only [value,lineValue,Pi.zero_apply,sub_sub_cancel] at hz
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt x.hw)
  have h₀ := h ![0,1]
  have h₁ := h ![1,0]
  ext i; fin_cases i <;> simp [area] at * <;> linarith

private theorem univ_two {I : Type*} [Fintype I] {i j : I} (h : i ≠ j) :
    ∃ r : Multiset I, Finset.univ.val = i ::ₘ j ::ₘ r := by
  classical
  let s : Multiset I := Finset.univ.val
  have hi : i ∈ s := Finset.mem_univ _
  have hj : j ∈ s.erase i := (Multiset.mem_erase_of_ne h.symm).2 (Finset.mem_univ _)
  exact ⟨(s.erase i).erase j, (Multiset.cons_erase hi).symm.trans
    (congrArg (i ::ₘ ·) (Multiset.cons_erase hj).symm)⟩

theorem choose_nodes {I : Type*} [Fintype I] [Nontrivial I] (i₀ : I)
    (hP : Convex ℝ P) (hK : Convex ℝ K) (ho : IsOpen K) (hb : b ∈ P)
    (f : I → ForestNode P K b) (hbal : ∀ z ∈ K, ∑ i, (f i).value z = 0) :
    ∃ i j : I, i ≠ j ∧ Mergeable (f i) (f j) := by
  classical
  by_cases hasflat : ∃ i, (f i).p = b
  · obtain ⟨i,hi⟩ := hasflat
    obtain ⟨j,hji⟩ := exists_ne i
    exact ⟨i,j,hji.symm,mergeable_at_anchor hP hK ho hb _ _ (by
      simp [value,lineValue,hi,area])⟩
  · have hn (i : I) : (f i).p ≠ b := fun h => hasflat ⟨i,h⟩
    rcases select_nonflat_rows i₀ ho b (fun i => (f i).p) (fun i => (f i).q)
        (fun i => (f i).w) (fun i => (f i).hw) hn (fun i => (f i).hq) hbal with
      ⟨i,j,hn,hz⟩ | ⟨i,j,hn,⟨s,hs,h₁,h₂⟩,⟨t,ht,h₃,h₄⟩⟩
    · exact ⟨i,j,hn,mergeable_at_anchor hP hK ho hb _ _ hz⟩
    · exact ⟨i,j,hn,mergeable_crossing hP hK ho hb _ _ hs ht h₁ h₂ h₃ h₄⟩

/-- A forest whose affine values sum to zero contracts to a root on the
plane, exactly preserves old atoms and their number, and adds at most two
correcting leaves per binary elimination. -/
theorem collapse (hP : Convex ℝ P) (hK : Convex ℝ K) (ho : IsOpen K) (hb : b ∈ P)
    (l : Multiset (ForestNode P K b)) (hne : l ≠ 0)
    (hbal : (l.map value).sum = 0) :
    ∃ x : ForestNode P K b, x.p = b ∧ (x.μ,x.n) = (l.map (fun y => (y.μ,y.n))).sum ∧
      x.k ≤ (l.map k).sum + 2*(l.card-1) := by
  classical
  apply reduce_balanced_forest value (fun x : ForestNode P K b => (x.μ,x.n)) k
    (fun x => x.p = b) flat_of_value_zero _ l hne hbal
  intro s hs bal
  let I := Fin s.toList.length
  have hlen : 2 ≤ s.toList.length := by simpa using hs
  let _ : Nontrivial I := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun he =>
    Nat.zero_ne_one (congrArg Fin.val he)⟩⟩
  let f : I → ForestNode P K b := s.toList.get
  have e : (Finset.univ.val.map f) = s := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hb' (z : Row) (_ : z ∈ K) : ∑ i, (f i).value z = 0 := by
    have all : ∑ i, (f i).value = 0 := by
      change (Finset.univ.val.map (value ∘ f)).sum = 0
      rw [← Multiset.map_map,e,bal]
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun all z
  obtain ⟨i,j,hij,m,hv,hd,hn,hk⟩ := choose_nodes (⟨0,by omega⟩ : I) hP hK ho hb f hb'
  obtain ⟨r,hr⟩ := univ_two hij
  refine ⟨f i,f j,m,r.map f,?_,hv,Prod.ext hd hn,hk⟩
  rw [← e,hr,Multiset.map_cons,Multiset.map_cons]

end ForestNode
end TruthMines.Results.MorreyFlatRowSupport
end
