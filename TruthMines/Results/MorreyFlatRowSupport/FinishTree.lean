module

public import TruthMines.Results.MorreyFlatRowSupport.BalancedNodes
public import TruthMines.Results.MorreyFlatRowSupport.TaggedLeaves
public import TruthMines.Results.MorreyFlatRowSupport.CenteredBalance
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Assemble the forest of labelled original atoms, collapse it and recenter
its root to the *prescribed* mean. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport
namespace ForestNode

open Filter Topology

theorem rows_self (A : Mat₂) : rows (A 0) (A 1) = A := by
  ext i j
  fin_cases i <;> simp [rows]

def originalNode {P K : Set Row} (b : Row) (A : Mat₂)
    (hA : A ∈ rowCylinder P K) (w : ℝ) (hw : 0 < w) : ForestNode P K b where
  w := w
  p := A 0
  q := A 1
  hw := hw
  hp := hA.1
  hq := hA.2
  μ := Finsupp.single A w
  ν := 0
  n := 1
  k := 0
  T := by rw [rows_self]; exact .original A hA w hw

theorem sum_indexedNodes {I X M : Type*} [Fintype I] [AddCommMonoid M]
    (f : I → X) (g : X → M) :
    (((Finset.univ : Finset I).val.map f).map g).sum = ∑ i, g (f i) := by
  rw [Multiset.map_map]
  rfl

theorem complete_tagged (P K : Set Row) (A : Mat₂) (μ : AtomicMass)
    (hP : Convex ℝ P) (ho : IsOpen K) (hK : Convex ℝ K) (hA : A ∈ rowCylinder P K)
    (hpos : ∀ a, 0 ≤ μ a) (hw : 0 < μ.mass) (hs : ∀ a ∈ μ.support, a ∈ rowCylinder P K)
    (hm : μ.moment = μ.mass • A) (hd : μ.detMoment = μ.mass*A.det) :
    ∃ ν : AtomicMass, ∃ k : ℕ, k ≤ 2*μ.support.card-1 ∧
      ν.moment = ν.mass • A ∧
      CompletedTree (rowCylinder P K) (A 0) (μ.mass+ν.mass) A μ ν μ.support.card k := by
  classical
  let N := ForestNode P K (A 0)
  let f (i : μ.support) : N :=
    originalNode (A 0) i.val (hs i.val i.property) (μ i.val)
      (lt_of_le_of_ne (hpos _) (Ne.symm (Finsupp.mem_support_iff.mp i.property)))
  let l := (Finset.univ : Finset μ.support).val.map f
  have size : l.card = μ.support.card := by
    rw [show l.card = (Finset.univ : Finset μ.support).card from Multiset.card_map _ _,
      Finset.card_univ,Fintype.card_coe]
  have nonempty : l ≠ 0 := by
    intro h
    have hz : μ.support.card = 0 := by simpa [h] using size.symm
    have hz' : μ = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hz)
    simp [hz',AtomicMass.mass] at hw
  have bal : (l.map value).sum = 0 := by
    funext z
    have h := balanced_lineValues μ A hm hd z
    rw [show (l.map value).sum = ∑ i, (f i).value from sum_indexedNodes f _, Finset.sum_apply]
    change ∑ i : μ.support, lineValue (A 0) (μ i.val) (i.val 0) (i.val 1) z = 0
    rw [Finset.sum_coe_sort μ.support (fun B => lineValue (A 0) (μ B) (B 0) (B 1) z)]
    exact h
  obtain ⟨x,hb,dat,cost⟩ := collapse hP hK ho hA.1 l nonempty bal
  have original : x.μ = μ := by
    have d := congrArg Prod.fst dat
    change x.μ = (l.map (fun y => (y.μ,y.n))).sum.1 at d
    rw [Multiset.fst_sum,Multiset.map_map] at d
    calc
      x.μ = ∑ i : μ.support, Finsupp.single i.val (μ i.val) :=
        d.trans (sum_indexedNodes f _)
      _ = μ := (Finset.sum_coe_sort μ.support (fun B => Finsupp.single B (μ B))).trans
        (Finsupp.sum_single μ)
  have count : x.n = μ.support.card := by
    have d := congrArg Prod.snd dat
    change x.n = (l.map (fun y => (y.μ,y.n))).sum.2 at d
    rw [Multiset.snd_sum,Multiset.map_map] at d
    calc
      x.n = ∑ _i : μ.support, 1 := d.trans (sum_indexedNodes f _)
      _ = μ.support.card := by simp only [Finset.sum_const,Finset.card_univ,
          Fintype.card_coe,nsmul_eq_mul,mul_one,Nat.cast_id]
  have ck : x.k ≤ 2*(μ.support.card-1) := by
    have kz : (l.map k).sum = 0 := (sum_indexedNodes f k).trans (Finset.sum_const_zero)
    simpa only [kz,zero_add,size] using cost
  obtain ⟨m,hmx,hy⟩ := ((eventually_gt_atTop x.w).and
    (eventually_correctionRow ho hA.2 x.w x.q)).exists
  have zero : area (x.p-A 0) (x.q-A 1) = 0 := by simp [hb,area]
  let y := dilute hP hK hA.1 x (A 1) m hmx zero hy
  obtain ⟨yu,yn,yk,_,yq,yp,_⟩ := dilute_data hP hK hA.1 x (A 1) m hmx zero hy
  change y.μ = _ at yu
  change y.n = _ at yn
  change y.k = _ at yk
  change y.q = _ at yq
  change y.p = _ at yp
  have root : rows y.p y.q = A := by
    rw [yp,yq,hb]
    simpa [transportedFirst] using rows_self A
  have T := y.T
  rw [root,yu,original,yn,count] at T
  obtain ⟨cor,wm⟩ := T.corrected_mean hm
  rw [wm] at T
  refine ⟨y.ν,y.k,?_,cor,T⟩
  have hc : μ.support.card ≠ 0 := by
    intro e
    exact nonempty (Multiset.card_eq_zero.mp (size.trans e))
  omega

end ForestNode
end TruthMines.Results.MorreyFlatRowSupport
end
