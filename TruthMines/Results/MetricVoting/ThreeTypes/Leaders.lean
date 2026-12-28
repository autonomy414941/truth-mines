module

public import TruthMines.Results.MetricVoting.ThreeTypes.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The leader columns at the reciprocal order pattern -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {i j k : I} {O : I → I → ℕ} {a x h b : Vec} {u : Slot → ℝ}

theorem Three.all (tr : Three i j k) (p : I → Prop) :
    (∀ v, p v) ↔ p i ∧ p j ∧ p k := by
  refine ⟨fun h => ⟨h i,h j,h k⟩,?_⟩
  rintro ⟨hi,hj,hk⟩ v
  rcases tr.cases v with rfl|rfl|rfl <;> assumption

private theorem values (tr : Three i j k) (ho : Valid O) (top : O i i = 0)
    (mid : O i j = 1) (x h b : Vec) :
    basic x h b (place O i) i = 0 ∧
    basic x h b (place O j) i = x i ∧
    basic x h b (place O k) i = x i+x j+(b k+h k) := by
  have last : O i k = 2 := by
    have d := (ho i).2 k
    have a₀ := (ho i).1.ne tr.ik
    have a₁ := (ho i).1.ne tr.jk
    simp [I] at d
    omega
  unfold basic
  simp only [tr.sum,place,past,tr.all,top,mid,last,mark]
  simp [tr.ij,tr.ik,tr.jk,tr.ij.symm,tr.ik.symm,tr.jk.symm,add_assoc]

theorem leader_bounds (tr : Three i j k) (ho : Valid O) (top : ∀ i, O i i = 0)
    (oi : O i j = 1) (oj : O j i = 1) (ok : O k i = 1)
    (ha : ∀ v, 0 ≤ a v) (hs : ∑ v, a v = 1)
    (hh : ∀ d, 0 ≤ h d) (hu : ∀ s, ¬Allowed O s → u s = 0)
    (x b : Vec) :
    let t := total u
    leader O a x h b u i + delay a u i ≤ a j*x j+a k*x k+(a j+a k)*t ∧
    leader O a x h b u j + delay a u j ≤
      (a i+a k)*x i+a k*x k+a k*(b j+h j)+(a i+a k)*t ∧
    leader O a x h b u k + delay a u k ≤
      (a i+a j)*(x i+x j+(b k+h k))+(a i+a j)*t := by
  dsimp only
  rw [with_delay hu hs,with_delay hu hs,with_delay hu hs]
  obtain ⟨ii,ij,ik⟩ := values tr ho (top i) oi x h b
  obtain ⟨jj,ji,jk⟩ := values tr.swap ho (top j) oj x h b
  obtain ⟨kk,ki,kj⟩ := values tr.rot.rot ho (top k) ok x h b
  have l (d : I) := income_le ha hh x b (place O d)
  have li := l i
  have lj := l j
  have lk := l k
  rw [tr.sum,ii,ji,ki] at li
  rw [tr.sum,ij,jj,kj] at lj
  rw [tr.sum,ik,jk,kk] at lk
  rw [tr.sum] at hs
  have eq := congrArg (fun z => z*total u) hs
  exact ⟨by linarith only [li,eq],by linarith only [lj,eq],by linarith only [lk,eq]⟩

end TruthMines.MetricVoting.ThreeTypes
