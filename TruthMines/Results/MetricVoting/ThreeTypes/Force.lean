module

public import TruthMines.Results.MetricVoting.ThreeTypes.Tally
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forcing a uniform lower bound by three lists with a finely divided tail -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset Mesh
open scoped Classical

structure Plan (x y z v a b c k g D r M : ℝ) : Prop extends Layout a b c k g D r where
  xn : 0 ≤ x
  yn : 0 ≤ y
  zn : 0 ≤ z
  vp : 0 < v
  sum : x+y+z+v=1
  gap : g*v=b*z
  X : M = (b+c)*(y+z+v)
  Y : M = a*(x+z+v)+c*(z+v)
  Z : M = a*(x+v)+b*(y+v*k)
  T : M = a*x+b*y+c*z+v*D

namespace Plan

open Witness

variable {J : Type} [Fintype J] {a b c k g D r x y z v M ε R : ℝ}
  (s : Plan x y z v a b c k g D r M) {p : Lottery J} {t : J → Site a b c k g D}

include s

private theorem leading (acc : Accurate p t ε) (i : I) :
    let w := weights p x y z v
    M ≤ a*tally w (first t) (.inl i) + b*tally w (middle t) (.inl i) +
      c*tally w (last t) (.inl i) := by
  obtain ⟨f₀,f₁,f₂,h₀,h₁,h₂,l₀,l₁,l₂⟩ := heads s.toLayout p t x y z v
  dsimp only
  have tr : Three 0 1 2 := ⟨by decide,by decide,by decide⟩
  rcases tr.cases i with rfl|rfl|rfl
  · rw [f₀,h₀,l₀,s.X]
    exact le_of_eq (by ring)
  · rw [f₁,h₁,l₁,s.Y]
    exact le_of_eq (by ring)
  · rw [f₂,h₂,l₂,s.Z]
    linarith only [mul_le_mul_of_nonneg_left acc.early (mul_pos s.b0 s.vp).le]

private theorem trailing (acc : Accurate p t ε) (j : J) :
    let w := weights p x y z v
    M-2*v*ε ≤ a*tally w (first t) (.inr j) + b*tally w (middle t) (.inr j) +
      c*tally w (last t) (.inr j) := by
  obtain ⟨f,h,l⟩ := tails s.toLayout p t s.vp.le x y z j
  dsimp only
  have he := (t j).plane
  linarith only [mul_le_mul_of_nonneg_left f s.a0.le,mul_le_mul_of_nonneg_left h s.b0.le,
    mul_le_mul_of_nonneg_left l s.c0.le,mul_le_mul_of_nonneg_left (acc.x j) s.vp.le,
    mul_le_mul_of_nonneg_left (acc.y j) s.vp.le,mul_le_mul_of_nonneg_left (acc.z j) s.vp.le,
    congrArg (fun q : ℝ => q*v) he,congrArg (fun q : ℝ => q*v*ε) s.total,
    congrArg (fun q : ℝ => q*mark (¬(t j).early)) s.gap,s.T]

theorem finite (h : Equidistant R) (he : 0 < ε) :
    2*(M-2*v*ε) ≤ (max R 2 - 1)*(1-a*x-b*y-c*z) := by
  obtain ⟨J,inst,p,t,acc⟩ := tail s.toLayout he
  let freq : Vec := ![a,b,c]
  have nn (i : I) : 0 ≤ freq i := by
    fin_cases i
    · exact s.a0.le
    · exact s.b0.le
    · exact s.c0.le
  have tot : ∑ i, freq i = 1 := by simpa [freq,I,Fin.sum_univ_succ,← add_assoc] using s.total
  obtain ⟨j,hj⟩ := required h (weights_nn p s.xn s.yn s.zn s.vp.le) (weight_sum p s.sum)
    nn tot (Witness.favorites s.toLayout t)
  have low : M-2*v*ε ≤ ∑ i, freq i * tally (weights p x y z v) (orders t i) j := by
    conv_rhs => simp [freq,I,Fin.sum_univ_succ,orders,← add_assoc]
    cases j with
    | inl i =>
      exact le_trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) s.vp.le) he.le))
        (s.leading acc i)
    | inr j => exact s.trailing acc j
  have top : (1-∑ i, freq i * weights p x y z v (.inl i)) = 1-a*x-b*y-c*z := by
    simp [weights,freq,I,Fin.sum_univ_succ]
    ring
  rw [top] at hj
  exact le_trans (mul_le_mul_of_nonneg_left low (by norm_num)) hj

theorem force (h : Equidistant R) : 2*M ≤ (max R 2 - 1)*(1-a*x-b*y-c*z) := by
  by_contra! hlt
  let E := 2*M - (max R 2 - 1)*(1-a*x-b*y-c*z)
  have pos : 0 < E := sub_pos.mpr hlt
  have den : 0 < 8*v := mul_pos (by norm_num) s.vp
  have hn := s.finite h (div_pos pos den)
  have eq := div_mul_cancel₀ E den.ne'
  unfold E at hn eq
  linarith only [eq,hlt,hn]

end Plan

end TruthMines.MetricVoting.ThreeTypes
