module

public import TruthMines.Results.MetricVoting.ThreeTypes.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixing two uniforms and a decreasing step density

This proves the test-function implication needed from Wang and Wang,
*Joint Mixability*, Theorem 3.2. At a maximizer, two terminal intervals
and the shorter uniform component give the comparison, with no passage
to a limiting coupling.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes.Mix

variable {F G H : Axis} {m A B C d p D t : ℝ}

private theorem choose_ends (a : A ≤ m) (b : B ≤ m) (hd : 0 ≤ d)
    (low : d < D) (high : D < m) (eq : A+B+D=2*m) :
    ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ u < A ∧ v < B ∧ u+v=D-d ∧
      A-u ≤ m-(u+v) ∧ B-v ≤ m-(u+v) := by
  rcases le_or_gt A (m-D+d) with h|h
  · exact ⟨0,D-d,by norm_num,sub_nonneg.mpr low.le,by linarith,
      by linarith,by ring,by linarith,by linarith⟩
  exact ⟨A-(m-D+d),m-A,by linarith,sub_nonneg.mpr a,by linarith,
    by linarith,by ring,by linarith,by linarith⟩

private theorem at_best (h : Bound F G H m t) (fit : Fits F G H m A B C d p)
    (best : Upper F G H m (score F G H A B C d p))
    (other : Upper G H F m (score F G H A B C d p))
    (third : Upper H F G m (score F G H A B C d p)) :
    score F G H A B C d p ≤ t := by
  let D := blend p C d
  have eq : A+B+D=2*m := fit.eq
  obtain ⟨low,high⟩ := between_blend fit.pn fit.pu fit.le
  change d ≤ D at low
  change D ≤ C at high
  have basic := h.plain fit.x.bound fit.y.bound (high.trans fit.z.bound) eq
    fit.x.cap fit.y.cap (high.trans fit.z.cap)
  have plain (e : blend p (H.pre C) (H.pre d) = H.pre D) : score F G H A B C d p ≤ t := by
    rwa [score,e]
  rcases low.eq_or_lt with he|low
  · apply plain
    have hz : p*(C-d) = 0 := by unfold D blend at he; linarith
    rcases mul_eq_zero.mp hz with hp|hc
    · simp [← he,hp,blend]
    rw [← he,sub_eq_zero.mp hc,blend]
    ring
  rcases high.eq_or_lt with he|high
  · apply plain
    have hz : (1-p)*(C-d) = 0 := by unfold D blend at he; linarith
    rcases mul_eq_zero.mp hz with hp|hc
    · simp [he,← sub_eq_zero.mp hp,blend]
    rw [he,sub_eq_zero.mp hc,blend]
    ring
  let τ := (H.pre C - H.pre d)/(C-d)
  have slope : H.pre C - H.pre d = τ*(C-d) :=
    (div_mul_cancel₀ _ (sub_pos.mpr (low.trans high)).ne').symm
  have lt := high.trans_le fit.z.cap
  obtain ⟨u,v,hu,hv,lu,lv,add,au,bv⟩ := choose_ends fit.x.cap fit.y.cap fit.lo low lt eq
  have uf := terminal fit best other rfl low high slope hu lu
  have fit' : Fits G F H m B A C d p :=
    ⟨fit.y,fit.x,fit.z,fit.lo,fit.le,fit.pn,fit.pu,by rw [add_comm B A,fit.eq]⟩
  have same : score G F H B A C d p = score F G H A B C d p := by
    unfold score; rw [add_comm (G.pre B)]
  have vg := terminal fit' (same.symm ▸ best.swap) (same.symm ▸ third.swap) rfl low high slope hv lv
  have lower := h.uniform (x:=u) (y:=v) (z:=0) (A:=A-u) (B:=B-v) (C:=d) hu hv le_rfl
    (by simpa using fit.x.bound) (by simpa using fit.y.bound)
    (by simpa using fit.le.trans fit.z.bound) (by linarith)
    (by simpa using au) (by simpa using bv) (by linarith)
  simp only [add_sub_cancel,zero_add] at lower
  unfold score
  have he : blend p (H.pre C) (H.pre d) = H.pre d + τ*(D-d) := on_chord slope p
  change _ + H.pre d ≤ t at lower
  linarith only [lower,uf,vg,he,congrArg (fun r : ℝ => r*τ) add]

theorem Bound.mixed (h : Bound F G H m t) (fit : Fits F G H m A B C d p) :
    score F G H A B C d p ≤ t := by
  obtain ⟨a₁,b₁,c₁,d₁,p₁,f₁,h₁⟩ := maximum fit
  obtain ⟨a₂,b₂,c₂,d₂,p₂,f₂,h₂⟩ := maximum fit.cycle
  obtain ⟨a₃,b₃,c₃,d₃,p₃,f₃,h₃⟩ := maximum fit.cycle.cycle
  have le := h₁ _ _ _ _ _ fit
  rcases le_total (score F G H a₁ b₁ c₁ d₁ p₁) (score G H F a₂ b₂ c₂ d₂ p₂) with h₁₂|h₂₁
  · rcases le_total (score G H F a₂ b₂ c₂ d₂ p₂) (score H F G a₃ b₃ c₃ d₃ p₃) with h₂₃|h₃₂
    · exact le.trans (h₁₂.trans (h₂₃.trans
        (at_best h.cycle.cycle f₃ h₃ (h₁.mono (h₁₂.trans h₂₃)) (h₂.mono h₂₃))))
    exact le.trans (h₁₂.trans (at_best h.cycle f₂ h₂ (h₃.mono h₃₂) (h₁.mono h₁₂)))
  rcases le_total (score F G H a₁ b₁ c₁ d₁ p₁) (score H F G a₃ b₃ c₃ d₃ p₃) with h₁₃|h₃₁
  · exact le.trans (h₁₃.trans
      (at_best h.cycle.cycle f₃ h₃ (h₁.mono h₁₃) (h₂.mono (h₂₁.trans h₁₃))))
  exact le.trans (at_best h f₁ h₁ (h₂.mono h₂₁) (h₃.mono h₃₁))

end TruthMines.MetricVoting.ThreeTypes.Mix
