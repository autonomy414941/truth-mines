module

public import TruthMines.Results.FiveBody.ResidualBounds

/-!
# Coverage of the full corrected-work test
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

variable [DecidableEq ι] {n : ℕ}

namespace Sample

lemma hard_primary (s : Sample hm A B U E v q u t) (hg : A/2 ≤ G)
    (he : binding hm (q t) (u t) (p 0) (p 1) ≤ -(v^2/2)) :
    Primary p G v (q t) ∧ (labeled q u p).Closest (labelMasses M hm p) t := by
  let m := massesAt hm (p 0) (p 1)
  have hv := s.positive
  have ha := (s.param.large (p 0) (p 1)).2.1
  have hd := m.hard_bound hv he
  have hx : ‖q t (p 1)-q t (p 0)‖ ≤ (A/v^2)/2 :=
    (hd.trans (div_le_div_of_nonneg_right ha (sq_nonneg _))).trans_eq (div_right_comm _ _ _)
  have hh (i : ι) (h₀ : p 0 ≠ i) (h₁ : p 1 ≠ i) :
      1/v^2 ≤ ‖q t i-q t (p 0)‖ ∧ 1/v^2 ≤ ‖q t i-q t (p 1)‖ := by
    have hu := s.safe.exterior hv (p.injective.ne (by decide)) ha he ⟨i,h₀,h₁⟩
    have hp : 1/v^2 ≤ (A/v^2)/2 := by
      rw [div_right_comm A]
      exact div_le_div_of_nonneg_right (by linarith [s.param.size]) (sq_nonneg _)
    have ht := m.source_gap (q₁ := q t (p 0)) (q₂ := q t (p 1)) (P := q t i) hx hu
    exact ⟨hp.trans ht.1,hp.trans ht.2⟩
  refine ⟨⟨?_,hd.trans (div_le_div_of_nonneg_right (ha.trans hg) (sq_nonneg _))⟩,
    hard_closest hm p q u t hv s.safe ha he⟩
  rcases le_total ‖q t (p 1)-q t (p 0)‖ (1/v^2) with ha'|ha'
  · exact Or.inl ha'
  refine Or.inr ⟨fun i hi => ?_,fun i hi => ?_⟩
  · by_cases hj : p 1 = i
    · rwa [← hj]
    exact (hh i hi hj).1
  · by_cases hj : p 0 = i
    · rwa [← hj,norm_sub_rev]
    exact (hh i hj hi).2

lemma residual_data (s : Sample hm A B U E (k^2000) q u t)
    (h : Large F k) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
    (ha : Primary p G (k^2000) (q t))
    (hr : Residual (labeled q u p) (labelMasses M hm p) U k t) :
    let m := labelMasses M hm p
    let X := labeled q u p
    HitsInterior X m (k^800) t ∧ ‖X.rotation m t‖ ≤ k^7/2 ∧
    ‖X.momentum m t‖ ≤ N*k^2000 := by
  have hx := (s.primary hn ha).2
  have hp := hr.speeds.messenger.trans (show
      (labelMasses M hm p).triple.μ * (2*(U*k^2000)) ≤ N*k^2000 by
    linarith only [mul_le_mul_of_nonneg_right (hn.relative p) s.positive.le])
  exact ⟨hr.interior h hf.coefficient hx (hf.labels p).2.2.2,hr.wide h hf.coefficient hx hp,hp⟩

theorem hard_covered (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
    (hg : A/2 ≤ G) (hk : N+1 ≤ K) (C : ℝ)
    (he : binding hm (q t) (u t) (p 0) (p 1) ≤ -(((scale n)^2000)^2/2)) :
    Covered hm p q u ((scale n)^800) C K ((scale n)^1500) ((scale n)^7) ((scale n)^2000) t
      (ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) ((scale n)^2000) (q t) (u t)))
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  obtain ⟨ha,hc⟩ := s.hard_primary hg he
  rcases s.after_direct h hn hf ha (s.minimum hc) (s.distance hf h p) le_rfl with hh|hr
  · exact Or.inl hh.2
  obtain ⟨hi,hl,_⟩ := s.residual_data h hn hf ha hr
  refine Or.inr ⟨⟨hi,hl,?_⟩,Or.inr ⟨hc,le_rfl⟩⟩
  intro r hs hw
  rw [hs.2.1 hc] at hw
  exact hr.slow_spin h (s.primary hn ha).2 (zero_le_one.trans (hn.base.trans hn.ceiling)) hk hw

end Sample
end TruthMines.FiveBody
