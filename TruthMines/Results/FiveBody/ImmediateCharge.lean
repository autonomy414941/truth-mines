module

public import TruthMines.Results.FiveBody.SecondCharge

/-!
# Immediate charge or an isolated interior state

A configuration outside the direct windows has both a small internal
distance and a large exterior clearance. The smaller distance threshold
applies when the messenger momentum is below the fast-pass cutoff.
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

structure Residual (X : System) (m : Masses) (U k t : ℝ) : Prop where
  speeds : X.Speeds m (U*k^2000) t
  isolated : 4*k^800 < X.clearance₃ m t
  small : ‖(X.y m).q t‖ < 1/k^1996
  slow : 1+‖X.momentum m t‖ < k^1500 → ‖(X.y m).q t‖ < 1/k^3000

variable [DecidableEq ι] {n : ℕ}

namespace Sample

variable (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
include s h hn hf

lemma immediate {P W : ℝ} (ha : Primary p G ((scale n)^2000) (q t))
    (hs : (labeled q u p).Speeds (labelMasses M hm p) (U*(scale n)^2000) t)
    (hd : ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D)
    (hw : ‖(labeled q u p).momentum (labelMasses M hm p) t‖ ≤ W)
    (hp : (labeled q u p).clearance₃ (labelMasses M hm p) t ≤ P)
    (hh : Direct F (scale n) D W P) :
    DirectCharge F ((scale n)^2000) D ‖((labeled q u p).y (labelMasses M hm p)).u t‖
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  let v := (scale n)^2000
  let X := labeled q u p
  let m := labelMasses M hm p
  have hv : 0 < v := s.positive
  obtain ⟨e,he⟩ := near_edge X m t
  obtain ⟨hc,ho,_⟩ := hf.labels p
  have hout : OuterBound (outside X m e t) P (F*v) (F*v) :=
    outer_bound ho hv.le (triple_position hm p le_rfl) (center_speed hs.outer)
      (s.radius hf) (he.le.trans hp)
  have hy : ‖(X.y m).u t‖ ≤ F*v*1 := by
    rw [mul_one]
    exact (norm_sub_le_of_le hs.third hs.first).trans (by
      linarith only [mul_le_mul_of_nonneg_right hf.velocity hv.le])
  have hx := (s.primary hn ha).2
  have hx' : Core X m t (F/v^2) (F/v) := hx.mono
    (div_le_div_of_nonneg_right hf.coefficient (sq_nonneg _))
    (div_le_div_of_nonneg_right hf.coefficient hv.le)
  have hh' : 0 < D := lt_of_lt_of_le (by positivity) (show 1/v^2 ≤ D from hh.lower)
  apply direct_charge hv hh' h.pos le_rfl hy
  rw [mul_one]
  exact chart_cost h (s.invariant hc) e .direct _ _ rfl (hh.range h) hout hx'
    ⟨hd,hw⟩ trivial (by have := h.pos; have := h.kpos; unfold directRate; positivity) (hh.budget h)

lemma after_direct (ha : Primary p G ((scale n)^2000) (q t))
    (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (hd : ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D) :
    DirectCharge F ((scale n)^2000) D ‖((labeled q u p).y (labelMasses M hm p)).u t‖
      (cost hm F ((scale n)^2000) n (q t,u t)) ∨
    Residual (labeled q u p) (labelMasses M hm p) U (scale n) t := by
  let k := scale n
  let X := labeled q u p
  let m := labelMasses M hm p
  rcases s.single_or_paid h hn hf ha hl hu hd with hs|hp
  · have hv := s.positive
    have hm : ‖X.momentum m t‖ ≤ F*k^2000 := hs.messenger.trans (by
      have hh := (hn.relative p).trans hf.coefficient
      change 2*m.triple.μ*U ≤ F at hh
      change m.triple.μ * (2*(U*k^2000)) ≤ _
      linarith only [mul_le_mul_of_nonneg_right hh hv.le])
    have hs' : X.clearance₃ m t ≤ F*k^2000 :=
      (min_le_left _ _).trans ((positions_separation (le_refl ‖q t‖) (p 3) (p 4)).trans (s.radius hf))
    have hg : 1 ≤ F*k^2000 := one_le_mul_of_one_le_of_one_le h.one s.unit
    have hq : 1 ≤ F*k^800 := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.base)
    have h₁ : F*k^800 ≤ F*k^2000 := mul_le_mul_of_nonneg_left (h.power (by decide)) h.pos.le
    by_cases hnear : X.clearance₃ m t ≤ 4*k^800
    · have hnear' := hnear.trans (mul_le_mul_of_nonneg_right hf.fixed (pow_nonneg h.kpos.le _))
      exact Or.inl (s.immediate h hn hf ha hs hd hm hnear'
        ⟨hl,hu,hg,le_rfl,hq,h₁,Or.inl le_rfl⟩)
    by_cases hfar : 1/k^1996 ≤ D
    · exact Or.inl (s.immediate h hn hf ha hs hd hm hs'
        ⟨hl,hu,hg,le_rfl,hg,le_rfl,Or.inr (Or.inl hfar)⟩)
    by_cases hm' : 1+‖X.momentum m t‖ < k^1500 ∧ 1/k^3000 ≤ D
    · have hw : ‖X.momentum m t‖ ≤ F*k^1500 :=
        ((le_add_of_nonneg_left zero_le_one).trans hm'.1.le).trans
          (le_mul_of_one_le_left (pow_nonneg h.kpos.le _) h.one)
      exact Or.inl (s.immediate h hn hf ha hs hd hw hs' ⟨hl,hu,
        one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ h.base),
        mul_le_mul_of_nonneg_left (h.power (by decide)) h.pos.le,hg,le_rfl,
        Or.inr (Or.inr ⟨hm'.2,le_rfl⟩)⟩)
    exact Or.inr ⟨hs,lt_of_not_ge hnear,hd.trans_lt (lt_of_not_ge hfar),
      fun hb => hd.trans_lt (lt_of_not_ge fun hh => hm' ⟨hb,hh⟩)⟩
  · exact Or.inl hp

end Sample
end TruthMines.FiveBody
