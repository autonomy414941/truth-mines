module

public import TruthMines.Results.FiveBody.SecondGeometry

/-!
# Charging both tests in the presence of a second binary

After reordering, the third particle in the work estimate need not be
the single particle in the double-binary coordinates.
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

variable (s : Sample hm A B U E ((scale n)^2000) q u t)
    (h : Large F (scale n)) (hn : MatchedCap hm B U G N) (hf : DirectCap hm E U G N F)
include s h hn hf

lemma second_charge (ha : Primary p G ((scale n)^2000) (q t)) (hb : Second p ((scale n)^2000) (q t))
    (hi : p 0 ≠ i) (hj : p 1 ≠ i) (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (hd : ‖q t i-(massesAt hm (p 0) (p 1)).center (q t (p 0)) (q t (p 1))‖ ≤ D) :
    DirectCharge F ((scale n)^2000) D
      ‖u t i-(massesAt hm (p 0) (p 1)).center (u t (p 0)) (u t (p 1))‖
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  let v := (scale n)^2000
  let X := labeled q u p
  let m := labelMasses M hm p
  have hv : 0 < v := s.positive
  have hp : 0 < D := lt_of_lt_of_le (by positivity) (show 1/v^2 ≤ D from hl)
  obtain ⟨hx,hx'⟩ := s.primary hn ha
  obtain ⟨hz,hz'⟩ := s.secondary hn hb
  obtain ⟨hc,ho,hμ,_⟩ := hf.labels p
  have hy : ‖X.third.u t‖ ≤ U*v := s.velocity.single s.guard _ hb.1
  obtain ⟨e,he⟩ := two_proximity (m := m) (X := X) (t := t) hp.le
    (hb.2.trans hl) (remaining p hi hj (q t)) hd
  have he' : ‖(doubleOuter X m e t).2.1.1‖ ≤ F*D :=
    he.trans (mul_le_mul_of_nonneg_right h.fixed hp.le)
  have hh : ∀ a, ‖(doubleCenters X m t a).2‖ ≤ U*v := by
    intro a
    fin_cases a
    · exact hx
    · exact hy
    · exact hz
  have hout : OuterBound (doubleOuter X m e t) (F*D) (F*v) (F*v) :=
    outer_bound ho hv.le (labeled_positions hm p le_rfl .two) hh (s.radius hf) he'
  have hg := other_speed (m := m) (X := X) (t := t) hv hf.velocity hμ hx hy hz
    (remaining p hi hj (u t))
  apply direct_charge hv hp h.pos (le_add_of_nonneg_right (by positivity)) hg
  exact two_cost h (s.invariant hc) hl hu X rfl m rfl e hout
    (hx'.mono (div_le_div_of_nonneg_right hf.coefficient (sq_nonneg _))
      (div_le_div_of_nonneg_right hf.coefficient hv.le))
    ⟨hz'.positive,hz'.length.trans hf.coefficient,hz'.energy.trans hf.coefficient⟩

lemma single_or_paid (ha : Primary p G ((scale n)^2000) (q t))
    (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (hd : ‖((labeled q u p).y (labelMasses M hm p)).q t‖ ≤ D) :
    (labeled q u p).Speeds (labelMasses M hm p) (U*(scale n)^2000) t ∨
    DirectCharge F ((scale n)^2000) D ‖((labeled q u p).y (labelMasses M hm p)).u t‖
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  rcases s.classify hn ha with hh|⟨f,h₀,h₁,hb⟩
  · exact Or.inl hh
  right
  have hp : Primary f G ((scale n)^2000) (q t) := by
    unfold Primary
    rw [h₀,h₁]
    exact ha
  have hi : f 0 ≠ p 2 := by rw [h₀]; exact p.injective.ne (by decide)
  have hj : f 1 ≠ p 2 := by rw [h₁]; exact p.injective.ne (by decide)
  have he := s.second_charge h hn hf hp hb hi hj hl hu
  rw [h₀,h₁] at he
  exact he hd

end Sample
end TruthMines.FiveBody
