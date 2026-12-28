module

public import TruthMines.Results.FiveBody.ShellGrid

/-!
# Stability under dyadic rounding

In the tube estimate the momentum in the denominator increases, which
helps. All remaining scale-dependent factors have total degree at most 18.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

namespace Shell

variable {s t : Shell} {F v : ℝ}

set_option maxHeartbeats 800000 in
lemma Rounds.price (h : s.Rounds t) (hs : s.Pos) (ht : t.Pos)
    (hF : 0 < F) (hv : 0 < v) (j : Test) :
    t.Price F v j ≤ 2^18 * s.Price F v j := by
  obtain ⟨aV,aQ,aR,ar,aN,aD,aW,aL,aB,aJ⟩ := h
  have hp := hs.price hF hv j
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := hs
  obtain ⟨gV,gQ,gR,gr,gN,gD,gW,gL,gB,gJ⟩ := ht
  have hl : F+t.L ≤ 2*(F+s.L) := by linarith only [aL.2,hF]
  have hn : F+t.N ≤ 2*(F+s.N) := by linarith only [aN.2,hF]
  have ha : t.L+t.N ≤ 2*(s.L+s.N) := by linarith only [aL.2,aN.2]
  have hm : min t.N t.L ≤ 2*min s.N s.L := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min aN.2 aL.2
  have ⟨lV,uV⟩ := aV
  have ⟨lQ,uQ⟩ := aQ
  have ⟨lR,uR⟩ := aR
  have ⟨lr,ur⟩ := ar
  have ⟨lN,uN⟩ := aN
  have ⟨lD,uD⟩ := aD
  have ⟨lW,uW⟩ := aW
  have ⟨lL,uL⟩ := aL
  have ⟨lB,uB⟩ := aB
  have ⟨lJ,uJ⟩ := aJ
  cases j with
  | incoming =>
    refine le_trans (b := 2^15*s.Price F v .incoming) ?_
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
    simp only [Price]
    calc
      _ ≤ (2*s.V)^2 * (2*(F+s.L))^3 * (2*s.B) * (2*s.Q) * (2*s.R) *
          (2*s.D) * (2*s.W) * (2*(s.L+s.N))^2 * (2*min s.N s.L) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring
  | tube i b =>
    refine le_trans (b := 2^17*s.Price F v (.tube i b)) ?_
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
    simp only [Price]
    calc
      _ ≤ (2*s.V)^3 * (2*(F+s.L))^3 * (2*s.Q)^2 * (2*s.R) * (2*s.D) *
          (2*(s.L+s.N))^2 * (2*s.J)^2 / s.W * (2*min s.N s.L) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring
  | direct =>
    simp only [Price]
    calc
      _ ≤ (2*s.D)^3 * (2*s.W)^3 * (2*s.V)^3 * (2*(F+s.N))^3 * (2*s.Q)^2 *
          (2*s.R) * (2*s.N) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring
  | double =>
    refine le_trans (b := 2^12*s.Price F v .double) ?_
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
    simp only [Price]
    calc
      _ ≤ 1/v^3 * (2*s.V)^3 * (2*(F+s.N))^3 * (2*s.Q)^2 *
          (2*s.R) * (2*s.N) * (2*s.r)^2 := by
        gcongr
      _ = _ := by ring

end Shell

end PhaseChange
end TruthMines.FiveBody
