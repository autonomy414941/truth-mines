module

public import TruthMines.Results.FiveBody.RoundedCover
public import TruthMines.Results.FiveBody.PhaseCost

/-!
# Paying arbitrary instantaneous rates by unrounded phase tests
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

lemma InRange.pos {x k : ℝ} (h : InRange k x) (hk : 0 < k) : 0 < x :=
  lt_of_lt_of_le (by positivity) h.1

lemma Shell.Bounded.pos {s : Shell} {k : ℝ} (h : s.Bounded k) (hk : 0 < k) :
    s.Pos := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := h
  exact ⟨hV.pos hk,hQ.pos hk,hR.pos hk,hr.pos hk,hN.pos hk,hD.pos hk,hW.pos hk,hL.pos hk,hB.pos hk,hJ.pos hk⟩

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

variable [DecidableEq ι]

theorem cost_pays {s : Shell} {F v : ℝ} {a : FullPhase ι} {j : Test} {n : ℕ}
    (hF : 0 < F) (hv : 0 < v) (hs : s.Bounded (scale n))
    (ha : a ∈ cell hm p e s F v j)
    (hb : let d := jacobi hm p j.group e a
          aligned s d.2.2.1.1 d.2.2.1.2 j)
    {r : ℝ} (hr : 0 ≤ r)
    (hp : r * s.Price F v j * (2^18 * scale n) ≤ weight hm p e v j a) :
    ENNReal.ofReal r ≤ cost hm F v n a := by
  obtain ⟨i,hi⟩ := hs.round
  have hk := scale_pos n
  apply le_trans _ (contribution_le hm p e F v j i a)
  apply contribution_pays hm p e (grid_pos i) hF hv hk (cell_round hm p e hi ha hb)
  refine le_trans ?_ hp
  have hh := hi.price (hs.pos hk) (grid_pos i) hF hv j
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hr) hk.le) ?_
  exact le_of_eq (by ring)

end PhaseChange
end TruthMines.FiveBody
