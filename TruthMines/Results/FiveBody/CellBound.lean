module

public import TruthMines.Results.FiveBody.CellFactor

/-!
# Integral bounds for the four types of cells
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

set_option maxHeartbeats 1600000 in
theorem cell_bound {s : Shell} (hs : s.Pos) {F v : ℝ} (hF : 0 < F)
    (hv : 0 < v) (j : Test) :
    (∫⁻ a in cell hm p e s F v j, ENNReal.ofReal (weight hm p e v j a)) ≤
      factor hm p e F j * ENNReal.ofReal (s.Price F v j) := by
  obtain ⟨hV,hQ,hR,hr,hN,hD,hW,hL,hB,hJ⟩ := hs
  have hc := meas_cell hm p e s F v j
  have hz {a} (ha : a ∈ cell hm p e s F v j) := cell_center hm p e ha
  rw [factor,mul_assoc,← ENNReal.ofReal_mul (unit_nonneg hm p hF j)]
  cases j with
  | incoming =>
    simp only [weight,ENNReal.ofReal_one,setLIntegral_const,one_mul]
    refine le_trans (physical_incoming hm p .triple e hV.le hQ hR hB.le hF.le hr hN.le
      hL.le hF.le hD hW.le (center_meas F) hc (fun _ ha => hz ha) ?_) ?_
    · intro a ha w o y u x z ht
      obtain ⟨⟨he,hg,hy,hx,hp,ht',h₁,h₂⟩,hb,hd,hd',hw,hl⟩ := coords_test hm p e ha ht
      exact ⟨he,hg,hy,hx,hp,ht',hb,hd,hd',hw,h₁,h₂,hl⟩
    · simp only [freeFactor,unitCost,Shell.Price]
      apply le_of_eq
      congr 2
      ring
  | tube i b =>
    simp only [weight,ENNReal.ofReal_one,setLIntegral_const,one_mul]
    let m := labelMasses M hm p
    refine le_trans (physical_aimed hm p .triple e (lam := slope m b)
      hV.le hQ hR hF.le hr hN.le hL.le hF.le hD.le hW hJ.le
      (center_meas F) hc (fun _ ha => hz ha)
      (fun o => (axis m e i o).1) (fun o => (axis m e i o).2) ?_) ?_
    · intro a ha w o y u x z ht
      obtain ⟨⟨he,hg,hy,hx,hp,ht',h₁,h₂⟩,hb,ha',hn,hd,hw,hw',hl⟩ := coords_test hm p e ha ht
      exact ⟨he,hg,hy,hx,hp,ht',hb,ha',hn,hd,hw,hw',h₁,h₂,hl⟩
    · simp only [freeFactor,unitCost,Shell.Price]
      apply le_of_eq
      congr 2
      ring
  | direct =>
    simp only [weight,ENNReal.ofReal_one,setLIntegral_const,one_mul]
    refine le_trans (physical_direct hm p .triple e hV.le hQ hR hF.le hr hN.le
      hF.le hD.le hW.le (center_meas F) hc (fun _ ha => hz ha) ?_) ?_
    · intro a ha w y u o x z ht
      obtain ⟨hp,hy,hu⟩ := coords_direct hm p e ha ht
      exact ⟨hy,hu,hp⟩
    · simp only [freeFactor,unitCost,Shell.Price,directFactor]
      apply le_of_eq
      congr 2
      ring
  | double =>
    refine le_trans (physical_double hm p e hV.le hQ hR hF.le hr hN.le
      hF.le hv hF (center_meas F) hc (fun _ ha => hz ha) ?_) ?_
    · intro a ha w y u o x z ht
      obtain ⟨hp,hy,hu,hx⟩ := coords_direct hm p e ha ht
      exact ⟨hy,hu,hx,hp⟩
    · simp only [freeFactor,unitCost,Shell.Price,directFactor]
      apply le_of_eq
      congr 2
      ring

end PhaseChange
end TruthMines.FiveBody
