module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAdjacent

/-!
# Sufficient bounds on smaller Wilson tori

For each row of the table the same argument works after multiplying
every length by any common positive integer. The input can be a
purity ratio, a bound on a single trace relative to one mode, or
two consecutive trace powers. All rows use rational arithmetic.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open WilsonThermal

variable {N n s : ℕ} [NeZero n] [NeZero s] {β x : ℝ}

theorem NearRoute.mode (h : NearRoute n x) (hβ : 0 ≤ β)
    (hv : Dominated N hβ (n*s) ((n+1)*s) ((n+1)*s) ((n+1)*s) x) :
    seam N β (n*s) ≤ 0.03 :=
  h.close hβ hv.ratio_le

theorem NearRoute.consecutive (h : NearRoute n x) (hβ : 0 ≤ β)
    (hv : box N β (n*s) ((n+1)*s) ((n+1)*s) ((n+1)*s) ^ (n+1) ≤
      (1+x) * box N β ((n+1)*s) ((n+1)*s) ((n+1)*s) ((n+1)*s) ^ n) :
    seam N β (n*s) ≤ 0.03 := by
  let T := transfer N (axes ((n+1)*s) ((n+1)*s) ((n+1)*s)) hβ
  have hm : T.Z (n*s)^(n+1) ≤ (1+x) * T.Z ((n+1)*s)^n := by
    rwa [to_box, to_box]
  obtain ⟨i, hi, hf, he⟩ :=
    T.adjacent_envelope (NeZero.pos s) (NeZero.pos n) (Nat.lt_succ_self _) hm
  rw [Nat.cast_succ] at he
  apply h.mode hβ
  exact ⟨i, hi, by linarith only [he, mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) n)]⟩

theorem near2 : NearRoute 2 0.0049 := by
  refine ⟨0.0069819,0.0101008,?_,?_,?_⟩
  · exact ⟨0.141,0.086,by norm_num⟩
  · exact ⟨0.168,0.103,by norm_num⟩
  · exact ⟨0.203,0.126,by norm_num⟩

theorem near3 : NearRoute 3 0.00255 := by
  refine ⟨0.0044045,0.0078936,?_,?_,?_⟩
  · exact ⟨0.249,0.168,by norm_num⟩
  · exact ⟨0.299,0.205,by norm_num⟩
  · exact ⟨0.365,0.256,by norm_num⟩

theorem near4 : NearRoute 4 0.00154 := by
  refine ⟨0.0030721,0.0064898,?_,?_,?_⟩
  · exact ⟨0.334,0.242,by norm_num⟩
  · exact ⟨0.398,0.293,by norm_num⟩
  · exact ⟨0.481,0.363,by norm_num⟩

theorem near5 : NearRoute 5 0.001 := by
  refine ⟨0.0022373,0.0053937,?_,?_,?_⟩
  · exact ⟨0.399,0.302,by norm_num⟩
  · exact ⟨0.469,0.362,by norm_num⟩
  · exact ⟨0.561,0.445,by norm_num⟩

theorem near6 : NearRoute 6 0.00071 := by
  refine ⟨0.0017564,0.0047568,?_,?_,?_⟩
  · exact ⟨0.453,0.355,by norm_num⟩
  · exact ⟨0.527,0.421,by norm_num⟩
  · exact ⟨0.624,0.512,by norm_num⟩

theorem near7 : NearRoute 7 0.00052 := by
  refine ⟨0.0014048,0.0042078,?_,?_,?_⟩
  · exact ⟨0.496,0.4,by norm_num⟩
  · exact ⟨0.572,0.469,by norm_num⟩
  · exact ⟨0.67,0.565,by norm_num⟩

theorem near8 : NearRoute 8 0.00039 := by
  refine ⟨0.0011371,0.0037176,?_,?_,?_⟩
  · exact ⟨0.531,0.437,by norm_num⟩
  · exact ⟨0.607,0.508,by norm_num⟩
  · exact ⟨0.706,0.607,by norm_num⟩

theorem near10 : NearRoute 10 0.00024 := by
  refine ⟨0.0007992,0.0030447,?_,?_,?_⟩
  · exact ⟨0.587,0.498,by norm_num⟩
  · exact ⟨0.662,0.571,by norm_num⟩
  · exact ⟨0.759,0.671,by norm_num⟩

theorem near14 : NearRoute 14 0.000114 := by
  refine ⟨0.0004705,0.0022907,?_,?_,?_⟩
  · exact ⟨0.664,0.586,by norm_num⟩
  · exact ⟨0.735,0.658,by norm_num⟩
  · exact ⟨0.824,0.754,by norm_num⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
