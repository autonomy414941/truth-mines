/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyMeasure
import Mathlib.Tactic

/-! # Uniform choice of the logarithmic cutoff

The degree of the squared polynomial fits any supplied positive
linear propagation budget. Both polynomial degrees are positive
linear in L and the cutoff is A (log L)^2/L².
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

def logarithmicCutoff (A L:ℝ):ℝ:=A*(Real.log L)^2/L^2
def logarithmicDegree (c L:ℝ):ℕ:=⌈c*L⌉₊

theorem logarithmicCutoff_tendsto (A:ℝ):
    Tendsto (fun L:ℕ=>logarithmicCutoff A L) atTop (𝓝 0):=by
  have H:(fun x:ℝ=>Real.log x)=o[atTop] (fun x:ℝ=>x):=by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (r:=1) zero_lt_one
  have T:Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0):=
    (Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx;exact fun hz=>(hx.ne' hz).elim)).mp H
  have T':Tendsto (fun L:ℕ=>Real.log (L:ℝ)/L) atTop (𝓝 0):=T.comp tendsto_natCast_atTop_atTop
  simpa [logarithmicCutoff,div_pow,mul_div_assoc] using (T'.pow 2).const_mul A

theorem exists_logarithmic_plan {δ:ℝ}(hδ:0<δ)(p:ℕ):
    ∃ A>0,∃ c>0,∀ᶠL:ℕ in atTop,BoxcarWidths L ∧ ∀D:ℕ,δ*(L:ℝ)≤D→
      let d:=logarithmicDegree c L
      let eta:=logarithmicCutoff A L
      0<d ∧ c*(L:ℝ)≤d ∧ 0≤eta ∧ eta<1/2 ∧
      14*Real.log (L:ℝ)≤(d:ℝ)*Real.sqrt (2*eta) ∧
      2*(d+(p+2)*(d-1))≤D:=by
  let c:=δ/(4*((p:ℝ)+3))
  have hc:0<c:=by dsimp [c];positivity
  let A:ℝ:=(14/c)^2
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨A,hA,c,hc,?_⟩
  have hEta:∀ᶠL:ℕ in atTop,logarithmicCutoff A L<1/2:=
    (logarithmicCutoff_tendsto A).eventually (gt_mem_nhds (by norm_num))
  have hLarge:∀ᶠL:ℕ in atTop,2*((p:ℝ)+3)≤δ*(L:ℝ)/2:=by
    have H:=tendsto_natCast_atTop_atTop (R:=ℝ)
    have H':∀ᶠL:ℕ in atTop,4*((p:ℝ)+3)/δ≤(L:ℝ):=H.eventually_ge_atTop _
    filter_upwards [H'] with L hL
    have h:= (div_le_iff₀ hδ).mp hL
    nlinarith
  filter_upwards [eventually_boxcarWidths,hEta,hLarge] with L W hEta hLarge
  refine ⟨W,?_⟩
  intro D hD
  let d:=logarithmicDegree c L
  let eta:=logarithmicCutoff A L
  have hL:0<(L:ℝ):=by exact_mod_cast (show 0<L by have :=W.hL;omega)
  have hlog:0≤Real.log (L:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤L by have :=W.hL;omega))
  have hdl:c*(L:ℝ)≤(d:ℝ):=Nat.le_ceil _
  have hd:0<d:=by exact_mod_cast (mul_pos hc hL |>.trans_le hdl)
  have hdu:(d:ℝ)<c*(L:ℝ)+1:=Nat.ceil_lt_add_one (by positivity)
  have hη:0≤eta:=by dsimp [eta,logarithmicCutoff];positivity
  have hsqrt:14*Real.log (L:ℝ)/(c*(L:ℝ))≤Real.sqrt (2*eta):=by
    apply Real.le_sqrt_of_sq_le
    dsimp [eta,logarithmicCutoff,A]
    have he:(14*Real.log (L:ℝ)/(c*(L:ℝ)))^2=(14/c)^2*Real.log (L:ℝ)^2/L^2:=by ring
    rw [he]
    have H:0≤(14/c)^2*Real.log (L:ℝ)^2/L^2:=by positivity
    linarith
  have hdecay:14*Real.log (L:ℝ)≤(d:ℝ)*Real.sqrt (2*eta):=by
    calc
      _=(c*(L:ℝ))*(14*Real.log (L:ℝ)/(c*(L:ℝ))):=by field_simp [hc.ne',hL.ne']
      _≤(d:ℝ)*Real.sqrt (2*eta):=mul_le_mul hdl hsqrt (by positivity) (by positivity)
  have hdegR:(2*(d+(p+2)*(d-1)):ℕ)≤D:=by
    have hd1:1≤d:=hd
    have hd2:(((d-1:ℕ):ℝ))≤d:=by exact_mod_cast Nat.sub_le d 1
    have H:2*((p:ℝ)+3)*c*(L:ℝ)=δ*(L:ℝ)/2:=by
      dsimp [c]
      field_simp
      ring
    have H2:2*((p:ℝ)+3)*(d:ℝ)≤δ*(L:ℝ):=by
      nlinarith [mul_le_mul_of_nonneg_left hdu.le (show 0≤2*((p:ℝ)+3) by positivity),H,hLarge]
    have H3:(2:ℝ)*((d:ℝ)+((p:ℝ)+2)*((d-1:ℕ):ℝ))≤D:=by
      nlinarith [mul_nonneg (show 0≤(p:ℝ)+2 by positivity) (sub_nonneg.mpr hd2)]
    exact_mod_cast H3
  exact ⟨hd,hdl,hη,hEta,hdecay,hdegR⟩

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
