/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Stage2CubeAnimals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Conditional physical-box cluster size along one-loop scaling

The source obtains the high-probability threshold 238 provided the
actual HS cube cost is at least 1.933 and the full joint-law Peierls
bound holds. The note's numerical minimization of the cube cost is
not a proof of that lower bound: it is retained as an input here.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.CenterCover
open MeasureTheory Filter
open scoped Topology BigOperators Classical

/-- The source's one-loop bare coupling increase per dyadic step. -/
def oneLoopSlope : ℝ := 11*Real.log 2/(8*Real.pi^2)

/-- Exact rational comparison showing a 239-cube animal beats the
four-dimensional volume exponent at the stated HS cost. -/
theorem cluster239_exponent_margin {m : ℝ} (hm : 1933/1000≤m) :
    4*Real.log 2 < (m*239/16)*oneLoopSlope := by
  have hpi := Real.pi_pos
  have hp : (8*Real.pi^2:ℝ)>0 := by positivity
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hcert : 4*(8*Real.pi^2) < (m*239/16)*11 := by
    have hh := mul_lt_mul_of_pos_right Real.pi_lt_d4 (show 0<Real.pi+31416/10000 by positivity)
    nlinarith only [hh,hm]
  unfold oneLoopSlope
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hp).2
  have h := mul_lt_mul_of_pos_right hcert hlog
  convert h using 1 <;> ring

/-- The exact analytical tail bound for fixed 239-cube animals. Along
the given slope, the polynomial bare-coupling factor is harmless.
The actual Peierls bound and number of vertices will be connected
below, without conditioning on a flux class. -/
theorem cluster239_scalar_tail {m C : ℝ} (hm : 1933/1000≤m) (hC : 0<C)
    (β : ℕ → ℝ) (hβ : ∀ k, 0<β k)
    (hlim : Tendsto β atTop atTop)
    (hscale : Tendsto (fun k => β k/(k:ℝ)) atTop (𝓝 oneLoopSlope)) :
    Tendsto (fun k => (2:ℝ)^(4*k) *
      (C*(β k)^((9/2:ℝ))*Real.exp (-m*β k/4))^((239/4:ℝ)))
      atTop (𝓝 0) := by
  let c : ℝ := m*239/16
  have hc : 0<c := by dsimp [c]; positivity
  have he : 4*Real.log 2 < c*oneLoopSlope := cluster239_exponent_margin hm
  have hpos : 0<4*Real.log 2 := by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  let r := (4*Real.log 2/c+oneLoopSlope)/2
  have hs : 4*Real.log 2/c < oneLoopSlope := (div_lt_iff₀ hc).2 (by simpa [mul_comm] using he)
  have hr : 0<r := by dsimp [r]; linarith [div_pos hpos hc]
  have hr' : r<oneLoopSlope := by dsimp [r]; linarith
  let d := c-4*Real.log 2/r
  have hd : 0<d := by
    unfold d
    apply sub_pos.mpr
    apply (div_lt_iff₀ hr).2
    have h := mul_lt_mul_of_pos_right (show 4*Real.log 2/c<r by dsimp [r]; linarith) hc
    rw [div_mul_cancel₀ _ hc.ne'] at h
    simpa [mul_comm] using h
  have hk : ∀ᶠ k : ℕ in atTop, 0<k := eventually_gt_atTop 0
  have hscale' := hscale.eventually (eventually_ge_nhds hr')
  have hbnd : ∀ᶠ k : ℕ in atTop, r*(k:ℝ)≤β k := by
    filter_upwards [hk,hscale'] with k hk hs
    exact (le_div_iff₀ (by exact_mod_cast hk : 0<(k:ℝ))).1 hs
  have htail := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((9/2:ℝ)*(239/4)) d hd).comp hlim).const_mul (C^((239/4:ℝ)))
  apply squeeze_zero' (Eventually.of_forall fun k=>mul_nonneg (by positivity)
    (Real.rpow_nonneg (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (hβ k).le _))
      (Real.exp_pos _).le) _)) ?_
    (by simpa only [mul_zero,Function.comp_apply] using htail)
  filter_upwards [hbnd] with k hk
  have hpow : (2:ℝ)^(4*k) = Real.exp (4*Real.log 2*(k:ℝ)) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hex : 4*Real.log 2*(k:ℝ) ≤ (4*Real.log 2/r)*β k := by
    have h := mul_le_mul_of_nonneg_left hk (div_nonneg hpos.le hr.le)
    convert h using 1
    field_simp
  have hpro :
      (C*(β k)^((9/2:ℝ))*Real.exp (-m*β k/4))^((239/4:ℝ)) =
        C^((239/4:ℝ))*(β k)^((9/2:ℝ)*(239/4))*Real.exp (-c*β k) := by
    rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg (hβ k).le _)) (Real.exp_pos _).le,
      Real.mul_rpow hC.le (Real.rpow_nonneg (hβ k).le _),← Real.rpow_mul (hβ k).le,
      ← Real.exp_mul]
    congr 1
    unfold c
    ring_nf
  rw [hpow,hpro]
  calc
    _ ≤ Real.exp ((4*Real.log 2/r)*β k)*
        (C^((239/4:ℝ))*(β k)^((9/2:ℝ)*(239/4))*Real.exp (-c*β k)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (hβ k).le _)) (Real.exp_pos _).le)
    _ = C^((239/4:ℝ))*((β k)^((9/2:ℝ)*(239/4))*Real.exp (-d*β k)) := by
      rw [show -d*β k=(4*Real.log 2/r)*β k+(-c*β k) by dsimp [d]; ring,Real.exp_add]
      ring

/-- The literal joint central-cochain law on the actual periodic boxes.
A bad event means some connected subset of charged cubes has size ≥239.
The source's genuine HS Peierls estimate and certified cost ≥1.933
are assumptions; the conclusion is high probability as k→∞, not a
sure bound at every finite k. -/
theorem physicalBox_cluster_le238_inProbability
    (L : ℕ → Fin 4 → ℕ) [∀ k i, NeZero (L k i)]
    {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    (μ : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)]
    (σ : ∀ k, X k → Plaquette4D (L k) → ZMod 2)
    (β : ℕ → ℝ) (m C A : ℝ) (hm : 1933/1000≤m) (hC : 0<C)
    (hβ : ∀ k,0<β k) (hlim : Tendsto β atTop atTop)
    (hscale : Tendsto (fun k=>β k/(k:ℝ)) atTop (𝓝 oneLoopSlope))
    (hvol : ∀ k, (Fintype.card (Site4D (L k)) : ℝ) ≤ A*(2:ℝ)^(4*k))
    (hpeierls : ∀ k (s : Finset (Cube3 (L k))), s.card=239 →
      (μ k).real (selectedEvents (fun c => {x | chargedCube (σ k x) c}) s) ≤
        (C*(β k)^((9/2:ℝ))*Real.exp (-m*β k/4))^((239/4:ℝ))) :
    Tendsto (fun k => (μ k).real (largeMonopoleEvent (σ k) 238)) atTop (𝓝 0) := by
  let F : ℝ := ((4*(16^238*(238:ℕ).factorial):ℕ):ℝ)
  have hF : 0≤F := by dsimp [F]; positivity
  have ht := (cluster239_scalar_tail hm hC β hβ hlim hscale).const_mul (A*F)
  apply squeeze_zero (fun _=>measureReal_nonneg) (fun k=>?_ ) (by simpa using ht)
  let p : ℝ := (C*(β k)^((9/2:ℝ))*Real.exp (-m*β k/4))^((239/4:ℝ))
  have hP : 0≤p := by dsimp [p]; exact Real.rpow_nonneg (mul_nonneg
    (mul_nonneg hC.le (Real.rpow_nonneg (hβ k).le _)) (Real.exp_pos _).le) _
  have h := largeMonopole_probability_bound (μ k) (σ k) 238 hP (hpeierls k)
  have hc : (Fintype.card (Site4D (L k)):ℝ)*F*p ≤ A*F*((2:ℝ)^(4*k)*p) := by
    calc
      _ ≤ (A*(2:ℝ)^(4*k))*F*p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hvol k) hF) hP
      _ = _ := by ring
  simpa only [p,neg_mul] using h.trans hc

end TruthMines.Results.YangMills4DMassGap.Stage2
