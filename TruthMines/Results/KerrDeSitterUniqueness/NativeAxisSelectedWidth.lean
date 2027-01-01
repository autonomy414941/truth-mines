/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisFixedChartDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import Mathlib.Tactic

/-! # A fixed chart around a selected physical axis interval

The selected width lies in the compact interval [0,1]. A genuine
subsequence of these widths supplies one fixed open chart, still
inside the extended physical margins, and one compact near-axis
subrectangle containing all selected near slices eventually.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeOpenAxis_selected_width_subsequence
    (S:ℕ→Space)(a b:ℕ→ℝ){r0:ℝ}(hr:0<r0)
    (hvalid:∀n,r0/4≤a n∧a n≤b n∧b n≤(S n).μ*Real.pi-r0/4∧b n-a n≤1):
    ∃χ:ℕ→ℕ,StrictMono χ∧∃L∈Icc (0:ℝ) 1,
      let η:=r0/64
      Tendsto (fun n=>b (χ n)-a (χ n)) atTop (𝓝 L)∧
      (∀ᶠ n in atTop,
         r0/8≤a (χ n)-η∧a (χ n)+L+η≤(S (χ n)).μ*Real.pi-r0/8∧
         b (χ n)-a (χ n)≤L+η/2):=by
  have hBox(n:ℕ):b n-a n∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (hvalid n).2.1,(hvalid n).2.2.2⟩
  obtain ⟨L,hL,χ,hχ,hχL⟩:=isCompact_Icc.tendsto_subseq (x:=fun n=>b n-a n) hBox
  let η:=r0/64
  have hη:0<η:=by dsimp [η];positivity
  refine ⟨χ,hχ,L,hL,hχL,?_⟩
  have hev:=Metric.tendsto_nhds.mp hχL (η/2) (by positivity)
  filter_upwards [hev] with n hn
  have hAbs:|b (χ n)-a (χ n)-L|<η/2:=by simpa only [dist_eq_norm,Real.norm_eq_abs,Function.comp_apply] using hn
  obtain ⟨hlo,hhi⟩:=abs_lt.mp hAbs
  have h:=hvalid (χ n)
  dsimp [η] at *
  exact ⟨by linarith [h.1],by linarith [h.2.2.1],by linarith⟩

theorem nativeOpenAxis_selected_compact_subset {r0 L:ℝ}(hr:0<r0)(_hL:0≤L):
    let η:=r0/64
    cornerPackedRect (-η/2) (L+η/2) 0 (r0/32)⊆nativeOpenAxisFixedChart (-η) (L+η) r0:=by
  dsimp only
  intro z hz
  change -(r0/64)<z 0 ∧ z 0<L+r0/64 ∧ -(r0/16)<z 1 ∧ z 1<r0/16
  exact ⟨by linarith [hz.1.1],by linarith [hz.1.2],by linarith [hz.2.1],by linarith [hz.2.2]⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
