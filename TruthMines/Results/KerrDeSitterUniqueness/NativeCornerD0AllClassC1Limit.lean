/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0C1Limit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0SignedLocalHolder

/-! # Actual signed C1 compactness on the entire admissible class

The signed local first-jet estimates on the expanded strip apply
also when the unscaled density moment does not vanish. The existing
strip exhaustion and uniform-limit Hölder theorem give the actual
C1 subsequence, without any source-smallness or harmonicity input.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual local C1 compactness for every admissible sequence of
first-moment-normalized densities at escaping center times. No
assumption that the unscaled moments tend to zero is needed. -/
theorem nativeCornerD0Normalized_C1_subsequence
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax):
    let U:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃(v:E₂→ℝ)(g:E₂→DiskJet1),
      ContDiffOn ℝ 1 v U∧ContinuousOn g U∧
      (∀z∈U,HasFDerivAt v (g z) z)∧
      (∀c∈U,∃r>0,closedBall c r⊆U∧∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) g (closedBall c r))∧
      ∀K:Set E₂,IsCompact K→K⊆U→
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop K:=by
  intro U q
  have qs(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have hlocal:∀c∈U,∃r>0,∃(M:ℝ)(C:ℝ≥0),0≤M∧
      ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball c (2*r))∧
        (∀x∈closedBall c r,|q n x|≤M∧‖fderiv ℝ (q n) x‖≤M)∧
        HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall c r):=by
    intro c hc
    obtain ⟨tmin,_,r,hr',M,hM,C,H⟩:=nativeCornerD0Normalized_signed_local_C1_Holder_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax left north c hc
    refine ⟨r,hr',M,C,hM,?_⟩
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hcn
    exact ⟨(qs n).contDiffOn,H (S n) (T n) (t n) hn hcn.1 hcn.2.1 hcn.2.2.1 hcn.2.2.2⟩
  obtain ⟨ψ,hψ,v,g,hv,hder,hlim⟩:=exists_holder_C1_strip_exhaustion
    (by linarith [Real.pi_pos]:-(Real.pi/2)<Real.pi) q hlocal
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hg:ContinuousOn g U:=(hv.continuousOn_fderiv_of_isOpen hU le_rfl).congr
    (fun z hz=>(hder z hz).fderiv.symm)
  have hHolder:∀c∈U,∃r>0,closedBall c r⊆U∧∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) g (closedBall c r):=by
    apply nativeCornerStrip_local_holder_of_uniform_limit (fun n=>fderiv ℝ (q (ψ n))) g
    · intro c hc
      obtain ⟨r,hr,M,C,hM,H⟩:=hlocal c hc
      exact ⟨r,hr,C,(hψ.tendsto_atTop.eventually H).mono fun n hn=>hn.2.2⟩
    · exact fun K hK hKU=>(hlim K hK hKU).2
  exact ⟨ψ,hψ,v,g,hv,hg,hder,hHolder,hlim⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
