module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaRiemannian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # A smooth global extension of the actual local optical factor

On the compact meridian the horizontal coordinate stays strictly
between the two horizons. A single smooth cutoff in that
coordinate extends a−log U to a global positive conformal
metric coefficient. The extension is unchanged on an open band
containing the entire meridian and preserves the exact reflections
in both axes, which are essential for a compact normal variation. -/
@[expose] public noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem compact_optical_profile_extension {F:Fields}{u a:Plane→ℝ}
    (us:ContDiff ℝ ∞ u)(as:ContDiff ℝ ∞ a)
    (U:∀p:Plane,F.lapse p=Real.sin p.1*u p)(A:F.conformal=a)
    (u0:∀p:Plane,0<u p)
    (uy0:∀x y,u (x,-y)=u (x,y))(ay0:∀x y,a (x,-y)=a (x,y))
    (uyπ:∀x y,u (x,2*Real.pi-y)=u (x,y))(ayπ:∀x y,a (x,2*Real.pi-y)=a (x,y))
    (Vpos:∀p∈Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial p)
    {β:ℝ→Plane}(reg:ContinuousOn β (Icc 0 1))
    (img:∀t∈Icc 0 1,(β t).1∈Ioo 0 Real.pi):
    ∃(b:Plane→ℝ)(O:Set Plane),ContDiff ℝ ∞ b∧IsOpen O∧
      MapsTo β (Icc 0 1) O∧O⊆Ioo (0:ℝ) Real.pi×ˢ(univ:Set ℝ)∧
      (∀p∈O,b p=a p-Real.log (F.lapse p))∧
      (∀x y,b (x,-y)=b (x,y))∧(∀x y,b (x,2*Real.pi-y)=b (x,y))∧
      (∀p∈O∩(Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi),
        b=ᶠ[𝓝 p] fun z=>F.k z-Real.log (orbitRadius F z)) := by
  let c:ℝ:=Real.pi/2
  let R:=Ioo (0:ℝ) Real.pi×ˢ(univ:Set ℝ)
  let b₀:=fun p:Plane=>a p-Real.log (F.lapse p)
  have Ro:IsOpen R:=isOpen_Ioo.prod isOpen_univ
  have Lp(p:Plane)(hp:p∈R):0<F.lapse p:=by
    rw [U]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (u0 p)
  have LS:ContDiff ℝ ∞ F.lapse:=by
    rw [show F.lapse=(fun p:Plane=>Real.sin p.1*u p) from funext U]
    exact (Real.contDiff_sin.comp contDiff_fst).mul us
  have breg:ContDiffOn ℝ ∞ b₀ R:=as.contDiffOn.sub (LS.contDiffOn.log (fun p hp=>(Lp p hp).ne'))
  let f:=fun t:ℝ=>|(β t).1-c|
  have fc:ContinuousOn f (Icc 0 1):=(reg.fst.sub continuousOn_const).abs
  obtain ⟨t₀,ht₀,maxim⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) fc
  let M:=f t₀
  have M0:0≤M:=abs_nonneg _
  have Mc:M<c:=by
    dsimp [M,f,c]
    apply abs_lt.mpr
    exact ⟨by linarith only [(img t₀ ht₀).1],by linarith only [(img t₀ ht₀).2]⟩
  let r1:ℝ:=(2*M+c)/3
  let r2:ℝ:=(M+2*c)/3
  have c0:0<c:=half_pos Real.pi_pos
  have r10:0<r1:=by dsimp [r1];linarith only [M0,c0]
  have r12:r1<r2:=by dsimp [r1,r2];linarith only [Mc]
  have r2c:r2<c:=by dsimp [r2];linarith only [Mc]
  have Mr:M<r1:=by dsimp [r1];linarith only [Mc]
  let χ:ContDiffBump c:=⟨r1,r2,r10,r12⟩
  let b:=fun p:Plane=>χ p.1*b₀ p
  let O:=ball c r1×ˢ(univ:Set ℝ)
  have Os:IsOpen O:=isOpen_ball.prod isOpen_univ
  have xR(x:ℝ)(hx:x∈closedBall c r2):x∈Ioo (0:ℝ) Real.pi:=by
    have H:|x-c|<c:=(show |x-c|≤r2 from by simpa only [mem_closedBall,Real.dist_eq] using hx).trans_lt r2c
    have P:=abs_lt.mp H
    dsimp [c] at P
    exact ⟨by linarith only [P.1],by linarith only [P.2]⟩
  have OD:O⊆R:=fun p hp=>⟨xR p.1 ((mem_ball.mp hp.1).le.trans r12.le),mem_univ _⟩
  have Breg:ContDiff ℝ ∞ b:=by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h:p.1∈tsupport (χ:ℝ→ℝ)
    · have pR:p∈R:=⟨xR p.1 (by simpa only [χ.tsupport_eq] using h),mem_univ _⟩
      exact (χ.contDiffAt.comp p contDiffAt_fst).mul (breg.contDiffAt (Ro.mem_nhds pR))
    · have E:(χ:ℝ→ℝ)=ᶠ[𝓝 p.1] 0:=notMem_tsupport_iff_eventuallyEq.mp h
      have Eq:b=ᶠ[𝓝 p] (fun _:Plane=>(0:ℝ)):=by
        filter_upwards [continuousAt_fst.tendsto.eventually E] with q hq
        change χ q.1=0 at hq
        simp [b,hq]
      exact contDiffAt_const.congr_of_eventuallyEq Eq
  have im:MapsTo β (Icc 0 1) O:=by
    intro t ht
    exact ⟨by
      rw [mem_ball,Real.dist_eq]
      exact (maxim ht).trans_lt Mr,mem_univ _⟩
  have eq(p:Plane)(hp:p∈O):b p=b₀ p:=by
    have χ1:χ p.1=1:=χ.one_of_mem_closedBall (ball_subset_closedBall hp.1)
    simp [b,χ1]
  have low:∀x y,b (x,-y)=b (x,y):=by
    intro x y
    simp only [b,b₀,U,uy0,ay0]
  have high:∀x y,b (x,2*Real.pi-y)=b (x,y):=by
    intro x y
    simp only [b,b₀,U,uyπ,ayπ]
  exact ⟨b,O,Breg,Os,im,OD,eq,low,high,fun p hp=>by
    filter_upwards [(Os.inter (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hp] with q hq
    have uP:=Lp q (OD hq.1)
    have vP:=Vpos q hq.2
    rw [eq q hq.1,orbitRadius,Real.log_mul uP.ne' vP.ne']
    change a q-Real.log (F.lapse q)=F.conformal q+Real.log (F.axial q)-
      (Real.log (F.lapse q)+Real.log (F.axial q))
    rw [A];ring⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
