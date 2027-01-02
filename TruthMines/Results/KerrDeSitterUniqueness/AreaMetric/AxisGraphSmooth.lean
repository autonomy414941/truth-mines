module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Bootstrapping a regular-singular axis graph across zero

The integrated momentum equation removes the apparent division by
the transverse coordinate. A compact parametric integral of the
current graph is continuous and gains no derivative loss. The
regularized first-order equations then bootstrap both components to
all orders across the axis. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- If a derivative extends continuously across an isolated point, the
original continuous function has that derivative there. This uses the
native one-sided derivative extension theorem on each side. -/
theorem fill_derivative_at_zero {r:ℝ} (r0:0<r) {f g:ℝ→ℝ}
    (cf:ContinuousOn f (Ioo (-r) r)) (cg:ContinuousOn g (Ioo (-r) r))
    (reg:∀y∈Ioo (-r) r,y≠0→HasDerivAt f (g y) y) :
    ∀y∈Ioo (-r) r,HasDerivAt f (g y) y := by
  intro y hy
  by_cases hz:y=0
  · subst y
    have z:Ioo (-r) r∈𝓝 (0:ℝ):=isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos r0,r0⟩
    have fc:ContinuousAt f 0:=(cf 0 ⟨neg_neg_of_pos r0,r0⟩).continuousAt z
    have gc:ContinuousAt g 0:=(cg 0 ⟨neg_neg_of_pos r0,r0⟩).continuousAt z
    have L:Ioo (-r) (0:ℝ)⊆Ioo (-r) r:=fun s hs=>⟨hs.1,hs.2.trans r0⟩
    have R:Ioo (0:ℝ) r⊆Ioo (-r) r:=fun s hs=>⟨(neg_neg_of_pos r0).trans hs.1,hs.2⟩
    have right:Ioo (0:ℝ) r∈𝓝[>] (0:ℝ) :=
      inter_mem self_mem_nhdsWithin ((eventually_lt_nhds r0).filter_mono nhdsWithin_le_nhds)
    have left:Ioo (-r) (0:ℝ)∈𝓝[<] (0:ℝ) :=
      inter_mem ((eventually_gt_nhds (neg_neg_of_pos r0)).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
    have gr:Tendsto (deriv f) (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
      apply (gc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [right] with s hs
      exact (reg s (R hs) hs.1.ne').deriv.symm
    have gl:Tendsto (deriv f) (𝓝[<] (0:ℝ)) (𝓝 (g 0)) := by
      apply (gc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [left] with s hs
      exact (reg s (L hs) hs.2.ne).deriv.symm
    have rr:=hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs=>(reg s (R hs) hs.1.ne').differentiableAt.differentiableWithinAt)
      fc.continuousWithinAt right gr
    have ll:=hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun s hs=>(reg s (L hs) hs.2.ne).differentiableAt.differentiableWithinAt)
      fc.continuousWithinAt left gl
    have A:=ll.union rr
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at A
    exact A
  · exact reg y hy hz

local notation "Triple" => (ℝ × ℝ × ℝ)

def axisGraphJet (x u:ℝ→ℝ) (y:ℝ):Triple:=(x y,u y,y)

def integratedGraphSource (G:Triple→ℝ) (x u:ℝ→ℝ) (y:ℝ):ℝ :=
  ∫t in (0:ℝ)..1,t*G (axisGraphJet x u (t*y))

/-- Once the graph is C^n, the integral of its rescalings is also C^n
on exactly the same symmetric interval. The entire compact strip
maps back into that interval. -/
theorem integratedGraphSource_regular (n:ℕ) {r:ℝ} (r0:0<r)
    {x u:ℝ→ℝ} {G:Triple→ℝ} {Q:Set Triple}
    (hx:ContDiffOn ℝ n x (Ioo (-r) r)) (hu:ContDiffOn ℝ n u (Ioo (-r) r))
    (hG:ContDiffOn ℝ n G Q)
    (inQ:∀y∈Ioo (-r) r,axisGraphJet x u y∈Q) :
    ContDiffOn ℝ n (integratedGraphSource G x u) (Ioo (-r) r) := by
  let U:=Ioo (-r) r
  let φ:ℝ×ℝ→ℝ:=fun z=>z.2*z.1
  let W:=φ⁻¹' U
  have φs:ContDiff ℝ n φ:=contDiff_snd.mul contDiff_fst
  have hW:IsOpen W:=isOpen_Ioo.preimage φs.continuous
  have strip:U×ˢIcc (0:ℝ) 1⊆W:=by
    intro z hz
    have H:|z.1|<r:=abs_lt.2 hz.1
    have t0:0≤z.2:=hz.2.1
    have t1:z.2≤1:=hz.2.2
    change z.2*z.1∈Ioo (-r) r
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg t0]
    exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans_lt H
  have ψ:ContDiffOn ℝ n (axisGraphJet x u) U :=
    hx.prodMk (hu.prodMk contDiffOn_id)
  have F:ContDiffOn ℝ n (fun z:ℝ×ℝ=>z.2*G (axisGraphJet x u (z.2*z.1))) W :=
    contDiffOn_snd.mul ((hG.comp ψ inQ).comp φs.contDiffOn (fun z hz=>hz))
  exact compactIntegral_contDiffOn_nat n zero_le_one isOpen_Ioo hW strip F

/-- Regular-singular graph bootstrap with the integrated forcing term.
The axis length Euler–Lagrange equations give this system with
x'=u/(μ sqrt(1-u²)), forcing H_x/(μ sqrt(1-u²)), and
u'=H_x/(μ H sqrt(1-u²))−u (H_x x'+H_y)/H−J/H.
The only input at zero is continuity of the curve and normalized
momentum, not differentiability of the minimizing meridian. -/
theorem axisGraph_smooth {r:ℝ} (r0:0<r) {x u:ℝ→ℝ} {A B C G:Triple→ℝ}
    {Q:Set Triple}
    (cx:ContinuousOn x (Ioo (-r) r)) (cu:ContinuousOn u (Ioo (-r) r))
    (a:ContDiffOn ℝ ∞ A Q) (b:ContDiffOn ℝ ∞ B Q)
    (c:ContDiffOn ℝ ∞ C Q) (g:ContDiffOn ℝ ∞ G Q)
    (inQ:∀y∈Ioo (-r) r,axisGraphJet x u y∈Q)
    (dx:∀y∈Ioo (-r) r,y≠0→HasDerivAt x (A (axisGraphJet x u y)) y)
    (du:∀y∈Ioo (-r) r,y≠0→HasDerivAt u
      (B (axisGraphJet x u y)-C (axisGraphJet x u y)*integratedGraphSource G x u y) y) :
    ContDiffOn ℝ ∞ x (Ioo (-r) r) ∧ ContDiffOn ℝ ∞ u (Ioo (-r) r) := by
  have all(n:ℕ):ContDiffOn ℝ n x (Ioo (-r) r) ∧ ContDiffOn ℝ n u (Ioo (-r) r):=by
    induction n with
    | zero=>exact ⟨contDiffOn_zero.2 cx,contDiffOn_zero.2 cu⟩
    | succ n ih=>
      let U:=Ioo (-r) r
      have ψ:ContDiffOn ℝ n (axisGraphJet x u) U :=
        ih.1.prodMk (ih.2.prodMk contDiffOn_id)
      have A':ContDiffOn ℝ n (fun y=>A (axisGraphJet x u y)) U:=
        (a.of_le (by simp)).comp ψ inQ
      have B':ContDiffOn ℝ n (fun y=>B (axisGraphJet x u y)) U:=
        (b.of_le (by simp)).comp ψ inQ
      have C':ContDiffOn ℝ n (fun y=>C (axisGraphJet x u y)) U:=
        (c.of_le (by simp)).comp ψ inQ
      have J:=integratedGraphSource_regular n r0 ih.1 ih.2 (g.of_le (by simp)) inQ
      have D':ContDiffOn ℝ n
          (fun y=>B (axisGraphJet x u y)-C (axisGraphJet x u y)*integratedGraphSource G x u y) U :=
        B'.sub (C'.mul J)
      have dx':=fill_derivative_at_zero r0 cx A'.continuousOn dx
      have du':=fill_derivative_at_zero r0 cu D'.continuousOn du
      simp only [Nat.cast_succ]
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨⟨fun y hy=>(dx' y hy).differentiableAt.differentiableWithinAt,by simp,
          A'.congr (fun y hy=>(dx' y hy).deriv)⟩,
        ⟨fun y hy=>(du' y hy).differentiableAt.differentiableWithinAt,by simp,
          D'.congr (fun y hy=>(du' y hy).deriv)⟩⟩
  exact ⟨contDiffOn_infty.2 fun n=>(all n).1,contDiffOn_infty.2 fun n=>(all n).2⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
