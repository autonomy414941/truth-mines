module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrthonormalOrbitCalculus
import Mathlib.Tactic

/-! # Linear and multiplicative rules for the genuine surface drift. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ × ℝ)

theorem orthoPair_congr {μ:ℝ}{k u f g:Plane→ℝ}{p:Plane}(E:f=ᶠ[𝓝 p]g):
    orthoPair μ k u f p=orthoPair μ k u g p:=by
  unfold orthoPair conformalDot dxConformal dyConformal
  rw [directional_congr _ E,directional_congr _ E]

theorem orthoPair_comm (μ:ℝ)(k f g:Plane→ℝ)(p:Plane):
    orthoPair μ k f g p=orthoPair μ k g f p:=by unfold orthoPair;rw [dot_comm μ f g]

theorem orthoPair_linear {μ c:ℝ}{k u f g:Plane→ℝ}{p:Plane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    orthoPair μ k u (fun z=>c*f z+g z) p=c*orthoPair μ k u f p+orthoPair μ k u g p:=by
  unfold orthoPair
  simp only [dot_forms,dot,d,orbitD_linear c hf hg]
  ring

theorem orthoPair_const (μ:ℝ)(k f:Plane→ℝ)(c:ℝ)(p:Plane):
    orthoPair μ k f (fun _=>c) p=0:=by
  unfold orthoPair conformalDot dxConformal dyConformal
  simp only [directional_const];ring

theorem orthoPair_mul {μ:ℝ}{k u f g:Plane→ℝ}{p:Plane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    orthoPair μ k u (fun z=>f z*g z) p=g p*orthoPair μ k u f p+f p*orthoPair μ k u g p:=by
  unfold orthoPair
  rw [dot_comm μ u _,dot_mul_left μ hf hg,dot_comm μ f u,dot_comm μ g u]
  ring

theorem orthoPair_chain {μ:ℝ}{k u f:Plane→ℝ}{p:Plane}{φ:ℝ→ℝ}{c:ℝ}
    (hf:DifferentiableAt ℝ f p)(dφ:HasDerivAt φ c (f p)):
    orthoPair μ k u (fun z=>φ (f z)) p=c*orthoPair μ k u f p:=by
  unfold orthoPair;rw [dot_chain_right μ u hf dφ];ring

theorem orthoPair_reg {μ:ℝ}{k f h:Plane→ℝ}{p:Plane}{n:ℕ∞ω}
    (hk:ContDiffAt ℝ n k p)(hf:ContDiffAt ℝ (n+1) f p)(hh:ContDiffAt ℝ (n+1) h p):
    ContDiffAt ℝ n (orthoPair μ k f h) p:=(scale_C hk).mul (cd_dot μ hf hh)

theorem orthoLap_linear {μ c:ℝ}{k l f g:Plane→ℝ}{p:Plane}
    (hf:ContDiffAt ℝ 2 f p)(hg:ContDiffAt ℝ 2 g p):
    lap μ k l (fun z=>c*f z+g z) p=c*lap μ k l f p+lap μ k l g p:=by
  unfold lap
  rw [conformalLap_linear μ c hf hg]
  simp only [dot_forms,dot,d,orbitD_linear c (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
  ring

theorem orthoLap_mul {μ:ℝ}{k l f g:Plane→ℝ}{p:Plane}
    (hf:ContDiffAt ℝ 2 f p)(hg:ContDiffAt ℝ 2 g p):
    lap μ k l (fun z=>f z*g z) p=g p*lap μ k l f p+f p*lap μ k l g p+2*orthoPair μ k f g p:=by
  unfold lap orthoPair
  rw [lap_mul μ hf hg,dot_comm μ l _,dot_mul_left μ (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    dot_comm μ f l,dot_comm μ g l]
  ring

theorem orthoLap_const (μ:ℝ)(k l:Plane→ℝ)(c:ℝ)(p:Plane):
    lap μ k l (fun _=>c) p=0:=by
  unfold lap conformalDot conformalLaplacian dxConformal dyConformal
  simp only [show directional (Prolate.directions 0) (fun _ :Plane=>c)=(fun _=>0) by funext z;simp [directional_const],
    show directional (Prolate.directions 1) (fun _ :Plane=>c)=(fun _=>0) by funext z;simp [directional_const],directional_const]
  ring

theorem orthoLap_exp {μ m:ℝ}{k l f:Plane→ℝ}{p:Plane}(hf:ContDiffAt ℝ 2 f p):
    lap μ k l (expWeight m f) p=expWeight m f p*(m*lap μ k l f p+m^2*gradSq μ k f p):=by
  have d(z:ℝ):HasDerivAt (fun z:ℝ=>Real.exp (m*z)) (m*Real.exp (m*z)) z:=by
    convert (((hasDerivAt_id z).const_mul m).exp) using 1 <;> simp [mul_comm]
  have d2:HasDerivAt (fun z:ℝ=>m*Real.exp (m*z)) (m^2*Real.exp (m*f p)) (f p):=by
    convert (d (f p)).const_mul m using 1
    ring
  unfold lap expWeight gradSq
  rw [lap_chain μ hf (φ':=fun z=>m*Real.exp (m*z)) (Eventually.of_forall d) d2,
    dot_chain_right μ l (hf.differentiableAt (by norm_num)) (d (f p))]
  ring

theorem orthoHess_linear {μ c:ℝ}{k f g:Plane→ℝ}{p:Plane}
    (hf:ContDiffAt ℝ 2 f p)(hg:ContDiffAt ℝ 2 g p):
    orthoHess μ k (fun z=>c*f z+g z) p=
      ⟨c*(orthoHess μ k f p).xx+(orthoHess μ k g p).xx,
       c*(orthoHess μ k f p).xy+(orthoHess μ k g p).xy,
       c*(orthoHess μ k f p).yy+(orthoHess μ k g p).yy⟩:=by
  have HD(i j:OrbitSlot):orbitD i (orbitD j (fun z=>c*f z+g z)) p=
      c*orbitD i (orbitD j f) p+orbitD i (orbitD j g) p:=by
    have E:orbitD j (fun z=>c*f z+g z)=ᶠ[𝓝 p] fun z=>c*orbitD j f z+orbitD j g z:=by
      filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with z f' g'
      exact orbitD_linear c (f'.differentiableAt (by norm_num)) (g'.differentiableAt (by norm_num)) _
    rw [show orbitD i (orbitD j (fun z=>c*f z+g z)) p=orbitD i (fun z=>c*orbitD j f z+orbitD j g z) p from directional_congr _ E]
    exact orbitD_linear c ((directional_contDiffAt (n:=1) (planarBasis j) hf).differentiableAt (by norm_num))
      ((directional_contDiffAt (n:=1) (planarBasis j) hg).differentiableAt (by norm_num)) i
  unfold orthoHess
  simp only [orbitHess,HD,orbitD_linear c (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    Fin.sum_univ_two]
  congr 1 <;> ring

theorem orthoGrad_linear {μ c:ℝ}{k f g:Plane→ℝ}{p:Plane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    orthoGrad μ k (fun z=>c*f z+g z) p=
      (c*(orthoGrad μ k f p).1+(orthoGrad μ k g p).1,
       c*(orthoGrad μ k f p).2+(orthoGrad μ k g p).2):=by
  simp only [orthoGrad,orbitD_linear c hf hg]
  ext <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
