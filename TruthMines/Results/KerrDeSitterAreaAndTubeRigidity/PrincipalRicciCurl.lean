module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalModeIdentification
import Mathlib.Tactic

/-! # The Ricci and Coulomb curl equations for the actual physical metric

Both equations are consequences of the *same* holomorphic-denominator
identity, after projecting onto the Hermitian and skew-Hermitian parts.
This avoids imposing the curl of the boost as a source hypothesis. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge Radial

private theorem half_diff {f g:ℂ→ℂ} {z:ℂ} (s:ℂ) (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) :
    let a:=fun p=>(f p+g p)/2; let b:=fun p=>(f p-g p)/2
    DifferentiableAt ℝ a z ∧ DifferentiableAt ℝ b z ∧
    d s a z=(d s f z+d s g z)/2 ∧ d s b z=(d s f z-d s g z)/2 := by
  dsimp only
  have c : DifferentiableAt ℝ (fun _:ℂ=>(2:ℂ)⁻¹) z:=differentiableAt_const _
  have dc : d s (fun _:ℂ=>(2:ℂ)⁻¹) z=0:=by simp [d]
  simp only [div_eq_mul_inv]
  refine ⟨(hf.add hg).mul c,(hf.sub hg).mul c,?_,?_⟩
  · rw [d_mul s (f:=fun x=>f x+g x) (g:=fun _=>(2:ℂ)⁻¹) (hf.add hg) c,d_add s hf hg,dc];ring
  · rw [d_mul s (f:=fun x=>f x-g x) (g:=fun _=>(2:ℂ)⁻¹) (hf.sub hg) c,d_sub s hf hg,dc];ring

structure CurvatureModes (b : OrbitFrame) (l : ℝ) (z : ℂ) : Prop where
  hp : DifferentiableAt ℝ (b.H I) z
  hm : DifferentiableAt ℝ (b.H (-I)) z
  connection : DifferentiableAt ℝ b.B z
  ricciP : d (-I) (b.H I) z=b.g z*((b.E z).re-(l:ℂ))/2
  ricciM : d I (b.H (-I)) z=b.g z*((b.E z).re-(l:ℂ))/2
  curlP : d (-I) (fun x=>conj (b.B x)) z=I*b.g z*(b.E z).im/2
  curlM : d I b.B z= -I*b.g z*(b.E z).im/2

theorem ricci_curl {l M a R U z} (hl:0≤l) (hM:0≤M)
    (charts : ∀ᶠ v in 𝓝 z,ChartPoint l M a R U v) :
    CurvatureModes (metricFrame l M a R U) l z := by
  let b:=metricFrame l M a R U
  let P:=qMode l M a 1 R U; let Q:=qMode l M a (-1) R U
  let Qc:=fun v=>conj (Q v)
  let e:=(b.E z:ℂ);let S:=sig a (R z.re) (U z.im)
  have p:=charts.self_of_nhds;have m:=mode_values p hl hM
  have pp:=quot_transport (t:=1) R U (Or.inl rfl) p.radius p.radial (p.polar hl) p.rLine p.uLine
  have qq:=quot_transport (t:=-1) R U (Or.inr rfl) p.radius p.radial (p.polar hl) p.rLine p.uLine
  have we : principalWeyl M a (R z.re) (U z.im)=e:=rfl
  have hp' : DifferentiableAt ℝ P z:=pp.1
  have hq' : DifferentiableAt ℝ Q z:=qq.1
  have dP : d (-I) P z=(S:ℂ)/2*(e-l):=by simpa only [Complex.ofReal_one,mul_one,we] using pp.2
  have dQ : d I Q z=(S:ℂ)/2*(e-l):=by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,neg_neg,we] using qq.2
  have dQc : d (-I) Qc z=conj ((S:ℂ)/2*(e-l)):=by
    simpa only [Qc,map_neg,Complex.conj_I,neg_neg,dQ] using d_conj (-I) hq'
  have hQc : DifferentiableAt ℝ Qc z:=Complex.conjCLE.differentiableAt.comp z qq.1
  have hs:=half_diff (-I) hp' hQc
  have h : b.H I=ᶠ[𝓝 z] fun v=>(P v+Qc v)/2 := by
    filter_upwards [charts] with v v0
    have t:=mode_values v0 hl hM
    have f:=t.frameP;have g:=congrArg (fun a:ℂ=>conj a) t.frameM
    rw [map_sub,t.hermitian,Complex.conj_conj] at g
    change _=(_+conj _)/2;linear_combination (f+g)/2
  have c : (fun v=>conj (b.B v))=ᶠ[𝓝 z] fun v=>(P v-Qc v)/2 := by
    filter_upwards [charts] with v v0
    have t:=mode_values v0 hl hM
    have f:=t.frameP;have g:=congrArg (fun a:ℂ=>conj a) t.frameM
    rw [map_sub,t.hermitian,Complex.conj_conj] at g
    change _=(_-conj _)/2;linear_combination (f-g)/2
  have hbar : b.H (-I)=ᶠ[𝓝 z] fun v=>conj (b.H I v) := by
    filter_upwards [charts] with v v0 using (mode_values v0 hl hM).hermitian
  have chδ : DifferentiableAt ℝ (fun v=>conj (b.B v)) z:=hs.2.1.congr_of_eventuallyEq c
  have bδ : DifferentiableAt ℝ b.B z:=by
    have aux : DifferentiableAt ℝ (fun v=>conj (conj (b.B v))) z:=Complex.conjCLE.differentiableAt.comp z chδ
    simpa only [Complex.conj_conj] using aux
  have hδ : DifferentiableAt ℝ (b.H I) z:=hs.1.congr_of_eventuallyEq h
  have hδ' : DifferentiableAt ℝ (b.H (-I)) z:=(Complex.conjCLE.differentiableAt.comp z hδ).congr_of_eventuallyEq hbar
  have star_two : conj (2:ℂ)=2:=by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  have rplus : d (-I) (b.H I) z=(S:ℂ)*(e.re-l)/2 := by
    rw [chiral_congr _ h,hs.2.2.1,dP,dQc]
    rw [map_mul,map_div₀,Complex.conj_ofReal,star_two,map_sub,Complex.conj_ofReal]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  have cplus : d (-I) (fun v=>conj (b.B v)) z=I*(S:ℂ)*e.im/2 := by
    rw [chiral_congr _ c,hs.2.2.2,dP,dQc]
    rw [map_mul,map_div₀,Complex.conj_ofReal,star_two,map_sub,Complex.conj_ofReal]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  have gval : b.g z=(S:ℂ):=m.conformal
  refine ⟨hδ,hδ',bδ,by rw [gval];exact rplus,?_,by rw [gval];exact cplus,?_⟩
  · rw [chiral_congr _ hbar,d_conj _ hδ,Complex.conj_I,rplus,gval]
    simp [e,b,star_two]
  · change d I b.B z = -I*b.g z*(b.E z).im/2
    rw [gval]
    have cc:=d_conj I chδ
    simpa [Complex.conj_I,cplus,star_two,e,Function.comp_def] using cc

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
