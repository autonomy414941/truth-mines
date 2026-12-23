module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepRows
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! # Absolutely integrable conditional row kernels in every rank

A free final column has tail radii sqrt(1 + sum(tail coordinates)^2).
Integrating its first coordinate at its conditional scale preserves the
one-dimensional normalizing constant. No uniform positive lower bound on
successive spectral gaps is used: every gap may be arbitrarily small.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

def cauchyRow (c x:ℝ):ℝ:=(1+x^2)^(-(c+1)/2)
def cauchyMass (c:ℝ):ℝ:=∫x:ℝ,cauchyRow c x
def scaledRow (c r x:ℝ):ℝ:=r⁻¹*cauchyRow c (x/r)
private theorem scaledRow_nonneg (c x:ℝ){r:ℝ}(hr:0<r):0≤scaledRow c r x:=by
  unfold scaledRow cauchyRow;positivity

theorem cauchyRow_integrable {c:ℝ}(hc:0<c):Integrable (cauchyRow c):=by
  have h:((Module.finrank ℝ ℝ:ℕ):ℝ)<c+1:=by simp;linarith
  change Integrable (fun x:ℝ=>(1+x^2)^(-(c+1)/2))
  simpa only [Real.norm_eq_abs,sq_abs] using
    (integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) h)

private theorem scaledRow_integrable {c r:ℝ}(hc:0<c)(hr:0<r):
    Integrable (scaledRow c r):=by
  change Integrable (fun x:ℝ=>r⁻¹*cauchyRow c (x/r))
  simpa only [div_eq_mul_inv] using
    ((cauchyRow_integrable hc).comp_mul_right' (inv_ne_zero hr.ne')).const_mul r⁻¹

theorem integral_scaledRow (c:ℝ){r:ℝ}(hr:0<r):(∫x:ℝ,scaledRow c r x)=cauchyMass c:=by
  unfold scaledRow cauchyMass
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hr,smul_eq_mul,
    ←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

def columnDensity : (n:ℕ) → (Fin n→ℝ) → (Fin n→ℝ) → ℝ
  | 0,_,_=>1
  | n+1,c,v=>scaledRow (c 0) (Real.sqrt (tailSquare (fun i:Fin n=>v i.succ) 0)) (v 0)*
    columnDensity n (fun i=>c i.succ) (fun i=>v i.succ)

private theorem columnDensity_nonneg (n:ℕ)(c v:Fin n→ℝ):0≤columnDensity n c v:=by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (scaledRow_nonneg _ _ (Real.sqrt_pos.mpr (tailSquare_pos _ _))) (ih _ _)

private theorem measurable_tailSquare {n:ℕ}(k:ℕ):Measurable (fun v:Fin n→ℝ=>tailSquare v k):=by
  unfold tailSquare;fun_prop
private theorem measurable_scaledRow (c:ℝ):Measurable (Function.uncurry (scaledRow c)):=by
  unfold Function.uncurry scaledRow cauchyRow;fun_prop

private theorem measurable_columnDensity (n:ℕ)(c:Fin n→ℝ):Measurable (columnDensity n c):=by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let tail: (Fin (n+1)→ℝ) → (Fin n→ℝ):=fun v i=>v i.succ
    have H:Measurable tail:=by unfold tail;fun_prop
    have hR:Measurable (fun v:Fin (n+1)→ℝ=>Real.sqrt (tailSquare (tail v) 0)):=
      Real.continuous_sqrt.measurable.comp ((measurable_tailSquare 0).comp H)
    exact ((measurable_scaledRow (c 0)).comp (hR.prodMk (measurable_pi_apply 0))).mul
      ((ih (fun i=>c i.succ)).comp H)

/-- Absolute integrability and exact product mass of the conditional
rank-lowering column measure. -/
theorem columnDensity_integrable_mass (n:ℕ)(c:Fin n→ℝ)(hc:∀i,0<c i):
    Integrable (columnDensity n c) ∧ (∫v:Fin n→ℝ,columnDensity n c v)=∏i,cauchyMass (c i):=by
  induction n with
  | zero =>
    change Integrable (fun _ : Fin 0→ℝ=>(1:ℝ)) ∧ _=_
    rw [Measure.volume_pi_eq_dirac (0:Fin 0→ℝ)]
    simp [columnDensity]
  | succ n ih =>
    let d:Fin n→ℝ:=fun i=>c i.succ
    let F:ℝ×(Fin n→ℝ)→ℝ:=fun p=>
      scaledRow (c 0) (Real.sqrt (tailSquare p.2 0)) p.1*columnDensity n d p.2
    have Hd:=ih d fun i=>hc i.succ
    let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0
    have hm:MeasurePreserving e volume (volume.prod volume):=
      volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0
    have eq:columnDensity (n+1) c=F ∘ e:=by
      funext v
      simp [columnDensity,F,d,e,MeasurableEquiv.piFinSuccAbove]
      rfl
    have hF:Measurable F:=by
      have hR:Measurable (fun p:ℝ×(Fin n→ℝ)=>Real.sqrt (tailSquare p.2 0)):=
        Real.continuous_sqrt.measurable.comp ((measurable_tailSquare 0).comp measurable_snd)
      exact ((measurable_scaledRow (c 0)).comp (hR.prodMk measurable_fst)).mul
        ((measurable_columnDensity n d).comp measurable_snd)
    have inner (v:Fin n→ℝ): (∫x:ℝ,F (x,v))=cauchyMass (c 0)*columnDensity n d v:=by
      change (∫x:ℝ,scaledRow (c 0) (Real.sqrt (tailSquare v 0)) x*columnDensity n d v)=_
      rw [integral_mul_const,integral_scaledRow _ (Real.sqrt_pos.mpr (tailSquare_pos _ _))]
    have hprod:Integrable F (volume.prod volume):=by
      apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
      constructor
      · filter_upwards with v
        change Integrable (fun x:ℝ=>scaledRow (c 0) (Real.sqrt (tailSquare v 0)) x*columnDensity n d v)
        exact (scaledRow_integrable (hc 0) (Real.sqrt_pos.mpr (tailSquare_pos v 0))).mul_const _
      · refine (Hd.1.const_mul (cauchyMass (c 0))).congr ?_
        filter_upwards with v
        rw [←inner]
        apply integral_congr_ae
        filter_upwards with x
        have hn:0≤F (x,v):=mul_nonneg (scaledRow_nonneg _ _ (Real.sqrt_pos.mpr (tailSquare_pos _ _)))
          (columnDensity_nonneg n d v)
        exact (Real.norm_of_nonneg hn).symm
    rw [eq]
    constructor
    · exact (hm.integrable_comp_emb e.measurableEmbedding).mpr hprod
    · change (∫v:Fin (n+1)→ℝ,F (e v))=_
      rw [hm.integral_comp e.measurableEmbedding F,integral_prod_symm F hprod]
      simp_rw [inner]
      rw [integral_const_mul,Hd.2,Fin.prod_univ_succ]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.columnDensity_integrable_mass
