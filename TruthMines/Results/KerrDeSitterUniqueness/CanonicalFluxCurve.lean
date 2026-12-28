module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
import Mathlib.Tactic

/-! # Canonical Kerr--de Sitter root-ratio curves at fixed horizon flux ratio

At fixed positive flux ratio less than one, a continuous curve
of actual root data joins the zero-rotation and triple-root ends.
The end at the triple root is used only for the scalar intermediate
value argument and is never asserted to be subextremal. -/

@[expose] public noncomputable section
open Set
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux

/-- Positive zero-spin endpoint of the quadratic flux equation. -/
def xmin(q:ℝ):ℝ:=(Real.sqrt ((1-q)^2+16*q)-(1-q))/4
def numerator(x:ℝ):ℝ:=x+2*x^2
def denominator(x:ℝ):ℝ:=2+x
def W(q x:ℝ):ℝ:=(numerator x-q*denominator x)/(1-q)
def negativeRootRatio(q x:ℝ):ℝ:=(Real.sqrt ((1+x)^2+4*W q x)-(1+x))/2

theorem xmin_spec {q:ℝ}(q0:0<q)(q1:q<1):
    0<xmin q∧xmin q<1∧numerator (xmin q)=q*denominator (xmin q):=by
  let b:=1-q
  let D:=b^2+16*q
  let h:=Real.sqrt D
  let x:=xmin q
  have bp:0<b:=by dsimp [b];linarith
  have dp:0<D:=by unfold D;positivity
  have h0:0<h:=Real.sqrt_pos_of_pos dp
  have h2:h^2=D:=Real.sq_sqrt dp.le
  have he:b<h:=by nlinarith [show 0<16*q by positivity]
  have dx:4*x=h-b:=by unfold x xmin b h D;ring
  have eq:2*x^2+(1-q)*x=2*q:=by
    change h^2=b^2+16*q at h2
    have bb:b=1-q:=rfl
    have d':h=4*x+b:=by linarith
    rw [d'] at h2
    rw [bb] at h2
    nlinarith [h2]
  have xp:0<x:=by linarith
  have x1:x<1:=by
    by_contra! a
    have z:0≤(x-1)*(2*(x+1)+(1-q)):=mul_nonneg (sub_nonneg.mpr a) (by linarith)
    nlinarith [z,eq]
  refine ⟨xp,x1,?_⟩
  change numerator x=q*denominator x
  unfold numerator denominator
  nlinarith [eq]

theorem xmin_flux_zero {q:ℝ}(q0:0<q)(q1:q<1):
    W q (xmin q)=0:=by
  unfold W
  rw [(xmin_spec q0 q1).2.2,sub_self,zero_div]

private theorem numerator_difference {q x:ℝ}(q0:0<q)(q1:q<1):
    numerator x-q*denominator x=(x-xmin q)*(2*(x+xmin q)+(1-q)):=by
  have d:=(xmin_spec q0 q1).2.2
  unfold numerator denominator at *
  linear_combination d

theorem W_nonneg {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Icc (xmin q) 1):0≤W q x:=by
  have p:=xmin_spec q0 q1
  unfold W
  apply div_nonneg _ (by linarith)
  rw [numerator_difference q0 q1]
  exact mul_nonneg (sub_nonneg.mpr hx.1) (by linarith [p.1,hx.1])

theorem W_pos {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Ioo (xmin q) 1):0<W q x:=by
  have p:=xmin_spec q0 q1
  unfold W
  apply div_pos _ (by linarith)
  rw [numerator_difference q0 q1]
  exact mul_pos (sub_pos.mpr hx.1) (by linarith [p.1,hx.1])

theorem W_lt_own {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Ico (xmin q) 1):
    W q x<numerator x:=by
  unfold W
  apply (div_lt_iff₀ (sub_pos.mpr q1)).2
  have xp:0<x:=lt_of_lt_of_le (xmin_spec q0 q1).1 hx.1
  have e:numerator x<denominator x:=by
    unfold numerator denominator
    nlinarith [mul_pos (sub_pos.mpr hx.2) (add_pos xp zero_lt_one)]
  nlinarith [mul_pos q0 (sub_pos.mpr e)]

theorem ratio_spec {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Icc (xmin q) 1):
    let z:=negativeRootRatio q x
    0≤z∧(1+x)*z+z^2=W q x:=by
  intro z
  have xp:0<x:=lt_of_lt_of_le (xmin_spec q0 q1).1 hx.1
  have w:=W_nonneg q0 q1 hx
  let D:=(1+x)^2+4*W q x
  let r:=Real.sqrt D
  have D0:0≤D:=by unfold D;positivity
  have hr:0≤r:=Real.sqrt_nonneg _
  have rr:r^2=D:=Real.sq_sqrt D0
  have h:2*z=r-(1+x):=by unfold z negativeRootRatio r D;ring
  have le:1+x≤r:=by nlinarith
  have ep:r=2*z+(1+x):=by linarith
  rw [ep] at rr
  unfold D at rr
  exact ⟨by linarith,by nlinarith [rr]⟩

theorem ratio_lt {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Ico (xmin q) 1):
    negativeRootRatio q x<x:=by
  obtain ⟨z0,e⟩:=ratio_spec q0 q1 ⟨hx.1,hx.2.le⟩
  let z:=negativeRootRatio q x
  change 0≤z at z0
  change (1+x)*z+z^2=W q x at e
  change z<x
  have xp:0<x:=lt_of_lt_of_le (xmin_spec q0 q1).1 hx.1
  have h:=W_lt_own q0 q1 hx
  unfold numerator at h
  by_contra! a
  have p:0≤(z-x)*(1+x+z+x):=mul_nonneg (sub_nonneg.mpr a) (by linarith)
  nlinarith

theorem ratio_pos {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Ioo (xmin q) 1):
    0<negativeRootRatio q x:=by
  obtain ⟨z0,e⟩:=ratio_spec q0 q1 ⟨hx.1.le,hx.2.le⟩
  have w:=W_pos q0 q1 hx
  by_contra! a
  have z:negativeRootRatio q x=0:=le_antisymm a z0
  rw [z] at e
  simp at e
  linarith

theorem ratio_at_min {q:ℝ}(q0:0<q)(q1:q<1):
    negativeRootRatio q (xmin q)=0:=by
  obtain ⟨z0,e⟩:=ratio_spec q0 q1 ⟨le_rfl,(xmin_spec q0 q1).2.1.le⟩
  have x0:0<xmin q:=(xmin_spec q0 q1).1
  rw [xmin_flux_zero q0 q1] at e
  by_contra h
  have hn:negativeRootRatio q (xmin q)≠0:=h
  have zp:0<negativeRootRatio q (xmin q):=lt_of_le_of_ne z0 (Ne.symm hn)
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (by linarith) zp) (sq_nonneg _))) e

theorem ratio_at_one {q:ℝ}(q1:q<1):negativeRootRatio q 1=1:=by
  have h:W q 1=3:=by unfold W numerator denominator;field_simp [sub_ne_zero.mpr q1.ne'];ring
  unfold negativeRootRatio
  rw [h]
  norm_num

/-- The actual radial-polynomial flux ratio of the outer roots. -/
def rootFluxRatio(x z:ℝ):ℝ:=(x-z)*(1+2*x+z)/((1-z)*(2+x+z))

theorem fixed_ratio {q x:ℝ}(q0:0<q)(q1:q<1)(hx:x∈Ico (xmin q) 1):
    rootFluxRatio x (negativeRootRatio q x)=q:=by
  let z:=negativeRootRatio q x
  obtain ⟨hz,e⟩:=ratio_spec q0 q1 ⟨hx.1,hx.2.le⟩
  have zx:z<x:=ratio_lt q0 q1 hx
  have xp:0<x:=lt_of_lt_of_le (xmin_spec q0 q1).1 hx.1
  have d:0<(1-z)*(2+x+z):=mul_pos (by linarith [hx.2]) (by linarith)
  have eq:(1-q)*((1+x)*z+z^2)=numerator x-q*denominator x:=by
    change (1+x)*z+z^2=W q x at e
    unfold W at e
    exact (mul_comm _ _).trans ((eq_div_iff (sub_pos.mpr q1).ne').mp e)
  unfold rootFluxRatio
  change (x-z)*(1+2*x+z)/((1-z)*(2+x+z))=q
  apply (div_eq_iff d.ne').2
  unfold numerator denominator at eq
  linear_combination -eq

theorem curve_cont(q:ℝ):Continuous (negativeRootRatio q):=by
  unfold negativeRootRatio W numerator denominator
  fun_prop

end TruthMines.Results.KerrDeSitterUniqueness.CanonicalFlux
