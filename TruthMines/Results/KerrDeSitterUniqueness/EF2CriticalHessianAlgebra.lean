/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Finite Hessian trace minimization at an EF2 critical point

Two actual symmetric Hessian blocks, each with one drift entry,
obey the weighted trace and critical-point constraints. The
quadratic norm bound follows from the exact trace decomposition
and a two-variable weighted Cauchy inequality. The three scalar
pieces of the logarithmic Bochner lower bound are then controlled
with the exact constants. This is the finite algebra step; it does
not assert the differential domain Bochner identity or regularity
of the geometric fields. -/

@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The two symmetric Hessians and their drift entries: A,B,C,D
represent H11,H12,H22,H3 respectively, with subscript 1 or 2. -/
def ef2HessianNormSq (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂:ℝ):ℝ:=
  A₁^2+2*B₁^2+C₁^2+D₁^2+A₂^2+2*B₂^2+C₂^2+D₂^2

theorem ef2_trace_decomposition (A C D τ:ℝ)(hτ:A+C+D=τ):
    A^2+C^2+D^2=τ^2/3+(3/2:ℝ)*(A-τ/3)^2+(C-D)^2/2:=by
  rw [←hτ]
  ring

/-- Weighted Cauchy with the literal diagonal coefficient 3/2 and
off-diagonal coefficient 2. Its remainder is an exact square. -/
theorem ef2_weighted_cauchy (m k b u:ℝ)(hm:0≤m)(hk:0≤k):
    6*(Real.sqrt m*b+Real.sqrt k*u)^2≤
      ((3/2:ℝ)*b^2+2*u^2)*(4*m+3*k):=by
  have H:((3/2:ℝ)*b^2+2*u^2)*(4*m+3*k)-
      6*(Real.sqrt m*b+Real.sqrt k*u)^2=
      (3*Real.sqrt k*b-4*Real.sqrt m*u)^2/2:=by
    ring_nf
    rw [Real.sq_sqrt hm,Real.sq_sqrt hk]
    ring
  nlinarith only [H,sq_nonneg (3*Real.sqrt k*b-4*Real.sqrt m*u)]

private theorem ef2_constraint_bound {m k E lam e n A U:ℝ}
    (hm:0≤m)(hk:0≤k)(hE:E=m+k)(hpos:0<E)
    (constraint:Real.sqrt m*A+Real.sqrt k*U= -E*Real.sqrt m*n):
    6*m*(E*n-lam*e/3)^2/(3*E+m)≤(3/2:ℝ)*(A+lam*e/3)^2+2*U^2:=by
  have hb:Real.sqrt m*(A+lam*e/3)+Real.sqrt k*U= -Real.sqrt m*(E*n-lam*e/3):=by
    calc
      _ = (Real.sqrt m*A+Real.sqrt k*U)+Real.sqrt m*(lam*e/3):=by ring
      _ = _ := by rw [constraint];ring
  have H:=ef2_weighted_cauchy m k (A+lam*e/3) U hm hk
  rw [hb,neg_mul,neg_sq,mul_pow,Real.sq_sqrt hm] at H
  have hd:0<3*E+m:=by linarith
  apply (div_le_iff₀ hd).2
  rw [show 3*E+m=4*m+3*k by linarith]
  linarith only [H]

/-- The exact norm estimate in EF2(1a), with the off-diagonal
entry of the other symmetric block in each critical constraint. -/
theorem ef2_hessian_norm_minimum {m₁ m₂ E lam e₁ e₂ n₁ n₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂:ℝ}
    (hm₁:0≤m₁)(hm₂:0≤m₂)(hE:E=m₁+m₂)(hpos:0<E)
    (he:e₁^2+e₂^2=1)
    (htrace₁:A₁+C₁+D₁= -lam*e₁)(htrace₂:A₂+C₂+D₂= -lam*e₂)
    (hcrit₁:Real.sqrt m₁*A₁+Real.sqrt m₂*B₂= -E*Real.sqrt m₁*n₁)
    (hcrit₂:Real.sqrt m₁*B₁+Real.sqrt m₂*C₂= -E*Real.sqrt m₂*n₂):
    4*(m₁*(n₁-lam*e₁/(3*E))^2/(1+m₁/(3*E))+
       m₂*(n₂-lam*e₂/(3*E))^2/(1+m₂/(3*E)))+2*lam^2/(3*E)≤
      2*ef2HessianNormSq A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂/E:=by
  have h₁:=ef2_trace_decomposition A₁ C₁ D₁ (-lam*e₁) htrace₁
  have h₂:=ef2_trace_decomposition C₂ A₂ D₂ (-lam*e₂) (by linarith)
  have hTrace:(-lam*e₁)^2/3+(-lam*e₂)^2/3=lam^2/3:=by
    linear_combination (lam^2/3)*he
  have H:lam^2/3+((3/2:ℝ)*(A₁+lam*e₁/3)^2+2*B₂^2)+
      ((3/2:ℝ)*(C₂+lam*e₂/3)^2+2*B₁^2)≤ef2HessianNormSq A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂:=by
    unfold ef2HessianNormSq
    nlinarith only [h₁,h₂,hTrace,sq_nonneg (C₁-D₁),sq_nonneg (A₂-D₂)]
  have c₁:=ef2_constraint_bound (lam:=lam) (e:=e₁) hm₁ hm₂ hE hpos hcrit₁
  have c₂:=ef2_constraint_bound (lam:=lam) (e:=e₂) hm₂ hm₁ (show E=m₂+m₁ by linarith) hpos
    (show Real.sqrt m₂*C₂+Real.sqrt m₁*B₁= -E*Real.sqrt m₂*n₂ by rw [add_comm];exact hcrit₂)
  have hLower:lam^2/3+6*m₁*(E*n₁-lam*e₁/3)^2/(3*E+m₁)+
      6*m₂*(E*n₂-lam*e₂/3)^2/(3*E+m₂)≤ef2HessianNormSq A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂:=by
    linarith only [H,c₁,c₂]
  have hEq(m e n:ℝ)(hm:0≤m):
      2*(6*m*(E*n-lam*e/3)^2/(3*E+m))/E=
        4*m*(n-lam*e/(3*E))^2/(1+m/(3*E)):=by
    have hd:0<3*E+m:=by linarith
    have hd':0<1+m/(3*E):=by positivity
    field_simp [hpos.ne',hd.ne',hd'.ne']
    ring
  have hScaled:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLower (by norm_num:0≤(2:ℝ))) hpos.le
  calc
    _ = 2*(lam^2/3+6*m₁*(E*n₁-lam*e₁/3)^2/(3*E+m₁)+
      6*m₂*(E*n₂-lam*e₂/3)^2/(3*E+m₂))/E:=by
        rw [show 2*(lam^2/3+6*m₁*(E*n₁-lam*e₁/3)^2/(3*E+m₁)+
          6*m₂*(E*n₂-lam*e₂/3)^2/(3*E+m₂))/E=
          2*lam^2/(3*E)+2*(6*m₁*(E*n₁-lam*e₁/3)^2/(3*E+m₁))/E+
          2*(6*m₂*(E*n₂-lam*e₂/3)^2/(3*E+m₂))/E by ring,hEq m₁ e₁ n₁ hm₁,hEq m₂ e₂ n₂ hm₂]
        ring
    _ ≤ _ := hScaled

/-- The scalar expression supplied by the differential Bochner
and critical-point relations, with the target Hessian bound
subtracted in its literal form. -/
def ef2CriticalLogLower (N E m₁ m₂ lam e₁ e₂ n₁ n₂:ℝ):ℝ:=
  2*N/E+E+2*m₁*m₂/E+4*lam-4*(m₁*n₁^2+m₂*n₂^2)-
    (E-(m₁*n₁^2+m₂*n₂^2))-2*lam*(n₁*e₁+n₂*e₂)

def ef2ThreePieceLower (E m₁ m₂ lam e₁ e₂ n₁ n₂:ℝ):ℝ:=
  (2*m₁*m₂/E+3*m₁*m₂*(n₁^2/(3*E+m₁)+n₂^2/(3*E+m₂)))+
  lam*(4-(n₁*e₁*(2+8*m₁/(3*E+m₁))+n₂*e₂*(2+8*m₂/(3*E+m₂))))+
  (2*lam^2/(3*E))*(1-(2*m₁*e₁^2/(3*E+m₁)+2*m₂*e₂^2/(3*E+m₂)))

/-- The precise three-piece lower bound written in the proof. The
last piece is a safe lower bound: the direct expansion in fact
has the plus sign before the nonnegative square correction. -/
theorem ef2_critical_three_pieces {N E m₁ m₂ lam e₁ e₂ n₁ n₂:ℝ}
    (hm₁:0≤m₁)(hm₂:0≤m₂)(hE:E=m₁+m₂)(hpos:0<E)
    (hNorm:4*(m₁*(n₁-lam*e₁/(3*E))^2/(1+m₁/(3*E))+
      m₂*(n₂-lam*e₂/(3*E))^2/(1+m₂/(3*E)))+2*lam^2/(3*E)≤2*N/E):
    ef2ThreePieceLower E m₁ m₂ lam e₁ e₂ n₁ n₂≤ef2CriticalLogLower N E m₁ m₂ lam e₁ e₂ n₁ n₂:=by
  have hExp(m k e n:ℝ)(hm:0≤m)(hk:0≤k)(hEk:E=m+k):
      4*m*(n-lam*e/(3*E))^2/(1+m/(3*E))-3*m*n^2-2*lam*n*e=
        3*m*k*n^2/(3*E+m)-lam*n*e*(2+8*m/(3*E+m))+
          4*m*lam^2*e^2/(3*E*(3*E+m)):=by
    have hd:0<3*E+m:=by linarith
    have hd':0<1+m/(3*E):=by positivity
    rw [show k=E-m by linarith,show 1+m/(3*E)=(3*E+m)/(3*E) by field_simp [hpos.ne']]
    field_simp [hd.ne',hpos.ne']
    ring
  have h₁:=hExp m₁ m₂ e₁ n₁ hm₁ hm₂ hE
  have h₂:=hExp m₂ m₁ e₂ n₂ hm₂ hm₁ (by linarith)
  have hc₁:0≤4*m₁*lam^2*e₁^2/(3*E*(3*E+m₁)):=by positivity
  have hc₂:0≤4*m₂*lam^2*e₂^2/(3*E*(3*E+m₂)):=by positivity
  have hD:0≤(2*lam^2/(3*E))*(2*m₁*e₁^2/(3*E+m₁)+2*m₂*e₂^2/(3*E+m₂)):=by positivity
  let a₁:=4*m₁*(n₁-lam*e₁/(3*E))^2/(1+m₁/(3*E))
  let a₂:=4*m₂*(n₂-lam*e₂/(3*E))^2/(1+m₂/(3*E))
  have hNorm':a₁+a₂+2*lam^2/(3*E)≤2*N/E:=by
    have hEq:a₁+a₂+2*lam^2/(3*E)=
      4*(m₁*(n₁-lam*e₁/(3*E))^2/(1+m₁/(3*E))+
        m₂*(n₂-lam*e₂/(3*E))^2/(1+m₂/(3*E)))+2*lam^2/(3*E):=by
        unfold a₁ a₂
        ring
    rwa [hEq]
  let G:=2*m₁*m₂/E+4*lam-3*(m₁*n₁^2+m₂*n₂^2)-2*lam*(n₁*e₁+n₂*e₂)
  have hL:a₁+a₂+2*lam^2/(3*E)+G≤ef2CriticalLogLower N E m₁ m₂ lam e₁ e₂ n₁ n₂:=by
    have hEq:ef2CriticalLogLower N E m₁ m₂ lam e₁ e₂ n₁ n₂=2*N/E+G:=by
      unfold ef2CriticalLogLower G
      ring
    rw [hEq]
    simpa only [add_comm G] using add_le_add_right hNorm' G
  have hExpansion:a₁+a₂+2*lam^2/(3*E)+G=
      ef2ThreePieceLower E m₁ m₂ lam e₁ e₂ n₁ n₂+
        4*m₁*lam^2*e₁^2/(3*E*(3*E+m₁))+4*m₂*lam^2*e₂^2/(3*E*(3*E+m₂))+
        (2*lam^2/(3*E))*(2*m₁*e₁^2/(3*E+m₁)+2*m₂*e₂^2/(3*E+m₂)):=by
    unfold ef2ThreePieceLower a₁ a₂ G
    linear_combination h₁+h₂
  rw [hExpansion] at hL
  linarith only [hL,hc₁,hc₂,hD]

private theorem ef2_coefficient_bound {m E:ℝ}(hm:0≤m)(hE:0<E)(hle:m≤E):
    0≤2+8*m/(3*E+m) ∧ 2+8*m/(3*E+m)≤4:=by
  have hd:0<3*E+m:=by linarith
  constructor
  · positivity
  · have h:8*m/(3*E+m)≤2:=(div_le_iff₀ hd).2 (by linarith)
    linarith

private theorem ef2_drift_coefficient_bound {m E:ℝ}(hm:0≤m)(hE:0<E)(hle:m≤E):
    0≤2*m/(3*E+m) ∧ 2*m/(3*E+m)≤1/2:=by
  have hd:0<3*E+m:=by linarith
  exact ⟨by positivity,(div_le_iff₀ hd).2 (by linarith)⟩

/-- Cauchy--Schwarz for the two absolute-value vectors, with the
second vector normalized by the actual unit direction constraint. -/
private theorem ef2_abs_cauchy (n₁ n₂ e₁ e₂:ℝ)(he:e₁^2+e₂^2=1):
    |n₁| * |e₁|+|n₂| * |e₂|≤Real.sqrt (n₁^2+n₂^2):=by
  have hEq:(|n₁| * |e₁|+|n₂| * |e₂|)^2+(|n₁| * |e₂|-|n₂| * |e₁|)^2=n₁^2+n₂^2:=by
    calc
      _ = (|n₁|^2+|n₂|^2)*(|e₁|^2+|e₂|^2):=by ring
      _ = _ := by rw [sq_abs,sq_abs,sq_abs,sq_abs,he,mul_one]
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [hEq,sq_nonneg (|n₁| * |e₂|-|n₂| * |e₁|)]

/-- Each piece is bounded from below with the exact constants,
including the strictly positive lambda-squared remainder. -/
theorem ef2_three_pieces_positive_bound {E m₁ m₂ lam e₁ e₂ n₁ n₂:ℝ}
    (hm₁:0≤m₁)(hm₂:0≤m₂)(hE:E=m₁+m₂)(hpos:0<E)(hlam:0<lam)
    (he:e₁^2+e₂^2=1):
    4*lam*(1-Real.sqrt (n₁^2+n₂^2))+lam^2/(3*E)≤ef2ThreePieceLower E m₁ m₂ lam e₁ e₂ n₁ n₂:=by
  let c₁:=2+8*m₁/(3*E+m₁)
  let c₂:=2+8*m₂/(3*E+m₂)
  let r₁:=2*m₁/(3*E+m₁)
  let r₂:=2*m₂/(3*E+m₂)
  have hc₁:=ef2_coefficient_bound hm₁ hpos (show m₁≤E by linarith)
  have hc₂:=ef2_coefficient_bound hm₂ hpos (show m₂≤E by linarith)
  have hr₁:=ef2_drift_coefficient_bound hm₁ hpos (show m₁≤E by linarith)
  have hr₂:=ef2_drift_coefficient_bound hm₂ hpos (show m₂≤E by linarith)
  have hcoef(c n e:ℝ)(hc:0≤c∧c≤4):c*n*e≤4*(|n| * |e|):=by
    calc
      _ = c*(n*e):=by ring
      _ ≤ c*|n*e|:=mul_le_mul_of_nonneg_left (le_abs_self _) hc.1
      _ = c*(|n| * |e|):=by rw [abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc.2 (by positivity)
  have hC:c₁*n₁*e₁+c₂*n₂*e₂≤4*Real.sqrt (n₁^2+n₂^2):=by
    have H:=mul_le_mul_of_nonneg_left (ef2_abs_cauchy n₁ n₂ e₁ e₂ he) (by norm_num:0≤(4:ℝ))
    linarith only [H,hcoef c₁ n₁ e₁ hc₁,hcoef c₂ n₂ e₂ hc₂]
  have hR:r₁*e₁^2+r₂*e₂^2≤1/2:=by
    have H1:=mul_le_mul_of_nonneg_right hr₁.2 (sq_nonneg e₁)
    have H2:=mul_le_mul_of_nonneg_right hr₂.2 (sq_nonneg e₂)
    linarith only [H1,H2,he]
  have hFirst:0≤2*m₁*m₂/E+3*m₁*m₂*(n₁^2/(3*E+m₁)+n₂^2/(3*E+m₂)):=by positivity
  have hSecond:4*lam*(1-Real.sqrt (n₁^2+n₂^2))≤lam*(4-(n₁*e₁*c₁+n₂*e₂*c₂)):=by
    have H:=mul_le_mul_of_nonneg_left hC hlam.le
    linarith only [H]
  have hThird:lam^2/(3*E)≤(2*lam^2/(3*E))*(1-(r₁*e₁^2+r₂*e₂^2)):=by
    have H:=mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-(r₁*e₁^2+r₂*e₂^2) by linarith)
      (show 0≤2*lam^2/(3*E) by positivity)
    calc
      _ = 2*lam^2/(3*E)*(1/2):=by ring
      _ ≤ _ := H
  unfold ef2ThreePieceLower
  change _≤_+lam*(4-(n₁*e₁*c₁+n₂*e₂*c₂))+
    (2*lam^2/(3*E))*(1-(2*m₁*e₁^2/(3*E+m₁)+2*m₂*e₂^2/(3*E+m₂)))
  have hEq:2*m₁*e₁^2/(3*E+m₁)+2*m₂*e₂^2/(3*E+m₂)=r₁*e₁^2+r₂*e₂^2:=by
    dsimp [r₁,r₂]
    ring
  rw [hEq]
  linarith only [hFirst,hSecond,hThird]

/-- The quantitative lower bound for the actual constrained finite
Hessian data, before imposing the strict target gradient gap. -/
theorem ef2_critical_hessian_log_lower_bound {m₁ m₂ E lam e₁ e₂ n₁ n₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂:ℝ}
    (hm₁:0≤m₁)(hm₂:0≤m₂)(hE:E=m₁+m₂)(hpos:0<E)(hlam:0<lam)
    (he:e₁^2+e₂^2=1)
    (htrace₁:A₁+C₁+D₁= -lam*e₁)(htrace₂:A₂+C₂+D₂= -lam*e₂)
    (hcrit₁:Real.sqrt m₁*A₁+Real.sqrt m₂*B₂= -E*Real.sqrt m₁*n₁)
    (hcrit₂:Real.sqrt m₁*B₁+Real.sqrt m₂*C₂= -E*Real.sqrt m₂*n₂):
    4*lam*(1-Real.sqrt (n₁^2+n₂^2))+lam^2/(3*E)≤
      ef2CriticalLogLower (ef2HessianNormSq A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂) E m₁ m₂ lam e₁ e₂ n₁ n₂:=by
  have hNorm:=ef2_hessian_norm_minimum hm₁ hm₂ hE hpos he htrace₁ htrace₂ hcrit₁ hcrit₂
  have H:=ef2_critical_three_pieces hm₁ hm₂ hE hpos hNorm
  have G:=ef2_three_pieces_positive_bound hm₁ hm₂ hE hpos hlam he (n₁:=n₁) (n₂:=n₂)
  exact G.trans H

/-- The strict lower bound for the actual finite Hessian data.
No differential Bochner identity or geometric compactness is
postulated by this algebraic result. -/
theorem ef2_critical_hessian_log_positive {m₁ m₂ E lam e₁ e₂ n₁ n₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂:ℝ}
    (hm₁:0≤m₁)(hm₂:0≤m₂)(hE:E=m₁+m₂)(hpos:0<E)(hlam:0<lam)
    (he:e₁^2+e₂^2=1)(hn:n₁^2+n₂^2<1)
    (htrace₁:A₁+C₁+D₁= -lam*e₁)(htrace₂:A₂+C₂+D₂= -lam*e₂)
    (hcrit₁:Real.sqrt m₁*A₁+Real.sqrt m₂*B₂= -E*Real.sqrt m₁*n₁)
    (hcrit₂:Real.sqrt m₁*B₁+Real.sqrt m₂*C₂= -E*Real.sqrt m₂*n₂):
    0<ef2CriticalLogLower (ef2HessianNormSq A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂) E m₁ m₂ lam e₁ e₂ n₁ n₂:=by
  have hs:Real.sqrt (n₁^2+n₂^2)<1:=by
    exact (Real.sqrt_lt' (by norm_num:0<(1:ℝ))).2 (by simpa using hn)
  have h:0<4*lam*(1-Real.sqrt (n₁^2+n₂^2))+lam^2/(3*E):=by positivity
  exact h.trans_le (ef2_critical_hessian_log_lower_bound hm₁ hm₂ hE hpos hlam he htrace₁ htrace₂ hcrit₁ hcrit₂)

end TruthMines.Results.KerrDeSitterUniqueness
end
