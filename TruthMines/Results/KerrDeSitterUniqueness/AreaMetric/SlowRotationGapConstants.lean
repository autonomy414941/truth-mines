module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeylBarrierAlgebra
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Rational constants for the nonperturbative slow-rotation gap.
The contact inequality is the output of the coupled physical Weyl
barrier calculation, not an assumption on the sign of Weyl curvature. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem negative_weyl_contact_lower {Λ e M:ℝ}(Λ0:0<Λ)(M0:0≤M)(M1:M≤Λ/100)(e0:e≤0)
    (H:0≤ -3*e^2+(4*Λ-4*M)*e+(41/5)*M*Λ+12*M^2):
    -(21/1000:ℝ)*Λ≤e:=by
  let v:ℝ:= -e/Λ
  let t:ℝ:=M/Λ
  have v0:0≤v:=div_nonneg (neg_nonneg.mpr e0) Λ0.le
  have t0:0≤t:=div_nonneg M0 Λ0.le
  have t1:t≤1/100:=(div_le_iff₀ Λ0).mpr (by linarith only [M1])
  have eEq:e= -v*Λ:=by dsimp [v];field_simp [Λ0.ne']
  have MEq:M=t*Λ:=by dsimp [t];field_simp [Λ0.ne']
  rw [eEq,MEq] at H
  have HH:0≤(-3*v^2-(4-4*t)*v+(41/5)*t+12*t^2)*Λ^2:=by nlinarith only [H]
  have H0:3*v^2+(4-4*t)*v≤(41/5)*t+12*t^2:=by
    have B:=nonneg_of_mul_nonneg_left HH (sq_pos_of_pos Λ0)
    linarith only [B]
  have B: v≤21/1000:=by
    by_contra! bad
    have H1:=mul_nonneg (sub_nonneg.mpr t1) v0
    have H2:=mul_nonneg (sub_nonneg.mpr t1) t0
    have H3:=mul_nonneg (sub_nonneg.mpr t1) (by norm_num:(0:ℝ)≤1/100)
    have H4:=mul_pos (sub_pos.mpr bad) (show 0<v+21/1000 by positivity)
    nlinarith only [H0,H1,H2,H3,H4,t1,bad]
  rw [eEq]
  linarith only [mul_le_mul_of_nonneg_right B Λ0.le]

theorem coupled_negative_weyl_contact {Λ e M:ℝ}(Λ0:0<Λ)(M0:0≤M)(M1:M≤Λ/100)(e0:e≤0)
    (L S φ ψ P:ℂ)(hE:e=Λ/3+Complex.normSq L-Complex.normSq S+Complex.normSq φ)
    (hg:Complex.normSq φ≤M)(H:0≤coupledWeylBarrierRHS Λ e M L S φ ψ P):
    -(21/1000:ℝ)*Λ≤e:=
  negative_weyl_contact_lower Λ0 M0 M1 e0 (H.trans (coupled_weyl_barrier_upper Λ0 M0 e0 L S φ ψ P hE hg))

def gapX (θ:ℝ):ℝ:=(123/20:ℝ)*Real.pi^2*θ/(1-2*θ)
def gapN (θ:ℝ):ℝ:=Real.pi/((1-gapX θ)*Real.sqrt (1-2*θ))

theorem gap_constants {θ:ℝ}(t0:0≤θ)(t1:θ≤1/100):
    0<1-gapX θ∧2*gapX θ<2∧0≤gapN θ∧gapN θ≤8.34∧
    4*θ*(1+gapN θ)<2/5∧3*(21/1000+2*θ+(41/10)*θ*gapN θ)<127/100∧3*θ<121/400:=by
  have den:0<1-2*θ:=by linarith only [t1]
  have pi2:Real.pi^2≤(3.1416:ℝ)^2:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  have Xle:gapX θ≤0.6194:=by
    unfold gapX
    apply (div_le_iff₀ den).2
    have H:=mul_le_mul pi2 t1 t0 (sq_nonneg (3.1416:ℝ))
    nlinarith only [H,t1]
  have oneX:0<1-gapX θ:=by linarith only [Xle]
  have root0:0<Real.sqrt (1-2*θ):=Real.sqrt_pos.2 den
  have rootlo:(0.98994:ℝ)≤Real.sqrt (1-2*θ):=by
    rw [←Real.sqrt_sq (by norm_num:(0:ℝ)≤0.98994)]
    exact Real.sqrt_le_sqrt (by linarith only [t1])
  have N0:0≤gapN θ:=div_nonneg Real.pi_pos.le (mul_nonneg oneX.le root0.le)
  have Nle:gapN θ≤8.34:=by
    unfold gapN
    apply (div_le_iff₀ (mul_pos oneX root0)).2
    have H:=mul_le_mul (show (0.3806:ℝ)≤1-gapX θ by linarith only [Xle]) rootlo (by norm_num) oneX.le
    linarith only [H,Real.pi_lt_d4]
  have TN:=mul_le_mul t1 Nle N0 (by norm_num:(0:ℝ)≤1/100)
  exact ⟨oneX,by linarith only [Xle],N0,Nle,
    by nlinarith only [TN,t1],by nlinarith only [TN,t1],by linarith only [t1]⟩

theorem gap_sigma_quotient {Λ θ σ g:ℝ}(Λ0:0<Λ)(t0:0≤θ)(t1:θ≤1/100)(g0:0≤g)
    (H:(1-gapX θ)*σ≤(Real.pi*Real.sqrt 3/Real.sqrt (Λ*(1-2*θ)))*g):
    Λ*σ/(Λ+(3/4:ℝ)*g^2)≤gapN θ:=by
  have den:0<1-2*θ:=by linarith only [t1]
  have sΛ:=Real.sqrt_pos.2 Λ0
  have sθ:=Real.sqrt_pos.2 den
  have sqΛ:=Real.sq_sqrt Λ0.le
  have sq3:=Real.sq_sqrt (by norm_num:(0:ℝ)≤3)
  have oneX:0<1-gapX θ:=(gap_constants t0 t1).1
  rw [Real.sqrt_mul Λ0.le] at H
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos sΛ sθ)] at H
  have L:=mul_le_mul_of_nonneg_right H sΛ.le
  have L': (1-gapX θ)*Real.sqrt (1-2*θ)*(Λ*σ)≤Real.pi*(Real.sqrt 3*Real.sqrt Λ*g):=by
    nlinarith only [L,congrArg (fun z:ℝ=>(1-gapX θ)*Real.sqrt (1-2*θ)*σ*z) sqΛ]
  have AM:Real.sqrt 3*Real.sqrt Λ*g≤Λ+(3/4:ℝ)*g^2:=by
    have S:=sq_nonneg (Real.sqrt Λ-Real.sqrt 3*g/2)
    nlinarith only [S,sqΛ,congrArg (fun z:ℝ=>z*g^2) sq3]
  unfold gapN
  apply (div_le_div_iff₀ (by positivity) (mul_pos oneX sθ)).2
  have E:=L'.trans (mul_le_mul_of_nonneg_left AM Real.pi_pos.le)
  nlinarith only [E]

theorem slow_rotation_rescaled_twist {Λ Ab Ac J:ℝ}(Λ0:0<Λ)(Ab0:0<Ab)(Ac0:0<Ac)
    (slow:|J|≤(10:ℝ)^(-23:ℤ)*Λ^3*(min Ab Ac)^4):
    (1.3e22:ℝ)*|J|/(Λ^2*Real.sqrt Λ*(min Ab Ac)^4)≤(13/100:ℝ)*Real.sqrt Λ:=by
  have m0:=lt_min Ab0 Ac0
  have s0:=Real.sqrt_pos.2 Λ0
  apply (div_le_iff₀ (by positivity)).2
  have E:=mul_le_mul_of_nonneg_left slow (by norm_num:(0:ℝ)≤1.3e22)
  norm_num at E
  have sq:=Real.sq_sqrt Λ0.le
  nlinarith only [E,congrArg (fun z:ℝ=>(13/100)*Λ^2*(min Ab Ac)^4*z) sq]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
