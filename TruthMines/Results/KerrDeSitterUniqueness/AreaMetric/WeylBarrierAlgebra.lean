module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Exact complex-algebraic coercivity of the small-rotation Weyl barrier

The coupled Bochner operator at a real Weyl barrier uses the actual
physical complex components L,S, φ, ψ and P. No numerical sampling
or phase choice is needed: the potentially positive terms are
completed into negative squares. The product identities use
Re/Im(S conj φ) and Re/Im(L conj φ), so the proof also applies when
φ vanishes. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

open Complex

def coupledWeylBarrierRHS (Λ e M:ℝ) (L S φ ψ P:ℂ):ℝ :=
  let g:=Complex.normSq φ
  let l2:=Complex.normSq L
  let s2:=Complex.normSq S
  4*Λ*e-3*e^2+12*(S*starRingEnd ℂ φ).re^2-9*Complex.normSq P+
    4*Complex.normSq (ψ+(L+S)*φ)-
    2*(4*Complex.normSq ψ+8*(ψ*starRingEnd ℂ φ*starRingEnd ℂ L).re+
      g*(12*s2+12*(S*starRingEnd ℂ L).re+2*l2+8*Λ/3-2*e)+6*g^2-
      ((starRingEnd ℂ φ)^2*(4*L*S+2*S^2)).re-
      12*((starRingEnd ℂ φ)^2*P).re)-
    (41/10:ℝ)*M*(8*l2-2*Λ)

private theorem rotation_square (L S φ ψ:ℂ):
    4*Complex.normSq (ψ+(L+S)*φ)-8*Complex.normSq ψ-
        16*(ψ*starRingEnd ℂ φ*starRingEnd ℂ L).re
    =8*Complex.normSq φ*(Complex.normSq S+Complex.normSq L)-
      4*Complex.normSq (ψ-(S-L)*φ) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem weyl_square (φ P:ℂ):
    -9*Complex.normSq P+24*((starRingEnd ℂ φ)^2*P).re
    =16*(Complex.normSq φ)^2-
      9*Complex.normSq (P-(4/3:ℂ)*φ^2) := by
  simp only [pow_two,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im]
  norm_num [Complex.div_re,Complex.div_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Phase-free completion of the remaining chiral shear terms.
The on-shell Weyl real-part identity is exactly
e = Λ/3 + |L|² - |S|² + |φ|². -/
theorem chiral_barrier_remainder {Λ e:ℝ} (L S φ:ℂ)
    (hE:e=Λ/3+Complex.normSq L-Complex.normSq S+Complex.normSq φ) :
    let g:=Complex.normSq φ
    12*(S*starRingEnd ℂ φ).re^2+
      8*g*(Complex.normSq S+Complex.normSq L)-
      g*(24*Complex.normSq S+24*(S*starRingEnd ℂ L).re+4*Complex.normSq L)+
      2*((starRingEnd ℂ φ)^2*(4*L*S+2*S^2)).re
    ≤(124/5:ℝ)*g*Complex.normSq L+8*g*(Λ/3+g-e) := by
  dsimp only
  let A:=(S*starRingEnd ℂ φ).re
  let B:=(S*starRingEnd ℂ φ).im
  let C:=(L*starRingEnd ℂ φ).re
  let D:=(L*starRingEnd ℂ φ).im
  let g:=Complex.normSq φ
  have Ssq:A^2+B^2=g*Complex.normSq S:=by
    dsimp [A,B,g]
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have Lsq:C^2+D^2=g*Complex.normSq L:=by
    dsimp [C,D,g]
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have E:
      12*A^2+8*g*(Complex.normSq S+Complex.normSq L)-
      g*(24*Complex.normSq S+24*(S*starRingEnd ℂ L).re+4*Complex.normSq L)+
      2*((starRingEnd ℂ φ)^2*(4*L*S+2*S^2)).re=
      -20*B^2-16*A*C-32*B*D+4*(C^2+D^2) := by
    dsimp [A,B,C,D,g]
    simp only [pow_two,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    norm_num
    ring
  change 12*A^2+8*g*(Complex.normSq S+Complex.normSq L)-
    g*(24*Complex.normSq S+24*(S*starRingEnd ℂ L).re+4*Complex.normSq L)+
    2*((starRingEnd ℂ φ)^2*(4*L*S+2*S^2)).re≤_
  rw [E]
  have A1:-16*A*C≤8*A^2+8*C^2:=by nlinarith only [sq_nonneg (A+C)]
  have B1:-20*B^2-32*B*D≤(64/5:ℝ)*D^2:=by
    nlinarith only [sq_nonneg (B+(4/5:ℝ)*D)]
  have hS:0≤g:=Complex.normSq_nonneg φ
  have rel:g*Complex.normSq S=g*(Λ/3+Complex.normSq L+g-e):=by rw [hE];ring
  have N1:A^2≤g*Complex.normSq S:=by nlinarith only [Ssq,sq_nonneg B]
  have N2:12*C^2+(84/5:ℝ)*D^2≤(84/5:ℝ)*g*Complex.normSq L:=by
    nlinarith only [Lsq,sq_nonneg C]
  nlinarith only [A1,B1,N1,N2,rel]

/-- At nonpositive real Weyl curvature, the exact coupled barrier
right hand side has the stated negative quadratic bound. In the
Einstein application M is a uniform upper bound for |j|²/4,
and e is the real self-dual Weyl scalar. -/
theorem coupled_weyl_barrier_upper {Λ e M:ℝ} (Λ0:0<Λ) (M0:0≤M) (e0:e≤0)
    (L S φ ψ P:ℂ) (hE:e=Λ/3+Complex.normSq L-Complex.normSq S+Complex.normSq φ)
    (hg:Complex.normSq φ≤M) :
    coupledWeylBarrierRHS Λ e M L S φ ψ P ≤
      -3*e^2+(4*Λ-4*M)*e+(41/5)*M*Λ+12*M^2 := by
  let g:=Complex.normSq φ
  let l2:=Complex.normSq L
  let s2:=Complex.normSq S
  have g0:0≤g:=Complex.normSq_nonneg _
  have l0:0≤l2:=Complex.normSq_nonneg _
  have Pineq:-9*Complex.normSq P+24*((starRingEnd ℂ φ)^2*P).re≤16*g^2:=by
    rw [weyl_square]
    nlinarith only [Complex.normSq_nonneg (P-(4/3:ℂ)*φ^2)]
  have Rineq:4*Complex.normSq (ψ+(L+S)*φ)-8*Complex.normSq ψ-
      16*(ψ*starRingEnd ℂ φ*starRingEnd ℂ L).re≤8*g*(s2+l2):=by
    rw [rotation_square]
    nlinarith only [Complex.normSq_nonneg (ψ-(S-L)*φ)]
  have rem:=chiral_barrier_remainder L S φ hE
  dsimp only at rem
  have main:coupledWeylBarrierRHS Λ e M L S φ ψ P≤
      -3*e^2+4*Λ*e-4*g*e-(8/3)*Λ*g+12*g^2+
        (124/5*g-164/5*M)*l2+(41/5)*M*Λ := by
    unfold coupledWeylBarrierRHS
    dsimp only [g,l2,s2] at Pineq Rineq ⊢
    nlinarith only [Pineq,Rineq,rem]
  have absorb:(124/5*g-164/5*M)*l2≤0:=by
    have H:124/5*g-164/5*M≤0:=by linarith only [hg,M0]
    exact mul_nonpos_of_nonpos_of_nonneg H l0
  have ne:-(8/3)*Λ*g≤0:=by nlinarith only [mul_nonneg Λ0.le g0]
  have cross: -4*g*e≤-4*M*e:=by
    have H:=mul_le_mul_of_nonpos_right (show g≤M from hg) e0
    nlinarith only [H]
  have sq:12*g^2≤12*M^2:=by
    have H:= (sq_le_sq₀ g0 M0).2 hg
    nlinarith only [H]
  linarith only [main,absorb,ne,cross,sq]

/-! The physical twist Bochner identity can be derived from the
mixed first-order twist equation. The following exact algebra
calculation converts the covariant derivative expression into its
Weyl and shear form. The geometric module supplies these actual jets. -/

def physicalTwistAnti (L S φ:ℂ):ℂ :=
  -(1/2:ℂ)*starRingEnd ℂ L*φ+((1/2:ℂ)*L+S)*starRingEnd ℂ φ

def physicalTwistAntiDerivative (Λ:ℝ)(L S φ ψ P:ℂ):ℂ :=
  let B:=physicalTwistAnti L S φ
  let LbarD:ℂ:=(-(Λ/2)-Complex.normSq L:ℝ)
  let LD:=-(1/2:ℂ)*(L^2+S^2+φ^2)
  let SD:=-(3/2:ℂ)*P-L*S+φ^2
  ((-(1/2:ℂ))*LbarD*φ-(1/2:ℂ)*starRingEnd ℂ L*ψ+
    ((1/2:ℂ)*LD+SD)*starRingEnd ℂ φ+
    ((1/2:ℂ)*L+S)*starRingEnd ℂ B)

def physicalTwistBochnerRaw (Λ:ℝ)(L S φ ψ P:ℂ):ℝ :=
  let B:=physicalTwistAnti L S φ
  let DB:=physicalTwistAntiDerivative Λ L S φ ψ P
  let A0:=(Complex.normSq L-Complex.normSq S+Complex.normSq φ)/4
  4*Complex.normSq ψ+4*Complex.normSq B+8*(starRingEnd ℂ φ*DB).re-
    8*A0*Complex.normSq φ+
    12*(starRingEnd ℂ L*(ψ*starRingEnd ℂ φ+φ*starRingEnd ℂ B)).re

/-- Exact algebraic form of the mixed-derivative twist Bochner law.
The canonical expressions involve the physical metric quantities
and the actual Weyl scalar P, not independent derivative proxies. -/
theorem physicalTwistBochner_expansion (Λ e:ℝ)(L S φ ψ P:ℂ)
    (hE:e=Λ/3+Complex.normSq L-Complex.normSq S+Complex.normSq φ) :
    physicalTwistBochnerRaw Λ L S φ ψ P=
      4*Complex.normSq ψ+8*(ψ*starRingEnd ℂ φ*starRingEnd ℂ L).re+
      Complex.normSq φ*(12*Complex.normSq S+12*(S*starRingEnd ℂ L).re+
        2*Complex.normSq L+8*Λ/3-2*e)+6*(Complex.normSq φ)^2-
      ((starRingEnd ℂ φ)^2*(4*L*S+2*S^2)).re-
      12*((starRingEnd ℂ φ)^2*P).re := by
  rw [hE]
  unfold physicalTwistBochnerRaw physicalTwistAntiDerivative physicalTwistAnti
  simp only [pow_two,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  norm_num [Complex.div_re,Complex.div_im]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
