/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Pointwise square algebra for the axis-regular potential

This finite real algebra is applied below to the actual first
derivative fields. The fixed eta depends only on the given bound
on the normalized twist, not on any solution derivatives.
-/

@[expose] public noncomputable section
open scoped BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def axisSquareA (b a D:ℝ):ℝ:=a-b*D/(1+b^2)
def axisSquareC (b Z D:ℝ):ℝ:=Z-D/(1+b^2)
def axisSquareEta (B:ℝ):ℝ:=1/(8*(1+B^2))

theorem axisSquareEta_pos (B:ℝ):0<axisSquareEta B:=by
  unfold axisSquareEta
  positivity

private theorem eta_bounds {B b:ℝ}(hB:0≤B)(hb:|b|≤B):
    axisSquareEta B≤1/8 ∧ axisSquareEta B*b^2≤1/8:=by
  have bb:b^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hd:0<8*(1+B^2):=mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (by norm_num) (by rw [pow_two];exact mul_nonneg hB hB))
  unfold axisSquareEta
  constructor
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hB hB]
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hd).2
    nlinarith

private theorem square_shifts (b a Z D:ℝ):
    let A:=axisSquareA b a D
    let C:=axisSquareC b Z D
    a^2≤2*A^2+2*D^2 ∧ Z^2≤2*C^2+2*D^2 ∧
      A^2≤2*a^2+2*D^2 ∧ C^2≤2*Z^2+2*D^2:=by
  let s:=1+b^2
  have hs:0<s:=by dsimp [s];positivity
  have h1:1≤s^2:=by dsimp [s];nlinarith [sq_nonneg (b^2)]
  have h2:b^2≤s^2:=by dsimp [s];nlinarith [sq_nonneg (b^2)]
  have t1:(D/s)^2≤D^2:=by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]
  have t2:(b*D/s)^2≤D^2:=by
    rw [div_pow,mul_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]
  dsimp [axisSquareA,axisSquareC]
  change a^2≤2*(a-b*D/s)^2+2*D^2 ∧ Z^2≤2*(Z-D/s)^2+2*D^2 ∧
    (a-b*D/s)^2≤2*a^2+2*D^2 ∧ (Z-D/s)^2≤2*Z^2+2*D^2
  constructor
  · nlinarith only [sq_nonneg (a-2*(b*D/s)),t2]
  constructor
  · nlinarith only [sq_nonneg (Z-2*(D/s)),t1]
  constructor
  · nlinarith only [sq_nonneg (a+b*D/s),t2]
  · nlinarith only [sq_nonneg (Z+D/s),t1]

/-- Algebra in the physical two derivative directions, using exactly
the normalized-twist first derivative equation. -/
theorem axisSquare_completion (b q:ℝ)(a p Z D:Fin 2→ℝ)
    (hD:∀i,D i=2*Z i-2*b*p i):
    let s:=1+b^2
    let P:=∑i,(p i)^2
    let T:=∑i,(Z i)^2
    let Lb:=b*(q+4*P+4*T)-(∑i,(a i+p i)*D i)
    (∑i,(a i)^2)-3*T+q/2+2*b/s*Lb+2*(1-b^2)/s^2*(∑i,(D i)^2)=
      (∑i,(axisSquareA b (a i) (D i))^2)+5*(∑i,(axisSquareC b (Z i) (D i))^2)+
        (1/2+2*b^2/s)*q :=by
  have hs:(1+b^2)≠0:=by positivity
  have hz(i:Fin 2):Z i=D i/2+b*p i:=by linarith only [hD i]
  dsimp only
  simp only [Fin.sum_univ_two,axisSquareA,axisSquareC,hz]
  field_simp [hs]
  ring

theorem axisSquare_relative_sq (b q:ℝ)(a p Z D:Fin 2→ℝ)
    (hD:∀i,D i=2*Z i-2*b*p i):
    let P:=∑i,(p i)^2
    let T:=∑i,(Z i)^2
    let Lb:=b*(q+4*P+4*T)-(∑i,(a i+p i)*D i)
    2*b*Lb+2*(∑i,(D i)^2)=
      (∑i,(D i)^2)+8*b^2*(P+T)+2*b^2*q-
        2*(∑i,(axisSquareC b (Z i) (D i)+b*axisSquareA b (a i) (D i))*D i):=by
  have hs:(1+b^2)≠0:=by positivity
  have hz(i:Fin 2):Z i=D i/2+b*p i:=by linarith only [hD i]
  dsimp only
  simp only [Fin.sum_univ_two,axisSquareA,axisSquareC,hz]
  field_simp [hs]
  ring

def axisSquareEnergy (η b a p Z D:ℝ):ℝ:=
  (axisSquareA b a D)^2+5*(axisSquareC b Z D)^2+
    η*(D^2+8*b^2*(p^2+Z^2)-2*(axisSquareC b Z D+b*axisSquareA b a D)*D)

private theorem axisSquareEnergy_bounds {B b:ℝ}(hB:0≤B)(hb:|b|≤B)
    (a p Z D:ℝ)(hD:D=2*Z-2*b*p):
    axisSquareEta B/10*(a^2+Z^2+D^2)≤axisSquareEnergy (axisSquareEta B) b a p Z D ∧
      axisSquareEnergy (axisSquareEta B) b a p Z D≤40*(a^2+Z^2+D^2):=by
  let η:=axisSquareEta B
  let A:=axisSquareA b a D
  let C:=axisSquareC b Z D
  have ηp:0<η:=axisSquareEta_pos B
  obtain ⟨ηle,ηb⟩:=eta_bounds hB hb
  change η≤1/8 at ηle
  change η*b^2≤1/8 at ηb
  obtain ⟨ha,hZ,hA,hC⟩:=square_shifts b a Z D
  change a^2≤2*A^2+2*D^2 at ha
  change Z^2≤2*C^2+2*D^2 at hZ
  change A^2≤2*a^2+2*D^2 at hA
  change C^2≤2*Z^2+2*D^2 at hC
  let H:=axisSquareEnergy η b a p Z D
  have HE:H=A^2+5*C^2+η*(D^2+8*b^2*(p^2+Z^2)-2*(C+b*A)*D):=rfl
  have lower: (1/2:ℝ)*A^2+C^2+η/2*D^2≤H:=by
    have e:H-((1/2:ℝ)*A^2+C^2+η/2*D^2)=
        (1/2-4*η*b^2)*A^2+(4-4*η)*C^2+η*(D/2-2*C)^2+
          η*(D/2-2*b*A)^2+η*(8*b^2*(p^2+Z^2)):=by rw [HE];ring
    apply sub_nonneg.mp
    rw [e]
    positivity [show 0≤1/2-4*η*b^2 by linarith,
      show 0≤4-4*η by linarith]
  have lo':η/10*(a^2+Z^2+D^2)≤(1/2:ℝ)*A^2+C^2+η/2*D^2:=by
    have G:=mul_le_mul_of_nonneg_left (show a^2+Z^2+D^2≤2*A^2+2*C^2+5*D^2 by linarith)
      (show 0≤η/10 by positivity)
    have H1:=mul_le_mul_of_nonneg_right (show η/10*2≤(1/2:ℝ) by linarith) (sq_nonneg A)
    have H2:=mul_le_mul_of_nonneg_right (show η/10*2≤(1:ℝ) by linarith) (sq_nonneg C)
    linarith only [G,H1,H2]
  have cross: -2*(C+b*A)*D≤C^2+b^2*A^2+2*D^2:=by
    nlinarith only [sq_nonneg (C+D),sq_nonneg (b*A+D)]
  have pB:8*b^2*p^2≤16*Z^2+4*D^2:=by
    have E:b*p=Z-D/2:=by linarith only [hD]
    rw [show 8*b^2*p^2=8*(b*p)^2 by ring,E]
    nlinarith only [sq_nonneg (Z+D/2)]
  have major:H≤(1+η*b^2)*A^2+(5+η)*C^2+7*η*D^2+(16*η+8*η*b^2)*Z^2:=by
    have G:=mul_le_mul_of_nonneg_left
      (show D^2+8*b^2*(p^2+Z^2)-2*(C+b*A)*D≤
        b^2*A^2+C^2+7*D^2+(16+8*b^2)*Z^2 by linarith only [cross,pB]) ηp.le
    rw [HE]
    linarith only [G]
  have upper':H≤2*A^2+6*C^2+7*D^2+24*Z^2:=by
    have G1:=mul_le_mul_of_nonneg_right (show 1+η*b^2≤2 by linarith) (sq_nonneg A)
    have G2:=mul_le_mul_of_nonneg_right (show 5+η≤6 by linarith) (sq_nonneg C)
    have G3:=mul_le_mul_of_nonneg_right (show 7*η≤7 by linarith) (sq_nonneg D)
    have G4:=mul_le_mul_of_nonneg_right (show 16*η+8*η*b^2≤24 by linarith) (sq_nonneg Z)
    linarith only [major,G1,G2,G3,G4]
  refine ⟨lo'.trans lower,?_⟩
  change H≤_
  linarith only [upper',hA,hC,sq_nonneg a,sq_nonneg Z,sq_nonneg D]

theorem axisSquare_coercive {B b q:ℝ}(hB:0≤B)(hb:|b|≤B)(hq:0≤q)
    (a p Z D:Fin 2→ℝ)(hD:∀i,D i=2*Z i-2*b*p i):
    let η:=axisSquareEta B
    let H:=(∑i,axisSquareEnergy η b (a i) (p i) (Z i) (D i))+
      (1/2+2*b^2/(1+b^2)+2*η*b^2)*q
    let E:=q+(∑i,(a i)^2)+(∑i,(Z i)^2)+(∑i,(D i)^2)
    η/10*E≤H ∧ H≤40*E:=by
  let η:=axisSquareEta B
  have ηp:0<η:=axisSquareEta_pos B
  obtain ⟨ηle,ηb⟩:=eta_bounds hB hb
  change η≤1/8 at ηle
  change η*b^2≤1/8 at ηb
  have hr:0≤b^2/(1+b^2):=by positivity
  have hs:b^2/(1+b^2)≤1:=(div_le_one (by positivity:0<1+b^2)).2 (by linarith)
  have hqlo:=mul_le_mul_of_nonneg_right
    (show η/10≤1/2+2*b^2/(1+b^2)+2*η*b^2 by
      rw [show 2*b^2/(1+b^2)=2*(b^2/(1+b^2)) by ring,show 2*η*b^2=2*(η*b^2) by ring]
      linarith only [ηle,hr,mul_nonneg ηp.le (sq_nonneg b)]) hq
  have hqhi:=mul_le_mul_of_nonneg_right (show 1/2+2*b^2/(1+b^2)+2*η*b^2≤40 by
    rw [show 2*b^2/(1+b^2)=2*(b^2/(1+b^2)) by ring,show 2*η*b^2=2*(η*b^2) by ring]
    linarith only [ηb,hs]) hq
  have L(i:Fin 2):η/10*((a i)^2+(Z i)^2+(D i)^2)≤axisSquareEnergy η b (a i) (p i) (Z i) (D i):=
    (axisSquareEnergy_bounds hB hb _ _ _ _ (hD i)).1
  have U(i:Fin 2):axisSquareEnergy η b (a i) (p i) (Z i) (D i)≤40*((a i)^2+(Z i)^2+(D i)^2):=
    (axisSquareEnergy_bounds hB hb _ _ _ _ (hD i)).2
  dsimp only
  simp only [Fin.sum_univ_two]
  exact ⟨by linarith only [L 0,L 1,hqlo],by linarith only [U 0,U 1,hqhi]⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
