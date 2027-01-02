module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterAxisNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.CarterThirdRadialRoot
import Mathlib.Tactic

/-! # Normalize the genuine Carter quartics to the frozen cosmological constants -/

@[expose] public noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem carter_normalizing_scale {Λ C ε B a:ℝ}(hC:0<C)(hB:0<B)
    (b:B=a^2*(ε+(Λ*C/3)*a^2)):
    ∃α:ℝ,0<α ∧ α^2*(ε+(Λ*C/3)*a^2)=C:=by
  have h:0<ε+(Λ*C/3)*a^2:=pos_of_mul_pos_right (b ▸ hB) (sq_nonneg a)
  let α:=Real.sqrt (C/(ε+(Λ*C/3)*a^2))
  have ha:0<α:=Real.sqrt_pos_of_pos (div_pos hC h)
  have e:α^2=C/(ε+(Λ*C/3)*a^2):=Real.sq_sqrt (div_pos hC h).le
  exact ⟨α,ha,((div_eq_iff h.ne').mp e.symm).symm⟩

theorem carter_scaled_quartics {Λ C ε B a α:ℝ}(hC:C≠0)
    (hb:B=a^2*(ε+(Λ*C/3)*a^2))(hα:α^2*(ε+(Λ*C/3)*a^2)=C):
    (∀r:ℝ,α^4/C*(-(Λ*C/3)*r^4+ε*r^2-2*C*r+B)=
      kdsDeltaRScalar Λ (α^3) (α*a) (α*r)) ∧
    (∀p:ℝ,α^4/C*(-(Λ*C/3)*p^4-ε*p^2+B)=
      ((α*a)^2-(α*p)^2)*(1+(Λ/3)*(α*p)^2)):=by
  constructor
  · intro r
    unfold kdsDeltaRScalar
    field_simp [hC]
    linear_combination 3*(α^4*hb+α^2*(a^2+r^2)*hα)
  · intro p
    field_simp [hC]
    linear_combination 3*(α^4*hb+α^2*(a^2-p^2)*hα)

theorem carter_axis_scale {Λ C ε a α L:ℝ}(hC:C≠0)
    (hα:α^2*(ε+(Λ*C/3)*a^2)=C)
    (hL:L*(-a*(ε+2*(Λ*C/3)*a^2))=C):
    L*a*kdsXiScalar Λ (α*a)= -α^2:=by
  have e:C*kdsXiScalar Λ (α*a)=α^2*(ε+2*(Λ*C/3)*a^2):=by
    unfold kdsXiScalar
    linear_combination -hα
  apply mul_left_cancel₀ hC
  linear_combination L*a*e-α^2*hL

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
