module

public import TruthMines.SevenMonodromy.Place
public import TruthMines.SevenMonodromy.Conic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# A common holomorphic period line

The period polynomial is isotropic and positive on the upper half-plane
for each of the three rational forms. The induced period filtrations
coincide and the map is injective even after projectivization.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

open scoped ComplexConjugate

def line (z : ℂ) := conic (α : ℂ) s r z

theorem eigen_line (z : ℂ) :
    scalar ℂ unit *ᵥ line z = (α : ℂ) • line z := eigen alpha_C _

theorem projective_injective {z w c : ℂ} (h : line z = c • line w) :
    c = 1 ∧ z = w := conic_injective alpha_sub_ne s_ne r_ne h

theorem nonzero (z : ℂ) : line z ≠ 0 := by
  intro e
  have he : line z = (0 : ℂ) • line z := by rw [zero_smul, e]
  exact zero_ne_one (projective_injective he).1

theorem conj_line (z : ℂ) :
    (fun i => conj (line z i)) = line (conj z) := by
  funext i
  fin_cases i <;> simp [line, conic, embed, frame, nullVec, map_ofNat]

theorem holomorphic : Differentiable ℂ line := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [line, conic, embed, frame, nullVec, pow_two] <;> fun_prop

theorem pair_first (x : Fin 6 → ℂ) (z : ℂ) :
    pair atSeven x (line z) = (1+(α : ℂ)) * pair untwisted x (line z) :=
  first_pair alpha_C x _

theorem pair_second (x : Fin 6 → ℂ) (z : ℂ) :
    pair otherSeven x (line z) = (α : ℂ) * pair atSeven x (line z) :=
  second_pair alpha_C x _

theorem equal_filtrations (x : Fin 6 → ℂ) (z : ℂ) :
    (pair untwisted x (line z) = 0 ↔ pair atSeven x (line z) = 0) ∧
    (pair atSeven x (line z) = 0 ↔ pair otherSeven x (line z) = 0) := by
  have h : (α : ℂ) ≠ 0 := by exact_mod_cast alpha_pos.ne'
  have h' : 1 + (α : ℂ) ≠ 0 := by exact_mod_cast (add_pos zero_lt_one alpha_pos).ne'
  simp [pair_second, pair_first, h, h']

/-- A period vector of K3 type for a specified integral Gram matrix. -/
def PositiveIsotropic (q : Sq 6) (v : Fin 6 → ℂ) : Prop :=
  pair q v v = 0 ∧
    ∃ b : ℝ, 0 < b ∧ pair q (fun i => conj (v i)) v = (b : ℂ)

theorem positive_line {z : ℂ} (hz : 0 < z.im) :
    PositiveIsotropic untwisted (line z) ∧ PositiveIsotropic atSeven (line z) ∧
      PositiveIsotropic otherSeven (line z) := by
  let b := 16*(1-α^2)^2*(α+1)*(α-1)*z.im^2
  have hα := alpha_gt
  have hp := alpha_pos
  have hb : 0 < b := by
    have hsub : 1-α^2 ≠ 0 := by nlinarith
    have hpos := sub_pos.mpr hα
    unfold b
    positivity
  have e (x y : ℂ) : pair untwisted (line x) (line y) =
      -4*(1-(α : ℂ)^2)^2*(α+1)*(α-1)*(x-y)^2 := conic_pair alpha_C s_C r_C _ _
  have he : pair untwisted (line (conj z)) (line z) = (b : ℂ) := by
    rw [e, show conj z - z = -(z-conj z) by ring, Complex.sub_conj, neg_sq,
      mul_pow, Complex.I_sq]
    unfold b
    push_cast
    ring
  have hi : pair untwisted (line z) (line z) = 0 := by simp [e]
  refine ⟨⟨hi, b, hb, by rw [conj_line, he]⟩,
    ⟨by rw [pair_first, hi, mul_zero], (1+α)*b, by positivity, ?_⟩,
    ⟨by rw [pair_second, pair_first, hi, mul_zero, mul_zero], α*((1+α)*b),
      by positivity, ?_⟩⟩
  · rw [conj_line, pair_first, he]
    push_cast
    rfl
  · rw [conj_line, pair_second, pair_first, he]
    push_cast
    rfl

end Period

end

end TruthMines.SevenMonodromy
