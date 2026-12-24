module

public import TruthMines.QuinticMass.Shape
public import TruthMines.QuinticMass.Selection

/-!
# Evaluating the signed top wedge by the six paired shuffles
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge
open scoped ComplexConjugate
open Module
open TorusLefschetzFrame TorusHodgeRiemann

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]


def RealCov (w : Cov V) : Prop := ∀ v, ((w v).re : ℂ) = w v

variable {s : Blocks V} {θ : V → V → ℝ} {L : Submodule ℤ V}
  {B : Basis (Fin 4) ℂ V} {w : Cov V}

theorem RealCov.frame_eval (hw : RealCov w) (r : Fin 4 → Fin 8) :
    w (frame B ∘ r) = (minor B w (r 0) (r 1) (r 2) (r 3) : ℂ) := by
  have e : frame B ∘ r = ![frame B (r 0),frame B (r 1),frame B (r 2),frame B (r 3)] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (hw _).symm

namespace Selection

def term (B : Basis (Fin 4) ℂ V) (w : Cov V) (S : Subset) : ℂ :=
  (-1 : ℂ)^(∑ j : Fin 4, (takeSorted S j).val) *
    (w (frame B ∘ takeSorted S) * w (frame B ∘ takeComplement (show 4+4=8 from rfl) S))

theorem term_of_axes (B : Basis (Fin 4) ℂ V) (hw : RealCov w)
    {S : Subset} {i j k l p q r t : Fin 8} (e : takeSorted S = ![i,j,k,l])
    (e' : takeComplement (show 4+4=8 from rfl) S = ![p,q,r,t]) :
    term B w S = (-1 : ℂ)^(i.val+j.val+k.val+l.val) *
      ((minor B w i j k l : ℂ) * (minor B w p q r t : ℂ)) := by
  rw [term, e, e', Fin.sum_univ_four, hw.frame_eval, hw.frame_eval]
  rfl

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem term_zero (f : s.Adapted θ B) (h : s.Data L θ w) (hw : RealCov w)
    (S : Subset) (hn : S ∉ six) : term B w S = 0 := by
  have h01 : takeSorted S 0 < takeSorted S 1 := mono S (by decide)
  have h12 : takeSorted S 1 < takeSorted S 2 := mono S (by decide)
  have h23 : takeSorted S 2 < takeSorted S 3 := mono S (by decide)
  have e := f.support h h01 h12 h23 (fun he => hn (classify S he.1 he.2))
  rw [term,hw.frame_eval,e,Complex.ofReal_zero,zero_mul,mul_zero]

theorem top_eval (f : s.Adapted θ B) (h : s.Data L θ w) (hw : RealCov w) :
    (-1 : ℂ)^(4*(4-1)/2 : ℕ) * wedgeCovector w w (frame B) =
    ((2 * minor B w 0 1 2 3 * minor B w 4 5 6 7 + 4 * (f.unitAreas.coeff w)^2 : ℝ) : ℂ) := by
  have e : (-1 : ℂ)^(4*(4-1)/2 : ℕ) * wedgeCovector w w (frame B) = ∑ S, term B w S :=
    signed_wedge_formula (show 4+4=8 from rfl) w w (frame B)
  rw [e,sum_six _ (term_zero f h hw)]
  rw [term_of_axes B hw sort0 comp0,
    term_of_axes B hw sort1 comp1,
    term_of_axes B hw sort2 comp2,
    term_of_axes B hw sort3 comp3,
    term_of_axes B hw sort4 comp4,
    term_of_axes B hw sort5 comp5]
  have e0 : minor B w 0 1 4 5 = f.unitAreas.coeff w :=
    f.equal_mixed h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 : minor B w 0 1 6 7 = f.unitAreas.coeff w :=
    f.equal_mixed h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : minor B w 2 3 4 5 = f.unitAreas.coeff w :=
    f.equal_mixed h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 : minor B w 2 3 6 7 = f.unitAreas.coeff w :=
    f.equal_mixed h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [e0,e1,e2,e3]
  norm_num
  ring

end Selection

end

end TruthMines.QuinticMass
