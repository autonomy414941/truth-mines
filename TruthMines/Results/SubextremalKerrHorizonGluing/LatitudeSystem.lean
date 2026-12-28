module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeMix
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeRigidity

/-!
# One common fourth-order equation for the two moments
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


/-- Angular connection after the two helicities have been separated. -/
def connection (b m δ : ℝ) : A :=
  drift - C m * invR + C (rate b m δ) - twist b + twist (-b)

def potential (b m δ : ℝ) : A :=
  C (6 * frequency b m δ) * (T b * invT (-b))^2 * invR^2

def Equation (b m δ : ℝ) (f g : A) : Prop :=
  powerFour (connection b m δ) f = -potential b m δ * g

structure PairEquation (b m δ : ℝ) (f g : A) : Prop where
  plus : Equation b m δ f g
  minus : Equation (-b) (-m) δ g f

theorem PairEquation.swap {b m δ : ℝ} {f g : A} (eq : PairEquation b m δ f g) :
    PairEquation (-b) (-m) δ g f :=
  ⟨eq.minus, by simpa only [neg_neg] using eq.plus⟩

/-- Separated first-moment system. The two trace equations agree on Kerr. -/
def FirstMoment (b m : ℝ) (a g w : A) : Prop :=
  Sources (x b m) (y b m) (x (-b) (-m)) (curvature b) a g w ∧
    Sources (x (-b) (-m)) (y (-b) (-m)) (x b m) (curvature (-b)) g a w

lemma connection_half (b m : ℝ) :
    x (-b) (-m) + twist b = connection (-b) (-m) (halfGap b) := by
  simp only [x, y, halfGap_neg, connection, neg_neg]
  ring

lemma potential_half (b m : ℝ) :
    residue b m * curvature b = -potential (-b) (-m) (halfGap b) := by
  have h₁ : C (-6 * frequency b m (halfGap b) / h b) * C (h b) =
      -C (6 * frequency b m (halfGap b)) := by
    rw [← map_mul, div_mul_cancel₀ _ (h_ne b), neg_mul, map_neg]
  simp only [residue, curvature, potential, freq_neg, neg_neg]
  linear_combination (T (-b))^2 * invR^2 * (invT b)^2 * h₁

theorem first_to_fourth {b m : ℝ} {a g w : A}
    (s : Sources (x b m) (y b m) (x (-b) (-m)) (curvature b) a g w) :
    Equation (-b) (-m) (halfGap b) g a := by
  have h₁ := s.fourth (kerr_relations b m)
  rw [connection_half, potential_half] at h₁
  exact h₁

theorem FirstMoment.reduce {b m : ℝ} {a g w : A} (s : FirstMoment b m a g w) :
    PairEquation b m (halfGap b) a g := by
  have h₁ := s.2
  have h₂ := first_to_fourth (b := -b) (m := -m) (a := g) (g := a) (w := w)
    (by simpa only [neg_neg] using h₁)
  exact ⟨by simpa only [neg_neg, halfGap_neg] using h₂, first_to_fourth s.1⟩

theorem FirstMoment.lapse {b m : ℝ} {a g w : A} (s : FirstMoment b m a g w)
    (hb : |b| < 1) (ha : a = 0) (hg : g = 0) : w = 0 :=
  s.1.lapse (kerr_relations b m) (curvature_nonzero b) (residue_nonzero hb m) ha hg

end TruthMines.SubextremalKerrHorizonGluing.Latitude
