module

public import TruthMines.Results.StrictCircle.Barrier
public import TruthMines.Results.LexicographicSpectrum.Catalyst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation in the finite graph semiring, followed by compactness
to obtain a single witness. At stage j the numerator is a multiple
of every positive integer up to j. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Results.FractionalSpectrum TruthMines.Results.GraphSpectrum Filter Topology
namespace TruthMines.Results.StrictCircle

open TruthMines.Results.LexicographicSpectrum TruthMines.Results.LexicographicSpectrum.FiniteGraphs

private theorem scale_value {G : Graph} (g : G.Small) (k : ℕ)
    {φ : Q → ℝ} {f : Graph → ℝ} (hf : Spectral Graph.Small f)
    (e : ∀ H (h : H.Small), f H = φ (cl H h)) :
    k * f G = φ (k * cl G g) := by
  have p := e ((Graph.clique k).prod G) ((Graph.small_clique k).prod g)
  rw [hf.mul (Graph.small_clique k) g, hf.norm, ← cl_mul (Graph.small_clique _) g, cl_nat] at p
  exact p

theorem uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : ℕ, 0 < p → 2*p < 5*q →
      ∃ f : Graph → ℝ, Spectral Graph.Small f ∧ f (fraction p q) + ε ≤ f (fraction 5 2) := by
  obtain ⟨d,hd,h⟩ := barrier
  have pd : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨1/d,by positivity,?_⟩
  intro p q hp hpq
  have g := small_fraction 5 2
  have t := small_fraction p q
  have nonempty : (Graph.clique 1).Maps (fraction p q) :=
    ⟨fun _ => (⟨0,hp⟩ : Fin p), fun x y e => (e.ne (Subsingleton.elim (α := Fin 1) x y)).elim⟩
  have avoid : Separation.Avoids (d * cl _ g) (((d+1 : ℕ) : Q) * cl _ t) order := by
    by_contra he
    have hy : order 1 (((d+1 : ℕ) : Q)*cl _ t) := by
      have hy₁ : order 1 (cl _ t) := nonempty
      have hy₂ : order 1 ((d+1 : ℕ) : Q) := by
        simpa using compat.plus (bottom (d : Q)) (compat.refl 1)
      simpa only [one_mul] using compat.times hy₂ hy₁
    obtain ⟨B,hB⟩ := amplify hy he d
    apply h p q hpq B
    intro n
    rw [← order_cl ((Graph.small_clique _).prod (g.power n))
      ((Graph.small_clique _).prod (t.power n)), ← cl_mul (Graph.small_clique _) (g.power n),
      ← cl_mul (Graph.small_clique _) (t.power n), cl_power, cl_power, cl_nat, cl_nat]
    push_cast
    simpa only [← mul_assoc, mul_pow, Nat.cast_add, Nat.cast_one] using hB n
  obtain ⟨f,φ,hf,eq,le⟩ := point avoid
  rw [← scale_value t _ hf eq,← scale_value g _ hf eq, Nat.cast_add, Nat.cast_one] at le
  have lb := hf.mono (Graph.small_clique 1) t nonempty
  rw [hf.norm,Nat.cast_one] at lb
  refine ⟨f,hf,?_⟩
  apply (mul_le_mul_iff_right₀ pd).mp
  rw [mul_add,mul_div_cancel₀ _ pd.ne']
  linarith

end TruthMines.Results.StrictCircle
