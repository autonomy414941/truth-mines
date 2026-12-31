module

public import TruthMines.Core.Combinatorics.GraphSpectrum.FiniteOrder
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Algebra.SemiringSpectrum
namespace TruthMines.Core.Combinatorics.GraphSpectrum

/-!
## Removing auxiliary graphs

An additive auxiliary graph can be absorbed at any fixed positive
rational overhead. A multiplicative auxiliary graph need be carried
only once through arbitrarily many powers.
-/

namespace FiniteGraphs

variable {x y u z : Q}

private theorem repeat_sum (h : order (x+u) (y+u)) (n : ℕ) :
    order (n*x+u) (n*y+u) := by
  induction n with
  | zero => simpa using compat.refl u
  | succ n ih =>
    push_cast
    apply compat.trans (b := n*y+u+x)
    · convert compat.add ih x using 1
      ring
    · convert compat.add h (n*y) using 1 <;> ring

private theorem scale_aux (h : order (z*x+u) (z*y+u)) (hz : z ≠ 0) (hy : order 1 y)
    (n : ℕ) : ∃ w : Q, order 1 w ∧ order (w*(n*x)) (w*((n+1 : ℕ)*y)) := by
  obtain ⟨m, hm⟩ := bounded u
  have pm : order (m : Q) ((m+1 : ℕ) : Q) := by
    simpa using compat.plus (compat.refl (m : Q)) (bottom 1)
  have pm' : order 1 ((m+1 : ℕ) : Q) := by
    simpa using compat.plus (bottom (m : Q)) (compat.refl 1)
  let w : Q := ((m+1 : ℕ) : Q)*z
  have hw : order 1 w := by simpa [w] using compat.times pm' (one_le hz)
  have hu : order u (w*y) := by
    refine compat.trans (compat.trans hm pm) ?_
    have p := compat.times (compat.refl ((m+1 : ℕ) : Q)) (compat.times (one_le hz) hy)
    simpa [w, mul_assoc] using p
  refine ⟨w, hw, ?_⟩
  let k := (m+1)*n
  have p := compat.trans (show order ((k : Q)*(z*x)) ((k : Q)*(z*x)+u) from by
    simpa using compat.plus (compat.refl ((k : Q)*(z*x))) (bottom u)) (repeat_sum h k)
  have q := compat.trans p (compat.plus (compat.refl _) hu)
  dsimp [w, k] at *
  convert q using 1 <;> push_cast <;> ring

private theorem repeat_factor (h : order (z*x) (z*y)) (n : ℕ) :
    order (z*x^n) (z*y^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact compat.refl _
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    refine compat.trans (compat.mul ih x) ?_
    convert compat.mul h (y^n) using 1 <;> ring

theorem amplify (hy : order 1 y) (h : ¬Separation.Avoids x y order) (n : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, order ((n*x)^k) (B*(((n+1 : ℕ) : Q)*y)^k) := by
  unfold Separation.Avoids at h
  push Not at h
  obtain ⟨c, hc, u, p⟩ := h
  obtain ⟨w, hw, q⟩ := scale_aux p hc hy n
  obtain ⟨B, hb⟩ := bounded w
  refine ⟨B, fun k => ?_⟩
  have v := compat.trans (compat.trans (compat.mul hw _) (repeat_factor q k)) (compat.mul hb _)
  simpa only [one_mul] using v

/-- An asymptotic failure of graph conversions, with positive rate
slack, produces a spectral inequality in the opposite direction. -/
theorem witness {G H : Graph} (g : G.Small) (h : H.Small) (hn : Nonempty H.V)
    (s n : ℕ)
    (barrier : ∀ B : ℕ, ¬∀ k : ℕ,
      ((Graph.clique ((n*s)^k)).prod (G.power k)).Maps
        ((Graph.clique (B*(n+1)^k)).prod (H.power k))) :
    ∃ f : Graph → ℝ, Spectral Graph.Small f ∧ f H ≤ s * f G := by
  have avoid : Separation.Avoids (s * cl G g) (cl H h) order := by
    by_contra e
    have hy : order 1 (cl H h) := by
      obtain ⟨v⟩ := hn
      change (Graph.clique 1).Maps H
      exact ⟨fun _ => v, fun a b ha => (ha.ne (Subsingleton.elim (α := Fin 1) a b)).elim⟩
    obtain ⟨B, r⟩ := amplify hy e n
    apply barrier B
    intro k
    rw [← order_cl ((Graph.small_clique _).prod (g.power k))
      ((Graph.small_clique _).prod (h.power k)), ← cl_mul (Graph.small_clique _) (g.power k),
      ← cl_mul (Graph.small_clique _) (h.power k), cl_power, cl_power,
      cl_nat, cl_nat]
    push_cast
    simpa only [← mul_assoc, mul_pow, Nat.cast_add, Nat.cast_one] using r k
  obtain ⟨f, φ, hf, he, le⟩ := point avoid
  refine ⟨f, hf, ?_⟩
  have eq := he ((Graph.clique s).prod G) ((Graph.small_clique s).prod g)
  rw [hf.mul (Graph.small_clique s) g, hf.norm] at eq
  rw [eq, he H h]
  exact le

end FiniteGraphs
end TruthMines.Core.Combinatorics.GraphSpectrum
