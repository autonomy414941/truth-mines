module

public import TruthMines.Results.GeometricFractions.Control

/-!
# A sequence of units contracting at one place

Comparison with the other embedding loses exactly one power of
the reciprocal scale per degree of polynomial evaluation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open Asymptotics

variable {a : ℤ} {K : Type} [Field K] {r : Root a K} {z : ℕ → K} {U : ℕ → ℝ}

structure UnitScale (r : Root a K) (z : ℕ → K) (U : ℕ → ℝ) : Prop where
  ge : ∀ n, 1 ≤ U n
  exact_size : ∀ n, |r.σ (z n)| * U n = 1
  bound : Control r U z

namespace UnitScale

variable (h : UnitScale r z U)

theorem powers (r : Root a K) (g : ℕ → ℕ) :
    UnitScale r (fun n => r.ratio ^ g n) (fun n => (size r ^ 2) ^ g n) := by
  refine ⟨fun n => one_le_pow₀ (one_le_pow₀ (size_gt r).le),?_,
    Control.of_box fun n => (ratio_box r).pow (g n)⟩
  intro n
  rw [map_pow,abs_pow,← mul_pow,Root.ratio,map_neg,abs_neg,map_pow,abs_pow,
    abs_of_pos r.pos,size,← mul_pow,← map_mul]
  change ((r.σ (r.θ * (a + r.θ))) ^ 2) ^ _ = _
  rw [r.eqn,map_one,one_pow,one_pow]

include h

theorem poly (hr : Generated r) {D : ℕ} {P : K[X]} (hp : P.natDegree ≤ D) :
    Control r (fun n => U n ^ D) (fun n => P.eval (z n)) := by
  simp only [Polynomial.eval_eq_sum_range]
  apply Control.sum
  intro k hk
  apply ((Control.const hr (P.coeff k)).mul (h.bound.pow k)).mono
  refine Eventually.of_forall fun n => ?_
  rw [one_mul]
  exact pow_le_pow_right₀ (h.ge n) (Nat.le_of_lt_succ (mem_range.mp hk) |>.trans hp)

theorem avoids (hs : Tendsto (fun n => r.σ (z n)) atTop (𝓝 0)) (P : K[X]) (hp : P ≠ 0) :
    ∀ᶠ n in atTop, P.eval (z n) ≠ 0 := by
  have ha (x : K) : ∀ᶠ n in atTop, z n ≠ x := by
    by_cases hx : x = 0
    · subst x
      exact Eventually.of_forall fun n hn => by simpa [hn] using h.exact_size n
    filter_upwards [hs.eventually_ne ((map_ne_zero r.σ).mpr hx).symm] with n hn
    exact fun he => hn (congrArg r.σ he)
  have he : ∀ᶠ n in atTop, ∀ x ∈ P.roots.toFinset, z n ≠ x :=
    (eventually_all_finset _).mpr fun x _ => ha x
  filter_upwards [he] with n hn
  exact fun hf => hn (z n) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hf)) rfl

theorem compare (hs : Tendsto (fun n => r.σ (z n)) atTop (𝓝 0)) (B D : ℕ) :
    Tendsto (fun n => |U n ^ B * scale r.σ z (D+2*B+1) n| * U n ^ (B+D)) atTop (𝓝 0) := by
  have ht := hs.abs
  rw [abs_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have hn := zero_le_one.trans (h.ge n)
  dsimp only
  rw [abs_mul,abs_pow,abs_of_nonneg hn,scale,abs_pow,pow_succ]
  calc
    _ = (|r.σ (z n)| * U n) ^ (D+2*B) * |r.σ (z n)| := by rw [h.exact_size,one_pow,one_mul]
    _ = _ := by
      rw [mul_pow,show D+2*B = B+(B+D) by omega,pow_add (U n)]
      ring

end UnitScale

end TruthMines.GeometricFractions
