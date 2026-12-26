module

public import TruthMines.Results.MahlerPeriods.RegularDerivatives
public import TruthMines.Results.MahlerPeriods.PolynomialGerms
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Mahler systems of meromorphic functions

Only the equation of germs at the origin is part of the definition.
Meromorphic continuation supplies the equation of punctured germs
everywhere in the open unit disk, including poles of the coefficients.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Topology Polynomial

variable {I : Type} [Fintype I] {f : I → ℂ → ℂ} {q : ℕ}

/-- A finite system over the rational function field in one variable.
The transition matrix need not be invertible. -/
structure MahlerSystem (q : ℕ) (f : I → ℂ → ℂ) : Prop where
  base : 1 < q
  taylor : ∀ i, AlgebraicTaylor (f i)
  meromorphic : ∀ i, MeromorphicOn (f i) (Metric.ball (0 : ℂ) 1)
  equation : ∃ P Q : I → I → Polynomial qbar, (∀ i j, Q i j ≠ 0) ∧
    ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f i z =
      ∑ j, aeval z (P i j) / aeval z (Q i j) * f j (z ^ q)

theorem power_meromorphic {g : ℂ → ℂ} (hg : MeromorphicOn g (Metric.ball (0 : ℂ) 1))
    (hq : 0 < q) : MeromorphicOn (fun z => g (z ^ q)) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hn : z ^ q ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (pow_le_of_le_one (norm_nonneg _) hz.le hq.ne').trans_lt hz
  exact (hg _ hn).comp_analyticAt (g := fun w => w ^ q) (analyticAt_id.pow _)

namespace MahlerSystem

theorem continuation (h : MahlerSystem q f)
    {P Q : I → I → Polynomial qbar} (i : I)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f i z =
      ∑ j, aeval z (P i j) / aeval z (Q i j) * f j (z ^ q))
    {a : ℂ} (ha : ‖a‖ < 1) :
    ∀ᶠ z in 𝓝[≠] a, f i z =
      ∑ j, aeval z (P i j) / aeval z (Q i j) * f j (z ^ q) := by
  let G (j : I) (z : ℂ) := aeval z (P i j) / aeval z (Q i j) * f j (z ^ q)
  have hm : MeromorphicOn (fun z => ∑ j, G j z) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    refine MeromorphicAt.fun_sum fun j _ => ?_
    have hp (p : Polynomial qbar) : MeromorphicAt (fun z => aeval z p) z :=
      (p.differentiable_aeval.analyticAt _).meromorphicAt
    exact ((hp (P i j)).div (hp (Q i j))).mul
      (power_meromorphic (h.meromorphic j) (Nat.zero_lt_of_lt h.base) z hz)
  have h0 : meromorphicOrderAt (f i - (fun z => ∑ j, G j z)) 0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (he.mono fun _ hz => sub_eq_zero.mpr hz)
  have ht := ((h.meromorphic i).sub hm).meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos)
    (show a ∈ Metric.ball (0 : ℂ) 1 by simpa using ha) h0
  exact (meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ hz => sub_eq_zero.mp hz

end MahlerSystem

end TruthMines.MahlerPeriods
