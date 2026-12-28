module

public import TruthMines.Results.PolynomialPegs.Stretch

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

variable {p q ρ γ N : ℝ} {f : ℝ → ℝ}

/-- The two comparison signs persist even after independent errors in the times.
Between the tests at least one of the two neighboring time intervals is flat. -/
structure Pattern (f : ℝ → ℝ) (p q ρ T k μ : ℝ) where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ
  outer : 2*k < a
  inner : 2*k < b
  first : f (x-k) < μ * (p * f (x-a+k) + q * f (x+b+k))
  last : p * f (y-a-k) + q * f (y+b-k) < μ * f (y+k)
  safe : ∀ t ∈ uIcc x y, T ≤ t-a-k ∧
    (ρ^2 * f (t-a-k) ≤ μ * f (t+k) ∨ ρ^2 * f (t-k) ≤ μ * f (t+b+k))

theorem Pattern.relax {T k μ η : ℝ} (P : Pattern f p q ρ T k μ)
    (h : Slow f) (hp : 0 < p) (hq : 0 < q) (he : μ ≤ η) : Nonempty (Pattern f p q ρ T k η) := by
  refine ⟨⟨P.a,P.b,P.x,P.y,P.outer,P.inner,?_,?_,?_⟩⟩
  · exact P.first.trans_le (mul_le_mul_of_nonneg_right he
      (add_pos (mul_pos hp (h.pos _)) (mul_pos hq (h.pos _))).le)
  · exact P.last.trans_le (mul_le_mul_of_nonneg_right he (h.pos _).le)
  · intro t ht
    obtain ⟨h1,h2⟩ := P.safe t ht
    exact ⟨h1,h2.imp (fun e => e.trans (mul_le_mul_of_nonneg_right he (h.pos _).le))
      (fun e => e.trans (mul_le_mul_of_nonneg_right he (h.pos _).le))⟩

theorem near_one {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ} (hx : x < g 1) :
    ∀ᶠ u in 𝓝[<] (1 : ℝ), x < g u :=
  hg.continuousWithinAt.eventually (lt_mem_nhds hx)

theorem below_one : ∀ᶠ u in 𝓝[<] (1 : ℝ), 0 < u ∧ u < 1 :=
  Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)) self_mem_nhdsWithin

end TruthMines.PolynomialPegs
