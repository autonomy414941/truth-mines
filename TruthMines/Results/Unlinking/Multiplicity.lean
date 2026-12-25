module

public import TruthMines.Results.Unlinking.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Root multiplicities in the two affine charts

Multiplicity d would force a pure power. The maximizing direction then
forces separation, so all roots in both charts have multiplicity < d. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp Polynomial
namespace TruthMines.Results.Unlinking


variable {F : PairFn} {d : ℕ}

theorem ae_distinct (ν : Measure ℝ) [NullSingletonClass ν] (a : ℝ) : ∀ᵐ t ∂ν, t ≠ a := by
  rw [ae_iff]
  simp

/-- A chart of a binary form which is not a pure power. -/
structure Chart (F : PairFn) (d : ℕ) : Prop where
  pos : 0 < d
  cont : Continuous (Function.uncurry F)
  scale : ∀ r x s, F (r*x) (r*s) = r^d * F x s
  line : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t, F t 1 = p.eval t
  noPower : ∀ c a b : ℝ, (∀ x s, F x s = c * (a*x + b*s)^d) → False

private theorem pure (h : Binary F d) (c a b : ℝ)
    (hp : ∀ x s, F x s = c * (a*x + b*s)^d) : Separate F := by
  have hn := h.nz
  rw [hp, mul_one, mul_zero, add_zero] at hn
  have hc : c ≠ 0 := left_ne_zero_of_mul hn
  have ha : a ≠ 0 := by
    rintro rfl
    simp [zero_pow h.pos.ne'] at hn
  have hh := h.bound a b
  rw [hp, hp, mul_one, mul_zero, add_zero, ← sq, ← sq b, mul_pow, mul_pow,
    pow_right_comm a, mul_assoc] at hh
  have ht : 0 < (a^2 + b^2)^d := by positivity
  have hle : (a^2 + b^2)^d ≤ (a^2)^d := by
    apply le_of_mul_le_mul_right _ ht
    rw [← sq]
    exact le_of_mul_le_mul_left hh (sq_pos_of_ne_zero hc)
  have he := le_of_pow_le_pow_left₀ h.pos.ne' (sq_nonneg _) hle
  have hb : b = 0 := by nlinarith
  intro x s
  simp [hp, hb]

theorem Binary.charts (h : Binary F d) (hs : ¬ Separate F) :
    Chart F d ∧ Chart (Function.swap F) d := by
  refine ⟨⟨h.pos, h.cont, h.scale, h.first, fun c a b hp => hs (pure h c a b hp)⟩,
    ⟨h.pos, h.cont.comp continuous_swap, fun r x s => h.scale r s x, h.second, ?_⟩⟩
  intro c a b hp
  exact hs (pure h c b a fun x s => by rw [add_comm]; exact hp s x)

theorem Chart.forbidden (h : Chart F d) (c a : ℝ)
    (hp : ∀ t : ℝ, F t 1 = (t-a)^d * c) : False := by
  apply h.noPower c 1 (-a)
  intro x
  apply congrFun
  refine Measure.eq_of_ae_eq (μ := volume) ?_
    (h.cont.comp (by fun_prop : Continuous (fun s : ℝ => (x,s)))) (by fun_prop)
  filter_upwards [ae_distinct volume 0] with s hs
  have hh := h.scale s (x/s) 1
  rw [mul_div_cancel₀ _ hs, mul_one, hp, ← mul_assoc, ← mul_pow, mul_sub,
    mul_div_cancel₀ _ hs] at hh
  rw [hh]
  ring

theorem Chart.multiplicities (h : Chart F d) :
    ∃ p : Polynomial ℝ, p ≠ 0 ∧ (∀ t, F t 1 = p.eval t) ∧ ∀ z, rootMultiplicity z p < d := by
  obtain ⟨p, hd, he⟩ := h.line
  have hn : p ≠ 0 := by
    rintro rfl
    exact h.forbidden 0 0 (by simp [he])
  refine ⟨p, hn, he, fun z => ?_⟩
  obtain ⟨q, hq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn z
  have hqn : q ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  have hb : rootMultiplicity z p + q.natDegree ≤ d := by
    calc
      _ = ((X - C z) ^ rootMultiplicity z p * q).natDegree := by
        rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hqn, natDegree_pow]
        simp
      _ ≤ d := by rwa [← hq]
  by_contra! hle
  have hm : rootMultiplicity z p = d := by omega
  have heq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  apply h.forbidden (q.coeff 0) z
  intro t
  rw [he, hq, hm, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    show q.eval t = q.coeff 0 from by rw [heq, eval_C, coeff_C_zero]]

end TruthMines.Results.Unlinking
