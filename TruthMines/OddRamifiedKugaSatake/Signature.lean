module

public import TruthMines.OddRamifiedKugaSatake.RealCoordinates
public import TruthMines.OddRamifiedKugaSatake.Index

/-!
# Hodge index on the original transfer

At the conjugate real place all three directions are negative.
At the distinguished place only the first two are positive. This
yields the Hodge index theorem for every admissible frame on the
specific rational quadratic spaces with the prescribed ramification.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM

/-- The sum of the two real ternary forms in the two embeddings. -/
def arch (u : ℚ) : QuadraticForm ℝ (Space Six) :=
  s • QuadraticMap.linMulLin (pos 0) (pos 0) +
  (s - 1) • QuadraticMap.linMulLin (pos 1) (pos 1) -
  sigma (coefficient u) • QuadraticMap.linMulLin (pos 2) (pos 2) -
  s • QuadraticMap.linMulLin (neg 0) (neg 0) -
  (s + 1) • QuadraticMap.linMulLin (neg 1) (neg 1) -
  tau (coefficient u) • QuadraticMap.linMulLin (neg 2) (neg 2)

theorem arch_apply (u : ℚ) (x : Space Six) :
    arch u x = s * (pos 0 x) ^ 2 + (s - 1) * (pos 1 x) ^ 2 -
      sigma (coefficient u) * (pos 2 x) ^ 2 - s * (neg 0 x) ^ 2 -
      (s + 1) * (neg 1 x) ^ 2 - tau (coefficient u) * (neg 2 x) ^ 2 := by
  simp only [arch, sub_apply, add_apply,
    smul_apply, QuadraticMap.linMulLin_apply, smul_eq_mul, sq]

theorem form_at_infinity (u : ℚ) : R u = arch u := by
  apply baseChange_ext
  intro x
  change realForm (original (ternary u)) (inc x) = arch u (inc x)
  rw [realForm_inc, original_value, trace_split, arch_apply, ternary_apply]
  simp only [pos_inc, neg_inc, map_pow, map_mul, map_add, map_sub, map_one,
    sigma_root, tau_root]
  ring

/-- A certificate that the period complement is negative definite. -/
theorem period_index {u : ℚ} (hp : ∃ a b : E ℚ, a ^ 2 + b ^ 2 = coefficient u)
    (D : Frame (R u)) : D.NegativeComplement := by
  have hp' := sigma_positive hp
  have hn' := tau_positive hp
  have hs := s_pos
  apply D.negative_of_project ((pos 0).prod (pos 1))
  intro z hz h
  have h₀ : pos 0 z = 0 := congrArg Prod.fst hz
  have h₁ : pos 1 z = 0 := congrArg Prod.snd hz
  rw [form_at_infinity, arch_apply, h₀, h₁] at h
  have h₂ : 0 ≤ sigma (coefficient u) * (pos 2 z) ^ 2 := by positivity
  have ha : 0 ≤ s * (neg 0 z) ^ 2 := by positivity
  have hb : 0 ≤ (s + 1) * (neg 1 z) ^ 2 := by positivity
  have hc : 0 ≤ tau (coefficient u) * (neg 2 z) ^ 2 := by positivity
  have lt (x a : ℝ) (hx : x ≠ 0) (ha' : 0 < a) : 0 < a * x ^ 2 :=
    mul_pos ha' (sq_pos_of_ne_zero hx)
  apply coordinates_zero
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · by_contra h'
      linarith only [h, ha, hb, hc, lt (pos 2 z) _ h' hp']
  · intro i
    fin_cases i
    · by_contra h'
      linarith only [h, h₂, hb, hc, lt (neg 0 z) _ h' hs]
    · by_contra h'
      linarith only [h, h₂, ha, hc, lt (neg 1 z) _ h' (show 0 < s + 1 by positivity)]
    · by_contra h'
      linarith only [h, h₂, ha, hb, lt (neg 2 z) _ h' hn']

end KS

end TruthMines.OddRamifiedKugaSatake
