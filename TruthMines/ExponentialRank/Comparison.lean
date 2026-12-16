import TruthMines.ExponentialRank.Growth
import TruthMines.ExponentialRank.Diagonal

/-! A two-sided statement for the order-dependent comparison constant.
Using a ceiling on analytic rank still requires exponential growth. -/

namespace TruthMines.ExponentialRank
noncomputable section

/-- A uniform factor for tensors of order s+1, with analytic rank rounded up. -/
def Controls (s : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ {F O : Type} [Field F] [Fintype F] [Fintype O]
    {I : Fin s → Type} [∀ i, Fintype (I i)] (T : O → (∀ i, I i) → F) (r : ℕ),
      GeomAtLeast T r → (r : ℝ) ≤ c * ⌈analyticRank T⌉₊

theorem order_bounds (k : ℕ) :
    Controls (k+1) (57330 * overhead (k+1) * (307/100)^(k+1)) ∧
    ∀ c, Controls (k+1) c → (2:ℝ)^k ≤ c := by
  constructor
  · refine ⟨by positivity, ?_⟩
    intro F O _ _ _ I _ T r h
    have hh := geometric_le_analytic h
    rw [Fintype.card_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  · intro c hc
    obtain ⟨T,hr,ha⟩ := exponential_example k
    have hh := hc.2 (I := fun _ => Fin (2^k)) T _ hr
    have hb : ⌈analyticRank (I := fun _ : Fin (k+1) => Fin (2^k)) T⌉₊ ≤ 1 :=
      Nat.ceil_le.mpr (by simpa)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_of_le_one_right hc.1 (by exact_mod_cast hb))

end
end TruthMines.ExponentialRank
