module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-!
# Adaptive interpolation of a difference of convex pressures

Only the change in a supporting slope at the endpoints of each cell
enters. No pointwise bound on a second derivative is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant

def Supports (F d : ℝ → ℝ) : Prop :=
  ∀ a b, F a + d a * (b-a) ≤ F b

variable {F G d m : ℝ → ℝ} {a b x δ K : ℝ}

theorem Supports.mono (h : Supports F d) : Monotone d := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  linarith only [h u v, h v u]

theorem Supports.upper (h : Supports F d) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    (b-a)*F x ≤ (b-x)*F a + (x-a)*F b := by
  linarith only [mul_le_mul_of_nonneg_left (h x a) (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_left (h x b) (sub_nonneg.mpr h₁)]

theorem Supports.lower (h : Supports G m) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    (b-x)*G a + (x-a)*G b ≤ (b-a)*G x + ((b-x)*(x-a))*(m b-m a) := by
  linarith only [mul_le_mul_of_nonneg_left (h a x) (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_left (h b x) (sub_nonneg.mpr h₁)]

theorem step (hf : Supports F d) (hg : Supports G m) (h₁ : a ≤ x) (h₂ : x ≤ b)
    (hab : a < b) (hb : (b-a)*(m b-m a) ≤ 4*δ)
    (ha : 2*F a-G a ≤ K-δ) (hc : 2*F b-G b ≤ K-δ) :
    2*F x-G x ≤ K := by
  have hr : (b-x)*(x-a)*(m b-m a) ≤ (b-a)*δ := by
    have h : 4*((b-x)*(x-a)) ≤ (b-a)^2 := by
      linarith only [sq_nonneg (b+a-2*x)]
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hg.mono hab.le)),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hab.le)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [hf.upper h₁ h₂, hg.lower h₁ h₂, hr,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h₁)]

/-- An n-cell certificate uses n+1 test points. -/
structure Grid (m : ℝ → ℝ) (a b δ : ℝ) (n : ℕ) where
  node : ℕ → ℝ
  pos : 0 < n
  left : node 0 = a
  right : node n = b
  strict : ∀ i, i < n → node i < node (i+1)
  budget : ∀ i, i < n → (node (i+1)-node i)*(m (node (i+1))-m (node i)) ≤ 4*δ

namespace Grid

variable {n : ℕ} (g : Grid m a b δ n)

theorem cell (h₁ : a ≤ x) (h₂ : x ≤ b) :
    ∃ i, i < n ∧ g.node i ≤ x ∧ x ≤ g.node (i+1) := by
  have aux (k : ℕ) (hk : k ≤ n) (ha : x ≤ g.node k) (hp : 0 < k) :
      ∃ i, i < k ∧ g.node i ≤ x ∧ x ≤ g.node (i+1) := by
    induction k with
    | zero => exact (Nat.lt_irrefl 0 hp).elim
    | succ k ih =>
      rcases le_or_gt (g.node k) x with h | h
      · exact ⟨k, Nat.lt_succ_self _, h, ha⟩
      have ht : 0 < k := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn, g.left] at h
        exact h.not_ge h₁
      obtain ⟨i,hi,hl,hr⟩ := ih (Nat.le_of_succ_le hk) h.le ht
      exact ⟨i,Nat.lt_succ_of_lt hi,hl,hr⟩
  exact aux n le_rfl (by rwa [g.right]) g.pos

theorem cover (hf : Supports F d) (hg : Supports G m)
    (he : ∀ i, i ≤ n → 2*F (g.node i)-G (g.node i) ≤ K-δ)
    (h₁ : a ≤ x) (h₂ : x ≤ b) :
    2*F x-G x ≤ K := by
  obtain ⟨i,hi,hl,hr⟩ := g.cell h₁ h₂
  exact step hf hg hl hr (g.strict i hi) (g.budget i hi) (he i hi.le) (he (i+1) hi)

end Grid

end TruthMines.Core.MeasureTheory.GaugeTheory.AdaptiveSecant
