module

public import TruthMines.Results.EFunctions.JetGrowth
public import TruthMines.Results.EFunctions.Value

/-! # Small rational observations represented by E-function values -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix PowerSeries Finset

variable {I L : Type} [Fintype I] [Fintype L] {f : L → Test I} {w : L → ℕ}
    {p : I → Poly} {B G : ℝ}

/-- The rational linear form at one agrees, on every polynomial vector,
with a given complex combination of the analytic tests. -/
def Represents (f : L → Test I) (z : L → ℂ) (y : I → ℚ) : Prop :=
  ∀ p : I → Poly, (↑(atOne p ⬝ᵥ y) : ℂ) = ∑ l, z l * value (f l p)

def Growth (f : L → Test I) (G : ℝ) : Prop :=
  ∀ {p : I → Poly} {B : ℝ}, 0 ≤ B → Small p B →
    ∀ l n, ‖jet n (f l p)‖ ≤ G * B * G^n

theorem growth (hf : ∀ l p, Arithmetic (f l p)) : ∃ G : ℝ, 1 ≤ G ∧ Growth f G := by
  classical
  let c (a : L × I) := f a.1 (unitFrame a.2)
  obtain ⟨H,hH⟩ := family_height (f := c) fun _ => hf _ _
  let G := ((Fintype.card I : ℝ)+2)*H
  have hp := hH.one
  have h₁ : 2*H ≤ G := mul_le_mul_of_nonneg_right (by simp) (by positivity)
  have h₂ : (Fintype.card I : ℝ)*H ≤ G := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨G,by linarith,fun {p B} hB hb l n => ?_⟩
  have he (i : I) : ‖jet n (f l (p i • unitFrame i))‖ ≤ 2^n * B * H^(n+1) := by
    rw [map_smul]
    exact norm_jet_mul (fun _ _ => hb i _) (fun j hj => (hH.norm (l,i) j).trans
      (pow_le_pow_right₀ hp (by omega)))
  rw [← combine_unit p, combine_apply, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => he i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc
    _ = ((Fintype.card I : ℝ)*H)*B*(2*H)^n := by rw [pow_succ, mul_pow]; ring
    _ ≤ _ := by gcongr

lemma Represents.small {z : L → ℂ} {y : I → ℚ} {t H s : ℕ} {M Q : ℝ}
    (hy : Represents f z y) (hf : ∀ l p, Arithmetic (f l p)) (hg : Growth f G)
    (ht : 0 < t) (hG : 1 ≤ G) (hB : 0 ≤ B) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hb : Small p B) (hv : Vanishes f w s H p)
    (hz : ∀ l, Q * ‖z l‖ ≤ M * (t : ℝ)^(s*w l)) :
    Q * ‖atOne p ⬝ᵥ y‖ ≤ (Fintype.card L * M * (t : ℝ)^H * G * B) * Real.exp (t*G) := by
  rw [← rat_norm, hy, ← card_univ, ← nsmul_eq_mul, ← sum_const, sum_mul, sum_mul, sum_mul, sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hQ).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  have he := weighted_tail ht (by positivity) (zero_le_one.trans hG) (hf l p)
    (hg hB hb l) (hv l)
  rw [norm_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hz l) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he hM).trans (le_of_eq (by ring))

end TruthMines.EFunctions
