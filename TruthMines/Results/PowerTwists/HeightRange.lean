module

public import TruthMines.Results.PowerTwists.Support
public import TruthMines.Results.PowerTwists.Interpolation

/-!
# Form values with a relative twist budget

On a box of height H, z is the allowed label size divided by the
cost of the box and capped at one. If the cap is active, only the
ordinary estimate for the size of the form is needed.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

structure InRange (F : ℤ[X]) (m : ℕ) (H z : ℝ) (p : Point) (y : ℕ) : Prop where
  primitive : prim p
  lower : H ≤ ht p
  upper : ht p ≤ 2*H
  root : 0 < y
  divides : y^m ∣ magnitude F p
  budget : z = 1 ∨ (magnitude F p:ℝ) ≤ H^F.natDegree*z*(y:ℝ)^m

variable {F : ℤ[X]} {m y l d : ℕ} {p : Point} {s : Fin m → ℕ} {H z : ℝ}

lemma Split.inRange (h : Split F p s y l d) (hH : H ≤ ht p) (hu : ht p ≤ 2*H)
    {D W : ℝ} (hp : 0 < H) (hw : 0 < W) (hd : (d:ℝ) ≤ D)
    (he : W ≤ (extra F.natDegree s:ℝ)) :
    InRange F m H (min 1 (D/(H^F.natDegree*W))) p y := by
  refine ⟨h.primitive,hH,hu,h.root,h.value.symm ▸ dvd_mul_left _ _,?_⟩
  rcases le_total 1 (D/(H^F.natDegree*W)) with hi|hi
  · exact Or.inl (min_eq_left hi)
  right
  rw [min_eq_right hi,show H^F.natDegree * (D/(H^F.natDegree*W)) = D/W by field_simp,
    div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm (magnitude F p:ℝ)]
  apply (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (magnitude F p))).trans
  rw [mul_comm,← Nat.cast_mul,h.payment,Nat.cast_mul,Nat.cast_pow]
  gcongr

theorem form_estimates (F : ℤ[X]) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m H z p y}, 0 < H → InRange F m H z p y →
      (magnitude F p:ℝ) ≤ C*H^F.natDegree ∧
      (magnitude F p:ℝ) ≤ C*H^F.natDegree*z*(y:ℝ)^m := by
  obtain ⟨K,hK,h⟩ := magnitude_bound F
  have hk := zero_lt_one.trans_le hK
  refine ⟨K*2^F.natDegree,one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num)),?_⟩
  intro m H z p y hp u
  have ha := (h p u.primitive).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_nonneg _) u.upper _) hk.le)
  rw [mul_pow,← mul_assoc] at ha
  refine ⟨ha,?_⟩
  rcases u.budget with rfl|hb
  · rw [mul_one]
    exact ha.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (Nat.one_le_cast.mpr u.root)))
  rw [mul_assoc (K * _) (H^_),mul_assoc (K * _)]
  exact hb.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hb)
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num))))

end PowerTwists
