module

public import TruthMines.Results.SymmetricTensor.Pair

/-! # The square of four consecutive characters -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

variable {ι : Type} {a : ι → ℝ} {m : ℕ} {ε : ℝ} {E : (ι → ℝ) →ₗ[ℝ] ℝ}

private lemma small (h : Upper E m a ε) (hε : 0 ≤ ε) (p d : ℕ)
    (hp : 2 ≤ p) (hd : d ≤ 2) (hk : p+d ≤ 5) (hm : 1 ≤ m) :
    E (U a (m+p) * U a (m+(p+d))) ≤ (if d=0 then 1 else 0) +
      11*((m+1:ℝ)*ε) + (E (U a (m+1)) + E (U a (m+2))) := by
  rw [← Nat.add_assoc]
  have hx := covered h (d := d) (i := m+p) (by omega) (by omega) (by omega) hε
  have he : (2*((m+p:ℕ):ℝ)+1) ≤ 11*(m+1:ℝ) := by
    have hl : (p:ℝ) ≤ 5 := by exact_mod_cast le_trans (Nat.le_add_right _ _) hk
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← mul_assoc]
  exact hx.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hε)) le_rfl)

private lemma corner (h : Upper E m a ε) (hε : 0 ≤ ε) :
    E (U a (m+2) * U a (m+5)) ≤ 11*((m+1:ℝ)*ε) := by
  have hx := product_bound h hε (m+2) (m+5) (by omega)
  rw [ite_eq_right (by omega : m+5 ≠ m+2),zero_add] at hx
  have he : (2*((m+2:ℕ):ℝ)+1) ≤ 11*(m+1:ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_right he hε)

/-- Of sixteen ordered pairs, use fourteen to control both high
characters. The two corner pairs need only the ordinary upper bound. -/
public lemma high_pair (h : Upper E m a ε) (hε : 0 ≤ ε) (hp : Positive E) (hm : 1 ≤ m) :
    0 ≤ 4 + 176*((m+1:ℝ)*ε) + 14*(E (U a (m+1)) + E (U a (m+2))) := by
  let x := U a (m+2)
  let y := U a (m+3)
  let v := U a (m+4)
  let w := U a (m+5)
  have hn := hp ((x+y+v+w)*(x+y+v+w)) (fun j => mul_self_nonneg (x j+y j+v j+w j))
  have he : (x+y+v+w)*(x+y+v+w) = x*x+y*y+v*v+w*w+
      (x*y+x*v+x*w+y*v+y*w+v*w)+(x*y+x*v+x*w+y*v+y*w+v*w) := by ring
  rw [he] at hn
  simp only [map_add,x,y,v,w] at hn
  have h₂ := small h hε 2 0 (by decide) (by decide) (by decide) hm
  have h₃ := small h hε 3 0 (by decide) (by decide) (by decide) hm
  have h₄ := small h hε 4 0 (by decide) (by decide) (by decide) hm
  have h₅ := small h hε 5 0 (by decide) (by decide) (by decide) hm
  have h₂₃ := small h hε 2 1 (by decide) (by decide) (by decide) hm
  have h₂₄ := small h hε 2 2 (by decide) (by decide) (by decide) hm
  have h₃₄ := small h hε 3 1 (by decide) (by decide) (by decide) hm
  have h₃₅ := small h hε 3 2 (by decide) (by decide) (by decide) hm
  have h₄₅ := small h hε 4 1 (by decide) (by decide) (by decide) hm
  norm_num at h₂ h₃ h₄ h₅ h₂₃ h₂₄ h₃₄ h₃₅ h₄₅
  linarith only [hn,h₂,h₃,h₄,h₅,h₂₃,h₂₄,h₃₄,h₃₅,h₄₅,corner h hε]

end TruthMines.Results.SymmetricTensor
