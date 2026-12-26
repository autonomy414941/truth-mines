module

public import TruthMines.Results.SymmetricTensor.Weights
public import TruthMines.Results.SymmetricTensor.Point

/-! # Strict pole margin in the presence of all error terms -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

variable {ι : Type} {a b c z : ι → ℝ} {m n l : ℕ} {ε : ℝ}
  {E : (ι → ℝ) →ₗ[ℝ] ℝ}

/-- Upper bound after collecting the constant contribution and the two
high endpoint coefficients. We use only fourteen of the sixteen products
for the latter at all degrees. -/
public lemma corrected (h : Upper E m a ε) (hε : 0 ≤ ε)
    (hp : Positive E) (hm : 1 ≤ m) :
    16384*E (P m a) - 2*E (a^4*(P m a-2)) ≤
      16384-2/7+17000*((m+1:ℝ)*ε) := by
  have hu₀ := h 0 (by omega)
  have hu₁ := h 1 (by omega)
  have hu₂ := h 2 (by omega)
  have htop := h (m+2) (by omega)
  have hm' := h m (by omega)
  rw [ite_eq_right (by omega : m ≠ 0)] at hm'
  norm_num at hu₀ hu₁ hu₂ htop
  have hh := high_pair h hε hp hm
  have hmean := P_bound h
  have ht : ε ≤ ((m:ℝ)+1)*ε := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have id₀ : (14 : ι → ℝ) = 14 * U a 0 := by rw [U_zero,mul_one]
  rw [weight_expansion a hm, id₀]
  simp only [map_sub,map_add,map_num]
  by_cases e : m=1
  · subst m
    norm_num at hh hmean ht htop ⊢
    linarith only [hu₀,hu₁,htop,hh,hmean,hε]
  have hlo := h (m-1) (by omega)
  rw [ite_eq_right (by omega : m-1 ≠ 0)] at hlo
  linarith only [hu₀,hu₁,hu₂,htop,hm',hh,hmean,hlo,ht,hε]

/-- Contradiction for any positive averaging functional whose finitely
many trace means obey the bounds implied by a putative zero. -/
public lemma incompatible (h : Upper E m a ε) (hε : 0 ≤ ε)
    (hsize : ((m:ℝ)+1)*ε = 1/1000000000)
    (hp : Positive E) (hm : 1 ≤ m) (ha : Mixed E m a b c ε)
    (hint : ∀ j, z j ^ 2 ≤ P m a j * Q n l b c j)
    (hQ : E (Q n l b c) ≤ 1+1/1000000000)
    (hz : E z ≤ -(999999 / 1000000)) : False := by
  have hpos : 0 ≤ E (16384*(P m a+Q n l b c+2*z) + a^4*P m a*A b c -
      2*(a^4*(P m a-2)) + (1/1024:ℝ) • (a^8*P m a)) := by
    apply hp
    intro j
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.ofNat_apply,
      Pi.smul_apply,smul_eq_mul]
    linarith only [local_bound hint j]
  simp only [map_add,map_sub,map_num,map_smul,smul_eq_mul] at hpos
  linarith only [hpos,mixed_weight ha hε,eighth_mean h hε,corrected h hε hp hm,
    hsize,hQ,hz]

end TruthMines.Results.SymmetricTensor
