module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Artin

/-!
# Signs for all real quadratic twists, including even conductors
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open ZMod
open scoped FourierTransform

/-- Fourier inversion works for arbitrary primitive conductor here. -/
private theorem epsilon_pair {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsPrimitive) : epsilonPair χ = χ (-1) := by
  have he := congrFun (dft_dft (χ : ZMod n → ℂ)) 1
  rw [dft_apply] at he
  simp only [hχ.fourierTransform_eq_inv_mul_gaussSum, mul_one, smul_eq_mul] at he
  rw [epsilonPair, div_eq_iff (NeZero.ne (n : ℂ)), mul_comm (χ (-1)), ← he]
  rw [show gaussSum χ⁻¹ stdAddChar = ∑ a, χ⁻¹ a * stdAddChar a from rfl,
    ← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun a ↦ χ⁻¹ a * stdAddChar a), mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  change _ * (χ⁻¹ (-j) * stdAddChar (-j)) = _
  ring

private theorem five {ξ : DirichletCharacter ℂ 5} (hξ : quartic ξ) : epsilonPair ξ = -1 := by
  rw [epsilon_pair hξ.1]
  rcases ξ.even_or_odd with h | h
  · exfalso
    apply hξ.2.2
    apply MulChar.ext
    intro a
    have hm : (a.val : ZMod 5)^2 = 1 ∨ (a.val : ZMod 5)^2 = -1 :=
      (show ∀ x : (ZMod 5)ˣ, x.val^2 = 1 ∨ x.val^2 = -1 by decide) a
    rw [MulChar.one_apply a.isUnit, MulChar.pow_apply' _ (by decide), ← map_pow]
    rcases hm with hm | hm
    · rw [hm, map_one]
    · rw [hm]
      exact h
  · exact h

private theorem forty_one {η : DirichletCharacter ℂ 41} (hη : quartic η) :
    epsilonPair η = 1 := by
  rw [epsilon_pair hη.1, show (-1 : ZMod 41) = 3^4 by decide, map_pow,
    ← MulChar.pow_apply' _ (by decide : 4 ≠ 0), hη.2.1, MulChar.one_apply (by decide)]

private theorem quadratic {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (hcop : n.Coprime 205) (hpr : χ.IsPrimitive) (hev : χ.Even) (hq : χ.IsQuadratic) :
    χ 205 ^ 2 = 1 ∧ gaussSum χ stdAddChar ^ 2 / n = 1 := by
  have hu : IsUnit (205 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 205 n).mpr hcop.symm
  have he := epsilon_pair hpr
  rw [epsilonPair, hq.inv, ← sq, hev] at he
  exact ⟨by rw [← MulChar.pow_apply' _ (by decide : 2 ≠ 0), hq.sq_eq_one, MulChar.one_apply hu], he⟩

theorem central_twist {n : ℕ} [NeZero n] {ξ : DirichletCharacter ℂ 5}
    {η : DirichletCharacter ℂ 41} {χ : DirichletCharacter ℂ n} {f : ℂ → ℂ}
    (hξ : quartic ξ) (hη : quartic η) (ht : IsTwist ξ η χ f) : f (1/2) = 0 := by
  obtain ⟨h₁, h₂⟩ := quadratic ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
  have he := ht.2.2.2.2.2.2 (1/2) (by norm_num) (by norm_num)
  rw [show (1 : ℂ) - 1/2 = 1/2 by ring, epsilonTwist, five hξ, forty_one hη,
    h₁, h₂, mul_one, mul_one, mul_one, neg_one_mul] at he
  have hw : artinWeight n (1/2) ≠ 0 := by
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl ?_))
      (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos ?_))
    · exact div_ne_zero (mul_ne_zero (by norm_num) (NeZero.ne (n : ℂ)))
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    · norm_num
  have hh : 2 * (artinWeight n (1/2) * f (1/2)) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_left hw

end TruthMines.Results.FesenkoCentralZeros
