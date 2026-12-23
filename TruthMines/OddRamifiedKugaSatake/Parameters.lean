module

public import TruthMines.OddRamifiedKugaSatake.Residue
public import TruthMines.OddRamifiedKugaSatake.Congruences

/-!
# Local norms of the rational parameters

Two rational norm-one parametrizations give a single rational number
with simple poles at every prescribed inert prime. Here the two
coordinates on the first conic are ordered so the first is `2x/(1+x²)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Poles

variable {p : ℕ} [Fact p.Prime]

/-- The mixed term of the two norm-one parametrizations. -/
def parameter {K : Type*} [Field K] (x z : K) :=
  2 * ((1 - 2 * z ^ 2) / (1 + 2 * z ^ 2)) * (2 * z / (1 + 2 * z ^ 2)) *
    (2 * x / (1 + x ^ 2))

lemma Once.norm {n : ℕ} (h : Once p n) : ‖(n : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := h.1
  have hm : ¬p ∣ m := fun e => h.2 (by rw [sq]; exact Nat.mul_dvd_mul (dvd_refl p) e)
  rw [Nat.cast_mul, norm_mul, Padic.norm_p, Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm), mul_one]

lemma Once.strict {n : ℕ} (h : Once p n) : ‖(n : ℚ_[p])‖ < 1 := by
  rw [h.norm]
  exact inv_lt_one_of_one_lt₀ (Local.p_gt_one p)

lemma unit_of_root {n k : ℕ} (h : p ∣ 1 + k * n ^ 2) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, (Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hn
  exact (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hn (by decide : 2 ≠ 0)) k)).mp h)

private lemma num_of_plus (hp : Inert p) {v : ℚ_[p]} (h : ‖1 + v‖ < 1) :
    ‖1 - v‖ = 1 := by
  have h' : ‖(1 - v) + (-2)‖ < ‖(-2 : ℚ_[p])‖ := by
    rw [show (1 - v) + (-2) = -(1 + v) by ring, norm_neg, norm_neg,
      Local.norm_two hp.nonsquare]
    exact h
  rw [Padic.norm_eq_of_norm_add_lt_right h', norm_neg, Local.norm_two hp.nonsquare]

private theorem pole_three (hp : Inert p) {x z : ℕ}
    (hx : Once p x) (hz : Once p (1 + 2 * z ^ 2)) :
    ‖parameter (x : ℚ_[p]) z‖ = (p : ℝ) := by
  have hz' : ‖1 + 2 * (z : ℚ_[p]) ^ 2‖ = (p : ℝ)⁻¹ := by simpa using hz.norm
  have hz₀ : ‖1 + 2 * (z : ℚ_[p]) ^ 2‖ < 1 := by simpa using hz.strict
  have hn := num_of_plus hp hz₀
  have hx' : ‖1 + (x : ℚ_[p]) ^ 2‖ = 1 := by
    have h : ‖(x : ℚ_[p]) ^ 2‖ < ‖(1 : ℚ_[p])‖ := by
      rw [norm_one, norm_pow, hx.norm, inv_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Local.p_gt_one p) (by decide))
    rw [Padic.add_eq_max_of_ne h.ne', max_eq_left h.le, norm_one]
  have hzp := unit_of_root hz.1
  have hp₀ : (p : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans (Local.p_gt_one p))
  simp only [parameter, norm_mul, norm_div, hz', hn, hx', hzp, hx.norm,
    Local.norm_two hp.nonsquare]
  field_simp

private theorem pole_five (hp : Inert p) (h₅ : p % 8 = 5) {x z : ℕ}
    (hx : Once p (1 + x ^ 2)) (hz : z ≡ 1 [MOD p]) :
    ‖parameter (x : ℚ_[p]) z‖ = (p : ℝ) := by
  have hx' : ‖1 + (x : ℚ_[p]) ^ 2‖ = (p : ℝ)⁻¹ := by simpa using hx.norm
  have hxp := unit_of_root (show p ∣ 1 + 1 * x ^ 2 by simpa using hx.1)
  have hzp : ‖(z : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff, hp.1.coprime_iff_not_dvd,
      hz.dvd_iff (dvd_refl _)]
    exact hp.1.not_dvd_one
  have hd : ‖1 + 2 * (z : ℚ_[p]) ^ 2‖ = 1 := by
    have h : ¬p ∣ 1 + 2 * z ^ 2 := by
      rw [(((hz.pow 2).mul_left 2).add_left 1).dvd_iff (dvd_refl _)]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using Padic.norm_natCast_eq_one_iff (p := p) |>.mpr (hp.1.coprime_iff_not_dvd.mpr h)
  have hn : ‖1 - 2 * (z : ℚ_[p]) ^ 2‖ = 1 := by
    have hr : (z : ZMod p) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
    have he : PadicInt.toZMod (1 - 2 * (z : ℤ_[p]) ^ 2) ≠ 0 := by
      rw [map_sub, map_one, map_mul, map_ofNat, map_pow, map_natCast, hr]
      rw [show (1 - 2 * (1 : ZMod p) ^ 2) = -1 by ring]
      exact neg_ne_zero.mpr one_ne_zero
    simpa only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, Local.coe_two,
      PadicInt.coe_pow, PadicInt.coe_natCast] using Local.norm_one_of_residue he
  simp only [parameter, norm_mul, norm_div, hd, hn, hx', hzp, hxp, Local.norm_two hp.nonsquare]
  simp

/-- One rational parameter, with the exact required norm at every prime in P. -/
theorem prescribed (P : Finset ℕ) (hP : ∀ p ∈ P, Inert p) :
    ∃ x z : ℕ, ∀ p ∈ P, ∀ [Fact p.Prime],
      ‖((parameter (x : ℚ) z : ℚ) : ℚ_[p])‖ = (p : ℝ) := by
  obtain ⟨x, z, h⟩ := simultaneous P hP
  refine ⟨x, z, fun p hp inst => ?_⟩
  have cast : ((parameter (x : ℚ) z : ℚ) : ℚ_[p]) = parameter (x : ℚ_[p]) z := by
    unfold parameter
    push_cast
    rfl
  rw [cast]
  rcases h p hp with ⟨_, hx, hz⟩ | ⟨h₅, hx, hz⟩
  · exact pole_three (hP p hp) hx hz
  · exact pole_five (hP p hp) h₅ hx hz

end Poles

end TruthMines.OddRamifiedKugaSatake
