module

public import TruthMines.Results.DihedralPoints.Grid

/-!
# Divisibility in the quadratic order

Only one conjugate factor of the long vector is needed to absorb the
full power of the modulus.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

namespace DihedralPoints

variable {f : Form} {z k : ℕ} {w α q : O f} {h : ℤ}

lemma scalar_dvd {r : ℕ} (H : (z : O f) ∣ (r : O f)) : z ∣ r := by
  obtain ⟨v,hv⟩ := H
  have he := congrArg re hv
  simp at he
  exact_mod_cast (show (z : ℤ) ∣ r from ⟨v.re,he⟩)

lemma norm_dvd (e : w = h * α + z * q) (H : z ∣ N f α) : z ∣ N f w := by
  obtain ⟨v,hv⟩ := H
  apply scalar_dvd (f := f)
  rw [N_prod,e,star_add,star_mul,star_mul,star_natCast,star_intCast]
  have ha := N_prod f α
  rw [hv, Nat.cast_mul] at ha
  refine ⟨(h : O f)^2 * v + h * α * star q + h * star α * q +
    z * q * star q, ?_⟩
  linear_combination -(h : O f)^2 * ha

lemma power_dvd (e : w = h * α + z * q) (H : z^k ∣ N f α) :
    (z : O f)^k ∣ α * star w ^ k := by
  have ht : star α ∣ star w ^ k - (z * star q)^k := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [e,star_add,star_mul,star_mul,star_natCast,mul_comm (star q),add_sub_cancel_right]
    exact dvd_mul_right _ _
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv⟩ := H
  have ha := N_prod f α
  rw [hv,Nat.cast_mul,Nat.cast_pow] at ha
  rw [sub_eq_iff_eq_add.mp hu,mul_pow]
  refine ⟨v*u + α * star q ^ k, ?_⟩
  linear_combination -u * ha

end DihedralPoints
