module

public import TruthMines.Results.DihedralPoints.Quadratic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Clearing the denominators of every lift

If an integral `α` is represented by `F θᵏ` over the quadratic field,
then `N(F) θ` is integral. Traces give a uniform denominator for the
coordinates in the possibly nonmaximal order.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

noncomputable section

namespace DihedralPoints

variable (f : Form)

lemma embedded_integral (x : O f) : IsIntegral ℤ (embed f x) :=
  (IsIntegral.of_finite ℤ x).map (embed f).toIntAlgHom

lemma double_re {v : K f} (h : IsIntegral ℤ v) : ∃ a : ℤ, (a : ℚ) = 2 * v.re := by
  have hh : IsIntegral ℤ (v + star v) :=
    h.add (h.map (starRingEnd (K f)).toIntAlgHom)
  have he : algebraMap ℚ (K f) (2 * v.re) = v + star v := by
    change (⟨2 * v.re, 0⟩ : K f) = _
    ext <;> simp; ring
  rw [← he,isIntegral_algebraMap_iff] at hh
  simpa using IsIntegrallyClosed.algebraMap_eq_of_integral hh

lemma integral_coordinates {v : K f} (h : IsIntegral ℤ v) :
    ∃ a : O f, embed f a = (2 * disc f : K f) * v := by
  obtain ⟨x,hx⟩ := double_re f h
  obtain ⟨y,hy⟩ := double_re f ((embedded_integral f ⟨0, -1⟩).mul h)
  refine ⟨⟨disc f * x,y⟩, ?_⟩
  ext <;> simp [hx,hy,re_mul] <;> ring

def denom (F : O f) := 2 * disc f * N f F

lemma denom_pos {F : O f} (h : F ≠ 0) : 0 < denom f F :=
  Nat.mul_pos (Nat.mul_pos (by decide) (disc_pos f)) (N_nonzero f h)

theorem lift_integral {k : ℕ} (hk : 0 < k) {F α : O f} {θ : K f}
    (h : embed f F * θ^k = embed f α) :
    ∃ v : O f, embed f v = denom f F * θ := by
  have hpow : IsIntegral ℤ (((N f F : K f) * θ)^k) := by
    have e : ((N f F : K f) * θ)^k =
        embed f ((N f F : O f)^(k-1) * star F * α) := by
      rw [mul_pow,map_mul,map_mul,map_pow,map_natCast,← h]
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hk,pow_succ]
      have hp : (N f F : K f) = embed f F * embed f (star F) := by
        simpa only [map_natCast,map_mul] using congrArg (embed f) (N_prod f F)
      rw [hp]
      ring
    rw [e]
    exact embedded_integral f _
  obtain ⟨v,hv⟩ := integral_coordinates f (IsIntegral.of_pow hk hpow)
  exact ⟨v, by rw [hv,denom,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]; ring⟩

end DihedralPoints
