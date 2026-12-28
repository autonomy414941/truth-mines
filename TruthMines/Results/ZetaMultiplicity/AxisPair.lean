module

public import TruthMines.Results.ZetaMultiplicity.Axes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The two fixed axes of an element with nonzero discriminant -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F]

private theorem lower_entry {a : Mat₂ F} (h : a.trace = 0) : a 1 1 = -a 0 0 := by
  rw [trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

theorem trace_zero_square {a : Mat₂ F} (h : a.trace = 0) :
    a * a = (-a.det) • (1 : Mat₂ F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, lower_entry h] <;> ring

private theorem anti_comm {a b : Mat₂ F} (ha : a.trace = 0) (hb : b.trace = 0) :
    a*b + b*a = (a*b).trace • (1 : Mat₂ F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, trace_fin_two, Fin.sum_univ_two, lower_entry ha, lower_entry hb] <;> ring

private theorem proportional (h₂ : (2 : F) ≠ 0) {a b : Mat₂ F} (ha : a.trace = 0)
    (hb : b.trace = 0) (hn : a.det ≠ 0) (hc : a*b = b*a) : ∃ t : F, b = t • a := by
  have he := congrArg (a * ·) (anti_comm ha hb)
  rw [← hc, mul_add, ← mul_assoc, trace_zero_square ha, Matrix.smul_mul, one_mul,
    Matrix.mul_smul, mul_one, ← add_smul, ← two_mul] at he
  refine ⟨(2 * -a.det)⁻¹ * (a*b).trace, ?_⟩
  rw [mul_smul, ← he, inv_smul_smul₀ (mul_ne_zero h₂ (neg_ne_zero.mpr hn))]

namespace Axis

variable {d : F}

theorem det_ne (hd : ¬ IsSquare d) (x : Axis d) : x.val.det ≠ 0 := by
  rcases x.norm with h | h
  · rw [h]; exact one_ne_zero
  · exact fun he => hd ⟨0, by rw [← h, he, mul_zero]⟩

private theorem normalized (hd : ¬ IsSquare d) {x y : Axis d} {c : F}
    (hc : y.val = c • x.val) : c ^ 2 = 1 := by
  have he : y.val.det = c^2 * x.val.det := by rw [hc, det_smul, Fintype.card_fin]
  rcases x.norm with h | h <;> rcases y.norm with k | k <;> rw [h, k] at he
  · simpa using he.symm
  · have hh : IsSquare d := ⟨c, by simpa [sq] using he⟩
    contradiction
  · have hh : IsSquare d := by
      refine ⟨c⁻¹, ?_⟩
      have hn : c ≠ 0 := by rintro rfl; simp at he
      rw [← sq, inv_pow]
      field_simp
      simpa only [mul_comm] using he.symm
    contradiction
  · exact mul_right_cancel₀ (h ▸ det_ne hd x) (he.symm.trans (one_mul _).symm)

private theorem normalize [Fintype F] (hd : ¬ IsSquare d) {a : Mat₂ F}
    (ha : a.trace = 0) (hn : a.det ≠ 0) :
    ∃ (x : Axis d) (c : F), c ≠ 0 ∧ x.val = c • a := by
  have hd' : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  obtain ⟨e, he, he', hs⟩ : ∃ e : F, e ≠ 0 ∧ (e = 1 ∨ e = d) ∧ IsSquare (e * a.det) := by
    by_cases h : IsSquare a.det
    · exact ⟨1, one_ne_zero, Or.inl rfl, by simpa⟩
    refine ⟨d, hd', Or.inr rfl, (quadraticChar_one_iff_isSquare (mul_ne_zero hd' hn)).mp ?_⟩
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hd,
      quadraticChar_neg_one_iff_not_isSquare.mpr h, neg_mul_neg, one_mul]
  obtain ⟨u, hu⟩ := hs
  have hun : u ≠ 0 := by
    rintro rfl
    exact mul_ne_zero he hn (hu.trans (zero_mul 0))
  refine ⟨⟨(u/a.det) • a, by rw [trace_smul, ha, smul_zero], ?_⟩, _, div_ne_zero hun hn, rfl⟩
  have h : ((u/a.det) • a).det = e := by
    rw [det_smul, Fintype.card_fin]
    field_simp
    linear_combination -hu
  rwa [h]

theorem fixed_pair [Fintype F] (h₂ : (2 : F) ≠ 0) (hd : ¬ IsSquare d)
    {g : SL(2,F)} (hg : (direction g).det ≠ 0) :
    Nat.card {x : Axis d // proj F g • x = x} = 2 := by
  obtain ⟨x, c, hc, hx⟩ := normalize hd (direction_trace g) hg
  have he : g.val * x.val = x.val * g.val := by
    rw [hx, Matrix.mul_smul, Matrix.smul_mul, direction_comm]
  let y : Axis d := ⟨-x.val, by simp [x.trace_zero], by
    simpa [det_neg, Fintype.card_fin] using x.norm⟩
  have hxy : x ≠ y := by
    intro h
    have hh : x.val = -x.val := congrArg Axis.val h
    have hz : (2 : F) • x.val = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hh
    exact det_ne hd x (by rw [(smul_eq_zero.mp hz).resolve_left h₂, det_zero])
  have hy : proj F g • y = y := by
    rw [fixed_iff]
    change g.val * -x.val = -x.val * g.val
    rw [mul_neg, neg_mul, he]
  let f : Bool → {u : Axis d // proj F g • u = u} :=
    fun b => if b then ⟨x, (fixed_iff _ _).mpr he⟩ else ⟨y, hy⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      replace h := congrArg Subtype.val h
      cases a <;> cases b <;> first | rfl | exact (hxy h).elim | exact (hxy h.symm).elim
    · rintro ⟨v, hv⟩
      rw [fixed_iff] at hv
      have hh : x.val * v.val = v.val * x.val := by
        rw [hx, Matrix.smul_mul, Matrix.mul_smul]
        simp [direction, mul_sub, sub_mul, hv]
      obtain ⟨t, ht⟩ := proportional h₂ x.trace_zero v.trace_zero (det_ne hd x) hh
      have hh' : t^2 = (1 : F)^2 := by rw [one_pow]; exact normalized hd ht
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh' with rfl | rfl
      · exact ⟨true, Subtype.ext (Axis.ext (by change x.val = v.val; rw [ht, one_smul]))⟩
      · exact ⟨false, Subtype.ext (Axis.ext (by change -x.val = v.val; rw [ht, neg_one_smul]))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (by simp)

end Axis
end TruthMines.ZetaMultiplicity.Odd
