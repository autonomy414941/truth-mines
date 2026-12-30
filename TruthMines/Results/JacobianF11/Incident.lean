module

public import TruthMines.Results.JacobianF11.Visible


/-!
# Rigidity on the two nonlinear sides of the corner

On the pole side the auxiliary element supplies the extra exponent 7D + 5.
On the cubic side its old weight and the new weight together force a linear
quotient in the Euler equation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {r s : ℤ} {m n : ℕ} {P Q U : LaurentPolyY K} {a b c t : K}

theorem Seed.pole_aux (h : Seed m n 2 1 P Q (initial t) a b)
    (ht : t ≠ 0) (hc : c ≠ 0)
    (hj : face 2 1 2 (laurentBracket P Q) = Polynomial.C c) :
    ∃ U : LaurentPolyY K, Bound 2 1 (7 * (gap m n : ℤ) + 5) U ∧
      Principal m n P Q U ∧ Tip 0 (7 * gap m n + 5) U := by
  obtain ⟨U, hu, hU⟩ := h.auxiliary
  have hu' : Bound 2 1 ((gap m n : ℤ) * 7 + 5) U := by rwa [mul_comm]
  obtain ⟨l, hl, e⟩ := hU.expose h.idx h.hr (d := 7) (by decide)
    (j := 2) (e := 5) (by decide) h.bp h.bq h.bj hu' h.hf h.ha h.hb hc h.fp h.fq hj
  have hh := e.initial_degree_forced ht hl
  refine ⟨U, hu, hU, ?_⟩
  unfold Tip
  have hw : (2 : ℤ) * 0 + 1 * (↑(7 * gap m n + 5 : ℕ) : ℤ) = (gap m n : ℤ) * 7 + 5 := by
    omega
  rw [← coeff_face h.hr hw, ← hh, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (e.nonzero h.hf hl)

theorem Visible.seventh (v : Visible r s (7 * s) 7 m n P Q)
    (h : Seed m n 2 1 P Q (initial t) a b) (ht : t ≠ 0) (hc : c ≠ 0)
    (hj : face 2 1 2 (laurentBracket P Q) = Polynomial.C c)
    (hr : r < 0) (hs : 0 < s) (hb : Bound r s r (laurentBracket P Q)) :
    Single r s (7 * s) 7 m n P Q := by
  obtain ⟨U, hu, hU, htip⟩ := h.pole_aux ht hc hj
  have hm : 2 ≤ (m : ℤ) := by exact_mod_cast h.idx.lower
  have hn : 5 ≤ (n : ℤ) := by exact_mod_cast h.idx.five
  have hd : 0 < 7 * s := by omega
  obtain ⟨B, k, hk, hB, hk0, fp, fq⟩ := v.basic h.idx hd hb
    (by nlinarith [mul_le_mul_of_nonneg_right hm hs.le, mul_le_mul_of_nonneg_right hn hs.le])
  let W := (7 * (gap m n : ℤ) + 5) * s
  have hW : Bound r s W U := hU.transport h.idx (I := 0) (J := 7)
    (by decide) hu hr.ne hd (by simp; ring) v.bp v.bq hb v.hp v.dp
    (by unfold W; linarith) (by unfold W; exact le_of_eq (by ring))
  have hw : face r s W U ≠ 0 := htip.face_ne hr.ne (by unfold W; push_cast; ring)
  have hl := v.bp.commutes hW (hU r s (7*s) r hd v.bp v.bq hb).1 (by unfold W; linarith)
  rw [fp] at hl
  have hl' := hl.unpower hk0 hB (by omega)
  have hlink : Linked (s * (7 : ℕ)) (s * (↑(7 * gap m n + 5 : ℕ) : ℤ)) B (face r s W U) := by
    convert hl' using 1
    · push_cast; ring
    · unfold W; push_cast; ring
  obtain ⟨u, hu₀, he⟩ := (hlink.cancel hs.ne').powers hB hw
  obtain ⟨L, q, hq, heq⟩ := seventh_of_auxiliary hu₀ hB he
  have hL : L.natDegree = 1 := by
    rw [heq, Polynomial.natDegree_C_mul hq, Polynomial.natDegree_pow] at hk
    omega
  obtain ⟨z, w, hz, hzw⟩ := linear_shape hL
  apply single_of_basic hk0 (mul_ne_zero hq (pow_ne_zero 7 hz)) fp fq (t := w)
  rw [heq, hzw, mul_pow, map_mul, map_pow, mul_assoc]

theorem Visible.cubic (v : Visible r s (r + 3 * s) 3 m n P Q)
    (h : Seed m n 1 2 P Q (Polynomial.X ^ 3) a b)
    (hr : 0 < r) (hs : s < 2 * r) (hd : 0 < r + 3 * s)
    (hgap : 3 * r + s < ((m : ℤ) + n) * (r + 3 * s))
    (hb : Bound r s (2*r) (laurentBracket P Q)) (hc : c ≠ 0)
    (hj : face r s (2*r) (laurentBracket P Q) = Polynomial.C c) :
    Single r s (r + 3 * s) 3 m n P Q := by
  obtain ⟨U, hu, hU⟩ := h.auxiliary
  obtain ⟨B, k, hk, hB, hk0, fp, fq⟩ := v.basic h.idx hd hb (by linarith)
  let W := (gap m n : ℤ) * (r + 3 * s) + (3 * r + s)
  have hW : Bound r s W U := hU.transport h.idx (I := 1) (J := 3)
    (by decide) hu hr.ne' hd (by push_cast; ring) v.bp v.bq hb v.hp v.dp
    (by unfold W; linarith) (by unfold W; linarith)
  obtain ⟨u, hu₀, he⟩ := hU.expose h.idx hr.ne' hd (e := 3*r+s) (by ring) v.bp v.bq hb
    hW hB hk0 (pow_ne_zero _ hk0) hc fp fq hj
  have hdeg : (face r s W U).natDegree ≤ 3 * gap m n + 1 := by
    apply face_degree_le
    intro i j hi heq
    have h₁ : 1 * i + 2 * (j : ℤ) ≤ 7 * (gap m n : ℤ) + 5 := hu _ hi
    have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
    unfold W at heq
    apply Int.ofNat_le.mp
    push_cast
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    linarith
  obtain ⟨z, w, hz, hzw⟩ := he.cubic hd (by omega) hu₀ hk hdeg
  exact single_of_basic hk0 hz fp fq hzw

end
end TruthMines.JacobianF11
