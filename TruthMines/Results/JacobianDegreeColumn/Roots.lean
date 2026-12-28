module

public import TruthMines.Results.JacobianDegreeColumn.Euler
public import Mathlib.FieldTheory.IsAlgClosed.Basic


/-!
# Choosing a root of sufficiently high multiplicity
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

variable {B T : K[X]} {c z : K} {d e : ℤ}

theorem mult_le (hb : B ≠ 0) (z : K) : B.rootMultiplicity z ≤ B.natDegree := by
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using
    natDegree_le_of_dvd (pow_rootMultiplicity_dvd B z) hb

theorem max_power (hb : B ≠ 0) (h : B.rootMultiplicity z = B.natDegree) :
    ∃ a : K, a ≠ 0 ∧ B = C a * (X - C z)^B.natDegree := by
  have hd := pow_rootMultiplicity_dvd B z
  rw [h] at hd
  obtain ⟨R,hR⟩ := hd
  have hr : R ≠ 0 := fun e => hb (by rw [hR, e, mul_zero])
  have he := congrArg natDegree hR
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hr, natDegree_pow,
    natDegree_X_sub_C, mul_one] at he
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp (by omega : R.natDegree = 0)
  exact ⟨a,C_ne_zero.mp (ha.symm ▸ hr),by rw [ha,mul_comm]; exact hR⟩

variable [IsAlgClosed K]

private theorem degree_sum [DecidableEq K] (B : K[X]) :
    (∑ a ∈ B.roots.toFinset, B.rootMultiplicity a) = B.natDegree := by
  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, (IsAlgClosed.splits B).natDegree_eq_card_roots]

theorem other_root (hb : B ≠ 0) (hlt : B.rootMultiplicity z < B.natDegree) :
    ∃ w : K, w ≠ z ∧ B.IsRoot w := by
  classical
  have other : ∃ w ∈ B.roots.toFinset, w ≠ z := by
    by_contra! h
    have e : B.natDegree = B.rootMultiplicity z := by
      rw [← degree_sum B]
      apply Finset.sum_eq_single z
      · exact fun w hw hwz => (hwz (h w hw)).elim
      exact fun hn => rootMultiplicity_eq_zero fun hz =>
        hn (Multiset.mem_toFinset.mpr ((mem_roots hb).mpr hz))
    omega
  obtain ⟨w,hw,hwz⟩ := other
  exact ⟨w,hwz,(mem_roots hb).mp (Multiset.mem_toFinset.mp hw)⟩

variable [CharZero K]

/-- A proper root of B forces T to have at least two distinct roots. -/
theorem Euler.two (h : Euler d e B T c) (hz : B.IsRoot z)
    (hl : B.rootMultiplicity z < B.natDegree) : 1 < T.natDegree := by
  classical
  obtain ⟨w,hwz,hw⟩ := other_root h.hb hl
  by_contra! ht
  exact hwz (Finset.card_le_one.mp
    ((Multiset.toFinset_card_le T.roots).trans ((card_roots' T).trans ht)) w
      (Multiset.mem_toFinset.mpr ((mem_roots h.ht).mpr (h.root hw).1)) z
      (Multiset.mem_toFinset.mpr ((mem_roots h.ht).mpr (h.root hz).1)))

/-- If the upper endpoint is on or to the left of the diagonal, one root
has multiplicity strictly above the diagonal threshold. -/
theorem Euler.high (h : Euler d e B T c) (hl : d ≤ e * B.natDegree) :
    ∃ z : K, d < e * B.rootMultiplicity z := by
  classical
  have hb : 0 < B.natDegree := by
    have := h.hd
    by_contra! hn
    rw [show B.natDegree = 0 by omega, Nat.cast_zero, mul_zero] at hl
    omega
  have hs : B.roots.toFinset.Nonempty := by
    by_contra hn
    have hh := degree_sum B
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hh
    omega
  have inc : B.roots.toFinset ⊆ T.roots.toFinset := by
    simpa only [Finset.subset_iff, Multiset.mem_toFinset, mem_roots h.hb, mem_roots h.ht]
      using show ∀ x, B.IsRoot x → T.IsRoot x from fun x hx => (h.root hx).1
  have dt : d * T.natDegree ≤ e * B.natDegree := by
    rcases le_or_gt T.natDegree 1 with hw|hw
    · have h' : (T.natDegree : ℤ) ≤ 1 := by omega
      exact le_trans (by simpa using mul_le_mul_of_nonneg_left h' h.hd.le) hl
    exact (h.degree hb hw).le
  by_contra! hn
  have hlt : (∑ z ∈ B.roots.toFinset, e * (B.rootMultiplicity z : ℤ)) <
      ∑ _ ∈ B.roots.toFinset, d := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro z hz
    exact lt_of_le_of_ne (hn z) (h.root ((mem_roots h.hb).mp (Multiset.mem_toFinset.mp hz))).2
  rw [← Finset.mul_sum, ← Nat.cast_sum, degree_sum, Finset.sum_const, nsmul_eq_mul, mul_comm _ d] at hlt
  have hcard := (Finset.card_le_card inc).trans
    ((Multiset.toFinset_card_le T.roots).trans (card_roots' T))
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard) h.hd.le).trans dt)

/-- A proper transition cannot have integral weight ratio. Subtracting the
homogeneous solution would lower the forced degree. -/
theorem Euler.no_multiple (h : Euler d e B T c) (hz : B.IsRoot z)
    (hl : B.rootMultiplicity z < B.natDegree) (k : ℕ) (hk : e = d*k) : False := by
  have hb : 0 < B.natDegree := by omega
  have forced {R : K[X]} (hR : Euler d e B R c) : R.natDegree = k * B.natDegree := by
    have hv := hR.degree hb (hR.two hz hl)
    rw [hk,mul_assoc] at hv
    exact_mod_cast mul_left_cancel₀ h.hd.ne' hv
  let a := T.leadingCoeff / (B^k).leadingCoeff
  let R := T - C a * B^k
  have heq : C (d : K) * B * R.derivative - C (e : K) * B.derivative * R = C c * B := by
    have hu := h.eqn
    unfold R
    rw [derivative_sub,derivative_C_mul]
    rw [hk, Int.cast_mul, Int.cast_natCast, map_mul] at hu ⊢
    linear_combination hu - C (d : K) * C a * JacobianF11.derivative_times_power B k
  have hr : R ≠ 0 := by
    intro hs
    rw [hs,map_zero,mul_zero,mul_zero,sub_zero] at heq
    exact mul_ne_zero (C_ne_zero.mpr h.hc) h.hb heq.symm
  have hR : Euler d e B R c := ⟨h.hd,h.he,h.hb,hr,h.hc,heq⟩
  have ht : R.natDegree = T.natDegree := (forced hR).trans (forced h).symm
  have hc : R.coeff T.natDegree ≠ 0 := by
    rw [← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hr
  apply hc
  unfold R a
  rw [coeff_sub,coeff_C_mul,coeff_natDegree,forced h,← natDegree_pow,coeff_natDegree,
    div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (pow_ne_zero _ h.hb)),sub_self]

end
end TruthMines.JacobianDegreeColumn
