module

public import TruthMines.Results.JacobianF11.Growth


/-!
# Elimination of the last centered rows

Once the linear coefficient is constant, the middle row still forces
excessive growth unless it vanishes. We distinguish the degree-four case
so that the argument includes the endpoint m = 2.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {m : ℕ} {a b d e l u x : K} {t U V W : K[X]}

theorem fourth_degree (a l u x : K) (hb : b ≠ 0) :
    (even4 a b l u (C x)).natDegree = 4 := by
  have hhi : (8 * C b * (X : K[X]) ^ 2).natDegree = 2 := by
    have h₈ : (8 : K[X]) ≠ 0 := by norm_num
    rw [natDegree_mul_X_pow 2 (mul_ne_zero h₈ (C_ne_zero.mpr hb)),
      natDegree_mul h₈ (C_ne_zero.mpr hb), natDegree_ofNat, natDegree_C]
  have hlo : (16 * C l * C u * C a * X -
      40 * C u * C a * X * C x + (60 * C l * C a * C x ^ 2 -
      20 * C l ^ 2 * C a * C x - 35 * C a * C x ^ 3)).natDegree ≤ 1 := by
    compute_degree
  unfold even4
  have hn : (8 * C b * X ^ 2 + (16 * C l * C u * C a * X -
      40 * C u * C a * X * C x + (60 * C l * C a * C x ^ 2 -
      20 * C l ^ 2 * C a * C x - 35 * C a * C x ^ 3))).natDegree = 2 :=
    (natDegree_add_eq_left_of_natDegree_lt (hlo.trans_lt (by omega))).trans hhi
  rw [natDegree_X_pow_mul 2 (ne_zero_of_natDegree_gt (n := 0) (by omega)), hn]

omit [CharZero K] in
theorem second_small (a l u x : K) :
    (even2 a 0 l u (C x)).natDegree ≤ 4 := by
  rw [even2, map_zero, zero_mul, mul_zero]
  compute_degree

theorem zero_middle (hm : 2 ≤ m) (ht : t.natDegree = m)
    (h : Ladder (axis (C x) t) (even6 a l (C x)) (even4 a b l u (C x)) (even2 a b l u (C x))
      (even0 a b d l u e (C x)) U V W)
    (hz : even6 a l (C x) = 0) : even4 a b l u (C x) = 0 := by
  have hu := diagonal_zero (r := 7) (by decide) (h.top.trans hz)
  have hv := h.next
  rw [hu, mul_zero, mul_zero, add_zero] at hv
  have hd := diagonal_degree (r := 9) (by decide) V
  rw [hv] at hd
  have hA := axis_degree hm (p := C x) (by simp) ht
  by_contra h₄
  have hv₀ : V ≠ 0 := fun h' => h₄ (by rw [← hv, h']; simp [diagonal])
  have hmin : 2 ≤ V.natDegree := by
    rw [← hd]
    exact (natDegree_X_pow (R := K) 2).symm.le.trans
      (natDegree_le_of_dvd (dvd_mul_right _ _) h₄)
  have h₂ := even2_bound a b l u (C x)
  have h₀ := even0_bound a b d l u e (C x)
  rw [natDegree_C] at h₂ h₀
  apply h.obstruction (by omega) hv₀ _ (by omega)
  by_cases hb : b = 0
  · rw [hb]
    have := second_small a l u x
    omega
  have := fourth_degree a l u x hb
  omega

theorem last_constants (ha : a ≠ 0) (hrel : 4*l = 7*x) (h₄ : even4 a b l u (C x) = 0) :
    b = 0 ∧ x = 0 ∧ l = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have := fourth_degree a l u x hb
    rw [h₄, natDegree_zero] at this
    contradiction
  have hh := (mul_eq_zero.mp h₄).resolve_left (pow_ne_zero 2 X_ne_zero)
  have hc := congrArg (constantCoeff : K[X] →+* K) hh
  simp [← map_pow] at hc
  have hz : 35 * a * x ^ 3 = 0 := by
    linear_combination 4 * hc - (a * (-20 * l * x + 25 * x ^ 2)) * hrel
  have hx := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) ha))
  rw [hx, mul_zero] at hrel
  exact ⟨hb, hx, (mul_eq_zero.mp hrel).resolve_left (by norm_num)⟩

theorem Balance.impossible {p : K[X]} {g : ℤ → K[X]}
    (h : Balance p t g a b d e l u)
    (hm : 2 ≤ m) (hp : 2 * p.natDegree ≤ m) (ht : t.natDegree = m)
    (ha : a ≠ 0) (he : e ≠ 0) : False := by
  have hh := h.ladder
  have hz := zero_high ha hm hp ht hh
  obtain ⟨y,rfl,hrel⟩ := elim_high ha hz
  have h₄ := zero_middle hm ht hh hz
  obtain ⟨rfl,rfl,rfl⟩ := last_constants ha hrel h₄
  have hu := diagonal_zero (r := 7) (by decide) (hh.top.trans hz)
  have hv := hh.next
  rw [hu, mul_zero, mul_zero, add_zero, h₄] at hv
  have hv' := diagonal_zero (r := 9) (by decide) hv
  have hw := hh.lower
  rw [hv', mul_zero, mul_zero, add_zero] at hw
  have hw' := diagonal_zero (r := 11) (by decide) (hw.trans (by simp [even2]))
  have h₀ := hh.last
  rw [hw', mul_zero, neg_zero] at h₀
  have hn : (2 * (X : K[X])) ^ 7 * C e ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) X_ne_zero)) (C_ne_zero.mpr he)
  exact hn (by simpa [even0] using h₀.symm)

theorem Reduced.impossible {P Q : TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY K}
    (h : Reduced m P Q a b d e l u) (hm : 2 ≤ m) (he : Even m) : False := by
  obtain ⟨_, _, _, _, _, h', hx⟩ := h.normalize
  exact (h'.balance hx).impossible hm (h'.p_degree he) h'.t_degree h'.ha h'.he

end
end TruthMines.JacobianF11
