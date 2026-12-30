module

public import TruthMines.Results.JacobianF11.FirstWall
public import TruthMines.Results.JacobianF11.Incident
public import TruthMines.Results.JacobianF11.Shear


/-!
# Removing poles of the first chart

Finitely many translations of the second variable suffice. Each preserves the initial
weight and can only lower the second degree. In particular no Laurent term is
discarded by polynomial truncation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {m n : ℕ} {P Q : LaurentPolyY K} {a b c t : K} {r s k : ℤ}

/-- A slope strictly between two consecutive integers is nonintegral. -/
theorem no_integer_between (hr : 0 < r) (hl : k * r < s) (hu : s < (k + 1) * r) :
    ¬r ∣ s := by
  rintro ⟨w, rfl⟩
  rw [mul_comm k r] at hl
  rw [mul_comm (k + 1) r] at hu
  have := lt_of_mul_lt_mul_left hl hr.le
  have := lt_of_mul_lt_mul_left hu hr.le
  omega

/-- Fixed-weight data of the first chart. Here the variables are v and z. -/
structure Pole (m n : ℕ) (P Q : LaurentPolyY K) (a b c t : K) : Prop where
  seed : Seed m n 2 1 P Q (initial t) a b
  ht : t ≠ 0
  hc : c ≠ 0
  jp : laurentBracket P Q = monom 1 0 c
  zP : Bound 0 1 (m * 7) P
  zQ : Bound 0 1 (n * 7) Q

theorem Pole.shear (h : Pole m n P Q a b c t) (hk : 0 ≤ k) (u : K) :
    Pole m n (shearAut k u P) (shearAut k u Q) a b c t := by
  have hs : 2 * (-k) < 1 := by omega
  have hj : laurentBracket (shearAut k u P) (shearAut k u Q) = monom 1 0 c := by
    rw [laurentBracket_shearAut, h.jp, shearAut_monom, pow_zero, mul_one]
  refine ⟨⟨h.seed.idx, h.seed.hr, h.seed.ha, h.seed.hb, h.seed.hf, h.seed.prim,
    h.seed.bp.shear hs.le u, h.seed.bq.shear hs.le u, ?_,
    (h.seed.bp.strict_shear hs u).trans h.seed.fp,
    (h.seed.bq.strict_shear hs u).trans h.seed.fq⟩,
    h.ht, h.hc, hj, h.zP.shear (by simp) u, h.zQ.shear (by simp) u⟩
  rw [hj]
  exact bound_xterm 2 1 1 c

theorem tip_of_initial (ha : a ≠ 0) (fp : face 2 1 (m * 7) P = Polynomial.C a * initial t ^ m) :
    Tip ((m : ℤ) * 0) (m * 7) P := by
  have hw : 2 * ((m : ℤ) * 0) + 1 * (↑(m * 7 : ℕ) : ℤ) = m * 7 := by omega
  unfold Tip
  rw [← coeff_face (by decide : (2 : ℤ) ≠ 0) hw, fp, Polynomial.coeff_C_mul,
    ← initial_degree t, Polynomial.coeff_pow_mul_natDegree]
  exact mul_ne_zero ha (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (initial_ne t)))

variable [CharZero K]

theorem Pole.single (h : Pole m n P Q a b c t) (hr : r < 0) (hs : 0 < s)
    (hp : Bound r s (m * (r * 0 + s * 7)) P)
    (hq : Bound r s (n * (r * 0 + s * 7)) Q) :
    Single r s (r * 0 + s * 7) 7 m n P Q := by
  have hw : r * 0 + s * 7 = 7 * s := by ring
  rw [hw] at hp hq ⊢
  have hv : Visible r s (7 * s) 7 m n P Q := by
    apply visible hr.ne (I := 0) (by push_cast; ring) hp hq
      (tip_of_initial h.seed.ha h.seed.fp) (tip_of_initial h.seed.hb h.seed.fq)
    intro i j hi _
    have hh := h.zP _ hi
    simp [weight] at hh
    omega
  apply hv.seventh h.seed h.ht h.hc _ hr hs
  · rw [h.jp]
    simpa using bound_xterm r s 1 c
  rw [h.jp]
  simpa using face_xterm 2 1 1 c

theorem Pole.next (h : Pole m n P Q a b c t) (hk : 0 ≤ k)
    (p : Corner (-1) (k+1) ((m : ℤ) * 0) (m * 7) P)
    (q : Corner (-1) (k+1) ((n : ℤ) * 0) (n * 7) Q) :
    Bound (-1) k (m * ((-1) * 0 + k * 7)) P ∧
    Bound (-1) k (n * ((-1) * 0 + k * 7)) Q := by
  have hm := h.seed.idx.lower
  have ht := advance (r₁ := -1) (s₁ := k) p q (by omega) (by
    intro u v hu hv r s er es hp hq
    have hr : r < 0 := by linarith
    have hl : k * (-r) < s := by rw [er, es]; linarith
    have hh : s < (k + 1) * (-r) := by rw [er, es]; linarith
    have hs : 0 < s := lt_of_le_of_lt (mul_nonneg hk (by omega)) hl
    refine ⟨hr.ne, ?_, ?_⟩
    · rw [← neg_dvd]
      exact no_integer_between (by omega) hl hh
    · norm_num at hp hq ⊢
      simpa only [Nat.cast_ofNat, mul_zero, zero_add] using
        h.single hr hs (by simpa using hp) (by simpa using hq))
  simpa only [Nat.cast_ofNat] using ht

theorem Pole.cut (h : Pole m n P Q a b c t) (hk : 0 < k)
    (p : Bound (-1) k (m * ((-1) * 0 + k * 7)) P)
    (q : Bound (-1) k (n * ((-1) * 0 + k * 7)) Q) :
    ∃ P' Q' : LaurentPolyY K, Pole m n P' Q' a b c t ∧
      Bound (-1) (k-1) (m * ((-1) * 0 + (k-1) * 7)) P' ∧
      Bound (-1) (k-1) (n * ((-1) * 0 + (k-1) * 7)) Q' := by
  have hv : Single (-1) k ((-1) * 0 + k * (↑(7 : ℕ) : ℤ)) 7 m n P Q :=
    by simpa only [Nat.cast_ofNat] using h.single (by decide) hk p q
  obtain ⟨u, hp, hq⟩ := hv.cut (I := 0) (k := k) (by decide) (by ring)
    (by simpa only [Nat.cast_ofNat] using p) (by simpa only [Nat.cast_ofNat] using q)
  exact ⟨_, _, h.shear hk.le u, (h.shear hk.le u).next (k := k-1) (by omega)
    (by simpa using hp) (by simpa using hq)⟩


/-- A finite Laurent support can have poles of arbitrary order off the top row.
Their largest absolute exponent is enough for the starting slope. -/
def height (P : LaurentPolyY K) : ℕ := P.coeff.support.sup fun p => p.1.natAbs

omit [CharZero K] in
theorem initial_slope (h : Bound 0 1 (m*7) P)
    (ht : ∀ i, (i, m*7) ∈ P.coeff.support → 0 ≤ i)
    {l : ℕ} (hl : height P ≤ l) : Bound (-1) l (m * ((-1) * 0 + (l : ℤ) * 7)) P := by
  rintro ⟨i,j⟩ hp
  have hi : i.natAbs ≤ height P := Finset.le_sup (f := fun p : ℤ × ℕ => p.1.natAbs) hp
  have hj := h _ hp
  simp only [weight, mul_zero, zero_mul, zero_add, one_mul, neg_mul] at hj ⊢
  by_cases he : j = m*7
  · subst j
    have := ht i hp
    push_cast; linarith
  have hlt : (j : ℤ) + 1 ≤ (m : ℤ)*7 := by omega
  linarith [mul_le_mul_of_nonneg_left hlt (Int.natCast_nonneg l),
    show -i ≤ (l : ℤ) by omega]

theorem Pole.clear_from (l : ℕ) (h : Pole m n P Q a b c t)
    (hp : Bound (-1) l (m * ((-1) * 0 + (l : ℤ) * 7)) P)
    (hq : Bound (-1) l (n * ((-1) * 0 + (l : ℤ) * 7)) Q) :
    ∃ P' Q' : LaurentPolyY K, Pole m n P' Q' a b c t ∧
      IsPolynomialSupport P' ∧ IsPolynomialSupport Q' := by
  induction l generalizing P Q with
  | zero =>
    exact ⟨P, Q, h, fun p h' => by simpa [weight] using hp p h',
      fun p h' => by simpa [weight] using hq p h'⟩
  | succ l ih =>
    obtain ⟨_, _, h', p, q⟩ := h.cut (k := (↑(l + 1 : ℕ) : ℤ)) (by omega) hp hq
    exact ih h' (by simpa only [Nat.cast_succ, add_sub_cancel_right] using p)
      (by simpa only [Nat.cast_succ, add_sub_cancel_right] using q)

theorem Pole.clear (h : Pole m n P Q a b c t)
    (hp : ∀ i, (i,m*7) ∈ P.coeff.support → 0 ≤ i)
    (hq : ∀ i, (i,n*7) ∈ Q.coeff.support → 0 ≤ i) :
    ∃ P' Q' : LaurentPolyY K, Pole m n P' Q' a b c t ∧
      IsPolynomialSupport P' ∧ IsPolynomialSupport Q' :=
  h.clear_from (max (height P) (height Q)) (initial_slope h.zP hp (le_max_left _ _))
    (initial_slope h.zQ hq (le_max_right _ _))

end
end TruthMines.JacobianF11
