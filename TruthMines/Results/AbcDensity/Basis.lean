module

public import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples

/-!
# An integral basis with controlled side lengths

The three divisibility conditions for x, y and −x−y have index abc.
We work directly with the determinant. Among pairs with that determinant
in absolute value minimize the sup norm of the first vector. Reducing
the second vector in a largest coordinate gives a product bound of 2abc.
-/

@[expose] public section

namespace TruthMines.Results.AbcDensity

abbrev Point := ℤ × ℤ

def det (u v : Point) : ℤ := u.1 * v.2 - u.2 * v.1

def height (u : Point) : ℕ := max u.1.natAbs u.2.natAbs

lemma height_cast (u : Point) : (height u : ℤ) = max |u.1| |u.2| := by
  simp only [height, Nat.cast_max, Int.natCast_natAbs]

lemma det_flip (u v : Point) : |det v u| = |det u v| := by
  rw [show det v u = -det u v by unfold det; ring, abs_neg]

lemma height_pos {u v : Point} (h : 0 < |det u v|) : 0 < height u := by
  by_contra! hh
  have hx : u.1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((le_max_left ..).trans hh))
  have hy : u.2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((le_max_right ..).trans hh))
  simp [det, hx, hy] at h

private lemma round_multiple (x d : ℤ) (hd : d ≠ 0) : ∃ k : ℤ, 2 * |x - k * d| ≤ |d| := by
  have hlo := Int.emod_nonneg x hd
  have hhi := Int.emod_lt_abs x hd
  have h : x - x / d * d = x % d := by linarith [Int.emod_add_mul_ediv x d]
  by_cases hs : 2 * (x % d) ≤ |d|
  · exact ⟨x / d, by rw [h, abs_of_nonneg hlo]; exact hs⟩
  rcases lt_or_gt_of_ne hd with hd | hd
  · refine ⟨x / d - 1, ?_⟩
    rw [sub_mul, one_mul]
    rw [abs_of_neg hd] at hhi hs ⊢
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨x / d + 1, ?_⟩
    rw [add_mul, one_mul]
    rw [abs_of_pos hd] at hhi hs ⊢
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma reduced_area {x y z w : ℤ} (hx : 0 < |x|) (hy : |y| ≤ |x|)
    (hz : 2 * |z| ≤ |x|) (hw : |x| ≤ max |z| |w|) :
    max |x| |y| * max |z| |w| ≤ 2 * |x*w - y*z| := by
  have h : |x| ≤ |w| := by rcases le_max_iff.mp hw with hh | hh <;> linarith
  have h' : |z| ≤ |w| := by linarith
  rw [max_eq_left hy, max_eq_right h']
  have hl := abs_sub_abs_le_abs_sub (x*w) (y*z)
  rw [abs_mul, abs_mul] at hl
  nlinarith only [hl, mul_le_mul hy (show 2 * |z| ≤ |w| by linarith)
    (by positivity) hx.le]

structure Level where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  ab : Nat.Coprime a b
  bc : Nat.Coprime b c
  ca : Nat.Coprime c a

namespace Level

def index (M : Level) := M.a * M.b * M.c

lemma index_pos (M : Level) : 0 < M.index := Nat.mul_pos (Nat.mul_pos M.ha M.hb) M.hc

def On (M : Level) (u : Point) : Prop :=
  (M.a : ℤ) ∣ u.1 ∧ (M.b : ℤ) ∣ u.2 ∧ (M.c : ℤ) ∣ -(u.1 + u.2)

def Basis (M : Level) (u v : Point) : Prop :=
  M.On u ∧ M.On v ∧ |det u v| = M.index

variable {M : Level} {u v : Point}

lemma Basis.flip (h : M.Basis u v) : M.Basis v u := ⟨h.2.1,h.1,(det_flip _ _).trans h.2.2⟩

lemma Basis.pos (h : M.Basis u v) : 0 < height u :=
  height_pos (by rw [h.2.2]; exact_mod_cast M.index_pos)

lemma Basis.shear (h : M.Basis u v) (k : ℤ) :
    M.Basis u (v.1 - k*u.1, v.2 - k*u.2) := by
  refine ⟨h.1, ⟨dvd_sub h.2.1.1 (dvd_mul_of_dvd_right h.1.1 _),
    dvd_sub h.2.1.2.1 (dvd_mul_of_dvd_right h.1.2.1 _), ?_⟩, ?_⟩
  · convert dvd_sub h.2.1.2.2 (dvd_mul_of_dvd_right h.1.2.2 k) using 1
    dsimp; ring
  · convert h.2.2 using 2; unfold det; dsimp; ring

lemma basis_exists (M : Level) : ∃ u v, M.Basis u v := by
  obtain ⟨r,s,h⟩ := M.bc.isCoprime
  refine ⟨(M.a, -M.a * r * M.b), (0, (M.b:ℤ)*M.c),
    ⟨dvd_refl _, dvd_mul_left _ _, ?_⟩, ⟨dvd_zero _, dvd_mul_right _ _, ?_⟩, ?_⟩
  · exact ⟨-(M.a:ℤ)*s, by dsimp; linear_combination (M.a:ℤ) * h⟩
  · dsimp; rw [zero_add]; exact dvd_neg.mpr (dvd_mul_left _ _)
  · simp [det, index, mul_assoc]

private lemma reduce_pair (h : M.Basis u v) (hm : ∀ p q, M.Basis p q → height u ≤ height p) :
    ∃ w, M.Basis u w ∧ height u ≤ height w ∧ height u * height w ≤ 2 * M.index := by
  have hp : 0 < (height u : ℤ) := by exact_mod_cast h.pos
  rw [height_cast] at hp
  rcases le_total |u.2| |u.1| with hl | hl
  · rw [max_eq_left hl] at hp
    obtain ⟨k,hk⟩ := round_multiple v.1 u.1 (abs_pos.mp hp)
    let w : Point := (v.1-k*u.1, v.2-k*u.2)
    have hw : M.Basis u w := h.shear k
    have hm' := hm _ _ hw.flip
    refine ⟨w, hw, hm', ?_⟩
    have hh : (height u : ℤ) ≤ height w := by exact_mod_cast hm'
    rw [height_cast, height_cast, max_eq_left hl] at hh
    have hd := reduced_area hp hl (z := w.1) hk hh
    change max _ _ * max _ _ ≤ 2 * |det u w| at hd
    rw [hw.2.2, ← height_cast, ← height_cast] at hd
    exact_mod_cast hd
  · rw [max_eq_right hl] at hp
    obtain ⟨k,hk⟩ := round_multiple v.2 u.2 (abs_pos.mp hp)
    let w : Point := (v.1-k*u.1, v.2-k*u.2)
    have hw : M.Basis u w := h.shear k
    have hm' := hm _ _ hw.flip
    refine ⟨w, hw, hm', ?_⟩
    have hh : (height u : ℤ) ≤ height w := by exact_mod_cast hm'
    rw [height_cast, height_cast, max_eq_right hl, max_comm |w.1|] at hh
    have hd := reduced_area hp hl (z := w.2) hk hh
    rw [max_comm |u.2|, max_comm |w.2|, abs_sub_comm (u.2 * w.1) (u.1 * w.2)] at hd
    change max _ _ * max _ _ ≤ 2 * |det u w| at hd
    rw [hw.2.2, ← height_cast, ← height_cast] at hd
    exact_mod_cast hd

theorem short_basis (M : Level) :
    ∃ u v, M.Basis u v ∧ height u ≤ height v ∧ height u * height v ≤ 2 * M.index := by
  classical
  have h : ∃ n : ℕ, ∃ u v, M.Basis u v ∧ height u = n := by
    obtain ⟨u,v,h⟩ := basis_exists M
    exact ⟨_,u,v,h,rfl⟩
  obtain ⟨u,v,hb,hu⟩ := Nat.find_spec h
  exact ⟨u, reduce_pair hb (fun p q hp => hu.trans_le (Nat.find_min' h ⟨p,q,hp,rfl⟩))⟩

end Level
end TruthMines.Results.AbcDensity
