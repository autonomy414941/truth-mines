module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pigeonhole
public import TruthMines.Results.BinaryCubicCampana.Model

/-!
# Symmetric ternary conics, Cassels isotropic seed reduction, and stereographic reflection

Using explicit `3`-vectors `Vec3 R` and `6`-parameter symmetric matrices `Sym3 R`:
1. `exists_small_isotropic`: if `M : Sym3 ℤ` (`M.det ≠ 0`) admits a nonzero integer zero
   `M.quad z = 0`, then `3D` Dirichlet simultaneous approximation and isotropic reflection
   produce a primitive zero `p` (`p ≠ 0`, `p.gcd = 1`) with `‖p‖_∞ ≤ 21 * M.matL1`.
2. `Slot`, `planeVec`, `paramRaw`: choosing a nonzero coordinate slot `i₀ : Slot` of `p`,
   stereographic reflection across the transverse coordinate plane parameterizes every projective
   rational point on `M.quad z = 0` without basepoints over any characteristic-zero integral
   domain, with exact `2`-to-`1` antipodal fibers `(s, t) ↔ (-s, -t)` on coprime integer pairs.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace BinaryCubicCampana

/-- Explicit `3`-coordinate vector over `R`. -/
@[ext]
structure Vec3 (R : Type*) where
  x : R
  y : R
  z : R
deriving DecidableEq

namespace Vec3

instance {R : Type*} [Zero R] : Zero (Vec3 R) := ⟨⟨0, 0, 0⟩⟩

@[simp] lemma zero_x {R : Type*} [Zero R] : (0 : Vec3 R).x = 0 := rfl
@[simp] lemma zero_y {R : Type*} [Zero R] : (0 : Vec3 R).y = 0 := rfl
@[simp] lemma zero_z {R : Type*} [Zero R] : (0 : Vec3 R).z = 0 := rfl

def map {R S : Type*} (f : R → S) (v : Vec3 R) : Vec3 S :=
  ⟨f v.x, f v.y, f v.z⟩

def smul {R : Type*} [Mul R] (c : R) (v : Vec3 R) : Vec3 R :=
  ⟨c * v.x, c * v.y, c * v.z⟩

def add {R : Type*} [Add R] (u v : Vec3 R) : Vec3 R :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def lin {R : Type*} [CommRing R] (a b : R) (u v : Vec3 R) : Vec3 R :=
  ⟨a * u.x + b * v.x, a * u.y + b * v.y, a * u.z + b * v.z⟩

def cross {R : Type*} [CommRing R] (u v : Vec3 R) : Vec3 R :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def euclSq (v : Vec3 ℤ) : ℕ :=
  v.x.natAbs ^ 2 + v.y.natAbs ^ 2 + v.z.natAbs ^ 2

def gcd (v : Vec3 ℤ) : ℕ :=
  Nat.gcd v.x.natAbs (Nat.gcd v.y.natAbs v.z.natAbs)

def maxAbs (v : Vec3 ℤ) : ℕ :=
  max v.x.natAbs (max v.y.natAbs v.z.natAbs)

lemma euclSq_pos_of_ne_zero {v : Vec3 ℤ} (hv : v ≠ 0) : 0 < v.euclSq := by
  by_contra h
  have h0 : v.euclSq = 0 := Nat.eq_zero_of_not_pos h
  unfold euclSq at h0
  have hx : v.x.natAbs = 0 := by nlinarith
  have hy : v.y.natAbs = 0 := by nlinarith
  have hz : v.z.natAbs = 0 := by nlinarith
  exact hv (Vec3.ext (Int.natAbs_eq_zero.mp hx)
    (Int.natAbs_eq_zero.mp hy) (Int.natAbs_eq_zero.mp hz))

end Vec3

/-- Coordinate slot index for `Vec3`. -/
inductive Slot
  | x
  | y
  | z
deriving DecidableEq

namespace Vec3

def coord {R : Type*} (v : Vec3 R) : Slot → R
  | .x => v.x
  | .y => v.y
  | .z => v.z

/-- Dominant coordinate slot attaining `v.maxAbs`. -/
def domSlot (v : Vec3 ℤ) : Slot :=
  if v.y.natAbs ≤ v.x.natAbs ∧ v.z.natAbs ≤ v.x.natAbs then .x
  else if v.z.natAbs ≤ v.y.natAbs then .y
  else .z

lemma maxAbs_eq_domSlot (v : Vec3 ℤ) : (v.coord v.domSlot).natAbs = v.maxAbs := by
  unfold domSlot maxAbs
  split_ifs <;> simp [coord] <;> omega

/-- Canonical nonzero coordinate slot of `v ≠ 0`. -/
def nzSlot (v : Vec3 ℤ) : Slot :=
  if v.x ≠ 0 then .x else if v.y ≠ 0 then .y else .z

lemma coord_nzSlot_ne_zero {v : Vec3 ℤ} (hv : v ≠ 0) : v.coord v.nzSlot ≠ 0 := by
  unfold nzSlot coord
  split_ifs with hx hy
  · exact hx
  · exact hy
  · push Not at hx hy
    intro hz
    exact hv (Vec3.ext hx hy hz)

end Vec3

/-- Symmetric `3 × 3` matrix over `R` given by its `6` upper-triangular entries. -/
@[ext]
structure Sym3 (R : Type*) where
  m00 : R
  m01 : R
  m02 : R
  m11 : R
  m12 : R
  m22 : R
deriving DecidableEq

namespace Sym3

def map {R S : Type*} (f : R → S) (M : Sym3 R) : Sym3 S :=
  ⟨f M.m00, f M.m01, f M.m02, f M.m11, f M.m12, f M.m22⟩

def det {R : Type*} [CommRing R] (M : Sym3 R) : R :=
  M.m00 * (M.m11 * M.m22 - M.m12 ^ 2) -
    M.m01 * (M.m01 * M.m22 - M.m12 * M.m02) +
    M.m02 * (M.m01 * M.m12 - M.m11 * M.m02)

def mulVec {R : Type*} [CommRing R] (M : Sym3 R) (v : Vec3 R) : Vec3 R :=
  ⟨M.m00 * v.x + M.m01 * v.y + M.m02 * v.z,
   M.m01 * v.x + M.m11 * v.y + M.m12 * v.z,
   M.m02 * v.x + M.m12 * v.y + M.m22 * v.z⟩

def quad {R : Type*} [CommRing R] (M : Sym3 R) (v : Vec3 R) : R :=
  M.m00 * v.x ^ 2 + M.m11 * v.y ^ 2 + M.m22 * v.z ^ 2 +
    2 * M.m01 * v.x * v.y + 2 * M.m02 * v.x * v.z + 2 * M.m12 * v.y * v.z

def bilin {R : Type*} [CommRing R] (M : Sym3 R) (u v : Vec3 R) : R :=
  u.x * (M.mulVec v).x + u.y * (M.mulVec v).y + u.z * (M.mulVec v).z

def reflect {R : Type*} [CommRing R] (M : Sym3 R) (p q : Vec3 R) : Vec3 R :=
  Vec3.lin (M.quad q) (-2 * M.bilin p q) p q

def matL1 (M : Sym3 ℤ) : ℕ :=
  M.m00.natAbs + 2 * M.m01.natAbs + 2 * M.m02.natAbs +
    M.m11.natAbs + 2 * M.m12.natAbs + M.m22.natAbs

lemma matL1_pos {M : Sym3 ℤ} (hdet : M.det ≠ 0) : 0 < M.matL1 := by
  by_contra h
  have h0 : M.matL1 = 0 := Nat.eq_zero_of_not_pos h
  unfold matL1 at h0
  have e00 : M.m00 = 0 := Int.natAbs_eq_zero.mp (by omega)
  have e01 : M.m01 = 0 := Int.natAbs_eq_zero.mp (by omega)
  have e02 : M.m02 = 0 := Int.natAbs_eq_zero.mp (by omega)
  exact hdet (by simp [det, e00, e01, e02])

lemma quad_smul {R : Type*} [CommRing R] (M : Sym3 R) (c : R) (v : Vec3 R) :
    M.quad (v.smul c) = c ^ 2 * M.quad v := by
  dsimp [quad, Vec3.smul]; ring

lemma quad_lin {R : Type*} [CommRing R] (M : Sym3 R) (a b : R) (u v : Vec3 R) :
    M.quad (Vec3.lin a b u v) =
      a ^ 2 * M.quad u + 2 * a * b * M.bilin u v + b ^ 2 * M.quad v := by
  dsimp [quad, bilin, mulVec, Vec3.lin]; ring

lemma bilin_lin_right {R : Type*} [CommRing R] (M : Sym3 R) (a b : R) (p u v : Vec3 R) :
    M.bilin p (Vec3.lin a b u v) = a * M.bilin p u + b * M.bilin p v := by
  dsimp [bilin, mulVec, Vec3.lin]; ring

lemma quad_reflect {R : Type*} [CommRing R] (M : Sym3 R) {p : Vec3 R}
    (hp : M.quad p = 0) (q : Vec3 R) :
    M.quad (M.reflect p q) = 0 := by
  rw [reflect, quad_lin, hp]
  ring

lemma reflect_add_smul {R : Type*} [CommRing R] (M : Sym3 R) {p : Vec3 R}
    (hp : M.quad p = 0) (c : R) (w : Vec3 R) :
    M.reflect p ((p.smul c).add w) = M.reflect p w := by
  have heq : (p.smul c).add w = Vec3.lin c 1 p w := by ext <;> simp [Vec3.smul, Vec3.add, Vec3.lin]
  have hb0 : M.bilin p p = 0 := by
    have : M.bilin p p = M.quad p := by dsimp [bilin, mulVec, quad]; ring
    rw [this, hp]
  rw [heq, reflect, quad_lin, bilin_lin_right, hp, hb0]
  ext <;> dsimp [reflect, Vec3.lin] <;> ring

private lemma mulVec_cross_mulVec {R : Type*} [CommRing R] (M : Sym3 R) (p q : Vec3 R) :
    M.mulVec (Vec3.cross (M.mulVec p) (M.mulVec q)) = (Vec3.cross p q).smul M.det := by
  ext <;> dsimp [mulVec, Vec3.cross, Vec3.smul, det] <;> ring

private lemma cross_mul_cross_mulVec_zero {R : Type*} [CommRing R] (M : Sym3 R)
    {p q : Vec3 R} (hp : M.quad p = 0) (hq : M.quad q = 0) (hb : M.bilin p q = 0) :
    let n := Vec3.cross p q
    let w := Vec3.cross (M.mulVec p) (M.mulVec q)
    (n.x * w.x = 0 ∧ n.x * w.y = 0 ∧ n.x * w.z = 0) ∧
    (n.y * w.x = 0 ∧ n.y * w.y = 0 ∧ n.y * w.z = 0) ∧
    (n.z * w.x = 0 ∧ n.z * w.y = 0 ∧ n.z * w.z = 0) := by
  let u := M.mulVec p
  let v := M.mulVec q
  have hid : ∀ (e1 e2 e3 f1 f2 f3 : R),
      (e1 * (p.y * q.z - p.z * q.y) + e2 * (p.z * q.x - p.x * q.z) +
        e3 * (p.x * q.y - p.y * q.x)) *
      (f1 * (u.y * v.z - u.z * v.y) + f2 * (u.z * v.x - u.x * v.z) +
        f3 * (u.x * v.y - u.y * v.x)) =
      M.quad p * ((M.quad q) * (e1 * f1 + e2 * f2 + e3 * f3) -
        (f1 * q.x + f2 * q.y + f3 * q.z) * (e1 * v.x + e2 * v.y + e3 * v.z)) -
      M.bilin p q * (M.bilin p q * (e1 * f1 + e2 * f2 + e3 * f3) -
        (f1 * q.x + f2 * q.y + f3 * q.z) * (e1 * u.x + e2 * u.y + e3 * u.z)) +
      (f1 * p.x + f2 * p.y + f3 * p.z) *
        (M.bilin p q * (e1 * v.x + e2 * v.y + e3 * v.z) -
          M.quad q * (e1 * u.x + e2 * u.y + e3 * u.z)) := by
    intros; dsimp [u, v, mulVec, quad, bilin]; ring
  have hz : ∀ (e1 e2 e3 f1 f2 f3 : R),
      (e1 * (p.y * q.z - p.z * q.y) + e2 * (p.z * q.x - p.x * q.z) +
        e3 * (p.x * q.y - p.y * q.x)) *
      (f1 * (u.y * v.z - u.z * v.y) + f2 * (u.z * v.x - u.x * v.z) +
        f3 * (u.x * v.y - u.y * v.x)) = 0 := by
    intro e1 e2 e3 f1 f2 f3
    rw [hid e1 e2 e3 f1 f2 f3, hp, hq, hb]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa [Vec3.cross, u, v] using hz 1 0 0 1 0 0
  · simpa [Vec3.cross, u, v] using hz 1 0 0 0 1 0
  · simpa [Vec3.cross, u, v] using hz 1 0 0 0 0 1
  · simpa [Vec3.cross, u, v] using hz 0 1 0 1 0 0
  · simpa [Vec3.cross, u, v] using hz 0 1 0 0 1 0
  · simpa [Vec3.cross, u, v] using hz 0 1 0 0 0 1
  · simpa [Vec3.cross, u, v] using hz 0 0 1 1 0 0
  · simpa [Vec3.cross, u, v] using hz 0 0 1 0 1 0
  · simpa [Vec3.cross, u, v] using hz 0 0 1 0 0 1

/-- Non-collinear reflections of an isotropic vector on a nonsingular ternary quadric never vanish. -/
theorem reflect_ne_zero_of_cross_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {M : Sym3 R} (hdet : M.det ≠ 0) {p q : Vec3 R}
    (hp : M.quad p = 0) (hnc : Vec3.cross p q ≠ 0) :
    M.reflect p q ≠ 0 := by
  intro hrefl
  have hx : M.quad q * p.x - 2 * M.bilin p q * q.x = 0 := by
    simpa [reflect, Vec3.lin, sub_eq_add_neg, mul_assoc] using congrArg Vec3.x hrefl
  have hy : M.quad q * p.y - 2 * M.bilin p q * q.y = 0 := by
    simpa [reflect, Vec3.lin, sub_eq_add_neg, mul_assoc] using congrArg Vec3.y hrefl
  have hz : M.quad q * p.z - 2 * M.bilin p q * q.z = 0 := by
    simpa [reflect, Vec3.lin, sub_eq_add_neg, mul_assoc] using congrArg Vec3.z hrefl
  let n := Vec3.cross p q
  have hnc_or : n.x ≠ 0 ∨ n.y ≠ 0 ∨ n.z ≠ 0 := by
    by_contra! hh; exact hnc (Vec3.ext hh.1 hh.2.1 hh.2.2)
  have hQq : M.quad q = 0 := by
    have e1 : M.quad q * n.x =
        (M.quad q * p.y - 2 * M.bilin p q * q.y) * q.z -
          (M.quad q * p.z - 2 * M.bilin p q * q.z) * q.y := by dsimp [n, Vec3.cross]; ring
    have e2 : M.quad q * n.y =
        (M.quad q * p.z - 2 * M.bilin p q * q.z) * q.x -
          (M.quad q * p.x - 2 * M.bilin p q * q.x) * q.z := by dsimp [n, Vec3.cross]; ring
    have e3 : M.quad q * n.z =
        (M.quad q * p.x - 2 * M.bilin p q * q.x) * q.y -
          (M.quad q * p.y - 2 * M.bilin p q * q.y) * q.x := by dsimp [n, Vec3.cross]; ring
    rw [hy, hz, zero_mul, zero_mul, sub_self] at e1
    rw [hz, hx, zero_mul, zero_mul, sub_self] at e2
    rw [hx, hy, zero_mul, zero_mul, sub_self] at e3
    rcases hnc_or with hnx | hny | hnz
    · exact (mul_eq_zero.mp e1).resolve_right hnx
    · exact (mul_eq_zero.mp e2).resolve_right hny
    · exact (mul_eq_zero.mp e3).resolve_right hnz
  have hBpq : M.bilin p q = 0 := by
    have e1 : -(2 * M.bilin p q * n.x) =
        (M.quad q * p.z - 2 * M.bilin p q * q.z) * p.y -
          (M.quad q * p.y - 2 * M.bilin p q * q.y) * p.z := by dsimp [n, Vec3.cross]; ring
    have e2 : -(2 * M.bilin p q * n.y) =
        (M.quad q * p.x - 2 * M.bilin p q * q.x) * p.z -
          (M.quad q * p.z - 2 * M.bilin p q * q.z) * p.x := by dsimp [n, Vec3.cross]; ring
    have e3 : -(2 * M.bilin p q * n.z) =
        (M.quad q * p.y - 2 * M.bilin p q * q.y) * p.x -
          (M.quad q * p.x - 2 * M.bilin p q * q.x) * p.y := by dsimp [n, Vec3.cross]; ring
    rw [hz, hy, zero_mul, zero_mul, sub_self, neg_eq_zero] at e1
    rw [hx, hz, zero_mul, zero_mul, sub_self, neg_eq_zero] at e2
    rw [hy, hx, zero_mul, zero_mul, sub_self, neg_eq_zero] at e3
    have h2B : 2 * M.bilin p q = 0 := by
      rcases hnc_or with hnx | hny | hnz
      · exact (mul_eq_zero.mp e1).resolve_right hnx
      · exact (mul_eq_zero.mp e2).resolve_right hny
      · exact (mul_eq_zero.mp e3).resolve_right hnz
    exact (mul_eq_zero.mp h2B).resolve_left two_ne_zero
  let w := Vec3.cross (M.mulVec p) (M.mulVec q)
  have hprod := cross_mul_cross_mulVec_zero M hp hQq hBpq
  have hw_zero : w = 0 := by
    rcases hnc_or with hnx | hny | hnz
    · exact Vec3.ext ((mul_eq_zero.mp hprod.1.1).resolve_left hnx)
        ((mul_eq_zero.mp hprod.1.2.1).resolve_left hnx)
        ((mul_eq_zero.mp hprod.1.2.2).resolve_left hnx)
    · exact Vec3.ext ((mul_eq_zero.mp hprod.2.1.1).resolve_left hny)
        ((mul_eq_zero.mp hprod.2.1.2.1).resolve_left hny)
        ((mul_eq_zero.mp hprod.2.1.2.2).resolve_left hny)
    · exact Vec3.ext ((mul_eq_zero.mp hprod.2.2.1).resolve_left hnz)
        ((mul_eq_zero.mp hprod.2.2.2.1).resolve_left hnz)
        ((mul_eq_zero.mp hprod.2.2.2.2).resolve_left hnz)
  have hMw := mulVec_cross_mulVec M p q
  change M.mulVec w = n.smul M.det at hMw
  rw [hw_zero] at hMw
  have hMw0 : M.mulVec 0 = 0 := by ext <;> simp [mulVec]
  rw [hMw0] at hMw
  rcases hnc_or with hnx | hny | hnz
  · exact mul_ne_zero hdet hnx (congrArg Vec3.x hMw).symm
  · exact mul_ne_zero hdet hny (congrArg Vec3.y hMw).symm
  · exact mul_ne_zero hdet hnz (congrArg Vec3.z hMw).symm

/-! ## Cassels isotropic seed reduction via `3D` Dirichlet simultaneous approximation -/

private lemma sqrt_bound_sq {μ : ℕ} (hμ : 1 ≤ μ) :
    let N := Nat.sqrt (4 * μ) + 1
    4 * μ < N ^ 2 ∧ N ^ 2 ≤ 9 * μ := by
  intro N
  have h1 : 4 * μ < N ^ 2 := by
    dsimp [N]
    simpa [sq] using Nat.lt_succ_sqrt (4 * μ)
  refine ⟨h1, ?_⟩
  let s := Nat.sqrt (4 * μ)
  have hs : s ^ 2 ≤ 4 * μ := by simpa [sq] using Nat.sqrt_le (4 * μ)
  change (s + 1) ^ 2 ≤ 9 * μ
  rcases le_or_gt s 2 with hs2 | hs2 <;> nlinarith

private lemma reflect_eucl_bound (MR : Sym3 ℝ) (pR wR : Vec3 ℝ) {μR NR normP : ℝ}
    (hμ_pos : 0 < μR) (hN_pos : 0 < NR) (hnormP_pos : 0 < normP)
    (h4μ : 4 * μR < NR ^ 2)
    (hM_sum : |MR.m00| + 2 * |MR.m01| + 2 * |MR.m02| + |MR.m11| + 2 * |MR.m12| + |MR.m22| = μR)
    (hp_norm : pR.x ^ 2 + pR.y ^ 2 + pR.z ^ 2 = normP ^ 2)
    (hp_max : |pR.x| ≤ normP ∧ |pR.y| ≤ normP ∧ |pR.z| ≤ normP)
    (hw_max : |wR.x| ≤ 1 / NR ∧ |wR.y| ≤ 1 / NR ∧ |wR.z| ≤ 1 / NR)
    (hw_sum : wR.x ^ 2 + wR.y ^ 2 + wR.z ^ 2 ≤ 2 * (1 / NR) ^ 2) :
    let r := MR.reflect pR wR
    r.x ^ 2 + r.y ^ 2 + r.z ^ 2 < normP ^ 2 := by
  intro r
  have hr_inv : 0 ≤ 1 / NR := by positivity
  have hQw : |MR.quad wR| ≤ μR / NR ^ 2 := by
    have h6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        |a1 + a2 + a3 + a4 + a5 + a6| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| := by
      intro a1 a2 a3 a4 a5 a6
      have s1 := abs_add_le (a1 + a2 + a3 + a4 + a5) a6
      have s2 := abs_add_le (a1 + a2 + a3 + a4) a5
      have s3 := abs_add_le (a1 + a2 + a3) a4
      have s4 := abs_add_le (a1 + a2) a3
      have s5 := abs_add_le a1 a2
      linarith
    have htri : |MR.quad wR| ≤
        |MR.m00| * |wR.x| ^ 2 + |MR.m11| * |wR.y| ^ 2 + |MR.m22| * |wR.z| ^ 2 +
        2 * (|MR.m01| * (|wR.x| * |wR.y|)) + 2 * (|MR.m02| * (|wR.x| * |wR.z|)) +
        2 * (|MR.m12| * (|wR.y| * |wR.z|)) := by
      unfold quad
      have h0 := h6 (MR.m00 * wR.x ^ 2) (MR.m11 * wR.y ^ 2) (MR.m22 * wR.z ^ 2)
        (2 * MR.m01 * wR.x * wR.y) (2 * MR.m02 * wR.x * wR.z) (2 * MR.m12 * wR.y * wR.z)
      simp only [abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num] at h0
      linarith
    have m1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw_max.1 2) (abs_nonneg MR.m00)
    have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw_max.2.1 2) (abs_nonneg MR.m11)
    have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw_max.2.2 2) (abs_nonneg MR.m22)
    have m4 := mul_le_mul_of_nonneg_left
      (show |wR.x| * |wR.y| ≤ (1 / NR) ^ 2 by
        simpa [sq] using mul_le_mul hw_max.1 hw_max.2.1 (abs_nonneg _) hr_inv) (abs_nonneg MR.m01)
    have m5 := mul_le_mul_of_nonneg_left
      (show |wR.x| * |wR.z| ≤ (1 / NR) ^ 2 by
        simpa [sq] using mul_le_mul hw_max.1 hw_max.2.2 (abs_nonneg _) hr_inv) (abs_nonneg MR.m02)
    have m6 := mul_le_mul_of_nonneg_left
      (show |wR.y| * |wR.z| ≤ (1 / NR) ^ 2 by
        simpa [sq] using mul_le_mul hw_max.2.1 hw_max.2.2 (abs_nonneg _) hr_inv) (abs_nonneg MR.m12)
    have hsum_le : |MR.quad wR| ≤
        (|MR.m00| + 2 * |MR.m01| + 2 * |MR.m02| + |MR.m11| + 2 * |MR.m12| + |MR.m22|) *
          (1 / NR) ^ 2 := by linarith
    calc
      |MR.quad wR|
        ≤ (|MR.m00| + 2 * |MR.m01| + 2 * |MR.m02| + |MR.m11| + 2 * |MR.m12| + |MR.m22|) *
            (1 / NR) ^ 2 := hsum_le
      _ = μR / NR ^ 2 := by rw [hM_sum]; ring
  have hBpw : |MR.bilin pR wR| ≤ μR * normP / NR := by
    have hexp : MR.bilin pR wR =
        MR.m00 * (pR.x * wR.x) + MR.m01 * (pR.x * wR.y) + MR.m01 * (pR.y * wR.x) +
        MR.m02 * (pR.x * wR.z) + MR.m02 * (pR.z * wR.x) + MR.m11 * (pR.y * wR.y) +
        MR.m12 * (pR.y * wR.z) + MR.m12 * (pR.z * wR.y) + MR.m22 * (pR.z * wR.z) := by
      dsimp [bilin, mulVec]; ring
    have hbd : ∀ (c a b : ℝ), |a| ≤ normP → |b| ≤ 1 / NR →
        |c * (a * b)| ≤ |c| * (normP * (1 / NR)) := fun c a b ha hb => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) hnormP_pos.le) (abs_nonneg c)
    have t1 := hbd MR.m00 pR.x wR.x hp_max.1 hw_max.1
    have t2 := hbd MR.m01 pR.x wR.y hp_max.1 hw_max.2.1
    have t3 := hbd MR.m01 pR.y wR.x hp_max.2.1 hw_max.1
    have t4 := hbd MR.m02 pR.x wR.z hp_max.1 hw_max.2.2
    have t5 := hbd MR.m02 pR.z wR.x hp_max.2.2 hw_max.1
    have t6 := hbd MR.m11 pR.y wR.y hp_max.2.1 hw_max.2.1
    have t7 := hbd MR.m12 pR.y wR.z hp_max.2.1 hw_max.2.2
    have t8 := hbd MR.m12 pR.z wR.y hp_max.2.2 hw_max.2.1
    have t9 := hbd MR.m22 pR.z wR.z hp_max.2.2 hw_max.2.2
    have h9 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ,
        |a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9| ≤
          |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| + |a9| := by
      intro a1 a2 a3 a4 a5 a6 a7 a8 a9
      have s1 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) a9
      have s2 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6 + a7) a8
      have s3 := abs_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7
      have s4 := abs_add_le (a1 + a2 + a3 + a4 + a5) a6
      have s5 := abs_add_le (a1 + a2 + a3 + a4) a5
      have s6 := abs_add_le (a1 + a2 + a3) a4
      have s7 := abs_add_le (a1 + a2) a3
      have s8 := abs_add_le a1 a2
      linarith
    have htri := h9 (MR.m00 * (pR.x * wR.x)) (MR.m01 * (pR.x * wR.y)) (MR.m01 * (pR.y * wR.x))
      (MR.m02 * (pR.x * wR.z)) (MR.m02 * (pR.z * wR.x)) (MR.m11 * (pR.y * wR.y))
      (MR.m12 * (pR.y * wR.z)) (MR.m12 * (pR.z * wR.y)) (MR.m22 * (pR.z * wR.z))
    rw [← hexp] at htri
    have hsum_le : |MR.bilin pR wR| ≤
        (|MR.m00| + 2 * |MR.m01| + 2 * |MR.m02| + |MR.m11| + 2 * |MR.m12| + |MR.m22|) *
          (normP * (1 / NR)) := by linarith
    calc
      |MR.bilin pR wR|
        ≤ (|MR.m00| + 2 * |MR.m01| + 2 * |MR.m02| + |MR.m11| + 2 * |MR.m12| + |MR.m22|) *
            (normP * (1 / NR)) := hsum_le
      _ = μR * normP / NR := by rw [hM_sum]; ring
  let A := MR.quad wR
  let B := -2 * MR.bilin pR wR
  let normW := Real.sqrt (wR.x ^ 2 + wR.y ^ 2 + wR.z ^ 2)
  have hnw_le : normW ≤ Real.sqrt 2 / NR := by
    calc
      normW ≤ Real.sqrt (2 * (1 / NR) ^ 2) := Real.sqrt_le_sqrt hw_sum
      _ = Real.sqrt 2 * (1 / NR) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr_inv]
      _ = Real.sqrt 2 / NR := by ring
  have hcs : (pR.x * wR.x + pR.y * wR.y + pR.z * wR.z) ^ 2 ≤ normP ^ 2 * normW ^ 2 := by
    rw [← hp_norm, Real.sq_sqrt (by positivity)]
    have hlag :
        (pR.x ^ 2 + pR.y ^ 2 + pR.z ^ 2) * (wR.x ^ 2 + wR.y ^ 2 + wR.z ^ 2) -
          (pR.x * wR.x + pR.y * wR.y + pR.z * wR.z) ^ 2 =
        (pR.x * wR.y - pR.y * wR.x) ^ 2 + (pR.x * wR.z - pR.z * wR.x) ^ 2 +
          (pR.y * wR.z - pR.z * wR.y) ^ 2 := by ring
    have s1 := sq_nonneg (pR.x * wR.y - pR.y * wR.x)
    have s2 := sq_nonneg (pR.x * wR.z - pR.z * wR.x)
    have s3 := sq_nonneg (pR.y * wR.z - pR.z * wR.y)
    linarith
  have hdot : |A * B * (pR.x * wR.x + pR.y * wR.y + pR.z * wR.z)| ≤
      |A| * |B| * normP * normW := by
    rw [abs_mul, abs_mul, mul_assoc (|A| * |B|)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg A) (abs_nonneg B))
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    calc
      Real.sqrt ((pR.x * wR.x + pR.y * wR.y + pR.z * wR.z) ^ 2)
        ≤ Real.sqrt (normP ^ 2 * normW ^ 2) := Real.sqrt_le_sqrt hcs
      _ = normP * normW := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnormP_pos.le,
          Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hr_sq : r.x ^ 2 + r.y ^ 2 + r.z ^ 2 ≤ (|A| * normP + |B| * normW) ^ 2 := by
    have hexp : r.x ^ 2 + r.y ^ 2 + r.z ^ 2 =
        A ^ 2 * (pR.x ^ 2 + pR.y ^ 2 + pR.z ^ 2) +
        2 * (A * B * (pR.x * wR.x + pR.y * wR.y + pR.z * wR.z)) +
        B ^ 2 * (wR.x ^ 2 + wR.y ^ 2 + wR.z ^ 2) := by
      dsimp [r, reflect, Vec3.lin, A, B]; ring
    rw [hexp, hp_norm, ← Real.sq_sqrt (by positivity : 0 ≤ wR.x ^ 2 + wR.y ^ 2 + wR.z ^ 2)]
    change A ^ 2 * normP ^ 2 + 2 * (A * B * (pR.x * wR.x + pR.y * wR.y + pR.z * wR.z)) +
        B ^ 2 * normW ^ 2 ≤ _
    calc
      A ^ 2 * normP ^ 2 + 2 * (A * B * (pR.x * wR.x + pR.y * wR.y + pR.z * wR.z)) +
          B ^ 2 * normW ^ 2
        ≤ |A| ^ 2 * normP ^ 2 + 2 * (|A| * |B| * normP * normW) + |B| ^ 2 * normW ^ 2 := by
          rw [← sq_abs A, ← sq_abs B]
          have hle := (le_abs_self _).trans hdot
          linarith
      _ = (|A| * normP + |B| * normW) ^ 2 := by ring
  have hB_le : |B| ≤ 2 * (μR * normP / NR) := by
    dsimp [B]
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hBpw (by norm_num)
  have h2sqrt2 : 1 + 2 * Real.sqrt 2 < 4 := by
    have h1 : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsum_lt : |A| * normP + |B| * normW < normP := by
    calc
      |A| * normP + |B| * normW
        ≤ (μR / NR ^ 2) * normP + (2 * (μR * normP / NR)) * (Real.sqrt 2 / NR) :=
          add_le_add (mul_le_mul_of_nonneg_right hQw hnormP_pos.le)
            (mul_le_mul hB_le hnw_le (Real.sqrt_nonneg _) (by positivity))
      _ = ((1 + 2 * Real.sqrt 2) * μR / NR ^ 2) * normP := by ring
      _ < (4 * μR / NR ^ 2) * normP := by
          refine mul_lt_mul_of_pos_right ?_ hnormP_pos
          exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hN_pos)).mpr
            (mul_lt_mul_of_pos_right h2sqrt2 hμ_pos)
      _ < 1 * normP :=
          mul_lt_mul_of_pos_right ((div_lt_one (sq_pos_of_pos hN_pos)).mpr h4μ) hnormP_pos
      _ = normP := one_mul _
  have hnn : 0 ≤ |A| * normP + |B| * normW := by positivity
  exact hr_sq.trans_lt (pow_lt_pow_left₀ hsum_lt hnn (by decide : 2 ≠ 0))

/-- **Cassels' Small Isotropic Vector Lemma** (`3D`):
Every nonsingular symmetric `3 × 3` integer quadratic form admitting a nonzero integer zero
admits a primitive integer zero `p` (`p ≠ 0`, `p.gcd = 1`) with `p.maxAbs ≤ 21 * M.matL1`. -/
theorem exists_small_isotropic {M : Sym3 ℤ} (hdet : M.det ≠ 0)
    (hex : ∃ z : Vec3 ℤ, z ≠ 0 ∧ M.quad z = 0) :
    ∃ p : Vec3 ℤ, p ≠ 0 ∧ p.gcd = 1 ∧ M.quad p = 0 ∧ p.maxAbs ≤ 21 * M.matL1 := by
  let P_pred (k : ℕ) : Prop := ∃ z : Vec3 ℤ, z ≠ 0 ∧ M.quad z = 0 ∧ z.euclSq = k
  have hP_ex : ∃ k : ℕ, P_pred k := by
    obtain ⟨z, hzne, hzq⟩ := hex
    exact ⟨z.euclSq, z, hzne, hzq, rfl⟩
  obtain ⟨p, hp_ne, hp_q, hp_eq⟩ := Nat.find_spec hP_ex
  have hp_min : ∀ z : Vec3 ℤ, z ≠ 0 → M.quad z = 0 → p.euclSq ≤ z.euclSq := fun z hzne hzq => by
    rw [hp_eq]; exact Nat.find_min' hP_ex ⟨z, hzne, hzq, rfl⟩
  have hpos_eucl : 0 < p.euclSq := p.euclSq_pos_of_ne_zero hp_ne
  have hgcd : p.gcd = 1 := by
    by_contra hg_ne
    let g := p.gcd
    have hg_pos : 0 < g := by
      by_contra h0
      have hz : p.gcd = 0 := Nat.eq_zero_of_not_pos h0
      unfold Vec3.gcd at hz
      rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at hz
      unfold Vec3.euclSq at hpos_eucl
      rw [hz.1, hz.2.1, hz.2.2] at hpos_eucl
      omega
    have hg_ge2 : 2 ≤ g := by omega
    let p' : Vec3 ℤ := ⟨p.x / (g : ℤ), p.y / (g : ℤ), p.z / (g : ℤ)⟩
    have hx_eq : p.x = (g : ℤ) * p'.x :=
      (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
        (Nat.gcd_dvd_left p.x.natAbs (Nat.gcd p.y.natAbs p.z.natAbs)))).symm
    have hy_eq : p.y = (g : ℤ) * p'.y :=
      (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
        ((Nat.gcd_dvd_right p.x.natAbs (Nat.gcd p.y.natAbs p.z.natAbs)).trans
          (Nat.gcd_dvd_left p.y.natAbs p.z.natAbs)))).symm
    have hz_eq : p.z = (g : ℤ) * p'.z :=
      (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
        ((Nat.gcd_dvd_right p.x.natAbs (Nat.gcd p.y.natAbs p.z.natAbs)).trans
          (Nat.gcd_dvd_right p.y.natAbs p.z.natAbs)))).symm
    have hp_smul : p = p'.smul (g : ℤ) := Vec3.ext hx_eq hy_eq hz_eq
    have hp'_ne : p' ≠ 0 := by
      intro h0; apply hp_ne; rw [hp_smul, h0]; ext <;> simp [Vec3.smul]
    have hp'_q : M.quad p' = 0 := by
      have hq := hp_q; rw [hp_smul, M.quad_smul] at hq
      exact (mul_eq_zero.mp hq).resolve_left (pow_ne_zero 2 (by positivity))
    have heucl_eq : p.euclSq = g ^ 2 * p'.euclSq := by
      unfold Vec3.euclSq
      rw [hx_eq, hy_eq, hz_eq]
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      ring
    have hle := hp_min p' hp'_ne hp'_q
    have hp'_pos := p'.euclSq_pos_of_ne_zero hp'_ne
    have hg2 : 4 ≤ g ^ 2 := by nlinarith
    nlinarith
  refine ⟨p, hp_ne, hgcd, hp_q, ?_⟩
  suffices hsq : p.euclSq ≤ (21 * M.matL1) ^ 2 by
    have hm : p.maxAbs ^ 2 ≤ p.euclSq := by
      rw [← p.maxAbs_eq_domSlot]
      unfold Vec3.euclSq
      cases p.domSlot <;> dsimp [Vec3.coord] <;> omega
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hm.trans hsq)
  by_contra! hbig
  let μ := M.matL1
  have hμ_pos : 1 ≤ μ := M.matL1_pos hdet
  let i0 := p.domSlot
  let P := p.maxAbs
  have hP_coord : (p.coord i0).natAbs = P := p.maxAbs_eq_domSlot
  have h3P : p.euclSq ≤ 3 * P ^ 2 := by
    have hx : p.x.natAbs ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (le_max_left _ _) 2
    have hy : p.y.natAbs ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left ((le_max_left _ _).trans (le_max_right _ _)) 2
    have hz : p.z.natAbs ^ 2 ≤ P ^ 2 :=
      Nat.pow_le_pow_left ((le_max_right _ _).trans (le_max_right _ _)) 2
    unfold Vec3.euclSq
    omega
  have hP_gt : 12 * μ < P := by
    have : (21 * μ) ^ 2 < 3 * P ^ 2 := hbig.trans_le h3P
    nlinarith
  have hP_pos : 0 < P := by omega
  have hP_zpos : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP_pos
  let N : ℕ := Nat.sqrt (4 * μ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  obtain ⟨hN_gt, hN_le⟩ := sqrt_bound_sq hμ_pos
  have hN2_lt_P : N ^ 2 < P := by dsimp [N] at *; omega
  let s_sign : ℤ := if 0 ≤ p.coord i0 then 1 else -1
  have hs_i0 : s_sign * p.coord i0 = (P : ℤ) := by
    rw [← hP_coord]
    dsimp [s_sign]
    split_ifs with hnn
    · simp [Int.natAbs_of_nonneg hnn]
    · push Not at hnn; omega
  let j1_fn : Slot → Slot := fun | .x => .y | .y => .x | .z => .x
  let j2_fn : Slot → Slot := fun | .x => .z | .y => .z | .z => .y
  let j1 : Slot := j1_fn i0
  let j2 : Slot := j2_fn i0
  have hj_cover : ∀ s : Slot, s = i0 ∨ s = j1 ∨ s = j2 := by
    have hfn : ∀ k s : Slot, s = k ∨ s = j1_fn k ∨ s = j2_fn k := by
      intro k s; cases k <;> cases s <;> decide
    exact hfn i0
  let rem (t : ℕ) (s : Slot) : ℤ := ((t : ℤ) * s_sign * p.coord s) % (P : ℤ)
  have hrem_bounds : ∀ t s, 0 ≤ rem t s ∧ rem t s < (P : ℤ) := fun t s =>
    ⟨Int.emod_nonneg _ hP_zpos.ne', Int.emod_lt_of_pos _ hP_zpos⟩
  let bucket (t : Fin (N ^ 2 + 1)) : Fin N × Fin N :=
    (⟨(N * (rem t.val j1).toNat) / P,
        Nat.div_lt_of_lt_mul (by
          have hb := (hrem_bounds t.val j1).2
          have hnn := (hrem_bounds t.val j1).1
          have hlt : (rem t.val j1).toNat < P := by omega
          calc N * (rem t.val j1).toNat < N * P := Nat.mul_lt_mul_of_pos_left hlt hN_pos
            _ = P * N := mul_comm N P)⟩,
     ⟨(N * (rem t.val j2).toNat) / P,
        Nat.div_lt_of_lt_mul (by
          have hb := (hrem_bounds t.val j2).2
          have hnn := (hrem_bounds t.val j2).1
          have hlt : (rem t.val j2).toNat < P := by omega
          calc N * (rem t.val j2).toNat < N * P := Nat.mul_lt_mul_of_pos_left hlt hN_pos
            _ = P * N := mul_comm N P)⟩)
  have hcard_lt : Fintype.card (Fin N × Fin N) < Fintype.card (Fin (N ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  obtain ⟨t1, t2, ht_lt, hbucket_eq⟩ :
      ∃ t1 t2 : Fin (N ^ 2 + 1), t1.val < t2.val ∧ bucket t1 = bucket t2 := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a, b, hlt, hab_eq⟩
    · exact (hab_ne (Fin.ext heq)).elim
    · exact ⟨b, a, hgt, hab_eq.symm⟩
  let t : ℤ := (t2.val : ℤ) - (t1.val : ℤ)
  have ht_pos : 1 ≤ t := by dsimp [t]; omega
  have ht_lt_P : t.natAbs < P := by
    have := t2.isLt
    dsimp [t]; omega
  let q : Vec3 ℤ :=
    ⟨((t2.val : ℤ) * s_sign * p.x) / (P : ℤ) - ((t1.val : ℤ) * s_sign * p.x) / (P : ℤ),
     ((t2.val : ℤ) * s_sign * p.y) / (P : ℤ) - ((t1.val : ℤ) * s_sign * p.y) / (P : ℤ),
     ((t2.val : ℤ) * s_sign * p.z) / (P : ℤ) - ((t1.val : ℤ) * s_sign * p.z) / (P : ℤ)⟩
  have hq_coord : ∀ s : Slot,
      q.coord s = ((t2.val : ℤ) * s_sign * p.coord s) / (P : ℤ) -
        ((t1.val : ℤ) * s_sign * p.coord s) / (P : ℤ) := by
    intro s; cases s <;> rfl
  have hq_i0 : q.coord i0 = t := by
    rw [hq_coord i0]
    have h1 : (t1.val : ℤ) * s_sign * p.coord i0 = (t1.val : ℤ) * (P : ℤ) := by
      rw [mul_assoc, hs_i0]
    have h2 : (t2.val : ℤ) * s_sign * p.coord i0 = (t2.val : ℤ) * (P : ℤ) := by
      rw [mul_assoc, hs_i0]
    rw [h1, h2, Int.mul_ediv_cancel _ hP_zpos.ne', Int.mul_ediv_cancel _ hP_zpos.ne']
  have hcross_ne : Vec3.cross p q ≠ 0 := by
    intro h0
    have hcol : ∀ s : Slot, p.coord i0 * q.coord s = p.coord s * q.coord i0 := by
      have ex : p.y * q.z - p.z * q.y = 0 := congrArg Vec3.x h0
      have ey : p.z * q.x - p.x * q.z = 0 := congrArg Vec3.y h0
      have ez : p.x * q.y - p.y * q.x = 0 := congrArg Vec3.z h0
      intro s
      cases i0 <;> cases s <;> dsimp [Vec3.coord] <;> linarith
    have hdvd_s : ∀ s : Slot, P ∣ (p.coord s).natAbs * t.natAbs := fun s => by
      have he := congrArg Int.natAbs (hcol s)
      rw [Int.natAbs_mul, Int.natAbs_mul, hP_coord, hq_i0] at he
      exact ⟨(q.coord s).natAbs, he.symm⟩
    have hdvd_gcd : P ∣ p.gcd * t.natAbs := by
      unfold Vec3.gcd
      have h23 : P ∣ Nat.gcd p.y.natAbs p.z.natAbs * t.natAbs := by
        rw [← Nat.gcd_mul_right]
        exact Nat.dvd_gcd (hdvd_s .y) (hdvd_s .z)
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (hdvd_s .x) h23
    rw [hgcd, one_mul] at hdvd_gcd
    have ht_npos : 0 < t.natAbs := by omega
    have := Nat.le_of_dvd ht_npos hdvd_gcd
    omega
  let p' := M.reflect p q
  have hp'_ne : p' ≠ 0 := M.reflect_ne_zero_of_cross_ne_zero hdet hp_q hcross_ne
  have hp'_q : M.quad p' = 0 := M.quad_reflect hp_q q
  have hrem_diff : ∀ s : Slot,
      (P : ℤ) * q.coord s - (t * s_sign) * p.coord s = -(rem t2.val s - rem t1.val s) := by
    intro s
    rw [hq_coord s]
    have hd2 := Int.mul_ediv_add_emod ((t2.val : ℤ) * s_sign * p.coord s) (P : ℤ)
    have hd1 := Int.mul_ediv_add_emod ((t1.val : ℤ) * s_sign * p.coord s) (P : ℤ)
    dsimp [t, rem]
    linarith
  have hrem_small : ∀ s : Slot, (N : ℤ) * |rem t2.val s - rem t1.val s| < (P : ℤ) := by
    intro s
    rcases hj_cover s with hs_eq | hs_j
    · rw [hs_eq]
      have hr2 : rem t2.val i0 = 0 := by
        dsimp [rem]; rw [mul_assoc, hs_i0, Int.mul_emod_left]
      have hr1 : rem t1.val i0 = 0 := by
        dsimp [rem]; rw [mul_assoc, hs_i0, Int.mul_emod_left]
      rw [hr2, hr1]; simpa using hP_zpos
    · have hbeq : (N * (rem t1.val s).toNat) / P = (N * (rem t2.val s).toNat) / P := by
        rcases hs_j with rfl | rfl
        · exact congrArg Fin.val (congrArg Prod.fst hbucket_eq)
        · exact congrArg Fin.val (congrArg Prod.snd hbucket_eq)
      let a1 := (rem t1.val s).toNat
      let a2 := (rem t2.val s).toNat
      have ha1 : (a1 : ℤ) = rem t1.val s := Int.toNat_of_nonneg (hrem_bounds t1.val s).1
      have ha2 : (a2 : ℤ) = rem t2.val s := Int.toNat_of_nonneg (hrem_bounds t2.val s).1
      have hdiv1 := Nat.div_add_mod (N * a1) P
      have hdiv2 := Nat.div_add_mod (N * a2) P
      rw [hbeq] at hdiv1
      let q_div := P * (N * a2 / P)
      let r1 := (N * a1) % P
      let r2 := (N * a2) % P
      let m1 := N * a1
      let m2 := N * a2
      have hdiv1' : q_div + r1 = m1 := hdiv1
      have hdiv2' : q_div + r2 = m2 := hdiv2
      have hmod1 : r1 < P := Nat.mod_lt _ hP_pos
      have hmod2 : r2 < P := Nat.mod_lt _ hP_pos
      rw [← ha1, ← ha2]
      rcases le_total a1 a2 with hle | hle
      · have hsub : N * (a2 - a1) < P := by
          have hm : m2 - m1 < P := by omega
          simpa only [m1, m2, ← Nat.mul_sub_left_distrib] using hm
        have hcast : |(a2 : ℤ) - (a1 : ℤ)| = ((a2 - a1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle, abs_of_nonneg (by omega)]
        rw [hcast]
        exact_mod_cast hsub
      · have hsub : N * (a1 - a2) < P := by
          have hm : m1 - m2 < P := by omega
          simpa only [m1, m2, ← Nat.mul_sub_left_distrib] using hm
        have hcast : |(a2 : ℤ) - (a1 : ℤ)| = ((a1 - a2 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg (by omega)]
        rw [hcast]
        exact_mod_cast hsub
  let MR : Sym3 ℝ := M.map (fun z : ℤ => (z : ℝ))
  let pR : Vec3 ℝ := p.map (fun z : ℤ => (z : ℝ))
  let qR : Vec3 ℝ := q.map (fun z : ℤ => (z : ℝ))
  have hpR_q : MR.quad pR = 0 := by
    have : (M.quad p : ℝ) = 0 := by rw [hp_q]; norm_num
    simpa [quad, MR, pR, Sym3.map, Vec3.map] using this
  let cR : ℝ := ((t * s_sign : ℤ) : ℝ) / (P : ℝ)
  let wR : Vec3 ℝ := ⟨qR.x - cR * pR.x, qR.y - cR * pR.y, qR.z - cR * pR.z⟩
  have hqR_split : qR = (pR.smul cR).add wR := by
    ext <;> dsimp [wR, Vec3.smul, Vec3.add] <;> ring
  have hrefl_R : p'.map (fun z : ℤ => (z : ℝ)) = MR.reflect pR wR := by
    have hcast : p'.map (fun z : ℤ => (z : ℝ)) = MR.reflect pR qR := by
      ext <;> simp [p', reflect, Vec3.lin, quad, bilin, mulVec, MR, pR, qR, Sym3.map, Vec3.map]
    rw [hcast, hqR_split, MR.reflect_add_smul hpR_q]
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hw_coord_le : ∀ s : Slot, |wR.coord s| ≤ 1 / (N : ℝ) := fun s => by
    have h1 : (P : ℝ) * wR.coord s = (((P : ℤ) * q.coord s - (t * s_sign) * p.coord s : ℤ) : ℝ) := by
      cases s <;> (dsimp [wR, qR, pR, Vec3.map, Vec3.coord, cR]; field_simp [hPR_pos.ne']; push_cast; ring)
    have h2 : (N : ℝ) * |(P : ℝ) * wR.coord s| < (P : ℝ) := by
      rw [h1, hrem_diff s, Int.cast_neg, abs_neg, ← Int.cast_abs]
      exact_mod_cast hrem_small s
    rw [abs_mul, abs_of_pos hPR_pos] at h2
    rw [le_div_iff₀' hNR_pos]
    nlinarith
  have hw_i0 : wR.coord i0 = 0 := by
    have h1 : (P : ℝ) * wR.coord i0 = (((P : ℤ) * q.coord i0 - (t * s_sign) * p.coord i0 : ℤ) : ℝ) := by
      cases i0 <;> (dsimp [wR, qR, pR, Vec3.map, Vec3.coord, cR]; field_simp [hPR_pos.ne']; push_cast; ring)
    have h0z : (P : ℤ) * q.coord i0 - (t * s_sign) * p.coord i0 = 0 := by
      rw [hq_i0, mul_assoc t s_sign, hs_i0]; ring
    rw [h0z, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hPR_pos.ne'
  have hw_sum : wR.x ^ 2 + wR.y ^ 2 + wR.z ^ 2 ≤ 2 * (1 / (N : ℝ)) ^ 2 := by
    have hx : wR.x ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hw_coord_le .x) 2
      simpa only [sq_abs, Vec3.coord] using h0
    have hy : wR.y ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hw_coord_le .y) 2
      simpa only [sq_abs, Vec3.coord] using h0
    have hz : wR.z ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hw_coord_le .z) 2
      simpa only [sq_abs, Vec3.coord] using h0
    rcases hi0_eq : i0 with _ | _ | _ <;>
      (rw [hi0_eq] at hw_i0; dsimp [Vec3.coord] at hw_i0; rw [hw_i0]; linarith)
  let normP := Real.sqrt (p.euclSq : ℝ)
  have hnormP_pos : 0 < normP := Real.sqrt_pos.mpr (by exact_mod_cast hpos_eucl)
  have hnat_sq : ∀ z : ℤ, ((z.natAbs : ℝ) ^ 2) = (z : ℝ) ^ 2 := fun z => by
    have h : ((z.natAbs ^ 2 : ℕ) : ℝ) = ((z ^ 2 : ℤ) : ℝ) := by
      rw [← Int.natAbs_sq]; norm_cast
    simpa only [Nat.cast_pow, Int.cast_pow] using h
  have hnat_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hp_norm : pR.x ^ 2 + pR.y ^ 2 + pR.z ^ 2 = normP ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold Vec3.euclSq
    dsimp [pR, Vec3.map]
    push_cast
    rw [hnat_sq, hnat_sq, hnat_sq]
  have hp_max : |pR.x| ≤ normP ∧ |pR.y| ≤ normP ∧ |pR.z| ≤ normP := by
    have hbd : ∀ {a : ℤ}, a.natAbs ^ 2 ≤ p.euclSq → |(a : ℝ)| ≤ normP := fun {a} ha => by
      rw [← hnat_abs a, ← Real.sqrt_sq (Nat.cast_nonneg a.natAbs)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast ha)
    unfold Vec3.euclSq at *
    exact ⟨hbd (by omega), hbd (by omega), hbd (by omega)⟩
  have hM_sum :
      |MR.m00| + 2 * |MR.m01| + 2 * |MR.m02| + |MR.m11| + 2 * |MR.m12| + |MR.m22| = (μ : ℝ) := by
    unfold μ matL1
    dsimp [MR, Sym3.map]
    push_cast
    rw [hnat_abs, hnat_abs, hnat_abs, hnat_abs, hnat_abs, hnat_abs]
  have hlt := reflect_eucl_bound MR pR wR (by exact_mod_cast hμ_pos) hNR_pos hnormP_pos
    (by exact_mod_cast hN_gt) hM_sum hp_norm hp_max
    ⟨hw_coord_le .x, hw_coord_le .y, hw_coord_le .z⟩ hw_sum
  have hp'_norm : (p'.euclSq : ℝ) =
      (MR.reflect pR wR).x ^ 2 + (MR.reflect pR wR).y ^ 2 + (MR.reflect pR wR).z ^ 2 := by
    have hr := hrefl_R
    unfold Vec3.euclSq
    push_cast
    rw [hnat_sq, hnat_sq, hnat_sq]
    have hx : (p'.x : ℝ) = (MR.reflect pR wR).x := congrArg Vec3.x hr
    have hy : (p'.y : ℝ) = (MR.reflect pR wR).y := congrArg Vec3.y hr
    have hz : (p'.z : ℝ) = (MR.reflect pR wR).z := congrArg Vec3.z hr
    rw [hx, hy, hz]
  dsimp only at hlt
  rw [← hp'_norm, Real.sq_sqrt (Nat.cast_nonneg _)] at hlt
  have hlt_nat : p'.euclSq < p.euclSq := Nat.cast_lt.mp hlt
  exact hlt_nat.not_ge (hp_min p' hp'_ne hp'_q)

/-! ## Transverse coordinate plane stereographic parameterization and exact `2`-to-`1` fibers -/

/-- Transverse plane vector `q(s, t)` with `0` in slot `i₀`. -/
def planeVec {R : Type*} [Zero R] (i0 : Slot) (s t : R) : Vec3 R :=
  match i0 with
  | .x => ⟨0, s, t⟩
  | .y => ⟨s, 0, t⟩
  | .z => ⟨s, t, 0⟩

/-- Stereographic conic parameterization `M.reflect p (planeVec i₀ s t)`. -/
def paramRaw {R : Type*} [CommRing R] (M : Sym3 R) (i0 : Slot)
    (p : Vec3 R) (s t : R) : Vec3 R :=
  M.reflect p (planeVec i0 s t)

lemma quad_paramRaw {R : Type*} [CommRing R] (M : Sym3 R) {p : Vec3 R}
    (hp : M.quad p = 0) (i0 : Slot) (s t : R) :
    M.quad (M.paramRaw i0 p s t) = 0 :=
  M.quad_reflect hp _

lemma paramRaw_smul {R : Type*} [CommRing R] (M : Sym3 R) (i0 : Slot)
    (p : Vec3 R) (c s t : R) :
    M.paramRaw i0 p (c * s) (c * t) = (M.paramRaw i0 p s t).smul (c ^ 2) := by
  cases i0 <;> (ext <;> dsimp [paramRaw, planeVec, reflect, Vec3.lin, Vec3.smul,
    quad, bilin, mulVec] <;> ring)

lemma paramRaw_neg {R : Type*} [CommRing R] (M : Sym3 R) (i0 : Slot)
    (p : Vec3 R) (s t : R) :
    M.paramRaw i0 p (-s) (-t) = M.paramRaw i0 p s t := by
  have h := M.paramRaw_smul i0 p (-1) s t
  ext <;> [have e := congrArg Vec3.x h; have e := congrArg Vec3.y h;
           have e := congrArg Vec3.z h] <;>
    (dsimp [Vec3.smul] at e; simpa using e)

/-- Basepoint-freeness of `paramRaw` over any characteristic-zero integral domain. -/
theorem paramRaw_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {M : Sym3 R} (hdet : M.det ≠ 0) {i0 : Slot} {p : Vec3 R}
    (hp : M.quad p = 0) (hi0 : p.coord i0 ≠ 0) {s t : R} (hst : s ≠ 0 ∨ t ≠ 0) :
    M.paramRaw i0 p s t ≠ 0 := by
  apply M.reflect_ne_zero_of_cross_ne_zero hdet hp
  intro hc
  cases i0
  · dsimp [Vec3.coord] at hi0
    rcases hst with hs | ht
    · exact mul_ne_zero hi0 hs (by simpa [Vec3.cross, planeVec] using congrArg Vec3.z hc)
    · exact mul_ne_zero hi0 ht (by simpa [Vec3.cross, planeVec] using congrArg Vec3.y hc)
  · dsimp [Vec3.coord] at hi0
    rcases hst with hs | ht
    · exact mul_ne_zero hi0 hs (by simpa [Vec3.cross, planeVec] using congrArg Vec3.z hc)
    · exact mul_ne_zero hi0 ht (by simpa [Vec3.cross, planeVec] using congrArg Vec3.x hc)
  · dsimp [Vec3.coord] at hi0
    rcases hst with hs | ht
    · exact mul_ne_zero hi0 hs (by simpa [Vec3.cross, planeVec] using congrArg Vec3.y hc)
    · exact mul_ne_zero hi0 ht (by simpa [Vec3.cross, planeVec] using congrArg Vec3.x hc)

private def tangentPair {R : Type*} [CommRing R] (M : Sym3 R) (i0 : Slot) (p : Vec3 R) : R × R :=
  match i0 with
  | .x => ((M.mulVec p).z, -(M.mulVec p).y)
  | .y => ((M.mulVec p).z, -(M.mulVec p).x)
  | .z => ((M.mulVec p).y, -(M.mulVec p).x)

private lemma tangent_plane_identity {R : Type*} [CommRing R] (M : Sym3 R) (i0 : Slot)
    {p : Vec3 R} (hp : M.quad p = 0) :
    let u := tangentPair M i0 p
    M.bilin p (planeVec i0 u.1 u.2) = 0 ∧
      M.quad (planeVec i0 u.1 u.2) = -M.det * (p.coord i0) ^ 2 := by
  intro u
  constructor
  · cases i0 <;> (dsimp [u, tangentPair, planeVec, bilin, mulVec]; ring)
  · cases i0 <;> (dsimp [u, tangentPair, planeVec, quad, mulVec, det, Vec3.coord] at hp ⊢)
    · linear_combination (M.m11 * M.m22 - M.m12 ^ 2) * hp
    · linear_combination (M.m00 * M.m22 - M.m02 ^ 2) * hp
    · linear_combination (M.m00 * M.m11 - M.m01 ^ 2) * hp

private lemma coprime_of_nonzero_pair {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ (s t : ℤ) (g : ℕ), 0 < g ∧ IsCoprime s t ∧ u = (g : ℤ) * s ∧ v = (g : ℤ) * t := by
  let g := Nat.gcd u.natAbs v.natAbs
  have hg : 0 < g := by
    rcases h with hu | hv
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hv)
  let s := u / (g : ℤ)
  let t := v / (g : ℤ)
  have hu_eq : u = (g : ℤ) * s :=
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))).symm
  have hv_eq : v = (g : ℤ) * t :=
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))).symm
  have hcop : IsCoprime s t := by
    have hgcd1 : Int.gcd s t = 1 := by
      unfold Int.gcd
      have hmul : g * Nat.gcd s.natAbs t.natAbs = g := by
        rw [← Nat.gcd_mul_left, ← Int.natAbs_natCast g, ← Int.natAbs_mul, ← Int.natAbs_mul,
          ← hu_eq, ← hv_eq]
        rfl
      exact Nat.eq_of_mul_eq_mul_left hg (hmul.trans (mul_one g).symm)
    refine ⟨Int.gcdA s t, Int.gcdB s t, ?_⟩
    have hbez := Int.gcd_eq_gcd_ab s t
    rw [hgcd1, Nat.cast_one] at hbez
    linarith
  exact ⟨s, t, g, hg, hcop, hu_eq, hv_eq⟩

/-- Projective surjectivity: every nonzero integral isotropic vector `z` on `M.quad z = 0` is
projectively collinear with `M.paramRaw i₀ p s t` for some coprime pair `(s, t) ∈ ℤ²`. -/
theorem exists_coprime_paramRaw {M : Sym3 ℤ} (hdet : M.det ≠ 0)
    {i0 : Slot} {p : Vec3 ℤ} (hp : M.quad p = 0) (hi0 : p.coord i0 ≠ 0)
    {z : Vec3 ℤ} (hz_ne : z ≠ 0) (hz_q : M.quad z = 0) :
    ∃ (s t a b : ℤ), IsCoprime s t ∧ a ≠ 0 ∧ b ≠ 0 ∧
      z.smul a = (M.paramRaw i0 p s t).smul b := by
  by_cases hcross : Vec3.cross p z = 0
  · -- Tangent case `[z] = [p]`
    have htan := M.tangent_plane_identity i0 hp
    let u := tangentPair M i0 p
    have hq_ne : M.quad (planeVec i0 u.1 u.2) ≠ 0 := by
      rw [htan.2]; exact mul_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hi0)
    have hu_ne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra! hh
      apply hq_ne
      cases i0 <;> simp [planeVec, hh.1, hh.2, quad]
    obtain ⟨s, t, g, hg, hcop, hu1, hu2⟩ := coprime_of_nonzero_pair hu_ne
    have hplane_scale : planeVec i0 u.1 u.2 = (planeVec i0 s t).smul (g : ℤ) := by
      cases i0 <;> simp [planeVec, Vec3.smul, hu1, hu2]
    have hb_st : M.bilin p (planeVec i0 s t) = 0 := by
      have hb0 := htan.1
      rw [hplane_scale] at hb0
      have hb_pull : M.bilin p ((planeVec i0 s t).smul (g : ℤ)) =
          (g : ℤ) * M.bilin p (planeVec i0 s t) := by
        dsimp [bilin, mulVec, Vec3.smul]; ring
      rw [hb_pull] at hb0
      exact (mul_eq_zero.mp hb0).resolve_left (by positivity)
    have hQ_st : M.quad (planeVec i0 s t) ≠ 0 := by
      intro h0; apply hq_ne; rw [hplane_scale, M.quad_smul, h0, mul_zero]
    let s0 := z.nzSlot
    have hzs0 : z.coord s0 ≠ 0 := z.coord_nzSlot_ne_zero hz_ne
    have hcol : ∀ s1 s2 : Slot, p.coord s1 * z.coord s2 = p.coord s2 * z.coord s1 := by
      have ex : p.y * z.z - p.z * z.y = 0 := congrArg Vec3.x hcross
      have ey : p.z * z.x - p.x * z.z = 0 := congrArg Vec3.y hcross
      have ez : p.x * z.y - p.y * z.x = 0 := congrArg Vec3.z hcross
      intro s1 s2; cases s1 <;> cases s2 <;> dsimp [Vec3.coord] <;> linarith
    have hps0 : p.coord s0 ≠ 0 := by
      intro hp0
      have hc := hcol i0 s0
      rw [hp0, zero_mul] at hc
      exact mul_ne_zero hi0 hzs0 hc
    refine ⟨s, t, M.quad (planeVec i0 s t) * p.coord s0, z.coord s0, hcop,
      mul_ne_zero hQ_st hps0, hzs0, ?_⟩
    have hparam : M.paramRaw i0 p s t = p.smul (M.quad (planeVec i0 s t)) := by
      ext <;> simp [paramRaw, reflect, Vec3.lin, Vec3.smul, hb_st]
    rw [hparam]
    have hx : p.x * z.coord s0 = p.coord s0 * z.x := hcol .x s0
    have hy : p.y * z.coord s0 = p.coord s0 * z.y := hcol .y s0
    have hz : p.z * z.coord s0 = p.coord s0 * z.z := hcol .z s0
    refine Vec3.ext ?_ ?_ ?_
    · dsimp [Vec3.smul]; linear_combination -M.quad (planeVec i0 s t) * hx
    · dsimp [Vec3.smul]; linear_combination -M.quad (planeVec i0 s t) * hy
    · dsimp [Vec3.smul]; linear_combination -M.quad (planeVec i0 s t) * hz
  · -- Secant case `[z] ≠ [p]`
    let q0 : Vec3 ℤ := Vec3.lin (p.coord i0) (-z.coord i0) z p
    let u_pair : ℤ × ℤ := match i0 with
      | .x => (q0.y, q0.z)
      | .y => (q0.x, q0.z)
      | .z => (q0.x, q0.y)
    have hq0_plane : planeVec i0 u_pair.1 u_pair.2 = q0 := by
      cases i0
      · refine Vec3.ext ?_ rfl rfl; dsimp [planeVec, u_pair, q0, Vec3.lin, Vec3.coord]; ring
      · refine Vec3.ext rfl ?_ rfl; dsimp [planeVec, u_pair, q0, Vec3.lin, Vec3.coord]; ring
      · refine Vec3.ext rfl rfl ?_; dsimp [planeVec, u_pair, q0, Vec3.lin, Vec3.coord]; ring
    have hup_ne : u_pair.1 ≠ 0 ∨ u_pair.2 ≠ 0 := by
      by_contra! hh
      have hq0_zero : q0 = 0 := by
        rw [← hq0_plane]
        cases i0 <;> { dsimp [planeVec]; rw [hh.1, hh.2]; rfl }
      apply hcross
      have qx : p.coord i0 * z.x - z.coord i0 * p.x = 0 := by
        simpa [q0, Vec3.lin, sub_eq_add_neg] using congrArg Vec3.x hq0_zero
      have qy : p.coord i0 * z.y - z.coord i0 * p.y = 0 := by
        simpa [q0, Vec3.lin, sub_eq_add_neg] using congrArg Vec3.y hq0_zero
      have qz : p.coord i0 * z.z - z.coord i0 * p.z = 0 := by
        simpa [q0, Vec3.lin, sub_eq_add_neg] using congrArg Vec3.z hq0_zero
      cases i0 <;> dsimp [Vec3.coord] at hi0 qx qy qz
      · refine Vec3.ext ?_ (by dsimp [Vec3.cross]; linarith) (by dsimp [Vec3.cross]; linarith)
        dsimp [Vec3.cross, Vec3.zero_x]
        apply mul_left_cancel₀ hi0
        linear_combination p.y * qz - p.z * qy
      · refine Vec3.ext (by dsimp [Vec3.cross]; linarith) ?_ (by dsimp [Vec3.cross]; linarith)
        dsimp [Vec3.cross, Vec3.zero_y]
        apply mul_left_cancel₀ hi0
        linear_combination p.z * qx - p.x * qz
      · refine Vec3.ext (by dsimp [Vec3.cross]; linarith) (by dsimp [Vec3.cross]; linarith) ?_
        dsimp [Vec3.cross, Vec3.zero_z]
        apply mul_left_cancel₀ hi0
        linear_combination p.x * qy - p.y * qx
    obtain ⟨s, t, g, hg, hcop, hu1, hu2⟩ := coprime_of_nonzero_pair hup_ne
    have hst_ne : s ≠ 0 ∨ t ≠ 0 := by
      by_contra! h0; rcases h0 with ⟨rfl, rfl⟩; exact not_isCoprime_zero_zero hcop
    have hrefl_q0 : M.reflect p q0 = (M.paramRaw i0 p s t).smul ((g : ℤ) ^ 2) := by
      have hpeq : planeVec i0 ((g : ℤ) * s) ((g : ℤ) * t) = q0 := by
        rw [← hq0_plane]; cases i0 <;> simp [planeVec, hu1, hu2]
      simpa [paramRaw, hpeq] using M.paramRaw_smul i0 p (g : ℤ) s t
    have hrefl_z : M.reflect p q0 = z.smul (-2 * (p.coord i0) ^ 2 * M.bilin p z) := by
      have hsplit : q0 = (p.smul (-z.coord i0)).add (z.smul (p.coord i0)) := by
        ext <;> dsimp [q0, Vec3.lin, Vec3.smul, Vec3.add] <;> ring
      rw [hsplit, M.reflect_add_smul hp]
      have hqz : M.quad (z.smul (p.coord i0)) = 0 := by rw [M.quad_smul, hz_q, mul_zero]
      have hbz : M.bilin p (z.smul (p.coord i0)) = p.coord i0 * M.bilin p z := by
        dsimp [bilin, mulVec, Vec3.smul]; ring
      ext <;> (dsimp only [reflect, Vec3.lin]; rw [hqz, hbz]; dsimp [Vec3.smul]; ring)
    have ha_ne : -2 * (p.coord i0) ^ 2 * M.bilin p z ≠ 0 := by
      intro ha0
      have hr0 : M.paramRaw i0 p s t = 0 := by
        have heq := hrefl_q0.symm.trans hrefl_z
        rw [ha0] at heq
        have hg2 : ((g : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by positivity)
        exact Vec3.ext
          ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.x heq)).resolve_left hg2)
          ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.y heq)).resolve_left hg2)
          ((mul_eq_zero.mp (by simpa [Vec3.smul] using congrArg Vec3.z heq)).resolve_left hg2)
      exact M.paramRaw_ne_zero hdet hp hi0 hst_ne hr0
    exact ⟨s, t, -2 * (p.coord i0) ^ 2 * M.bilin p z, (g : ℤ) ^ 2, hcop, ha_ne,
      pow_ne_zero 2 (by positivity), hrefl_z.symm.trans hrefl_q0⟩

private lemma coprime_collinear_iff {s1 t1 s2 t2 : ℤ}
    (hc1 : IsCoprime s1 t1) (hc2 : IsCoprime s2 t2) :
    s1 * t2 = t1 * s2 ↔ (s2 = s1 ∧ t2 = t1) ∨ (s2 = -s1 ∧ t2 = -t1) := by
  constructor
  · intro heq
    have hd1 : s1 ∣ s2 := hc1.dvd_of_dvd_mul_left ⟨t2, by linarith⟩
    have hd2 : s2 ∣ s1 := hc2.dvd_of_dvd_mul_left ⟨t1, by linarith⟩
    by_cases hs1 : s1 = 0
    · subst hs1
      have hs2 : s2 = 0 := zero_dvd_iff.mp hd1
      subst hs2
      have hu1 : IsUnit t1 := isCoprime_zero_left.mp hc1
      have hu2 : IsUnit t2 := isCoprime_zero_left.mp hc2
      rcases Int.isUnit_iff.mp hu1 with rfl | rfl <;>
        rcases Int.isUnit_iff.mp hu2 with rfl | rfl <;> omega
    · obtain ⟨u, rfl⟩ := hd1
      have hu_dvd : u ∣ 1 := by
        obtain ⟨v, hv⟩ := hd2
        refine ⟨v, ?_⟩
        apply mul_left_cancel₀ hs1
        linarith
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hu_dvd) with rfl | rfl
      · left; refine ⟨by ring, ?_⟩; apply mul_left_cancel₀ hs1; linarith
      · right; refine ⟨by ring, ?_⟩; apply mul_left_cancel₀ hs1; linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Exact `2`-to-`1` antipodal fiber characterization of `paramRaw` on coprime integer pairs. -/
theorem paramRaw_collinear_iff {M : Sym3 ℤ} (hdet : M.det ≠ 0)
    {i0 : Slot} {p : Vec3 ℤ} (hp : M.quad p = 0) (hi0 : p.coord i0 ≠ 0)
    {s1 t1 s2 t2 : ℤ} (hc1 : IsCoprime s1 t1) (hc2 : IsCoprime s2 t2) :
    Vec3.cross (M.paramRaw i0 p s1 t1) (M.paramRaw i0 p s2 t2) = 0 ↔
      (s2 = s1 ∧ t2 = t1) ∨ (s2 = -s1 ∧ t2 = -t1) := by
  rw [← coprime_collinear_iff hc1 hc2]
  constructor
  · intro hcr
    have hne1 : s1 ≠ 0 ∨ t1 ≠ 0 := by
      by_contra! h; rcases h with ⟨rfl, rfl⟩; exact not_isCoprime_zero_zero hc1
    have hne2 : s2 ≠ 0 ∨ t2 ≠ 0 := by
      by_contra! h; rcases h with ⟨rfl, rfl⟩; exact not_isCoprime_zero_zero hc2
    let q1 := planeVec i0 s1 t1
    let q2 := planeVec i0 s2 t2
    let r1 := M.paramRaw i0 p s1 t1
    let r2 := M.paramRaw i0 p s2 t2
    have hr1_ne : r1 ≠ 0 := M.paramRaw_ne_zero hdet hp hi0 hne1
    have hr2_ne : r2 ≠ 0 := M.paramRaw_ne_zero hdet hp hi0 hne2
    have hcol : ∀ a b : Slot, r1.coord a * r2.coord b = r1.coord b * r2.coord a := by
      have ex : r1.y * r2.z - r1.z * r2.y = 0 := congrArg Vec3.x hcr
      have ey : r1.z * r2.x - r1.x * r2.z = 0 := congrArg Vec3.y hcr
      have ez : r1.x * r2.y - r1.y * r2.x = 0 := congrArg Vec3.z hcr
      intro a b; cases a <;> cases b <;> dsimp [Vec3.coord] <;> linarith
    have hr1_i0 : r1.coord i0 = M.quad q1 * p.coord i0 := by
      cases i0 <;> simp [r1, paramRaw, reflect, Vec3.lin, Vec3.coord, q1, planeVec]
    have hr2_i0 : r2.coord i0 = M.quad q2 * p.coord i0 := by
      cases i0 <;> simp [r2, paramRaw, reflect, Vec3.lin, Vec3.coord, q2, planeVec]
    have hproj1 : ∀ a : Slot,
        p.coord i0 * r1.coord a - r1.coord i0 * p.coord a =
          -2 * p.coord i0 * M.bilin p q1 * q1.coord a := fun a => by
      rw [hr1_i0]; cases a <;> (dsimp [r1, paramRaw, reflect, Vec3.lin, Vec3.coord]; ring)
    have hproj2 : ∀ a : Slot,
        p.coord i0 * r2.coord a - r2.coord i0 * p.coord a =
          -2 * p.coord i0 * M.bilin p q2 * q2.coord a := fun a => by
      rw [hr2_i0]; cases a <;> (dsimp [r2, paramRaw, reflect, Vec3.lin, Vec3.coord]; ring)
    by_cases hb1 : M.bilin p q1 = 0
    · have hQ1_ne : M.quad q1 ≠ 0 := by
        intro hQ0; apply hr1_ne; ext <;> simp [r1, paramRaw, reflect, Vec3.lin, q1, hb1, hQ0]
      have hb2 : M.bilin p q2 = 0 := by
        by_contra hb2_ne
        have hcomb : ∀ a : Slot,
            (M.quad q1 * p.coord i0) * (-2 * p.coord i0 * M.bilin p q2 * q2.coord a) = 0 :=
          fun a => by
            have hp1 : p.coord i0 * r1.coord a - r1.coord i0 * p.coord a = 0 := by
              simpa [hb1] using hproj1 a
            rw [← hr1_i0, ← hproj2 a]
            linear_combination p.coord i0 * hcol i0 a + r2.coord i0 * hp1
        have hq2_zero : ∀ a : Slot, q2.coord a = 0 := fun a =>
          ((mul_eq_zero.mp ((mul_eq_zero.mp (hcomb a)).resolve_left
            (mul_ne_zero hQ1_ne hi0))).resolve_left
              (mul_ne_zero (mul_ne_zero (by decide) hi0) hb2_ne))
        cases i0
        · exact hne2.elim (fun h => h (hq2_zero .y)) (fun h => h (hq2_zero .z))
        · exact hne2.elim (fun h => h (hq2_zero .x)) (fun h => h (hq2_zero .z))
        · exact hne2.elim (fun h => h (hq2_zero .x)) (fun h => h (hq2_zero .y))
      have htan := M.tangent_plane_identity i0 hp
      have hu_ne : (tangentPair M i0 p).1 ≠ 0 ∨ (tangentPair M i0 p).2 ≠ 0 := by
        have hq_ne : -M.det * (p.coord i0) ^ 2 ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hi0)
        rw [← htan.2] at hq_ne
        by_contra! hh
        apply hq_ne
        cases i0 <;> simp [planeVec, hh.1, hh.2, quad]
      cases i0
      · dsimp [tangentPair] at hu_ne
        have e1 : s1 * (M.mulVec p).y + t1 * (M.mulVec p).z = 0 := by
          dsimp [q1, planeVec, bilin, mulVec] at hb1 ⊢; linarith
        have e2 : s2 * (M.mulVec p).y + t2 * (M.mulVec p).z = 0 := by
          dsimp [q2, planeVec, bilin, mulVec] at hb2 ⊢; linarith
        rcases hu_ne with hmz | hmy
        · apply mul_right_cancel₀ hmz
          linear_combination -s2 * e1 + s1 * e2
        · have hmy' : (M.mulVec p).y ≠ 0 := neg_ne_zero.mp hmy
          apply mul_right_cancel₀ hmy'
          linear_combination t2 * e1 - t1 * e2
      · dsimp [tangentPair] at hu_ne
        have e1 : s1 * (M.mulVec p).x + t1 * (M.mulVec p).z = 0 := by
          dsimp [q1, planeVec, bilin, mulVec] at hb1 ⊢; linarith
        have e2 : s2 * (M.mulVec p).x + t2 * (M.mulVec p).z = 0 := by
          dsimp [q2, planeVec, bilin, mulVec] at hb2 ⊢; linarith
        rcases hu_ne with hmz | hmx
        · apply mul_right_cancel₀ hmz
          linear_combination -s2 * e1 + s1 * e2
        · have hmx' : (M.mulVec p).x ≠ 0 := neg_ne_zero.mp hmx
          apply mul_right_cancel₀ hmx'
          linear_combination t2 * e1 - t1 * e2
      · dsimp [tangentPair] at hu_ne
        have e1 : s1 * (M.mulVec p).x + t1 * (M.mulVec p).y = 0 := by
          dsimp [q1, planeVec, bilin, mulVec] at hb1 ⊢; linarith
        have e2 : s2 * (M.mulVec p).x + t2 * (M.mulVec p).y = 0 := by
          dsimp [q2, planeVec, bilin, mulVec] at hb2 ⊢; linarith
        rcases hu_ne with hmy | hmx
        · apply mul_right_cancel₀ hmy
          linear_combination -s2 * e1 + s1 * e2
        · have hmx' : (M.mulVec p).x ≠ 0 := neg_ne_zero.mp hmx
          apply mul_right_cancel₀ hmx'
          linear_combination t2 * e1 - t1 * e2
    · have hb2 : M.bilin p q2 ≠ 0 := by
        intro hb2_0
        have hQ2_ne : M.quad q2 ≠ 0 := by
          intro hQ0; apply hr2_ne; ext <;> simp [r2, paramRaw, reflect, Vec3.lin, q2, hb2_0, hQ0]
        have hcomb : ∀ a : Slot,
            (-2 * p.coord i0 * M.bilin p q1 * q1.coord a) * (M.quad q2 * p.coord i0) = 0 :=
          fun a => by
            have hp2 : p.coord i0 * r2.coord a - r2.coord i0 * p.coord a = 0 := by
              simpa [hb2_0] using hproj2 a
            rw [← hr2_i0, ← hproj1 a]
            linear_combination p.coord i0 * hcol a i0 + r1.coord i0 * hp2
        have hq1_zero : ∀ a : Slot, q1.coord a = 0 := fun a =>
          ((mul_eq_zero.mp ((mul_eq_zero.mp (hcomb a)).resolve_right
            (mul_ne_zero hQ2_ne hi0))).resolve_left
              (mul_ne_zero (mul_ne_zero (by decide) hi0) hb1))
        cases i0
        · exact hne1.elim (fun h => h (hq1_zero .y)) (fun h => h (hq1_zero .z))
        · exact hne1.elim (fun h => h (hq1_zero .x)) (fun h => h (hq1_zero .z))
        · exact hne1.elim (fun h => h (hq1_zero .x)) (fun h => h (hq1_zero .y))
      let m0 := r1.nzSlot
      have hm0 : r1.coord m0 ≠ 0 := r1.coord_nzSlot_ne_zero hr1_ne
      have hfac_ne : (-2 * p.coord i0 * M.bilin p q1) * (-2 * p.coord i0 * M.bilin p q2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hi0) hb1)
          (mul_ne_zero (mul_ne_zero (by decide) hi0) hb2)
      have hqm : ∀ a b : Slot, q1.coord a * q2.coord b - q1.coord b * q2.coord a = 0 :=
        fun a b => by
          have hbig :
              r1.coord m0 * ((-2 * p.coord i0 * M.bilin p q1) *
                (-2 * p.coord i0 * M.bilin p q2) *
                (q1.coord a * q2.coord b - q1.coord b * q2.coord a)) = 0 := by
            calc
              _ = r1.coord m0 * (((-2 * p.coord i0 * M.bilin p q1 * q1.coord a) *
                    (-2 * p.coord i0 * M.bilin p q2 * q2.coord b)) -
                    ((-2 * p.coord i0 * M.bilin p q1 * q1.coord b) *
                    (-2 * p.coord i0 * M.bilin p q2 * q2.coord a))) := by ring
              _ = r1.coord m0 * (((p.coord i0 * r1.coord a - r1.coord i0 * p.coord a) *
                    (p.coord i0 * r2.coord b - r2.coord i0 * p.coord b)) -
                    ((p.coord i0 * r1.coord b - r1.coord i0 * p.coord b) *
                    (p.coord i0 * r2.coord a - r2.coord i0 * p.coord a))) := by
                  rw [hproj1 a, hproj1 b, hproj2 a, hproj2 b]
              _ = 0 := by
                  linear_combination
                    (p.coord i0 ^ 2 * r1.coord m0) * hcol a b +
                    (p.coord i0 * p.coord b * r1.coord a -
                      p.coord i0 * p.coord a * r1.coord b) * hcol i0 m0 +
                    (p.coord i0 * p.coord a * r1.coord i0) * hcol b m0 -
                    (p.coord i0 * p.coord b * r1.coord i0) * hcol a m0
          exact ((mul_eq_zero.mp ((mul_eq_zero.mp hbig).resolve_left hm0)).resolve_left hfac_ne)
      cases i0
      · have h12 := hqm .y .z; dsimp [q1, q2, planeVec, Vec3.coord] at h12; linarith
      · have h02 := hqm .x .z; dsimp [q1, q2, planeVec, Vec3.coord] at h02; linarith
      · have h01 := hqm .x .y; dsimp [q1, q2, planeVec, Vec3.coord] at h01; linarith
  · rw [coprime_collinear_iff hc1 hc2]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext <;> dsimp [Vec3.cross] <;> ring
    · rw [M.paramRaw_neg i0 p s1 t1]
      ext <;> dsimp [Vec3.cross] <;> ring

end Sym3

end BinaryCubicCampana
