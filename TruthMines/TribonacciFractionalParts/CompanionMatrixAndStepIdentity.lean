import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Sided Tribonacci Companion Matrix and Modulo-`T_k` Remainder Reduction

Algebraic foundation for analyzing the Tribonacci fractional-part ratio sum
`𝒯(n) = ∑_{k=1}^n {T_n / T_k}` studied in §7 of Benoît Cloitre,
*"Fibonacci, Dirichlet, and Gauss in a single sum"* (`arXiv:2607.20960v1`, July 2026, p. 11):

1. Forward, backward, and two-sided Tribonacci sequence `tribonacciFwd : ℕ → ℤ` and
   `tribonacciInt : ℤ → ℤ` (`T_1 = 1, T_2 = 1, T_3 = 2`, `T(z + 3) = T(z + 2) + T(z + 1) + T(z)`).
2. Companion matrix `tribonacciCompanion : Mat3`, power-sum trace `tribonacciTrace`, adjugate trace
   `tribonacciSymTrace`, and universal `3 × 3` integer Cayley–Hamilton identity (`mat3_cayley_hamilton`).
3. Two-sided arithmetic-progression step-`d` identity (`tribonacci_two_sided_step_identity`; prior
   art: N. Irmak and M. Alp; K. Adegoke, *Weighted Tribonacci sums*, 2018, Eq. (1.6)), yielding the
   modulo-`T_k` congruence `T_n ≡ -S_{n - k} T(2 k - n) + T(3 k - 2 n) (mod T_k)`
   (`tribonacci_mod_divisor_reduction`) and the `2 / 5` exponent phase-transition threshold
   (`tribonacci_phase_transition_2_div_5`).
-/

set_option autoImplicit false

namespace TruthMines.TribonacciFractionalParts

/-- Forward Tribonacci sequence `T(n)` (`n : ℕ`):
`T(0) = 0, T(1) = 1, T(2) = 1, T(n + 3) = T(n + 2) + T(n + 1) + T(n)`
(`arXiv:2607.20960v1`, §7, p. 11). -/
def tribonacciFwd : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => tribonacciFwd (n + 2) + tribonacciFwd (n + 1) + tribonacciFwd n

/-- Backward Tribonacci branch `T(-m)` (`m : ℕ`):
`T(0) = 0, T(-1) = 0, T(-2) = 1, T(-(m + 3)) = T(-m) - T(-(m + 1)) - T(-(m + 2))`. -/
def tribonacciBwd : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 3 => tribonacciBwd m - tribonacciBwd (m + 1) - tribonacciBwd (m + 2)

/-- Two-sided Tribonacci extension `T : ℤ → ℤ` satisfying `T(z + 3) = T(z + 2) + T(z + 1) + T(z)`
for all `z : ℤ`. -/
def tribonacciInt (z : ℤ) : ℤ :=
  if 0 ≤ z then tribonacciFwd z.toNat else tribonacciBwd (-z).toNat

theorem tribonacciInt_ofNat (n : ℕ) : tribonacciInt (n : ℤ) = tribonacciFwd n := by
  simp [tribonacciInt]

/-- Universal two-sided Tribonacci recurrence `T(z + 3) = T(z + 2) + T(z + 1) + T(z)` on `ℤ`. -/
theorem tribonacciInt_recurrence (z : ℤ) :
    tribonacciInt (z + 3) = tribonacciInt (z + 2) + tribonacciInt (z + 1) + tribonacciInt z := by
  by_cases hz : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    have h3 : ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [h3, h2, h1, tribonacciInt_ofNat, tribonacciInt_ofNat, tribonacciInt_ofNat,
      tribonacciInt_ofNat]
    rfl
  · by_cases hm1 : z = -1
    · subst hm1; decide
    · by_cases hm2 : z = -2
      · subst hm2; decide
      · by_cases hm3 : z = -3
        · subst hm3; decide
        · have hz_le : 4 ≤ -z := by omega
          obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z - 4)
          have hz_eq : z = -((m + 4 : ℕ) : ℤ) := by push_cast; omega
          subst hz_eq
          have hn0 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ)) := by omega
          have hn1 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ) + 1) := by omega
          have hn2 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ) + 2) := by omega
          have hn3 : ¬ (0 ≤ -((m + 4 : ℕ) : ℤ) + 3) := by omega
          have ht0 : (-(-((m + 4 : ℕ) : ℤ))).toNat = m + 4 := by omega
          have ht1 : (-(-((m + 4 : ℕ) : ℤ) + 1)).toNat = m + 3 := by omega
          have ht2 : (-(-((m + 4 : ℕ) : ℤ) + 2)).toNat = m + 2 := by omega
          have ht3 : (-(-((m + 4 : ℕ) : ℤ) + 3)).toNat = m + 1 := by omega
          simp only [tribonacciInt, hn0, hn1, hn2, hn3, ↓reduceIte, ht0, ht1, ht2, ht3]
          have hbwd :
              tribonacciBwd (m + 4) =
              tribonacciBwd (m + 1) - tribonacciBwd (m + 2) - tribonacciBwd (m + 3) := rfl
          linarith

/-- Power-sum trace sequence `P_d = tr(M^d)` of the Tribonacci companion matrix:
`P_0 = 3, P_1 = 1, P_2 = 3, P_{d + 3} = P_{d + 2} + P_{d + 1} + P_d`. -/
def tribonacciTrace : ℕ → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | d + 3 => tribonacciTrace (d + 2) + tribonacciTrace (d + 1) + tribonacciTrace d

/-- Reciprocal-pair trace sequence `S_d = tr(M^{-d}) = tr(adj(M^d))` of the Tribonacci companion
matrix: `S_0 = 3, S_1 = -1, S_2 = -1, S_{d + 3} = -S_{d + 2} - S_{d + 1} + S_d`. -/
def tribonacciSymTrace : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => -1
  | d + 3 => -tribonacciSymTrace (d + 2) - tribonacciSymTrace (d + 1) + tribonacciSymTrace d

/-- Self-contained `3 × 3` integer matrix for pure-kernel Cayley–Hamilton verification. -/
@[ext]
structure Mat3 where
  aa : ℤ
  ab : ℤ
  ac : ℤ
  ba : ℤ
  bb : ℤ
  bc : ℤ
  ca : ℤ
  cb : ℤ
  cc : ℤ
  deriving DecidableEq

/-- `3`-component integer column vector. -/
@[ext]
structure Vec3 where
  vx : ℤ
  vy : ℤ
  vz : ℤ
  deriving DecidableEq

namespace Mat3

def idMat : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def zeroMat : Mat3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add (A B : Mat3) : Mat3 :=
  ⟨A.aa + B.aa, A.ab + B.ab, A.ac + B.ac,
   A.ba + B.ba, A.bb + B.bb, A.bc + B.bc,
   A.ca + B.ca, A.cb + B.cb, A.cc + B.cc⟩

def sub (A B : Mat3) : Mat3 :=
  ⟨A.aa - B.aa, A.ab - B.ab, A.ac - B.ac,
   A.ba - B.ba, A.bb - B.bb, A.bc - B.bc,
   A.ca - B.ca, A.cb - B.cb, A.cc - B.cc⟩

def smul (s : ℤ) (A : Mat3) : Mat3 :=
  ⟨s * A.aa, s * A.ab, s * A.ac,
   s * A.ba, s * A.bb, s * A.bc,
   s * A.ca, s * A.cb, s * A.cc⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨A.aa * B.aa + A.ab * B.ba + A.ac * B.ca,
   A.aa * B.ab + A.ab * B.bb + A.ac * B.cb,
   A.aa * B.ac + A.ab * B.bc + A.ac * B.cc,
   A.ba * B.aa + A.bb * B.ba + A.bc * B.ca,
   A.ba * B.ab + A.bb * B.bb + A.bc * B.cb,
   A.ba * B.ac + A.bb * B.bc + A.bc * B.cc,
   A.ca * B.aa + A.cb * B.ba + A.cc * B.ca,
   A.ca * B.ab + A.cb * B.bb + A.cc * B.cb,
   A.ca * B.ac + A.cb * B.bc + A.cc * B.cc⟩

def pow (A : Mat3) : ℕ → Mat3
  | 0 => idMat
  | n + 1 => A.mul (A.pow n)

def tr (A : Mat3) : ℤ :=
  A.aa + A.bb + A.cc

def symTr (A : Mat3) : ℤ :=
  (A.aa * A.bb - A.ab * A.ba) + (A.aa * A.cc - A.ac * A.ca) + (A.bb * A.cc - A.bc * A.cb)

def det (A : Mat3) : ℤ :=
  A.aa * (A.bb * A.cc - A.bc * A.cb) -
    A.ab * (A.ba * A.cc - A.bc * A.ca) +
    A.ac * (A.ba * A.cb - A.bb * A.ca)

def adj (A : Mat3) : Mat3 :=
  ⟨A.bb * A.cc - A.bc * A.cb, -(A.ab * A.cc - A.ac * A.cb), A.ab * A.bc - A.ac * A.bb,
   -(A.ba * A.cc - A.bc * A.ca), A.aa * A.cc - A.ac * A.ca, -(A.aa * A.bc - A.ac * A.ba),
   A.ba * A.cb - A.bb * A.ca, -(A.aa * A.cb - A.ab * A.ca), A.aa * A.bb - A.ab * A.ba⟩

def mulVec (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨A.aa * v.vx + A.ab * v.vy + A.ac * v.vz,
   A.ba * v.vx + A.bb * v.vy + A.bc * v.vz,
   A.ca * v.vx + A.cb * v.vy + A.cc * v.vz⟩

end Mat3

/-- **Universal `3 × 3` Integer Cayley–Hamilton Identity**:
`A³ = tr(A) A² - symTr(A) A + det(A) I` for every `A : Mat3`. -/
theorem mat3_cayley_hamilton (A : Mat3) :
    A.pow 3 =
      (((A.pow 2).smul A.tr).sub (A.smul A.symTr)).add (Mat3.idMat.smul A.det) := by
  ext <;> dsimp [Mat3.pow, Mat3.mul, Mat3.idMat, Mat3.add, Mat3.sub,
    Mat3.smul, Mat3.tr, Mat3.symTr, Mat3.det] <;> ring

private theorem mat3_det_mul (A B : Mat3) : (A.mul B).det = A.det * B.det := by
  dsimp [Mat3.det, Mat3.mul]; ring

private theorem mat3_mul_assoc (A B C : Mat3) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  ext <;> dsimp [Mat3.mul] <;> ring

private theorem mat3_mul_id (A : Mat3) : A.mul Mat3.idMat = A := by
  ext <;> dsimp [Mat3.mul, Mat3.idMat] <;> ring

private theorem mat3_id_mul (A : Mat3) : Mat3.idMat.mul A = A := by
  ext <;> dsimp [Mat3.mul, Mat3.idMat] <;> ring

private theorem mat3_add_mul (A B C : Mat3) :
    (A.add B).mul C = (A.mul C).add (B.mul C) := by
  ext <;> dsimp [Mat3.add, Mat3.mul] <;> ring

private theorem mat3_sub_mul (A B C : Mat3) :
    (A.sub B).mul C = (A.mul C).sub (B.mul C) := by
  ext <;> dsimp [Mat3.sub, Mat3.mul] <;> ring

private theorem mat3_pow_add (A : Mat3) (m n : ℕ) :
    A.pow (m + n) = (A.pow m).mul (A.pow n) := by
  induction m with
  | zero =>
    rw [zero_add, Mat3.pow, mat3_id_mul]
  | succ t ih =>
    have hstep : t + 1 + n = (t + n) + 1 := by omega
    rw [hstep, Mat3.pow, ih, Mat3.pow, mat3_mul_assoc]

private theorem mat3_pow_comm (A : Mat3) (n : ℕ) :
    (A.pow n).mul A = A.mul (A.pow n) := by
  have h1 := mat3_pow_add A n 1
  have h2 := mat3_pow_add A 1 n
  have hp1 : A.pow 1 = A := by dsimp [Mat3.pow]; exact mat3_mul_id A
  rw [hp1] at h1 h2
  rw [← h1, ← h2, add_comm]

private theorem mat3_adj_mul (A B : Mat3) :
    (A.mul B).adj = B.adj.mul A.adj := by
  ext <;> dsimp [Mat3.adj, Mat3.mul] <;> ring

private theorem mat3_adj_pow (A : Mat3) (d : ℕ) :
    (A.pow d).adj = A.adj.pow d := by
  induction d with
  | zero => ext <;> rfl
  | succ t ih =>
    dsimp [Mat3.pow]
    rw [mat3_adj_mul, ih, mat3_pow_comm]

private theorem mat3_symTr_eq_tr_adj (A : Mat3) :
    A.symTr = A.adj.tr := by
  dsimp [Mat3.symTr, Mat3.adj, Mat3.tr]; ring

private theorem mat3_mulVec_mul (A B : Mat3) (v : Vec3) :
    (A.mul B).mulVec v = A.mulVec (B.mulVec v) := by
  ext <;> dsimp [Mat3.mul, Mat3.mulVec] <;> ring

/-- Tribonacci companion matrix `M = [[1, 1, 1], [1, 0, 0], [0, 1, 0]]`. -/
def tribonacciCompanion : Mat3 :=
  ⟨1, 1, 1, 1, 0, 0, 0, 1, 0⟩

theorem tribonacciCompanion_det_pow (d : ℕ) : (tribonacciCompanion.pow d).det = 1 := by
  induction d with
  | zero => decide
  | succ t ih =>
    dsimp [Mat3.pow]
    rw [mat3_det_mul, ih]
    decide

theorem tribonacciCompanion_tr_eq_trace (d : ℕ) :
    (tribonacciCompanion.pow d).tr = tribonacciTrace d := by
  have hM3 :
      tribonacciCompanion.pow 3 =
      ((tribonacciCompanion.pow 2).add tribonacciCompanion).add Mat3.idMat := by
    decide
  have htriple : ∀ n : ℕ,
      (tribonacciCompanion.pow n).tr = tribonacciTrace n ∧
      (tribonacciCompanion.pow (n + 1)).tr = tribonacciTrace (n + 1) ∧
      (tribonacciCompanion.pow (n + 2)).tr = tribonacciTrace (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ t ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hidx : t + 1 + 2 = 3 + t := by omega
      have hidx_r : 3 + t = t + 3 := by omega
      rw [hidx, mat3_pow_add, hM3, mat3_add_mul, mat3_add_mul, mat3_id_mul,
        ← mat3_pow_add]
      have h1 : 1 + t = t + 1 := by omega
      have h2 : 2 + t = t + 2 := by omega
      have hp1 : tribonacciCompanion.pow 1 = tribonacciCompanion := by decide
      have htr_add : ∀ X Y : Mat3, (X.add Y).tr = X.tr + Y.tr := by
        intro X Y; dsimp [Mat3.add, Mat3.tr]; ring
      rw [show tribonacciCompanion.mul (tribonacciCompanion.pow t) =
            (tribonacciCompanion.pow 1).mul (tribonacciCompanion.pow t) by rw [hp1],
          ← mat3_pow_add, h1, h2, hidx_r, htr_add, htr_add, ih.2.2, ih.2.1, ih.1]
      rfl
  exact (htriple d).1

theorem tribonacciCompanion_symTr_eq_symTrace (d : ℕ) :
    (tribonacciCompanion.pow d).symTr = tribonacciSymTrace d := by
  rw [mat3_symTr_eq_tr_adj, mat3_adj_pow]
  let N := tribonacciCompanion.adj
  have hN3 : N.pow 3 = ((Mat3.zeroMat.sub (N.pow 2)).sub N).add Mat3.idMat := by
    decide
  have htriple : ∀ n : ℕ,
      (N.pow n).tr = tribonacciSymTrace n ∧
      (N.pow (n + 1)).tr = tribonacciSymTrace (n + 1) ∧
      (N.pow (n + 2)).tr = tribonacciSymTrace (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ t ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hidx : t + 1 + 2 = 3 + t := by omega
      have hidx_r : 3 + t = t + 3 := by omega
      have hp1 : N.pow 1 = N := by dsimp [Mat3.pow]; exact mat3_mul_id N
      have h0mul : Mat3.zeroMat.mul (N.pow t) = Mat3.zeroMat := by
        ext <;> dsimp [Mat3.zeroMat, Mat3.mul] <;> ring
      have htr_add : ∀ X Y : Mat3, (X.add Y).tr = X.tr + Y.tr := by
        intro X Y; dsimp [Mat3.add, Mat3.tr]; ring
      have htr_sub : ∀ X Y : Mat3, (X.sub Y).tr = X.tr - Y.tr := by
        intro X Y; dsimp [Mat3.sub, Mat3.tr]; ring
      rw [hidx, mat3_pow_add, hN3, mat3_add_mul, mat3_sub_mul, mat3_sub_mul,
        h0mul, mat3_id_mul, ← mat3_pow_add]
      rw [show N.mul (N.pow t) = (N.pow 1).mul (N.pow t) by rw [hp1], ← mat3_pow_add]
      have h1 : 1 + t = t + 1 := by omega
      have h2 : 2 + t = t + 2 := by omega
      rw [h1, h2, hidx_r, htr_add, htr_sub, htr_sub, ih.2.2, ih.2.1, ih.1]
      have htr0 : Mat3.zeroMat.tr = 0 := rfl
      rw [htr0]
      show 0 - tribonacciSymTrace (t + 2) - tribonacciSymTrace (t + 1) + tribonacciSymTrace t =
        tribonacciSymTrace (t + 3)
      dsimp [tribonacciSymTrace]
      ring
  exact (htriple d).1

private def tribonacciStateVec (z : ℤ) : Vec3 :=
  ⟨tribonacciInt (z + 2), tribonacciInt (z + 1), tribonacciInt z⟩

private theorem tribonacciCompanion_pow_mulVec (d : ℕ) (z : ℤ) :
    (tribonacciCompanion.pow d).mulVec (tribonacciStateVec z) =
      tribonacciStateVec (z + (d : ℤ)) := by
  have hstep1 : ∀ w : ℤ,
      tribonacciCompanion.mulVec (tribonacciStateVec w) = tribonacciStateVec (w + 1) := by
    intro w
    dsimp [tribonacciCompanion, Mat3.mulVec, tribonacciStateVec]
    ext
    · simp only [one_mul]
      have hrec := tribonacciInt_recurrence w
      have hidx3 : w + 1 + 2 = w + 3 := by ring
      rw [hidx3, hrec]
    · simp only [one_mul, zero_mul, add_zero]
      have : w + 2 = w + 1 + 1 := by ring
      rw [this]
    · simp only [zero_mul, one_mul, zero_add, add_zero]
  induction d generalizing z with
  | zero =>
    dsimp [Mat3.pow, Mat3.idMat, Mat3.mulVec, tribonacciStateVec]
    ext <;> simp
  | succ t ih =>
    dsimp [Mat3.pow]
    rw [mat3_mulVec_mul, ih z, hstep1]
    congr 1
    ring

/-- **Two-Sided Tribonacci Companion-Matrix Step-`d` Identity**
(prior art for the arithmetic-progression recurrence: N. Irmak and M. Alp; K. Adegoke,
*Weighted Tribonacci sums*, 2018, Eq. (1.6); formalized here over all `k : ℤ` and `d : ℕ` for use
in Cloitre's §7 fractional-part sum `𝒯(n)`):
`T(k + d) = P_d * T(k) - S_d * T(k - d) + T(k - 2 d)`. -/
theorem tribonacci_two_sided_step_identity (k : ℤ) (d : ℕ) :
    tribonacciInt (k + (d : ℤ)) =
      tribonacciTrace d * tribonacciInt k -
        tribonacciSymTrace d * tribonacciInt (k - (d : ℤ)) +
        tribonacciInt (k - 2 * (d : ℤ)) := by
  let A := tribonacciCompanion.pow d
  have hCH := mat3_cayley_hamilton A
  have hdet : A.det = 1 := tribonacciCompanion_det_pow d
  have htr : A.tr = tribonacciTrace d := tribonacciCompanion_tr_eq_trace d
  have hsym : A.symTr = tribonacciSymTrace d := tribonacciCompanion_symTr_eq_symTrace d
  let v := tribonacciStateVec (k - 2 * (d : ℤ))
  have hv3 : (A.pow 3).mulVec v = tribonacciStateVec (k + (d : ℤ)) := by
    have hp3 : A.pow 3 = tribonacciCompanion.pow (3 * d) := by
      dsimp [A, Mat3.pow]
      rw [mat3_mul_id, ← mat3_pow_add, ← mat3_pow_add]
      have : d + (d + d) = 3 * d := by ring
      rw [this]
    rw [hp3, tribonacciCompanion_pow_mulVec]
    have : k - 2 * (d : ℤ) + ((3 * d : ℕ) : ℤ) = k + (d : ℤ) := by push_cast; ring
    rw [this]
  have hv2 : (A.pow 2).mulVec v = tribonacciStateVec k := by
    have hp2 : A.pow 2 = tribonacciCompanion.pow (2 * d) := by
      dsimp [A, Mat3.pow]
      rw [mat3_mul_id, ← mat3_pow_add]
      have : d + d = 2 * d := by ring
      rw [this]
    rw [hp2, tribonacciCompanion_pow_mulVec]
    have : k - 2 * (d : ℤ) + ((2 * d : ℕ) : ℤ) = k := by push_cast; ring
    rw [this]
  have hv1 : A.mulVec v = tribonacciStateVec (k - (d : ℤ)) := by
    dsimp [A]
    rw [tribonacciCompanion_pow_mulVec]
    have : k - 2 * (d : ℤ) + (d : ℤ) = k - (d : ℤ) := by ring
    rw [this]
  have hlin : ∀ (X Y : Mat3) (w : Vec3),
      ((X.add Y).mulVec w).vz = (X.mulVec w).vz + (Y.mulVec w).vz := by
    intro X Y w; dsimp [Mat3.add, Mat3.mulVec]; ring
  have hsub_vz : ∀ (X Y : Mat3) (w : Vec3),
      ((X.sub Y).mulVec w).vz = (X.mulVec w).vz - (Y.mulVec w).vz := by
    intro X Y w; dsimp [Mat3.sub, Mat3.mulVec]; ring
  have hsmul_vz : ∀ (s : ℤ) (X : Mat3) (w : Vec3),
      ((X.smul s).mulVec w).vz = s * (X.mulVec w).vz := by
    intro s X w; dsimp [Mat3.smul, Mat3.mulVec]; ring
  have hid_vz : (Mat3.idMat.mulVec v).vz = v.vz := by
    dsimp [Mat3.idMat, Mat3.mulVec]; ring
  have hvz := congrArg (fun M : Mat3 => (M.mulVec v).vz) hCH
  rw [hv3, hlin, hsub_vz, hsmul_vz, hsmul_vz, hsmul_vz, hid_vz, hv2, hv1,
    htr, hsym, hdet, one_mul] at hvz
  simpa [tribonacciStateVec, v] using hvz

/-- **Exact Modulo-`T_k` Tribonacci Reduction**:
For all `k ≤ n`, `T_n ≡ -S_{n - k} * T(2 k - n) + T(3 k - 2 n) (mod T_k)`. -/
theorem tribonacci_mod_divisor_reduction {n k : ℕ} (hk : k ≤ n) :
    tribonacciInt (k : ℤ) ∣
      (tribonacciInt (n : ℤ) -
        (-tribonacciSymTrace (n - k) * tribonacciInt (2 * (k : ℤ) - (n : ℤ)) +
          tribonacciInt (3 * (k : ℤ) - 2 * (n : ℤ)))) := by
  have hid := tribonacci_two_sided_step_identity (k : ℤ) (n - k)
  have h1 : (k : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) := by omega
  have h2 : (k : ℤ) - ((n - k : ℕ) : ℤ) = 2 * (k : ℤ) - (n : ℤ) := by omega
  have h3 : (k : ℤ) - 2 * ((n - k : ℕ) : ℤ) = 3 * (k : ℤ) - 2 * (n : ℤ) := by omega
  rw [h1, h2, h3] at hid
  refine ⟨tribonacciTrace (n - k), ?_⟩
  linarith

/-- Sharp enclosure `1839 / 1000 < τ < 1840 / 1000` for the dominant root of the Tribonacci
characteristic polynomial `x³ - x² - x - 1`. -/
theorem tribonacci_cubic_root_bounds :
    ((1839 / 1000 : ℝ) ^ 3 - (1839 / 1000 : ℝ) ^ 2 - (1839 / 1000 : ℝ) - 1 < 0) ∧
    (0 < (1840 / 1000 : ℝ) ^ 3 - (1840 / 1000 : ℝ) ^ 2 - (1840 / 1000 : ℝ) - 1) := by
  constructor <;> norm_num

/-- **Critical `2 / 5` Phase-Transition Equivalence for Tribonacci Ratio Concentration**:
In the exact mod-`T_k` remainder `-S_{n - k} * T(2 k - n) + T(3 k - 2 n)` (`0 < k < n`),
since `|S_d| asymp τ^{d / 2}`, `|T(m)| asymp τ^m` (`m ≥ 0`), and `|T(-m)| asymp τ^{m / 2}` (`m ≥ 0`),
the leading `τ`-exponent of `-S_{n - k} * T(2 k - n)` is
`(n - k) / 2 + max (2 * k - n) ((n - 2 * k) / 2)`, which is strictly below the denominator
`τ`-exponent `k` **if and only if** `(2 / 5) * n < k`. -/
theorem tribonacci_phase_transition_2_div_5 {n k : ℝ} (hk_lt : k < n) :
    (n - k) / 2 + max (2 * k - n) ((n - 2 * k) / 2) < k ↔ (2 / 5 : ℝ) * n < k := by
  have hshift :
      (n - k) / 2 + max (2 * k - n) ((n - 2 * k) / 2) < k ↔
      max (2 * k - n) ((n - 2 * k) / 2) < k - (n - k) / 2 := by
    constructor <;> intro h <;> linarith
  rw [hshift, max_lt_iff]
  constructor
  · rintro ⟨_, hlow⟩
    linarith
  · intro hthresh
    refine ⟨?_, ?_⟩ <;> linarith


end TruthMines.TribonacciFractionalParts
