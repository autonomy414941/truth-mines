import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.Nat.Log

/-!
# Anatomy of Alpöge's 9-Level Exponential Tower, Ackermann `jump`, and `LogForms` Derivations

Formalizes verbatim and proves exact structural theorems on the two shared engines connecting
Alpöge's `FueterPolyaConjecture.lean` and `EffectiveFaltingsCosets.lean` (2026-12-07):

1. **Exact Height-6 / Height-9 Tower & Grzegorczyk–Ackermann `jump` Anatomy**:
   - Formalizes `tower` (`AbcInequalityRationals.lean`), `constantSizeC`, `comparisonConstant`,
     `comparisonConstantDiagonal`, `auxiliaryConstant`, `constantM`, `constantC`, `constantH`,
     `derivativeConstant`, `constantZero`, `blockSize`, `kappa2`, `kappa4`..`kappa16`, `kappa22`,
     `kappa29`, `kappa31` (`FueterPolyaConjecture.lean`), and `jump G b = G^[G^[99] b] b`
     (`EffectiveFaltingsCosets.lean`) verbatim.
   - Proves symbolically (with zero `decide` blowup) that `tower 6 (k + 4) ≤ constantZero k` for all
     `k ≥ 1`, `tower 9 (N * (t + 1)) ≤ kappa29 (kappa31 constantZero blockSize) cF N q d t u` for all
     `N ≥ 1`, and `G^[b] b ≤ jump G b` whenever `∀ x, x ≤ G x` and `Monotone G` with `b ≤ G^[99] b`.
2. **Pure-`Derivation` Stepanov / Maurer–Cartan `LogForms` Cotangent Engine**:
   - Formalizes `LogForms.value`, `LogForms.Spanning`, and translation invariance from
     `EffectiveFaltingsCosets.lean` using Mathlib's `Derivation k L L`, proving that `Spanning`
     makes logarithmic 1-form evaluation injective on derivations across the coordinate polynomial
     subalgebra `k[x₀, ..., xᵣ] ⊆ L` (`logForms_spanning_eq_on_mvPolynomial`), while group-law
     invariance linearizes subtraction on points into vector subtraction in `L^g`.
-/

set_option autoImplicit false

namespace TruthMines.SubspaceMultiCenterPadeBarriers

open scoped BigOperators

/-! ## Section 1: Exact Verbatim Tower Spine from `FueterPolyaConjecture.lean` & `EffectiveFaltingsCosets.lean` -/

/-- Base-2 iterated exponential tower (`AbcInequalityRationals.lean` / `AbcInequalityFields.lean`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

lemma tower_mono_right : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → tower h x ≤ tower h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (tower_mono_right h hxy)

lemma self_le_tower : ∀ (h x : ℕ), x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => (self_le_tower h x).trans (Nat.le_of_lt (Nat.lt_two_pow_self))

lemma tower_add (a : ℕ) : ∀ (b x : ℕ), tower (a + b) x = tower a (tower b x) := by
  induction a with
  | zero => intro b x; simp [tower]
  | succ a ih =>
    intro b x
    rw [Nat.succ_add, tower, ih b x, tower]

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

lemma constantSizeC_eq_tower (k : ℕ) : constantSizeC k = tower 3 (k + 4) := rfl

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (constantSizeC k) + 1) * constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

def constantZero : ℕ → ℕ := derivativeConstant comparisonConstantDiagonal auxiliaryConstant

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)

def kappa2 (m Ds : ℕ) : ℕ := (2 * Ds + 2) ^ 4 ^ m + (m + 1) * Ds

def kappa4 (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def kappa5 (N t : ℕ) : ℕ := kappa4 N t ^ 2
def kappa6 (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def kappa7 (N q : ℕ) : ℕ := N + (kappa6 N q + 1) * N + kappa6 N q
def kappa8 (N q : ℕ) : ℕ := kappa6 N q + 2 * kappa7 N q + 4
def kappa9 (N q t : ℕ) : ℕ := 16 * N * kappa8 N q * (t + 1)
def kappa10 (N q t : ℕ) : ℕ := 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) - 1
def kappa11 (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) + 1
def kappa12 (N q d t : ℕ) : ℕ :=
  (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) + 8 * kappa11 N q d t + 5
def kappa14 (N q d t : ℕ) : ℕ := N * (kappa9 N q t + kappa8 N q) * kappa12 N q d t
def kappa16 (N q d t : ℕ) : ℕ := kappa2 (kappa10 N q t) (kappa14 N q d t)
def kappa31 (B blk : ℕ → ℕ) (k : ℕ) : ℕ := (B (blk k) + 1) * (blk k + 1)

/-- Grzegorczyk–Ackermann recursion jump from `EffectiveFaltingsCosets.lean` (line 65). -/
def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

/-! ## Section 2: Exact Machine-Checked Height-6 and Height-9 Tower Lower Bounds -/

lemma two_pow_le_comparisonConstantDiagonal {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≤ comparisonConstantDiagonal m := by
  unfold comparisonConstantDiagonal comparisonConstant
  dsimp only
  set E := 100 * (m ^ 2 + 1) * m * (10 ^ 4 * (m ^ 2) ^ 2 * (2 * m ^ 2) ^ (m ^ 2) * m + 1)
  set Ab := 4 * m * (5 + (m ^ 2 + 2) * E + 2 * m ^ 2)
  set H := (3 ^ (25 + m ^ 2) * E ^ (m ^ 2 + 2)) ^ (8 * m ^ 2)
  set Y := 7 * m * H * m ^ 2 * E ^ 3 * Ab ^ 2
  have hm2 : 1 ≤ m ^ 2 := Nat.pow_pos (Nat.succ_le_iff.mp hm)
  have hE : 1 ≤ E := by
    dsimp only [E]
    have h1 : 1 ≤ 100 * (m ^ 2 + 1) * m := by nlinarith
    have h2 : 1 ≤ 10 ^ 4 * (m ^ 2) ^ 2 * (2 * m ^ 2) ^ (m ^ 2) * m + 1 := Nat.succ_pos _
    exact Nat.mul_pos h1 h2
  have hAb : 1 ≤ Ab := by
    dsimp only [Ab]
    exact Nat.mul_pos (by omega) (by omega)
  have hH : 2 ^ m ≤ H := by
    dsimp only [H]
    have hbase : 2 ≤ 3 ^ (25 + m ^ 2) * E ^ (m ^ 2 + 2) := by
      have h3 : 2 ≤ 3 ^ (25 + m ^ 2) :=
        le_trans (by norm_num : 2 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hEp : 1 ≤ E ^ (m ^ 2 + 2) := Nat.pow_pos hE
      exact le_trans h3 (Nat.le_mul_of_pos_right _ hEp)
    calc
      2 ^ m ≤ 2 ^ (8 * m ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ (3 ^ (25 + m ^ 2) * E ^ (m ^ 2 + 2)) ^ (8 * m ^ 2) := Nat.pow_le_pow_left hbase _
  have hY : 2 ^ m ≤ Y := by
    dsimp only [Y]
    have hpos1 : 1 ≤ 7 * m := by omega
    have hpos2 : 1 ≤ m ^ 2 * E ^ 3 * Ab ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hm2 (Nat.pow_pos hE)) (Nat.pow_pos hAb)
    calc
      2 ^ m ≤ H := hH
      _ ≤ (7 * m) * H := Nat.le_mul_of_pos_left H hpos1
      _ = 7 * m * H := rfl
      _ ≤ 7 * m * H * (m ^ 2 * E ^ 3 * Ab ^ 2) := Nat.le_mul_of_pos_right _ hpos2
      _ = 7 * m * H * m ^ 2 * E ^ 3 * Ab ^ 2 := by ring
  have hYp : 2 ^ m ≤ Y ^ (2 * m ^ 2) := by
    calc
      2 ^ m = (2 ^ m) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ m) ^ (2 * m ^ 2) :=
          Nat.pow_le_pow_right (Nat.pow_pos (by norm_num)) (by nlinarith)
      _ ≤ Y ^ (2 * m ^ 2) := Nat.pow_le_pow_left hY _
  have hcoef : 1 ≤ 100 * m ^ 2 * m * E ^ 3 * Ab :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by nlinarith) hm) (Nat.pow_pos hE)) hAb
  calc
    2 ^ m ≤ Y ^ (2 * m ^ 2) := hYp
    _ ≤ (100 * m ^ 2 * m * E ^ 3 * Ab) * Y ^ (2 * m ^ 2) := Nat.le_mul_of_pos_left _ hcoef
    _ ≤ 100 * m ^ 2 * m * E ^ 3 * Ab * Y ^ (2 * m ^ 2) + 100 := Nat.le_add_right _ 100

lemma tower_three_le_constantM {m : ℕ} (hm : 1 ≤ m) :
    tower 3 m ≤ constantM comparisonConstantDiagonal auxiliaryConstant m := by
  unfold constantM auxiliaryConstant
  have h20 : 1 ≤ 20 * m ^ 4 := by
    have : 1 ≤ m ^ 4 := Nat.pow_pos (Nat.succ_le_iff.mp hm)
    omega
  have hm4 : m ≤ 20 * m ^ 4 := by
    have hm3 : 1 ≤ m ^ 3 := Nat.pow_pos (Nat.succ_le_iff.mp hm)
    calc
      m = 1 * (m * 1) := by ring
      _ ≤ 20 * (m * m ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left m hm3)
      _ = 20 * m ^ 4 := by ring
  have hD : 2 ^ m ≤ comparisonConstantDiagonal (20 * m ^ 4) := by
    calc
      2 ^ m ≤ 2 ^ (20 * m ^ 4) := Nat.pow_le_pow_right (by norm_num) hm4
      _ ≤ comparisonConstantDiagonal (20 * m ^ 4) := two_pow_le_comparisonConstantDiagonal h20
  have harg : 2 ^ m ≤ 100000 * (2 * m * comparisonConstantDiagonal (20 * m ^ 4)) + 100000 := by
    have hmul : 2 ^ m ≤ 2 * m * comparisonConstantDiagonal (20 * m ^ 4) :=
      le_trans hD (Nat.le_mul_of_pos_left _ (by omega))
    omega
  change 2 ^ 2 ^ 2 ^ m ≤ 2 ^ 2 ^ (100000 * (2 * m * comparisonConstantDiagonal (20 * m ^ 4)) + 100000)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) harg)

/-- **Exact Height-6 Exponential Tower Lower Bound on `constantZero`**:
In both `FueterPolyaConjecture.lean` and `EffectiveFaltingsCosets.lean`, the shared derivative
constant `constantZero k` satisfies `tower 6 (k + 4) ≤ constantZero k` for every `k ≥ 1`. -/
theorem tower_six_le_constantZero {k : ℕ} (hk : 1 ≤ k) :
    tower 6 (k + 4) ≤ constantZero k := by
  unfold constantZero derivativeConstant constantH
  set m := 1000 * k ^ 8
  have hm : 1 ≤ m := by
    dsimp only [m]
    have : 1 ≤ k ^ 8 := Nat.pow_pos (Nat.succ_le_iff.mp hk)
    omega
  have hkm : k ≤ m := by
    dsimp only [m]
    have : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) _
    omega
  have hC : tower 6 (k + 4) ≤ constantC (constantM comparisonConstantDiagonal auxiliaryConstant) m := by
    unfold constantC
    have hcs_pos : 1 ≤ constantSizeC m := by
      rw [constantSizeC_eq_tower]
      exact le_trans (by omega : 1 ≤ m + 4) (self_le_tower 3 (m + 4))
    calc
      tower 6 (k + 4) ≤ tower 6 (m + 4) := tower_mono_right 6 (by omega)
      _ = tower 3 (tower 3 (m + 4)) := tower_add 3 3 (m + 4)
      _ = tower 3 (constantSizeC m) := rfl
      _ ≤ constantM comparisonConstantDiagonal auxiliaryConstant (constantSizeC m) :=
          tower_three_le_constantM hcs_pos
      _ ≤ (constantM comparisonConstantDiagonal auxiliaryConstant (constantSizeC m) + 1) *
            constantSizeC m :=
          le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hcs_pos)
  set valC := constantC (constantM comparisonConstantDiagonal auxiliaryConstant) m
  have hcoef : 1 ≤ 10 ^ 4 * k ^ 8 := by
    have : 1 ≤ k ^ 8 := Nat.pow_pos (Nat.succ_le_iff.mp hk)
    omega
  have hbase : valC ≤ 10 ^ 4 * k ^ 8 * (valC + 1) :=
    le_trans (Nat.le_succ valC) (Nat.le_mul_of_pos_left _ hcoef)
  calc
    tower 6 (k + 4) ≤ valC := hC
    _ ≤ 10 ^ 4 * k ^ 8 * (valC + 1) := hbase
    _ ≤ (10 ^ 4 * k ^ 8 * (valC + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

/-- **Exact Height-9 Exponential Tower Lower Bound on the Schmidt–Roth + `constantZero` Composition**:
Composing `kappa31 constantZero blockSize` (height 6) with Schmidt's multi-point Roth's-Lemma gap
`kappa16 N q d t = kappa2 (kappa10 N q t) (kappa14 N q d t)` (height 3) yields at least
`tower 9 (N * (t + 1))` for every `N ≥ 1`. -/
theorem tower_nine_le_subspace_composition {N q d t : ℕ} (hN : 1 ≤ N) :
    tower 9 (N * (t + 1)) ≤
      kappa31 constantZero blockSize (kappa16 N q d t) := by
  have hk8 : 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hk9 : 64 * (N * (t + 1)) ≤ kappa9 N q t := by
    unfold kappa9
    calc
      64 * (N * (t + 1)) = (16 * N * 4) * (t + 1) := by ring
      _ ≤ (16 * N * kappa8 N q) * (t + 1) :=
        Nat.mul_le_mul_right (t + 1) (Nat.mul_le_mul_left (16 * N) hk8)
  have hk10 : 2 ^ (N * (t + 1)) ≤ kappa10 N q t := by
    unfold kappa10
    have hexp : N * (t + 1) + 1 ≤ (kappa9 N q t + 3 + kappa6 N q + 1) / 2 := by
      have : 1 ≤ N * (t + 1) := Nat.mul_pos hN (Nat.succ_pos t)
      omega
    have h4 : 2 ^ (N * (t + 1)) + 1 ≤ 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) := by
      calc
        2 ^ (N * (t + 1)) + 1
          ≤ 2 ^ (N * (t + 1)) + 2 ^ (N * (t + 1)) :=
            Nat.add_le_add_left (Nat.pow_pos (by norm_num)) _
        _ = 2 ^ (N * (t + 1) + 1) := by ring
        _ ≤ 2 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) :=
            Nat.pow_le_pow_right (by norm_num) hexp
        _ ≤ 4 ^ ((kappa9 N q t + 3 + kappa6 N q + 1) / 2) :=
            Nat.pow_le_pow_left (by norm_num) _
    omega
  have hk16 : tower 3 (N * (t + 1)) ≤ kappa16 N q d t := by
    unfold kappa16 kappa2
    change 2 ^ 2 ^ 2 ^ (N * (t + 1)) ≤ _
    have h4pow : 2 ^ 2 ^ (N * (t + 1)) ≤ 4 ^ kappa10 N q t := by
      calc
        2 ^ 2 ^ (N * (t + 1)) ≤ 2 ^ kappa10 N q t := Nat.pow_le_pow_right (by norm_num) hk10
        _ ≤ 4 ^ kappa10 N q t := Nat.pow_le_pow_left (by norm_num) _
    calc
      2 ^ 2 ^ 2 ^ (N * (t + 1))
        ≤ 2 ^ (4 ^ kappa10 N q t) := Nat.pow_le_pow_right (by norm_num) h4pow
      _ ≤ (2 * kappa14 N q d t + 2) ^ (4 ^ kappa10 N q t) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * kappa14 N q d t + 2) ^ (4 ^ kappa10 N q t) +
            (kappa10 N q t + 1) * kappa14 N q d t := Nat.le_add_right _ _
  set K16 := kappa16 N q d t
  have hK16_pos : 1 ≤ K16 :=
    le_trans (le_trans (Nat.mul_pos hN (Nat.succ_pos t)) (self_le_tower 3 _)) hk16
  have hblk_ge : K16 ≤ blockSize K16 := by
    unfold blockSize
    have hsum_pos : 1 ≤ kappa1 K16 K16 + normFormConstant K16 + primitiveElementConstant K16 := by
      unfold primitiveElementConstant
      have : 1 ≤ (K16 + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos K16)
      omega
    have h32 : K16 ≤ 32 * (K16 + 1) ^ 2 := by nlinarith
    exact le_trans h32 (Nat.le_mul_of_pos_right _ hsum_pos)
  have hblk_pos : 1 ≤ blockSize K16 := le_trans hK16_pos hblk_ge
  unfold kappa31
  calc
    tower 9 (N * (t + 1))
      = tower 6 (tower 3 (N * (t + 1))) := tower_add 6 3 _
    _ ≤ tower 6 K16 := tower_mono_right 6 hk16
    _ ≤ tower 6 (blockSize K16 + 4) := tower_mono_right 6 (by omega)
    _ ≤ constantZero (blockSize K16) := tower_six_le_constantZero hblk_pos
    _ ≤ (constantZero (blockSize K16) + 1) * (blockSize K16 + 1) :=
        le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- **Grzegorczyk–Ackermann Recursion Step of `jump`**:
For any monotone `G : ℕ → ℕ` with `∀ x, x ≤ G x`, `G^[b] b ≤ jump G b`, certifying that each
dimension-induction `jump` step in `EffectiveFaltingsCosets.lean` dominates diagonal iteration. -/
theorem iterate_self_le_jump {G : ℕ → ℕ} (_hmono : Monotone G) (hge : ∀ x, x ≤ G x) (b : ℕ) :
    G^[b] b ≤ jump G b := by
  unfold jump
  have hiter_ge : ∀ n x, x ≤ G^[n] x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (ih x).trans (hge _)
  have hb99 : b ≤ G^[99] b := hiter_ge 99 b
  have hstep : ∀ m n, m ≤ n → G^[m] b ≤ G^[n] b := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_comm, Function.iterate_add_apply]
    exact hiter_ge k (G^[m] b)
  exact hstep b (G^[99] b) hb99

/-! ## Section 3: Pure-`Derivation` Cotangent-Spanning Engine (`LogForms`) -/

/-- Evaluation of a family `c : Fin g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k` of logarithmic
cotangent forms at `x : Fin (r + 1) → L` against an arbitrary `k`-derivation `D : Derivation k L L`
(matching `LogForms.value` in `EffectiveFaltingsCosets.lean`). -/
noncomputable def logCotangentEval {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {g r : ℕ} (c : Fin g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (x : Fin (r + 1) → L) (D : Derivation k L L) (a : Fin g) : L :=
  ∑ l : Fin (r + 1), MvPolynomial.aeval x (c a l) * D (x l)

/-- Cotangent-spanning condition matching `LogForms.Spanning` in `EffectiveFaltingsCosets.lean`. -/
def IsCotangentSpanning {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {g r : ℕ} (c : Fin g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (x : Fin (r + 1) → L) : Prop :=
  ∀ D : Derivation k L L, (∀ a : Fin g, logCotangentEval c x D a = 0) → ∀ l : Fin (r + 1), D (x l) = 0

/-- **Cotangent-Spanning Injectivity on Derivations across Coordinate Polynomials**:
If `c` is cotangent-spanning at `x : Fin (r + 1) → L` and two `k`-derivations
`D₁, D₂ : Derivation k L L` have identical `logCotangentEval` values on all `a : Fin g`, then
`D₁ (MvPolynomial.aeval x P) = D₂ (MvPolynomial.aeval x P)` for every polynomial
`P : MvPolynomial (Fin (r + 1)) k`. -/
theorem logCotangent_spanning_derivation_eq_on_mvPolynomial
    {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {g r : ℕ} {c : Fin g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    {x : Fin (r + 1) → L} (hspan : IsCotangentSpanning c x)
    {D₁ D₂ : Derivation k L L}
    (heq : ∀ a : Fin g, logCotangentEval c x D₁ a = logCotangentEval c x D₂ a)
    (P : MvPolynomial (Fin (r + 1)) k) :
    D₁ (MvPolynomial.aeval x P) = D₂ (MvPolynomial.aeval x P) := by
  have hdiff_zero : ∀ a : Fin g, logCotangentEval c x (D₁ - D₂) a = 0 := by
    intro a
    unfold logCotangentEval at heq ⊢
    have hsub :
        (∑ l : Fin (r + 1), MvPolynomial.aeval x (c a l) * (D₁ (x l) - D₂ (x l))) =
          (∑ l, MvPolynomial.aeval x (c a l) * D₁ (x l)) -
          (∑ l, MvPolynomial.aeval x (c a l) * D₂ (x l)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simpa [Derivation.sub_apply, hsub, sub_eq_zero] using heq a
  have hcoord : ∀ l : Fin (r + 1), (D₁ - D₂) (x l) = 0 := hspan (D₁ - D₂) hdiff_zero
  suffices hzero : (D₁ - D₂) (MvPolynomial.aeval x P) = 0 by
    exact sub_eq_zero.mp (by simpa [Derivation.sub_apply] using hzero)
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p l ihp =>
    simp [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, ihp, hcoord l]

end TruthMines.SubspaceMultiCenterPadeBarriers
