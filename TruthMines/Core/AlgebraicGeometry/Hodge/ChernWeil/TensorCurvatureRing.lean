module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.KroneckerForms
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorTrace
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing

/-!
# Curvature of a tensor-product projector

The algebraic computation uses only idempotence, the off-diagonal
derivative identities, and entrywise commutation or the degree-one
Koszul sign in the two mixed factors.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Kronecker

/-- The ordinary Kronecker product rule when the middle entries commute. -/
public theorem kronecker_mul_of_commuting_middle {R I J K I' J' K' : Type*} [Ring R]
    [Fintype J] [Fintype J'] (a : Matrix I J R) (b : Matrix I' J' R)
    (c : Matrix J K R) (d : Matrix J' K' R)
    (h : ∀ i j k l, Commute (b i j) (c k l)) :
    (a ⊗ₖ b) * (c ⊗ₖ d) = (a * c) ⊗ₖ (b * d) := by
  simpa only [one_zsmul] using
    mul_kronecker_mul_of_cross_sign a b c d 1 (by
      intro i j k l
      exact (h i j k l).eq.trans (one_zsmul _).symm)

/-- The curvature of a tensor-product projector is the sum of the two factor
curvatures. The hypotheses are the idempotent and scalar Koszul identities
for the two actual homogeneous exterior form matrices. -/
public theorem kronecker_projector_curvature {R ι κ : Type*} [Ring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p s : Matrix ι ι R) (q t : Matrix κ κ R)
    (hp : p * p = p) (hq : q * q = q)
    (hs : p * s + s * p = s) (ht : q * t + t * q = t)
    (hpc : ∀ i j z, Commute (p i j) z) (hqc : ∀ i j z, Commute (q i j) z)
    (hst : ∀ i j k l, t i j * s k l = -(s k l * t i j)) :
    (p ⊗ₖ q) * ((s ⊗ₖ q) + (p ⊗ₖ t)) ^ 2 =
      ((p * s ^ 2) ⊗ₖ q) + (p ⊗ₖ (q * t ^ 2)) := by
  let P := p ⊗ₖ q
  let X := s ⊗ₖ q
  let Y := p ⊗ₖ t
  have hXX : X * X = (s * s) ⊗ₖ (q * q) :=
    kronecker_mul_of_commuting_middle s q s q (fun i j k l => hqc i j (s k l))
  have hYY : Y * Y = (p * p) ⊗ₖ (t * t) :=
    kronecker_mul_of_commuting_middle p t p t (fun i j k l => (hpc k l (t i j)).symm)
  have hXY : X * Y = (s * p) ⊗ₖ (q * t) :=
    kronecker_mul_of_commuting_middle s q p t (fun i j k l => hqc i j (p k l))
  have hYX : Y * X = -((p * s) ⊗ₖ (t * q)) := by
    simpa only [neg_one_zsmul] using
      mul_kronecker_mul_of_cross_sign p t s q (-1) (by intro i j k l; simpa using hst i j k l)
  have h₁ : P * (X * X) = (p * s ^ 2) ⊗ₖ q := by
    calc
      P * (X * X) = (p * (s * s)) ⊗ₖ (q * (q * q)) := by
        rw [hXX]
        exact kronecker_mul_of_commuting_middle p q (s * s) (q * q)
          (fun i j k l => hqc i j ((s * s) k l))
      _ = _ := by simp only [hq, pow_two]
  have h₂ : P * (Y * Y) = p ⊗ₖ (q * t ^ 2) := by
    calc
      P * (Y * Y) = (p * (p * p)) ⊗ₖ (q * (t * t)) := by
        rw [hYY]
        exact kronecker_mul_of_commuting_middle p q (p * p) (t * t)
          (fun i j k l => hqc i j ((p * p) k l))
      _ = _ := by simp only [hp, pow_two]
  have h₃ : P * (X * Y) = 0 := by
    calc
      P * (X * Y) = (p * (s * p)) ⊗ₖ (q * (q * t)) := by
        rw [hXY]
        exact kronecker_mul_of_commuting_middle p q (s * p) (q * t)
          (fun i j k l => hqc i j ((s * p) k l))
      _ = _ := by rw [← mul_assoc p s p, projector_offDiagonal_cross hp hs, Matrix.zero_kronecker]
  have h₄ : P * (Y * X) = 0 := by
    calc
      P * (Y * X) = -((p * (p * s)) ⊗ₖ (q * (t * q))) := by
        rw [hYX, mul_neg]
        exact congrArg Neg.neg (kronecker_mul_of_commuting_middle p q (p * s) (t * q)
          (fun i j k l => hqc i j ((p * s) k l)))
      _ = _ := by rw [← mul_assoc q t q, projector_offDiagonal_cross hq ht, Matrix.kronecker_zero, neg_zero]
  change P * (X + Y) ^ 2 = _
  calc
    P * (X + Y) ^ 2 = (P * (X * X) + P * (X * Y)) + (P * (Y * X) + P * (Y * Y)) := by
      noncomm_ring
    _ = _ := by rw [h₁, h₂, h₃, h₄, add_zero, zero_add]

/-- The corner projection is carried through both commuting curvature powers, including
the zeroth powers where it cannot be omitted. -/
public theorem projected_kronecker_powers {R ι κ : Type*} [Ring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p f : Matrix ι ι R) (q g : Matrix κ κ R)
    (hp : p * p = p) (hq : q * q = q)
    (hpc : ∀ i j z, Commute (p i j) z) (hqc : ∀ i j z, Commute (q i j) z)
    (hpf : Commute p f) (i j : ℕ) :
    (p ⊗ₖ q) * (f ⊗ₖ q) ^ i * (p ⊗ₖ g) ^ j =
      (p * f ^ i) ⊗ₖ (q * g ^ j) := by
  have hi : (p ⊗ₖ q) * (f ⊗ₖ q) ^ i = (p * f ^ i) ⊗ₖ q := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, ih,
        kronecker_mul_of_commuting_middle _ q f q (fun u v w z => hqc u v (f w z)),
        hq, pow_succ, mul_assoc]
  rw [hi]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : p * f ^ i * p = p * f ^ i := by
      rw [mul_assoc, ← (hpf.pow_right i).eq, ← mul_assoc, hp]
    rw [pow_succ, ← mul_assoc, ih,
      kronecker_mul_of_commuting_middle _ _ p g (fun u v w z => (hpc w z _).symm),
      h, pow_succ, mul_assoc]

/-- The binomial trace formula in the tensor-product corner. -/
public theorem projected_kronecker_trace_binomial {R ι κ : Type*} [Ring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p f : Matrix ι ι R) (q g : Matrix κ κ R)
    (hp : p * p = p) (hq : q * q = q)
    (hpc : ∀ i j z, Commute (p i j) z) (hqc : ∀ i j z, Commute (q i j) z)
    (hpf : Commute p f) (hfg : Commute (f ⊗ₖ q) (p ⊗ₖ g)) (n : ℕ) :
    Matrix.trace ((p ⊗ₖ q) * ((f ⊗ₖ q) + (p ⊗ₖ g)) ^ n) =
      ∑ m ∈ Finset.antidiagonal n, n.choose m.1 •
        (Matrix.trace (p * f ^ m.1) * Matrix.trace (q * g ^ m.2)) := by
  rw [hfg.add_pow', Finset.mul_sum]
  change Matrix.traceAddMonoidHom (ι × κ) R
      (∑ m ∈ Finset.antidiagonal n, (p ⊗ₖ q) * (n.choose m.1 • ((f ⊗ₖ q) ^ m.1 * (p ⊗ₖ g) ^ m.2))) =
    _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_smul_comm, map_nsmul]
  apply congrArg (fun z : R => n.choose m.1 • z)
  change Matrix.trace ((p ⊗ₖ q) * ((f ⊗ₖ q) ^ m.1 * (p ⊗ₖ g) ^ m.2)) = _
  rw [← mul_assoc, projected_kronecker_powers p f q g hp hq hpc hqc hpf m.1 m.2,
    Matrix.trace_kronecker]

private theorem projector_mul_own_pow {R : Type*} [Ring R] {p : R} (hp : p * p = p) (n : ℕ) :
    p * p ^ n = p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, hp]

private theorem projected_mul_pow {R : Type*} [Ring R] {p a : R}
    (hp : p * p = p) (hpa : Commute p a) (n : ℕ) :
    p * (p * a) ^ n = p * a ^ n := by
  rw [hpa.mul_pow, ← mul_assoc, projector_mul_own_pow hp]

/-- The unnormalized even trace formula behind tensor multiplicativity of the
Chern character. All its commutations come from the actual zero/even forms
and the degree-one sign in the geometric application. -/
public theorem trace_even_tensor_projector {R ι κ : Type*} [Ring R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p s : Matrix ι ι R) (q t : Matrix κ κ R)
    (hp : p * p = p) (hq : q * q = q)
    (hs : p * s + s * p = s) (ht : q * t + t * q = t)
    (hpc : ∀ i j z, Commute (p i j) z) (hqc : ∀ i j z, Commute (q i j) z)
    (hst : ∀ i j k l, t i j * s k l = -(s k l * t i j))
    (hfg : ∀ i j k l, Commute ((q * t ^ 2) i j) ((p * s ^ 2) k l))
    (hanti : (p ⊗ₖ q) * ((s ⊗ₖ q) + (p ⊗ₖ t)) +
      ((s ⊗ₖ q) + (p ⊗ₖ t)) * (p ⊗ₖ q) = (s ⊗ₖ q) + (p ⊗ₖ t)) (n : ℕ) :
    Matrix.trace ((p ⊗ₖ q) * ((s ⊗ₖ q) + (p ⊗ₖ t)) ^ (2 * n)) =
      ∑ m ∈ Finset.antidiagonal n, n.choose m.1 •
        (Matrix.trace (p * s ^ (2 * m.1)) * Matrix.trace (q * t ^ (2 * m.2))) := by
  let P := p ⊗ₖ q
  let S := (s ⊗ₖ q) + (p ⊗ₖ t)
  let F := p * s ^ 2
  let G := q * t ^ 2
  have hpF : Commute p (s ^ 2) := projector_square_commute hs
  have hqG : Commute q (t ^ 2) := projector_square_commute ht
  have hpF' : Commute p F := (Commute.refl p).mul_right hpF
  have hFp : F * p = F := by
    change p * s ^ 2 * p = p * s ^ 2
    rw [mul_assoc, ← hpF.eq, ← mul_assoc, hp]
  have hpF0 : p * F = F := by
    change p * (p * s ^ 2) = p * s ^ 2
    rw [← mul_assoc, hp]
  have hGq : G * q = G := by
    change q * t ^ 2 * q = q * t ^ 2
    rw [mul_assoc, ← hqG.eq, ← mul_assoc, hq]
  have hqG0 : q * G = G := by
    change q * (q * t ^ 2) = q * t ^ 2
    rw [← mul_assoc, hq]
  have hpq : P * P = P := by
    change (p ⊗ₖ q) * (p ⊗ₖ q) = p ⊗ₖ q
    rw [kronecker_mul_of_commuting_middle p q p q (fun i j k l => hqc i j _), hp, hq]
  have hPQ : Commute P (S ^ 2) := projector_square_commute hanti
  have hc : P * S ^ 2 = (F ⊗ₖ q) + (p ⊗ₖ G) :=
    kronecker_projector_curvature p s q t hp hq hs ht hpc hqc hst
  have hc' : Commute (F ⊗ₖ q) (p ⊗ₖ G) := by
    show (F ⊗ₖ q) * (p ⊗ₖ G) = (p ⊗ₖ G) * (F ⊗ₖ q)
    rw [kronecker_mul_of_commuting_middle F q p G (fun i j k l => hqc i j _),
      kronecker_mul_of_commuting_middle p G F q hfg, hFp, hqG0, hpF0, hGq]
  change Matrix.trace (P * S ^ (2 * n)) = _
  rw [pow_mul S 2 n, ← projected_mul_pow hpq hPQ n, hc,
    projected_kronecker_trace_binomial p F q G hp hq hpc hqc hpF' hc']
  apply Finset.sum_congr rfl
  intro m _
  rw [projected_mul_pow hp hpF m.1, projected_mul_pow hq hqG m.2,
    ← pow_mul, ← pow_mul]

end TruthMines.Core.AlgebraicGeometry.Hodge
