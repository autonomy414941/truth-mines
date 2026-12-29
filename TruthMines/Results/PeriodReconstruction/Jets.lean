module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Apolar
import Mathlib.Tactic.Ring

/-! Polarize the second-order equations and fill the three homogeneous degrees. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable {I : Ideal (MvPolynomial σ K)} {φ ψ : MvPolynomial σ K →ₗ[K] K} {N d : ℕ}

private theorem split_two (m n : ℕ) (f : MvPolynomial σ K →ₗ[K] K)
    (hf : ∀ p q : MvPolynomial σ K, p.IsHomogeneous m → q.IsHomogeneous n → f (p*q) = 0)
    (r : MvPolynomial σ K) (hr : r.IsHomogeneous (m+n)) : f r = 0 := by
  have hm : r ∈ homogeneousSubmodule σ K m * homogeneousSubmodule σ K n := by
    rw [← homogeneousSubmodule_one_pow, ← homogeneousSubmodule_one_pow K n,
      ← pow_add, homogeneousSubmodule_one_pow]
    exact hr
  exact Submodule.mul_induction_on (C := fun a => f a = 0) hm
    (fun p hp q hq => hf p q hp hq)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])

private theorem polarize [CharZero K] (ha : Apolar I φ)
    (hj : ∀ P ∈ I, P.IsHomogeneous d →
      ∃ Q : MvPolynomial σ K, Q.IsHomogeneous d ∧
        ∀ R : MvPolynomial σ K, R.IsHomogeneous (N-d) → ψ (P^2 * R) = 2 * φ (Q * R))
    (R : MvPolynomial σ K) (hR : R ∈ I) (hr : R.IsHomogeneous (N-d))
    (P Q : MvPolynomial σ K) (hp : P ∈ I) (hq : Q ∈ I)
    (hdp : P.IsHomogeneous d) (hdq : Q.IsHomogeneous d) :
    ψ (P * Q * R) = 0 := by
  have hz (u : MvPolynomial σ K) (hu : u ∈ I) (hd : u.IsHomogeneous d) : ψ (u^2 * R) = 0 := by
    obtain ⟨v, _, hv⟩ := hj _ hu hd
    rw [hv R hr, mul_comm v R, (ha R).mp hR, mul_zero]
  have h := hz _ (I.add_mem hp hq) (hdp.add hdq)
  rw [show (P+Q)^2 * R = P^2 * R + Q^2 * R + (P*Q*R + P*Q*R) by ring,
    map_add, map_add, map_add, hz _ hp hdp, hz _ hq hdq, add_zero, zero_add,
    ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- All products with one generator of sufficiently low degree are
handled by the second-order equations alone. -/
theorem jet_product [CharZero K] (ha : Apolar I φ) (hs : AtDegree ψ (N+d))
    (hj : ∀ P ∈ I, P.IsHomogeneous d →
      ∃ Q : MvPolynomial σ K, Q.IsHomogeneous d ∧
        ∀ R : MvPolynomial σ K, R.IsHomogeneous (N-d) → ψ (P^2 * R) = 2 * φ (Q * R))
    (hd : d ≤ N) {a b c : ℕ} {g h k : MvPolynomial σ K}
    (gm : g ∈ I) (hm : h ∈ I) (km : k ∈ I)
    (hg : g.IsHomogeneous a) (hh : h.IsHomogeneous b) (hk : k.IsHomogeneous c)
    (h1 : a ≤ N-d) (h2 : b ≤ d) (h3 : c ≤ d) (q : MvPolynomial σ K) :
    ψ (g * h * k * q) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial u x =>
    have hu := isHomogeneous_monomial (d := u) x rfl
    by_cases hs' : a+b+c+u.degree = N+d
    · have he : u.degree = (N-d-a) + ((d-b) + (d-c)) := by omega
      rw [he] at hu
      refine split_two (N-d-a) ((d-b)+(d-c))
        (ψ.comp (LinearMap.mul K (MvPolynomial σ K) (g*h*k))) ?_ _ hu
      intro r t hr ht
      change ψ (g*h*k*(r*t)) = 0
      rw [← mul_assoc]
      refine split_two (d-b) (d-c)
        (ψ.comp (LinearMap.mul K (MvPolynomial σ K) (g*h*k*r))) ?_ _ ht
      intro p q hp hq
      change ψ (g*h*k*r*(p*q)) = 0
      rw [show g*h*k*r*(p*q) = (h*p)*(k*q)*(g*r) by ac_rfl]
      refine polarize ha hj _ (I.mul_mem_right _ gm) ?_ _ _
        (I.mul_mem_right _ hm) (I.mul_mem_right _ km) ?_ ?_
      · simpa only [Nat.add_sub_of_le h1] using hg.mul hr
      · simpa only [Nat.add_sub_of_le h2] using hh.mul hp
      · simpa only [Nat.add_sub_of_le h3] using hk.mul hq
    · exact hs _ _ (((hg.mul hh).mul hk).mul hu) hs'

end TruthMines.Results.PeriodReconstruction
