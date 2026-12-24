module

public import TruthMines.OddRadon.Coefficients

/-!
# The projective orbit of hyperplanes

A homogeneous formula of degree n−2, regular even above a pole of the
affine formula. We take the distinguished node c out of the product
before specializing. No division by an orbit coordinate occurs.
-/

@[expose] public section


namespace TruthMines.OddRadon

noncomputable section

open Polynomial Finset

variable {K R : Type*} [Field K] [DecidableEq K] [CommRing R]
  {s : Finset K} {r : K → K} {P : R[X]} {c : K}

def factors (ι : K →+* R) (s : Finset K) (r : K → K) (u v : R) : R :=
  ∏ t ∈ s, (u + ι (r t) * v)

def fixedForm (ι : K →+* R) (s : Finset K) (r : K → K) (P : R[X]) : R :=
  ∑ t ∈ s, ι (r t) * atNode ι s P t

def orbitForm (ι : K →+* R) (s : Finset K) (r : K → K) (c : K)
    (u v : R) (P : R[X]) : R :=
  ∑ t ∈ s, (ι (r c) - ι (r t)) * factors ι ((s.erase c).erase t) r u v * atNode ι s P t

def insertSheet (u v : R) (P : R[X]) : R[X] :=
  (C (v ^ 2) * X - C (u ^ 2)) * P

theorem factors_erase (ι : K →+* R) (hc : c ∈ s) (r : K → K) (u v : R) :
    factors ι (s.erase c) r u v * (u + ι (r c) * v) = factors ι s r u v :=
  Finset.prod_erase_mul s (fun t => u + ι (r t) * v) hc

omit [DecidableEq K] in
theorem insert_eval (ι : K →+* R) {t x : K} (h : x ^ 2 = t)
    (u v : R) (P : R[X]) :
    (insertSheet u v P).eval (ι t) =
      (u + ι x * v) * (ι x * v - u) * P.eval (ι t) := by
  simp only [insertSheet, eval_mul, eval_sub, eval_X, eval_C]
  rw [← h, map_pow]
  ring

theorem fiber_term (ι : K →+* R) {t : K} (ht : t ∈ s)
    (hr : ∀ a ∈ s, r a ^ 2 = a) (c : K) (u v : R) (P : R[X]) :
    (ι (r c) - ι (r t)) * factors ι ((s.erase c).erase t) r u v *
        atNode ι s (insertSheet u v P) t =
      factors ι (s.erase c) r u v *
        ((u + ι (r c) * v) * (ι (r t) * atNode ι s P t)
          - ι (r c) * u * atNode ι s P t - v * (ι t * atNode ι s P t)) := by
  have hsq : ι t = ι (r t) ^ 2 :=
    (congrArg ι (hr t ht)).symm.trans (map_pow ι (r t) 2)
  rw [atNode, insert_eval ι (hr t ht)]
  by_cases he : t = c
  · subst c
    rw [hsq]
    ring
  · rw [← factors_erase ι (Finset.mem_erase.mpr ⟨he, ht⟩) r u v, atNode, hsq]
    ring

theorem orbit_insert (ι : K →+* R) (hc : c ∈ s)
    (hr : ∀ t ∈ s, r t ^ 2 = t) (hp : P.natDegree + 3 ≤ #s) (u v : R) :
    orbitForm ι s r c u v (insertSheet u v P) =
      factors ι s r u v * fixedForm ι s r P := by
  unfold orbitForm fixedForm
  rw [Finset.sum_congr rfl (fun t (ht : t ∈ s) => fiber_term ι ht hr c u v P)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, residue_linear ι hp,
    residue_zero ι (by omega : P.natDegree + 2 ≤ #s)]
  rw [mul_zero, mul_zero, sub_zero, sub_zero, ← mul_assoc, factors_erase ι hc]

end

end TruthMines.OddRadon
