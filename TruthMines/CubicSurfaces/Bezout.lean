import TruthMines.CubicSurfaces.Plane

/-! # An elementary uniform intersection bound in the plane -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {p q : Curve}

private lemma independent {s : Finset Plane} (hp : Prime p) (hq : ¬ p ∣ q)
    (hs : ∀ x ∈ s, eval x p = 0 ∧ eval x q = 0)
    {u : s → Curve} (hu : ∀ x y, eval y.val (u x) = if y = x then 1 else 0)
    (n : ℕ) :
    LinearIndependent ℚ (fun t : Fin n × Fin n × s =>
      p ^ t.1.val * (q ^ t.2.1.val * u t.2.2)) := by
  refine Fintype.linearIndependent_iff.mpr fun g he t => ?_
  by_contra ht
  let f (i j : Fin n) : Curve := ∑ x, C (g (i,j,x)) * u x
  have he' : ∑ i, p ^ i.val * ∑ j, q ^ j.val * f i j = 0 := by
    simp only [Fintype.sum_prod_type, smul_eq_C_mul] at he
    simpa only [f, mul_sum, mul_left_comm, mul_assoc, mul_comm] using he
  obtain ⟨i,j,a,b,⟨x,hx⟩,h⟩ :=
    relation_of_powers hp hq f (fun i j => ∃ x, g (i,j,x) ≠ 0)
      (by
        intro i j hij
        push Not at hij
        simp [f,hij]) he' ⟨t.1,t.2.1,t.2.2,ht⟩
  obtain ⟨h1,h2⟩ := hs x.val x.property
  apply hx
  simpa [f, h1, h2, hu] using congrArg (eval x.val) h

/-- Two curves of degree at most `d`, the first prime and not dividing
the second, have at most `(2*d+1)^2` common rational points. -/
theorem plane_bezout (hp : Prime p) (hq : ¬ p ∣ q)
    {d : ℕ} (hpd : p.totalDegree ≤ d) (hqd : q.totalDegree ≤ d)
    (s : Finset Plane) (hs : ∀ x ∈ s, eval x p = 0 ∧ eval x q = 0) :
    #s ≤ (2*d+1)^2 := by
  choose u hd hu using interpolate s
  let n := #s + 1
  have h := independent hp hq hs hu n
  have hc := card_bound h (d := n * (2*d) + #s) (by
    rintro ⟨i,j,x⟩
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_pow _ _)
      ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pow _ _) (hd x)))).trans ?_)
    rw [show n * (2*d) = n*d + n*d by ring, add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul i.isLt.le hpd)
      (Nat.add_le_add_right (Nat.mul_le_mul j.isLt.le hqd) _))
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
  rw [← mul_assoc, ← sq, show n * (2*d) + #s + 1 = n * (2*d+1) by dsimp [n]; ring,
    mul_pow] at hc
  exact le_of_mul_le_mul_left hc (pow_pos (Nat.succ_pos _) _)

end CubicSurfaces
