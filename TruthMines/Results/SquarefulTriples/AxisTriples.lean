module

public import TruthMines.Results.SquarefulTriples.OrderedFactors
public import TruthMines.Results.SquarefulTriples.Constant

/-!
# Triples on the first coordinate axis of labels

Here the second summand and the sum are both perfect squares.
-/

open Filter Finset Real Topology TruthMines.Core.NumberTheory ABC.Effective

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def axis (B : ℝ) :=
  (triples B).filter fun a => (key a).b = 1 ∧ (key a).c = 1

variable {B : ℝ} {a : RawTriple} {x y z u v : ℕ}

lemma mem_axis :
    a ∈ axis B ↔ (Good a ∧ (a.2.2:ℝ) ≤ B) ∧ part a.2.1 = 1 ∧ part a.2.2 = 1 := by
  rw [axis,mem_filter,mem_triples]; rfl

lemma root_square (hy : 0 < y) : part (y^2) = 1 ∧ root (y^2) = y :=
  identify squarefree_one hy (one_mul _)

lemma root_eq (hy : part y = 1) : root y ^ 2 = y := by simpa [hy] using split y

lemma factors_coprime (hy : y ≤ z) (he : x+y^2 = z^2) :
    x.Coprime (y^2) ↔ (z-y).Coprime z := by
  have hc : x.Coprime (y^2) ↔ z.Coprime y := by
    rw [← Nat.coprime_add_self_left (m:=x),he,Nat.coprime_pow_left_iff (by decide : 0 < 2),
      Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  have he' : (z-y).Coprime (y+(z-y)) ↔ z.Coprime y := by
    rw [Nat.coprime_add_self_right,Nat.coprime_sub_self_left hy]
  rw [show y+(z-y) = z by omega] at he'
  exact hc.trans he'.symm

lemma factorization (hy : y ≤ z) :
    (z-y)*(z+y) + y^2 = z^2 := by
  rw [mul_comm,← Nat.sq_sub_sq,Nat.sub_add_cancel (by gcongr)]

lemma axis_powers (hB : 0 ≤ B) (hy : 0 < y) (hz : y < z) :
    ((z-y)*(z+y),y^2,z^2) ∈ axis B ↔ (z-y,z+y) ∈ orderedFactors (√B) := by
  have hz' := hy.trans hz
  have h := factorization hz.le
  rw [mem_axis,mem_orderedFactors]
  simp only [Good,Admissible,Factors]
  constructor
  · rintro ⟨⟨⟨⟨_,_,_,hc⟩,hs,_⟩,ht⟩,_⟩
    exact ⟨⟨by omega,by omega,hs,z,by omega,(le_sqrt (by positivity) hB).mpr (by simpa using ht),
      (factors_coprime hz.le h).mp hc⟩,by omega⟩
  · rintro ⟨⟨hu,hv,hs,w,he,ht,hc⟩,_⟩
    obtain rfl : w = z := by omega
    exact ⟨⟨⟨⟨Nat.mul_pos hu hv,by positivity,h,(factors_coprime hz.le h).mpr hc⟩,hs,
      square_squareful _,square_squareful _⟩,by simpa using (le_sqrt (by positivity) hB).mp ht⟩,
      (root_square hy).1,(root_square hz').1⟩

end SquarefulTriples.Hyperbola
