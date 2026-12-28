module

public import TruthMines.Results.SquarefulTriples.AxisTriples

/-!
# Exact relation of the two triangular counts to an axis of labels
-/

open Filter Finset Real Topology TruthMines.Core.NumberTheory ABC.Effective

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def toFactors (a : RawTriple) :=
  (root a.2.2 - root a.2.1,root a.2.2 + root a.2.1)

def toTriple (a : ℕ × ℕ) : RawTriple :=
  let z := (a.1 + a.2) / 2
  (a.1*a.2,(z-a.1)^2,z^2)

variable {B t : ℝ} {a : RawTriple} {b : ℕ × ℕ} {y z : ℕ}

lemma axis_repr (ha : a ∈ axis B) :
    ∃ y z : ℕ, 0 < y ∧ y < z ∧ a = ((z-y)*(z+y),y^2,z^2) := by
  rcases a with ⟨x,u,v⟩
  obtain ⟨⟨⟨⟨hx,hu,he,_⟩,_⟩,_⟩,hp,hq⟩ := mem_axis.mp ha
  have hy : root u ^ 2 = u := root_eq hp
  have hz : root v ^ 2 = v := root_eq hq
  change 0 < x at hx
  change x + u = v at he
  have hl : root u < root v := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have := factorization hl.le
  exact ⟨root u,root v,root_pos hu,hl,by rw [hy,hz,show (root v-root u)*(root v+root u) = x by omega]⟩

lemma ordered_repr (hb : b ∈ orderedFactors t) :
    ∃ y z : ℕ, 0 < y ∧ y < z ∧ b = (z-y,z+y) := by
  rcases b with ⟨u,v⟩
  rw [mem_orderedFactors] at hb
  simp only [Factors] at hb
  obtain ⟨⟨hu,_,_,z,he,_⟩,hl⟩ := hb
  exact ⟨z-u,z,by omega,by omega,Prod.ext (show u = z-(z-u) by omega)
    (show v = z+(z-u) by omega)⟩

lemma toFactors_eq (hy : 0 < y) (hz : y < z) :
    toFactors ((z-y)*(z+y),y^2,z^2) = (z-y,z+y) := by
  simp [toFactors,(root_square hy).2,(root_square (hy.trans hz)).2]

lemma toTriple_eq (hz : y < z) : toTriple (z-y,z+y) = ((z-y)*(z+y),y^2,z^2) := by
  simp only [toTriple,show (z-y+(z+y))/2 = z by omega,show z-(z-y) = y by omega]

lemma axis_bijection (hB : 0 ≤ B) :
    #(axis B) = #(orderedFactors (√B)) := by
  apply card_nbij' toFactors toTriple
  · intro a ha
    obtain ⟨y,z,hy,hz,rfl⟩ := axis_repr ha
    rw [toFactors_eq hy hz]
    exact (axis_powers hB hy hz).mp ha
  · intro b hb
    obtain ⟨y,z,hy,hz,rfl⟩ := ordered_repr hb
    rw [toTriple_eq hz]
    exact (axis_powers hB hy hz).mpr hb
  · intro a ha
    obtain ⟨y,z,hy,hz,rfl⟩ := axis_repr ha
    rw [toFactors_eq hy hz,toTriple_eq hz]
  · intro b hb
    obtain ⟨y,z,hy,hz,rfl⟩ := ordered_repr hb
    rw [toTriple_eq hz,toFactors_eq hy hz]

theorem axis_count (hB : 1 ≤ B) :
    2 * #(axis B) + 1 = #(primitivePairs false (2*√B)) + 2 * #(primitivePairs true (√B)) := by
  rw [axis_bijection (zero_le_one.trans hB),order_count (one_le_sqrt.mpr hB),factorPartition]

end SquarefulTriples.Hyperbola
