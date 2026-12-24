module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwentyTwo
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DegreeTwo

/-!
# Removing two bad fibers at once

Use the character which changes sheet at the third generator and
the vertex. The other three generators have two preimages each.
At each of the two lifts of the ordinary point one inserts two
copies of the same reflection. The resulting word on ten meridians
has product one on the full K3 lattice.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tangent

variable {B : Rect 22 8} {P : Rect 22 1} {S T X Y Z : Sq 22}
    {x z : Sq 8} {G : Sq 8}

theorem Good.conjugate (h : Good B P z Z) (k : Action B P x X) :
    Good B P (x * z * x) (X * Z * X) := by
  obtain ⟨n,V,hV⟩ := h.roots
  have he : Xᵀ * lattice = lattice * X := by
    conv_rhs => rw [← k.form]
    rw [Matrix.mul_assoc _ X X, k.order, Matrix.mul_one]
  apply good_of_roots (V:=X * V)
  · constructor
    · rw [Matrix.transpose_mul, Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc _ X,
        Matrix.mul_assoc Vᵀ, k.form]
      exact hV.orthogonal
    · rw [hV.action, Matrix.transpose_mul, Matrix.mul_assoc Vᵀ, he,
        mul_add, Matrix.mul_one, add_mul, k.order]
      simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc,k.action,← Matrix.mul_assoc Z B,h.action]
    rw [← Matrix.mul_assoc X B, k.action]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc,k.fixed,h.fixed]

/-- The incoming six lifts, followed by the two pairs on the ordinary disks. -/
def word {n : ℕ} (s t x y z : Sq n) : Sq n :=
  s*t*(x*y*x)*(x*s*x)*(x*t*x)*y*z*z*(x*z*x)*(x*z*x)

theorem word_one (h : Marked G B P S T X Y Z) : word S T X Y Z = 1 := by
  have hz := (h.extra.conjugate h.third).order
  unfold word
  rw [Matrix.mul_assoc _ (X*Z*X) _, hz, Matrix.mul_one, Matrix.mul_assoc _ Z _,
    h.extra.order, Matrix.mul_one]
  have hs (M : Sq 22) : X * (X * M) = M := by
    rw [← Matrix.mul_assoc,h.third.order,Matrix.one_mul]
  simpa only [sq,Matrix.mul_assoc,hs] using h.vertex

structure Ten (G : Sq 8) (B : Rect 22 8) (P : Rect 22 1)
    (S T X Y Z : Sq 22) : Prop extends Marked G B P S T X Y Z where
  fourth' : Good B P (turn3 * turn4 * turn3) (X * Y * X)
  first' : Good B P (turn3 * turn1 * turn3) (X * S * X)
  second' : Good B P (turn3 * turn2 * turn3) (X * T * X)
  extra' : Good B P (turn3 * turn5 * turn3) (X * Z * X)
  relation : word S T X Y Z = 1

theorem ten (h : Realized G) : ∃ B P S T X Y Z, Ten G B P S T X Y Z := by
  obtain ⟨B,P,S,T,X,Y,Z,g⟩ := h
  exact ⟨B,P,S,T,X,Y,Z,g,g.fourth.conjugate g.third,g.first.conjugate g.third,
    g.second.conjugate g.third,g.extra.conjugate g.third,word_one g⟩

theorem simultaneous :
    (∃ B P S T X Y Z, Ten firstGram B P S T X Y Z) ∧
    (∃ B P S T X Y Z, Ten secondGram B P S T X Y Z) ∧
    word turn1 turn2 turn3 turn4 turn5 = 1 := by
  refine ⟨ten Lower.realized,ten Upper.realized,?_⟩
  unfold word
  apply Entries.ext
  simp only [product_eval, Matrix.transpose_mul,Matrix.transpose_transpose]
  decide +kernel

end Tangent

end Bend

end

end TruthMines.ElevenTwist
