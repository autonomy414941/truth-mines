module

public import TruthMines.Results.SymplecticTorus.Statement
import TruthMines.Results.SymplecticTorus.Shifted
import TruthMines.Results.SymplecticTorus.Gain
import TruthMines.Results.SymplecticTorus.Minors
import TruthMines.Results.SymplecticTorus.NoSector
import TruthMines.Results.SymplecticTorus.Converse
import Mathlib.Tactic.NormNum

/-!
# Recognition of generalized Kummer blocks

Proof guide for `generalizedKummer`. The normal of an age-one fixed locus is a
quaternionic line. Call two such lines neighbors when the squared cosine
of their angle is one quarter.

1. `Scale`, `Angles`, `Twist`, `Cubic` and `Rigidity` use the action on the
   lattice to constrain pairs of lines. For order three, two integral
   isometries on a normal send a shortest vector to points whose squared
   distances from it sum to its squared length. One fixes it, giving a
   central cube on the plane. The pair tests for both parts of degree
   three leave one conjugacy class of involutions. A neighboring pair
   forces connectedness since the two displacements compose to the
   identity on the first normal. Only after this step can one replace
   the stabilizer of a component by the full centralizer.
2. `Contraction` through `Fixed` also handle the case when only an
   invariant three-form is given. Contraction with the Kähler bivector
   on one normal produces a nonzero centralizer-fixed covector.
3. `Circuit` through `Transport` use three pairwise neighboring lines.
   The square of the product of the three reflections centralizes the
   middle one. Equality in a sum of squares gives a common projected
   vector up to sign. This also excludes the other intermediate angles
   and forces all the returns to be scalar.
4. In `Seed`, take a centralizer-fixed vector v, a neighbor h and the
   vector u obtained by applying the h and g displacements to v. On the
   orbit of v + u the element g only interchanges v + u and v - u.
   `Vertices` and `Blocks` recover the partition and its transpositions.
   `Projection` through `Reconstruction` turn this orbit into quaternionic
   coordinates. The difference along the initial edge is exactly the
   displacement of g. This gives the integral lattice inclusions.
5. `Origin` and `AffineShifts` solve for the origin using one vertex in
   each block. Swaps fixing the origin then force all affine shifts to
   be blockwise diagonal modulo the factor lattice. In `Converse` a
   centered indicator of the two moved vertices supplies a nonzero
   centralizer-fixed vector for a transposition.
6. `Transfer` through `Minors` extend forms from the normal by summing
   pullbacks. The multiplier on restriction is the sum of squares of the
   return scalars. A normal vector annihilating the restricted two-form
   annihilates the original form. This is used in proving injectivity.
   One more dimension comes from the connected sector.
   In the absence of sectors, `Intertwiner` through `NoSector` bound the
   space of invariant two-forms by six using the symmetric commutant.
7. `FixedDimension` and `UpperCubics` give upper bounds of four by
   displacement and contraction. In `Gain` the difference of two
   evaluations of an averaged wedge is strictly positive. Both
   summands of degree three are therefore nonzero quaternionic spaces.
8. `SumZero` through `Shifted` exhibit a torus with four sum-zero blocks
   of three points. The tetrahedral group permutes the blocks. Its action
   on opposite edge pairs gives a character modulo three. The associated
   diagonal translations give a three-cycle with no fixed point, while a
   transposition in one block still has a connected fixed sector.
-/

namespace TruthMines.Results.SymplecticTorus

open Module

public theorem generalizedKummer : Claim.generalizedKummer := by
  refine ⟨?_, Tetrahedron.attained⟩
  intro V G _ _ _ _ _ Λ _ _ A
  have positive (hk : A.kummer) :
      (Nontrivial A.orbThird ∧ ∃ g x, A.sector g x) ∧
      7 ≤ Module.rank ℚ A.orbSecond ∧ A.profile := by
    obtain ⟨ht,g,x,hx⟩ := Action.mirror_of_kummer hk
    obtain ⟨hf,h₂⟩ := Action.exact_dimensions ht hx
    obtain ⟨hfin,h₃,hu,hs⟩ := Action.third_dim ht hx
    have hn : Nontrivial A.orbThird := by
      let : AddCommGroup A.orbThird := Module.addCommMonoidToAddCommGroup ℝ
      exact finrank_pos_iff.mp (by rw [h₃]; decide)
    refine ⟨⟨hn,g,x,hx⟩,?_,h₂,h₃,hu,hs,?_⟩
    · rw [← finrank_eq_rank,h₂]
      norm_num
    · intro h y hy
      obtain ⟨hi,hc,ha⟩ := Action.rigidity ht (show A.Mirror h from ⟨y,hy⟩)
      exact ⟨⟨hi,fun z hz => hc _ _ hz hy,fun k w hw => ha k ⟨w,hw⟩⟩,
        Action.canonical_restriction ht hy,Action.restriction_radical ht hy⟩
  refine ⟨⟨fun hk => (positive hk).1,?_⟩,⟨fun hk =>
    ⟨(positive hk).1.1,(positive hk).2.1⟩,?_⟩,fun hk => (positive hk).2.2⟩
  · rintro ⟨hn,g,x,hx⟩
    exact Action.kummer_of_mirror (Action.detected hn) (g := g) ⟨x,hx⟩
  · rintro ⟨hn,hr⟩
    by_cases h : ∃ g x, A.sector g x
    · obtain ⟨g,x,hx⟩ := h
      exact Action.kummer_of_mirror (Action.detected hn) (g := g) ⟨x,hx⟩
    push Not at h
    obtain ⟨hf,hb⟩ := Action.no_sector h
    rw [← finrank_eq_rank] at hr
    have hl : 7 ≤ finrank ℚ A.orbSecond := by exact_mod_cast hr
    exact (absurd (hl.trans hb) (by decide))

end TruthMines.Results.SymplecticTorus
