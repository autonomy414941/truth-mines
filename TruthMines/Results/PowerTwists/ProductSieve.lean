module

public import TruthMines.Results.SquarefreeBoxes.Results
import Mathlib.Algebra.MvPolynomial.Division

/-!
# A positive proportion of squarefree products

Apply the strong rectangular density theorem to the product of
the coordinates. This enforces pairwise coprimality even for
boxes with vastly different side lengths.
-/

@[expose] public section

open Filter MvPolynomial Finset SquarefreeBoxes
open scoped Classical Topology

noncomputable section

namespace PowerTwists

variable {ι : Type} [Fintype ι]

def admissible (A : ι → ℕ) := (rect A).filter (fun x => Squarefree (∏ i, x i))

lemma mem_admissible {A x : ι → ℕ} : x ∈ admissible A ↔ (∀ i, x i < A i) ∧ Squarefree (∏ i, x i) :=
  by simp [admissible]

private def coordinateProduct (ι : Type) [Fintype ι] : MvPolynomial ι ℤ := ∏ i, X i

private lemma product_simple :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (coordinateProduct ι)) := by
  simp only [coordinateProduct,map_prod,map_X]
  apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun _ _ => X_prime.squarefree)
  intro i _ j _ h
  exact X_prime.irreducible.isRelPrime_iff_not_dvd.mpr (mt X_dvd_X.mp h)

private lemma product_output (x : ι → ℕ) :
    output (coordinateProduct ι) x = (↑(∏ i, x i) : ℤ) := by
  simp [output,coordinateProduct]

theorem product_density (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ A : ι → ℕ, (∀ i, N ≤ A i) →
      c * (∏ i, (A i:ℝ)) ≤ #(admissible A) := by
  let F := coordinateProduct ι
  have hp : 0 < density F := by
    apply (results product_simple (show (0:ℝ) < 1 by norm_num)).2.2.1.mpr
    intro p
    refine ⟨fun _ => 1,?_⟩
    rw [product_output]
    simp only [prod_const_one,Nat.cast_one,← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_one]
    exact fun h => p.property.not_dvd_one ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((strong_density (α := ι) product_simple).eventually (lt_mem_nhds (half_lt_self hp)))
  obtain ⟨N,hN⟩ := (Set.finite_range B).bddAbove
  refine ⟨density F/2,half_pos hp,N+1,?_⟩
  intro A hA
  have hu := hB A (fun i => (hN (Set.mem_range_self i)).trans ((Nat.le_succ N).trans (hA i)))
  have ha : 0 < #(rect A) := rect_pos (Nat.succ_pos N) hA
  have he : rectCount F A = #(admissible A) := by
    simp only [F,rectCount,admissible,product_output,← Int.squarefree_natAbs,Int.natAbs_natCast]
  rw [he,lt_div_iff₀ (by positivity),card_rect,Nat.cast_prod] at hu
  exact hu.le

end PowerTwists
