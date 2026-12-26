module

public import TruthMines.Results.AffineCapSetBounds.TwoColourings

/-!
# Two simultaneous colourings of the ternary ovoid

The address space has dimension 4. Each of the 20 ovoid vectors has
a pair of colours, one for each extendable triple. There are also 16
addresses with the first colour replaced by 0, 16 with the second replaced
by 0, and 16 with **both** replaced. The last class is the gain over
attaching the usual ovoid partition to a two-block extendable product.

We check all triples of the nine boxes. When their indices are not all
equal, one of the two extendable triples or the address sets must exclude
a zero sum. This also proves disjointness of boxes, even at shared addresses.
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.SecantExtension

variable {d n a b k l : ℕ}

namespace Ovoid

open ExtendableTriple TwoColourings

/-- The box numbered 3i+j uses part i of the first triple and part j of
the second. Addresses are given as little-endian base-three codes. -/
def addresses : Fin 9 → List (Fin 81)
  | 0 => [12, 14, 15, 16, 21, 23, 24, 25, 30, 32, 33, 34, 57, 59, 60, 61]
  | 1 => [13, 17, 22, 26, 31, 35, 58, 62]
  | 2 => [10, 11, 19, 20, 28, 29, 55, 56]
  | 3 => [13, 17, 22, 26, 31, 35, 58, 62]
  | 4 => [48, 50, 51, 52, 66, 68, 69, 70]
  | 5 => [9, 18, 27, 54]
  | 6 => [39, 41, 42, 43, 75, 77, 78, 79]
  | 7 => [40, 44, 76, 80]
  | 8 => [37, 38, 73, 74]

def pred (i : Fin 9) (x : Fin 81) : Bool := (addresses i).contains x

set_option maxHeartbeats 3000000 in
private theorem compatibility : ∀ i j r : Fin 9, i ≤ j → j ≤ r → i ≠ r →
    blocked (row i) (row j) (row r) = true ∨
    blocked (col i) (col j) (col r) = true ∨
    checkAvoidSum4 (pred i) (pred j) (pred r) = true := by decide +kernel

def pattern : Pattern 4 where
  addr i := lift4 (pred i)
  addr_cap := by
    have check : ∀ i, checkCapPred4 (pred i) = true := by decide +kernel
    exact fun i => lift4_isCapSet (check i)
  compatible := by
    intro i j r hij hjr hir
    exact (compatibility i j r hij hjr hir).imp_right (Or.imp_right lift4_avoid_zero_sum)

/-- Ignoring both extensions recovers the standard ovoid. -/
theorem original_addresses :
    pattern.addr 4 ∪ pattern.addr 5 ∪ pattern.addr 7 ∪ pattern.addr 8 =
      ovoidSetOne ∪ ovoidSetTwo := by
  have check : ∀ c, (pred 4 c || pred 5 c || pred 7 c || pred 8 c) =
      (predOvoidOne c || predOvoidTwo c) := by decide +kernel
  simp only [pattern, ovoidSetOne, ovoidSetTwo, union_lift4]
  exact congrArg lift4 (funext check)

variable (T : ExtendableTriple d a b) (U : ExtendableTriple n k l)

theorem card : (pattern.cap T U).card = a * k * 20 + (b * k + a * l + b * l) * 16 := by
  have count : ∀ i, ((List.finRange 81).filter (pred i)).length = (addresses i).length :=
    by decide +kernel
  rw [Pattern.card]
  simp only [pattern, card_lift4, count]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change b*l*16 + (b*k*8 + (b*k*8 + (a*l*8 + (a*k*8 + (a*k*4 +
    (a*l*8 + (a*k*4 + a*k*4))))))) = _
  ring

theorem zero_notMem : 0 ∉ pattern.cap T U := by
  have check : ∀ i, pred i 0 = false := by decide
  intro hz
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨_, _, y, hy, h⟩ := mem_concatSet.mp hi
  have he : y = 0 := by
    rw [← rightProj_concatVec (m := d+n) (r := 4) _ y, h]
    rfl
  subst y
  have hp := mem_lift4.mp hy
  exact Bool.false_ne_true ((check i).symm.trans hp)

theorem symmetric (hT : T.Symmetric) (hU : U.Symmetric) : NegClosed (pattern.cap T U) := by
  have check : ∀ i, ((List.finRange 81).filter (pred i)).all
    (fun c => pred i (negSum4 c 0)) = true := by decide +kernel
  refine ⟨fun x hx => ?_⟩
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
  have ha : NegClosed (lift4 (pred i)) := by
    refine ⟨fun y hy => ?_⟩
    rw [mem_lift4, encode4_neg]
    exact List.all_eq_true.mp (check i) _ (List.mem_filter.mpr
      ⟨List.mem_finRange _, mem_lift4.mp hy⟩)
  exact Finset.mem_biUnion.mpr ⟨i, hi, (negClosed_concat
    (negClosed_concat (hT.part (row i)) (hU.part (col i))) ha).mem_neg x hx⟩

end Ovoid
end TruthMines.Results.AffineCapSetBounds.SecantExtension
