import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator

/-!
# Zero-Reduction Tile-Shard Splitting Combinators

Allows splitting large `checkLocalProductTileShard` leaf certificates into independent
sub-shards (`checkFastRPackedRange` plus sub-batches of `checkProductTileBatch`) while
preserving the exact definitional `List TileSpec` list and shard theorem signature.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

private theorem bcond_false_eq_true_iff (b c : Bool) :
    bcond b c false = true ↔ b = true ∧ c = true := by
  cases b <;> cases c <;> decide

theorem checkProductTileBatch_append
    {sepLByA : BST (BST Nat)} {sepRPacked rowsPacked : BST Nat}
    {sepGByA : BST (BST Nat)} {nG : Nat} {xs ys : List TileSpec}
    (hx : checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG xs = true)
    (hy : checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG ys = true) :
    checkProductTileBatch sepLByA sepRPacked rowsPacked sepGByA nG (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons t ts ih =>
      rcases (bcond_false_eq_true_iff _ _).mp hx with ⟨hHead, hTail⟩
      exact (bcond_false_eq_true_iff _ _).mpr ⟨hHead, ih hTail⟩

theorem checkLocalProductTileShard_of_split
    {nR nG : Nat} {sepLByA sepRByA : BST (BST Nat)}
    {locSepR rowsPacked : BST Nat} {sepGByA : BST (BST Nat)}
    {xs ys : List TileSpec}
    (hR : checkFastRPackedRange nR 0 nR locSepR sepRByA = true)
    (hX : checkProductTileBatch sepLByA locSepR rowsPacked sepGByA nG xs = true)
    (hY : checkProductTileBatch sepLByA locSepR rowsPacked sepGByA nG ys = true) :
    checkLocalProductTileShard nR nG sepLByA sepRByA locSepR rowsPacked sepGByA (xs ++ ys) = true :=
  (bcond_false_eq_true_iff _ _).mpr ⟨hR, checkProductTileBatch_append hX hY⟩

theorem checkLocalProductTileShard_of_split_three
    {nR nG : Nat} {sepLByA sepRByA : BST (BST Nat)}
    {locSepR rowsPacked : BST Nat} {sepGByA : BST (BST Nat)}
    {xs ys zs : List TileSpec}
    (hR : checkFastRPackedRange nR 0 nR locSepR sepRByA = true)
    (hX : checkProductTileBatch sepLByA locSepR rowsPacked sepGByA nG xs = true)
    (hY : checkProductTileBatch sepLByA locSepR rowsPacked sepGByA nG ys = true)
    (hZ : checkProductTileBatch sepLByA locSepR rowsPacked sepGByA nG zs = true) :
    checkLocalProductTileShard nR nG sepLByA sepRByA locSepR rowsPacked sepGByA (xs ++ ys ++ zs) = true :=
  checkLocalProductTileShard_of_split hR (checkProductTileBatch_append hX hY) hZ

end TruthMines.ShannonCapacitySevenCycle
