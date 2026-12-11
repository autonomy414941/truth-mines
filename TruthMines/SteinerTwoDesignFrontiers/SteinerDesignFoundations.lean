import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Foundations of Steiner Two-Designs, Group-Invariant Actions, and Difference-Family Certificates

Develops the pure-kernel combinatorial and group-theoretic foundations for Steiner two-designs
`S(2, k, v)` (equivalently `2-(v, k, 1)` balanced incomplete block designs):

1. **Exact Combinatorial Identities and Fisher Lower Bounds**:
   * Point replication law `r * (k - 1) = v - 1` (`steiner_replication_mul_pred`).
   * Block count law `b * (k * (k - 1)) = v * (v - 1)` (`steiner_block_count_mul`).
   * Necessary divisibility conditions `(k - 1) ∣ (v - 1)` and `(k * (k - 1)) ∣ (v * (v - 1))`
     (`steiner_admissibility_divisibility`).
   * Elementary non-triviality lower bounds `k * (k - 1) + 1 ≤ v` and `v ≤ b` for all `v > k ≥ 2`
     (`steiner_fisher_point_lower_bound`, `steiner_fisher_block_lower_bound`).

2. **Point-Regular and One-Rotational Group Actions**:
   * Left-regular (`G` acting on `G`) and one-rotational (`G` acting on `Option G = G ∪ {∞}`)
     invariance definitions in both multiplicative (`[Group G]`) and additive (`[AddGroup G]`)
     form so non-abelian obstruction theorems and additive difference-family constructions share a
     single design predicate `IsSteinerTwoDesign`.

3. **Pure-Kernel Encoded Subgroup-Coset Difference-Family Soundness Theorem**:
   * Lifts an integer-encoded subgroup `H ≤ G` of cardinality `k` together with base blocks whose
     merged-sorted ordered differences permute `[k, |G|)` directly to an explicit
     `IsAddPointRegularSteinerTwoDesign G k blocks`, enabling `O(v log v)` kernel verification via
     `decide +kernel` without `native_decide`.
-/

set_option autoImplicit false

namespace TruthMines.SteinerTwoDesignFrontiers

open scoped BigOperators

/-- A Steiner two-design `S(2, k, V)` (`2-(|V|, k, 1)` design) on point type `V` is a finite family
`blocks` of `k`-element subsets of `V` such that every pair of distinct points in `V` is contained
in a unique block of `blocks`. -/
def IsSteinerTwoDesign (V : Type*) [DecidableEq V] (k : ℕ)
    (blocks : Finset (Finset V)) : Prop :=
  (∀ B ∈ blocks, B.card = k) ∧
    (∀ x y : V, x ≠ y → ∃! B : Finset V, B ∈ blocks ∧ x ∈ B ∧ y ∈ B)

/-- Left translation of a subset `B : Finset G` by `g : G` in a multiplicative group. -/
def translateBlock {G : Type*} [Group G] [DecidableEq G] (g : G) (B : Finset G) : Finset G :=
  B.image (fun x => g * x)

/-- Additive translation of a subset `B : Finset G` by `g : G` in an additive group. -/
def translateAddBlock {G : Type*} [AddGroup G] [DecidableEq G] (g : G) (B : Finset G) :
    Finset G :=
  B.image (fun x => g + x)

/-- One-rotational left action of `g : G` on a block `B : Finset (Option G)`, fixing `none` (`∞`)
and left-multiplying finite points `some x` by `g`. -/
def translateRotationalBlock {G : Type*} [Group G] [DecidableEq G]
    (g : G) (B : Finset (Option G)) : Finset (Option G) :=
  B.image (Option.map (fun x => g * x))

/-- Additive one-rotational translation of `B : Finset (Option G)` by `g : G`. -/
def translateAddRotationalBlock {G : Type*} [AddGroup G] [DecidableEq G]
    (g : G) (B : Finset (Option G)) : Finset (Option G) :=
  B.image (Option.map (fun x => g + x))

/-- A Steiner two-design on a multiplicative group `G` that is invariant under left translations. -/
def IsPointRegularSteinerTwoDesign (G : Type*) [Group G] [DecidableEq G]
    (k : ℕ) (blocks : Finset (Finset G)) : Prop :=
  IsSteinerTwoDesign G k blocks ∧
    ∀ g : G, ∀ B ∈ blocks, translateBlock g B ∈ blocks

/-- A Steiner two-design on an additive group `G` that is invariant under translations. -/
def IsAddPointRegularSteinerTwoDesign (G : Type*) [AddGroup G] [DecidableEq G]
    (k : ℕ) (blocks : Finset (Finset G)) : Prop :=
  IsSteinerTwoDesign G k blocks ∧
    ∀ g : G, ∀ B ∈ blocks, translateAddBlock g B ∈ blocks

/-- A one-rotational Steiner two-design on `Option G = G ∪ {∞}` over a multiplicative group `G`. -/
def IsOneRotationalSteinerTwoDesign (G : Type*) [Group G] [DecidableEq G]
    (k : ℕ) (blocks : Finset (Finset (Option G))) : Prop :=
  IsSteinerTwoDesign (Option G) k blocks ∧
    ∀ g : G, ∀ B ∈ blocks, translateRotationalBlock g B ∈ blocks

/-- A one-rotational Steiner two-design on `Option G = G ∪ {∞}` over an additive group `G`. -/
def IsAddOneRotationalSteinerTwoDesign (G : Type*) [AddGroup G] [DecidableEq G]
    (k : ℕ) (blocks : Finset (Finset (Option G))) : Prop :=
  IsSteinerTwoDesign (Option G) k blocks ∧
    ∀ g : G, ∀ B ∈ blocks, translateAddRotationalBlock g B ∈ blocks

section BasicTranslationLemmas

variable {G : Type*} [DecidableEq G]

@[simp]
lemma mem_translateBlock [Group G] (g : G) (B : Finset G) (x : G) :
    x ∈ translateBlock g B ↔ g⁻¹ * x ∈ B := by
  simp only [translateBlock, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨g⁻¹ * x, hx, by simp⟩

@[simp]
lemma card_translateBlock [Group G] (g : G) (B : Finset G) :
    (translateBlock g B).card = B.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact mul_left_cancel hab

@[simp]
lemma translateBlock_one [Group G] (B : Finset G) :
    translateBlock (1 : G) B = B := by
  ext x
  simp

@[simp]
lemma translateBlock_mul [Group G] (g h : G) (B : Finset G) :
    translateBlock (g * h) B = translateBlock g (translateBlock h B) := by
  ext x
  simp [mul_assoc]

@[simp]
lemma mem_translateAddBlock [AddGroup G] (g : G) (B : Finset G) (x : G) :
    x ∈ translateAddBlock g B ↔ -g + x ∈ B := by
  simp only [translateAddBlock, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨-g + x, hx, by simp⟩

@[simp]
lemma card_translateAddBlock [AddGroup G] (g : G) (B : Finset G) :
    (translateAddBlock g B).card = B.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact add_left_cancel hab

@[simp]
lemma translateAddBlock_zero [AddGroup G] (B : Finset G) :
    translateAddBlock (0 : G) B = B := by
  ext x
  simp

@[simp]
lemma translateAddBlock_add [AddGroup G] (g h : G) (B : Finset G) :
    translateAddBlock (g + h) B = translateAddBlock g (translateAddBlock h B) := by
  ext x
  simp [add_assoc]

@[simp]
lemma none_mem_translateRotationalBlock [Group G] (g : G) (B : Finset (Option G)) :
    (none : Option G) ∈ translateRotationalBlock g B ↔ (none : Option G) ∈ B := by
  simp only [translateRotationalBlock, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hmap⟩
    cases y with
    | none => exact hy
    | some _ => simp at hmap
  · intro hnone
    exact ⟨none, hnone, rfl⟩

@[simp]
lemma some_mem_translateRotationalBlock [Group G] (g : G) (B : Finset (Option G)) (x : G) :
    some x ∈ translateRotationalBlock g B ↔ some (g⁻¹ * x) ∈ B := by
  simp only [translateRotationalBlock, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hmap⟩
    cases y with
    | none => simp at hmap
    | some z =>
        simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        simpa using hy
  · intro hx
    exact ⟨some (g⁻¹ * x), hx, by simp⟩

@[simp]
lemma card_translateRotationalBlock [Group G] (g : G) (B : Finset (Option G)) :
    (translateRotationalBlock g B).card = B.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some _ => simp at hab
  | some _ =>
      cases b with
      | none => simp at hab
      | some _ =>
          simp at hab
          exact congrArg some hab

@[simp]
lemma translateRotationalBlock_one [Group G] (B : Finset (Option G)) :
    translateRotationalBlock (1 : G) B = B := by
  ext x
  cases x <;> simp

@[simp]
lemma translateRotationalBlock_mul [Group G] (g h : G) (B : Finset (Option G)) :
    translateRotationalBlock (g * h) B =
      translateRotationalBlock g (translateRotationalBlock h B) := by
  ext x
  cases x <;> simp [mul_assoc]

end BasicTranslationLemmas

section CombinatorialIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Two blocks in a Steiner two-design sharing two distinct points are equal. -/
lemma IsSteinerTwoDesign.eq_of_mem_pair {k : ℕ} {blocks : Finset (Finset V)}
    (hD : IsSteinerTwoDesign V k blocks) {Bfirst Bsecond : Finset V}
    (hBf : Bfirst ∈ blocks) (hBs : Bsecond ∈ blocks) {x y : V} (hxy : x ≠ y)
    (hxf : x ∈ Bfirst) (hyf : y ∈ Bfirst) (hxs : x ∈ Bsecond) (hys : y ∈ Bsecond) :
    Bfirst = Bsecond := by
  obtain ⟨B, _, huniq⟩ := hD.2 x y hxy
  have hfirst : Bfirst = B := huniq Bfirst ⟨hBf, hxf, hyf⟩
  have hsecond : Bsecond = B := huniq Bsecond ⟨hBs, hxs, hys⟩
  exact hfirst.trans hsecond.symm

/-- Exact point-replication law: every point `x : V` in an `S(2, k, v)` lies in `r` blocks where
`r * (k - 1) = v - 1`. -/
theorem steiner_replication_mul_pred {k : ℕ} {blocks : Finset (Finset V)}
    (hk : 1 ≤ k) (hD : IsSteinerTwoDesign V k blocks) (x : V) :
    (blocks.filter (fun B => x ∈ B)).card * (k - 1) = Fintype.card V - 1 := by
  have hpart : (blocks.filter (fun B => x ∈ B)).biUnion (fun B => B.erase x) =
      Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨B, ⟨_, _⟩, hyx, _⟩
      exact hyx
    · intro hyx
      obtain ⟨B, ⟨hB, hxB, hyB⟩, _⟩ := hD.2 x y hyx.symm
      exact ⟨B, ⟨hB, hxB⟩, hyx, hyB⟩
  have hdisj : ((blocks.filter (fun B => x ∈ B)) : Set (Finset V)).PairwiseDisjoint
      (fun B => B.erase x) := by
    intro Bfirst hBf Bsecond hBs hne
    simp only [Finset.mem_coe, Finset.mem_filter] at hBf hBs
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hyf hys
    rw [Finset.mem_erase] at hyf hys
    exact hne (hD.eq_of_mem_pair hBf.1 hBs.1 hyf.1.symm hBf.2 hyf.2 hBs.2 hys.2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    at hcard
  have hsum : ∑ B ∈ blocks.filter (fun B => x ∈ B), (B.erase x).card =
      (blocks.filter (fun B => x ∈ B)).card * (k - 1) := by
    rw [Finset.sum_const_nat]
    intro B hB
    rw [Finset.mem_filter] at hB
    rw [Finset.card_erase_of_mem hB.2, hD.1 B hB.1]
  have _ := hk
  omega

/-- Exact total block-count identity: `b * (k * (k - 1)) = v * (v - 1)`. -/
theorem steiner_block_count_mul {k : ℕ} {blocks : Finset (Finset V)}
    (hk : 1 ≤ k) (hD : IsSteinerTwoDesign V k blocks) :
    blocks.card * (k * (k - 1)) = Fintype.card V * (Fintype.card V - 1) := by
  have hdouble : ∑ x : V, (blocks.filter (fun B => x ∈ B)).card = blocks.card * k := by
    calc
      ∑ x : V, (blocks.filter (fun B => x ∈ B)).card
          = ∑ x : V, ∑ B ∈ blocks, (if x ∈ B then (1 : ℕ) else 0) := by
              congr 1; ext x; rw [Finset.card_filter]
      _ = ∑ B ∈ blocks, ∑ x : V, (if x ∈ B then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ B ∈ blocks, B.card := by
              congr 1; ext B
              rw [← Finset.card_filter]
              congr 1; ext x; simp
      _ = blocks.card * k := by
              rw [Finset.sum_const_nat]
              intro B hB
              exact hD.1 B hB
  calc
    blocks.card * (k * (k - 1))
        = (blocks.card * k) * (k - 1) := (Nat.mul_assoc blocks.card k (k - 1)).symm
    _ = (∑ x : V, (blocks.filter (fun B => x ∈ B)).card) * (k - 1) := by rw [← hdouble]
    _ = ∑ x : V, (blocks.filter (fun B => x ∈ B)).card * (k - 1) := by rw [Finset.sum_mul]
    _ = ∑ _x : V, (Fintype.card V - 1) := by
          congr 1; ext x; exact steiner_replication_mul_pred hk hD x
    _ = Fintype.card V * (Fintype.card V - 1) := by
          simp [Finset.sum_const, Finset.card_univ]

/-- Necessary divisibility laws for Steiner two-designs `S(2, k, v)`:
`(k - 1) ∣ (v - 1)` and `(k * (k - 1)) ∣ (v * (v - 1))`. -/
theorem steiner_admissibility_divisibility {k : ℕ} {blocks : Finset (Finset V)}
    (hk : 1 ≤ k) (hV : Nonempty V) (hD : IsSteinerTwoDesign V k blocks) :
    (k - 1) ∣ (Fintype.card V - 1) ∧
      (k * (k - 1)) ∣ (Fintype.card V * (Fintype.card V - 1)) := by
  obtain ⟨xbase⟩ := hV
  refine ⟨⟨(blocks.filter (fun B => xbase ∈ B)).card, ?_⟩, ⟨blocks.card, ?_⟩⟩
  · rw [mul_comm, steiner_replication_mul_pred hk hD xbase]
  · rw [mul_comm (k * (k - 1)) blocks.card, steiner_block_count_mul hk hD]

/-- Fisher point lower bound for non-trivial Steiner two-designs: if `2 ≤ k < v`, then every point
outside a block `B` lies on at least `k` distinct blocks (one through each point of `B`), forcing
`k * (k - 1) + 1 ≤ v`. -/
theorem steiner_fisher_point_lower_bound {k : ℕ} {blocks : Finset (Finset V)}
    (hk : 2 ≤ k) (hkv : k < Fintype.card V) (hD : IsSteinerTwoDesign V k blocks) :
    k * (k - 1) + 1 ≤ Fintype.card V := by
  have hcard_ge_two : 2 ≤ Fintype.card V := by omega
  have ⟨xfirst, xsecond, hne⟩ : ∃ xfirst xsecond : V, xfirst ≠ xsecond := by
    by_contra hno
    have hsub : Subsingleton V := ⟨fun a b => by
      by_contra hab
      exact hno ⟨a, b, hab⟩⟩
    have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨Bbase, ⟨hBbase, _, _⟩, _⟩ := hD.2 xfirst xsecond hne
  have hBbase_lt : Bbase.card < (Finset.univ : Finset V).card := by
    rw [hD.1 Bbase hBbase, Finset.card_univ]
    exact hkv
  obtain ⟨p, _, hpBbase⟩ := Finset.exists_mem_notMem_of_card_lt_card hBbase_lt
  classical
  let blockThrough : V → Finset V := fun y =>
    if hpy : p ≠ y then Classical.choose (hD.2 p y hpy) else ∅
  have hbt : ∀ {y : V} (hpy : p ≠ y),
      blockThrough y = Classical.choose (hD.2 p y hpy) := fun hpy =>
    dite_eq_left_of_eq_true (eq_true hpy)
  have hmem_filter : ∀ y ∈ Bbase, blockThrough y ∈ blocks.filter (fun B => p ∈ B) := by
    intro y hy
    have hpy : p ≠ y := fun h => hpBbase (h ▸ hy)
    have hspec := (Classical.choose_spec (hD.2 p y hpy)).1
    rw [hbt hpy, Finset.mem_filter]
    exact ⟨hspec.1, hspec.2.1⟩
  have hinj : Set.InjOn blockThrough (Bbase : Set V) := by
    intro yfirst hyf ysecond hys heq
    by_contra hyne
    have hpyf : p ≠ yfirst := fun h => hpBbase (h ▸ hyf)
    have hpys : p ≠ ysecond := fun h => hpBbase (h ▸ hys)
    have hsf := (Classical.choose_spec (hD.2 p yfirst hpyf)).1
    have hss := (Classical.choose_spec (hD.2 p ysecond hpys)).1
    rw [hbt hpyf, hbt hpys] at heq
    have hys_in_first : ysecond ∈ Classical.choose (hD.2 p yfirst hpyf) := heq ▸ hss.2.2
    have hBeq := hD.eq_of_mem_pair hBbase hsf.1 hyne hyf hys hsf.2.2 hys_in_first
    exact hpBbase (hBeq.symm ▸ hsf.2.1)
  have hkle : k ≤ (blocks.filter (fun B => p ∈ B)).card := by
    rw [← hD.1 Bbase hBbase]
    exact Finset.card_le_card_of_injOn blockThrough hmem_filter hinj
  have hrep := steiner_replication_mul_pred (by omega : 1 ≤ k) hD p
  have hmul : k * (k - 1) ≤ Fintype.card V - 1 := by
    rw [← hrep]
    exact Nat.mul_le_mul_right (k - 1) hkle
  omega

/-- Fisher's inequality `v ≤ b` for every non-trivial Steiner two-design (`2 ≤ k < v`). -/
theorem steiner_fisher_block_lower_bound {k : ℕ} {blocks : Finset (Finset V)}
    (hk : 2 ≤ k) (hkv : k < Fintype.card V) (hD : IsSteinerTwoDesign V k blocks) :
    Fintype.card V ≤ blocks.card := by
  have hv_lb := steiner_fisher_point_lower_bound hk hkv hD
  have hb_eq := steiner_block_count_mul (by omega : 1 ≤ k) hD
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : Fintype.card V * (k * (k - 1)) ≤ blocks.card * (k * (k - 1)) := by
    rw [hb_eq]
    apply Nat.mul_le_mul_left
    omega
  exact Nat.le_of_mul_le_mul_right hmul hpos

end CombinatorialIdentities

section EncodedCosetDifferenceFamily

/-- Flattened list of encoded non-diagonal differences `enc (dec u - dec v)` across all base block
code lists `L ∈ baseCodes`. -/
def orderedDiffCodes {G : Type*} [AddGroup G] (enc : G → ℕ) (dec : ℕ → G)
    (baseCodes : List (List ℕ)) : List ℕ :=
  baseCodes.flatMap (fun L =>
    L.flatMap (fun u => (L.erase u).map (fun v => enc (dec u - dec v))))

/-- All blocks constructed from an additive subgroup `H ≤ G` (its cosets) together with all
`G`-translates of the base blocks decoded from `baseCodes`. -/
def buildCosetDifferenceDesignBlocks {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] (dec : ℕ → G)
    (baseCodes : List (List ℕ)) : Finset (Finset G) :=
  let subgroupBlock : Finset G := Finset.univ.filter (· ∈ H)
  let cosetBlocks : Finset (Finset G) :=
    Finset.univ.image (fun g => translateAddBlock g subgroupBlock)
  let baseFinsets : Finset (Finset G) :=
    (baseCodes.toFinset).biUnion (fun L =>
      Finset.univ.image (fun g => translateAddBlock g (L.toFinset.image dec)))
  cosetBlocks ∪ baseFinsets

private lemma list_flatMap_nodup_unique {α β : Type*} [DecidableEq α] [DecidableEq β]
    {xs : List α} {f : α → List β} {y : β}
    (hxs : xs.Nodup) (hnodup : (xs.flatMap f).Nodup)
    {afirst asecond : α} (haf : afirst ∈ xs) (has : asecond ∈ xs)
    (hyf : y ∈ f afirst) (hys : y ∈ f asecond) : afirst = asecond := by
  induction xs with
  | nil => simp at haf
  | cons x rest ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.nodup_append] at hnodup
      simp only [List.mem_cons] at haf has
      rcases haf with rfl | haf_rest
      · rcases has with rfl | has_rest
        · rfl
        · have hy_rest : y ∈ rest.flatMap f := List.mem_flatMap.mpr ⟨asecond, has_rest, hys⟩
          exact False.elim (hnodup.2.2 y hyf y hy_rest rfl)
      · rcases has with rfl | has_rest
        · have hy_rest : y ∈ rest.flatMap f := List.mem_flatMap.mpr ⟨afirst, haf_rest, hyf⟩
          exact False.elim (hnodup.2.2 y hys y hy_rest rfl)
        · exact ih hxs.2 hnodup.2.1 haf_rest has_rest

/-- General pure-kernel soundness theorem for subgroup-coset + difference-family Steiner
two-designs: if `enc : G → ℕ` and `dec : ℕ → G` establish a bijection between `G` and `[0, N)`
mapping the additive subgroup `H` onto `[0, k)`, and if the ordered differences of `baseCodes`
form a permutation of `List.range' k (N - k)`, then
`buildCosetDifferenceDesignBlocks H dec baseCodes` is an additive point-regular `S(2, k, |G|)`
design. -/
theorem isAddPointRegularSteinerTwoDesign_of_encoded_coset_difference_family
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (k totalCard : ℕ) (enc : G → ℕ) (dec : ℕ → G)
    (hdec_enc : ∀ g : G, dec (enc g) = g)
    (henc_lt : ∀ g : G, enc g < totalCard)
    (henc_dec : ∀ n : ℕ, n < totalCard → enc (dec n) = n)
    (hk_le : k ≤ totalCard)
    (hH_iff : ∀ g : G, g ∈ H ↔ enc g < k)
    (baseCodes : List (List ℕ))
    (hbase_nodup : baseCodes.Nodup)
    (hbase_wf : ∀ L ∈ baseCodes, L.length = k ∧ L.Nodup ∧ ∀ c ∈ L, c < totalCard)
    (hperm : (orderedDiffCodes enc dec baseCodes).Perm (List.range' k (totalCard - k))) :
    IsAddPointRegularSteinerTwoDesign G k
      (buildCosetDifferenceDesignBlocks H dec baseCodes) := by
  have hdiff_nodup : (orderedDiffCodes enc dec baseCodes).Nodup :=
    hperm.nodup_iff.mpr List.nodup_range'
  have hdiff_mem : ∀ d : ℕ, d ∈ orderedDiffCodes enc dec baseCodes ↔ k ≤ d ∧ d < totalCard := by
    intro d
    rw [hperm.mem_iff, List.mem_range'_1]
    omega
  let Hfin : Finset G := Finset.univ.filter (· ∈ H)
  have hH_eq_image : Hfin = (Finset.range k).image dec := by
    ext g
    simp only [Hfin, Finset.mem_filter, Finset.mem_univ, true_and, hH_iff,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hlt
      exact ⟨enc g, hlt, hdec_enc g⟩
    · rintro ⟨n, hn, rfl⟩
      rw [henc_dec n (Nat.lt_of_lt_of_le hn hk_le)]
      exact hn
  have hH_card : Hfin.card = k := by
    rw [hH_eq_image, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have heq := congrArg enc hab
    rwa [henc_dec a (Nat.lt_of_lt_of_le ha hk_le),
      henc_dec b (Nat.lt_of_lt_of_le hb hk_le)] at heq
  have hbase_card : ∀ L ∈ baseCodes, (L.toFinset.image dec).card = k := by
    intro L hL
    obtain ⟨hlen, hlnodup, hlt⟩ := hbase_wf L hL
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hlnodup, hlen]
    intro a ha b hb hab
    rw [Finset.mem_coe, List.mem_toFinset] at ha hb
    have heq := congrArg enc hab
    rwa [henc_dec a (hlt a ha), henc_dec b (hlt b hb)] at heq
  have hno_H_diff : ∀ L ∈ baseCodes, ∀ u ∈ L, ∀ v ∈ L, u ≠ v → dec u - dec v ∉ H := by
    intro L hL u hu v hv huv hmemH
    have hv_er : v ∈ L.erase u := (List.mem_erase_of_ne huv.symm).mpr hv
    have hd_in : enc (dec u - dec v) ∈ orderedDiffCodes enc dec baseCodes := by
      simp only [orderedDiffCodes, List.mem_flatMap, List.mem_map]
      exact ⟨L, hL, u, hu, v, hv_er, rfl⟩
    have hge := ((hdiff_mem _).mp hd_in).1
    have hlt := (hH_iff _).mp hmemH
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro B hB
    simp only [buildCosetDifferenceDesignBlocks, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset] at hB
    rcases hB with ⟨g, rfl⟩ | ⟨L, hL, g, rfl⟩
    · rw [card_translateAddBlock]
      exact hH_card
    · rw [card_translateAddBlock]
      exact hbase_card L hL
  · intro x y hxy
    by_cases hxyH : x - y ∈ H
    · refine ⟨translateAddBlock x Hfin, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [buildCosetDifferenceDesignBlocks, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inl ⟨x, rfl⟩
      · simp only [mem_translateAddBlock, neg_add_cancel, Hfin, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact H.zero_mem
      · simp only [mem_translateAddBlock, Hfin, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : -x + y = -(x - y) := by abel
        rw [hsub]
        exact H.neg_mem hxyH
      · rintro B ⟨hB, hxB, hyB⟩
        simp only [buildCosetDifferenceDesignBlocks, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset] at hB
        rcases hB with ⟨g, rfl⟩ | ⟨L, hL, g, rfl⟩
        · ext z
          simp only [mem_translateAddBlock, Hfin, Finset.mem_filter, Finset.mem_univ,
            true_and] at hxB ⊢
          have hgx : -g + x ∈ H := hxB
          constructor
          · intro hgz
            have : -x + z = -(-g + x) + (-g + z) := by abel
            rw [this]
            exact H.add_mem (H.neg_mem hgx) hgz
          · intro hxz
            have : -g + z = (-g + x) + (-x + z) := by abel
            rw [this]
            exact H.add_mem hgx hxz
        · rw [mem_translateAddBlock, Finset.mem_image] at hxB hyB
          rcases hxB with ⟨u, hu, hux⟩
          rcases hyB with ⟨v, hv, hvy⟩
          rw [List.mem_toFinset] at hu hv
          have huv : u ≠ v := by
            intro heq
            subst u
            have : x = y := by
              have hfirst : g + dec v = x := by rw [hux]; abel
              have hsecond : g + dec v = y := by rw [hvy]; abel
              exact hfirst.symm.trans hsecond
            exact hxy this
          have hdiff_eq : dec u - dec v = x - y := by
            rw [hux, hvy]
            abel
          exact False.elim (hno_H_diff L hL u hu v hv huv (hdiff_eq ▸ hxyH))
    · have hk_le_enc : k ≤ enc (x - y) := by
        have hnot : ¬ enc (x - y) < k := fun h => hxyH ((hH_iff _).mpr h)
        omega
      have hd_mem : enc (x - y) ∈ orderedDiffCodes enc dec baseCodes :=
        (hdiff_mem _).mpr ⟨hk_le_enc, henc_lt (x - y)⟩
      have hd_ex := hd_mem
      simp only [orderedDiffCodes, List.mem_flatMap, List.mem_map] at hd_ex
      rcases hd_ex with ⟨Lbase, hLbase, ubase, hubase, vbase, hvbase_er, henc_eq⟩
      have hduv_base : dec ubase - dec vbase = x - y := by
        have heq := congrArg dec henc_eq
        rwa [hdec_enc, hdec_enc] at heq
      let gbase : G := x - dec ubase
      refine ⟨translateAddBlock gbase (Lbase.toFinset.image dec), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [buildCosetDifferenceDesignBlocks, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨Lbase, hLbase, gbase, rfl⟩
      · rw [mem_translateAddBlock, Finset.mem_image]
        refine ⟨ubase, List.mem_toFinset.mpr hubase, ?_⟩
        dsimp [gbase]; abel
      · rw [mem_translateAddBlock, Finset.mem_image]
        have hvbase : vbase ∈ Lbase := List.mem_of_mem_erase hvbase_er
        refine ⟨vbase, List.mem_toFinset.mpr hvbase, ?_⟩
        dsimp [gbase]
        calc
          dec vbase = dec ubase - (dec ubase - dec vbase) := by abel
          _ = dec ubase - (x - y) := by rw [hduv_base]
          _ = -(x - dec ubase) + y := by abel
      · rintro B ⟨hB, hxB, hyB⟩
        simp only [buildCosetDifferenceDesignBlocks, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset] at hB
        rcases hB with ⟨g, rfl⟩ | ⟨Lother, hLother, gother, rfl⟩
        · simp only [mem_translateAddBlock, Finset.mem_filter, Finset.mem_univ,
            true_and] at hxB hyB
          have hsub_eq : x - y = (-g + x) - (-g + y) := by abel
          have hmemH : x - y ∈ H := by
            rw [hsub_eq]
            exact H.sub_mem hxB hyB
          exact False.elim (hxyH hmemH)
        · rw [mem_translateAddBlock, Finset.mem_image] at hxB hyB
          rcases hxB with ⟨uother, huother, hux_other⟩
          rcases hyB with ⟨vother, hvother, hvy_other⟩
          rw [List.mem_toFinset] at huother hvother
          have huv_other : uother ≠ vother := by
            intro heq; subst uother
            have hfirst : gother + dec vother = x := by rw [hux_other]; abel
            have hsecond : gother + dec vother = y := by rw [hvy_other]; abel
            exact hxy (hfirst.symm.trans hsecond)
          have hvother_er : vother ∈ Lother.erase uother :=
            (List.mem_erase_of_ne huv_other.symm).mpr hvother
          have hduv_other : dec uother - dec vother = x - y := by
            rw [hux_other, hvy_other]; abel
          have henc_other : enc (dec uother - dec vother) = enc (x - y) := by rw [hduv_other]
          let innerU : List ℕ → List ℕ := fun L =>
            L.flatMap (fun u => (L.erase u).map (fun v => enc (dec u - dec v)))
          have hy_in_base : enc (x - y) ∈ innerU Lbase := by
            simp only [innerU, List.mem_flatMap, List.mem_map]
            exact ⟨ubase, hubase, vbase, hvbase_er, henc_eq⟩
          have hy_in_other : enc (x - y) ∈ innerU Lother := by
            simp only [innerU, List.mem_flatMap, List.mem_map]
            exact ⟨uother, huother, vother, hvother_er, henc_other⟩
          have hLeq : Lother = Lbase :=
            list_flatMap_nodup_unique hbase_nodup hdiff_nodup hLother hLbase
              hy_in_other hy_in_base
          subst Lother
          have hnodup_Lbase : (innerU Lbase).Nodup := by
            rw [orderedDiffCodes, List.nodup_flatMap] at hdiff_nodup
            exact hdiff_nodup.1 Lbase hLbase
          have hLbase_nodup : Lbase.Nodup := (hbase_wf Lbase hLbase).2.1
          let innerV : ℕ → List ℕ := fun u =>
            (Lbase.erase u).map (fun v => enc (dec u - dec v))
          have hy_ubase : enc (x - y) ∈ innerV ubase :=
            List.mem_map.mpr ⟨vbase, hvbase_er, henc_eq⟩
          have hy_uother : enc (x - y) ∈ innerV uother :=
            List.mem_map.mpr ⟨vother, hvother_er, henc_other⟩
          have hueq : uother = ubase :=
            list_flatMap_nodup_unique hLbase_nodup hnodup_Lbase huother hubase
              hy_uother hy_ubase
          subst uother
          have hgeq : gother = gbase := by
            dsimp [gbase]
            calc
              gother = x - (-gother + x) := by abel
              _ = x - dec ubase := by rw [← hux_other]
          rw [hgeq]
  · intro h B hB
    simp only [buildCosetDifferenceDesignBlocks, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset] at hB ⊢
    rcases hB with ⟨g, rfl⟩ | ⟨L, hL, g, rfl⟩
    · left
      exact ⟨h + g, translateAddBlock_add h g Hfin⟩
    · right
      exact ⟨L, hL, h + g, translateAddBlock_add h g _⟩

end EncodedCosetDifferenceFamily

end TruthMines.SteinerTwoDesignFrontiers
