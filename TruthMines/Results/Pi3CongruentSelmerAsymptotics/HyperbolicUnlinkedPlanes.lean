module

public import TruthMines.Results.Pi3CongruentSelmerAsymptotics.AdelicSelmerRankShift
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort

/-!
# Hyperbolic `16`-Variable Jacobi Character Expansion and the `24` Unlinked `4`-Planes

For every admissible integer `n ∈ S(∞, h)` (`h ∈ {5, 13}`), `AdelicSelmerRankShift.lean` proved
`selmerCardPi3 n = 4 * 2 ^ selmerRankPi3 n = 2 * Nat.card (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n))`.
Expanding `Nat.card (selmerPlusSubmodule ...)` by `𝔽₂`-character orthogonality over
`(x, y, u, v) ∈ (𝔽₂^r)^4 ≃ (Fin r → Fin 16)` yields an exact `16`-variable Jacobi sum over
ordered factorizations `n = ∏_{a : Fin 16} D_a` governed by the standard hyperbolic quadratic form
`Q(Δx, Δy, Δu, Δv) = Δu · Δx + Δv · Δy` on `𝔽₂^4`:

1. Two variables `D_a, D_b` are unlinked iff `linkBit a b = 0`; because every prime `p ∣ n`
   satisfies `p ≡ 1 (mod 4)`, unlinked variables carry **zero** quadratic-reciprocity sign between
   them, and linked variables carry a single symmetric factor `jacobiSym (D_a : ℤ) D_b`.
2. Every unlinked subset `S ⊆ Fin 16` satisfies `S.card ≤ 4`, and there are `24` unlinked
   `4`-planes `U ⊆ Fin 16`, partitioning by `#{a ∈ U : threeExp a = 1}` into:
   - `9` planes with count `0` (contributing `9`),
   - `1` plane (`{6, 7, 14, 15} = {a : bucketU a = 1 ∧ bucketY a = 1}`) with count `4`,
     corresponding to Bhowmick–Pal's four-variable index type `{13, 14, 23, 24}` (`arXiv:2602.08912v2`,
     Lemma 4.1, p. 13), to which Lemma 4.3 (p. 14) was wrongly applied even though its character
     product is the constant `J(3 | n) = ∓1` on `n ≡ h (mod 24)`,
   - `8` planes with count `1` (contributing `8 · (1/2)^{ω_{5 mod 12}(n)}`),
   - `6` planes with count `2` (contributing `6 · 1_{ω_{5 mod 12}(n) = 0}`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.Pi3CongruentSelmerAsymptotics

/-! ## Section 1: Hyperbolic Linking Geometry on `Fin 16 ≃ (ZMod 2)^4` -/

/-- Bit `0` (`x`-coordinate) of a bucket `a : Fin 16`. -/
def bucketX (a : Fin 16) : ZMod 2 := ((a.val % 2 : ℕ) : ZMod 2)

/-- Bit `1` (`y`-coordinate) of a bucket `a : Fin 16`. -/
def bucketY (a : Fin 16) : ZMod 2 := (((a.val / 2) % 2 : ℕ) : ZMod 2)

/-- Bit `2` (`u`-coordinate) of a bucket `a : Fin 16`. -/
def bucketU (a : Fin 16) : ZMod 2 := (((a.val / 4) % 2 : ℕ) : ZMod 2)

/-- Bit `3` (`v`-coordinate) of a bucket `a : Fin 16`. -/
def bucketV (a : Fin 16) : ZMod 2 := (((a.val / 8) % 2 : ℕ) : ZMod 2)

/-- Pack `(x, y, u, v) ∈ (ZMod 2)^4` into `Fin 16`. -/
def mkBucket (q : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) : Fin 16 :=
  ⟨q.1.val + 2 * q.2.1.val + 4 * q.2.2.1.val + 8 * q.2.2.2.val, by
    have h1 : q.1.val < 2 := q.1.val_lt
    have h2 : q.2.1.val < 2 := q.2.1.val_lt
    have h3 : q.2.2.1.val < 2 := q.2.2.1.val_lt
    have h4 : q.2.2.2.val < 2 := q.2.2.2.val_lt
    omega⟩

/-- Canonical bijection `Fin 16 ≃ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2`. -/
def bucketEquiv : Fin 16 ≃ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) where
  toFun a := (bucketX a, bucketY a, bucketU a, bucketV a)
  invFun := mkBucket
  left_inv := by decide
  right_inv := by decide

/-- Bilinear (quadratic) `3`-character exponent `λ(x, y, u, v) = u · y ∈ ZMod 2`. -/
def threeExp (a : Fin 16) : ZMod 2 :=
  bucketU a * bucketY a

/-- Symmetric hyperbolic linking indicator `Q(a + b) = (u_a + u_b)(x_a + x_b) + (v_a + v_b)(y_a + y_b)`
on `Fin 16`. -/
def linkBit (a b : Fin 16) : ZMod 2 :=
  (bucketU a + bucketU b) * (bucketX a + bucketX b) +
    (bucketV a + bucketV b) * (bucketY a + bucketY b)

theorem linkBit_self (a : Fin 16) : linkBit a a = 0 := by
  revert a; decide

theorem linkBit_comm (a b : Fin 16) : linkBit a b = linkBit b a := by
  revert a b; decide

/-- Group XOR translation on `Fin 16` induced by addition on `(ZMod 2)^4`. -/
def bucketXor (a b : Fin 16) : Fin 16 :=
  mkBucket (bucketX a + bucketX b, bucketY a + bucketY b,
    bucketU a + bucketU b, bucketV a + bucketV b)

private theorem bucketXor_self (a : Fin 16) : bucketXor a a = 0 := by
  revert a; decide

private theorem bucketXor_involutive (c : Fin 16) : Function.Involutive (bucketXor c) := by
  intro a; revert c a; decide

private theorem linkBit_bucketXor (c a b : Fin 16) :
    linkBit (bucketXor c a) (bucketXor c b) = linkBit a b := by
  revert c a b; decide

/-- Boolean predicate checking that all pairs in `S ⊆ Fin 16` are mutually unlinked. -/
def isUnlinkedSet (S : Finset (Fin 16)) : Bool :=
  decide (∀ a ∈ S, ∀ b ∈ S, linkBit a b = 0)

theorem isUnlinkedSet_iff (S : Finset (Fin 16)) :
    isUnlinkedSet S = true ↔ ∀ a ∈ S, ∀ b ∈ S, linkBit a b = 0 :=
  decide_eq_true_iff

theorem isUnlinkedSet_mono {S T : Finset (Fin 16)} (hST : S ⊆ T)
    (hT : isUnlinkedSet T = true) : isUnlinkedSet S = true := by
  rw [isUnlinkedSet_iff] at hT ⊢
  exact fun a ha b hb ↦ hT a (hST ha) b (hST hb)

private theorem no_unlinked_four_ordered :
    ∀ a b c d : Fin 16, 0 < a → a < b → b < c → c < d →
      ¬(linkBit 0 a = 0 ∧ linkBit 0 b = 0 ∧ linkBit 0 c = 0 ∧ linkBit 0 d = 0 ∧
        linkBit a b = 0 ∧ linkBit a c = 0 ∧ linkBit a d = 0 ∧
        linkBit b c = 0 ∧ linkBit b d = 0 ∧ linkBit c d = 0) := by
  decide

/-- **Maximal Isotropic Dimension Bound**: Every unlinked subset `S ⊆ Fin 16` satisfies
`S.card ≤ 4` (there are no `5`-element unlinked subsets). -/
theorem card_le_four_of_isUnlinkedSet {S : Finset (Fin 16)} (hS : isUnlinkedSet S = true) :
    S.card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h5
  have hTunl : isUnlinkedSet T = true := isUnlinkedSet_mono hTS hS
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hcT⟩ := hTne
  let f : Fin 16 ↪ Fin 16 := ⟨bucketXor c, (bucketXor_involutive c).injective⟩
  let T' : Finset (Fin 16) := T.map f
  have h0T' : (0 : Fin 16) ∈ T' := by
    rw [Finset.mem_map]
    exact ⟨c, hcT, bucketXor_self c⟩
  have hT'_unl : ∀ a ∈ T', ∀ b ∈ T', linkBit a b = 0 := by
    intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    change linkBit (bucketXor c a₀) (bucketXor c b₀) = 0
    rw [linkBit_bucketXor]
    exact (isUnlinkedSet_iff T).mp hTunl a₀ ha₀ b₀ hb₀
  let A : Finset (Fin 16) := T'.erase 0
  have hA_card : A.card = 4 := by
    rw [Finset.card_erase_of_mem h0T', Finset.card_map, hTcard]
  let e := A.orderIsoOfFin hA_card
  have hmem (i : Fin 4) : (e i : Fin 16) ∈ A := (e i).2
  have ha0 : (0 : Fin 16) < (e 0).1 :=
    Nat.pos_of_ne_zero fun h ↦ Finset.ne_of_mem_erase (hmem 0) (Fin.ext h)
  have hab : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : (e 1).1 < (e 2).1 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : (e 2).1 < (e 3).1 := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hT' (i : Fin 4) : (e i : Fin 16) ∈ T' := Finset.mem_of_mem_erase (hmem i)
  exact no_unlinked_four_ordered (e 0).1 (e 1).1 (e 2).1 (e 3).1 ha0 hab hbc hcd
    ⟨hT'_unl 0 h0T' _ (hT' 0), hT'_unl 0 h0T' _ (hT' 1),
     hT'_unl 0 h0T' _ (hT' 2), hT'_unl 0 h0T' _ (hT' 3),
     hT'_unl _ (hT' 0) _ (hT' 1), hT'_unl _ (hT' 0) _ (hT' 2),
     hT'_unl _ (hT' 0) _ (hT' 3), hT'_unl _ (hT' 1) _ (hT' 2),
     hT'_unl _ (hT' 1) _ (hT' 3), hT'_unl _ (hT' 2) _ (hT' 3)⟩

/-- Corollary for Case C of the linked Jacobi sieve: in any linked active set `S`, the subset
of elements unlinked to all of `S` has cardinality at most `3`. -/
theorem card_center_le_three_of_not_unlinked {S U : Finset (Fin 16)}
    (hUS : U ⊆ S) (hS : isUnlinkedSet S = false)
    (hcenter : ∀ a ∈ U, ∀ b ∈ S, linkBit a b = 0) :
    U.card ≤ 3 := by
  have hex : ∃ z ∈ S, z ∉ U := by
    by_contra hall
    push Not at hall
    have hSU : S ⊆ U := fun z hz ↦ hall z hz
    have hunl : isUnlinkedSet S = true :=
      (isUnlinkedSet_iff S).mpr fun a ha b hb ↦ hcenter a (hSU ha) b hb
    rw [hunl] at hS
    exact Bool.noConfusion hS
  rcases hex with ⟨z, hzS, hzU⟩
  have hins : isUnlinkedSet (insert z U) = true := by
    rw [isUnlinkedSet_iff]
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haU <;>
      rcases Finset.mem_insert.mp hb with rfl | hbU
    · exact linkBit_self _
    · rw [linkBit_comm]; exact hcenter b hbU a hzS
    · exact hcenter a haU b hzS
    · exact hcenter a haU b (hUS hbU)
  have hle4 := card_le_four_of_isUnlinkedSet hins
  rw [Finset.card_insert_of_notMem hzU] at hle4
  omega

/-- The `24` maximal unlinked `4`-planes in `Fin 16`. -/
def unlinkedFourPlanes : Finset (Finset (Fin 16)) :=
  ((Finset.univ : Finset (Fin 16)).powersetCard 4).filter fun U ↦ isUnlinkedSet U = true

/-- Number of active `3`-character indices (`threeExp a = 1`) in a subset `U ⊆ Fin 16`. -/
def threeCount (U : Finset (Fin 16)) : ℕ :=
  (U.filter fun a ↦ threeExp a = 1).card

private def packQuad (a b c d : Fin 16) : ℕ :=
  a.val + 16 * b.val + 256 * c.val + 4096 * d.val

private theorem packQuad_injective {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin 16}
    (h : packQuad a₁ b₁ c₁ d₁ = packQuad a₂ b₂ c₂ d₂) :
    (a₁, b₁, c₁, d₁) = (a₂, b₂, c₂, d₂) := by
  dsimp [packQuad] at h
  have := a₁.isLt; have := b₁.isLt; have := c₁.isLt; have := d₁.isLt
  have := a₂.isLt; have := b₂.isLt; have := c₂.isLt; have := d₂.isLt
  have ha : a₁ = a₂ := Fin.ext (by omega)
  have hb : b₁ = b₂ := Fin.ext (by omega)
  have hc : c₁ = c₂ := Fin.ext (by omega)
  have hd : d₁ = d₂ := Fin.ext (by omega)
  rw [ha, hb, hc, hd]

private def unlinkedQuadsList : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(0, 1, 2, 3), (0, 1, 8, 9), (0, 2, 4, 6), (0, 3, 12, 15),
   (0, 4, 8, 12), (0, 6, 9, 15), (1, 2, 13, 14), (1, 3, 5, 7),
   (1, 5, 9, 13), (1, 7, 8, 14), (2, 3, 10, 11), (2, 4, 11, 13),
   (2, 6, 10, 14), (3, 5, 10, 12), (3, 7, 11, 15), (4, 5, 6, 7),
   (4, 5, 12, 13), (4, 7, 8, 11), (5, 6, 9, 10), (6, 7, 14, 15),
   (8, 9, 10, 11), (8, 10, 12, 14), (9, 11, 13, 15), (12, 13, 14, 15)]

private def unlinkedQuadCodes : List ℕ :=
  unlinkedQuadsList.map fun q ↦ packQuad q.1 q.2.1 q.2.2.1 q.2.2.2

private theorem unlinkedQuadCodes_nodup : unlinkedQuadCodes.Nodup := by decide

private theorem unlinkedQuadsList_nodup : unlinkedQuadsList.Nodup :=
  List.Nodup.of_map _ unlinkedQuadCodes_nodup

private def unlinkedQuads : Finset (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  ⟨↑unlinkedQuadsList, unlinkedQuadsList_nodup⟩

private def quadThreeCount (q : Fin 16 × Fin 16 × Fin 16 × Fin 16) : ℕ :=
  (if (threeExp q.1).val == 1 then 1 else 0) +
  (if (threeExp q.2.1).val == 1 then 1 else 0) +
  (if (threeExp q.2.2.1).val == 1 then 1 else 0) +
  (if (threeExp q.2.2.2).val == 1 then 1 else 0)

private theorem threeExp_eq_one_iff_val (a : Fin 16) :
    threeExp a = 1 ↔ ((threeExp a).val == 1) = true := by
  revert a; decide

private def quadToSet (q : Fin 16 × Fin 16 × Fin 16 × Fin 16) : Finset (Fin 16) :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private def quadValidBool (q : Fin 16 × Fin 16 × Fin 16 × Fin 16) : Bool :=
  decide (q.1 < q.2.1) && decide (q.2.1 < q.2.2.1) && decide (q.2.2.1 < q.2.2.2) &&
  ((linkBit q.1 q.2.1).val == 0) && ((linkBit q.1 q.2.2.1).val == 0) &&
  ((linkBit q.1 q.2.2.2).val == 0) && ((linkBit q.2.1 q.2.2.1).val == 0) &&
  ((linkBit q.2.1 q.2.2.2).val == 0) && ((linkBit q.2.2.1 q.2.2.2).val == 0)

private theorem unlinkedQuadsList_all_valid :
    unlinkedQuadsList.all quadValidBool = true := by decide

private theorem linkBit_eq_zero_iff_val (a b : Fin 16) :
    linkBit a b = 0 ↔ ((linkBit a b).val == 0) = true := by
  revert a b; decide

private theorem unlinkedQuads_ordered_and_unlinked :
    ∀ q ∈ unlinkedQuads,
      q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      linkBit q.1 q.2.1 = 0 ∧ linkBit q.1 q.2.2.1 = 0 ∧ linkBit q.1 q.2.2.2 = 0 ∧
      linkBit q.2.1 q.2.2.1 = 0 ∧ linkBit q.2.1 q.2.2.2 = 0 ∧ linkBit q.2.2.1 q.2.2.2 = 0 := by
  intro q hq
  have hv : quadValidBool q = true := List.all_eq_true.mp unlinkedQuadsList_all_valid q hq
  dsimp [quadValidBool] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← linkBit_eq_zero_iff_val] at hv
  tauto

private def linkZeroBool (a b : Fin 16) : Bool :=
  (linkBit a b).val == 0

private theorem all_ordered_unlinked_codes_mem :
    ((List.finRange 16).all fun a ↦
      (List.finRange 16).all fun b ↦
        if decide (a < b) && linkZeroBool a b then
          (List.finRange 16).all fun c ↦
            if decide (b < c) && linkZeroBool a c && linkZeroBool b c then
              (List.finRange 16).all fun d ↦
                if decide (c < d) && linkZeroBool a d && linkZeroBool b d && linkZeroBool c d then
                  unlinkedQuadCodes.contains (packQuad a b c d)
                else true
            else true
        else true) = true := by
  decide

private theorem ordered_unlinked_mem_unlinkedQuads :
    ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (linkBit a b = 0 ∧ linkBit a c = 0 ∧ linkBit a d = 0 ∧
       linkBit b c = 0 ∧ linkBit b d = 0 ∧ linkBit c d = 0) →
      (a, b, c, d) ∈ unlinkedQuads := by
  intro a b c d hab hbc hcd ⟨h1, h2, h3, h4, h5, h6⟩
  have h16 (x : Fin 16) : x ∈ List.finRange 16 := List.mem_finRange x
  have hb1 := List.all_eq_true.mp all_ordered_unlinked_codes_mem a (h16 a)
  have hb2 := List.all_eq_true.mp hb1 b (h16 b)
  have hc_ab : (decide (a < b) && linkZeroBool a b) = true := by
    dsimp [linkZeroBool]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← linkBit_eq_zero_iff_val]
    exact ⟨hab, h1⟩
  simp only [hc_ab, ↓reduceIte] at hb2
  have hb3 := List.all_eq_true.mp hb2 c (h16 c)
  have hc_abc : (decide (b < c) && linkZeroBool a c && linkZeroBool b c) = true := by
    dsimp [linkZeroBool]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← linkBit_eq_zero_iff_val]
    exact ⟨⟨hbc, h2⟩, h4⟩
  simp only [hc_abc, ↓reduceIte] at hb3
  have hb4 := List.all_eq_true.mp hb3 d (h16 d)
  have hc_abcd :
      (decide (c < d) && linkZeroBool a d && linkZeroBool b d && linkZeroBool c d) = true := by
    dsimp [linkZeroBool]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← linkBit_eq_zero_iff_val]
    exact ⟨⟨⟨hcd, h3⟩, h5⟩, h6⟩
  simp only [hc_abcd, ↓reduceIte, List.contains_iff_mem] at hb4
  rcases List.mem_map.mp hb4 with ⟨q, hq, hpack⟩
  have heq := packQuad_injective hpack
  rwa [← heq]

private theorem fin4_cases (idx : Fin 4) : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by
  revert idx; decide

private theorem quadToSet_card_and_threeCount {q : Fin 16 × Fin 16 × Fin 16 × Fin 16}
    (h12 : q.1 < q.2.1) (h23 : q.2.1 < q.2.2.1) (h34 : q.2.2.1 < q.2.2.2) :
    (quadToSet q).card = 4 ∧ threeCount (quadToSet q) = quadThreeCount q := by
  rcases q with ⟨a, b, c, d⟩
  dsimp at h12 h23 h34
  have ha : a ∉ ({b, c, d} : Finset (Fin 16)) := by
    simp [h12.ne, (h12.trans h23).ne, ((h12.trans h23).trans h34).ne]
  have hb : b ∉ ({c, d} : Finset (Fin 16)) := by
    simp [h23.ne, (h23.trans h34).ne]
  have hc : c ∉ ({d} : Finset (Fin 16)) := by
    simp [h34.ne]
  refine ⟨?_, ?_⟩
  · dsimp [quadToSet]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton]
  · unfold threeCount quadToSet quadThreeCount
    have hsum : ∀ S : Finset (Fin 16),
        (S.filter fun x ↦ threeExp x = 1).card =
          ∑ x ∈ S, if threeExp x = 1 then 1 else 0 := by
      intro S; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
      Finset.sum_singleton]
    simp_rw [threeExp_eq_one_iff_val]
    omega

private theorem quadToSet_mem_unlinkedFourPlanes {q : Fin 16 × Fin 16 × Fin 16 × Fin 16}
    (hq : q ∈ unlinkedQuads) : quadToSet q ∈ unlinkedFourPlanes := by
  obtain ⟨h12, h23, h34, hab, hac, had, hbc, hbd, hcd⟩ := unlinkedQuads_ordered_and_unlinked q hq
  have hcard4 := (quadToSet_card_and_threeCount h12 h23 h34).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard4⟩, ?_⟩
  rw [isUnlinkedSet_iff]
  intro x hx y hy
  dsimp [quadToSet] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact linkBit_self _
  · exact hab
  · exact hac
  · exact had
  · rw [linkBit_comm]; exact hab
  · exact linkBit_self _
  · exact hbc
  · exact hbd
  · rw [linkBit_comm]; exact hac
  · rw [linkBit_comm]; exact hbc
  · exact linkBit_self _
  · exact hcd
  · rw [linkBit_comm]; exact had
  · rw [linkBit_comm]; exact hbd
  · rw [linkBit_comm]; exact hcd
  · exact linkBit_self _

private theorem quadToSet_injOn :
    ∀ q₁ ∈ unlinkedQuads, ∀ q₂ ∈ unlinkedQuads, quadToSet q₁ = quadToSet q₂ → q₁ = q₂ := by
  intro ⟨a₁, b₁, c₁, d₁⟩ hq₁ ⟨a₂, b₂, c₂, d₂⟩ hq₂ heq
  obtain ⟨h12₁, h23₁, h34₁, _⟩ := unlinkedQuads_ordered_and_unlinked _ hq₁
  obtain ⟨h12₂, h23₂, h34₂, _⟩ := unlinkedQuads_ordered_and_unlinked _ hq₂
  dsimp [quadToSet] at h12₁ h23₁ h34₁ h12₂ h23₂ h34₂ heq
  have hmem₁ (x : Fin 16) : x ∈ ({a₁, b₁, c₁, d₁} : Finset (Fin 16)) ↔
      x ∈ ({a₂, b₂, c₂, d₂} : Finset (Fin 16)) := by rw [heq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁
  have ha₁ := (hmem₁ a₁).mp (Or.inl rfl)
  have ha₂ := (hmem₁ a₂).mpr (Or.inl rfl)
  have ha_eq : a₁ = a₂ := by
    rcases ha₁ with h | h | h | h <;> rcases ha₂ with g | g | g | g <;> omega
  have hb₁ := (hmem₁ b₁).mp (Or.inr (Or.inl rfl))
  have hb₂ := (hmem₁ b₂).mpr (Or.inr (Or.inl rfl))
  have hb_eq : b₁ = b₂ := by
    rcases hb₁ with h | h | h | h <;> rcases hb₂ with g | g | g | g <;> omega
  have hc₁ := (hmem₁ c₁).mp (Or.inr (Or.inr (Or.inl rfl)))
  have hc₂ := (hmem₁ c₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hc_eq : c₁ = c₂ := by
    rcases hc₁ with h | h | h | h <;> rcases hc₂ with g | g | g | g <;> omega
  have hd₁ := (hmem₁ d₁).mp (Or.inr (Or.inr (Or.inr rfl)))
  have hd₂ := (hmem₁ d₂).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hd_eq : d₁ = d₂ := by
    rcases hd₁ with h | h | h | h <;> rcases hd₂ with g | g | g | g <;> omega
  subst ha_eq; subst hb_eq; subst hc_eq; subst hd_eq; rfl

private theorem quadToSet_surjOn :
    ∀ U ∈ unlinkedFourPlanes, ∃ q ∈ unlinkedQuads, quadToSet q = U := by
  intro U hU
  have hU_card : U.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
  have hU_unl : ∀ x ∈ U, ∀ y ∈ U, linkBit x y = 0 :=
    (isUnlinkedSet_iff U).mp (Finset.mem_filter.mp hU).2
  let e := U.orderIsoOfFin hU_card
  have hmem (i : Fin 4) : (e i : Fin 16) ∈ U := (e i).2
  have hab : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : (e 1).1 < (e 2).1 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : (e 2).1 < (e 3).1 := e.strictMono (by decide : (2 : Fin 4) < 3)
  refine ⟨((e 0).1, (e 1).1, (e 2).1, (e 3).1),
    ordered_unlinked_mem_unlinkedQuads _ _ _ _ hab hbc hcd
      ⟨hU_unl _ (hmem 0) _ (hmem 1), hU_unl _ (hmem 0) _ (hmem 2),
       hU_unl _ (hmem 0) _ (hmem 3), hU_unl _ (hmem 1) _ (hmem 2),
       hU_unl _ (hmem 1) _ (hmem 3), hU_unl _ (hmem 2) _ (hmem 3)⟩, ?_⟩
  ext x
  dsimp [quadToSet]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact hmem 0
    · exact hmem 1
    · exact hmem 2
    · exact hmem 3
  · intro hx
    let idx : Fin 4 := e.symm ⟨x, hx⟩
    have hidx : (e idx).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rcases fin4_cases idx with h0 | h1 | h2 | h3 <;> rw [← hidx]
    · left; rw [h0]
    · right; left; rw [h1]
    · right; right; left; rw [h2]
    · right; right; right; rw [h3]

private theorem card_unlinkedFourPlanes_filter_eq (k : ℕ) :
    (unlinkedFourPlanes.filter fun U ↦ threeCount U = k).card =
      (unlinkedQuads.filter fun q ↦ quadThreeCount q = k).card := by
  symm
  refine Finset.card_bij (fun q _ ↦ quadToSet q) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    obtain ⟨h12, h23, h34, _⟩ := unlinkedQuads_ordered_and_unlinked q hq.1
    exact ⟨quadToSet_mem_unlinkedFourPlanes hq.1,
      (quadToSet_card_and_threeCount h12 h23 h34).2.trans hq.2⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    exact quadToSet_injOn q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 heq
  · intro U hU
    rw [Finset.mem_filter] at hU
    rcases quadToSet_surjOn U hU.1 with ⟨q, hq, rfl⟩
    obtain ⟨h12, h23, h34, _⟩ := unlinkedQuads_ordered_and_unlinked q hq
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, rfl⟩
    rw [← (quadToSet_card_and_threeCount h12 h23 h34).2, hU.2]

theorem card_unlinkedFourPlanes : unlinkedFourPlanes.card = 24 := by
  have hbij : unlinkedQuads.card = unlinkedFourPlanes.card :=
    Finset.card_bij (fun q _ ↦ quadToSet q)
      (fun q hq ↦ quadToSet_mem_unlinkedFourPlanes hq)
      quadToSet_injOn
      (fun U hU ↦ let ⟨q, hq, heq⟩ := quadToSet_surjOn U hU; ⟨q, hq, heq⟩)
  have hcard_list : unlinkedQuads.card = unlinkedQuadsList.length := rfl
  rw [← hbij, hcard_list]; decide

theorem card_unlinkedFourPlanes_threeCount_zero :
    (unlinkedFourPlanes.filter fun U ↦ threeCount U = 0).card = 9 := by
  rw [card_unlinkedFourPlanes_filter_eq 0]
  change (unlinkedQuadsList.filter fun q ↦ decide (quadThreeCount q = 0)).length = 9
  decide

theorem card_unlinkedFourPlanes_threeCount_one :
    (unlinkedFourPlanes.filter fun U ↦ threeCount U = 1).card = 8 := by
  rw [card_unlinkedFourPlanes_filter_eq 1]
  change (unlinkedQuadsList.filter fun q ↦ decide (quadThreeCount q = 1)).length = 8
  decide

theorem card_unlinkedFourPlanes_threeCount_two :
    (unlinkedFourPlanes.filter fun U ↦ threeCount U = 2).card = 6 := by
  rw [card_unlinkedFourPlanes_filter_eq 2]
  change (unlinkedQuadsList.filter fun q ↦ decide (quadThreeCount q = 2)).length = 6
  decide

theorem card_unlinkedFourPlanes_threeCount_three :
    (unlinkedFourPlanes.filter fun U ↦ threeCount U = 3).card = 0 := by
  rw [card_unlinkedFourPlanes_filter_eq 3]
  change (unlinkedQuadsList.filter fun q ↦ decide (quadThreeCount q = 3)).length = 0
  decide

theorem card_unlinkedFourPlanes_threeCount_four :
    (unlinkedFourPlanes.filter fun U ↦ threeCount U = 4).card = 1 := by
  rw [card_unlinkedFourPlanes_filter_eq 4]
  change (unlinkedQuadsList.filter fun q ↦ decide (quadThreeCount q = 4)).length = 1
  decide

theorem threeCount_mem_cases {U : Finset (Fin 16)} (hU : U ∈ unlinkedFourPlanes) :
    threeCount U = 0 ∨ threeCount U = 1 ∨ threeCount U = 2 ∨ threeCount U = 4 := by
  have hle : threeCount U ≤ 4 := by
    have hcard : U.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
    calc threeCount U ≤ U.card := Finset.card_filter_le _ _
      _ = 4 := hcard
  have hne3 : threeCount U ≠ 3 := by
    intro h3
    have hmem : U ∈ unlinkedFourPlanes.filter (fun V ↦ threeCount V = 3) :=
      Finset.mem_filter.mpr ⟨hU, h3⟩
    have hpos : 0 < (unlinkedFourPlanes.filter fun V ↦ threeCount V = 3).card :=
      Finset.card_pos.mpr ⟨U, hmem⟩
    rw [card_unlinkedFourPlanes_threeCount_three] at hpos
    omega
  omega

/-! ## Section 2: `𝔽₂`-Character Orthogonality and Symmetric Laplacian Quadratic Form -/

private theorem zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

open scoped BigOperators Classical

/-- Additive character `(-1)^z : ZMod 2 → ℝ` (`0 ↦ 1`, `1 ↦ -1`). -/
def signZMod2 (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

@[simp] theorem signZMod2_zero : signZMod2 0 = 1 := rfl

@[simp] theorem signZMod2_one : signZMod2 1 = -1 := rfl

theorem signZMod2_add (a b : ZMod 2) :
    signZMod2 (a + b) = signZMod2 a * signZMod2 b := by
  rcases zmod2_zero_or_one a with rfl | rfl <;>
    rcases zmod2_zero_or_one b with rfl | rfl
  · simp [signZMod2]
  · simp [signZMod2]
  · simp [signZMod2]
  · rw [zmod2_one_add_one]; norm_num

theorem signZMod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signZMod2 (∑ i ∈ s, f i) = ∏ i ∈ s, signZMod2 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, signZMod2_add, Finset.prod_insert hi, ih]

theorem sum_signZMod2_mul (z : ZMod 2) :
    ∑ c : ZMod 2, signZMod2 (c * z) = if z = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_zero_or_one z with rfl | rfl <;> norm_num

theorem sum_vec_signZMod2 {k : ℕ} (a : Fin k → ZMod 2) :
    (∑ u : Fin k → ZMod 2, signZMod2 (∑ i : Fin k, u i * a i)) =
      if a = 0 then (2 : ℝ) ^ k else 0 := by
  have h1 : (∑ u : Fin k → ZMod 2, signZMod2 (∑ i : Fin k, u i * a i)) =
      ∏ i : Fin k, ∑ c : ZMod 2, signZMod2 (c * a i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact signZMod2_sum Finset.univ (fun i ↦ u i * a i)
  rw [h1]
  by_cases ha : a = 0
  · subst ha
    simp_rw [Pi.zero_apply, sum_signZMod2_mul]
    simp
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i₀ : Fin k, a i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_signZMod2_mul]
    simp [hi₀]

/-- **Symmetric `ZMod 2`-Laplacian Quadratic Form Identity**:
For any symmetric matrix `L : Matrix (Fin k) (Fin k) (ZMod 2)` satisfying `L *ᵥ 1 = 0`,
`∑ i, u_i (L *ᵥ x)_i = ∑_{i < j} L_{i j} (u_i + u_j)(x_i + x_j)`. -/
theorem sum_mul_laplacian_mulVec {k : ℕ}
    {L : Matrix (Fin k) (Fin k) (ZMod 2)} (hL_symm : L.IsSymm)
    (hL_one : L.mulVec (fun _ ↦ 1) = 0)
    (u x : Fin k → ZMod 2) :
    (∑ i : Fin k, u i * L.mulVec x i) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
        (fun p ↦ p.1 < p.2),
        L p.1 p.2 * (u p.1 + u p.2) * (x p.1 + x p.2) := by
  have hdiag (i : Fin k) : L i i = ∑ j ∈ Finset.univ.erase i, L i j := by
    have hrow : L.mulVec (fun _ ↦ 1) i = 0 := by rw [hL_one]; rfl
    simp only [Matrix.mulVec, dotProduct, mul_one] at hrow
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
    have h2 : L i i + (L i i + ∑ j ∈ Finset.univ.erase i, L i j) = L i i + 0 :=
      congrArg (fun z ↦ L i i + z) hrow
    rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at h2
    exact h2.symm
  have hmulVec (i : Fin k) :
      L.mulVec x i = ∑ j ∈ Finset.univ.erase i, L i j * (x i + x j) := by
    have hdef : L.mulVec x i = ∑ j : Fin k, L i j * x j := rfl
    rw [hdef, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff :
      (∑ i : Fin k, u i * L.mulVec x i) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p ↦ p.1 ≠ p.2),
          L p.1 p.2 * u p.1 * (x p.1 + x p.2) := by
    simp_rw [hmulVec, Finset.mul_sum]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfeq : Finset.univ.erase i = Finset.univ.filter (fun j ↦ i ≠ j) := by
      ext j; simp [ne_comm]
    rw [hfeq]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hoff]
  let P_lt := (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p ↦ p.1 < p.2)
  let P_gt := (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
    (fun p ↦ p.2 < p.1)
  have hsplit :
      (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 ≠ p.2) =
        P_lt ∪ P_gt := by
    ext ⟨i, j⟩
    simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, ne_iff_lt_or_gt]
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  rw [hsplit, Finset.sum_union hdisj]
  have hswap :
      (∑ p ∈ P_gt, L p.1 p.2 * u p.1 * (x p.1 + x p.2)) =
        ∑ p ∈ P_lt, L p.1 p.2 * u p.2 * (x p.1 + x p.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ hp
      refine ⟨(j, i), ?_, rfl⟩
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
    · intro ⟨i, j⟩ _
      have hsym : L j i = L i j := by
        have htr : L.transpose i j = L i j := by rw [hL_symm.eq]
        exact htr
      rw [hsym, add_comm (x j) (x i)]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Equivalence `(Fin k → Fin 16) ≃ ((Fin k → ZMod 2)^2 × (Fin k → ZMod 2)^2)`. -/
def assignEquiv (k : ℕ) :
    (Fin k → Fin 16) ≃
      ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) where
  toFun w :=
    ((fun i ↦ bucketX (w i), fun i ↦ bucketY (w i)),
     (fun i ↦ bucketU (w i), fun i ↦ bucketV (w i)))
  invFun q := fun i ↦ mkBucket (q.1.1 i, q.1.2 i, q.2.1 i, q.2.2 i)
  left_inv w := by
    ext i
    exact congrArg Fin.val (bucketEquiv.left_inv (w i))
  right_inv q := by
    rcases q with ⟨⟨x, y⟩, ⟨u, v⟩⟩
    have h (i : Fin k) := bucketEquiv.right_inv (x i, y i, u i, v i)
    ext i
    · exact congrArg (fun t ↦ t.1) (h i)
    · exact congrArg (fun t ↦ t.2.1) (h i)
    · exact congrArg (fun t ↦ t.2.2.1) (h i)
    · exact congrArg (fun t ↦ t.2.2.2) (h i)

/-- Character-orthogonality expansion of `Nat.card (selmerPlusSubmodule L t)` over prime-bucket
assignments `w : Fin k → Fin 16`. -/
theorem card_selmerPlusSubmodule_eq_bucket_sum {k : ℕ}
    {L : Matrix (Fin k) (Fin k) (ZMod 2)} (hL_symm : L.IsSymm)
    (hL_one : L.mulVec (fun _ ↦ 1) = 0) (t : Fin k → ZMod 2) :
    (Nat.card (selmerPlusSubmodule L t) : ℝ) =
      ((4 : ℝ)⁻¹) ^ k *
        ∑ w : Fin k → Fin 16,
          (∏ i : Fin k, signZMod2 (threeExp (w i) * t i)) *
            (∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
              (fun p ↦ p.1 < p.2),
              signZMod2 (linkBit (w p.1) (w p.2) * L p.1 p.2)) := by
  have hcard :
      (Nat.card (selmerPlusSubmodule L t) : ℝ) =
        ∑ xy : (Fin k → ZMod 2) × (Fin k → ZMod 2),
          if (L.mulVec xy.1 + (fun i ↦ t i * xy.2 i) = 0 ∧ L.mulVec xy.2 = 0)
          then (1 : ℝ) else 0 := by
    have hsub :
        Nat.card (selmerPlusSubmodule L t) =
          (Finset.univ.filter fun xy : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦
            L.mulVec xy.1 + (fun i ↦ t i * xy.2 i) = 0 ∧ L.mulVec xy.2 = 0).card := by
      let Sfin := Finset.univ.filter fun xy : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦
        L.mulVec xy.1 + (fun i ↦ t i * xy.2 i) = 0 ∧ L.mulVec xy.2 = 0
      let e : selmerPlusSubmodule L t ≃ Sfin :=
        { toFun := fun ⟨xy, h⟩ ↦ ⟨xy, Finset.mem_filter.mpr ⟨Finset.mem_univ xy, h⟩⟩
          invFun := fun ⟨xy, h⟩ ↦ ⟨xy, (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hsub, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  rw [hcard]
  have horth (xy : (Fin k → ZMod 2) × (Fin k → ZMod 2)) :
      (if (L.mulVec xy.1 + (fun i ↦ t i * xy.2 i) = 0 ∧ L.mulVec xy.2 = 0)
       then (1 : ℝ) else 0) =
        ((4 : ℝ)⁻¹) ^ k *
          ∑ uv : (Fin k → ZMod 2) × (Fin k → ZMod 2),
            signZMod2
              ((∑ i : Fin k, uv.1 i * (L.mulVec xy.1 + (fun j ↦ t j * xy.2 j)) i) +
               (∑ i : Fin k, uv.2 i * L.mulVec xy.2 i)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [signZMod2_add, ← Finset.mul_sum, ← Finset.sum_mul, sum_vec_signZMod2]
    have hpow : ((4 : ℝ)⁻¹) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) = 1 := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    by_cases h1 : L.mulVec xy.1 + (fun i ↦ t i * xy.2 i) = 0 <;>
      by_cases h2 : L.mulVec xy.2 = 0
    · simp only [h1, h2, and_self, ↓reduceIte]; exact hpow.symm
    · simp only [h1, h2, and_false, ↓reduceIte]; ring
    · simp only [h1, h2, false_and, ↓reduceIte]; ring
    · simp only [h1, h2, false_and, ↓reduceIte]; ring
  simp_rw [horth, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type' (fun xy uv ↦ _)]
  rw [← Equiv.sum_comp (assignEquiv k)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp [assignEquiv]
  have hlin :
      (∑ i : Fin k, bucketU (w i) *
        (L.mulVec (fun j ↦ bucketX (w j)) i + t i * bucketY (w i))) +
      (∑ i : Fin k, bucketV (w i) * L.mulVec (fun j ↦ bucketY (w j)) i) =
      (∑ i : Fin k, threeExp (w i) * t i) +
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
        (fun p ↦ p.1 < p.2),
        linkBit (w p.1) (w p.2) * L p.1 p.2) := by
    have hsplit1 :
        (∑ i : Fin k, bucketU (w i) *
          (L.mulVec (fun j ↦ bucketX (w j)) i + t i * bucketY (w i))) =
        (∑ i : Fin k, bucketU (w i) * L.mulVec (fun j ↦ bucketX (w j)) i) +
        (∑ i : Fin k, threeExp (w i) * t i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [threeExp]
      ring
    rw [hsplit1, sum_mul_laplacian_mulVec hL_symm hL_one,
      sum_mul_laplacian_mulVec hL_symm hL_one]
    have hquad :
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p ↦ p.1 < p.2),
          L p.1 p.2 * (bucketU (w p.1) + bucketU (w p.2)) *
            (bucketX (w p.1) + bucketX (w p.2))) +
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p ↦ p.1 < p.2),
          L p.1 p.2 * (bucketV (w p.1) + bucketV (w p.2)) *
            (bucketY (w p.1) + bucketY (w p.2))) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
          (fun p ↦ p.1 < p.2),
          linkBit (w p.1) (w p.2) * L p.1 p.2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [linkBit]
      ring
    rw [add_right_comm, hquad, add_comm]
  rw [hlin, signZMod2_add, signZMod2_sum, signZMod2_sum, Finset.univ_product_univ]

/-! ## Section 3: `16`-Factorization Bijection and Exact `24`-Plane Decomposition -/

/-- Ordered `16`-factorizations `(D_0, …, D_{15})` of `n` (`∏ a, D_a = n`). -/
noncomputable def pi3Factorizations (n : ℕ) : Finset (Fin 16 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 16 ↦ n.divisors).filter fun D ↦ ∏ a : Fin 16, D a = n

/-- Map a prime-bucket assignment `w : Fin n.primeFactors.card → Fin 16` to the `16`-tuple
`D_a = ∏_{w i = a} p_i`. -/
noncomputable def assignToTuple (n : ℕ)
    (w : Fin n.primeFactors.card → Fin 16) : Fin 16 → ℕ :=
  fun a ↦ ∏ i ∈ Finset.univ.filter (fun i ↦ w i = a), pi3Prime n i

theorem prod_assignToTuple {n : ℕ} (hsq : Squarefree n)
    (w : Fin n.primeFactors.card → Fin 16) :
    ∏ a : Fin 16, assignToTuple n w a = n := by
  unfold assignToTuple
  rw [Finset.prod_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (w i)),
    prod_pi3Prime_eq hsq]

theorem assignToTuple_mem_pi3Factorizations {n : ℕ} (hsq : Squarefree n) (hn0 : n ≠ 0)
    (w : Fin n.primeFactors.card → Fin 16) :
    assignToTuple n w ∈ pi3Factorizations n := by
  rw [pi3Factorizations, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun a ↦ Nat.mem_divisors.mpr ⟨?_, hn0⟩, prod_assignToTuple hsq w⟩
  have h1 : assignToTuple n w a ∣ ∏ b : Fin 16, assignToTuple n w b :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  rwa [prod_assignToTuple hsq w] at h1

theorem assignToTuple_injective (n : ℕ) :
    Function.Injective (assignToTuple n) := by
  intro w₁ w₂ h
  funext i
  have hdvd : pi3Prime n i ∣ assignToTuple n w₁ (w₁ i) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  rw [congrFun h (w₁ i)] at hdvd
  unfold assignToTuple at hdvd
  obtain ⟨j, hj_mem, hdiv⟩ :=
    Prime.exists_mem_finset_dvd (pi3Prime_prime n i).prime hdvd
  have hpeq : pi3Prime n i = pi3Prime n j :=
    ((Nat.dvd_prime (pi3Prime_prime n j)).mp hdiv).resolve_left
      (pi3Prime_prime n i).ne_one
  have hij : i = j := pi3Prime_injective n hpeq
  subst hij
  exact ((Finset.mem_filter.mp hj_mem).2).symm

private theorem prod_eq_imp_eq_on_finset {ι : Type*} (s : Finset ι)
    (u v : ι → ℕ) (hpos : ∀ b ∈ s, 0 < u b) (hle : ∀ b ∈ s, u b ≤ v b)
    (hprod : ∏ b ∈ s, u b = ∏ b ∈ s, v b) :
    ∀ b ∈ s, u b = v b := by
  induction s using Finset.induction_on with
  | empty => intro b hb; exact absurd hb (Finset.notMem_empty b)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha] at hprod
    have hua_pos : 0 < u a := hpos a (Finset.mem_insert_self a s)
    have hus_pos : 0 < ∏ b ∈ s, u b :=
      Finset.prod_pos fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)
    have hua_le : u a ≤ v a := hle a (Finset.mem_insert_self a s)
    have hus_le : ∏ b ∈ s, u b ≤ ∏ b ∈ s, v b :=
      Finset.prod_le_prod (fun b hb ↦ hle b (Finset.mem_insert_of_mem hb))
    have hua_eq : u a = v a := by
      by_contra hne
      have hlt : u a < v a := lt_of_le_of_ne hua_le hne
      have h1 : u a * ∏ b ∈ s, u b < v a * ∏ b ∈ s, u b :=
        Nat.mul_lt_mul_of_pos_right hlt hus_pos
      have h2 : v a * ∏ b ∈ s, u b ≤ v a * ∏ b ∈ s, v b :=
        Nat.mul_le_mul_left (v a) hus_le
      omega
    have hus_eq : ∏ b ∈ s, u b = ∏ b ∈ s, v b := by
      rw [← hua_eq] at hprod
      exact Nat.eq_of_mul_eq_mul_left hua_pos hprod
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hua_eq
    · exact ih (fun c hc ↦ hpos c (Finset.mem_insert_of_mem hc))
        (fun c hc ↦ hle c (Finset.mem_insert_of_mem hc)) hus_eq b hbs

theorem assignToTuple_surjective {n : ℕ} (hsq : Squarefree n) (hn0 : n ≠ 0) :
    ∀ D ∈ pi3Factorizations n, ∃ w : Fin n.primeFactors.card → Fin 16,
      assignToTuple n w = D := by
  intro D hD
  have hprod : ∏ a : Fin 16, D a = n := (Finset.mem_filter.mp hD).2
  have hex (i : Fin n.primeFactors.card) : ∃ a : Fin 16, pi3Prime n i ∣ D a := by
    have hdvd_n : pi3Prime n i ∣ ∏ a : Fin 16, D a := by
      rw [hprod]
      exact Nat.dvd_of_mem_primeFactors (pi3Prime_mem n i)
    obtain ⟨a, _, ha⟩ :=
      Prime.exists_mem_finset_dvd (pi3Prime_prime n i).prime hdvd_n
    exact ⟨a, ha⟩
  let w : Fin n.primeFactors.card → Fin 16 := fun i ↦ Classical.choose (hex i)
  have hw_dvd (i : Fin n.primeFactors.card) : pi3Prime n i ∣ D (w i) :=
    Classical.choose_spec (hex i)
  have hdvd_all (a : Fin 16) : assignToTuple n w a ∣ D a := by
    unfold assignToTuple
    have hrec : ∀ S : Finset (Fin n.primeFactors.card),
        (∀ i ∈ S, pi3Prime n i ∣ D a) → (∏ i ∈ S, pi3Prime n i) ∣ D a := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert i S hi ih =>
        intro hS
        rw [Finset.prod_insert hi]
        have hcop : Nat.Coprime (pi3Prime n i) (∏ j ∈ S, pi3Prime n j) :=
          Nat.Coprime.prod_right fun j hj ↦
            (Nat.coprime_primes (pi3Prime_prime n i) (pi3Prime_prime n j)).mpr
              fun heq ↦ hi (pi3Prime_injective n heq ▸ hj)
        exact hcop.mul_dvd_of_dvd_of_dvd
          (hS i (Finset.mem_insert_self i S))
          (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    refine hrec _ fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rw [← hi.2]
    exact hw_dvd i
  have hD_pos (a : Fin 16) : 0 < D a := by
    by_contra h0
    have hDa0 : D a = 0 := by omega
    have hprod0 : ∏ b : Fin 16, D b = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) hDa0
    exact hn0 (hprod.symm.trans hprod0)
  have hle_all (a : Fin 16) : assignToTuple n w a ≤ D a :=
    Nat.le_of_dvd (hD_pos a) (hdvd_all a)
  have hA_pos (a : Fin 16) : 0 < assignToTuple n w a := by
    unfold assignToTuple
    exact Finset.prod_pos fun i _ ↦ pi3Prime_pos n i
  refine ⟨w, funext fun a ↦ ?_⟩
  exact prod_eq_imp_eq_on_finset Finset.univ (assignToTuple n w) D
    (fun b _ ↦ hA_pos b) (fun b _ ↦ hle_all b)
    ((prod_assignToTuple hsq w).trans hprod.symm) a (Finset.mem_univ a)

/-- The Jacobi character summand `g(D) ∈ {-1, +1}` for a `16`-tuple `D : Fin 16 → ℕ`. -/
def pi3Term (D : Fin 16 → ℕ) : ℝ :=
  (∏ a ∈ Finset.univ.filter (fun a : Fin 16 ↦ threeExp a = 1),
    (jacobiSym 3 (D a) : ℝ)) *
  (∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
    (fun q ↦ q.1 < q.2 ∧ linkBit q.1 q.2 = 1),
    (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ))

/-- Active support `{a : Fin 16 | D a ≠ 1}` of a `16`-tuple `D`. -/
def activeSupp (D : Fin 16 → ℕ) : Finset (Fin 16) :=
  Finset.univ.filter fun a : Fin 16 ↦ D a ≠ 1

theorem activeSupp_assignToTuple_subset_iff (n : ℕ)
    (w : Fin n.primeFactors.card → Fin 16) (U : Finset (Fin 16)) :
    activeSupp (assignToTuple n w) ⊆ U ↔ ∀ i : Fin n.primeFactors.card, w i ∈ U := by
  constructor
  · intro hsub i
    apply hsub
    rw [activeSupp, Finset.mem_filter]
    refine ⟨Finset.mem_univ (w i), ?_⟩
    intro h1
    have hdvd : pi3Prime n i ∣ assignToTuple n w (w i) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
    rw [h1] at hdvd
    exact (pi3Prime_prime n i).not_dvd_one hdvd
  · intro hall a ha
    rw [activeSupp, Finset.mem_filter] at ha
    by_contra haU
    have hempty : Finset.univ.filter (fun i : Fin n.primeFactors.card ↦ w i = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hwa
      exact haU (hwa ▸ hall i)
    have h1 : assignToTuple n w a = 1 := by
      unfold assignToTuple
      rw [hempty, Finset.prod_empty]
    exact ha.2 h1

private theorem jacobiSym_three_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ s, f i ≠ 0) :
    (jacobiSym 3 (∏ i ∈ s, f i) : ℝ) = ∏ i ∈ s, (jacobiSym 3 (f i) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : f i ≠ 0 := hpos i (Finset.mem_insert_self i s)
    have hfs : ∏ j ∈ s, f j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, jacobiSym.mul_right' 3 hfi hfs, Int.cast_mul,
      Finset.prod_insert hi, ih (fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj))]

private theorem jacobiSym_prod_left_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) (b : ℕ) :
    (jacobiSym ((∏ i ∈ s, f i : ℕ) : ℤ) b : ℝ) =
      ∏ i ∈ s, (jacobiSym (f i : ℤ) b : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul,
      Finset.prod_insert hi, ih]

private theorem jacobiSym_prod_right_pos {ι : Type*} (a : ℤ) (s : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ s, f i ≠ 0) :
    (jacobiSym a (∏ i ∈ s, f i) : ℝ) = ∏ i ∈ s, (jacobiSym a (f i) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : f i ≠ 0 := hpos i (Finset.mem_insert_self i s)
    have hfs : ∏ j ∈ s, f j ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, jacobiSym.mul_right' a hfi hfs, Int.cast_mul,
      Finset.prod_insert hi, ih (fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj))]

private theorem signZMod2_pi3ThreeVec_eq {h n : ℕ} (hn : AdmissiblePi3 h n)
    (i : Fin n.primeFactors.card) :
    signZMod2 (pi3ThreeVec n i) = (jacobiSym 3 (pi3Prime n i) : ℝ) := by
  have hnot3 : ¬(3 ∣ pi3Prime n i) := fun hdvd ↦
    hn.prime_ne_three (pi3Prime_mem n i)
      (((Nat.dvd_prime (pi3Prime_prime n i)).mp hdvd).resolve_left (by decide)).symm
  have hgcd : Int.gcd 3 (pi3Prime n i : ℤ) = 1 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3
  unfold pi3ThreeVec
  rcases jacobiSym.eq_one_or_neg_one hgcd with h1 | hm1
  · simp [h1]
  · simp [hm1]

private theorem signZMod2_pi3Laplacian_eq {h n : ℕ} (hn : AdmissiblePi3 h n)
    {i j : Fin n.primeFactors.card} (hij : i ≠ j) :
    signZMod2 (pi3Laplacian n i j) = (jacobiSym (pi3Prime n i : ℤ) (pi3Prime n j) : ℝ) := by
  have hp_i4 : pi3Prime n i % 4 = 1 := hn.prime_mod_four (pi3Prime_mem n i)
  have hp_j_odd : Odd (pi3Prime n j) :=
    Nat.odd_iff.mpr (by have := hn.prime_mod_four (pi3Prime_mem n j); omega)
  have hqr : jacobiSym (pi3Prime n j : ℤ) (pi3Prime n i) =
      jacobiSym (pi3Prime n i : ℤ) (pi3Prime n j) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hp_i4 hp_j_odd).symm
  have hcop : Nat.Coprime (pi3Prime n i) (pi3Prime n j) :=
    (Nat.coprime_primes (pi3Prime_prime n i) (pi3Prime_prime n j)).mpr
      (fun heq ↦ hij (pi3Prime_injective n heq))
  have hgcd : Int.gcd (pi3Prime n i : ℤ) (pi3Prime n j : ℤ) = 1 := hcop
  unfold pi3Laplacian
  simp only [hij, ↓reduceIte, hqr]
  rcases jacobiSym.eq_one_or_neg_one hgcd with h1 | hm1
  · simp [h1]
  · simp [hm1]

theorem pi3Term_assignToTuple {h n : ℕ} (hn : AdmissiblePi3 h n)
    (w : Fin n.primeFactors.card → Fin 16) :
    pi3Term (assignToTuple n w) =
      (∏ i : Fin n.primeFactors.card, signZMod2 (threeExp (w i) * pi3ThreeVec n i)) *
      (∏ p ∈ (Finset.univ ×ˢ Finset.univ :
          Finset (Fin n.primeFactors.card × Fin n.primeFactors.card)).filter
          (fun p ↦ p.1 < p.2),
        signZMod2 (linkBit (w p.1) (w p.2) * pi3Laplacian n p.1 p.2)) := by
  unfold pi3Term
  congr 1
  · -- Single-bucket 3-character product
    have hfib :
        (∏ i : Fin n.primeFactors.card, signZMod2 (threeExp (w i) * pi3ThreeVec n i)) =
          ∏ a : Fin 16, ∏ i ∈ Finset.univ.filter (fun i ↦ w i = a),
            signZMod2 (threeExp (w i) * pi3ThreeVec n i) :=
      (Finset.prod_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (w i)) _).symm
    rw [hfib, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin 16 ↦ threeExp a = 1)]
    have hrest1 :
        (∏ a ∈ Finset.univ.filter (fun a : Fin 16 ↦ ¬threeExp a = 1),
          ∏ i ∈ Finset.univ.filter (fun i ↦ w i = a),
            signZMod2 (threeExp (w i) * pi3ThreeVec n i)) = 1 := by
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have hne1 : threeExp a ≠ 1 := (Finset.mem_filter.mp ha).2
      have hta0 : threeExp a = 0 := by
        rcases zmod2_zero_or_one (threeExp a) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hwi : w i = a := (Finset.mem_filter.mp hi).2
      rw [hwi, hta0, zero_mul, signZMod2_zero]
    rw [hrest1, mul_one]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hta : threeExp a = 1 := (Finset.mem_filter.mp ha).2
    unfold assignToTuple
    rw [jacobiSym_three_prod_pos _ _ (fun i _ ↦ pi3Prime_ne_zero n i)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hwi : w i = a := (Finset.mem_filter.mp hi).2
    rw [hwi, hta, one_mul, signZMod2_pi3ThreeVec_eq hn i]
  · -- Quadratic linking product
    let k := n.primeFactors.card
    let Q_lnk := (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ q.1 < q.2 ∧ linkBit q.1 q.2 = 1)
    let P_lt := (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).filter
      (fun p ↦ p.1 < p.2)
    let P_act := P_lt.filter (fun p ↦ linkBit (w p.1) (w p.2) = 1)
    have hP_red :
        (∏ p ∈ P_lt, signZMod2 (linkBit (w p.1) (w p.2) * pi3Laplacian n p.1 p.2)) =
          ∏ p ∈ P_act, signZMod2 (pi3Laplacian n p.1 p.2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not P_lt (fun p ↦ linkBit (w p.1) (w p.2) = 1)]
      have hrest1 :
          (∏ p ∈ P_lt.filter (fun p ↦ ¬linkBit (w p.1) (w p.2) = 1),
            signZMod2 (linkBit (w p.1) (w p.2) * pi3Laplacian n p.1 p.2)) = 1 := by
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hne1 : linkBit (w p.1) (w p.2) ≠ 1 := (Finset.mem_filter.mp hp).2
        have hl0 : linkBit (w p.1) (w p.2) = 0 := by
          rcases zmod2_zero_or_one (linkBit (w p.1) (w p.2)) with h0 | h1
          · exact h0
          · exact absurd h1 hne1
        rw [hl0, zero_mul, signZMod2_zero]
      rw [hrest1, mul_one]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hl1 : linkBit (w p.1) (w p.2) = 1 := (Finset.mem_filter.mp hp).2
      rw [hl1, one_mul]
    rw [hP_red]
    -- Map each active pair p = (i, j) (i < j) to q = (min(w i, w j), max(w i, w j)) ∈ Q_lnk
    let proj : Fin k × Fin k → Fin 16 × Fin 16 :=
      fun p ↦ if w p.1 < w p.2 then (w p.1, w p.2) else (w p.2, w p.1)
    have hmaps : ∀ p ∈ P_act, proj p ∈ Q_lnk := by
      intro p hp
      have hl1 : linkBit (w p.1) (w p.2) = 1 := (Finset.mem_filter.mp hp).2
      have hwne : w p.1 ≠ w p.2 := fun heq ↦ by
        rw [heq, linkBit_self] at hl1; exact zero_ne_one hl1
      dsimp [proj, Q_lnk]
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hlt, hl1⟩
      · have hgt : w p.2 < w p.1 := lt_of_le_of_ne (le_of_not_gt hlt) hwne.symm
        rw [linkBit_comm] at hl1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hgt, hl1⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
    have hq_lnk : linkBit q.1 q.2 = 1 := (Finset.mem_filter.mp hq).2.2
    let F1 := Finset.univ.filter (fun i : Fin k ↦ w i = q.1)
    let F2 := Finset.univ.filter (fun j : Fin k ↦ w j = q.2)
    change (jacobiSym (assignToTuple n w q.1 : ℤ) (assignToTuple n w q.2) : ℝ) = _
    unfold assignToTuple
    rw [jacobiSym_prod_left_nat]
    have hsecond :
        (∏ i ∈ F1, (jacobiSym (pi3Prime n i : ℤ) (∏ j ∈ F2, pi3Prime n j) : ℝ)) =
          ∏ x ∈ F1 ×ˢ F2, (jacobiSym (pi3Prime n x.1 : ℤ) (pi3Prime n x.2) : ℝ) := by
      rw [Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact jacobiSym_prod_right_pos _ F2 _ (fun j _ ↦ pi3Prime_ne_zero n j)
    rw [hsecond]
    -- Bijection between F1 ×ˢ F2 and {p ∈ P_act | proj p = q}
    refine Finset.prod_bij (fun x _ ↦ if x.1 < x.2 then (x.1, x.2) else (x.2, x.1))
      ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hx
      rw [Finset.mem_product] at hx
      have hwi : w i = q.1 := (Finset.mem_filter.mp hx.1).2
      have hwj : w j = q.2 := (Finset.mem_filter.mp hx.2).2
      have hij_ne : i ≠ j := fun heq ↦ by
        subst heq; rw [hwi] at hwj; exact hq_lt.ne hwj
      dsimp
      split_ifs with hij
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩, ?_⟩, ?_⟩
        · rw [hwi, hwj, hq_lnk]
        · dsimp [proj]; simp [hwi, hwj, hq_lt]
      · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hji⟩, ?_⟩, ?_⟩
        · rw [hwj, hwi, linkBit_comm, hq_lnk]
        · dsimp [proj]; simp [hwj, hwi, not_lt_of_gt hq_lt]
    · intro ⟨i₁, j₁⟩ hx₁ ⟨i₂, j₂⟩ hx₂ heq
      rw [Finset.mem_product] at hx₁ hx₂
      have hwi₁ : w i₁ = q.1 := (Finset.mem_filter.mp hx₁.1).2
      have hwj₁ : w j₁ = q.2 := (Finset.mem_filter.mp hx₁.2).2
      have hwi₂ : w i₂ = q.1 := (Finset.mem_filter.mp hx₂.1).2
      have hwj₂ : w j₂ = q.2 := (Finset.mem_filter.mp hx₂.2).2
      dsimp at heq
      split_ifs at heq with h1 h2 h2
      · exact heq
      · cases heq; rw [hwi₁] at hwj₂; exact absurd hwj₂ hq_lt.ne
      · cases heq; rw [hwj₁] at hwi₂; exact absurd hwi₂.symm hq_lt.ne
      · cases heq; rfl
    · intro ⟨u, v⟩ hp
      have hp_act : (u, v) ∈ P_act := (Finset.mem_filter.mp hp).1
      have hp_lt : u < v := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_act).1).2
      have hproj : proj (u, v) = q := (Finset.mem_filter.mp hp).2
      dsimp [proj] at hproj
      split_ifs at hproj with hwlt
      · refine ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, by simp [hp_lt]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, congrArg Prod.fst hproj⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, congrArg Prod.snd hproj⟩
      · refine ⟨(v, u), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, congrArg Prod.fst hproj⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, congrArg Prod.snd hproj⟩
        · simp [not_lt_of_gt hp_lt]
    · intro ⟨i, j⟩ hx
      rw [Finset.mem_product] at hx
      have hwi : w i = q.1 := (Finset.mem_filter.mp hx.1).2
      have hwj : w j = q.2 := (Finset.mem_filter.mp hx.2).2
      have hij_ne : i ≠ j := fun heq ↦ by
        subst heq; rw [hwi] at hwj; exact hq_lt.ne hwj
      dsimp
      split_ifs with hij
      · exact (signZMod2_pi3Laplacian_eq hn hij.ne).symm
      · rw [signZMod2_pi3Laplacian_eq hn hij_ne.symm]
        have hp_i4 : pi3Prime n i % 4 = 1 := hn.prime_mod_four (pi3Prime_mem n i)
        have hp_j_odd : Odd (pi3Prime n j) :=
          Nat.odd_iff.mpr (by have := hn.prime_mod_four (pi3Prime_mem n j); omega)
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hp_i4 hp_j_odd]

/-- **Exact `16`-Factorization Formula for `2 · 2^{s(E_{n, π/3})}`**:
For every `n ∈ S(∞, h)` (`h ∈ {5, 13}`),
`2 * (2 : ℝ) ^ selmerRankPi3 n = 4^{-ω(n)} * ∑_{D ∈ pi3Factorizations n} pi3Term D`. -/
theorem two_mul_two_pow_selmerRankPi3_eq_factorization_sum {h n : ℕ}
    (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    2 * ((2 : ℝ) ^ selmerRankPi3 n) =
      ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
        ∑ D ∈ pi3Factorizations n, pi3Term D := by
  have hcard_nat :
      2 * 2 ^ selmerRankPi3 n =
        Nat.card (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) := by
    have h1 := selmerCardPi3_eq_two_mul_plus hh hn
    have h2 := (selmerCardPi3_eq_four_mul_two_pow hh hn).1
    omega
  have hcard_real :
      2 * ((2 : ℝ) ^ selmerRankPi3 n) =
        (Nat.card (selmerPlusSubmodule (pi3Laplacian n) (pi3ThreeVec n)) : ℝ) := by
    exact_mod_cast hcard_nat
  rw [hcard_real, card_selmerPlusSubmodule_eq_bucket_sum
    (pi3Laplacian_isSymm hn) (pi3Laplacian_mulVec_one n) (pi3ThreeVec n)]
  congr 1
  refine Finset.sum_bij (fun w _ ↦ assignToTuple n w) ?_ ?_ ?_ ?_
  · intro w _
    exact assignToTuple_mem_pi3Factorizations hn.1 (hn.ne_zero hh) w
  · intro w₁ _ w₂ _ heq
    exact assignToTuple_injective n heq
  · intro D hD
    rcases assignToTuple_surjective hn.1 (hn.ne_zero hh) D hD with ⟨w, rfl⟩
    exact ⟨w, Finset.mem_univ w, rfl⟩
  · intro w _
    exact (pi3Term_assignToTuple hn w).symm

/-- Number of prime factors `p ∣ n` satisfying `p ≡ 5 (mod 12)` (equivalently `J(3 | p) = -1`
for `n ∈ S(∞, h)`). -/
def omegaFiveMod12 (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p ↦ p % 12 = 5).card

theorem pi3ThreeVec_eq_one_iff_mod12 {h n : ℕ} (hn : AdmissiblePi3 h n)
    (i : Fin n.primeFactors.card) :
    pi3ThreeVec n i = 1 ↔ pi3Prime n i % 12 = 5 := by
  have hp4 : pi3Prime n i % 4 = 1 := hn.prime_mod_four (pi3Prime_mem n i)
  have hp_ne3 : pi3Prime n i ≠ 3 := hn.prime_ne_three (pi3Prime_mem n i)
  have hnot3 : ¬(3 ∣ pi3Prime n i) := fun hdvd ↦
    hp_ne3 (((Nat.dvd_prime (pi3Prime_prime n i)).mp hdvd).resolve_left (by decide)).symm
  have hmod12_cases : pi3Prime n i % 12 = 1 ∨ pi3Prime n i % 12 = 5 := by
    have : pi3Prime n i % 3 ≠ 0 := fun h0 ↦ hnot3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hqr : jacobiSym 3 (pi3Prime n i) = jacobiSym (pi3Prime n i : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hp4
  unfold pi3ThreeVec
  rw [hqr, jacobiSym.mod_left]
  rcases hmod12_cases with h1 | h5
  · have hm3 : (pi3Prime n i : ℤ) % ((3 : ℕ) : ℤ) = 1 := by omega
    rw [hm3, jacobiSym.one_left 3]
    simp [h1]
  · have hm3 : (pi3Prime n i : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    have hj23 : jacobiSym 2 3 = -1 := by
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_two (by decide)]
      rfl
    rw [hm3, hj23]
    simp [h5]

theorem card_pi3ThreeVec_one_eq_omegaFiveMod12 {h n : ℕ} (hn : AdmissiblePi3 h n) :
    (Finset.univ.filter fun i : Fin n.primeFactors.card ↦ pi3ThreeVec n i = 1).card =
      omegaFiveMod12 n := by
  unfold omegaFiveMod12
  refine Finset.card_bij (fun i _ ↦ pi3Prime n i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨pi3Prime_mem n i, (pi3ThreeVec_eq_one_iff_mod12 hn i).mp hi.2⟩
  · intro i₁ _ i₂ _ h
    exact pi3Prime_injective n h
  · intro p hp
    rw [Finset.mem_filter] at hp
    let i : Fin n.primeFactors.card := (pi3IdxEquiv n).symm ⟨p, hp.1⟩
    have hpi : pi3Prime n i = p := by
      unfold pi3Prime
      change ((pi3IdxEquiv n) ((pi3IdxEquiv n).symm ⟨p, hp.1⟩)).1 = p
      simp
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hpi⟩
    rw [pi3ThreeVec_eq_one_iff_mod12 hn i, hpi]
    exact hp.2

/-- Exact contribution of a single unlinked `4`-plane `U ∈ unlinkedFourPlanes`. -/
theorem sum_pi3Term_subset_unlinkedFourPlane {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) {U : Finset (Fin 16)} (hU : U ∈ unlinkedFourPlanes) :
    ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
        (∑ D ∈ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ U), pi3Term D) =
      if threeCount U = 0 then 1
      else if threeCount U = 1 then ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n
      else if threeCount U = 2 then (if omegaFiveMod12 n = 0 then 1 else 0)
      else (if h = 5 then -1 else 1) := by
  have hU_card : U.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
  have hU_unl : ∀ a ∈ U, ∀ b ∈ U, linkBit a b = 0 :=
    (isUnlinkedSet_iff U).mp (Finset.mem_filter.mp hU).2
  -- Pull back to Fintype.piFinset (fun _ ↦ U)
  have hpull :
      (∑ D ∈ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ U), pi3Term D) =
        ∑ w ∈ Fintype.piFinset (fun _ : Fin n.primeFactors.card ↦ U),
          ∏ i : Fin n.primeFactors.card, signZMod2 (threeExp (w i) * pi3ThreeVec n i) := by
    refine Finset.sum_bij'
      (fun D hD ↦ Classical.choose
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1))
      (fun w _ ↦ assignToTuple n w) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      set w := Classical.choose
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
      have hw : assignToTuple n w = D := Classical.choose_spec
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
      rw [Fintype.mem_piFinset, ← activeSupp_assignToTuple_subset_iff n w U, hw]
      exact (Finset.mem_filter.mp hD).2
    · intro w hw
      rw [Fintype.mem_piFinset] at hw
      exact Finset.mem_filter.mpr
        ⟨assignToTuple_mem_pi3Factorizations hn.1 (hn.ne_zero hh) w,
         (activeSupp_assignToTuple_subset_iff n w U).mpr hw⟩
    · intro D hD
      exact Classical.choose_spec
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
    · intro w _
      apply assignToTuple_injective n
      exact Classical.choose_spec
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) (assignToTuple n w)
          (assignToTuple_mem_pi3Factorizations hn.1 (hn.ne_zero hh) w))
    · intro D hD
      set w := Classical.choose
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
      have hw : assignToTuple n w = D := Classical.choose_spec
        (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
      have hwU : ∀ i, w i ∈ U := by
        rw [← activeSupp_assignToTuple_subset_iff n w U, hw]
        exact (Finset.mem_filter.mp hD).2
      rw [← hw, pi3Term_assignToTuple hn w]
      have hquad1 :
          (∏ p ∈ (Finset.univ ×ˢ Finset.univ :
              Finset (Fin n.primeFactors.card × Fin n.primeFactors.card)).filter
              (fun p ↦ p.1 < p.2),
            signZMod2 (linkBit (w p.1) (w p.2) * pi3Laplacian n p.1 p.2)) = 1 := by
        refine Finset.prod_eq_one fun p _ ↦ ?_
        rw [hU_unl (w p.1) (hwU p.1) (w p.2) (hwU p.2), zero_mul, signZMod2_zero]
      rw [hquad1, mul_one]
  have hps :
      (∑ w ∈ Fintype.piFinset (fun _ : Fin n.primeFactors.card ↦ U),
        ∏ i : Fin n.primeFactors.card, signZMod2 (threeExp (w i) * pi3ThreeVec n i)) =
      ∏ i : Fin n.primeFactors.card, ∑ a ∈ U, signZMod2 (threeExp a * pi3ThreeVec n i) :=
    (Finset.prod_univ_sum (fun _ : Fin n.primeFactors.card ↦ U)
      (fun i a ↦ signZMod2 (threeExp a * pi3ThreeVec n i))).symm
  rw [hpull, hps]
  have hinner (i : Fin n.primeFactors.card) :
      (∑ a ∈ U, signZMod2 (threeExp a * pi3ThreeVec n i)) =
        ((4 - threeCount U : ℕ) : ℝ) + (threeCount U : ℝ) * signZMod2 (pi3ThreeVec n i) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun a ↦ threeExp a = 1)]
    have h1 : (∑ a ∈ U.filter (fun a ↦ threeExp a = 1),
        signZMod2 (threeExp a * pi3ThreeVec n i)) =
        (threeCount U : ℝ) * signZMod2 (pi3ThreeVec n i) := by
      calc (∑ a ∈ U.filter (fun a ↦ threeExp a = 1),
              signZMod2 (threeExp a * pi3ThreeVec n i))
          = ∑ _a ∈ U.filter (fun a ↦ threeExp a = 1), signZMod2 (pi3ThreeVec n i) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [(Finset.mem_filter.mp ha).2, one_mul]
        _ = (threeCount U : ℝ) * signZMod2 (pi3ThreeVec n i) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have h0 : (∑ a ∈ U.filter (fun a ↦ ¬threeExp a = 1),
        signZMod2 (threeExp a * pi3ThreeVec n i)) = ((4 - threeCount U : ℕ) : ℝ) := by
      have hcard0 : (U.filter fun a ↦ ¬threeExp a = 1).card = 4 - threeCount U := by
        have := Finset.card_filter_add_card_filter_not (s := U) (fun a ↦ threeExp a = 1)
        unfold threeCount; omega
      calc (∑ a ∈ U.filter (fun a ↦ ¬threeExp a = 1),
              signZMod2 (threeExp a * pi3ThreeVec n i))
          = ∑ _a ∈ U.filter (fun a ↦ ¬threeExp a = 1), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have hne1 : threeExp a ≠ 1 := (Finset.mem_filter.mp ha).2
            have ha0 : threeExp a = 0 := by
              rcases zmod2_zero_or_one (threeExp a) with h | h
              · exact h
              · exact absurd h hne1
            rw [ha0, zero_mul, signZMod2_zero]
        _ = ((4 - threeCount U : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard0, nsmul_eq_mul, mul_one]
    rw [h1, h0, add_comm]
  simp_rw [hinner]
  have h4inv : ((4 : ℝ)⁻¹) ^ n.primeFactors.card =
      ∏ _i : Fin n.primeFactors.card, (4 : ℝ)⁻¹ := by simp
  rw [h4inv, ← Finset.prod_mul_distrib]
  rcases threeCount_mem_cases hU with hc | hc | hc | hc
  · -- c = 0
    rw [hc]; simp
  · -- c = 1
    rw [hc]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hcongr :
        (∏ i : Fin n.primeFactors.card,
          (4 : ℝ)⁻¹ * (((4 - 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * signZMod2 (pi3ThreeVec n i))) =
        ∏ i : Fin n.primeFactors.card,
          if pi3ThreeVec n i = 1 then (2 : ℝ)⁻¹ else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases zmod2_zero_or_one (pi3ThreeVec n i) with h0 | h1
      · rw [h0]; norm_num [signZMod2]
      · rw [h1]; norm_num [signZMod2]
    rw [hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      card_pi3ThreeVec_one_eq_omegaFiveMod12 hn]
  · -- c = 2
    rw [hc]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hcongr :
        (∏ i : Fin n.primeFactors.card,
          (4 : ℝ)⁻¹ * (((4 - 2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * signZMod2 (pi3ThreeVec n i))) =
        ∏ i : Fin n.primeFactors.card,
          if pi3ThreeVec n i = 1 then (0 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases zmod2_zero_or_one (pi3ThreeVec n i) with h0 | h1
      · rw [h0]; norm_num [signZMod2]
      · rw [h1]; norm_num [signZMod2]
    rw [hcongr]
    by_cases hom : omegaFiveMod12 n = 0
    · simp only [hom, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hne1 : pi3ThreeVec n i ≠ 1 := by
        intro h1
        have hpos : 0 < omegaFiveMod12 n := by
          rw [← card_pi3ThreeVec_one_eq_omegaFiveMod12 hn]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩
        omega
      simp [hne1]
    · simp only [hom, ↓reduceIte]
      have hpos : 0 < (Finset.univ.filter fun i : Fin n.primeFactors.card ↦
          pi3ThreeVec n i = 1).card := by
        rw [card_pi3ThreeVec_one_eq_omegaFiveMod12 hn]; omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [(Finset.mem_filter.mp hi₀).2]
  · -- c = 4
    rw [hc]; simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hcongr :
        (∏ i : Fin n.primeFactors.card,
          (4 : ℝ)⁻¹ * (((4 - 4 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) * signZMod2 (pi3ThreeVec n i))) =
        ∏ i : Fin n.primeFactors.card, signZMod2 (pi3ThreeVec n i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      norm_num; ring
    rw [hcongr, ← signZMod2_sum, sum_pi3ThreeVec_eq hh hn]
    rcases hh with rfl | rfl <;> simp

/-- Linked Jacobi remainder `R_{linked}(n)` summing over all `16`-factorizations of `n` whose
active support contains at least one linked pair (`isUnlinkedSet (activeSupp D) = false`). -/
noncomputable def pi3LinkedRem (n : ℕ) : ℝ :=
  ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
    ∑ D ∈ (pi3Factorizations n).filter (fun D ↦ isUnlinkedSet (activeSupp D) = false),
      pi3Term D

/-- Small-support unlinked overlap remainder `R_{≤3}(n)` accounting for unlinked factorizations
whose active support has `≤ 3` active buckets. -/
noncomputable def pi3SmallUnlinkedRem (n : ℕ) : ℝ :=
  ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
    ((∑ D ∈ (pi3Factorizations n).filter (fun D ↦ isUnlinkedSet (activeSupp D) = true),
        pi3Term D) -
     (∑ U ∈ unlinkedFourPlanes,
        ∑ D ∈ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ U),
          pi3Term D))

/-- **Exact Pointwise `24`-Plane Decomposition of `2 · 2^{s(E_{n, π/3})}`**:
For every admissible `n ∈ S(∞, h)` (`h ∈ {5, 13}`),
`2 · 2^{s(n)} = (8 or 10) + 8 · (1/2)^{ω_{5 mod 12}(n)} + 6 · 1_{ω_{5 mod 12}(n) = 0} + R_{≤3}(n) + R_{linked}(n)`.
In particular, dividing by `2` separates the exact main constant `4` (`h = 5`) and `5` (`h = 13`),
refuting Bhowmick–Pal's claimed `9` (`arXiv:2602.08912v2`, Theorem 1.2 & Lemma 4.3). -/
theorem two_mul_two_pow_selmerRankPi3_eq_main_plus_rem {h n : ℕ}
    (hh : h = 5 ∨ h = 13) (hn : AdmissiblePi3 h n) :
    2 * ((2 : ℝ) ^ selmerRankPi3 n) =
      (if h = 5 then 8 else 10) +
        8 * ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n +
        (if omegaFiveMod12 n = 0 then 6 else 0) +
        pi3SmallUnlinkedRem n +
        pi3LinkedRem n := by
  rw [two_mul_two_pow_selmerRankPi3_eq_factorization_sum hh hn]
  have hsplit :
      (∑ D ∈ pi3Factorizations n, pi3Term D) =
        (∑ D ∈ (pi3Factorizations n).filter (fun D ↦ isUnlinkedSet (activeSupp D) = true),
          pi3Term D) +
        (∑ D ∈ (pi3Factorizations n).filter (fun D ↦ isUnlinkedSet (activeSupp D) = false),
          pi3Term D) := by
    rw [← Finset.sum_filter_add_sum_filter_not (pi3Factorizations n)
      (fun D ↦ isUnlinkedSet (activeSupp D) = true)]
    simp
  have hplanes :
      ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
          (∑ U ∈ unlinkedFourPlanes,
            ∑ D ∈ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ U), pi3Term D) =
        (if h = 5 then 8 else 10) +
          8 * ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n +
          (if omegaFiveMod12 n = 0 then 6 else 0) := by
    rw [Finset.mul_sum]
    have heval :
        (∑ U ∈ unlinkedFourPlanes,
          ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
            ∑ D ∈ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ U), pi3Term D) =
        ∑ U ∈ unlinkedFourPlanes,
          (if threeCount U = 0 then (1 : ℝ)
           else if threeCount U = 1 then ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n
           else if threeCount U = 2 then (if omegaFiveMod12 n = 0 then 1 else 0)
           else (if h = 5 then -1 else 1)) :=
      Finset.sum_congr rfl fun U hU ↦ sum_pi3Term_subset_unlinkedFourPlane hh hn hU
    rw [heval]
    have hsum_ite (k : ℕ) (c : ℝ) :
        (∑ U ∈ unlinkedFourPlanes, if threeCount U = k then c else 0) =
          ((unlinkedFourPlanes.filter fun U ↦ threeCount U = k).card : ℝ) * c := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpart :
        (∑ U ∈ unlinkedFourPlanes,
          (if threeCount U = 0 then (1 : ℝ)
           else if threeCount U = 1 then ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n
           else if threeCount U = 2 then (if omegaFiveMod12 n = 0 then 1 else 0)
           else (if h = 5 then -1 else 1))) =
        ((unlinkedFourPlanes.filter fun U ↦ threeCount U = 0).card : ℝ) * 1 +
        ((unlinkedFourPlanes.filter fun U ↦ threeCount U = 1).card : ℝ) *
          (((2 : ℝ)⁻¹) ^ omegaFiveMod12 n) +
        ((unlinkedFourPlanes.filter fun U ↦ threeCount U = 2).card : ℝ) *
          (if omegaFiveMod12 n = 0 then 1 else 0) +
        ((unlinkedFourPlanes.filter fun U ↦ threeCount U = 4).card : ℝ) *
          (if h = 5 then -1 else 1) := by
      have hrewrite :
          ∀ U ∈ unlinkedFourPlanes,
            (if threeCount U = 0 then (1 : ℝ)
             else if threeCount U = 1 then ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n
             else if threeCount U = 2 then (if omegaFiveMod12 n = 0 then 1 else 0)
             else (if h = 5 then -1 else 1)) =
            (if threeCount U = 0 then (1 : ℝ) else 0) +
            (if threeCount U = 1 then ((2 : ℝ)⁻¹) ^ omegaFiveMod12 n else 0) +
            (if threeCount U = 2 then (if omegaFiveMod12 n = 0 then 1 else 0) else 0) +
            (if threeCount U = 4 then (if h = 5 then -1 else 1) else 0) := by
        intro U hU
        rcases threeCount_mem_cases hU with hc | hc | hc | hc <;> simp [hc]
      rw [Finset.sum_congr rfl hrewrite]
      simp only [Finset.sum_add_distrib]
      rw [hsum_ite 0 1, hsum_ite 1 (((2 : ℝ)⁻¹) ^ omegaFiveMod12 n),
        hsum_ite 2 (if omegaFiveMod12 n = 0 then 1 else 0),
        hsum_ite 4 (if h = 5 then -1 else 1)]
    rw [hpart, card_unlinkedFourPlanes_threeCount_zero, card_unlinkedFourPlanes_threeCount_one,
      card_unlinkedFourPlanes_threeCount_two, card_unlinkedFourPlanes_threeCount_four]
    rcases hh with rfl | rfl <;> by_cases hom : omegaFiveMod12 n = 0 <;> simp [hom] <;> ring
  unfold pi3SmallUnlinkedRem pi3LinkedRem
  rw [hsplit]
  linarith [hplanes]

private theorem abs_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, |f x| ≤ 1) : |∏ x ∈ s, f x| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, abs_mul]
    calc |f x| * |∏ y ∈ s, f y|
        ≤ 1 * 1 := mul_le_mul (hf x (Finset.mem_insert_self x s))
            (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1

theorem abs_pi3Term_le_one (D : Fin 16 → ℕ) : |pi3Term D| ≤ 1 := by
  unfold pi3Term
  rw [abs_mul]
  have h1 : |∏ a ∈ Finset.univ.filter (fun a : Fin 16 ↦ threeExp a = 1),
      (jacobiSym 3 (D a) : ℝ)| ≤ 1 := by
    refine abs_prod_le_one _ _ fun a _ ↦ ?_
    rcases jacobiSym.trichotomy 3 (D a) with h | h | h <;> simp [h]
  have h2 : |∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
      (fun q ↦ q.1 < q.2 ∧ linkBit q.1 q.2 = 1),
      (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)| ≤ 1 := by
    refine abs_prod_le_one _ _ fun q _ ↦ ?_
    rcases jacobiSym.trichotomy (D q.1 : ℤ) (D q.2) with h | h | h <;> simp [h]
  calc |∏ a ∈ Finset.univ.filter (fun a : Fin 16 ↦ threeExp a = 1), (jacobiSym 3 (D a) : ℝ)| *
       |∏ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 16 × Fin 16)).filter
          (fun q ↦ q.1 < q.2 ∧ linkBit q.1 q.2 = 1), (jacobiSym (D q.1 : ℤ) (D q.2) : ℝ)|
      ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Pointwise upper bound `|R_{≤3}(n)| ≤ 13440 · (3/4)^{ω(n)}` on the small-support unlinked
overlap remainder. -/
theorem abs_pi3SmallUnlinkedRem_le {h n : ℕ} (hh : h = 5 ∨ h = 13)
    (hn : AdmissiblePi3 h n) :
    |pi3SmallUnlinkedRem n| ≤ 13440 * ((3 : ℝ) / 4) ^ n.primeFactors.card := by
  unfold pi3SmallUnlinkedRem
  have hswap :
      (∑ U ∈ unlinkedFourPlanes,
        ∑ D ∈ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ U), pi3Term D) =
      ∑ D ∈ pi3Factorizations n,
        (((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ) * pi3Term D) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hdiff :
      (∑ D ∈ (pi3Factorizations n).filter (fun D ↦ isUnlinkedSet (activeSupp D) = true),
        pi3Term D) -
      (∑ D ∈ pi3Factorizations n,
        (((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ) * pi3Term D)) =
      ∑ D ∈ (pi3Factorizations n).filter
          (fun D ↦ isUnlinkedSet (activeSupp D) = true ∧ (activeSupp D).card ≤ 3),
        ((1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)) * pi3Term D) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases hunl : isUnlinkedSet (activeSupp D) = true
    · have hle4 : (activeSupp D).card ≤ 4 := card_le_four_of_isUnlinkedSet hunl
      by_cases hle3 : (activeSupp D).card ≤ 3
      · simp [hunl, hle3]; ring
      · have hcard4 : (activeSupp D).card = 4 := by omega
        have huniq : unlinkedFourPlanes.filter (fun U ↦ activeSupp D ⊆ U) = {activeSupp D} := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_singleton, unlinkedFourPlanes,
            Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · rintro ⟨⟨hU4, _⟩, hsub⟩
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          · rintro rfl
            exact ⟨⟨hcard4, hunl⟩, Finset.Subset.refl _⟩
        simp [hunl, hle3, huniq]
    · have hempty : unlinkedFourPlanes.filter (fun U ↦ activeSupp D ⊆ U) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro U hU hsub
        exact hunl (isUnlinkedSet_mono hsub (Finset.mem_filter.mp hU).2)
      simp [hunl, hempty]
  rw [hdiff, abs_mul,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) _)]
  have hterm_bound :
      |∑ D ∈ (pi3Factorizations n).filter
          (fun D ↦ isUnlinkedSet (activeSupp D) = true ∧ (activeSupp D).card ≤ 3),
        ((1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)) * pi3Term D)| ≤
      24 * (((pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3)).card : ℝ) := by
    calc |∑ D ∈ (pi3Factorizations n).filter
            (fun D ↦ isUnlinkedSet (activeSupp D) = true ∧ (activeSupp D).card ≤ 3),
          ((1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)) * pi3Term D)|
        ≤ ∑ D ∈ (pi3Factorizations n).filter
            (fun D ↦ isUnlinkedSet (activeSupp D) = true ∧ (activeSupp D).card ≤ 3),
          |(1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)) * pi3Term D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _D ∈ (pi3Factorizations n).filter
            (fun D ↦ isUnlinkedSet (activeSupp D) = true ∧ (activeSupp D).card ≤ 3), (24 : ℝ) := by
          refine Finset.sum_le_sum fun D _ ↦ ?_
          rw [abs_mul]
          have hc_le : (unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card ≤ 24 := by
            calc (unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card
                ≤ unlinkedFourPlanes.card := Finset.card_filter_le _ _
              _ = 24 := card_unlinkedFourPlanes
          have hc_real : ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ) ≤ 24 :=
            by exact_mod_cast hc_le
          have hc_nn : (0 : ℝ) ≤ (unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card :=
            Nat.cast_nonneg _
          have habs24 : |1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)| ≤ 24 := by
            rw [abs_le]; constructor <;> linarith
          calc |1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)| * |pi3Term D|
              ≤ 24 * 1 := mul_le_mul habs24 (abs_pi3Term_le_one D) (abs_nonneg _) (by norm_num)
            _ = 24 := mul_one 24
      _ ≤ ∑ _D ∈ (pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3), (24 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by norm_num)
          intro D hD
          rw [Finset.mem_filter] at hD ⊢
          exact ⟨hD.1, hD.2.2⟩
      _ = 24 * (((pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Count factorizations with #(activeSupp D) ≤ 3 via the 560 3-element subsets of Fin 16
  have hcard_le3 :
      ((pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3)).card ≤
        560 * 3 ^ n.primeFactors.card := by
    let P3 := (Finset.univ : Finset (Fin 16)).powersetCard 3
    have hP3_card : P3.card = 560 := by
      dsimp [P3]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have hcov :
        (pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3) ⊆
          P3.biUnion (fun T ↦ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ T)) := by
      intro D hD
      rw [Finset.mem_filter] at hD
      obtain ⟨A, hA_disj, hA_card⟩ :
          ∃ A ⊆ (Finset.univ : Finset (Fin 16)) \ activeSupp D,
            A.card = 3 - (activeSupp D).card := by
        refine Finset.exists_subset_card_eq ?_
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let T := activeSupp D ∪ A
      have hdisj : Disjoint (activeSupp D) A :=
        Finset.disjoint_sdiff.mono_right hA_disj
      have hT_card : T.card = 3 := by
        rw [Finset.card_union_of_disjoint hdisj, hA_card]; omega
      rw [Finset.mem_biUnion]
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hD.1, Finset.subset_union_left⟩
    calc ((pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3)).card
        ≤ (P3.biUnion (fun T ↦ (pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ T))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ T ∈ P3, ((pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ T)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ P3, 3 ^ n.primeFactors.card := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
          have hbij :
              ((pi3Factorizations n).filter (fun D ↦ activeSupp D ⊆ T)).card =
                (Fintype.piFinset fun _ : Fin n.primeFactors.card ↦ T).card := by
            refine Finset.card_bij (fun D hD ↦ Classical.choose
              (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1))
              ?_ ?_ ?_
            · intro D hD
              set w := Classical.choose
                (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
              have hw : assignToTuple n w = D := Classical.choose_spec
                (assignToTuple_surjective hn.1 (hn.ne_zero hh) D (Finset.mem_filter.mp hD).1)
              rw [Fintype.mem_piFinset, ← activeSupp_assignToTuple_subset_iff n w T, hw]
              exact (Finset.mem_filter.mp hD).2
            · intro D₁ hD₁ D₂ hD₂ heq
              have hw₁ := Classical.choose_spec
                (assignToTuple_surjective hn.1 (hn.ne_zero hh) D₁ (Finset.mem_filter.mp hD₁).1)
              have hw₂ := Classical.choose_spec
                (assignToTuple_surjective hn.1 (hn.ne_zero hh) D₂ (Finset.mem_filter.mp hD₂).1)
              rw [← hw₁, ← hw₂, heq]
            · intro w hw
              rw [Fintype.mem_piFinset] at hw
              refine ⟨assignToTuple n w,
                Finset.mem_filter.mpr
                  ⟨assignToTuple_mem_pi3Factorizations hn.1 (hn.ne_zero hh) w,
                   (activeSupp_assignToTuple_subset_iff n w T).mpr hw⟩, ?_⟩
              apply assignToTuple_injective n
              exact Classical.choose_spec
                (assignToTuple_surjective hn.1 (hn.ne_zero hh) (assignToTuple n w)
                  (assignToTuple_mem_pi3Factorizations hn.1 (hn.ne_zero hh) w))
          rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, hT3]
      _ = 560 * 3 ^ n.primeFactors.card := by
          rw [Finset.sum_const, hP3_card, smul_eq_mul]
  have hcard_real :
      (((pi3Factorizations n).filter (fun D ↦ (activeSupp D).card ≤ 3)).card : ℝ) ≤
        560 * (3 : ℝ) ^ n.primeFactors.card := by
    exact_mod_cast hcard_le3
  calc ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
          |∑ D ∈ (pi3Factorizations n).filter
              (fun D ↦ isUnlinkedSet (activeSupp D) = true ∧ (activeSupp D).card ≤ 3),
            ((1 - ((unlinkedFourPlanes.filter fun U ↦ activeSupp D ⊆ U).card : ℝ)) * pi3Term D)|
      ≤ ((4 : ℝ)⁻¹) ^ n.primeFactors.card *
          (24 * (560 * (3 : ℝ) ^ n.primeFactors.card)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
        exact hterm_bound.trans (mul_le_mul_of_nonneg_left hcard_real (by norm_num))
    _ = 13440 * ((3 : ℝ) / 4) ^ n.primeFactors.card := by
        rw [show (3 : ℝ) / 4 = (4 : ℝ)⁻¹ * 3 by norm_num, mul_pow]
        ring

end TruthMines.Results.Pi3CongruentSelmerAsymptotics
