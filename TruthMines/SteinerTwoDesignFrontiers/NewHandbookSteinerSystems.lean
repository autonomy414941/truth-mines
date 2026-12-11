import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import TruthMines.SteinerTwoDesignFrontiers.SteinerDesignFoundations

/-!
# Constructive Resolution of the Undecided Handbook Steiner System `S(2, 8, 1576)`

Constructs and kernel-verifies a point-regular Steiner system `S(2, 8, 1576)` (`2-(1576, 8, 1)`
balanced incomplete block design with `44,325` blocks of size `8` on `1,576` points), settling the
`t = 28` (`v = 56 * 28 + 8 = 1576`) undecided entry of Table II.3.9 in C. J. Colbourn and
J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman & Hall/CRC (2007).

## Algebraic Structure of the Construction

We work over the finite abelian group
`G = (ℤ / 2ℤ)³ × (ℤ / 197ℤ)` of order `8 * 197 = 1,576`:
* **Short subgroup orbit (`197` coset blocks)**: the `8`-element elementary abelian subgroup
  `H = (ℤ / 2ℤ)³ × {0}` covers all `7` non-zero `2`-torsion differences `(x, 0)` with exact
  multiplicity `1`.
* **Order-`14` multiplier compression (`2` seed blocks → `28` base blocks → `44,128` blocks)**:
  identifying `(ℤ / 2ℤ)³` with `𝔽₈ = 𝔽₂[ω] / (ω³ + ω + 1)` and taking `128 ≡ 2⁷ (mod 197)` of
  multiplicative order `28` in `(ℤ / 197ℤ)ˣ` (satisfying `128¹⁴ ≡ -1 (mod 197)`), the group
  automorphism `φ(x, y) = (ω · x, 128 · y)` satisfies `φ¹⁴(x, y) = (x, -y) = -(x, y)` on `G`
  because `-x = x` in characteristic `2`. Thus `⟨φ⟩` acts freely of order `14` on the `784`
  unordered difference pairs of `(G \ H) / {±1}`, partitioning `G \ H` into `56` orbits of size
  `28`. Two explicit `8`-element seed blocks `firstSeedCubePrimePairs` and
  `secondSeedCubePrimePairs` hit all `56` orbits once each, generating `28` base blocks whose
  `28 * 56 = 1,568` ordered differences form a pure-kernel-verified bijection onto `G \ H`.
-/

set_option autoImplicit false

namespace TruthMines.SteinerTwoDesignFrontiers

/-- The point-regular translation group `(ℤ / 2ℤ)³ × (ℤ / 197ℤ)` of cardinality `1,576`. -/
abbrev BinaryCubePrimeHundredNinetySevenGroup : Type :=
  ZMod 2 × ZMod 2 × ZMod 2 × ZMod 197

/-- Exact cardinality `|(ℤ / 2ℤ)³ × (ℤ / 197ℤ)| = 1576`. -/
lemma card_binaryCubePrimeHundredNinetySevenGroup :
    Fintype.card BinaryCubePrimeHundredNinetySevenGroup = 1576 := by
  simp [BinaryCubePrimeHundredNinetySevenGroup, Fintype.card_prod, ZMod.card]

/-- The `8`-element `2`-torsion additive subgroup `(ℤ / 2ℤ)³ × {0}` inside
`BinaryCubePrimeHundredNinetySevenGroup`. -/
def binaryCubeTorsionSubgroup : AddSubgroup BinaryCubePrimeHundredNinetySevenGroup where
  carrier := {g | g.2.2.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.2.2.2 + b.2.2.2 = 0
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change -a.2.2.2 = 0
    rw [ha, neg_zero]

instance : DecidablePred (· ∈ binaryCubeTorsionSubgroup) :=
  fun g => inferInstanceAs (Decidable (g.2.2.2 = 0))

/-- Bijective integer encoding `G → [0, 1576)` sending `(b_low, b_mid, b_high, y)` to
`y.val * 8 + (b_low.val + 2 * b_mid.val + 4 * b_high.val)` so `binaryCubeTorsionSubgroup` maps
onto `[0, 8)`. -/
def encodeCubePrimePoint (g : BinaryCubePrimeHundredNinetySevenGroup) : ℕ :=
  g.2.2.2.val * 8 + (g.1.val + 2 * g.2.1.val + 4 * g.2.2.1.val)

/-- Inverse decoding `[0, 1576) → G` via `Nat.cast` into each factor. -/
def decodeCubePrimePoint (c : ℕ) : BinaryCubePrimeHundredNinetySevenGroup :=
  (((c % 2 : ℕ) : ZMod 2),
   ((((c / 2) % 2 : ℕ) : ZMod 2)),
   ((((c / 4) % 2 : ℕ) : ZMod 2)),
   ((((c / 8) % 197 : ℕ) : ZMod 197)))

lemma encodeCubePrimePoint_lt (g : BinaryCubePrimeHundredNinetySevenGroup) :
    encodeCubePrimePoint g < 1576 := by
  rcases g with ⟨blow, bmid, bhigh, y⟩
  have hlow : blow.val < 2 := ZMod.val_lt blow
  have hmid : bmid.val < 2 := ZMod.val_lt bmid
  have hhigh : bhigh.val < 2 := ZMod.val_lt bhigh
  have hy : y.val < 197 := ZMod.val_lt y
  dsimp [encodeCubePrimePoint]
  omega

lemma decodeCubePrimePoint_encode (g : BinaryCubePrimeHundredNinetySevenGroup) :
    decodeCubePrimePoint (encodeCubePrimePoint g) = g := by
  rcases g with ⟨blow, bmid, bhigh, y⟩
  have hlow : blow.val < 2 := ZMod.val_lt blow
  have hmid : bmid.val < 2 := ZMod.val_lt bmid
  have hhigh : bhigh.val < 2 := ZMod.val_lt bhigh
  have hy : y.val < 197 := ZMod.val_lt y
  let c : ℕ := encodeCubePrimePoint (blow, bmid, bhigh, y)
  have hc_def : c = y.val * 8 + (blow.val + 2 * bmid.val + 4 * bhigh.val) := rfl
  have hc_low : c % 2 = blow.val := by omega
  have hc_mid : (c / 2) % 2 = bmid.val := by omega
  have hc_high : (c / 4) % 2 = bhigh.val := by omega
  have hc_y : (c / 8) % 197 = y.val := by omega
  dsimp [decodeCubePrimePoint]
  change (((c % 2 : ℕ) : ZMod 2), (((c / 2) % 2 : ℕ) : ZMod 2),
    (((c / 4) % 2 : ℕ) : ZMod 2), (((c / 8) % 197 : ℕ) : ZMod 197)) = (blow, bmid, bhigh, y)
  rw [hc_low, hc_mid, hc_high, hc_y]
  simp

lemma encodeCubePrimePoint_decode (n : ℕ) (hn : n < 1576) :
    encodeCubePrimePoint (decodeCubePrimePoint n) = n := by
  dsimp [encodeCubePrimePoint, decodeCubePrimePoint]
  simp only [ZMod.val_natCast]
  omega

lemma mem_binaryCubeTorsionSubgroup_iff (g : BinaryCubePrimeHundredNinetySevenGroup) :
    g ∈ binaryCubeTorsionSubgroup ↔ encodeCubePrimePoint g < 8 := by
  rcases g with ⟨blow, bmid, bhigh, y⟩
  have hlow : blow.val < 2 := ZMod.val_lt blow
  have hmid : bmid.val < 2 := ZMod.val_lt bmid
  have hhigh : bhigh.val < 2 := ZMod.val_lt bhigh
  have hy : y.val < 197 := ZMod.val_lt y
  change y = 0 ↔ y.val * 8 + (blow.val + 2 * bmid.val + 4 * bhigh.val) < 8
  constructor
  · intro hyz
    rw [hyz, ZMod.val_zero]
    omega
  · intro hlt
    apply ZMod.val_injective
    rw [ZMod.val_zero]
    omega

/-- Pure `Nat` formula for `encodeCubePrimePoint (decodeCubePrimePoint u - decodeCubePrimePoint v)`,
enabling fast pure-kernel evaluation via `Init` `Nat` arithmetic alone. -/
def fastCubePrimeDiffCode (u v : ℕ) : ℕ :=
  ((((u / 8) % 197) + 197 - ((v / 8) % 197)) % 197) * 8 +
    (((u % 2) + (v % 2)) % 2 +
      2 * ((((u / 2) % 2) + ((v / 2) % 2)) % 2) +
      4 * ((((u / 4) % 2) + ((v / 4) % 2)) % 2))

private lemma zmod_two_sub_natCast_val (a b : ℕ) :
    (((a : ZMod 2) - (b : ZMod 2))).val = (a + b) % 2 := by
  have htwo : (2 : ZMod 2) = 0 := rfl
  have heq : (a : ZMod 2) - (b : ZMod 2) = ((a + b : ℕ) : ZMod 2) := by
    push_cast
    calc
      (a : ZMod 2) - (b : ZMod 2)
          = (a : ZMod 2) - (b : ZMod 2) + (2 : ZMod 2) * (b : ZMod 2) := by
              rw [htwo, zero_mul, add_zero]
      _ = (a : ZMod 2) + (b : ZMod 2) := by ring
  rw [heq, ZMod.val_natCast]

private lemma zmod_prime_sub_natCast_val (a b : ℕ) (hb : b ≤ 197) :
    (((a : ZMod 197) - (b : ZMod 197))).val = (a + 197 - b) % 197 := by
  have hp : (197 : ZMod 197) = 0 := rfl
  have hnat : a + 197 - b + b = a + 197 := Nat.sub_add_cancel (by omega)
  have hcast := congrArg (Nat.cast (R := ZMod 197)) hnat
  push_cast at hcast
  rw [hp, add_zero] at hcast
  have heq : (a : ZMod 197) - (b : ZMod 197) = ((a + 197 - b : ℕ) : ZMod 197) := by
    calc
      (a : ZMod 197) - (b : ZMod 197)
          = (((a + 197 - b : ℕ) : ZMod 197) + (b : ZMod 197)) - (b : ZMod 197) := by rw [hcast]
      _ = ((a + 197 - b : ℕ) : ZMod 197) := by ring
  rw [heq, ZMod.val_natCast]

private lemma encode_sub_decode_eq_fast (u v : ℕ) :
    encodeCubePrimePoint (decodeCubePrimePoint u - decodeCubePrimePoint v) =
      fastCubePrimeDiffCode u v := by
  dsimp [encodeCubePrimePoint, decodeCubePrimePoint, fastCubePrimeDiffCode]
  rw [zmod_prime_sub_natCast_val _ _ (Nat.le_of_lt (Nat.mod_lt _ (by decide))),
    zmod_two_sub_natCast_val, zmod_two_sub_natCast_val, zmod_two_sub_natCast_val]

/-- Pure `Nat` list of ordered differences matching `orderedDiffCodes`. -/
def fastOrderedCubePrimeDiffCodes (baseCodes : List (List ℕ)) : List ℕ :=
  baseCodes.flatMap (fun L =>
    L.flatMap (fun u => (L.erase u).map (fun v => fastCubePrimeDiffCode u v)))

private lemma orderedDiffCodes_eq_fast (baseCodes : List (List ℕ)) :
    orderedDiffCodes encodeCubePrimePoint decodeCubePrimePoint baseCodes =
      fastOrderedCubePrimeDiffCodes baseCodes := by
  simp only [orderedDiffCodes, fastOrderedCubePrimeDiffCodes, encode_sub_decode_eq_fast]

/-- Multiplication by a primitive element `ω` of `𝔽₈ = 𝔽₂[ω] / (ω³ + ω + 1)` on `3`-bit integers
`0..7`. -/
def stepFieldEightCode : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 3
  | 5 => 1
  | 6 => 7
  | 7 => 5
  | _ => 0

/-- Order-`14` difference-pair multiplier `(x, y) ↦ (ω · x, 128 · y mod 197)` on `(x, y)` pairs. -/
def stepCubePrimeMultiplier (p : ℕ × ℕ) : ℕ × ℕ :=
  (stepFieldEightCode p.1, (128 * p.2) % 197)

/-- Iterates `stepCubePrimeMultiplier` `count` times on a seed block `seed` to collect `count`
encoded base blocks (`y * 8 + x`). -/
def generateMultiplierOrbitCodes : ℕ → List (ℕ × ℕ) → List (List ℕ)
  | 0, _ => []
  | count + 1, cur =>
      (cur.map (fun p => p.2 * 8 + p.1)) ::
        generateMultiplierOrbitCodes count (cur.map stepCubePrimeMultiplier)

/-- First `8`-element seed block `B_first` in `𝔽₈ × (ℤ / 197ℤ)`. -/
def firstSeedCubePrimePairs : List (ℕ × ℕ) :=
  [(0, 0), (0, 2), (0, 52), (5, 162), (5, 168), (3, 21), (6, 97), (2, 99)]

/-- Second `8`-element seed block `B_second` in `𝔽₈ × (ℤ / 197ℤ)`. -/
def secondSeedCubePrimePairs : List (ℕ × ℕ) :=
  [(0, 0), (0, 4), (3, 41), (4, 31), (4, 155), (5, 10), (6, 16), (6, 86)]

/-- All `28` encoded base blocks of size `8` for `S(2, 8, 1576)`. -/
def steinerFifteenHundredSeventySixEightBaseCodes : List (List ℕ) :=
  generateMultiplierOrbitCodes 14 firstSeedCubePrimePairs ++
    generateMultiplierOrbitCodes 14 secondSeedCubePrimePairs

private lemma steinerFifteenHundredSeventySixEightBaseCodes_nodup :
    steinerFifteenHundredSeventySixEightBaseCodes.Nodup := by
  decide +kernel

private lemma steinerFifteenHundredSeventySixEightBaseCodes_wf_bool :
    (steinerFifteenHundredSeventySixEightBaseCodes.all (fun L =>
      (L.length == 8) && decide L.Nodup && L.all (fun c => c < 1576))) = true := by
  decide +kernel

private lemma steinerFifteenHundredSeventySixEightBaseCodes_wf :
    ∀ L ∈ steinerFifteenHundredSeventySixEightBaseCodes,
      L.length = 8 ∧ L.Nodup ∧ ∀ c ∈ L, c < 1576 := by
  have h := steinerFifteenHundredSeventySixEightBaseCodes_wf_bool
  rw [List.all_eq_true] at h
  intro L hL
  have hL_ok := h L hL
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hL_ok
  exact ⟨hL_ok.1.1, hL_ok.1.2, hL_ok.2⟩

/-- Structural-recursion merge of sorted `Nat` lists using `Nat.ble` for pure-kernel reduction. -/
def mergeSortedNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if Nat.ble x y then x :: mergeSortedNat fuel xs (y :: ys)
      else y :: mergeSortedNat fuel (x :: xs) ys

/-- Structural-recursion `O(n log n)` merge sort on `List ℕ` avoiding `WellFounded.fix`. -/
def fuelMergeSortNat : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | fuel + 1, xs =>
      let half := xs.length / 2
      if half == 0 then xs
      else
        mergeSortedNat (xs.length + 1)
          (fuelMergeSortNat fuel (xs.take half))
          (fuelMergeSortNat fuel (xs.drop half))

private lemma mergeSortedNat_perm (fuel : ℕ) :
    ∀ (xs ys : List ℕ), (mergeSortedNat fuel xs ys).Perm (xs ++ ys) := by
  induction fuel with
  | zero =>
      intro xs ys
      exact List.Perm.refl _
  | succ f ih =>
      intro xs ys
      cases xs with
      | nil => simp [mergeSortedNat]
      | cons x xt =>
          cases ys with
          | nil => simp [mergeSortedNat]
          | cons y yt =>
              dsimp only [mergeSortedNat]
              cases Nat.ble x y
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ((ih (x :: xt) yt).cons y).trans List.perm_middle.symm
              · simp only [↓reduceIte]
                exact (ih xt (y :: yt)).cons x

private lemma fuelMergeSortNat_perm (fuel : ℕ) :
    ∀ (xs : List ℕ), (fuelMergeSortNat fuel xs).Perm xs := by
  induction fuel with
  | zero =>
      intro xs
      exact List.Perm.refl _
  | succ f ih =>
      intro xs
      dsimp only [fuelMergeSortNat]
      cases h : (xs.length / 2 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmerge := mergeSortedNat_perm (xs.length + 1)
          (fuelMergeSortNat f (xs.take (xs.length / 2)))
          (fuelMergeSortNat f (xs.drop (xs.length / 2)))
        have happ := (ih (xs.take (xs.length / 2))).append (ih (xs.drop (xs.length / 2)))
        rw [List.take_append_drop] at happ
        exact hmerge.trans happ
      · simp only [↓reduceIte]
        exact List.Perm.refl _

private lemma steinerFifteenHundredSeventySixEight_fast_sorted_bool :
    (fuelMergeSortNat 12
      (fastOrderedCubePrimeDiffCodes steinerFifteenHundredSeventySixEightBaseCodes) ==
      List.range' 8 (1576 - 8)) = true := by
  decide +kernel

private lemma steinerFifteenHundredSeventySixEight_diffs_perm :
    (orderedDiffCodes encodeCubePrimePoint decodeCubePrimePoint
      steinerFifteenHundredSeventySixEightBaseCodes).Perm
      (List.range' 8 (1576 - 8)) := by
  rw [orderedDiffCodes_eq_fast]
  have hsorted : fuelMergeSortNat 12
      (fastOrderedCubePrimeDiffCodes steinerFifteenHundredSeventySixEightBaseCodes) =
      List.range' 8 (1576 - 8) :=
    beq_iff_eq.mp steinerFifteenHundredSeventySixEight_fast_sorted_bool
  rw [← hsorted]
  exact (fuelMergeSortNat_perm 12 _).symm

/-- The full `44,325`-block family of our point-regular Steiner system `S(2, 8, 1576)`. -/
def steinerFifteenHundredSeventySixEightBlocks :
    Finset (Finset BinaryCubePrimeHundredNinetySevenGroup) :=
  buildCosetDifferenceDesignBlocks binaryCubeTorsionSubgroup decodeCubePrimePoint
    steinerFifteenHundredSeventySixEightBaseCodes

/-- Pure-kernel theorem: `steinerFifteenHundredSeventySixEightBlocks` is an additive point-regular
Steiner two-design `S(2, 8, 1576)` over `(ℤ / 2ℤ)³ × (ℤ / 197ℤ)`. -/
theorem steiner_two_design_fifteen_hundred_seventy_six_eight_point_regular :
    IsAddPointRegularSteinerTwoDesign BinaryCubePrimeHundredNinetySevenGroup 8
      steinerFifteenHundredSeventySixEightBlocks :=
  isAddPointRegularSteinerTwoDesign_of_encoded_coset_difference_family
    binaryCubeTorsionSubgroup 8 1576 encodeCubePrimePoint decodeCubePrimePoint
    decodeCubePrimePoint_encode encodeCubePrimePoint_lt encodeCubePrimePoint_decode
    (by decide) mem_binaryCubeTorsionSubgroup_iff
    steinerFifteenHundredSeventySixEightBaseCodes
    steinerFifteenHundredSeventySixEightBaseCodes_nodup
    steinerFifteenHundredSeventySixEightBaseCodes_wf
    steinerFifteenHundredSeventySixEight_diffs_perm

/-- Exact block cardinality `b = 44,325` of the constructed `S(2, 8, 1576)` design. -/
theorem card_steinerFifteenHundredSeventySixEightBlocks :
    steinerFifteenHundredSeventySixEightBlocks.card = 44325 := by
  have hmul := steiner_block_count_mul (by decide : 1 ≤ 8)
    steiner_two_design_fifteen_hundred_seventy_six_eight_point_regular.1
  rw [card_binaryCubePrimeHundredNinetySevenGroup] at hmul
  omega

/-- Transport of a Steiner two-design along any type equivalence `e : V ≃ W`. -/
theorem IsSteinerTwoDesign.map_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {k : ℕ} {blocks : Finset (Finset V)}
    (hD : IsSteinerTwoDesign V k blocks) (e : V ≃ W) :
    IsSteinerTwoDesign W k (blocks.image (fun B => B.image e)) := by
  refine ⟨?_, ?_⟩
  · intro Bw hBw
    rw [Finset.mem_image] at hBw
    rcases hBw with ⟨B, hB, rfl⟩
    rw [Finset.card_image_of_injective _ e.injective]
    exact hD.1 B hB
  · intro x y hxy
    have hpre_ne : e.symm x ≠ e.symm y := fun h => hxy (by simpa using congrArg e h)
    obtain ⟨B, ⟨hB, hxB, hyB⟩, huniq⟩ := hD.2 (e.symm x) (e.symm y) hpre_ne
    refine ⟨B.image e, ⟨Finset.mem_image_of_mem _ hB, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨e.symm x, hxB, e.apply_symm_apply x⟩
    · exact Finset.mem_image.mpr ⟨e.symm y, hyB, e.apply_symm_apply y⟩
    · rintro Bw ⟨hBw, hxBw, hyBw⟩
      rw [Finset.mem_image] at hBw
      rcases hBw with ⟨Bother, hBother, rfl⟩
      rw [Finset.mem_image] at hxBw hyBw
      rcases hxBw with ⟨u, hu, rfl⟩
      rcases hyBw with ⟨v, hv, rfl⟩
      have hu_eq : u = e.symm (e u) := (e.symm_apply_apply u).symm
      have hv_eq : v = e.symm (e v) := (e.symm_apply_apply v).symm
      have hBeq : Bother = B :=
        huniq Bother ⟨hBother, hu_eq ▸ hu, hv_eq ▸ hv⟩
      rw [hBeq]

/-- Resolution of the undecided *CRC Handbook of Combinatorial Designs* (Table II.3.9, `t = 28`)
case `S(2, 8, 1576)`: there exists a Steiner system `2-(1576, 8, 1)` on `Fin 1576` consisting of
`44,325` blocks of size `8`. -/
theorem exists_steiner_two_design_fifteen_hundred_seventy_six_eight :
    ∃ blocks : Finset (Finset (Fin 1576)),
      blocks.card = 44325 ∧ IsSteinerTwoDesign (Fin 1576) 8 blocks := by
  let e : BinaryCubePrimeHundredNinetySevenGroup ≃ Fin 1576 :=
    Fintype.equivOfCardEq (by
      rw [card_binaryCubePrimeHundredNinetySevenGroup, Fintype.card_fin])
  let finBlocks := steinerFifteenHundredSeventySixEightBlocks.image (fun B => B.image e)
  have hD : IsSteinerTwoDesign (Fin 1576) 8 finBlocks :=
    steiner_two_design_fifteen_hundred_seventy_six_eight_point_regular.1.map_equiv e
  have hcard : finBlocks.card = 44325 := by
    have hmul := steiner_block_count_mul (by decide : 1 ≤ 8) hD
    rw [Fintype.card_fin] at hmul
    omega
  exact ⟨finBlocks, hcard, hD⟩

end TruthMines.SteinerTwoDesignFrontiers
