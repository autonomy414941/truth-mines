module

public import TruthMines.Results.AffineCapSetBounds.HillAndCalderbankIngredients

/-!
# General Codimension-2 Reflection Lift and Extended Ovoid Product Caps

Proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`):
1. The base-`3` bijection `encode4` / `decode4` between `TernarySpace 4` and `Fin 81`.
2. **General Codimension-`2` Reflection Lift (`reflectionLift_isCapSet`, `card_reflectionLift`)**:
   for any cap `S ⊆ AG(m + 2, 3)` invariant under negating its last two coordinates, replacing
   the `2` negated coordinates by `4` block-address coordinates produces a cap in `AG(m + 4, 3)`
   of cardinality `4 * (|S| + |S₀|)`, preserving first-factor hyperplane sections.
   Applied to `hillCap` (`m = 4`) and front-layered `K_{236}` (`m = 5`), this certifies:
   - `funsearchCap8` (`512` points in `AG(8, 3)`), and
   - `holdenCap9` (`1,104` points in `AG(9, 3)`, with `{w 0 = 1}` section of size `512`).
3. **Extended Ovoid Doubled Product (`edelCap10_isCapSet`, `card_edelCap10`,
   `card_edelCap10_tangentSection`)**:
   using the `F_9` elliptic-quadric ovoid partition `(±B₁, ±B₂, ±B₀)` of sizes `(10, 10, 16)`
   in `AG(4, 3)` paired with `(hillCap, hillCompCap, axisCap6)` in `AG(6, 3)`, certifies
   Edel's `2,432`-cap in `AG(10, 3)` together with its noncentral tangent-ovoid hyperplane
   section of size **`1,068`** (`w 7 + w 8 + w 9 = 1`).
4. **Holden's `5,744`-Cap `exists_holdenCap11` (with double-noncentral section `2,304`) and
   Edel's `12,928`-Cap `edelCap12` (with orthogonal sections `(5232, 5184, 2097)`)** via
   `coordSubst`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds

/-! ## Base-`3` Encoding of `TernarySpace 4` onto `Fin 81` -/

def digit4 (c : ℕ) (i : Fin 4) : ℕ :=
  (c / (3 ^ i.val)) % 3

def decode4 (c : Fin 81) : TernarySpace 4 :=
  fun i => ((digit4 c.val i : ℕ) : ZMod 3)

def pack4 (f : Fin 4 → ℕ) : ℕ :=
  f 0 + 3 * f 1 + 9 * f 2 + 27 * f 3

def encode4 (x : TernarySpace 4) : Fin 81 :=
  ⟨pack4 (fun i => (x i).val), by
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    dsimp [pack4]
    omega⟩

lemma encode4_decode4 : ∀ c : Fin 81, encode4 (decode4 c) = c := by
  decide

lemma decode4_injective : Function.Injective decode4 :=
  Function.LeftInverse.injective encode4_decode4

lemma digit4_pack4 (f : Fin 4 → ℕ) (hf : ∀ i : Fin 4, f i < 3) (i : Fin 4) :
    digit4 (pack4 f) i = f i := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  fin_cases i <;> dsimp [digit4, pack4] <;> omega

lemma decode4_encode4 (x : TernarySpace 4) : decode4 (encode4 x) = x := by
  funext i
  dsimp [decode4, encode4]
  rw [digit4_pack4 (fun j => (x j).val) (fun j => ZMod.val_lt (x j)) i]
  exact ZMod.natCast_zmod_val (x i)

def negSum4 (a b : Fin 81) : Fin 81 :=
  ⟨pack4 (fun i => (6 - digit4 a.val i - digit4 b.val i) % 3), by
    dsimp [pack4]
    omega⟩

lemma decode4_negSum4 (a b : Fin 81) :
    decode4 (negSum4 a b) = -(decode4 a + decode4 b) := by
  funext i
  dsimp [decode4, negSum4]
  rw [digit4_pack4 (fun j => (6 - digit4 a.val j - digit4 b.val j) % 3)
    (fun j => Nat.mod_lt _ (by decide)) i]
  exact neg_sum_digit_cast
    ⟨digit4 a.val i, Nat.mod_lt _ (by decide)⟩
    ⟨digit4 b.val i, Nat.mod_lt _ (by decide)⟩

def lift4 (pred : Fin 81 → Bool) : Finset (TernarySpace 4) :=
  (⟨↑((List.finRange 81).filter pred),
    List.Nodup.filter _ (List.nodup_finRange 81)⟩ : Finset (Fin 81)).map
    ⟨decode4, decode4_injective⟩

lemma mem_lift4 {pred : Fin 81 → Bool} {x : TernarySpace 4} :
    x ∈ lift4 pred ↔ pred (encode4 x) = true := by
  simp only [lift4, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hcList : c ∈ (List.finRange 81).filter pred := hc
    rw [encode4_decode4]
    exact (List.mem_filter.mp hcList).2
  · intro hx
    have hcFin : encode4 x ∈
        (⟨↑((List.finRange 81).filter pred),
          List.Nodup.filter _ (List.nodup_finRange 81)⟩ : Finset (Fin 81)) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hx⟩
    exact ⟨encode4 x, hcFin, decode4_encode4 x⟩

lemma card_lift4 (pred : Fin 81 → Bool) :
    (lift4 pred).card = ((List.finRange 81).filter pred).length := by
  rw [lift4, Finset.card_map]
  rfl

lemma disjoint_lift4 {p₁ p₂ : Fin 81 → Bool}
    (h : ((List.finRange 81).all (fun c => !(p₁ c && p₂ c))) = true) :
    Disjoint (lift4 p₁) (lift4 p₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_lift4] at hx₁ hx₂
  rw [List.all_eq_true] at h
  have hc := h (encode4 x) (List.mem_finRange _)
  simp [hx₁, hx₂] at hc

lemma union_lift4 (p₁ p₂ : Fin 81 → Bool) :
    lift4 p₁ ∪ lift4 p₂ = lift4 (fun c => p₁ c || p₂ c) := by
  ext x
  simp [mem_lift4, Bool.or_eq_true]

def checkCapPred4 (pred : Fin 81 → Bool) : Bool :=
  let cs := (List.finRange 81).filter pred
  cs.all (fun a => cs.all (fun b => (a == b) || !(pred (negSum4 a b))))

theorem lift4_isCapSet {pred : Fin 81 → Bool} (h : checkCapPred4 pred = true) :
    IsCapSet (lift4 pred) := by
  rw [isCapSet_iff_forall_ne]
  intro x hx y hy hne hneg
  rw [mem_lift4] at hx hy hneg
  unfold checkCapPred4 at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have h1 := h (encode4 x) (List.mem_filter.mpr ⟨List.mem_finRange _, hx⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 (encode4 y) (List.mem_filter.mpr ⟨List.mem_finRange _, hy⟩)
  have hne_code : encode4 x ≠ encode4 y := by
    intro hEq; apply hne
    rw [← decode4_encode4 x, ← decode4_encode4 y, hEq]
  have hneg_code : negSum4 (encode4 x) (encode4 y) = encode4 (-(x + y)) := by
    apply decode4_injective
    rw [decode4_negSum4, decode4_encode4, decode4_encode4, decode4_encode4]
  have hbeq : (encode4 x == encode4 y) = false := beq_false_of_ne hne_code
  rw [hneg_code, hbeq, hneg] at h2
  cases h2

def checkAvoidSum4 (pA pB pC : Fin 81 → Bool) : Bool :=
  let as := (List.finRange 81).filter pA
  let bs := (List.finRange 81).filter pB
  as.all (fun a => bs.all (fun b => !(pC (negSum4 a b))))

theorem lift4_avoid_zero_sum {pA pB pC : Fin 81 → Bool}
    (h : checkAvoidSum4 pA pB pC = true) :
    ∀ a ∈ lift4 pA, ∀ b ∈ lift4 pB, ∀ c ∈ lift4 pC, a + b + c ≠ 0 := by
  intro a ha b hb c hc hsum
  rw [mem_lift4] at ha hb hc
  unfold checkAvoidSum4 at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have h1 := h (encode4 a) (List.mem_filter.mpr ⟨List.mem_finRange _, ha⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 (encode4 b) (List.mem_filter.mpr ⟨List.mem_finRange _, hb⟩)
  have hc_eq : c = -(a + b) := by
    funext i
    exact zmod3_eq_neg_add_of_sum_eq_zero (a i) (b i) (c i) (congrFun hsum i)
  have hcode : negSum4 (encode4 a) (encode4 b) = encode4 c := by
    apply decode4_injective
    rw [decode4_negSum4, decode4_encode4, decode4_encode4,
      decode4_encode4, hc_eq]
  rw [hcode, hc] at h2
  cases h2

/-! ## Section A: General Codimension-`2` Reflection Lift `R_2` -/

/-- Support mask `∑_{i : nz} 2^i` on `Fin 81`. -/
def supportMask4 (c : Fin 81) : ℕ :=
  (if digit4 c.val 0 != 0 then 1 else 0) +
  (if digit4 c.val 1 != 0 then 2 else 0) +
  (if digit4 c.val 2 != 0 then 4 else 0) +
  (if digit4 c.val 3 != 0 then 8 else 0)

/-- The five block-address predicates `E, F_0, F_1, F_2, F_3` on `Fin 81` (`8` points each). -/
def predBlock4 (k : Fin 5) (c : Fin 81) : Bool :=
  let m := supportMask4 c
  match k.val with
  | 0 => m == 1 || m == 2 || m == 4 || m == 8
  | 1 => m == 14
  | 2 => m == 13
  | 3 => m == 11
  | 4 => m == 7
  | _ => false

def blockSet4 (k : Fin 5) : Finset (TernarySpace 4) :=
  lift4 (predBlock4 k)

lemma card_blockSet4 (k : Fin 5) : (blockSet4 k).card = 8 := by
  fin_cases k <;> (rw [blockSet4, card_lift4]; decide)

lemma blockSet4_isCapSet (k : Fin 5) : IsCapSet (blockSet4 k) := by
  fin_cases k <;> exact lift4_isCapSet (by decide)

lemma disjoint_blockSet4 {k₁ k₂ : Fin 5} (hne : k₁ ≠ k₂) :
    Disjoint (blockSet4 k₁) (blockSet4 k₂) := by
  fin_cases k₁ <;> fin_cases k₂ <;>
    first | exact (hne rfl).elim | exact disjoint_lift4 (by decide)

/-- Representative directions in `TernarySpace 2` for `(0,0)` (`k=0`) and the four projective
pairs `(1,0), (0,1), (1,1), (1,2)` (`k=1..4`). -/
def dirRep2 (k : Fin 5) : TernarySpace 2 :=
  match k.val with
  | 0 => fun _ => 0
  | 1 => fun i => if i.val = 0 then 1 else 0
  | 2 => fun i => if i.val = 0 then 0 else 1
  | 3 => fun _ => 1
  | _ => fun i => if i.val = 0 then 1 else 2

/-- Valid zero-sum index patterns `(k₁, k₂, k₃) ∈ (Fin 5)³` among the five block sets:
all equal, one `0` with two equal nonzero indices, or three pairwise distinct nonzero indices. -/
def validBlockTriple (k₁ k₂ k₃ : Fin 5) : Bool :=
  (k₁ == k₂ && k₂ == k₃) ||
  (k₁.val == 0 && k₂.val != 0 && k₂ == k₃) ||
  (k₂.val == 0 && k₁.val != 0 && k₁ == k₃) ||
  (k₃.val == 0 && k₁.val != 0 && k₁ == k₂) ||
  (k₁.val != 0 && k₂.val != 0 && k₃.val != 0 && k₁ != k₂ && k₂ != k₃ && k₁ != k₃)

lemma blockSet4_zero_sum_pattern {k₁ k₂ k₃ : Fin 5}
    {z₁ z₂ z₃ : TernarySpace 4}
    (hz₁ : z₁ ∈ blockSet4 k₁) (hz₂ : z₂ ∈ blockSet4 k₂) (hz₃ : z₃ ∈ blockSet4 k₃)
    (hsum : z₁ + z₂ + z₃ = 0) :
    validBlockTriple k₁ k₂ k₃ = true := by
  by_contra hNot
  have hFalse : validBlockTriple k₁ k₂ k₃ = false := Bool.eq_false_iff.mpr hNot
  have hAvoid : ∀ a ∈ blockSet4 k₁, ∀ b ∈ blockSet4 k₂, ∀ c ∈ blockSet4 k₃,
      a + b + c ≠ 0 := by
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;>
      first
      | (exfalso; revert hFalse; decide)
      | exact lift4_avoid_zero_sum (by decide)
  exact hAvoid z₁ hz₁ z₂ hz₂ z₃ hz₃ hsum

/-- Every valid non-diagonal block triple `(k₁, k₂, k₃)` admits three signed source addresses
`±dirRep2 k_r` in `TernarySpace 2` that are not all equal and sum to `0`! -/
lemma exists_signed_dirRep2_zero_sum {k₁ k₂ k₃ : Fin 5}
    (hValid : validBlockTriple k₁ k₂ k₃ = true)
    (hNotDiag : ¬(k₁ = k₂ ∧ k₂ = k₃)) :
    ∃ (q₁ q₂ q₃ : TernarySpace 2),
      (q₁ = dirRep2 k₁ ∨ q₁ = -dirRep2 k₁) ∧
      (q₂ = dirRep2 k₂ ∨ q₂ = -dirRep2 k₂) ∧
      (q₃ = dirRep2 k₃ ∨ q₃ = -dirRep2 k₃) ∧
      q₁ + q₂ + q₃ = 0 ∧ ¬(q₁ = q₂ ∧ q₂ = q₃) := by
  -- Check exhaustively over the `125` triples `(k₁, k₂, k₃) : Fin 5 × Fin 5 × Fin 5`!
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃
  all_goals
    first
    | (exfalso; exact hNotDiag ⟨rfl, rfl⟩)
    | (exfalso; revert hValid; decide)
    | (first
       | refine ⟨dirRep2 _, dirRep2 _, -dirRep2 _, Or.inl rfl, Or.inl rfl, Or.inr rfl,
           by decide, by decide⟩
       | refine ⟨dirRep2 _, -dirRep2 _, dirRep2 _, Or.inl rfl, Or.inr rfl, Or.inl rfl,
           by decide, by decide⟩
       | refine ⟨-dirRep2 _, dirRep2 _, dirRep2 _, Or.inr rfl, Or.inl rfl, Or.inl rfl,
           by decide, by decide⟩
       | refine ⟨dirRep2 _, dirRep2 _, dirRep2 _, Or.inl rfl, Or.inl rfl, Or.inl rfl,
           by decide, by decide⟩)

/-- Retained fiber `{v ∈ AG(m, 3) | concatVec v q ∈ S}` above `q ∈ AG(2, 3)`. -/
def retainedFiber2 {m : ℕ} (S : Finset (TernarySpace (m + 2))) (q : TernarySpace 2) :
    Finset (TernarySpace m) :=
  (S.filter (fun x => rightProj (m := m) (r := 2) x = q)).image
    (leftProj (m := m) (r := 2))

lemma mem_retainedFiber2 {m : ℕ} {S : Finset (TernarySpace (m + 2))}
    {q : TernarySpace 2} {v : TernarySpace m} :
    v ∈ retainedFiber2 S q ↔ concatVec v q ∈ S := by
  simp only [retainedFiber2, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxS, rfl⟩, rfl⟩
    have hEta : concatVec (leftProj (m := m) (r := 2) x) (rightProj (m := m) (r := 2) x) = x := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
        simp [concatVec, leftProj, rightProj]
    rwa [hEta]
  · intro hv
    exact ⟨concatVec v q, ⟨hv, rightProj_concatVec v q⟩, leftProj_concatVec v q⟩

lemma card_retainedFiber2 {m : ℕ} (S : Finset (TernarySpace (m + 2))) (q : TernarySpace 2) :
    (retainedFiber2 S q).card =
      (S.filter (fun x => rightProj (m := m) (r := 2) x = q)).card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hEq
  have hqx : rightProj (m := m) (r := 2) x = q := (Finset.mem_filter.mp hx).2
  have hqy : rightProj (m := m) (r := 2) y = q := (Finset.mem_filter.mp hy).2
  funext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · exact congrFun hEq i
  · exact (congrFun hqx j).trans (congrFun hqy j).symm

/-- Invariance of `S ⊆ AG(m + 2, 3)` under simultaneous negation of its last two coordinates. -/
def IsTwoNegInvariant {m : ℕ} (S : Finset (TernarySpace (m + 2))) : Prop :=
  ∀ v : TernarySpace m, ∀ q : TernarySpace 2,
    concatVec v q ∈ S → concatVec v (-q) ∈ S

/-- Holden's codimension-`2` reflection lift `R_2(S) ⊆ AG(m + 4, 3)`. -/
def reflectionLift {m : ℕ} (S : Finset (TernarySpace (m + 2))) :
    Finset (TernarySpace (m + 4)) :=
  (Finset.univ : Finset (Fin 5)).biUnion (fun k =>
    concatSet (retainedFiber2 S (dirRep2 k)) (blockSet4 k))

/-- **General Reflection Lift Cap-Preservation Theorem**:
If `S ⊆ AG(m + 2, 3)` is a cap set satisfying `IsTwoNegInvariant S`, then
`reflectionLift S ⊆ AG(m + 4, 3)` is a cap set. -/
theorem reflectionLift_isCapSet {m : ℕ} {S : Finset (TernarySpace (m + 2))}
    (hCap : IsCapSet S) (hSym : IsTwoNegInvariant S) :
    IsCapSet (reflectionLift S) := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  simp only [reflectionLift, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_concatSet, mem_retainedFiber2] at hw₁ hw₂ hw₃
  rcases hw₁ with ⟨k₁, v₁, hv₁, z₁, hz₁, rfl⟩
  rcases hw₂ with ⟨k₂, v₂, hv₂, z₂, hz₂, rfl⟩
  rcases hw₃ with ⟨k₃, v₃, hv₃, z₃, hz₃, rfl⟩
  have hv_sum : v₁ + v₂ + v₃ = 0 := by simpa using leftProj_zero_sum hsum
  have hz_sum : z₁ + z₂ + z₃ = 0 := by simpa using rightProj_zero_sum hsum
  have hPat := blockSet4_zero_sum_pattern hz₁ hz₂ hz₃ hz_sum
  by_cases hDiag : k₁ = k₂ ∧ k₂ = k₃
  · rcases hDiag with ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := blockSet4_isCapSet k₁ z₁ hz₁ z₂ hz₂ z₃ hz₃ hz_sum
    have hx_sum :
        concatVec v₁ (dirRep2 k₁) + concatVec v₂ (dirRep2 k₁) +
          concatVec v₃ (dirRep2 k₁) = 0 := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simpa [concatVec] using congrFun hv_sum i
      · simpa [concatVec] using zmod3_add_self_three (dirRep2 k₁ j)
    obtain ⟨h12, h23⟩ := hCap _ hv₁ _ hv₂ _ hv₃ hx_sum
    have hv12 : v₁ = v₂ := by simpa using congrArg leftProj h12
    have hv23 : v₂ = v₃ := by simpa using congrArg leftProj h23
    subst hv12; subst hv23
    exact ⟨rfl, rfl⟩
  · exfalso
    rcases exists_signed_dirRep2_zero_sum hPat hDiag with
      ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hq_sum, hq_ne⟩
    have mem_signed : ∀ {v q d}, concatVec v d ∈ S → (q = d ∨ q = -d) → concatVec v q ∈ S := by
      rintro v q d hvd (rfl | rfl)
      · exact hvd
      · exact hSym v d hvd
    have hx₁ : concatVec v₁ q₁ ∈ S := mem_signed hv₁ hq₁
    have hx₂ : concatVec v₂ q₂ ∈ S := mem_signed hv₂ hq₂
    have hx₃ : concatVec v₃ q₃ ∈ S := mem_signed hv₃ hq₃
    have hx_sum : concatVec v₁ q₁ + concatVec v₂ q₂ + concatVec v₃ q₃ = 0 := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simpa [concatVec] using congrFun hv_sum i
      · simpa [concatVec] using congrFun hq_sum j
    obtain ⟨h12, h23⟩ := hCap _ hx₁ _ hx₂ _ hx₃ hx_sum
    exact hq_ne ⟨by simpa using congrArg rightProj h12, by simpa using congrArg rightProj h23⟩

/-- Partition of `TernarySpace 2` into `(0, 0)` and the `4` opposite pairs `±dirRep2 k`. -/
lemma sum_fibers_two_negInvariant {m : ℕ} {S : Finset (TernarySpace (m + 2))}
    (hSym : IsTwoNegInvariant S) :
    (retainedFiber2 S (dirRep2 0)).card +
      2 * ((retainedFiber2 S (dirRep2 1)).card +
           (retainedFiber2 S (dirRep2 2)).card +
           (retainedFiber2 S (dirRep2 3)).card +
           (retainedFiber2 S (dirRep2 4)).card) = S.card := by
  have hPairEq : ∀ q : TernarySpace 2,
      (S.filter (fun x => rightProj (m := m) (r := 2) x = -q)).card =
        (S.filter (fun x => rightProj (m := m) (r := 2) x = q)).card := by
    intro q
    let flip : TernarySpace (m + 2) → TernarySpace (m + 2) :=
      fun x => concatVec (leftProj (m := m) (r := 2) x) (-rightProj (m := m) (r := 2) x)
    have hInv : ∀ x, flip (flip x) = x := by
      intro x; funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
        simp [flip, concatVec, leftProj, rightProj]
    have hImg :
        (S.filter (fun x => rightProj (m := m) (r := 2) x = q)).image flip =
          S.filter (fun x => rightProj (m := m) (r := 2) x = -q) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS, hxq⟩, rfl⟩
        have hEta : concatVec (leftProj (m := m) (r := 2) x) (rightProj (m := m) (r := 2) x) = x := by
          funext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;>
            simp [concatVec, leftProj, rightProj]
        refine ⟨?_, by simp [flip, hxq]⟩
        have hxS' : concatVec (leftProj (m := m) (r := 2) x) (rightProj (m := m) (r := 2) x) ∈ S := by
          rwa [hEta]
        exact hSym _ _ hxS'
      · rintro ⟨hyS, hyq⟩
        refine ⟨flip y, ⟨?_, ?_⟩, hInv y⟩
        · have hEta : concatVec (leftProj (m := m) (r := 2) y) (rightProj (m := m) (r := 2) y) = y := by
            funext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;>
              simp [concatVec, leftProj, rightProj]
          have hyS' : concatVec (leftProj (m := m) (r := 2) y) (rightProj (m := m) (r := 2) y) ∈ S := by
            rwa [hEta]
          exact hSym _ _ hyS'
        · simp [flip, hyq]
    rw [← hImg]
    exact Finset.card_image_of_injective _ (Function.LeftInverse.injective hInv)
  have hFib := Finset.card_eq_sum_card_fiberwise
    (s := S) (t := (Finset.univ : Finset (TernarySpace 2)))
    (f := rightProj (m := m) (r := 2)) (fun x _ => Finset.mem_univ _)
  have hAll9 : (Finset.univ : Finset (TernarySpace 2)) =
      {dirRep2 0, dirRep2 1, -dirRep2 1, dirRep2 2, -dirRep2 2,
       dirRep2 3, -dirRep2 3, dirRep2 4, -dirRep2 4} := by decide
  rw [hFib, hAll9]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [card_retainedFiber2, hPairEq]
  omega

/-- **Exact Cardinality of `reflectionLift S`**: `4 * (|S| + |S₀|)`. -/
theorem card_reflectionLift {m : ℕ} {S : Finset (TernarySpace (m + 2))}
    (hSym : IsTwoNegInvariant S) :
    (reflectionLift S).card =
      4 * (S.card + (retainedFiber2 S (dirRep2 0)).card) := by
  rw [reflectionLift, Finset.card_biUnion]
  · have hUniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [hUniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [card_concatSet, card_blockSet4]
    have hSum := sum_fibers_two_negInvariant hSym
    omega
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases mem_concatSet.mp hw₁ with ⟨_, _, z₁, hz₁, rfl⟩
    rcases mem_concatSet.mp hw₂ with ⟨_, _, z₂, hz₂, hEq⟩
    have hzEq : z₂ = z₁ := by simpa using congrArg rightProj hEq
    rw [hzEq] at hz₂
    exact Finset.disjoint_left.mp (disjoint_blockSet4 hne) hz₁ hz₂

lemma filter_firstFactor_reflectionLift {m : ℕ} (S : Finset (TernarySpace (m + 2)))
    (p : TernarySpace m → Prop) [DecidablePred p] :
    (reflectionLift S).filter (fun w => p (leftProj (m := m) (r := 4) w)) =
      reflectionLift (S.filter (fun x => p (leftProj (m := m) (r := 2) x))) := by
  ext w
  simp only [reflectionLift, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_concatSet, mem_retainedFiber2]
  constructor
  · rintro ⟨⟨k, v, hv, z, hz, rfl⟩, hpw⟩
    simp only [leftProj_concatVec] at hpw
    exact ⟨k, v, ⟨hv, by simpa using hpw⟩, z, hz, rfl⟩
  · rintro ⟨k, v, ⟨hv, hpw⟩, z, hz, rfl⟩
    simp only [leftProj_concatVec] at hpw
    exact ⟨⟨k, v, hv, z, hz, rfl⟩, by simpa using hpw⟩

/-- General zero-sum avoidance transfer across `reflectionLift`. -/
theorem reflectionLift_avoid_zero_sum {m : ℕ}
    {S₁ S₂ S₃ : Finset (TernarySpace (m + 2))}
    (hSym₁ : IsTwoNegInvariant S₁)
    (hSym₂ : IsTwoNegInvariant S₂)
    (hSym₃ : IsTwoNegInvariant S₃)
    (hAvoid : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ c ∈ S₃, a + b + c ≠ 0) :
    ∀ a ∈ reflectionLift S₁, ∀ b ∈ reflectionLift S₂, ∀ c ∈ reflectionLift S₃,
      a + b + c ≠ 0 := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  simp only [reflectionLift, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_concatSet, mem_retainedFiber2] at hw₁ hw₂ hw₃
  rcases hw₁ with ⟨k₁, v₁, hv₁, z₁, hz₁, rfl⟩
  rcases hw₂ with ⟨k₂, v₂, hv₂, z₂, hz₂, rfl⟩
  rcases hw₃ with ⟨k₃, v₃, hv₃, z₃, hz₃, rfl⟩
  have hv_sum : v₁ + v₂ + v₃ = 0 := by simpa using leftProj_zero_sum hsum
  have hz_sum : z₁ + z₂ + z₃ = 0 := by simpa using rightProj_zero_sum hsum
  have hPat := blockSet4_zero_sum_pattern hz₁ hz₂ hz₃ hz_sum
  by_cases hDiag : k₁ = k₂ ∧ k₂ = k₃
  · rcases hDiag with ⟨rfl, rfl⟩
    have hx_sum :
        concatVec v₁ (dirRep2 k₁) + concatVec v₂ (dirRep2 k₁) +
          concatVec v₃ (dirRep2 k₁) = 0 := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simpa [concatVec] using congrFun hv_sum i
      · simpa [concatVec] using zmod3_add_self_three (dirRep2 k₁ j)
    exact hAvoid _ hv₁ _ hv₂ _ hv₃ hx_sum
  · rcases exists_signed_dirRep2_zero_sum hPat hDiag with
      ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hq_sum, _⟩
    have hx₁ : concatVec v₁ q₁ ∈ S₁ := by
      rcases hq₁ with rfl | rfl
      · exact hv₁
      · exact hSym₁ v₁ _ hv₁
    have hx₂ : concatVec v₂ q₂ ∈ S₂ := by
      rcases hq₂ with rfl | rfl
      · exact hv₂
      · exact hSym₂ v₂ _ hv₂
    have hx₃ : concatVec v₃ q₃ ∈ S₃ := by
      rcases hq₃ with rfl | rfl
      · exact hv₃
      · exact hSym₃ v₃ _ hv₃
    have hx_sum : concatVec v₁ q₁ + concatVec v₂ q₂ + concatVec v₃ q₃ = 0 := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simpa [concatVec] using congrFun hv_sum i
      · simpa [concatVec] using congrFun hq_sum j
    exact hAvoid _ hx₁ _ hx₂ _ hx₃ hx_sum

/-! ## Concrete `8`D FunSearch `512`-Cap and `9`D Holden `1,104`-Cap -/

/-- Negate the last two base-`3` digits of `c : Fin 729`. -/
def flipLast2In6 (c : Fin 729) : Fin 729 :=
  ⟨pack6 (fun i =>
    if i.val < 4 then digit6 c.val i else (3 - digit6 c.val i) % 3), by
    have hd0 : digit6 c.val 0 < 3 := Nat.mod_lt _ (by decide)
    have hd1 : digit6 c.val 1 < 3 := Nat.mod_lt _ (by decide)
    have hd2 : digit6 c.val 2 < 3 := Nat.mod_lt _ (by decide)
    have hd3 : digit6 c.val 3 < 3 := Nat.mod_lt _ (by decide)
    dsimp [pack6]
    omega⟩

lemma encode6_concatVec_neg_two (v : TernarySpace 4) (q : TernarySpace 2) :
    encode6 (concatVec v (-q)) = flipLast2In6 (encode6 (concatVec v q)) := by
  apply decode6_injective
  rw [decode6_encode6]
  funext i
  dsimp [decode6, flipLast2In6, encode6]
  rw [digit6_pack6 _ (fun j => by
    by_cases hj : j.val < 4
    · simp [hj]; exact Nat.mod_lt _ (by decide)
    · simp [hj]; exact Nat.mod_lt _ (by decide)) i]
  have hneg_cast : ∀ a : ZMod 3, ((((3 - a.val) % 3 : ℕ) : ZMod 3)) = -a := by decide
  have hdig := fun k : Fin 6 => digit6_pack6
    (fun j => (concatVec v q j).val) (fun j => ZMod.val_lt _) k
  fin_cases i <;> dsimp
  · rw [hdig 0, ZMod.natCast_zmod_val]; rfl
  · rw [hdig 1, ZMod.natCast_zmod_val]; rfl
  · rw [hdig 2, ZMod.natCast_zmod_val]; rfl
  · rw [hdig 3, ZMod.natCast_zmod_val]; rfl
  · rw [hdig 4]
    exact (hneg_cast (q 0)).symm
  · rw [hdig 5]
    exact (hneg_cast (q 1)).symm

lemma lift6_twoNegInvariant {pred : Fin 729 → Bool}
    (h : ((collect6 pred).all (fun c => pred (flipLast2In6 c))) = true) :
    IsTwoNegInvariant (m := 4) (lift6 pred) := by
  intro v q hv
  rw [mem_lift6] at hv ⊢
  rw [encode6_concatVec_neg_two]
  rw [List.all_eq_true] at h
  exact h _ (mem_collect6.mpr hv)

lemma hillCap_twoNegInvariant : IsTwoNegInvariant (m := 4) hillCap := by
  have hU : hillCap = lift6 (fun c => predHillSparse c || predEvenCube c) := union_lift6 _ _
  rw [hU]
  exact lift6_twoNegInvariant (by decide)

lemma hillCompCap_twoNegInvariant : IsTwoNegInvariant (m := 4) hillCompCap := by
  have hU : hillCompCap = lift6 (fun c => predHillCompSparse c || predEvenCube c) :=
    union_lift6 _ _
  rw [hU]
  exact lift6_twoNegInvariant (by decide)

lemma axisCap6_twoNegInvariant : IsTwoNegInvariant (m := 4) axisCap6 :=
  lift6_twoNegInvariant (by decide)

def filtLastTwoZeroCode (c : Fin 729) : Bool :=
  digit6 c.val 4 == 0 && digit6 c.val 5 == 0

lemma rightProj_eq_dirRep2_zero_iff (x : TernarySpace 6) :
    rightProj (m := 4) (r := 2) x = dirRep2 0 ↔ filtLastTwoZeroCode (encode6 x) = true := by
  have hpair : ∀ a b : ZMod 3,
      (a = 0 ∧ b = 0) ↔ (a.val == 0 && b.val == 0) = true := by decide
  constructor
  · intro h
    have h4 : x 4 = 0 := congrFun h 0
    have h5 : x 5 = 0 := congrFun h 1
    dsimp [filtLastTwoZeroCode, encode6]
    rw [digit6_pack6 _ (fun j => ZMod.val_lt (x j)) 4,
        digit6_pack6 _ (fun j => ZMod.val_lt (x j)) 5]
    exact (hpair (x 4) (x 5)).mp ⟨h4, h5⟩
  · intro h
    dsimp [filtLastTwoZeroCode, encode6] at h
    rw [digit6_pack6 _ (fun j => ZMod.val_lt (x j)) 4,
        digit6_pack6 _ (fun j => ZMod.val_lt (x j)) 5] at h
    rcases (hpair (x 4) (x 5)).mpr h with ⟨h4, h5⟩
    funext j
    fin_cases j
    · exact h4
    · exact h5

lemma card_hillCap_centralTwo :
    (retainedFiber2 (m := 4) hillCap (dirRep2 0)).card = 16 := by
  rw [card_retainedFiber2]
  have hU : hillCap = lift6 (fun c => predHillSparse c || predEvenCube c) := union_lift6 _ _
  rw [hU]
  simp only [rightProj_eq_dirRep2_zero_iff]
  rw [card_filter_lift6]
  decide

lemma card_hillCompCap_centralTwo :
    (retainedFiber2 (m := 4) hillCompCap (dirRep2 0)).card = 16 := by
  rw [card_retainedFiber2]
  have hU : hillCompCap = lift6 (fun c => predHillCompSparse c || predEvenCube c) :=
    union_lift6 _ _
  rw [hU]
  simp only [rightProj_eq_dirRep2_zero_iff]
  rw [card_filter_lift6]
  decide

lemma card_axisCap6_centralTwo :
    (retainedFiber2 (m := 4) axisCap6 (dirRep2 0)).card = 8 := by
  rw [card_retainedFiber2, axisCap6]
  simp only [rightProj_eq_dirRep2_zero_iff]
  rw [card_filter_lift6]
  decide

/-- The `512`-point FunSearch cap `B_+ = R_2(H) ⊆ AG(8, 3)`. -/
def funsearchCap8 : Finset (TernarySpace 8) :=
  reflectionLift (m := 4) hillCap

theorem funsearchCap8_isCapSet : IsCapSet funsearchCap8 :=
  reflectionLift_isCapSet hillCap_isCapSet hillCap_twoNegInvariant

theorem card_funsearchCap8 : funsearchCap8.card = 512 := by
  rw [funsearchCap8, card_reflectionLift hillCap_twoNegInvariant,
    card_hillCap, card_hillCap_centralTwo]

/-- Middle `80`-point reflection-lifted axis layer `M = R_2(E_6) ⊆ AG(8, 3)`. -/
def holdenMiddle8 : Finset (TernarySpace 8) :=
  reflectionLift (m := 4) axisCap6

/-- Partner `512`-point reflection-lifted cap `B_- = R_2(H') ⊆ AG(8, 3)`. -/
def funsearchPartner8 : Finset (TernarySpace 8) :=
  reflectionLift (m := 4) hillCompCap

theorem holdenMiddle8_isCapSet : IsCapSet holdenMiddle8 :=
  reflectionLift_isCapSet axisCap6_isCapSet axisCap6_twoNegInvariant

theorem funsearchPartner8_isCapSet : IsCapSet funsearchPartner8 :=
  reflectionLift_isCapSet hillCompCap_isCapSet hillCompCap_twoNegInvariant

theorem card_holdenMiddle8 : holdenMiddle8.card = 80 := by
  rw [holdenMiddle8, card_reflectionLift axisCap6_twoNegInvariant,
    card_axisCap6, card_axisCap6_centralTwo]

theorem card_funsearchPartner8 : funsearchPartner8.card = 512 := by
  rw [funsearchPartner8, card_reflectionLift hillCompCap_twoNegInvariant,
    card_hillCompCap, card_hillCompCap_centralTwo]

/-- Cross-layer zero-sum avoidance for `(funsearchCap8, funsearchPartner8, holdenMiddle8)`
in `AG(8, 3)`: follows algebraically from `hill_comp_axis_avoid_zero_sum` and the block-address
zero-sum pattern lemma! -/
theorem holden8_layers_avoid_zero_sum :
    ∀ a ∈ funsearchCap8, ∀ b ∈ funsearchPartner8, ∀ c ∈ holdenMiddle8,
      a + b + c ≠ 0 :=
  reflectionLift_avoid_zero_sum hillCap_twoNegInvariant hillCompCap_twoNegInvariant
    axisCap6_twoNegInvariant hill_comp_axis_avoid_zero_sum

/-- Holden's `1,104`-cap `K_{1104} ⊆ AG(9, 3)` with layers `(512, 80, 512)`. -/
def holdenCap9 : Finset (TernarySpace 9) :=
  threeLayerSet funsearchCap8 holdenMiddle8 funsearchPartner8

theorem holdenCap9_isCapSet : IsCapSet holdenCap9 :=
  threeLayerCap_isCapSet funsearchCap8_isCapSet holdenMiddle8_isCapSet
    funsearchPartner8_isCapSet holden8_layers_avoid_zero_sum

theorem card_holdenCap9 : holdenCap9.card = 1104 := by
  rw [holdenCap9, card_threeLayerSet, card_funsearchCap8,
    card_holdenMiddle8, card_funsearchPartner8]

theorem card_holdenCap9_topOne :
    (holdenCap9.filter (fun w => w 8 = 1)).card = 512 := by
  have h := card_filter_topLayer_one funsearchCap8 holdenMiddle8 funsearchPartner8
  rw [card_funsearchCap8] at h
  exact h

/-! ## Section B: Edel's `2,432`-Cap in `AG(10, 3)` and Its Tangent-Ovoid `1,068`-Section -/

/-- `±B₁` (`10` points in `AG(4, 3)`): `±(0,0,0,1)` and `±(q₀, q₁, 1, 1)` for the `4` squares
`Q = {(1,0), (1,1), (2,0), (2,2)}` of `F_9*`. -/
def predOvoidOne (c : Fin 81) : Bool :=
  let d0 := digit4 c.val 0
  let d1 := digit4 c.val 1
  let d2 := digit4 c.val 2
  let d3 := digit4 c.val 3
  -- +B₁: (0,0,0,1), (1,0,1,1), (1,1,1,1), (2,0,1,1), (2,2,1,1)
  -- -B₁: (0,0,0,2), (2,0,2,2), (2,2,2,2), (1,0,2,2), (1,1,2,2)
  (d0 == 0 && d1 == 0 && d2 == 0 && (d3 == 1 || d3 == 2)) ||
  (d2 == 1 && d3 == 1 &&
    ((d0 == 1 && d1 == 0) || (d0 == 1 && d1 == 1) ||
     (d0 == 2 && d1 == 0) || (d0 == 2 && d1 == 2))) ||
  (d2 == 2 && d3 == 2 &&
    ((d0 == 2 && d1 == 0) || (d0 == 2 && d1 == 2) ||
     (d0 == 1 && d1 == 0) || (d0 == 1 && d1 == 1)))

/-- `±B₂` (`10` points in `AG(4, 3)`): `±(0,0,1,0)` and `±(n₀, n₁, 2, 1)` for the `4` nonsquares
`N = {(0,1), (0,2), (1,2), (2,1)}` of `F_9*`. -/
def predOvoidTwo (c : Fin 81) : Bool :=
  let d0 := digit4 c.val 0
  let d1 := digit4 c.val 1
  let d2 := digit4 c.val 2
  let d3 := digit4 c.val 3
  (d0 == 0 && d1 == 0 && d3 == 0 && (d2 == 1 || d2 == 2)) ||
  (d2 == 2 && d3 == 1 &&
    ((d0 == 0 && d1 == 1) || (d0 == 0 && d1 == 2) ||
     (d0 == 1 && d1 == 2) || (d0 == 2 && d1 == 1))) ||
  (d2 == 1 && d3 == 2 &&
    ((d0 == 0 && d1 == 2) || (d0 == 0 && d1 == 1) ||
     (d0 == 2 && d1 == 1) || (d0 == 1 && d1 == 2)))

/-- `±B₀` (`16` extension points in `AG(4, 3)`): `±(q₀, q₁, 0, 1)` and `±(n₀, n₁, 1, 0)`. -/
def predOvoidExt (c : Fin 81) : Bool :=
  let d0 := digit4 c.val 0
  let d1 := digit4 c.val 1
  let d2 := digit4 c.val 2
  let d3 := digit4 c.val 3
  (d2 == 0 && (d3 == 1 || d3 == 2) &&
    ((d0 == 1 && d1 == 0) || (d0 == 1 && d1 == 1) ||
     (d0 == 2 && d1 == 0) || (d0 == 2 && d1 == 2))) ||
  (d3 == 0 && (d2 == 1 || d2 == 2) &&
    ((d0 == 0 && d1 == 1) || (d0 == 0 && d1 == 2) ||
     (d0 == 1 && d1 == 2) || (d0 == 2 && d1 == 1)))

def ovoidSetOne : Finset (TernarySpace 4) := lift4 predOvoidOne
def ovoidSetTwo : Finset (TernarySpace 4) := lift4 predOvoidTwo
def ovoidSetExt : Finset (TernarySpace 4) := lift4 predOvoidExt

lemma card_ovoidSetOne : ovoidSetOne.card = 10 := by rw [ovoidSetOne, card_lift4]; decide
lemma card_ovoidSetTwo : ovoidSetTwo.card = 10 := by rw [ovoidSetTwo, card_lift4]; decide
lemma card_ovoidSetExt : ovoidSetExt.card = 16 := by rw [ovoidSetExt, card_lift4]; decide

lemma ovoidOneTwo_isCapSet : IsCapSet (ovoidSetOne ∪ ovoidSetTwo) := by
  change IsCapSet (lift4 predOvoidOne ∪ lift4 predOvoidTwo)
  rw [union_lift4]
  exact lift4_isCapSet (by decide)

lemma ovoidExt_isCapSet : IsCapSet ovoidSetExt :=
  lift4_isCapSet (by decide)

lemma disjoint_ovoid_one_two : Disjoint ovoidSetOne ovoidSetTwo := disjoint_lift4 (by decide)
lemma disjoint_ovoid_one_ext : Disjoint ovoidSetOne ovoidSetExt := disjoint_lift4 (by decide)
lemma disjoint_ovoid_two_ext : Disjoint ovoidSetTwo ovoidSetExt := disjoint_lift4 (by decide)

lemma ovoid_avoid_one_one_ext :
    ∀ a ∈ ovoidSetOne, ∀ b ∈ ovoidSetOne, ∀ c ∈ ovoidSetExt, a + b + c ≠ 0 :=
  lift4_avoid_zero_sum (by decide)

lemma ovoid_avoid_two_two_ext :
    ∀ a ∈ ovoidSetTwo, ∀ b ∈ ovoidSetTwo, ∀ c ∈ ovoidSetExt, a + b + c ≠ 0 :=
  lift4_avoid_zero_sum (by decide)

lemma ovoid_avoid_one_two_one_or_two :
    ∀ a ∈ ovoidSetOne, ∀ b ∈ ovoidSetTwo, ∀ c ∈ ovoidSetOne ∪ ovoidSetTwo, a + b + c ≠ 0 := by
  intro a ha b hb c hc hsum
  obtain ⟨hEq, _⟩ := ovoidOneTwo_isCapSet a (Finset.mem_union_left _ ha)
    b (Finset.mem_union_right _ hb) c hc hsum
  rw [hEq] at ha
  exact Finset.disjoint_left.mp disjoint_ovoid_one_two ha hb

/-! ## General Three-Piece Product Union `threeProductSet` -/

/-- Three-piece product union `(U₁ × V₁) ∪ (U₂ × V₂) ∪ (U₃ × V₃) ⊆ AG(m + r, 3)`. -/
def threeProductSet {m r : ℕ}
    (U₁ U₂ U₃ : Finset (TernarySpace m))
    (V₁ V₂ V₃ : Finset (TernarySpace r)) :
    Finset (TernarySpace (m + r)) :=
  concatSet U₁ V₁ ∪ concatSet U₂ V₂ ∪ concatSet U₃ V₃

lemma card_threeProductSet {m r : ℕ}
    (U₁ U₂ U₃ : Finset (TernarySpace m))
    {V₁ V₂ V₃ : Finset (TernarySpace r)}
    (hd12 : Disjoint V₁ V₂) (hd13 : Disjoint V₁ V₃) (hd23 : Disjoint V₂ V₃) :
    (threeProductSet U₁ U₂ U₃ V₁ V₂ V₃).card =
      U₁.card * V₁.card + U₂.card * V₂.card + U₃.card * V₃.card := by
  unfold threeProductSet
  have h12 : Disjoint (concatSet U₁ V₁) (concatSet U₂ V₂) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_concatSet.mp hw₁ with ⟨_, _, v₁, hv₁, rfl⟩
    rcases mem_concatSet.mp hw₂ with ⟨_, _, v₂, hv₂, hEq⟩
    have hv : v₂ = v₁ := by simpa using congrArg rightProj hEq
    rw [hv] at hv₂
    exact Finset.disjoint_left.mp hd12 hv₁ hv₂
  have h13 : Disjoint (concatSet U₁ V₁) (concatSet U₃ V₃) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_concatSet.mp hw₁ with ⟨_, _, v₁, hv₁, rfl⟩
    rcases mem_concatSet.mp hw₂ with ⟨_, _, v₂, hv₂, hEq⟩
    have hv : v₂ = v₁ := by simpa using congrArg rightProj hEq
    rw [hv] at hv₂
    exact Finset.disjoint_left.mp hd13 hv₁ hv₂
  have h23 : Disjoint (concatSet U₂ V₂) (concatSet U₃ V₃) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_concatSet.mp hw₁ with ⟨_, _, v₁, hv₁, rfl⟩
    rcases mem_concatSet.mp hw₂ with ⟨_, _, v₂, hv₂, hEq⟩
    have hv : v₂ = v₁ := by simpa using congrArg rightProj hEq
    rw [hv] at hv₂
    exact Finset.disjoint_left.mp hd23 hv₁ hv₂
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12,
      card_concatSet, card_concatSet, card_concatSet]

lemma filter_leftProj_threeProductSet {m r : ℕ}
    (U₁ U₂ U₃ : Finset (TernarySpace m))
    (V₁ V₂ V₃ : Finset (TernarySpace r))
    (p : TernarySpace m → Prop) [DecidablePred p] :
    (threeProductSet U₁ U₂ U₃ V₁ V₂ V₃).filter (fun w => p (leftProj (m := m) (r := r) w)) =
      threeProductSet (U₁.filter p) (U₂.filter p) (U₃.filter p) V₁ V₂ V₃ := by
  simp only [threeProductSet, Finset.filter_union, filter_leftProj_concatSet]

lemma filter_rightProj_threeProductSet {m r : ℕ}
    (U₁ U₂ U₃ : Finset (TernarySpace m))
    (V₁ V₂ V₃ : Finset (TernarySpace r))
    (q : TernarySpace r → Prop) [DecidablePred q] :
    (threeProductSet U₁ U₂ U₃ V₁ V₂ V₃).filter (fun w => q (rightProj (m := m) (r := r) w)) =
      threeProductSet U₁ U₂ U₃ (V₁.filter q) (V₂.filter q) (V₃.filter q) := by
  simp only [threeProductSet, Finset.filter_union, filter_rightProj_concatSet]

/-- General cap-set theorem for `threeProductSet U₁ U₂ U₃ V₁ V₂ V₃`. -/
theorem threeProductSet_isCapSet {m r : ℕ}
    {U₁ U₂ U₃ : Finset (TernarySpace m)}
    {V₁ V₂ V₃ : Finset (TernarySpace r)}
    (hCapU₁ : IsCapSet U₁) (hCapU₂ : IsCapSet U₂) (hCapU₃ : IsCapSet U₃)
    (hCapV₁ : IsCapSet V₁) (hCapV₂ : IsCapSet V₂) (hCapV₃ : IsCapSet V₃)
    (hAvoidV₁₂ : ∀ b₁ ∈ V₁, ∀ b₂ ∈ V₂, ∀ b₃ ∈ V₁ ∪ V₂, b₁ + b₂ + b₃ ≠ 0)
    (hAvoidV₁₁₃ : ∀ b₁ ∈ V₁, ∀ b₂ ∈ V₁, ∀ b₃ ∈ V₃, b₁ + b₂ + b₃ ≠ 0)
    (hAvoidV₂₂₃ : ∀ b₁ ∈ V₂, ∀ b₂ ∈ V₂, ∀ b₃ ∈ V₃, b₁ + b₂ + b₃ ≠ 0)
    (hAvoidU₁₂₃ : ∀ a₁ ∈ U₁, ∀ a₂ ∈ U₂, ∀ a₃ ∈ U₃, a₁ + a₂ + a₃ ≠ 0)
    (hAvoidU₃₃ : ∀ u ∈ U₃, ∀ v ∈ U₃, ∀ a ∈ U₁ ∪ U₂, u + v + a ≠ 0) :
    IsCapSet (threeProductSet U₁ U₂ U₃ V₁ V₂ V₃) := by
  have mem_piece : ∀ {w : TernarySpace (m + r)}, w ∈ threeProductSet U₁ U₂ U₃ V₁ V₂ V₃ →
      ∃ (k : Fin 3) (a : TernarySpace m) (b : TernarySpace r),
        concatVec a b = w ∧
        ((k = 0 ∧ a ∈ U₁ ∧ b ∈ V₁) ∨
         (k = 1 ∧ a ∈ U₂ ∧ b ∈ V₂) ∨
         (k = 2 ∧ a ∈ U₃ ∧ b ∈ V₃)) := by
    intro w hw
    simp only [threeProductSet, Finset.mem_union, mem_concatSet] at hw
    rcases hw with (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩
    · exact ⟨0, a, b, rfl, Or.inl ⟨rfl, ha, hb⟩⟩
    · exact ⟨1, a, b, rfl, Or.inr (Or.inl ⟨rfl, ha, hb⟩)⟩
    · exact ⟨2, a, b, rfl, Or.inr (Or.inr ⟨rfl, ha, hb⟩)⟩
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  rcases mem_piece hw₁ with ⟨k₁, a₁, b₁, rfl, hk₁⟩
  rcases mem_piece hw₂ with ⟨k₂, a₂, b₂, rfl, hk₂⟩
  rcases mem_piece hw₃ with ⟨k₃, a₃, b₃, rfl, hk₃⟩
  have ha_sum : a₁ + a₂ + a₃ = 0 := by simpa using leftProj_zero_sum hsum
  have hb_sum : b₁ + b₂ + b₃ = 0 := by simpa using rightProj_zero_sum hsum
  have permU : ∀ (x y z : TernarySpace m),
      (∀ i, x i + y i + z i = a₁ i + a₂ i + a₃ i) → x + y + z = 0 := by
    intro x y z hEq; funext i; exact (hEq i).trans (congrFun ha_sum i)
  have permV : ∀ (x y z : TernarySpace r),
      (∀ i, x i + y i + z i = b₁ i + b₂ i + b₃ i) → x + y + z = 0 := by
    intro x y z hEq; funext i; exact (hEq i).trans (congrFun hb_sum i)
  rcases hk₁ with ⟨_, ha₁, hb₁⟩ | ⟨_, ha₁, hb₁⟩ | ⟨_, ha₁, hb₁⟩ <;>
  rcases hk₂ with ⟨_, ha₂, hb₂⟩ | ⟨_, ha₂, hb₂⟩ | ⟨_, ha₂, hb₂⟩ <;>
  rcases hk₃ with ⟨_, ha₃, hb₃⟩ | ⟨_, ha₃, hb₃⟩ | ⟨_, ha₃, hb₃⟩
  · obtain ⟨rfl, rfl⟩ := hCapU₁ a₁ ha₁ a₂ ha₂ a₃ ha₃ ha_sum
    obtain ⟨rfl, rfl⟩ := hCapV₁ b₁ hb₁ b₂ hb₂ b₃ hb₃ hb_sum
    exact ⟨rfl, rfl⟩
  · exact (hAvoidV₁₂ b₁ hb₁ b₃ hb₃ b₂ (Finset.mem_union_left _ hb₂)
      (permV b₁ b₃ b₂ (fun _ => by ring))).elim
  · exact (hAvoidV₁₁₃ b₁ hb₁ b₂ hb₂ b₃ hb₃ hb_sum).elim
  · exact (hAvoidV₁₂ b₁ hb₁ b₂ hb₂ b₃ (Finset.mem_union_left _ hb₃) hb_sum).elim
  · exact (hAvoidV₁₂ b₁ hb₁ b₂ hb₂ b₃ (Finset.mem_union_right _ hb₃) hb_sum).elim
  · exact (hAvoidU₁₂₃ a₁ ha₁ a₂ ha₂ a₃ ha₃ ha_sum).elim
  · exact (hAvoidV₁₁₃ b₁ hb₁ b₃ hb₃ b₂ hb₂ (permV b₁ b₃ b₂ (fun _ => by ring))).elim
  · exact (hAvoidU₁₂₃ a₁ ha₁ a₃ ha₃ a₂ ha₂ (permU a₁ a₃ a₂ (fun _ => by ring))).elim
  · exact (hAvoidU₃₃ a₂ ha₂ a₃ ha₃ a₁ (Finset.mem_union_left _ ha₁)
      (permU a₂ a₃ a₁ (fun _ => by ring))).elim
  · exact (hAvoidV₁₂ b₂ hb₂ b₁ hb₁ b₃ (Finset.mem_union_left _ hb₃)
      (permV b₂ b₁ b₃ (fun _ => by ring))).elim
  · exact (hAvoidV₁₂ b₂ hb₂ b₁ hb₁ b₃ (Finset.mem_union_right _ hb₃)
      (permV b₂ b₁ b₃ (fun _ => by ring))).elim
  · exact (hAvoidU₁₂₃ a₂ ha₂ a₁ ha₁ a₃ ha₃ (permU a₂ a₁ a₃ (fun _ => by ring))).elim
  · exact (hAvoidV₁₂ b₃ hb₃ b₁ hb₁ b₂ (Finset.mem_union_right _ hb₂)
      (permV b₃ b₁ b₂ (fun _ => by ring))).elim
  · obtain ⟨rfl, rfl⟩ := hCapU₂ a₁ ha₁ a₂ ha₂ a₃ ha₃ ha_sum
    obtain ⟨rfl, rfl⟩ := hCapV₂ b₁ hb₁ b₂ hb₂ b₃ hb₃ hb_sum
    exact ⟨rfl, rfl⟩
  · exact (hAvoidV₂₂₃ b₁ hb₁ b₂ hb₂ b₃ hb₃ hb_sum).elim
  · exact (hAvoidU₁₂₃ a₃ ha₃ a₁ ha₁ a₂ ha₂ (permU a₃ a₁ a₂ (fun _ => by ring))).elim
  · exact (hAvoidV₂₂₃ b₁ hb₁ b₃ hb₃ b₂ hb₂ (permV b₁ b₃ b₂ (fun _ => by ring))).elim
  · exact (hAvoidU₃₃ a₂ ha₂ a₃ ha₃ a₁ (Finset.mem_union_right _ ha₁)
      (permU a₂ a₃ a₁ (fun _ => by ring))).elim
  · exact (hAvoidV₁₁₃ b₂ hb₂ b₃ hb₃ b₁ hb₁ (permV b₂ b₃ b₁ (fun _ => by ring))).elim
  · exact (hAvoidU₁₂₃ a₂ ha₂ a₃ ha₃ a₁ ha₁ (permU a₂ a₃ a₁ (fun _ => by ring))).elim
  · exact (hAvoidU₃₃ a₁ ha₁ a₃ ha₃ a₂ (Finset.mem_union_left _ ha₂)
      (permU a₁ a₃ a₂ (fun _ => by ring))).elim
  · exact (hAvoidU₁₂₃ a₃ ha₃ a₂ ha₂ a₁ ha₁ (permU a₃ a₂ a₁ (fun _ => by ring))).elim
  · exact (hAvoidV₂₂₃ b₂ hb₂ b₃ hb₃ b₁ hb₁ (permV b₂ b₃ b₁ (fun _ => by ring))).elim
  · exact (hAvoidU₃₃ a₁ ha₁ a₃ ha₃ a₂ (Finset.mem_union_right _ ha₂)
      (permU a₁ a₃ a₂ (fun _ => by ring))).elim
  · exact (hAvoidU₃₃ a₁ ha₁ a₂ ha₂ a₃ (Finset.mem_union_left _ ha₃) ha_sum).elim
  · exact (hAvoidU₃₃ a₁ ha₁ a₂ ha₂ a₃ (Finset.mem_union_right _ ha₃) ha_sum).elim
  · obtain ⟨rfl, rfl⟩ := hCapU₃ a₁ ha₁ a₂ ha₂ a₃ ha₃ ha_sum
    obtain ⟨rfl, rfl⟩ := hCapV₃ b₁ hb₁ b₂ hb₂ b₃ hb₃ hb_sum
    exact ⟨rfl, rfl⟩

/-- Edel's `2,432`-cap in `AG(10, 3)`:
`(H × ±B₁) ∪ (H' × ±B₂) ∪ (E₆ × ±B₀) ⊆ AG(6 + 4, 3)`. -/
def edelCap10 : Finset (TernarySpace 10) :=
  threeProductSet hillCap hillCompCap axisCap6 ovoidSetOne ovoidSetTwo ovoidSetExt

theorem card_edelCap10 : edelCap10.card = 2432 := by
  rw [edelCap10, card_threeProductSet _ _ _ disjoint_ovoid_one_two
    disjoint_ovoid_one_ext disjoint_ovoid_two_ext,
    card_hillCap, card_hillCompCap, card_axisCap6,
    card_ovoidSetOne, card_ovoidSetTwo, card_ovoidSetExt]

/-- **Edel `2,432`-Cap Theorem**: `edelCap10` is a cap set in `AG(10, 3)`. -/
theorem edelCap10_isCapSet : IsCapSet edelCap10 :=
  threeProductSet_isCapSet
    hillCap_isCapSet hillCompCap_isCapSet axisCap6_isCapSet
    (ovoidOneTwo_isCapSet.subset Finset.subset_union_left)
    (ovoidOneTwo_isCapSet.subset Finset.subset_union_right)
    ovoidExt_isCapSet
    ovoid_avoid_one_two_one_or_two
    ovoid_avoid_one_one_ext
    ovoid_avoid_two_two_ext
    hill_comp_axis_avoid_zero_sum
    axis_axis_hill_avoid_zero_sum

/-- Tangent-ovoid noncentral functional `b 1 + b 2 + b 3 + 2 = 0` (`b₁ + b₂ + b₃ = 1`) on `AG(4, 3)`. -/
def ovoidTangentAlpha (b : TernarySpace 4) : ZMod 3 :=
  b 1 + b 2 + b 3 + 2

def filtOvoidTangentCode (c : Fin 81) : Bool :=
  (digit4 c.val 1 + digit4 c.val 2 + digit4 c.val 3) % 3 == 1

lemma ovoidTangent_iff_filtCode (b : TernarySpace 4) :
    ovoidTangentAlpha b = 0 ↔ filtOvoidTangentCode (encode4 b) = true := by
  have hEq : ∀ x y z : ZMod 3,
      (x + y + z + 2 = 0) ↔ ((x.val + y.val + z.val) % 3 == 1) = true := by decide
  rw [ovoidTangentAlpha, hEq]
  dsimp [filtOvoidTangentCode, encode4]
  rw [digit4_pack4 _ (fun j => ZMod.val_lt (b j)) 1,
      digit4_pack4 _ (fun j => ZMod.val_lt (b j)) 2,
      digit4_pack4 _ (fun j => ZMod.val_lt (b j)) 3]

lemma card_filter_lift4 (pred filt : Fin 81 → Bool) :
    ((lift4 pred).filter (fun b => filt (encode4 b) = true)).card =
      ((List.finRange 81).filter (fun c => pred c && filt c)).length := by
  have hEq : (lift4 pred).filter (fun b => filt (encode4 b) = true) =
      lift4 (fun c => pred c && filt c) := by
    ext b; simp [mem_lift4, Bool.and_eq_true]
  rw [hEq, card_lift4]

lemma card_ovoidSetOne_tangent :
    (ovoidSetOne.filter (fun b => ovoidTangentAlpha b = 0)).card = 4 := by
  simp only [ovoidTangent_iff_filtCode, ovoidSetOne, card_filter_lift4]; decide

lemma card_ovoidSetTwo_tangent :
    (ovoidSetTwo.filter (fun b => ovoidTangentAlpha b = 0)).card = 5 := by
  simp only [ovoidTangent_iff_filtCode, ovoidSetTwo, card_filter_lift4]; decide

lemma card_ovoidSetExt_tangent :
    (ovoidSetExt.filter (fun b => ovoidTangentAlpha b = 0)).card = 5 := by
  simp only [ovoidTangent_iff_filtCode, ovoidSetExt, card_filter_lift4]; decide

/-- **Certified `1,068`-Point Tangent-Ovoid Noncentral Section of `edelCap10`**:
`{w ∈ edelCap10 | w 7 + w 8 + w 9 + 2 = 0}` has cardinality `112 * 4 + 112 * 5 + 12 * 5 = 1,068`! -/
theorem card_edelCap10_tangentSection :
    (edelCap10.filter (fun w => w 7 + w 8 + w 9 + 2 = 0)).card = 1068 := by
  have hEq :
      edelCap10.filter (fun w => w 7 + w 8 + w 9 + 2 = 0) =
        (threeProductSet hillCap hillCompCap axisCap6
          ovoidSetOne ovoidSetTwo ovoidSetExt).filter
          (fun w => ovoidTangentAlpha (rightProj (m := 6) (r := 4) w) = 0) := rfl
  rw [hEq, filter_rightProj_threeProductSet (q := fun b => ovoidTangentAlpha b = 0),
      card_threeProductSet _ _ _
        (disjoint_ovoid_one_two.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (disjoint_ovoid_one_ext.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (disjoint_ovoid_two_ext.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_hillCap, card_hillCompCap, card_axisCap6,
      card_ovoidSetOne_tangent, card_ovoidSetTwo_tangent, card_ovoidSetExt_tangent]

end TruthMines.Results.AffineCapSetBounds
