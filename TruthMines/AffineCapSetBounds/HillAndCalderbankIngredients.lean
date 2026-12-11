import TruthMines.AffineCapSetBounds.CapSetFoundations

/-!
# Six- and Seven-Dimensional Hill and Calderbank–Fishburn Ingredients

Constructs and certifies in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`):
1. The base-`3` bijection `encodeSix` / `decodeSix` between `TernarySpace 6` and `Fin 729`,
   reducing all `6`-dimensional finite cap, sum-avoidance, and section checks to fast pure
   `Nat`/`Bool` arithmetic on `112`-element code lists.
2. Hill's `112`-cap `hillCap = hillSparseSet ∪ evenCubeSet`, its complement-design partner
   `hillCompCap = hillCompSparseSet ∪ evenCubeSet`, the `12`-point axis cap `axisCapSix`,
   and the `6`-dimensional pairwise-cap triple `(hillSparseSet, evenCubeSet, oddCubeSet)`
   of sizes `(80, 32, 32)`.
3. Exact noncentral hyperplane and double-hyperplane section counts on `hillCap` and
   `(hillSparseSet, evenCubeSet, oddCubeSet)`:
   - `(33, 12, 12)` under `x₂ + x₃ + x₄ = 1` (giving `45` on `hillCap`),
   - `18` on the joint noncentral codimension-`2` flat `x₂ + x₃ + x₄ = 1 ∧ x₁ + x₄ + x₅ = 1`,
   - `(45, 45, 6)` on `(hillCap, hillCompCap, axisCapSix)` under `∑ i, x i = 1`.
4. `threeLayerCap_isCapSet`, the Calderbank–Fishburn `236`-cap `calderbankFishburnCap` in
   `AG(7, 3)`, and our new `7`-dimensional pairwise-cap triple
   `(calderbankTripleZero, calderbankTripleOne, calderbankTripleTwo)` of sizes `(172, 64, 64)`
   whose `{t = 1}` hyperplane section restricts back to `(80, 32, 32)`.
-/

set_option autoImplicit false

namespace TruthMines.AffineCapSetBounds

/-! ## General Three-Layer Assembly Theorem -/

/-- Embed a single scalar `t : ZMod 3` as a vector in `TernarySpace 1`. -/
def scalarVec (t : ZMod 3) : TernarySpace 1 :=
  fun _ => t

@[simp]
lemma card_singleton_scalarVec (t : ZMod 3) :
    ({scalarVec t} : Finset (TernarySpace 1)).card = 1 :=
  Finset.card_singleton _

lemma zmodThree_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by
  decide

/-- Over `ZMod 3`, `a + b + c = 0` holds iff `a = b = c` or `{a, b, c} = {1, 2, 0}`. -/
lemma zmodThree_zero_sum_cases (a b c : ZMod 3) (h : a + b + c = 0) :
    (a = b ∧ b = c) ∨
    ((a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
     (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
     (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1)) := by
  rcases zmodThree_cases a with rfl | rfl | rfl <;>
    rcases zmodThree_cases b with rfl | rfl | rfl <;>
    rcases zmodThree_cases c with rfl | rfl | rfl
  all_goals
    first
    | (exfalso; revert h; decide)
    | exact Or.inl ⟨rfl, rfl⟩
    | (right; first
        | exact Or.inl ⟨rfl, rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))

/-- Assemble three layers `U_pos` (at `t = 1`), `U_zero` (at `t = 0`), and `U_neg` (at `t = 2`)
into a subset of `TernarySpace (m + 1)`. -/
def threeLayerSet {m : ℕ} (U_pos U_zero U_neg : Finset (TernarySpace m)) :
    Finset (TernarySpace (m + 1)) :=
  concatSet U_pos {scalarVec 1} ∪
    concatSet U_zero {scalarVec 0} ∪
    concatSet U_neg {scalarVec 2}

lemma disjoint_layer_scalars {m : ℕ} (U V : Finset (TernarySpace m))
    {t₁ t₂ : ZMod 3} (hne : t₁ ≠ t₂) :
    Disjoint (concatSet U {scalarVec t₁}) (concatSet V {scalarVec t₂}) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases mem_concatSet.mp hw₁ with ⟨_, _, v₁, hv₁, rfl⟩
  rcases mem_concatSet.mp hw₂ with ⟨_, _, v₂, hv₂, hEq⟩
  rw [Finset.mem_singleton] at hv₁ hv₂
  subst hv₁; subst hv₂
  have hscalar : scalarVec t₂ 0 = scalarVec t₁ 0 := by
    simpa using congrFun (congrArg rightProj hEq) 0
  exact hne hscalar.symm

theorem card_threeLayerSet {m : ℕ} (U_pos U_zero U_neg : Finset (TernarySpace m)) :
    (threeLayerSet U_pos U_zero U_neg).card = U_pos.card + U_zero.card + U_neg.card := by
  unfold threeLayerSet
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have hd1 : Disjoint (concatSet U_pos {scalarVec 1}) (concatSet U_zero {scalarVec 0}) :=
    disjoint_layer_scalars U_pos U_zero h10
  have hd2 : Disjoint
      (concatSet U_pos {scalarVec 1} ∪ concatSet U_zero {scalarVec 0})
      (concatSet U_neg {scalarVec 2}) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_layer_scalars U_pos U_neg h12, disjoint_layer_scalars U_zero U_neg h02⟩
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  simp [card_concatSet]

/-- **Three-Layer Cap Assembly Theorem**:
If `U_pos`, `U_zero`, `U_neg` are cap sets in `AG(m, 3)` and no triple `(a, b, c) ∈ U_pos × U_neg × U_zero`
sums to `0`, then `threeLayerSet U_pos U_zero U_neg` is a cap set in `AG(m + 1, 3)`. -/
theorem threeLayerCap_isCapSet {m : ℕ}
    {U_pos U_zero U_neg : Finset (TernarySpace m)}
    (hPos : IsCapSet U_pos) (hZero : IsCapSet U_zero) (hNeg : IsCapSet U_neg)
    (hAvoid : ∀ a ∈ U_pos, ∀ b ∈ U_neg, ∀ c ∈ U_zero, a + b + c ≠ 0) :
    IsCapSet (threeLayerSet U_pos U_zero U_neg) := by
  have mem_layer : ∀ {w : TernarySpace (m + 1)},
      w ∈ threeLayerSet U_pos U_zero U_neg →
      ∃ (t : ZMod 3) (u : TernarySpace m),
        concatVec u (scalarVec t) = w ∧
        ((t = 1 ∧ u ∈ U_pos) ∨ (t = 0 ∧ u ∈ U_zero) ∨ (t = 2 ∧ u ∈ U_neg)) := by
    intro w hw
    simp only [threeLayerSet, Finset.mem_union, mem_concatSet, Finset.mem_singleton] at hw
    rcases hw with (⟨u, hu, v, rfl, rfl⟩ | ⟨u, hu, v, rfl, rfl⟩) | ⟨u, hu, v, rfl, rfl⟩
    · exact ⟨1, u, rfl, Or.inl ⟨rfl, hu⟩⟩
    · exact ⟨0, u, rfl, Or.inr (Or.inl ⟨rfl, hu⟩)⟩
    · exact ⟨2, u, rfl, Or.inr (Or.inr ⟨rfl, hu⟩)⟩
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  rcases mem_layer hw₁ with ⟨t₁, u₁, rfl, h₁⟩
  rcases mem_layer hw₂ with ⟨t₂, u₂, rfl, h₂⟩
  rcases mem_layer hw₃ with ⟨t₃, u₃, rfl, h₃⟩
  have hu_sum : u₁ + u₂ + u₃ = 0 := by simpa using leftProj_zero_sum hsum
  have ht_sum : t₁ + t₂ + t₃ = 0 := by
    have hr := congrFun (rightProj_zero_sum hsum) 0
    simpa [scalarVec] using hr
  rcases zmodThree_zero_sum_cases t₁ t₂ t₃ ht_sum with ⟨rfl, rfl⟩ | hPerm
  · rcases h₁ with ⟨rfl, hu₁⟩ | ⟨rfl, hu₁⟩ | ⟨rfl, hu₁⟩
    · have hu₂ : u₂ ∈ U_pos := by
        rcases h₂ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      have hu₃ : u₃ ∈ U_pos := by
        rcases h₃ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      obtain ⟨rfl, rfl⟩ := hPos u₁ hu₁ u₂ hu₂ u₃ hu₃ hu_sum
      exact ⟨rfl, rfl⟩
    · have hu₂ : u₂ ∈ U_zero := by
        rcases h₂ with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact h
        · exact absurd h (by decide)
      have hu₃ : u₃ ∈ U_zero := by
        rcases h₃ with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact h
        · exact absurd h (by decide)
      obtain ⟨rfl, rfl⟩ := hZero u₁ hu₁ u₂ hu₂ u₃ hu₃ hu_sum
      exact ⟨rfl, rfl⟩
    · have hu₂ : u₂ ∈ U_neg := by
        rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact h
      have hu₃ : u₃ ∈ U_neg := by
        rcases h₃ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact h
      obtain ⟨rfl, rfl⟩ := hNeg u₁ hu₁ u₂ hu₂ u₃ hu₃ hu_sum
      exact ⟨rfl, rfl⟩
  · exfalso
    have getPos : ∀ {t : ZMod 3} {u : TernarySpace m}, t = 1 →
        ((t = 1 ∧ u ∈ U_pos) ∨ (t = 0 ∧ u ∈ U_zero) ∨ (t = 2 ∧ u ∈ U_neg)) → u ∈ U_pos := by
      rintro _ u rfl (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have getZero : ∀ {t : ZMod 3} {u : TernarySpace m}, t = 0 →
        ((t = 1 ∧ u ∈ U_pos) ∨ (t = 0 ∧ u ∈ U_zero) ∨ (t = 2 ∧ u ∈ U_neg)) → u ∈ U_zero := by
      rintro _ u rfl (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd h (by decide)
      · exact h
      · exact absurd h (by decide)
    have getNeg : ∀ {t : ZMod 3} {u : TernarySpace m}, t = 2 →
        ((t = 1 ∧ u ∈ U_pos) ∨ (t = 0 ∧ u ∈ U_zero) ∨ (t = 2 ∧ u ∈ U_neg)) → u ∈ U_neg := by
      rintro _ u rfl (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    have permSum : ∀ (x y z : TernarySpace m),
        (∀ i, x i + y i + z i = u₁ i + u₂ i + u₃ i) → x + y + z = 0 := by
      intro x y z hEq
      funext i
      exact (hEq i).trans (congrFun hu_sum i)
    rcases hPerm with ⟨ht₁, ht₂, ht₃⟩ | ⟨ht₁, ht₂, ht₃⟩ | ⟨ht₁, ht₂, ht₃⟩ |
        ⟨ht₁, ht₂, ht₃⟩ | ⟨ht₁, ht₂, ht₃⟩ | ⟨ht₁, ht₂, ht₃⟩
    · exact hAvoid u₁ (getPos ht₁ h₁) u₂ (getNeg ht₂ h₂) u₃ (getZero ht₃ h₃) hu_sum
    · exact hAvoid u₁ (getPos ht₁ h₁) u₃ (getNeg ht₃ h₃) u₂ (getZero ht₂ h₂)
        (permSum u₁ u₃ u₂ (fun _ => by ring))
    · exact hAvoid u₂ (getPos ht₂ h₂) u₁ (getNeg ht₁ h₁) u₃ (getZero ht₃ h₃)
        (permSum u₂ u₁ u₃ (fun _ => by ring))
    · exact hAvoid u₃ (getPos ht₃ h₃) u₁ (getNeg ht₁ h₁) u₂ (getZero ht₂ h₂)
        (permSum u₃ u₁ u₂ (fun _ => by ring))
    · exact hAvoid u₂ (getPos ht₂ h₂) u₃ (getNeg ht₃ h₃) u₁ (getZero ht₁ h₁)
        (permSum u₂ u₃ u₁ (fun _ => by ring))
    · exact hAvoid u₃ (getPos ht₃ h₃) u₂ (getNeg ht₂ h₂) u₁ (getZero ht₁ h₁)
        (permSum u₃ u₂ u₁ (fun _ => by ring))

/-! ## Base-`3` Encoding of `TernarySpace 6` onto `Fin 729` -/

/-- Extract the `i`-th base-`3` digit of `c : ℕ`. -/
def digitSix (c : ℕ) (i : Fin 6) : ℕ :=
  (c / (3 ^ i.val)) % 3

/-- Decode `c : Fin 729` to `TernarySpace 6`. -/
def decodeSix (c : Fin 729) : TernarySpace 6 :=
  fun i => ((digitSix c.val i : ℕ) : ZMod 3)

/-- Pack six base-`3` digits into `ℕ`. -/
def packSix (f : Fin 6 → ℕ) : ℕ :=
  f 0 + 3 * f 1 + 9 * f 2 + 27 * f 3 + 81 * f 4 + 243 * f 5

/-- Encode `x : TernarySpace 6` as `Fin 729`. -/
def encodeSix (x : TernarySpace 6) : Fin 729 :=
  ⟨packSix (fun i => (x i).val), by
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    have h3 := ZMod.val_lt (x 3)
    have h4 := ZMod.val_lt (x 4)
    have h5 := ZMod.val_lt (x 5)
    dsimp [packSix]
    omega⟩

lemma encodeSix_decodeSix (c : Fin 729) : encodeSix (decodeSix c) = c := by
  apply Fin.ext
  have hc : c.val < 729 := c.isLt
  dsimp [encodeSix, decodeSix, packSix, digitSix]
  have hcast : ∀ n : ℕ, n < 3 → ((n : ZMod 3).val) = n := by
    intro n hn
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  repeat rw [hcast _ (Nat.mod_lt _ (by decide))]
  omega

lemma decodeSix_injective : Function.Injective decodeSix :=
  Function.LeftInverse.injective encodeSix_decodeSix

lemma digitSix_packSix (f : Fin 6 → ℕ) (hf : ∀ i : Fin 6, f i < 3) (i : Fin 6) :
    digitSix (packSix f) i = f i := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
  have h3 := hf 3; have h4 := hf 4; have h5 := hf 5
  fin_cases i <;> dsimp [digitSix, packSix] <;> omega

lemma decodeSix_encodeSix (x : TernarySpace 6) : decodeSix (encodeSix x) = x := by
  funext i
  dsimp [decodeSix, encodeSix]
  rw [digitSix_packSix (fun j => (x j).val) (fun j => ZMod.val_lt (x j)) i]
  exact ZMod.natCast_zmod_val (x i)

/-- Coordinatewise `-(a + b) mod 3` directly on `Fin 729` codes. -/
def negSumSix (a b : Fin 729) : Fin 729 :=
  ⟨packSix (fun i => (6 - digitSix a.val i - digitSix b.val i) % 3), by
    dsimp [packSix]
    omega⟩

lemma neg_sum_digit_cast :
    ∀ da : Fin 3, ∀ db : Fin 3,
      ((((6 - da.val - db.val) % 3 : ℕ) : ZMod 3)) =
        -(((da.val : ℕ) : ZMod 3) + ((db.val : ℕ) : ZMod 3)) := by
  decide

lemma decodeSix_negSumSix (a b : Fin 729) :
    decodeSix (negSumSix a b) = -(decodeSix a + decodeSix b) := by
  funext i
  dsimp [decodeSix, negSumSix]
  rw [digitSix_packSix (fun j => (6 - digitSix a.val j - digitSix b.val j) % 3)
    (fun j => Nat.mod_lt _ (by decide)) i]
  have hda : digitSix a.val i < 3 := Nat.mod_lt _ (by decide)
  have hdb : digitSix b.val i < 3 := Nat.mod_lt _ (by decide)
  exact neg_sum_digit_cast ⟨digitSix a.val i, hda⟩ ⟨digitSix b.val i, hdb⟩

/-- Two-digit base-`27` decomposition `(a, b) ↦ a + 27 * b` of `Fin 729`, keeping all list
traversals in Lean's pure kernel at depth `≤ 27` (far below `maxRecDepth = 512`). -/
def pairToSix (a b : Fin 27) : Fin 729 :=
  ⟨a.val + 27 * b.val, by omega⟩

lemma pairToSix_div_mod (c : Fin 729) :
    pairToSix ⟨c.val % 27, Nat.mod_lt _ (by decide)⟩
      ⟨c.val / 27, by have := c.isLt; omega⟩ = c := by
  apply Fin.ext
  dsimp [pairToSix]
  omega

lemma pairToSix_injective {a₁ b₁ a₂ b₂ : Fin 27}
    (h : pairToSix a₁ b₁ = pairToSix a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv : a₁.val + 27 * b₁.val = a₂.val + 27 * b₂.val := congrArg Fin.val h
  have ha₁ := a₁.isLt; have ha₂ := a₂.isLt
  constructor <;> (apply Fin.ext; omega)

/-- Depth-`27` universal quantifier over `Fin 729`. -/
def allSix (pred : Fin 729 → Bool) : Bool :=
  (List.finRange 27).all (fun b =>
    (List.finRange 27).all (fun a => pred (pairToSix a b)))

lemma allSix_eq_true_iff (pred : Fin 729 → Bool) :
    allSix pred = true ↔ ∀ c : Fin 729, pred c = true := by
  simp only [allSix, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h c
    have hEq := pairToSix_div_mod c
    rw [← hEq]
    exact h _ _
  · intro h b a
    exact h (pairToSix a b)

/-- Depth-`27` collector of `{c : Fin 729 | pred c = true}` without building a `729`-element list. -/
def collectSix (pred : Fin 729 → Bool) : List (Fin 729) :=
  (List.finRange 27).flatMap (fun b =>
    ((List.finRange 27).filter (fun a => pred (pairToSix a b))).map (fun a => pairToSix a b))

lemma mem_collectSix {pred : Fin 729 → Bool} {c : Fin 729} :
    c ∈ collectSix pred ↔ pred c = true := by
  simp only [collectSix, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨b, a, hpa, rfl⟩
    exact hpa
  · intro hc
    exact ⟨⟨c.val / 27, by have := c.isLt; omega⟩,
           ⟨c.val % 27, Nat.mod_lt _ (by decide)⟩,
           by rwa [pairToSix_div_mod],
           pairToSix_div_mod c⟩

lemma nodup_collectSix (pred : Fin 729 → Bool) : (collectSix pred).Nodup := by
  unfold collectSix
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro b _
    refine List.Nodup.map ?_ (List.Nodup.filter _ (List.nodup_finRange 27))
    intro a₁ a₂ hEq
    exact (pairToSix_injective hEq).1
  · refine (List.nodup_finRange 27).pairwise_of_forall_ne ?_
    intro b₁ _ b₂ _ hne c hc₁ hc₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hc₁ hc₂
    rcases hc₁ with ⟨a₁, _, rfl⟩
    rcases hc₂ with ⟨a₂, _, hEq⟩
    exact hne (pairToSix_injective hEq).2.symm

/-- Lift a Boolean predicate on `Fin 729` to a `Finset (TernarySpace 6)`. -/
def liftSix (pred : Fin 729 → Bool) : Finset (TernarySpace 6) :=
  (⟨↑(collectSix pred), nodup_collectSix pred⟩ : Finset (Fin 729)).map
    ⟨decodeSix, decodeSix_injective⟩

lemma mem_liftSix {pred : Fin 729 → Bool} {x : TernarySpace 6} :
    x ∈ liftSix pred ↔ pred (encodeSix x) = true := by
  simp only [liftSix, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hcList : c ∈ collectSix pred := hc
    rw [encodeSix_decodeSix]
    exact mem_collectSix.mp hcList
  · intro hx
    have hcFin : encodeSix x ∈ (⟨↑(collectSix pred), nodup_collectSix pred⟩ : Finset (Fin 729)) :=
      mem_collectSix.mpr hx
    exact ⟨encodeSix x, hcFin, decodeSix_encodeSix x⟩

lemma card_liftSix (pred : Fin 729 → Bool) :
    (liftSix pred).card = (collectSix pred).length := by
  rw [liftSix, Finset.card_map]
  rfl

lemma disjoint_liftSix {p₁ p₂ : Fin 729 → Bool}
    (h : allSix (fun c => !(p₁ c && p₂ c)) = true) :
    Disjoint (liftSix p₁) (liftSix p₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_liftSix] at hx₁ hx₂
  have hc := (allSix_eq_true_iff _).mp h (encodeSix x)
  simp [hx₁, hx₂] at hc

lemma union_liftSix (p₁ p₂ : Fin 729 → Bool) :
    liftSix p₁ ∪ liftSix p₂ = liftSix (fun c => p₁ c || p₂ c) := by
  ext x
  simp [mem_liftSix, Bool.or_eq_true]

lemma card_filter_liftSix (pred filt : Fin 729 → Bool) :
    ((liftSix pred).filter (fun x => filt (encodeSix x) = true)).card =
      (collectSix (fun c => pred c && filt c)).length := by
  have hEq : (liftSix pred).filter (fun x => filt (encodeSix x) = true) =
      liftSix (fun c => pred c && filt c) := by
    ext x
    simp [mem_liftSix, Bool.and_eq_true]
  rw [hEq, card_liftSix]

/-! ## Algebraic Support-Mask and Parity Engine on `TernarySpace 6` -/

/-- Indicator `0` vs `1` of whether `a : ZMod 3` is nonzero. -/
def nzBit (a : ZMod 3) : ℕ :=
  if a = 0 then 0 else 1

/-- Indicator `0` vs `1` of whether `a : ZMod 3` equals `2`. -/
def twoBit (a : ZMod 3) : ℕ :=
  if a = 2 then 1 else 0

lemma nzBit_le_one (a : ZMod 3) : nzBit a ≤ 1 := by
  dsimp [nzBit]; split_ifs <;> omega

lemma nzBit_sum_ne_one_of_zero_sum :
    ∀ a b c : ZMod 3, a + b + c = 0 → nzBit a + nzBit b + nzBit c ≠ 1 := by
  decide

lemma twoBit_fullCube_coord :
    ∀ a b c : ZMod 3,
      a ≠ 0 → b ≠ 0 → a + b + c = 0 →
      (twoBit a + twoBit b + (1 - nzBit c)) % 2 = 0 := by
  decide

/-- Vector support bitmask `∑_{i : nz} 2^i ∈ {0, ..., 63}` on `TernarySpace 6`. -/
def vecMaskSix (x : TernarySpace 6) : ℕ :=
  nzBit (x 0) + 2 * nzBit (x 1) + 4 * nzBit (x 2) +
  8 * nzBit (x 3) + 16 * nzBit (x 4) + 32 * nzBit (x 5)

/-- Number of coordinates equal to `2` in `x : TernarySpace 6`. -/
def vecTwosSix (x : TernarySpace 6) : ℕ :=
  twoBit (x 0) + twoBit (x 1) + twoBit (x 2) +
  twoBit (x 3) + twoBit (x 4) + twoBit (x 5)

/-- Hamming weight `∑_i nzBit (x i)` on `TernarySpace 6`. -/
def vecWeightSix (x : TernarySpace 6) : ℕ :=
  nzBit (x 0) + nzBit (x 1) + nzBit (x 2) +
  nzBit (x 3) + nzBit (x 4) + nzBit (x 5)

/-- Test whether three `6`-bit support masks `(m₁, m₂, m₃)` have no coordinate of multiplicity `1`. -/
def validMaskTripleSix (m₁ m₂ m₃ : ℕ) : Bool :=
  (((m₁ / 1) % 2 + (m₂ / 1) % 2 + (m₃ / 1) % 2) != 1) &&
  (((m₁ / 2) % 2 + (m₂ / 2) % 2 + (m₃ / 2) % 2) != 1) &&
  (((m₁ / 4) % 2 + (m₂ / 4) % 2 + (m₃ / 4) % 2) != 1) &&
  (((m₁ / 8) % 2 + (m₂ / 8) % 2 + (m₃ / 8) % 2) != 1) &&
  (((m₁ / 16) % 2 + (m₂ / 16) % 2 + (m₃ / 16) % 2) != 1) &&
  (((m₁ / 32) % 2 + (m₂ / 32) % 2 + (m₃ / 32) % 2) != 1)

lemma vecMaskSix_valid_of_zero_sum {x y z : TernarySpace 6} (hsum : x + y + z = 0) :
    validMaskTripleSix (vecMaskSix x) (vecMaskSix y) (vecMaskSix z) = true := by
  have h0 := nzBit_sum_ne_one_of_zero_sum (x 0) (y 0) (z 0) (congrFun hsum 0)
  have h1 := nzBit_sum_ne_one_of_zero_sum (x 1) (y 1) (z 1) (congrFun hsum 1)
  have h2 := nzBit_sum_ne_one_of_zero_sum (x 2) (y 2) (z 2) (congrFun hsum 2)
  have h3 := nzBit_sum_ne_one_of_zero_sum (x 3) (y 3) (z 3) (congrFun hsum 3)
  have h4 := nzBit_sum_ne_one_of_zero_sum (x 4) (y 4) (z 4) (congrFun hsum 4)
  have h5 := nzBit_sum_ne_one_of_zero_sum (x 5) (y 5) (z 5) (congrFun hsum 5)
  have b0x := nzBit_le_one (x 0); have b1x := nzBit_le_one (x 1); have b2x := nzBit_le_one (x 2)
  have b3x := nzBit_le_one (x 3); have b4x := nzBit_le_one (x 4); have b5x := nzBit_le_one (x 5)
  have b0y := nzBit_le_one (y 0); have b1y := nzBit_le_one (y 1); have b2y := nzBit_le_one (y 2)
  have b3y := nzBit_le_one (y 3); have b4y := nzBit_le_one (y 4); have b5y := nzBit_le_one (y 5)
  have b0z := nzBit_le_one (z 0); have b1z := nzBit_le_one (z 1); have b2z := nzBit_le_one (z 2)
  have b3z := nzBit_le_one (z 3); have b4z := nzBit_le_one (z 4); have b5z := nzBit_le_one (z 5)
  simp only [validMaskTripleSix, vecMaskSix, Bool.and_eq_true, bne_iff_ne, ne_eq]
  omega

/-- If `x + y + z = 0` and `x, y, z` have the exact same support mask, then `x = y ∧ y = z`. -/
lemma eq_of_same_vecMaskSix_zero_sum {x y z : TernarySpace 6}
    (hsum : x + y + z = 0)
    (hxy : vecMaskSix x = vecMaskSix y) (hyz : vecMaskSix y = vecMaskSix z) :
    x = y ∧ y = z := by
  have coordEq : ∀ i : Fin 6, x i = y i ∧ y i = z i := by
    intro i
    have b0x := nzBit_le_one (x 0); have b1x := nzBit_le_one (x 1); have b2x := nzBit_le_one (x 2)
    have b3x := nzBit_le_one (x 3); have b4x := nzBit_le_one (x 4); have b5x := nzBit_le_one (x 5)
    have b0y := nzBit_le_one (y 0); have b1y := nzBit_le_one (y 1); have b2y := nzBit_le_one (y 2)
    have b3y := nzBit_le_one (y 3); have b4y := nzBit_le_one (y 4); have b5y := nzBit_le_one (y 5)
    have b0z := nzBit_le_one (z 0); have b1z := nzBit_le_one (z 1); have b2z := nzBit_le_one (z 2)
    have b3z := nzBit_le_one (z 3); have b4z := nzBit_le_one (z 4); have b5z := nzBit_le_one (z 5)
    dsimp [vecMaskSix] at hxy hyz
    have hbit : nzBit (x i) = nzBit (y i) ∧ nzBit (y i) = nzBit (z i) := by
      fin_cases i <;> dsimp <;> omega
    by_cases hzero : x i = 0
    · have hx0 : nzBit (x i) = 0 := by simp [nzBit, hzero]
      have hy0 : y i = 0 := by
        have : nzBit (y i) = 0 := hbit.1.symm.trans hx0
        dsimp [nzBit] at this; split_ifs at this with h; exact h
      have hz0 : z i = 0 := by
        have : nzBit (z i) = 0 := hbit.2.symm.trans (hbit.1.symm.trans hx0)
        dsimp [nzBit] at this; split_ifs at this with h; exact h
      exact ⟨hzero.trans hy0.symm, hy0.trans hz0.symm⟩
    · have hx1 : nzBit (x i) = 1 := by simp [nzBit, hzero]
      have hy_nz : y i ≠ 0 := by
        intro hy0; have : nzBit (y i) = 0 := by simp [nzBit, hy0]
        omega
      have hz_nz : z i ≠ 0 := by
        intro hz0; have : nzBit (z i) = 0 := by simp [nzBit, hz0]
        omega
      exact zmodThree_all_eq_of_nonzero_sum_zero (x i) (y i) (z i) hzero hy_nz hz_nz
        (congrFun hsum i)
  exact ⟨funext (fun i => (coordEq i).1), funext (fun i => (coordEq i).2)⟩

/-- If `u + v + w = 0` with `vecMaskSix u = 63` and `vecMaskSix v = 63`, and `w` has odd Hamming
weight (`vecWeightSix w % 2 = 1`), then `vecTwosSix u % 2 ≠ vecTwosSix v % 2`. -/
lemma twos_parity_ne_of_two_fullCube_oddWeight {u v w : TernarySpace 6}
    (hsum : u + v + w = 0)
    (hu : vecMaskSix u = 63) (hv : vecMaskSix v = 63)
    (hw : vecWeightSix w % 2 = 1) :
    vecTwosSix u % 2 ≠ vecTwosSix v % 2 := by
  have u_nz : ∀ i : Fin 6, u i ≠ 0 := by
    intro i
    have b0 := nzBit_le_one (u 0); have b1 := nzBit_le_one (u 1); have b2 := nzBit_le_one (u 2)
    have b3 := nzBit_le_one (u 3); have b4 := nzBit_le_one (u 4); have b5 := nzBit_le_one (u 5)
    dsimp [vecMaskSix] at hu
    have hbit : nzBit (u i) = 1 := by fin_cases i <;> dsimp <;> omega
    intro h0; simp [nzBit, h0] at hbit
  have v_nz : ∀ i : Fin 6, v i ≠ 0 := by
    intro i
    have b0 := nzBit_le_one (v 0); have b1 := nzBit_le_one (v 1); have b2 := nzBit_le_one (v 2)
    have b3 := nzBit_le_one (v 3); have b4 := nzBit_le_one (v 4); have b5 := nzBit_le_one (v 5)
    dsimp [vecMaskSix] at hv
    have hbit : nzBit (v i) = 1 := by fin_cases i <;> dsimp <;> omega
    intro h0; simp [nzBit, h0] at hbit
  have c0 := twoBit_fullCube_coord (u 0) (v 0) (w 0) (u_nz 0) (v_nz 0) (congrFun hsum 0)
  have c1 := twoBit_fullCube_coord (u 1) (v 1) (w 1) (u_nz 1) (v_nz 1) (congrFun hsum 1)
  have c2 := twoBit_fullCube_coord (u 2) (v 2) (w 2) (u_nz 2) (v_nz 2) (congrFun hsum 2)
  have c3 := twoBit_fullCube_coord (u 3) (v 3) (w 3) (u_nz 3) (v_nz 3) (congrFun hsum 3)
  have c4 := twoBit_fullCube_coord (u 4) (v 4) (w 4) (u_nz 4) (v_nz 4) (congrFun hsum 4)
  have c5 := twoBit_fullCube_coord (u 5) (v 5) (w 5) (u_nz 5) (v_nz 5) (congrFun hsum 5)
  have bw0 := nzBit_le_one (w 0); have bw1 := nzBit_le_one (w 1); have bw2 := nzBit_le_one (w 2)
  have bw3 := nzBit_le_one (w 3); have bw4 := nzBit_le_one (w 4); have bw5 := nzBit_le_one (w 5)
  dsimp [vecTwosSix, vecWeightSix] at hw ⊢
  omega

/-! ## Concrete Hill `6`-Dimensional Sets and Noncentral Section Counts -/

/-- Support bitmask `∑_{i : nz} 2^i` of `c : Fin 729`. -/
def supportMaskSix (c : Fin 729) : ℕ :=
  (if digitSix c.val 0 != 0 then 1 else 0) +
  (if digitSix c.val 1 != 0 then 2 else 0) +
  (if digitSix c.val 2 != 0 then 4 else 0) +
  (if digitSix c.val 3 != 0 then 8 else 0) +
  (if digitSix c.val 4 != 0 then 16 else 0) +
  (if digitSix c.val 5 != 0 then 32 else 0)

/-- The `10` support masks of Hill's `2-(6, 3, 2)` design `D`:
`(0,1,2)=7, (0,1,3)=11, (0,2,4)=21, (0,3,5)=41, (0,4,5)=49,
 (1,2,5)=38, (1,3,4)=26, (1,4,5)=50, (2,3,4)=28, (2,3,5)=44`. -/
def predHillSparse (c : Fin 729) : Bool :=
  let m := supportMaskSix c
  m == 7 || m == 11 || m == 21 || m == 41 || m == 49 ||
  m == 38 || m == 26 || m == 50 || m == 28 || m == 44

/-- The `10` complementary weight-`3` support masks `63 - m`:
`56, 52, 42, 22, 14, 25, 37, 13, 35, 19`. -/
def predHillCompSparse (c : Fin 729) : Bool :=
  let m := supportMaskSix c
  m == 56 || m == 52 || m == 42 || m == 22 || m == 14 ||
  m == 25 || m == 37 || m == 13 || m == 35 || m == 19

/-- Number of entries equal to `2` among the `6` digits of `c`. -/
def countTwosSix (c : Fin 729) : ℕ :=
  (if digitSix c.val 0 == 2 then 1 else 0) +
  (if digitSix c.val 1 == 2 then 1 else 0) +
  (if digitSix c.val 2 == 2 then 1 else 0) +
  (if digitSix c.val 3 == 2 then 1 else 0) +
  (if digitSix c.val 4 == 2 then 1 else 0) +
  (if digitSix c.val 5 == 2 then 1 else 0)

lemma supportMaskSix_encodeSix (x : TernarySpace 6) :
    supportMaskSix (encodeSix x) = vecMaskSix x := by
  have hbit : ∀ (k : ℕ) (a : ZMod 3), (if a.val != 0 then k else 0) = k * nzBit a := by
    intro k a
    rcases zmodThree_cases a with rfl | rfl | rfl <;>
      (have : nzBit 0 = 0 := rfl; have : nzBit 1 = 1 := rfl; have : nzBit 2 = 1 := rfl
       have : (0 : ZMod 3).val = 0 := rfl; have : (1 : ZMod 3).val = 1 := rfl
       have : (2 : ZMod 3).val = 2 := rfl; simp [*])
  dsimp [supportMaskSix, encodeSix, vecMaskSix]
  rw [digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 0,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 1,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 2,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 3,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 4,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 5,
      hbit 1 (x 0), hbit 2 (x 1), hbit 4 (x 2), hbit 8 (x 3), hbit 16 (x 4), hbit 32 (x 5)]
  omega

lemma countTwosSix_encodeSix (x : TernarySpace 6) :
    countTwosSix (encodeSix x) = vecTwosSix x := by
  have htwo : ∀ a : ZMod 3, (if a.val == 2 then 1 else 0) = twoBit a := by decide
  dsimp [countTwosSix, encodeSix, vecTwosSix]
  rw [digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 0,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 1,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 2,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 3,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 4,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 5,
      htwo (x 0), htwo (x 1), htwo (x 2), htwo (x 3), htwo (x 4), htwo (x 5)]

def predEvenCube (c : Fin 729) : Bool :=
  (supportMaskSix c == 63) && (countTwosSix c % 2 == 0)

def predOddCube (c : Fin 729) : Bool :=
  (supportMaskSix c == 63) && (countTwosSix c % 2 == 1)

def predAxisSix (c : Fin 729) : Bool :=
  let m := supportMaskSix c
  m == 1 || m == 2 || m == 4 || m == 8 || m == 16 || m == 32

/-- Hill's `80`-point sparse set `P ⊆ AG(6, 3)`. -/
def hillSparseSet : Finset (TernarySpace 6) := liftSix predHillSparse

/-- Complementary `80`-point sparse set `P' ⊆ AG(6, 3)`. -/
def hillCompSparseSet : Finset (TernarySpace 6) := liftSix predHillCompSparse

/-- Even-parity `32`-point half-cube `Q₁ ⊆ AG(6, 3)`. -/
def evenCubeSet : Finset (TernarySpace 6) := liftSix predEvenCube

/-- Odd-parity `32`-point half-cube `Q₋₁ ⊆ AG(6, 3)`. -/
def oddCubeSet : Finset (TernarySpace 6) := liftSix predOddCube

/-- `12`-point signed axis cap `E₆ ⊆ AG(6, 3)`. -/
def axisCapSix : Finset (TernarySpace 6) := liftSix predAxisSix

/-- Hill's `112`-cap `H = P ∪ Q₁ ⊆ AG(6, 3)`. -/
def hillCap : Finset (TernarySpace 6) := hillSparseSet ∪ evenCubeSet

/-- Partner `112`-cap `H' = P' ∪ Q₁ ⊆ AG(6, 3)`. -/
def hillCompCap : Finset (TernarySpace 6) := hillCompSparseSet ∪ evenCubeSet

theorem card_hillSparseSet : hillSparseSet.card = 80 := by
  rw [hillSparseSet, card_liftSix]; decide

theorem card_hillCompSparseSet : hillCompSparseSet.card = 80 := by
  rw [hillCompSparseSet, card_liftSix]; decide

theorem card_evenCubeSet : evenCubeSet.card = 32 := by
  rw [evenCubeSet, card_liftSix]; decide

theorem card_oddCubeSet : oddCubeSet.card = 32 := by
  rw [oddCubeSet, card_liftSix]; decide

theorem card_axisCapSix : axisCapSix.card = 12 := by
  rw [axisCapSix, card_liftSix]; decide

def hillMaskList : List ℕ := [7, 11, 21, 41, 49, 38, 26, 50, 28, 44]
def hillCompMaskList : List ℕ := [56, 52, 42, 22, 14, 25, 37, 13, 35, 19]
def axisMaskList : List ℕ := [1, 2, 4, 8, 16, 32]

lemma mem_hillMaskList_of_hillSparse {x : TernarySpace 6} (hx : x ∈ hillSparseSet) :
    vecMaskSix x ∈ hillMaskList := by
  rw [hillSparseSet, mem_liftSix] at hx
  unfold predHillSparse at hx
  rw [supportMaskSix_encodeSix] at hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  dsimp [hillMaskList]
  rcases hx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h <;> simp [h]

lemma mem_hillCompMaskList_of_hillCompSparse {x : TernarySpace 6} (hx : x ∈ hillCompSparseSet) :
    vecMaskSix x ∈ hillCompMaskList := by
  rw [hillCompSparseSet, mem_liftSix] at hx
  unfold predHillCompSparse at hx
  rw [supportMaskSix_encodeSix] at hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  dsimp [hillCompMaskList]
  rcases hx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h <;> simp [h]

lemma mem_axisMaskList_of_axisCapSix {x : TernarySpace 6} (hx : x ∈ axisCapSix) :
    vecMaskSix x ∈ axisMaskList := by
  rw [axisCapSix, mem_liftSix] at hx
  unfold predAxisSix at hx
  rw [supportMaskSix_encodeSix] at hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  dsimp [axisMaskList]
  rcases hx with ((((h | h) | h) | h) | h) | h <;> simp [h]

lemma weight_odd_of_mem_maskList {x : TernarySpace 6} {L : List ℕ}
    (hm : vecMaskSix x ∈ L)
    (hL : (L.all (fun m =>
      ((m / 1) % 2 + (m / 2) % 2 + (m / 4) % 2 +
       (m / 8) % 2 + (m / 16) % 2 + (m / 32) % 2) % 2 == 1)) = true) :
    vecWeightSix x % 2 = 1 := by
  rw [List.all_eq_true] at hL
  have h1 := hL _ hm
  have b0 := nzBit_le_one (x 0); have b1 := nzBit_le_one (x 1); have b2 := nzBit_le_one (x 2)
  have b3 := nzBit_le_one (x 3); have b4 := nzBit_le_one (x 4); have b5 := nzBit_le_one (x 5)
  have hext :
      (vecMaskSix x / 1) % 2 + (vecMaskSix x / 2) % 2 + (vecMaskSix x / 4) % 2 +
      (vecMaskSix x / 8) % 2 + (vecMaskSix x / 16) % 2 + (vecMaskSix x / 32) % 2 =
      vecWeightSix x := by
    dsimp [vecMaskSix, vecWeightSix]
    omega
  rw [hext] at h1
  simpa [beq_iff_eq] using h1

lemma mask_and_parity_of_evenCube {x : TernarySpace 6} (hx : x ∈ evenCubeSet) :
    vecMaskSix x = 63 ∧ vecTwosSix x % 2 = 0 := by
  rw [evenCubeSet, mem_liftSix] at hx
  unfold predEvenCube at hx
  rw [supportMaskSix_encodeSix, countTwosSix_encodeSix] at hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  exact hx

lemma mask_and_parity_of_oddCube {x : TernarySpace 6} (hx : x ∈ oddCubeSet) :
    vecMaskSix x = 63 ∧ vecTwosSix x % 2 = 1 := by
  rw [oddCubeSet, mem_liftSix] at hx
  unfold predOddCube at hx
  rw [supportMaskSix_encodeSix, countTwosSix_encodeSix] at hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  exact hx

lemma sparse_plus_halfCube_isCapSet
    {P Q : Finset (TernarySpace 6)} {L : List ℕ} {par : ℕ}
    (hMaskP : ∀ x ∈ P, vecMaskSix x ∈ L)
    (hOddL : (L.all (fun m =>
      ((m / 1) % 2 + (m / 2) % 2 + (m / 4) % 2 +
       (m / 8) % 2 + (m / 16) % 2 + (m / 32) % 2) % 2 == 1)) = true)
    (hMaskQ : ∀ x ∈ Q, vecMaskSix x = 63 ∧ vecTwosSix x % 2 = par)
    (hTriples :
      (let M := 63 :: L
       M.all (fun a => M.all (fun b => M.all (fun c =>
         !(validMaskTripleSix a b c) ||
         (a == b && b == c) ||
         (a == 63 && b == 63 && c != 63) ||
         (a == 63 && c == 63 && b != 63) ||
         (b == 63 && c == 63 && a != 63))))) = true) :
    IsCapSet (P ∪ Q) := by
  intro x hx y hy z hz hsum
  have memM : ∀ {u}, u ∈ P ∪ Q → vecMaskSix u ∈ (63 :: L) := by
    intro u hu
    rcases Finset.mem_union.mp hu with huP | huQ
    · exact List.mem_cons_of_mem 63 (hMaskP u huP)
    · rw [(hMaskQ u huQ).1]; exact List.mem_cons_self
  have hval := vecMaskSix_valid_of_zero_sum hsum
  dsimp only at hTriples
  rw [List.all_eq_true] at hTriples
  have h1 := hTriples _ (memM hx)
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (memM hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 _ (memM hz)
  simp only [hval, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h3
  rcases h3 with ((⟨hxy, hyz⟩ | ⟨⟨hx63, hy63⟩, hz_ne⟩) | ⟨⟨hx63, hz63⟩, hy_ne⟩) |
      ⟨⟨hy63, hz63⟩, hx_ne⟩
  · exact eq_of_same_vecMaskSix_zero_sum hsum hxy hyz
  · exfalso
    have hxQ : x ∈ Q := by
      rcases Finset.mem_union.mp hx with hxP | hxQ
      · exfalso; have := weight_odd_of_mem_maskList (hMaskP x hxP) hOddL
        have b0 := nzBit_le_one (x 0); have b1 := nzBit_le_one (x 1); have b2 := nzBit_le_one (x 2)
        have b3 := nzBit_le_one (x 3); have b4 := nzBit_le_one (x 4); have b5 := nzBit_le_one (x 5)
        dsimp [vecMaskSix, vecWeightSix] at hx63 this; omega
      · exact hxQ
    have hyQ : y ∈ Q := by
      rcases Finset.mem_union.mp hy with hyP | hyQ
      · exfalso; have := weight_odd_of_mem_maskList (hMaskP y hyP) hOddL
        have b0 := nzBit_le_one (y 0); have b1 := nzBit_le_one (y 1); have b2 := nzBit_le_one (y 2)
        have b3 := nzBit_le_one (y 3); have b4 := nzBit_le_one (y 4); have b5 := nzBit_le_one (y 5)
        dsimp [vecMaskSix, vecWeightSix] at hy63 this; omega
      · exact hyQ
    have hzP : z ∈ P := by
      rcases Finset.mem_union.mp hz with hzP | hzQ
      · exact hzP
      · exact (hz_ne (hMaskQ z hzQ).1).elim
    have hne := twos_parity_ne_of_two_fullCube_oddWeight hsum hx63 hy63
      (weight_odd_of_mem_maskList (hMaskP z hzP) hOddL)
    exact hne ((hMaskQ x hxQ).2.trans (hMaskQ y hyQ).2.symm)
  · exfalso
    have hxQ : x ∈ Q := by
      rcases Finset.mem_union.mp hx with hxP | hxQ
      · exfalso; have := weight_odd_of_mem_maskList (hMaskP x hxP) hOddL
        have b0 := nzBit_le_one (x 0); have b1 := nzBit_le_one (x 1); have b2 := nzBit_le_one (x 2)
        have b3 := nzBit_le_one (x 3); have b4 := nzBit_le_one (x 4); have b5 := nzBit_le_one (x 5)
        dsimp [vecMaskSix, vecWeightSix] at hx63 this; omega
      · exact hxQ
    have hzQ : z ∈ Q := by
      rcases Finset.mem_union.mp hz with hzP | hzQ
      · exfalso; have := weight_odd_of_mem_maskList (hMaskP z hzP) hOddL
        have b0 := nzBit_le_one (z 0); have b1 := nzBit_le_one (z 1); have b2 := nzBit_le_one (z 2)
        have b3 := nzBit_le_one (z 3); have b4 := nzBit_le_one (z 4); have b5 := nzBit_le_one (z 5)
        dsimp [vecMaskSix, vecWeightSix] at hz63 this; omega
      · exact hzQ
    have hyP : y ∈ P := by
      rcases Finset.mem_union.mp hy with hyP | hyQ
      · exact hyP
      · exact (hy_ne (hMaskQ y hyQ).1).elim
    have hsum' : x + z + y = 0 := by
      funext i
      have hi : x i + y i + z i = 0 := congrFun hsum i
      change x i + z i + y i = 0
      calc
        x i + z i + y i = x i + y i + z i := by ring
        _ = 0 := hi
    have hne := twos_parity_ne_of_two_fullCube_oddWeight hsum' hx63 hz63
      (weight_odd_of_mem_maskList (hMaskP y hyP) hOddL)
    exact hne ((hMaskQ x hxQ).2.trans (hMaskQ z hzQ).2.symm)
  · exfalso
    have hyQ : y ∈ Q := by
      rcases Finset.mem_union.mp hy with hyP | hyQ
      · exfalso; have := weight_odd_of_mem_maskList (hMaskP y hyP) hOddL
        have b0 := nzBit_le_one (y 0); have b1 := nzBit_le_one (y 1); have b2 := nzBit_le_one (y 2)
        have b3 := nzBit_le_one (y 3); have b4 := nzBit_le_one (y 4); have b5 := nzBit_le_one (y 5)
        dsimp [vecMaskSix, vecWeightSix] at hy63 this; omega
      · exact hyQ
    have hzQ : z ∈ Q := by
      rcases Finset.mem_union.mp hz with hzP | hzQ
      · exfalso; have := weight_odd_of_mem_maskList (hMaskP z hzP) hOddL
        have b0 := nzBit_le_one (z 0); have b1 := nzBit_le_one (z 1); have b2 := nzBit_le_one (z 2)
        have b3 := nzBit_le_one (z 3); have b4 := nzBit_le_one (z 4); have b5 := nzBit_le_one (z 5)
        dsimp [vecMaskSix, vecWeightSix] at hz63 this; omega
      · exact hzQ
    have hxP : x ∈ P := by
      rcases Finset.mem_union.mp hx with hxP | hxQ
      · exact hxP
      · exact (hx_ne (hMaskQ x hxQ).1).elim
    have hsum' : y + z + x = 0 := by
      funext i
      have hi : x i + y i + z i = 0 := congrFun hsum i
      change y i + z i + x i = 0
      calc
        y i + z i + x i = x i + y i + z i := by ring
        _ = 0 := hi
    have hne := twos_parity_ne_of_two_fullCube_oddWeight hsum' hy63 hz63
      (weight_odd_of_mem_maskList (hMaskP x hxP) hOddL)
    exact hne ((hMaskQ y hyQ).2.trans (hMaskQ z hzQ).2.symm)

/-- `(hillSparseSet, evenCubeSet, oddCubeSet)` is a pairwise-cap triple in `AG(6, 3)` of
sizes `(80, 32, 32)`. -/
theorem hill_isPairwiseCapTriple :
    IsPairwiseCapTriple hillSparseSet evenCubeSet oddCubeSet := by
  refine ⟨disjoint_liftSix (by decide), disjoint_liftSix (by decide),
    disjoint_liftSix (by decide), ?_, ?_, ?_⟩
  · exact sparse_plus_halfCube_isCapSet
      (fun _ => mem_hillMaskList_of_hillSparse) (by decide)
      (fun _ => mask_and_parity_of_evenCube) (by decide)
  · exact sparse_plus_halfCube_isCapSet
      (fun _ => mem_hillMaskList_of_hillSparse) (by decide)
      (fun _ => mask_and_parity_of_oddCube) (by decide)
  · intro x hx y hy z hz hsum
    have get63 : ∀ {u}, u ∈ evenCubeSet ∪ oddCubeSet → vecMaskSix u = 63 := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (mask_and_parity_of_evenCube h1).1
      · exact (mask_and_parity_of_oddCube h2).1
    exact eq_of_same_vecMaskSix_zero_sum hsum
      ((get63 hx).trans (get63 hy).symm) ((get63 hy).trans (get63 hz).symm)

theorem hillCap_isCapSet : IsCapSet hillCap :=
  hill_isPairwiseCapTriple.cap_zero_one

theorem card_hillCap : hillCap.card = 112 := by
  rw [hillCap, Finset.card_union_of_disjoint hill_isPairwiseCapTriple.disjoint_zero_one,
    card_hillSparseSet, card_evenCubeSet]

theorem hillComp_isPairwiseCapTriple :
    IsPairwiseCapTriple hillCompSparseSet evenCubeSet oddCubeSet := by
  refine ⟨disjoint_liftSix (by decide), disjoint_liftSix (by decide),
    disjoint_liftSix (by decide), ?_, ?_, ?_⟩
  · exact sparse_plus_halfCube_isCapSet
      (fun _ => mem_hillCompMaskList_of_hillCompSparse) (by decide)
      (fun _ => mask_and_parity_of_evenCube) (by decide)
  · exact sparse_plus_halfCube_isCapSet
      (fun _ => mem_hillCompMaskList_of_hillCompSparse) (by decide)
      (fun _ => mask_and_parity_of_oddCube) (by decide)
  · exact hill_isPairwiseCapTriple.cap_one_two

theorem hillCompCap_isCapSet : IsCapSet hillCompCap :=
  hillComp_isPairwiseCapTriple.cap_zero_one

theorem card_hillCompCap : hillCompCap.card = 112 := by
  rw [hillCompCap, Finset.card_union_of_disjoint hillComp_isPairwiseCapTriple.disjoint_zero_one,
    card_hillCompSparseSet, card_evenCubeSet]

theorem axisCapSix_isCapSet : IsCapSet axisCapSix := by
  intro x hx y hy z hz hsum
  have hTriples :
      (axisMaskList.all (fun a => axisMaskList.all (fun b => axisMaskList.all (fun c =>
        !(validMaskTripleSix a b c) || (a == b && b == c))))) = true := by decide
  have hval := vecMaskSix_valid_of_zero_sum hsum
  rw [List.all_eq_true] at hTriples
  have h1 := hTriples _ (mem_axisMaskList_of_axisCapSix hx)
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (mem_axisMaskList_of_axisCapSix hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 _ (mem_axisMaskList_of_axisCapSix hz)
  simp only [hval, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
  exact eq_of_same_vecMaskSix_zero_sum hsum h3.1 h3.2

lemma hill_partner_axis_avoid_helper
    {Q : Finset (TernarySpace 6)} {par : ℕ}
    (hMaskQ : ∀ x ∈ Q, vecMaskSix x = 63 ∧ vecTwosSix x % 2 = par) :
    ∀ a ∈ hillSparseSet ∪ Q, ∀ b ∈ hillCompSparseSet ∪ Q, ∀ c ∈ axisCapSix,
      a + b + c ≠ 0 := by
  intro a ha b hb c hc hsum
  have hTriples :
      (let M₁ := 63 :: hillMaskList
       let M₂ := 63 :: hillCompMaskList
       M₁.all (fun m₁ => M₂.all (fun m₂ => axisMaskList.all (fun m₃ =>
         !(validMaskTripleSix m₁ m₂ m₃) || (m₁ == 63 && m₂ == 63))))) = true := by decide
  have mem1 : vecMaskSix a ∈ (63 :: hillMaskList) := by
    rcases Finset.mem_union.mp ha with hP | hQ
    · exact List.mem_cons_of_mem 63 (mem_hillMaskList_of_hillSparse hP)
    · rw [(hMaskQ a hQ).1]; exact List.mem_cons_self
  have mem2 : vecMaskSix b ∈ (63 :: hillCompMaskList) := by
    rcases Finset.mem_union.mp hb with hP | hQ
    · exact List.mem_cons_of_mem 63 (mem_hillCompMaskList_of_hillCompSparse hP)
    · rw [(hMaskQ b hQ).1]; exact List.mem_cons_self
  have hval := vecMaskSix_valid_of_zero_sum hsum
  dsimp only at hTriples
  rw [List.all_eq_true] at hTriples
  have h1 := hTriples _ mem1
  rw [List.all_eq_true] at h1
  have h2 := h1 _ mem2
  rw [List.all_eq_true] at h2
  have h3 := h2 _ (mem_axisMaskList_of_axisCapSix hc)
  simp only [hval, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
  rcases h3 with ⟨ha63, hb63⟩
  have haQ : a ∈ Q := by
    rcases Finset.mem_union.mp ha with hP | hQ
    · exfalso; have := weight_odd_of_mem_maskList (mem_hillMaskList_of_hillSparse hP) (by decide)
      have b0 := nzBit_le_one (a 0); have b1 := nzBit_le_one (a 1); have b2 := nzBit_le_one (a 2)
      have b3 := nzBit_le_one (a 3); have b4 := nzBit_le_one (a 4); have b5 := nzBit_le_one (a 5)
      dsimp [vecMaskSix, vecWeightSix] at ha63 this; omega
    · exact hQ
  have hbQ : b ∈ Q := by
    rcases Finset.mem_union.mp hb with hP | hQ
    · exfalso; have := weight_odd_of_mem_maskList (mem_hillCompMaskList_of_hillCompSparse hP)
        (by decide)
      have b0 := nzBit_le_one (b 0); have b1 := nzBit_le_one (b 1); have b2 := nzBit_le_one (b 2)
      have b3 := nzBit_le_one (b 3); have b4 := nzBit_le_one (b 4); have b5 := nzBit_le_one (b 5)
      dsimp [vecMaskSix, vecWeightSix] at hb63 this; omega
    · exact hQ
  have hne := twos_parity_ne_of_two_fullCube_oddWeight hsum ha63 hb63
    (weight_odd_of_mem_maskList (mem_axisMaskList_of_axisCapSix hc) (by decide))
  exact hne ((hMaskQ a haQ).2.trans (hMaskQ b hbQ).2.symm)

/-- Edel's Lemma 7 cross-layer avoidance: no `a ∈ H`, `b ∈ H'`, `c ∈ E₆` satisfy `a + b + c = 0`. -/
theorem hill_comp_axis_avoid_zero_sum :
    ∀ a ∈ hillCap, ∀ b ∈ hillCompCap, ∀ c ∈ axisCapSix, a + b + c ≠ 0 :=
  hill_partner_axis_avoid_helper (fun _ => mask_and_parity_of_evenCube)

/-- Odd-parity partner avoidance: no `a ∈ P ∪ Q₋₁`, `b ∈ P' ∪ Q₋₁`, `c ∈ E₆` sum to `0`. -/
theorem hillOdd_compOdd_axis_avoid_zero_sum :
    ∀ a ∈ hillSparseSet ∪ oddCubeSet,
      ∀ b ∈ hillCompSparseSet ∪ oddCubeSet,
        ∀ c ∈ axisCapSix, a + b + c ≠ 0 :=
  hill_partner_axis_avoid_helper (fun _ => mask_and_parity_of_oddCube)

/-- Six-dimensional weight barrier: two weight-`1` vectors in `E_6` cannot cancel a vector of
weight `≥ 3` in `H ∪ H'`. -/
theorem axis_axis_hill_avoid_zero_sum :
    ∀ u ∈ axisCapSix, ∀ v ∈ axisCapSix, ∀ a ∈ hillCap ∪ hillCompCap, u + v + a ≠ 0 := by
  intro u hu v hv a ha hsum
  have hTriples :
      (let M := 63 :: (hillMaskList ++ hillCompMaskList)
       axisMaskList.all (fun m₁ => axisMaskList.all (fun m₂ => M.all (fun m₃ =>
         !(validMaskTripleSix m₁ m₂ m₃))))) = true := by decide
  have memA : vecMaskSix a ∈ (63 :: (hillMaskList ++ hillCompMaskList)) := by
    rcases Finset.mem_union.mp ha with hH | hHc
    · rcases Finset.mem_union.mp hH with hP | hQ
      · exact List.mem_cons_of_mem 63 (List.mem_append_left _ (mem_hillMaskList_of_hillSparse hP))
      · rw [(mask_and_parity_of_evenCube hQ).1]; exact List.mem_cons_self
    · rcases Finset.mem_union.mp hHc with hP | hQ
      · exact List.mem_cons_of_mem 63 (List.mem_append_right _
          (mem_hillCompMaskList_of_hillCompSparse hP))
      · rw [(mask_and_parity_of_evenCube hQ).1]; exact List.mem_cons_self
  have hval := vecMaskSix_valid_of_zero_sum hsum
  dsimp only at hTriples
  rw [List.all_eq_true] at hTriples
  have h1 := hTriples _ (mem_axisMaskList_of_axisCapSix hu)
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (mem_axisMaskList_of_axisCapSix hv)
  rw [List.all_eq_true] at h2
  have h3 := h2 _ memA
  rw [hval] at h3
  cases h3

/-! ## Certified Noncentral Sections in `AG(6, 3)` -/

/-- Noncentral functional `α₁(x) = x 2 + x 3 + x 4 + 2 = 0` (`x₂ + x₃ + x₄ = 1`). -/
def hillAlphaOne (x : TernarySpace 6) : ZMod 3 :=
  x 2 + x 3 + x 4 + 2

/-- Second noncentral functional `α₂(x) = x 1 + x 4 + x 5 + 2 = 0` (`x₁ + x₄ + x₅ = 1`). -/
def hillAlphaTwo (x : TernarySpace 6) : ZMod 3 :=
  x 1 + x 4 + x 5 + 2

/-- All-coordinates noncentral functional `α_all(x) = ∑ i, x i + 2 = 0` (`∑ x_i = 1`). -/
def hillAlphaAll (x : TernarySpace 6) : ZMod 3 :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + 2

def filtAlphaOneCode (c : Fin 729) : Bool :=
  (digitSix c.val 2 + digitSix c.val 3 + digitSix c.val 4) % 3 == 1

def filtAlphaTwoCode (c : Fin 729) : Bool :=
  (digitSix c.val 1 + digitSix c.val 4 + digitSix c.val 5) % 3 == 1

def filtAlphaAllCode (c : Fin 729) : Bool :=
  (digitSix c.val 0 + digitSix c.val 1 + digitSix c.val 2 +
   digitSix c.val 3 + digitSix c.val 4 + digitSix c.val 5) % 3 == 1

lemma alphaOne_iff_filtCode (x : TernarySpace 6) :
    hillAlphaOne x = 0 ↔ filtAlphaOneCode (encodeSix x) = true := by
  have hEq : ∀ a b c : ZMod 3,
      (a + b + c + 2 = 0) ↔ ((a.val + b.val + c.val) % 3 == 1) = true := by decide
  rw [hillAlphaOne, hEq]
  dsimp [filtAlphaOneCode, encodeSix]
  rw [digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 2,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 3,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 4]

lemma alphaTwo_iff_filtCode (x : TernarySpace 6) :
    hillAlphaTwo x = 0 ↔ filtAlphaTwoCode (encodeSix x) = true := by
  have hEq : ∀ a b c : ZMod 3,
      (a + b + c + 2 = 0) ↔ ((a.val + b.val + c.val) % 3 == 1) = true := by decide
  rw [hillAlphaTwo, hEq]
  dsimp [filtAlphaTwoCode, encodeSix]
  rw [digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 1,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 4,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 5]

lemma alphaAll_iff_filtCode (x : TernarySpace 6) :
    hillAlphaAll x = 0 ↔ filtAlphaAllCode (encodeSix x) = true := by
  have hEq : ∀ a b c d e f : ZMod 3,
      (a + b + c + d + e + f + 2 = 0) ↔
        ((a.val + b.val + c.val + d.val + e.val + f.val) % 3 == 1) = true := by decide
  rw [hillAlphaAll, hEq]
  dsimp [filtAlphaAllCode, encodeSix]
  rw [digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 0,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 1,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 2,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 3,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 4,
      digitSix_packSix _ (fun j => ZMod.val_lt (x j)) 5]

theorem card_hillSparseSet_alphaOne :
    (hillSparseSet.filter (fun x => hillAlphaOne x = 0)).card = 33 := by
  simp only [alphaOne_iff_filtCode, hillSparseSet, card_filter_liftSix]; decide

theorem card_evenCubeSet_alphaOne :
    (evenCubeSet.filter (fun x => hillAlphaOne x = 0)).card = 12 := by
  simp only [alphaOne_iff_filtCode, evenCubeSet, card_filter_liftSix]; decide

theorem card_oddCubeSet_alphaOne :
    (oddCubeSet.filter (fun x => hillAlphaOne x = 0)).card = 12 := by
  simp only [alphaOne_iff_filtCode, oddCubeSet, card_filter_liftSix]; decide

theorem card_hillCap_alphaOne :
    (hillCap.filter (fun x => hillAlphaOne x = 0)).card = 45 := by
  have hU : hillCap = liftSix (fun c => predHillSparse c || predEvenCube c) := union_liftSix _ _
  simp only [hU, alphaOne_iff_filtCode, card_filter_liftSix]; decide

theorem card_hillCap_alphaTwo :
    (hillCap.filter (fun x => hillAlphaTwo x = 0)).card = 45 := by
  have hU : hillCap = liftSix (fun c => predHillSparse c || predEvenCube c) := union_liftSix _ _
  simp only [hU, alphaTwo_iff_filtCode, card_filter_liftSix]; decide

/-- Two noncentral `45`-sections of `hillCap` meet in an `18`-point affine codimension-`2` flat! -/
theorem card_hillCap_doubleNoncentral :
    (hillCap.filter (fun x => hillAlphaOne x = 0 ∧ hillAlphaTwo x = 0)).card = 18 := by
  have hU : hillCap = liftSix (fun c => predHillSparse c || predEvenCube c) := union_liftSix _ _
  let bothCode : Fin 729 → Bool := fun c => filtAlphaOneCode c && filtAlphaTwoCode c
  have hFilt :
      hillCap.filter (fun x => hillAlphaOne x = 0 ∧ hillAlphaTwo x = 0) =
        (liftSix (fun c => predHillSparse c || predEvenCube c)).filter
          (fun x => bothCode (encodeSix x) = true) := by
    rw [hU]
    ext x
    simp [bothCode, alphaOne_iff_filtCode, alphaTwo_iff_filtCode, Bool.and_eq_true]
  rw [hFilt, card_filter_liftSix]; decide

theorem card_hillCap_alphaAll :
    (hillCap.filter (fun x => hillAlphaAll x = 0)).card = 45 := by
  have hU : hillCap = liftSix (fun c => predHillSparse c || predEvenCube c) := union_liftSix _ _
  simp only [hU, alphaAll_iff_filtCode, card_filter_liftSix]; decide

theorem card_hillCompCap_alphaAll :
    (hillCompCap.filter (fun x => hillAlphaAll x = 0)).card = 45 := by
  have hU : hillCompCap = liftSix (fun c => predHillCompSparse c || predEvenCube c) :=
    union_liftSix _ _
  simp only [hU, alphaAll_iff_filtCode, card_filter_liftSix]; decide

theorem card_axisCapSix_alphaAll :
    (axisCapSix.filter (fun x => hillAlphaAll x = 0)).card = 6 := by
  simp only [axisCapSix, alphaAll_iff_filtCode, card_filter_liftSix]; decide

/-! ## Seven-Dimensional Calderbank–Fishburn `236`-Cap and `(172, 64, 64)` Pairwise-Cap Triple -/

/-- `172`-point sparse-plus-axis core `A₀^(7) ⊆ AG(7, 3)`. -/
def calderbankTripleZero : Finset (TernarySpace 7) :=
  threeLayerSet hillSparseSet axisCapSix hillCompSparseSet

/-- `64`-point even-parity two-layer cube `A₁^(7) ⊆ AG(7, 3)`. -/
def calderbankTripleOne : Finset (TernarySpace 7) :=
  threeLayerSet evenCubeSet ∅ evenCubeSet

/-- `64`-point odd-parity two-layer cube `A₂^(7) ⊆ AG(7, 3)`. -/
def calderbankTripleTwo : Finset (TernarySpace 7) :=
  threeLayerSet oddCubeSet ∅ oddCubeSet

/-- The classical Calderbank–Fishburn `236`-cap `K_{236} ⊆ AG(7, 3)`. -/
def calderbankFishburnCap : Finset (TernarySpace 7) :=
  threeLayerSet hillCap axisCapSix hillCompCap

theorem card_calderbankTripleZero : calderbankTripleZero.card = 172 := by
  rw [calderbankTripleZero, card_threeLayerSet, card_hillSparseSet, card_axisCapSix,
    card_hillCompSparseSet]

theorem card_calderbankTripleOne : calderbankTripleOne.card = 64 := by
  rw [calderbankTripleOne, card_threeLayerSet, card_evenCubeSet]
  rfl

theorem card_calderbankTripleTwo : calderbankTripleTwo.card = 64 := by
  rw [calderbankTripleTwo, card_threeLayerSet, card_oddCubeSet]
  rfl

theorem card_calderbankFishburnCap : calderbankFishburnCap.card = 236 := by
  rw [calderbankFishburnCap, card_threeLayerSet, card_hillCap, card_axisCapSix, card_hillCompCap]

lemma concatSet_union_left {m r : ℕ} (U₁ U₂ : Finset (TernarySpace m))
    (V : Finset (TernarySpace r)) :
    concatSet (U₁ ∪ U₂) V = concatSet U₁ V ∪ concatSet U₂ V := by
  ext w
  simp only [Finset.mem_union, mem_concatSet]
  constructor
  · rintro ⟨u, hu₁ | hu₂, v, hv, rfl⟩
    · exact Or.inl ⟨u, hu₁, v, hv, rfl⟩
    · exact Or.inr ⟨u, hu₂, v, hv, rfl⟩
  · rintro (⟨u, hu₁, v, hv, rfl⟩ | ⟨u, hu₂, v, hv, rfl⟩)
    · exact ⟨u, Or.inl hu₁, v, hv, rfl⟩
    · exact ⟨u, Or.inr hu₂, v, hv, rfl⟩

lemma concatSet_empty_left {m r : ℕ} (V : Finset (TernarySpace r)) :
    concatSet (∅ : Finset (TernarySpace m)) V = ∅ := by
  ext w
  simp [mem_concatSet]

lemma threeLayerSet_union {m : ℕ} (A₁ B₁ C₁ A₂ B₂ C₂ : Finset (TernarySpace m)) :
    threeLayerSet A₁ B₁ C₁ ∪ threeLayerSet A₂ B₂ C₂ =
      threeLayerSet (A₁ ∪ A₂) (B₁ ∪ B₂) (C₁ ∪ C₂) := by
  ext w
  simp only [threeLayerSet, concatSet_union_left, Finset.mem_union]
  tauto

lemma disjoint_threeLayerSet {m : ℕ}
    {A₁ B₁ C₁ A₂ B₂ C₂ : Finset (TernarySpace m)}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hC : Disjoint C₁ C₂) :
    Disjoint (threeLayerSet A₁ B₁ C₁) (threeLayerSet A₂ B₂ C₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  simp only [threeLayerSet, Finset.mem_union, mem_concatSet, Finset.mem_singleton] at hw₁ hw₂
  rcases hw₁ with (⟨u₁, hu₁, _, rfl, rfl⟩ | ⟨u₁, hu₁, _, rfl, rfl⟩) | ⟨u₁, hu₁, _, rfl, rfl⟩ <;>
  rcases hw₂ with (⟨u₂, hu₂, _, rfl, hEq⟩ | ⟨u₂, hu₂, _, rfl, hEq⟩) | ⟨u₂, hu₂, _, rfl, hEq⟩
  · have hu : u₂ = u₁ := by simpa using congrArg leftProj hEq
    rw [hu] at hu₂; exact Finset.disjoint_left.mp hA hu₁ hu₂
  · have ht : (0 : ZMod 3) = 1 := by simpa [scalarVec] using congrFun (congrArg rightProj hEq) 0
    exact absurd ht (by decide)
  · have ht : (2 : ZMod 3) = 1 := by simpa [scalarVec] using congrFun (congrArg rightProj hEq) 0
    exact absurd ht (by decide)
  · have ht : (1 : ZMod 3) = 0 := by simpa [scalarVec] using congrFun (congrArg rightProj hEq) 0
    exact absurd ht (by decide)
  · have hu : u₂ = u₁ := by simpa using congrArg leftProj hEq
    rw [hu] at hu₂; exact Finset.disjoint_left.mp hB hu₁ hu₂
  · have ht : (2 : ZMod 3) = 0 := by simpa [scalarVec] using congrFun (congrArg rightProj hEq) 0
    exact absurd ht (by decide)
  · have ht : (1 : ZMod 3) = 2 := by simpa [scalarVec] using congrFun (congrArg rightProj hEq) 0
    exact absurd ht (by decide)
  · have ht : (0 : ZMod 3) = 2 := by simpa [scalarVec] using congrFun (congrArg rightProj hEq) 0
    exact absurd ht (by decide)
  · have hu : u₂ = u₁ := by simpa using congrArg leftProj hEq
    rw [hu] at hu₂; exact Finset.disjoint_left.mp hC hu₁ hu₂

theorem calderbankFishburnCap_isCapSet : IsCapSet calderbankFishburnCap :=
  threeLayerCap_isCapSet hillCap_isCapSet axisCapSix_isCapSet hillCompCap_isCapSet
    hill_comp_axis_avoid_zero_sum

/-- **Seven-Dimensional Calderbank–Fishburn Pairwise-Cap Triple Theorem**:
`(calderbankTripleZero, calderbankTripleOne, calderbankTripleTwo)` is a pairwise-cap triple in
`AG(7, 3)` of sizes `(172, 64, 64)`. -/
theorem calderbank_isPairwiseCapTriple :
    IsPairwiseCapTriple calderbankTripleZero calderbankTripleOne calderbankTripleTwo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact disjoint_threeLayerSet
      hill_isPairwiseCapTriple.disjoint_zero_one
      (Finset.disjoint_empty_right _)
      hillComp_isPairwiseCapTriple.disjoint_zero_one
  · exact disjoint_threeLayerSet
      hill_isPairwiseCapTriple.disjoint_zero_two
      (Finset.disjoint_empty_right _)
      hillComp_isPairwiseCapTriple.disjoint_zero_two
  · exact disjoint_threeLayerSet
      hill_isPairwiseCapTriple.disjoint_one_two
      (Finset.disjoint_empty_right _)
      hill_isPairwiseCapTriple.disjoint_one_two
  · rw [calderbankTripleZero, calderbankTripleOne, threeLayerSet_union, Finset.union_empty]
    exact calderbankFishburnCap_isCapSet
  · rw [calderbankTripleZero, calderbankTripleTwo, threeLayerSet_union, Finset.union_empty]
    exact threeLayerCap_isCapSet
      hill_isPairwiseCapTriple.cap_zero_two
      axisCapSix_isCapSet
      hillComp_isPairwiseCapTriple.cap_zero_two
      hillOdd_compOdd_axis_avoid_zero_sum
  · rw [calderbankTripleOne, calderbankTripleTwo, threeLayerSet_union, Finset.union_empty]
    exact threeLayerCap_isCapSet
      hill_isPairwiseCapTriple.cap_one_two
      (by intro x hx; simp at hx)
      hill_isPairwiseCapTriple.cap_one_two
      (by intro _ _ _ _ c hc; simp at hc)

/-- Filtering `threeLayerSet U_pos U_zero U_neg` by top-coordinate `w 6 = 1` isolates `U_pos`! -/
lemma card_filter_topLayer_one {m : ℕ} (U_pos U_zero U_neg : Finset (TernarySpace m)) :
    ((threeLayerSet U_pos U_zero U_neg).filter
      (fun w => rightProj (m := m) (r := 1) w 0 = 1)).card = U_pos.card := by
  have hEq :
      (threeLayerSet U_pos U_zero U_neg).filter
        (fun w => rightProj (m := m) (r := 1) w 0 = 1) =
      concatSet U_pos {scalarVec 1} := by
    ext w
    simp only [threeLayerSet, Finset.mem_filter, Finset.mem_union, mem_concatSet,
      Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨u, hu, _, rfl, rfl⟩ | ⟨u, hu, _, rfl, rfl⟩) | ⟨u, hu, _, rfl, rfl⟩, h1⟩
      · exact ⟨u, hu, scalarVec 1, rfl, rfl⟩
      · simp [scalarVec] at h1
      · have : (2 : ZMod 3) ≠ 1 := by decide
        simp [scalarVec] at h1
        exact (this h1).elim
    · rintro ⟨u, hu, _, rfl, rfl⟩
      exact ⟨Or.inl (Or.inl ⟨u, hu, scalarVec 1, rfl, rfl⟩), by simp [scalarVec]⟩
  rw [hEq, card_concatSet, card_singleton_scalarVec, mul_one]

theorem card_calderbankTripleZero_topOne :
    (calderbankTripleZero.filter (fun w => w 6 = 1)).card = 80 := by
  have h := card_filter_topLayer_one hillSparseSet axisCapSix hillCompSparseSet
  rw [card_hillSparseSet] at h
  exact h

theorem card_calderbankTripleOne_topOne :
    (calderbankTripleOne.filter (fun w => w 6 = 1)).card = 32 := by
  have h := card_filter_topLayer_one evenCubeSet ∅ evenCubeSet
  rw [card_evenCubeSet] at h
  exact h

theorem card_calderbankTripleTwo_topOne :
    (calderbankTripleTwo.filter (fun w => w 6 = 1)).card = 32 := by
  have h := card_filter_topLayer_one oddCubeSet ∅ oddCubeSet
  rw [card_oddCubeSet] at h
  exact h

theorem card_calderbankFishburnCap_topOne :
    (calderbankFishburnCap.filter (fun w => w 6 = 1)).card = 112 := by
  have h := card_filter_topLayer_one hillCap axisCapSix hillCompCap
  rw [card_hillCap] at h
  exact h

end TruthMines.AffineCapSetBounds
