import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Solymosi's Asymmetric Multiplicative-Energy Inequality and `4/3` Sum-Product Bounds over Number Fields

This module establishes unconditional sum-product and multiplicative-energy bounds directly
accompanying Levent Alpöge's `ErdosSzemeredi.lean` (`SumProductWith`, `ThreeSets`, `ManyFoldWith`),
formalizing J. Solymosi's ray-sumset method (*Adv. Math.* 222 (2009), 402–408) in asymmetric
two-set form over arbitrary strict linearly ordered fields and transferring it unconditionally to
all real-embeddable number fields (including `ℚ`, all totally real number fields, and every
number field of odd degree `[K : ℚ]`):

1. **Additive & Multiplicative Energy Identities and Cauchy–Schwarz Fiber Bounds
   (`mulEnergy`, `addEnergy`, `sq_card_mul_le_card_mul_mulEnergy`,
   `sq_card_mul_le_card_add_mul_addEnergy`)**:
   Expresses `mulEnergy A C` and `addEnergy A B` as sums of squared representation multiplicities
   over `A * C` and `A + B`, proving `(A.card * C.card) ^ 2 ≤ (A * C).card * mulEnergy A C` and
   `(A.card * B.card) ^ 2 ≤ (A + B).card * addEnergy A B`.
2. **Exact Asymmetric Ray-Slope Swap Identity (`mulEnergy_eq_sum_sq_raySlice`)**:
   For `0 ∉ A` in any field `F`, the coordinate swap
   `((a₁, c₁), (a₂, c₂)) ↦ ((a₂, c₁), (a₁, c₂))` identifies `a₁ * c₁ = a₂ * c₂` with equal ray
   slope `c₁ / a₂ = c₂ / a₁`, yielding `mulEnergy A C = ∑ m ∈ slopeSet A C, (raySlice A C m).card ^ 2`.
3. **Consecutive Ray-Sumset Disjointness & Tight Positive-Cone Multiplicative-Energy Bound
   (`positive_cone_mulEnergy_le_sumset_mul`)**:
   Over any strict linearly ordered field `F`, for nonempty `A, C ⊆ F_{>0}`, consecutive sorted
   ray slices `raySlice A C m_i + raySlice A C m_{i+1}` inject with cardinality
   `#L_{m_i} * #L_{m_{i+1}}` into pairwise disjoint open angular sectors inside
   `(A + A) ×ˢ (C + C)`. Dyadic shell summation yields
   `mulEnergy A C ≤ (8 * Nat.log 2 (min A.card C.card) + 1) * ((A + A).card * (C + C).card)`
   (tight with equality `1 = 1` when `#A = #C = 1`).
4. **All-Sign Ordered-Field & Number-Field `4/3` Sum-Product Theorems
   (`orderedField_asymmetric_sum_product_bound`, `orderedField_solymosi_four_thirds_bound`,
   `odd_finrank_numberField_solymosi_four_thirds_bound`,
   `totallyReal_numberField_solymosi_four_thirds_bound`)**:
   Dominant-sign quadrant extraction proves for all nonempty zero-free `A, C` in any strict
   linearly ordered field (and any field admitting a ring homomorphism into `ℝ`, including every
   odd-degree number field and every totally real number field):
   `(A.card * C.card) ^ 2 ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1) * (A + A).card * (C + C).card * (A * C).card`,
   and in particular `A.card ^ 4 ≤ 16 * (8 * Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card`.

## Attribution
The positive-cone ray-sumset multiplicative-energy method is due to József Solymosi,
*Bounding multiplicative energy by the sumset*, Adv. Math. 222 (2009), 402–408
(`doi:10.1016/j.aim.2009.04.006`).
-/

set_option autoImplicit false

namespace TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers

open scoped Finset Pointwise BigOperators

/-! ## Section 1: Disjoint-Union Helpers, Energies, and Cauchy–Schwarz Bounds -/

/-- Exact disjoint-biUnion cardinality formula over `Finset`, avoiding `Set` coercion diamonds. -/
lemma card_biUnion_eq_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (f : ι → Finset α)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    (I.biUnion f).card = ∑ i ∈ I, (f i).card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hd : Disjoint (f a) (s.biUnion f) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
      rw [Finset.card_union_of_disjoint hd,
        ih (fun i hi j hj hij =>
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Exact disjoint-biUnion sum formula over `Finset`, avoiding `Set` coercion diamonds. -/
lemma sum_biUnion_eq_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (f : ι → Finset α) (g : α → ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    ∑ x ∈ I.biUnion f, g x = ∑ i ∈ I, ∑ x ∈ f i, g x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hd : Disjoint (f a) (s.biUnion f) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
      rw [Finset.sum_union hd,
        ih (fun i hi j hj hij =>
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Generic fiber-partition cardinality identity `T.card = ∑ b ∈ S, #(T.filter (g · = b))`. -/
lemma card_eq_sum_card_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (S : Finset β) (g : α → β) (hg : ∀ x ∈ T, g x ∈ S) :
    T.card = ∑ b ∈ S, (T.filter fun x => g x = b).card := by
  have hpart : T = S.biUnion (fun b => T.filter fun x => g x = b) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx => ⟨g x, hg x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  conv_lhs => rw [hpart]
  refine card_biUnion_eq_sum S _ fun b₁ _ b₂ _ hbne => ?_
  refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
  simp only [Finset.mem_filter] at h₁ h₂
  exact hbne (h₁.2.symm.trans h₂.2)

/-- Generic squared-fiber diagonal identity
`#{(x, y) ∈ T × T : g x = g y} = ∑ b ∈ S, #(T.filter (g · = b)) ^ 2`. -/
lemma card_diag_eq_sum_sq_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (S : Finset β) (g : α → β) (hg : ∀ x ∈ T, g x ∈ S) :
    ((T ×ˢ T).filter fun q => g q.1 = g q.2).card =
      ∑ b ∈ S, (T.filter fun x => g x = b).card ^ 2 := by
  have hpart :
      ((T ×ˢ T).filter fun q => g q.1 = g q.2) =
        S.biUnion fun b => (T.filter fun x => g x = b) ×ˢ (T.filter fun y => g y = b) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨g x, hg x hx, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨b, _, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
      exact ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩
  rw [hpart, card_biUnion_eq_sum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_product, sq]
  · intro b₁ _ b₂ _ hbne
    refine Finset.disjoint_left.mpr fun ⟨x, _⟩ h₁ h₂ => ?_
    simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
    exact hbne (h₁.1.2.symm.trans h₂.1.2)

/-- Multiplicative energy `E_×(A, C) = #{((a₁, c₁), (a₂, c₂)) ∈ (A × C)² : a₁ c₁ = a₂ c₂}` of two
finite subsets `A, C` of a commutative monoid `F`. -/
def mulEnergy {F : Type*} [CommMonoid F] [DecidableEq F] (A C : Finset F) : ℕ :=
  (((A ×ˢ C) ×ˢ (A ×ˢ C)).filter fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2).card

/-- Additive energy `E_+(A, B) = #{((a₁, b₁), (a₂, b₂)) ∈ (A × B)² : a₁ + b₁ = a₂ + b₂}` of two
finite subsets `A, B` of an additive commutative monoid `F`. -/
def addEnergy {F : Type*} [AddCommMonoid F] [DecidableEq F] (A B : Finset F) : ℕ :=
  (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2).card

/-- Discrete Cauchy–Schwarz inequality over `ℕ`: `(∑ x ∈ s, f x)² ≤ #s · ∑ x ∈ s, (f x)²`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  suffices h : ((∑ x ∈ s, f x : ℕ) : ℤ) ^ 2 ≤ (s.card : ℤ) * ((∑ x ∈ s, (f x) ^ 2 : ℕ) : ℤ) by
    exact_mod_cast h
  push_cast
  have htwo :
      2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ 2 * ((s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2) := by
    have h_lhs : 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 =
        ∑ x ∈ s, ∑ y ∈ s, 2 * ((f x : ℤ) * (f y : ℤ)) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have h_rhs : 2 * ((s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2) =
        ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) := by
      have hsplit :
          ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) =
            (∑ x ∈ s, ∑ _y ∈ s, (f x : ℤ) ^ 2) + (∑ _x ∈ s, ∑ y ∈ s, (f y : ℤ) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib
      rw [hsplit]
      have hfirst : (∑ x ∈ s, ∑ _y ∈ s, (f x : ℤ) ^ 2) =
          (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by
        simp [Finset.sum_const, Finset.mul_sum]
      have hsecond : (∑ _x ∈ s, ∑ y ∈ s, (f y : ℤ) ^ 2) =
          (s.card : ℤ) * ∑ y ∈ s, (f y : ℤ) ^ 2 := by
        simp [Finset.sum_const]
      rw [hfirst, hsecond]
      ring
    rw [h_lhs, h_rhs]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    linarith [sq_nonneg ((f x : ℤ) - (f y : ℤ))]
  linarith

/-- Fiber decomposition of `mulEnergy A C` over product values `p ∈ A * C`. -/
lemma mulEnergy_eq_sum_sq_fiber {F : Type*} [CommMonoid F] [DecidableEq F] (A C : Finset F) :
    mulEnergy A C = ∑ p ∈ A * C, ((A ×ˢ C).filter fun x => x.1 * x.2 = p).card ^ 2 :=
  card_diag_eq_sum_sq_fibers (A ×ˢ C) (A * C) (fun x => x.1 * x.2)
    (fun _ hx => Finset.mul_mem_mul (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2)

/-- Cauchy–Schwarz lower bound on `mulEnergy A C`:
`(A.card * C.card) ^ 2 ≤ (A * C).card * mulEnergy A C`. -/
theorem sq_card_mul_le_card_mul_mulEnergy {F : Type*} [CommMonoid F] [DecidableEq F]
    (A C : Finset F) :
    (A.card * C.card) ^ 2 ≤ (A * C).card * mulEnergy A C := by
  have hsum : A.card * C.card = ∑ p ∈ A * C, ((A ×ˢ C).filter fun x => x.1 * x.2 = p).card :=
    (@Finset.card_product _ _ A C).symm.trans <|
      card_eq_sum_card_fibers (A ×ˢ C) (A * C) (fun x => x.1 * x.2)
        (fun _ hx => Finset.mul_mem_mul (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2)
  have hfib : mulEnergy A C = ∑ p ∈ A * C, ((A ×ˢ C).filter fun x => x.1 * x.2 = p).card ^ 2 :=
    mulEnergy_eq_sum_sq_fiber A C
  calc (A.card * C.card) ^ 2
      = (∑ p ∈ A * C, ((A ×ˢ C).filter fun x => x.1 * x.2 = p).card) ^ 2 :=
        congrArg (· ^ 2) hsum
    _ ≤ (A * C).card * ∑ p ∈ A * C, ((A ×ˢ C).filter fun x => x.1 * x.2 = p).card ^ 2 :=
        sq_sum_le_card_mul_sum_sq (A * C) _
    _ = (A * C).card * mulEnergy A C := congrArg ((A * C).card * ·) hfib.symm

/-- Fiber decomposition of `addEnergy A B` over sum values `s ∈ A + B`. -/
lemma addEnergy_eq_sum_sq_fiber {F : Type*} [AddCommMonoid F] [DecidableEq F] (A B : Finset F) :
    addEnergy A B = ∑ s ∈ A + B, ((A ×ˢ B).filter fun x => x.1 + x.2 = s).card ^ 2 :=
  card_diag_eq_sum_sq_fibers (A ×ˢ B) (A + B) (fun x => x.1 + x.2)
    (fun _ hx => Finset.add_mem_add (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2)

/-- Cauchy–Schwarz lower bound on `addEnergy A B`:
`(A.card * B.card) ^ 2 ≤ (A + B).card * addEnergy A B`. -/
theorem sq_card_mul_le_card_add_mul_addEnergy {F : Type*} [AddCommMonoid F] [DecidableEq F]
    (A B : Finset F) :
    (A.card * B.card) ^ 2 ≤ (A + B).card * addEnergy A B := by
  have hsum : A.card * B.card = ∑ s ∈ A + B, ((A ×ˢ B).filter fun x => x.1 + x.2 = s).card :=
    (@Finset.card_product _ _ A B).symm.trans <|
      card_eq_sum_card_fibers (A ×ˢ B) (A + B) (fun x => x.1 + x.2)
        (fun _ hx => Finset.add_mem_add (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2)
  have hfib : addEnergy A B = ∑ s ∈ A + B, ((A ×ˢ B).filter fun x => x.1 + x.2 = s).card ^ 2 :=
    addEnergy_eq_sum_sq_fiber A B
  calc (A.card * B.card) ^ 2
      = (∑ s ∈ A + B, ((A ×ˢ B).filter fun x => x.1 + x.2 = s).card) ^ 2 :=
        congrArg (· ^ 2) hsum
    _ ≤ (A + B).card * ∑ s ∈ A + B, ((A ×ˢ B).filter fun x => x.1 + x.2 = s).card ^ 2 :=
        sq_sum_le_card_mul_sum_sq (A + B) _
    _ = (A + B).card * addEnergy A B := congrArg ((A + B).card * ·) hfib.symm

/-! ## Section 2: Ray-Slope Slices and Exact Asymmetric Swap Identity -/

/-- The ray slice `L_m(A, C) = {(a, c) ∈ A × C : c = m * a}` of slope `m` inside `A ×ˢ C`. -/
def raySlice {F : Type*} [Mul F] [DecidableEq F] (A C : Finset F) (m : F) : Finset (F × F) :=
  (A ×ˢ C).filter fun x => x.2 = m * x.1

/-- The finite set of active slopes `C / A = {c / a : (a, c) ∈ A × C}` realized by `A ×ˢ C`. -/
def slopeSet {F : Type*} [Field F] [DecidableEq F] (A C : Finset F) : Finset F :=
  (A ×ˢ C).image fun x => x.2 / x.1

lemma card_le_card_add_self {F : Type*} [AddCancelCommMonoid F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) : A.card ≤ (A + A).card := by
  rcases hA with ⟨a₀, ha₀⟩
  have hinj : Function.Injective (fun x : F => a₀ + x) := add_right_injective a₀
  have hsub : A.image (fun x => a₀ + x) ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add ha₀ hx
  calc A.card = (A.image (fun x => a₀ + x)).card := (Finset.card_image_of_injective A hinj).symm
    _ ≤ (A + A).card := Finset.card_le_card hsub

lemma card_raySlice_le_left {F : Type*} [Mul F] [DecidableEq F]
    (A C : Finset F) (m : F) : (raySlice A C m).card ≤ A.card := by
  have hinj : Set.InjOn Prod.fst (raySlice A C m : Set (F × F)) := by
    intro x hx y hy hfst
    simp only [Finset.mem_coe, raySlice, Finset.mem_filter] at hx hy
    ext
    · exact hfst
    · rw [hx.2, hy.2, hfst]
  have hsub : (raySlice A C m).image Prod.fst ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_of_mem_filter x hx)).1
  calc (raySlice A C m).card
      = ((raySlice A C m).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ A.card := Finset.card_le_card hsub

lemma card_raySlice_le_right {F : Type*} [Field F] [DecidableEq F]
    (A C : Finset F) {m : F} (hm : m ≠ 0) : (raySlice A C m).card ≤ C.card := by
  have hinj : Set.InjOn Prod.snd (raySlice A C m : Set (F × F)) := by
    intro x hx y hy hsnd
    simp only [Finset.mem_coe, raySlice, Finset.mem_filter] at hx hy
    ext
    · have hmul : m * x.1 = m * y.1 := hx.2.symm.trans (hsnd.trans hy.2)
      exact mul_left_cancel₀ hm hmul
    · exact hsnd
  have hsub : (raySlice A C m).image Prod.snd ⊆ C := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_of_mem_filter x hx)).2
  calc (raySlice A C m).card
      = ((raySlice A C m).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ C.card := Finset.card_le_card hsub

lemma raySlice_eq_div_fiber {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (C : Finset F) (hA0 : (0 : F) ∉ A) (m : F) :
    raySlice A C m = (A ×ˢ C).filter (fun x => x.2 / x.1 = m) := by
  ext x
  simp only [raySlice, Finset.mem_filter, Finset.mem_product]
  refine and_congr_right fun hx => ?_
  have hx0 : x.1 ≠ 0 := fun h => hA0 (h ▸ hx.1)
  exact (div_eq_iff hx0).symm

lemma sum_card_raySlice_eq_mul {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (C : Finset F) (hA0 : (0 : F) ∉ A) :
    ∑ m ∈ slopeSet A C, (raySlice A C m).card = A.card * C.card := by
  rw [← Finset.card_product,
    card_eq_sum_card_fibers (A ×ˢ C) (slopeSet A C) (fun x => x.2 / x.1)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [raySlice_eq_div_fiber C hA0 m]

/-- **Exact Asymmetric Ray-Slope Swap Identity**:
Whenever `0 ∉ A` in a field `F`, swapping first coordinates
`((a₁, c₁), (a₂, c₂)) ↦ ((a₂, c₁), (a₁, c₂))` identifies `mulEnergy A C` identically with
`∑ m ∈ slopeSet A C, (raySlice A C m).card ^ 2`. -/
theorem mulEnergy_eq_sum_sq_raySlice {F : Type*} [Field F] [DecidableEq F]
    {A : Finset F} (C : Finset F) (hA0 : (0 : F) ∉ A) :
    mulEnergy A C = ∑ m ∈ slopeSet A C, (raySlice A C m).card ^ 2 := by
  unfold mulEnergy
  let S₁ := (((A ×ˢ C) ×ˢ (A ×ˢ C)).filter fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)
  let S₂ := (((A ×ˢ C) ×ˢ (A ×ˢ C)).filter fun q => q.1.2 / q.1.1 = q.2.2 / q.2.1)
  have hcard : S₁.card = S₂.card := by
    refine Finset.card_bij (fun q _ => ((q.2.1, q.1.2), (q.1.1, q.2.2))) ?_ ?_ ?_
    · intro ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩⟩ hq
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product] at hq ⊢
      rcases hq with ⟨⟨⟨ha₁, hc₁⟩, ⟨ha₂, hc₂⟩⟩, hprod⟩
      have ha₁0 : a₁ ≠ 0 := fun h => hA0 (h ▸ ha₁)
      have ha₂0 : a₂ ≠ 0 := fun h => hA0 (h ▸ ha₂)
      refine ⟨⟨⟨ha₂, hc₁⟩, ⟨ha₁, hc₂⟩⟩, ?_⟩
      rw [div_eq_div_iff ha₂0 ha₁0]
      calc c₁ * a₁ = a₁ * c₁ := mul_comm c₁ a₁
        _ = a₂ * c₂ := hprod
        _ = c₂ * a₂ := mul_comm a₂ c₂
    · intro ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩⟩ _ ⟨⟨a₁', c₁'⟩, ⟨a₂', c₂'⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨h₂₁, h₁₂⟩, ⟨h₁₁, h₂₂⟩⟩
      subst h₂₁ h₁₂ h₁₁ h₂₂
      rfl
    · intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq
      simp only [S₂, Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩, hdiv⟩
      have hx₁0 : x₁ ≠ 0 := fun h => hA0 (h ▸ hx₁)
      have hx₂0 : x₂ ≠ 0 := fun h => hA0 (h ▸ hx₂)
      refine ⟨((x₂, y₁), (x₁, y₂)), ?_, rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hx₂, hy₁⟩, ⟨hx₁, hy₂⟩⟩, ?_⟩
      have hmul := (div_eq_div_iff hx₁0 hx₂0).mp hdiv
      calc x₂ * y₁ = y₁ * x₂ := mul_comm x₂ y₁
        _ = y₂ * x₁ := hmul
        _ = x₁ * y₂ := mul_comm y₂ x₁
  change S₁.card = _
  rw [hcard]
  dsimp only [S₂]
  rw [card_diag_eq_sum_sq_fibers (A ×ˢ C) (slopeSet A C) (fun x => x.2 / x.1)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [raySlice_eq_div_fiber C hA0 m]

/-! ## Section 3: Consecutive Ray-Sumset Disjointness and Positive-Cone Energy Bound -/

lemma raySlice_add_subset_sumset_product {F : Type*} [Field F] [DecidableEq F]
    (A C : Finset F) (m₁ m₂ : F) :
    raySlice A C m₁ + raySlice A C m₂ ⊆ (A + A) ×ˢ (C + C) := by
  intro z hz
  rcases Finset.mem_add.mp hz with ⟨p, hp, q, hq, rfl⟩
  simp only [raySlice, Finset.mem_filter, Finset.mem_product] at hp hq
  exact Finset.mem_product.mpr
    ⟨Finset.add_mem_add hp.1.1 hq.1.1, Finset.add_mem_add hp.1.2 hq.1.2⟩

/-- Addition `(p, q) ↦ p + q` is injective on `raySlice A C m₁ ×ˢ raySlice A C m₂` whenever
`m₁ ≠ m₂`. -/
lemma raySlice_add_card_eq_mul {F : Type*} [Field F] [DecidableEq F]
    (A C : Finset F) {m₁ m₂ : F} (hne : m₁ ≠ m₂) :
    (raySlice A C m₁ + raySlice A C m₂).card =
      (raySlice A C m₁).card * (raySlice A C m₂).card := by
  rw [← Finset.card_product]
  have himg : (raySlice A C m₁ ×ˢ raySlice A C m₂).image (fun w => w.1 + w.2) =
      raySlice A C m₁ + raySlice A C m₂ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_add, Prod.exists]
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨a₁, b₁, h₁, a₂, b₂, h₂, rfl⟩
    · rintro ⟨a₁, b₁, h₁, a₂, b₂, h₂, rfl⟩
      exact ⟨a₁, b₁, a₂, b₂, ⟨h₁, h₂⟩, rfl⟩
  rw [← himg]
  refine Finset.card_image_of_injOn ?_
  intro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq hsum
  simp only [Finset.mem_coe, Finset.mem_product, raySlice, Finset.mem_filter] at hp hq
  have hfst : p₁.1 + p₂.1 = q₁.1 + q₂.1 := congr_arg Prod.fst hsum
  have hsnd : p₁.2 + p₂.2 = q₁.2 + q₂.2 := congr_arg Prod.snd hsum
  rw [hp.1.2, hp.2.2, hq.1.2, hq.2.2] at hsnd
  have hdiff : (m₂ - m₁) * (p₂.1 - q₂.1) = 0 := by
    have h₁ : m₁ * (p₁.1 + p₂.1) = m₁ * (q₁.1 + q₂.1) := congr_arg (m₁ * ·) hfst
    linear_combination hsnd - h₁
  have hm_sub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hp₂_fst : p₂.1 = q₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hm_sub)
  have hp₁_fst : p₁.1 = q₁.1 := by linear_combination hfst - hp₂_fst
  have hp₁_eq : p₁ = q₁ := by
    ext
    · exact hp₁_fst
    · rw [hp.1.2, hq.1.2, hp₁_fst]
  have hp₂_eq : p₂ = q₂ := by
    ext
    · exact hp₂_fst
    · rw [hp.2.2, hq.2.2, hp₂_fst]
  exact Prod.ext hp₁_eq hp₂_eq

/-- Every vector sum `z ∈ raySlice A C m₁ + raySlice A C m₂` of positive-cone slices with
`m₁ < m₂` lies strictly inside the open sector `m₁ * z.1 < z.2 < m₂ * z.1` with `0 < z.1`. -/
lemma raySlice_add_slope_between {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hA : ∀ a ∈ A, 0 < a) {m₁ m₂ : F} (hlt : m₁ < m₂)
    {z : F × F} (hz : z ∈ raySlice A C m₁ + raySlice A C m₂) :
    0 < z.1 ∧ m₁ * z.1 < z.2 ∧ z.2 < m₂ * z.1 := by
  rcases Finset.mem_add.mp hz with ⟨p, hp, q, hq, rfl⟩
  simp only [raySlice, Finset.mem_filter, Finset.mem_product] at hp hq
  have hp1 : 0 < p.1 := hA p.1 hp.1.1
  have hq1 : 0 < q.1 := hA q.1 hq.1.1
  refine ⟨add_pos hp1 hq1, ?_, ?_⟩
  · change m₁ * (p.1 + q.1) < p.2 + q.2
    rw [hp.2, hq.2]
    linarith [mul_lt_mul_of_pos_right hlt hq1]
  · change p.2 + q.2 < m₂ * (p.1 + q.1)
    rw [hp.2, hq.2]
    linarith [mul_lt_mul_of_pos_right hlt hp1]

/-- Ray sumsets across non-overlapping slope intervals `(m₁, m₂)` and `(m₃, m₄)` (`m₁ < m₂ ≤ m₃ < m₄`)
are disjoint. -/
lemma disjoint_raySlice_add_of_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hA : ∀ a ∈ A, 0 < a) {m₁ m₂ m₃ m₄ : F}
    (h₁₂ : m₁ < m₂) (h₂₃ : m₂ ≤ m₃) (h₃₄ : m₃ < m₄) :
    Disjoint (raySlice A C m₁ + raySlice A C m₂) (raySlice A C m₃ + raySlice A C m₄) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨hzpos, _, hlt₂⟩ := raySlice_add_slope_between hA h₁₂ hz₁
  obtain ⟨_, hgt₃, _⟩ := raySlice_add_slope_between hA h₃₄ hz₂
  have hle : m₂ * z.1 ≤ m₃ * z.1 := mul_le_mul_of_nonneg_right h₂₃ hzpos.le
  exact lt_irrefl z.2 (lt_of_lt_of_le (lt_of_lt_of_le hlt₂ hle) hgt₃.le)

private lemma list_getD_eq_getElem {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, hi]

/-- For any strictly increasing list of slopes `L`, the consecutive ray sumsets have cardinality
sum bounded by `(A + A).card * (C + C).card`. -/
lemma sum_consecutive_list_raySlice_mul_le
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hA : ∀ a ∈ A, 0 < a) (L : List F) (hsorted : L.Pairwise (· < ·)) :
    ∑ i ∈ Finset.range (L.length - 1),
      (raySlice A C (L.getD i 0)).card * (raySlice A C (L.getD (i + 1) 0)).card ≤
        (A + A).card * (C + C).card := by
  let f : ℕ → Finset (F × F) :=
    fun i => raySlice A C (L.getD i 0) + raySlice A C (L.getD (i + 1) 0)
  let U := (Finset.range (L.length - 1)).biUnion f
  have hget_lt : ∀ {i j : ℕ}, i < j → j < L.length → L.getD i 0 < L.getD j 0 := by
    intro i j hij hj
    have hi : i < L.length := lt_trans hij hj
    rw [list_getD_eq_getElem L 0 hi, list_getD_eq_getElem L 0 hj]
    exact List.pairwise_iff_getElem.mp hsorted i j hi hj hij
  have hsub : U ⊆ (A + A) ×ˢ (C + C) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact raySlice_add_subset_sumset_product A C _ _ hzi
  have hdisj : ∀ i ∈ Finset.range (L.length - 1), ∀ j ∈ Finset.range (L.length - 1),
      i ≠ j → Disjoint (f i) (f j) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmid : L.getD (i + 1) 0 ≤ L.getD j 0 := by
        by_cases heq : i + 1 = j
        · exact le_of_eq (congr_arg (fun k => L.getD k 0) heq)
        · exact le_of_lt (hget_lt (by omega) (by omega))
      exact disjoint_raySlice_add_of_le hA
        (hget_lt (Nat.lt_succ_self i) (by omega)) hmid
        (hget_lt (Nat.lt_succ_self j) (by omega))
    · exact (hij rfl).elim
    · have hmid : L.getD (j + 1) 0 ≤ L.getD i 0 := by
        by_cases heq : j + 1 = i
        · exact le_of_eq (congr_arg (fun k => L.getD k 0) heq)
        · exact le_of_lt (hget_lt (by omega) (by omega))
      exact (disjoint_raySlice_add_of_le hA
        (hget_lt (Nat.lt_succ_self j) (by omega)) hmid
        (hget_lt (Nat.lt_succ_self i) (by omega))).symm
  calc ∑ i ∈ Finset.range (L.length - 1),
        (raySlice A C (L.getD i 0)).card * (raySlice A C (L.getD (i + 1) 0)).card
      = ∑ i ∈ Finset.range (L.length - 1), (f i).card := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < L.length - 1 := Finset.mem_range.mp hi
        exact (raySlice_add_card_eq_mul A C
          (ne_of_lt (hget_lt (Nat.lt_succ_self i) (by omega)))).symm
    _ = U.card := (card_biUnion_eq_sum (Finset.range (L.length - 1)) f hdisj).symm
    _ ≤ ((A + A) ×ˢ (C + C)).card := Finset.card_le_card hsub
    _ = (A + A).card * (C + C).card := Finset.card_product _ _

/-- On any slope bucket `S` with `2 ≤ S.card` where every ray slice has size `≥ b`,
`S.card * b ^ 2 ≤ 2 * ((A + A).card * (C + C).card)`. -/
lemma card_mul_sq_le_two_mul_sumset_of_raySlice_ge
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hA : ∀ a ∈ A, 0 < a) (S : Finset F) (hScard : 2 ≤ S.card)
    {b : ℕ} (hb : ∀ m ∈ S, b ≤ (raySlice A C m).card) :
    S.card * b ^ 2 ≤ 2 * ((A + A).card * (C + C).card) := by
  let L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := Finset.length_sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := by
    have hle_pw : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle_pw ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hle_pw i j hi hj hij) ?_
    intro heq
    exact Nat.ne_of_lt hij ((hnodup.getElem_inj_iff (hi := hi) (hj := hj)).mp heq)
  have hmem_L : ∀ k < L.length, L.getD k 0 ∈ S := by
    intro k hk
    rw [list_getD_eq_getElem L 0 hk]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have hsum_ge :
      (S.card - 1) * b ^ 2 ≤
        ∑ i ∈ Finset.range (L.length - 1),
          (raySlice A C (L.getD i 0)).card * (raySlice A C (L.getD (i + 1) 0)).card := by
    rw [← hlen]
    calc (L.length - 1) * b ^ 2
        = ∑ _i ∈ Finset.range (L.length - 1), b * b := by
          simp [Finset.sum_const, sq]
      _ ≤ ∑ i ∈ Finset.range (L.length - 1),
            (raySlice A C (L.getD i 0)).card * (raySlice A C (L.getD (i + 1) 0)).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < L.length - 1 := Finset.mem_range.mp hi
          exact Nat.mul_le_mul
            (hb _ (hmem_L i (by omega)))
            (hb _ (hmem_L (i + 1) (by omega)))
  have hconsec := sum_consecutive_list_raySlice_mul_le (C := C) hA L hsorted
  have hstep : (S.card - 1) * b ^ 2 ≤ (A + A).card * (C + C).card := hsum_ge.trans hconsec
  have htwo : S.card ≤ 2 * (S.card - 1) := by omega
  calc S.card * b ^ 2
      ≤ (2 * (S.card - 1)) * b ^ 2 := Nat.mul_le_mul_right _ htwo
    _ = 2 * ((S.card - 1) * b ^ 2) := by ring
    _ ≤ 2 * ((A + A).card * (C + C).card) := Nat.mul_le_mul_left 2 hstep

/-- Every dyadic shell `2 ^ j ≤ #L_m < 2 ^ (j + 1)` (`1 ≤ j`) contributes at most
`8 * ((A + A).card * (C + C).card)` to `∑ #L_m ^ 2`. -/
lemma sum_sq_raySlice_dyadic_shell_le
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA : ∀ a ∈ A, 0 < a) (hC : ∀ c ∈ C, 0 < c) (j : ℕ) :
    ∑ m ∈ (slopeSet A C).filter
        (fun m => 2 ^ j ≤ (raySlice A C m).card ∧ (raySlice A C m).card < 2 ^ (j + 1)),
      (raySlice A C m).card ^ 2 ≤ 8 * ((A + A).card * (C + C).card) := by
  let S := (slopeSet A C).filter
    (fun m => 2 ^ j ≤ (raySlice A C m).card ∧ (raySlice A C m).card < 2 ^ (j + 1))
  change ∑ m ∈ S, (raySlice A C m).card ^ 2 ≤ 8 * ((A + A).card * (C + C).card)
  by_cases hS0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty]
    exact Nat.zero_le _
  · by_cases hS1 : S.card = 1
    · obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hS1
      rw [hm₀, Finset.sum_singleton]
      have hm₀_mem : m₀ ∈ slopeSet A C := by
        have : m₀ ∈ S := by rw [hm₀]; exact Finset.mem_singleton_self m₀
        exact (Finset.mem_filter.mp this).1
      rcases Finset.mem_image.mp hm₀_mem with ⟨⟨a, c⟩, hac, hdiv⟩
      rcases Finset.mem_product.mp hac with ⟨haA, hcC⟩
      have hm₀_ne : m₀ ≠ 0 := by
        rw [← hdiv]
        exact ne_of_gt (div_pos (hC c hcC) (hA a haA))
      have hleA : (raySlice A C m₀).card ≤ A.card := card_raySlice_le_left A C m₀
      have hleC : (raySlice A C m₀).card ≤ C.card := card_raySlice_le_right A C hm₀_ne
      calc (raySlice A C m₀).card ^ 2
          = (raySlice A C m₀).card * (raySlice A C m₀).card := sq _
        _ ≤ A.card * C.card := Nat.mul_le_mul hleA hleC
        _ ≤ (A + A).card * (C + C).card :=
            Nat.mul_le_mul (card_le_card_add_self hAne) (card_le_card_add_self hCne)
        _ ≤ 8 * ((A + A).card * (C + C).card) := by omega
    · have hScard2 : 2 ≤ S.card := by omega
      have hlow : ∀ m ∈ S, 2 ^ j ≤ (raySlice A C m).card :=
        fun m hm => (Finset.mem_filter.mp hm).2.1
      have hhigh : ∀ m ∈ S, (raySlice A C m).card ^ 2 ≤ (2 ^ (j + 1)) ^ 2 :=
        fun m hm => Nat.pow_le_pow_left (le_of_lt (Finset.mem_filter.mp hm).2.2) 2
      have hbucket := card_mul_sq_le_two_mul_sumset_of_raySlice_ge (C := C) hA S hScard2 hlow
      calc ∑ m ∈ S, (raySlice A C m).card ^ 2
          ≤ ∑ _m ∈ S, (2 ^ (j + 1)) ^ 2 := Finset.sum_le_sum hhigh
        _ = S.card * (2 ^ (j + 1)) ^ 2 := by simp [Finset.sum_const]
        _ = 4 * (S.card * (2 ^ j) ^ 2) := by rw [pow_succ]; ring
        _ ≤ 4 * (2 * ((A + A).card * (C + C).card)) := Nat.mul_le_mul_left 4 hbucket
        _ = 8 * ((A + A).card * (C + C).card) := by ring

/-- **Solymosi's Asymmetric Positive-Cone Multiplicative-Energy Bound (Tight at `#A = #C = 1`)**:
For nonempty finite subsets `A, C ⊆ F_{>0}` of a strict linearly ordered field `F`,
`mulEnergy A C ≤ (8 * Nat.log 2 (min A.card C.card) + 1) * ((A + A).card * (C + C).card)`. -/
theorem positive_cone_mulEnergy_le_sumset_mul
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA : ∀ a ∈ A, 0 < a) (hC : ∀ c ∈ C, 0 < c) :
    mulEnergy A C ≤
      (8 * Nat.log 2 (min A.card C.card) + 1) * ((A + A).card * (C + C).card) := by
  have hA0 : (0 : F) ∉ A := fun h => lt_irrefl (0 : F) (hA 0 h)
  rw [mulEnergy_eq_sum_sq_raySlice C hA0]
  let L := Nat.log 2 (min A.card C.card)
  let S_one := (slopeSet A C).filter (fun m => (raySlice A C m).card ≤ 1)
  let S_ge := (slopeSet A C).filter (fun m => 2 ≤ (raySlice A C m).card)
  have hsplit_top :
      ∑ m ∈ slopeSet A C, (raySlice A C m).card ^ 2 =
        (∑ m ∈ S_one, (raySlice A C m).card ^ 2) +
          (∑ m ∈ S_ge, (raySlice A C m).card ^ 2) := by
    have hunion : slopeSet A C = S_one ∪ S_ge := by
      ext m
      simp only [S_one, S_ge, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        by_cases hle : (raySlice A C m).card ≤ 1
        · exact Or.inl ⟨hm, hle⟩
        · exact Or.inr ⟨hm, by omega⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have hdisj : Disjoint S_one S_ge := by
      rw [Finset.disjoint_left]
      intro m h₁ h₂
      simp only [S_one, S_ge, Finset.mem_filter] at h₁ h₂
      omega
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  have hone_le : ∑ m ∈ S_one, (raySlice A C m).card ^ 2 ≤ (A + A).card * (C + C).card := by
    calc ∑ m ∈ S_one, (raySlice A C m).card ^ 2
        ≤ ∑ m ∈ S_one, (raySlice A C m).card := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hle1 : (raySlice A C m).card ≤ 1 := (Finset.mem_filter.mp hm).2
          have hcases : (raySlice A C m).card = 0 ∨ (raySlice A C m).card = 1 := by omega
          rcases hcases with hzero | hone
          · simp [hzero]
          · simp [hone]
      _ ≤ ∑ m ∈ slopeSet A C, (raySlice A C m).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = A.card * C.card := sum_card_raySlice_eq_mul C hA0
      _ ≤ (A + A).card * (C + C).card :=
          Nat.mul_le_mul (card_le_card_add_self hAne) (card_le_card_add_self hCne)
  let shell : ℕ → Finset F := fun j =>
    (slopeSet A C).filter
      (fun m => 2 ^ j ≤ (raySlice A C m).card ∧ (raySlice A C m).card < 2 ^ (j + 1))
  have hge_partition : S_ge = (Finset.Icc 1 L).biUnion shell := by
    ext m
    simp only [S_ge, shell, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, h2⟩
      rcases Finset.mem_image.mp hm with ⟨⟨a, c⟩, hac, hdiv⟩
      rcases Finset.mem_product.mp hac with ⟨haA, hcC⟩
      have hm_ne : m ≠ 0 := by
        rw [← hdiv]
        exact ne_of_gt (div_pos (hC c hcC) (hA a haA))
      have hle_min : (raySlice A C m).card ≤ min A.card C.card :=
        le_min (card_raySlice_le_left A C m) (card_raySlice_le_right A C hm_ne)
      let j := Nat.log 2 (raySlice A C m).card
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) h2
      have hjL : j ≤ L := Nat.log_mono_right hle_min
      refine ⟨j, ⟨hj1, hjL⟩, hm, ?_, ?_⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) _
    · rintro ⟨j, ⟨hj1, _⟩, hm, hlow, _⟩
      refine ⟨hm, ?_⟩
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
        _ ≤ (raySlice A C m).card := hlow
  have hge_disj : ∀ j₁ ∈ Finset.Icc 1 L, ∀ j₂ ∈ Finset.Icc 1 L,
      j₁ ≠ j₂ → Disjoint (shell j₁) (shell j₂) := by
    intro j₁ _ j₂ _ hjne
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ => ?_
    simp only [shell, Finset.mem_filter] at hm₁ hm₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · exact hjne rfl
    · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hge_le :
      ∑ m ∈ S_ge, (raySlice A C m).card ^ 2 ≤ 8 * L * ((A + A).card * (C + C).card) := by
    rw [hge_partition,
      sum_biUnion_eq_sum (Finset.Icc 1 L) shell (fun m => (raySlice A C m).card ^ 2) hge_disj]
    calc ∑ j ∈ Finset.Icc 1 L, ∑ m ∈ shell j, (raySlice A C m).card ^ 2
        ≤ ∑ _j ∈ Finset.Icc 1 L, 8 * ((A + A).card * (C + C).card) :=
          Finset.sum_le_sum fun j _ => sum_sq_raySlice_dyadic_shell_le hAne hCne hA hC j
      _ = (Finset.Icc 1 L).card * (8 * ((A + A).card * (C + C).card)) := by
          simp [Finset.sum_const]
      _ ≤ L * (8 * ((A + A).card * (C + C).card)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Icc]
          omega
      _ = 8 * L * ((A + A).card * (C + C).card) := by ring
  rw [hsplit_top]
  calc (∑ m ∈ S_one, (raySlice A C m).card ^ 2) + (∑ m ∈ S_ge, (raySlice A C m).card ^ 2)
      ≤ (A + A).card * (C + C).card + 8 * L * ((A + A).card * (C + C).card) :=
        Nat.add_le_add hone_le hge_le
    _ = (8 * L + 1) * ((A + A).card * (C + C).card) := by ring

/-! ## Section 4: All-Sign Ordered-Field and Number-Field `4/3` Sum-Product Bounds -/

/-- From any nonempty zero-free finite subset `A` of a strict linearly ordered field `F`, extracts
a positive subset `A' ⊆ F_{>0}` (`A' = A_+` or `A' = -A_-`) of cardinality `A.card ≤ 2 * A'.card`
and `A'.card ≤ A.card` with `(A' + A').card ≤ (A + A).card` and compatible product-set bound. -/
lemma orderedField_dominant_sign_quadrant
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Finset F} (hAne : A.Nonempty) (hA0 : (0 : F) ∉ A) :
    ∃ (s : F) (A' : Finset F),
      (s = 1 ∨ s = -1) ∧
      A'.Nonempty ∧
      (∀ a ∈ A', 0 < a) ∧
      A' ⊆ A.image (fun x => s * x) ∧
      A.card ≤ 2 * A'.card ∧
      A'.card ≤ A.card ∧
      (A' + A').card ≤ (A + A).card := by
  let A_pos := A.filter (fun x => 0 < x)
  let A_neg := A.filter (fun x => x < 0)
  have hpart : A = A_pos ∪ A_neg := by
    ext x
    simp only [A_pos, A_neg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => hA0 (h ▸ hx)
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint A_pos A_neg := by
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [A_pos, A_neg, Finset.mem_filter] at h₁ h₂
    exact lt_asymm h₁.2 h₂.2
  have hsum_card : A.card = A_pos.card + A_neg.card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hAne_pos : 0 < A.card := Finset.Nonempty.card_pos hAne
  by_cases hcmp : A_neg.card ≤ A_pos.card
  · refine ⟨1, A_pos, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.card_pos.mp (by omega)
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a ha
      refine Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, by simp⟩
    · omega
    · exact Finset.card_le_card (Finset.filter_subset _ _)
    · refine Finset.card_le_card ?_
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact Finset.add_mem_add (Finset.mem_of_mem_filter x hx) (Finset.mem_of_mem_filter y hy)
  · let A' := A_neg.image (fun x => -x)
    have hinj_neg : Function.Injective (fun x : F => -x) := neg_injective
    have hcard_A' : A'.card = A_neg.card := Finset.card_image_of_injective A_neg hinj_neg
    refine ⟨-1, A', Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.card_pos, hcard_A']; omega
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      exact neg_pos.mpr (Finset.mem_filter.mp hx).2
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, by ring⟩
    · omega
    · rw [hcard_A']
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · have hsub_neg : (A' + A').image (fun z => -z) ⊆ A + A := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
        rw [show -(-x + -y) = x + y by ring]
        exact Finset.add_mem_add (Finset.mem_of_mem_filter x hx) (Finset.mem_of_mem_filter y hy)
      calc (A' + A').card
          = ((A' + A').image (fun z => -z)).card :=
            (Finset.card_image_of_injective _ hinj_neg).symm
        _ ≤ (A + A).card := Finset.card_le_card hsub_neg

/-- **Asymmetric All-Sign Ordered-Field Solymosi Sum-Product Theorem**:
For all nonempty zero-free finite subsets `A, C` of any strict linearly ordered field `F`,
`(A.card * C.card) ^ 2 ≤ 16 * (8 * Nat.log 2 (min A.card C.card) + 1) * (A + A).card * (C + C).card * (A * C).card`. -/
theorem orderedField_asymmetric_sum_product_bound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A C : Finset F} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA0 : (0 : F) ∉ A) (hC0 : (0 : F) ∉ C) :
    (A.card * C.card) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1) *
        (A + A).card * (C + C).card * (A * C).card := by
  obtain ⟨sA, A', hsA, hA'ne, hA'pos, hA'sub, hAcard2, hA'le, hA'sum⟩ :=
    orderedField_dominant_sign_quadrant hAne hA0
  obtain ⟨sC, C', hsC, hC'ne, hC'pos, hC'sub, hCcard2, hC'le, hC'sum⟩ :=
    orderedField_dominant_sign_quadrant hCne hC0
  have hsAC_ne : sA * sC ≠ 0 := by
    rcases hsA with rfl | rfl <;> rcases hsC with rfl | rfl <;> norm_num
  have hprod_le : (A' * C').card ≤ (A * C).card := by
    have hinj : Function.Injective (fun z : F => (sA * sC)⁻¹ * z) :=
      mul_right_injective₀ (inv_ne_zero hsAC_ne)
    have hsub : (A' * C').image (fun z => (sA * sC)⁻¹ * z) ⊆ A * C := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_mul.mp hz with ⟨a', ha', c', hc', rfl⟩
      rcases Finset.mem_image.mp (hA'sub ha') with ⟨a, haA, rfl⟩
      rcases Finset.mem_image.mp (hC'sub hc') with ⟨c, hcC, rfl⟩
      have hmul_eq : (sA * sC)⁻¹ * ((sA * a) * (sC * c)) = a * c := by
        calc (sA * sC)⁻¹ * ((sA * a) * (sC * c))
            = ((sA * sC)⁻¹ * (sA * sC)) * (a * c) := by ring
          _ = 1 * (a * c) := by rw [inv_mul_cancel₀ hsAC_ne]
          _ = a * c := one_mul _
      rw [hmul_eq]
      exact Finset.mul_mem_mul haA hcC
    calc (A' * C').card
        = ((A' * C').image (fun z => (sA * sC)⁻¹ * z)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (A * C).card := Finset.card_le_card hsub
  have hcs := sq_card_mul_le_card_mul_mulEnergy A' C'
  have henergy := positive_cone_mulEnergy_le_sumset_mul hA'ne hC'ne hA'pos hC'pos
  have hlog_le : Nat.log 2 (min A'.card C'.card) ≤ Nat.log 2 (min A.card C.card) :=
    Nat.log_mono_right (min_le_min hA'le hC'le)
  have hcard_comb : A.card * C.card ≤ 4 * (A'.card * C'.card) := by
    calc A.card * C.card ≤ (2 * A'.card) * (2 * C'.card) := Nat.mul_le_mul hAcard2 hCcard2
      _ = 4 * (A'.card * C'.card) := by ring
  calc (A.card * C.card) ^ 2
      ≤ (4 * (A'.card * C'.card)) ^ 2 := Nat.pow_le_pow_left hcard_comb 2
    _ = 16 * (A'.card * C'.card) ^ 2 := by ring
    _ ≤ 16 * ((A' * C').card * mulEnergy A' C') := Nat.mul_le_mul_left 16 hcs
    _ ≤ 16 * ((A * C).card *
          ((8 * Nat.log 2 (min A'.card C'.card) + 1) * ((A' + A').card * (C' + C').card))) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul hprod_le henergy)
    _ ≤ 16 * ((A * C).card *
          ((8 * Nat.log 2 (min A.card C.card) + 1) * ((A + A).card * (C + C).card))) := by
        refine Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ ?_)
        exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hA'sum hC'sum)
    _ = 16 * (8 * Nat.log 2 (min A.card C.card) + 1) *
          (A + A).card * (C + C).card * (A * C).card := by ring

/-- **Solymosi's `4/3` Sum-Product Theorem over Strict Linearly Ordered Fields**:
For any nonempty zero-free finite subset `A` of a strict linearly ordered field `F`,
`A.card ^ 4 ≤ 16 * (8 * Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card`. -/
theorem orderedField_solymosi_four_thirds_bound
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Finset F} (hAne : A.Nonempty) (hA0 : (0 : F) ∉ A) :
    A.card ^ 4 ≤
      16 * (8 * Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card := by
  have h := orderedField_asymmetric_sum_product_bound hAne hAne hA0 hA0
  simpa [min_self, sq, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

/-- **Transfer along any Real Embedding `σ : K →+* ℝ`**:
For any field `K` admitting a ring homomorphism `σ : K →+* ℝ` and any nonempty zero-free finite
subsets `A, C ⊆ K`, the asymmetric Solymosi sum-product bound holds over `K`. -/
theorem ringHom_real_asymmetric_sum_product_bound
    {K : Type*} [Field K] [DecidableEq K] (σ : K →+* ℝ)
    {A C : Finset K} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA0 : (0 : K) ∉ A) (hC0 : (0 : K) ∉ C) :
    (A.card * C.card) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1) *
        (A + A).card * (C + C).card * (A * C).card := by
  let A_R := A.image σ
  let C_R := C.image σ
  have hinj : Function.Injective σ := σ.injective
  have hA_card : A_R.card = A.card := Finset.card_image_of_injective A hinj
  have hC_card : C_R.card = C.card := Finset.card_image_of_injective C hinj
  have hA_ne : A_R.Nonempty := hAne.image σ
  have hC_ne : C_R.Nonempty := hCne.image σ
  have hA_zero : (0 : ℝ) ∉ A_R := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, ha0⟩
    exact hA0 ((map_eq_zero_iff σ hinj).mp ha0 ▸ ha)
  have hC_zero : (0 : ℝ) ∉ C_R := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, hc, hc0⟩
    exact hC0 ((map_eq_zero_iff σ hinj).mp hc0 ▸ hc)
  have hAA : A_R + A_R = (A + A).image σ := by
    ext z
    simp only [A_R, Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩
      exact ⟨a₁ + a₂, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, map_add σ a₁ a₂⟩
    · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
      exact ⟨σ a₁, ⟨a₁, ha₁, rfl⟩, σ a₂, ⟨a₂, ha₂, rfl⟩, (map_add σ a₁ a₂).symm⟩
  have hCC : C_R + C_R = (C + C).image σ := by
    ext z
    simp only [C_R, Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, rfl⟩
      exact ⟨c₁ + c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, map_add σ c₁ c₂⟩
    · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, rfl⟩
      exact ⟨σ c₁, ⟨c₁, hc₁, rfl⟩, σ c₂, ⟨c₂, hc₂, rfl⟩, (map_add σ c₁ c₂).symm⟩
  have hAC : A_R * C_R = (A * C).image σ := by
    ext z
    simp only [A_R, C_R, Finset.mem_mul, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨a * c, ⟨a, ha, c, hc, rfl⟩, map_mul σ a c⟩
    · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩
      exact ⟨σ a, ⟨a, ha, rfl⟩, σ c, ⟨c, hc, rfl⟩, (map_mul σ a c).symm⟩
  have hAA_card : (A_R + A_R).card = (A + A).card := by
    rw [hAA]; exact Finset.card_image_of_injective _ hinj
  have hCC_card : (C_R + C_R).card = (C + C).card := by
    rw [hCC]; exact Finset.card_image_of_injective _ hinj
  have hAC_card : (A_R * C_R).card = (A * C).card := by
    rw [hAC]; exact Finset.card_image_of_injective _ hinj
  have hreal := orderedField_asymmetric_sum_product_bound hA_ne hC_ne hA_zero hC_zero
  rwa [hA_card, hC_card, hAA_card, hCC_card, hAC_card] at hreal

/-- Symmetric `4/3` sum-product bound for any field admitting a real embedding `σ : K →+* ℝ`. -/
theorem ringHom_real_solymosi_four_thirds_bound
    {K : Type*} [Field K] [DecidableEq K] (σ : K →+* ℝ)
    {A : Finset K} (hAne : A.Nonempty) (hA0 : (0 : K) ∉ A) :
    A.card ^ 4 ≤
      16 * (8 * Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card := by
  have h := ringHom_real_asymmetric_sum_product_bound σ hAne hAne hA0 hA0
  simpa [min_self, sq, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

/-- **Every Odd-Degree Number Field Admits a Real Embedding**:
Since `nrRealPlaces K + 2 * nrComplexPlaces K = finrank ℚ K`, `Odd (finrank ℚ K)` forces
`0 < nrRealPlaces K`, yielding a real infinite place and a ring homomorphism `K →+* ℝ`. -/
theorem exists_real_embedding_of_odd_finrank
    (K : Type*) [Field K] [NumberField K] (hodd : Odd (Module.finrank ℚ K)) :
    Nonempty (K →+* ℝ) := by
  classical
  have hsig := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  change NumberField.InfinitePlace.nrRealPlaces K +
    2 * NumberField.InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K at hsig
  have hpos : 0 < NumberField.InfinitePlace.nrRealPlaces K := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hne : Nonempty {w : NumberField.InfinitePlace K // w.IsReal} :=
    Fintype.card_pos_iff.mp hpos
  obtain ⟨⟨w, hw⟩⟩ := hne
  exact ⟨NumberField.InfinitePlace.embedding_of_isReal hw⟩

/-- **Unconditional Asymmetric Solymosi Sum-Product Bound for Every Odd-Degree Number Field**:
Holds unconditionally across all number fields `K` with `Odd (Module.finrank ℚ K)` (including `ℚ`,
all cubic, quintic, and general odd-degree number fields). -/
theorem odd_finrank_numberField_asymmetric_sum_product_bound
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (hodd : Odd (Module.finrank ℚ K))
    {A C : Finset K} (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hA0 : (0 : K) ∉ A) (hC0 : (0 : K) ∉ C) :
    (A.card * C.card) ^ 2 ≤
      16 * (8 * Nat.log 2 (min A.card C.card) + 1) *
        (A + A).card * (C + C).card * (A * C).card := by
  obtain ⟨σ⟩ := exists_real_embedding_of_odd_finrank K hodd
  exact ringHom_real_asymmetric_sum_product_bound σ hAne hCne hA0 hC0

/-- **Unconditional Solymosi `4/3` Sum-Product Theorem for Every Odd-Degree Number Field**. -/
theorem odd_finrank_numberField_solymosi_four_thirds_bound
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (hodd : Odd (Module.finrank ℚ K))
    {A : Finset K} (hAne : A.Nonempty) (hA0 : (0 : K) ∉ A) :
    A.card ^ 4 ≤
      16 * (8 * Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card := by
  obtain ⟨σ⟩ := exists_real_embedding_of_odd_finrank K hodd
  exact ringHom_real_solymosi_four_thirds_bound σ hAne hA0

/-- **Unconditional Solymosi `4/3` Sum-Product Theorem for Every Totally Real Number Field**. -/
theorem totallyReal_numberField_solymosi_four_thirds_bound
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [DecidableEq K]
    {A : Finset K} (hAne : A.Nonempty) (hA0 : (0 : K) ∉ A) :
    A.card ^ 4 ≤
      16 * (8 * Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  exact ringHom_real_solymosi_four_thirds_bound
    (NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)) hAne hA0

end TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers
