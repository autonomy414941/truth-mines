module

public import TruthMines.Core.InformationTheory.SubsetSumFourier

/-!
# Slot-coloring multiplicity and omission packing for subset-sum designs

Shared block-separation and slot-coloring packing bounds for even-order
(`Design` / `Blocks`) and odd-order (`Tests` / `Shared`) binary subset-sum
designs, together with single-slot deletion counts (`Count`, `bit`, `digit`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.SubsetSum

open Finset Function Real
open scoped Classical

/-! ### Block separation and slot-coloring multiplicity for even-order designs -/

section Separate

variable {A : Type} {a b s : ℕ}

def total (f : A → Word a) (u : Tuple s A) (i : Fin a) :=
  ∑ j, (f (u j) i).toNat

/-- The subset-sum condition with coordinates split into two blocks. -/
def Blocks (s : ℕ) (f : A → Word a) (g : A → Word b) : Prop :=
  ∀ u v : Tuple s A, Injective u → Injective v →
    total f u = total f v → total g u = total g v → Set.range u = Set.range v

theorem Design.blocks {h : A → Word (a+b)} (hc : Design s h) :
    Blocks s (fun x i ↦ h x (Fin.castAdd b i)) (fun x i ↦ h x (Fin.natAdd a i)) := by
  intro u v hu hv h1 h2
  apply hc u v hu hv
  intro i
  cases i using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

private def cross (u v : Tuple s A) : Tuple s A := fun i ↦ if i.1 then u i else v i

private theorem cross_total (f : A → Word a) (u v : Tuple s A) (i : Fin a) :
    total f (cross u v) i = row f u true i + row f v false i := by
  simp [total, cross, Fintype.sum_prod_type, row]

private theorem cross_color {u v : Tuple s A} {c : A → Slots s}
    (hu : LeftInverse c u) (hv : LeftInverse c v) : LeftInverse c (cross u v) := by
  intro i
  unfold cross
  split
  · exact hu i
  · exact hv i

private theorem Blocks.separate {f : A → Word a} {g : A → Word b}
    (hc : Blocks s f g) {u v : Tuple s A} {c : A → Slots s}
    (hu : LeftInverse c u) (hv : LeftInverse c v)
    (hu' : Match f u) (hv' : Match f v) (hd : delta g u = delta g v) : u = v := by
  have h1 := cross_color hu hv
  have h2 := cross_color hv hu
  have he : Set.range (cross u v) = Set.range (cross v u) := by
    refine hc _ _ h1.injective h2.injective ?_ ?_ <;> funext i <;> rw [cross_total, cross_total]
    · rw [hu' i, hv' i, add_comm]
    · exact delta_eq g hd i
  funext i
  have hx : cross u v i ∈ Set.range (cross v u) := by rw [← he]; exact ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hx
  have hij := congrArg c hj
  rw [h1 i, h2 j] at hij
  subst j
  unfold cross at hj
  split at hj
  · exact hj.symm
  · exact hj

end Separate

section Colors

variable {A : Type} {s a b : ℕ}

private def paint (u : Tuple s A) (c : A → Slots s) (x : A) :=
  if h : ∃ i, u i = x then h.choose else c x

private theorem painted {u : Tuple s A} (hu : Injective u) (c : A → Slots s) :
    LeftInverse (paint u c) u := by
  intro i
  rw [paint, dite_eq_left (show ∃ j, u j = u i from ⟨i,rfl⟩)]
  exact hu (Exists.choose_spec (show ∃ j, u j = u i from ⟨i,rfl⟩))

private theorem restore {u : Tuple s A} {c d : A → Slots s} (h : paint u c = paint u d)
    (e : c ∘ u = d ∘ u) : c = d := by
  funext x
  by_cases hx : ∃ i, u i = x
  · obtain ⟨i,rfl⟩ := hx
    exact congrFun e i
  simpa [paint, hx] using congrFun h x

variable [Fintype A]

def simple (s : ℕ) (f : A → Word a) := (hits s f).filter Injective

def labels (s : ℕ) : ℝ := Fintype.card (Slots s → Slots s)

theorem labels_nonneg (s : ℕ) : 0 ≤ labels s := Nat.cast_nonneg _

private def encode (g : A → Word b) (p : Tuple s A × (A → Slots s)) :=
  (delta g p.1, paint p.1 p.2, p.2 ∘ p.1)

private theorem coloring {f : A → Word a} {g : A → Word b} (hc : Blocks s f g) :
    Set.InjOn (encode (s := s) g) ↑(simple s f ×ˢ univ : Finset (Tuple s A × (A → Slots s))) := by
  rintro ⟨u,c⟩ hp ⟨v,d⟩ hq he
  simp only [mem_coe, mem_product, simple, mem_filter, mem_hits, mem_univ, and_true] at hp hq
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨h1,h2,h3⟩ := he
  have h : u = v := hc.separate (painted hp.2 c)
    (by rw [h2]; exact painted hq.2 d) hp.1 hq.1 h1
  subst v
  rw [restore h2 h3]

theorem multiplicity (hs : 1 ≤ s) {f : A → Word a} {g : A → Word b} (hc : Blocks s f g)
    (w : (Fin b → Grid s) → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ u ∈ simple s f, w (delta g u) ≤ labels s * ∑ z, w z := by
  let _ : Nonempty (Slots s) := ⟨(true,⟨0,hs⟩)⟩
  let S := simple s f ×ˢ (univ : Finset (A → Slots s))
  let Y := (Fin b → Grid s) × (A → Slots s) × (Slots s → Slots s)
  have he := sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (encode g)))
    (f := fun z : Y ↦ w z.1) (fun z _ _ ↦ hw z.1)
  rw [sum_image (coloring hc), sum_product, Fintype.sum_prod_type] at he
  simp only [encode, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, ← mul_sum] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
    (Fintype.card_pos (α := A → Slots s)) : (0:ℝ) < _)
  unfold labels
  rwa [← mul_assoc]

end Colors

/-! ### Odd-order designs, slot-deletion counts, and omission packing -/

section OddDesign

variable {A : Type} {a b s : ℕ}

/-- Distinct h-element sets of items have distinct vectors of test counts.
The matrix f assigns one binary column to each item. -/
def Tests (h : ℕ) (f : A → Word a) : Prop :=
  ∀ S T : Finset A, S.card = h → T.card = h →
    (∀ i, ∑ x ∈ S, (f x i).toNat = ∑ x ∈ T, (f x i).toNat) → S = T

/-- If two injective tuples agree in one slot, we can cancel that slot
and apply the hypothesis for subsets of size 2s−1. -/
def Shared (s : ℕ) (f : A → Word a) (g : A → Word b) : Prop :=
  ∀ (u v : Tuple s A) (j : Slots s), Injective u → Injective v → u j = v j →
    total f u = total f v → total g u = total g v → Set.range u = Set.range v

theorem Tests.cancel {f : A → Word a} (hc : Tests (2*s-1) f)
    {u v : Tuple s A} (j : Slots s) (hu : Injective u) (hv : Injective v)
    (hj : u j = v j) (he : total f u = total f v) : Set.range u = Set.range v := by
  let I := univ.erase j
  have hh : I.card = 2*s-1 := by rw [card_erase_of_mem (mem_univ _),card_univ,card_slots]
  have hi : I.image u = I.image v := by
    refine hc _ _ ((card_image_of_injective I hu).trans hh)
      ((card_image_of_injective I hv).trans hh) ?_
    intro i
    rw [sum_image hu.injOn, sum_image hv.injOn]
    have h := congrFun he i
    rw [total, total, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun k ↦ (f (v k) i).toNat)
      (mem_univ j), hj] at h
    exact Nat.add_left_cancel h
  have h (w : Tuple s A) : Set.range w = insert (w j) (↑(I.image w) : Set A) := by
    have e : insert (w j) (I.image w) = univ.image w := by
      rw [← image_insert, show insert j I = univ by exact insert_erase (mem_univ _)]
    rw [← coe_insert, e, coe_image, coe_univ, Set.image_univ]
  rw [h u,h v,hj,hi]

theorem Tests.shared {h : A → Word (a+b)} (hc : Tests (2*s-1) h) :
    Shared s (fun x i ↦ h x (Fin.castAdd b i)) (fun x i ↦ h x (Fin.natAdd a i)) := by
  intro u v j hu hv hj h1 h2
  apply hc.cancel j hu hv hj
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

end OddDesign

section OddDeletion

variable {A : Type} {s b : ℕ}

abbrev Count (s : ℕ) := Fin (2*s)

def bit (d x : Bool) : ℕ := if d = x then 1 else 0

def digit (j : Slots s) (g : A → Word b) (u : Tuple s A) (k : Fin b) : Count s :=
  ⟨∑ i ∈ univ.erase j, bit i.1 (g (u i) k), by
    calc
      _ ≤ ∑ _i ∈ univ.erase j, 1 := by
        apply sum_le_sum
        intro i _
        unfold bit
        split <;> decide
      _ < 2*s := by
        rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,card_slots,smul_eq_mul,mul_one]
        have := j.2.isLt
        omega⟩

theorem digit_add_bit_eq_delta (j : Slots s) (g : A → Word b) (u : Tuple s A) (k : Fin b) :
    (digit j g u k).val + bit j.1 (g (u j) k) = (delta g u k).val := by
  have hadd : (digit j g u k).val + bit j.1 (g (u j) k) =
      ∑ i : Slots s, bit i.1 (g (u i) k) := by
    unfold digit
    exact sum_erase_add univ (fun i ↦ bit i.1 (g (u i) k)) (mem_univ j)
  have htrue : (∑ l : Fin s, bit true (g (u (true, l)) k)) = row g u true k := by
    unfold row bit
    apply sum_congr rfl
    intro l _
    cases g (u (true, l)) k <;> rfl
  have hfalse : (∑ l : Fin s, bit false (g (u (false, l)) k)) + row g u false k = s := by
    unfold row
    rw [← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
    intro l _
    unfold bit
    cases g (u (false, l)) k <;> decide
  have hsum : (∑ i : Slots s, bit i.1 (g (u i) k)) + row g u false k =
      row g u true k + s := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp
    omega
  have hr := row_le g u false k
  simp only [delta]
  omega

private theorem recover (j : Slots s) (g : A → Word b) {u v : Tuple s A} (hj : u j = v j)
    (hd : digit j g u = digit j g v) : delta g u = delta g v := by
  funext k
  apply Fin.ext
  have hu := digit_add_bit_eq_delta j g u k
  have hv := digit_add_bit_eq_delta j g v k
  have hdk := congrArg Fin.val (congrFun hd k)
  rw [hj] at hu
  omega

end OddDeletion

section OddPacking

variable {A : Type} {a b s : ℕ}

private theorem Shared.separate {f : A → Word a} {g : A → Word b}
    (hc : Shared s f g) {u v : Tuple s A} {c : A → Slots s}
    (hu : LeftInverse c u) (hv : LeftInverse c v)
    (hu' : Match f u) (hv' : Match f v) (j : Slots s) (hj : u j = v j)
    (hd : digit j g u = digit j g v) : u = v := by
  have h1 := cross_color hu hv
  have h2 := cross_color hv hu
  have he : Set.range (cross u v) = Set.range (cross v u) := by
    refine hc _ _ j h1.injective h2.injective (by simp [cross, hj]) ?_ ?_ <;>
      funext i <;> rw [cross_total, cross_total]
    · rw [hu' i, hv' i, add_comm]
    · exact delta_eq g (recover j g hj hd) i
  funext i
  have hx : cross u v i ∈ Set.range (cross v u) := by rw [← he]; exact ⟨i,rfl⟩
  obtain ⟨l,hl⟩ := hx
  have hil := congrArg c hl
  rw [h1 i, h2 l] at hil
  subst l
  unfold cross at hl
  split at hl
  · exact hl.symm
  · exact hl

private def record (j : Slots s) (g : A → Word b) (p : Tuple s A × (A → Slots s)) :=
  (digit j g p.1, p.1 j, paint p.1 p.2, p.2 ∘ p.1)

variable [Fintype A]

private theorem decoder (j : Slots s) {f : A → Word a} {g : A → Word b} (hc : Shared s f g) :
    Set.InjOn (record j g) ↑(simple s f ×ˢ univ : Finset (Tuple s A × (A → Slots s))) := by
  rintro ⟨u,c⟩ hp ⟨v,d⟩ hq he
  simp only [mem_coe, mem_product, simple, mem_filter, mem_hits, mem_univ, and_true] at hp hq
  simp only [record, Prod.mk.injEq] at he
  obtain ⟨h1,hj,h2,h3⟩ := he
  have h : u = v := hc.separate (painted hp.2 c)
    (by rw [h2]; exact painted hq.2 d) hp.1 hq.1 j hj h1
  subst v
  rw [restore h2 h3]

theorem packing_for_item (j : Slots s) {f : A → Word a} {g : A → Word b} (hc : Shared s f g)
    (w : A → (Fin b → Count s) → ℝ) (hw : ∀ x z, 0 ≤ w x z) :
    ∑ u ∈ simple s f, w (u j) (digit j g u) ≤ labels s * ∑ x, ∑ z, w x z := by
  let _ : Nonempty (Slots s) := ⟨j⟩
  let S := simple s f ×ˢ (univ : Finset (A → Slots s))
  let Y := (Fin b → Count s) × A × (A → Slots s) × (Slots s → Slots s)
  have he := sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (record j g)))
    (f := fun z : Y ↦ w z.2.1 z.1) (fun z _ _ ↦ hw _ _)
  rw [sum_image (decoder j hc), sum_product, Fintype.sum_prod_type] at he
  simp_rw [Fintype.sum_prod_type (α₁ := A)] at he
  simp only [record, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, ← mul_sum] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
    (Fintype.card_pos (α := A → Slots s)) : (0:ℝ) < _)
  unfold labels
  rw [sum_comm (s := (univ : Finset (Fin b → Count s))) (t := (univ : Finset A))] at he
  exact he.trans_eq (by ring)

theorem packing (j : Slots s) {f : A → Word a} {g : A → Word b} (hc : Shared s f g)
    (w : (Fin b → Count s) → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ u ∈ simple s f, w (digit j g u) ≤ labels s * Fintype.card A * ∑ z, w z := by
  have he := packing_for_item j hc (fun _ z ↦ w z) (fun _ z ↦ hw z)
  rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at he

end OddPacking

end TruthMines.Core.InformationTheory.SubsetSum
