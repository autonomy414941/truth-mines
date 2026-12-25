module

public import TruthMines.Results.SevenQuadratics.OuterRows

/-!
Prescribing two shifts and two bins restricts the numerator to a bounded
number of fibers of multiplication by the pivot. For each sample the
remaining three independent rows have the spacing gain.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {Q : Form} {i j : I} {M X q J : ℕ} [NeZero M] [NeZero X]
  {U : Finset (Shift M X)} {k : Sample M X} {r : Sample M X → ℕ}
  {u v : ℤ} {z w : ZMod X}

def Form.frameCost (Q : Form) (i : I) :=
  rowCost (rowSize Q.a) * rowCost (rowSize Q.b) * rowCost (rowSize (Q.N i))

lemma frame_count (hQ : Q.Generic) (hij : i ≠ j)
    (ht : ∀ s ∈ U, tested Q s) (hk : ∀ s ∈ U, s.1 = k)
    (ha : Arc k q J (r k)) (hu : ∀ s ∈ U, s.2 i = u) (hv : ∀ s ∈ U, s.2 j = v)
    (hz : ∀ s ∈ U, slot Q i s = z) :
    (q*J)^3 * #U ≤ Q.frameCost i * X^3 := by
  let T := fun l : V ℤ ↦ U.image fun s ↦ row l s.2
  have hc (l : V ℤ) (c : ℤ) (h : ∀ s ∈ U, Near s.1 (row l s.2) c 1) :
      q*J*#(T l) ≤ rowCost (rowSize l) * X := by
    apply near_rows ha (c := c)
    · intro y hy
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
      exact row_size (tested_data _ (ht s hs)).1 l
    · intro y hy
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
      rw [← hk s hs]
      exact h s hs
  have hc1 := hc Q.a 0 fun s hs ↦ (tested_data Q (ht s hs)).2.1
  have hc2 := hc Q.b 0 fun s hs ↦ (tested_data Q (ht s hs)).2.2
  have hc3 := hc (Q.N i) (center M X z) fun s hs ↦ by
    rw [← hz s hs]; exact slot_near Q i s
  have hcard : #U ≤ #((T Q.a ×ˢ T Q.b) ×ˢ T (Q.N i)) := by
    apply count_inj (fun s : Shift M X ↦ ((row Q.a s.2,row Q.b s.2),row (Q.N i) s.2))
    · intro s hs
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hs,mem_image_of_mem _ hs⟩,
        mem_image_of_mem _ hs⟩
    intro s hs t hst he
    simp only [Prod.mk.injEq] at he
    apply Prod.ext ((hk s hs).trans (hk t hst).symm)
    funext l
    have hl := frame_fiber Q (l := L i) (m := L j) (n := Q.N i)
      (x := s.2) (y := t.2) (by rw [row_L,row_L,hu s hs,hu t hst])
      (by rw [row_L,row_L,hv s hs,hv t hst]) he.2 he.1.1 he.1.2 l
    exact mul_left_cancel₀ (hQ.pair_det i j hij) hl
  rw [card_product,card_product] at hcard
  calc
    _ ≤ (q*J)^3 * (#(T Q.a) * #(T Q.b) * #(T (Q.N i))) := Nat.mul_le_mul_left _ hcard
    _ = (q*J*#(T Q.a)) * (q*J*#(T Q.b)) * (q*J*#(T (Q.N i))) := by ring
    _ ≤ (rowCost (rowSize Q.a) * X) * (rowCost (rowSize Q.b) * X) *
        (rowCost (rowSize (Q.N i)) * X) := Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hc3
    _ = _ := by unfold Form.frameCost; ring

def Form.outerCost (Q : Form) (M : ℕ) :=
  1 + ∑ i, ∑ j, Q.frameCost i * sampleCost M (Q.pivotSize i j) (Q.pivotError i j)

lemma pivot_cast (Q : Form) (i j : I) (u v : ℤ) (q : ℕ) :
    ((Q.pivot i j u v : ℤ) : ZMod q) = Q.pivot i j (u:ZMod q) (v:ZMod q) := by
  simp only [Form.pivot,Int.cast_id,Int.cast_add,Int.cast_mul]

lemma outer_fiber [NeZero q] (hQ : Q.Generic) (hij : i ≠ j)
    (ht : ∀ s ∈ U, tested Q s) (ha : ∀ s ∈ U, Arc s.1 q J (r s.1))
    (hu' : u ∈ spanBox X) (hv' : v ∈ spanBox X)
    (hu : ∀ s ∈ U, s.2 i = u) (hv : ∀ s ∈ U, s.2 j = v)
    (hz : ∀ s ∈ U, slot Q i s = z) (hw : ∀ s ∈ U, slot Q j s = w) :
    (q*J)^3 * #U ≤ Q.outerCost M * cost (Q.pivot i j (u:ZMod q) (v:ZMod q)) * X^3 := by
  let T := U.image Prod.fst
  have hat : ∀ k ∈ T, Arc k q J (r k) := by
    intro k hk
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
    exact ha s hs
  have hn : ∀ k ∈ T, Near k (Q.pivot i j u v)
      (Q.pivotCenter i j M X z w) (Q.pivotError i j) := by
    intro k hk
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
    rw [← hu s hs,← hv s hs,← hz s hs,← hw s hs]
    exact pivot_near Q i j (ht s hs)
  have hc := near_samples hat (pivot_size Q i j hu' hv') hn
  rw [pivot_cast] at hc
  let A := fun i j ↦ Q.frameCost i * sampleCost M (Q.pivotSize i j) (Q.pivotError i j)
  have hA : A i j ≤ Q.outerCost M := by
    unfold Form.outerCost
    exact ((single_le_sum (f := A i) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f := fun i ↦ ∑ j, A i j) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ i))).trans (Nat.le_add_left _ _)
  let m := cost (Q.pivot i j (u:ZMod q) (v:ZMod q))
  calc
    _ ≤ Q.frameCost i * X^3 * #T := by
      apply count_cover (fun s k ↦ s.1 = k)
        (fun s hs ↦ ⟨s.1,mem_image_of_mem _ hs,rfl⟩)
      intro k hk V hV he
      exact frame_count hQ hij (fun s hs ↦ ht s (hV hs)) he (hat k hk)
        (fun s hs ↦ hu s (hV hs)) (fun s hs ↦ hv s (hV hs)) (fun s hs ↦ hz s (hV hs))
    _ ≤ Q.frameCost i * X^3 * (sampleCost M (Q.pivotSize i j) (Q.pivotError i j) * m) :=
      Nat.mul_le_mul_left _ hc
    _ = A i j * m * X^3 := by unfold A; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m hA)

end TruthMines.Results.SevenQuadratics
