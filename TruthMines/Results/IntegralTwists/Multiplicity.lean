module

public import TruthMines.Results.IntegralTwists.Twists

/-!
# Comparing the image and the number of inputs

A representation lost by passing to distinct labels has a second
representation with the same label. We charge all non-isolated
representations to ordered pairs. The small-factor sum then has a
two-sided comparison with the full set of twist labels.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def colliding (F : ℤ[X]) (k : ℕ) (X : ℝ) (y v : ℕ) :=
  ((inputs F k X y) ×ˢ (inputs F k X v)).filter fun i =>
    label F k y i.1 = label F k v i.2 ∧ (y,i.1) ≠ (v,i.2)

private lemma loss (F : ℤ[X]) (k : ℕ) (X : ℝ) (Y : Finset ℕ) :
    ∑ y ∈ Y, #(inputs F k X y) ≤
      #(collected F k X Y) + ∑ y ∈ Y, ∑ v ∈ Y, #(colliding F k X y v) := by
  let I := inputs F k X
  let f := label F k
  let P (y : ℕ) (x : ℤ) := ∀ v ∈ Y, ∀ z ∈ I v, f y x = f v z → (y,x) = (v,z)
  have he (y : ℕ) : #(I y) = #((I y).filter (P y)) + #((I y).filter fun x => ¬P y x) :=
    (card_filter_add_card_filter_not (P y)).symm
  have ha : ∑ y ∈ Y, #((I y).filter (P y)) ≤ #(collected F k X Y) := by
    let s (y : ℕ) := (I y).filter (P y)
    rw [← card_sigma (σ := fun _ => ℤ) Y s]
    apply card_le_card_of_injOn (fun i : Σ _ : ℕ, ℤ => f i.1 i.2)
    · intro i hi
      obtain ⟨hy,hx⟩ := mem_sigma.mp hi
      exact mem_collected.mpr ⟨_,hy,_,(mem_filter.mp hx).1,rfl⟩
    · intro i hi j hj h
      obtain ⟨_,hx⟩ := mem_sigma.mp hi
      obtain ⟨hv,hz⟩ := mem_sigma.mp hj
      have hh := (mem_filter.mp hx).2 j.1 hv j.2 (mem_filter.mp hz).1 h
      exact Sigma.ext (Prod.mk.inj hh).1 (heq_of_eq (Prod.mk.inj hh).2)
  have hb (y : ℕ) : #((I y).filter fun x => ¬P y x) ≤ ∑ v ∈ Y, #(colliding F k X y v) := by
    let A (v : ℕ) := (colliding F k X y v).image Prod.fst
    apply le_trans _ (show #(Y.biUnion A) ≤ _ from
      card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
    apply card_le_card
    intro x h
    obtain ⟨hx,hp⟩ := mem_filter.mp h
    unfold P at hp
    push Not at hp
    obtain ⟨v,hv,z,hz,he,hne⟩ := hp
    exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨(x,z),mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,hz⟩,he,hne⟩,rfl⟩⟩
  rw [sum_congr rfl (fun y (_ : y ∈ Y) => he y),sum_add_distrib]
  exact Nat.add_le_add ha (sum_le_sum fun y _ => hb y)

def total (F : ℤ[X]) (k : ℕ) (X : ℝ) (Y : Finset ℕ) :=
  ∑ y ∈ Y, (#(inputs F k X y) : ℝ)

variable {F : ℤ[X]} {k : ℕ}

theorem duplicates (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 0 < k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
      total F k X (small T) ≤ (#(tags F k (X^F.natDegree)) : ℝ) +
        C * X^ε * T^(cost (exponent F k)+ε) := by
  obtain ⟨C,hC,h⟩ := pair_sum hF hn hk he
  refine ⟨C,hC,?_⟩
  intro X T hX ht
  have hn' : 0 < F.natDegree := by omega
  have hp := (zero_lt_one.trans_le hX).le
  have hu (y) (hy : y ∈ small T) := ((mem_small (zero_lt_one.trans_le ht).le).mp hy).1
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (loss F k X (small T))
  simp only [Nat.cast_add,Nat.cast_sum] at h₁
  apply h₁.trans
  apply add_le_add (Nat.cast_le.mpr (card_le_card (collected_subset hn' hp hu)))
  apply h X T hX ht (colliding F k X)
  intro y hy v hv i hi
  obtain ⟨h',hl,hne⟩ := mem_filter.mp hi
  obtain ⟨hx,hz⟩ := mem_product.mp h'
  exact label_collision hn' hk.ne' hp (hu y hy) (hu v hv) hx hz hl hne

theorem cover_by_total (hn : 0 < F.natDegree) (k : ℕ) {X T : ℝ} (hX : 0 ≤ X) (ht : 0 ≤ T) :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, T < (y : ℝ)) ∧
      (#(tags F k (X^F.natDegree)) : ℝ) ≤ total F k X (small T) + total F k X Y := by
  obtain ⟨Z,hz,he⟩ := finite_cover hn hX k
  refine ⟨Z.filter (fun y => T < (y : ℝ)), fun _ h => (mem_filter.mp h).2,?_⟩
  have hu : #(collected F k X Z) ≤ ∑ y ∈ Z, #(inputs F k X y) :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  rw [he]
  apply (Nat.cast_le (α := ℝ) |>.mpr hu).trans
  rw [Nat.cast_sum, ← sum_filter_add_sum_filter_not Z (fun y => T < (y : ℝ)),add_comm]
  apply add_le_add _ le_rfl
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro y hy
  exact (mem_small ht).mpr ⟨hz y (mem_filter.mp hy).1,le_of_not_gt (mem_filter.mp hy).2⟩

end IntegralTwists
