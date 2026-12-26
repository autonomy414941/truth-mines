module

public import TruthMines.Results.CyclicTripleBasis.Statement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.Coprime.Lemmas

/-! # Counting the images of sum maps -/

@[expose] public section

open Finset

namespace TruthMines.Results.CyclicTripleBasis

variable {T U V G H : Type}

noncomputable def outputs [Fintype U] (f : U → G) : Finset G :=
  open Classical in univ.image f

@[simp] lemma mem_outputs [Fintype U] {x : G} {f : U → G} :
    x ∈ outputs f ↔ ∃ u, f u = x := by
  classical
  simp [outputs]

lemma card_outputs_le [Fintype U] (f : U → G) : (outputs f).card ≤ Fintype.card U := by
  classical
  exact card_image_le

lemma card_outputs_inj [Fintype U] {f : U → G} (h : Function.Injective f) :
    (outputs f).card = Fintype.card U := by
  classical
  exact card_image_of_injective _ h

lemma card_outputs_comp [Fintype U] (f : U → G) {g : G → H} (h : Function.Injective g) :
    (outputs (g ∘ f)).card = (outputs f).card := by
  classical
  unfold outputs
  rw [← image_image, card_image_of_injective _ h]

lemma outputs_lower [Fintype U] [Fintype V] {f : U → G} (g : V → U)
    (h : Function.Injective (f ∘ g)) : Fintype.card V ≤ (outputs f).card := by
  rw [← card_outputs_inj h]
  exact card_le_card fun _ h => by
    obtain ⟨v, rfl⟩ := mem_outputs.mp h
    exact mem_outputs.mpr ⟨g v, rfl⟩

lemma outputs_bound [Fintype U] [Fintype V] (f : U → G) (g : U → V)
    (h : ∀ u v, g u = g v → f u = f v) : (outputs f).card ≤ Fintype.card V := by
  classical
  have H (x : outputs f) := mem_outputs.mp x.2
  choose r hr using H
  suffices Function.Injective (g ∘ r) by
    simpa using Fintype.card_le_of_injective _ this
  intro x y he
  exact Subtype.ext ((hr x).symm.trans ((h _ _ he).trans (hr y)))

/-- All input triples, with a prescribed order of the three labels. -/
def sums [Add G] (A : T → U → G) (i j k : T) (x : U × U × U) : G :=
  A i x.1 + A j x.2.1 + A k x.2.2

noncomputable def sumCount [Fintype U] [Add G] (A : T → U → G) (i j k : T) :=
  (outputs (sums A i j k)).card

lemma sumCount_comm [Fintype U] [AddCommSemigroup G] (A : T → U → G) (i j k : T) :
    sumCount A i j k = sumCount A j i k := by
  unfold sumCount
  congr 1
  ext x
  simp only [mem_outputs]
  constructor <;> rintro ⟨⟨a, b, c⟩, rfl⟩ <;> exact ⟨(b, a, c), by simp [sums, add_comm]⟩

lemma sumCount_rotate [Fintype U] [AddCommSemigroup G] (A : T → U → G) (i j k : T) :
    sumCount A i j k = sumCount A j k i := by
  unfold sumCount
  congr 1
  ext x
  simp only [mem_outputs]
  constructor
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨(b, c, a), by simp [sums, add_comm, add_left_comm]⟩
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨(c, a, b), by simp [sums, add_comm, add_left_comm]⟩

lemma sumCount_inj [Fintype U] [Add G] {A : T → U → G} {i j k : T}
    (h : Function.Injective (sums A i j k)) :
    sumCount A i j k = Fintype.card U ^ 3 := by
  rw [sumCount, card_outputs_inj h, Fintype.card_prod, Fintype.card_prod]
  ring

/-- Two pairs with a common label. The remaining labels may coincide. -/
def overlap [AddCommGroup G] (A : T → U → G) (i j w : T) (x : U × U × U × U) : G :=
  A i x.1 - A j x.2.1 + (A w x.2.2.1 - A w x.2.2.2)

abbrev ThreePairs (T : Type) := (T × T) × (T × T) × (T × T)

def pairSum [Add G] (A : T → U → G) (i : T × T) (x : U × U) : G :=
  A i.1 x.1 + A i.2 x.2

def differences [AddCommGroup G] (x : G × G × G) : G × G :=
  (x.1 - x.2.2, x.2.1 - x.2.2)

/-- The pairs of differences that allow three sums to have a common translate. -/
def concurrence [AddCommGroup G] (A : T → U → G) (i : ThreePairs T)
    (x : ThreePairs U) : G × G :=
  differences (pairSum A i.1 x.1, pairSum A i.2.1 x.2.1, pairSum A i.2.2 x.2.2)

variable [Fintype U] [AddCommGroup G] [AddCommGroup H]

lemma sumCount_map (e : G ≃+ H) (A : T → U → G) (i j k : T) :
    sumCount (fun i u => e (A i u)) i j k = sumCount A i j k := by
  have h := card_outputs_comp (sums A i j k) e.injective
  unfold sumCount
  rw [← h]
  congr 2
  ext
  simp [sums]

lemma overlap_map (e : G ≃+ H) (A : T → U → G) (i j w : T) :
    (outputs (overlap (fun i u => e (A i u)) i j w)).card =
    (outputs (overlap A i j w)).card := by
  have h := card_outputs_comp (overlap A i j w) e.injective
  rw [← h]
  congr 2
  ext
  simp [overlap]

lemma concurrence_map (e : G ≃+ H) (A : T → U → G) (i : ThreePairs T) :
    (outputs (concurrence (fun j u => e (A j u)) i)).card =
    (outputs (concurrence A i)).card := by
  have h := card_outputs_comp (concurrence A i) (e.toEquiv.prodCongr e.toEquiv).injective
  rw [← h]
  congr 2
  ext <;> simp [concurrence, differences, pairSum]

end TruthMines.Results.CyclicTripleBasis
