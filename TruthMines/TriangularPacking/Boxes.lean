module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.TriangularPacking

/-!
## Packing two-element sets in three factors

The choice of a bit on each axis picks out a point. Injectivity
in the box index and all three bits says both that the sides really
have size two and that no two boxes have a common point.
-/

abbrev Region (X : Type) := X → X → X → Prop

structure Box (X : Type) where
  x : Bool → X
  y : Bool → X
  z : Bool → X

variable {X Y I : Type} {P Q R : Region X} {m n : ℕ}

def Packing (b : I → Box X) : Prop :=
  ∀ i j a b' c d e f,
    (b i).x a = (b j).x d → (b i).y b' = (b j).y e → (b i).z c = (b j).z f →
    i = j ∧ a = d ∧ b' = e ∧ c = f

def Fits (R : Region X) (m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → Box X),
    Fintype.card I = m ∧ Packing b ∧
    ∀ i a d c, R ((b i).x a) ((b i).y d) ((b i).z c)

/-- Feasibility in the full grid of width `n`. -/
def Feasible (n m : ℕ) := Fits (fun (_ _ _ : Fin n) => True) m

def bound (n : ℕ) := n * (n * (n / 2) / 2) / 2

/-- Count a family by its fibers over an axis. -/
private theorem sliced [Fintype I] [Fintype X] [DecidableEq X] (g : I → Bool → X)
    (h : ∀ x, Fintype.card {p : I × Bool // g p.1 p.2 = x} ≤ n) :
    Fintype.card I ≤ Fintype.card X * n / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← Fintype.card_bool, ← Fintype.card_prod,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : I × Bool => g p.1 p.2),
    Fintype.card_sigma]
  exact (sum_le_sum (g := fun _ => n) fun i _ => h i).trans_eq (by simp)

theorem upper (h : Feasible n m) : m ≤ bound n := by
  obtain ⟨I, inst, b, rfl, hb, _⟩ := h
  unfold bound
  conv_rhs => rw [← Fintype.card_fin n]
  apply sliced (fun i => (b i).x)
  intro x
  let A := {p : I × Bool // (b p.1).x p.2 = x}
  apply sliced (fun p : A => (b p.1.1).y)
  intro y
  let B := {q : A × Bool // (b q.1.1.1).y q.2 = y}
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← Fintype.card_bool, ← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun p : B × Bool => (b p.1.1.1.1.1).z p.2)
  rintro ⟨⟨⟨⟨⟨i, a⟩, ha⟩, t⟩, ht⟩, c⟩ ⟨⟨⟨⟨⟨j, d⟩, hd⟩, e⟩, he⟩, f⟩ hz
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    hb i j a t c d e f (ha.trans hd.symm) (ht.trans he.symm) hz
  rfl

theorem Fits.mono (h : Fits P m) (g : ∀ x y z, P x y z → Q x y z) : Fits Q m := by
  obtain ⟨I, inst, b, hc, hp, hr⟩ := h
  exact ⟨I, inst, b, hc, hp, fun i a d c => g _ _ _ (hr i a d c)⟩

theorem Fits.map (h : Fits P m) {T : Region Y}
    {f g k : X → Y} (hf : Function.Injective f) (hg : Function.Injective g)
    (hk : Function.Injective k) (hm : ∀ x y z, P x y z → T (f x) (g y) (k z)) :
    Fits T m := by
  obtain ⟨I, inst, b, hc, hp, hr⟩ := h
  exact ⟨I, inst, fun i => ⟨f ∘ (b i).x, g ∘ (b i).y, k ∘ (b i).z⟩, hc,
    fun i j a t c d e l hx hy hz => hp i j a t c d e l (hf hx) (hg hy) (hk hz),
    fun i a d c => hm _ _ _ (hr i a d c)⟩

theorem Fits.full [Fintype X] (h : Fits P m) (hc : Fintype.card X = n) :
    Feasible n m := by
  let e := Fintype.equivFinOfCardEq hc
  exact h.map e.injective e.injective e.injective (fun _ _ _ _ => trivial)

theorem Fits.combine (h : Fits P m) (k : Fits Q n)
    (hd : ∀ x y z, P x y z → Q x y z → False)
    (hp : ∀ x y z, P x y z → R x y z) (hq : ∀ x y z, Q x y z → R x y z) :
    Fits R (m + n) := by
  obtain ⟨I, inst, b, hc, hb, hr⟩ := h
  obtain ⟨J, inst', b', hc', hb', hr'⟩ := k
  refine ⟨I ⊕ J, inferInstance, Sum.elim b b', by simp [hc, hc'], ?_, ?_⟩
  · rintro (i|i) (j|j) a t c d e f hx hy hz
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hb i j a t c d e f hx hy hz
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have h₁ := hr i a t c
      simp only [Sum.elim_inl, Sum.elim_inr] at hx hy hz
      rw [hx, hy, hz] at h₁
      exact (hd _ _ _ h₁ (hr' j d e f)).elim
    · have h₁ := hr' i a t c
      simp only [Sum.elim_inl, Sum.elim_inr] at hx hy hz
      rw [hx, hy, hz] at h₁
      exact (hd _ _ _ (hr j d e f) h₁).elim
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hb' i j a t c d e f hx hy hz
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro (i|i) a t c
    · exact hp _ _ _ (hr i a t c)
    · exact hq _ _ _ (hr' i a t c)

theorem Fits.zero (R : Region X) : Fits R 0 :=
  ⟨Empty, inferInstance, Empty.elim, by simp, fun i => i.elim, fun i => i.elim⟩

theorem Fits.family (s : Finset I) (P : I → Region X) (w : I → ℕ)
    (h : ∀ i ∈ s, Fits (P i) (w i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ x y z, P i x y z → P j x y z → i = j) :
    Fits (fun x y z => ∃ i ∈ s, P i x y z) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; apply Fits.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have sub : ∀ j ∈ s, j ∈ insert i s := fun j hj => mem_insert_of_mem hj
    refine (h i (mem_insert_self ..)).combine
      (ih (fun j hj => h j (sub j hj)) (fun k hk j hj => hd k (sub k hk) j (sub j hj)))
      ?_ (fun _ _ _ hp => ⟨i, mem_insert_self .., hp⟩) ?_
    · rintro x y z hp ⟨j, hj, hq⟩
      exact hi ((hd i (mem_insert_self ..) j (sub j hj) x y z hp hq).symm ▸ hj)
    · rintro x y z ⟨j, hj, hp⟩
      exact ⟨j, sub j hj, hp⟩

end TruthMines.TriangularPacking
