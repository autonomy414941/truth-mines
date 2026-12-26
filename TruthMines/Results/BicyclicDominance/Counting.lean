module

public import TruthMines.Results.BicyclicDominance.Statement
import Mathlib.Tactic.Ring

/-!
# Counting via a triangular system with one exceptional row
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {m : ℕ} {V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- A choice of labels within the fibers of a homomorphism, with a common
alphabet of size exactly the cardinality of the kernel. -/
theorem labels (D : V →+ V) :
    ∃ c : V → D.ker, ∀ x y, D x = D y → c x = c y → x = y := by
  choose t ht using D.rangeRestrict_surjective
  have he (x : V) : D (t (D.rangeRestrict x)) = D x :=
    congrArg Subtype.val (ht (D.rangeRestrict x))
  refine ⟨fun x ↦ ⟨x - t (D.rangeRestrict x), by
    rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]⟩, ?_⟩
  intro x y h hc
  have hy : D.rangeRestrict x = D.rangeRestrict y := Subtype.ext h
  have hh : x - t (D.rangeRestrict x) = y - t (D.rangeRestrict y) :=
    congrArg Subtype.val hc
  rw [hy] at hh
  exact sub_left_injective hh

/-- All rows except the last prescribe the image of an unknown under D
in terms of the next unknown. The last row can be arbitrary. -/
theorem chain_bound [Finite V] (D : V →+ V) (B : W →+ W) (r : W → Fin (m+1) → V)
    (h : Function.Injective r)
    (hr : ∀ x y : B.ker, ∀ i : Fin m, r x i.succ = r y i.succ →
      D (r x i.castSucc) = D (r y i.castSucc)) :
    Nat.card B.ker ≤ Nat.card V * Nat.card D.ker ^ (m+1) := by
  obtain ⟨c,hc⟩ := labels D
  let f : B.ker → V × (Fin (m+1) → D.ker) :=
    fun x ↦ (r x (Fin.last m), fun i ↦ c (r x i))
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply h
    funext i
    induction i using Fin.reverseInduction with
    | last => exact congrArg Prod.fst he
    | cast i ih => exact hc _ _ (hr x y i ih) (congrFun (congrArg Prod.snd he) _)
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hf

theorem diagonal_count (D : V →+ V) (B : W →+ W) (r : W → Fin m → V)
    (h : Function.Bijective r) (hr : ∀ x i, r (B x) i = D (r x i)) (hz : r 0 = 0) :
    Nat.card B.ker = Nat.card D.ker ^ m := by
  let f : B.ker → Fin m → D.ker := fun x i ↦ ⟨r x i, by
    rw [AddMonoidHom.mem_ker, ← hr, AddMonoidHom.mem_ker.mp x.property, hz]
    rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (h.1 (funext (fun i ↦ congrArg Subtype.val (congrFun he i))))
    · intro y
      obtain ⟨x,hx⟩ := h.2 (fun i ↦ (y i).val)
      have he : B x = 0 := by
        apply h.1
        funext i
        rw [hr, hx, hz]
        exact (y i).property
      exact ⟨⟨x, he⟩, funext (fun i ↦ Subtype.ext (congrFun hx i))⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_fun, Nat.card_fin]

private theorem first_term (x m : ℕ) : (m+1)*x^m ≤ (x+1)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (m+1)*x^m*x + x^(m+1) := by ring
      _ ≤ (x+1)^(m+1)*x + (x+1)^(m+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right x ih) (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := by ring

/-- A loss of one block independent of the number of copies disappears
from the exponential growth rate. -/
theorem eliminate_loss {x y : ℕ} (hx : 0 < x) (k c : ℕ)
    (h : ∀ m : ℕ, k ≤ m+1 → y^(m+1) ≤ c*x^(m+1)) : y ≤ x := by
  by_contra! ht
  let m := c*x+k
  have he := (first_term x m).trans ((Nat.pow_le_pow_left ht _).trans (h m (by unfold m; omega)))
  rw [pow_succ' x m, ← mul_assoc] at he
  have hy := Nat.le_of_mul_le_mul_right he (pow_pos hx m)
  unfold m at hy
  omega


/-- Detect distinct inputs by their images under N. If D preserves
the kernel of N, each detected solution modulo that kernel contributes
to the lower bound for the order of the actual kernel of D. -/
theorem detected [Finite V] {α : Type} (D : V →+ V) (N : V →+ W)
    (h : ∀ x, N x = 0 → N (D x) = 0) (t : α → V)
    (hi : Function.Injective (N ∘ t)) (ht : ∀ a, N (D (t a)) = 0) :
    Nat.card α ≤ Nat.card D.ker := by
  obtain ⟨c,hc⟩ := labels D
  let f : α × N.ker → D.ker × N.ker := fun z ↦
    (c (t z.1 + z.2), ⟨D (t z.1 + z.2), by
      rw [AddMonoidHom.mem_ker, map_add, map_add, ht, h _ z.2.property, zero_add]⟩)
  have hf : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hz : t a + x = t b + y :=
      hc _ _ (congrArg (fun z ↦ z.2.val) he) (congrArg Prod.fst he)
    have hn := congrArg N hz
    rw [map_add, map_add, AddMonoidHom.mem_ker.mp x.property,
      AddMonoidHom.mem_ker.mp y.property, add_zero, add_zero] at hn
    obtain rfl := hi hn
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hz))
  have hn := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod] at hn
  exact Nat.le_of_mul_le_mul_right hn Nat.card_pos

end TruthMines.Results.BicyclicDominance
