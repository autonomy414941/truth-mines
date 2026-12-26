module

public import TruthMines.Results.FixedOrderBases.LinearRows

/-! # The translation constraint eliminates a coordinate up to bounded carries -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I : Type} [Fintype I] {h N : ℕ} {p : Fin h → ℕ} [∀ j, NeZero (p j)]
    (e : I ↪ Fin h) (r : I) (b : Finset I)

private lemma kill (d : T → Fin h → ℤ) (i : I) (u : T → Fin N)
    (S : Finset T) (hd : ∀ l ∈ S, form e r i (d l) = 0) :
    form e r i (∑ l ∈ S, dig (u l) • d l) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [form]
  | @insert l S hl ih =>
    rw [sum_insert hl, form_add, form_smul, hd l (mem_insert_self ..), smul_zero, zero_add]
    exact ih fun j hj => hd j (mem_insert_of_mem hj)

omit [∀ j, NeZero (p j)] in
private lemma vary (hr : r ∉ b) (x : Rows p) :
    (∑ i, form e r i (rep (if i ∈ b then x else 0))) = ∑ i ∈ b, rep x (e i) := by
  conv_rhs => rw [← show univ.filter (fun i => i ∈ b) = b by ext; simp, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ b
  · have hir : i ≠ r := fun he => hr (he ▸ hi)
    simp [hi, form, hir]
  · simp [hi, form, rep]

/-- At fixed offsets and carries, the sum of the indexed coordinates of the
translation over b is fixed. -/
theorem translation_constraint [Fintype T] (hr : r ∉ b) (hp : ∀ j, N ≤ p j)
    (d : T → Fin h → ℤ) (P : I → Finset T)
    (hd : ∀ l i, l ∈ P i → form e r i (d l) = 0)
    (v : I → Rows p) (x : Rows p) (hx : Concurrent (point (N := N) p d) P b v x) :
    ∃ k : I → Fin h → Fin (2 * carryBound d + 1),
      (∑ i, form e r i (rep (v i))) + (∑ i ∈ b, rep x (e i)) +
        (∑ i, form e r i (carryVec p (k i))) = 0 := by
  obtain ⟨y, hy⟩ := hx
  choose u hu using hy
  choose k hk using fun i => lift_equation hp d (P i) _ _ _ (u i) (hu i)
  refine ⟨k, ?_⟩
  rw [← vary e r b hr, ← sum_add_distrib, ← sum_add_distrib, ← form_sum e r (rep y)]
  apply sum_congr rfl
  intro i _
  rw [hk i, form_add, form_add, form_add, kill e r d i (u i) _ (fun l hl => hd l i hl),
    add_zero]

omit [Fintype I] in
/-- Overwrite one coordinate. The stored value of the linear constraint
suffices to undo the overwrite. -/
theorem rare_coordinate {K : Type} [Fintype K] {ε : ℝ} (s : I) (hs : s ∈ b)
    (hk : (Fintype.card K : ℝ) ≤ ε * p (e s)) (A : Rows p → Prop) (g : K → ℤ)
    (ha : ∀ x, A x → ∃ k, (∑ i ∈ b, rep x (e i)) = g k) : Rare ε A := by
  choose k h using fun x : {x // A x} => ha x.val x.property
  let f (z : {x // A x} × ZMod (p (e s))) : K × Rows p :=
    (k z.1, Function.update z.1.val (e s) z.2)
  have hf : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, a'⟩ he
    obtain ⟨hk, hxy⟩ := Prod.mk.inj he
    have hu : ∀ j, j ≠ e s → x.val j = y.val j := by
      intro j hj
      simpa only [Function.update_of_ne hj] using congrFun hxy j
    have hab : a = a' := by simpa using congrFun hxy (e s)
    have ht := (h x).trans ((congrArg g hk).trans (h y).symm)
    have he' : (∑ i ∈ b.erase s, rep x.val (e i)) = ∑ i ∈ b.erase s, rep y.val (e i) :=
      sum_congr rfl fun i hi => by unfold rep; rw [hu _ (e.injective.ne (mem_erase.mp hi).1)]
    rw [← sum_erase_add _ _ hs, ← sum_erase_add _ (fun i => rep y.val (e i)) hs, he'] at ht
    have hz : x.val (e s) = y.val (e s) :=
      ZMod.val_injective _ (Int.ofNat_inj.mp (add_left_cancel ht))
    exact Prod.ext (Subtype.ext (funext fun j => by
      by_cases hj : j = e s
      · exact hj.symm ▸ hz
      · exact hu j hj)) hab
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_subtype] at hh
  rw [Rare, hits_filter]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < p (e s) by exact_mod_cast NeZero.pos _)
  calc
    _ ≤ (Fintype.card K : ℝ) * Fintype.card (Rows p) := by exact_mod_cast hh
    _ ≤ ε * p (e s) * Fintype.card (Rows p) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

end TruthMines.Results.FixedOrderBases
