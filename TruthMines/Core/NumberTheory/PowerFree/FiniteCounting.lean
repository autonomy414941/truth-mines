module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Finite covering and dyadic counting bounds

A numerical bound on every finite subset of a predicate, with the existing
cover, product, image, and dyadic summation estimates, independent of the
underlying arithmetic problem.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree.FiniteCounting

open Filter Finset Real
open scoped Classical Topology

section
variable {α β : Type} {P Q : α → Prop} {A B : ℝ}

def Bound (P : α → Prop) (A : ℝ) :=
  ∀ s : Finset α, (∀ x ∈ s, P x) → (#s : ℝ) ≤ A

lemma Bound.weaken (h : Bound P A) (he : A ≤ B) : Bound P B :=
  fun s hs => (h s hs).trans he

lemma Bound.mono (h : Bound P A) (he : ∀ x, Q x → P x) : Bound Q A :=
  fun s hs => h s (fun x hx => he x (hs x hx))

lemma Bound.of_subset {s : Finset α} (hs : ∀ x, P x → x ∈ s) (h : (#s : ℝ) ≤ A) : Bound P A :=
  fun _ hu => (Nat.cast_le.mpr (card_le_card fun x hx => hs x (hu x hx))).trans h

lemma Bound.or (h : Bound P A) (k : Bound Q B) : Bound (fun x => P x ∨ Q x) (A+B) := by
  intro s hs
  have hh := h (s.filter P) (fun _ hx => (mem_filter.mp hx).2)
  have hk := k (s.filter fun x => ¬P x) (fun x hx =>
    (hs x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  exact add_le_add hh hk

lemma Bound.union {t : Finset β} {R : β → α → Prop} {w : β → ℝ}
    (h : ∀ i ∈ t, Bound (R i) (w i)) :
    Bound (fun x => ∃ i ∈ t, R i x) (∑ i ∈ t, w i) := by
  intro s hs
  have hi : s ⊆ t.biUnion (fun i => s.filter (R i)) := by
    intro x hx
    obtain ⟨i,hi,hr⟩ := hs x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hr⟩⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hi).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  exact sum_le_sum fun i hi => h i hi _ (fun x hx => (mem_filter.mp hx).2)

lemma Bound.uniform {t : Finset β} {R : β → α → Prop} (h : ∀ i ∈ t, Bound (R i) A) :
    Bound (fun x => ∃ i ∈ t, R i x) (#t * A) := by
  simpa only [sum_const,nsmul_eq_mul] using Bound.union (w := fun _ => A) h

lemma eventually_linear (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C * X ≤ ε * X^2 := by
  filter_upwards [eventually_ge_atTop (C/ε),eventually_ge_atTop 0] with X hX hp
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' he).mp hX) hp

lemma eventually_constant (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C ≤ ε * X^2 := by
  filter_upwards [eventually_linear |C| he,eventually_ge_atTop 1] with X hx hX
  exact (le_abs_self C).trans ((le_mul_of_one_le_right (abs_nonneg _) hX).trans hx)
end

def geometric (q : ℝ) := (1-(2 : ℝ)^q)⁻¹

lemma geometric_pos {q : ℝ} (hq : q < 0) : 0 < geometric q :=
  inv_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) hq))

theorem dyadic_sum {ι : Type*} (w u : ι → ℝ) {q C T : ℝ}
    (hq : q < 0) (hc : 0 ≤ C) (ht : 1 ≤ T) (S : Finset ι) (h : ∀ i ∈ S, T ≤ u i)
    (hb : ∀ B : ℝ, T ≤ B → ∀ s ⊆ S, (∀ i ∈ s, B ≤ u i ∧ u i ≤ 2*B) →
      ∑ i ∈ s, w i ≤ C * B^q) :
    ∑ i ∈ S, w i ≤ geometric q * C * T^q := by
  have hg := geometric_pos hq
  have he : 1 + geometric q * (2 : ℝ)^q = geometric q := by
    have hu : 0 < 1-(2 : ℝ)^q := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) hq)
    unfold geometric
    field_simp
    ring
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hn
    · rw [h0,sum_empty]; positivity
    obtain ⟨i,hi,hu⟩ := S.exists_min_image u hn
    have ht' := h i hi
    have hp := ht.trans ht'
    let f j := u j ≤ 2*u i
    have hl := hb (u i) ht' (S.filter f) (filter_subset ..) (fun j hj =>
      ⟨hu j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    have hs : S.filter (fun j => ¬f j) ⊂ S :=
      filter_ssubset.mpr ⟨i,hi,not_not.mpr (by unfold f; linarith)⟩
    have hr := ih _ hs (T := 2*u i) (by linarith)
      (fun j hj => le_of_not_ge (mem_filter.mp hj).2)
      (fun B hB s hsub => hb B (by linarith) s (hsub.trans hs.1))
    rw [← sum_filter_add_sum_filter_not S f]
    apply (add_le_add hl hr).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ht) ht' hq.le) (mul_nonneg hg.le hc))
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ u i)]
    apply le_of_eq
    calc
      _ = (1 + geometric q * (2 : ℝ)^q) * C * (u i)^q := by ring
      _ = _ := by rw [he]

section
variable {α β : Type} {P : α → Prop} {Q : β → Prop} {A B : ℝ}

lemma Bound.map [Nonempty α] (h : Bound P A) (f : α → β) :
    Bound (fun y => ∃ x, P x ∧ f x = y) A := by
  intro s hs
  choose! g hg he using hs
  have hi : Set.InjOn g ↑s := by
    intro x hx y hy hxy
    rw [← he x hx,← he y hy,hxy]
  rw [← card_image_of_injOn hi]
  apply h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hg y hy

lemma Bound.index [Nonempty α] (h : Bound P A) {R : α → β → Prop}
    (hb : 0 ≤ B) (k : ∀ i, P i → Bound (R i) B) :
    Bound (fun y => ∃ i, P i ∧ R i y) (A*B) := by
  intro s hs
  choose! g hg he using hs
  have hi : (#(s.image g) : ℝ) ≤ A := by
    apply h
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact hg _ hy
  apply le_trans _ (mul_le_mul_of_nonneg_right hi hb)
  refine Bound.uniform (R := R) ?_ s fun y hy => ⟨g y,mem_image_of_mem _ hy,he y hy⟩
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact k _ (hg y hy)

lemma Bound.dyadic (u : α → ℝ) {C T q : ℝ}
    (hq : q < 0) (hc : 0 ≤ C) (ht : 1 ≤ T)
    (h : ∀ H : ℝ, T ≤ H → Bound (fun i => P i ∧ H ≤ u i ∧ u i ≤ 2*H) (C * H^q)) :
    Bound (fun i => P i ∧ T ≤ u i) (geometric q * C * T^q) := by
  intro s hs
  have hh := dyadic_sum (fun _ => 1) u hq hc ht s (fun i hi => (hs _ hi).2) (by
    intro B hB t hsub hb
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact h B hB t (fun i hi => ⟨(hs _ (hsub hi)).1,hb i hi⟩))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using hh

lemma Bound.product (h : Bound P A) (k : Bound Q B) :
    Bound (fun z : α × β => P z.1 ∧ Q z.2) (A*B) := by
  intro s hs
  have hi : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hi))
  rw [card_product,Nat.cast_mul]
  have h₁ : (#(s.image Prod.fst) : ℝ) ≤ A := by
    apply h
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hs _ hz).1
  apply mul_le_mul h₁ _ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₁)
  apply k
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (hs _ hz).2

lemma Bound.naturals {H : ℝ} (hH : 0 ≤ H) :
    Bound (fun y : ℕ => 1 ≤ y ∧ (y : ℝ) ≤ H) H := by
  refine Bound.of_subset (s := Icc 1 ⌊H⌋₊) (fun y hy =>
    mem_Icc.mpr ⟨hy.1,Nat.le_floor hy.2⟩) ?_
  simpa using Nat.floor_le hH
end

end TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
