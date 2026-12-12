module

public import TruthMines.RamseyMultiplicity.Planes
public import Mathlib.Data.Finset.Powerset

/-!
# Sampling a finite colouring from a quadratic space

Sampling allows repeated labels, even on a set of distinct graph vertices.
The average over all labellings restricts to the uniform average on any
given subset. We prove this by double counting translations.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset
variable {V : Type} [AddCommGroup V] {t N : ℕ}

noncomputable def indicator (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

theorem indicator_and (P Q : Prop) : indicator (P ∧ Q) = indicator P * indicator Q := by
  unfold indicator
  split_ifs <;> first | norm_num; done | tauto

def Hit (Q : Quadratic V) (c : ℚ) (z : Fin t → V) : Prop :=
  ∀ i j, i ≠ j → Q.q (z i + z j) = c

theorem hit_cons (Q : Quadratic V) (c : ℚ) (a : V) (z : Fin t → V) :
    Hit Q c ((Fin.consEquiv (fun _ : Fin (t+1) => V)) (a,z)) ↔
      (∀ i, Q.q (a + z i) = c) ∧ Hit Q c z := by
  simp [Hit, Fin.consEquiv_apply, Fin.forall_fin_succ, add_comm _ a, forall_and]
  exact fun h _ i _ => h i

theorem link_prod (Q : Quadratic V) (c : ℚ) (hc : c = 1 ∨ c = -1)
    (w : V → ℚ) (a : V) (z : Fin t → V) :
    ∏ i, link Q c w a (z i) =
      (∏ i, w (z i)) * (2^t * indicator (∀ i, Q.q (a + z i) = c)) := by
  simp only [link, prod_mul_distrib]
  by_cases h : ∀ i, Q.q (a + z i) = c
  · rcases hc with rfl|rfl <;> norm_num [indicator, h, show (1+1:ℚ) = 2 by norm_num]
  · have hh := h
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hz : 1 + c * Q.q (a + z i) = 0 := by
      rcases hc with rfl|rfl <;> rcases Q.sign (a+z i) with e|e <;>
        first | exact (hi e).elim | norm_num [e]
    have he : ∏ j, (1 + c * Q.q (a + z j)) = 0 := prod_eq_zero (mem_univ i) hz
    rw [he]
    simp [indicator, h]

section
variable [Fintype V]

theorem count_sum (Q : Quadratic V) (c : ℚ) (hc : c = 1 ∨ c = -1) (t : ℕ) (w : V → ℚ) :
    count Q c t w = ∑ z : Fin t → V,
      (∏ i, w (z i)) * 2^(t.choose 2) * indicator (Hit Q c z) := by
  induction t generalizing w with
  | zero => simp [count, indicator, Hit]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t+1) => V)).sum_comp, Fintype.sum_prod_type, count]
    apply sum_congr rfl
    intro a _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [link_prod Q c hc]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hit_cons, indicator_and, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

theorem uniform_sum (Q : Quadratic V) (c : ℚ) (hc : c = 1 ∨ c = -1) (t : ℕ) :
    ∑ z : Fin t → V, 2^(t.choose 2) * indicator (Hit Q c z) =
      Fintype.card (Fin t → V) * count Q c t (uniform V) := by
  rw [count_sum Q c hc, mul_sum]
  apply sum_congr rfl
  intro z _
  have hn : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_const,
    card_univ, inv_pow]
  field_simp

theorem restrict_sum (e : Fin t → Fin N) (he : Function.Injective e)
    (F : (Fin t → V) → ℚ) :
    (Fintype.card (Fin t → V) : ℚ) * (∑ f : Fin N → V, F (f ∘ e)) =
      Fintype.card (Fin N → V) * ∑ z, F z := by
  classical
  calc
    _ = ∑ z : Fin t → V, ∑ f : Fin N → V, F (z + f ∘ e) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro z _
      symm
      apply Fintype.sum_equiv (Equiv.addLeft (Function.extend e z (fun _ => 0)))
      intro f
      apply congrArg F
      funext i
      exact congrArg (· + f (e i)) (he.extend_apply z (fun _ => 0) i).symm
    _ = _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro f _
      exact Fintype.sum_equiv (Equiv.addRight (f ∘ e)) _ _ (fun _ => rfl)

theorem sample_hit (Q : Quadratic V) (c : ℚ) (hc : c = 1 ∨ c = -1)
    (e : Fin t → Fin N) (he : Function.Injective e) :
    ∑ f : Fin N → V, 2^(t.choose 2) * indicator (Hit Q c (f ∘ e)) =
      Fintype.card (Fin N → V) * count Q c t (uniform V) := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin t → V) : ℚ) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)
  rw [restrict_sum e he (fun z => 2^(t.choose 2) * indicator (Hit Q c z)), uniform_sum Q c hc]
  ring

end

/-- Only the colours of unordered pairs of distinct vertices matter. -/
def Monochromatic (E : Fin N → Fin N → Bool) (s : Finset (Fin N)) : Prop :=
  ∃ b : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i j = b

/-- Count each monochromatic vertex set exactly once. -/
noncomputable def monoCount (E : Fin N → Fin N → Bool) (t : ℕ) : ℕ := by
  classical
  exact ((univ.powersetCard t).filter (Monochromatic E)).card

def colour (Q : Quadratic V) (f : Fin N → V) (i j : Fin N) : Bool :=
  decide (Q.q (f i + f j) = 1)

theorem colour_symm (Q : Quadratic V) (f : Fin N → V) (i j : Fin N) :
    colour Q f i j = colour Q f j i := by simp [colour, add_comm]

theorem mono_eq_hits (Q : Quadratic V) (f : Fin N → V) {s : Finset (Fin N)}
    (e : Fin t → Fin N) (he : Function.Injective e) (hs : ∀ i, e i ∈ s)
    (honto : ∀ j ∈ s, ∃ i, e i = j) (ht : 2 ≤ t) :
    indicator (Monochromatic (colour Q f) s) =
      indicator (Hit Q 1 (f ∘ e)) + indicator (Hit Q (-1) (f ∘ e)) := by
  have hh : Monochromatic (colour Q f) s →
      Hit Q 1 (f ∘ e) ∨ Hit Q (-1) (f ∘ e) := by
    rintro ⟨b,h⟩
    cases b
    · right
      intro i j hij
      have hm := h _ (hs i) _ (hs j) (he.ne hij)
      simp [colour] at hm
      exact (Q.sign _).resolve_left hm
    · left
      intro i j hij
      simpa [colour] using h _ (hs i) _ (hs j) (he.ne hij)
  have hr {c : ℚ} (h : Hit Q c (f ∘ e)) : Monochromatic (colour Q f) s := by
    refine ⟨decide (c = 1), ?_⟩
    intro i hi j hj hij
    obtain ⟨a,rfl⟩ := honto i hi
    obtain ⟨b,rfl⟩ := honto j hj
    have hab := h a b (fun h => hij (congrArg e h))
    simp only [Function.comp_apply] at hab
    simp [colour, hab]
  have hd : Hit Q 1 (f ∘ e) → Hit Q (-1) (f ∘ e) → False := by
    intro hp hn
    let i : Fin t := ⟨0, by omega⟩
    let j : Fin t := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i,j]
    linarith [hp i j hij, hn i j hij]
  have hp := hr (c := 1)
  have hn := hr (c := -1)
  unfold indicator
  split_ifs <;> first | norm_num; done | tauto

variable [Fintype V]

theorem sample_mono (Q : Quadratic V) {s : Finset (Fin N)} (hs : s.card = t)
    (ht : 2 ≤ t) :
    ∑ f : Fin N → V, 2^(t.choose 2) * indicator (Monochromatic (colour Q f) s) =
      Fintype.card (Fin N → V) * (count Q 1 t (uniform V) + count Q (-1) t (uniform V)) := by
  let e : Fin t → Fin N := fun i => ((equivFinOfCardEq hs).symm i).val
  have he : Function.Injective e :=
    Subtype.val_injective.comp (equivFinOfCardEq hs).symm.injective
  rw [mul_add, ← sample_hit Q 1 (.inl rfl) e he, ← sample_hit Q (-1) (.inr rfl) e he,
    ← sum_add_distrib]
  have honto : ∀ j ∈ s, ∃ i, e i = j := by
    intro j hj
    exact ⟨equivFinOfCardEq hs ⟨j,hj⟩, by simp [e]⟩
  apply sum_congr rfl
  intro f _
  rw [← mul_add, mono_eq_hits Q f e he
    (fun i => ((equivFinOfCardEq hs).symm i).property) honto ht]

theorem monoCount_sum (E : Fin N → Fin N → Bool) (t : ℕ) :
    (monoCount E t : ℚ) = ∑ s ∈ univ.powersetCard t, indicator (Monochromatic E s) := by
  classical
  simp only [monoCount, indicator, sum_boole]

/-- Exact first moment, including coincidences of labels. -/
theorem sampling_identity (Q : Quadratic V) (t N : ℕ) (ht : 2 ≤ t) :
    ∑ f : Fin N → V, (2:ℚ)^(t.choose 2) * monoCount (colour Q f) t =
      ∑ _ : Fin N → V, (count Q 1 t (uniform V) + count Q (-1) t (uniform V)) * N.choose t := by
  let m := count Q 1 t (uniform V) + count Q (-1) t (uniform V)
  simp_rw [monoCount_sum, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ (univ : Finset (Fin N)).powersetCard t, (Fintype.card (Fin N → V) : ℚ) * m :=
      sum_congr rfl fun _ hs => sample_mono Q (mem_powersetCard.mp hs).2 ht
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
      unfold m
      ring

/-- Every finite order admits a colouring attaining at most the mean. -/
theorem exists_colouring (Q : Quadratic V) (t N : ℕ) (ht : 2 ≤ t) :
    ∃ E : Fin N → Fin N → Bool, (∀ i j, E i j = E j i) ∧
      (2:ℚ)^(t.choose 2) * monoCount E t ≤
        (count Q 1 t (uniform V) + count Q (-1) t (uniform V)) * N.choose t := by
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty (sampling_identity Q t N ht).le
  exact ⟨colour Q f, colour_symm Q f, h⟩

end TruthMines.RamseyMultiplicity
