module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# A fixed extra mask in a nonnegative expansion

With one diagram held fixed, the B edges in its odd support can cancel
old odd edges. A vertex retained by a positive A label cannot be lost.
An unprotected vertex must have the prescribed nonempty incidence mask
to disappear. These statements apply before averaging over any diagrams.
-/

@[expose] public section
namespace PrismMask
open Finset
noncomputable section

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype I]

def toggle (s t : Finset E) := (s \ t) ∪ (t \ s)

theorem toggle_count (s t : Finset E) :
    (toggle s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    simp only [mem_sdiff]
    tauto
  unfold toggle
  rw [card_union_of_disjoint h]
  have a := card_sdiff_add_card_inter s t
  have b := card_sdiff_add_card_inter t s
  rw [inter_comm] at b
  omega

theorem empty_iff (s t : Finset E) : toggle s t = ∅ ↔ s = t := by
  constructor
  · intro h
    ext e
    have g : e ∉ toggle s t := by simp [h]
    simp only [toggle, mem_union, mem_sdiff] at g
    tauto
  · rintro rfl
    simp [toggle]

def covered (a : Finset V) (s : V → Finset E) :=
  univ.filter fun v => v ∈ a ∨ s v ≠ ∅

def lost (a : Finset V) (s t : V → Finset E) :=
  univ.filter fun v => v ∉ a ∧ t v ≠ ∅ ∧ s v = t v

theorem protection (a : Finset V) (s t : V → Finset E) :
    (covered a s).card ≤ (covered a (fun v => toggle (s v) (t v))).card +
      (lost a s t).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  simp only [covered, lost, mem_filter, mem_univ, true_and, mem_union, ne_eq,
    empty_iff] at *
  rcases hv with hv|hv
  · exact Or.inl (Or.inl hv)
  by_cases h : v ∈ a
  · exact Or.inl (Or.inl h)
  by_cases he : s v = t v
  · exact Or.inr ⟨h, he ▸ hv, he⟩
  · exact Or.inl (Or.inr he)

def marked (t : V → Finset E) := univ.filter fun v => 2 ≤ (t v).card

omit [DecidableEq V] [DecidableEq E] in
theorem marked_count (t : V → Finset E) (u : ℕ)
    (h : ∑ v, (t v).card ≤ 4*u) : (marked t).card ≤ 2*u := by
  have a : (marked t).card * 2 ≤ ∑ v ∈ marked t, (t v).card := by
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := marked t) (f := fun _ => 2) (g := fun v => (t v).card)
        (fun v hv => (mem_filter.mp hv).2))
  have b : ∑ v ∈ marked t, (t v).card ≤ ∑ v, (t v).card :=
    sum_le_sum_of_subset (subset_univ _)
  omega

theorem expected (t : V → Finset E) (u : ℕ) (a : I → Finset V) (s : I → V → Finset E)
    (w : I → ℝ) (ρ : ℝ) (hr : 0 ≤ ρ) (h : ∑ v, (t v).card ≤ 4*u)
    (he : ∀ i v, v ∉ a i → s i v ≠ ∅ → 2 ≤ (s i v).card)
    (hp : ∀ v ∈ marked t, (∑ i, if v ∈ lost (a i) (s i) t then w i else 0) ≤ ρ/2) :
    ∑ i, w i * ((lost (a i) (s i) t).card : ℝ) ≤ ρ * u := by
  have hs (i : I) : lost (a i) (s i) t ⊆ marked t := by
    intro v hv
    obtain ⟨hn,hnz,ha⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, ha ▸ he i v hn (ha.symm ▸ hnz)⟩
  calc
    _ = ∑ i, ∑ v ∈ marked t, if v ∈ lost (a i) (s i) t then w i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, show {v ∈ marked t | v ∈ lost (a i) (s i) t} =
           lost (a i) (s i) t by
             ext v
             exact mem_filter.trans (and_iff_right_of_imp (fun hv => hs i hv))]
      simp [mul_comm]
    _ ≤ ∑ _v ∈ marked t, ρ/2 := by rw [sum_comm]; exact sum_le_sum hp
    _ ≤ ρ*u := by
      have v : ((marked t).card : ℝ) ≤ 2*(u:ℝ) := by exact_mod_cast marked_count t u h
      simp only [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right v hr]

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem charge (w c price e y l b : I → ℝ) (A B C p q r s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : ∑ i, w i * l i ≤ r) (hb : ∑ i, w i * b i ≤ s)
    (h : ∀ i, price i ≤ A + B*c i + C*(c i)^2 +
      p*(e i + l i - r) + q*(y i + b i - s)) :
    ∑ i, w i * price i ≤ A + B*(∑ i, w i*c i) + C*(∑ i, w i*(c i)^2) +
      p*(∑ i, w i*e i) + q*(∑ i, w i*y i) := by
  calc
    _ ≤ ∑ i, w i * (A + B*c i + C*(c i)^2 +
      p*(e i + l i - r) + q*(y i + b i - s)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = (∑ i, w i)*A + B*(∑ i, w i*c i) + C*(∑ i, w i*(c i)^2) +
      p*((∑ i, w i*e i) + (∑ i, w i*l i) - (∑ i, w i)*r) +
      q*((∑ i, w i*y i) + (∑ i, w i*b i) - (∑ i, w i)*s) := by
        simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [hm]
      linarith only [mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hb hq]

end
end PrismMask

