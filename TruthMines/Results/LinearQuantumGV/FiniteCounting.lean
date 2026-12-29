module
public import TruthMines.Results.LinearQuantumGV.Statement
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

/-- Uniform counting fraction on a nonempty finite space. -/
noncomputable def fraction {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact ((univ.filter P).card : ℝ) / Fintype.card Ω

theorem fraction_eq_filter {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    fraction P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  unfold fraction
  rw [Finset.filter_congr_decidable]

theorem fraction_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ fraction P := by
  classical
  simp only [fraction_eq_filter]
  positivity

theorem fraction_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    fraction P ≤ 1 := by
  classical
  simp only [fraction_eq_filter]
  have h : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast Finset.card_filter_le Finset.univ P

theorem fraction_congr {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ x, P x ↔ Q x) : fraction P = fraction Q := by
  classical
  simp only [fraction_eq_filter]
  have he : (univ.filter P) = (univ.filter Q) := by
    ext x
    simp [h]
  rw [he]

theorem fraction_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ x, P x → Q x) : fraction P ≤ fraction Q := by
  classical
  have hc : (univ.filter P).card ≤ (univ.filter Q).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩
  simp only [fraction_eq_filter]
  gcongr

theorem fraction_eq_one_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Ω → Prop} (h : ∀ x, P x) : fraction P = 1 := by
  classical
  simp only [fraction_eq_filter]
  simp [h, Fintype.card_ne_zero]

theorem fraction_exists_of_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Ω → Prop} (h : fraction P < 1) : ∃ x, ¬P x := by
  by_contra! hh
  rw [fraction_eq_one_of_forall hh] at h
  exact (lt_irrefl _ h)

theorem fraction_union_le {Ω J : Type*} [Fintype Ω] (s : Finset J)
    (P : J → Ω → Prop) :
    fraction (fun x => ∃ j ∈ s, P j x) ≤ ∑ j ∈ s, fraction (P j) := by
  classical
  simp only [fraction_eq_filter]
  rw [← Finset.sum_div]
  gcongr
  have heq : (univ.filter fun x : Ω => ∃ j ∈ s, P j x) =
      s.biUnion (fun j => univ.filter (P j)) := by
    ext x
    simp
  have hc : (univ.filter fun x : Ω => ∃ j ∈ s, P j x).card ≤
      ∑ j ∈ s, (univ.filter (P j)).card := by
    rw [heq]
    exact Finset.card_biUnion_le
  rw [← Nat.cast_sum]
  exact_mod_cast hc

theorem fraction_prod_fiber {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] [Nonempty Ω]
    [Nonempty Ξ] (P : Ω × Ξ → Prop) :
    fraction P = (∑ x : Ω, fraction (fun y : Ξ => P (x,y))) / Fintype.card Ω := by
  classical
  simp only [fraction_eq_filter]
  let e : {p : Ω × Ξ // P p} ≃ Σ x : Ω, {y : Ξ // P (x,y)} :=
    { toFun := fun p => ⟨p.1.1,⟨p.1.2,p.2⟩⟩
      invFun := fun p => ⟨(p.1,p.2.1),p.2.2⟩
      left_inv := by intro p; cases p; rfl
      right_inv := by intro p; cases p; rfl }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_subtype, Fintype.card_sigma] at hcard
  rw [hcard, Nat.cast_sum, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

theorem fraction_prod_event {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] [Nonempty Ω]
    [Nonempty Ξ] (P : Ω → Prop) (Q : Ξ → Prop) :
    fraction (fun p : Ω × Ξ => P p.1 ∧ Q p.2) = fraction P * fraction Q := by
  classical
  simp only [fraction_eq_filter]
  have h : (univ.filter fun p : Ω × Ξ => P p.1 ∧ Q p.2) =
      (univ.filter P) ×ˢ (univ.filter Q) := by ext p; simp
  have hc : (univ.filter fun p : Ω × Ξ => P p.1 ∧ Q p.2).card =
      (univ.filter P).card * (univ.filter Q).card := by rw [h, Finset.card_product]
  rw [hc, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  ring

theorem fraction_pi_event {J Ω : Type*} [Fintype J] [DecidableEq J] [Fintype Ω]
    [Nonempty Ω] (P : Ω → Prop) :
    fraction (fun a : J → Ω => ∀ j, P (a j)) = fraction P ^ Fintype.card J := by
  classical
  simp only [fraction_eq_filter]
  let he : {a : J → Ω // ∀ j, P (a j)} ≃ (J → {x : Ω // P x}) :=
    { toFun := fun a j => ⟨a.1 j,a.2 j⟩
      invFun := fun a => ⟨fun j => (a j).1,fun j => (a j).2⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  have hc := Fintype.card_congr he
  simp only [Fintype.card_subtype, Fintype.card_fun] at hc
  rw [hc, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, div_pow]

theorem fraction_prod_le {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] [Nonempty Ω]
    [Nonempty Ξ] {P : Ω × Ξ → Prop} {b : ℝ}
    (h : ∀ x, fraction (fun y : Ξ => P (x,y)) ≤ b) : fraction P ≤ b := by
  classical
  rw [fraction_prod_fiber]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc _ ≤ ∑ _ : Ω, b := Finset.sum_le_sum fun x _ => h x
    _ = _ := by simp [mul_comm]

theorem fraction_equiv {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (P : Ξ → Prop) :
    fraction (P ∘ e) = fraction P := by
  classical
  simp only [fraction_eq_filter]
  rw [Fintype.card_congr e]
  congr 1
  exact_mod_cast (show (univ.filter (P ∘ e)).card = (univ.filter P).card from by
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      simpa [Function.comp_def] using hx
    · intro x _ y _ h
      exact e.injective h
    · intro y hy
      exact ⟨e.symm y, by simpa [Function.comp_def] using hy, e.apply_symm_apply y⟩)

end TruthMines.Results.LinearQuantumGV
