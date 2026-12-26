module

public import TruthMines.Results.MycielskiHaemers.Operations
public import Mathlib.Data.Fintype.Sigma

/-! The auxiliary coordinates are split into blocks. Layer i may use
blocks i and i+1, with just the last block at the bottom. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Matrix

variable {A B C : Type} {K : Type*} [Field K]

def pick (K : Type*) [Field K] [DecidableEq B] (f : A → B) : Matrix A B K :=
  Matrix.of fun i j => if f i = j then 1 else 0

theorem pick_mul [Fintype B] [DecidableEq B] (f : A → B) (M : Matrix B C K) (i j) :
    (pick K f * M) i j = M (f i) j := by
  simp [mul_apply, pick, ite_mul]

theorem pick_comp [Fintype B] [DecidableEq B] [DecidableEq C] (f : A → B) (g : B → C) :
    pick K f * pick K g = pick K (g ∘ f) := by
  ext i j
  rw [pick_mul]
  rfl

theorem pick_self [DecidableEq A] [Fintype B] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) : pick K f * (pick K f)ᵀ = 1 := by
  ext i j
  rw [pick_mul, transpose_apply, one_apply]
  simp [pick, hf.eq_iff, eq_comm]

theorem pick_disjoint [Fintype B] [DecidableEq B] {f : A → B} {g : C → B}
    (h : ∀ a c, f a ≠ g c) : pick K f * (pick K g)ᵀ = 0 := by
  ext i j
  rw [pick_mul, transpose_apply]
  simp [pick, (h i j).symm]

variable {r : ℕ} (c : Fin (r+1) → ℕ)

abbrev Slot := Σ i, Fin (c i)
abbrev Band (i : Fin (r+1)) :=
  {s : Slot c // s.1 = i ∨ s.1.val = i.val + 1}

def slot (i : Fin (r+1)) (a : Fin (c i)) : Slot c := ⟨i, a⟩
def cover (i : Fin (r+1)) (u : Band c i) : Slot c := u.val
def home (i : Fin (r+1)) (a : Fin (c i)) : Band c i := ⟨slot c i a, .inl rfl⟩

theorem slot_inj (i) : Function.Injective (slot c i) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj e).2

theorem home_inj (i) : Function.Injective (home c i) :=
  fun _ _ e => slot_inj c i (congrArg Subtype.val e)

theorem cover_inj (i) : Function.Injective (cover c i) := fun _ _ e => Subtype.ext e

theorem far {i j : Fin (r+1)} (hne : i ≠ j) (h : i.val + 1 ≠ j.val)
    (h' : j.val + 1 ≠ i.val) (u : Band c i) (v : Band c j) :
    cover c i u ≠ cover c j v := by
  intro e
  have he : u.val.1 = v.val.1 := congrArg Sigma.fst e
  have hu := u.property
  have hv := v.property
  omega

theorem off_top {i : Fin (r+1)} (hi : i.val ≠ 0) (u : Band c i) (a : Fin (c 0)) :
    cover c i u ≠ slot c 0 a := by
  intro e
  have he : u.val.1 = 0 := congrArg Sigma.fst e
  have h0 : u.val.1.val = 0 := congrArg Fin.val he
  have hu := u.property
  omega

theorem card_slot : Fintype.card (Slot c) = ∑ i, c i := by
  simp [Slot, Fintype.card_sigma]

theorem card_band (i j : Fin (r+1)) (he : j.val = i.val + 1) :
    Fintype.card (Band c i) = c i + c j := by
  unfold Band
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  have term (k : Fin (r+1)) :
      (∑ _ : Fin (c k), if k = i ∨ k.val = i.val+1 then 1 else 0 : ℕ) =
        (if k = i then c k else 0) + (if k = j then c k else 0) := by
    have h : k.val = i.val+1 ↔ k = j := by omega
    by_cases hki : k = i
    · subst k
      simp [show i ≠ j by omega]
    · by_cases hkj : k = j
      · subst k
        simp [he, hki]
      · simp [h, hki, hkj]
  simp_rw [term]
  rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

end TruthMines.Results.MycielskiHaemers
