module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Restrictions on Boolean variables

Partial Boolean assignments `ρ : Fin n → Option Bool` (where `none` leaves a variable free and
`some b` fixes it to `b`), the finite family `restrictSet n s` of restrictions leaving exactly `s`
variables free (commonly denoted $R(n, s)$), the relative family `restrictsSet ρ₀ ℓ` of extensions
of a base restriction `ρ₀` leaving `ℓ` variables free, and exact cardinality and binomial-ratio
estimates needed for Håstad's switching lemma.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.SwitchingLemma

/-- A partial assignment (restriction) on `n` Boolean variables: `none` denotes a free variable
(`*`), and `some b` fixes the variable to `b`. -/
abbrev Restriction (n : ℕ) : Type := Fin n → Option Bool

variable {n : ℕ}

/-- The set of variables left free (`none`) by `ρ`. -/
def freeVars (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = none

/-- The number of variables left free by `ρ`. -/
def freeCount (ρ : Restriction n) : ℕ :=
  (freeVars ρ).card

/-- The set of variables fixed (`some _`) by `ρ`. -/
def support (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isSome

@[simp]
lemma mem_freeVars {ρ : Restriction n} {i : Fin n} : i ∈ freeVars ρ ↔ ρ i = none := by
  simp [freeVars]

@[simp]
lemma mem_support {ρ : Restriction n} {i : Fin n} : i ∈ support ρ ↔ (ρ i).isSome := by
  simp [support]

/-- `σ` extends (refines) `ρ`: every variable fixed by `ρ` is fixed to the same value by `σ`. -/
def restricts (ρ σ : Restriction n) : Prop :=
  ∀ i b, ρ i = some b → σ i = some b

instance (ρ σ : Restriction n) : Decidable (restricts ρ σ) :=
  inferInstanceAs (Decidable (∀ i b, ρ i = some b → σ i = some b))

lemma restricts_refl (ρ : Restriction n) : restricts ρ ρ :=
  fun _ _ h => h

lemma restricts_trans {ρ σ τ : Restriction n} (h₁ : restricts ρ σ) (h₂ : restricts σ τ) :
    restricts ρ τ :=
  fun i b h => h₂ i b (h₁ i b h)

lemma freeVars_subset_of_restricts {ρ σ : Restriction n} (h : restricts ρ σ) :
    freeVars σ ⊆ freeVars ρ := by
  intro i hi
  simp only [mem_freeVars] at hi ⊢
  cases hρ : ρ i with
  | none => rfl
  | some b =>
    have := h i b hρ
    simp [hi] at this

lemma restricts_empty (ρ : Restriction n) : restricts (fun _ => none) ρ := by
  intro _ _ h; cases h

/-- Apply a restriction to a full Boolean input, replacing fixed variables with their assigned
values and keeping free variables from `x`. -/
def apply (ρ : Restriction n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- Restrict a Boolean function `f` by `ρ`. -/
def restrictFn (ρ : Restriction n) (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (apply ρ x)

lemma apply_of_some {ρ : Restriction n} {x : Fin n → Bool} {i : Fin n} {b : Bool}
    (h : ρ i = some b) : apply ρ x i = b := by
  simp [apply, h]

lemma apply_eq_of_restricts {ρ σ : Restriction n} (h : restricts ρ σ) (x : Fin n → Bool) :
    apply ρ (apply σ x) = apply σ x := by
  funext i
  cases hρ : ρ i with
  | none => simp [apply, hρ]
  | some b => simp [apply, hρ, h i b hρ]

/-- Fix a single variable `i` to `b` in `ρ`. -/
def assign (ρ : Restriction n) (i : Fin n) (b : Bool) : Restriction n :=
  Function.update ρ i (some b)

/-- Override `ρ` with `σ` on the variable set `U`. -/
def override (ρ σ : Restriction n) (U : Finset (Fin n)) : Restriction n :=
  fun i => if i ∈ U then σ i else ρ i

/-- Set all variables in `U` to values given by `α`, leaving other variables as in `ρ`. -/
def setAll (ρ : Restriction n) (U : Finset (Fin n)) (α : Fin n → Bool) : Restriction n :=
  fun i => if i ∈ U then some (α i) else ρ i

/-- Unset all variables in `U` to `none`, leaving other variables as in `ρ`. -/
def unset (ρ : Restriction n) (U : Finset (Fin n)) : Restriction n :=
  fun i => if i ∈ U then none else ρ i

lemma restricts_setAll_of_subset {ρ : Restriction n} {U : Finset (Fin n)} {α : Fin n → Bool}
    (hU : U ⊆ freeVars ρ) : restricts ρ (setAll ρ U α) := by
  intro i b hi
  have hiU : i ∉ U := fun hm => by
    have := mem_freeVars.mp (hU hm)
    simp [hi] at this
  simp [setAll, hiU, hi]

lemma restricts_override_of_subset {ρ σ : Restriction n} {U : Finset (Fin n)}
    (hU : U ⊆ freeVars ρ) : restricts ρ (override ρ σ U) := by
  intro i b hi
  have hiU : i ∉ U := fun hm => by
    have := mem_freeVars.mp (hU hm)
    simp [hi] at this
  simp [override, hiU, hi]

lemma freeVars_setAll {ρ : Restriction n} {U : Finset (Fin n)} {α : Fin n → Bool} :
    freeVars (setAll ρ U α) = freeVars ρ \ U := by
  ext i
  by_cases hi : i ∈ U <;> simp [setAll, hi]

lemma freeCount_setAll_add {ρ : Restriction n} {U : Finset (Fin n)} {α : Fin n → Bool}
    (hU : U ⊆ freeVars ρ) : freeCount (setAll ρ U α) + U.card = freeCount ρ := by
  simp only [freeCount, freeVars_setAll]
  exact Finset.card_sdiff_add_card_eq_card hU

lemma freeVars_override_of_support {ρ σ : Restriction n} {U : Finset (Fin n)}
    (hU : U ⊆ support σ) : freeVars (override ρ σ U) = freeVars ρ \ U := by
  ext i
  by_cases hi : i ∈ U
  · have hs : (σ i).isSome = true := mem_support.mp (hU hi)
    cases hσ : σ i <;> simp [override, hi, hσ] at hs ⊢
  · simp [override, hi]

lemma freeCount_override_add {ρ σ : Restriction n} {U : Finset (Fin n)}
    (hU_free : U ⊆ freeVars ρ) (hU_supp : U ⊆ support σ) :
    freeCount (override ρ σ U) + U.card = freeCount ρ := by
  simp only [freeCount, freeVars_override_of_support hU_supp]
  exact Finset.card_sdiff_add_card_eq_card hU_free

lemma unset_setAll_of_subset {ρ : Restriction n} {U : Finset (Fin n)} {α : Fin n → Bool}
    (hU : U ⊆ freeVars ρ) : unset (setAll ρ U α) U = ρ := by
  funext i
  by_cases hi : i ∈ U
  · simp [unset, hi, mem_freeVars.mp (hU hi)]
  · simp [unset, setAll, hi]

lemma unset_override_of_subset {ρ σ : Restriction n} {U : Finset (Fin n)}
    (hU : U ⊆ freeVars ρ) : unset (override ρ σ U) U = ρ := by
  funext i
  by_cases hi : i ∈ U
  · simp [unset, hi, mem_freeVars.mp (hU hi)]
  · simp [unset, override, hi]

lemma setAll_insert_of_not_mem {ρ : Restriction n} {i : Fin n} {U : Finset (Fin n)}
    {α : Fin n → Bool} (hi : i ∉ U) :
    setAll (assign ρ i (α i)) U α = setAll ρ (insert i U) α := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [setAll, assign, hi]
  · by_cases hjU : j ∈ U <;> simp [setAll, assign, hji, hjU]

lemma setAll_apply_eq_apply {ρ : Restriction n} {U : Finset (Fin n)} {α x : Fin n → Bool}
    (hU_free : U ⊆ freeVars ρ) (hU : ∀ i ∈ U, x i = α i) :
    apply (setAll ρ U α) x = apply ρ x := by
  funext i
  by_cases hi : i ∈ U
  · have hfree : ρ i = none := mem_freeVars.mp (hU_free hi)
    simp [apply, setAll, hi, hfree, hU i hi]
  · simp [apply, setAll, hi]

/-- The finite set of all restrictions extending `ρ₀` that leave exactly `ℓ` variables free. -/
def restrictsSet (ρ₀ : Restriction n) (ℓ : ℕ) : Finset (Restriction n) :=
  Finset.univ.filter fun ρ => restricts ρ₀ ρ ∧ freeCount ρ = ℓ

/-- The finite set $R(n, s)$ of all restrictions on `n` variables leaving exactly `s` free. -/
def restrictSet (n s : ℕ) : Finset (Restriction n) :=
  Finset.univ.filter fun ρ => freeCount ρ = s

lemma restrictSet_eq_restrictsSet (n s : ℕ) :
    restrictSet n s = restrictsSet (fun _ => none) s := by
  ext ρ
  simp [restrictSet, restrictsSet, restricts_empty]

@[simp]
lemma mem_restrictsSet {ρ₀ ρ : Restriction n} {ℓ : ℕ} :
    ρ ∈ restrictsSet ρ₀ ℓ ↔ restricts ρ₀ ρ ∧ freeCount ρ = ℓ := by
  simp [restrictsSet]

@[simp]
lemma mem_restrictSet {ρ : Restriction n} {s : ℕ} :
    ρ ∈ restrictSet n s ↔ freeCount ρ = s := by
  simp [restrictSet]

/-- Exact cardinality of the set of extensions of `ρ₀` with `ℓ` free variables:
`choose (freeCount ρ₀) ℓ * 2 ^ (freeCount ρ₀ - ℓ)`. -/
theorem card_restrictsSet (ρ₀ : Restriction n) (ℓ : ℕ) :
    (restrictsSet ρ₀ ℓ).card = (freeCount ρ₀).choose ℓ * 2 ^ (freeCount ρ₀ - ℓ) := by
  have hpart :
      (restrictsSet ρ₀ ℓ).card =
        ∑ S ∈ (freeVars ρ₀).powersetCard ℓ,
          ((restrictsSet ρ₀ ℓ).filter fun ρ => freeVars ρ = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ρ
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
        mem_restrictsSet]
      constructor
      · rintro ⟨hr, hc⟩
        exact ⟨freeVars ρ, ⟨freeVars_subset_of_restricts hr, hc⟩, ⟨hr, hc⟩, rfl⟩
      · rintro ⟨_, _, hρ, _⟩
        exact hρ
    · intro S _ T _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ρ hS hT
      simp only [Finset.mem_filter] at hS hT
      exact hne (hS.2.symm.trans hT.2)
  rw [hpart]
  have hterm : ∀ S ∈ (freeVars ρ₀).powersetCard ℓ,
      ((restrictsSet ρ₀ ℓ).filter fun ρ => freeVars ρ = S).card = 2 ^ (freeCount ρ₀ - ℓ) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hcard_sdiff : (freeVars ρ₀ \ S).card = freeCount ρ₀ - ℓ := by
      have hadd := Finset.card_sdiff_add_card_eq_card hS.1
      rw [freeCount, ← hadd, hS.2]
      exact (Nat.add_sub_cancel _ _).symm
    rw [← hcard_sdiff]
    have hbij :
        ((restrictsSet ρ₀ ℓ).filter fun ρ => freeVars ρ = S).card =
          (Finset.univ : Finset ({i : Fin n // i ∈ freeVars ρ₀ \ S} → Bool)).card := by
      refine Finset.card_bij
        (fun ρ _ i => (ρ i.1).getD false)
        (fun _ _ => Finset.mem_univ _)
        (fun ρ₁ h₁ ρ₂ h₂ heq => ?_)
        (fun f _ => ?_)
      · simp only [Finset.mem_filter, mem_restrictsSet] at h₁ h₂
        funext i
        by_cases hi0 : ρ₁ i = none
        · have hiS : i ∈ S := h₁.2 ▸ mem_freeVars.mpr hi0
          have hi2 : ρ₂ i = none := mem_freeVars.mp (h₂.2.symm ▸ hiS)
          rw [hi0, hi2]
        · cases h1 : ρ₁ i with
          | none => exact absurd h1 hi0
          | some b₁ =>
            cases hρ₀ : ρ₀ i with
            | some b₀ =>
              have hb1 : b₁ = b₀ := Option.some.inj (h1.symm.trans (h₁.1.1 i b₀ hρ₀))
              rw [h₂.1.1 i b₀ hρ₀, hb1]
            | none =>
              have hiS : i ∉ S := fun hm => by
                have := mem_freeVars.mp (h₁.2.symm ▸ hm)
                simp [h1] at this
              have hiD : i ∈ freeVars ρ₀ \ S := Finset.mem_sdiff.mpr ⟨mem_freeVars.mpr hρ₀, hiS⟩
              have hi2ne : ρ₂ i ≠ none := fun h2 =>
                hiS (h₂.2 ▸ mem_freeVars.mpr h2)
              cases h2 : ρ₂ i with
              | none => exact absurd h2 hi2ne
              | some b₂ =>
                have hf := congrFun heq ⟨i, hiD⟩
                simp [h1, h2] at hf
                rw [hf]
      · let mkρ : Restriction n := fun i =>
          if h : i ∈ freeVars ρ₀ \ S then some (f ⟨i, h⟩)
          else if i ∈ S then none
          else ρ₀ i
        have hmkfv : freeVars mkρ = S := by
          ext i
          simp only [mem_freeVars, mkρ]
          by_cases hiS : i ∈ S
          · simp [hiS]
          · by_cases hi0 : ρ₀ i = none
            · simp [hiS, hi0]
            · simp [hiS, hi0]
        refine ⟨mkρ, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_restrictsSet]
          refine ⟨⟨?_, ?_⟩, hmkfv⟩
          · intro i b hρ₀
            have hi0 : i ∉ freeVars ρ₀ := by simp [hρ₀]
            have hiS : i ∉ S := fun hm => hi0 (hS.1 hm)
            simp [mkρ, hiS, hρ₀]
          · rw [freeCount, hmkfv, hS.2]
        · funext i
          have hmem := Finset.mem_sdiff.mp i.2
          have h0 : ρ₀ i.1 = none := mem_freeVars.mp hmem.1
          simp [mkρ, h0, hmem.2]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    freeCount, Nat.cast_id]

/-- Exact cardinality of $R(n, s)$: `n.choose s * 2 ^ (n - s)`. -/
theorem card_restrictSet (n s : ℕ) :
    (restrictSet n s).card = n.choose s * 2 ^ (n - s) := by
  rw [restrictSet_eq_restrictsSet, card_restrictsSet]
  have hf : freeCount (fun _ : Fin n => (none : Option Bool)) = n := by
    simp [freeCount, freeVars]
  rw [hf]

lemma restrictsSet_nonempty {ρ₀ : Restriction n} {ℓ : ℕ} (hℓ : ℓ ≤ freeCount ρ₀) :
    (restrictsSet ρ₀ ℓ).Nonempty := by
  rw [← Finset.card_pos, card_restrictsSet]
  exact Nat.mul_pos (Nat.choose_pos hℓ) (Nat.two_pow_pos _)

/-- Elementary binomial ratio bound:
`m.choose (ℓ - t) * (m - ℓ + 1) ^ t ≤ m.choose ℓ * ℓ ^ t` for `t ≤ ℓ ≤ m`. -/
lemma choose_sub_mul_pow_le {m ℓ : ℕ} :
    ∀ {t : ℕ}, t ≤ ℓ → ℓ ≤ m →
      m.choose (ℓ - t) * (m - ℓ + 1) ^ t ≤ m.choose ℓ * ℓ ^ t
  | 0, _, _ => by simp
  | t + 1, ht, hℓm => by
    have ht' : t ≤ ℓ := Nat.le_of_succ_le ht
    have ih := choose_sub_mul_pow_le ht' hℓm
    have hsucc : ℓ - (t + 1) + 1 = ℓ - t := by omega
    have hstep : m.choose (ℓ - t) * (ℓ - t) = m.choose (ℓ - (t + 1)) * (m - (ℓ - (t + 1))) := by
      have h := Nat.choose_succ_right_eq m (ℓ - (t + 1))
      rwa [hsucc] at h
    have h1 : m.choose (ℓ - (t + 1)) * (m - ℓ + 1) ≤ m.choose (ℓ - t) * ℓ := by
      calc m.choose (ℓ - (t + 1)) * (m - ℓ + 1)
          ≤ m.choose (ℓ - (t + 1)) * (m - (ℓ - (t + 1))) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = m.choose (ℓ - t) * (ℓ - t) := hstep.symm
        _ ≤ m.choose (ℓ - t) * ℓ := Nat.mul_le_mul_left _ (Nat.sub_le ℓ t)
    calc m.choose (ℓ - (t + 1)) * (m - ℓ + 1) ^ (t + 1)
        = (m.choose (ℓ - (t + 1)) * (m - ℓ + 1)) * (m - ℓ + 1) ^ t := by
            rw [pow_succ]; ring
      _ ≤ (m.choose (ℓ - t) * ℓ) * (m - ℓ + 1) ^ t := Nat.mul_le_mul_right _ h1
      _ = (m.choose (ℓ - t) * (m - ℓ + 1) ^ t) * ℓ := by ring
      _ ≤ (m.choose ℓ * ℓ ^ t) * ℓ := Nat.mul_le_mul_right _ ih
      _ = m.choose ℓ * ℓ ^ (t + 1) := by rw [pow_succ]; ring

/-- Ratio bound between `restrictsSet ρ₀ (ℓ - t)` and `restrictsSet ρ₀ ℓ`:
`|restrictsSet ρ₀ (ℓ - t)| * (m - ℓ + 1)^t ≤ |restrictsSet ρ₀ ℓ| * (2 * ℓ)^t`. -/
lemma card_restrictsSet_sub_mul_le (ρ₀ : Restriction n) {ℓ t : ℕ}
    (ht : t ≤ ℓ) (hℓ : ℓ ≤ freeCount ρ₀) :
    (restrictsSet ρ₀ (ℓ - t)).card * (freeCount ρ₀ - ℓ + 1) ^ t ≤
      (restrictsSet ρ₀ ℓ).card * (2 * ℓ) ^ t := by
  rw [card_restrictsSet, card_restrictsSet]
  have hpow : 2 ^ (freeCount ρ₀ - (ℓ - t)) = 2 ^ (freeCount ρ₀ - ℓ) * 2 ^ t := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, mul_pow]
  calc (freeCount ρ₀).choose (ℓ - t) * (2 ^ (freeCount ρ₀ - ℓ) * 2 ^ t) *
        (freeCount ρ₀ - ℓ + 1) ^ t
      = ((freeCount ρ₀).choose (ℓ - t) * (freeCount ρ₀ - ℓ + 1) ^ t) *
          (2 ^ (freeCount ρ₀ - ℓ) * 2 ^ t) := by ring
    _ ≤ ((freeCount ρ₀).choose ℓ * ℓ ^ t) * (2 ^ (freeCount ρ₀ - ℓ) * 2 ^ t) :=
        Nat.mul_le_mul_right _ (choose_sub_mul_pow_le ht hℓ)
    _ = (freeCount ρ₀).choose ℓ * 2 ^ (freeCount ρ₀ - ℓ) * (2 ^ t * ℓ ^ t) := by ring

end TruthMines.Core.Complexity.SwitchingLemma
