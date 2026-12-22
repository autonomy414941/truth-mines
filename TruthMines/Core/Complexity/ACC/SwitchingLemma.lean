module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Håstad's switching lemma via Razborov's canonical decision-tree counting

For a disjunctive normal form `F` of width at most `k` (a list of partial-assignment terms each
constraining at most `k` variables), a base restriction `ρ₀ : Fin n → Option Bool`, and parameters
`ℓ` and `s`, Razborov's counting form of Håstad's switching lemma bounds the number of restrictions
refining `ρ₀` with `ℓ` free variables under which `F` has canonical decision-tree depth at least
`s` by `(4 * k) ^ s` times the number of restrictions refining `ρ₀` with `ℓ - s` free variables.

Combined with the exact double-counting ratio between restriction layers with `ℓ - s` and `ℓ` free
variables, this gives the quantitative switching bound used in the `PARITY ∉ AC⁰` lower bound.

* `HasDTDepth`: function-level decision-tree depth predicate;
* `Restr`, `freeVars`, `applyRestr`, `Refines`, `RestrExt`: restrictions and fixed-free-count
  refinements;
* `Term`, `Dnf`, `cdtDepth`: partial-assignment terms, DNFs, and canonical decision-tree depth;
* `hasDTDepth_dnfEval_cdtDepth`: the function of `F` under `ρ` has decision-tree depth at most
  `cdtDepth F ρ`;
* `razborov_switching_lemma`: `#Bad(F, ρ₀, ℓ, s) ≤ (4 * k) ^ s * #(RestrExt ρ₀ (ℓ - s))`;
* `hastad_switching_lemma`: `((freeVars ρ₀).card - ℓ + 1) ^ s * #Bad(F, ρ₀, ℓ, s) ≤
  (8 * k * ℓ) ^ s * #(RestrExt ρ₀ ℓ)`.

## References

* J. Håstad, "Almost optimal lower bounds for small depth circuits", *Proc. 18th ACM STOC* (1986),
  6–20; * Computational Limitations of Small-Depth Circuits*, MIT Press, 1987.
* A. Razborov, "Bounded arithmetic and lower bounds in Boolean complexity", in *Feasible
  Mathematics II*, Birkhäuser (1995), 344–386.
* P. Beame, "A switching lemma primer", Technical Report UW-CSE-95-07-01, University of
  Washington, 1994.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.ACC

open Finset
open scoped Classical

variable {n : ℕ}

/-! ### Restrictions and fixed-free-count refinements -/

/-- A restriction on `n` Boolean variables: `some b` fixes a variable to `b`, and `none` leaves it
free. -/
abbrev Restr (n : ℕ) : Type := Fin n → Option Bool

/-- Variables left free (`none`) by a restriction. -/
def freeVars (ρ : Restr n) : Finset (Fin n) :=
  univ.filter fun i => ρ i = none

@[simp]
lemma mem_freeVars {ρ : Restr n} {i : Fin n} : i ∈ freeVars ρ ↔ ρ i = none := by
  simp [freeVars]

/-- Apply a restriction to a total Boolean input, using `x` on the free variables of `ρ`. -/
def applyRestr (ρ : Restr n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- `ρ` refines `ρ₀` when every variable fixed by `ρ₀` has the same fixed value in `ρ`. -/
def Refines (ρ ρ₀ : Restr n) : Prop :=
  ∀ i b, ρ₀ i = some b → ρ i = some b

lemma Refines.refl (ρ : Restr n) : Refines ρ ρ :=
  fun _ _ h => h

lemma Refines.trans {ρ₂ ρ₁ ρ₀ : Restr n} (h₂₁ : Refines ρ₂ ρ₁) (h₁₀ : Refines ρ₁ ρ₀) :
    Refines ρ₂ ρ₀ :=
  fun i b h => h₂₁ i b (h₁₀ i b h)

lemma Refines.freeVars_subset {ρ ρ₀ : Restr n} (h : Refines ρ ρ₀) :
    freeVars ρ ⊆ freeVars ρ₀ := by
  intro i hi
  rw [mem_freeVars] at hi ⊢
  cases h0 : ρ₀ i with
  | none => rfl
  | some b =>
    have := h i b h0
    rw [hi] at this
    cases this

/-- Override a restriction on a subset `V` with explicit Boolean values `β : V → Bool`. -/
def extendOn {V : Finset (Fin n)} (ρ : Restr n) (β : V → Bool) : Restr n :=
  fun i => if h : i ∈ V then some (β ⟨i, h⟩) else ρ i

@[simp]
lemma extendOn_mem {V : Finset (Fin n)} (ρ : Restr n) (β : V → Bool) {i : Fin n} (hi : i ∈ V) :
    extendOn ρ β i = some (β ⟨i, hi⟩) := by
  simp [extendOn, hi]

@[simp]
lemma extendOn_notMem {V : Finset (Fin n)} (ρ : Restr n) (β : V → Bool) {i : Fin n}
    (hi : i ∉ V) : extendOn ρ β i = ρ i := by
  simp [extendOn, hi]

lemma applyRestr_extendOn {V : Finset (Fin n)} (ρ : Restr n) (β : V → Bool) (x : Fin n → Bool) :
    applyRestr (extendOn ρ β) x =
      fun i => if h : i ∈ V then β ⟨i, h⟩ else applyRestr ρ x i := by
  funext i
  by_cases hi : i ∈ V <;> simp [applyRestr, extendOn, hi]

lemma refines_extendOn_of_subset {V : Finset (Fin n)} {ρ : Restr n} (hV : V ⊆ freeVars ρ)
    (β : V → Bool) : Refines (extendOn ρ β) ρ := by
  intro i b hi
  have hni : i ∉ V := fun h => by
    have := mem_freeVars.mp (hV h)
    rw [hi] at this
    cases this
  simp [extendOn, hni, hi]

lemma freeVars_extendOn {V : Finset (Fin n)} (ρ : Restr n) (β : V → Bool) :
    freeVars (extendOn ρ β) = freeVars ρ \ V := by
  ext i
  by_cases hi : i ∈ V <;> simp [mem_freeVars, extendOn, hi]

/-- Restrictions refining `ρ₀` that leave exactly `ℓ` variables free. -/
def RestrExt (ρ₀ : Restr n) (ℓ : ℕ) : Finset (Restr n) :=
  univ.filter fun ρ => Refines ρ ρ₀ ∧ (freeVars ρ).card = ℓ

@[simp]
lemma mem_restrExt {ρ ρ₀ : Restr n} {ℓ : ℕ} :
    ρ ∈ RestrExt ρ₀ ℓ ↔ Refines ρ ρ₀ ∧ (freeVars ρ).card = ℓ := by
  simp [RestrExt]

lemma restrExt_nonempty (ρ₀ : Restr n) {ℓ : ℕ} (hℓ : ℓ ≤ (freeVars ρ₀).card) :
    (RestrExt ρ₀ ℓ).Nonempty := by
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hℓ
  let ρ : Restr n := fun i => if i ∈ freeVars ρ₀ \ S then some false else ρ₀ i
  refine ⟨ρ, mem_restrExt.mpr ⟨?_, ?_⟩⟩
  · intro i b hi
    have hni : i ∉ freeVars ρ₀ \ S := fun h => by
      have := mem_freeVars.mp (mem_sdiff.mp h).1
      rw [hi] at this
      cases this
    simp [ρ, hni, hi]
  · have hfree : freeVars ρ = S := by
      ext i
      by_cases hiS : i ∈ S
      · have hi0 : ρ₀ i = none := mem_freeVars.mp (hSsub hiS)
        simp [ρ, mem_freeVars, hiS, hi0]
      · by_cases hi0 : i ∈ freeVars ρ₀
        · simp [ρ, mem_freeVars, hiS, hi0]
        · have hne : ρ₀ i ≠ none := by simpa [mem_freeVars] using hi0
          simp [ρ, mem_freeVars, hiS, hi0, hne]
    rw [hfree, hScard]

/-- Exact double-counting step between adjacent restriction layers: fixing one of the `r` free
variables of `ρ ∈ RestrExt ρ₀ r` to one of `2` Boolean values corresponds bijectively to picking
`ρ' ∈ RestrExt ρ₀ (r - 1)` together with one of the `(freeVars ρ₀).card - (r - 1)` variables of
`freeVars ρ₀` fixed by `ρ'`. -/
lemma card_restrExt_step (ρ₀ : Restr n) {r : ℕ} (hr1 : 1 ≤ r)
    (hrm : r ≤ (freeVars ρ₀).card) :
    ((freeVars ρ₀).card - r + 1) * (RestrExt ρ₀ (r - 1)).card =
      2 * r * (RestrExt ρ₀ r).card := by
  let L := (RestrExt ρ₀ r).sigma fun ρ => (freeVars ρ) ×ˢ (univ : Finset Bool)
  let R := (RestrExt ρ₀ (r - 1)).sigma fun ρ' => freeVars ρ₀ \ freeVars ρ'
  have hL : L.card = 2 * r * (RestrExt ρ₀ r).card := by
    rw [card_sigma]
    have hfib : ∀ ρ ∈ RestrExt ρ₀ r, ((freeVars ρ) ×ˢ (univ : Finset Bool)).card = 2 * r := by
      intro ρ hρ
      rw [card_product, (mem_restrExt.mp hρ).2, card_univ, Fintype.card_bool, mul_comm]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have hR : R.card = ((freeVars ρ₀).card - r + 1) * (RestrExt ρ₀ (r - 1)).card := by
    rw [card_sigma]
    have hfib : ∀ ρ' ∈ RestrExt ρ₀ (r - 1),
        (freeVars ρ₀ \ freeVars ρ').card = (freeVars ρ₀).card - r + 1 := by
      intro ρ' hρ'
      obtain ⟨href, hcard⟩ := mem_restrExt.mp hρ'
      rw [card_sdiff_of_subset href.freeVars_subset, hcard]
      omega
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  rw [← hR, ← hL]
  symm
  refine card_bij (fun x _ => ⟨Function.update x.1 x.2.1 (some x.2.2), x.2.1⟩) ?_ ?_ ?_
  · rintro ⟨ρ, i, b⟩ hx
    simp only [L, mem_sigma, mem_restrExt, mem_product, mem_freeVars, mem_univ, and_true] at hx
    rcases hx with ⟨⟨href, hcard⟩, hi⟩
    have hfree : freeVars (Function.update ρ i (some b)) = (freeVars ρ).erase i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [mem_freeVars]
      · simp [mem_freeVars, Function.update_of_ne hji, hji]
    simp only [R, mem_sigma, mem_restrExt, mem_sdiff, mem_freeVars]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro j c hj
      have hji : j ≠ i := fun h => by subst h; rw [href j c hj] at hi; cases hi
      rw [Function.update_of_ne hji]
      exact href j c hj
    · rw [hfree, card_erase_of_mem (mem_freeVars.mpr hi), hcard]
    · exact mem_freeVars.mp (href.freeVars_subset (mem_freeVars.mpr hi))
    · simp
  · rintro ⟨ρ₁, i₁, b₁⟩ hx₁ ⟨ρ₂, i₂, b₂⟩ hx₂ heq
    simp only [L, mem_sigma, mem_restrExt, mem_product, mem_freeVars, mem_univ, and_true] at hx₁ hx₂
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨hupd, rfl⟩
    have hb : b₁ = b₂ := by
      have := congrFun hupd i₁
      simpa using this
    subst hb
    have hρ : ρ₁ = ρ₂ := by
      funext j
      by_cases hj : j = i₁
      · subst hj; exact hx₁.2.trans hx₂.2.symm
      · have := congrFun hupd j
        simpa [Function.update_of_ne hj] using this
    subst hρ
    rfl
  · rintro ⟨ρ', i⟩ hy
    simp only [R, mem_sigma, mem_restrExt, mem_sdiff, mem_freeVars] at hy
    rcases hy with ⟨⟨href', hcard'⟩, hi0, hni'⟩
    obtain ⟨b, hb⟩ : ∃ b, ρ' i = some b := Option.ne_none_iff_exists'.mp hni'
    let ρ := Function.update ρ' i none
    have hfree : freeVars ρ = insert i (freeVars ρ') := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [ρ, mem_freeVars]
      · simp [ρ, mem_freeVars, Function.update_of_ne hji, hji]
    refine ⟨⟨ρ, i, b⟩, ?_, ?_⟩
    · simp only [L, mem_sigma, mem_restrExt, mem_product, mem_freeVars, mem_univ, and_true]
      refine ⟨⟨?_, ?_⟩, by simp [ρ]⟩
      · intro j c hj
        have hji : j ≠ i := fun h => by subst h; rw [hi0] at hj; cases hj
        simpa [ρ, Function.update_of_ne hji] using href' j c hj
      · rw [hfree, card_insert_of_notMem (by simpa [mem_freeVars] using hni'), hcard']
        omega
    · simp only [Sigma.mk.injEq, and_true]
      funext j
      by_cases hji : j = i
      · subst hji; simp [ρ, hb]
      · simp [ρ, Function.update_of_ne hji]

lemma card_restrExt_sub_le (ρ₀ : Restr n) {ℓ s : ℕ} (hs : s ≤ ℓ)
    (hℓ : ℓ ≤ (freeVars ρ₀).card) :
    ((freeVars ρ₀).card - ℓ + 1) ^ s * (RestrExt ρ₀ (ℓ - s)).card ≤
      (2 * ℓ) ^ s * (RestrExt ρ₀ ℓ).card := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ ℓ := Nat.le_of_succ_le hs
    have hr1 : 1 ≤ ℓ - s := by omega
    have hrm : ℓ - s ≤ (freeVars ρ₀).card := (Nat.sub_le ℓ s).trans hℓ
    have hstep := card_restrExt_step ρ₀ hr1 hrm
    have heq : ℓ - s - 1 = ℓ - (s + 1) := by omega
    rw [heq] at hstep
    have hle1 : (freeVars ρ₀).card - ℓ + 1 ≤ (freeVars ρ₀).card - (ℓ - s) + 1 := by omega
    have hle2 : 2 * (ℓ - s) ≤ 2 * ℓ := by omega
    calc ((freeVars ρ₀).card - ℓ + 1) ^ (s + 1) * (RestrExt ρ₀ (ℓ - (s + 1))).card
        = ((freeVars ρ₀).card - ℓ + 1) ^ s *
            (((freeVars ρ₀).card - ℓ + 1) * (RestrExt ρ₀ (ℓ - (s + 1))).card) := by ring
      _ ≤ ((freeVars ρ₀).card - ℓ + 1) ^ s *
            (((freeVars ρ₀).card - (ℓ - s) + 1) * (RestrExt ρ₀ (ℓ - (s + 1))).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle1)
      _ = ((freeVars ρ₀).card - ℓ + 1) ^ s * (2 * (ℓ - s) * (RestrExt ρ₀ (ℓ - s)).card) := by
          rw [hstep]
      _ ≤ ((freeVars ρ₀).card - ℓ + 1) ^ s * (2 * ℓ * (RestrExt ρ₀ (ℓ - s)).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle2)
      _ = 2 * ℓ * (((freeVars ρ₀).card - ℓ + 1) ^ s * (RestrExt ρ₀ (ℓ - s)).card) := by ring
      _ ≤ 2 * ℓ * ((2 * ℓ) ^ s * (RestrExt ρ₀ ℓ).card) := Nat.mul_le_mul_left _ (ih hs')
      _ = (2 * ℓ) ^ (s + 1) * (RestrExt ρ₀ ℓ).card := by ring

/-! ### Function-level decision-tree depth -/

/-- `HasDTDepth d f` means the Boolean function `f : (Fin n → Bool) → Bool` is computed by a
Boolean decision tree of depth at most `d`. -/
inductive HasDTDepth : ℕ → ((Fin n → Bool) → Bool) → Prop
  | const (b : Bool) (d : ℕ) (f : (Fin n → Bool) → Bool) :
      (∀ x, f x = b) → HasDTDepth d f
  | branch {d : ℕ} (i : Fin n) {f : (Fin n → Bool) → Bool} :
      HasDTDepth d (fun x => f (Function.update x i false)) →
      HasDTDepth d (fun x => f (Function.update x i true)) →
      HasDTDepth (d + 1) f

lemma HasDTDepth.mono {d d' : ℕ} {f : (Fin n → Bool) → Bool} (h : HasDTDepth d f) (hdd : d ≤ d') :
    HasDTDepth d' f := by
  induction h generalizing d' with
  | const b d f hf => exact .const b d' f hf
  | @branch d i f h0 h1 ih0 ih1 =>
    obtain ⟨k, rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
    exact .branch i (ih0 (by omega)) (ih1 (by omega))

lemma HasDTDepth.not {d : ℕ} {f : (Fin n → Bool) → Bool} (h : HasDTDepth d f) :
    HasDTDepth d (fun x => !f x) := by
  induction h with
  | const b d f hf => exact .const (!b) d _ fun x => by simp [hf x]
  | branch i _ _ ih0 ih1 => exact .branch i ih0 ih1

lemma HasDTDepth.congr {d : ℕ} {f g : (Fin n → Bool) → Bool} (h : HasDTDepth d f)
    (hfg : ∀ x, f x = g x) : HasDTDepth d g := by
  have : f = g := funext hfg
  rwa [← this]

lemma HasDTDepth.comp_applyRestr {d : ℕ} {f : (Fin n → Bool) → Bool} (h : HasDTDepth d f)
    (σ : Restr n) : HasDTDepth d (fun x => f (applyRestr σ x)) := by
  induction h generalizing σ with
  | const b d f hf => exact .const b d _ fun x => hf (applyRestr σ x)
  | @branch d i f h0 h1 ih0 ih1 =>
    cases hσ : σ i with
    | none =>
      refine .branch i ?_ ?_
      · refine (ih0 σ).congr fun x => congrArg f (funext fun j => ?_)
        by_cases hji : j = i
        · subst hji; simp [applyRestr, hσ]
        · simp [applyRestr, Function.update_of_ne hji]
      · refine (ih1 σ).congr fun x => congrArg f (funext fun j => ?_)
        by_cases hji : j = i
        · subst hji; simp [applyRestr, hσ]
        · simp [applyRestr, Function.update_of_ne hji]
    | some b =>
      cases b
      · refine ((ih0 σ).mono (Nat.le_succ d)).congr fun x => congrArg f (funext fun j => ?_)
        by_cases hji : j = i
        · subst hji; simp [applyRestr, hσ]
        · simp [applyRestr, Function.update_of_ne hji]
      · refine ((ih1 σ).mono (Nat.le_succ d)).congr fun x => congrArg f (funext fun j => ?_)
        by_cases hji : j = i
        · subst hji; simp [applyRestr, hσ]
        · simp [applyRestr, Function.update_of_ne hji]

/-- Querying every variable in `V` before running depth-`d` trees for each branch `β : V → Bool`
yields a decision tree of depth `V.card + d`. -/
lemma hasDTDepth_query_finset (V : Finset (Fin n)) (ρ : Restr n) {d : ℕ}
    {f : (Fin n → Bool) → Bool}
    (hbranches : ∀ β : V → Bool, HasDTDepth d (fun x => f (applyRestr (extendOn ρ β) x))) :
    HasDTDepth (V.card + d) (fun x => f (applyRestr ρ x)) := by
  induction V using Finset.induction_on generalizing ρ with
  | empty =>
    simpa [extendOn] using hbranches Finset.elim0
  | @insert a V ha ih =>
    rw [card_insert_of_notMem ha, Nat.succ_add]
    cases hρ : ρ a with
    | some b =>
      let β_ext (b₀ : Bool) (β : V → Bool) : (insert a V : Finset (Fin n)) → Bool :=
        fun v => if hv : v.1 = a then b₀ else β ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩
      have hsub : HasDTDepth (V.card + d) (fun x => f (applyRestr ρ x)) := by
        refine ih ρ fun β => (hbranches (β_ext b β)).congr fun x => congrArg f (funext fun j => ?_)
        by_cases hja : j = a
        · subst hja
          simp [applyRestr, extendOn, ha, hρ, β_ext]
        · by_cases hjV : j ∈ V
          · have hjins : j ∈ insert a V := mem_insert_of_mem hjV
            simp [applyRestr, extendOn, hjV, hjins, β_ext, hja]
          · have hjins : j ∉ insert a V := by simp [mem_insert, hja, hjV]
            simp [applyRestr, extendOn, hjV, hjins]
      exact hsub.mono (Nat.le_succ _)
    | none =>
      let β_ext (b₀ : Bool) (β : V → Bool) : (insert a V : Finset (Fin n)) → Bool :=
        fun v => if hv : v.1 = a then b₀ else β ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩
      refine .branch a ?_ ?_
      · refine (ih (Function.update ρ a (some false)) fun β => ?_).congr fun x => ?_
        · refine (hbranches (β_ext false β)).congr fun x => congrArg f (funext fun j => ?_)
          by_cases hja : j = a
          · subst hja; simp [applyRestr, extendOn, ha, β_ext]
          · by_cases hjV : j ∈ V
            · have hjins : j ∈ insert a V := mem_insert_of_mem hjV
              simp [applyRestr, extendOn, hjV, hjins, β_ext, hja, Function.update_of_ne hja]
            · have hjins : j ∉ insert a V := by simp [mem_insert, hja, hjV]
              simp [applyRestr, extendOn, hjV, hjins, Function.update_of_ne hja]
        ·refine congrArg f (funext fun j => ?_)
          by_cases hja : j = a
          · subst hja; simp [applyRestr, hρ]
          · simp [applyRestr, Function.update_of_ne hja]
      · refine (ih (Function.update ρ a (some true)) fun β => ?_).congr fun x => ?_
        · refine (hbranches (β_ext true β)).congr fun x => congrArg f (funext fun j => ?_)
          by_cases hja : j = a
          · subst hja; simp [applyRestr, extendOn, ha, β_ext]
          · by_cases hjV : j ∈ V
            · have hjins : j ∈ insert a V := mem_insert_of_mem hjV
              simp [applyRestr, extendOn, hjV, hjins, β_ext, hja, Function.update_of_ne hja]
            · have hjins : j ∉ insert a V := by simp [mem_insert, hja, hjV]
              simp [applyRestr, extendOn, hjV, hjins, Function.update_of_ne hja]
        · refine congrArg f (funext fun j => ?_)
          by_cases hja : j = a
          · subst hja; simp [applyRestr, hρ]
          · simp [applyRestr, Function.update_of_ne hja]

/-! ### Partial-assignment terms, DNFs, and canonical decision-tree depth -/

/-- A conjunction of consistent literals on `n` variables, represented as a partial Boolean
assignment. -/
abbrev Term (n : ℕ) : Type := Fin n → Option Bool

/-- Variables constrained by a term. -/
def Term.vars (t : Term n) : Finset (Fin n) :=
  univ.filter fun i => t i ≠ none

/-- Width (number of literals) of a term. -/
def Term.width (t : Term n) : ℕ :=
  (Term.vars t).card

/-- Boolean evaluation of a term on an input `x`. -/
def Term.eval (t : Term n) (x : Fin n → Bool) : Bool :=
  decide (∀ i b, t i = some b → x i = b)

/-- Whether restriction `ρ` contradicts some literal of `t`. -/
def Term.falsified (t : Term n) (ρ : Restr n) : Prop :=
  ∃ i b, t i = some b ∧ ρ i = some (!b)

/-- Variables of `t` that remain free under `ρ`. -/
def Term.freeVars (t : Term n) (ρ : Restr n) : Finset (Fin n) :=
  univ.filter fun i => t i ≠ none ∧ ρ i = none

lemma Term.freeVars_subset_vars (t : Term n) (ρ : Restr n) :
    t.freeVars ρ ⊆ t.vars := by
  intro i hi
  simp only [Term.freeVars, Term.vars, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.1

lemma Term.freeVars_subset_freeVars (t : Term n) (ρ : Restr n) :
    t.freeVars ρ ⊆ ACC.freeVars ρ := by
  intro i hi
  simp only [Term.freeVars, ACC.freeVars, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.2

/-- The unique assignment to `V` matching the literals of `t` (defaulting to `true` outside
`t.vars`). -/
def satAssign (t : Term n) (V : Finset (Fin n)) : V → Bool :=
  fun v => (t v.1).getD true

lemma Term.eval_eq_false_of_falsified {t : Term n} {ρ : Restr n} (hf : t.falsified ρ)
    (x : Fin n → Bool) : t.eval (applyRestr ρ x) = false := by
  rcases hf with ⟨i, b, hti, hρi⟩
  rw [Term.eval, decide_eq_false_iff_not]
  intro hall
  have := hall i b hti
  simp [applyRestr, hρi] at this

lemma Term.eval_eq_true_of_not_falsified_of_freeVars_empty {t : Term n} {ρ : Restr n}
    (hnf : ¬ t.falsified ρ) (hempty : t.freeVars ρ = ∅) (x : Fin n → Bool) :
    t.eval (applyRestr ρ x) = true := by
  rw [Term.eval, decide_eq_true_eq]
  intro i b hti
  cases hρi : ρ i with
  | none =>
    have : i ∈ t.freeVars ρ := by simp [Term.freeVars, hti, hρi]
    rw [hempty] at this
    cases this
  | some c =>
    by_cases hcb : c = b
    · subst hcb; simp [applyRestr, hρi]
    · exfalso
      apply hnf
      refine ⟨i, b, hti, ?_⟩
      cases b <;> cases c <;> simp_all

lemma Term.not_falsified_extendOn_satAssign {t : Term n} {ρ : Restr n} (hnf : ¬ t.falsified ρ)
    (W : Finset (Fin n)) : ¬ t.falsified (extendOn ρ (satAssign t W)) := by
  rintro ⟨i, b, hti, hρ'⟩
  by_cases hiW : i ∈ W
  · simp [extendOn, hiW, satAssign, hti] at hρ'
  · simp [extendOn, hiW] at hρ'
    exact hnf ⟨i, b, hti, hρ'⟩

lemma Term.freeVars_extendOn_satAssign_self (t : Term n) (ρ : Restr n) :
    t.freeVars (extendOn ρ (satAssign t (t.freeVars ρ))) = ∅ := by
  ext i
  simp only [Term.freeVars, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
  intro hti
  by_cases hi : i ∈ t.freeVars ρ
  · simp [extendOn, hi]
  · have hni : ρ i ≠ none := fun h => hi (by simp [Term.freeVars, hti, h])
    simpa [extendOn, hi] using hni

lemma Term.falsified_extendOn_of_ne_satAssign {t : Term n} {ρ : Restr n}
    {β : t.freeVars ρ → Bool} (hne : β ≠ satAssign t (t.freeVars ρ)) :
    t.falsified (extendOn ρ β) := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
  have htv : t v.1 ≠ none := (mem_filter.mp v.2).2.1
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp htv
  refine ⟨v.1, b, hb, ?_⟩
  simp only [satAssign, hb, Option.getD_some] at hv
  rw [extendOn_mem _ _ v.2]
  cases b <;> cases hβ : β v <;> simp_all

/-- A disjunctive normal form is a list of partial-assignment terms. -/
abbrev Dnf (n : ℕ) : Type := List (Term n)

/-- Boolean evaluation of a DNF on an input `x`. -/
def Dnf.eval (F : Dnf n) (x : Fin n → Bool) : Bool :=
  F.any fun t => t.eval x

/-- Canonical decision-tree depth of a DNF `F` under restriction `ρ`. -/
def cdtDepth : Dnf n → Restr n → ℕ
  | [], _ => 0
  | t :: fs, ρ =>
      if t.falsified ρ then
        cdtDepth fs ρ
      else
        let V := t.freeVars ρ
        if V.card = 0 then
          0
        else
          V.card + (univ.filter fun β : V → Bool => β ≠ satAssign t V).sup
            (fun β => cdtDepth fs (extendOn ρ β))

/-- The Boolean function computed by `F` under restriction `ρ` has decision-tree depth at most
`cdtDepth F ρ`. -/
theorem hasDTDepth_dnfEval_cdtDepth (F : Dnf n) (ρ : Restr n) :
    HasDTDepth (cdtDepth F ρ) (fun x => Dnf.eval F (applyRestr ρ x)) := by
  induction F generalizing ρ with
  | nil =>
    exact .const false 0 _ fun _ => rfl
  | cons t fs ih =>
    simp only [cdtDepth]
    split_ifs with hfalse hzero
    · refine (ih ρ).congr fun x => ?_
      simp [Dnf.eval, Term.eval_eq_false_of_falsified hfalse x]
    · refine .const true 0 _ fun x => ?_
      have hemp : t.freeVars ρ = ∅ := card_eq_zero.mp hzero
      simp [Dnf.eval, Term.eval_eq_true_of_not_falsified_of_freeVars_empty hfalse hemp x]
    · set V := t.freeVars ρ
      set d := (univ.filter fun β : V → Bool => β ≠ satAssign t V).sup
        (fun β => cdtDepth fs (extendOn ρ β))
      refine hasDTDepth_query_finset V ρ (d := d) fun β => ?_
      by_cases hβ : β = satAssign t V
      · subst hβ
        refine .const true d _ fun x => ?_
        have hnf' := Term.not_falsified_extendOn_satAssign hfalse V
        have hemp' := Term.freeVars_extendOn_satAssign_self t ρ
        simp [Dnf.eval, Term.eval_eq_true_of_not_falsified_of_freeVars_empty hnf' hemp' x]
      · have hf' : t.falsified (extendOn ρ β) := Term.falsified_extendOn_of_ne_satAssign hβ
        have hle : cdtDepth fs (extendOn ρ β) ≤ d :=
          le_sup (f := fun β : V → Bool => cdtDepth fs (extendOn ρ β))
            (mem_filter.mpr ⟨mem_univ _, hβ⟩)
        refine ((ih (extendOn ρ β)).mono hle).congr fun x => ?_
        simp [Dnf.eval, Term.eval_eq_false_of_falsified hf' x]
