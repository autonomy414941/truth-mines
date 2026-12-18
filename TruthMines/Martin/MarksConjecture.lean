module

public import TruthMines.Martin.Treeable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Resolution of Marks' Conjecture 3.15: `E_{∞T} ≰_B ≡_T^{2^ω}`

Combining Martin's Borel Cone Theorem (`martin_borel_cone_X`), Borel Turing saturation
(`measurableSet_turingSaturation`), the mass-transport finite-fiber lexicographic selector
(`borel_cofinal_image_of_reduction`), and the direct Borel reduction `twoCopyRel ≤_B F(F_2, 2)`
(`twoCopyRel_le_freeShiftF2`), we prove that neither `twoCopyRel` nor `F(F_2, 2)` — and hence
neither any universal treeable countable Borel equivalence relation nor any universal countable
Borel equivalence relation — is Borel reducible to Turing equivalence on `X` or on `ℕ → Bool`.
-/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability

namespace TruthMines.Martin

/-- Turing equivalence on standard Cantor space `ℕ → Bool`. -/
def turingEquivCantor (x y : ℕ → Bool) : Prop := cantorOracle x ≡ᵀ cantorOracle y

/-- `SameDegree` on `X` is Borel reducible to `turingEquivCantor` on `ℕ → Bool` (and conversely). -/
theorem turingEquivCantor_le_sameDegree : BorelReducible turingEquivCantor SameDegree := by
  refine ⟨packCantor, measurable_packCantor, fun x y => ?_⟩
  rw [same_iff_turing]
  have hx := packCantor_turingEquiv x
  have hy := packCantor_turingEquiv y
  constructor
  · intro h
    exact ⟨(hx.1.trans h.1).trans hy.2, (hy.1.trans h.2).trans hx.2⟩
  · intro h
    exact ⟨(hx.2.trans h.1).trans hy.1, (hy.2.trans h.2).trans hx.1⟩

/-- The two-copy action orbit equivalence relation `twoCopyRel` is not Borel reducible
to Turing equivalence `SameDegree` on `X`. -/
theorem twoCopyRel_not_borelReducible_turing : ¬ BorelReducible twoCopyRel SameDegree := by
  rintro ⟨f, hf, hred⟩
  let f₀ : Source → X := fun p => f (false, p)
  let f₁ : Source → X := fun p => f (true, p)
  have hf₀ : Measurable f₀ := hf.comp (measurable_const.prodMk measurable_id)
  have hf₁ : Measurable f₁ := hf.comp (measurable_const.prodMk measurable_id)
  have hsep₀ : ∀ p q : Source, f₀ p = f₀ q → ∃ g : Γ, action g p = q := by
    intro p q hpq
    have hsame : SameDegree (f (false, p)) (f (false, q)) := by
      rw [show f (false, p) = f (false, q) from hpq]
      exact same_equivalence.refl _
    obtain ⟨g, hg⟩ := (hred (false, p) (false, q)).mpr hsame
    exact ⟨g, congrArg Prod.snd hg⟩
  have hsep₁ : ∀ p q : Source, f₁ p = f₁ q → ∃ g : Γ, action g p = q := by
    intro p q hpq
    have hsame : SameDegree (f (true, p)) (f (true, q)) := by
      rw [show f (true, p) = f (true, q) from hpq]
      exact same_equivalence.refl _
    obtain ⟨g, hg⟩ := (hred (true, p) (true, q)).mpr hsame
    exact ⟨g, congrArg Prod.snd hg⟩
  have horb₀ : ∀ g : Γ, ∀ p : Source, oracle (f₀ (action g p)) ≤ᵀ oracle (f₀ p) := by
    intro g p
    have hsame : SameDegree (f (false, p)) (f (false, action g p)) :=
      (hred (false, p) (false, action g p)).mp ⟨g, rfl⟩
    exact (same_iff_turing.mp hsame).2
  have horb₁ : ∀ g : Γ, ∀ p : Source, oracle (f₁ (action g p)) ≤ᵀ oracle (f₁ p) := by
    intro g p
    have hsame : SameDegree (f (true, p)) (f (true, action g p)) :=
      (hred (true, p) (true, action g p)).mp ⟨g, rfl⟩
    exact (same_iff_turing.mp hsame).2
  obtain ⟨B₀, hB₀_ms, hB₀_sub, hB₀_cof⟩ := borel_cofinal_image_of_reduction hf₀ hsep₀ horb₀
  obtain ⟨B₁, hB₁_ms, hB₁_sub, hB₁_cof⟩ := borel_cofinal_image_of_reduction hf₁ hsep₁ horb₁
  let S₀ : Set X := {y : X | ∃ x ∈ B₀, SameDegree x y}
  let S₁ : Set X := {y : X | ∃ x ∈ B₁, SameDegree x y}
  have hS₀_ms : MeasurableSet S₀ := measurableSet_turingSaturation hB₀_ms
  have hS₁_ms : MeasurableSet S₁ := measurableSet_turingSaturation hB₁_ms
  have hS₀_inv : ∀ x y : X, SameDegree x y → (x ∈ S₀ ↔ y ∈ S₀) := by
    intro x y hxy
    constructor
    · rintro ⟨z, hz, hzx⟩; exact ⟨z, hz, hzx.trans hxy⟩
    · rintro ⟨z, hz, hzy⟩; exact ⟨z, hz, hzy.trans hxy.symm⟩
  have hS₁_inv : ∀ x y : X, SameDegree x y → (x ∈ S₁ ↔ y ∈ S₁) := by
    intro x y hxy
    constructor
    · rintro ⟨z, hz, hzx⟩; exact ⟨z, hz, hzx.trans hxy⟩
    · rintro ⟨z, hz, hzy⟩; exact ⟨z, hz, hzy.trans hxy.symm⟩
  have hS₀_cone : ∃ a₀ : X, ∀ x : X, Below a₀ x → x ∈ S₀ := by
    rcases martin_borel_cone_X hS₀_ms hS₀_inv with h | ⟨a, ha⟩
    · exact h
    · obtain ⟨y, hyB, hy_ge⟩ := hB₀_cof a
      exact (ha y (below_iff_turing.mpr hy_ge) ⟨y, hyB, same_equivalence.refl y⟩).elim
  have hS₁_cone : ∃ a₁ : X, ∀ x : X, Below a₁ x → x ∈ S₁ := by
    rcases martin_borel_cone_X hS₁_ms hS₁_inv with h | ⟨a, ha⟩
    · exact h
    · obtain ⟨y, hyB, hy_ge⟩ := hB₁_cof a
      exact (ha y (below_iff_turing.mpr hy_ge) ⟨y, hyB, same_equivalence.refl y⟩).elim
  obtain ⟨a₀, ha₀⟩ := hS₀_cone
  obtain ⟨a₁, ha₁⟩ := hS₁_cone
  obtain ⟨z, hz₀, hz₁⟩ := exists_upper_bound a₀ a₁
  obtain ⟨x₀, hx₀B, hx₀z⟩ := ha₀ z hz₀
  obtain ⟨x₁, hx₁B, hx₁z⟩ := ha₁ z hz₁
  obtain ⟨p, rfl⟩ := hB₀_sub hx₀B
  obtain ⟨q, rfl⟩ := hB₁_sub hx₁B
  have hsame : SameDegree (f (false, p)) (f (true, q)) := hx₀z.trans hx₁z.symm
  obtain ⟨g, hg⟩ := (hred (false, p) (true, q)).mpr hsame
  have hbool : false = true := congrArg Prod.fst hg
  exact Bool.noConfusion hbool

/-- The free Bernoulli shift `F(F_2, 2)` is not Borel reducible to Turing equivalence on `X`. -/
theorem freeShiftF2_not_borelReducible_turing : ¬ BorelReducible freeShiftF2Rel SameDegree :=
  fun h => twoCopyRel_not_borelReducible_turing (twoCopyRel_le_freeShiftF2.trans h)

/-- The free Bernoulli shift `F(F_2, 2)` is not Borel reducible to Turing equivalence on `ℕ → Bool`. -/
theorem freeShiftF2_not_borelReducible_turingCantor :
    ¬ BorelReducible freeShiftF2Rel turingEquivCantor :=
  fun h => freeShiftF2_not_borelReducible_turing (h.trans turingEquivCantor_le_sameDegree)

/-- There exists a treeable countable Borel equivalence relation on a standard Borel space
that is not Borel reducible to Turing equivalence on `ℕ → Bool`. -/
theorem exists_treeable_cber_not_borelReducible_turing :
    ∃ (α : Type) (_ : MeasurableSpace α) (_ : StandardBorelSpace α) (E : α → α → Prop),
      IsTreeableCBER E ∧ ¬ BorelReducible E turingEquivCantor :=
  ⟨FreeShiftF2Space, inferInstance, inferInstance, freeShiftF2Rel,
   freeShiftF2Rel_isTreeableCBER, freeShiftF2_not_borelReducible_turingCantor⟩

/-- Marks' Conjecture 3.15 (negative resolution): no universal treeable countable Borel
equivalence relation `E` on a standard Borel space is Borel reducible to Turing equivalence
on `ℕ → Bool`. -/
theorem marks_conjecture_3_15 {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    {E : α → α → Prop}
    (huniv : ∀ (β : Type) [MeasurableSpace β] [StandardBorelSpace β] (F : β → β → Prop),
      IsTreeableCBER F → BorelReducible F E) :
    ¬ BorelReducible E turingEquivCantor :=
  fun h => freeShiftF2_not_borelReducible_turingCantor
    ((huniv FreeShiftF2Space freeShiftF2Rel freeShiftF2Rel_isTreeableCBER).trans h)

/-- Corollary for universal countable Borel equivalence relations (`E_∞ ≰_B ≡_T^{2^ω}`). -/
theorem universal_cber_not_borelReducible_turing {α : Type} [MeasurableSpace α]
    [StandardBorelSpace α] {E : α → α → Prop}
    (huniv : ∀ (β : Type) [MeasurableSpace β] [StandardBorelSpace β] (F : β → β → Prop),
      IsCBER F → BorelReducible F E) :
    ¬ BorelReducible E turingEquivCantor :=
  fun h => freeShiftF2_not_borelReducible_turingCantor
    ((huniv FreeShiftF2Space freeShiftF2Rel freeShiftF2Rel_isTreeableCBER.toIsCBER).trans h)

end TruthMines.Martin
