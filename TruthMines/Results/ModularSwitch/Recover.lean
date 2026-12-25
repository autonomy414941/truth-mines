module

public import TruthMines.Results.ModularSwitch.Copies

/-!
# The record in the other characteristic determines the answer
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {t N q n s m p a c L : ℕ} {ι : Type}

def record (L : ℕ) (B : ι → Bank N s m) (x : Point N) : ι → ZMod L :=
  fun i => ((B i).total x : ZMod L)

/-- Any value determined by the record can be read by one table,
without restrictions on how the table is filled off its image. -/
theorem factors {X Y : Type} (f : X → Y) (g : X → Bool)
    (h : ∀ x y, f x = f y → g x = g y) : ∃ F : Y → Bool, ∀ x, F (f x) = g x := by
  classical
  refine ⟨fun y => decide (∃ x, f x = y ∧ g x = true), ?_⟩
  intro x
  by_cases hx : g x = true
  · simpa [hx] using (show ∃ y, f y = f x ∧ g y = true from ⟨x, rfl, hx⟩)
  · have hn : ¬∃ y, f y = f x ∧ g y = true := by
      rintro ⟨y, hy, he⟩
      exact hx ((h x y hy.symm).trans he)
    simp [hn, hx]

/-- The input scale is multiplied by J, a unit modulo q. The test on
the entire record is arbitrary even though the top acceptance pattern
need not be a product under the Chinese remainder theorem. -/
theorem recover [Fact p.Prime] (hcop : Nat.Coprime (p^a) L)
    (ht : t = copies (p^a) (p^c)) (e : Layout t N q n)
    {C : Bank n s (p^c)} {A : ZMod (p^a*L) → Bool} {R : ZMod q → Bool}
    (h : Computes C A R) (z : Point q) :
    ∃ F : (Mask t (p^a*p^c) → ZMod L) → Bool, ∀ x : Point N,
      F (record L (fun S : Mask t (p^a*p^c) => asData e C S.val z) x) =
      R ((p^a*p^c*(x.card+z.card) : ℕ) : ZMod q) := by
  apply factors
  intro x y hv
  obtain ⟨S, hS, hp⟩ := collision a ht (asSwitches_empty e C x y z)
  rw [asSwitches_total, asSwitches_total] at hp
  let i : Mask t (p^a*p^c) := ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩
  have hl : ((asData e C S z).total x : ZMod L) = (asData e C S z).total y := congrFun hv i
  rw [asData_total, asData_total] at hl
  have he : (C.total (repeatOn e S x z) : ZMod (p^a*L)) =
      C.total (repeatOn e S y z) := by
    rw [ZMod.natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨(ZMod.natCast_eq_natCast_iff ..).mp hp, (ZMod.natCast_eq_natCast_iff ..).mp hl⟩
  have hh := congrArg A he
  rw [h _, h _, repeat_card, repeat_card, hS] at hh
  exact hh


end TruthMines.Results.ModularSwitch
