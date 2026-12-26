module

public import TruthMines.Results.AnalyticSpread.Fibers
public import TruthMines.Results.AnalyticSpread.Compact

/-!
# Finite partitions of all exponents

Each tight set projects a compact face, with one additional diagonal
direction allowed in the positive-shift case. General position bounds
its size. The possible bases and the possible free sets are both finite.
-/

@[expose] public section

namespace TruthMines.Results.AnalyticSpread

open Core.Combinatorics

variable {W : Type} [Fintype W] {G : Finset (W → ℕ)} {δ : W → ℝ} {x : W → ℕ}

private theorem many_free (hd : Perturbation G δ) {p : Pair W}
    (hp : Best G (point x + δ) p) {b : Bool} (hb : b = false → p.1 = 0) :
    Fintype.card W + 1 ≤ (fiber δ p x).free.card + spread G + b.toNat := by
  classical
  obtain ⟨H, hu, hf⟩ := minimal_face hp.mem.2.1 hp.minimal
  have hr := face_le hf
  have hl := hd.generic H (slack δ p x)ᶜ b x p.2 p.1 hu hb
    (fun _ hi => tight hp (Finset.mem_compl.mp hi))
  have he := Finset.card_compl_add_card (slack δ p x)
  change Fintype.card W + 1 ≤ (slack δ p x).card + spread G + b.toNat
  omega

theorem decompose (hd : Perturbation G δ) {p : (W → ℕ) → Pair W}
    (hp : ∀ x, Best G (point x + δ) (p x)) (D : Set (W → ℕ))
    (hD : ∀ x ∈ D, ∀ y, (p x).1 = (p y).1 → y ∈ D)
    (b : Bool) (hb : ∀ x ∈ D, b = false → (p x).1 = 0) :
    ∃ P, Decomposes D P ∧
      ∀ q ∈ P, Fintype.card W + 1 ≤ q.free.card + spread G + b.toNat := by
  obtain ⟨P, hP, hmem⟩ := Decomposes.of_fibers (D := D) (fun x => fiber δ (p x) x) (cap G)
    (fun x _ => fiber_bound hd (hp x))
    (fun x _ => fiber_self δ (p x) x)
    (fun x hx y hy =>
      ⟨hD x hx y (congrArg Prod.fst (fiber_same (hp x) (hp y) hy).1),
        (fiber_same (hp x) (hp y) hy).2.symm⟩)
  refine ⟨P, hP, fun q hq => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hmem q hq
  exact many_free hd (hp x) (hb x hx)

end TruthMines.Results.AnalyticSpread
