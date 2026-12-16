module

public import TruthMines.AnalyticSpread.Fibers
public import TruthMines.AnalyticSpread.Compact

/-!
# Finite partitions of all exponents

Each tight set projects a compact face, with one additional diagonal
direction allowed in the positive-shift case. General position bounds
its size. The possible bases and the possible free sets are both finite.
-/

@[expose] public section

namespace TruthMines.AnalyticSpread

open StanleyDeficit

variable {W : Type}

/-- Finite Stanley decomposition in the fine multigrading. -/
def Decomposes (D : Set (W → ℕ)) (P : Finset (Space W)) : Prop :=
  (∀ p ∈ P, ∀ x, p.contains x → x ∈ D) ∧
  ∀ x ∈ D, ∃! p, p ∈ P ∧ p.contains x

variable [Fintype W] {G : Finset (W → ℕ)} {δ : W → ℝ} {x : W → ℕ}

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

private theorem finite_fibers (hd : Perturbation G δ) {p : (W → ℕ) → Pair W}
    (hp : ∀ x, Best G (point x + δ) (p x)) (D : Set (W → ℕ)) :
    ((fun x => fiber δ (p x) x) '' D).Finite := by
  let L : (W → ℕ) × Finset W → Space W := fun r => ⟨r.1, r.2⟩
  apply (((finite_box (W := W) (cap G)).prod (Set.finite_univ (α := Finset W))).image L).subset
  rintro _ ⟨x, _, rfl⟩
  exact ⟨((fiber δ (p x) x).base, (fiber δ (p x) x).free),
    ⟨fiber_bound hd (hp x), Set.mem_univ _⟩, rfl⟩

theorem decompose (hd : Perturbation G δ) {p : (W → ℕ) → Pair W}
    (hp : ∀ x, Best G (point x + δ) (p x)) (D : Set (W → ℕ))
    (hD : ∀ x ∈ D, ∀ y, (p x).1 = (p y).1 → y ∈ D)
    (b : Bool) (hb : ∀ x ∈ D, b = false → (p x).1 = 0) :
    ∃ P, Decomposes D P ∧
      ∀ q ∈ P, Fintype.card W + 1 ≤ q.free.card + spread G + b.toNat := by
  classical
  let P := (finite_fibers hd hp D).toFinset
  have mem (q) : q ∈ P ↔ ∃ x ∈ D, fiber δ (p x) x = q := Set.Finite.mem_toFinset _
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro q hq y hy
    obtain ⟨x, hx, rfl⟩ := (mem q).mp hq
    exact hD x hx y (congrArg Prod.fst (fiber_same (hp x) (hp y) hy).1)
  · intro x hx
    refine ⟨_, ⟨(mem _).mpr ⟨x, hx, rfl⟩, fiber_self _ _ _⟩, ?_⟩
    rintro q ⟨hq, h⟩
    obtain ⟨y, _, rfl⟩ := (mem q).mp hq
    exact (fiber_same (hp y) (hp x) h).2
  intro q hq
  obtain ⟨x, hx, rfl⟩ := (mem q).mp hq
  exact many_free hd (hp x) (hb x hx)

end TruthMines.AnalyticSpread
