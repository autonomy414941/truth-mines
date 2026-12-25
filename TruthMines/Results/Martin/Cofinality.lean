module

public import TruthMines.Results.Martin.Action
public import TruthMines.Results.Martin.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A free Borel action forcing Turing-cofinal range -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability
namespace TruthMines.Results.Martin


/-!
This addresses Marks, *Uniformity, universality and computability theory*,
Conjecture 3.15. The result proved here is the cofinal range theorem for
a single free Borel action. It needs no determinacy hypothesis.

To see the application, take the disjoint union of two copies of the action.
A Borel reduction to Turing equivalence restricts on each copy to a
countable-to-one homomorphism, since all orbits are countable. The two
Turing saturations of the images are disjoint, Borel by Lusin–Novikov,
and cofinal by the theorem. This contradicts Martin's Borel cone theorem.
The final deduction uses those classical results externally.
-/

theorem generator_below {F : Source → X}
    (h : ∀ g p, oracle (F (action g p)) ≤ᵀ oracle (F p)) (a : Alphabet) (p : Source) :
    oracle (F (movePoint a p)) ≤ᵀ oracle (F p) := by
  have hh := h (FreeGroup.of a)⁻¹ p
  rw [map_inv,action_of,inv_inv] at hh
  exact hh

theorem hits_cone {F : Source → X} (hF : Measurable F)
    (hc : ∀ y, {p | F p = y}.Countable)
    (h : ∀ g p, oracle (F (action g p)) ≤ᵀ oracle (F p)) (b : X) :
    ∃ p, oracle b ≤ᵀ oracle (F p) := by
  let G (x : FreePart) := F (b,x)
  let H := Function.extend (Subtype.val : FreePart → X) G (fun _ => 0)
  have he (x : FreePart) : H x.val = F (b,x) :=
    Subtype.val_injective.extend_apply G _ x
  have hm : Measurable H := (MeasurableEmbedding.subtype_coe measurable_free).measurable_extend
    (hF.comp measurable_prodMk_left) measurable_const
  have hf (y : X) : {x ∈ FreePart | H x = y}.Countable := by
    apply ((hc y).image (fun p : Source => p.2.val)).mono
    rintro x ⟨hx,hxy⟩
    exact ⟨(b,⟨x,hx⟩),(he ⟨x,hx⟩).symm.trans hxy,rfl⟩
  have ha (a : Alphabet) (x : X) (hx : x ∈ FreePart) :
      oracle (H (arrow a b x)) ≤ᵀ oracle (H x) := by
    have hh := generator_below h a (b,⟨x,hx⟩)
    let z := movePoint a (b,⟨x,hx⟩)
    exact (show oracle (H z.2.val) ≤ᵀ oracle (H (⟨x,hx⟩ : FreePart).val) by
      rw [he,he]; exact hh)
  have hu : ∀ᵐ x ∂fair, oracle b ≤ᵀ oracle (H x) := by
    apply slice_recovery b hm hf
    · intro s x hx
      have hh := ha (.inl s.val) x hx
      rw [show arrow (.inl s.val) b x = child 4096 s x by
        simp [arrow,addPattern,child]; rfl] at hh
      exact hh
    · exact fun r => ha (.inr r)
  obtain ⟨x,hx,hb⟩ := (ae_free.and hu).exists
  exact ⟨(b,⟨x,hx⟩),by rw [← he]; exact hb⟩

/-- Some free Borel action of a countably generated free group on a standard
Borel space has the following property. Every countable-to-one Borel orbit
homomorphism into Turing equivalence has range meeting every Turing cone.
The target is Cantor space with an eight-letter alphabet. The reducibility
and equivalence relations are those of Mathlib on its letter oracles. -/
theorem free_cone_meeting :
    ∃ ρ : FreeGroup (ℕ ⊕ Option Bool) →* Equiv.Perm Source,
      (∀ g, Measurable (ρ g)) ∧ (∀ g p, ρ g p = p → g = 1) ∧
      ∀ F : Source → X, Measurable F → (∀ y, {p | F p = y}.Countable) →
        (∀ g p, oracle (F (ρ g p)) ≡ᵀ oracle (F p)) →
        ∀ b : X, ∃ p, oracle b ≤ᵀ oracle (F p) :=
  ⟨action,action_measurable,action_free,fun _ hm hc h =>
    hits_cone hm hc (fun g p => (h g p).1)⟩

end TruthMines.Results.Martin
