module

public import TruthMines.SpinResonance.Probability
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

/-- Disorder on the full integer line. -/
abbrev iid (W : ℝ) : Measure (ℤ → ℝ) := Measure.infinitePi fun _ => siteLaw W

abbrev Slots (n : ℕ) :=
  (Fin n ⊕ Fin (buffer n) ⊕ Fin (buffer n) ⊕ Unit) ⊕ Unit

variable {n : ℕ}

def offset (n : ℕ) : Slots n → ℤ
  | .inl (.inl i) => i.val + 1
  | .inl (.inr (.inl i)) => -((i.val : ℤ) + 1)
  | .inl (.inr (.inr (.inl i))) => n + 2 + i.val
  | .inl (.inr (.inr (.inr _))) => 0
  | .inr _ => n + 1

theorem offset_injective (n : ℕ) : Function.Injective (offset n) := by
  rintro ((i|i|i|⟨⟩)|⟨⟩) ((j|j|j|⟨⟩)|⟨⟩) h <;> simp only [offset] at h <;>
    first | rfl | omega | simp only [Sum.inl.injEq, Sum.inr.injEq]; apply Fin.ext; omega

theorem offset_range (i : Slots n) :
    -(buffer n : ℤ) ≤ offset n i ∧ offset n i ≤ n + 1 + (buffer n : ℤ) := by
  rcases i with ((i|i|i|⟨⟩)|⟨⟩) <;> simp only [offset] <;> omega

def assemble (n : ℕ) (u : Slots n → ℝ) : Fields n :=
  (((fun i => u (.inl (.inl i))), (fun i => u (.inl (.inr (.inl i)))),
    (fun i => u (.inl (.inr (.inr (.inl i))))), u (.inl (.inr (.inr (.inr ()))))),
    u (.inr ()))

def readWindow (n : ℕ) (x : ℤ) (ω : ℤ → ℝ) : Fields n :=
  assemble n (fun i => ω (x + offset n i))

private theorem splitLaw (W : ℝ) {A B C D : Type} [Fintype A] [Fintype B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure C} {ν : Measure D}
    {f : (A → ℝ) → C} {g : (B → ℝ) → D}
    (hf : MeasurePreserving f (Measure.pi (fun _ : A => siteLaw W)) μ)
    (hg : MeasurePreserving g (Measure.pi (fun _ : B => siteLaw W)) ν) :
    MeasurePreserving (fun u : A ⊕ B → ℝ =>
      (f (fun a => u (.inl a)), g (fun b => u (.inr b))))
      (Measure.pi (fun _ : A ⊕ B => siteLaw W)) (μ.prod ν) :=
  (hf.prod hg).comp (measurePreserving_sumPiEquivProdPi
    (X := fun _ => ℝ) (fun _ : A ⊕ B => siteLaw W))

theorem assemble_law (W : ℝ) (n : ℕ) :
    MeasurePreserving (assemble n) (Measure.pi (fun _ : Slots n => siteLaw W)) (fieldLaw W n) := by
  have h : MeasurePreserving (fun u : Unit → ℝ => u ())
      (Measure.pi (fun _ => siteLaw W)) (siteLaw W) :=
    measurePreserving_funUnique (siteLaw W) Unit
  have a := MeasurePreserving.id (lineLaw W n)
  have b := MeasurePreserving.id (lineLaw W (buffer n))
  exact splitLaw W (splitLaw W a (splitLaw W b (splitLaw W b h))) h

theorem readWindow_law (W : ℝ) (n : ℕ) (x : ℤ) :
    MeasurePreserving (readWindow n x) (iid W) (fieldLaw W n) := by
  have hi : Function.Injective (fun i => x + offset n i) :=
    fun _ _ he => offset_injective n (add_left_cancel he)
  apply (assemble_law W n).comp (f := fun ω : ℤ → ℝ => fun i => ω (x + offset n i))
  refine ⟨Measurable.of_eval (fun _ => measurable_pi_apply _), ?_⟩
  rw [iid, Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

end TruthMines.SpinResonance
