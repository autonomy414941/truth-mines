module

public import TruthMines.Results.Martin.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Controlling event probabilities by cylinders -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin

variable {A : Type} [MeasurableSpace A] {μ ν ρ : Measure A} {δ γ : ℝ}

theorem event_le [IsFiniteMeasure μ] {s t E : Set A} (h : ∀ x ∈ E, x ∈ s → x ∈ t) :
    μ.real s ≤ μ.real t + μ.real Eᶜ := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le t Eᶜ)
  intro x hx
  by_cases he : x ∈ E
  · exact .inl (h x he hx)
  · exact .inr he

theorem event_diff [IsFiniteMeasure μ] {s t E : Set A} (h : ∀ x ∈ E, x ∈ s ↔ x ∈ t) :
    |μ.real s - μ.real t| ≤ μ.real Eᶜ := by
  rw [abs_le]
  constructor <;> linarith [event_le (μ:=μ) (s:=s) (t:=t) (E:=E) (fun x hx => (h x hx).mp),
    event_le (μ:=μ) (s:=t) (t:=s) (E:=E) (fun x hx => (h x hx).mpr)]

variable [TopologicalSpace A] [T2Space A] [CompactSpace A] [SecondCountableTopology A]
  [BorelSpace A] {B : ℕ → Type} [∀ n, TopologicalSpace (B n)] [∀ n, T2Space (B n)]
  {T : ∀ n, A → B n}

theorem Reads.approx (h : Reads T) (μ : Measure A) [IsFiniteMeasure μ]
    {s : Set A} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ E : Set A, μ.real Eᶜ < ε ∧
      ∃ U : Set (B n), ∀ x ∈ E, x ∈ s ↔ T n x ∈ U := by
  let f := s.indicator (fun _ => (1 : ℕ))
  filter_upwards [h.lookup μ (show Measurable f from measurable_const.indicator hs) hε] with n hn
  obtain ⟨E,_,he,hf⟩ := hn
  refine ⟨E,he,T n '' (E ∩ s),?_⟩
  intro x hx
  constructor
  · exact fun h => ⟨x,⟨hx,h⟩,rfl⟩
  · rintro ⟨y,⟨hy,hys⟩,he⟩
    have hh : f y = f x := hf y hy x hx he
    by_contra ht
    simp [f,hys,ht] at hh


end TruthMines.Results.Martin
