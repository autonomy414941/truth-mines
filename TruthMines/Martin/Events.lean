module

public import TruthMines.Martin.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Total variation on a separating sequence of finite partitions -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


variable {A : Type} [MeasurableSpace A] {μ ν ρ : Measure A} {δ γ : ℝ}

def Close (μ ν : Measure A) (δ : ℝ) :=
  ∀ s : Set A, MeasurableSet s → |μ.real s - ν.real s| ≤ δ

theorem Close.symm (h : Close μ ν δ) : Close ν μ δ := by
  intro s hs
  rw [abs_sub_comm]
  exact h s hs

theorem Close.trans (h : Close μ ν δ) (k : Close ν ρ γ) : Close μ ρ (δ+γ) :=
  fun s hs => (abs_sub_le _ (ν.real s) _).trans (add_le_add (h s hs) (k s hs))

theorem Close.map {D : Type} [MeasurableSpace D] {f : A → D}
    (h : Close μ ν δ) (hf : Measurable f) : Close (μ.map f) (ν.map f) δ := by
  intro s hs
  rw [Measure.real,Measure.real,Measure.map_apply hf hs,Measure.map_apply hf hs]
  exact h _ (hf hs)

theorem Close.eq [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Close μ ν 0) : μ = ν := by
  ext s hs
  have he := sub_eq_zero.mp (abs_nonpos_iff.mp (h s hs))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp he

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

theorem Reads.close (h : Reads T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hd : ∀ n (U : Set (B n)), |μ.real (T n ⁻¹' U) - ν.real (T n ⁻¹' U)| ≤ δ) :
    Close μ ν δ := by
  intro s hs
  by_contra! hlt
  obtain ⟨n,E,he,U,hu⟩ := (h.approx (μ+ν) hs (sub_pos.mpr hlt)).exists
  rw [Measure.real,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at he
  change μ.real Eᶜ + ν.real Eᶜ < _ at he
  have hx : ∀ x ∈ E, x ∈ s ↔ x ∈ T n ⁻¹' U := hu
  have h₁ := event_diff (μ:=μ) hx
  have h₂ := event_diff (μ:=ν) hx
  rw [abs_sub_comm] at h₂
  linarith [hd n U,abs_sub_le (μ.real s) (μ.real (T n ⁻¹' U)) (ν.real s),
    abs_sub_le (μ.real (T n ⁻¹' U)) (ν.real (T n ⁻¹' U)) (ν.real s)]

end TruthMines.Martin
