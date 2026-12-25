module

public import TruthMines.Results.Martin.Correct
public import TruthMines.Results.Martin.Fiber
public import TruthMines.Results.Martin.Recurse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Almost sure computation of the base from a countable-to-one homomorphism -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability
namespace TruthMines.Results.Martin


variable {F : X → X} {k : ℕ}

theorem prepare (hF : Measurable F) (hf : ∀ y, {x ∈ FreePart | F x = y}.Countable)
    (hk : k = 4096) (h : ∀ s x, Below (F (child k s x)) (F x))
    {ε : ℝ} (he : 0 < ε) (hs : 2*ε ≤ 1/32) :
    ∃ (D : X → X) (U : Set X) (P : Path k → Program), Prepared D U P ∧
      (∀ x, SameDegree (D x) (F x)) ∧ MeasurableSet (safe k U) ∧ fair.real (safe k U)ᶜ ≤ 4*ε := by
  let : NeZero k := ⟨by omega⟩
  obtain ⟨n,hn,A,ha,ha',hi⟩ := large_tag hF hf he
  let D (x : X) := tag n x (F x)
  have heq (x : X) : SameDegree (D x) (F x) := tag_degree _ _ _
  have hb (s : Path k) (x : X) : Below (D (child k s x)) (D x) :=
    (heq _).1.trans ((h s x).trans (heq x).2)
  obtain ⟨P,U,hu,hu',hv⟩ := child_lookup (measurable_tag n hF) k ha hi hb he ha'
  obtain ⟨hm,hc⟩ := safe_bound hk hu (hu'.trans hs)
  exact ⟨D,U,P,⟨fun x => by simp [D,tag,hn],hv⟩,heq,hm,by linarith⟩

theorem recover_row (hF : Measurable F) (hf : ∀ y, {x ∈ FreePart | F x = y}.Countable)
    (hk : k = 4096) (h : ∀ s x, Below (F (child k s x)) (F x))
    {g : X → X} {u : Stream} (hg : MeasurePreserving g fair fair)
    (hs : ∀ x, Signal x (g x) u) (hb : ∀ x, Below (F (g x)) (F x)) :
    ∀ᵐ x ∂fair, Below (repeatRow u) (F x) := by
  let A := {x | ¬ Below (repeatRow u) (F x)}
  suffices fair.real A = 0 from ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp this)
  by_contra hn
  have hp : 0 < fair.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  let ε := min (fair.real A / 16) (1/64)
  obtain ⟨D,U,P,hP,he,hm,hc⟩ := prepare hF hf hk h
    (show 0 < ε by unfold ε; positivity) (by linarith [show ε ≤ 1/64 from min_le_right _ _])
  have ha : A ⊆ (safe k U)ᶜ ∪ g ⁻¹' (safe k U)ᶜ := by
    intro x hx
    by_contra! hne
    obtain ⟨hx',hg'⟩ : x ∈ safe k U ∧ g x ∈ safe k U := by simpa using hne
    exact hx (hP.recovers (hs x) hx' hg' (he x).1 ((he (g x)).1.trans (hb x)))
  have hh := (measureReal_mono (μ:=fair) ha).trans (measureReal_union_le _ _)
  rw [hg.measureReal_preimage hm.compl.nullMeasurableSet] at hh
  linarith [show ε ≤ fair.real A / 16 from min_le_left _ _]

/-- On each fixed base, it suffices to send the oriented generator edges to
Turing reductions. Only countability on the free part of this slice is needed. -/
theorem slice_recovery (b : X) (hF : Measurable F)
    (hf : ∀ y, {x ∈ FreePart | F x = y}.Countable)
    (hc : ∀ (s : Path 4096) x, x ∈ FreePart → oracle (F (child 4096 s x)) ≤ᵀ oracle (F x))
    (ht : ∀ r x, x ∈ FreePart → oracle (F (compareAt b r x)) ≤ᵀ oracle (F x)) :
    ∀ᵐ x ∂fair, oracle b ≤ᵀ oracle (F x) := by
  let G (x : X) := if x ∈ FreePart then F x else 0
  have hg : Measurable G := Measurable.ite measurable_free hF measurable_const
  have ha (y : X) : {x ∈ FreePart | G x = y}.Countable :=
    by
      apply (hf y).mono
      rintro x ⟨hx,hy⟩
      exact ⟨hx,by simpa [G,hx] using hy⟩
  have h₁ (s : Path 4096) (x : X) : Below (G (child 4096 s x)) (G x) := by
    by_cases h : x ∈ FreePart
    · simpa [G,free_child,h] using below_of_turing (hc s x h)
    · simp [G,free_child,h,Below.refl]
  have h₂ (r : Row) (x : X) : Below (G (compareAt b r x)) (G x) := by
    by_cases h : x ∈ FreePart
    · simpa [G,free_compare,h] using below_of_turing (ht r x h)
    · simp [G,free_compare,h,Below.refl]
  have hr : ∀ᵐ x ∂fair, ∀ r, Below (repeatRow (b r)) (G x) :=
    ae_all_iff.mpr fun r => recover_row hg ha rfl h₁
      (compare_law b r) (signal_compare b r) (h₂ r)
  filter_upwards [hr,ae_free] with x hx hx'
  simpa [G,hx'] using (from_rows hx).turing

end TruthMines.Results.Martin
