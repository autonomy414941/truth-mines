module

public import TruthMines.Martin.Correct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Almost sure recovery from signal comparisons -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def Invariant (F : X → X) := ∀ ⦃x y⦄, SameDegree x y → SameDegree (F x) (F y)
def FixedDegree (F : X → X) := ∃ y, ∀ᵐ x ∂fair, SameDegree y (F x)

variable {F : X → X}

theorem Invariant.fixed_of_atom (h : Invariant F) (hF : Measurable F) (hd : ¬ Diffuse F) :
    FixedDegree F := by
  obtain ⟨y,hy⟩ := not_forall.mp hd
  let s := {x | SameDegree y (F x)}
  have hm : MeasurableSet s := measurable_degree measurable_const hF
  have hp : fair s ≠ 0 := fun hn => hy (measure_mono_null (fun x hx =>
    show SameDegree y (F x) by rw [show F x = y from hx]; exact same_equivalence.refl _) hn)
  refine ⟨y,ae_iff.mpr (ergodic hm hp ?_)⟩
  intro i j hij b r
  ext x
  have hh := h (gen_degree hij b r x)
  exact ⟨fun he => SameDegree.trans he hh,fun he => SameDegree.trans he hh.symm⟩

theorem Invariant.selectors (h : Invariant F) (hF : Measurable F) : Selectors F := by
  intro i j hij b r
  obtain ⟨c,hc,L,hL⟩ := index_of_below hF (hF.comp (measurable_gen i j b r))
    (fun x => (h (gen_degree hij b r x)).1)
  refine ⟨c,hc,?_⟩
  intro x y he ht
  have hv := hL x
  rw [he,ht] at hv
  exact hv.unique (hL y)

theorem Invariant.prepare (h : Invariant F) (hF : Measurable F) (hd : Diffuse F)
    {k : ℕ} (hk : ratio ^ k ≤ 1/256) {ε : ℝ} (he : 0 < ε) (hs : 2*ε ≤ 1/32) :
    ∃ (D : X → X) (U : Set X) (P : Path k → Program), Prepared D U P ∧
      (∀ x, SameDegree (D x) (F x)) ∧ MeasurableSet (safe k U) ∧ fair.real (safe k U)ᶜ ≤ 4*ε := by
  obtain ⟨n,hn,A,ha,ha',hi⟩ := large_tag hF (h.selectors hF) hd he
  let D (x : X) := tag n x (F x)
  have heq (x : X) : SameDegree (D x) (F x) := tag_degree _ _ _
  have hb (s : Path k) (x : X) : Below (D (child k s x)) (D x) :=
    ((heq _).trans ((h (child_degree k s x)).trans (heq x).symm)).1
  obtain ⟨P,U,hu,hu',hv⟩ := child_lookup (measurable_tag n hF) k ha hi hb he ha'
  obtain ⟨hm,hc⟩ := safe_bound hk hu (hu'.trans hs)
  exact ⟨D,U,P,⟨fun x => by simp [D,tag,hn],hv⟩,heq,hm,by linarith⟩

/-- A signal may depend on the input. The comparison need only preserve the
law and make its output computable from the original output. -/
theorem Invariant.recovers (h : Invariant F) (hF : Measurable F) (hd : Diffuse F)
    {g : X → X} {u : X → Stream} (hg : MeasurePreserving g fair fair)
    (hs : ∀ x, Signal x (g x) (u x)) (hb : ∀ x, Below (F (g x)) (F x)) :
    ∀ᵐ x ∂fair, Below (repeatRow (u x)) (F x) := by
  obtain ⟨k,hk⟩ := mixing_length
  let A := {x | ¬ Below (repeatRow (u x)) (F x)}
  suffices fair.real A = 0 from ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp this)
  by_contra hn
  have hp : 0 < fair.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  let ε := min (fair.real A / 16) (1/64)
  obtain ⟨D,U,P,hP,he,hm,hc⟩ := h.prepare hF hd hk
    (show 0 < ε by unfold ε; positivity) (by linarith [show ε ≤ 1/64 from min_le_right _ _])
  have ha : A ⊆ (safe k U)ᶜ ∪ g ⁻¹' (safe k U)ᶜ := by
    intro x hx
    by_contra! hne
    obtain ⟨hx',hg'⟩ : x ∈ safe k U ∧ g x ∈ safe k U := by simpa using hne
    exact hx (hP.recovers (hs x) hx' hg' (he x).1 ((he (g x)).1.trans (hb x)))
  have hh := (measureReal_mono (μ:=fair) ha).trans (measureReal_union_le _ _)
  rw [hg.measureReal_preimage hm.compl.nullMeasurableSet] at hh
  linarith [show ε ≤ fair.real A / 16 from min_le_left _ _]

end TruthMines.Martin
