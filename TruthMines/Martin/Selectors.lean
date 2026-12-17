module

public import TruthMines.Martin.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A countable selector makes the joining nearly invariant -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Martin

open scoped ProbabilityTheory


variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {F : X → Y}

def label (F : X → Y) (n : ℕ) (x : X) := (F x,trunc n x)

omit [StandardBorelSpace Y] in
theorem measurable_label (hF : Measurable F) (n : ℕ) : Measurable (label F n) :=
  hF.prodMk (measurable_trunc n)

def coupling (hF : Measurable F) (n : ℕ) :=
  joining (resample (measurable_label hF n))

instance (hF : Measurable F) (n : ℕ) : IsProbabilityMeasure (coupling hF n) := by
  unfold coupling joining
  infer_instance

/-- Countable local choices of the new output, given the old one.
No uniform choice of a transformation index is imposed. -/
def Selectors (F : X → Y) :=
  ∀ i j, i ≠ j → ∀ b r, ∃ c : X → ℕ, Measurable c ∧
    ∀ x y, F x = F y → c x = c y → F (gen i j b r x) = F (gen i j b r y)

theorem selectors_of_graph (hF : Measurable F) (g : ℕ → Y → Y) (hg : ∀ l, Measurable (g l))
    (h : ∀ i j, i ≠ j → ∀ b r x, ∃ l, F (gen i j b r x) = g l (F x)) :
    Selectors F := by
  intro i j hij b r
  let c (x : X) := Nat.find (h i j hij b r x)
  have hc : Measurable c := measurable_find _ (fun l =>
    measurableSet_eq_fun (hF.comp (measurable_gen _ _ _ _)) ((hg l).comp hF))
  have hs (x : X) : F (gen i j b r x) = g (c x) (F x) := Nat.find_spec (h i j hij b r x)
  refine ⟨c,hc,?_⟩
  intro x y he ht
  rw [hs x,hs y,ht,he]

omit [MeasurableSpace Y] [StandardBorelSpace Y] in
theorem label_iff {n : ℕ} {i j : Row} (hij : i ≠ j) (b : Bool) (r : Fin 5) {s : Set X}
    (hs : ∀ x ∈ s, ∀ y ∈ s, trunc n x = trunc n y → F x = F y →
      F (gen i j b r x) = F (gen i j b r y)) :
    ∀ x ∈ s ∩ gen i j b r ⁻¹' s, ∀ y ∈ s ∩ gen i j b r ⁻¹' s,
      label F n x = label F n y ↔
      (label F n ∘ gen i j b r) x = (label F n ∘ gen i j b r) y := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  simp only [label,Function.comp_def,Prod.mk.injEq,gen_prefix n hij]
  constructor
  · exact fun ⟨he,ht⟩ => ⟨hs x hx y hy ht he,ht⟩
  · rintro ⟨he,ht⟩
    have hu := hs _ hx' _ hy' ((gen_prefix n hij b r).mpr ht) he
    rw [gen_inv hij b r x,gen_inv hij b r y] at hu
    exact ⟨hu,ht⟩

theorem Selectors.stable_generator (h : Selectors F) (hF : Measurable F)
    {δ : ℝ} (hd : 0 < δ) {i j : Row} (hij : i ≠ j) (b : Bool) (r : Fin 5) :
    ∀ᶠ n in atTop, Close ((coupling hF n).map (both (gen i j b r))) (coupling hF n) δ := by
  obtain ⟨c,hc,hc'⟩ := h i j hij b r
  have hp := gen_law hij b r
  filter_upwards [reads_trunc.lookup fair hc (show 0 < δ/8 by positivity)] with n hn
  obtain ⟨s,hs,he,hc⟩ := hn
  let E := s ∩ gen i j b r ⁻¹' s
  have hm : MeasurableSet E := hs.inter (hp.measurable hs)
  have hE : 4 * fair.real Eᶜ ≤ δ := by
    unfold E
    rw [compl_inter,← preimage_compl]
    apply le_trans (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by norm_num))
    rw [hp.measureReal_preimage hs.compl.nullMeasurableSet]
    linarith
  have ha := resample_along (measurable_label hF n)
  have ha' := ha.transport hp (gen_inv hij b r) (measurable_label hF n)
  have hb := ha.compare ha' hm (label_iff hij b r (fun x hx y hy ht he =>
    hc' x y he (hc x hx y hy ht)))
  rw [transport_law hp (gen_inv hij b r)] at hb
  exact fun A hA => (hb A hA).trans hE

theorem Selectors.stable (h : Selectors F) (hF : Measurable F)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n in atTop, Stable (coupling hF n) δ := by
  unfold Stable
  simp only [eventually_all]
  exact fun _ _ hij b r => h.stable_generator hF hd hij b r

end TruthMines.Martin
