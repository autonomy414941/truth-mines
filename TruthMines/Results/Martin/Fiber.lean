module

public import TruthMines.Results.Martin.Tag
public import TruthMines.Results.Martin.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A finite distinguishing tag from countable fibers on the free part -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Results.Martin


open scoped ProbabilityTheory

variable {F : X → X}

def cell (n : ℕ) (x : X) := {y | trunc n y = trunc n x}

theorem cell_anti (x : X) : Antitone (fun n => cell n x) :=
  fun _ _ h _ he => reads_trunc.mono h he

theorem cell_ms (n : ℕ) (x : X) : MeasurableSet (cell n x) :=
  measurableSet_eq_fun (measurable_trunc _) measurable_const

theorem cell_limit (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    Tendsto (fun n => μ (cell n x)) atTop (𝓝 (μ {x})) := by
  have he : (⋂ n, cell n x) = {x} := by
    ext y
    exact ⟨fun h => reads_trunc.sep (mem_iInter.mp h),fun h => by
      obtain rfl : y = x := h; exact mem_iInter.mpr fun _ => rfl⟩
  rw [← he]
  exact tendsto_measure_iInter_atTop (fun n => (cell_ms n x).nullMeasurableSet)
    (cell_anti x) ⟨0,measure_ne_top _ _⟩

theorem null_nonatoms (μ : Measure X) {S : Set X} (hs : S.Countable) :
    ∀ᵐ x ∂μ, x ∈ S → 0 < μ {x} := by
  have hh : μ (⋃ x ∈ {x ∈ S | μ {x} = 0}, ({x} : Set X)) = 0 :=
    (measure_biUnion_null_iff (hs.mono (sep_subset S _))).mpr fun _ hx => hx.2
  apply ae_iff.mpr
  refine measure_mono_null ?_ hh
  intro x hx
  have ha : x ∈ S ∧ μ {x} = 0 := by simpa using hx
  exact mem_iUnion₂.mpr ⟨x,ha,rfl⟩

def isolated (K : Kernel X X) (n : ℕ) :=
  {x | K x (cell n x) < K x {x} + K x {x}}

variable {K : Kernel X X} [IsMarkovKernel K]

theorem isolated_ms (n : ℕ) : MeasurableSet (isolated K n) := by
  have h₁ : Measurable (fun x => K x {x}) :=
    Kernel.measurable_kernel_prodMk_left (κ:=K) (t:={p : X × X | p.2 = p.1})
      (measurableSet_eq_fun measurable_snd measurable_fst)
  have h₂ : Measurable (fun x => K x (cell n x)) :=
    Kernel.measurable_kernel_prodMk_left (κ:=K)
      (t:={p : X × X | trunc n p.2 = trunc n p.1})
      (measurableSet_eq_fun ((measurable_trunc n).comp measurable_snd)
        ((measurable_trunc n).comp measurable_fst))
  exact measurableSet_lt h₂ (h₁.add h₁)

omit [IsMarkovKernel K] in
theorem isolated_mono : Monotone (isolated K) :=
  fun _ _ h x hx => lt_of_le_of_lt (measure_mono (cell_anti x h)) hx

omit [IsMarkovKernel K] in
theorem isolated_inj (n : ℕ) (hc : ∀ x y, F x = F y → K x = K y) :
    InjOn (fun x => tag n x (F x)) (isolated K n) := by
  intro x hx y hy he
  have hf : F x = F y := by
    funext r i
    simpa [tag] using congrFun (congrFun he r) (i+n)
  have ht : trunc n x = trunc n y := by
    funext r i
    simpa [tag,trunc,cut] using congrFun (congrFun he r) i.val
  have hu : cell n x = cell n y := by simp [cell,ht]
  change K x (cell n x) < K x {x} + K x {x} at hx
  change K y (cell n y) < K y {y} + K y {y} at hy
  rw [← hc x y hf,← hu] at hy
  by_contra hn
  have hh : K x {x} + K x {y} ≤ K x (cell n x) := by
    rw [← measure_union (disjoint_singleton.mpr hn) (measurableSet_singleton _)]
    exact measure_mono (union_subset (singleton_subset_iff.mpr rfl) (singleton_subset_iff.mpr ht.symm))
  rcases le_total (K x {x}) (K x {y}) with h|h
  · exact hx.not_ge ((add_le_add le_rfl h).trans hh)
  · exact hy.not_ge ((add_le_add h le_rfl).trans hh)


theorem atom_ae (hF : Measurable F) (hc : ∀ y, {x ∈ FreePart | F x = y}.Countable) :
    ∀ᵐ x ∂fair, 0 < (condDistrib id F fair) (F x) {x} := by
  let L := condDistrib id F fair
  let K := L.comap F hF
  have hm : MeasurableSet {x | 0 < K x {x}} :=
    measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left (κ:=K)
      (t:={p : X × X | p.2 = p.1}) (measurableSet_eq_fun measurable_snd measurable_fst))
  let p (z : X × X) := z.2 ∈ FreePart ∧ F z.2 = z.1 → 0 < K z.2 {z.2}
  have hp : MeasurableSet {z | p z} :=
    ((measurable_snd measurable_free).inter (measurableSet_eq_fun
      (hF.comp measurable_snd) measurable_fst)).imp (measurable_snd hm)
  have he : ∀ᵐ z ∂fair.map F ⊗ₘ L, p z := by
    apply (Measure.ae_compProd_iff hp).mpr
    refine Eventually.of_forall fun y => ?_
    filter_upwards [null_nonatoms (L y) (hc y)] with x hx
    intro hh
    change 0 < L (F x) {x}
    rw [show F x = y from hh.2]
    exact hx hh
  unfold L at he
  rw [compProd_map_condDistrib hF.aemeasurable aemeasurable_id] at he
  filter_upwards [ae_free,ae_of_ae_map (hF.prodMk measurable_id).aemeasurable he] with x hx hh
  exact hh ⟨hx,rfl⟩

theorem large_tag (hF : Measurable F) (hc : ∀ y, {x ∈ FreePart | F x = y}.Countable)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Set X, MeasurableSet A ∧ fair.real Aᶜ ≤ ε ∧
      InjOn (fun x => tag n x (F x)) A := by
  let K := (condDistrib id F fair).comap F hF
  have ha : ∀ᵐ x ∂fair, x ∈ ⋃ n, isolated K n := by
    filter_upwards [atom_ae hF hc] with x hx
    have hh : 0 < K x {x} := hx
    exact mem_iUnion.mpr ((cell_limit (K x) x).eventually
      (gt_mem_nhds (ENNReal.lt_add_right (measure_ne_top _ _) hh.ne'))).exists
  have ht := tendsto_measure_iInter_atTop (μ:=fair) (s:=fun n => (isolated K n)ᶜ)
    (fun n => (isolated_ms (K:=K) n).compl.nullMeasurableSet)
    (fun _ _ h => compl_subset_compl.mpr (isolated_mono h)) ⟨0,measure_ne_top _ _⟩
  rw [← compl_iUnion,show fair (⋃ n, isolated K n)ᶜ = 0 from ae_iff.mp ha] at ht
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
  refine ⟨n,hn,isolated K n,isolated_ms _,(ENNReal.toReal_lt_of_lt_ofReal hs).le,
    isolated_inj n ?_⟩
  intro x y heq
  simp [K,Kernel.comap_apply,heq]

end TruthMines.Results.Martin
