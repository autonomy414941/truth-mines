module

public import TruthMines.Martin.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Expansion on the full product probability space -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


theorem trunc_surj (n : ℕ) : Function.Surjective (trunc n) := by
  intro b
  refine ⟨fun i j => if h : j < n then b i ⟨j,h⟩ else 0,?_⟩
  ext i j
  simp [trunc,cut]

theorem cylinder_probability (s : Set (Block n)) :
    fair.real (trunc n ⁻¹' s) = fraction s := by
  let v := amplitude fair (trunc n)
  have he (z : Block n) : v z ^ 2 = v 0 ^ 2 := by
    obtain ⟨x,hx⟩ := trunc_surj n z
    have hh : trunc n ⁻¹' {z} = (fun y : X => y+x) ⁻¹' (trunc n ⁻¹' {0}) := by
      ext y
      simp only [mem_preimage,mem_singleton_iff,show trunc n (y+x) = trunc n y + trunc n x from rfl,hx]
      have hc : z + z = 0 := by ext; simp [CharTwo.add_self_eq_zero]
      exact ⟨fun h => h ▸ hc, fun h => add_right_cancel (h.trans hc.symm)⟩
    simp only [v,amplitude,hh,Measure.real,measure_preimage_add_right]
  have hn : ∑ z, v z ^ 2 = 1 := amp_norm fair (measurable_trunc _)
  simp_rw [he] at hn
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hn
  have hh : fair.real (trunc n ⁻¹' s) = ∑ z ∈ s.toFinset, v z ^ 2 := by
    simpa only [Set.coe_toFinset] using
      (amp_sum (π:=fair) (measurable_trunc n) s.toFinset).symm
  rw [hh]
  simp_rw [he]
  rw [Finset.sum_const,nsmul_eq_mul,fraction,size,eq_div_iff (by positivity)]
  linear_combination (s.toFinset.card : ℝ) * hn

theorem walk_law (k : ℕ) (s : Path k) : MeasurePreserving (walk act k s) fair fair := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih => exact (ih (Fin.tail s)).comp (act_law _)

theorem trunc_walk (n k : ℕ) (s : Path k) (x : X) :
    trunc n (walk act k s x) = walk finiteAct k s (trunc n x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [walk,Function.comp_apply,ih,trunc_act]

variable {I : Type} [Fintype I]

theorem measurable_crowded {f : I → X → X} (hf : ∀ i, Measurable (f i))
    {s : Set X} (hs : MeasurableSet s) : MeasurableSet (crowded f s) := by
  have hm : Measurable fun x => (Finset.univ.filter fun i => f i x ∈ s).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hf i hs) measurable_const measurable_const
  exact measurableSet_le measurable_const (measurable_const.mul hm)

theorem walk_cylinder {k : ℕ} (hk : ratio ^ k ≤ 1/256) {s : Set (Block n)}
    (hs : fraction s ≤ 1/8) :
    fair.real (crowded (walk act k) (trunc n ⁻¹' s)) ≤ fair.real (trunc n ⁻¹' s) / 4 := by
  have he : crowded (walk act k) (trunc n ⁻¹' s) =
      trunc n ⁻¹' crowded (walk finiteAct k) s := by
    ext x
    simp only [crowded,mem_ofPred_eq,mem_preimage,trunc_walk]
  rw [he,cylinder_probability,cylinder_probability]
  exact finite_expansion hk hs

theorem crowded_bound {f : I → X → X} (hf : ∀ i, MeasurePreserving (f i) fair fair)
    {A B E : Set X} (he : ∀ x ∈ E, x ∈ A ↔ x ∈ B) :
    fair.real (crowded f A) ≤ fair.real (crowded f B) + Fintype.card I * fair.real Eᶜ := by
  have hh : crowded f A ⊆ crowded f B ∪ ⋃ i, f i ⁻¹' Eᶜ := by
    intro x hx
    by_cases h : ∀ i, f i x ∈ E
    · left
      unfold crowded at *
      simpa only [mem_ofPred_eq,he _ (h _)] using hx
    · obtain ⟨i,hi⟩ := not_forall.mp h
      exact .inr (mem_iUnion.mpr ⟨i,hi⟩)
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : I, fair.real Eᶜ := Finset.sum_le_sum fun i _ =>
      ENNReal.toReal_mono (measure_ne_top _ _) ((hf i).measure_preimage_le _)
    _ = _ := by simp

theorem walk_expansion {k : ℕ} (hk : ratio ^ k ≤ 1/256)
    {A : Set X} (hm : MeasurableSet A) (ha : fair.real A ≤ 1/16) :
    fair.real (crowded (walk act k) A) ≤ fair.real A / 4 := by
  by_contra! h
  let m := (Fintype.card (Path k) : ℝ)
  let ε := (fair.real (crowded (walk act k) A) - fair.real A/4)/(m+1)
  have hn : 0 < m := by unfold m; positivity
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨n,E,hE,s,hs⟩ := (reads_trunc.approx fair hm
    (lt_min he (by norm_num : (0:ℝ) < 1/16))).exists
  have hx : ∀ x ∈ E, x ∈ A ↔ x ∈ trunc n ⁻¹' s := hs
  have ht := (abs_le.mp (event_diff (μ:=fair) hx)).1
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hE
  have hc : fraction s ≤ 1/8 := by rw [← cylinder_probability]; linarith
  have hu := crowded_bound (walk_law k) hx
  have hg := walk_cylinder hk hc
  have hw := (lt_div_iff₀ (by positivity : 0 < m+1)).mp h₁
  unfold m at hw
  linarith [measureReal_nonneg (μ:=fair) (s:=Eᶜ)]

end TruthMines.Martin
