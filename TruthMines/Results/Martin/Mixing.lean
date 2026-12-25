module

public import TruthMines.Results.Martin.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Expansion on the full product probability space -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin

variable {Ω : Type} {I : Type} [Fintype I]
def crowded (f : I → Ω → Ω) (s : Set Ω) : Set Ω :=
  {x | Fintype.card I ≤ 4 * (Finset.univ.filter fun i => f i x ∈ s).card}

theorem crowded_mono (f : I → Ω → Ω) {s t : Set Ω} (h : s ⊆ t) :
    crowded f s ⊆ crowded f t := by
  intro x hx
  exact le_trans hx (Nat.mul_le_mul_left _ (Finset.card_le_card
    (Finset.monotone_filter_right _ fun _ _ he => h he)))

theorem measurable_crowded {f : I → X → X} (hf : ∀ i, Measurable (f i))
    {s : Set X} (hs : MeasurableSet s) : MeasurableSet (crowded f s) := by
  have hm : Measurable fun x => (Finset.univ.filter fun i => f i x ∈ s).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hf i hs) measurable_const measurable_const
  exact measurableSet_le measurable_const (measurable_const.mul hm)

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



variable {k n : ℕ}

theorem cylinder_bound (hk : k = 4096) (s : Set (Block n))
    (ha : fair.real (trunc n ⁻¹' s) ≤ 1/8) :
    fair.real (crowded (child k) (trunc n ⁻¹' s)) ≤ fair.real (trunc n ⁻¹' s)/4 := by
  let A := trunc n ⁻¹' s
  let B := crowded (child k) A
  have hm : MeasurableSet A := measurable_trunc _ (Set.to_countable _).measurableSet
  have hb : MeasurableSet B := measurable_crowded (fun i => (child_law _ i).measurable) hm
  obtain ⟨D,a,h₀,he⟩ := cylinder_poly s
  have hpoly : poly D a = A.indicator (fun _ => 1) := by
    funext x
    rw [he]
    simp [A,indicator]
  have h₁ : ∑ d ∈ D, a d ^ 2 = fair.real A := by
    rw [← poly_norm,hpoly]
    have hh (x : X) : A.indicator (fun _ => (1:ℝ)) x ^ 2 =
        A.indicator (fun _ => (1:ℝ)) x := by by_cases h : x ∈ A <;> simp [h]
    simp_rw [hh]
    simpa using integral_indicator_const (μ:=fair) (1:ℝ) hm
  have h₂ : a ∅ = fair.real A := by
    have hh := poly_pair univ D a
    rw [Measure.restrict_univ,hpoly,integral_indicator_const _ hm] at hh
    have hc (d : Freq) : coeff univ d = if d = ∅ then 1 else 0 := by
      simpa [coeff,show chi ∅ = fun _ => 1 by ext; simp [chi]] using orthogonal d ∅
    simp [hc,mul_ite,h₀] at hh
    exact hh.symm
  let E := D.erase ∅
  have h₃ : ∑ d ∈ E, a d ^ 2 ≤ fair.real A := by
    rw [← h₁]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hc := correlation hk E (fun d hd => Finset.nonempty_iff_ne_empty.mpr
    (Finset.mem_erase.mp hd).1) a hb
  let P (i : Path k) (x : X) := poly D a (child k i x)
  have hp (i : Path k) : Continuous (P i) :=
    (poly_cont _ _).comp (continuous_pi fun r => continuous_pi fun j =>
      (continuous_apply (left (letter i) j)).comp (continuous_apply r))
  have hcard : (Fintype.card (Path k) : ℝ) = 4096 := by simp [Path,hk]
  have hl (x : X) (hx : x ∈ B) : (1024:ℝ) ≤ ∑ i, P i x := by
    have ht : (Fintype.card (Path k) : ℝ) ≤
        4 * (Finset.univ.filter fun i => child k i x ∈ A).card := by
      exact_mod_cast (show Fintype.card (Path k) ≤ 4 *
        (Finset.univ.filter fun i => child k i x ∈ A).card from hx)
    have hh : ∑ i, P i x = ((Finset.univ.filter fun i => child k i x ∈ A).card : ℝ) := by
      simp [P,hpoly,indicator]
    rw [hh]
    linarith
  have hi (i : Path k) : (∫ x in B, P i x ∂fair) =
      fair.real A * fair.real B + ∑ d ∈ E, a d * coeff B (push i d) := by
    have hh (x : X) : P i x = ∑ d ∈ D, a d * chi (push i d) x := by simp [P,poly,chi_push]
    simp_rw [hh]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      rw [← Finset.add_sum_erase _ _ h₀,h₂]
      have hchi : chi (push i ∅) = fun _ => 1 := by ext; simp [push,chi]
      rw [hchi,setIntegral_const,smul_eq_mul,mul_one]
      rfl
    · exact fun d _ => cint (continuous_const.mul (chi_cont _))
  have hu := setIntegral_mono_on (μ:=fair) (integrable_const (1024:ℝ)).integrableOn
    (cint (continuous_finsetSum Finset.univ (fun i _ => hp i))) hb hl
  rw [setIntegral_const,smul_eq_mul,integral_finsetSum _ (fun i _ => cint (hp i))] at hu
  simp_rw [hi] at hu
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hu
  change fair.real B ≤ fair.real A/4
  change fair.real A ≤ 1/8 at ha
  have hn : 0 ≤ fair.real B := measureReal_nonneg
  linarith [mul_le_mul_of_nonneg_right ha hn]

theorem child_expansion (hk : k = 4096)
    {A : Set X} (hm : MeasurableSet A) (ha : fair.real A ≤ 1/16) :
    fair.real (crowded (child k) A) ≤ fair.real A / 4 := by
  by_contra! h
  let m := (Fintype.card (Path k) : ℝ)
  let ε := (fair.real (crowded (child k) A) - fair.real A/4)/(m+1)
  have hn : 0 ≤ m := Nat.cast_nonneg _
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨n,E,hE,s,hs⟩ := (reads_trunc.approx fair hm
    (lt_min he (by norm_num : (0:ℝ) < 1/16))).exists
  have hx : ∀ x ∈ E, x ∈ A ↔ x ∈ trunc n ⁻¹' s := hs
  have ht := (abs_le.mp (event_diff (μ:=fair) hx)).1
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hE
  have hc : fair.real (trunc n ⁻¹' s) ≤ 1/8 := by linarith
  have hu := crowded_bound (child_law k) hx
  have hg := cylinder_bound hk s hc
  have hw := (lt_div_iff₀ (by positivity : 0 < m+1)).mp h₁
  unfold m at hw
  linarith [measureReal_nonneg (μ:=fair) (s:=Eᶜ)]

end TruthMines.Results.Martin
