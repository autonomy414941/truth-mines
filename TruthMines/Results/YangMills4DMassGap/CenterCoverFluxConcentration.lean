/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverMultiplicity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Finite flux-concentration consequences of the Stage-2 transfer hypotheses

The all-twist comparison and slab decorrelation inputs are kept separate
from these finite arithmetic consequences. The intermediate rounded
number 0.0435 in the manuscript is replaced by the valid rational
upper bound 0.04353; the claimed 0.383 final lower bound follows.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes)
open scoped BigOperators

/-- A support of flux planes sharing a common axis. -/
def starSupport (s : Finset PlaneAxes) : Prop :=
  ∃ i : Fin 4, ∀ p ∈ s, p.1.1 = i ∨ p.1.2 = i

instance : DecidablePred starSupport := fun s => by unfold starSupport; infer_instance

abbrev StarSupport := {s : Finset PlaneAxes // starSupport s}

/-- Exact enumeration: empty, six singleton, twelve adjacent pairs,
and four full stars. This is a finite kernel-checked enumeration. -/
theorem card_starSupport : Fintype.card StarSupport = 23 := by decide

variable {A : Type*} [AddCommGroup A] [Fintype A]

def starLabel (a : A) (s : StarSupport) : FluxLabel A :=
  fun p => if p ∈ s.1 then a else 0

omit [Fintype A] in
theorem starLabel_injective {a : A} (ha : a ≠ 0) : Function.Injective (starLabel a) := by
  intro s t h
  apply Subtype.ext
  ext p
  have hp := congrFun h p
  by_cases hs : p ∈ s.1 <;> by_cases ht : p ∈ t.1 <;> simp_all [starLabel]

/-- A precise version of the 23-star ratio bound in Theorem 5'.
The weight may be the actual twisted partition. The two transfer
comparison hypotheses must hold for that weight. -/
theorem star_flux_probability_le {a : A} (ha : a ≠ 0) (w : FluxLabel A → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hzero : 0 < w 0)
    (hmax : ∀ ω, w ω ≤ w 0)
    (hstar : ∀ s : StarSupport, (9989/10000:ℝ)*w 0 ≤ w (starLabel a s))
    (ω : FluxLabel A) :
    w ω / (∑ η, w η) ≤ 4353/100000 := by
  classical
  have hsumpos : 0 < ∑ η, w η :=
    hzero.trans_le (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ _))
  have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hstar s)
  rw [Finset.sum_const,Finset.card_univ,card_starSupport,nsmul_eq_mul] at h1
  have h2 : (∑ s : StarSupport, w (starLabel a s)) ≤ ∑ η, w η := by
    rw [← Finset.sum_image (fun _ _ _ _ h => starLabel_injective ha h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun η _ _ => hw η)
  apply (div_le_iff₀ hsumpos).2
  have h3 := h1.trans h2
  nlinarith [hmax ω,mul_nonneg (show 0 ≤ w 0 by linarith) (show 0 ≤ (4353/100000:ℝ)*23*(9989/10000)-1 by norm_num)]

private theorem exp_seed_floor : (6812/10000:ℝ) < Real.exp (-(383/1000:ℝ)) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x:=-(383/1000:ℝ)) (n:=7)
    (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

/-- Conditional monopole-free obstruction, with the geometric sector
concentration input kept explicit. -/
theorem monopole_free_defect_lower {a : A} (ha : a ≠ 0) (w : FluxLabel A → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hzero : 0 < w 0) (hmax : ∀ ω, w ω ≤ w 0)
    (hstar : ∀ s : StarSupport, (9989/10000:ℝ)*w 0 ≤ w (starLabel a s))
    (α : ℝ)
    (hconc : ∃ ω, 3*Real.exp (-α)-2 ≤ w ω / (∑ η, w η)) :
    383/1000 ≤ α := by
  obtain ⟨ω,hω⟩ := hconc
  have h := hω.trans (star_flux_probability_le ha w hw hzero hmax hstar ω)
  have h' : Real.exp (-α) ≤ 6812/10000 := by linarith
  by_contra! hn
  have hex := Real.exp_lt_exp.mpr (show -(383/1000:ℝ) < -α by linarith)
  exact (h'.not_gt (exp_seed_floor.trans hex))

/-- The partition dichotomy implied by the slab decoupling inequality
forces one large flux weight, without any independence assumption. -/
theorem finite_partition_concentration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ)
    {M δ : ℝ} (hδ : 0 ≤ δ) (hM : 3*δ < M)
    (hsum : M ≤ ∑ i, a i)
    (hpart : ∀ s : Finset ι, (∑ i ∈ s, a i) ≤ δ ∨ (∑ i ∈ sᶜ, a i) ≤ δ) :
    ∃ i, M-δ ≤ a i := by
  classical
  have hlarge : ∃ i, δ < a i := by
    by_contra! hb
    have hs' (s : Finset ι) (hs : δ < ∑ i ∈ s, a i) :
        ∃ t ⊆ s, δ < ∑ i ∈ t, a i ∧ (∑ i ∈ t, a i) ≤ 2*δ := by
      induction s using Finset.induction_on with
      | empty => simp at hs; linarith
      | @insert i s hi ih =>
        by_cases h : δ < ∑ j ∈ s, a j
        · obtain ⟨t,ht,h1,h2⟩ := ih h
          exact ⟨t,ht.trans (Finset.subset_insert _ _),h1,h2⟩
        · exact ⟨insert i s,Finset.Subset.rfl,hs,by
            rw [Finset.sum_insert hi]; linarith [hb i]⟩
    obtain ⟨s,_,hs,hs2⟩ := hs' Finset.univ (by linarith)
    have hcomp := (hpart s).resolve_left hs.not_ge
    have he : (∑ i ∈ s, a i) + ∑ i ∈ sᶜ, a i = ∑ i, a i :=
      Finset.sum_add_sum_compl s a
    linarith
  obtain ⟨i,hi⟩ := hlarge
  have hcomp := (hpart {i}).resolve_left (by simpa using hi.not_ge)
  have he : (∑ j ∈ ({i} : Finset ι), a j) + ∑ j ∈ ({i} : Finset ι)ᶜ, a j = ∑ j, a j :=
    Finset.sum_add_sum_compl {i} a
  simp only [Finset.sum_singleton] at he
  exact ⟨i,by linarith⟩

/-- The exact scalar concentration constant 0.9909 in Theorem 5,
conditional on the real physical slab partition dichotomy and bad-slab mass. -/
theorem slab_weight_concentration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ)
    (hsum : (9991/10000:ℝ) ≤ ∑ i, a i)
    (hpart : ∀ s : Finset ι, (∑ i ∈ s, a i) ≤ 82/10000 ∨ (∑ i ∈ sᶜ, a i) ≤ 82/10000) :
    ∃ i, (9909/10000:ℝ) ≤ a i := by
  obtain ⟨i,hi⟩ := finite_partition_concentration a (by norm_num : (0:ℝ) ≤ 82/10000)
    (by norm_num : 3*(82/10000:ℝ) < 9991/10000) hsum hpart
  exact ⟨i,by linarith⟩

end TruthMines.Results.YangMills4DMassGap.CenterCover
