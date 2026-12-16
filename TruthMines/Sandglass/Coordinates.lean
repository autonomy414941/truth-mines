module

public import TruthMines.Sandglass.Observation

/-!
# Upper and lower entropy bounds by coordinates

For a random subset, the sum of individual entropies is an
upper bound. A lower bound comes from conditioning each bit
on all the others. Both facts follow by revealing one bit at
a time, in any order.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

variable {Ω Γ Δ I A B : Type}

def off (i : I) (s : Finset I) : ℝ := if i ∈ s then 0 else 1

def hit (i : I) (s : Finset I) : ℝ := 1 - off i s

theorem off_nonneg (i : I) (s : Finset I) : 0 ≤ off i s := by unfold off; split <;> norm_num

theorem off_le (i : I) (s : Finset I) : off i s ≤ 1 := by unfold off; split <;> norm_num

theorem hit_nonneg (i : I) (s : Finset I) : 0 ≤ hit i s := sub_nonneg.mpr (off_le ..)

theorem hit_le (i : I) (s : Finset I) : hit i s ≤ 1 := sub_le_self _ (off_nonneg ..)

theorem card_as_sum [Fintype I] (s : Finset I) : (s.card : ℝ) = ∑ i, hit i s := by
  simp [hit,off,sub_ite]

namespace Law

variable [Fintype Ω] (p : Law Ω)

def absent (f : Ω → Finset I) (i : I) := p.mean (fun a ↦ off i (f a))

theorem absent_nonneg (f : Ω → Finset I) (i : I) : 0 ≤ p.absent f i :=
  p.mean_nonneg fun _ ↦ off_nonneg ..

theorem absent_le (f : Ω → Finset I) (i : I) : p.absent f i ≤ 1 :=
  p.mean_le fun _ _ ↦ off_le ..

theorem mean_hit (f : Ω → Finset I) (i : I) :
    p.mean (fun a ↦ hit i (f a)) = 1 - p.absent f i := by
  simp only [hit,sub,const,absent]

theorem info_bool (f : Ω → Bool) : p.info f = binEntropy (p.cell f false) := by
  have he := (p.observe f).total
  simp only [observe,Fintype.sum_bool] at he
  rw [info,← mean_observe p f (fun d ↦ -log (p.cell f d))]
  simp only [mean,observe,Fintype.sum_bool,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  rw [eq_sub_of_add_eq he]
  ring

def bit (f : Ω → Finset I) (i : I) (a : Ω) := decide (i ∈ f a)

theorem info_bit (f : Ω → Finset I) (i : I) :
    p.info (bit f i) = binEntropy (p.absent f i) := by
  rw [info_bool]
  congr 1
  simp [bit,cell,sum_filter,absent,mean,off]

variable [Fintype I]

def proj (f : Ω → Finset I) (s : Finset I) := fun a ↦ f a ∩ s

omit [Fintype I] in
theorem grow (f : Ω → Finset I) (s : Finset I) (i : I) :
    p.info (proj f (insert i s)) = p.info (join (proj f s) (bit f i)) := by
  apply p.info_eq
  intro a b
  simp only [proj,join,bit,Prod.mk.injEq,decide_eq_decide]
  constructor
  · intro h
    have hh (j : I) := Finset.ext_iff.mp h j
    simp only [mem_inter,mem_insert] at hh
    constructor
    · ext j
      simp only [mem_inter]
      specialize hh j
      tauto
    · simpa using hh i
  · rintro ⟨h,he⟩
    ext j
    have hh := Finset.ext_iff.mp h j
    simp only [mem_insert,mem_inter] at hh ⊢
    by_cases hj : j = i
    · subst j
      simp [he]
    · simpa [hj] using hh

omit [Fintype Ω] in
@[simp] theorem proj_univ (f : Ω → Finset I) : proj f univ = f := by
  funext a
  simp [proj]

omit [Fintype I] [Fintype Ω] in
@[simp] theorem proj_empty (f : Ω → Finset I) : proj f ∅ = fun _ ↦ ∅ := by
  funext a
  simp [proj]

omit [Fintype Ω] in
theorem proj_erase (f : Ω → Finset I) (i : I) :
    proj f (univ.erase i) = fun a ↦ (f a).erase i := by
  funext a
  ext j
  simp [proj,and_comm]

theorem info_project (f : Ω → Finset I) (s : Finset I) :
    p.info (proj f s) ≤ ∑ i ∈ s, binEntropy (p.absent f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [p.grow,sum_insert hi,add_comm]
    exact (p.subadd _ _).trans (add_le_add ih (p.info_bit f i).le)

theorem info_le_bits (f : Ω → Finset I) :
    p.info f ≤ ∑ i, binEntropy (p.absent f i) := by
  simpa using p.info_project f univ

theorem project_lower (f : Ω → Finset I) (s : Finset I) :
    (∑ i ∈ s, (p.info f - p.info (fun a ↦ (f a).erase i))) ≤ p.info (proj f s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let g : Ω → Finset I := fun a ↦ (f a).erase i
    let k : Finset I → Finset I := fun t ↦ t ∩ s
    have he : k ∘ g = proj f s := by
      funext a
      ext j
      simp only [Function.comp_apply,k,g,proj,mem_inter,mem_erase]
      by_cases hj : j = i
      · simp [hj,hi]
      · simp [hj]
    have he' : p.info (join g (bit f i)) = p.info f := by
      have hh := p.grow f (univ.erase i) i
      rw [insert_erase (mem_univ i)] at hh
      simpa [proj_erase,g] using hh.symm
    have h := p.marginal_gain g (bit f i) k
    rw [he,he'] at h
    rw [p.grow,sum_insert hi]
    change p.info f - p.info g + _ ≤ _
    exact (add_le_add h ih).trans_eq (sub_add_cancel ..)

theorem lower_bits (f : Ω → Finset I) :
    (∑ i, (p.info f - p.info (fun a ↦ (f a).erase i))) ≤ p.info f := by
  simpa using p.project_lower f univ

end Law

end TruthMines.Sandglass
