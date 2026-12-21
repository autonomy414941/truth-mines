module

public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Coordinate entropy bounds for random finite subsets and insertion odds

For a random subset `f : Ω → Finset I` under a finite probability law `p : Law Ω`:
- `Law.info_project` and `Law.info_le_bits` bound `H(f ∩ s)` and `H(f)` from above by the sum of
  coordinate binary entropies `∑ i, binEntropy (p.absent f i)`.
- `Law.project_lower` and `Law.lower_bits` bound `H(f ∩ s)` and `H(f)` from below by the sum of
  single-coordinate conditional entropies `H(f) - H(f.erase i)`.
- `phi z = (1 + z) log (1 + z) - z log z` is the single-coordinate conditional entropy contribution
  at insertion odds `z`, concave on `[0, ∞)` (`phi_mix`) via its perspective representation
  `(1 + z) h(z / (1 + z))`, yielding `Law.edge` and `Law.odds_lower` on `Law (Finset I)`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory

open Finset Real
open scoped Classical

variable {Ω I : Type}

def off (i : I) (s : Finset I) : ℝ := if i ∈ s then 0 else 1

def hit (i : I) (s : Finset I) : ℝ := 1 - off i s

theorem off_nonneg (i : I) (s : Finset I) : 0 ≤ off i s := by unfold off; split <;> norm_num

theorem off_le (i : I) (s : Finset I) : off i s ≤ 1 := by unfold off; split <;> norm_num

theorem hit_nonneg (i : I) (s : Finset I) : 0 ≤ hit i s := sub_nonneg.mpr (off_le ..)

theorem hit_le (i : I) (s : Finset I) : hit i s ≤ 1 := sub_le_self _ (off_nonneg ..)

theorem card_as_sum [Fintype I] (s : Finset I) : (s.card : ℝ) = ∑ i, hit i s := by
  simp [hit, off, sub_ite]

namespace Law

variable [Fintype Ω] (p : Law Ω)

def absent (f : Ω → Finset I) (i : I) : ℝ := p.mean (fun a ↦ off i (f a))

theorem absent_nonneg (f : Ω → Finset I) (i : I) : 0 ≤ p.absent f i :=
  p.mean_nonneg fun _ ↦ off_nonneg ..

theorem absent_le (f : Ω → Finset I) (i : I) : p.absent f i ≤ 1 :=
  p.mean_le fun _ _ ↦ off_le ..

theorem mean_hit (f : Ω → Finset I) (i : I) :
    p.mean (fun a ↦ hit i (f a)) = 1 - p.absent f i := by
  simp only [hit, sub, const, absent]

theorem info_bool (f : Ω → Bool) : p.info f = binEntropy (p.cell f false) := by
  have he := (p.observe f).total
  simp only [observe, Fintype.sum_bool] at he
  rw [info, ← mean_observe p f (fun d ↦ -log (p.cell f d))]
  simp only [mean, observe, Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_def]
  rw [eq_sub_of_add_eq he]
  ring

def bit (f : Ω → Finset I) (i : I) (a : Ω) : Bool := decide (i ∈ f a)

theorem info_bit (f : Ω → Finset I) (i : I) :
    p.info (bit f i) = binEntropy (p.absent f i) := by
  rw [info_bool]
  congr 1
  simp [bit, cell, sum_filter, absent, mean, off]

variable [Fintype I]

def proj (f : Ω → Finset I) (s : Finset I) : Ω → Finset I := fun a ↦ f a ∩ s

omit [Fintype I] in
theorem grow (f : Ω → Finset I) (s : Finset I) (i : I) :
    p.info (proj f (insert i s)) = p.info (join (proj f s) (bit f i)) := by
  apply p.info_eq
  intro a b
  simp only [proj, join, bit, Prod.mk.injEq, decide_eq_decide]
  constructor
  · intro h
    have hh (j : I) := Finset.ext_iff.mp h j
    simp only [mem_inter, mem_insert] at hh
    constructor
    · ext j
      simp only [mem_inter]
      specialize hh j
      tauto
    · simpa using hh i
  · rintro ⟨h, he⟩
    ext j
    have hh := Finset.ext_iff.mp h j
    simp only [mem_insert, mem_inter] at hh ⊢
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
  simp [proj, and_comm]

theorem info_project (f : Ω → Finset I) (s : Finset I) :
    p.info (proj f s) ≤ ∑ i ∈ s, binEntropy (p.absent f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [p.grow, sum_insert hi, add_comm]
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
      simp only [Function.comp_apply, k, g, proj, mem_inter, mem_erase]
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj]
    have he' : p.info (join g (bit f i)) = p.info f := by
      have hh := p.grow f (univ.erase i) i
      rw [insert_erase (mem_univ i)] at hh
      simpa [proj_erase, g] using hh.symm
    have h := p.marginal_gain g (bit f i) k
    rw [he, he'] at h
    rw [p.grow, sum_insert hi]
    change p.info f - p.info g + _ ≤ _
    exact (add_le_add h ih).trans_eq (sub_add_cancel ..)

theorem lower_bits (f : Ω → Finset I) :
    (∑ i, (p.info f - p.info (fun a ↦ (f a).erase i))) ≤ p.info f := by
  simpa using p.project_lower f univ

end Law

section InsertionOdds

variable [Fintype I]

/-- Single-coordinate conditional entropy potential `(1 + z) log (1 + z) - z log z` at insertion
odds `z ≥ 0`. -/
def phi (z : ℝ) : ℝ := (1 + z) * log (1 + z) - z * log z

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem split_sum (i : I) (f : Finset I → ℝ) :
    (∑ s, f s) = ∑ s : Finset I with i ∉ s, (f s + f (insert i s)) := by
  rw [sum_add_distrib]
  have h : (∑ s : Finset I with i ∉ s, f (insert i s)) = ∑ s : Finset I with i ∈ s, f s := by
    refine sum_bij' (fun s _ ↦ insert i s) (fun s _ ↦ s.erase i)
      (by simp) (by simp) ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs
      exact erase_insert (mem_filter.mp hs).2
    · intro s hs
      exact insert_erase (mem_filter.mp hs).2
  rw [h, add_comm]
  exact (sum_filter_add_sum_filter_not univ (fun s ↦ i ∈ s) f).symm

private theorem phi_identity {p z : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) :
    p * (-log p - -log (p + p * z)) + p * z * (-log (p * z) - -log (p + p * z)) =
      p * phi z := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he]
  rcases hz.eq_or_lt with he | hz
  · simp [← he]
  rw [show p + p * z = p * (1 + z) by ring, log_mul hp.ne' (by positivity), log_mul hp.ne' hz.ne',
    phi]
  ring

private theorem phi_eq_perspective {x : ℝ} (hx : 0 ≤ x) :
    phi x = (1 + x) * binEntropy (x / (1 + x)) := by
  rcases hx.eq_or_lt with he | hx
  · simp [← he]
  have h : 0 < 1 + x := by positivity
  simp only [phi, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  rw [show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring,
    log_div hx.ne' h.ne', log_div one_ne_zero h.ne', log_one]
  field_simp
  ring

/-- Concavity of `phi` on `[0, ∞)` via the perspective of `Real.binEntropy`. -/
theorem phi_mix {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * phi x + t * phi y ≤ phi (s * x + t * y) := by
  have hp : 0 < 1 + (s * x + t * y) := by positivity
  have hm {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  let u := s * (1 + x) / (1 + (s * x + t * y))
  let v := t * (1 + y) / (1 + (s * x + t * y))
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have huv : u + v = 1 := by unfold u v; field_simp; linarith
  have he : u * (x / (1 + x)) + v * (y / (1 + y)) = (s * x + t * y) / (1 + (s * x + t * y)) := by
    unfold u v
    field_simp
  have hh := strictConcave_binEntropy.concaveOn.2 (hm hx) (hm hy) hu hv huv
  simp only [smul_eq_mul, he] at hh
  rw [phi_eq_perspective hx, phi_eq_perspective hy,
    phi_eq_perspective (by positivity : 0 ≤ s * x + t * y)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hp.le)
  unfold u v
  field_simp
  exact le_of_eq (by ring)

end InsertionOdds

namespace Law

variable [Fintype I] (p : Law (Finset I))

private theorem cell_erase {i : I} {s : Finset I} (h : i ∉ s) :
    p.cell (fun t ↦ t.erase i) s = p.w s + p.w (insert i s) := by
  have he : univ.filter (fun t : Finset I ↦ t.erase i = s) = {s, insert i s} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro ht
      by_cases hi : i ∈ t
      · right
        rw [← ht, insert_erase hi]
      · left
        rwa [erase_eq_of_notMem hi] at ht
    · rintro (rfl | rfl)
      · exact erase_eq_of_notMem h
      · exact erase_insert h
  have hn : s ∉ ({insert i s} : Finset (Finset I)) := by
    simp only [mem_singleton]
    exact fun e ↦ h (e.symm ▸ mem_insert_self i s)
  unfold cell
  refine Eq.trans (b := ∑ t ∈ ({s, insert i s} : Finset (Finset I)), p.w t) ?_ ?_
  · apply sum_congr _ fun _ _ ↦ rfl
    rw [← he]
    ext
    simp
  · rw [sum_insert hn, sum_singleton]

theorem edge {i : I} (z : Finset I → ℝ) (hz : ∀ s, 0 ≤ z s)
    (h : ∀ s : Finset I, i ∉ s → p.w (insert i s) = p.w s * z s) :
    p.entropy - p.info (fun t ↦ t.erase i) = p.mean (fun s ↦ off i s * phi (z s)) := by
  rw [entropy, info, ← p.sub, mean, mean, split_sum i,
    split_sum i (fun s ↦ p.w s * (off i s * phi (z s)))]
  apply sum_congr rfl
  intro s hs
  have hi := (mem_filter.mp hs).2
  simp only [off, hi, mem_insert_self, ite_false, ite_true, zero_mul, mul_zero, one_mul, add_zero,
    erase_eq_of_notMem hi, erase_insert hi, p.cell_erase hi, h s hi]
  exact phi_identity (p.nonneg s) (hz s)

theorem odds_lower (z : I → Finset I → ℝ) (hz : ∀ i s, 0 ≤ z i s)
    (h : ∀ i (s : Finset I), i ∉ s → p.w (insert i s) = p.w s * z i s) :
    (∑ i, p.mean (fun s ↦ off i s * phi (z i s))) ≤ p.entropy := by
  have hh := p.lower_bits id
  rw [p.info_injective id Function.injective_id] at hh
  simpa only [id_eq, p.edge (z _) (hz _) (h _)] using hh

end Law

end TruthMines.Core.InformationTheory
