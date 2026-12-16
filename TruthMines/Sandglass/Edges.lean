module

public import TruthMines.Sandglass.Coordinates

/-!
# Entropy lower bound from insertion odds

Pair each set missing i with the set obtained by adding i.
When the two masses are p and pz, their contribution to the
entropy of bit i conditioned on all other bits is p φ(z).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

variable {I : Type} [Fintype I]

def phi (z : ℝ) := (1+z) * log (1+z) - z * log z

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
  rw [h,add_comm]
  exact (sum_filter_add_sum_filter_not univ (fun s ↦ i ∈ s) f).symm

private theorem phi_identity {p z : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) :
    p * (-log p - -log (p+p*z)) + p*z * (-log (p*z) - -log (p+p*z)) =
      p * phi z := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he]
  rcases hz.eq_or_lt with he | hz
  · simp [← he]
  rw [show p+p*z=p*(1+z) by ring,log_mul hp.ne' (by positivity),log_mul hp.ne' hz.ne',phi]
  ring

namespace Law

variable (p : Law (Finset I))

private theorem cell_erase {i : I} {s : Finset I} (h : i ∉ s) :
    p.cell (fun t ↦ t.erase i) s = p.w s + p.w (insert i s) := by
  have he : univ.filter (fun t : Finset I ↦ t.erase i = s) = {s,insert i s} := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro ht
      by_cases hi : i ∈ t
      · right
        rw [← ht,insert_erase hi]
      · left
        rwa [erase_eq_of_notMem hi] at ht
    · rintro (rfl|rfl)
      · exact erase_eq_of_notMem h
      · exact erase_insert h
  have hn : s ∉ ({insert i s} : Finset (Finset I)) := by
    simp only [mem_singleton]
    exact fun e ↦ h (e.symm ▸ mem_insert_self i s)
  unfold cell
  refine Eq.trans (b := ∑ t ∈ ({s,insert i s} : Finset (Finset I)), p.w t) ?_ ?_
  · apply sum_congr _ fun _ _ ↦ rfl
    rw [← he]
    ext
    simp
  · rw [sum_insert hn,sum_singleton]

theorem edge {i : I} (z : Finset I → ℝ) (hz : ∀ s, 0 ≤ z s)
    (h : ∀ s : Finset I, i ∉ s → p.w (insert i s) = p.w s * z s) :
    p.entropy - p.info (fun t ↦ t.erase i) = p.mean (fun s ↦ off i s * phi (z s)) := by
  rw [entropy,info,← p.sub,mean,mean,split_sum i,split_sum i (fun s ↦ p.w s * (off i s * phi (z s)))]
  apply sum_congr rfl
  intro s hs
  have hi := (mem_filter.mp hs).2
  simp only [off,hi,mem_insert_self,ite_false,ite_true,zero_mul,mul_zero,one_mul,add_zero,
    erase_eq_of_notMem hi,erase_insert hi,p.cell_erase hi,h s hi]
  exact phi_identity (p.nonneg s) (hz s)

theorem odds_lower (z : I → Finset I → ℝ) (hz : ∀ i s, 0 ≤ z i s)
    (h : ∀ i (s : Finset I), i ∉ s → p.w (insert i s) = p.w s * z i s) :
    (∑ i, p.mean (fun s ↦ off i s * phi (z i s))) ≤ p.entropy := by
  have hh := p.lower_bits id
  rw [p.info_injective id Function.injective_id] at hh
  simpa only [id_eq, p.edge (z _) (hz _) (h _)] using hh

end Law

end TruthMines.Sandglass
