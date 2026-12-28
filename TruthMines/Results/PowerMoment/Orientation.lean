module

public import TruthMines.Results.PowerMoment.Factors

/-! # The three orientations of a short relation -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

abbrev Perm := Equiv.Perm J

variable {B U k : ℕ} {x : Triple} {v : Dirs}

lemma orient (h : Relation k x v) (hx : Box B x) :
    ∃ e : Perm, Curve (k - 1) (v (e 0)).natAbs (v (e 1)).natAbs (v (e 2)).natAbs (x ∘ e) := by
  let a (i) := v i * (x i:ℤ)^(k - 1)
  have hn (i) : a i ≠ 0 := mul_ne_zero (h.1 i)
    (pow_ne_zero _ (by exact_mod_cast (hx i).1.ne'))
  have hh : a 0 + a 1 + a 2 = 0 := by
    simpa only [Fin.sum_univ_three] using h.2
  have hu : ∃ e : Perm, |a (e 0)| + |a (e 1)| = |a (e 2)| := by
    rcases lt_or_gt_of_ne (hn 0) with u|u <;>
      rcases lt_or_gt_of_ne (hn 1) with w|w <;>
      rcases lt_or_gt_of_ne (hn 2) with t|t
    · linarith
    · exact ⟨Equiv.refl _,by simp only [Equiv.refl_apply]; rw [abs_of_neg u,abs_of_neg w,abs_of_pos t]; linarith⟩
    · exact ⟨Equiv.swap 1 2,by change |a 0|+|a 2|=|a 1|; rw [abs_of_neg u,abs_of_pos w,abs_of_neg t]; linarith⟩
    · exact ⟨Equiv.swap 0 2,by change |a 2|+|a 1|=|a 0|; rw [abs_of_neg u,abs_of_pos w,abs_of_pos t]; linarith⟩
    · exact ⟨Equiv.swap 0 2,by change |a 2|+|a 1|=|a 0|; rw [abs_of_pos u,abs_of_neg w,abs_of_neg t]; linarith⟩
    · exact ⟨Equiv.swap 1 2,by change |a 0|+|a 2|=|a 1|; rw [abs_of_pos u,abs_of_neg w,abs_of_pos t]; linarith⟩
    · exact ⟨Equiv.refl _,by simp only [Equiv.refl_apply]; rw [abs_of_pos u,abs_of_pos w,abs_of_neg t]; linarith⟩
    · linarith
  obtain ⟨e,he⟩ := hu
  refine ⟨e,?_⟩
  have hc (i) : |a i| = (((v i).natAbs * x i ^(k - 1) : ℕ):ℤ) := by
    simp [a,abs_mul,abs_pow]
  simp only [hc,← Nat.cast_add] at he
  exact Int.ofNat_inj.mp he

lemma short_witness (hx : Box B x) (h : ¬ Long k U x) :
    ∃ e : Perm, ∃ w ∈ forms U, Curve (k - 1) w.1 w.2.1 w.2.2 (x ∘ e) := by
  unfold Long at h
  push Not at h
  obtain ⟨v,hv,hl⟩ := h
  obtain ⟨e,he⟩ := orient hv hx
  have hg (i) : 1 ≤ (v i).natAbs ∧ (v i).natAbs ≤ U :=
    ⟨Int.natAbs_pos.mpr (hv.1 i),(hl i).le⟩
  exact ⟨e,((v (e 0)).natAbs,(v (e 1)).natAbs,(v (e 2)).natAbs),
    mem_forms.mpr ⟨hg _,hg _,hg _⟩,he⟩

end PowerMoment
