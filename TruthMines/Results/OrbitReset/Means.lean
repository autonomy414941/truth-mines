module

public import TruthMines.Results.OrbitReset.Statement
public import TruthMines.Core.Automata.PermutationWords.Letters
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Positivity

/-!
# Averages on the orbits of points and sets

A coloring records the point orbits of a permutation automaton.
In the orbit of a set, every point of the same color has the
same incidence count. Thus an additive cost averaged over all
positions is the sum of the color means on the initial set.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.OrbitReset

variable {Q α : Type*} {r : ℕ} {P : Automaton Q α} {o : Q → Fin r}

variable [Fintype Q]

lemma backwards {A : Automaton Q α} (ho : Classifies (forward A) o) :
    Classifies (backward A) o := by
  intro x y
  rw [eq_comm,ho]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w.reverse,forward_perm A w ?_⟩
    have hu := undo A w.reverse x
    rw [List.reverse_reverse,forward_eval] at hu
    exact hu.trans hw.symm
  rintro ⟨w,rfl⟩
  exact ⟨w.reverse,by rw [← forward_eval,undo]⟩

def shade (o : Q → Fin r) (i : Fin r) := univ.filter (fun x => o x = i)

def mean (o : Q → Fin r) (f : Q → ℚ) (i : Fin r) :=
  (∑ x ∈ shade o i, f x) / #(shade o i)

lemma mem_shade {i : Fin r} {x : Q} : x ∈ shade o i ↔ o x = i := by simp [shade]

lemma mean_nonneg {f : Q → ℚ} (hf : ∀ x, 0 ≤ f x) (o : Q → Fin r) (i : Fin r) :
    0 ≤ mean o f i := div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

lemma mean_pos {f : Q → ℚ} (hf : ∀ x, 0 ≤ f x) {x : Q} (hx : 0 < f x) (o : Q → Fin r) :
    0 < mean o f (o x) := by
  have he : x ∈ shade o (o x) := mem_shade.mpr rfl
  exact div_pos (hx.trans_le (single_le_sum (f := f) (fun y _ => hf y) he))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨x,he⟩))

variable [DecidableEq Q]

private lemma incidence_eq (G : Permutes P) (ho : Classifies P o) (I : Finset Q)
    {x y : Q} (h : o x = o y) :
    #((orbit P I).filter fun V => x ∈ V) = #((orbit P I).filter fun V => y ∈ V) := by
  obtain ⟨w,hw⟩ := (ho x y).mp h
  have he := G.sum I w (fun V => if y ∈ V then (1:ℕ) else 0)
  have hm (V : Finset Q) : y ∈ P.image V w ↔ x ∈ V := by
    rw [← hw]
    constructor
    · intro hv
      obtain ⟨z,hz,hz'⟩ := P.mem_image.mp hv
      exact (show z = x from G w hz') ▸ hz
    exact fun hx => P.mem_image.mpr ⟨x,hx,rfl⟩
  simpa only [hm,← card_filter] using he

private lemma center (G : Permutes P) (ho : Classifies P o) (I : Finset Q) (f : Q → ℚ) :
    ∑ V ∈ orbit P I, ∑ x ∈ V, (f x - mean o f (o x)) = 0 := by
  let c := fun x => #((orbit P I).filter fun V => x ∈ V)
  have he (V : Finset Q) : (∑ x ∈ V, (f x - mean o f (o x))) =
      ∑ x, if x ∈ V then (f x - mean o f (o x)) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [sum_comm,← sum_fiberwise univ o]
  apply sum_eq_zero
  intro i _
  change (∑ x ∈ shade o i, ∑ V ∈ orbit P I, if x ∈ V then f x - mean o f (o x) else 0) = 0
  by_cases hn : (shade o i).Nonempty
  · obtain ⟨y,hy⟩ := hn
    have h (x) (hx : x ∈ shade o i) :
        (∑ V ∈ orbit P I, if x ∈ V then f x - mean o f (o x) else 0) =
          (c y:ℚ)*(f x - mean o f i) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,incidence_eq G ho I
        ((mem_shade.mp hx).trans (mem_shade.mp hy).symm),mem_shade.mp hx]
    have hn' : (#(shade o i):ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hy⟩)).ne'
    rw [sum_congr rfl h,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mean,
      mul_div_cancel₀ _ hn',sub_self,mul_zero]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]

theorem orbit_sum (G : Permutes P) (ho : Classifies P o) (I : Finset Q) (f : Q → ℚ) :
    ∑ V ∈ orbit P I, ∑ x ∈ V, f x = #(orbit P I) * ∑ x ∈ I, mean o f (o x) := by
  have he (V) (hv : V ∈ orbit P I) :
      ∑ x ∈ V, mean o f (o x) = ∑ x ∈ I, mean o f (o x) := by
    obtain ⟨w,rfl⟩ := mem_orbit.mp hv
    rw [Automaton.image,sum_image (G w).injOn]
    exact sum_congr rfl (fun x _ => congrArg (mean o f) ((ho _ _).mpr ⟨w,rfl⟩).symm)
  have h := center G ho I f
  simp only [sum_sub_distrib,sub_eq_zero] at h
  rw [h,sum_congr rfl he,sum_const,nsmul_eq_mul]

end TruthMines.Results.OrbitReset
