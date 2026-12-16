module

public import TruthMines.PopulationTrace.Surplus
public import TruthMines.PopulationTrace.Witness

/-!
# One-sided stability from a table of joint trace statistics
-/

@[expose] public section

namespace TruthMines.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

variable {P Q : Population n}

lemma stability (h : Plan p n R M S) (hp : Sparse P l) (hl : l+l ≤ M) (hE : 0 ≤ E)
    (hd : ∀ q ∈ queries n (R*M), |(channel p Q).E (feature q) - (channel p P).E (feature q)| ≤ E) :
    tv P Q ≤ ((queries n (R*M)).card+1:ℝ) * ((n+1:ℝ)*(exp (7*expense M S)*E)) := by
  obtain ⟨T,w,ht,hc,hw,hm,he⟩ := reduce_surplus p P Q (R*M)
  have ht' := ht.trans (surplus_subset Q P)
  have hu := surplus_card hp Q
  have hh (x : Bits) (hx : x ∈ T) : w x ≤ (n+1:ℝ)*(exp (7*expense M S)*E) := by
    have hn : x ∉ surplus P Q := fun hy =>
      (mem_filter.mp (ht hx)).2.not_gt (mem_filter.mp hy).2
    obtain ⟨g,hg,hz,hg',hgx⟩ := witness h (surplus_subset P Q) (by omega) (ht' hx) hn
    have hs := transfer (w := w) (v := diff P Q) h ht' (surplus_subset P Q) hE
      (fun q hq => by rw [he q hq]; exact hd q hq) hg
    rw [sum_eq_zero (s := surplus P Q) (fun y hy => by rw [hz y hy,mul_zero]),sub_zero] at hs
    have hsum : w x * g x ≤ ∑ y ∈ T, w y * g y :=
      single_le_sum (f := fun y => w y * g y) (fun y hy => mul_nonneg (hw y hy) (hg' y)) hx
    have hbound := ((mul_le_mul_of_nonneg_left hgx (hw x hx)).trans hsum).trans
      ((le_abs_self _).trans hs)
    apply le_of_mul_le_mul_right _ (exp_pos (-(6*expense M S)))
    refine hbound.trans_eq ?_
    rw [show 7*expense M S = expense M S + 6*expense M S by ring,exp_add,exp_neg]
    field_simp
  rw [← hm]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

abbrev Table (n k : ℕ) := ↥(queries n k) → ℝ

/-- Fitting is a system of linear inequalities over the entire simplex. -/
def Fits (p : Parameter) (P : Population n) (k : ℕ) (δ : ℝ) (A : Table n k) :=
  ∀ q, |A q - (channel p P).E (feature q.val)| ≤ δ

lemma fits_close {A : Table n (R*M)} (h : Plan p n R M S) (hp : Sparse P l) (hl : l+l ≤ M)
    (hδ : 0 ≤ δ) (hf : Fits p P (R*M) δ A) (hg : Fits p Q (R*M) δ A) :
    tv P Q ≤ ((queries n (R*M)).card+1:ℝ) * ((n+1:ℝ)*(exp (7*expense M S)*(2*δ))) := by
  refine stability h hp hl (by positivity) fun q hq => ?_
  have hh := abs_le.mp (hf ⟨q,hq⟩)
  have he := abs_le.mp (hg ⟨q,hq⟩)
  dsimp only at hh he
  exact abs_le.mpr (by constructor <;> linarith [hh.1,hh.2,he.1,he.2])

end

end TruthMines.PopulationTrace
