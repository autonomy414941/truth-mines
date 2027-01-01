module

public import TruthMines.Results.VariableTrace.Interpolation

/-!
# Faces of the Boolean cube and single-coordinate resolution
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

variable {I J : Finset ℕ} {T : Finset Bits} {v u : Bits}

def Aligned (I : Finset ℕ) (x y : Bits) := ∀ j ∉ I, digit x j = digit y j

def Varies (I : Finset ℕ) (T : Finset Bits) :=
  ∀ x ∈ T, ∀ y ∈ T, Aligned I x y

open scoped Classical

def face (n : ℕ) (I : Finset ℕ) (r : Bits) :=
  (words 2 n).filter fun x => Aligned I x r

lemma face_varies (n : ℕ) (I : Finset ℕ) (r : Bits) : Varies I (face n I r) := by
  intro x hx y hy i hi
  exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm

lemma digit_cases (x : Bits) (i : ℕ) : digit x i = 0 ∨ digit x i = 1 := by
  unfold digit
  split <;> simp

lemma digit_ext (hl : x.length = y.length) (h : ∀ i, digit x i = digit y i) : x = y := by
  apply List.ext_getElem hl
  intro i hi hj
  have he := h i
  rw [digit,digit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at he
  simp only [Option.some.injEq] at he
  split at he <;> split at he <;> first | omega | norm_num at he

lemma varies_card (ht : T ⊆ words 2 n) (hv : Varies I T) : T.card ≤ 2^I.card := by
  let F : ↥T → (↥I → Bool) := fun x j => decide (x.val[j.val]? = some 1)
  have he : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply digit_ext (((mem_words _ _).mp (ht x.property)).trans
      ((mem_words _ _).mp (ht y.property)).symm)
    intro i
    by_cases hi : i ∈ I
    · have hh := congrFun he ⟨i,hi⟩
      simp only [F,decide_eq_decide] at hh
      simp only [digit,hh]
    exact hv _ x.property _ y.property i hi
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F he

lemma probe_diff (hi : i < n) (hx : x.length = n) (hy : y.length = n)
    (hal : Aligned (insert i I) x y) :
    probe n I x - probe n I y = weight n 0 I i * (digit x i - digit y i) := by
  simp only [probe,reading,hx,hy,← sum_sub_distrib,← mul_sub]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  intro j _ hj
  by_cases h : j ∈ I
  · have hh : weight n 0 I j = 0 := by
      rw [weight,prod_eq_zero h (sub_self _),mul_zero]
    rw [hh,zero_mul]
  rw [hal j (by simp [hj,h]),sub_self,mul_zero]

lemma probe_apart (hi : i < n) (hm : i ∉ I) (hx : x.length = n) (hy : y.length = n)
    (hal : Aligned (insert i I) x y) (hne : digit x i ≠ digit y i) :
    1/(n:ℝ)^(4*I.card) ≤ |probe n I x - probe n I y| := by
  have hd : |digit x i - digit y i| = 1 := by
    rcases digit_cases x i with hh|hh <;> rcases digit_cases y i with ht|ht <;>
      simp [hh,ht] at hne ⊢
  rw [probe_diff hi hx hy hal,abs_mul,hd,mul_one,weight,pow_zero,one_pow,one_mul,
    Finset.abs_prod,pow_mul,← one_pow (M := ℝ) I.card,← div_pow,← prod_const (s := I)]
  exact prod_le_prod₀ (s := I) (f := fun _ => 1/(n:ℝ)^4) (fun _ _ => by positivity) fun j hj =>
    Grid.apart n (fun he => hm (he.symm ▸ hj))

end

end TruthMines.Results.VariableTrace
