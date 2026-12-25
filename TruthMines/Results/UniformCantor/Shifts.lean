module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith

/-!
# A bounded set of shifts with small expansion
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

/-- All sums of elements of A with coefficients in [0,m). -/
private def box (A : Finset ℕ) (m : ℕ) :=
  univ.image (fun x : A → Fin m => ∑ i : A, (x i).val * i.val)

private theorem box_size (A : Finset ℕ) (m : ℕ) : #(box A m) ≤ m ^ #A := by
  apply card_image_le.trans
  simp

private theorem box_pos (A : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) : (box A m).Nonempty :=
  ⟨_,mem_image.mpr ⟨fun _ => ⟨0,hm⟩,mem_univ _,rfl⟩⟩

private theorem next_box {A : Finset ℕ} {m s a : ℕ} (hs : s ∈ box A m) (ha : a ∈ A) :
    s+a ∈ box A (m+1) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  let j : A := ⟨a,ha⟩
  let y (i : A) := if i = j then (x i).succ else (x i).castSucc
  refine mem_image.mpr ⟨y,mem_univ _,?_⟩
  have he (i : A) : (y i).val * i.val =
      (x i).val * i.val + if i = j then i.val else 0 := by
    by_cases h : i = j <;> simp [y,h,add_mul]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rfl

private theorem eventual (c : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ)^c < (3/2:ℝ)^(n-1) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt c
    (by norm_num : (1:ℝ) < 3/2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨n,h₁,h₂⟩ := (h.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n,h₂,?_⟩
  have he := (div_lt_iff₀ (by positivity : 0 < (3/2:ℝ)^n)).mp h₁
  rw [show (3/2:ℝ)^n = (3/2:ℝ)^(n-1) * (3/2) by
    rw [← pow_succ,Nat.sub_add_cancel h₂]] at he
  linarith only [he,show (0:ℝ) < (3/2:ℝ)^(n-1) by positivity]

theorem shifts (c : ℕ) : ∃ K : ℕ, ∀ A : Finset ℕ, #A ≤ c →
    ∃ S T : Finset ℕ, S.Nonempty ∧ #S ≤ K ∧ 2 * #T ≤ 3 * #S ∧
      ∀ s ∈ S, ∀ a ∈ A, s+a ∈ T := by
  obtain ⟨n,hn,hs⟩ := eventual c
  refine ⟨n^c,?_⟩
  intro A hA
  have le (m : ℕ) (hm : m ≤ n) : #(box A m) ≤ n^c :=
    (box_size A m).trans ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right hn hA))
  by_contra! h
  have hg (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ n) : 3 * #(box A m) < 2 * #(box A (m+1)) := by
    by_contra! bad
    obtain ⟨s,h₁,a,h₂,h₃⟩ := h (box A m) (box A (m+1)) (box_pos A hm) (le m hm') bad
    exact h₃ (next_box h₁ h₂)
  have lower (m : ℕ) (hm : m+1 ≤ n) : (3/2:ℝ)^m ≤ #(box A (m+1)) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact_mod_cast card_pos.mpr (box_pos A le_rfl)
    | succ m ih =>
      have hx : 3 * (#(box A (m+1)):ℝ) < 2 * (#(box A (m+1+1)):ℝ) := by
        exact_mod_cast hg (m+1) (by omega) (by omega)
      rw [pow_succ]
      linarith [ih (by omega)]
  apply hs.not_ge
  refine (lower (n-1) (by omega)).trans ?_
  exact_mod_cast le (n-1+1) (by omega)

end TruthMines.Results.UniformCantor
