module

public import TruthMines.StrictStability.TwoByTwo
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
Strict stability under arbitrary switching in the maximum entry norm.
This norm and the induced row-sum norm differ by at most the dimension.
We give both the uniform convergence and exponential formulations.
-/

@[expose] public noncomputable section

namespace TruthMines.StrictStability

open Filter Topology Matrix

variable {S U : Type} [Fintype U] [DecidableEq U]

/-- Every length, every switching sequence, and every entry share the
same exponential estimate. The empty product is the identity. -/
def StrictlyStable (A : S → Matrix U U ℚ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (w : List S) (i j : U),
    |(wordProd A w i j:ℝ)| ≤ C * ρ^w.length

def Decays (A : S → Matrix U U ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (w : List S), N ≤ w.length → ∀ i j,
    |(wordProd A w i j:ℝ)| < ε

theorem StrictlyStable.decays {A : S → Matrix U U ℚ} (h : StrictlyStable A) : Decays A := by
  obtain ⟨C,ρ,_,hp,hr,he⟩ := h
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨N,fun w hw i j => (he w i j).trans_lt (hN _ hw)⟩

private theorem finite_margin [Finite S] (A : S → Matrix U U ℚ) (n : ℕ)
    (ρ : ℝ) (hp : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ (w : List S), w.length ≤ n → ∀ i j,
      |(wordProd A w i j:ℝ)| ≤ C * ρ^w.length := by
  let f := fun t : List S × U × U => |(wordProd A t.1 t.2.1 t.2.2:ℝ)| / ρ^t.1.length
  have h := (List.finite_length_le S n).prod (Set.finite_univ (α := U × U))
  obtain ⟨B,hB⟩ := (h.image f).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun w hw i j => ?_⟩
  apply (div_le_iff₀ (pow_pos hp _)).mp
  exact le_trans (hB ⟨(w,i,j),⟨hw,Set.mem_univ _⟩,rfl⟩) (le_max_right _ _)

omit [DecidableEq U] in
private theorem mul_entry {A B : Matrix U U ℚ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ a) (hB : ∀ i j, |(B i j:ℝ)| ≤ b)
    (i j : U) : |((A*B) i j:ℝ)| ≤ Fintype.card U * (a*b) := by
  rw [Matrix.mul_apply,Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [←nsmul_eq_mul,←Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro k _
  rw [Rat.cast_mul,abs_mul]
  exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ha

theorem Decays.strict [Finite S] [Nonempty U] {A : S → Matrix U U ℚ}
    (h : Decays A) : StrictlyStable A := by
  let d := (Fintype.card U:ℝ)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := h (1/(2*d)) (by positivity)
  let n := N+1
  let ρ := (1/2:ℝ)^((n:ℝ)⁻¹)
  have hn : 0 < n := Nat.succ_pos _
  have hr : ρ^n = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hn.ne'
  have hp : 0 < ρ := by unfold ρ; positivity
  have hl : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨C,hC,hf⟩ := finite_margin A n ρ hp
  refine ⟨C,ρ,hC,hp,hl,fun w => ?_⟩
  induction w using WellFounded.induction (measure (fun w : List S => w.length)).wf with
  | h w ih =>
    by_cases hw : w.length ≤ n
    · exact hf w hw
    have hu : N ≤ (w.take n).length := by rw [List.length_take]; unfold n at *; omega
    have hv := ih (w.drop n) (by
      change (w.drop n).length < w.length
      rw [List.length_drop]
      omega)
    intro i j
    rw [←List.take_append_drop n w,wordProd_append,List.length_append,
      List.length_take,min_eq_left (by omega),pow_add,hr]
    refine (mul_entry (by positivity : 0 ≤ 1/(2*d))
      (fun i j => (hN _ hu i j).le) hv i j).trans ?_
    change d * _ ≤ _
    exact le_of_eq (by field_simp)

theorem stable_iff_decay [Finite S] [Nonempty U] (A : S → Matrix U U ℚ) :
    StrictlyStable A ↔ Decays A := ⟨StrictlyStable.decays,Decays.strict⟩

end TruthMines.StrictStability
