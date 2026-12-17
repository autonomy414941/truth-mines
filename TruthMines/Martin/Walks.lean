module

public import TruthMines.Martin.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Long walks reduce the frequency of bad majorities -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


abbrev Path (k : ℕ) := Fin k → Step

variable {Ω : Type}

def walk (g : Step → Ω → Ω) : (k : ℕ) → Path k → Ω → Ω
  | 0, _ => id
  | k+1, s => walk g k (Fin.tail s) ∘ g (s 0)

def avgWalk (g : Step → Ω → Ω) (k : ℕ) (v : Ω → ℝ) (x : Ω) :=
  (∑ s : Path k, v (walk g k s x))/(Fintype.card (Path k) : ℝ)

theorem path_card (k : ℕ) :
    (Fintype.card (Path (k+1)) : ℝ) = 22 * Fintype.card (Path k) := by
  simp only [Path,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,step_card]
  ring

@[simp] theorem avgWalk_zero (g : Step → Ω → Ω) (v : Ω → ℝ) : avgWalk g 0 v = v := by
  ext
  simp [avgWalk,walk,Path]

theorem avgWalk_succ (g : Step → Ω → Ω) (k : ℕ) (v : Ω → ℝ) :
    avgWalk g (k+1) v = average g (avgWalk g k v) := by
  funext x
  let e : (Step × Path k) ≃ Path (k+1) := Fin.consEquiv (fun _ => Step)
  have he (i : Step) (p : Path k) : walk g (k+1) (e (i,p)) x = walk g k p (g i x) := by
    change walk g (k+1) (Fin.cons i p) x = _
    simp [walk]
  rw [avgWalk,← Equiv.sum_comp e, Fintype.sum_prod_type,path_card]
  simp_rw [he]
  simp only [average,avgWalk,← Finset.sum_div]
  rw [div_div,mul_comm (22:ℝ)]

theorem walk_gap (k : ℕ) {v : Block n → ℝ} (hz : ∑ x, v x = 0) :
    (∑ x, avgWalk finiteAct k v x = 0) ∧
      normSq (avgWalk finiteAct k v) ≤ ratio^k * normSq v := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [avgWalk_succ,average_sum _ finiteAct_inv]
    refine ⟨ih.1,(finite_gap ih.1).trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by unfold ratio; norm_num)

variable {I : Type} [Fintype I]

def crowded (f : I → Ω → Ω) (s : Set Ω) : Set Ω :=
  {x | Fintype.card I ≤ 4 * (Finset.univ.filter fun i => f i x ∈ s).card}

theorem crowded_mono (f : I → Ω → Ω) {s t : Set Ω} (h : s ⊆ t) :
    crowded f s ⊆ crowded f t := by
  intro x hx
  exact le_trans hx (Nat.mul_le_mul_left _ (Finset.card_le_card
    (Finset.monotone_filter_right _ fun _ _ he => h he)))

variable [Fintype Ω] [Nonempty Ω]

def size (s : Set Ω) := (s.toFinset.card : ℝ)
def fraction (s : Set Ω) := size s / Fintype.card Ω
def center (s : Set Ω) (x : Ω) : ℝ := (if x ∈ s then 1 else 0) - fraction s

omit [Nonempty Ω] in
theorem sum_bits (s : Set Ω) : ∑ x, (if x ∈ s then (1:ℝ) else 0) = size s := by
  rw [Finset.sum_boole,show Finset.univ.filter (fun x => x ∈ s) = s.toFinset by ext; simp]
  rfl

theorem centered (s : Set Ω) : ∑ x, center s x = 0 := by
  unfold center
  rw [Finset.sum_sub_distrib,sum_bits,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fraction,
    mul_div_cancel₀ _ (by positivity),sub_self]

theorem center_bound (s : Set Ω) : normSq (center s) ≤ size s := by
  have he (x : Ω) : center s x ^ 2 = (if x ∈ s then (1:ℝ) else 0)
      - center s x * (2*fraction s) - (fraction s)^2 := by
    unfold center
    split <;> ring
  unfold normSq
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sum_bits,← Finset.sum_mul,centered,zero_mul,sub_zero]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)


theorem walk_large {s : Set (Block n)} (hs : fraction s ≤ 1/8) {k : ℕ} {x : Block n}
    (hx : x ∈ crowded (walk finiteAct k) s) :
    1/8 ≤ avgWalk finiteAct k (center s) x := by
  let N := (Fintype.card (Path k) : ℝ)
  let c := ((Finset.univ.filter fun p : Path k => walk finiteAct k p x ∈ s).card : ℝ)
  have hc : N ≤ 4*c := by
    unfold N c
    change Fintype.card (Path k) ≤ 4*_ at hx
    exact_mod_cast hx
  have hn : 0 < N := by unfold N; positivity
  rw [avgWalk]
  simp only [center,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  change 1/8 ≤ (c - N*fraction s)/N
  rw [le_div_iff₀ hn]
  nlinarith

theorem finite_expansion {k : ℕ} (hk : ratio ^ k ≤ 1/256)
    {s : Set (Block n)} (hs : fraction s ≤ 1/8) :
    fraction (crowded (walk finiteAct k) s) ≤ fraction s / 4 := by
  let D := crowded (walk finiteAct k) s
  have h₁ : size D ≤ 64*normSq (avgWalk finiteAct k (center s)) := by
    rw [← sum_bits,normSq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    split
    next hx => nlinarith [walk_large hs hx]
    next => positivity
  have h₂ := (walk_gap k (centered s)).2
  have h₃ := mul_le_mul_of_nonneg_right hk (normSq_nn (center s))
  unfold fraction
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (by change size D ≤ _; linarith [center_bound s]) (by positivity)

theorem mixing_length : ∃ k : ℕ, ratio ^ k ≤ 1/256 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ratio by unfold ratio; norm_num)
    (show ratio < 1 by unfold ratio; norm_num)
  exact (h.eventually_le_const (by norm_num : (0:ℝ) < 1/256)).exists

end TruthMines.Martin
