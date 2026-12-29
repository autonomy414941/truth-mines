module

public import TruthMines.Results.MetricVoting.TwoLevel.Singletons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From simultaneous two-level tests to actual distances

For any benchmark, take the favored set of names at its location. If some
outsider precedes one of those names, that voter is at distance at least
half the positive radius. Only names following every favorite can cost
more than the benchmark.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

open Finset
open Four (binary bad win)

variable {k : ℕ} {D : ℝ}

private theorem generalized_iff :
    Generalized k D ↔ 0 ≤ (D-1)/2 ∧
      ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → Names k → ℕ), Valid P →
        ∃ p : Lottery (Names k), ∀ S : Finset (Names k), S.Nonempty →
          ∑ j, p.prob j * row ((D-1)/2) P univ S j ≤ 0 := by
  have he : 1 ≤ D ↔ 0 ≤ (D-1)/2 := by constructor <;> intro <;> linarith
  simp only [Generalized,he,row,binary,win,bad,mem_univ,true_and,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one,sum_sub_distrib,← mul_sum,mul_sub,← sum_mul,
    Lottery.total,one_mul,sub_nonpos]

theorem generalized (hk : 0 < k) (hD : Family (1/(k:ℝ)) D) : Generalized k D := by
  obtain ⟨hr,hr',_⟩ := inv_range hk
  have hL : 0 ≤ (D-1)/2 := by linarith [lower_small hr.le hr' hD]
  have hc : Fintype.card (Names k) = k+3 := by simp [Names,add_comm]
  exact generalized_iff.mpr ⟨hL,fun _ _ _ _ hP => feasible hL (singletons hk hc hD hP)⟩

theorem Generalized.weak (h : Generalized k D) : Weak k D := by
  intro V _ _ P hP
  let L := (D-1)/2
  obtain ⟨hL,H⟩ := generalized_iff.mp h
  obtain ⟨p,hp⟩ := H V P hP
  refine ⟨p,?_⟩
  intro d hd a ha
  classical
  let : PseudoMetricSpace (V ⊕ Names k) := d
  let b (i : Names k) : V ⊕ Names k := .inr i
  let person (v : V) : V ⊕ Names k := .inl v
  let x (i : Names k) := dist (b a) (b i)
  let y (v : V) (i : Names k) := dist (person v) (b i)
  obtain ⟨r,hr,hx⟩ := ha
  change ∀ i, x i = 0 ∨ x i = r at hx
  change ∀ v i j, P v i < P v j → y v i ≤ y v j at hd
  change ∑ j, p.prob j * (∑ v, y v j) ≤ D * ∑ v, y v a
  let S := univ.filter (fun i => x i = 0)
  have hS (i) : i ∈ S ↔ x i = 0 := by simp [S]
  have hn : S.Nonempty := ⟨a,(hS _).mpr (dist_self _)⟩
  have triangle (v : V) (i : Names k) : y v i ≤ y v a + x i := dist_triangle _ _ _
  have near (v : V) (i : Names k) (hi : i ∈ S) : y v i ≤ y v a := by
    simpa only [(hS i).mp hi,add_zero] using triangle v i
  have excess (v : V) (j : Names k) :
      y v j - y v a ≤ r*(win (P v) S j : ℝ) := by
    unfold win
    split
    · norm_num
      rcases hx j with h | h <;> linarith [triangle v j]
    · rename_i h
      push Not at h
      obtain ⟨i,hi,hji⟩ := h
      have hh : y v j ≤ y v i := by
        rcases hji.eq_or_lt with he | hlt
        · rw [(hP v).1 he]
        · exact hd _ _ _ hlt
      norm_num
      linarith [near v i hi]
  have pay (v : V) : r*(bad (P v) univ S : ℝ) ≤ 2*y v a := by
    unfold bad
    split
    · rename_i h
      obtain ⟨i,_,hi,j,hj,hij⟩ := h
      have he := (hx i).resolve_left (mt (hS i).mpr hi)
      have hh : x i ≤ y v a + y v i := by
        simpa only [x,y,dist_comm (b a) (person v)] using
          dist_triangle (b a) (person v) (b i)
      norm_num
      linarith [near v j hj,hd v i j hij]
    · simp only [Nat.cast_zero,mul_zero]
      exact mul_nonneg zero_le_two dist_nonneg
  have H (j) : (∑ v, y v j) - D * (∑ v, y v a) ≤ r * row L P univ S j := by
    rw [mul_sum,← sum_sub_distrib,row,mul_sum]
    apply sum_le_sum
    intro v _
    unfold binary
    have hh := mul_le_mul_of_nonneg_left (pay v) hL
    unfold L at *
    linarith only [hh,excess v j]
  have hh := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (H j) (p.nonneg j))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,
    mul_left_comm (p.prob _) r,← mul_sum] at hh
  exact sub_nonpos.mp (hh.trans (mul_nonpos_of_nonneg_of_nonpos hr (hp S hn)))

theorem Weak.strict (h : Weak k D) : Strict k D := by
  intro V _ _ P hP
  obtain ⟨p,hp⟩ := h V P hP
  refine ⟨p,fun d hd he a => hp d.toPseudoMetricSpace (fun v i j hlt => (hd v i j hlt).le) a ?_⟩
  obtain ⟨r,hr,h⟩ := he
  refine ⟨r,hr.le,fun j => ?_⟩
  by_cases h' : a = j
  · subst j
    exact Or.inl (d.dist_self _)
  exact Or.inr (h _ _ h')

end TruthMines.MetricVoting.TwoLevel
