module

public import TruthMines.Results.MetricVoting.ThreeTypes.Ramp
public import TruthMines.Results.MetricVoting.ThreeTypes.Sample
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite set of tail names with uniform control of the preceding weights -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Mesh

open Finset Mix
open scoped Classical

variable {a b c k g D r ε : ℝ} {T J : Type} [Fintype T] [Fintype J] {q : T → ℝ}

private theorem grid (he : 0 < ε) :
    ∃ (T : Type) (_ : Fintype T) (q : T → ℝ), (∀ i, q i ≤ 1) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ i, x-ε ≤ q i ∧ q i ≤ x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have hn := lt_trans (one_div_pos.mpr he) hN
  have large := (div_lt_iff₀ he).mp hN
  refine ⟨Fin (N+1),inferInstance,fun i => (i.val:ℝ)/N,fun i => (div_le_one hn).mpr ?_,?_⟩
  · exact_mod_cast Nat.le_of_lt_succ i.isLt
  intro x hx hx'
  have le : (⌊x*N⌋₊:ℝ) ≤ x*N := Nat.floor_le (mul_nonneg hx hn.le)
  have le' := le.trans (mul_le_of_le_one_left hn.le hx')
  refine ⟨⟨⌊x*N⌋₊,Nat.lt_succ_of_le (by exact_mod_cast le')⟩,
    (le_div_iff₀ hn).mpr ?_,(div_le_iff₀ hn).mpr le⟩
  dsimp only
  linarith only [large,Nat.lt_floor_add_one (x*N)]

private abbrev Tests (T : Type) := Unit ⊕ T ⊕ T ⊕ T

private def event (q : T → ℝ) : Tests T → Site a b c k g D → Prop
  | .inl _, j => j.early
  | .inr (.inl i), j => j.x < a*q i
  | .inr (.inr (.inl i)), j => j.y < b*q i
  | .inr (.inr (.inr i)), j => j.z < c*q i

private def quota (q : T → ℝ) (k ε : ℝ) : Tests T → ℝ
  | .inl _ => k
  | .inr (.inl i) => q i-ε
  | .inr (.inr (.inl i)) => q i-ε
  | .inr (.inr (.inr i)) => q i-ε

private theorem boxes (s : Layout a b c k g D r) (he : 0 < ε) (hq : ∀ i, q i ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (p : Lottery J) (y : J → Site a b c k g D),
      ∀ i, quota q k ε i ≤ ∑ j, p.prob j * mark (event q i (y j)) := by
  apply sample
  intro w hw t test
  let X (i : T) := w (.inr (.inl i))
  let Y (i : T) := w (.inr (.inr (.inl i)))
  let Z (i : T) := w (.inr (.inr (.inr i)))
  let u := w (.inl ())
  have hx (i : T) : 0 ≤ X i := hw _
  have hy (i : T) : 0 ≤ Y i := hw _
  have hz (i : T) : 0 ≤ Z i := hw _
  have law : mean (mix q X a ε) 0 a + mean (mix q Y b ε) 0 b +
      mean (mix q Z c ε) 0 c + u*k ≤ t := by
    refine s.law (mix_cont _ _ _ _) (mix_cont _ _ _ _) (mix_cont _ _ _ _) ?_
    intro j
    have H := test j
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,event] at H
    change u * mark j.early + ((∑ i, X i * mark (j.x < a*q i)) +
      ((∑ i, Y i * mark (j.y < b*q i)) + ∑ i, Z i * mark (j.z < c*q i))) ≤ t at H
    linarith only [H,mix_le (q:=q) s.a0 he hx j.x,mix_le (q:=q) s.b0 he hy j.y,
      mix_le (q:=q) s.c0 he hz j.z]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,quota]
  change u*k + ((∑ i, X i * (q i-ε)) + ((∑ i, Y i * (q i-ε)) +
    ∑ i, Z i * (q i-ε))) ≤ t
  linarith only [law,mix_avg s.a0 he hq hx,mix_avg s.b0 he hq hy,mix_avg s.c0 he hq hz]

def earlier (p : Lottery J) (x : J → ℝ) (j : J) : ℝ :=
  ∑ i, p.prob i * mark (x i < x j)

omit [Fintype T] in
private theorem before (ha : 0 < a) (p : Lottery J) (x : J → ℝ)
    (close : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ i, t-ε ≤ q i ∧ q i ≤ t)
    (test : ∀ i, q i-ε ≤ ∑ j, p.prob j * mark (x j < a*q i))
    (j : J) (hj : 0 ≤ x j ∧ x j ≤ a) : x j ≤ a*(earlier p x j + 2*ε) := by
  obtain ⟨i,lo,hi⟩ := close (x j / a) (div_nonneg hj.1 ha.le) ((div_le_one ha).mpr hj.2)
  have h : q i-ε ≤ earlier p x j := by
    refine (test i).trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mark_mono ?_) (p.nonneg k))
    exact fun lt => lt.trans_le (by rw [mul_comm]; exact (le_div_iff₀ ha).mp hi)
  have h' : x j/a ≤ earlier p x j + 2*ε := by linarith
  rw [mul_comm a]
  exact (div_le_iff₀ ha).mp h'

structure Accurate (p : Lottery J) (s : J → Site a b c k g D) (ε : ℝ) : Prop where
  early : k ≤ ∑ i, p.prob i * mark (s i).early
  x : ∀ j, (s j).x ≤ a * (earlier p (fun i => (s i).x) j + 2*ε)
  y : ∀ j, (s j).y ≤ b * (earlier p (fun i => (s i).y) j + 2*ε)
  z : ∀ j, (s j).z ≤ c * (earlier p (fun i => (s i).z) j + 2*ε)

theorem tail (s : Layout a b c k g D r) (he : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (p : Lottery J) (y : J → Site a b c k g D), Accurate p y ε := by
  obtain ⟨T,_,q,hq,close⟩ := grid he
  obtain ⟨J,_,p,y,h⟩ := boxes s he hq
  exact ⟨J,inferInstance,p,y,h (.inl ()),
    fun j => before s.a0 p (fun i => (y i).x) close (fun i => h (.inr (.inl i))) j (y j).X,
    fun j => before s.b0 p (fun i => (y i).y) close (fun i => h (.inr (.inr (.inl i)))) j (y j).Y,
    fun j => before s.c0 p (fun i => (y i).z) close (fun i => h (.inr (.inr (.inr i)))) j (y j).Z⟩

end TruthMines.MetricVoting.ThreeTypes.Mesh

end
