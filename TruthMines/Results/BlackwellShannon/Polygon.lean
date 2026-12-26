module

public import TruthMines.Results.BlackwellShannon.Envelope

/-!
# Thirteen vertices cover the power curve

The integer columns give c,r,u,v at each vertex. A vertex test
checks the cubic and linear inequalities. The edge test clears
denominators in the dual norm inequality of `support`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical

structure Vertex where
  c : ℕ
  r : ℕ
  u : ℕ
  v : ℕ

namespace Vertex

def good (p : Vertex) : Bool :=
  decide (p.u^3 + p.v^3 ≤ p.r^3 ∧ 5800000 ≤ p.c + p.u ∧
    5800000 * 1000000 ≤ 782^2 * p.c + 805^2 * p.v)

def side (p q : Vertex) : Bool :=
  let D := q.r - p.r
  let C := p.c - q.c
  let M := D * p.c + C * p.r
  decide (q.c < p.c ∧ p.r < q.r ∧ M^9 * (D^9 + C^9) ≤ (D * C * 10000000)^9)

def chain (p : Vertex) : List Vertex → Bool
  | [] => decide (p.c = 0)
  | q :: l => side p q && good q && chain q l

def verify (p : Vertex) (l : List Vertex) : Bool :=
  decide (p.r = 0) && good p && chain p l

variable {p q : Vertex} {y : ℝ} {l : List Vertex}

theorem good_sound (h : p.good = true) : Admits p.c p.r := by
  simp only [good,decide_eq_true_eq] at h
  obtain ⟨hb,h₀,h₁⟩ := h
  exact ⟨p.u,p.v,⟨by positivity,by positivity,by positivity,by exact_mod_cast hb⟩,
    by exact_mod_cast h₀,by exact_mod_cast h₁⟩

private theorem side_sound (h : p.side q = true) (hp : p.good = true) (hq : q.good = true)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hl : (q.c : ℝ) ≤ 10000000 * power (1-y))
    (hr : 10000000 * power (1-y) ≤ p.c) :
    Admits (10000000 * power (1-y)) (10000000 * power y) := by
  simp only [side,decide_eq_true_eq] at h
  obtain ⟨hc,hd,ht⟩ := h
  have hc' : (q.c : ℝ) < p.c := by exact_mod_cast hc
  have hd' : (p.r : ℝ) < q.r := by exact_mod_cast hd
  apply (good_sound hp).segment (good_sound hq) hc' hl hr
  have hD := sub_pos.mpr hd'
  have hC := sub_pos.mpr hc'
  have hpc : 0 < (p.c : ℝ) := lt_of_le_of_lt (by positivity) hc'
  apply support hy hy' hD hC (by positivity) (by positivity)
  rw [← Nat.cast_sub hd.le,← Nat.cast_sub hc.le]
  exact_mod_cast ht

private theorem cover (hy : 0 ≤ y) (hy' : y ≤ 1) (hp : p.good = true)
    (ht : chain p l = true) (hc : 10000000 * power (1-y) < p.c) :
    Admits (10000000 * power (1-y)) (10000000 * power y) := by
  induction l generalizing p with
  | nil =>
    simp only [chain,decide_eq_true_eq] at ht
    rw [ht,Nat.cast_zero] at hc
    exact (hc.not_ge (mul_nonneg (by norm_num) (power_nonneg (sub_nonneg.mpr hy')))).elim
  | cons q l ih =>
    simp only [chain,Bool.and_eq_true] at ht
    rcases le_or_gt (q.c : ℝ) (10000000 * power (1-y)) with hl | hl
    · exact side_sound ht.1.1 hp ht.1.2 hy hy' hl hc.le
    · exact ih ht.1.2 ht.2 hl

theorem sound (h : verify p l = true) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Admits (10000000 * power (1-y)) (10000000 * power y) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hr,hp⟩,ht⟩ := h
  rcases le_or_gt (p.c : ℝ) (10000000 * power (1-y)) with hc | hc
  · apply (good_sound hp).mono hc
    rw [hr,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (power_nonneg hy)
  · exact cover hy hy' hp ht hc

def start : Vertex := ⟨9995238, 0, 0, 0⟩

def remaining : List Vertex :=
  [⟨9820234, 95511, 0, 0⟩,
   ⟨9265626, 482887, 0, 206547⟩,
   ⟨8391369, 1170538, 0, 1031560⟩,
   ⟨7265805, 2132466, 0, 2093725⟩,
   ⟨5976959, 3310854, 0, 3309975⟩,
   ⟨4624464, 4624464, 1175536, 4586288⟩,
   ⟨3310854, 5976959, 2489146, 5825907⟩,
   ⟨2132466, 7265805, 3667534, 6937921⟩,
   ⟨1170538, 8391369, 4629462, 7845667⟩,
   ⟨482887, 9265626, 5317113, 8494585⟩,
   ⟨95511, 9820234, 5704489, 8860141⟩,
   ⟨0, 9995238, 5800000, 8950272⟩]

theorem verified : verify start remaining = true := by decide +kernel

end Vertex


end TruthMines.BMC.Asymmetric
