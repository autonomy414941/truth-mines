/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Riccati
public import TruthMines.Results.SharpWaveThreshold.Mesh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

def lattice (x : ℝ) : Prop := ∃ k : ℤ, x = 2*π*k

theorem lattice.sub {x y : ℝ} (hx : lattice x) (hy : lattice y) : lattice (x-y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i-j,by push_cast; ring⟩

theorem lattice_zero : lattice 0 := ⟨0,by simp⟩

private theorem round_up {x : ℝ} (hx : 0 < x) :
    ∃ y, lattice y ∧ x ≤ y ∧ y ≤ x+8 := by
  let k := ⌈x/(2*π)⌉₊
  have h : 0 < 2*π := by positivity
  refine ⟨2*π*k,⟨k,by push_cast; rfl⟩,(div_le_iff₀' h).mp (Nat.le_ceil _),?_⟩
  have h1 : (k:ℝ) < x/(2*π)+1 := Nat.ceil_lt_add_one (by positivity)
  have h2 := (lt_div_iff₀' h).mp (show (k:ℝ)-1 < x/(2*π) by linarith)
  linarith [pi_le_four]

/-- The separated radial equation is F'' = Q F. -/
def Q (p n r : ℝ) : ℝ := p^2-(1+r^2)*n^2

structure Tuned (s d B p n : ℝ) : Prop where
  lp : lattice p
  ln : lattice n
  size : B ≤ n
  ratio : n ≤ p ∧ p ≤ 3*n
  norm : B^2 ≤ n^2*(s*d) ∧ n^2*(s*d) ≤ 4*B^2
  edge : B^2/5500 ≤ Q p n s ∧ Q p n s ≤ B^2/5000

variable {s d B p n : ℝ}

theorem tune (hd : 0 < d) (hs : d ≤ s) (hs1 : s ≤ 1)
    (hB : 0 < B) (hlarge : 10^12 ≤ B*d) : ∃ p n, Tuned s d B p n := by
  have h0 := hd.trans_le hs
  let a := √(s*d)
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a^2 = s*d := sq_sqrt (by positivity)
  have had : d ≤ a := by nlinarith only [ha2,hd,hs,ha]
  have ha1 : a ≤ 1 := by nlinarith only [ha2,hs,hs1,hd,ha]
  have hB' : 8 ≤ B := by nlinarith only [hs,hs1,hB,hlarge]
  obtain ⟨n,hn,hn1,hn2⟩ := round_up (show 0 < B/a by positivity)
  have hna := (div_le_iff₀ ha).mp hn1
  have hn0 := (div_pos hB ha).trans_le hn1
  have hBn : B ≤ n := by nlinarith only [ha1,hn0,hna]
  have hn8 : 8 ≤ n := hB'.trans hBn
  have hnm : n*a ≤ 2*B := by
    have := (le_div_iff₀ ha).mp (show n-8 ≤ B/a by linarith)
    linarith
  have hn3 : B^2 ≤ n^2*(s*d) ∧ n^2*(s*d) ≤ 4*B^2 := by
    rw [← ha2, ← mul_pow]
    constructor <;> nlinarith only [hna,hnm,hB]
  have hn4 : 10^12*n ≤ 2*B^2 := by
    linarith only [mul_le_mul_of_nonneg_right hlarge hn0.le,
      mul_le_mul_of_nonneg_left (show n*d ≤ 2*B by nlinarith only [hnm,had,hn0]) hB.le]
  let y := √((1+s^2)*n^2 + B^2/5500)
  have hy : 0 < y := by unfold y; positivity
  have hy2 : y^2 = (1+s^2)*n^2 + B^2/5500 := sq_sqrt (by positivity)
  have hy3 : n ≤ y := by nlinarith only [hy2,hy,hn0,sq_nonneg (s*n),sq_nonneg B]
  have hy4 : y ≤ 2*n := by
    have h1 : s^2 ≤ 1 := by nlinarith only [hs1,h0]
    nlinarith only [hBn,hB,hn0,hy,hy2,mul_le_mul_of_nonneg_right h1 (sq_nonneg n)]
  obtain ⟨p,hp,hp1,hp2⟩ := round_up hy
  refine ⟨p,n,hp,hn,hBn,⟨hy3.trans hp1,by linarith⟩,hn3,?_⟩
  unfold Q
  constructor
  · nlinarith only [hy2,hp1,hy]
  · have h1 : p^2-y^2 ≤ 40*n := by
      have h2 : p^2 ≤ (y+8)^2 := by nlinarith only [hp1,hp2,hy]
      linarith
    linarith

private theorem Tuned.across (h : Tuned s d B p n) (hd : 0 < d) (hs : d ≤ s)
    (r : ℝ) (hr : r ∈ Icc (s-d-d/100000) (s+d/100000)) :
    B^2/20000 ≤ Q p n r ∧ Q p n r ≤ 12*B^2 := by
  have hs0 := hd.trans_le hs
  obtain ⟨h1,h2⟩ := h.edge
  have h3 : -(s*d)*3/100000 ≤ s^2-r^2 := by
    have hr1 : -(s+d/100000) ≤ r := by linarith [hr.1]
    nlinarith [hr.2, mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr1)]
  have h4 : s^2-r^2 ≤ 5/2*(s*d) := by
    nlinarith [hr.1, mul_nonneg (sub_nonneg.mpr hr.1) hs0.le]
  unfold Q at *
  constructor
  · linarith only [h1,h.norm.2,mul_le_mul_of_nonneg_right h3 (sq_nonneg n),sq_nonneg B]
  · linarith only [h2,h.norm.2,mul_le_mul_of_nonneg_right h4 (sq_nonneg n),sq_nonneg B]

theorem Tuned.stage (h : Tuned s d B p n) (hd : 0 < d) (hs : 100*d ≤ s)
    (hB : 0 < B) (hlarge : 10^12 ≤ B*d) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ r ∈ Icc (s-d-d/200000) (s+d/200000),
        HasDerivAt g (Q p n r-(g r)^2) r ∧ B/200 ≤ g r ∧ g r ≤ 4*B ∧
        (r ≤ s-9*d/10 → B/2 ≤ g r) ∧ (s-d/100000 ≤ r → g r ≤ B/16) := by
  apply riccati_stage hd hB hlarge (by unfold Q; fun_prop) (h.across hd (by linarith))
  · intro t ht
    have ht1 : s^2-t^2 ≥ s*d/2 := by nlinarith [ht.1,ht.2]
    have h1 := h.edge.1
    unfold Q at *
    linarith only [h1,h.norm.1,mul_le_mul_of_nonneg_right ht1 (sq_nonneg n),sq_nonneg B]
  · intro t ht
    have ht1 : s^2-t^2 ≤ s*d/5000 := by nlinarith [ht.1]
    have h1 := h.edge.2
    unfold Q at *
    linarith only [h1,h.norm.2,mul_le_mul_of_nonneg_right ht1 (sq_nonneg n)]

end TruthMines.Results.SharpWaveThreshold
