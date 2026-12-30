module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coordinate with low charge contains a rectangle whose extra
pairs are all confusable at that coordinate, and which retains
a fixed fraction of the normalized ordinary pair count. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

variable {n : ℕ} {r : ℝ} {s t : Finset (Vec (n+1))} {f g : Scores (n+1)} {i : Fin (n+1)}

def ratio {n : ℕ} (r : ℝ) (s t : Finset (Vec n)) := joint s t / pool s t ^ r

theorem ratio_nonneg {n : ℕ} (r : ℝ) (s t : Finset (Vec n)) : 0 ≤ ratio r s t :=
  div_nonneg (joint_nonneg s t) (rpow_nonneg (pool_nonneg _ _) _)

def bonus (r : ℝ) := gain r / (24000 * (5 : ℝ)^r)

theorem bonus_pos (hr : 1 < r) : 0 < bonus r := div_pos (gain_pos hr) (by positivity)

def Forced (s t : Finset (Vec (n+1))) (f g : Scores (n+1)) (i : Fin (n+1))
    (a b : Site) (u v : Finset (Vec n)) : Prop :=
  u ⊆ slice s i a ∧ v ⊆ slice t i b ∧
  ∀ x ∈ u, ∀ y ∈ v, Miss a b (score f i a x) (score g i b y)

private theorem slice_weight (s : Finset (Vec (n+1))) (i : Fin (n+1)) (a : Site) :
    mass (slice s i a) ≤ 5 * mass s := by
  have h := av_single (f := mass ∘ slice s i) (fun _ => mass_nonneg _) a
  rw [mass_slice s i] at h
  simpa only [Fintype.card_fin,Nat.cast_ofNat, Function.comp_apply] using h

private theorem pool_slice (s t : Finset (Vec (n+1))) (i : Fin (n+1)) (a b : Site) :
    pool (slice s i a) (slice t i b) ≤ 5 * pool s t := by
  unfold pool
  linarith [slice_weight s i a,slice_weight t i b]

private theorem large_hit (f g : Scores (n+1)) (h : 2000000 * charge s t i ≤ joint s t) :
    ∃ a b, joint s t ≤ 12000 * law (hit s t f g i a b) := by
  by_contra! h'
  have p := sum_lt_sum_of_nonempty (s := (univ : Finset Site)) univ_nonempty
    (fun a _ => sum_lt_sum_of_nonempty (s := (univ : Finset Site)) univ_nonempty
      (fun b _ => h' a b))
  simp only [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at p
  have q := extra_bound s t f g i
  unfold extra at q
  linarith

theorem witness (f g : Scores (n+1)) (hr : 1 < r) (p : 0 < joint s t)
    (h : 2000000 * charge s t i ≤ joint s t) :
    ∃ a b u v, Forced s t f g i a b u v ∧ bonus r * ratio r s t ≤ ratio r u v := by
  obtain ⟨a,b,hb⟩ := large_hit f g h
  have e : Far a b := by
    by_contra ne
    have z : law (hit s t f g i a b) = 0 := by
      unfold law draw hit
      simp [flag,Miss,ne]
    linarith
  let F := orient a b ∘ score f i a
  let G := orient a b ∘ score g i b
  let A := slice s i a
  let B := slice t i b
  have he : law (hit s t f g i a b) = above A B F G := by
    unfold hit above
    simp [Miss,e,F,G,A,B,Function.comp_def]
  rw [he] at hb
  have hp : 0 < above A B F G := by linarith
  obtain ⟨u,hu,v,hv,hc,_,q⟩ := rectangle hr hp
  refine ⟨a,b,u,v,⟨hu,hv,fun x hx y hy => ⟨e,hc x hx y hy⟩⟩,le_trans ?_ q⟩
  have wt : 0 < pool s t := p.trans_le (joint_pool _ _)
  have ws : 0 < pool A B := hp.trans_le ((above_le A B F G).trans (joint_pool _ _))
  have w : pool A B ^ r ≤ (5 : ℝ)^r * pool s t ^ r := by
    rw [← mul_rpow (by norm_num) wt.le]
    exact rpow_le_rpow ws.le (pool_slice _ _ _ _ _) (by linarith)
  unfold bonus ratio
  have gp := gain_pos hr
  apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le
    (by positivity) w) (by positivity : 0 ≤ gain r / 2))
  field_simp
  linarith

end TruthMines.Results.StrictCircle
