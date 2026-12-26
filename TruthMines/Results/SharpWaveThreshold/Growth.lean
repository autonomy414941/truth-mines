/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Phase
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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

/-! A separate exponential in the stage index is allowed for each fixed derivative.
The extra weight exp(-2^j) will absorb all of them. -/

abbrev Family := ℕ → ℝ → ℝ
abbrev Windows := ℕ → Set ℝ

def whole : Windows := fun _ => univ
def decay (j : ℕ) := exp (-(2:ℝ)^j)

def jet (k : ℕ) (f : Family) : Family := fun j => iteratedDeriv k (f j)
def D (f : Family) : Family := fun j => deriv (f j)

def Smooth (f : Family) : Prop := ∀ j, ContDiff ℝ ∞ (f j)

structure Bound (S : Windows) (w : ℕ → ℝ) (f : Family) : Prop where
  pos : ∀ j, 0 ≤ w j
  bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ j, ∀ r ∈ S j, |f j r| ≤ C^(j+1)*w j

structure Growth (S : Windows) (w : ℕ → ℝ) (f : Family) : Prop where
  smooth : Smooth f
  jets : ∀ k, Bound S w (jet k f)

abbrev Modest (S : Windows) (f : Family) := Growth S 1 f
abbrev Rapid (f : Family) := Growth whole decay f

variable {S T : Windows} {w v : ℕ → ℝ} {f g : Family}

theorem Bound.restrict (h : Bound S w f) (ht : ∀ j, T j ⊆ S j) : Bound T w f := by
  obtain ⟨C,hC,hf⟩ := h.bound
  exact ⟨h.pos,C,hC,fun j r hr => hf j r (ht j hr)⟩

theorem Bound.add (h : Bound S w f) (hg : Bound S w g) : Bound S w (f+g) := by
  obtain ⟨C,hC,hf⟩ := h.bound
  obtain ⟨K,hK,hg'⟩ := hg.bound
  have hc : 0 ≤ C := by linarith
  have hk : 0 ≤ K := by linarith
  refine ⟨h.pos,2*(C+K),by linarith,fun j t ht => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,mul_pow]
  refine (abs_add_le _ _).trans ((add_le_add (hf _ _ ht) (hg' _ _ ht)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (h.pos j)
  have h2 : (2:ℝ) ≤ 2^(j+1) := by
    rw [pow_succ]; exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
  linarith only [pow_le_pow_left₀ hc (show C ≤ C+K by linarith) (j+1),
    pow_le_pow_left₀ hk (show K ≤ C+K by linarith) (j+1),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (C+K)^(j+1) by positivity)]

theorem Bound.neg (h : Bound S w f) : Bound S w (-f) := by
  obtain ⟨C,hC,hf⟩ := h.bound
  exact ⟨h.pos,C,hC,fun j r hr => by simpa using hf j r hr⟩

theorem Bound.sub (h : Bound S w f) (hg : Bound S w g) : Bound S w (f-g) := by
  rw [sub_eq_add_neg]; exact h.add hg.neg

theorem Bound.mul (h : Bound S w f) (hg : Bound S v g) : Bound S (w*v) (f*g) := by
  obtain ⟨C,hC,hf⟩ := h.bound
  obtain ⟨K,hK,hg'⟩ := hg.bound
  have hc : 0 < C := by linarith
  refine ⟨fun j => mul_nonneg (h.pos j) (hg.pos j),C*K,one_le_mul_of_one_le_of_one_le hC hK,
    fun j t ht => ?_⟩
  simp only [Pi.mul_apply, abs_mul, mul_pow]
  convert mul_le_mul (hf j t ht) (hg' j t ht) (abs_nonneg _)
    (mul_nonneg (by positivity) (h.pos j)) using 1
  ring

theorem Bound.constant (S : Windows) (c : ℝ) : Bound S 1 (fun _ _ => c) := by
  refine ⟨fun _ => zero_le_one,|c|+1,by linarith [abs_nonneg c],fun j t _ => ?_⟩
  simp only [Pi.one_apply, mul_one, pow_succ]
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith [abs_nonneg c])))

theorem Bound.sum {ι : Type} {a : Finset ι} {u : ι → Family}
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ i ∈ a, Bound S w (u i)) : Bound S w (∑ i ∈ a, u i) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨hw,1,le_rfl,fun j t ht => by simpa using hw j⟩
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem Bound.congr (h : Bound S w f) (he : ∀ j, ∀ r ∈ S j, g j r = f j r) :
    Bound S w g := by
  obtain ⟨C,hC,hf⟩ := h.bound
  exact ⟨h.pos,C,hC,fun j r hr => by rw [he j r hr]; exact hf j r hr⟩

theorem Bound.jet_mul {k : ℕ} (hf : Smooth f) (hg : Smooth g)
    (hF : ∀ i ≤ k, Bound S w (jet i f)) (hG : ∀ i ≤ k, Bound S v (jet i g)) :
    Bound S (w*v) (jet k (f*g)) := by
  let u : ℕ → Family := fun i => (fun _ _ => (k.choose i:ℝ)) * jet i f * jet (k-i) g
  have h : ∀ i ∈ Finset.range (k+1), Bound S (w*v) (u i) := by
    intro i hi
    have hh := (Bound.constant S (k.choose i:ℝ)).mul (hF i (Finset.mem_range_succ_iff.mp hi))
    rw [one_mul] at hh
    exact hh.mul (hG _ (Nat.sub_le _ _))
  refine (Bound.sum (fun j => mul_nonneg ((hF k le_rfl).pos j) ((hG k le_rfl).pos j)) h).congr ?_
  intro j r _
  simp only [jet,Pi.mul_apply,Finset.sum_apply,u]
  exact iteratedDeriv_mul ((hf j).of_le (by simp)).contDiffAt ((hg j).of_le (by simp)).contDiffAt

theorem Growth.mul (hf : Growth S w f) (hg : Growth S v g) : Growth S (w*v) (f*g) :=
  ⟨fun j => (hf.smooth j).mul (hg.smooth j),fun _ =>
    Bound.jet_mul hf.smooth hg.smooth (fun i _ => hf.jets i) (fun i _ => hg.jets i)⟩

theorem Growth.add (hf : Growth S w f) (hg : Growth S w g) : Growth S w (f+g) := by
  refine ⟨fun j => (hf.smooth j).add (hg.smooth j),fun k =>
    ((hf.jets k).add (hg.jets k)).congr fun j r _ => ?_⟩
  simp only [jet,Pi.add_apply]
  exact iteratedDeriv_add ((hf.smooth j).of_le (by simp)).contDiffAt
    ((hg.smooth j).of_le (by simp)).contDiffAt

theorem Growth.sub (hf : Growth S w f) (hg : Growth S w g) : Growth S w (f-g) := by
  refine ⟨fun j => (hf.smooth j).sub (hg.smooth j),fun k =>
    ((hf.jets k).sub (hg.jets k)).congr fun j r _ => ?_⟩
  simp only [jet,Pi.sub_apply]
  exact iteratedDeriv_sub ((hf.smooth j).of_le (by simp)).contDiffAt
    ((hg.smooth j).of_le (by simp)).contDiffAt

theorem Growth.deriv (h : Growth S w f) : Growth S w (D f) := by
  refine ⟨fun j => (contDiff_infty_iff_deriv.mp (h.smooth j)).2,fun k => ?_⟩
  exact (h.jets (k+1)).congr fun j r _ => by rw [jet, jet, iteratedDeriv_succ']; rfl

theorem Growth.restrict (h : Growth S w f) (ht : ∀ j, T j ⊆ S j) : Growth T w f :=
  ⟨h.smooth,fun k => (h.jets k).restrict ht⟩

theorem Growth.full (h : Growth S w f)
    (ht : ∀ j, ∀ r ∉ S j, f j =ᶠ[𝓝 r] (fun _ => 0)) : Growth whole w f := by
  refine ⟨h.smooth,fun k => ?_⟩
  obtain ⟨A,hA,hf⟩ := (h.jets k).bound
  have ha : 0 < A := by linarith
  refine ⟨(h.jets k).pos,A,hA,fun j r _ => ?_⟩
  by_cases hr : r ∈ S j
  · exact hf j r hr
  have hz := (ht j r hr).iteratedDeriv_eq (n := k)
  rw [jet,hz]
  simpa using (mul_nonneg (by positivity : 0 ≤ A^(j+1)) ((h.jets k).pos j))

theorem Growth.left (hf : Modest S f) (hg : Growth S w g) : Growth S w (f*g) := by
  simpa only [one_mul] using hf.mul hg

theorem Growth.right (hf : Growth S w f) (hg : Modest S g) : Growth S w (f*g) := by
  simpa only [mul_one] using hf.mul hg

end TruthMines.Results.SharpWaveThreshold
