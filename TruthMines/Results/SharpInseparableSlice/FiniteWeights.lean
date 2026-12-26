/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Finite probability arrays needed by the uniform-layer coupling. We use
ordinary nonnegative real mass functions, with the actual pushforward and
mixture formulas. A finite stochastic kernel has a stationary mass, and a
symmetric irreducible kernel has only the uniform stationary mass. -/

@[expose] public section

namespace TruthMines.Results.SharpInseparableSlice.FiniteWeights

open Finset Filter Topology
open scoped BigOperators

noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Nonnegative real weights of total mass one on a finite type. -/
abbrev IsMass (μ : A → ℝ) : Prop := μ ∈ stdSimplex ℝ A

def uniform (A : Type*) [Fintype A] : A → ℝ := fun _ => (Fintype.card A : ℝ)⁻¹

theorem uniform_mass [Nonempty A] : IsMass (uniform A) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simpa [uniform,Finset.sum_const,nsmul_eq_mul] using
    (mul_inv_cancel₀ (show (Fintype.card A : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero))

theorem mass_le_one {μ : A → ℝ} (h : IsMass μ) (x : A) : μ x ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (fun a _ => h.1 a) (mem_univ x)

open Classical in
/-- Push a mass forward along a function, summing over its finite fibers. -/
def push (f : A → B) (μ : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then μ a else 0

theorem push_mass (f : A → B) {μ : A → ℝ} (h : IsMass μ) : IsMass (push f μ) := by
  classical
  refine ⟨fun b => sum_nonneg fun a _ => ?_, ?_⟩
  · split_ifs
    · exact h.1 a
    · rfl
  · unfold push
    rw [sum_comm]
    simp [h.2]

theorem push_comp (g : B → C) (f : A → B) (μ : A → ℝ) :
    push g (push f μ) = push (g ∘ f) μ := by
  classical
  funext c
  unfold push
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (f a)]
  · simp
  · intro b _ h
    simp [h,Ne.symm h]
  · simp

theorem sum_push_mul (f : A → B) (μ : A → ℝ) (g : B → ℝ) :
    ∑ b, push f μ b * g b = ∑ a, μ a * g (f a) := by
  classical
  unfold push
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

/-- Apply a finite Markov kernel, viewed as a row of weights for each input. -/
def act (P : A → B → ℝ) (μ : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, μ a * P a b

theorem act_mass (P : A → B → ℝ) (hP : ∀ a, IsMass (P a))
    {μ : A → ℝ} (h : IsMass μ) : IsMass (act P μ) := by
  refine ⟨fun b => sum_nonneg fun a _ => mul_nonneg (h.1 a) ((hP a).1 b), ?_⟩
  unfold act
  rw [sum_comm]
  simp_rw [← mul_sum,fun a => (hP a).2,mul_one]
  exact h.2

theorem push_act (f : B → C) (P : A → B → ℝ) (μ : A → ℝ) :
    push f (act P μ) = act (fun a => push f (P a)) μ := by
  classical
  funext c
  unfold push act
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by
    rw [mul_sum]
    exact sum_congr rfl (fun b _ => by split_ifs <;> simp))

theorem act_push (f : A → B) (P : B → C → ℝ) (μ : A → ℝ) :
    act P (push f μ) = act (fun a => P (f a)) μ := by
  funext c
  exact sum_push_mul f μ (fun b => P b c)

/-- A kernel with the given marginal transition on every row projects
the joint evolution to exactly the corresponding marginal evolution. -/
theorem push_act_eq_act_push (f : A → B) (P : A → A → ℝ) (Q : B → B → ℝ)
    (h : ∀ a, push f (P a) = Q (f a)) (μ : A → ℝ) :
    push f (act P μ) = act Q (push f μ) := by
  rw [push_act,act_push]
  simp_rw [h]

theorem act_continuous (P : A → B → ℝ) : Continuous (act P) := by
  unfold act
  fun_prop

private def orbit (P : A → A → ℝ) (μ : A → ℝ) : ℕ → A → ℝ
  | 0 => μ
  | n+1 => act P (orbit P μ n)

private def avg (P : A → A → ℝ) (μ : A → ℝ) (n : ℕ) : A → ℝ :=
  fun a => (∑ k ∈ range (n+1), orbit P μ k a) / (n+1 : ℝ)

private theorem orbit_mass (P : A → A → ℝ) (hP : ∀ a, IsMass (P a))
    {μ : A → ℝ} (hμ : IsMass μ) (n : ℕ) : IsMass (orbit P μ n) := by
  induction n with
  | zero => exact hμ
  | succ n hn => exact act_mass P hP hn

private theorem avg_mass (P : A → A → ℝ) (hP : ∀ a, IsMass (P a))
    {μ : A → ℝ} (hμ : IsMass μ) (n : ℕ) : IsMass (avg P μ n) := by
  have h (k : ℕ) := orbit_mass P hP hμ k
  refine ⟨fun a => div_nonneg (sum_nonneg fun k _ => (h k).1 a) (by positivity), ?_⟩
  unfold avg
  rw [← sum_div, sum_comm]
  simp_rw [fun k => (h k).2]
  simp [Nat.cast_add,show (n:ℝ)+1≠0 by positivity]

private theorem avg_diff (P : A → A → ℝ) (μ : A → ℝ) (n : ℕ) (a : A) :
    act P (avg P μ n) a - avg P μ n a =
      (orbit P μ (n+1) a - μ a) / (n+1 : ℝ) := by
  have h : ∀ k : ℕ,
      (∑ x, orbit P μ k x * P x a) = orbit P μ (k+1) a := fun _ => rfl
  have he : act P (avg P μ n) a =
      (∑ k ∈ range (n+1), orbit P μ (k+1) a) / (n+1 : ℝ) := by
    unfold act avg
    simp_rw [div_mul_eq_mul_div, sum_mul]
    rw [← sum_div,sum_comm]
    simp_rw [h]
  rw [he,avg,← sub_div]
  congr 1
  have h₁ := Finset.sum_range_succ' (fun k => orbit P μ k a) (n+1)
  have h₂ := Finset.sum_range_succ (fun k => orbit P μ k a) (n+1)
  rw [show orbit P μ 0 a = μ a from rfl] at h₁
  linarith

/-- A finite stochastic kernel on a nonempty state space admits a
stationary probability mass (Cesàro averaging and compactness). -/
theorem exists_stationary [Nonempty A] (P : A → A → ℝ)
    (hP : ∀ a, IsMass (P a)) : ∃ μ, IsMass μ ∧ act P μ = μ := by
  let μ₀ := uniform A
  have h₀ : IsMass μ₀ := uniform_mass
  obtain ⟨μ,hμ,φ,hφ,hlim⟩ := (isCompact_stdSimplex ℝ A).tendsto_subseq
    (fun n => avg_mass P hP h₀ n)
  refine ⟨μ,hμ,funext fun a => sub_eq_zero.mp ?_⟩
  have h1 : Tendsto (fun n => act P (avg P μ₀ (φ n)) a - avg P μ₀ (φ n) a)
      atTop (𝓝 (act P μ a - μ a)) :=
    ((continuous_apply a).continuousAt.tendsto.comp
      ((act_continuous P).continuousAt.tendsto.comp hlim)).sub
      ((continuous_apply a).continuousAt.tendsto.comp hlim)
  have h2 : Tendsto (fun n => act P (avg P μ₀ (φ n)) a - avg P μ₀ (φ n) a)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,avg_diff,abs_div,abs_of_nonneg (by positivity : 0 ≤ (φ n+1 : ℝ))]
    have ho := orbit_mass P hP h₀ (φ n+1)
    have hnum : |orbit P μ₀ (φ n+1) a - μ₀ a| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ho.1 a,mass_le_one h₀ a],
        by linarith [mass_le_one ho a,h₀.1 a]⟩
    have hnn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
    have hden : 0 < (φ n+1 : ℝ) := by positivity
    rw [div_lt_iff₀ hden]
    have hp := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact tendsto_nhds_unique h1 h2

/-- For a symmetric finite stochastic matrix, the stationary value at a
maximum propagates across every transition of positive weight. -/
private theorem max_propagates (P : A → A → ℝ) (hP : ∀ a, IsMass (P a))
    (hs : ∀ a b, P a b = P b a) {μ : A → ℝ}
    (hstat : act P μ = μ) {a b : A} (ha : ∀ c, μ c ≤ μ a)
    (hab : 0 < P a b) : μ b = μ a := by
  classical
  by_contra hne
  have hlt := lt_of_le_of_ne (ha b) hne
  have hsum : (∑ c : A, μ c * P a c) < ∑ c : A, μ a * P a c := by
    refine sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_right (ha c) ((hP a).1 c))
      ⟨b,mem_univ _,mul_lt_mul_of_pos_right hlt hab⟩
  have he : (∑ c : A, μ c * P a c) = μ a := by
    simp_rw [hs a]
    exact congrFun hstat a
  rw [← mul_sum,(hP a).2,mul_one,he] at hsum
  exact (lt_irrefl _ hsum)

/-- A symmetric irreducible finite stochastic kernel has the uniform
mass as its only stationary mass. -/
theorem stationary_eq_uniform [Nonempty A] (P : A → A → ℝ)
    (hP : ∀ a, IsMass (P a)) (hs : ∀ a b, P a b = P b a)
    (hc : ∀ a b, Relation.ReflTransGen (fun a b => 0 < P a b) a b)
    {μ : A → ℝ} (hμ : IsMass μ) (hstat : act P μ = μ) : μ = uniform A := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (univ : Finset A) μ univ_nonempty
  have hmax (b : A) : μ b ≤ μ a := ha b (mem_univ _)
  have he (b : A) : μ b = μ a := by
    have h := hc a b
    induction h with
    | refl => rfl
    | tail h₁ h₂ ih => exact (max_propagates P hP hs hstat
        (fun c => by rw [ih]; exact hmax c) h₂).trans ih
  have hsuma : (Fintype.card A : ℝ) * μ a = 1 := by
    simpa [he,nsmul_eq_mul] using hμ.2
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext b
  rw [uniform,he b]
  apply (mul_left_cancel₀ hn)
  rw [hsuma,mul_inv_cancel₀ hn]

end
end TruthMines.Results.SharpInseparableSlice.FiniteWeights
