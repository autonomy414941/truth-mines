module

public import TruthMines.Results.SphericalPoints.Relation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform polynomial bounds

The particular exponent of the coefficient height will not matter.
Throughout the reduction we can work in the ring of functions which
grow at most polynomially in that height.
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

variable {ι : Type*}

structure Budget (ι : Type*) where
  size : ι → ℝ
  ge : ∀ t, 2 ≤ size t

namespace Budget

variable (w : Budget ι)

instance : CoeFun (Budget ι) (fun _ => ι → ℝ) := ⟨size⟩

lemma one_le (t : ι) : 1 ≤ w t := one_le_two.trans (w.ge t)
lemma pos (t : ι) : 0 < w t := zero_lt_one.trans_le (w.one_le t)

def growth : Subring (ι → ℝ) where
  carrier := {f | ∃ k : ℕ, ∀ t, |f t| ≤ w t^k}
  zero_mem' := ⟨0,fun _ => by simp⟩
  one_mem' := ⟨0,fun _ => by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨max a b+1, fun t => ?_⟩
    rw [Pi.add_apply, pow_succ]
    refine (abs_add_le ..).trans ?_
    have hf' := (ha t).trans (pow_le_pow_right₀ (w.one_le t) (le_max_left a b))
    have hg' := (hb t).trans (pow_le_pow_right₀ (w.one_le t) (le_max_right a b))
    nlinarith [w.ge t, one_le_pow₀ (n := max a b) (w.one_le t)]
  mul_mem' {f g} hf hg := by
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b, fun t => ?_⟩
    rw [Pi.mul_apply, abs_mul, pow_add]
    exact mul_le_mul (ha t) (hb t) (abs_nonneg _) ((abs_nonneg _).trans (ha t))
  neg_mem' {f} hf := by
    obtain ⟨a,ha⟩ := hf
    exact ⟨a,fun t => by simpa using ha t⟩

lemma divides : DividesNat w.growth := by
  intro n hn a ha
  obtain ⟨b,hb⟩ := ha
  refine ⟨b,fun t => ?_⟩
  specialize hb t
  rw [Pi.mul_apply, Pi.natCast_apply, abs_mul, Nat.abs_cast] at hb
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans hb

lemma bounded {f : ι → ℝ} (C : ℝ) (hf : ∀ t, |f t| ≤ C) : f ∈ w.growth := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  exact ⟨n,fun t => (hf t).trans (hn.le.trans
    (pow_le_pow_left₀ (by norm_num) (w.ge t) n))⟩

lemma size_mem : w.size ∈ w.growth :=
  ⟨1,fun t => by rw [pow_one, abs_of_pos (w.pos t)]⟩

lemma dominated {g f : ι → ℝ} (hg : g ∈ w.growth) (h : ∀ t, |f t| ≤ g t) :
    f ∈ w.growth := by
  obtain ⟨n,hn⟩ := hg
  exact ⟨n,fun t => (h t).trans ((le_abs_self _).trans (hn t))⟩

lemma uniform {J : Type*} [Fintype J] (f : J → ι → ℝ) (h : ∀ j, f j ∈ w.growth) :
    ∃ k : ℕ, ∀ j t, |f j t| ≤ w t^k := by
  change ∀ j, ∃ k : ℕ, ∀ t, |f j t| ≤ w t^k at h
  choose k hk using h
  exact ⟨∑ j, k j, fun j t => (hk j t).trans (pow_le_pow_right₀ (w.one_le t)
    (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)))⟩

end Budget

end SphericalPoints
