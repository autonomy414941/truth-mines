-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Buckets

/-!
# Removing a parallel layer of positive tests

The input wires have short certificates for both values. The new layer
can be arbitrary tests with short positive certificates, including gates
of very large fan-in. All wires above this layer are summarized by a bound
on Fourier mass under arbitrary substitutions by two-sided tests.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle

open Finset
open scoped BigOperators
noncomputable section
variable {A U V : Type} {k w : ℕ}

lemma WitnessAt.substitute {f : (U → Bool) → Bool} {x : A → Bool}
    {D : U → (A → Bool) → Bool}
    (h : WitnessAt w f (fun u ↦ D u x))
    (hd : ∀ u, WitnessAt k (D u) x) :
    WitnessAt (w*k) (fun z ↦ f (fun u ↦ D u z)) x := by
  classical
  obtain ⟨s,hs,hc⟩ := h
  choose t ht hd using hd
  refine ⟨s.biUnion t,?_,fun y hy ↦ hc _ (fun u hu ↦ hd u y (fun a ha ↦
    hy a (mem_biUnion.mpr ⟨u,hu,ha⟩)))⟩
  calc
    _ ≤ ∑ u ∈ s, (t u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ s, k := sum_le_sum (fun u _ ↦ ht u)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hs

namespace Switch
open Walsh

abbrev Gates (U V : Type) := V → Cube U → Bool

def chain (F : Gates U V) (g : Cube V → Bool) : Cube U → Bool :=
  fun z ↦ g (fun v ↦ F v z)

lemma compose_positive {D : Gates A U} {g : Cube U → Bool} (hg : PositiveQuery w g)
    (hd : ∀ u, FullQuery k (D u)) : PositiveQuery (w*k) (chain D g) :=
  fun x hx ↦ (hg _ hx).substitute (fun u ↦ hd u x)

variable [Fintype A] [DecidableEq A] {d R : ℕ} {e : ℝ}

def power (f : Cube A → Bool) (d : ℕ) := tail (fun x ↦ yes (f x)) d

def Spectral (A : Type) [Fintype A] [DecidableEq A] (k d : ℕ) (e : ℝ)
    (g : Cube U → Bool) : Prop :=
  ∀ D : Gates A U, (∀ u, FullQuery k (D u)) → power (chain D g) d ≤ e

variable [Fintype V] {g : Cube V → Bool}

lemma restricted_power (hg : Spectral A k d e g) (he : 0 ≤ e)
    (Q : Gates A V) (ρ : Partial A) :
    power (pin ρ (chain Q g)) d ≤ e + ∑ v, yes (difficult k (Q v) ρ) := by
  have hn : ∀ v, 0 ≤ yes (difficult k (Q v) ρ) := fun _ ↦ (yes_range _).1
  by_cases h : ∀ v, FullQuery k (pin ρ (Q v))
  · exact (hg (fun v ↦ pin ρ (Q v)) h).trans
      (le_add_of_nonneg_right (sum_nonneg fun v _ ↦ hn v))
  obtain ⟨v,hv⟩ := not_forall.mp h
  refine le_trans (tail_le (fun _ ↦ yes_bool _) _) (le_add_of_nonneg_of_le he ?_)
  have hx := single_le_sum (f := fun v ↦ yes (difficult k (Q v) ρ)) (fun v _ ↦ hn v)
    (mem_univ v)
  rw [(difficult_iff _ _ _).mpr hv, yes_true] at hx
  exact hx

theorem remove_layer (hg : Spectral A k d e g) (he : 0 ≤ e)
    {Q : Gates A V} (hq : ∀ v, PositiveQuery k (Q v)) (hr : price k ≤ R) :
    power (chain Q g) ((2*R+1)*d) ≤
      (2*(R:ℝ)+1) * (e + Fintype.card V * (1 / (2:ℝ)^k)) := by
  let z (b : Color R) (c : A → Color R) (y : Cube A) :=
    power (pin (sample b c y) (chain Q g)) d
  have hb (b : Color R) :
      (𝔼 c, 𝔼 y, z b c y) ≤ e + Fintype.card V * (1/(2:ℝ)^k) := by
    have h := expect_le_expect (s := univ) (fun c _ ↦
      expect_le_expect (s := univ) (fun y _ ↦ restricted_power hg he Q (sample b c y)))
    refine h.trans ?_
    simp only [expect_add_distrib,Fintype.expect_const,expect_sum_comm]
    apply add_le_add le_rfl
    have hh := sum_le_card_nsmul univ _ (1/(2:ℝ)^k) (fun v _ ↦ switching (hq v) hr b)
    simpa only [card_univ,nsmul_eq_mul] using hh
  calc
    _ = 𝔼 _c : A → Color R, power (chain Q g) ((2*R+1)*d) := Fintype.expect_const _ |>.symm
    _ ≤ 𝔼 c, ∑ b, 𝔼 y, z b c y :=
      expect_le_expect fun c _ ↦ bucket_bound c (fun x ↦ yes (chain Q g x)) d
    _ ≤ _ := by
      rw [expect_sum_comm]
      have h := sum_le_card_nsmul univ _ _ (fun b _ ↦ hb b)
      simpa only [card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
        Nat.cast_mul,Nat.cast_ofNat] using h

end Switch
end
end TruthMines.Results.BooleanOracle
