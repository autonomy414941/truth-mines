module

public import TruthMines.Results.PairedPartitions.Heisenberg
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {V : Type} [Fintype V]

/-- A self-adjoint real endomorphism has range complementary to its
kernel. We only need the elementary dimension argument. -/
lemma reach (D : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (hs : ∀ f g, ip (D f) g = ip f (D g))
    (x : V → ℝ) (h : ∀ k, D k = 0 → ip x k = 0) : ∃ y, D y = x := by
  have hi : D.range ⊓ D.ker = ⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨⟨y, rfl⟩, hk⟩ := hv
    change D (D y) = 0 at hk
    exact ip_vanish (by rw [hs, hk, ip_zeroR])
  have ht : D.range ⊔ D.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hr := Submodule.finrank_sup_add_finrank_inf_eq D.range D.ker
    rw [hi, finrank_bot, add_zero, D.finrank_range_add_finrank_ker] at hr
    exact hr
  obtain ⟨_, ⟨y, rfl⟩, k, hk, he⟩ := Submodule.mem_sup.mp
    (show x ∈ D.range ⊔ D.ker by rw [ht]; exact Submodule.mem_top)
  have hh := h k hk
  change D k = 0 at hk
  rw [← he, ip_addL, hs, hk, ip_zeroR, zero_add] at hh
  exact ⟨y, by rw [← he, ip_vanish hh, add_zero]⟩

/-- Three actions with pairwise central commutators. -/
structure Triangle (X Y Z : Cycle V) : Prop where
  xy : ∃ A, Heis X Y A
  yz : ∃ A, Heis Y Z A
  zx : ∃ A, Heis Z X A

namespace Triangle

variable (X Y Z : Cycle V)

def lap : (V → ℝ) →ₗ[ℝ] (V → ℝ) := X.err + Y.err + Z.err

omit [Fintype V] in
lemma lap_apply (f : V → ℝ) : lap X Y Z f = X.err f + Y.err f + Z.err f := rfl

lemma symm (f g : V → ℝ) : ip (lap X Y Z f) g = ip f (lap X Y Z g) := by
  simp only [lap_apply, ip_addL, ip_addR, Cycle.err_symm]

lemma energy (f : V → ℝ) : ip f (lap X Y Z f) = ip (X.err f) (X.err f) +
    ip (Y.err f) (Y.err f) + ip (Z.err f) (Z.err f) := by
  simp only [lap_apply, ip_addR, Cycle.err_norm]

lemma positive (f : V → ℝ) : 0 ≤ ip f (lap X Y Z f) := by
  rw [energy]
  exact add_nonneg (add_nonneg (ip_nonneg _) (ip_nonneg _)) (ip_nonneg _)

lemma kernel {k : V → ℝ} (hk : lap X Y Z k = 0) :
    X.av k = k ∧ Y.av k = k ∧ Z.av k = k := by
  have he := energy X Y Z k
  rw [hk, ip_zeroR] at he
  have i₁ := ip_nonneg (X.err k)
  have i₂ := ip_nonneg (Y.err k)
  have i₃ := ip_nonneg (Z.err k)
  have hX : X.err k = 0 := ip_vanish (by linarith only [he, i₁, i₂, i₃])
  have hY : Y.err k = 0 := ip_vanish (by linarith only [he, i₁, i₂, i₃])
  have hZ : Z.err k = 0 := ip_vanish (by linarith only [he, i₁, i₂, i₃])
  exact ⟨(sub_eq_zero.mp hX).symm, (sub_eq_zero.mp hY).symm, (sub_eq_zero.mp hZ).symm⟩

variable {X Y Z} (h : Triangle X Y Z)
include h

lemma squared (f : V → ℝ) :
    1/10 * ip f (lap X Y Z f) ≤ ip (lap X Y Z f) (lap X Y Z f) := by
  obtain ⟨_, hx⟩ := h.xy
  obtain ⟨_, hy⟩ := h.yz
  obtain ⟨_, hz⟩ := h.zx
  have i := hx.pair f
  have j := hy.pair f
  have k := hz.pair f
  simp only [lap_apply, ip_addL, ip_addR, Cycle.err_norm] at i j k ⊢
  linarith only [i, j, k]

/-- Complete the square on the range, with no diagonalization. -/
lemma lower (x : V → ℝ) (hx : ∀ k, lap X Y Z k = 0 → ip x k = 0) :
    1/10 * ip x x ≤ ip x (lap X Y Z x) := by
  obtain ⟨y, he⟩ := reach (lap X Y Z) (symm X Y Z) x hx
  have hi := h.squared y
  rw [he] at hi
  have hp := positive X Y Z (x - (1/10 : ℝ) • y)
  rw [map_sub, map_smul, he, ip_subL, ip_subR, ip_smulL, ip_subR,
    ip_smulR, ip_smulR, ← symm X Y Z y x, he] at hp
  linarith only [hi, hp]

lemma upper (x : V → ℝ) (hx : ∀ k, lap X Y Z k = 0 → ip x k = 0) :
    10 * (ip (X.av x) (X.av x) + ip (Y.av x) (Y.av x) + ip (Z.av x) (Z.av x)) ≤
      29 * ip x x := by
  have hi := h.lower x hx
  simp only [lap_apply, Cycle.err_apply, ip_addR, ip_subR] at hi
  simp only [Cycle.av_norm]
  linarith only [hi]

omit h in
lemma cross_aux (A : Cycle V) (f g : V → ℝ) :
    2 * |ip f (A.av g)| ≤ ip (A.av f) (A.av f) + ip (A.av g) (A.av g) := by
  have hp := ip_square (A.av f) (A.av g) (-1)
  have hm := ip_square (A.av f) (A.av g) 1
  rw [A.av_symm f (A.av g), A.av_av] at hp hm
  rcases le_total (ip f (A.av g)) 0 with he|he
  · rw [abs_of_nonpos he]; linarith only [hp]
  · rw [abs_of_nonneg he]; linarith only [hm]

lemma cross (f g : V → ℝ)
    (hf : ∀ k, lap X Y Z k = 0 → ip f k = 0) (hg : ∀ k, lap X Y Z k = 0 → ip g k = 0) :
    20 * |ip f (X.av g) + ip f (Y.av g) + ip f (Z.av g)| ≤ 29 * (ip f f + ip g g) := by
  have hp := abs_add_le (ip f (X.av g)) (ip f (Y.av g))
  have hq := abs_add_le (ip f (X.av g) + ip f (Y.av g)) (ip f (Z.av g))
  linarith only [hp, hq, h.upper f hf, h.upper g hg, cross_aux X f g,
    cross_aux Y f g, cross_aux Z f g]

end Triangle

end TruthMines.Results.PairedPartitions
