module

public import TruthMines.Results.IsingGap.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relate the endpoint estimates to the affine variation of the
Dirichlet form along a single bond. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def bond (i j : V) := spin i * spin j

variable {J : Bonds V} {f : Obs V}

theorem endpoint_identity (hJ : Ferromagnetic J) (f : Obs V) {i j : V} (hne : i ≠ j) :
    pairing J (bond i j * update J i f) (residual J i f) = response J f i j := by
  let G := spin j * (variance J i * diff i f)
  let A := update J i f
  let H := A * spin j * bias J i * diff i f
  have hg (x : State V) : G (flipAt i x) = G x := by
    simp [G, variance, spin_other hne, hJ.bias_flip]
  have ha (x : State V) : H (flipAt i x) = H x := by
    simp [H, A, update_flip hJ, spin_other hne, hJ.bias_flip]
  have he : pairing J f G = pairing J A G := by
    have hh := residual_orthogonal hJ i f G hg
    rw [pairing_comm, residual, sub_pair] at hh
    exact sub_eq_zero.mp hh
  have hh := residual_orthogonal hJ i (spin i) H ha
  change pairing J (bond i j * A) (residual J i f) = pairing J f G
  rw [he, ← sub_zero (pairing J A G), ← hh, pairing, pairing, pairing, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [H, G, bond, variance, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, residual_apply,
    diff_self]
  linarith [congrArg (fun z => z * gibbs J x * A x * spin j x * diff i f x) (spin_sq i x)]

theorem bond_identity (hJ : Ferromagnetic J) (hf : Slow J f) {i j : V} (hne : i ≠ j) :
    (∑ k, pairing J (bond i j * residual J k f) (residual J k f)) =
      gap J * pairing J (bond i j * f) f - (response J f i j + response J f j i) := by
  have he (k : V) : pairing J (bond i j * update J k f) (residual J k f) =
      (if k = i then response J f i j else 0) + (if k = j then response J f j i else 0) := by
    by_cases h : k = i
    · subst k; rw [endpoint_identity hJ f hne]; simp [hne]
    by_cases h' : k = j
    · subst k
      rw [show bond i j = bond j i from mul_comm _ _, endpoint_identity hJ f (Ne.symm hne)]
      simp [h]
    simp only [h, h', ↓reduceIte, add_zero]
    apply residual_orthogonal hJ
    intro x
    simp [bond, update_flip hJ, spin_other h, spin_other h']
  have hh : ∑ k, pairing J (bond i j * update J k f) (residual J k f) =
      response J f i j + response J f j i := by
    simp [he, sum_add_distrib]
  have hb : ∑ k, pairing J (bond i j * f) (residual J k f) = gap J * pairing J (bond i j * f) f := by
    rw [← pair_sum, ← generator, hf.eigen, pair_scale]
  rw [← hh, ← hb, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [← sub_pair, ← mul_sub]
  rfl

end TruthMines.Results.IsingGap
