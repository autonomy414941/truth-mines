module

public import TruthMines.Results.PowerMoment.Tangent

/-! # Partial derivatives along independent diagonal fibers -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E β : Type} [Field E] [CharZero E]
  {ℓ m d : ℕ} {b : β → E} {x : Fin m → J → E} {a : J → E}

namespace System

variable (s : System ℓ d b x a)

def row (i : Fin m) (t : Fin d) : Ω[E⁄ℚ] →ₗ[E] E :=
  (kaehlerBasis s.tb).coord (.inr (i,t))

lemma row_basis (i : Fin m) (t : Fin d) (j : Idx β m d) :
    s.row i t (D ℚ E (columns d b x j)) =
      if j = .inr (i,t) then 1 else 0 := by
  rw [← kaehlerBasis_apply s.tb]
  exact (kaehlerBasis s.tb).repr_self_apply j (.inr (i,t))

lemma kills (i : Fin m) (t : Fin d) : space b ≤ LinearMap.ker (s.row i t) := by
  rw [space_le]
  intro j
  rw [LinearMap.mem_ker]
  exact (s.row_basis i t (.inl j)).trans (ite_eq_right (by simp))

lemma row_anchor (i : Fin m) (t : Fin d) (k) : s.row i t (D ℚ E (a k)) = 0 :=
  s.kills i t (s.anchor k)

lemma off (i j : Fin m) (h : j ≠ i) (t : Fin d) (k) :
    s.row i t (D ℚ E (x j k)) = 0 := by
  apply LinearMap.mem_ker.mp
  apply s.tangent s.eq j (s.nz j 2) (s.kills i t) _ k
  intro u
  rw [LinearMap.mem_ker]
  exact (s.row_basis i t (.inr (j,u))).trans (ite_eq_right (by simp [h]))

def deriv (i : Fin m) (t : Fin d) (k : J) := s.row i t (D ℚ E (x i k))

lemma initial (i : Fin m) (t u : Fin d) :
    s.deriv i t (fstCoord u) = if u = t then 1 else 0 := by
  unfold deriv
  exact (s.row_basis i t (.inr (i,u))).trans (by simp)

lemma linear (i : Fin m) (t : Fin d) : ∑ k, s.deriv i t k * x i k ^(ℓ - 1) = 0 := by
  have he := congrArg (s.row i t) (s.eq.diff i)
  simpa only [map_sum,map_smul,smul_eq_mul,deriv,s.row_anchor,mul_zero,zero_mul,
    sum_const_zero,mul_comm] using he

lemma nonzero (s : System ℓ 1 b x a) (i : Fin m) (k : J) : s.deriv i 0 k ≠ 0 := by
  have hb : space b ≤ space (extend b (x i 0)) := by rw [space_extend]; exact le_sup_left
  have hm := s.tangent s.eq i (s.nz i 2) hb
    (by intro t; fin_cases t; exact in_space (extend b (x i 0)) none) k
  rw [space_extend,Submodule.mem_sup] at hm
  obtain ⟨y,hy,z,hz,he⟩ := hm
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have h0 : s.deriv i 0 0 = 1 := s.initial i 0 0 |>.trans (ite_eq_left rfl)
  have hc : c = s.deriv i 0 k := by
    have hh := congrArg (s.row i 0) he
    rw [map_add,show s.row i 0 y = 0 from s.kills i 0 hy,zero_add,map_smul,
      show s.row i 0 (D ℚ E (x i 0)) = 1 from h0,smul_eq_mul,mul_one] at hh
    exact hh
  intro h
  rw [hc,h,zero_smul,add_zero] at he
  exact s.fresh rfl i k (he ▸ hy)

end System

end PowerMoment
