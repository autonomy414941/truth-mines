module

public import TruthMines.DigitFields.Tables

/-!
# Support in a cone at every dilation

At the top real rate U, the allowable second rates form an interval
[L,H]. Below U the interval widens linearly. Dilate this region while
keeping the number and heights of the rational blocks bounded.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

def Cone (C U L H u v : ℝ) : Prop :=
  u ≤ U ∧ L - C*(U-u) ≤ v ∧ v ≤ H + C*(U-u)

def Approx [Sampling] (A : Type) [Fintype A] (K : ℝ) (w : Place ℚ)
    (P : ℝ → ℝ → Prop) (x : Limit) (r : ℝ) :=
  ∃ (s : A → ℕ → ℚ) (y : Limit), Stock s K ∧ Printed s w P y ∧ Small r (x-y)

def Good [σ : Sampling] (w : Place ℚ) (C : ℝ) (x : Limit) (U L H : ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (K : ℝ), 0 < K ∧
    ∀ {τ : Sampling} {D : ℝ} (f : Dilation σ τ D) (r : ℝ),
      @Approx τ A _ K w (Cone C (D*U) (D*L) (D*H)) (f.hom x) r

variable [σ : Sampling] {x y : Limit} {w : Place ℚ} {C U L H V L' H' : ℝ}

theorem Good.widen (h : Good w C x U L H) (hl : L' ≤ L) (hh : H ≤ H') :
    Good w C x U L' H' := by
  obtain ⟨A,iA,K,hK,h⟩ := h
  refine ⟨A,iA,K,hK,?_⟩
  intro τ D f r
  obtain ⟨s,u,hs,⟨a,ha,he⟩,hu⟩ := h f r
  refine ⟨s,u,hs,⟨a,fun i => (ha i).mono ?_,he⟩,hu⟩
  rintro a b ⟨h₁,h₂,h₃⟩
  exact ⟨h₁,(sub_le_sub_right (mul_le_mul_of_nonneg_left hl f.pos.le) _).trans h₂,
    h₃.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh f.pos.le) _)⟩

theorem Good.add (h : Good w C x U L H) (h' : Good w C y U L H) :
    Good w C (x+y) U L H := by
  obtain ⟨A,iA,K,hK,h⟩ := h
  obtain ⟨B,iB,N,hN,h'⟩ := h'
  refine ⟨A ⊕ B,inferInstance,K+N,add_pos hK hN,?_⟩
  intro τ D f r
  obtain ⟨s,u,hs,hu,heu⟩ := h f r
  obtain ⟨t,v,ht,hv,hev⟩ := h' f r
  refine ⟨_,u+v,hs.sum ht hK hN,Written.add (left_table hu t) (right_table s hv),?_⟩
  rw [map_add,add_sub_add_comm]
  exact heu.add hev

theorem Good.mul (h : Good w C x U L H) (h' : Good w C y V L' H') :
    Good w C (x*y) (U+V) (L+L') (H+H') := by
  obtain ⟨A,iA,K,hK,h⟩ := h
  obtain ⟨B,iB,N,hN,h'⟩ := h'
  refine ⟨A × B,inferInstance,K+N,add_pos hK hN,?_⟩
  intro τ D f r
  obtain ⟨c,d,hcd⟩ := product_precision (f.hom x) (f.hom y) r
  obtain ⟨s,u,hs,hu,heu⟩ := h f c
  obtain ⟨t,v,ht,hv,hev⟩ := h' f d
  rw [map_mul]
  refine ⟨_,u*v,hs.prod ht,product_table (hs.moderate hK) (ht.moderate hN) hu hv ?_,
    hcd u v heu hev⟩
  rintro a b c d ⟨ha,hb,hb'⟩ ⟨hc,hd,hd'⟩
  exact ⟨by linarith,by linarith,by linarith⟩

end TruthMines.DigitFields
