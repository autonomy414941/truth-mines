module

public import TruthMines.DigitFields.Tables

/-!
# Products of digit tables before division

All shifts are powers of the same inverse base. The table may depend
on the precision and dilation, but its shape and height bound may not.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable {A B : Type} {s : A → ℕ → ℚ} {t : B → ℕ → ℚ} {S : Submonoid (ℕ → ℚ)}

private theorem shift_le (h : ∀ i, ∃ j, t j = s i) : shiftedBy S s ≤ shiftedBy S t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,u,hu,rfl⟩
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact mem_shiftedBy t j hu

private theorem shift_mul {x y : ℕ → ℚ} (h : x ∈ shiftedBy S s) (h' : y ∈ shiftedBy S t) :
    x*y ∈ shiftedBy S (pairs s t) := by
  let V := shiftedBy S (pairs s t)
  change x*y ∈ V
  induction h using Submodule.span_induction with
  | zero => rw [zero_mul]; exact V.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact V.add_mem h₁ h₂
  | smul a _ _ h => rw [smul_mul_assoc]; exact V.smul_mem a h
  | mem _ h =>
    obtain ⟨i,u,hu,rfl⟩ := h
    induction h' using Submodule.span_induction with
    | zero => rw [mul_zero]; exact V.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact V.add_mem h₁ h₂
    | smul a _ _ h => rw [mul_smul_comm]; exact V.smul_mem a h
    | mem _ h =>
      obtain ⟨j,v,hv,rfl⟩ := h
      rw [mul_mul_mul_comm]
      exact mem_shiftedBy (pairs s t) (i,j) (S.mul_mem hu hv)

def Reading [Sampling] (a : ℕ) (A : Type) (K : ℝ) (x : Limit) (r : ℝ) :=
  ∃ (s : A → ℕ → ℚ) (q : ℕ → ℚ), Stock s K ∧ Moderate q ∧
    q ∈ shiftedBy (powers (a:ℚ)⁻¹) s ∧ Small r (x-value q)

def Raw [σ : Sampling] (a : ℕ) (x : Limit) :=
  ∃ (A : Type) (_ : Fintype A) (K : ℝ), 0 < K ∧
    ∀ {τ : Sampling} {D : ℝ} (f : Dilation σ τ D) (r : ℝ), @Reading τ a A K (f.hom x) r

variable [σ : Sampling] {x y : Limit} {a : ℕ}

theorem Raw.add (h : Raw a x) (h' : Raw a y) : Raw a (x+y) := by
  obtain ⟨A,iA,K,hK,h⟩ := h
  obtain ⟨B,iB,N,hN,h'⟩ := h'
  refine ⟨A ⊕ B,inferInstance,K+N,add_pos hK hN,?_⟩
  intro τ D f r
  obtain ⟨s,u,hs,hu,hu',heu⟩ := h f r
  obtain ⟨t,v,ht,hv,hv',hev⟩ := h' f r
  refine ⟨_,u+v,hs.sum ht hK hN,hu.add hv,Submodule.add_mem _ ?_ ?_,?_⟩
  · exact shift_le (s := s) (t := Sum.elim s t) (S := powers (a:ℚ)⁻¹) (fun i => ⟨.inl i,rfl⟩) hu'
  · exact shift_le (s := t) (t := Sum.elim s t) (S := powers (a:ℚ)⁻¹) (fun j => ⟨.inr j,rfl⟩) hv'
  rw [map_add,value_add hu hv,add_sub_add_comm]
  exact heu.add hev

theorem Raw.mul (h : Raw a x) (h' : Raw a y) : Raw a (x*y) := by
  obtain ⟨A,iA,K,hK,h⟩ := h
  obtain ⟨B,iB,N,hN,h'⟩ := h'
  refine ⟨A × B,inferInstance,K+N,add_pos hK hN,?_⟩
  intro τ D f r
  obtain ⟨c,d,hcd⟩ := product_precision (f.hom x) (f.hom y) r
  obtain ⟨s,u,hs,hu,hu',heu⟩ := h f c
  obtain ⟨t,v,ht,hv,hv',hev⟩ := h' f d
  refine ⟨_,u*v,hs.prod ht,hu.mul hv,shift_mul hu' hv',?_⟩
  rw [map_mul,value_mul hu hv]
  exact hcd _ _ heu hev

theorem Raw.light {u : ℕ → ℚ} (h : Light u) : Raw a (value u) := by
  have hm := h.moderate
  refine ⟨Unit,inferInstance,1,one_pos,?_⟩
  intro τ D f r
  let t (_ : Unit) := u ∘ f.index
  refine ⟨t,u ∘ f.index,fun _ => f.light h 1 one_pos,f.moderate hm,?_,?_⟩
  · simpa only [mul_one,t] using mem_shiftedBy t () (@powers ℚ _ _ τ (a:ℚ)⁻¹).one_mem
  rw [f.hom_value hm,sub_self]
  exact Small.zero _

theorem Raw.rat (u : ℚ) : Raw a (u:Limit) := by
  rw [← value_const]
  refine Raw.light fun ε hε => ?_
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (height u/ε))] with n hn
  exact (div_le_iff₀' hε).mp hn

theorem Raw.power {u : ℕ → ℚ} (h : u ∈ powers (a:ℚ)⁻¹) : Raw a (value u) := by
  refine ⟨Unit,inferInstance,1,one_pos,?_⟩
  intro τ D f r
  let t (_ : Unit) : ℕ → ℚ := 1
  refine ⟨t,u ∘ f.index,?_,f.moderate h.1.1,?_,?_⟩
  · intro i
    filter_upwards with n
    change height (1:ℚ) ≤ _
    rw [height_one]
    positivity
  · simpa only [one_mul,t] using mem_shiftedBy t () (f.power h)
  rw [f.hom_value h.1.1,sub_self]
  exact Small.zero _

end TruthMines.DigitFields
