module

public import TruthMines.Results.SymplecticOdd.Statement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V : Type} [AddCommGroup V] [Module ℝ V] {T : V →ₗ[ℝ] V}
  {E : Submodule ℝ V} {x y : V}

/-- On a space of real dimension at most four a fixed-free
order-three map admits at most two complex coordinate lines. -/
structure Turn (T : V →ₗ[ℝ] V) (E : Submodule ℝ V) : Prop where
  stable : ∀ v ∈ E, T v ∈ E
  sq : ∀ v ∈ E, T (T v) = -(v + T v)
  small : finrank ℝ E ≤ 4

def pair (T : V →ₗ[ℝ] V) (x : V) : Submodule ℝ V :=
  Submodule.span ℝ {T x,x}

lemma Turn.pair_le (h : Turn T E) (hx : x ∈ E) : pair T x ≤ E := by
  apply Submodule.span_le.mpr
  rintro _ (rfl|h')
  · exact h.stable x hx
  · exact (show _ = x from h').symm ▸ hx

lemma pair_self (T : V →ₗ[ℝ] V) (x : V) : x ∈ pair T x :=
  Submodule.subset_span (by simp)

lemma pair_image (T : V →ₗ[ℝ] V) (x : V) : T x ∈ pair T x :=
  Submodule.subset_span (by simp)

lemma Turn.pair_stable (h : Turn T E) (hx : x ∈ E) (hy : y ∈ pair T x) :
    T y ∈ pair T x := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [map_add,map_smul,map_smul,h.sq x hx]
  exact (pair T x).add_mem ((pair T x).smul_mem _
      ((pair T x).neg_mem ((pair T x).add_mem (pair_self T x) (pair_image T x))))
    ((pair T x).smul_mem _ (pair_image T x))

lemma Turn.pair_dim (h : Turn T E) (hx : x ∈ E) (h0 : x ≠ 0) :
    finrank ℝ (pair T x) = 2 := by
  have hi : LinearIndependent ℝ ![T x,x] := by
    refine linearIndependent_fin2.mpr ⟨h0,?_⟩
    intro a ha
    change a • x = T x at ha
    have hz : (a*a + a + 1) • x = 0 := by
      have e := h.sq x hx
      rw [← ha,map_smul,← ha] at e
      calc
        _ = a • a • x + (x + a • x) := by module
        _ = 0 := by rw [e,neg_add_cancel]
    exact (smul_ne_zero (show a*a+a+1 ≠ 0 by nlinarith [sq_nonneg (a+1/2)]) h0) hz
  have hd := finrank_span_eq_card hi
  have e : Set.range ![T x,x] = {T x,x} := by
    ext v
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  rw [e,Fintype.card_fin] at hd
  exact hd

variable [FiniteDimensional ℝ V]

lemma Turn.same (h : Turn T E) (hx : x ∈ E) (hy : y ∈ pair T x) (hn : y ≠ 0) :
    pair T y = pair T x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [pair] at hy
    contradiction
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro v (rfl|hv)
    · exact h.pair_stable hx hy
    · change v = y at hv
      exact hv.symm ▸ hy
  · rw [h.pair_dim hx hx0,h.pair_dim (h.pair_le hx hy) hn]

lemma Turn.generators (h : Turn T E) : ∃ b : Bool → V, (∀ i, b i ∈ E) ∧
    E ≤ Submodule.span ℝ (Set.range fun p : Bool × Bool => if p.2 then T (b p.1) else b p.1) := by
  obtain ⟨x,hx,hm⟩ : ∃ x ∈ E, x = 0 → E = ⊥ := by
    by_cases he : E = ⊥
    · exact ⟨0,E.zero_mem,fun _ => he⟩
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    exact ⟨x,hx,fun e => (h0 e).elim⟩
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ E, E ≤ pair T x ⊔ pair T y := by
    by_cases he : E ≤ pair T x
    · exact ⟨x,hx,he.trans le_sup_left⟩
    obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬(E : Set V) ⊆ pair T x from he)
    have h0 : x ≠ 0 := fun e => he (by rw [hm e]; exact bot_le)
    have hy0 : y ≠ 0 := fun e => hn (e.symm ▸ (pair T x).zero_mem)
    have hbot : pair T x ⊓ pair T y = ⊥ := by
      apply eq_bot_iff.mpr
      intro z hz
      change z = 0
      by_contra hz0
      have e := (h.same hy hz.2 hz0).symm.trans (h.same hx hz.1 hz0)
      exact hn (e ▸ pair_self T y)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (pair T x) (pair T y)
    rw [hbot,finrank_bot,add_zero,h.pair_dim hx h0,h.pair_dim hy hy0] at hd
    have ee := Submodule.eq_of_le_of_finrank_le (sup_le (h.pair_le hx) (h.pair_le hy))
      (h.small.trans hd.ge)
    exact ⟨y,hy,ee.ge⟩
  let b : Bool → V := fun a => if a then y else x
  refine ⟨b,by intro i; cases i; exact hx; exact hy,hxy.trans ?_⟩
  have hpair (i : Bool) : pair T (b i) ≤
      Submodule.span ℝ (Set.range fun p : Bool × Bool => if p.2 then T (b p.1) else b p.1) := by
    apply Submodule.span_mono
    rintro v (rfl|hv)
    · exact ⟨(i,true),rfl⟩
    · exact ⟨(i,false),(show v = b i from hv).symm⟩
  exact sup_le (hpair false) (hpair true)

end TruthMines.Results.SymplecticOdd
