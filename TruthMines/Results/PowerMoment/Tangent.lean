module

public import TruthMines.Results.PowerMoment.Descent

/-! # The tangent space splits into a base and independent blocks -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E β : Type} [Field E] [CharZero E]
  {ℓ m d : ℕ} {b : β → E} {x : Fin m → J → E} {a : J → E}

lemma Frame.tangent (h : Frame d b x a) (he : shared ℓ x a) (i : Fin m)
    (hz : x i 2 ≠ 0) {S : Submodule E Ω[E⁄ℚ]} (hb : space b ≤ S)
    (hx : ∀ t : Fin d, D ℚ E (x i (fstCoord t)) ∈ S) (k : J) :
    D ℚ E (x i k) ∈ S := by
  have h0 : D ℚ E (x i 0) ∈ S := hx ⟨0,by rcases h.dim with hd|hd <;> omega⟩
  have h1 : D ℚ E (x i 1) ∈ S := by
    rcases h.dim with hd|hd
    · have hh : space (extend b (x i 0)) ≤ S := by
        rw [space_extend,sup_le_iff,Submodule.span_singleton_le_iff_mem]
        exact ⟨hb,h0⟩
      exact hh (h.dep hd i)
    · exact hx ⟨1,by omega⟩
  have h2 : (x i 2)^(ℓ - 1) • D ℚ E (x i 2) ∈ S := by
    have hh := he.diff i
    rw [Fin.sum_univ_three,add_comm,← eq_sub_iff_add_eq] at hh
    rw [hh]
    exact S.sub_mem (S.sum_mem fun t _ => S.smul_mem _ (hb (h.anchor t)))
      (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1))
  fin_cases k
  · exact h0
  · exact h1
  have hv := S.smul_mem ((x i 2)^(ℓ - 1))⁻¹ h2
  rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hz),one_smul] at hv
  exact hv

def entries (b : β → E) (x : Fin m → J → E) (a : J → E) :=
  Set.range b ∪ Set.range (Function.uncurry x) ∪ Set.range a

def source (b : β → E) (x : Fin m → J → E) (a : J → E) :=
  IntermediateField.adjoin ℚ (entries b x a)

lemma Frame.basis (h : Frame d b x a) (he : shared ℓ x a) (hz : ∀ i k, x i k ≠ 0)
    (hg : source b x a = ⊤) : IsTranscendenceBasis ℚ (columns d b x) := by
  refine tb_iff_li_span.mpr ⟨h.free,?_⟩
  rw [← dSpan_range,eq_top_iff]
  have hs : dSpan ℚ (entries b x a) = ⊤ := by
    rw [← dSpan_adjoin,show IntermediateField.adjoin ℚ (entries b x a) = ⊤ from hg]
    exact dSpan_univ ℚ
  have hb : space b ≤ space (columns d b x) :=
    space_le.mpr fun t => in_space (columns d b x) (.inl t)
  rw [← hs,dSpan_le]
  rintro t ((⟨j,rfl⟩|⟨⟨i,k⟩,rfl⟩)|⟨k,rfl⟩)
  · exact hb (in_space b j)
  · exact h.tangent he i (hz i 2) hb (fun t => in_space (columns d b x) (.inr (i,t))) k
  · exact hb (h.anchor k)

structure System (ℓ d : ℕ) (b : β → E) (x : Fin m → J → E) (a : J → E)
    : Prop extends Frame d b x a where
  eq : shared ℓ x a
  nz : ∀ i k, x i k ≠ 0
  gen : source b x a = ⊤

lemma System.tb (s : System ℓ d b x a) : IsTranscendenceBasis ℚ (columns d b x) :=
  s.toFrame.basis s.eq s.nz s.gen

end PowerMoment
