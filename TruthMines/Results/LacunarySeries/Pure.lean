module

public import TruthMines.Results.LacunarySeries.Statement
public import TruthMines.Results.LacunarySeries.PrefixGerm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Algebraic independence from independence of the prefix records

Here each power class of algebraic points is represented by one point,
which can occur arbitrarily often. A polynomial relation of least degree
yields an affine relation between records at an exposed point. The support
sequences need not have common terms or common gap ratios.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real MvPolynomial
open scoped Classical Topology

variable {K ι : Type} [Field K] [NumberField K] {S : Marks K}
  {σ : K →+* ℂ} {G : Filter ℝ}

/-- Adjoin a constant coordinate to a family. -/
def withOne (y : ι → Records G) (i : Option ι) : Records G := i.elim 1 y

theorem linear_restrict {κ : Type} {y : ι → Records G}
    (h : LinearIndependent PeriodComplex (withOne y)) {g : κ → ι} (hg : Function.Injective g) :
    LinearIndependent PeriodComplex (withOne (y ∘ g)) := by
  unfold withOne at h ⊢
  simpa only [Function.comp_def, Option.elim_map] using
    h.comp (Option.map g) (Option.map_injective hg)

variable {α : ι → K} {u : ι → ℕ → ℕ} {ρ : ι → ℝ} {z : ι → ℂ}

theorem exposed_index [Finite ι] [Nonempty ι]
    (hα : ∀ i, Supported S (α i)) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hs : ∀ i j, SameRay (σ (α i)) (σ (α j)) → σ (α i) = σ (α j)) :
    ∃ (j : ι) (F : (S → ℝ) →L[ℝ] ℝ) (C : ℝ), F (vector S (α j)) = 0 ∧ 0 ≤ C ∧
      ∀ i, α i ≠ α j → ‖vector S (α i)‖ ≤ C * F (vector S (α i)) := by
  let T := Set.range α
  have : Finite T := Set.finite_range α
  have : Nonempty T := (Set.range_nonempty α).to_subtype
  have hS (i : T) : Supported S i.val := by
    obtain ⟨j,hj⟩ := i.property
    rw [← hj]
    exact hα j
  have h' (i : T) : ‖σ i.val‖ < 1 := by
    obtain ⟨j,hj⟩ := i.property
    rw [← hj]
    exact h j
  have hsep : Separate (fun i : T => i.val) := by
    intro i j hij a b ha hb he
    obtain ⟨k,hk⟩ := i.property
    obtain ⟨l,hl⟩ := j.property
    apply hij
    apply Subtype.ext
    apply σ.injective
    rw [← hk,← hl]
    exact hs k l ⟨a,b,ha,hb,by rw [hk,hl,← map_pow,← map_pow,he]⟩
  obtain ⟨t,F,hF,hf⟩ := exposed σ hS h' hsep
  obtain ⟨C,hC,hcone⟩ := cone_constant hf
  obtain ⟨j,hj⟩ := t.property
  refine ⟨j,F,C,by rw [hj,hF],hC,?_⟩
  intro i hi
  exact hcone (Set.rangeFactorization α i) fun he => hi ((congrArg Subtype.val he).trans hj.symm)

theorem affine_zero [Fintype ι] {b : ι → Records G}
    (hl : LinearIndependent PeriodComplex (withOne b))
    {c : ι → PeriodComplex} {w : PeriodComplex} (hw : ∑ i, c i • b i = w • (1 : Records G))
    (i : ι) : c i = 0 := by
  let a (j : Option ι) := j.elim (-w) c
  have hz : ∑ j, a j • withOne b j = 0 := by
    rw [Fintype.sum_option]
    simp only [a, withOne, Option.elim, neg_smul, neg_add_eq_zero,hw]
  exact Fintype.linearIndependent_iff.mp hl a hz (some i)

theorem no_least_relation [Fintype ι] [Nonempty ι] (σ : K →+* ℂ)
    (hα : ∀ i, α i ≠ 0) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hs : ∀ i j, SameRay (σ (α i)) (σ (α j)) → σ (α i) = σ (α j))
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hG : G ≤ atTop) (ha : ∀ i, Avoids G (σ (α i)) (u i))
    (hl : LinearIndependent PeriodComplex (withOne (fun i => pureRecord G (σ (α i)) (u i))))
    {p : MvPolynomial ι PeriodComplex}
    (hp : LeastRelation (fun i => gapValue (σ (α i)) (u i)) p) (hv : ∀ i, i ∈ p.vars) : False := by
  obtain ⟨S,hS⟩ := exists_marks hα
  obtain ⟨j,F,C,hF,hC,hcone⟩ := exposed_index hS h hs
  obtain ⟨d,hd,hj⟩ := (mem_vars_iff_mem_support j).mp (hv j)
  obtain ⟨m,hm,_⟩ := partial_witness hd hj
  let I := {i // α i = α j}
  let c (i : I) := (pderiv i.val p).coeff m
  have hb := balanced_of_exposed hu hS h hp j hF hC hcone m
  have hav (i : I) : Avoids G (σ (α j)) (u i) := by
    simpa only [i.property] using ha i
  obtain ⟨w,hw⟩ := hb.records (fun i => hu i)
    ((map_ne_zero_iff σ σ.injective).mpr (hα j)) (h j) (point_mem _ _) hG hav
  have hl' := linear_restrict hl (g := fun i : I => i.val) Subtype.val_injective
  have he : ∑ i : I, c i • pureRecord G (σ (α i)) (u i) = w • (1 : Records G) := by
    rw [← hw]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [i.property]
  exact (mem_support_iff.mp hm) (affine_zero hl' he ⟨j,rfl⟩)

theorem finite_field_of_algebraic [Finite ι] (hz : ∀ i, IsAlgebraic ℚ (z i)) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∀ i, z i ∈ K := by
  let F := IntermediateField.adjoin ℚ (Set.range z)
  have : Finite (Set.range z) := Set.finite_range z
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (hz i).isIntegral)
  exact ⟨F, ⟨⟩, fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

theorem algebraicIndependent_of_linear (hz : ∀ i, IsAlgebraic ℚ (z i)) (hne : ∀ i, z i ≠ 0)
    (h : ∀ i, ‖z i‖ < 1) (hs : ∀ i j, SameRay (z i) (z j) → z i = z j)
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hG : G ≤ atTop) (ha : ∀ i, Avoids G (z i) (u i))
    (hl : LinearIndependent PeriodComplex (withOne (fun i => pureRecord G (z i) (u i)))) :
    AlgebraicIndependent PeriodComplex (fun i => gapValue (z i) (u i)) := by
  by_contra hbad
  obtain ⟨p,hp⟩ := exists_least_relation hbad
  obtain ⟨hn,q,hq,hv⟩ := hp.restrict
  have : Nonempty p.vars := hn.to_subtype
  obtain ⟨F,hF,hzF⟩ := finite_field_of_algebraic (fun i : p.vars => hz i)
  let α (i : p.vars) : F := ⟨z i,hzF i⟩
  exact no_least_relation (α := α) F.val.toRingHom (fun i he => hne i (congrArg Subtype.val he))
    (fun i => h i) (fun i j => hs i j) (fun i => hu i) hG (fun i => ha i)
    (linear_restrict hl Subtype.val_injective) hq hv

end TruthMines.LacunarySeries
