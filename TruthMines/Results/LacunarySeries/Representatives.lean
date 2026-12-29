module

public import TruthMines.Results.LacunarySeries.Statement
public import TruthMines.Results.LacunarySeries.Pure

/-!
# Representatives of positive-power classes

Choose one algebraic point in the punctured open disk for each class.
Consider the vector space of records spanned by the constant and pure
series at those representatives. A basis of records extending the
constant gives algebraically independent complex values.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {z : ℂ} {G : Filter ℝ}

/-- The algebraic points in the punctured open unit disk. -/
theorem SameRay.symm {x y : ℂ} : SameRay x y → SameRay y x := by
  rintro ⟨a,b,ha,hb,he⟩
  exact ⟨b,a,hb,ha,he.symm⟩

theorem SameRay.trans {x y z : ℂ} : SameRay x y → SameRay y z → SameRay x z := by
  rintro ⟨a,b,ha,hb,he⟩ ⟨c,d,hc,hd,hf⟩
  refine ⟨a*c,d*b,mul_pos ha hc,mul_pos hd hb,?_⟩
  rw [pow_mul,he,← pow_mul,mul_comm b c,pow_mul,hf,← pow_mul]

def powerClasses : Setoid points where
  r x y := SameRay x y
  iseqv := ⟨fun _ => ⟨1,1,one_pos,one_pos,rfl⟩, SameRay.symm, SameRay.trans⟩

def representatives : Set ℂ :=
  Set.range fun q : Quotient powerClasses => q.out.val

theorem representatives_subset : representatives ⊆ points := by
  rintro _ ⟨q,rfl⟩
  exact q.out.property

theorem representative_exists (hz : z ∈ points) :
    ∃ β ∈ representatives, SameRay z β := by
  let x : points := ⟨z,hz⟩
  let q := Quotient.mk powerClasses x
  exact ⟨q.out,⟨q,rfl⟩,Quotient.exact (s := powerClasses) (a := x) q.out_eq.symm⟩

theorem representatives_unique {y : ℂ} (hz : z ∈ representatives)
    (hy : y ∈ representatives) (h : SameRay z y) : z = y := by
  obtain ⟨q,rfl⟩ := hz
  obtain ⟨r,rfl⟩ := hy
  have he : q = r := q.out_eq.symm.trans
    ((Quotient.sound (s := powerClasses) (a := q.out) (b := r.out) h).trans r.out_eq)
  rw [he]

def generators (G : Filter ℝ) : Set (Records G) :=
  {y | ∃ z ∈ representatives, ∃ (v : ℕ → ℕ) (q : ℝ),
    Hadamard v q ∧ Avoids G z v ∧ y = pureRecord G z v}

def recordSpace (G : Filter ℝ) : Submodule PeriodComplex (Records G) :=
  Submodule.span PeriodComplex (insert 1 (generators G))

theorem one_mem_recordSpace (G : Filter ℝ) : 1 ∈ recordSpace G :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem basis_from_generators (G : Filter ℝ) (S : Set (Records G)) :
    ∃ (J : Type) (b : J → Records G), (∀ j, b j ∈ S) ∧
      LinearIndependent PeriodComplex (withOne b) ∧
      Submodule.span PeriodComplex (insert 1 S) ≤ Submodule.span PeriodComplex (Set.range (withOne b)) := by
  let A := insert 1 S
  have he : LinearIndepOn PeriodComplex id ({1} : Set (Records G)) :=
    (linearIndepOn_singleton_iff _).mpr one_ne_zero
  obtain ⟨B,hB,h₁,hspan,hli⟩ := exists_linearIndepOn_id_extension he
    (show ({1} : Set (Records G)) ⊆ A from Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  let J := {x : B // x.val ≠ 1}
  let b (i : J) : Records G := i.val.val
  let f (i : Option J) : B := i.elim ⟨1,h₁ rfl⟩ Subtype.val
  have hf : Function.Injective f := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (j.property (congrArg Subtype.val h.symm)).elim
    · exact (i.property (congrArg Subtype.val h)).elim
    · exact congrArg some (Subtype.ext h)
  refine ⟨J,b,fun i => (hB i.val.property).resolve_left i.property, ?_, ?_⟩
  · have hli' : LinearIndependent PeriodComplex (fun x : B => x.val) := hli
    convert hli'.comp f hf using 1
    ext (_|i) <;> rfl
  · refine (Submodule.span_le.mpr hspan).trans (Submodule.span_mono ?_)
    intro x hx
    by_cases h : x = 1
    · exact ⟨none,h.symm⟩
    · exact ⟨some ⟨⟨x,hx⟩,h⟩,rfl⟩

theorem record_basis (hG : G ≤ atTop) :
    ∃ (J : Type) (b : J → Records G),
      AlgebraicIndependent PeriodComplex (fun i => (b i).1) ∧
      recordSpace G ≤ Submodule.span PeriodComplex (Set.range (withOne b)) := by
  obtain ⟨J,b,hb,hli,hspan⟩ := basis_from_generators G (generators G)
  refine ⟨J,b,?_,hspan⟩
  choose z hz u ρ hu ha he using hb
  have hp (i : J) := representatives_subset (hz i)
  rw [funext he] at hli ⊢
  simp only [pureRecord_fst]
  exact algebraicIndependent_of_linear (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun i => (hp i).2.2) (fun i j => representatives_unique (hz i) (hz j)) hu hG ha hli

end TruthMines.LacunarySeries
