module

public import TruthMines.LacunarySeries.Directions
public import TruthMines.LacunarySeries.Rays
public import TruthMines.LacunarySeries.Transfer

/-!
# Algebraic independence of lacunary values and their Euler derivatives

The bases need only be inequivalent in pairs under taking positive
powers. Their exponent sequences, gap ratios and coefficients may be
unrelated. The coefficient field of the independence conclusion is the
field of iterated algebraic curve periods.
-/

public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {K ι : Type} [Field K] [NumberField K]
  {σ : K →+* ℂ} {α : ι → K} {u : ι → ℕ → ℕ} {c : ι → ℕ → K} {ρ : ι → ℝ}

private theorem cone_constant [Finite ι] {S : Marks K} {i : ι}
    {F : (S → ℝ) →L[ℝ] ℝ} (hf : ∀ j, j ≠ i → 0 < F (vector S (α j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, j ≠ i → ‖vector S (α j)‖ ≤ C * F (vector S (α j)) := by
  obtain ⟨C,hC⟩ := (Set.finite_range
    fun j => ‖vector S (α j)‖ / F (vector S (α j))).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun j hj => (div_le_iff₀ (hf j hj)).mp
    ((hC (Set.mem_range_self j)).trans (le_max_left _ _))⟩

private theorem independent_exposed [Finite ι] {S : Marks K} {i : ι}
    (hu : ∀ j, Hadamard (u j) (ρ j)) (hc : ∀ j, Small (u j) (c j))
    (hne : ∀ n, c i n ≠ 0) (hα : ∀ j, Supported S (α j)) (h : ∀ j, ‖σ (α j)‖ < 1)
    {F : (S → ℝ) →L[ℝ] ℝ} (hF : F (vector S (α i)) = 0)
    (hf : ∀ j, j ≠ i → 0 < F (vector S (α j))) {U : Set ℂ}
    (hU : ∀ z ∈ U, ∃ j, j ≠ i ∧ ∃ l, z = moment σ (α j) (u j) (c j) l)
    {κ : Type} [Fintype κ] {ord : κ → ℕ} (ho : Function.Injective ord) :
    AlgebraicIndependent (Algebra.adjoin PeriodComplex U)
      (fun l => moment σ (α i) (u i) (c i) (ord l)) := by
  obtain ⟨C,hC,hcone⟩ := cone_constant hf
  let s := (hu i).scale
  have hn : vector S (α i) ≠ 0 := by
    intro he
    have hh := vector_neg S σ (hα i).ne (h i)
    simp [he] at hh
  let f : Frame S s := {
    σ := σ
    E := profile (u i) s
    V := vector S (α i)
    ne := hn
    F := F
    kills := hF
    c := C
    nonneg := hC
    factor := fun r n => σ (c i (index (u i) s r n) * α i ^ exponent (u i) s r n)
    nz := fun _ _ _ => map_ne_zero_of_mem_nonZeroDivisors σ σ.injective
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hne _) (pow_ne_zero _ (hα i).ne)))
  }
  refine independence_of_expansions (f := f) _ ho ((hu i).gaps s) ⟨1,(hu i).one_mem⟩
    (residueExponent_inj (u i) s) (fun _ hr => residueExponent_transcendental hr)
    Subtype.val_injective ?_ ?_
  · intro a ha z
    refine Expands.adjoin ha.le ?_ z.property
    rintro w hw
    obtain ⟨j,hj,l,rfl⟩ := hU w hw
    exact expand_other (f := f) (hu j) (hα j) (h j) (hc j) (hcone j hj) l a
  · intro a _ l
    exact expand_distinguished (f := f) (hu i) (hα i) (h i) (hc i)
      rfl rfl (fun _ _ => rfl) (ord l) a

/-- Joint algebraic independence over the field of curve periods of all
Euler derivatives, at all orders, for separate bases. Each support has
its own Hadamard gap ratio and each sequence of nonzero coefficients
has sublinear logarithmic height. -/
theorem algebraicIndependent_moments (σ : K →+* ℂ) (hα : ∀ i, α i ≠ 0)
    (h : ∀ i, ‖σ (α i)‖ < 1) (hs : Separate α)
    (hu : ∀ i, Hadamard (u i) (ρ i)) (hne : ∀ i n, c i n ≠ 0)
    (hc : ∀ i, Small (u i) (c i)) :
    AlgebraicIndependent PeriodComplex
      (fun p : ι × ℕ => moment σ (α p.1) (u p.1) (c p.1) p.2) := by
  apply algebraicIndependent_of_finite_type
  intro T hT
  induction ht : T.ncard using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · exact algebraicIndependent_empty_type
    let B := Prod.fst '' T
    let : Fintype B := (hT.image Prod.fst).fintype
    have : Nonempty B := (hT'.image Prod.fst).to_subtype
    obtain ⟨S,hS⟩ := exists_marks (fun i : B => hα i)
    have hsep : Separate (fun i : B => α i) :=
      fun i j hij => hs i j (fun he => hij (Subtype.ext he))
    obtain ⟨i,F,hF,hf⟩ := exposed σ hS (fun j => h j) hsep
    let A : Set T := {p | p.val.1 = i.val}
    let y : T → ℂ := fun p => moment σ (α p.val.1) (u p.val.1) (c p.val.1) p.val.2
    change AlgebraicIndependent PeriodComplex y
    apply (AlgebraicIndependent.iff_adjoin_image_compl A).mpr
    constructor
    · let V := {p ∈ T | p.1 ≠ i.val}
      have hsub : V ⊆ T := fun _ h => h.1
      have hlt : V ⊂ T := by
        obtain ⟨p,hp,hp'⟩ := i.property
        exact (Set.ssubset_iff_of_subset hsub).mpr ⟨p,hp,fun he => he.2 hp'⟩
      have hw := ih V.ncard ((Set.ncard_lt_ncard hlt hT).trans_eq ht) V (hT.subset hsub) rfl
      exact hw.comp (fun p : ↥Aᶜ => (⟨p.val.val,p.val.property,p.property⟩ : V))
        (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun v : V => v.val) he)))
    · let : Fintype T := hT.fintype
      let ord : A → ℕ := fun p => p.val.val.2
      have ho : Function.Injective ord := fun p q he => Subtype.ext (Subtype.ext
        (Prod.ext (p.property.trans q.property.symm) he))
      have hU : ∀ z ∈ y '' Aᶜ, ∃ j : B, j ≠ i ∧
          ∃ l, z = moment σ (α j) (u j) (c j) l := by
        rintro _ ⟨p,hp,rfl⟩
        exact ⟨⟨p.val.1,p.val,p.property,rfl⟩, fun he => hp (congrArg Subtype.val he),
          p.val.2, rfl⟩
      have hv : (fun p : A => y p.val) =
          fun p : A => moment σ (α i) (u i) (c i) (ord p) := by
        funext p
        dsimp only [y, ord]
        rw [show p.val.val.1 = i.val from p.property]
      unfold AlgebraicIndepOn
      rw [hv]
      exact independent_exposed (fun j : B => hu j) (fun j : B => hc j)
        (hne i) hS (fun j => h j) hF hf hU ho

end TruthMines.LacunarySeries
