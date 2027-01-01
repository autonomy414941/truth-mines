module

public import TruthMines.Results.LacunarySeries.Resonance.Balance
public import TruthMines.Results.LacunarySeries.Representatives
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Independence by levels

Use the coefficient at the largest occupied Taylor order on the
exposed ray. Two choices will matter. Level zero tests the full
weighted records. Taking the degree bounds as levels tests the
ordinary, unweighted leading alphabets separately at every degree.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

open MvPolynomial

variable {ι κ K : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {q : ι → ℕ → Weight} {D L : ι → ℕ} {G : Filter ℝ}

def levelRecord (G : Filter ℝ) (z : ℂ) (u : ℕ → ℕ) (q : ℕ → Weight) (l : ℕ) :=
  seriesRecord G z u (fun k => shifted (q k) (u k) l)

def Levels (q : ι → ℕ → Weight) (L : ι → ℕ) : Prop :=
  ∀ i j, L i < L j → ∀ k, (q i k).natDegree < L j

def Independent (G : Filter ℝ) (z : ι → ℂ) (u : ι → ℕ → ℕ) (q : ι → ℕ → Weight)
    (L : ι → ℕ) : Prop :=
  ∀ l, LinearIndependent PeriodComplex
    (withOne (fun i : {i // L i = l} => levelRecord G (z i) (u i) (q i) l))

theorem Independent.comp (h : Independent G z u q L) {g : κ → ι} (hg : Function.Injective g) :
    Independent G (z ∘ g) (u ∘ g) (q ∘ g) (L ∘ g) := by
  intro l
  let f (i : {i // (L ∘ g) i = l}) : {i // L i = l} := ⟨g i,i.property⟩
  exact linear_restrict (h l) (g := f) fun _ _ he => Subtype.ext (hg (congrArg Subtype.val he))

theorem shifted_summable {z : ℂ} {u : ℕ → ℕ} {q : ℕ → Weight} {ρ : ℝ}
    (hu : Hadamard u ρ) (hz : ‖z‖ < 1) (hq : (Set.range q).Finite) (l : ℕ) :
    Summable fun k => (shifted (q k) (u k) l : ℂ) * z ^ u k := by
  have hf : (Set.range (Polynomial.hasseDeriv l ∘ q)).Finite := by
    rw [Set.range_comp]
    exact hq.image _
  simpa only [shifted,Polynomial.taylor_coeff,digits,Function.comp_apply] using
    digits_summable hu hz hf

private theorem top_zero [Fintype ι] (hL : Levels q L) (hl : Independent G z u q L)
    (j : ι) (hj : ∀ i, L i ≤ L j) {c : ι → PeriodComplex} {w : PeriodComplex}
    (hw : ∑ i, c i • levelRecord G (z i) (u i) (q i) (L j) = w • (1 : Records G)) :
    c j = 0 := by
  let I := Finset.univ.filter fun i => L i = L j
  have hi (i : ι) : i ∈ I ↔ L i = L j := by simp [I]
  have he : ∑ i ∈ I, c i • levelRecord G (z i) (u i) (q i) (L j) = w • (1 : Records G) := by
    refine (Finset.sum_subset (Finset.subset_univ I) ?_).trans hw
    intro i _ h
    have hh := (hj i).lt_of_ne (fun he => h ((hi _).mpr he))
    have hz : (fun k => shifted (q i k) (u i k) (L j)) = fun _ => 0 := by
      funext k
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_taylor _ _).trans_lt (hL i j hh k))
    have hr : levelRecord G (z i) (u i) (q i) (L j) = 0 := by
      rw [levelRecord,hz,seriesRecord]
      unfold alphabetPrefix
      simp [alphabetValue]
      rfl
    rw [hr,smul_zero]
  rw [Finset.sum_subtype I hi] at he
  exact affine_zero (hl (L j)) (c := fun i => c i) he ⟨j,rfl⟩

variable [Field K] [NumberField K] {α : ι → K}

private theorem no_least [Fintype ι] [Nonempty ι] (σ : K →+* ℂ)
    (hα : ∀ i, α i ≠ 0) (h : ∀ i, ‖σ (α i)‖ < 1)
    (hs : ∀ i j, SameRay (σ (α i)) (σ (α j)) → σ (α i) = σ (α j))
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hq : ∀ i, (Set.range (q i)).Finite)
    (hd : ∀ i k, (q i k).natDegree ≤ D i)
    (hsep : Spacing (fun i => σ (α i)) u D)
    (hG : G ≤ atTop) (ha : ∀ i, Avoids G (σ (α i)) (u i))
    (hL : Levels q L) (hl : Independent G (fun i => σ (α i)) u q L)
    {p : MvPolynomial ι PeriodComplex}
    (hp : LeastRelation (fun i => weightedValue (σ (α i)) (u i) (q i)) p)
    (hv : ∀ i, i ∈ p.vars) : False := by
  obtain ⟨S,hS⟩ := exists_marks hα
  obtain ⟨j,F,C,hF,hC,hcone⟩ := exposed_index hS h hs
  let I := {i // α i = α j}
  let l (i : I) := L i
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ l ⟨⟨j,rfl⟩,Finset.mem_univ _⟩
  obtain ⟨d,hd',hj⟩ := (mem_vars_iff_mem_support t.val).mp (hv t)
  obtain ⟨m,hm,_⟩ := partial_witness hd' hj
  let c (i : I) := (pderiv i.val p).coeff m
  have hb := balanced hu hq hd hsep hS h hp j hF hC hcone m (l t)
  have hav (i : I) : Avoids G (σ (α j)) (u i) := by
    simpa only [i.property] using ha i
  obtain ⟨w,hw⟩ := hb.records (fun i => shifted_summable (hu i) (h j) (hq i) (l t))
    (fun i => hu i) ((map_ne_zero_iff σ σ.injective).mpr (hα j)) (h j) (point_mem _ _) hG hav
  have he : ∑ i : I, c i • levelRecord G (σ (α i)) (u i) (q i) (l t) = w • (1 : Records G) := by
    rw [← hw]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [i.property]
    rfl
  exact (mem_support_iff.mp hm) (top_zero (ι := I) (q := fun i => q i) (L := l) (fun i j => hL i j)
    (hl.comp (g := fun i : I => i.val) Subtype.val_injective) t
    (fun i => ht i (Finset.mem_univ _)) he)

/-- Independence on each level suffices at normalized points. -/
theorem Independent.normalized (hl : Independent G z u q L)
    (hz : ∀ i, z i ∈ points)
    (hs : ∀ i j, SameRay (z i) (z j) → z i = z j)
    (hu : ∀ i, Hadamard (u i) (ρ i))
    (hq : ∀ i, (Set.range (q i)).Finite)
    (hd : ∀ i k, (q i k).natDegree ≤ D i)
    (hsep : Spacing z u D) (hG : G ≤ atTop) (ha : ∀ i, Avoids G (z i) (u i))
    (hL : Levels q L) :
    AlgebraicIndependent PeriodComplex (fun i => weightedValue (z i) (u i) (q i)) := by
  by_contra hbad
  obtain ⟨p,hp⟩ := exists_least_relation hbad
  obtain ⟨hn,t,ht,hv⟩ := hp.restrict
  have : Nonempty p.vars := hn.to_subtype
  obtain ⟨F,hF,hzF⟩ := finite_field_of_algebraic (fun i : p.vars => (hz i).1)
  let α (i : p.vars) : F := ⟨z i,hzF i⟩
  exact no_least (α := α) F.val.toRingHom (fun i he => (hz i).2.1 (congrArg Subtype.val he))
    (fun i => (hz i).2.2) (fun i j => hs i j) (fun i => hu i) (fun i => hq i) (fun i => hd i)
    (hsep.comp Subtype.val) hG (fun i => ha i) (fun i j => hL i j)
    (hl.comp Subtype.val_injective) ht hv

end TruthMines.LacunarySeries.Resonance
