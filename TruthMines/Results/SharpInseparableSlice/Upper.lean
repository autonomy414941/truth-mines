/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Averaging
public import TruthMines.Core.FieldTheory.InseparableGeneration
import Mathlib.Tactic

/-! Uniform descent from an algebraic closure. The finitely many
coefficients of a single optimal common box lie in every sufficiently
high root field over a finite simple extension. The asymptotic
inequality follows from the genuine Lebesgue mesh comparison. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Upper

open Finset Module IntermediateField Core.Algebra.SliceRank
open Core.Algebra.TensorStrength (entries descend embed)
open Core.FieldTheory.InseparableGeneration (powered)
open PureBasis PureRoots Common Averaging Volume Filter Topology
open scoped Classical

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  {p d r : ℕ} [Fact p.Prime] [CharP K p] [CharP E p] [NeZero d]

theorem mesh_limit (hd : 0<d) :
    Tendsto (fun n : ℕ => fraction d r (p^n-1)) atTop (𝓝 (tailVolume d r)) := by
  apply (fraction_tendsto (r:=r) hd).comp
  rw [tendsto_atTop]
  intro N
  have hpow : Tendsto (fun n : ℕ => p^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt
  filter_upwards [(tendsto_atTop.mp hpow) (N+1)] with n hn
  omega

theorem upper [IsAlgClosed E] [Algebra.IsAlgebraic K E]
    (hd : 3≤ d) (hr : finrank (powerSubfield K p) K=p^r)
    (I : Type) [Fintype I] (W : Submodule K ((Fin d→ I)→ K)) :
    (commonRank W : ℝ)≤((d:ℝ)/tailVolume d r)*(commonRank (changeSpace E W):ℝ) := by
  classical
  obtain ⟨U,hU,hcost⟩ := Common.optimal (changeSpace E W)
  let S := ⋃ i : Fin d, entries (U i)
  have hS : S.Finite := Set.finite_iUnion fun _ => Set.finite_range _
  obtain ⟨e,z,hz⟩ := powered (K:=K) p S hS
  let L := K⟮z⟯
  have hzInt : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic (R:=K) z).isIntegral
  let pb : PowerBasis K L := IntermediateField.adjoin.powerBasis hzInt
  letI : FiniteDimensional K L := pb.finite
  letI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hrL : finrank (powerSubfield L p) L=p^r :=
    imperfection_degree_extension L p r hr
  obtain ⟨a,ha⟩ := exists_p_expansion p r hrL
  have hdesc : commonRank W ≤ d*commonRank (changeSpace L W) := simple_descent pb W
  have hfinite (n : ℕ) (hn : e≤ n) :
      (commonRank (changeSpace L W):ℝ)*fraction d r (p^n-1) ≤
        (commonRank (changeSpace E W):ℝ) := by
    let R := rootField L E p n
    have hentries (i : Fin d) : entries (U i) ⊆ Set.range (algebraMap R E) := by
      intro x hx
      have hxS : x∈S := Set.mem_iUnion.mpr ⟨i,hx⟩
      have he : x∈rootField L E p e :=
        mem_rootField.mpr ⟨⟨x^(p^e),hz x hxS⟩,rfl⟩
      have hr : x∈R := rootField_mono hn he
      exact ⟨⟨x,hr⟩,rfl⟩
    choose V hV hVembed using fun i => descend (K:=R) (U i) (hentries i)
    have hcostV : cost V=cost U := sum_congr rfl (fun i _ => hV i)
    have hVan (T : (Fin d→ I)→ L) (hT : T∈changeSpace L W) :
        Vanishes (change R T) V := by
      let f : ((Fin d→ I)→ L) →ₗ[L] ((Fin d→ I)→ R) :=
        { toFun := change R
          map_add' := by intro x y; funext j; simp [change]
          map_smul' := by intro c x; funext j; simp [change,Algebra.smul_def] }
      have he : changeSpace L W ≤ ((vanishingSpace V).restrictScalars L).comap f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨T,hT,rfl⟩
        intro x hx
        apply (algebraMap R E).injective
        rw [← Common.map_form (L:=E),map_zero]
        have he : change E (change R (change L T))=change E T := by
          funext j
          simp only [change]
          rw [← IsScalarTower.algebraMap_apply L R E,← IsScalarTower.algebraMap_apply K L E]
        rw [show f (change L T)=change R (change L T) from rfl,he]
        exact hU _ (Submodule.subset_span ⟨T,hT,rfl⟩) _ (fun i => hVembed i _ (hx i))
      exact he hT
    have hRank : commonRank (changeSpace R (changeSpace L W))≤
        commonRank (changeSpace E W) :=
      Common.rank_le ⟨V,Common.span_vanishes _ _ hVan,hcostV.trans_le hcost⟩
    obtain ⟨u,B,hu,hB⟩ := root_basis (E:=E) a ha n
    exact (finite_bound hd (pow_pos (Fact.out : p.Prime).pos n)
      a u (fun i => Subtype.ext (hu i)) B hB _).trans (by exact_mod_cast hRank)
  have hforall : ∀ᶠ n : ℕ in atTop,
      (commonRank (changeSpace L W):ℝ)*fraction d r (p^n-1) ≤
        (commonRank (changeSpace E W):ℝ) :=
    eventually_atTop.mpr ⟨e,fun n hn => hfinite n hn⟩
  have hlim := (mesh_limit (p:=p) (r:=r) (NeZero.pos d)).const_mul
    (commonRank (changeSpace L W):ℝ)
  have hle := le_of_tendsto hlim hforall
  have hVpos : 0<tailVolume d r := tail_pos (NeZero.pos d)
  have hdesc' : (commonRank W:ℝ)≤(d:ℝ)*(commonRank (changeSpace L W):ℝ) := by
    exact_mod_cast hdesc
  calc
    (commonRank W:ℝ) ≤ (d:ℝ)*(commonRank (changeSpace L W):ℝ) := hdesc'
    _ ≤ (d:ℝ)*((commonRank (changeSpace E W):ℝ)/tailVolume d r) :=
      mul_le_mul_of_nonneg_left (le_div_iff₀ hVpos |>.mpr hle) (Nat.cast_nonneg _)
    _ = ((d:ℝ)/tailVolume d r)*(commonRank (changeSpace E W):ℝ) := by ring

end
end TruthMines.Results.SharpInseparableSlice.Upper
