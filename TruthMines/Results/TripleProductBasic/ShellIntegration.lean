/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagVolume

/-!
# The outer integral on a fixed torus shell

Only finitely many hyperspecial orbits can meet the support. The
formula is independent of the representative even for a choice
function without measurability hypotheses.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

namespace Shell

variable (t : Shell)

public abbrev Pair := Orders × Orders

@[expose] public def point (l : Pair) : Base := ⟨t.T,t.κ,l.1,l.2⟩

@[expose] public def window : Finset Pair :=
  let I : Finset Orders := Fintype.piFinset fun i => range (t.T i + 1)
  I ×ˢ I

public lemma window_mem (l : Pair) (hi : (t.point l).integral) : l ∈ t.window := by
  simp only [window,mem_product,Fintype.mem_piFinset,mem_range_succ_iff]
  constructor <;> intro i <;> have h := hi i <;> simp only [point] at h <;> omega

private lemma injective : Function.Injective (fun l => (t.point l).diagonal) := by
  intro l l' he
  change (t.point l).diagonal = (t.point l').diagonal at he
  have hx : t.point l = t.point l' := by
    calc
      t.point l = Base.read t.T t.κ (t.point l).diagonal := (t.point l).read_diagonal.symm
      _ = t.point l' := by rw [he]; exact (t.point l').read_diagonal
  exact congrArg (fun x => (x.a,x.b)) hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {L : Flags v → Groups v}

public lemma integrate (hL : representatives v L) (G : Groups v → E) (R : Pair → E)
    (hv : ∀ (l : Pair) (u : Uppers v) (k : CompactFactors v),
      G (matrixTuple u (t.point l).diagonal k) = R l)
    (hs : ∀ (u : Uppers v) (m : Exponents) (k : CompactFactors v),
      G (matrixTuple u m k) ≠ 0 → ∃ l ∈ t.window, m = (t.point l).diagonal) :
    Integrable (fun b => G (L b)) (flagHaar v) ∧
      HasSum (fun l => mass v (t.point l).diagonal • R l) (∫ b, G (L b) ∂flagHaar v) := by
  let D (l : Pair) := flagBox v (t.point l).diagonal
  let H (l : Pair) := (D l).indicator fun _ => R l
  have hi (l : Pair) (_hl : l ∈ t.window) : Integrable (H l) (flagHaar v) := by
    unfold H D
    rw [integrable_indicator_iff (flag_measurable v _)]
    exact integrableOn_const (by rw [flag_volume]; exact ENNReal.ofReal_ne_top)
  have hg : (fun b => G (L b)) = (fun b => ∑ l ∈ t.window, H l b) := by
    funext b
    obtain ⟨u,m,k,he⟩ := frame_exists (L b)
    have hb (l : Pair) : b ∈ D l ↔ m = (t.point l).diagonal := flag_mem hL he _
    rw [he]
    by_cases hh : ∃ l ∈ t.window, m = (t.point l).diagonal
    · obtain ⟨l,hl,hm⟩ := hh
      rw [sum_eq_single_of_mem l hl]
      · rw [show H l b = R l from Set.indicator_of_mem ((hb l).mpr hm) _,hm,hv]
      · intro l' _ hn
        exact Set.indicator_of_notMem
          (fun h' : b ∈ D l' => hn (t.injective (((hb l').mp h').symm.trans hm))) _
    · rw [not_ne_iff.mp (fun hn => hh (hs u m k hn))]
      exact (sum_eq_zero fun l hl => Set.indicator_of_notMem
        (fun hn : b ∈ D l => hh ⟨l,hl,(hb l).mp hn⟩) _).symm
  rw [hg,integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  have he (l : Pair) :
      (∫ b, H l b ∂flagHaar v) = mass v (t.point l).diagonal • R l := by
    rw [integral_indicator_const (R l) (flag_measurable v _),Measure.real,flag_volume,
      ENNReal.toReal_ofReal (mass_nonneg v _)]
  simp_rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro l hl
  have hz : R l = 0 := by
    by_contra hn
    obtain ⟨l',hl',he'⟩ := hs 1 (t.point l).diagonal 1 (by rwa [hv])
    exact hl ((t.injective he').symm ▸ hl')
  rw [hz,smul_zero]

end Shell

end TruthMines.Results.TripleProductBasic
