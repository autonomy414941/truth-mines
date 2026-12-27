/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum
public import TruthMines.Results.TripleProductBasic.Average
public import TruthMines.Results.TripleProductBasic.Statement.Cyclic

/-!
# Reality of the symmetrized profiles at real weights
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

@[expose] public def realValues (f : Section v) : Prop :=
  ∀ x w y d, star (f x w y d) = f x w y d

variable {A : Weights}

private lemma disk_star (n : ℤ) (y : LocalField v) : star (disk v n y) = disk v n y := by
  rw [disk_apply]
  split <;> simp

private lemma band_star (n : ℤ) (y : LocalField v) : star (band v n y) = band v n y := by
  simp [band,star_mul',star_zpow₀,disk_star,q]

private lemma profile_star (ha : ∀ i, star (A.standard i) = A.standard i)
    (hb : ∀ i, star (A.rankin i) = A.rankin i)
    (r : Raw) (w : Angles v) (y : Triple v) (d : LocalField v) :
    star (r.profile v A w y d) = r.profile v A w y d := by
  have hs : star (r.shapeFunction v w y d) = r.shapeFunction v w y d := by
    rw [Raw.shapeFunction]
    split
    · exact band_star v _ _
    · exact disk_star v _ _
  have hc : star (r.modulator A) = r.modulator A := by
    simp [Raw.modulator,star_mul',star_prod,parity,ha,hb]
  have hm : star (r.amplitude v A) = r.amplitude v A := by
    simp [Raw.amplitude,hc,star_mul',star_prod,star_zpow₀,q]
  rw [Raw.profile]
  split
  · rw [star_mul',hm,hs]
  · exact star_zero _

private lemma basic_real (ha : ∀ i, star (A.standard i) = A.standard i)
    (hb : ∀ i, star (A.rankin i) = A.rankin i) :
    realValues v (basic v A) := by
  intro x w y d
  simp only [basic,star_sum,profile_star v ha hb]

public lemma average_real (ha : ∀ i, star (A.standard i) = A.standard i)
    (hb : ∀ i, star (A.rankin i) = A.rankin i) :
    realValues v (average (basic v) A) := by
  intro x w y d
  have he (s : Perm) : realValues v (basic v (A.permute s)) :=
    basic_real v (fun i => ha (s i)) (fun i => hb (s i))
  unfold realValues at he
  simp only [average,pull,star_mul',star_sum,he,star_inv₀,star_ofNat]

end Fourier

end TruthMines.Results.TripleProductBasic
