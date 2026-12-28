/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LayerShift

/-!
# All six Iwasawa orbits and their joint mass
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

open TruthMines.Core.MeasureTheory.InverseCoset

attribute [local instance] countableT orbit_sigma

variable {n : ℕ}

@[expose] public def chamber (e : B → Fin n → ℤ) : Set (B → LeftUnipotentQuotient n v) :=
  Set.univ.pi fun i => iwasawaQuotientOrbit v (e i)

public lemma chamber_measurable (e : B → Fin n → ℤ) : MeasurableSet (chamber v e) :=
  (measurableSet_pi Set.countable_univ).mpr <|
    .inl fun i _ => (isOpen_iwasawaQuotientOrbit v (e i)).measurableSet

public lemma chamber_mass (e : B → Fin n → ℤ) :
    (Measure.pi fun _ => leftUnipotentQuotientMeasure n v) (chamber v e) =
      Q v (∑ i, -positiveRootOrderSum (e i)) := by
  rw [chamber,Measure.pi_pi,← Q_sum]
  exact prod_congr rfl fun i _ => orbit_volume v (e i)

public lemma chamber_iff (u : B → ↥(Gn.N n (LocalField v))) (e e' : B → Fin n → ℤ)
    (k : B → ↥(finitePlaceIntegralSubgroup n v)) :
    (fun i => leftUnipotentProjection v ((u i).val * iwasawaDiagonal v (e i) * (k i).val))
      ∈ chamber v e' ↔ e = e' := by
  have hb (i : B) : leftUnipotentProjection v ((u i).val * iwasawaDiagonal v (e i) * (k i).val)
      ∈ iwasawaQuotientOrbit v (e i) := by
    refine (mem_iwasawaQuotientOrbit_iff _ _ _).mpr ⟨k i,?_⟩
    rw [mul_assoc,leftUnipotentProjection,inverseCoset_subgroup_mul]
  rw [chamber,Set.mem_univ_pi]
  refine ⟨fun h => funext fun i => ?_,fun h => h ▸ hb⟩
  by_contra hn
  exact Set.disjoint_left.mp ((iwasawaQuotientOrbit_partition v).1 hn) (hb i) (h i)

namespace Level

variable (m : Level)

@[expose] public def modulus :=
  (∑ i, -positiveRootOrderSum (m.L i)) + ∑ i, -positiveRootOrderSum (m.H i)

@[expose] public def block : Set (BaseFlags v) :=
  chamber v m.L ×ˢ (chamber v m.H ×ˢ {Multiplicative.ofAdd m.t})

@[expose] public def cell : Set (Gamma v) := projection v ⁻¹' m.block v

public lemma block_measurable : MeasurableSet (m.block v) :=
  (chamber_measurable v _).prod ((chamber_measurable v _).prod (measurableSet_singleton _))

public lemma push : MeasurePreserving (projection v) (flagMeasure v) (projected v) := by
  simpa only [mul_one] using project_shift v 1

public lemma cell_measurable : MeasurableSet (m.cell v) :=
  (m.block_measurable v).preimage (push v).measurable

public lemma cell_mass : flagMeasure v (m.cell v) = Q v m.modulus := by
  rw [cell,(push v).measure_preimage (m.block_measurable v).nullMeasurableSet,projected,
    block,Measure.prod_prod,Measure.prod_prod,Measure.count_singleton,mul_one,
    chamber_mass,chamber_mass,← Q_add,modulus]

public lemma mem_cell (u : Uppers v) (h : ShortUppers v) (k : KParts v) (m' : Level) :
    upper v u h * m.torus v * pack v k ∈ m'.cell v ↔ m = m' := by
  rcases m with ⟨l,s,t⟩
  rcases m' with ⟨l',s',t'⟩
  have ht : 1 * Multiplicative.ofAdd t * 1 = Multiplicative.ofAdd t' ↔ t = t' := by
    simp only [one_mul,mul_one,Multiplicative.ofAdd.injective.eq_iff]
  exact ((chamber_iff v u l l' k.1).and ((chamber_iff v h s s' k.2).and ht)).trans
    (by simp)

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
