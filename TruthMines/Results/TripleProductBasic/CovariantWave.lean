/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ContinuousInput

/-!
# Smoothness and unipotent covariance of the normalized section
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

open Filter Topology

variable {v}

@[expose] public def uniform {A : Type} (f : Gamma v → A) : Prop :=
  ∀ᶠ k in 𝓝 (1 : Gamma v), ∀ g, f (g*k) = f g

public lemma uniform.cont {A : Type} [TopologicalSpace A] {f : Gamma v → A}
    (hf : uniform f) : Continuous f := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Tendsto (fun g => x⁻¹*g) (𝓝 x) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul x⁻¹).tendsto x
  exact (hc.eventually hf).mono fun g hg => by simpa using hg x

public lemma uniform_pack {A : Type} {f : Gamma v → A}
    (hf : ∀ (k : KParts v) g, f (g * pack v k) = f g) : uniform f := by
  let E (n : ℕ) : Set (B → FinitePlaceGL n v) :=
    Set.univ.pi (fun _ => (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)))
  have hE (n : ℕ) : IsOpen (E n) :=
    isOpen_set_pi Set.finite_univ fun _ _ => finitePlaceIntegralSubgroup_isOpen n v
  have hs (n : ℕ) : (1 : B → FinitePlaceGL n v) ∈ E n :=
    fun _ _ => (finitePlaceIntegralSubgroup n v).one_mem
  have h₀ : IsOpen ({1} : Set (Multiplicative ℤ)) := isOpen_discrete _
  have h := (hE 3).prod ((hE 2).prod h₀)
  apply (eventually_mem_set.mpr (h.mem_nhds (show (1 : Gamma v) ∈ _
    from ⟨hs 3,hs 2,rfl⟩))).mono
  rintro ⟨k,r,t⟩ ⟨hk,hr,ht⟩
  change t = 1 at ht
  subst t
  exact hf (fun i => ⟨k i,hk i (Set.mem_univ i)⟩,fun i => ⟨r i,hr i (Set.mem_univ i)⟩)

public lemma uniform_grade : uniform (grade v) :=
  uniform_pack fun k g => by rw [grade_mul,grade_pack,add_zero]

public structure Wave (χ : Scale v) (f : Gamma v → ℂ) : Prop where
  smooth : uniform f
  upper_rule : ∀ u h z g, f (input v z * (upper v u h * g)) =
    phase v χ (start u) * f (input v (z + free u h) * g)

public lemma generator_wave {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
    (hb : Extends F b) (hf : Lifts (opposite v χ) f F) : Wave χ (generator v b) :=
  ⟨uniform_pack (generator_compact hb hf),generator_upper hb hf⟩

end Fourier

end TruthMines.Results.TripleProductBasic
