/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FreeDilation

/-!
# The smooth induced model

The two left transformation laws survive arbitrary linear
combinations and all right translates.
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

public lemma uniform.shifted {A : Type} {f : Gamma v → A} (hf : uniform f) (a : Gamma v) :
    uniform (fun g => f (g*a)) := by
  have hc : Continuous fun g => a⁻¹*g*a := (continuous_const_mul _).mul continuous_const
  have ht : Tendsto (fun g => a⁻¹*g*a) (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
  refine (ht.eventually hf).mono ?_
  intro k hk g
  simpa only [← mul_assoc,mul_inv_cancel_right] using hk (g*a)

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
  scale : ∀ (l : ℤ) g, f (dilation v l * g) = (rootQ v : ℂ) ^ (5*l) * f g

public lemma generator_wave {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
    (hb : Extends F b) (hf : Lifts (opposite v χ) f F) : Wave χ (generator v b) :=
  ⟨uniform_pack (generator_compact hb hf),generator_upper hb hf,fun l => generator_dilation v l b⟩

namespace Wave

variable {χ : Scale v} {f g : Gamma v → ℂ} (hf : Wave χ f)
include hf

public lemma translate (a : Gamma v) : Wave χ (shift v f a) where
  smooth := hf.smooth.shifted a
  upper_rule u h z x := by simp only [shift,mul_assoc,hf.upper_rule]
  scale l x := by simp only [shift,mul_assoc,hf.scale]

public lemma add (hg : Wave χ g) : Wave χ (f + g) where
  smooth := (hf.smooth.and hg.smooth).mono fun _ h x => by
    rw [Pi.add_apply,Pi.add_apply,h.1,h.2]
  upper_rule u h z x := by simp only [Pi.add_apply,hf.upper_rule,hg.upper_rule,mul_add]
  scale l x := by simp only [Pi.add_apply,hf.scale,hg.scale,mul_add]

public lemma smul (a : ℂ) : Wave χ (a • f) where
  smooth := hf.smooth.mono fun _ h x => by rw [Pi.smul_apply,Pi.smul_apply,h]
  upper_rule u h z x := by
    simp only [Pi.smul_apply,smul_eq_mul,hf.upper_rule]
    ac_rfl
  scale l x := by
    simp only [Pi.smul_apply,smul_eq_mul,hf.scale]
    ac_rfl

end Wave

end Fourier

end TruthMines.Results.TripleProductBasic
