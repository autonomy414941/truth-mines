/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Witness
public import TruthMines.Results.TripleProductFiberObstruction.OriginInput
public import TruthMines.Results.TripleProductFiberObstruction.UnitPacket
public import TruthMines.Results.TripleProductFiberObstruction.VectorPlancherel

/-!
# A nonzero input and output for a word in both transformations

On the trivial channel use the self-dual lattice test. Here the Hankel
step has constant phase. The vector transform fixes the test, and
the geometric output integrates to that same nonzero phase.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped Classical

variable {D : InducingData} {W : Probes D} {T : Test}

private def basic : V → ℂ := (lattice 1).indicator (fun _ => 1)

private lemma basic_adapted : Adapted 1 basic := basic_level (by simp)

private lemma basic_packet {F : Fiber ≃ₗᵢ[ℂ] Fiber} (hF : IsFourier D F) :
    ∃ b : Fiber, b ≠ 0 ∧ F b = b ∧ (∀ᵐ x ∂vectorMass, b x = basic x) := by
  have hc := basic_adapted.local_const
  have hs := basic_adapted.compact
  have hm : MemLp basic 2 vectorMass := hc.continuous.memLp_of_hasCompactSupport hs
  let b := hm.toLp _
  have he : ∀ᵐ x ∂vectorMass, b x = basic x := hm.coeFn_toLp
  refine ⟨b,?_,?_,he⟩
  · intro h
    have hi : (∫ x, basic x ∂vectorMass) = 0 := by
      rw [h] at he
      trans ∫ _ : V, (0 : ℂ) ∂vectorMass
      · apply integral_congr_ae
        filter_upwards [he,Lp.coeFn_zero ℂ 2 vectorMass] with x hx hz
        exact hx.symm.trans hz
      · simp

    rw [basic,integral_indicator (lattice_open _).measurableSet,setIntegral_const,lattice_unit,
      one_smul] at hi
    exact one_ne_zero hi
  · apply Lp.ext
    have h := hF basic hc hs b he
    rw [show integralTransform D basic = basic from basic_transform D] at h
    filter_upwards [h,he] with x hx hx'
    exact hx.trans hx'.symm

private def slice : Slice V V where
  measure := vectorMass.restrict (lattice 1)
  scale _ := 1
  first _ := 1
  rest x := x
  weight _ L _ := if L = 0 then 1 else 0

private def phaseTest (a : ℂ) : C(V, ℂ) :=
  ⟨fun u => a * basic u,continuous_const.mul basic_adapted.local_const.continuous⟩

private lemma read_packet (P : UnitPatch D) (a : ℂ) (p : Label) :
    zeta ⟨P.A,P.B,P.lift (phaseTest a)⟩ slice p = a := by
  unfold zeta
  rw [tsum_eq_single (0 : ℤ)]
  · simp only [slice,↓reduceIte,one_mul,P.shell,Units.val_one,norm_one,and_self]
    trans ∫ _ in lattice 1, a ∂vectorMass
    · apply setIntegral_congr_fun (lattice_open _).measurableSet
      intro u hu
      change a * (lattice 1).indicator (fun _ => (1 : ℂ)) u = _
      rw [Set.indicator_of_mem hu,mul_one]
    · rw [setIntegral_const,lattice_unit,one_smul]
  · intro L hL
    simp [slice,hL]

local instance : NeZero reference := by unfold reference; infer_instance

public theorem activity (ht : ∀ p L t, forward D W T p L t =
    if L = 0 ∧ t ∈ window T.R then 1 else 0) : Active D W T := by
  obtain ⟨F,hF⟩ := fourier_exists D
  obtain ⟨b,hb,hb',he⟩ := basic_packet hF
  obtain ⟨a,v,hv,hr,h₀⟩ := origin_input ht b
  obtain ⟨z,hz,hh⟩ := single_hankel (ν := vectorMass) D
  obtain ⟨P⟩ := patch_exists D
  refine ⟨F,a,v,single b,single (z • b),single (z • b),⟨P.A,P.B,P.lift (phaseTest z)⟩,
    slice,hF,hv,?_,hr,hh b,?_,?_,fun p => by rw [read_packet]; exact hz⟩
  · intro h
    rw [h] at h₀
    obtain ⟨p,hp,hp'⟩ := (h₀.and (Lp.coeFn_zero (Multiplicity vectorMass) 2 reference)).exists
    exact hb (hp.symm.trans hp')
  · have hm := P.vector (z • b) (vectorFourier F)
    change VectorStepBy _ _ _ (single (F (z • b))) at hm
    rwa [map_smul,hb'] at hm
  · apply P.delivered
    filter_upwards [Lp.coeFn_smul z b,he] with u hu hu'
    rw [hu,Pi.smul_apply,hu']
    rfl

end TruthMines.Results.TripleProductFiberObstruction.Chart
