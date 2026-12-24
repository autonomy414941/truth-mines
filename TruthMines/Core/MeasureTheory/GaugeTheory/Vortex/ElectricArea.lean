module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.WindingWitness
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.Cylinder

/-!
# Strong-coupling area suppression of the actual center electric flux

The positive face expansion compares twist sectors term by term. All sets
where the twist cannot be removed contain a rooted area-sized witness.
Charging those weights to their witnesses costs a transverse, rather than a
four-volume, prefactor.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open SimpleGraph
open scoped BigOperators

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The support of the canonical coclosed stack, one plaquette per
transverse site. -/
noncomputable def roots (d : Fin 4) : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p => stack d 0 0 p = true)

private noncomputable def tours (n k : ℕ) (r : Plaquette4D L) :
    Finset ((faceGraph L).Walk r r) := by
  classical exact ((faceGraph L).finsetWalkLength n r r).filter fun w => w.support.toFinset.card = k

private noncomputable def witnesses (d : Fin 4) (k n : ℕ) : Finset (Finset (Plaquette4D L)) := by
  classical exact (roots d).biUnion fun r => (tours n k r).image fun w => w.support.toFinset

private theorem card_witnesses (d : Fin 4) (n k : ℕ) :
    (witnesses (L := L) d k n).card ≤ (roots (L := L) d).card * 24^n := by
  classical
  unfold witnesses
  calc
    _ ≤ ∑ r ∈ roots d, ((tours n k r).image fun w => w.support.toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ roots (L := L) d, 24^n := Finset.sum_le_sum fun r _ =>
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
        (walk_count_le (faceGraph L) 24 (fun u => degree_face_le u) n r r))
    _ = _ := by simp

/-- Finite-volume vortex condensation: twice the normalized odd electric
sector is exponentially small in the entire normal area, up to the number of
plaquettes in the transverse stack. All positive periods are permitted. -/
theorem electricFlux_strongCoupling_area {β : ℝ} (hβ : 0 ≤ β) (d : Fin 4) (hd : d ≠ 0) :
    2 * electricFlux (L := L) β d 0 ≤
      (roots (L := L) d).card * (24:ℝ)^(2*(L d*L 0-1)) *
        (Real.exp (2*β)-1)^(L d*L 0) := by
  classical
  let k := L d*L 0
  let n := 2*(k-1)
  let W := witnesses (L := L) d k n
  let U := weight (L := L) β (fun _ => false)
  let T := weight β (stack (L := L) d 0 0)
  let q := Real.exp (2*β)-1
  let Z := ∑ A, U A
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hU (A) : 0 ≤ U A := weight_nonneg hβ _ A
  have hT (A) : 0 ≤ T A := weight_nonneg hβ _ A
  have normP : 0 < normalization L β := Real.exp_pos _
  have hz : partitionFunction 2 L β = normalization L β * Z := by
    rw [← twistedPartition_false, partition_expansion]
  have Zpos : 0 < Z := by
    have hp := partitionFunction_pos 2 L β
    rw [hz] at hp
    exact (mul_pos_iff_of_pos_left normP).mp hp
  have hflux : (2 * electricFlux β d (0 : ZMod (L d))) * Z = Z - ∑ A, T A := by
    unfold electricFlux
    rw [hz, partition_expansion]
    field_simp [normP.ne', Zpos.ne']
    ring
  have wsize (K) (hK : K ∈ W) : K.card = k := by
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hK
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hw).2
  have term (A) : U A - T A ≤ ∑ K ∈ W, if K ⊆ A then U A else 0 := by
    by_cases h : AvoidsSheet d A
    · change U A - weight β (stack d 0 0) A ≤ _
      rw [weight_eq_on_avoiding β d hd A h]
      change U A - U A ≤ _
      simp only [sub_self]
      exact Finset.sum_nonneg fun K _ => by split <;> simp_all
    · obtain ⟨r,hr,w,hw,hc,hs⟩ := winding_witness d A h
      have hk : w.support.toFinset ∈ W := by
        apply Finset.mem_biUnion.mpr
        refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,?_⟩
        exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr hw,hc⟩,rfl⟩
      have one := Finset.single_le_sum (s := W) (f := fun K => if K ⊆ A then U A else 0)
        (fun K _ => by split <;> simp_all) hk
      rw [ite_eq_left hs] at one
      exact (sub_le_self _ (hT A)).trans one
  have bound : (2 * electricFlux β d (0 : ZMod (L d))) * Z ≤ W.card * q^k * Z := by
    rw [hflux, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ A, ∑ K ∈ W, if K ⊆ A then U A else 0 := Finset.sum_le_sum fun A _ => term A
      _ = ∑ K ∈ W, ∑ A with K ⊆ A, U A := by rw [Finset.sum_comm]; simp [Finset.sum_filter]
      _ ≤ ∑ _K ∈ W, q^k * Z := Finset.sum_le_sum fun K hK => by
        simpa only [wsize K hK] using cylinder_bound hβ (fun _ : Plaquette4D L => false) K
      _ = _ := by simp [mul_assoc]
  have wc : (W.card : ℝ) ≤ (roots (L := L) d).card * (24:ℝ)^n := by
    exact_mod_cast card_witnesses (L := L) d n k
  exact (le_of_mul_le_mul_right bound Zpos).trans
    (mul_le_mul_of_nonneg_right wc (pow_nonneg hq k))

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
