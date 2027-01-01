module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleSlab
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Staples

/-! # The two literal separated time slabs and their energy observables -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel
open _root_.MeasureTheory Finset Set Filter
open scoped BigOperators

noncomputable section

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- For L₀=4m this is the closed slab with spatial times
−(m−1)+1 through m−1 and temporal links between these slices. -/
def renyiSlab (m : ℕ) : Finset (Link4D L) :=
  Finset.univ.filter fun e =>
    if e.2=0 then (e.1 0).val<m-1 ∨ 3*m+2≤(e.1 0).val
    else (e.1 0).val≤m-1 ∨ 3*m+2≤(e.1 0).val

private theorem renyiSlab_time {m : ℕ} {e : Link4D L} (he : e∈renyiSlab m) :
    (e.1 0).val≤m-1 ∨ 3*m+2≤(e.1 0).val := by
  simp only [renyiSlab,Finset.mem_filter,Finset.mem_univ,true_and] at he
  split at he <;> omega

private theorem timeShift_half_val {m : ℕ} (hL : L 0=4*m) (x : Site4D L) :
    (timeShiftSite ((2*m:ℕ):ZMod (L 0)) x 0).val =
      if (x 0).val+2*m<L 0 then (x 0).val+2*m else (x 0).val+2*m-L 0 := by
  have hlt := ZMod.val_lt (x 0)
  simp only [timeShiftSite,Function.update_self]
  have hc : x 0+((2*m:ℕ):ZMod (L 0)) =
      (((x 0).val+2*m:ℕ):ZMod (L 0)) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
  rw [hc]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt h
  · have he : (((x 0).val+2*m:ℕ):ZMod (L 0)) =
      (((x 0).val+2*m-L 0:ℕ):ZMod (L 0)) := by
        rw [Nat.cast_sub (by omega : L 0≤(x 0).val+2*m),ZMod.natCast_self,sub_zero]
    rw [he,ZMod.val_natCast_of_lt (by omega : (x 0).val+2*m-L 0<L 0)]

private theorem translated_time {m : ℕ} (hL : L 0=4*m) (hm : 2≤m)
    {e : Link4D L} (he : e∈translatedBlock ((2*m:ℕ):ZMod (L 0)) (renyiSlab m)) :
    m+2≤(e.1 0).val ∧ (e.1 0).val≤3*m-1 := by
  obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp he
  rcases e' with ⟨x,i⟩
  have ht := renyiSlab_time he'
  change (x 0).val≤m-1 ∨ 3*m+2≤(x 0).val at ht
  have hv := ZMod.val_lt (x 0)
  change (m+2≤(timeShiftSite ((2*m:ℕ):ZMod (L 0)) x 0).val) ∧
    (timeShiftSite ((2*m:ℕ):ZMod (L 0)) x 0).val≤3*m-1
  rw [timeShift_half_val hL]
  split_ifs <;> omega

omit [∀ μ, NeZero (L μ)] in
private theorem plaquetteEdge_time (p : Plaquette4D L) (i : Fin 4) :
    ((WilsonGradient.plaquetteEdge p i).1 0) = p.1.1 0 ∨
      ((WilsonGradient.plaquetteEdge p i).1 0) = p.1.1 0+1 := by
  fin_cases i
  · exact Or.inl rfl
  · by_cases h : p.1.2.1=0
    · right
      change shiftSite p.1.1 p.1.2.1 0 = _
      rw [h]
      simp [shiftSite]
    · left; simp [WilsonGradient.plaquetteEdge,shiftSite,Function.update_of_ne (Ne.symm h)]
  · by_cases h : p.1.2.2=0
    · right
      change shiftSite p.1.1 p.1.2.2 0 = _
      rw [h]
      simp [shiftSite]
    · left; simp [WilsonGradient.plaquetteEdge,shiftSite,Function.update_of_ne (Ne.symm h)]
  · exact Or.inl rfl

omit [∀ μ, NeZero (L μ)] in
private theorem plaquetteEdgeSet_time (p : Plaquette4D L) {e : Link4D L}
    (he : e∈plaquetteEdgeSet p) :
    e.1 0=p.1.1 0 ∨ e.1 0=p.1.1 0+1 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact plaquetteEdge_time p i

private theorem val_succ (t : ZMod (L 0)) :
    (t+1).val=if t.val+1<L 0 then t.val+1 else 0 := by
  have hv := ZMod.val_lt t
  have hc : t+1=(((t.val+1:ℕ)):ZMod (L 0)) := by simp
  rw [hc]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt h
  · rw [show t.val+1=L 0 by omega,ZMod.natCast_self,ZMod.val_zero]

/-- The actual periodic plaquette supports cannot meet both of the
two slabs separated by three time steps, including across the seam. -/
theorem renyiSlab_plaquetteSeparated {m : ℕ} (hL : L 0=4*m) (hm : 2≤m) :
    PlaquetteSeparated (renyiSlab (L:=L) m)
      (translatedBlock ((2*m:ℕ):ZMod (L 0)) (renyiSlab m)) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro e he1 he2
    have h1 := renyiSlab_time he1
    have h2 := translated_time hL hm he2
    omega
  · intro p
    by_cases hd : Disjoint (plaquetteEdgeSet p) (renyiSlab m)
    · exact Or.inl hd
    · right
      obtain ⟨e,he,he1⟩ := Finset.not_disjoint_iff.mp hd
      refine Finset.disjoint_left.mpr fun e' he' he2 => ?_
      have h1 := renyiSlab_time he1
      have h2 := translated_time hL hm he2
      have h3 := plaquetteEdgeSet_time p he
      have h4 := plaquetteEdgeSet_time p he'
      have hv := ZMod.val_lt (p.1.1 0)
      rcases h3 with h3|h3 <;> rcases h4 with h4|h4 <;>
        rw [h3] at h1 <;> rw [h4] at h2 <;>
        (try simp only [val_succ] at h1 h2) <;> (try split_ifs at h1 h2) <;> omega

def slabZeroWeight (p : Plaquette4D L) : ℝ :=
  if p.1.2.1=0 then if p.1.1 0=0 then 1 else 0
  else if p.1.1 0=0 ∨ p.1.1 0=1 then 1/2 else 0

/-- Actual one-step energy: all temporal plaquettes from time zero,
and one half of each of the two bounding spatial layers. -/
def slabZeroEnergy (U : GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L, slabZeroWeight p * halfTrace (plaquetteHolonomy U p)

theorem continuous_slabZeroEnergy : Continuous (slabZeroEnergy : GaugeConfig 2 L → ℝ) :=
  continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_halfTrace.comp (continuous_plaquetteHolonomy p))

private theorem slabZeroWeight_support {m : ℕ} (hL : L 0=4*m) (hm : 2≤m)
    (p : Plaquette4D L) (hp : slabZeroWeight p≠0) (i : Fin 4) :
    WilsonGradient.plaquetteEdge p i ∈ renyiSlab m := by
  have h1 : (1:ZMod (L 0)).val=1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_natCast_of_lt (by omega)
  rcases p with ⟨⟨z,a,b⟩,hab⟩
  change a<b at hab
  by_cases ha : a=0
  · have hz : z 0=0 := by
      by_contra hn
      exact hp (by simp [slabZeroWeight,ha,hn])
    have hb : b≠0 := by omega
    subst a
    fin_cases i <;>
      simp [WilsonGradient.plaquetteEdge,renyiSlab,shiftSite,hb,Function.update_of_ne (Ne.symm hb),
        hz,h1] <;> omega
  · have hb : b≠0 := by omega
    have hz : z 0=0 ∨ z 0=1 := by
      by_contra hn
      exact hp (by simp [slabZeroWeight,ha,hn])
    rcases hz with hz|hz <;> fin_cases i <;>
      simp [WilsonGradient.plaquetteEdge,renyiSlab,shiftSite,ha,hb,
        Function.update_of_ne (Ne.symm ha),Function.update_of_ne (Ne.symm hb),hz,h1] <;> omega

/-- No artificial support condition on the actual energy is assumed. -/
theorem slabZeroEnergy_supported {m : ℕ} (hL : L 0=4*m) (hm : 2≤m)
    (U V : GaugeConfig 2 L) (hUV : ∀ e∈renyiSlab m, U e=V e) :
    slabZeroEnergy U=slabZeroEnergy V := by
  unfold slabZeroEnergy
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : slabZeroWeight p=0
  · simp [hp]
  · rw [WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement p
      (fun i => hUV _ (slabZeroWeight_support hL hm p hp i))]

/-- Genuine centered time-zero energy. The time-half variable is exactly
its periodic translation, so both have the same Wilson mean. -/
def centeredSlabEnergy (b : ℝ) (U : GaugeConfig 2 L) : ℝ :=
  slabZeroEnergy U-(∫ X, slabZeroEnergy X ∂wilsonMeasure 2 L b)

theorem centeredSlabEnergy_heatBath_bound {m : ℕ} (hL : L 0=4*m) (hm : 2≤m)
    (b : ℝ) (bs : List (Finset (Link4D L))) (hbs : ∀ C∈bs,C⊆renyiSlab m) :
    |∫ U, centeredSlabEnergy b U*
        centeredSlabEnergy b (timeShiftConfig ((2*m:ℕ):ZMod (L 0)) U)
          ∂wilsonMeasure 2 L b| ≤
      (∫ U, (blockHeatBath 2 b (renyiSlab m) (centeredSlabEnergy b) U)^2 ∂wilsonMeasure 2 L b) ∧
    (∫ U, (blockHeatBath 2 b (renyiSlab m) (centeredSlabEnergy b) U)^2 ∂wilsonMeasure 2 L b) ≤
      ∫ U,(applyHeatBaths b bs (centeredSlabEnergy b) U)^2 ∂wilsonMeasure 2 L b := by
  have hf : Continuous (centeredSlabEnergy (L:=L) b) := continuous_slabZeroEnergy.sub continuous_const
  exact shifted_block_covariance_le b _ _ (renyiSlab_plaquetteSeparated hL hm) hf
    (fun U V hUV => by unfold centeredSlabEnergy; rw [slabZeroEnergy_supported hL hm U V hUV]) bs hbs

/-- Exact scaled covariance inequality (the square of the long-time
quantity), valid for any finite sequence of internal slab updates. -/
theorem slab_scaled_covariance_heatBath_bound {m : ℕ} (hL : L 0=4*m) (hm : 2≤m)
    (b : ℝ) (bs : List (Finset (Link4D L))) (hbs : ∀ C∈bs,C⊆renyiSlab m) :
    (L 0:ℝ)^2 * (∫ U, centeredSlabEnergy b U *
      centeredSlabEnergy b (timeShiftConfig ((2*m:ℕ):ZMod (L 0)) U)
        ∂wilsonMeasure 2 L b) ≤
      (L 0:ℝ)^2 * (∫ U,(blockHeatBath 2 b (renyiSlab m) (centeredSlabEnergy b) U)^2
        ∂wilsonMeasure 2 L b) ∧
    (L 0:ℝ)^2 * (∫ U,(blockHeatBath 2 b (renyiSlab m) (centeredSlabEnergy b) U)^2
        ∂wilsonMeasure 2 L b) ≤
      (L 0:ℝ)^2 * (∫ U,(applyHeatBaths b bs (centeredSlabEnergy b) U)^2 ∂wilsonMeasure 2 L b) := by
  obtain ⟨h₁,h₂⟩ := centeredSlabEnergy_heatBath_bound hL hm b bs hbs
  exact ⟨mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) (sq_nonneg _),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
