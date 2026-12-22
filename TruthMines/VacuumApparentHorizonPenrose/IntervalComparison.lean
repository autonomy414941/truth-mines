module

public import TruthMines.VacuumApparentHorizonPenrose.AxisymmetricVacuumODE

/-!
# Two comparison lemmas for the interval certificate

At a first contact with finitely many smooth faces, a strictly negative
derivative of each active face is impossible. The signed diagonal of the
Jacobian is kept when estimating the outward derivative on a face.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


namespace Enclosure

lemma no_first_contact {ι : Type} [Finite ι] {E : ι → ℝ → ℝ}
    (hc : ∀ j, Continuous (E j)) (h0 : ∀ j, E j 0 < 0)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, E j s ≤ 0) → ∀ j, E j s = 0 →
      ∃ d < (0 : ℝ), HasDerivAt (E j) d s) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, E j s < 0 := by
  intro s hs j
  by_contra! hpos
  let C := Icc (0 : ℝ) 1 ∩ ⋃ i, {t | 0 ≤ E i t}
  have hk : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_iUnion_of_finite
      fun i => isClosed_le continuous_const (hc i))
  have hsC : s ∈ C := ⟨hs,mem_iUnion.mpr ⟨j,hpos⟩⟩
  obtain ⟨a,ha,hmin⟩ := hk.exists_isLeast ⟨s,hsC⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha.2
  change 0 ≤ E i a at hi
  have ha0 : 0 < a := ha.1.1.lt_of_ne fun he =>
    (h0 i).not_ge (he.symm ▸ hi)
  have hlt : ∀ u ∈ Ico 0 a, ∀ k, E k u < 0 := by
    intro u hu k
    by_contra! h
    have hm : u ∈ C :=
      ⟨⟨hu.1,hu.2.le.trans ha.1.2⟩, mem_iUnion.mpr ⟨k,h⟩⟩
    exact hu.2.not_ge (hmin hm)
  have hle (k : ι) : E k a ≤ 0 := by
    have hsub : Ico 0 a ⊆ {u | E k u ≤ 0} := fun u hu => (hlt u hu k).le
    have he := closure_minimal hsub (isClosed_le (hc k) continuous_const)
    rw [closure_Ico ha0.ne] at he
    exact he ⟨ha0.le,le_rfl⟩
  have hei := le_antisymm (hle i) hi
  obtain ⟨d,hneg,hder⟩ := hd a ha.1 hle i hei
  have hslope := ((hasDerivAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsLT_le_nhdsNE a)).eventually (gt_mem_nhds hneg)
  have hu0 : ∀ᶠ u in 𝓝[<] a, 0 < u :=
    (eventually_gt_nhds ha0).filter_mono nhdsWithin_le_nhds
  have hua : ∀ᶠ u in 𝓝[<] a, u < a := self_mem_nhdsWithin
  obtain ⟨u,hsl,hlo,hhi⟩ := (hslope.and (hu0.and hua)).exists
  change slope (E i) a u < 0 at hsl
  rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr hhi)] at hsl
  linarith only [hsl,hei,hlt u ⟨hlo.le,hhi⟩ i]

def inBox (p w y : AxVec5) : Prop := ∀ j, |y j - p j| ≤ w j

def basis (i : Fin 5) : AxVec5 := Pi.single i 1

def offSum (i : Fin 5) (L w : AxVec5) :=
  ∑ j ∈ Finset.univ.erase i, L j * w j

/-- The checker bounds each column of the derivative on the whole row box. -/
def rowBounds (F : AxVec5 → ℝ) (p w : AxVec5) (i : Fin 5) (D : ℝ) (L : AxVec5) : Prop :=
  ∀ z, inBox p w z → ∃ J : AxVec5 →L[ℝ] ℝ, HasFDerivAt F J z ∧
    J (basis i) ≤ D ∧ ∀ j ≠ i, |J (basis j)| ≤ L j

private lemma row_mvt {F : AxVec5 → ℝ} {p w y : AxVec5} {i : Fin 5} {D : ℝ}
    {L : AxVec5} (hr : rowBounds F p w i D L) (hy : inBox p w y) :
    ∃ J : AxVec5 →L[ℝ] ℝ, F y - F p = J (y - p) ∧
      J (basis i) ≤ D ∧ ∀ j ≠ i, |J (basis j)| ≤ L j := by
  let z (t : ℝ) := p + t • (y - p)
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : inBox p w (z t) := by
    intro j
    simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,add_sub_cancel_left,
      abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hy j)
  have hd (t : ℝ) : HasDerivAt z (y-p) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y-p)).const_add p)
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (F ∘ z) t := by
    obtain ⟨_,hJ,_,_⟩ := hr _ (hz t ht)
    exact (hJ.comp_hasDerivAt t (hd t)).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (F ∘ z) (show (0 : ℝ) < 1 by norm_num)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  obtain ⟨J,hJ,hD,hL⟩ := hr _ (hz t (Ioo_subset_Icc_self ht))
  rw [(hJ.comp_hasDerivAt _ (hd t)).deriv] at he
  refine ⟨J,?_,hD,hL⟩
  simpa [z] using he.symm

theorem signed_row_bound {F : AxVec5 → ℝ} {p w y : AxVec5} {i : Fin 5} {D : ℝ}
    {L : AxVec5} (hr : rowBounds F p w i D L) (hy : inBox p w y)
    {σ : ℝ} (hs : |σ| = 1) (hpos : 0 ≤ σ * (y i - p i)) :
    σ * (F y - F p) ≤ D * (σ * (y i - p i)) + offSum i L w := by
  obtain ⟨J,he,hD,hL⟩ := row_mvt hr hy
  have hspl : y-p = ∑ j, (y j - p j) • basis j := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  rw [he,hspl,map_sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  apply add_le_add
  · rw [map_smul,smul_eq_mul]
    exact (show σ * ((y i - p i) * J (basis i)) = J (basis i) * (σ * (y i - p i)) by ring).trans_le
      (mul_le_mul_of_nonneg_right hD hpos)
  · apply Finset.sum_le_sum
    intro j hj
    rw [map_smul,smul_eq_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,hs,one_mul,abs_mul,mul_comm]
    exact mul_le_mul (hL j (Finset.mem_erase.mp hj).1) (hy j) (abs_nonneg _)
      ((abs_nonneg _).trans (hL j (Finset.mem_erase.mp hj).1))

end Enclosure

end TruthMines.VacuumApparentHorizonPenrose
