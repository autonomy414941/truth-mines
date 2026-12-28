/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianPoleShear5
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

def meridianShearBelt (S : CompactT2HorizonShell3) (g : Sym2Field5) (y : ℝ)
    (i : Fin 2) : ℝ :=
  meridianHorizontalNumerator5 S g (Real.arccos y) i /
    (Real.sin (Real.arccos y)*(meridianOrbitGram5 S g (Real.arccos y)).det)

def meridianPoleSquare (lower : Bool) (y : ℝ) : ℝ :=
  if lower then (1+y)/(1-y) else (1-y)/(1+y)

def meridianPoleDomain (lower : Bool) : Set ℝ :=
  if lower then Ico (-1:ℝ) 1 else Ioc (-1:ℝ) 1

lemma meridianPoleSquare_smooth (lower : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (meridianPoleSquare lower) (meridianPoleDomain lower) := by
  cases lower
  · exact (contDiffOn_const.sub contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
      fun y (hy : y∈Ioc (-1:ℝ) 1) => by linarith [hy.1]
  · exact (contDiffOn_const.add contDiffOn_id).div (contDiffOn_const.sub contDiffOn_id)
      fun y (hy : y∈Ico (-1:ℝ) 1) => by linarith [hy.2]

lemma meridianPoleSquare_nonneg (lower : Bool) :
    MapsTo (meridianPoleSquare lower) (meridianPoleDomain lower) (Ici 0) := by
  cases lower
  · intro y (hy : y∈Ioc (-1:ℝ) 1)
    exact div_nonneg (by linarith [hy.2]) (by linarith [hy.1])
  · intro y (hy : y∈Ico (-1:ℝ) 1)
    exact div_nonneg (by linarith [hy.1]) (by linarith [hy.2])

lemma meridianPoleSquare_pos (lower : Bool) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) :
    0<meridianPoleSquare lower y := by
  cases lower
  · exact div_pos (by linarith [hy.2]) (by linarith [hy.1])
  · exact div_pos (by linarith [hy.1]) (by linarith [hy.2])

lemma meridianPoleAngle_sqrt_eq_arccos (lower : Bool) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) :
    meridianPoleAngle lower (Real.sqrt (meridianPoleSquare lower y))=Real.arccos y := by
  have ht := Real.sqrt_pos.mpr (meridianPoleSquare_pos lower hy)
  have hθ := meridianPoleAngle_belt (lower:=lower) ht
  have hc : Real.cos (meridianPoleAngle lower (Real.sqrt (meridianPoleSquare lower y)))=y := by
    rw [cos_meridianPoleAngle,Real.sq_sqrt (meridianPoleSquare_pos lower hy).le]
    have h₁ : 0<1+y := by linarith [hy.1]
    have h₂ : 0<1-y := by linarith [hy.2]
    cases lower <;> simp [meridianPoleSquare] <;> field_simp [h₁.ne',h₂.ne'] <;> ring
  calc
    _ = Real.arccos (Real.cos (meridianPoleAngle lower (Real.sqrt (meridianPoleSquare lower y)))) :=
      (Real.arccos_cos hθ.1.le hθ.2.le).symm
    _ = _ := by rw [hc]

/-- Smooth global meridian coefficient extending the actual
horizontalizing shear on every principal orbit. -/
theorem exists_smooth_meridianShear
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (i : Fin 2) :
    ∃ L : ℝ→ℝ, ContDiffOn ℝ (⊤ : ℕ∞) L (Icc (-1:ℝ) 1) ∧
      ∀ y∈Ioo (-1:ℝ) 1,L y=meridianShearBelt S g y i := by
  obtain ⟨fp,hfp,hfpe,hfpeq⟩ := exists_meridianPoleShear D false i
  obtain ⟨fm,hfm,hfme,hfmeq⟩ := exists_meridianPoleShear D true i
  let Lp := fun y => fp (Real.sqrt (meridianPoleSquare false y))
  let Lm := fun y => fm (Real.sqrt (meridianPoleSquare true y))
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) Lp (Ioc (-1:ℝ) 1) :=
    (contDiffOn_Ici_comp_sqrt_of_even hfp hfpe).comp
      (meridianPoleSquare_smooth false) (meridianPoleSquare_nonneg false)
  have hm : ContDiffOn ℝ (⊤ : ℕ∞) Lm (Ico (-1:ℝ) 1) :=
    (contDiffOn_Ici_comp_sqrt_of_even hfm hfme).comp
      (meridianPoleSquare_smooth true) (meridianPoleSquare_nonneg true)
  have hpeq (y : ℝ) (hy : y∈Ioo (-1:ℝ) 1) : Lp y=meridianShearBelt S g y i := by
    unfold Lp
    rw [hfpeq _ (Real.sqrt_pos.mpr (meridianPoleSquare_pos false hy)),meridianPoleAngle_sqrt_eq_arccos false hy]
    rfl
  have hmeq (y : ℝ) (hy : y∈Ioo (-1:ℝ) 1) : Lm y=meridianShearBelt S g y i := by
    unfold Lm
    rw [hfmeq _ (Real.sqrt_pos.mpr (meridianPoleSquare_pos true hy)),meridianPoleAngle_sqrt_eq_arccos true hy]
    rfl
  let L := fun y => if 0≤y then Lp y else Lm y
  have hLp : ContDiffOn ℝ (⊤ : ℕ∞) L (Ioc (-1:ℝ) 1) := by
    refine hp.congr fun y hy => ?_
    by_cases h : 0≤y
    · simp [L,h]
    · rw [show L y=Lm y from ite_eq_right h,hmeq y ⟨hy.1,by linarith⟩,hpeq y ⟨hy.1,by linarith⟩]
  have hLm : ContDiffOn ℝ (⊤ : ℕ∞) L (Ico (-1:ℝ) 1) := by
    refine hm.congr fun y hy => ?_
    by_cases h : 0≤y
    · rw [show L y=Lp y from ite_eq_left h,hmeq y ⟨by linarith,hy.2⟩,hpeq y ⟨by linarith,hy.2⟩]
    · simp [L,h]
  refine ⟨L,?_,fun y hy => by by_cases h : 0≤y <;> simp [L,h,hpeq y hy,hmeq y hy]⟩
  intro y hy
  by_cases h : -1<y
  · have hh := hLp y ⟨h,hy.2⟩
    have he : Ioc (-1:ℝ) 1=Icc (-1:ℝ) 1∩Ioi (-1:ℝ) := by
      ext t
      change (-1<t ∧ t≤1) ↔ ((-1≤t ∧ t≤1) ∧ -1<t)
      exact ⟨fun h=>⟨⟨h.1.le,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
    rw [he] at hh
    exact (contDiffWithinAt_inter (isOpen_Ioi.mem_nhds h)).mp hh
  · have hh := hLm y ⟨hy.1,by linarith [hy.1,hy.2]⟩
    have he : Ico (-1:ℝ) 1=Icc (-1:ℝ) 1∩Iio (1:ℝ) := by
      ext t
      change (-1≤t ∧ t<1) ↔ ((-1≤t ∧ t≤1) ∧ t<1)
      exact ⟨fun h=>⟨⟨h.1,h.2.le⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
    rw [he] at hh
    exact (contDiffWithinAt_inter (isOpen_Iio.mem_nhds (by linarith [hy.1,hy.2] : y<1))).mp hh

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
