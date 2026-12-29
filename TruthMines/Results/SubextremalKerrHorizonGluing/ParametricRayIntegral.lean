module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TransportFields

/-!
# Sobolev-parametric ray integrals

A smooth path in a fixed angular Sobolev space may be integrated
between a moving initial cut and a generator point, including a
backwards interval or coinciding endpoints. Evaluation commutes
with the integral exactly.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Parametric TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.ODE.Volterra (primitive time time_cont coe_time)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s : ℕ} {a : X→ℝ} {f : Field X}

def rayIntegral (a : X→ℝ) (f : Field X) (x : X) (z : Vec4) :=
  ∫ t in a x..(z 1),f x (mkVec4 0 t (z 2) (z 3))

theorem Rep.rayIntegral (hf : Rep P s f) (ha : ContDiff ℝ ∞ a)
    (ha₀ : a 0∈Ioo P.lo P.hi) :
    Rep P s (rayIntegral a f) := by
  obtain ⟨U,hU,h⟩ := hf
  let W (q : X×ℝ) := evaluate (F:=H s) (1 : unitInterval) (primitive (sample ha hU q))
  have hW : ContDiff ℝ ∞ W :=
    (evaluate (F:=H s) (1 : unitInterval)).contDiff.comp ((primitive (Y:=H s)).contDiff.comp (sample_smooth ha hU))
  refine ⟨W,hW,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp h,ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀)]
    with x hx hax
  intro z hz
  let d := z 1-a x
  let e := eval (s:=s+5) (by omega) P.chart (angle z)
  let g : ℝ→ℝ := fun t=>f x (mkVec4 0 t (z 2) (z 3))
  let V := sample ha hU (x,z 1)
  have hV : Continuous (fun t : ℝ=>V (time t)) := V.continuous.comp time_cont
  have he : read P W x z=∫ t in (0:ℝ)..1,e (V (time t)) := by
    change e (∫ t in (0:ℝ)..1,V (time t))=_
    exact (e.intervalIntegral_comp_comm (hV.intervalIntegrable _ _)).symm
  rw [he]
  have hAffine : ∀ t∈Icc (0:ℝ) 1, d*t+a x ∈ Ioo P.lo P.hi := by
    intro t ht
    have heq : d*t+a x=(1-t)*a x+t*z 1 := by unfold d; ring
    rw [heq]
    exact convex_Ioo _ _ hax hz.1.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcongr : (∫ t in (0:ℝ)..1,e (V (time t)))=∫ t in (0:ℝ)..1,d*g (d*t+a x) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hw : mkVec4 0 (d*t+a x) (z 2) (z 3)∈P.face := by
      exact ⟨⟨by simpa using hAffine t ht,by simpa [normSq2] using hz.1.2⟩,rfl⟩
    change e (V (time t))=d*g (d*t+a x)
    rw [show V=sample ha hU (x,z 1) from rfl,sample_apply,coe_time ht,map_smul,smul_eq_mul]
    unfold g
    have hh := hx _ hw
    simp only [read,angle,mkVec4_one,mkVec4_two,mkVec4_three] at hh
    rw [hh]
    rfl
  rw [hcongr]
  by_cases hd : d=0
  · have hh : z 1=a x := sub_eq_zero.mp hd
    rw [hd]
    simp only [zero_mul,intervalIntegral.integral_zero]
    unfold Collar.rayIntegral
    rw [hh,intervalIntegral.integral_same]
  · have hsub := intervalIntegral.integral_comp_mul_add (a:=(0:ℝ)) (b:=1) (f:=g) hd (a x)
    simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at hsub
    rw [show d+a x=z 1 by dsimp [d]; ring] at hsub
    rw [intervalIntegral.integral_const_mul,hsub,← mul_assoc,mul_inv_cancel₀ hd,one_mul]
    rfl

end TruthMines.SubextremalKerrHorizonGluing.Collar
