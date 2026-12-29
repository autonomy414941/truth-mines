module

public import TruthMines.Results.FiveBody.SlabTests

/-!
# Work and triple-stop tests on the same visit

At a triple stop the angular momentum is so small that a fast passage
cannot contain any of its test states. Thus a density supported on these
states can be handled by the same visit summation as the work.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

def AdmissibleWork (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (C K v t : ℝ) (cost : ENNReal) :=
  let X := labeled q u p
  let m := labelMasses M hm p
  C*v*‖X.rotation m t‖ ≤ K/4 ∨
    (X.Closest m t ∧ cost ≤ ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) v (q t) (u t)))

def MeetsSlabs (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (Q K H L t : ℝ) (cost : ENNReal) :=
  ∀ r, Slabs (labeled q u (reorder p r)) (labelMasses M hm (reorder p r)) Q K H L t cost

def Rapid (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (K H t : ℝ) (r : Fin 3 ≃ Fin 3) :=
  Selected hm p q u t r ∧ H ≤ 1+‖messenger hm (reorder p r) q u t‖ ∧
    K < (1+‖messenger hm (reorder p r) q u t‖)*‖(labeled q u p).rotation (labelMasses M hm p) t‖

namespace Passage

lemma large_spin (h : Passage hm p q u a b Q v U E)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    {t₀ : ℝ} (ht : t₀ ∈ Icc a b)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t₀)
    (hH : H ≤ 1+‖messenger hm p q u t₀‖)
    (hK : K < (1+‖messenger hm p q u t₀‖) * ‖(labeled q u p).rotation (labelMasses M hm p) t₀‖)
    (s : ℝ) (hs : s ∈ Icc a b) :
    K/4 < C*v*‖(labeled q u p).rotation (labelMasses M hm p) s‖ := by
  let m := labelMasses M hm p
  let X := labeled q u p
  have hc' := mul_pos hw.upper hw.speed
  have hh : ‖messenger hm p q u t₀‖ ≤ C*v := by
    refine ((h.speed t₀ ht hc).messenger).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (hw.relative p) hw.speed.le]
  have hu : 1+‖messenger hm p q u t₀‖ ≤ 2*(C*v) := by linarith [hw.high]
  have hf := hK.trans_le (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have he := (h.torque ht hs).trans (h.elapsed ht hb)
  have he' := (mul_le_mul_of_nonneg_right he hc'.le).trans (hw.error p).1
  have hn := mul_le_mul_of_nonneg_left (norm_sub_norm_le (X.rotation m t₀)
    (X.rotation m s)) hc'.le
  linarith only [hf,he',hn,hw.impact]

set_option maxHeartbeats 600000 in
theorem rapid_visit (h : Passage hm p q u a b Q v U E)
    (hall : ∀ r, Passage hm (reorder p r) q u a b Q v U E)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    (hc : c ∈ Icc a b) (hi : Important hm p q u Q K H L c)
    (hf : ∀ t ∈ Icc a b, f t ≠ 0 → AdmissibleWork hm p q u C K v t (f t))
    (hg : ∀ t ∈ Icc a b, MeetsSlabs hm p q u Q K H L t (g t))
    {t₀ : ℝ} (ht : t₀ ∈ Icc a b) (r : Fin 3 ≃ Fin 3)
    (hr : Rapid hm p q u K H t₀ r) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  obtain ⟨⟨hc₀,_,hcan⟩,hH,hK⟩ := hr
  let j := reorder p r
  let m := labelMasses M hm j
  let X := labeled q u j
  have hK' : K < (1+‖messenger hm j q u t₀‖) * ‖X.rotation m t₀‖ := by
    unfold X m j
    rwa [re_rotation]
  have he := (hall r).large_spin hw hb ht hc₀ hH hK'
  have hu : HitsInterior X m Q c := by
    unfold HitsInterior X m j
    rw [re_size,re_gap]
    exact hi.1
  refine (hall r).fast hw.speed hw.base hw.upper hw.high hw.impact hc ht m rfl X rfl
    (hw.relative j) (hw.energy j) (hw.impulse j)
    ((mul_le_mul_of_nonneg_right ((hall r).elapsed hc hb)
      (mul_pos hw.upper hw.speed).le).trans (hw.error j).1) (hw.path j) hc₀ hH hK' hu ?_ ?_
  · intro s hs hs'
    by_cases hz : f s = 0
    · exact hz.le.trans bot_le
    have hn := he s hs
    rw [re_rotation] at hn
    obtain ⟨hcl,hb'⟩ := (hf s hs hz).resolve_left hn.not_ge
    have hjs := strict_chart hm p r q u s hcan hcl hs'
    rwa [hjs]
  · intro s hs hcl hbig hsize hrate
    have hs' := h.spin_ceiling hc hi hw hb hs
    refine (hg s hs r ((hall r).isolated s hs) hcl.closest).1 ?_ hsize hrate (Or.inl hbig)
    rwa [re_rotation]

end Passage
end TruthMines.FiveBody
