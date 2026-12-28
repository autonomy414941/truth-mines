module

public import TruthMines.Results.FiveBody.Passage

/-!
# Fast-visit estimate on a stopped Newtonian trajectory

All derivatives, the energy bound and persistence of the closest pair
are consequences of the equations and the stopping estimates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

def inward (X : System) (m : Masses) (t : ℝ) :=
  ENNReal.ofReal (incomingWeight (X.momentum m t) ‖X.rotation m t‖ * (-X.rate m t))

def HitsInterior (X : System) (m : Masses) (Q c : ℝ) :=
  X.size m c ≤ 1 ∧ 4*Q < X.clearance₃ m c

namespace Passage

variable {C K H t₀ : ℝ} {f g : ℝ → ENNReal}

set_option maxHeartbeats 600000 in
theorem fast (h : Passage hm p q u a b Q v U E) (hv : 0 < v) (hu : 0 < U)
    (hC : 0 < C) (hH : 4 ≤ H) (hK : 4 ≤ K) (hc : c ∈ Icc a b) (ht : t₀ ∈ Icc a b)
    (m : Masses) (hm' : m = labelMasses M hm p) (X : System) (hX : X = labeled q u p)
    (hU : 2*m.triple.μ*U ≤ C) (hA : 128*momentumLimit hm p E ≤ K)
    (hF : 128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K)
    (hL : (b-a)*(88*m.outer.total/Q^3)*(C*v) ≤ 1)
    (hs : 2*(U*v)*(4*m.extent/(m.triple.μ⁻¹*(H/2))) ≤ 3*Q)
    (h₀ : X.Closest m t₀) (h₁ : H ≤ 1+‖X.momentum m t₀‖)
    (h₂ : K < (1+‖X.momentum m t₀‖)*‖X.rotation m t₀‖) (hi : HitsInterior X m Q c)
    (hf : ∀ t ∈ Icc a b, X.Strict m t →
      f t ≤ ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) v (q t) (u t)))
    (hg : ∀ t ∈ Icc a b, X.Strict m t → H/4 ≤ ‖X.momentum m t‖ →
      1 ≤ X.size m t → X.rate m t < 0 → inward X m t ≤ g t) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  subst m X
  let m := labelMasses M hm p
  let X := labeled q u p
  let w := ‖X.momentum m t₀‖
  let L := ‖X.rotation m t₀‖/2
  have hw : H/2 ≤ w := by unfold w; linarith
  have hw' : 1 ≤ w := by linarith
  have hp := m.triple.μ_pos
  have hρ := inv_pos.mpr hp
  have ht' := m.total_pos
  have hE := (abs_nonneg _).trans (h.energy t₀ ht)
  have he := momentumLimit_nonneg hm p hE
  have h₃ : K < 4*w*L := by
    refine h₂.trans_le ?_
    change (1+w)*‖X.rotation m t₀‖ ≤ _
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hw' (norm_nonneg (X.rotation m t₀))]
  have hl : 0 < L := pos_of_mul_pos_right (lt_trans (by linarith : 0 < K) h₃) (by linarith)
  have hb : w ≤ C*v := by
    apply ((h.speed t₀ ht h₀).messenger).trans
    linarith only [mul_le_mul_of_nonneg_right hU hv.le]
  have hT : (b-a)*(88*m.outer.total/Q^3) ≤ L := by
    apply le_of_mul_le_mul_right _ (mul_pos hC hv)
    linarith only [hL,h₃,hK,mul_le_mul_of_nonneg_right hb hl.le]
  have hgap := System.gap_change hc.1
    (fun s hz => h.newton s (Icc_subset_Icc_right hc.2 hz))
    (fun s hz => h.outer s (Icc_subset_Icc_right hc.2 hz))
  refine fast_visit (m := m.pair) (x := X.x.q) (y := (X.y m).q) (z := X.innerMomentum m)
    (p := X.momentum m) (S := X.size m) (d := X.rate m) (Q := X.clearance₃ m)
    (Y := m.extent) (Z := 2*(U*v)) hc ht hw' hρ he (F := 8*m.triple.μ*m.total)
    (by positivity) hl hv hC hb (by linarith only [hA,h₃]) ?_ (by linarith only [hK,h₃]) rfl h₀
    (fun t hz => (h.newton t hz).inner.continuous.continuousWithinAt)
    (fun t hz => (h.newton t hz).momentum_cont.continuousWithinAt)
    (fun t hz => (h.newton t hz).messenger_deriv)
    (fun t hz => (System.extent_bound (h.isolated t hz).size).2)
    (by change ‖X.rotation m t₀‖ = 2*L; unfold L; ring)
    (fun t hz => (h.torque hz ht).trans hT)
    (fun t hz hc' => labeled_momentum hm p (h.isolated t hz) hc'
      (h.regular.binary_ne p hz) (h.energy t hz))
    (fun t hz hc' => (h.isolated t hz).momentum_deriv (h.newton t hz) hc'
      (h.regular.binary_ne p hz))
    h.size_deriv h.rate_cont h.entry hi.1 hi.2 (by positivity) hgap ?_ ?_ ?_
  · change 32*π*(8*m.triple.μ*m.total) < m.triple.μ⁻¹*w*L
    linarith only [hF,mul_lt_mul_of_pos_left h₃ hρ]
  · have hh : 0 < H := by linarith
    apply le_trans _ hs
    have := m.extent_pos
    gcongr
  · intro t hz hc'
    have hh := hf t hz hc'
    rwa [work_eq hm p q u t v] at hh
  · intro t hz hc' hw'' hs' hd
    exact hg t hz hc' (by linarith) hs' hd

end Passage
end TruthMines.FiveBody
