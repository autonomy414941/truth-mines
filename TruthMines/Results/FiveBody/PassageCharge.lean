module

public import TruthMines.Results.FiveBody.VisitBill

/-!
# The fast and slow alternatives on the same pair of incoming slabs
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

theorem Passage.charge (hall : ∀ r, Passage hm (reorder p r) q u a b Q v U E)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    (hc : c ∈ Icc a b) (hi : Important hm p q u Q K H L c)
    (hf : ∀ t ∈ Icc a b, f t ≠ 0 → AdmissibleWork hm p q u C K v t (f t))
    (hg : ∀ t ∈ Icc a b, MeetsSlabs hm p q u Q K H L t (g t)) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ (∫⁻ t in Icc a b, g t) ∨
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc a b, g t := by
  have h := hall (Equiv.refl _)
  rw [same_order] at h
  by_cases he : ∃ t ∈ Icc a b, ∃ r, Rapid hm p q u K H t r
  · obtain ⟨s,hs,r,hr⟩ := he
    exact Or.inr (h.rapid_visit hall hw hb hc hi hf hg hs r hr)
  left
  let X := labeled q u p
  let m := labelMasses M hm p
  refine h.slow (by linarith [hw.high]) (by linarith [hw.impact]) hc m rfl X rfl
    ((h.elapsed hc hb).trans (hw.error p).2.1) hi.1 hi.2.2 ?_ ?_ ?_
  · intro s hs r hr hu
    exact le_of_not_gt (fun hn => he ⟨s,hs,r,hr,hu,hn⟩)
  · intro s hs r hr hrot hsize hrate
    have hh := (hg s hs r ((hall r).isolated s hs) hr.1).1
    unfold inward at hh
    rw [re_size,re_rate hm p r q u s h.regular hs,re_rotation] at hh
    exact hh (h.spin_ceiling hc hi hw hb hs) hsize hrate (Or.inr hrot)
  · intro s hs r hr hrot hgap i hrate
    have hh := (hg s hs r ((hall r).isolated s hs) hr.1).2
    simp only [re_rotation,re_gap,re_edge_rate] at hh
    exact hh hrot hgap i hrate

theorem Stopped.sum_charges [DecidableEq ι] {A B : ℝ} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B U) (hz : Box M E (q 0,u 0)) (hT : T ≤ E)
    (hw : VisitConstants hm E v U Q C K H L)
    (h₀ : (labeled q u p).clearance₃ (labelMasses M hm p) 0 < Q)
    {s : Set ℝ} (hs : ∀ t ∈ s, t ∈ Icc 0 T ∧ Important hm p q u Q K H L t)
    (hf : ∀ t ∈ Icc 0 T, f t ≠ 0 → AdmissibleWork hm p q u C K v t (f t))
    (hg : ∀ t ∈ Icc 0 T, MeetsSlabs hm p q u Q K H L t (g t)) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ (∫⁻ t in Icc 0 T, g t) ∨
    (∫⁻ t in s, f t) ≤ ENNReal.ofReal (512000*π*C^6) * ∫⁻ t in Icc 0 T, g t := by
  let X := labeled q u p
  let m := labelMasses M hm p
  have hn t ht := h.regular.newton hm p (t := t) ht
  have hQ : 0 < Q := lt_of_lt_of_le (by have := hw.speed; positivity) hw.outer
  have hS : ContinuousOn (X.size m) (Icc 0 T) := fun t ht =>
    ((hn t ht).size_deriv (h.regular.binary_ne p ht)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (X.clearance₃ m) (Icc 0 T) := fun t ht =>
    (hn t ht).clearance_cont.continuousWithinAt
  apply sum_incoming hS hD h₀ _ f g
  · rintro a b hab hi he ⟨c,hc,hc'⟩
    have hsub : Icc a b ⊆ Icc 0 T := fun _ hh => (hi hh).1
    have ha := (hsub (left_mem_Icc.mpr hab.le)).1
    have hb := (hsub (right_mem_Icc.mpr hab.le)).2
    exact Passage.charge (h.passage hp hw.speed hz hw.isolated hw.outer hi he) hw
      (by linarith) (Ioc_subset_Icc_self hc') (hs c hc).2
      (fun t ht => hf t (hsub ht)) (fun t ht => hg t (hsub ht))
  · intro t ht
    obtain ⟨ht',⟨hs',hq'⟩,_⟩ := hs t ht
    exact ⟨ht',hs'.trans_lt (by norm_num),lt_trans (by linarith) hq'⟩

end TruthMines.FiveBody
