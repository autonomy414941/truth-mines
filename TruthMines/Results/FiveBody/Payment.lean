module

public import TruthMines.Results.FiveBody.Parameters

/-!
# Reduction from hitting a stopping threshold to two occupation tests
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {C : ℝ}

structure Stopped (hm : ∀ i, 0 < m i) (A B v T : ℝ) (q u : ℝ → Config ι) : Prop where
  length : 0 ≤ T
  regular : Regular m q u (Icc 0 T)
  initial : Prepared hm A B v (q 0) (u 0)
  safe : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t)

def Payment (hm : ∀ i, 0 < m i) (A C v T : ℝ) (q u : ℝ → Config ι) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      1 ≤ ENNReal.ofReal (workFactor hm i j) *
        ∫⁻ t in Icc a T, ENNReal.ofReal (workTerm hm i j k v (q t) (u t))) ∨
    (duration C v ≤ T ∧ ∀ t ∈ Icc (T-duration C v) T, diameter (q t) i j k ≤ enlarged A v))

lemma Stopped.guard (h : Stopped hm A B v T q u) (hp : Parameters hm A B C) (hv : 0 < v) :
    ∀ t ∈ Icc 0 T, Guard hm (1/v^2) (B*v^2) (q t) (u t) :=
  fun t ht => hp.guard hv (h.safe t ht) (h.regular.free t ht)
    ((h.regular.conserve_energy ht).le.trans h.initial.1)

lemma Stopped.positions (h : Stopped hm A B v T q u) (hp : Parameters hm A B C) (hv : 0 < v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖q t‖ ≤ ‖q 0‖ + 3*(1/v^2+t*(C*v)) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have he := (h.regular.mono hsub).displacement ht.1 (hp.speed_cap hv)
    (fun s hs => h.guard hp hv s (hsub hs))
  rw [sub_zero] at he
  linarith only [he,norm_le_norm_sub_add (q t) (q 0)]

theorem Regular.payment (h : Regular m q u (Icc 0 T)) (hp : Parameters hm A B C) (hv : 0 < v)
    (h₀ : Prepared hm A B v (q 0) (u 0))
    (hh : ∃ t ∈ Icc 0 T, ∃ p, gap hm A v (q t) (u t) p ≤ 0) :
    ∃ b ∈ Ioc 0 T, Stopped hm A B v b q u ∧ Payment hm A C v b q u := by
  obtain ⟨b,hb,hs,he⟩ := h.stopping (h₀.start hv) hh
  have hst : Stopped hm A B v b q u :=
    ⟨hb.1.le,h.mono (Icc_subset_Icc_right hb.2),h₀,hs⟩
  refine ⟨b,hb,hst,?_⟩
  rcases he with ⟨i,j,hij,he⟩ | ⟨i,j,k,hij,hik,hjk,he⟩
  · obtain ⟨a,hat,hu,k,hik,hjk,hw⟩ := hst.regular.binary_charge hb.1.le hv hij
      (hp.large i j) hs (h₀.2.1 i j hij) he
    exact ⟨i,j,k,hij,hik,hjk,Or.inl ⟨a,hat,hu,hw⟩⟩
  · exact ⟨i,j,k,hij,hik,hjk,Or.inr (hst.regular.triple_stop hb.1.le (hp.speed_cap hv)
      (hst.guard hp hv) (hp.duration_pos hv) (hp.times_speed hv).le
      (h₀.2.2 i j k hij hik hjk) he.le)⟩

end TruthMines.FiveBody
