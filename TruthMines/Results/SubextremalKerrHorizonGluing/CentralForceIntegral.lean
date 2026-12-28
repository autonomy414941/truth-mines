module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralForceSupport

/-!
# Additivity and transformation of separated torsion moments

The actual continuous force has no contribution outside the
disjoint time windows. Its full integral is therefore the
sum of the exact moments, with covector transformation on
the overlap and zero contribution on the opposite quiet cap.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

def timeForce (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (i : Fin 4) (p : Pt2) (t : ℝ) :=
  pack.instantForce a C c x i (mkVec4 0 t p.1 p.2)

lemma timePoint_cont (p : Pt2) : Continuous (fun t : ℝ=>mkVec4 0 t p.1 p.2) := by
  convert (continuous_const.add (continuous_id.smul continuous_const) :
    Continuous (fun t : ℝ=>mkVec4 0 0 p.1 p.2+t•basisVec4 1)) using 1
  funext t
  ext j
  fin_cases j <;> simp [basisVec4_apply]

theorem timeForce_cont {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (c : Bool) (x : X)
    (h : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (ht : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (i : Fin 4) {p : Pt2} (hp : normSq2 p<4) :
    ContinuousOn (pack.timeForce a C c x i p) (Ioo lo hi) := by
  have hD : Continuous density := Real.continuous_exp.comp (coordCLM4 1).continuous
  apply (h.force_continuous ht (fun z _=>pack.metricField_pos c x z) i hD.continuousOn).comp
    (timePoint_cont p).continuousOn
  intro t ht'
  exact ⟨by simpa using ht',by simpa [normSq2] using hp⟩

/-- Integration over the disjoint windows is exact, including
the quiet intervals between them. -/
theorem force_integral {a : X→ℝ} {C : Bool→Data X} {lo hi l r : ℝ} (c : Bool) (x : X)
    (hB : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hlog : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).logD 1 z=pack.expense c x z)
    (ht : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (hl : lo<l) (hr : r<hi) (hlr : l≤r)
    (hlo : ∀ j,l≤(pack.W j).center-1/4) (hhi : ∀ j,(pack.W j).center+1/4≤r)
    {p : Pt2} (hp : normSq2 p<4) (i : Fin 4) (hi' : i=2 ∨ i=3) :
    (∫ t in l..r,pack.timeForce a C c x i p t)=∑ j : Fin n,pack.windowMoment a C c x j i p := by
  classical
  let F := pack.timeForce a C c x i p
  let S (j : Fin n) := Ioc ((pack.W j).center-1/4) ((pack.W j).center+1/4)
  let G (j : Fin n) := (S j).indicator F
  have hS (j : Fin n) : S j⊆Ioc l r := Ioc_subset_Ioc (hlo j) (hhi j)
  have hG (j : Fin n) : Function.support (G j)⊆S j := by
    intro t ht'
    by_contra hn
    exact ht' (indicator_of_notMem hn _)
  have hsep {j k : Fin n} (hjk : j≠k) {t : ℝ} (hj : t∈S j) : t∉S k := by
    intro hk
    have h := pack.separated j k hjk
    change (pack.W j).center-1/4<t ∧ t≤(pack.W j).center+1/4 at hj
    change (pack.W k).center-1/4<t ∧ t≤(pack.W k).center+1/4 at hk
    rcases le_total (pack.W j).center (pack.W k).center with hle|hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      linarith [hj.2,hk.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      linarith [hj.1,hk.2]
  have hcongr (t : ℝ) (ht' : t∈uIcc l r) : F t=∑ j : Fin n,G j t := by
    by_cases h : ∃ j,t∈S j
    · obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j]
      · exact (indicator_of_mem hj _).symm
      · intro k _ hkj
        exact indicator_of_notMem (hsep hkj.symm hj) _
      · simp
    · have hnot (j : Fin n) : t∉S j := fun hj=>h ⟨j,hj⟩
      have hoff (j : Fin n) : 1/16 < |(mkVec4 0 t p.1 p.2) 1-(pack.W j).center| := by
        rw [mkVec4_one]
        by_contra hn
        have hb := abs_le.mp (le_of_not_gt hn)
        apply hnot j
        exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
      rw [uIcc_of_le hlr] at ht'
      have hz : mkVec4 0 t p.1 p.2∈cylH4 lo hi :=
        ⟨by simpa using ⟨hl.trans_le ht'.1,ht'.2.trans_lt hr⟩,by simpa [normSq2] using hp⟩
      obtain ⟨hx,hy⟩ := pack.off_force c x hB hlog hz hoff
      have hz' : F t=0 := by rcases hi' with rfl|rfl; exact hx; exact hy
      rw [hz',Finset.sum_eq_zero (fun j _=>indicator_of_notMem (hnot j) _)]
  have hF : IntervalIntegrable F volume l r :=
    ((pack.timeForce_cont c x hB ht i hp).mono (show uIcc l r⊆Ioo lo hi from by
      rw [uIcc_of_le hlr]; exact fun t h=>⟨hl.trans_le h.1,h.2.trans_lt hr⟩)).intervalIntegrable
  have hI (j : Fin n) : IntervalIntegrable (G j) volume l r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp hF).indicator measurableSet_Ioc)
  change (∫ t in l..r,F t)=_
  rw [intervalIntegral.integral_congr hcongr,intervalIntegral.integral_finsetSum (fun j _=>hI j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_eq_integral_of_support_subset ((hG j).trans (hS j)),
    show G j=(S j).indicator F from rfl,integral_indicator measurableSet_Ioc]
  have hh : (pack.W j).center-1/4≤(pack.W j).center+1/4 := by linarith
  rw [← intervalIntegral.integral_of_le hh]
  unfold windowMoment
  have he : (fun t=>pack.instantForce a C c x i (windowPoint (pack.W j).center t p))=
      (fun t=>F (t+(pack.W j).center)) := by funext t; unfold F timeForce windowPoint; rw [add_comm]
  rw [he,intervalIntegral.integral_comp_add_right]
  rw [show -(1/4:ℝ)+(pack.W j).center=(pack.W j).center-1/4 by ring,
    show (1/4:ℝ)+(pack.W j).center=(pack.W j).center+1/4 by ring]

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
