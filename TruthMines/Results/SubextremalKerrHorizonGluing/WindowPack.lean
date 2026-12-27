module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowFamily

/-!
# A finite collection of disjoint genuine nonlinear windows

All controls act on separate generator intervals. The combined
determinant-one shape is the round shape plus the individual
compact deviations, so no noncommuting matrix-product terms occur.
The logarithmic-lapse rate is the sum of the optical costs of the
individual windows.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff BigOperators

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

lemma rep_finset_sum {ι : Type} {P : Patch} (T : Finset ι) {F : ι→Collar.Field X}
    (hF : ∀ i∈T,Rep P s (F i)) : Rep P s (fun x z=>∑ i∈T,F i x z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Rep.const 0
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (hF i (mem_insert_self _ _)).add (ih (fun j hj=>hF j (mem_insert_of_mem hj)))

lemma roundMetric_rep (P : Patch) (i : Fin 3) :
    Rep (X:=X) P s (fun _ z=>roundMetric (angle z) i) := by
  have h : Rep (X:=X) P s (fun _ z=>roundAreaWeight2 (angle z)) := by
    simpa only [mul_one] using ((CutRep.const (X:=X) (b:=P.chart) (s:=s) 1).coeff contDiff_roundAreaWeight2).slab P rfl
  fin_cases i
  · simpa [roundMetric] using h
  · simpa [roundMetric] using (Rep.const (X:=X) (P:=P) (s:=s) 0)
  · simpa [roundMetric] using h

structure WindowPack (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (s n : ℕ) where
  W : Fin n→SphereWindow X s
  separated : ∀ i j,i≠j→1/2 ≤ |(W i).center-(W j).center|

namespace WindowPack

variable {n : ℕ} (pack : WindowPack X s n)

def shape (c : Bool) (x : X) (z : Vec4) : Fin 3→ℝ :=
  roundMetric (angle z)+(∑ i : Fin n,((pack.W i).shape c x z-roundMetric (angle z)))

def expense (c : Bool) (x : X) (z : Vec4) :=
  1/4+(∑ i : Fin n,(((pack.W i).rhoV c x z)^2/4))

lemma neighbors_off {i j : Fin n} (hij : i≠j) {z : Vec4}
    (hz : |z 1-(pack.W i).center|≤1/4) :
    1/16 < |z 1-(pack.W j).center| := by
  have h := pack.separated i j hij
  have he : |(pack.W i).center-(pack.W j).center|≤
      |z 1-(pack.W i).center|+|z 1-(pack.W j).center| := by
    have hh := abs_sub_le ((pack.W i).center) (z 1) ((pack.W j).center)
    simpa only [abs_sub_comm (pack.W i).center (z 1)] using hh
  linarith

theorem shape_window (c : Bool) (x : X) (i : Fin n) {z : Vec4}
    (hz : |z 1-(pack.W i).center|≤1/4) :
    pack.shape c x z=(pack.W i).shape c x z := by
  unfold shape
  rw [Finset.sum_eq_single i]
  · abel
  · intro j hj hji
    rw [(pack.W j).shape_off c x (pack.neighbors_off hji.symm hz),sub_self]
  · simp

theorem shape_round (c : Bool) (x : X) {z : Vec4}
    (hz : ∀ i,1/16 < |z 1-(pack.W i).center|) :
    pack.shape c x z=roundMetric (angle z) := by
  unfold shape
  have h : (∑ i : Fin n,((pack.W i).shape c x z-roundMetric (angle z)))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [(pack.W i).shape_off c x (hz i),sub_self]
  rw [h,add_zero]

theorem expense_window (c : Bool) (x : X) (i : Fin n) {z : Vec4}
    (hz : |z 1-(pack.W i).center|≤1/4) :
    pack.expense c x z=(1+((pack.W i).rhoV c x z)^2)/4 := by
  unfold expense
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    rw [(pack.W j).rhoV_off c x (pack.neighbors_off hji.symm hz)]
    norm_num
  · simp

theorem expense_round (c : Bool) (x : X) {z : Vec4}
    (hz : ∀ i,1/16 < |z 1-(pack.W i).center|) :
    pack.expense c x z=1/4 := by
  unfold expense
  have h : (∑ i : Fin n,(((pack.W i).rhoV c x z)^2/4))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [(pack.W i).rhoV_off c x (hz i)]
    norm_num
  rw [h,add_zero]

theorem shape_det (c : Bool) (x : X) (z : Vec4) :
    angularDet (pack.shape c x z)=(roundAreaWeight2 (angle z))^2 := by
  classical
  by_cases h : ∃ i,|z 1-(pack.W i).center|≤1/4
  · obtain ⟨i,hi⟩ := h
    rw [pack.shape_window c x i hi,(pack.W i).shape_det]
  · push Not at h
    rw [pack.shape_round c x (fun i=>lt_trans (by norm_num : (1/16:ℝ)<1/4) (h i)),roundMetric_det]

theorem shape_pos (c : Bool) (x : X) (z : Vec4) : 0<pack.shape c x z 0 := by
  classical
  by_cases h : ∃ i,|z 1-(pack.W i).center|≤1/4
  · obtain ⟨i,hi⟩ := h
    rw [pack.shape_window c x i hi]
    exact (pack.W i).shape_pos c x z
  · push Not at h
    rw [pack.shape_round c x (fun i=>lt_trans (by norm_num : (1/16:ℝ)<1/4) (h i))]
    simpa [roundMetric] using roundAreaWeight2_pos (angle z)

theorem shape_rep (P : Patch) (i : Fin 3) :
    Rep P s (fun x z=>pack.shape P.chart x z i) := by
  have h := roundMetric_rep (X:=X) (s:=s) P i
  have hh : Rep P s (fun x z=>∑ j : Fin n,((pack.W j).shape P.chart x z i-roundMetric (angle z) i)) :=
    rep_finset_sum Finset.univ (fun j _=>((pack.W j).shape_rep P i).sub h)
  simpa [shape,Finset.sum_apply,Pi.add_apply,Pi.sub_apply] using h.add hh

theorem expense_rep (P : Patch) : Rep P s (pack.expense P.chart) := by
  have h : Rep P s (fun x z=>∑ i : Fin n,(((pack.W i).rhoV P.chart x z)^2/4)) :=
    rep_finset_sum Finset.univ (fun i _=>((pack.W i).rhoV_rep P).pow 2 |>.map
      (contDiff_id.div_const (4:ℝ)))
  exact (Rep.const (1/4)).add h

def metricField (c : Bool) (x : X) (z : Vec4) :=
  density z•pack.shape c x z

lemma metricField_pos (c : Bool) (x : X) (z : Vec4) : 0<pack.metricField c x z 0 :=
  mul_pos (Real.exp_pos _) (pack.shape_pos c x z)

lemma metricField_det (c : Bool) (x : X) (z : Vec4) :
    angularDet (pack.metricField c x z)=
      (density z*roundAreaWeight2 (angle z))^2 := by
  have h := pack.shape_det c x z
  unfold metricField
  simp only [angularDet,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination (density z)^2*h

theorem metricField_rep (P : Patch) (i : Fin 3) :
    Rep P s (fun x z=>pack.metricField P.chart x z i) :=
  (Rep.scalar (a:=fun q : X×ℝ=>Real.exp q.2) (Real.contDiff_exp.comp contDiff_snd)).mul (pack.shape_rep P i)

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
