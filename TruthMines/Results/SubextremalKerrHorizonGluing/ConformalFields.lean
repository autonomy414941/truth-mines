module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalPiecePasting

/-!
# Round-density radius and shape of the actual optical metric
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {Ω l m n f g : Field X}

lemma roundWeight_rep (P : Patch) : Rep (X:=X) P s (fun _=>roundWeight4) :=
  SphereWindow.coeff_rep P contDiff_roundAreaWeight2

lemma roundWeight_lower (P : Patch) : Lower (X:=X) P (fun _=>roundWeight4) :=
  ⟨4/25,by norm_num,near_iff.mpr (Eventually.of_forall fun _ z hz=>WindowPack.angular_weight_lower (angle z) hz.1.2)⟩

lemma lower_div_of_rep (hP : P.lo<P.hi) (hf : Lower P f) (hg : Rep P s g) (hgp : Lower P g) :
    Lower P (fun x z=>f x z/g x z) := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨B,hB,hB'⟩ := hg.uniform_abs hP
  have hB'' : ∀ᶠ q in P.near X,|g q.1 q.2|≤B := near_iff.mpr hB'
  refine ⟨a/B,div_pos ha hB,?_⟩
  filter_upwards [ha',hB'',hgp.pos] with q hq hBq hgq
  exact (div_le_div_of_nonneg_left ha.le hgq ((le_abs_self _).trans hBq)).trans
    (div_le_div_of_nonneg_right hq hgq.le)

def metricRadius (l m n : Field X) : Field X :=
  fun x=>metricConformalPhi (l x) (m x) (n x)

def metricShape (l m n F : Field X) : Field X :=
  fun x z=>F x z/(metricRadius l m n x z)^2

lemma metricRadius_rep (hP : P.lo<P.hi) (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hdet : Lower P (area l m n)) :
    Rep P s (metricRadius l m n) ∧ Lower P (metricRadius l m n) := by
  have hd : Rep P s (area l m n) := (hl.mul hn).sub hm.squared
  have hdet' := hdet
  obtain ⟨a,ha,he⟩ := hdet'
  have hs : Lower P (fun x z=>Real.sqrt (area l m n x z)) :=
    ⟨Real.sqrt a,Real.sqrt_pos.mpr ha,he.mono fun _ hq=>Real.sqrt_le_sqrt hq⟩
  have hw := roundWeight_rep (X:=X) (s:=s) P
  have hwp := roundWeight_lower (X:=X) P
  have hr := lower_div_of_rep hP hs hw hwp
  have hr' := hr
  obtain ⟨d,hdp,hd'⟩ := hr'
  exact ⟨(((hd.sqrt hdet).div hw hwp).sqrt hr),
    ⟨Real.sqrt d,Real.sqrt_pos.mpr hdp,hd'.mono fun q hq=>Real.sqrt_le_sqrt hq⟩⟩

lemma metricShape_rep (hP : P.lo<P.hi) (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hdet : Lower P (area l m n)) (hF : Rep P s f) :
    Rep P s (metricShape l m n f) :=
  hF.div (metricRadius_rep hP hl hm hn hdet).1.squared (metricRadius_rep hP hl hm hn hdet).2.sq

lemma metricRadius_fixed (hl : Fixed l) (hm : Fixed m) (hn : Fixed n) :
    Fixed (metricRadius l m n) := by
  intro x z
  simp [metricRadius,metricConformalPhi,hl x z,hm x z,hn x z]

lemma metricShape_fixed (hl : Fixed l) (hm : Fixed m) (hn : Fixed n) (hf : Fixed f) :
    Fixed (metricShape l m n f) := by
  intro x z
  simp [metricShape,hf x z,metricRadius_fixed hl hm hn x z]

lemma metricShape_reconstruct (x : X) (z : Vec4) (hdet : 0<area l m n x z) :
    (metricRadius l m n x z)^2*metricShape l m n f x z=f x z := by
  have hp : 0<metricRadius l m n x z := metricConformalPhi_pos hdet
  unfold metricShape
  field_simp [hp.ne']

lemma metricShape_det (x : X) (z : Vec4) (hdet : 0<area l m n x z) :
    area (metricShape l m n l) (metricShape l m n m) (metricShape l m n n) x z=(roundWeight4 z)^2 := by
  have hp : 0<metricRadius l m n x z := metricConformalPhi_pos hdet
  have he : (metricRadius l m n x z)^4=area l m n x z/(roundWeight4 z)^2 := by
    have hs := metricConformalPhi_sq (g22:=l x) (g23:=m x) (g33:=n x) (z:=z) hdet.le
    change (metricRadius l m n x z)^2=Real.sqrt (area l m n x z)/roundWeight4 z at hs
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,div_pow,Real.sq_sqrt hdet.le]
  unfold area metricShape
  field_simp [hp.ne']
  have hw : roundWeight4 z≠0 := roundWeight4_ne_zero z
  field_simp [hw] at he
  simpa [area,mul_comm] using he.symm

lemma metricShape_lower (hP : P.lo<P.hi) (hl : Rep P s l) (hm : Rep P s m) (hn : Rep P s n)
    (hdet : Lower P (area l m n)) (hLp : Lower P l) :
    Lower P (metricShape l m n l) :=
  lower_div_of_rep hP hLp (metricRadius_rep hP hl hm hn hdet).1.squared
    (metricRadius_rep hP hl hm hn hdet).2.sq

lemma metricShape_det_lower (hdet : Lower P (area l m n)) :
    Lower P (area (metricShape l m n l) (metricShape l m n m) (metricShape l m n n)) := by
  apply (roundWeight_lower (X:=X) P).sq.congr
  filter_upwards [hdet.pos] with q hp
  exact (metricShape_det q.1 q.2 hp).symm

/-- Differentiation of a fixed round determinant along the generator. -/
lemma roundDet_time {L M N : Field X} (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈P.face,area L M N x z=(roundWeight4 z)^2) :
    ∀ᶠ x in 𝓝 0,∀ z∈P.face,
      N x z*pderiv4 1 (L x) z+L x z*pderiv4 1 (N x) z-2*M x z*pderiv4 1 (M x) z=0 := by
  filter_upwards [hL.smoothFixed (k:=1) (by omega) hLf,hM.smoothFixed (k:=1) (by omega) hMf,
    hN.smoothFixed (k:=1) (by omega) hNf,he] with x hLx hMx hNx hx z hz
  have hloc : area L M N x=ᶠ[𝓝 z] fun w=>(roundWeight4 w)^2 := by
    have hb : ∀ᶠ w in 𝓝 z,w∈cylH4 P.lo P.hi := (isOpen_cylH4 _ _).mem_nhds hz.1
    filter_upwards [hb] with w hw
    simpa only [area,hLf x w,hMf x w,hNf x w,roundWeight4_projH4] using hx (projH4 w) (Patch.project hw)
  have hL' := (hLx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have hM' := (hMx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have hN' := (hNx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero
  have h := pderiv4_eq_of_eventuallyEq hloc 1
  have hW : pderiv4 1 (fun w=>(roundWeight4 w)^2) z=0 :=
    by simpa only [pow_two,zero_mul,mul_zero,add_zero] using ((angular_weight z).mul (angular_weight z)).eq
  rw [hW] at h
  unfold area at h
  simp only [pow_two] at h
  rw [pderiv4_sub (hL'.fun_mul hN') (hM'.fun_mul hM'),pderiv4_mul hL' hN',pderiv4_mul hM' hM'] at h
  linear_combination h

end TruthMines.SubextremalKerrHorizonGluing.Collar

