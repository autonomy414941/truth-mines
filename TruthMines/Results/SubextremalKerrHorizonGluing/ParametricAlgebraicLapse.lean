module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralExactControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.ConformalOpticalSeed

/-!
# Positive algebraic Raychaudhuri lapse in smooth Sobolev families

The exact closed-form expanding-area lapse solver preserves the
angular Sobolev order of the radius and shape data. It gives the
actual vacuum Raychaudhuri constraint with no angular derivative
loss and works from either boundary cut.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Pulse Optics Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {f φ L M N : Field X} {C : Data X} {a : X→ℝ}

lemma Rep.diffFixed (hf : Rep P s f) (hfix : Fixed f) : Diff P f := by
  have h := hf.smooth (k:=1) (by omega)
  apply near_iff.mpr
  filter_upwards [h] with x hx z hz
  have hx' : ContDiffOn ℝ 1 (f x) (cylH4 P.lo P.hi) := by
    rw [show (fun z=>f x (projH4 z))=f x from funext (hfix x)] at hx
    simpa using hx.of_le (by norm_num : (1:WithTop ℕ∞)≤((1:ℕ):WithTop ℕ∞))
  exact (hx'.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt one_ne_zero

lemma shear_rep (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N) (hp : Lower P (area L M N)) :
    Rep P s (fun x z=>sphereMetricVShearSq4 (L x) (M x) (N x) z) := by
  have hld := hL.time (hL.diffFixed hLf)
  have hmd := hM.time (hM.diffFixed hMf)
  have hnd := hN.time (hN.diffFixed hNf)
  have hd := (hL.mul hN).sub hM.squared
  have h₂₂ := ((hN.mul hld).sub (hM.mul hmd)).div hd hp
  have h₂₃ := ((hN.mul hmd).sub (hM.mul hnd)).div hd hp
  have h₃₂ := ((hL.mul hmd).sub (hM.mul hld)).div hd hp
  have h₃₃ := ((hL.mul hnd).sub (hM.mul hmd)).div hd hp
  apply ((h₂₂.squared.add ((h₂₃.mul h₃₂).scale 2)).add h₃₃.squared).congr
  filter_upwards with q
  change _=sphereMetricVShearSq4 (L q.1) (M q.1) (N q.1) q.2
  unfold sphereMetricVShearSq4 partialField
  ring

def algebraicLapse (a : X→ℝ) (C : Data X) (φ L M N : Field X) : Field X :=
  fun x=>raychaudhuriAlgebraicOmega0 (a x) (fun z=>C x (angle z)) (φ x) (L x) (M x) (N x)

lemma algebraicLapse_fixed (a : X→ℝ) (C : Data X) (φ L M N : Field X) :
    Fixed (algebraicLapse a C φ L M N) :=
  fun x z=>raychaudhuriAlgebraicOmega0_projH4 _ _ _ _ _ _ _

lemma algebraic_lapse_rep (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    (hC : CutRep P.chart s C) (hφ : Rep P s φ) (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hφf : Fixed φ) (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (hv : Lower P (partialField 1 φ)) (hdet : Lower P (area L M N)) :
    Rep P s (algebraicLapse a C φ L M N) := by
  have hV := hφ.time (hφ.diffFixed hφf)
  have hS := shear_rep hL hM hN hLf hMf hNf hdet
  have hI : Rep P s (fun x z=>raychaudhuriShearIntegrand4 (φ x) (L x) (M x) (N x) z) :=
    (((hS.mul hφ).div hV hv).scale (1/16))
  have hA := ((hC.slab P rfl).mul (hV.sqrt hv)).mul ((hI.rayIntegral ha ha₀).exp)
  apply hA.congr
  apply near_iff.mpr
  filter_upwards with x z hz
  simp [algebraicLapse,raychaudhuriAlgebraicOmega0,rayIntegral,projH4_eq_self hz.2,
    initSlice4_eq_mkVec4,angle,partialField]

lemma algebraic_lapse_lower (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    (hC : CutLower P.chart C) (hφ : Rep P s φ) (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hφf : Fixed φ) (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (hv : Lower P (partialField 1 φ)) (hdet : Lower P (area L M N)) :
    Lower P (algebraicLapse a C φ L M N) := by
  have hV := hφ.time (hφ.diffFixed hφf)
  have hS := shear_rep hL hM hN hLf hMf hNf hdet
  have hI : Rep P s (fun x z=>raychaudhuriShearIntegrand4 (φ x) (L x) (M x) (N x) z) :=
    (((hS.mul hφ).div hV hv).scale (1/16))
  obtain ⟨B,hB,hb⟩ := (hI.rayIntegral ha ha₀).uniform_abs (ha₀.1.trans ha₀.2)
  have hExp : Lower P (fun x z=>Real.exp (rayIntegral a (fun x z=>raychaudhuriShearIntegrand4 (φ x) (L x) (M x) (N x) z) x z)) :=
    ⟨Real.exp (-B),Real.exp_pos _,near_iff.mpr (hb.mono fun x hx z hz=>Real.exp_le_exp.mpr (abs_le.mp (hx z hz)).1)⟩
  obtain ⟨d,hd,hd'⟩ := hv
  have hsqrt : Lower P (fun x z=>Real.sqrt (partialField 1 φ x z)) :=
    ⟨Real.sqrt d,Real.sqrt_pos.mpr hd,hd'.mono fun q hq=>Real.sqrt_le_sqrt hq⟩
  apply (hC.slab.mul hsqrt |>.mul hExp).congr
  apply near_iff.mpr
  filter_upwards with x z hz
  simp [algebraicLapse,raychaudhuriAlgebraicOmega0,rayIntegral,projH4_eq_self hz.2,
    initSlice4_eq_mkVec4,angle,partialField]

theorem expanding_ray_seed (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    (hC : CutRep P.chart s C) (hCp : CutLower P.chart C)
    (hφ : Rep P s φ) (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hφf : Fixed φ) (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (hφp : Lower P φ) (hv : Lower P (partialField 1 φ)) (hLp : Lower P L)
    (hdet : Lower P (area L M N)) :
    Seed P s (algebraicLapse a C φ L M N)
      (fun x z=>φ x z^2*L x z) (fun x z=>φ x z^2*M x z) (fun x z=>φ x z^2*N x z) := by
  have hΩ := algebraic_lapse_rep ha ha₀ hC hφ hL hM hN hφf hLf hMf hNf hv hdet
  have hp := algebraic_lapse_lower ha ha₀ hCp hφ hL hM hN hφf hLf hMf hNf hv hdet
  refine ⟨Order.of_rep hΩ le_rfl (by omega),
    Order.of_rep (hφ.squared.mul hL) le_rfl (by omega),
    Order.of_rep (hφ.squared.mul hM) le_rfl (by omega),
    Order.of_rep (hφ.squared.mul hN) le_rfl (by omega),
    hp,hφp.sq.mul hLp,?_⟩
  apply (hφp.sq.sq.mul hdet).congr
  filter_upwards with q
  unfold area
  ring

lemma Rep.smoothFixed {k : ℕ} (hf : Rep P s f) (hk : k≤s+2) (hfix : Fixed f) :
    ∀ᶠ x in 𝓝 0,ContDiffOn ℝ (k:WithTop ℕ∞) (f x) (cylH4 P.lo P.hi) := by
  filter_upwards [hf.smooth hk] with x hx
  rw [show (fun z=>f x (projH4 z))=f x from funext (hfix x)] at hx
  exact hx

theorem expanding_ray_equation (hs : 1≤s) (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    (hC : CutRep P.chart s C) (hCp : CutLower P.chart C)
    (hφ : Rep P s φ) (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hφf : Fixed φ) (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (hφp : Lower P φ) (hv : Lower P (partialField 1 φ)) (hLp : Lower P L)
    (hdet : Lower P (area L M N))
    (hdetv : ∀ᶠ x in 𝓝 0,∀ z∈P.face,
      N x z*pderiv4 1 (L x) z+L x z*pderiv4 1 (N x) z-2*M x z*pderiv4 1 (M x) z=0) :
    ∀ᶠ x in 𝓝 0,∀ z∈P.face,
      ricci4 (jetDoubleNullMetric4 (stage0JetData4 (algebraicLapse a C φ L M N x)
        (fun w=>φ x w^2*L x w) (fun w=>φ x w^2*M x w) (fun w=>φ x w^2*N x w))) z 1 1=0 := by
  have hCF : Fixed (fun x z=>C x (angle z)) := fun x z=>by simp [angle]
  have hsφ := hφ.smoothFixed (k:=3) (by omega) hφf
  have hsL := hL.smoothFixed (k:=3) (by omega) hLf
  have hsM := hM.smoothFixed (k:=3) (by omega) hMf
  have hsN := hN.smoothFixed (k:=3) (by omega) hNf
  have hsC := (hC.slab P rfl).smoothFixed (k:=2) (by omega) hCF
  filter_upwards [ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀),
    hsφ,hsL,hsM,hsN,hsC,near_iff.mp hφp.pos,near_iff.mp hv.pos,near_iff.mp hLp.pos,
    near_iff.mp hdet.pos,near_iff.mp hCp.slab.pos,hdetv] with x hax hφcd hLcd hMcd hNcd hCcd hφx hvx hLx hdx hCx hx z hz
  have hφ' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<φ x w := by
    rw [← hφf x w]; exact hφx _ (Patch.project hw)
  have hL' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<L x w := by
    rw [← hLf x w]; exact hLx _ (Patch.project hw)
  have hd' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<L x w*N x w-(M x w)^2 := by
    rw [← hLf x w,← hMf x w,← hNf x w]; exact hdx _ (Patch.project hw)
  have hv' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<pderiv4 1 (φ x) w := by
    have hproj : projH4 w∈cylH4 P.lo P.hi := (Patch.project hw).1
    have hdiff := (hφcd.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hproj)).differentiableAt (by norm_num)
    have he := pderiv4_comp_projH4_ne_zero hdiff (by decide : (1:Fin 4)≠0)
    rw [show (fun z=>φ x (projH4 z))=φ x from funext (hφf x)] at he
    rw [he]
    exact hvx _ (Patch.project hw)
  have hC' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) : 0<C x (angle (initSlice4 (a x) (projH4 w))) := by
    have hh := hCx _ (Patch.project hw)
    simpa only [initSlice4_eq_mkVec4,angle,projH4_two,projH4_three,mkVec4_two,mkVec4_three] using hh
  exact ricci4_stage0_one_one_raychaudhuriAlgebraicOmega0_eq_zero hax
    (hCcd.of_le (by norm_num)) (hφcd.of_le (by norm_num)) (hLcd.of_le (by norm_num))
    (hMcd.of_le (by norm_num)) (hNcd.of_le (by norm_num)) hC' hφ' hv' hL' hd'
    (fun w hw hw0=>hx w ⟨hw,hw0⟩) hz.1 hz.2

end TruthMines.SubextremalKerrHorizonGluing.Collar
