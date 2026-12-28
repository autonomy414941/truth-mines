module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardOptics
public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactPaths
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

/-!
# Uniform positivity and the exact stationary collar for optical control

Smooth dependence of the actual optical solution in the angular Sobolev
space implies uniform pointwise positivity on the cylinder. On a
shear-free terminal interval, the backwards solution is exactly the
prescribed stationary radius, not merely a close approximation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open TruthMines.BlackHoleUniqueness
open Superposition

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s : ℕ} {f : Field X}

/-- Uniform control of a Sobolev-represented field on the entire open
two-dimensional chart and a finite generator interval. -/
theorem Rep.uniform_near (h : Rep P s f) (hP : P.lo<P.hi) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x in 𝓝 (0:X),∀ z∈P.face,|f x z-f 0 z|<ε := by
  obtain ⟨U,hU,hf⟩ := h
  have hf' := near_iff.mp hf
  let V (q : X×ℝ) := U (q.1,P.lo+(P.hi-P.lo)*q.2)
  have hV : Continuous V := by unfold V; fun_prop
  let W := Parametric.paths hV
  have hW : Continuous W := Parametric.paths_continuous hV
  let δ := ε/(sphereSupConst+1)
  have hδ : 0<δ := div_pos hε (by linarith [sphereSupConst_nonneg])
  have hc : Continuous (fun x=>‖W x-W 0‖) := (hW.sub continuous_const).norm
  have hnear : ∀ᶠ x in 𝓝 (0:X),‖W x-W 0‖<δ := by
    have h0 : ‖W (0:X)-W 0‖=0 := by simp
    have hε' : ∀ᶠ y : ℝ in 𝓝 (‖W (0:X)-W 0‖), y<δ := by
      rw [h0]; exact gt_mem_nhds hδ
    exact hc.continuousAt.eventually hε'
  filter_upwards [hf',hnear] with x hx hw
  intro z hz
  let e := eval (s:=s+5) (by omega) P.chart (angle z)
  let τ : Parametric.Window := ⟨(z 1-P.lo)/(P.hi-P.lo),
    div_nonneg (sub_nonneg.mpr hz.1.1.1.le) (sub_nonneg.mpr hP.le),
    (div_le_one (sub_pos.mpr hP)).mpr (by linarith [hz.1.1.2])⟩
  have ht : P.lo+(P.hi-P.lo)*(τ:ℝ)=z 1 := by
    dsimp [τ]
    field_simp [sub_ne_zero.mpr hP.ne']
    ring
  have hval (y : X) : W y τ=U (y,z 1) := by
    change V (y,(τ:ℝ))=_
    rw [show V (y,(τ:ℝ))=U (y,P.lo+(P.hi-P.lo)*(τ:ℝ)) from rfl,ht]
  have hdiff : U (x,z 1)-U (0,z 1)=(W x-W 0) τ := by
    simp [hval]
  have heq : f x z-f 0 z=e (U (x,z 1)-U (0,z 1)) := by
    rw [hx z hz,hf'.self_of_nhds z hz]
    exact (map_sub e _ _).symm
  have hev : |e (U (x,z 1)-U (0,z 1))| ≤ sphereSupConst * ‖U (x,z 1)-U (0,z 1)‖ :=
    by
      dsimp [e]
      rw [eval_apply]
      exact abs_evalChartH_le_sphereSupConst (s:=s+5) (by omega) _ _ _
  rw [heq]
  refine hev.trans_lt ?_
  rw [hdiff]
  have hb := (W x-W 0).norm_coe_le_norm τ
  have hS : 0≤sphereSupConst := sphereSupConst_nonneg
  calc
    _ ≤ sphereSupConst*‖W x-W 0‖ := mul_le_mul_of_nonneg_left hb hS
    _ ≤ (sphereSupConst+1)*‖W x-W 0‖ := by
      gcongr
      linarith
    _ < (sphereSupConst+1)*δ := mul_lt_mul_of_pos_left hw (by linarith)
    _ = ε := by dsimp [δ]; field_simp [show sphereSupConst+1≠0 by linarith]

theorem Rep.lower_of_base (h : Rep P s f) (hP : P.lo<P.hi)
    {d : ℝ} (hd : 0<d) (hbase : ∀ z∈P.face,2*d≤f 0 z) : Lower P f := by
  refine ⟨d,hd,near_iff.mpr ?_⟩
  filter_upwards [h.uniform_near hP hd] with x hx z hz
  have hdiff := (abs_lt.mp (hx z hz)).1
  linarith [hbase z hz]

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

/-- The shear-free terminal interval of a solved optical family is
exactly stationary. The interval need not be the entire control strip. -/
theorem RadiusSolution.stationary {a b c d t : ℝ} {r : ℕ} (hr : 1≤r)
    {Ω l m n R : Vec4→ℝ} {Y : Vec4→Fin 2→ℝ}
    (h : RadiusSolution a b t r Ω l m n R Y) (ht : t∈Ioo c d)
    (hsub : cylH4 c d ⊆ cylH4 a b)
    (hA : ContinuousOn (radiusMatrix Ω l m n) (cylH4 c d))
    (hzero : ∀ z∈cylH4 c d,z 0=0 → shearCoefficient l m n z=0)
    (R₀ : ℝ) (hR : ∀ z∈cylH4 c d,z 0=0 → z 1=t → R z=R₀)
    {z : Vec4} (hz : z∈cylH4 c d) :
    Y z=![R₀,0] := by
  let W := cylH4 c d
  let y₀ : Vec4→Fin 2→ℝ := fun _=>![R₀,0]
  have hY : ContDiffOn ℝ 1 Y W :=
    (h.regular.of_le (by exact_mod_cast hr)).mono hsub
  apply unique_linear_v_ode_on_ray_open (v₀:=t) (W:=W) (A:=radiusMatrix Ω l m n)
    (F:=0) (y₁:=Y) (y₂:=y₀) (isOpen_cylH4 c d) hA hY
    contDiffOn_const (fun w _=>h.projected w) (fun _ _=>rfl)
  · intro w hw hw0 hwt
    rw [h.terminal w (hsub hw) hwt]
    have hw' : mkVec4 0 t (w 2) (w 3) = w := by
      ext i
      fin_cases i <;> simp [hw0,hwt]
    rw [hw']
    funext i
    fin_cases i <;> simp [initialRadius,y₀,hR w hw hw0 hwt]
  · intro w hw hw0 i
    fin_cases i
    · change pderiv4 1 (fun u=>Y u 0) w = radiusMatrix Ω l m n w (Y w) 0 + 0
      rw [h.first w (hsub hw),radiusMatrix_fst]
      simp
    · change pderiv4 1 (fun u=>Y u 1) w = radiusMatrix Ω l m n w (Y w) 1 + 0
      rw [h.second w (hsub hw) hw0,radiusMatrix_snd]
      simp
  · intro w hw hw0 i
    fin_cases i
    · change pderiv4 1 (fun u=>y₀ u 0) w = radiusMatrix Ω l m n w (y₀ w) 0 + 0
      rw [radiusMatrix_fst]
      simp [y₀,pderiv4_const]
    · change pderiv4 1 (fun u=>y₀ u 1) w = radiusMatrix Ω l m n w (y₀ w) 1 + 0
      rw [radiusMatrix_snd,hzero w hw hw0]
      simp [y₀,pderiv4_const]
  · exact hz
  · intro u hu
    exact rayToZ4_mem_cylH4 ht hu hz

end TruthMines.SubextremalKerrHorizonGluing.Optics
