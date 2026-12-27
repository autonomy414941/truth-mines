module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardOptics
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalCoordinateChange

/-!
# Backward Raychaudhuri with both optical data prescribed

The ingoing gluing segment has nonzero terminal velocity for a
nonzero neck parameter. This is the same optical propagator with
a full two-component terminal vector, without assuming stationarity.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness Collar

def backwardMotion (P : Patch) (t : ℝ) (Ω l m n : Vec4→ℝ) (I : Vec4→Fin 2→ℝ) :
    Vec4→Fin 2→ℝ :=
  evolve P t (fun z=>radiusMatrix Ω l m n (projH4 z)) 0 I

structure RadiusMotion (a b t : ℝ) (r : ℕ) (Ω l m n : Vec4→ℝ)
    (I Y : Vec4→Fin 2→ℝ) : Prop where
  regular : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) Y (cylH4 a b)
  projected : ∀ z,Y (projH4 z)=Y z
  terminal : ∀ z∈cylH4 a b,z 1=t→Y z=I (mkVec4 0 t (z 2) (z 3))
  first : ∀ z∈cylH4 a b,pderiv4 1 (fun w=>Y w 0) z=Y z 1
  second : ∀ z∈cylH4 a b,z 0=0→pderiv4 1 (fun w=>Y w 1) z=
    speedCoefficient Ω z*Y z 1-shearCoefficient l m n z*Y z 0

theorem backwardMotion_spec (P : Patch) {r : ℕ} (hr : 1≤r) {t : ℝ}
    (ht : t∈Ioo P.lo P.hi) {Ω l m n : Vec4→ℝ} {I : Vec4→Fin 2→ℝ}
    (hΩ : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) Ω (cylH4 P.lo P.hi))
    (hl : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) l (cylH4 P.lo P.hi))
    (hm : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) m (cylH4 P.lo P.hi))
    (hn : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) n (cylH4 P.lo P.hi))
    (hI : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) I (cylH4 P.lo P.hi))
    (hΩp : ∀ z∈cylH4 P.lo P.hi,0<Ω z)
    (hdet : ∀ z∈cylH4 P.lo P.hi,0<l z*n z-m z^2) :
    RadiusMotion P.lo P.hi t r Ω l m n I (backwardMotion P t Ω l m n I) := by
  have hA : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞)
      (fun z=>radiusMatrix Ω l m n (projH4 z)) (cylH4 P.lo P.hi) :=
    (radiusMatrix_reg hΩ hl hm hn hΩp hdet).comp
      contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hF : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) (0 : Vec4→Fin 2→ℝ) (cylH4 P.lo P.hi) :=
    contDiffOn_const
  unfold backwardMotion
  rw [evolve_eq ht hA.continuousOn hF.continuousOn I]
  refine ⟨contDiffOn_solveLinearVODE ht hA hF hI,
    solveLinearVODE_projH4 ht hA.continuousOn hF.continuousOn _,?_,?_,?_⟩
  · intro z hz hzt
    exact solveLinearVODE_at_v0 ht hA.continuousOn hF.continuousOn _ hz hzt
  · intro z hz
    rw [pderiv4_one_solveLinearVODE hr ht hA hF hI hz 0,radiusMatrix_fst]
    simp
  · intro z hz hz0
    rw [pderiv4_one_solveLinearVODE hr ht hA hF hI hz 1]
    simp [projH4_eq_self hz0,radiusMatrix_snd]

theorem RadiusMotion.ray {a b t : ℝ} {r : ℕ} (hr : 2≤r)
    {Ω l m n : Vec4→ℝ} {I Y : Vec4→Fin 2→ℝ}
    (h : RadiusMotion a b t r Ω l m n I Y)
    (hΩ : ContDiffOn ℝ 2 Ω (cylH4 a b))
    (hl : ContDiffOn ℝ 2 l (cylH4 a b))
    (hm : ContDiffOn ℝ 2 m (cylH4 a b))
    (hn : ContDiffOn ℝ 2 n (cylH4 a b))
    (hΩp : ∀ z∈cylH4 a b,0<Ω z)
    (hYp : ∀ z∈cylH4 a b,0<Y z 0)
    (hlp : ∀ z∈cylH4 a b,0<l z)
    (hdet : ∀ z∈cylH4 a b,0<l z*n z-m z^2)
    (hdetv : ∀ z∈cylH4 a b,z 0=0→
      n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0) :
    ricci4 (jetDoubleNullMetric4 (stage0JetData4 Ω
      (fun w=>Y w 0^2*l w) (fun w=>Y w 0^2*m w) (fun w=>Y w 0^2*n w))) z 1 1=0 := by
  have h2le : (2:WithTop ℕ∞) ≤ ((r:ℕ∞):WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hr)
  have hy : ContDiffOn ℝ 2 (fun w=>Y w 0) (cylH4 a b) :=
    ((contDiffOn_pi.mp h.regular) 0).of_le h2le
  have he : pderiv4 1 (fun w=>Y w 0) =ᶠ[𝓝 z] (fun w=>Y w 1) := by
    filter_upwards [(isOpen_cylH4 a b).mem_nhds hz] with w hw
    exact h.first w hw
  have h₂ : pderiv4 1 (pderiv4 1 (fun w=>Y w 0)) z=pderiv4 1 (fun w=>Y w 1) z :=
    pderiv4_eq_of_eventuallyEq he 1
  rw [ricci4_stage0_one_one hΩ hy hl hm hn hΩp hYp hlp hdet hdetv hz hz0,
    h₂,h.second z hz hz0,h.first z hz]
  unfold speedCoefficient shearCoefficient
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s : ℕ} {Ω L M N : Collar.Field X}

theorem backwardMotion_rep (h : Coeff P s Ω L M N) {I : Vector 2 X} (hI : VRep P s I) {t : ℝ}
    (ht : t∈Ioo P.lo P.hi) :
    VRep P s (fun x=>backwardMotion P t (Ω x) (L x) (M x) (N x) (I x)) := by
  unfold backwardMotion
  let B (x : X) (z : Vec4) := radiusMatrix (Ω x) (L x) (M x) (N x) (projH4 z)
  have hB : MRep P s B := by
    change MRep P s (fun x z=>matFinCLMField 2
      (fun i j w=>radiusCoefficient (Ω x) (L x) (M x) (N x) i j (projH4 w)) z)
    exact MRep.matrix fun i j => (radiusCoefficient_rep h i j).proj
  exact evolve_rep (a:=fun _=>t) contDiff_const ht hB (fun _=>Rep.const 0) hI
    (fun x z=>by simp [B,projH4_idem]) (fun _ _=>rfl)

theorem RadiusMotion.coordinate_change {a b t : ℝ} {r : ℕ}
    (hr : 1≤r) {Ω₁ l₁ m₁ n₁ Ω₂ l₂ m₂ n₂ : Vec4→ℝ}
    {I₁ I₂ Y₁ Y₂ : Vec4→Fin 2→ℝ}
    (h₁ : RadiusMotion a b t r Ω₁ l₁ m₁ n₁ I₁ Y₁)
    (h₂ : RadiusMotion a b t r Ω₂ l₂ m₂ n₂ I₂ Y₂)
    {W : Set Vec4} (hop : IsOpen W) (hW : W⊆cylH4 a b)
    {T : Vec4→Vec4} (hT : ContDiffOn ℝ 1 T W) (hmap : MapsTo T W (cylH4 a b))
    (hproj : ∀ z∈W,projH4 z∈W) (hcomm : ∀ z∈W,T (projH4 z)=projH4 (T z))
    (h0 : ∀ z∈W,z 0=0→T z 0=0) (h1 : ∀ z∈W,T z 1=z 1)
    (hshift : ∀ z∈W,∀ u : ℝ,T (z+u•basisVec4 1)=T z+u•basisVec4 1)
    (hA : ContinuousOn (radiusMatrix Ω₁ l₁ m₁ n₁) W)
    (hc : ∀ z∈W,speedCoefficient Ω₁ z=speedCoefficient Ω₂ (T z) ∧
      shearCoefficient l₁ m₁ n₁ z=shearCoefficient l₂ m₂ n₂ (T z))
    (hI : ∀ w∈W,w 0=0→w 1=t→
      I₁ (mkVec4 0 t (w 2) (w 3))=I₂ (mkVec4 0 t (T w 2) (T w 3)))
    {z : Vec4} (hz : z∈W) (hray : ∀ u∈Icc (0:ℝ) 1,rayToZ4 t u z∈W) :
    Y₁ z=Y₂ (T z) := by
  have hd₁ : ContDiffOn ℝ 1 Y₁ (cylH4 a b) := h₁.regular.of_le (by exact_mod_cast hr)
  have hd₂ : ContDiffOn ℝ 1 Y₂ (cylH4 a b) := h₂.regular.of_le (by exact_mod_cast hr)
  apply unique_linear_v_ode_on_ray_open (v₀:=t) (W:=W)
    (A:=radiusMatrix Ω₁ l₁ m₁ n₁) (F:=0) (y₁:=Y₁) (y₂:=fun w=>Y₂ (T w))
    hop hA (hd₁.mono hW) (hd₂.comp hT hmap)
    (fun w _=>h₁.projected w) (fun w hw=>by rw [hcomm w hw,h₂.projected])
  · intro w hw hw0 ht
    rw [h₁.terminal w (hW hw) ht,h₂.terminal (T w) (hmap hw) ((h1 w hw).trans ht)]
    exact hI w hw hw0 ht
  · intro w hw hw0 i
    fin_cases i
    · change pderiv4 1 (fun q=>Y₁ q 0) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₁ w) 0 + 0
      rw [h₁.first w (hW hw),radiusMatrix_fst]; simp
    · change pderiv4 1 (fun q=>Y₁ q 1) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₁ w) 1 + 0
      rw [h₁.second w (hW hw) hw0,radiusMatrix_snd]; simp
  · intro w hw hw0 i
    have hF (j : Fin 2) : DifferentiableAt ℝ (fun q=>Y₂ q j) (T w) :=
      ((contDiffOn_pi.mp hd₂ j).contDiffAt ((isOpen_cylH4 _ _).mem_nhds (hmap hw))).differentiableAt (by norm_num)
    have hT' := (hT.contDiffAt (hop.mem_nhds hw)).differentiableAt (by norm_num)
    have hv (j : Fin 2) : pderiv4 1 (fun q=>Y₂ (T q) j) w =
        pderiv4 1 (fun q=>Y₂ q j) (T w) :=
      pderiv4_comp_shift (hshift w hw) (hF j) hT'
    fin_cases i
    · change pderiv4 1 (fun q=>Y₂ (T q) 0) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₂ (T w)) 0 + 0
      rw [hv,h₂.first (T w) (hmap hw),radiusMatrix_fst]; simp
    · change pderiv4 1 (fun q=>Y₂ (T q) 1) w = radiusMatrix Ω₁ l₁ m₁ n₁ w (Y₂ (T w)) 1 + 0
      rw [hv,h₂.second (T w) (hmap hw) (h0 w hw hw0),radiusMatrix_snd,(hc w hw).1,(hc w hw).2]
      simp
  · exact hz
  · exact hray

end TruthMines.SubextremalKerrHorizonGluing.Optics
