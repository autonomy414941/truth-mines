module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality.Crossing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Imaginary rapidity arcs on genuine spacelike adjacent wedges with
independent positive regulators, including the vanishing central gap. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality

/-- Directed open spacelike wedge, in actual Minkowski coordinates. -/
def directedSpacelike (u : SpatialGap) (x : Euclidean4) : Prop :=
  (abs (x 0)) < inner ℝ u (spatialPart x)

/-- All other imaginary gaps are kept at a fixed positive height. -/
def localHeights {k : ℕ} (j : Fin k) (b e : ℝ) : Fin k→ℝ :=
  fun i=>if i=j then e else b

theorem localHeights_pos {k : ℕ} (j : Fin k) {b e : ℝ} (hb : 0<b) (he : 0<e) :
    ∀ i,0<localHeights j b e i := by
  intro i
  by_cases hi : i=j <;> simp [localHeights,hi,hb,he]

private theorem nativeSlice_component {k : ℕ} (s : Fin k→ℝ) (r : Tuples k) (i : Fin k) :
    nativeSliceGaps k s r i=nativeFour (r i) (s i) := by
  funext μ
  refine Fin.cases ?_ (fun j=>?_) μ <;> simp [nativeSliceGaps,realGaps,heightGaps,nativeFour]

theorem boostedNative_mem_iff {k : ℕ} (u : SpatialGap) (hu : inner ℝ u u=1) (t : ℝ)
    (s : Fin k→ℝ) (r : Tuples k) :
    boostGaps u ((t:ℂ)*I) (nativeSliceGaps k s r)∈forwardTube k ↔
      ∀ i,(abs (r i 0))*(abs (Real.sin t))<s i*Real.cos t+inner ℝ u (spatialPart (r i))*Real.sin t := by
  have hn : ‖u‖=1 := by
    have h := hu
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg u]
  have h (i : Fin k) :
      gapIm (boostGaps u ((t:ℂ)*I) (nativeSliceGaps k s r)) i=
        spacetimePoint (s i*Real.cos t+inner ℝ u (spatialPart (r i))*Real.sin t)
          ((r i 0*Real.sin t)•u) := by
    change WithLp.toLp 2 (fun μ=>(boostGaps u ((t:ℂ)*I) (nativeSliceGaps k s r) i μ).im)=_
    rw [show boostGaps u ((t:ℂ)*I) (nativeSliceGaps k s r) i=
      boostC u ((t:ℂ)*I) (nativeSliceGaps k s r i) from rfl,nativeSlice_component,boost_imag_native]
  simp only [forwardTube,mem_setOf_eq,h,openForwardCone,spacetimePoint_time,spatialPart_point,
    norm_smul,Real.norm_eq_abs,abs_mul,hn,mul_one]

private theorem cos_half_of_angle {θ t : ℝ} (hθ : θ≤Real.pi/6) (ht : t∈Icc 0 θ) :
    (1/2:ℝ)≤Real.cos t := by
  rw [←Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos])
  linarith [ht.2,Real.pi_pos]

theorem small_angle {b B : ℝ} (hb : 0<b) (hB : 0<B) :
    ∃ θ : ℝ,0<θ ∧ θ≤Real.pi/6 ∧ B*θ<b/2 ∧
      0<Real.sin θ ∧ Real.sin θ<2*Real.cos θ := by
  let θ := min (Real.pi/6) (b/(4*B))
  have hθ : 0<θ := lt_min (by positivity) (by positivity)
  have h₁ : θ≤Real.pi/6 := min_le_left _ _
  have h₂ : B*θ<b/2 := by
    have he : θ*(4*B)≤b := (le_div_iff₀ (by positivity : 0<4*B)).mp (min_le_right _ _)
    nlinarith
  have hSin : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hCos : (1/2:ℝ)≤Real.cos θ := cos_half_of_angle h₁ ⟨hθ.le,le_rfl⟩
  have hSin' : Real.sin θ<1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (show -(Real.pi/2)≤θ by linarith [Real.pi_pos]) le_rfl (show θ<Real.pi/2 by linarith [Real.pi_pos])
    simpa only [Real.sin_pi_div_two] using h
  exact ⟨θ,hθ,h₁,h₂,hSin,by linarith⟩

/-- At the central gap use the directed spacelike margin; at all other
gaps use a uniform compact bound and a fixed noncentral height. This
remains strictly in the forward tube even at zero central height when
the rotation angle is nonzero. -/
theorem boostedNative_arc_mem {k : ℕ} (u : SpatialGap) (hu : inner ℝ u u=1) (j : Fin k)
    (r : Tuples k) {b e B θ t σ : ℝ} (hσ : σ=1 ∨ σ=(-1))
    (hb : 0<b) (he : 0≤e) (hθ : θ≤Real.pi/6) (ht : t∈Icc 0 θ)
    (hSmall : B*θ<b/2) (hB : 0≤B)
    (hBound : ∀ i,i≠j → (abs (r i 0))+(abs (inner ℝ u (spatialPart (r i))))≤B)
    (hDir : (abs (r j 0))<σ*inner ℝ u (spatialPart (r j)))
    (hStrict : 0<e ∨ 0<t) :
    boostGaps u (((σ*t:ℝ):ℂ)*I) (nativeSliceGaps k (localHeights j b e) r)∈forwardTube k := by
  have hCos : Real.cos (σ*t)=Real.cos t := by rcases hσ with rfl|rfl <;> simp
  have hSin : Real.sin (σ*t)=σ*Real.sin t := by rcases hσ with rfl|rfl <;> simp
  have hS : 0≤Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have hAbs : (abs (Real.sin (σ*t)))=Real.sin t := by
    rw [hSin,abs_mul,abs_of_nonneg hS]
    rcases hσ with rfl|rfl <;> norm_num
  have hC : (1/2:ℝ)≤Real.cos t := cos_half_of_angle hθ ht
  rw [boostedNative_mem_iff u hu]
  intro i
  rw [hCos,hAbs,hSin]
  by_cases hi : i=j
  · subst i
    simp only [localHeights,if_true]
    rcases hStrict with hE|hT
    · have h₁ := mul_le_mul_of_nonneg_right hDir.le hS
      have h₂ : 0<e*Real.cos t := mul_pos hE (by linarith)
      nlinarith
    · have hSpos : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi hT (by linarith [ht.2,Real.pi_pos])
      have h₁ := mul_lt_mul_of_pos_right hDir hSpos
      have h₂ : 0≤e*Real.cos t := mul_nonneg he (by linarith)
      nlinarith
  · simp only [localHeights,hi,if_false]
    have hBound' := mul_le_mul_of_nonneg_right (hBound i hi) hS
    have hSinLe : Real.sin t≤θ := (le_abs_self _).trans ((Real.abs_sin_le_abs).trans
      (by simpa [abs_of_nonneg ht.1] using ht.2))
    have hSmall' := (mul_le_mul_of_nonneg_left hSinLe hB).trans_lt hSmall
    have hA : -(abs (inner ℝ u (spatialPart (r i))))≤σ*inner ℝ u (spatialPart (r i)) := by
      rcases hσ with rfl|rfl
      · have h := le_abs_self (-inner ℝ u (spatialPart (r i)))
        rw [abs_neg] at h
        linarith
      · simpa using neg_le_neg (le_abs_self (inner ℝ u (spatialPart (r i))))
    have hA' := mul_le_mul_of_nonneg_right hA hS
    have hC' := mul_le_mul_of_nonneg_left hC hb.le
    nlinarith

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticLocality
