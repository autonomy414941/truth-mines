module

public import TruthMines.Results.OptimalMatrixOrbitDimension.RadialProbeGeometry

/-! # Every orthogonal pair constrains the sum of its radial increments -/

@[expose] public section

open Real
open scoped InnerProductSpace Matrix BigOperators

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {F : RowSpace 𝕜 n → Coordinates m}

private theorem bisector_sum_error {t s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht6 : t^6≤1/16) (hs : 0≤s) (x y : RowSpace 𝕜 n)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (ho : ⟪x,y⟫_𝕜=0) :
    let Y := atRadius F s
    ‖Y x+Y y-Y (bisector x y)-Y (bisector x (-y))‖ ≤ 32*s*t^3 := by
  classical
  have ⟨hv,hw,_⟩ := bisectors_orthonormal x y hx hy ho
  let p : Fin 4 → RowSpace 𝕜 n := ![x,y,bisector x y,bisector x (-y)]
  let c : Fin 4 → ℝ := ![1,1,-1,-1]
  have hp (i : Fin 4) : ‖p i‖=1 := by fin_cases i <;> first | exact hx | exact hy | exact hv | exact hw
  have hc : ∑ i, c i = 0 := by norm_num [c,Fin.sum_univ_succ]
  have hr : ∑ i, c i • rowProjector (p i)=0 := by
    simp [c,p,Fin.sum_univ_succ]
    linear_combination (norm := abel) -(bisector_projectors_sum x y)
  have hh := h.projector_relation ht ht6 s hs p hp c hc hr
  have hn : ∑ i, |c i| = 4 := by norm_num [c,Fin.sum_univ_succ]
  rw [hn] at hh
  simp only [c,p,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,one_smul,neg_smul] at hh
  change ‖atRadius F s x+atRadius F s y-atRadius F s (bisector x y)-atRadius F s (bisector x (-y))‖ ≤ _
  convert hh using 1 <;> first | congr 1; dsimp only [atRadius]; abel | ring

theorem RowBounds.pair_radial {t r s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht' : t≤1/16) (ht6 : t^6≤1/16) (hr : 0≤r) (hs : s≤1)
    (hstep : s-r=t^2) (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (ho : ⟪x,y⟫_𝕜=0) :
    let Δ := fun u => atRadius F s u-atRadius F r u
    |⟪Δ x+Δ y,atRadius F s x-atRadius F s y⟫_ℝ| ≤ 500*t^3 := by
  let Y := atRadius F s
  let Z := atRadius F r
  let Δ := fun q => Y q-Z q
  let D := Y x-Y y
  let v := bisector x y
  let w := bisector x (-y)
  have hrs : r≤s := by linarith [sq_nonneg t]
  have hs0 := hr.trans hrs
  have hpos : |⟪Δ v,D⟫_ℝ| ≤ 140*t^3 :=
    h.bisector_radial_bound ht ht' ht6 hr hs hstep x y hx hy ho
  have eY : Y (-y)=Y y := by
    dsimp [Y,atRadius]; rw [smul_neg]
    simpa using h.phase (-1:𝕜) (by simp) ((s:𝕜) • y)
  have hneg : |⟪Δ w,D⟫_ℝ| ≤ 140*t^3 := by
    have hn := h.bisector_radial_bound ht ht' ht6 hr hs hstep x (-y) hx (by simpa using hy)
      (by simpa using ho)
    change |⟪Δ w,Y x-Y (-y)⟫_ℝ| ≤ _ at hn
    rwa [eY] at hn
  let q := Δ x+Δ y-Δ v-Δ w
  have hq : ‖q‖≤64*t^3 := by
    have h1 := bisector_sum_error h ht ht6 hs0 x y hx hy ho
    have h2 := bisector_sum_error h ht ht6 hr x y hx hy ho
    have hh := norm_sub_le (Y x+Y y-Y v-Y w) (Z x+Z y-Z v-Z w)
    rw [show (Y x+Y y-Y v-Y w)-(Z x+Z y-Z v-Z w)=q by dsimp only [q,Δ]; abel] at hh
    change ‖Y x+Y y-Y v-Y w‖ ≤ _ at h1
    change ‖Z x+Z y-Z v-Z w‖ ≤ _ at h2
    nlinarith [mul_nonneg (show 0≤1-r by linarith) (pow_nonneg ht.le 3),
      mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg ht.le 3)]
  have hD : ‖D‖≤2 := by
    refine (h.upper _ _).trans ?_
    rw [← smul_sub,norm_smul,RCLike.norm_ofReal,abs_of_nonneg hs0]
    have hu := norm_sub_le x y; rw [hx,hy] at hu
    nlinarith [mul_le_mul_of_nonneg_left hu hs0]
  have hqD : |⟪q,D⟫_ℝ|≤128*t^3 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hq hD (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))
  change |⟪Δ x+Δ y,D⟫_ℝ| ≤ _
  have he : Δ x+Δ y=q+Δ v+Δ w := by dsimp only [q]; abel
  rw [he,inner_add_left,inner_add_left]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans
    (by linarith only [hqD,hpos,hneg,pow_nonneg ht.le 3])

end TruthMines.Results.OptimalMatrixOrbitDimension
