module

public import TruthMines.Results.OptimalMatrixOrbitDimension.BisectorEstimates

/-! # Off-shell tests and pairwise radial bounds in the genuine orbit metric -/

@[expose] public section

open Real
open scoped InnerProductSpace BigOperators Matrix

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {F : RowSpace 𝕜 n → Coordinates m}

noncomputable def atRadius (F : RowSpace 𝕜 n → Coordinates m) (s : ℝ)
    (x : RowSpace 𝕜 n) : Coordinates m := F ((s:𝕜) • x)

theorem RowBounds.radial_delta {e : ℝ} (h : RowBounds F e) {r s : ℝ} (hrs : r≤s)
    {u : RowSpace 𝕜 n} (hu : ‖u‖=1) :
    ‖atRadius F s u-atRadius F r u‖ ≤ s-r := by
  have hh := h.upper ((s:𝕜) • u) ((r:𝕜) • u)
  rw [← sub_smul,← RCLike.ofReal_sub,norm_smul,RCLike.norm_ofReal,hu,mul_one,
    abs_of_nonneg (sub_nonneg.mpr hrs)] at hh
  exact hh

theorem RowBounds.bisector_radial_bound {t r s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht' : t≤1/16) (ht6 : t^6 ≤ 1/16) (hr : 0≤r) (hs : s≤1)
    (hstep : s-r=t^2) (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (ho : ⟪x,y⟫_𝕜=0) :
    |⟪atRadius F s (bisector x y)-atRadius F r (bisector x y),
        atRadius F s x-atRadius F s y⟫_ℝ| ≤ 140*t^3 := by
  let v := bisector x y
  let w := bisector x (-y)
  let u := fun d => circleRow v w d
  let Y := atRadius F s
  let b := Y v-atRadius F r v
  let D := Y x-Y y
  let a := fun d => Y (u d)-Y v
  have hrs : r≤s := by linarith [sq_nonneg t]
  have hs0 := hr.trans hrs
  have ⟨hv,hw,hvw⟩ := bisectors_orthonormal x y hx hy ho
  have hu (d) : ‖u d‖=1 := circleRow_norm _ _ hv hw hvw _
  have hc (d) : ⟪u d,v⟫_𝕜 = (cos d:𝕜) := by
    have h0 : circleRow v w 0=v := by simp [circleRow]
    simpa only [h0,sub_zero] using circleRow_inner v w hv hw hvw d 0
  have lower (d) (hd : |d|=t) : s^2*(sin t^2-128*t^6) ≤ ‖a d‖^2 := by
    have h' := (abs_le.mp (h.shell_scaled ht ht6 s hs0 (u d) v (hu d) hv)).1
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
      mul_pow,unitProjector_sub_sq _ _ (hu d) hv,hc,RCLike.norm_ofReal,sq_abs,
      div_pow,Real.sq_sqrt (by norm_num)] at h'
    have htang : sin t^2=1-cos d^2 := by
      rw [← hd]; have := sin_sq_add_cos_sq |d|; rw [cos_abs] at this; linarith
    change s^2*(_-_) ≤ ‖atRadius F s (u d)-atRadius F s v‖^2
    dsimp only [atRadius]
    rw [htang]; nlinarith only [h']
  have upper (d) (hd : |d|=t) : ‖a d+b‖^2 ≤ t^4+r*s*t^2 := by
    have he : a d+b = Y (u d)-atRadius F r v := by dsimp only [a,b]; abel
    rw [he]
    have h' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (h.upper ((s:𝕜) • u d) ((r:𝕜) • v))
    rw [norm_sub_sq (𝕜 := 𝕜) ((s:𝕜) • u d) ((r:𝕜) • v),norm_smul,norm_smul,RCLike.norm_ofReal,RCLike.norm_ofReal,
      abs_of_nonneg hs0,abs_of_nonneg hr,hu,hv,inner_smul_left,inner_smul_right,
      hc,RCLike.conj_ofReal,← RCLike.ofReal_mul,← RCLike.ofReal_mul,RCLike.ofReal_re] at h'
    have hcos : 2*(1-cos d) ≤ t^2 := by
      have hpi := sin_sq_le_sq (x := d/2)
      have htr : cos d=1-2*sin (d/2)^2 := by
        have hh := cos_two_mul (d/2); rw [show 2*(d/2)=d by ring] at hh
        nlinarith [sin_sq_add_cos_sq (d/2)]
      rw [← hd,sq_abs,htr]; nlinarith
    have hstep' := congrArg (fun q : ℝ => q^2) hstep
    change ‖F ((s:𝕜) • u d)-F ((r:𝕜) • v)‖^2 ≤ _
    nlinarith only [h',hstep',mul_le_mul_of_nonneg_left hcos (mul_nonneg hr hs0)]
  have hp := h.bisector_increment ht ht' ht6 hs0 (abs_of_pos ht) x y hx hy ho
  have hn := h.bisector_increment ht ht' ht6 hs0 (by rw [abs_neg,abs_of_pos ht] : |-t|=t) x y hx hy ho
  have hh : ‖b‖≤t^2 := (h.radial_delta hrs hv).trans hstep.le
  apply radial_inner_of_opposite_probes ht ht' hr hrs hs (a t) (a (-t)) b D hh hp
    (by
      change ‖(-t) • D - a (-t)‖ ≤ 65*s*t^2 at hn
      simpa only [smul_neg,neg_smul] using hn)
    (lower t (abs_of_pos ht)) (lower (-t) (by simp [ht.le]))
    (upper t (abs_of_pos ht)) (upper (-t) (by simp [ht.le]))

end TruthMines.Results.OptimalMatrixOrbitDimension
