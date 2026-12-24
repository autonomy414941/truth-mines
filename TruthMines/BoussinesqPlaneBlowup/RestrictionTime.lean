import TruthMines.BoussinesqPlaneBlowup.Restriction

/-!
# Restriction of time-dependent fields and flows

The restriction `z = m · a` is multiplicative, commutes with time derivatives, and turns an exact flow
in the variables `(a, z)` into an exact flow that depends on the labels only.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

section General

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]

theorem orbitNorm_comp_clm_le {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : V →L[ℝ] W} {Λ : ℝ≥0} (hA : ‖A‖₊ ≤ Λ) (ρ : ℝ≥0) {u : W → E} (hu : ContDiff ℝ ∞ u) :
    orbitNorm ρ (fun v => u (A v)) ≤ orbitNorm (Λ * ρ) u := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  have h1 : iteratedFDeriv ℝ k (u ∘ A) 0 =
      (iteratedFDeriv ℝ k u (A 0)).compContinuousLinearMap fun _ => A :=
    A.iteratedFDeriv_comp_right hu 0 (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ k (fun v => u (A v)) 0‖₊ ≤ ‖iteratedFDeriv ℝ k u 0‖₊ * Λ ^ k := by
    change ‖iteratedFDeriv ℝ k (u ∘ A) 0‖₊ ≤ _
    rw [h1, map_zero, ← NNReal.coe_le_coe]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, NNReal.coe_mul, NNReal.coe_pow]
    gcongr
    · exact le_rfl
    · exact_mod_cast hA
  calc _ ≤ (‖iteratedFDeriv ℝ k u 0‖₊ * Λ ^ k : ℝ≥0) * (orbitWeight ρ k : ℝ≥0∞) := by
        gcongr; exact_mod_cast h2
    _ = _ := by
        rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
        congr 1
        simp only [orbitWeight, mul_pow]
        ring

variable {L : B →L[ℝ] B} {A : Shifts →L[ℝ] Shifts} (hL : ∀ v x, L (shift (A v) x) = shift v (L x))
include hL

theorem orb_twist (x : B) : orb (L x) = fun v => L (orb x (A v)) := funext fun v => (hL v x).symm

theorem isSmooth_twist {x : B} (hx : IsSmooth x) : IsSmooth (L x) := by
  unfold IsSmooth
  rw [orb_twist hL]
  exact L.contDiff.comp (hx.comp A.contDiff)

theorem dir_twist {x : B} (hx : IsSmooth x) (e : Shifts) : dir e (L x) = L (dir (A e) x) := by
  refine dir_eq (L := L.comp ((fderiv ℝ (orb x) 0).comp A)) ?_ e
  rw [orb_twist hL]
  have h1 : HasFDerivAt (orb x) (fderiv ℝ (orb x) 0) (A 0) := by
    rw [map_zero]; exact hx.hasFDerivAt 0
  exact L.hasFDerivAt.comp 0 (h1.comp 0 A.hasFDerivAt)

theorem anorm_twist_le {Λ : ℝ≥0} (hA : ‖A‖₊ ≤ Λ) (h1 : ‖L‖ₑ ≤ 1) (ρ : ℝ≥0) {x : B}
    (hx : IsSmooth x) : anorm ρ (L x) ≤ anorm (Λ * ρ) x := by
  unfold anorm
  rw [orb_twist hL]
  refine (orbitNorm_clm_comp_le ρ L (hx.comp A.contDiff)).trans ?_
  calc _ ≤ 1 * orbitNorm (Λ * ρ) (orb x) := by
        gcongr
        exact orbitNorm_comp_clm_le hA ρ hx
    _ = _ := one_mul _

end General

variable {τ : ℝ} (m : Fin 2 → ℝ)

/-- An average over the phase at every time. -/
noncomputable def restrT (i : Fin 2) : TF τ →L[ℝ] TF τ :=
  show C(Time τ, WaveField) →L[ℝ] C(Time τ, WaveField) from mapTime τ (restrL i m)

theorem atTime_restrT (i : Fin 2) (f : TF τ) (t : Time τ) :
    atTime t (restrT m i f) = restrL i m (atTime t f) := rfl

theorem restrT_shift (i : Fin 2) (v : Shifts) (f : TF τ) :
    restrT m i (shift (lift3L m v) f) = shift v (restrT m i f) := TF.ext_time fun t => by
  rw [atTime_restrT, atTime_shift, atTime_shift, atTime_restrT, restrL_shift]

theorem norm_restrT_le (i : Fin 2) (f : TF τ) : ‖restrT m i f‖ ≤ ‖f‖ :=
  TF.norm_le (norm_nonneg _) fun t => by
    rw [atTime_restrT]
    exact (norm_restrL_apply_le i m _).trans (norm_atTime_le t f)

/-- An average over the phase for jets. -/
noncomputable def restrJ (i : Fin 2) : Jet τ →L[ℝ] Jet τ :=
  show TF τ × TF τ × TF τ →L[ℝ] TF τ × TF τ × TF τ from
    (restrT m i).prodMap ((restrT m i).prodMap (restrT m i))

theorem d0_restrJ (i : Fin 2) (a : Jet τ) : d0 (restrJ m i a) = restrT m i (d0 a) := rfl
theorem d1_restrJ (i : Fin 2) (a : Jet τ) : d1 (restrJ m i a) = restrT m i (d1 a) := rfl
theorem d2_restrJ (i : Fin 2) (a : Jet τ) : d2 (restrJ m i a) = restrT m i (d2 a) := rfl

theorem restrJ_shift (i : Fin 2) (v : Shifts) (a : Jet τ) :
    restrJ m i (shift (lift3L m v) a) = shift v (restrJ m i a) :=
  Jet.ext (restrT_shift m i v (d0 a)) (restrT_shift m i v (d1 a)) (restrT_shift m i v (d2 a))

theorem norm_restrJ_le (i : Fin 2) (a : Jet τ) : ‖restrJ m i a‖ ≤ ‖a‖ :=
  Jet.norm_le ((norm_restrT_le m i _).trans (norm_d0_le a))
    ((norm_restrT_le m i _).trans (norm_d1_le a)) ((norm_restrT_le m i _).trans (norm_d2_le a))

/-- The restriction of a field to `z = m · a`. -/
noncomputable def rest (f : TF τ) : TF τ := restrT m 0 f + restrT m 1 (dir (ax 2) f)

/-- The restriction of a jet to `z = m · a`. -/
noncomputable def restJ (a : Jet τ) : Jet τ := restrJ m 0 a + restrJ m 1 (dir (ax 2) a)

variable {m}

theorem ev_rest {f : TF τ} (hf : IsSmooth f) (t : Time τ) (x : Lab) :
    ev (rest m f) t x = ev f t (slide m x 0) := by
  have h1 : IsSmooth (atTime t f) := hf.map (atTime t) (atTime_shift t)
  have h2 : atTime t (dir (ax 2) f) = dir (ax 2) (atTime t f) :=
    (dir_map (atTime t) (atTime_shift t) hf _).symm
  rw [rest, ev_add]
  change WaveField.bc (restrL 0 m (atTime t f)) x +
    WaveField.bc (restrL 1 m (atTime t (dir (ax 2) f))) x = _
  rw [h2, restrL_add_restrL m h1]
  rfl

theorem isSmooth_rest {f : TF τ} (hf : IsSmooth f) : IsSmooth (rest m f) :=
  (isSmooth_twist (restrT_shift m 0) hf).add (isSmooth_twist (restrT_shift m 1) (hf.dir _))

theorem isSmooth_restJ {a : Jet τ} (ha : IsSmooth a) : IsSmooth (restJ m a) :=
  (isSmooth_twist (restrJ_shift m 0) ha).add (isSmooth_twist (restrJ_shift m 1) (ha.dir _))

theorem dir_d1 {a : Jet τ} (ha : IsSmooth a) (e : Shifts) : dir e (d1 a) = d1 (dir e a) :=
  dir_map d1 d1_shift ha e

theorem d0_restJ {a : Jet τ} (ha : IsSmooth a) : d0 (restJ m a) = rest m (d0 a) := by
  rw [restJ, d0_add, d0_restrJ, d0_restrJ, ← dir_d0 ha]; rfl

theorem d1_restJ {a : Jet τ} (ha : IsSmooth a) : d1 (restJ m a) = rest m (d1 a) := by
  rw [restJ, map_add, d1_restrJ, d1_restrJ, ← dir_d1 ha]; rfl

theorem d2_restJ {a : Jet τ} (ha : IsSmooth a) : d2 (restJ m a) = rest m (d2 a) := by
  rw [restJ, d2_add, d2_restrJ, d2_restrJ, ← dir_d2 ha]; rfl

theorem dir_rest {f : TF τ} (hf : IsSmooth f) (e : Shifts) :
    dir e (rest m f) = rest m (dir (lift3L m e) f) := by
  rw [rest, dir_add (isSmooth_twist (restrT_shift m 0) hf)
    (isSmooth_twist (restrT_shift m 1) (hf.dir _)), dir_twist (restrT_shift m 0) hf,
    dir_twist (restrT_shift m 1) (hf.dir _), dir_comm hf]
  rfl

theorem dir_restJ {a : Jet τ} (ha : IsSmooth a) (e : Shifts) :
    dir e (restJ m a) = restJ m (dir (lift3L m e) a) := by
  rw [restJ, dir_add (isSmooth_twist (restrJ_shift m 0) ha)
    (isSmooth_twist (restrJ_shift m 1) (ha.dir _)), dir_twist (restrJ_shift m 0) ha,
    dir_twist (restrJ_shift m 1) (ha.dir _), dir_comm ha]
  rfl

theorem enorm_clm_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (h : ∀ x, ‖L x‖ ≤ ‖x‖) : ‖L‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (L.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact h x)

theorem anorm_rest_le {Λ : ℝ≥0} (hA : ‖lift3L m‖₊ ≤ Λ) (ρ : ℝ≥0) {f : TF τ} (hf : IsSmooth f) :
    anorm ρ (rest m f) ≤ anorm (Λ * ρ) f + anorm (Λ * ρ) (dir (ax 2) f) :=
  (anorm_add_le ρ (isSmooth_twist (restrT_shift m 0) hf)
    (isSmooth_twist (restrT_shift m 1) (hf.dir _))).trans (add_le_add
      (anorm_twist_le (restrT_shift m 0) hA (enorm_clm_le_one (norm_restrT_le m 0)) ρ hf)
      (anorm_twist_le (restrT_shift m 1) hA (enorm_clm_le_one (norm_restrT_le m 1)) ρ (hf.dir _)))

theorem anorm_restJ_le {Λ : ℝ≥0} (hA : ‖lift3L m‖₊ ≤ Λ) (ρ : ℝ≥0) {a : Jet τ} (ha : IsSmooth a) :
    anorm ρ (restJ m a) ≤ anorm (Λ * ρ) a + anorm (Λ * ρ) (dir (ax 2) a) :=
  (anorm_add_le ρ (isSmooth_twist (restrJ_shift m 0) ha)
    (isSmooth_twist (restrJ_shift m 1) (ha.dir _))).trans (add_le_add
      (anorm_twist_le (restrJ_shift m 0) hA (enorm_clm_le_one (norm_restrJ_le m 0)) ρ ha)
      (anorm_twist_le (restrJ_shift m 1) hA (enorm_clm_le_one (norm_restrJ_le m 1)) ρ (ha.dir _)))

theorem flat_restrT (i : Fin 2) (f : TF τ) : Flat (restrT m i f) := fun s => by
  have h1 : lift3L m (0, 0, s) = 0 := by simp [lift3L_apply]
  rw [← restrT_shift, h1, shift_zero]

theorem flat_rest (f : TF τ) : Flat (rest m f) := (flat_restrT 0 f).add (flat_restrT 1 _)

theorem flat_restJ (a : Jet τ) : Flat (restJ m a) := by
  have h : ∀ i (b : Jet τ), Flat (restrJ m i b) := fun i b s =>
    Jet.ext (flat_restrT i (d0 b) s) (flat_restrT i (d1 b) s) (flat_restrT i (d2 b) s)
  exact (h 0 a).add (h 1 _)

theorem isTimeDeriv_restrT {hτ : 0 < τ} (i : Fin 2) {f g : TF τ}
    (h : IsTimeDeriv hτ f.toC g.toC) :
    IsTimeDeriv hτ (restrT m i f).toC (restrT m i g).toC := h.map (restrL i m)

theorem restJ_mem_realJets {hτ : 0 < τ} {a : Jet τ} (hs : IsSmooth a) (ha : a ∈ realJets hτ) :
    restJ m a ∈ realJets hτ := by
  have h : ∀ i (b : Jet τ), b ∈ realJets hτ → restrJ m i b ∈ realJets hτ := fun i b hb =>
    ⟨isTimeDeriv_restrT i hb.1, isTimeDeriv_restrT i hb.2⟩
  exact (realJets hτ).add_mem (h 0 a ha) (h 1 _ (dir_mem_realJets hs ha _))

theorem rest_mul {f g : TF τ} (hf : IsSmooth f) (hg : IsSmooth g) :
    rest m (f ⋆ g) = rest m f ⋆ rest m g := TF.ext fun t x => by
  rw [ev_rest (hf.tmul hg), ev_mul, ev_mul, ev_rest hf, ev_rest hg]

theorem rest_add {f g : TF τ} (hf : IsSmooth f) (hg : IsSmooth g) :
    rest m (f + g) = rest m f + rest m g := TF.ext fun t x => by
  rw [ev_rest (hf.add hg), ev_add, ev_add, ev_rest hf, ev_rest hg]

theorem rest_sub {f g : TF τ} (hf : IsSmooth f) (hg : IsSmooth g) :
    rest m (f - g) = rest m f - rest m g := TF.ext fun t x => by
  rw [ev_rest (hf.sub hg), ev_sub, ev_sub, ev_rest hf, ev_rest hg]

theorem ev_flat {f : TF τ} (hf : Flat f) (t : Time τ) (x : Lab) (y : UnitAddCircle) :
    ev f t (slide m x y) = ev f t x := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (((m 0 * x.1 + m 1 * x.2.1 : ℝ) : UnitAddCircle)
    + y - x.2.2)
  have h1 : slide m x y = x + toLab (0, 0, s) := by
    refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm ?_)
    change _ = x.2.2 + (s : UnitAddCircle)
    have h2 : (s : UnitAddCircle) = ((m 0 * x.1 + m 1 * x.2.1 : ℝ) : UnitAddCircle) + y - x.2.2 := hs
    rw [h2]
    change ((m 0 * x.1 + m 1 * x.2.1 : ℝ) : UnitAddCircle) + y = _
    abel
  rw [h1, ← ev_shift, hf s]

theorem rest_of_flat {f : TF τ} (hs : IsSmooth f) (hf : Flat f) : rest m f = f :=
  TF.ext fun t x => by rw [ev_rest hs, ev_flat hf]

end TruthMines.BoussinesqPlaneBlowup
