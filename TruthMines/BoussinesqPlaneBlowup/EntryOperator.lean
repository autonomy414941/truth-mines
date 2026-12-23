import TruthMines.BoussinesqPlaneBlowup.SobolevTime
import TruthMines.BoussinesqPlaneBlowup.Helmholtz

/-!
# The two-point operator with field coefficients

For a family `m k i j` of time-dependent fields the operator
`h ↦ h + m₀ w'' + 2 m₁ w' + m₂ w`, with `w'' = P h` and `w(0) = w(τ) = 0`, acts on time-dependent
pairs of square integrable functions. It is a sum of twelve terms, each linear in one coefficient.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- Time-dependent pairs of square integrable functions. -/
def TH (τ : ℝ) : Type := C(Time τ, Pair L2Lab)

noncomputable instance : NormedAddCommGroup (TH τ) :=
  inferInstanceAs (NormedAddCommGroup C(Time τ, Pair L2Lab))

noncomputable instance : NormedSpace ℝ (TH τ) :=
  inferInstanceAs (NormedSpace ℝ C(Time τ, Pair L2Lab))

instance : CompleteSpace (TH τ) := inferInstanceAs (CompleteSpace C(Time τ, Pair L2Lab))

noncomputable instance : Shift (TH τ) := inferInstanceAs (Shift C(Time τ, Pair L2Lab))

/-- The value at a given time. -/
noncomputable def atH (t : Time τ) : TH τ →L[ℝ] Pair L2Lab :=
  show C(Time τ, Pair L2Lab) →L[ℝ] Pair L2Lab from ContinuousMap.evalCLM ℝ t

theorem TH.ext {u w : TH τ} (h : ∀ t, atH t u = atH t w) : u = w := ContinuousMap.ext h

/-- A component of a pair. -/
noncomputable def coord (i : Fin 2) : Pair L2Lab →L[ℝ] L2Lab :=
  if i = 0 then WithLp.fstL 2 ℝ L2Lab L2Lab else WithLp.sndL 2 ℝ L2Lab L2Lab

/-- The pair with one nonzero component. -/
noncomputable def incl (i : Fin 2) : L2Lab →L[ℝ] Pair L2Lab :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ L2Lab L2Lab).symm : (L2Lab × L2Lab) →L[ℝ] Pair L2Lab).comp
    (if i = 0 then ContinuousLinearMap.inl ℝ L2Lab L2Lab else ContinuousLinearMap.inr ℝ L2Lab L2Lab)

theorem coord_incl (i j : Fin 2) (f : L2Lab) : coord i (incl j f) = if i = j then f else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem pair_ext {x y : Pair L2Lab} (h : ∀ i, coord i x = coord i y) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext (h 0) (h 1))

theorem norm_coord_le (i : Fin 2) (x : Pair L2Lab) : ‖coord i x‖ ≤ ‖x‖ := by
  fin_cases i
  exacts [WithLp.norm_fst_le _ x, WithLp.norm_snd_le _ x]

theorem norm_incl_le (i : Fin 2) (f : L2Lab) : ‖incl i f‖ ≤ ‖f‖ := by
  fin_cases i
  · exact (WithLp.norm_toLp_fst (p := 2) (α := L2Lab) (β := L2Lab) f).le
  · exact (WithLp.norm_toLp_snd (p := 2) (α := L2Lab) (β := L2Lab) f).le

theorem coord_shift (i : Fin 2) (v : Shifts) (x : Pair L2Lab) :
    coord i (shift v x) = shift v (coord i x) := by fin_cases i <;> rfl

theorem incl_shift (i : Fin 2) (v : Shifts) (f : L2Lab) :
    incl i (shift v f) = shift v (incl i f) := by
  refine pair_ext fun j => ?_
  rw [coord_shift, coord_incl, coord_incl]
  split_ifs
  exacts [rfl, (map_zero _).symm]

/-- A component at every time. -/
noncomputable def coordT (i : Fin 2) : TH τ →L[ℝ] TL τ :=
  show C(Time τ, Pair L2Lab) →L[ℝ] C(Time τ, L2Lab) from mapTime τ (coord i)

/-- The inclusion of a component at every time. -/
noncomputable def inclT (i : Fin 2) : TL τ →L[ℝ] TH τ :=
  show C(Time τ, L2Lab) →L[ℝ] C(Time τ, Pair L2Lab) from mapTime τ (incl i)

/-- Multiplication of a time-dependent square integrable function by a time-dependent field. -/
noncomputable def mulT : TF τ →L[ℝ] TL τ →L[ℝ] TL τ :=
  show C(Time τ, WaveField) →L[ℝ] C(Time τ, L2Lab) →L[ℝ] C(Time τ, L2Lab) from
    (applyTime τ).comp (mapTime τ (mulL2.comp WaveField.bc))

theorem atL_mulT (t : Time τ) (a : TF τ) (u : TL τ) :
    atL t (mulT a u) = mulL2 (WaveField.bc (atTime t a)) (atL t u) := rfl

theorem atL_coordT (t : Time τ) (i : Fin 2) (h : TH τ) : atL t (coordT i h) = coord i (atH t h) :=
  rfl

theorem atH_inclT (t : Time τ) (i : Fin 2) (u : TL τ) : atH t (inclT i u) = incl i (atL t u) := rfl

theorem coordT_inclT (i j : Fin 2) (u : TL τ) : coordT i (inclT j u) = if i = j then u else 0 := by
  refine TL.ext fun t => ?_
  rw [atL_coordT, atH_inclT, coord_incl]
  split_ifs
  exacts [rfl, (map_zero _).symm]

theorem TH.ext_coord {u w : TH τ} (h : ∀ i, coordT i u = coordT i w) : u = w :=
  TH.ext fun t => pair_ext fun i => by rw [← atL_coordT, ← atL_coordT, h]

theorem mulT_shift (v : Shifts) (a : TF τ) (u : TL τ) :
    mulT (shift v a) (shift v u) = shift v (mulT a u) := TL.ext fun t => by
  rw [atL_mulT, atL_shift, atL_shift, atL_mulT, atTime_shift, WaveField.bc_shift, mulL2_shift]

theorem coordT_shift (i : Fin 2) (v : Shifts) (h : TH τ) :
    coordT i (shift v h) = shift v (coordT i h) := TL.ext fun t => coord_shift i v (atH t h)

theorem inclT_shift (i : Fin 2) (v : Shifts) (u : TL τ) :
    inclT i (shift v u) = shift v (inclT i u) := TH.ext fun t => incl_shift i v (atL t u)

theorem toL2_tmul (a b : TF τ) : toL2 (a ⋆ b) = mulT a (toL2 b) := rfl

theorem norm_coordT_le (i : Fin 2) (h : TH τ) : ‖coordT i h‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (norm_coord_le i _).trans (ContinuousMap.norm_coe_le_norm (show C(Time τ, Pair L2Lab) from h) t)

theorem norm_inclT_le (i : Fin 2) (u : TL τ) : ‖inclT i u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (norm_incl_le i _).trans (ContinuousMap.norm_coe_le_norm (show C(Time τ, L2Lab) from u) t)

theorem norm_mulT_le (a : TF τ) (u : TL τ) : ‖mulT a u‖ ≤ ‖a‖ * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  refine (norm_mulL2_le (WaveField.bc (atTime t a)) (atL t u)).trans ?_
  gcongr
  · exact (WaveField.norm_bc_le _).trans (norm_atTime_le t a)
  · exact ContinuousMap.norm_coe_le_norm (show C(Time τ, L2Lab) from u) t

variable (hτ : 0 < τ) (d : Fin 2 → Shifts)

/-- The projection onto divergence-free fields at every time. -/
noncomputable def projT : TH τ →L[ℝ] TH τ :=
  show C(Time τ, Pair L2Lab) →L[ℝ] C(Time τ, Pair L2Lab) from
    mapTime τ (leray (d 0) (d 1) L2Lab)

/-- The operators `w''`, `2 w'`, `w` for `w'' = y` and `w(0) = w(τ) = 0`. -/
noncomputable def timeOp (k : Fin 3) : TH τ →L[ℝ] TH τ :=
  show C(Time τ, Pair L2Lab) →L[ℝ] C(Time τ, Pair L2Lab) from
    if k = 0 then ContinuousLinearMap.id ℝ _ else
      if k = 1 then (2 : ℝ) • greenDeriv hτ else green hτ

theorem projT_shift (v : Shifts) (h : TH τ) : projT d (shift v h) = shift v (projT d h) :=
  TH.ext fun t => leray_shift (d 0) (d 1) v (atH t h)

theorem norm_projT_le (h : TH τ) : ‖projT d h‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (Submodule.norm_starProjection_apply_le _ _).trans
      (ContinuousMap.norm_coe_le_norm (show C(Time τ, Pair L2Lab) from h) t)

theorem timeOp_shift (k : Fin 3) (v : Shifts) (h : TH τ) :
    timeOp hτ k (shift v h) = shift v (timeOp hτ k h) := by
  have h1 := mapTime_green hτ (shift v : Pair L2Lab →ₗᵢ[ℝ] Pair L2Lab).toContinuousLinearMap h
  have h2 := mapTime_greenDeriv hτ (shift v : Pair L2Lab →ₗᵢ[ℝ] Pair L2Lab).toContinuousLinearMap h
  fin_cases k
  · rfl
  · refine Eq.trans ?_ (map_smul (shift v : TH τ →ₗᵢ[ℝ] TH τ) (2 : ℝ) _).symm
    exact congrArg (fun z : TH τ => (2 : ℝ) • z) h2.symm
  · exact h1.symm

theorem norm_timeOp_le (h1 : τ ≤ 1) (k : Fin 3) (h : TH τ) : ‖timeOp hτ k h‖ ≤ 4 * ‖h‖ := by
  have hh := norm_nonneg h
  have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le h1
  fin_cases k
  · change ‖h‖ ≤ _; linarith
  · refine (norm_smul_le (2 : ℝ) _).trans ?_
    rw [Real.norm_of_nonneg zero_le_two]
    have h2 : ‖(show TH τ from greenDeriv hτ h)‖ ≤ 2 * τ * ‖h‖ := norm_greenDeriv_apply_le hτ h
    change 2 * ‖(show TH τ from greenDeriv hτ h)‖ ≤ _
    nlinarith
  · refine (norm_green_apply_le hτ h).trans ?_
    change 2 * τ ^ 2 * ‖h‖ ≤ _
    nlinarith

/-- One term of the operator, linear in its coefficient. -/
noncomputable def entry (k : Fin 3) (i j : Fin 2) : TF τ →L[ℝ] TH τ →L[ℝ] TH τ :=
  ((ContinuousLinearMap.compL ℝ (TH τ) (TL τ) (TH τ) (inclT i)).comp
    ((ContinuousLinearMap.compL ℝ (TH τ) (TL τ) (TL τ)).flip
      ((coordT j).comp ((timeOp hτ k).comp (projT d))))).comp mulT

theorem entry_apply (k : Fin 3) (i j : Fin 2) (a : TF τ) (h : TH τ) :
    entry hτ d k i j a h = inclT i (mulT a (coordT j (timeOp hτ k (projT d h)))) := rfl

theorem entry_shift (k : Fin 3) (i j : Fin 2) (v : Shifts) (a : TF τ) (h : TH τ) :
    entry hτ d k i j (shift v a) (shift v h) = shift v (entry hτ d k i j a h) := by
  rw [entry_apply, entry_apply, projT_shift, timeOp_shift, coordT_shift, mulT_shift, inclT_shift]

theorem norm_entry_le (h1 : τ ≤ 1) (k : Fin 3) (i j : Fin 2) : ‖entry hτ d k i j‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun a h => ?_
  rw [entry_apply]
  calc _ ≤ ‖a‖ * ‖timeOp hτ k (projT d h)‖ :=
        (norm_inclT_le i _).trans ((norm_mulT_le a _).trans (by gcongr; exact norm_coordT_le j _))
    _ ≤ ‖a‖ * (4 * ‖h‖) := by
        gcongr
        exact (norm_timeOp_le hτ h1 k _).trans (by gcongr; exact norm_projT_le d h)
    _ = _ := by ring

/-- Coefficients of the operator. -/
abbrev Coef (τ : ℝ) := Fin 3 → Fin 2 → Fin 2 → TF τ

/-- The two-point operator with given coefficients. -/
noncomputable def opOf (m : Coef τ) : TH τ →L[ℝ] TH τ :=
  ContinuousLinearMap.id ℝ _ + ∑ k, ∑ i, ∑ j, entry hτ d k i j (m k i j)

theorem opOf_apply (m : Coef τ) (h : TH τ) :
    opOf hτ d m h = h + ∑ k, ∑ i, ∑ j, entry hτ d k i j (m k i j) h := by
  simp only [opOf, add_apply, ContinuousLinearMap.id_apply, sum_apply]

theorem opOf_shift (m : Coef τ) (v : Shifts) (h : TH τ) :
    opOf hτ d (fun k i j => shift v (m k i j)) (shift v h) = shift v (opOf hτ d m h) := by
  simp only [opOf_apply, entry_shift, map_add, map_sum]

theorem coordT_opOf (m : Coef τ) (h : TH τ) (i : Fin 2) :
    coordT i (opOf hτ d m h) = coordT i h +
      ∑ k, ∑ j, mulT (m k i j) (coordT j (timeOp hτ k (projT d h))) := by
  simp only [opOf_apply, map_add, map_sum, entry_apply, coordT_inclT]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq Finset.univ i]
  simp

end TruthMines.BoussinesqPlaneBlowup
