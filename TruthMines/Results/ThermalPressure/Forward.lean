module

public import TruthMines.Results.ThermalPressure.Smoothing
public import TruthMines.Results.ThermalPressure.Geometry
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Local propagation through the physical transfer

Half weights outside a bounded neighborhood cancel exactly. This avoids a
volume-dependent bound on the inverse of the spatial weight.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## The full physical Wilson transfer in factored form
-/

section

variable {L : ℕ} [NeZero L]

/-- In temporal gauge no additional Gauss projection is needed on a
physical input. -/
theorem transfer_full {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    ((transfer 2 (cube L) hβ).op v).1 =
      wilsonTransferL2 β (sliceWeight β) v.1 := by
  rw [op_eq]
  apply Lp.ext
  have hv := physical_output (Real.sqrt β) v
  unfold output at hv
  rw [Real.sq_sqrt hβ] at hv
  exact hv.trans (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ)
    (wilsonTransferContinuous β (sliceWeight β) v.1)).symm

private theorem full_with_wall {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    wilsonTransferContinuous β (sliceWeight β) v.1 =
      (wall Finset.univ β).1 * wilsonTransferContinuous β 1 ((wall Finset.univ β).M v).1 := by
  ext U : 1
  rw [wilsonTransferContinuous_eq_integral hβ, ContinuousMap.mul_apply,
    wilsonTransferContinuous_eq_integral hβ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [observable_apply (wall Finset.univ β) v] with V hV
  simp only [ContinuousMap.one_apply, star_one, one_mul]
  change ((wall Finset.univ β).M v).1 V = (wall Finset.univ β).1 V * v.1 V at hV
  rw [hV, wall_eq, sliceWeight_apply, sliceWeight_apply, ← starRingEnd_apply,
    Complex.conj_ofReal]
  ring

/-- Exact factorization of the spatially periodic, gauge-invariant
Wilson operator, including both half weights and no change of scale. -/
theorem factor_transfer (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    (transfer 2 (cube L) hβ).op =
      (wall Finset.univ β).M * layer Finset.univ (stepK_central β) * (wall Finset.univ β).M := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [transfer_full hβ]
  change sliceToLp (wilsonTransferContinuous β (sliceWeight β) v.1) =
    ((wall Finset.univ β).M
      (layer Finset.univ (stepK_central β) ((wall Finset.univ β).M v))).1
  rw [full_with_wall hβ]
  exact (physicalSliceMultiplier_toLp _ _ _ _ (kinetic_layer hβ _)).symm

end

/-!
## Local operators and disjoint support on the physical space
-/

section

variable {L : ℕ} [NeZero L]

/-- The algebra used in the transfer step. We only need products of
multipliers localized on s and central convolution operators on s. -/
inductive Inside (s : Finset (Edge L)) : Op L → Prop where
  | diag (F : Obs L) (h : ∀ e ∉ s, ∀ x U, F.1 (move e x U) = F.1 U) : Inside s F.M
  | link (e : Edge L) (he : e ∈ s) {q : LinkFn} (hq : Central q) : Inside s (linkOp e hq)
  | mul {A B : Op L} (ha : Inside s A) (hb : Inside s B) : Inside s (A * B)

namespace Inside

variable {s t : Finset (Edge L)} {A B : Op L}

theorem one (s : Finset (Edge L)) : Inside s 1 := by
  rw [← SliceObs.M_one (S := cube L) (N := 2)]
  exact diag _ (fun _ _ _ _ => rfl)

theorem mono (ha : Inside s A) (h : s ⊆ t) : Inside t A := by
  induction ha with
  | diag F hf => exact diag F fun e he => hf e (mt (@h e) he)
  | link e he hq => exact link e (h he) hq
  | mul _ _ ha hb => exact ha.mul hb

theorem adjoint (ha : Inside s A) : Inside s (star A) := by
  induction ha with
  | diag F hf =>
    rw [← SliceObs.M_star]
    apply diag
    intro e he x U
    change star (F.1 (move e x U)) = star (F.1 U)
    rw [hf e he]
  | link e he hq =>
    rw [linkOp_star]
    exact link _ he _
  | @mul A B _ _ ha hb =>
    have h : star (A*B) = star B * star A := star_mul A B
    rw [h]
    exact hb.mul ha

theorem commute (ha : Inside s A) (hb : Inside t B) (hd : Disjoint s t) : Commute A B := by
  induction ha with
  | diag F hf =>
    induction hb with
    | diag G _ => exact observable_commute F G
    | link e he hq => exact (link_commute_of_fixed e hq F (hf e
        (fun h => Finset.disjoint_left.mp hd h he))).symm
    | mul _ _ h1 h2 => exact h1.mul_right h2
  | link e he hq =>
    induction hb with
    | diag G hg => exact link_commute_of_fixed e hq G (hg e
        (fun h => Finset.disjoint_left.mp hd he h))
    | link f _ hp => exact linkOp_commute _ _ _ _
    | mul _ _ h1 h2 => exact h1.mul_right h2
  | mul _ _ h1 h2 => exact h1.mul_left h2

theorem layer_mem (s : Finset (Edge L)) {q : LinkFn} (hq : Central q) : Inside s (layer s hq) := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty]; exact one _
  | @insert e s he ih =>
    rw [layer_insert he]
    exact (link e (Finset.mem_insert_self ..) _).mul (ih.mono (Finset.subset_insert ..))

theorem loop_mem (f : Face L) : Inside (sides f) (loop f).M := by
  apply diag
  intro e he x U
  have h := face_unchanged e x U f he
  unfold faceDefect at h
  exact congrArg Complex.ofReal (sub_right_inj.mp h)

theorem wall_mem {u : Finset (Face L)} (β : ℝ) (h : ∀ f ∈ u, sides f ⊆ s) :
    Inside s (wall u β).M := by
  apply diag
  intro e he x U
  have h0 (f : Face L) (hf : f ∈ u) :=
    face_unchanged e x U f (fun he' => he (h f hf he'))
  simp only [wall, ContinuousMap.coe_mk, Finset.sum_congr rfl h0]

theorem nearby (s : Finset (Edge L)) (β : ℝ) : Inside (shell s) (wall (touched s) β).M :=
  wall_mem β fun f hf _ he => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f, hf, he⟩)

theorem outside (s : Finset (Edge L)) (β : ℝ) : Inside sᶜ (wall (touched s)ᶜ β).M := by
  apply wall_mem
  intro f hf e he
  exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hf
    ((mem_touched _ _).mpr ⟨e, h, he⟩)

end Inside

end

/-!
## Moving local words through one transfer step
-/

section

variable {L : ℕ} [NeZero L]

/-- Conjugation giving the local word seen from the kinetic part of the
transfer. Opposite parameters give inverse maps. -/
def dress (β : ℝ) (X : Op L) : Op L :=
  (wall Finset.univ (-β)).M * X * (wall Finset.univ β).M

theorem dress_add (β γ : ℝ) (X : Op L) : dress β (dress γ X) = dress (β+γ) X := by
  unfold dress
  simp only [← mul_assoc, wall_add]
  have h : (wall (L := L) Finset.univ γ).M * (wall Finset.univ β).M =
      (wall Finset.univ (β+γ)).M := by rw [wall_add, add_comm γ β]
  rw [← neg_add, mul_assoc ((wall (L := L) Finset.univ (-(β+γ))).M * X), h]

private theorem strip {E : Type*} [Monoid E] (a b c d x : E)
    (hc : Commute b x) (he : b*c=1) : a*b*x*(c*d) = a*x*d := by
  rw [mul_assoc a b, hc.eq]
  simp only [mul_assoc]
  rw [← mul_assoc b c, he, one_mul]

/-- Exterior weights cancel exactly. No bound on the norm of the
inverse weight of the entire spatial slice is used. -/
theorem dress_local {s : Finset (Edge L)} {X : Op L} (hx : Inside s X) (β : ℝ) :
    dress β X = (wall (touched s) (-β)).M * X * (wall (touched s) β).M := by
  let t := touched s
  have hc := (hx.commute (Inside.outside s (-β)) disjoint_compl_right).symm
  have ha : (wall Finset.univ (-β)).M = (wall t (-β)).M * (wall tᶜ (-β)).M := by
    rw [← wall_union disjoint_compl_right, Finset.union_compl]
  have hb : (wall Finset.univ β).M = (wall tᶜ β).M * (wall t β).M := by
    rw [← wall_union disjoint_compl_left, Finset.union_comm, Finset.union_compl]
  unfold dress
  rw [ha, hb]
  exact strip (wall t (-β)).M (wall tᶜ (-β)).M (wall tᶜ β).M (wall t β).M X hc
    (by rw [wall_add, neg_add_cancel, wall_zero])

/-- The resulting word is supported on at most one additional layer. -/
theorem inside_dress {s : Finset (Edge L)} {X : Op L} (hx : Inside s X) (β : ℝ) :
    Inside (shell s) (dress β X) := by
  rw [dress_local hx]
  exact ((Inside.nearby _ _).mul (hx.mono Finset.subset_union_left)).mul (Inside.nearby _ _)

def forward (s : Finset (Edge L)) (β : ℝ) {q : LinkFn} (hq : Central q) (X : Op L) : Op L :=
  dress (-β) (layer s (stepK_central β) * X * layer s hq)

def smoothed (s : Finset (Edge L)) (β : ℝ) {q : LinkFn} (hq : Central q) (X : Op L) : Op L :=
  dress β (X * layer s (hq.smooth β))

theorem next_dress (s : Finset (Edge L)) (β : ℝ) {q : LinkFn} (hq : Central q) (X : Op L) :
    dress β (dress (-(2*β)) (layer s (stepK_central β) * X * layer s hq)) =
      forward s β hq X := by
  rw [dress_add, show β + -(2*β) = -β by ring]
  rfl

private theorem slide {E : Type*} [Monoid E] (k c x d : E)
    (hk : Commute k c) (hc : Commute x c) (hd : Commute d (k*c)) :
    k*x*d*(k*c) = (k*c)*(x*(k*d)) := by
  have h : k * x * (k*c) = k*c*x*k := by
    conv_lhs => rw [hk.eq, mul_assoc k x, ← mul_assoc x, hc.eq]
    simp only [mul_assoc]
  rw [mul_assoc, hd.eq, ← mul_assoc, h]
  simp only [mul_assoc]

private theorem factor_slide {E : Type*} [Monoid E] (w i k x y : E)
    (h1 : i*w=1) (h2 : w*i=1) (h : x*k=k*y) :
    w*x*i*(w*k*w) = w*k*w*(i*y*w) := by
  simp only [mul_assoc]
  rw [← mul_assoc i w, h1, one_mul, ← mul_assoc x k, h, mul_assoc k y,
    ← mul_assoc w i, h2, one_mul]

set_option maxHeartbeats 550000 in
/-- A single adjoint transport through the *actual* Wilson transfer.
The support assumption belongs to X, the conjugated insertion. -/
theorem forward_transfer {s : Finset (Edge L)} {X : Op L} (hx : Inside s X)
    {β : ℝ} (hβ : 0 ≤ β) {q : LinkFn} (hq : Central q) :
    forward s β hq X * (transfer 2 (cube L) hβ).op =
      (transfer 2 (cube L) hβ).op * smoothed s β hq X := by
  rw [factor_transfer L hβ]
  simp only [forward, smoothed, dress, neg_neg]
  refine factor_slide (wall (L := L) Finset.univ β).M (wall Finset.univ (-β)).M
    (layer Finset.univ (stepK_central β)) _ _ ?_ ?_ ?_
  · rw [wall_add, neg_add_cancel, wall_zero]
  · rw [wall_add, add_neg_cancel, wall_zero]
  rw [← layer_smooth, layer_split s]
  refine slide _ _ _ _ (layer_commute ..) ?_ ?_
  · exact hx.commute (Inside.layer_mem _ _) disjoint_compl_right
  · rw [← layer_split]
    exact layer_commute ..

end

/-!
## Volume-independent bounds for local words
-/

section

variable {L : ℕ} [NeZero L]

/-- A simultaneous bound for the norm and all one-link commutators.
There is no volume in this bound. -/
structure Tame (A : Op L) (b : ℝ) : Prop where
  base : 1 ≤ b
  norm_le : ‖A‖ ≤ b
  error : ∀ e {q : LinkFn} (hq : Central q),
    ‖linkOp e hq * A - A * linkOp e hq‖ ≤ b * moment q

namespace Tame

variable {A B : Op L} {a b : ℝ}

theorem nonneg (h : Tame A a) : 0 ≤ a := zero_le_one.trans h.base

theorem enlarge (h : Tame A a) (hab : a ≤ b) : Tame A b :=
  ⟨h.base.trans hab, h.norm_le.trans hab, fun e _ hq =>
    (h.error e hq).trans (mul_le_mul_of_nonneg_right hab (moment_nonneg _))⟩

private theorem trivial_error {E : Type*} [NormedRing E] (a : E) : ‖a - a‖ = 0 := by
  rw [sub_self, norm_zero]

theorem one : Tame (1 : Op L) 1 := by
  refine ⟨le_rfl, ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by simp), fun e q _ => ?_⟩
  rw [mul_one, one_mul, one_mul, trivial_error (linkOp e ‹Central q›)]
  exact moment_nonneg q

private theorem product_norm {E : Type*} [NormedRing E] (x y : E) {a b : ℝ}
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) : ‖x*y‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg y) ((norm_nonneg x).trans ha))

theorem commutator_mul {E : Type*} [NormedRing E] (x y z : E) {a b d : ℝ}
    (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) (hu : ‖z*x-x*z‖ ≤ a*d)
    (hv : ‖z*y-y*z‖ ≤ b*d) : ‖z*(x*y)-x*y*z‖ ≤ 2*a*b*d := by
  have he : z * (x*y) - x*y*z = (z*x - x*z) * y + x * (z*y - y*z) := by
    simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (product_norm _ _ hu hb)
    (product_norm _ _ ha hv)).trans_eq (by ring))

theorem mul (ha : Tame A a) (hb : Tame B b) : Tame (A * B) (2 * a * b) := by
  have hab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha.base hb.base
  refine ⟨by linarith, (product_norm A B ha.norm_le hb.norm_le).trans (by linarith),
    fun e q hq => ?_⟩
  exact commutator_mul A B (linkOp e hq) ha.norm_le hb.norm_le (ha.error e hq) (hb.error e hq)

theorem link (e : Edge L) {q : LinkFn} (hq : Central q) :
    Tame (linkOp e hq) (1 + size q) := by
  have hp := size_nonneg q
  refine ⟨by linarith, (linkOp_bound e hq).trans (by linarith), ?_⟩
  intro f d hd
  rw [(linkOp_commute f e hd hq).eq, trivial_error (linkOp e hq * linkOp f hd)]
  exact mul_nonneg (by linarith) (moment_nonneg d)

theorem kinetic (s : Finset (Edge L)) {q : LinkFn} (hq : Central q) :
    Tame (layer s hq) ((2 * (1 + size q))^s.card) := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty, Finset.card_empty, pow_zero]; exact one
  | @insert e s he ih =>
    rw [layer_insert he, Finset.card_insert_of_notMem he, pow_succ']
    exact (link e hq).mul ih

theorem plaquette (f : Face L) : Tame (loop f).M 8 := by
  refine ⟨by norm_num, (loop_bound f).trans (by norm_num),
    fun e _ hq => link_commutator e hq _ (by norm_num) ?_⟩
  intro x U
  have h := face_move e x U f
  rw [faceDefect, faceDefect, sub_sub_sub_cancel_left, abs_sub_comm] at h
  simp only [loop, ContinuousMap.coe_mk, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

end Tame

end

/-!
## Tame spatial factors for both signs of the Wilson action
-/

section

variable {L : ℕ} [NeZero L]

/-- Bounded derivative estimate, used for both signs of the boundary weight. -/
theorem exp_difference {x y c : ℝ} (hx : x ≤ c) (hy : y ≤ c) :
    |Real.exp x - Real.exp y| ≤ Real.exp c * |x-y| := by
  have h (a b : ℝ) (ha : a ≤ c) : Real.exp a - Real.exp b ≤ Real.exp c * |a-b| := by
    have ht : (b-a+1) * Real.exp a ≤ Real.exp b := by
      simpa only [← Real.exp_add, sub_add_cancel] using
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    have hu := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg (a-b))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (Real.exp_pos a).le]
  rw [abs_le]
  constructor
  · have hu := h y x hy
    rw [abs_sub_comm y x] at hu
    linarith
  exact h x y hx

def wallLog (u : Finset (Face L)) (β : ℝ) (U : Slice L) : ℝ :=
  -(β * (∑ f ∈ u, faceDefect U f) / 2)

omit [NeZero L] in
theorem face_bounded (f : Face L) (U : Slice L) : |faceDefect U f| ≤ 2 := by
  let a := plaquetteHolonomy (sliceLift U) f.1
  change |1 - halfTrace a| ≤ _
  have h := chord_sq a 1
  rw [inv_one, mul_one] at h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (chord a 1), chord_le_two a 1, chord_nonneg a 1]

omit [NeZero L] in
theorem log_bound (u : Finset (Face L)) (β : ℝ) (U : Slice L) :
    wallLog u β U ≤ |β| * u.card := by
  have hs : |∑ f ∈ u, faceDefect U f| ≤ u.card * (2:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun f _ => face_bounded f U)).trans (by simp)
  refine (le_abs_self _).trans ?_
  rw [wallLog, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0)]
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg β)]

omit [NeZero L] in
theorem log_move (u : Finset (Face L)) (β : ℝ) (e : Edge L) (x : Spin) (U : Slice L) :
    |wallLog u β (move e x U) - wallLog u β U| ≤
      4 * |β| * u.card * chord x 1 := by
  have hs : |∑ f ∈ u, (faceDefect (move e x U) f - faceDefect U f)| ≤
      (u.card : ℝ) * (8 * chord x 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun f _ => face_move e x U f)).trans (by simp)
  rw [wallLog, wallLog, neg_sub_neg, abs_sub_comm, ← sub_div, ← mul_sub,
    abs_div, abs_mul, abs_of_pos (by norm_num : (2:ℝ) > 0)]
  rw [Finset.sum_sub_distrib] at hs
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg β)]

/-- A common bound for either sign of every weight on at most n faces. -/
def wallBound (b : ℝ) (n : ℕ) : ℝ := 1 + Real.exp (b*n) * (1 + 4 * b * n)

theorem tame_wall {u : Finset (Face L)} {β b : ℝ} {n : ℕ}
    (hb : |β| ≤ b) (hn : u.card ≤ n) :
    Tame (wall u β).M (wallBound b n) := by
  have hb0 := (abs_nonneg _).trans hb
  have ht := mul_le_mul hb (show (u.card : ℝ) ≤ n by exact_mod_cast hn)
    (by positivity) hb0
  have he : Real.exp (b*n) ≤ wallBound b n := by
    unfold wallBound
    nlinarith [mul_nonneg (Real.exp_pos (b*n)).le (show 0 ≤ 4*b*n by positivity)]
  constructor
  · unfold wallBound
    exact le_add_of_nonneg_right (by positivity)
  · apply observable_bound _ ((Real.exp_pos _).le.trans he)
    intro U
    change ‖(↑(Real.exp (wallLog u β U)) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_exp.mpr ((log_bound _ _ _).trans ht)).trans he
  intro e q hq
  apply link_commutator e hq _ ((Real.exp_pos _).le.trans he)
  intro x U
  change ‖(↑(Real.exp (wallLog u β (move e x U))) : ℂ) - ↑(Real.exp (wallLog u β U))‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (exp_difference ((log_bound _ _ _).trans ht) ((log_bound _ _ _).trans ht)).trans ?_
  apply (mul_le_mul_of_nonneg_left (log_move _ _ _ _ _) (Real.exp_pos _).le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (chord_nonneg _ _)
  unfold wallBound
  linarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos (b*n)).le, Real.exp_pos (b*n)]

end

end TruthMines.ThermalPressure
