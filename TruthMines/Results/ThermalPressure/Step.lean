module

public import TruthMines.Results.ThermalPressure.ThermalLink
public import TruthMines.Results.ThermalPressure.Forward
public import TruthMines.Results.ThermalPressure.Entropy
public import TruthMines.Results.ThermalPressure.Transfer

/-!
# Transport across one time step with bounded support

The key result `local_step` controls both the error on thermal columns
and the error for the adjoint. The cost may be large as a function of the
coupling and accuracy, but is uniform in the spatial period.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## Uniform bounds for smoothing a set of links
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {δ β b : ℝ} {n p : ℕ} {q : LinkFn}

theorem layer_star (s : Finset (Edge L)) (hq : Central q) :
    star (layer s hq) = layer s hq.flip := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty, layer_empty]; exact star_one (Op L)
  | @insert e s he ih =>
    rw [layer_insert he, star_mul (linkOp e hq) (layer s hq), ih, linkOp_star, layer_insert he]
    exact (commute_layer s _ _ (fun _ _ => linkOp_commute ..)).symm.eq

theorem layer_tame {s : Finset (Edge L)} (hs : s.card ≤ n) (hq : Central q)
    (ha : Near δ q) : Tame (layer s hq) (6^n) := by
  apply (Tame.kinetic s hq).enlarge
  have h1 := size_nonneg q
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(1+size q))
    (by linarith [ha.bound] : 2*(1+size q) ≤ 6) s.card).trans
    (pow_le_pow_right₀ (by norm_num) hs)

private theorem self_sub_norm {E : Type*} [NormedRing E] (x : E) : ‖x-x‖ = 0 := by
  rw [sub_self, norm_zero]

theorem layer_error {s : Finset (Edge L)} (hs : s.card ≤ n) (hq : Central q) (ha : Near δ q)
    {X : Op L} (hx : Tame X b) :
    ‖X * layer s hq - layer s hq * X‖ ≤ 6^n * (b*δ) := by
  have hd := (moment_nonneg _).trans ha.localize
  have hb := hx.nonneg
  have hm : ‖X * layer s hq - layer s hq * X‖ ≤ 6^s.card * (b*δ) := by
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      rw [layer_empty, mul_one, one_mul]
      rw [self_sub_norm X]
      positivity
    | @insert e s he ih =>
      have hx' : ‖X * linkOp e hq - linkOp e hq * X‖ ≤ 3 * (b*δ) := by
        rw [norm_sub_rev (X * linkOp e hq) (linkOp e hq * X)]
        exact (hx.error e hq).trans ((mul_le_mul_of_nonneg_left ha.localize hb).trans
          (by linarith [mul_nonneg hb hd]))
      have hq' := (linkOp_bound e hq).trans (ha.bound.trans (by norm_num : (2:ℝ) ≤ 3))
      rw [layer_insert he, Finset.card_insert_of_notMem he, pow_succ']
      exact (Tame.commutator_mul (linkOp e hq) (layer s hq) X hq'
        (layer_tame le_rfl hq ha).norm_le hx' ih).trans_eq (by ring)
  exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
    (mul_nonneg hb hd))

private theorem product_sub_one {E : Type*} [Ring E] (a b : E) :
    a*b-1 = a*(b-1) + (a-1) := by rw [mul_sub, mul_one, sub_add_sub_cancel]

theorem thermal_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ThermalTransfer H) (hp : 0 < p) : thermalSq T p 0 = 0 := by
  exact le_antisymm ((thermalSq_le T hp 0).trans (by simp)) (thermalSq_nonneg T hp 0)

/-- The error stays small on a whole bounded neighborhood, including
the time-reversed insertion. -/
theorem thermal_layer (hβ : 0 ≤ β) (hp : 3 ≤ p) {s : Finset (Edge L)} (hs : s.card ≤ n)
    (hq : Central q) (ha : Near δ q) :
    thermalSq (transfer 2 (cube L) hβ) p (layer s hq - 1) ≤
      10^n * ((1+modulus β)*δ)^2 := by
  let T := transfer 2 (cube L) hβ
  have hp' : 0 < p := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hs) (sq_nonneg _))
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    rw [layer_empty, sub_self (1 : Op L), thermal_zero _ hp']
    positivity
  | @insert e s he ih =>
    have h1 : layer (insert e s) hq - 1 =
        linkOp e hq * (layer s hq - 1) + (linkOp e hq - 1) := by
      rw [layer_insert he]
      exact product_sub_one (linkOp e hq) (layer s hq)
    rw [h1, Finset.card_insert_of_notMem he, pow_succ']
    apply (thermalSq_double T hp' _ _).trans
    have h2 := (thermalSq_product T hp' (linkOp e hq) (layer s hq - 1)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((linkOp_bound e hq).trans ha.bound) 2)
        ih (thermalSq_nonneg T hp' _) (by norm_num))
    have h3 := thermal_link hβ hp e hq ha
    have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := s.card)
      (by norm_num : (1:ℝ) ≤ 10)) (sq_nonneg ((1+modulus β)*δ))
    linarith

end

/-!
## Bounded local transport in both thermal norms
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {n p : ℕ} {β b δ : ℝ}

def linkCost (s : ℕ) (q : LinkFn) : ℝ := (2 * (1 + size q))^s

def halfCost (n : ℕ) (β : ℝ) : ℝ := wallBound |β| (n*80)

def dressedCost (n : ℕ) (β b : ℝ) : ℝ := 2 * (2 * halfCost n β * b) * halfCost n β

theorem tame_layer {s : Finset (Edge L)} (hs : s.card ≤ n) {q : LinkFn} (hq : Central q) :
    Tame (layer s hq) (linkCost n q) := by
  apply (Tame.kinetic s hq).enlarge
  exact pow_le_pow_right₀ (by linarith [size_nonneg q]) hs

theorem tame_right {s : Finset (Edge L)} (hs : s.card ≤ n) (β : ℝ) :
    Tame (wall (touched s) β).M (halfCost n β) :=
  tame_wall le_rfl ((touched_card s).trans (Nat.mul_le_mul_right _ hs))

theorem tame_left {s : Finset (Edge L)} (hs : s.card ≤ n) (β : ℝ) :
    Tame (wall (touched s) (-β)).M (halfCost n β) :=
  tame_wall (abs_neg β).le ((touched_card s).trans (Nat.mul_le_mul_right _ hs))

theorem tame_dress {s : Finset (Edge L)} (hs : s.card ≤ n) {X : Op L} (hx : Inside s X)
    (ht : Tame X b) (β : ℝ) : Tame (dress β X) (dressedCost n β b) := by
  rw [dress_local hx]
  exact ((tame_left hs β).mul ht).mul (tame_right hs β)

/-- Common bound for the two local factors multiplying the error. -/
def sidesCost (n : ℕ) (β b : ℝ) := max (2 * halfCost n β * b) (halfCost n β)

def approxCost (n : ℕ) (β b δ : ℝ) : ℝ :=
  let m := sidesCost n β b
  residual m (6^n * (m*δ)) (10^n * ((1+modulus β)*δ)^2)

private theorem regroup {E : Type*} [Ring E] (U X C V : E) :
    U*(X*C)*V - U*X*V = U*X*(C-1)*V := by
  rw [mul_sub, mul_one, sub_mul, mul_assoc U X C]

theorem approx_difference {s : Finset (Edge L)} {X : Op L} (hx : Inside s X)
    (β : ℝ) {q : LinkFn} (hq : Central q) :
    smoothed s β hq X - dress β X = (wall (touched s) (-β)).M * X *
      (layer s (hq.smooth β) - 1) * (wall (touched s) β).M := by
  rw [smoothed, dress_local (hx.mul (Inside.layer_mem _ _)), dress_local hx]
  exact regroup (wall (touched s) (-β)).M X (layer s (hq.smooth β)) (wall (touched s) β).M

/-- The accuracy of a single forward step in both required thermal norms.
The large norm of the inverse filter does not enter either error. -/
theorem approx_bound (hβ : 0 ≤ β) (hp : 3 ≤ p)
    {s : Finset (Edge L)} (hs : s.card ≤ n) {X : Op L} (hx : Inside s X) (ht : Tame X b)
    {q : LinkFn} (hq : Central q) (ha : Near δ (smooth β q)) :
    let T := transfer 2 (cube L) hβ
    let E := smoothed s β hq X - dress β X
    thermalSq T p E ≤ approxCost n β b δ ∧ thermalSq T p (star E) ≤ approxCost n β b δ := by
  let T := transfer 2 (cube L) hβ
  let U := (wall (touched s) (-β)).M * X
  let V := (wall (touched s) β).M
  have hu : Tame U (sidesCost n β b) :=
    ((tame_left hs β).mul ht).enlarge (le_max_left ..)
  have hv : Tame V (sidesCost n β b) := (tame_right hs β).enlarge (le_max_right ..)
  have hp' : 0 < p := by omega
  dsimp only
  rw [approx_difference hx]
  constructor
  · exact sandwich_thermal T hp' hu.norm_le hv.norm_le (layer_error hs (hq.smooth β) ha hv)
      (thermal_layer hβ hp hs _ ha)
  refine sandwich_star T hp' hu.norm_le hv.norm_le (layer_error hs (hq.smooth β) ha hu) ?_
  rw [layer_star]
  exact thermal_layer hβ hp hs _ ha.flip

end

/-!
## One-step transport with uniform accuracy
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem choose_small {f : ℝ → ℝ} (hf : ContinuousAt f 0) {b : ℝ} (h : f 0 < b) :
    ∃ u : ℝ, 0 < u ∧ f u < b := by
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hf (b - f 0) (sub_pos.mpr h)
  obtain ⟨u,hu,hu'⟩ := exists_between hδ
  have hm := he (x := u) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hu])
  rw [Real.dist_eq] at hm
  exact ⟨u, hu, by linarith [(abs_lt.mp hm).2]⟩

/-- Shift across one time step, increasing a local word's support by
one shell. First choose the desired precision. Then the new norm bound
is independent of the period, the spatial volume and the particular word. -/
theorem local_step {β ε : ℝ} (hβ : 0 < β) (n : ℕ) (b : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (s : Finset (Edge L)) (X : Op L),
      s.card ≤ n → Inside s X → Tame X b →
      ∃ Y Z : Op L, Inside (shell s) Y ∧ Tame Y M ∧ ‖dress β Y‖ ≤ M ∧ ‖Z‖ ≤ M ∧
        dress β Y * (transfer 2 (cube L) hβ.le).op = (transfer 2 (cube L) hβ.le).op * Z ∧
        ∀ p : ℕ, 3 ≤ p →
          thermalSq (transfer 2 (cube L) hβ.le) p (Z - dress β X) ≤ ε ∧
          thermalSq (transfer 2 (cube L) hβ.le) p (star (Z - dress β X)) ≤ ε := by
  obtain ⟨δ,hd,ha⟩ := choose_small (f := approxCost n β b)
    (by unfold approxCost residual; fun_prop) (b := ε) (by simpa [approxCost,residual] using he)
  obtain ⟨q,hq,hnear⟩ := approx_step hβ hd
  let u := 2 * (2 * linkCost n (stepK β) * b) * linkCost n q
  let v := 2 * b * 6^n
  let m := dressedCost n (-(2*β)) u
  let d := dressedCost n (-β) u
  let z := dressedCost n β v
  let M := max (max 1 m) (max d z)
  refine ⟨M, (le_max_left ..).trans (le_max_left ..), ?_⟩
  intro L inst s X hs hx ht
  let F := layer s (stepK_central β) * X * layer s hq
  have hF : Inside s F := ((Inside.layer_mem _ _).mul hx).mul (Inside.layer_mem _ _)
  have hFt : Tame F u :=
    ((tame_layer hs (stepK_central β)).mul ht).mul (tame_layer hs hq)
  let Y := dress (-(2*β)) F
  let Z := smoothed s β hq X
  have hY : Tame Y m := tame_dress hs hF hFt _
  have hD : Tame (forward s β hq X) d := tame_dress hs hF hFt _
  have hZ : Tame Z z := tame_dress hs (hx.mul (Inside.layer_mem _ _))
    (ht.mul (layer_tame hs (hq.smooth β) hnear)) _
  have hy : dress β Y = forward s β hq X := next_dress s β hq X
  refine ⟨Y,Z,inside_dress hF _,hY.enlarge ((le_max_right ..).trans (le_max_left ..)), ?_,
    hZ.norm_le.trans ((le_max_right ..).trans (le_max_right ..)), ?_, ?_⟩
  · rw [hy]
    exact hD.norm_le.trans ((le_max_left ..).trans (le_max_right ..))
  · rw [hy]
    exact forward_transfer hx hβ.le hq
  intro p hp
  have hb := approx_bound hβ.le hp hs hx ht hq hnear
  exact ⟨hb.1.trans ha.le, hb.2.trans ha.le⟩

end

/-!
## Balancing the two errors of a transfer step
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter Topology

theorem suppress_tail {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) (M : ℝ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → (1+u)⁻¹^(p-2) * M^2 ≤ ε := by
  have h1 : (1+u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).mul_const (M^2)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  exact ⟨n+2, fun p hp => (hn (p-2) (by omega)).le⟩

private theorem budget {u ε : ℝ} (hu : 0 < u) (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ (1+u⁻¹)*e ≤ ε ∧ (1+u)^2*(1+u⁻¹)*e + e ≤ ε := by
  let a := 1+u⁻¹
  let b := (1+u)^2*a
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let e := ε / (1+a+b)
  have he' : 0 < e := by unfold e; positivity
  have h : (1+a+b)*e = ε := by unfold e; field_simp
  refine ⟨e, he', ?_, ?_⟩
  · change a*e ≤ ε
    linarith [mul_nonneg hb.le he'.le]
  change b*e + e ≤ ε
  linarith [mul_nonneg ha.le he'.le]

/-- One step contracts the spectral band up to an arbitrarily small cost.
The small slack u in the growth of the full mass is chosen independently. -/
theorem step_estimates {β ε u : ℝ} (hβ : 0 < β) (hu : 0 < u) (he : 0 < ε)
    (n : ℕ) (b : ℝ) :
    ∃ M : ℝ, ∃ p₀ : ℕ, ∀ (L : ℕ) [NeZero L] (s : Finset (Edge L)) (X : Op L),
      s.card ≤ n → Inside s X → Tame X b →
      ∃ Y : Op L, Inside (shell s) Y ∧ Tame Y M ∧
        ∀ p : ℕ, p₀ ≤ p → ∀ r q : ℝ,
          let T := transfer 2 (cube L) hβ.le
          intervalMass T p r q (star (dress β X)) ≤
            (1+u)*q^2 * intervalMass T p r q (star (dress β Y)) + ε ∧
          thermalSq T p (dress β Y) ≤ (1+u)^3 * thermalSq T p (dress β X) + ε := by
  obtain ⟨e, he', he1, he2⟩ := budget hu he
  obtain ⟨M, _, hm⟩ := local_step hβ n b he'
  obtain ⟨p₀,ht⟩ := suppress_tail hu he' M
  refine ⟨M,max 3 p₀,?_⟩
  intro L inst s X hs hx hX
  obtain ⟨Y,Z,hy,hY,_,hZ,h,ha⟩ := hm L s X hs hx hX
  refine ⟨Y,hy,hY,?_⟩
  intro p hp r q
  let T := transfer 2 (cube L) hβ.le
  have hs' := ha p (by omega)
  constructor
  · have h0 := step_band T (by omega : 0 < p) h hs'.2
      (fun z => r*T.value z.1 ≤ T.value z.2 ∧ T.value z.2 ≤ q*T.value z.1)
      (q := q) (fun _ hz => hz.2) hu
    exact h0.trans (add_le_add_right he1 _)
  have h0 := step_total T (by omega : 2 ≤ p) h hs'.1 hZ hu
  exact h0.trans (add_le_add_right ((add_le_add_right (ht p (by omega)) _).trans he2) _)

end

end TruthMines.ThermalPressure
