module

public import TruthMines.Results.IsingGap.DegreeTwoCycle
public import TruthMines.Results.IsingGap.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional single-bond gap monotonicity for max-degree-2 backgrounds

For every finite ferromagnetic zero-field Ising background `J` of maximum
degree at most `2` (`MaxDegTwo J`), every pair `i ≠ j`, and every `0 ≤ s ≤ t`,
strengthening the coupling on `(i, j)` from `s` to `t` weakly decreases the
spectral gap of rate-1-per-site heat-bath Glauber dynamics:

    `gap (strengthen J i j t) ≤ gap (strengthen J i j s)`.

There is no weak-coupling, size, or degree-preservation restriction. In
particular, adding or strengthening an arbitrary chord on a cycle (forming
a Theta graph with degree-3 vertices and overlapping cycles; note that this
covers the chord whose deletion leaves a max-degree-2 cycle, not edges whose
deletion leaves degree-3 vertices) or on a path (forming a cycle with two
tails) is monotone at every coupling strength. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.IsingGap

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

section Relabel

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- Pullback of a bond matrix along an equivalence `e : W ≃ V`. -/
def relabelBonds (J : Bonds V) (e : W ≃ V) : Bonds W :=
  fun a b => J (e a) (e b)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- Pullback of a state along `e : W ≃ V`. -/
def relabelState (e : W ≃ V) (x : State V) : State W :=
  fun a => x (e a)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- Pullback of an observable along `e : W ≃ V`. -/
def relabelObs (e : W ≃ V) (f : Obs V) : Obs W :=
  fun y => f (relabelState e.symm y)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem relabelBonds_ferro {J : Bonds V} (hJ : Ferromagnetic J) (e : W ≃ V) :
    Ferromagnetic (relabelBonds J e) where
  diag a := hJ.diag (e a)
  symm a b := hJ.symm (e a) (e b)
  nonneg a b := hJ.nonneg (e a) (e b)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
def relabelStateEquiv (e : W ≃ V) : State W ≃ State V where
  toFun y := relabelState e.symm y
  invFun x := relabelState e x
  left_inv y := by ext a; simp [relabelState]
  right_inv x := by ext b; simp [relabelState]

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_fieldAt (J : Bonds V) (e : W ≃ V) (a : W) (y : State W) :
    fieldAt (relabelBonds J e) a y = fieldAt J (e a) (relabelState e.symm y) := by
  unfold fieldAt relabelBonds
  refine Fintype.sum_equiv e _ _ ?_
  intro b
  simp [relabelState, spin]

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_bias (J : Bonds V) (e : W ≃ V) (a : W) :
    bias (relabelBonds J e) a = relabelObs e (bias J (e a)) := by
  ext y; simp [bias, relabelObs, relabel_fieldAt]

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_variance (J : Bonds V) (e : W ≃ V) (a : W) :
    variance (relabelBonds J e) a = relabelObs e (variance J (e a)) := by
  ext y; simp [variance, relabel_bias, relabelObs]

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_logWeight (J : Bonds V) (e : W ≃ V) (y : State W) :
    logWeight (relabelBonds J e) y = logWeight J (relabelState e.symm y) := by
  unfold logWeight
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  rw [relabel_fieldAt]
  simp [relabelState, spin]

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_gibbs (J : Bonds V) (e : W ≃ V) (y : State W) :
    gibbs (relabelBonds J e) y = gibbs J (relabelState e.symm y) := by
  simp [gibbs, relabel_logWeight]

theorem relabel_pairing (J : Bonds V) (e : W ≃ V) (f g : Obs V) :
    pairing (relabelBonds J e) (relabelObs e f) (relabelObs e g) = pairing J f g := by
  unfold pairing
  refine Fintype.sum_equiv (relabelStateEquiv e) _ _ ?_
  intro y
  simp [relabelStateEquiv, relabel_gibbs, relabelObs]

omit [Fintype V] [Fintype W] in
theorem relabel_flipAt (e : W ≃ V) (a : W) (y : State W) :
    relabelState e.symm (flipAt a y) = flipAt (e a) (relabelState e.symm y) := by
  ext b
  simp only [relabelState, flipAt]
  by_cases h : e a = b
  · subst h; simp
  · have h' : a ≠ e.symm b := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
    simp [h, h']

omit [Fintype V] [Fintype W] in
theorem relabel_diff (e : W ≃ V) (a : W) (f : Obs V) :
    diff a (relabelObs e f) = relabelObs e (diff (e a) f) := by
  ext y
  simp only [diff_apply, relabelObs, relabel_flipAt]
  have hsp : spin a y = spin (e a) (relabelState e.symm y) := by simp [relabelState, spin]
  rw [hsp]

theorem relabel_residual (J : Bonds V) (e : W ≃ V) (a : W) (f : Obs V) :
    residual (relabelBonds J e) a (relabelObs e f) = relabelObs e (residual J (e a) f) := by
  ext y
  simp only [residual_apply, relabel_diff, relabel_bias, relabelObs]
  have hsp : spin a y = spin (e a) (relabelState e.symm y) := by simp [relabelState, spin]
  rw [hsp]

theorem relabel_generator (J : Bonds V) (e : W ≃ V) (f : Obs V) :
    generator (relabelBonds J e) (relabelObs e f) = relabelObs e (generator J f) := by
  ext y
  simp only [generator, Finset.sum_apply, relabelObs]
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  have := congrFun (relabel_residual J e a f) y
  simpa [relabelObs] using this

private theorem relabel_gap_le [Nonempty V] [Nonempty W] (J : Bonds V) (e : W ≃ V) :
    gap (relabelBonds J e) ≤ gap J := by
  obtain ⟨f, hfc, hfne, hfeq⟩ := (poincare J).1
  have h1 : relabelObs e (1 : Obs V) = 1 := by ext y; rfl
  have hfc' : Centered (relabelBonds J e) (relabelObs e f) := by
    unfold Centered at hfc ⊢
    rw [← h1, relabel_pairing]; exact hfc
  have hpoinc := (poincare (relabelBonds J e)).2 (relabelObs e f) hfc'
  rw [relabel_generator, relabel_pairing, relabel_pairing, hfeq] at hpoinc
  have hpos : 0 < pairing J f f := pairing_pos J hfne
  exact le_of_mul_le_mul_right hpoinc hpos

theorem relabel_gap [Nonempty V] [Nonempty W] (J : Bonds V) (e : W ≃ V) :
    gap (relabelBonds J e) = gap J := by
  refine le_antisymm (relabel_gap_le J e) ?_
  have hback : relabelBonds (relabelBonds J e) e.symm = J := by
    ext a b; simp [relabelBonds]
  have h2 := relabel_gap_le (relabelBonds J e) e.symm
  rwa [hback] at h2

theorem relabel_response (J : Bonds V) (e : W ≃ V) (f : Obs V) (a b : W) :
    response (relabelBonds J e) (relabelObs e f) a b = response J f (e a) (e b) := by
  unfold response
  have hmul : spin b * (variance (relabelBonds J e) a * diff a (relabelObs e f)) =
      relabelObs e (spin (e b) * (variance J (e a) * diff (e a) f)) := by
    ext y
    simp only [Pi.mul_apply, relabel_variance, relabel_diff, relabelObs]
    have hsp : spin b y = spin (e b) (relabelState e.symm y) := by simp [relabelState, spin]
    rw [hsp]
  rw [hmul, relabel_pairing]

theorem relabel_slow [Nonempty V] [Nonempty W] {J : Bonds V} {f : Obs V}
    (hf : Slow J f) (e : W ≃ V) :
    Slow (relabelBonds J e) (relabelObs e f) where
  nonzero := by
    intro h
    apply hf.nonzero
    ext x
    have := congrFun h (relabelState e x)
    simp only [relabelObs, Pi.zero_apply] at this
    have hx : relabelState e.symm (relabelState e x) = x := by ext b; simp [relabelState]
    rwa [hx] at this
  odd := by
    intro y
    have hneg : relabelState e.symm (rev y) = rev (relabelState e.symm y) := by
      ext b; simp [relabelState, rev]
    simpa [relabelObs, hneg] using hf.odd (relabelState e.symm y)
  increasing := by
    intro a y
    have := hf.increasing (e a) (relabelState e.symm y)
    rwa [relabel_diff]
  eigen := by
    rw [relabel_generator, hf.eigen, relabel_gap]
    ext y; simp [relabelObs]

end Relabel

section Component

omit [Fintype V] [DecidableEq V] in
/-- A vertex subset `C` is closed under the bond matrix `J` if no nonzero bond
crosses between `C` and `Cᶜ`. -/
def ClosedComp (J : Bonds V) (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∉ C, J a b = 0

omit [Fintype V] [DecidableEq V] in
/-- Restriction of `J` to a subset `C : Finset V`. -/
def restrictBonds (J : Bonds V) (C : Finset V) : Bonds {x // x ∈ C} :=
  fun a b => J a.1 b.1

omit [Fintype V] [DecidableEq V] in
theorem restrictBonds_ferro {J : Bonds V} (hJ : Ferromagnetic J) (C : Finset V) :
    Ferromagnetic (restrictBonds J C) where
  diag a := hJ.diag a.1
  symm a b := hJ.symm a.1 b.1
  nonneg a b := hJ.nonneg a.1 b.1

/-- Splitting `State V` into states on `C` and states on `Cᶜ`. -/
def splitState (C : Finset V) : State V ≃ State {x // x ∈ C} × State {x // x ∈ Cᶜ} where
  toFun x := (fun a => x a.1, fun b => x b.1)
  invFun p := fun v => if h : v ∈ C then p.1 ⟨v, h⟩ else p.2 ⟨v, mem_compl.mpr h⟩
  left_inv x := by ext v; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨x₁, x₂⟩
    ext a
    · simp [a.2]
    · have ha : a.1 ∉ C := mem_compl.mp a.2
      simp [ha]

/-- Lift an observable on `C` to `V`. -/
def liftC (C : Finset V) (g : Obs {x // x ∈ C}) : Obs V :=
  fun x => g (fun a => x a.1)

/-- Lift an observable on `Cᶜ` to `V`. -/
def liftOut (C : Finset V) (g : Obs {x // x ∈ Cᶜ}) : Obs V :=
  fun x => g (fun b => x b.1)

theorem ClosedComp.symm {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) : ClosedComp J Cᶜ := by
  intro b hb a ha
  rw [hJ.symm]
  exact hC a (by simpa using ha) b (mem_compl.mp hb)

theorem fieldAt_restrict {J : Bonds V} {C : Finset V} (hC : ClosedComp J C)
    (a : {x // x ∈ C}) (x : State V) :
    fieldAt J a.1 x = fieldAt (restrictBonds J C) a (fun k => x k.1) := by
  unfold fieldAt restrictBonds
  rw [← sum_filter_add_sum_filter_not univ (fun b : V => b ∈ C)]
  have hzero : ∑ b ∈ univ.filter (fun b : V => b ∉ C), J a.1 b * spin b x = 0 := by
    apply sum_eq_zero; intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    simp [hC a.1 a.2 b hb]
  rw [hzero, add_zero]
  have hfilt : univ.filter (fun b : V => b ∈ C) = C := by ext b; simp
  rw [hfilt, ← sum_coe_sort C]
  rfl

theorem bias_restrict {J : Bonds V} {C : Finset V} (hC : ClosedComp J C)
    (a : {x // x ∈ C}) :
    bias J a.1 = liftC C (bias (restrictBonds J C) a) := by
  ext x; simp [bias, liftC, fieldAt_restrict hC]

theorem variance_restrict {J : Bonds V} {C : Finset V} (hC : ClosedComp J C)
    (a : {x // x ∈ C}) :
    variance J a.1 = liftC C (variance (restrictBonds J C) a) := by
  ext x; simp [variance, bias_restrict hC, liftC]

theorem logWeight_split {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) (x : State V) :
    logWeight J x =
      logWeight (restrictBonds J C) (fun a => x a.1) +
      logWeight (restrictBonds J Cᶜ) (fun b => x b.1) := by
  unfold logWeight
  rw [← add_div]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (fun k : V => k ∈ C)]
  have h1 : univ.filter (fun k : V => k ∈ C) = C := by ext k; simp
  have h2 : univ.filter (fun k : V => k ∉ C) = Cᶜ := by ext k; simp
  rw [h1, h2]
  congr 1
  · rw [← sum_coe_sort C]
    apply sum_congr rfl; intro a _
    rw [fieldAt_restrict hC a x]; rfl
  · rw [← sum_coe_sort Cᶜ]
    apply sum_congr rfl; intro b _
    rw [fieldAt_restrict (hC.symm hJ) b x]; rfl

theorem gibbs_split {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) (x : State V) :
    gibbs J x =
      gibbs (restrictBonds J C) (fun a => x a.1) *
      gibbs (restrictBonds J Cᶜ) (fun b => x b.1) := by
  simp only [gibbs, logWeight_split hJ hC x, Real.exp_add]

theorem pairing_split {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) (g₁ : Obs {x // x ∈ C}) (g₂ : Obs {x // x ∈ Cᶜ}) :
    pairing J (liftC C g₁) (liftOut C g₂) =
      pairing (restrictBonds J C) g₁ 1 * pairing (restrictBonds J Cᶜ) g₂ 1 := by
  unfold pairing
  have heq :
      (∑ x : State V, gibbs J x * liftC C g₁ x * liftOut C g₂ x) =
      ∑ p : State {x // x ∈ C} × State {x // x ∈ Cᶜ},
        (gibbs (restrictBonds J C) p.1 * g₁ p.1 * 1) *
        (gibbs (restrictBonds J Cᶜ) p.2 * g₂ p.2 * 1) := by
    refine Fintype.sum_equiv (splitState C) _ _ ?_
    intro x
    simp only [splitState, Equiv.coe_fn_mk, gibbs_split hJ hC x, liftC, liftOut, mul_one]
    ring
  rw [heq, Fintype.sum_prod_type]
  simp only [Pi.one_apply, mul_one]
  rw [sum_mul]
  apply sum_congr rfl; intro x₁ _
  rw [mul_sum]

theorem pairing_spin_one_zero (J : Bonds V) (i : V) :
    pairing J (spin i) 1 = 0 := by
  have hodd : Antisymmetric (spin i) := fun x => spin_rev i x
  exact hodd.centered J

/-- If `u ∈ C` and `v ∉ C` for a closed component `C`, then `response J f u v ≥ 0`
for any nonnegative linear observable `f = ∑ k, c k • spin k`. -/
theorem response_diff_comp_nonneg {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) {u v : V} (hu : u ∈ C) (hv : v ∉ C)
    {c : V → ℝ} (hc : ∀ k, 0 ≤ c k) :
    0 ≤ response J (∑ k, c k • spin k) u v := by
  let f : Obs V := ∑ k, c k • spin k
  have hru : response J f u v =
      c u * ∑ k : V, c k * pairing J (spin k) (spin v * variance J u) := by
    unfold response
    rw [show diff u f = fun _ => c u from diff_linear u c]
    have h1 : pairing J f (spin v * (variance J u * fun _ => c u)) =
        c u * pairing J f (spin v * variance J u) := by
      simp only [pairing, Pi.mul_apply, mul_sum]; apply sum_congr rfl; intro x _; ring
    rw [h1]; congr 1
    unfold f; rw [pairing_comm, pair_sum]
    apply sum_congr rfl; intro k _; rw [pair_scale, pairing_comm]
  rw [hru]
  apply mul_nonneg (hc u)
  apply sum_nonneg; intro k _
  apply mul_nonneg (hc k)
  have hvar_nn : 0 ≤ pairing (restrictBonds J C) (variance (restrictBonds J C) ⟨u, hu⟩) 1 := by
    unfold pairing
    apply sum_nonneg; intro x _
    simp only [Pi.one_apply, mul_one, variance, Pi.sub_apply, Pi.mul_apply]
    have hba := abs_lt.mp (bias_abs (restrictBonds J C) ⟨u, hu⟩ x)
    have hsq : bias (restrictBonds J C) ⟨u, hu⟩ x * bias (restrictBonds J C) ⟨u, hu⟩ x ≤ 1 := by
      nlinarith [hba.1, hba.2]
    exact mul_nonneg (gibbs_pos _ x).le (by linarith)
  by_cases hk : k ∈ C
  · -- `k ∈ C`, `v ∉ C`: spin `k` and `variance u` are on `C`, `spin v` is on `Cᶜ`, so pairing = 0
    have hrew : pairing J (spin k) (spin v * variance J u) =
        pairing J (liftC C (spin ⟨k, hk⟩ * variance (restrictBonds J C) ⟨u, hu⟩))
          (liftOut C (spin ⟨v, mem_compl.mpr hv⟩)) := by
      simp only [pairing, Pi.mul_apply, liftC, liftOut, variance_restrict hC ⟨u, hu⟩]
      apply sum_congr rfl; intro x _
      have hsk : spin k x = spin (⟨k, hk⟩ : {x // x ∈ C}) (fun a => x a.1) := rfl
      have hsv : spin v x = spin (⟨v, mem_compl.mpr hv⟩ : {x // x ∈ Cᶜ}) (fun b => x b.1) := rfl
      rw [hsk, hsv]; ring
    rw [hrew, pairing_split hJ hC, pairing_spin_one_zero, mul_zero]
  · -- `k ∉ C`, `v ∉ C`: `variance u` is on `C`, `spin k * spin v` is on `Cᶜ`, both ≥ 0
    have hrew : pairing J (spin k) (spin v * variance J u) =
        pairing J (liftC C (variance (restrictBonds J C) ⟨u, hu⟩))
          (liftOut C (spin ⟨k, mem_compl.mpr hk⟩ * spin ⟨v, mem_compl.mpr hv⟩)) := by
      simp only [pairing, Pi.mul_apply, liftC, liftOut, variance_restrict hC ⟨u, hu⟩]
      apply sum_congr rfl; intro x _
      have hsk : spin k x = spin (⟨k, mem_compl.mpr hk⟩ : {x // x ∈ Cᶜ}) (fun b => x b.1) := rfl
      have hsv : spin v x = spin (⟨v, mem_compl.mpr hv⟩ : {x // x ∈ Cᶜ}) (fun b => x b.1) := rfl
      rw [hsk, hsv]; ring
    rw [hrew, pairing_split hJ hC]
    have hpair_out : 0 ≤ pairing (restrictBonds J Cᶜ)
        (spin ⟨k, mem_compl.mpr hk⟩ * spin ⟨v, mem_compl.mpr hv⟩) 1 := by
      have h := spin_pair_nonneg (restrictBonds_ferro hJ Cᶜ)
        ⟨k, mem_compl.mpr hk⟩ ⟨v, mem_compl.mpr hv⟩
      simpa [pairing, mul_assoc] using h
    exact mul_nonneg hvar_nn hpair_out

/-- If `u, v ∈ C` for a closed component `C`, `response J f u v` factors as
`Z_{Cᶜ} * response J_C f_C u v`. -/
theorem response_same_comp_eq {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (c : V → ℝ) :
    response J (∑ k, c k • spin k) u v =
      pairing (restrictBonds J Cᶜ) 1 1 *
        response (restrictBonds J C) (∑ a : {x // x ∈ C}, c a.1 • spin a) ⟨u, hu⟩ ⟨v, hv⟩ := by
  let f : Obs V := ∑ k, c k • spin k
  let fC : Obs {x // x ∈ C} := ∑ a : {x // x ∈ C}, c a.1 • spin a
  have hru : response J f u v =
      c u * ∑ k : V, c k * pairing J (spin k) (spin v * variance J u) := by
    unfold response
    rw [show diff u f = fun _ => c u from diff_linear u c]
    have h1 : pairing J f (spin v * (variance J u * fun _ => c u)) =
        c u * pairing J f (spin v * variance J u) := by
      simp only [pairing, Pi.mul_apply, mul_sum]; apply sum_congr rfl; intro x _; ring
    rw [h1]; congr 1
    unfold f; rw [pairing_comm, pair_sum]
    apply sum_congr rfl; intro k _; rw [pair_scale, pairing_comm]
  have hruC : response (restrictBonds J C) fC ⟨u, hu⟩ ⟨v, hv⟩ =
      c u * ∑ a : {x // x ∈ C},
        c a.1 * pairing (restrictBonds J C) (spin a) (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩) := by
    unfold response
    rw [show diff (⟨u, hu⟩ : {x // x ∈ C}) fC = fun _ => c u from
      diff_linear (⟨u, hu⟩ : {x // x ∈ C}) (fun a : {x // x ∈ C} => c a.1)]
    have h1 : pairing (restrictBonds J C) fC
        (spin ⟨v, hv⟩ * (variance (restrictBonds J C) ⟨u, hu⟩ * fun _ => c u)) =
        c u * pairing (restrictBonds J C) fC (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩) := by
      simp only [pairing, Pi.mul_apply, mul_sum]; apply sum_congr rfl; intro x _; ring
    rw [h1]; congr 1
    unfold fC; rw [pairing_comm, pair_sum]
    apply sum_congr rfl; intro a _; rw [pair_scale, pairing_comm]
  rw [hru, hruC]
  rw [← sum_filter_add_sum_filter_not univ (fun k : V => k ∈ C)]
  have hout_zero : ∑ k ∈ univ.filter (fun k : V => k ∉ C),
      c k * pairing J (spin k) (spin v * variance J u) = 0 := by
    apply sum_eq_zero; intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    have hrew : pairing J (spin k) (spin v * variance J u) =
        pairing J (liftC C (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩))
          (liftOut C (spin ⟨k, mem_compl.mpr hk⟩)) := by
      simp only [pairing, Pi.mul_apply, liftC, liftOut, variance_restrict hC ⟨u, hu⟩]
      apply sum_congr rfl; intro x _
      have hsk : spin k x = spin (⟨k, mem_compl.mpr hk⟩ : {x // x ∈ Cᶜ}) (fun b => x b.1) := rfl
      have hsv : spin v x = spin (⟨v, hv⟩ : {x // x ∈ C}) (fun a => x a.1) := rfl
      rw [hsk, hsv]; ring
    rw [hrew, pairing_split hJ hC, pairing_spin_one_zero, mul_zero, mul_zero]
  rw [hout_zero, add_zero]
  have hfilt : univ.filter (fun k : V => k ∈ C) = C := by ext k; simp
  rw [hfilt, ← sum_coe_sort C]
  have hin (a : {x // x ∈ C}) :
      pairing J (spin a.1) (spin v * variance J u) =
      pairing (restrictBonds J Cᶜ) 1 1 *
        pairing (restrictBonds J C) (spin a) (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩) := by
    have hrew : pairing J (spin a.1) (spin v * variance J u) =
        pairing J (liftC C (spin a * (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩)))
          (liftOut C 1) := by
      simp only [pairing, Pi.mul_apply, Pi.one_apply, liftC, liftOut, variance_restrict hC ⟨u, hu⟩, mul_one]
      apply sum_congr rfl; intro x _
      have hsa : spin a.1 x = spin a (fun k => x k.1) := rfl
      have hsv : spin v x = spin (⟨v, hv⟩ : {x // x ∈ C}) (fun k => x k.1) := rfl
      rw [hsa, hsv]; ring
    rw [hrew, pairing_split hJ hC, mul_comm]
    congr 1
    simp only [pairing, Pi.mul_apply, Pi.one_apply, mul_one]
    apply sum_congr rfl; intro x _; ring
  simp_rw [hin]
  have hpull : (∑ a : {x // x ∈ C}, c a.1 *
      (pairing (restrictBonds J Cᶜ) 1 1 *
        pairing (restrictBonds J C) (spin a) (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩))) =
      pairing (restrictBonds J Cᶜ) 1 1 *
        ∑ a : {x // x ∈ C}, c a.1 *
          pairing (restrictBonds J C) (spin a) (spin ⟨v, hv⟩ * variance (restrictBonds J C) ⟨u, hu⟩) := by
    rw [mul_sum]
    apply sum_congr rfl; intro a _; ring
  rw [hpull]; ring

/-- If `f = ∑ k, c k • spin k` is a linear slow mode of `J` and `f` has nonzero
support on a closed component `C`, then its restriction `f_C` is a slow mode of `J_C`. -/
theorem slow_restrict [Nonempty V] {J : Bonds V} (hJ : Ferromagnetic J) {C : Finset V}
    (hC : ClosedComp J C) [Nonempty {x // x ∈ C}]
    {c : V → ℝ} (hc : ∀ k, 0 ≤ c k) (hf : Slow J (∑ k, c k • spin k))
    (hsupp : ∃ a : {x // x ∈ C}, c a.1 ≠ 0) :
    Slow (restrictBonds J C) (∑ a : {x // x ∈ C}, c a.1 • spin a) := by
  let f : Obs V := ∑ k, c k • spin k
  let fC : Obs {x // x ∈ C} := ∑ a : {x // x ∈ C}, c a.1 • spin a
  have hZout : 0 < pairing (restrictBonds J Cᶜ) 1 1 := partition_pos _
  -- Lift any function `g` on `C` to `V`: generator commutes with `liftC`
  have hgen_lift (g : Obs {x // x ∈ C}) :
      generator J (liftC C g) = liftC C (generator (restrictBonds J C) g) := by
    ext x
    simp only [generator, Finset.sum_apply, liftC]
    rw [← sum_filter_add_sum_filter_not univ (fun k : V => k ∈ C)]
    have hzero : ∑ k ∈ univ.filter (fun k : V => k ∉ C), residual J k (liftC C g) x = 0 := by
      apply sum_eq_zero; intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      rw [residual_apply]
      have hdiff : diff k (liftC C g) x = 0 := by
        rw [diff_apply]; dsimp only [liftC]
        have hfl : (fun a : {x // x ∈ C} => flipAt k x a.1) = (fun a => x a.1) := by
          ext a; have hne : k ≠ a.1 := fun h => hk (h ▸ a.2)
          simp [flipAt, hne]
        rw [hfl]; ring
      rw [hdiff, mul_zero]
    rw [hzero, add_zero]
    have hfilt : univ.filter (fun k : V => k ∈ C) = C := by ext k; simp
    rw [hfilt, ← sum_coe_sort C]
    apply sum_congr rfl; intro a _
    simp only [residual_apply, bias_restrict hC a, liftC]
    have hsp : spin a.1 x = spin a (fun k => x k.1) := rfl
    have hdiff : diff a.1 (liftC C g) x = diff a g (fun k => x k.1) := by
      rw [diff_apply, diff_apply]; dsimp only [liftC]
      have hfl : (fun b : {x // x ∈ C} => flipAt a.1 x b.1) = flipAt a (fun b => x b.1) := by
        ext b; simp only [flipAt]
        by_cases h : a = b
        · subst h; simp
        · have h' : a.1 ≠ b.1 := fun heq => h (Subtype.ext heq)
          simp [h, h']
      rw [hfl, hsp]
    rw [hsp, hdiff]
  -- Eigenvalue of `fC`: `generator J_C fC = gap J • fC`
  have heigen_gapJ : generator (restrictBonds J C) fC = gap J • fC := by
    let fOut : Obs {x // x ∈ Cᶜ} := ∑ b : {x // x ∈ Cᶜ}, c b.1 • spin b
    have hf_split : f = liftC C fC + liftOut C fOut := by
      ext x
      simp only [f, fC, fOut, liftC, liftOut, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sum_filter_add_sum_filter_not univ (fun k : V => k ∈ C)]
      have h1 : univ.filter (fun k : V => k ∈ C) = C := by ext k; simp
      have h2 : univ.filter (fun k : V => k ∉ C) = Cᶜ := by ext k; simp
      rw [h1, h2, ← sum_coe_sort C, ← sum_coe_sort Cᶜ]
      rfl
    have hgen_out : generator J (liftOut C fOut) = liftOut C (generator (restrictBonds J Cᶜ) fOut) := by
      ext x
      simp only [generator, Finset.sum_apply, liftOut]
      rw [← sum_filter_add_sum_filter_not univ (fun k : V => k ∈ Cᶜ)]
      have hzero : ∑ k ∈ univ.filter (fun k : V => k ∉ Cᶜ), residual J k (liftOut C fOut) x = 0 := by
        apply sum_eq_zero; intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        rw [residual_apply]
        have hdiff : diff k (liftOut C fOut) x = 0 := by
          rw [diff_apply]; dsimp only [liftOut]
          have hfl : (fun b : {x // x ∈ Cᶜ} => flipAt k x b.1) = (fun b => x b.1) := by
            ext b; have hne : k ≠ b.1 := fun h => hk (h ▸ b.2)
            simp [flipAt, hne]
          rw [hfl]; ring
        rw [hdiff, mul_zero]
      rw [hzero, add_zero]
      have hfilt : univ.filter (fun k : V => k ∈ Cᶜ) = Cᶜ := by ext k; simp
      rw [hfilt, ← sum_coe_sort Cᶜ]
      apply sum_congr rfl; intro b _
      simp only [residual_apply, bias_restrict (hC.symm hJ) b, liftC]
      have hsp : spin b.1 x = spin b (fun k => x k.1) := rfl
      have hdiff : diff b.1 (liftOut C fOut) x = diff b fOut (fun k => x k.1) := by
        rw [diff_apply, diff_apply]; dsimp only [liftOut]
        have hfl : (fun a : {x // x ∈ Cᶜ} => flipAt b.1 x a.1) = flipAt b (fun a => x a.1) := by
          ext a; simp only [flipAt]
          by_cases h : b = a
          · subst h; simp
          · have h' : b.1 ≠ a.1 := fun heq => h (Subtype.ext heq)
            simp [h, h']
        rw [hfl, hsp]
      rw [hsp, hdiff]
    have heig := hf.eigen
    change generator J f = gap J • f at heig
    rw [hf_split, generator_add, hgen_lift, hgen_out, smul_add] at heig
    have hodd_out (y : State {x // x ∈ Cᶜ}) :
        (generator (restrictBonds J Cᶜ) fOut - gap J • fOut) (rev y) =
        -(generator (restrictBonds J Cᶜ) fOut - gap J • fOut) y := by
      have hfOut_odd : Antisymmetric fOut := by
        intro z; simp only [fOut, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spin_rev, ← sum_neg_distrib]
        apply sum_congr rfl; intro b _; ring
      have hgen_odd : Antisymmetric (generator (restrictBonds J Cᶜ) fOut) := by
        intro z
        have hsub : generator (restrictBonds J Cᶜ) fOut =
            ∑ b : {x // x ∈ Cᶜ}, residual (restrictBonds J Cᶜ) b fOut := rfl
        simp only [hsub, Finset.sum_apply, ← sum_neg_distrib]
        apply sum_congr rfl; intro b _
        have hbi : bias (restrictBonds J Cᶜ) b (rev z) = -bias (restrictBonds J Cᶜ) b z := by
          unfold bias fieldAt
          rw [← Real.tanh_neg]
          congr 1; rw [← sum_neg_distrib]; apply sum_congr rfl; intro a _
          rw [spin_rev]; ring
        have hdi : diff b fOut (rev z) = diff b fOut z := by
          rw [diff_apply, diff_apply, ← rev_flip, hfOut_odd z, hfOut_odd (flipAt b z), spin_rev]
          ring
        simp only [residual_apply, spin_rev, hbi, hdi]; ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgen_odd y, hfOut_odd y]; ring
    ext xC
    let y0 : State {x // x ∈ Cᶜ} := fun _ => false
    let x1 := (splitState C).symm (xC, y0)
    let x2 := (splitState C).symm (xC, rev y0)
    have h1 := congrFun heig x1
    have h2 := congrFun heig x2
    have hx1C : (fun a : {x // x ∈ C} => x1 a.1) = xC :=
      congrArg Prod.fst ((splitState C).apply_symm_apply (xC, y0))
    have hx2C : (fun a : {x // x ∈ C} => x2 a.1) = xC :=
      congrArg Prod.fst ((splitState C).apply_symm_apply (xC, rev y0))
    have hx1O : (fun b : {x // x ∈ Cᶜ} => x1 b.1) = y0 :=
      congrArg Prod.snd ((splitState C).apply_symm_apply (xC, y0))
    have hx2O : (fun b : {x // x ∈ Cᶜ} => x2 b.1) = rev y0 :=
      congrArg Prod.snd ((splitState C).apply_symm_apply (xC, rev y0))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftC, liftOut, hx1C, hx2C, hx1O, hx2O] at h1 h2
    have ho := hodd_out y0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ho
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hfC_ne : fC ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := hsupp
    exact ha (congrFun ((linear_eq_zero_iff (fun b : {x // x ∈ C} => c b.1)).mp h) a)
  have hfC_odd : Antisymmetric fC := by
    intro y; simp only [fC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spin_rev, ← sum_neg_distrib]
    apply sum_congr rfl; intro a _; ring
  have hfC_inc : Increasing fC := by
    intro a y
    have := congrFun (diff_linear a (fun b : {x // x ∈ C} => c b.1)) y
    rw [this]; exact hc a.1
  -- Show `gap (restrictBonds J C) = gap J`
  have hgap_eq : gap (restrictBonds J C) = gap J := by
    apply le_antisymm
    · -- `gap J_C ≤ gap J` via `fC`
      have hpoinc := (poincare (restrictBonds J C)).2 fC (hfC_odd.centered _)
      rw [heigen_gapJ, pair_scale] at hpoinc
      exact le_of_mul_le_mul_right hpoinc (pairing_pos _ hfC_ne)
    · -- `gap J ≤ gap J_C` by lifting the minimizer `g` of `J_C` to `V`
      obtain ⟨g, hgc, hgne, hgeq⟩ := (poincare (restrictBonds J C)).1
      have hlift_c : Centered J (liftC C g) := by
        unfold Centered at hgc ⊢
        have h1 : (1 : Obs V) = liftOut C 1 := rfl
        rw [h1, pairing_split hJ hC, hgc, zero_mul]
      have hpoinc := (poincare J).2 (liftC C g) hlift_c
      have hpair_ff : pairing J (liftC C g) (liftC C g) =
          pairing (restrictBonds J C) g g * pairing (restrictBonds J Cᶜ) 1 1 := by
        have hrew : pairing J (liftC C g) (liftC C g) =
            pairing J (liftC C (g * g)) (liftOut C 1) := by
          simp only [pairing, Pi.mul_apply, Pi.one_apply, liftC, liftOut, mul_one]
          apply sum_congr rfl; intro x _; ring
        rw [hrew, pairing_split hJ hC]
        congr 1; simp only [pairing, Pi.mul_apply, Pi.one_apply, mul_one]
        apply sum_congr rfl; intro x _; ring
      have hpair_gf : pairing J (liftC C g) (generator J (liftC C g)) =
          pairing (restrictBonds J C) g (generator (restrictBonds J C) g) *
          pairing (restrictBonds J Cᶜ) 1 1 := by
        rw [hgen_lift]
        have hrew : pairing J (liftC C g) (liftC C (generator (restrictBonds J C) g)) =
            pairing J (liftC C (g * generator (restrictBonds J C) g)) (liftOut C 1) := by
          simp only [pairing, Pi.mul_apply, Pi.one_apply, liftC, liftOut, mul_one]
          apply sum_congr rfl; intro x _; ring
        rw [hrew, pairing_split hJ hC]
        congr 1; simp only [pairing, Pi.mul_apply, Pi.one_apply, mul_one]
        apply sum_congr rfl; intro x _; ring
      rw [hpair_ff, hpair_gf, hgeq] at hpoinc
      have hpos : 0 < pairing (restrictBonds J C) g g * pairing (restrictBonds J Cᶜ) 1 1 :=
        mul_pos (pairing_pos _ hgne) hZout
      nlinarith
  exact
    { nonzero := hfC_ne
      odd := hfC_odd
      increasing := hfC_inc
      eigen := by rw [heigen_gapJ, hgap_eq] }

end Component

section GraphStructure

/-- On any finite ferromagnetic graph `J` with `MaxDegTwo J`, a connected component `C`
of size `m ≥ 3` admits a cyclic ordering `e : Fin m ≃ {x // x ∈ C}` making `relabelBonds`
a cycle model `IsCycleBonds`. -/
theorem component_cycle_equiv {J : Bonds V} (hJ : Ferromagnetic J) (hd : MaxDegTwo J)
    {u : V} (C : Finset V)
    (hCdef : C = univ.filter (fun k => Relation.ReflTransGen (fun a b => J a b ≠ 0) u k))
    (hm : 3 ≤ C.card) :
    ∃ e : Fin C.card ≃ {x // x ∈ C}, IsCycleBonds hm (relabelBonds (restrictBonds J C) e) := by
  let adj : V → V → Prop := fun a b => J a b ≠ 0
  have hadj_symm {a b : V} (h : adj a b) : adj b a := by simpa [adj, hJ.symm a b] using h
  have hadj_irrefl (a : V) : ¬adj a a := by simp [adj, hJ.diag a]
  have hC_closed : ∀ a ∈ C, ∀ b : V, adj a b → b ∈ C := by
    intro a ha b hab
    rw [hCdef] at ha ⊢
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact Relation.ReflTransGen.tail ha hab
  have hC_conn : ∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen adj a b := by
    intro a ha b hb
    rw [hCdef] at ha hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have hrev : Relation.ReflTransGen adj a u := by
      induction ha with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih => exact Relation.ReflTransGen.head (hadj_symm hxy) ih
    exact Relation.ReflTransGen.trans hrev hb
  -- Helper: any nonempty proper subset `S ⊊ C` has an edge from `S` to `C \ S`
  have hcut : ∀ S : Finset V, S.Nonempty → S ⊆ C → S.card < C.card →
      ∃ a ∈ S, ∃ b ∈ C, b ∉ S ∧ adj a b := by
    intro S ⟨a0, ha0⟩ hSC hlt
    have hne : S ≠ C := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨b0, hb0C, hb0S⟩ : ∃ b0 ∈ C, b0 ∉ S := by
      by_contra h
      push Not at h
      exact hne (Subset.antisymm hSC h)
    have hpath := hC_conn a0 (hSC ha0) b0 hb0C
    suffices ∀ x y, Relation.ReflTransGen adj x y → x ∈ S → y ∈ C → y ∉ S →
        ∃ a ∈ S, ∃ b ∈ C, b ∉ S ∧ adj a b from this a0 b0 hpath ha0 hb0C hb0S
    intro x y hxy
    induction hxy with
    | refl => intro hx _ hnx; exact absurd hx hnx
    | @tail y z hxy hyz ih =>
      intro hx hzC hnz
      by_cases hyS : y ∈ S
      · exact ⟨y, hyS, z, hzC, hnz, hyz⟩
      · have hyC : y ∈ C := hC_closed z hzC y (hadj_symm hyz)
        exact ih hx hyC hyS
  -- Every vertex `a ∈ C` has at least one neighbor in `C`
  have hdeg_pos : ∀ a ∈ C, (univ.filter fun b => adj a b).Nonempty := by
    intro a ha
    have hlt : ({a} : Finset V).card < C.card := by simp; omega
    obtain ⟨x, hx, b, _, _, hab⟩ := hcut {a} ⟨a, mem_singleton_self a⟩ (singleton_subset_iff.mpr ha) hlt
    rw [mem_singleton.mp hx] at hab
    exact ⟨b, by simp [hab]⟩
  -- Pick starting vertex `s ∈ C`: degree-1 if one exists, else `u`
  let deg (a : V) : ℕ := (univ.filter fun b => adj a b).card
  have hdeg_le (a : V) : deg a ≤ 2 := hd a
  have huC : u ∈ C := by
    rw [hCdef]; simp only [mem_filter, mem_univ, true_and]; exact Relation.ReflTransGen.refl
  obtain ⟨s, hsC, hs_deg⟩ : ∃ s ∈ C, deg s = 1 ∨ ∀ a ∈ C, deg a = 2 := by
    by_cases h1 : ∃ s ∈ C, deg s ≤ 1
    · obtain ⟨s, hsC, hle⟩ := h1
      have hpos : 0 < deg s := card_pos.mpr (hdeg_pos s hsC)
      exact ⟨s, hsC, Or.inl (by omega)⟩
    · push Not at h1
      refine ⟨u, huC, Or.inr ?_⟩
      intro a ha
      have hgt : 1 < deg a := h1 a ha
      have hle : deg a ≤ 2 := hdeg_le a
      omega
  -- Construct injective path `p : Fin (m + 1) → V` by induction on `m` where `m + 1 ≤ C.card`
  have hex_path : ∀ m : ℕ, m + 1 ≤ C.card →
      ∃ p : Fin (m + 1) → V,
        p ⟨0, Nat.zero_lt_succ m⟩ = s ∧
        (∀ i : Fin (m + 1), p i ∈ C) ∧
        Function.Injective p ∧
        (∀ (i : ℕ) (hi : i + 1 < m + 1), adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => s, rfl, fun _ => hsC, fun i j _ => by ext; omega,
        fun i hi => by omega⟩
    | succ m ih =>
      let k := m + 1
      have hk0 : k ≠ 0 := Nat.succ_ne_zero m
      intro hnc
      change k + 1 ≤ C.card at hnc
      obtain ⟨p, hp0, hpC, hpinj, hpadj⟩ := ih (by omega)
      let S : Finset V := univ.image p
      have hScard : S.card = k := by
        rw [card_image_of_injective _ hpinj, card_univ, Fintype.card_fin]
      have hSC : S ⊆ C := by
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hpC i
      have hSlt : S.card < C.card := by omega
      -- Find the next vertex adjacent to `p ⟨k - 1, _⟩` not in `S`
      let last : V := p ⟨k - 1, by omega⟩
      obtain ⟨next, hnextC, hnextS, hadj_last⟩ : ∃ next ∈ C, next ∉ S ∧ adj last next := by
        obtain ⟨a, haS, b, hbC, hbS, hab⟩ := hcut S ⟨p ⟨0, by omega⟩, mem_image_of_mem p (mem_univ _)⟩ hSC hSlt
        obtain ⟨i, _, rfl⟩ := mem_image.mp haS
        by_cases hik : i.val = k - 1
        · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik
          rw [hi_eq] at hab
          exact ⟨b, hbC, hbS, hab⟩
        · by_cases hi0 : i.val = 0
          · have hpi : p i = s := by rw [← hp0]; congr 1; exact Fin.ext hi0
            have hk2 : 2 ≤ k := by omega
            have hs_adj1 : adj s (p ⟨1, by omega⟩) := by
              rw [← hp0]; exact hpadj 0 (by omega)
            rcases hs_deg with hdeg1 | hall2
            · have hsub : ({b, p ⟨1, by omega⟩} : Finset V) ⊆ univ.filter (fun x => adj s x) := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · simp [← hpi, hab]
                · simp [hs_adj1]
              have hne : b ≠ p ⟨1, by omega⟩ := fun h => hbS (h ▸ mem_image_of_mem p (mem_univ _))
              have h2 : 2 ≤ deg s := by
                calc 2 = ({b, p ⟨1, by omega⟩} : Finset V).card := (card_pair hne).symm
                  _ ≤ deg s := card_le_card hsub
              omega
            · have hlast_deg : deg last = 2 := hall2 last (hpC ⟨k - 1, by omega⟩)
              have hlast_prev : adj last (p ⟨k - 2, by omega⟩) := by
                have h := hadj_symm (hpadj (k - 2) (by omega))
                have heq : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [heq] at h
                exact h
              obtain ⟨w, hw_adj, hw_ne⟩ : ∃ w, adj last w ∧ w ≠ p ⟨k - 2, by omega⟩ := by
                have hcard2 : (univ.filter fun x => adj last x).card = 2 := hlast_deg
                obtain ⟨x1, x2, hne12, hset⟩ := card_eq_two.mp hcard2
                by_cases hx1 : x1 = p ⟨k - 2, by omega⟩
                · refine ⟨x2, ?_, by rw [← hx1]; exact hne12.symm⟩
                  have : x2 ∈ univ.filter (fun x => adj last x) := by rw [hset]; simp
                  simpa using this
                · refine ⟨x1, ?_, hx1⟩
                  have : x1 ∈ univ.filter (fun x => adj last x) := by rw [hset]; simp
                  simpa using this
              by_cases hwS : w ∈ S
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hwS
                have hj_ne_last : j.val ≠ k - 1 := fun h =>
                  hadj_irrefl last (by rwa [show j = ⟨k - 1, by omega⟩ from Fin.ext h] at hw_adj)
                have hj_ne_prev : j.val ≠ k - 2 := fun h =>
                  hw_ne (by congr 1; exact Fin.ext h)
                by_cases hj0 : j.val = 0
                · have hpj : p j = s := by rw [← hp0]; congr 1; exact Fin.ext hj0
                  rw [hpj] at hw_adj
                  have hne_b1 : b ≠ p ⟨1, by omega⟩ := fun h => hbS (h ▸ mem_image_of_mem p (mem_univ _))
                  have hne_bl : b ≠ last := fun h => hbS (h ▸ mem_image_of_mem p (mem_univ _))
                  have hne_1l : p ⟨1, by omega⟩ ≠ last := by
                    intro h
                    have hval := congrArg Fin.val (hpinj h)
                    dsimp only at hval
                    have : p ⟨k - 2, by omega⟩ = s := by
                      rw [← hp0]; congr 1; ext; omega
                    exact hw_ne (by rw [this, hpj])
                  have hsub : ({b, p ⟨1, by omega⟩, last} : Finset V) ⊆ univ.filter (fun x => adj s x) := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl
                    · simp [← hpi, hab]
                    · simp [hs_adj1]
                    · simp [hadj_symm hw_adj]
                  have h3 : 3 ≤ deg s := by
                    have hc3 : ({b, p ⟨1, by omega⟩, last} : Finset V).card = 3 := by
                      rw [card_insert_of_notMem, card_pair hne_1l]
                      simp [hne_b1, hne_bl]
                    rw [← hc3]; exact card_le_card hsub
                  have := hdeg_le s; omega
                · have hj1 : adj (p j) (p ⟨j.val - 1, by omega⟩) := by
                    have := hadj_symm (hpadj (j.val - 1) (by omega))
                    convert this using 2; ext; simp; omega
                  have hj2 : adj (p j) (p ⟨j.val + 1, by omega⟩) := by
                    have := hpadj j.val (by omega)
                    convert this using 2
                  have hj3 : adj (p j) last := hadj_symm hw_adj
                  have hne12 : p ⟨j.val - 1, by omega⟩ ≠ p ⟨j.val + 1, by omega⟩ := by
                    intro h; have := congrArg Fin.val (hpinj h); dsimp only at this; omega
                  have hne13 : p ⟨j.val - 1, by omega⟩ ≠ last := by
                    intro h; have := congrArg Fin.val (hpinj h); dsimp only at this; omega
                  have hne23 : p ⟨j.val + 1, by omega⟩ ≠ last := by
                    intro h; have := congrArg Fin.val (hpinj h); dsimp only at this; omega
                  have hsub : ({p ⟨j.val - 1, by omega⟩, p ⟨j.val + 1, by omega⟩, last} : Finset V) ⊆
                      univ.filter (fun x => adj (p j) x) := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> simp [hj1, hj2, hj3]
                  have h3 : 3 ≤ deg (p j) := by
                    have hc3 : ({p ⟨j.val - 1, by omega⟩, p ⟨j.val + 1, by omega⟩, last} : Finset V).card = 3 := by
                      rw [card_insert_of_notMem, card_pair hne23]
                      simp [hne12, hne13]
                    rw [← hc3]; exact card_le_card hsub
                  have := hdeg_le (p j); omega
              · exact ⟨w, hC_closed last (hpC ⟨k - 1, by omega⟩) w hw_adj, hwS, hw_adj⟩
          · have hi1 : adj (p i) (p ⟨i.val - 1, by omega⟩) := by
              have := hadj_symm (hpadj (i.val - 1) (by omega))
              convert this using 2; ext; simp; omega
            have hi2 : adj (p i) (p ⟨i.val + 1, by omega⟩) := by
              have := hpadj i.val (by omega)
              convert this using 2
            have hne12 : p ⟨i.val - 1, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val (hpinj h); dsimp only at this; omega
            have hneb1 : b ≠ p ⟨i.val - 1, by omega⟩ := fun h => hbS (h ▸ mem_image_of_mem p (mem_univ _))
            have hneb2 : b ≠ p ⟨i.val + 1, by omega⟩ := fun h => hbS (h ▸ mem_image_of_mem p (mem_univ _))
            have hsub : ({b, p ⟨i.val - 1, by omega⟩, p ⟨i.val + 1, by omega⟩} : Finset V) ⊆
                univ.filter (fun x => adj (p i) x) := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> simp [hab, hi1, hi2]
            have h3 : 3 ≤ deg (p i) := by
              have hc3 : ({b, p ⟨i.val - 1, by omega⟩, p ⟨i.val + 1, by omega⟩} : Finset V).card = 3 := by
                rw [card_insert_of_notMem, card_pair hne12]
                simp [hneb1, hneb2]
              rw [← hc3]; exact card_le_card hsub
            have := hdeg_le (p i); omega
      let p' : Fin (k + 1) → V := fun i =>
        if h : i.val < k then p ⟨i.val, h⟩ else next
      refine ⟨p', ?_, ?_, ?_, ?_⟩
      · simpa [p', show 0 < k by omega] using hp0
      · intro i; simp only [p']; split_ifs; exact hpC _; exact hnextC
      · intro i j hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [p', hi, hj, ↓reduceDIte] at hij
          have hval := congrArg Fin.val (hpinj hij)
          exact Fin.ext hval
        · simp only [p', hi, hj, ↓reduceDIte] at hij
          exact absurd (hij ▸ mem_image_of_mem p (mem_univ (⟨i.val, hi⟩ : Fin k))) hnextS
        · simp only [p', hi, hj, ↓reduceDIte] at hij
          exact absurd (hij.symm ▸ mem_image_of_mem p (mem_univ (⟨j.val, hj⟩ : Fin k))) hnextS
        · ext; omega
      · intro i hi
        by_cases hik : i + 1 < k
        · simp only [p', show i < k by omega, hik, ↓reduceDIte]
          exact hpadj i hik
        · have hi_eq : i = k - 1 := by omega
          simp only [p', show i < k by omega, hik, ↓reduceDIte]
          have : (⟨i, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hi_eq
          rw [this]; exact hadj_last
  -- Obtain Hamiltonian path `p : Fin C.card → V` of `C`
  have hcard_eq : C.card - 1 + 1 = C.card := by omega
  obtain ⟨p0, _, hp0C, hp0inj, hp0adj⟩ := hex_path (C.card - 1) (by omega)
  let p : Fin C.card → V := fun i => p0 (Fin.cast hcard_eq.symm i)
  have hpC (i : Fin C.card) : p i ∈ C := hp0C _
  have hpinj : Function.Injective p := fun i j h => Fin.cast_injective _ (hp0inj h)
  have hpadj (i : ℕ) (hi : i + 1 < C.card) : adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) :=
    hp0adj i (by omega)
  let f : Fin C.card → {x // x ∈ C} := fun i => ⟨p i, hpC i⟩
  have hfinj : Function.Injective f := fun i j h => hpinj (congrArg Subtype.val h)
  have hfcard : Fintype.card (Fin C.card) = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_fin, Fintype.card_coe]
  let e : Fin C.card ≃ {x // x ∈ C} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfcard⟩)
  refine ⟨e, relabelBonds_ferro (restrictBonds_ferro hJ C) e, ?_⟩
  intro a b hab
  change adj (p a) (p b) at hab
  have hm0 : 0 < C.card := by omega
  have hinter : ∀ k : Fin C.card, 0 < k.val → k.val + 1 < C.card →
      ∀ x : Fin C.card, adj (p k) (p x) → x = cnext hm0 k ∨ k = cnext hm0 x := by
    intro k hk0 hk1 x hkx
    have h1 : adj (p k) (p (cprev hm0 k)) := by
      have := hadj_symm (hpadj (k.val - 1) (by omega))
      convert this using 2
      · ext; simp; omega
      · ext; simp [cprev, show k.val ≠ 0 by omega]
    have h2 : adj (p k) (p (cnext hm0 k)) := by
      have := hpadj k.val hk1
      convert this using 2
      ext; simp [cnext, hk1]
    by_contra hnot
    push Not at hnot
    have hne1 : x ≠ cnext hm0 k := hnot.1
    have hne2 : x ≠ cprev hm0 k := fun h => hnot.2 (by rw [h, cnext_cprev])
    have hne12 : cnext hm0 k ≠ cprev hm0 k := cnext_ne_cprev hm k
    have hsub : ({p x, p (cnext hm0 k), p (cprev hm0 k)} : Finset V) ⊆
        univ.filter (fun z => adj (p k) z) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [hkx, h2, h1]
    have h3 : 3 ≤ deg (p k) := by
      have hc3 : ({p x, p (cnext hm0 k), p (cprev hm0 k)} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_pair (fun h => hne12 (hpinj h))]
        have hp1 : p x ≠ p (cnext hm0 k) := fun h => hne1 (hpinj h)
        have hp2 : p x ≠ p (cprev hm0 k) := fun h => hne2 (hpinj h)
        simp [hp1, hp2]
      rw [← hc3]; exact card_le_card hsub
    have := hdeg_le (p k); omega
  by_cases ha_int : 0 < a.val ∧ a.val + 1 < C.card
  · exact hinter a ha_int.1 ha_int.2 b hab
  · by_cases hb_int : 0 < b.val ∧ b.val + 1 < C.card
    · rcases hinter b hb_int.1 hb_int.2 a (hadj_symm hab) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · have hab_ne : a ≠ b := fun h => hadj_irrefl (p a) (h ▸ hab)
      have ha_end : a.val = 0 ∨ a.val = C.card - 1 := by omega
      have hb_end : b.val = 0 ∨ b.val = C.card - 1 := by omega
      have hnot : ¬ (C.card - 1 + 1 < C.card) := by omega
      rcases ha_end with ha0 | ham <;> rcases hb_end with hb0 | hbm
      · exact absurd (Fin.ext (by omega)) hab_ne
      · right; ext; simp [cnext, hbm, ha0, hnot]
      · left; ext; simp [cnext, ham, hb0, hnot]
      · exact absurd (Fin.ext (by omega)) hab_ne

end GraphStructure

section Main

/-- For any finite ferromagnetic `MaxDegTwo` background `J`, any `u ≠ v` with `J u v = 0`,
and any nonnegative linear slow mode `f = ∑ k, c k • spin k`, the sum of endpoint
responses is nonnegative: `0 ≤ response J f u v + response J f v u`. -/
theorem response_sum_nonneg_maxDegTwo {J : Bonds V} (hJ : Ferromagnetic J) (hd : MaxDegTwo J)
    {u v : V} (huv : u ≠ v) (hzero : J u v = 0)
    {c : V → ℝ} (hc : ∀ k, 0 ≤ c k) (hf : Slow J (∑ k, c k • spin k)) :
    0 ≤ response J (∑ k, c k • spin k) u v + response J (∑ k, c k • spin k) v u := by
  let _ : Nonempty V := ⟨u⟩
  let adj : V → V → Prop := fun a b => J a b ≠ 0
  let C : Finset V := univ.filter (fun k => Relation.ReflTransGen adj u k)
  have huC : u ∈ C := by
    simp only [C, mem_filter, mem_univ, true_and]; exact Relation.ReflTransGen.refl
  have hC : ClosedComp J C := by
    intro a ha b hb
    by_contra hne
    apply hb
    simp only [C, mem_filter, mem_univ, true_and] at ha ⊢
    exact Relation.ReflTransGen.tail ha hne
  by_cases hvC : v ∈ C
  · -- Same connected component `C`: since `u ≠ v` and `J u v = 0`, `3 ≤ C.card`
    have hm : 3 ≤ C.card := by
      have hv_reach : Relation.ReflTransGen adj u v := by
        simpa [C] using hvC
      cases hv_reach using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl huv
      | @head _ b hab hbv =>
        have hbu : b ≠ u := fun h => by
          rw [h] at hab; exact hab (hJ.diag u)
        have hbv_ne : b ≠ v := fun h => by subst h; exact hab hzero
        have hbC : b ∈ C := by
          simp only [C, mem_filter, mem_univ, true_and]
          exact Relation.ReflTransGen.single hab
        have hsub : ({u, b, v} : Finset V) ⊆ C := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : ({u, b, v} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_pair hbv_ne]
          simp [hbu.symm, huv]
        rw [← h3]; exact card_le_card hsub
    -- If `c` vanishes on `C`, then `c u = c v = 0`, so both responses are 0
    by_cases hsupp : ∃ a : {x // x ∈ C}, c a.1 ≠ 0
    · let _ : Nonempty {x // x ∈ C} := ⟨⟨u, huC⟩⟩
      have hslowC := slow_restrict hJ hC hc hf hsupp
      obtain ⟨e, hcyc⟩ := component_cycle_equiv hJ hd C rfl hm
      let JC := relabelBonds (restrictBonds J C) e
      let fC : Obs {x // x ∈ C} := ∑ a : {x // x ∈ C}, c a.1 • spin a
      have hrelabel_f : relabelObs e fC = ∑ k : Fin C.card, c (e k).1 • spin k := by
        ext y
        simp only [relabelObs, fC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (Fintype.sum_equiv e _ _ ?_).symm
        intro k
        have hsp : spin k y = spin (e k) (relabelState e.symm y) := by simp [relabelState, spin]
        rw [hsp]
      let _ : Nonempty (Fin C.card) := ⟨e.symm ⟨u, huC⟩⟩
      have hslow_fin : Slow JC (∑ k : Fin C.card, c (e k).1 • spin k) := by
        rw [← hrelabel_f]; exact relabel_slow hslowC e
      let u' := e.symm ⟨u, huC⟩
      let v' := e.symm ⟨v, hvC⟩
      have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val (e.symm.injective h))
      have hzero' : JC u' v' = 0 := by
        simp [JC, relabelBonds, restrictBonds, u', v', hzero]
      have hfin_nn := cycle_response_sum_nonneg hcyc huv' hzero'
        (fun k => hc (e k).1) hslow_fin
      rw [← hrelabel_f] at hfin_nn
      rw [relabel_response, relabel_response] at hfin_nn
      simp only [u', v', Equiv.apply_symm_apply] at hfin_nn
      rw [response_same_comp_eq hJ hC huC hvC c, response_same_comp_eq hJ hC hvC huC c, ← mul_add]
      exact mul_nonneg (partition_pos _).le hfin_nn
    · push Not at hsupp
      have hcu : c u = 0 := hsupp ⟨u, huC⟩
      have hcv : c v = 0 := hsupp ⟨v, hvC⟩
      have hru : response J (∑ k, c k • spin k) u v = 0 := by
        unfold response; rw [diff_linear]; simp [hcu, pairing]
      have hrv : response J (∑ k, c k • spin k) v u = 0 := by
        unfold response; rw [diff_linear]; simp [hcv, pairing]
      rw [hru, hrv]; norm_num
  · -- Different connected components: each response is individually nonnegative
    have h1 := response_diff_comp_nonneg hJ hC huC hvC hc
    have h2 := response_diff_comp_nonneg hJ (hC.symm hJ) (mem_compl.mpr hvC) (by simpa using huC) hc
    linarith

/-- Gap monotonicity when the background `J` has `MaxDegTwo J` and `J i j = 0`. -/
theorem gap_antitone_maxDegTwo_zero {J : Bonds V} (hJ : Ferromagnetic J) (hd : MaxDegTwo J)
    {i j : V} (hne : i ≠ j) (hzero : J i j = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gap (strengthen J i j t) ≤ gap (strengthen J i j s) := by
  let _ : Nonempty V := ⟨i⟩
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨c, hc, hf⟩ := slow_linear_exists hJ hd
  let f : Obs V := ∑ k, c k • spin k
  let K := strengthen J i j t
  have hK : Ferromagnetic K := hJ.strengthen hne ht
  have hresp : 0 ≤ response J f i j + response J f j i :=
    response_sum_nonneg_maxDegTwo hJ hd hne hzero hc hf
  have he : excess K J (gap J) f =
      -Real.cosh t * (Real.tanh t * (response J f i j + response J f j i)) := by
    unfold K
    rw [excess_change, excess_gap hJ hf, tilt, bond_identity hJ hf hne]
    ring
  have hle0 : excess K J (gap J) f ≤ 0 := by
    rw [he]
    have h1 : 0 ≤ Real.cosh t * (Real.tanh t * (response J f i j + response J f j i)) :=
      mul_nonneg (Real.cosh_pos t).le (mul_nonneg (tanh_nonneg ht) hresp)
    linarith
  have hb : 0 ≤ excess K J (gap K) f := excess_nonneg hK hJ le_rfl hf.odd
  have hdiff : 0 ≤ (gap J - gap K) * pairing K f f := by
    unfold excess at hle0 hb
    linarith
  have h0 : gap K ≤ gap J :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff (pairing_pos K hf.nonzero))
  exact bond_interpolation hJ hne hs hst h0 le_rfl

/-- **Main Theorem**: Strengthening a single ferromagnetic interaction never
accelerates relaxation in any finite ferromagnetic background of maximum
degree at most `2` (`MaxDegTwo J`), with no weak-coupling, size, or
degree-preservation restriction. -/
theorem gap_antitone_maxDegTwo_aux {J : Bonds V} (hJ : Ferromagnetic J) (hd : MaxDegTwo J)
    {i j : V} (hne : i ≠ j) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gap (strengthen J i j t) ≤ gap (strengthen J i j s) := by
  let J₀ : Bonds V := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 0 else J a b
  have hJ₀ : Ferromagnetic J₀ :=
    { diag := fun a => by
        simp only [J₀]; split_ifs; rfl; exact hJ.diag a
      symm := fun a b => by
        simp only [J₀]
        by_cases h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
        · have h' : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by tauto
          simp [h, h']
        · have h' : ¬((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
          simp [h, h', hJ.symm a b]
      nonneg := fun a b => by
        simp only [J₀]; split_ifs; exact le_rfl; exact hJ.nonneg a b }
  have hd₀ : MaxDegTwo J₀ := by
    intro a
    refine le_trans (card_le_card ?_) (hd a)
    intro b hb
    simp only [mem_filter, mem_univ, true_and, J₀] at hb ⊢
    split_ifs at hb
    · exact absurd rfl hb
    · exact hb
  have hzero₀ : J₀ i j = 0 := by simp [J₀]
  have hstr (r : ℝ) : strengthen J i j r = strengthen J₀ i j (J i j + r) := by
    ext a b
    simp only [strengthen, J₀]
    by_cases h1 : a = i ∧ b = j
    · simp [h1.1, h1.2, hne, hne.symm]
    · by_cases h2 : a = j ∧ b = i
      · simp [h2.1, h2.2, hne, hne.symm, hJ.symm j i]
      · simp [h1, h2]
  rw [hstr t, hstr s]
  exact gap_antitone_maxDegTwo_zero hJ₀ hd₀ hne hzero₀
    (add_nonneg (hJ.nonneg i j) hs) (by linarith)

end Main

end TruthMines.Results.IsingGap
