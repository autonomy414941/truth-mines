module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StringTension
public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.ElectricRectangles
import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A renormalized large-rectangle limit from two anchored static energies

For the actual fundamental Wilson means of even periodic limits on the
four-dimensional lattice, compare the continuum-first coefficient with
the rescaled fixed-cutoff string tensions. A lower anchor at one reference
width in each orientation suffices. There is no uniform-in-area convergence
hypothesis. The physical assumptions are explicit. A later compactness theorem uses only one upper cost test.

For SU(2) we also control the exponential rate of the actual finite-torus
electric flux, with the same limiting state, through the two ordered limits.
No continuum construction or positive weak-coupling rate is assumed to follow
from reflection positivity alone.

Two scalar tests on five rectangular means per cutoff replace a
convergence hypothesis. A further scale-selection result on the finite
torus covers all strictly positive physical side lengths on a single
subsequence and gives both iterated limits and the joint rate. No
positive weak-coupling value of the tested mixed difference is proved.
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open Filter MeasureTheory Topology

noncomputable section

namespace WilsonScreening

/-- Every finite increment of a concave sequence dominates the increment
at its limiting slope. The initial value can have either sign. -/
theorem increment_ge {f : ℕ → ℝ} {v : ℝ}
    (hc : ∀ i, f i + f (i + 2) ≤ 2 * f (i + 1))
    (hv : Tendsto (fun i : ℕ => f i / i) atTop (𝓝 v)) (i k : ℕ) :
    v * k ≤ f (i + k) - f i := by
  have ha : Antitone (fun j : ℕ => f (j + 1) - f j) := by
    apply antitone_nat_of_succ_le
    intro j
    linarith [hc j]
  have hd (j : ℕ) : v ≤ f (j + 1) - f j := by
    let s := f (j + 1) - f j
    have h (l : ℕ) : f (j + l) ≤ f j + s * l := by
      induction l with
      | zero => simp
      | succ l ih =>
        have hle : f (j + l + 1) - f (j + l) ≤ s := ha (Nat.le_add_right j l)
        rw [← Nat.add_assoc j l 1, Nat.cast_succ]
        linarith
    have ht : Tendsto (fun n : ℕ => (f j - s * j) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu : v ≤ 0 + s := by
      apply le_of_tendsto_of_tendsto hv (ht.add_const s)
      filter_upwards [eventually_ge_atTop j, eventually_ge_atTop 1] with n hj hn
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hp : 0 < ((j + l : ℕ) : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', Nat.cast_add]
      linarith [h l]
    simpa [s] using hu
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc i k 1, Nat.cast_succ]
    linarith [hd (i + k)]

/-- Anchored quotient comparison without assuming that the value at zero
vanishes. -/
theorem quotient_cross {f : ℕ → ℝ} (h0 : 0 ≤ f 0)
    (hc : ∀ i, f i + f (i + 2) ≤ 2 * f (i + 1))
    {i j : ℕ} (hij : i ≤ j) : f j * i ≤ f i * j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  have hstep (l : ℕ) : (f (l+1) - f l) * l ≤ f l := by
    induction l with
    | zero => simpa using h0
    | succ l ih =>
      have h1 : f (l+2) - f (l+1) ≤ f (l+1) - f l := by linarith [hc l]
      rw [Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have ha : Antitone (fun l : ℕ => f (l + 1) - f l) := by
    apply antitone_nat_of_succ_le
    intro l
    linarith [hc l]
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : f (i+j+1) - f (i+j) ≤ f (i+1) - f i := ha (Nat.le_add_right i j)
    rw [Nat.add_succ, Nat.cast_succ]
    nlinarith [hstep i, mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

section Lattice

variable {N : ℕ} [NeZero N] {P : ProbabilityMeasure (InfiniteGaugeConfig N)}
    {β : ℝ} {μ ν : Fin 4}

/-- The first axis is the time axis for this definition. -/
def cost (P : ProbabilityMeasure (InfiniteGaugeConfig N)) (μ ν : Fin 4) (x y : ℕ) : ℝ :=
  -Real.log (wilsonLoopMean P 0 μ ν x y)

omit [NeZero N] in
theorem cost_swap (x y : ℕ) : cost P μ ν x y = cost P ν μ y x := by
  unfold cost
  rw [wilsonLoopMean_swap]

theorem cost_concave (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β)
    (hμν : μ ≠ ν) (y x : ℕ) :
    cost P μ ν x y + cost P μ ν (x + 2) y ≤ 2 * cost P μ ν (x + 1) y := by
  have hp := wilsonLoopMean_pos hP hβ 0 hμν
  have h := Real.log_le_log (pow_pos (hp (x+1) y) 2)
    (wilsonLoopMean_sq_le hP hβ.le 0 hμν x y)
  rw [Real.log_pow, Real.log_mul (hp x y).ne' (hp (x+2) y).ne'] at h
  norm_num at h
  unfold cost
  linarith

/-- Subtract the value at the base rectangle and two arbitrary link terms.
A corner renormalization cancels in this difference. -/
def anchored (P : ProbabilityMeasure (InfiniteGaugeConfig N)) (μ ν : Fin 4)
    (p q : ℕ) (d e : ℝ) (x y : ℕ) : ℝ :=
  cost P μ ν (p + x) (q + y) - cost P μ ν p q - d * x - e * y

omit [NeZero N] in
theorem anchored_swap (p q : ℕ) (d e : ℝ) (x y : ℕ) :
    anchored P μ ν p q d e x y = anchored P ν μ q p e d y x := by
  unfold anchored
  rw [cost_swap (P := P) (μ := μ) (ν := ν) (p+x), cost_swap (P := P) (μ := μ) (ν := ν) p]
  ring

theorem anchored_concave (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β)
    (hμν : μ ≠ ν) (p q : ℕ) (d e : ℝ) (y x : ℕ) :
    anchored P μ ν p q d e x y + anchored P μ ν p q d e (x + 2) y ≤
      2 * anchored P μ ν p q d e (x + 1) y := by
  unfold anchored
  rw [← Nat.add_assoc p x 2, ← Nat.add_assoc p x 1]
  push_cast
  linarith [cost_concave hP hβ hμν (q+y) (p+x)]

/-- A fixed-cutoff inequality at every pair of offsets. -/
theorem anchored_lower (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β)
    (hμν : μ ≠ ν) {p q : ℕ} {d e : ℝ}
    (hd : d ≤ staticPotential P μ ν q) (he : e ≤ staticPotential P ν μ p)
    (x y : ℕ) :
    stringTension P μ ν * y * x ≤ anchored P μ ν p q d e x y := by
  have hv := increment_ge (staticPotential_concave hP hβ hμν)
    (tendsto_staticPotential_div hP hβ hμν) q y
  have h1 := increment_ge (cost_concave hP hβ hμν (q+y))
    (tendsto_staticPotential hP hβ hμν 0 (q+y)) p x
  have h2 := increment_ge (cost_concave hP hβ hμν.symm p)
    (tendsto_staticPotential hP hβ hμν.symm 0 p) q y
  rw [cost_swap (P := P) (μ := ν) (ν := μ) (q+y),
      cost_swap (P := P) (μ := ν) (ν := μ) q] at h2
  unfold anchored
  have hd' : stringTension P μ ν * y + d ≤ staticPotential P μ ν (q+y) := by linarith
  nlinarith only [h1, h2,
    mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg x : (0 : ℝ) ≤ x),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]

end Lattice

/-- The lower bound and both cross-multiplied slopes of a continuum cost
measured at positive offsets from a reference rectangle. -/
def SlopeBounds (A : ℝ → ℝ → ℝ) (s : ℝ) : Prop :=
  (∀ x y, 0 < x → 0 < y → s * y * x ≤ A x y) ∧
  (∀ x x' y, 0 < x → x ≤ x' → 0 < y → A x' y * x ≤ A x y * x') ∧
  (∀ x y y', 0 < x → 0 < y → y ≤ y' → A x y' * y ≤ A x y * y')

theorem scaled_bounds {f : ℕ → ℕ → ℕ → ℝ} {a s : ℕ → ℝ}
    {σ : ℝ} {A : ℝ → ℝ → ℝ} {grid : ℕ → ℝ → ℕ}
    (ha : ∀ j, 0 < a j) (hs : Tendsto s atTop (𝓝 σ))
    (hgrid : ∀ x, 0 < x → Tendsto (fun j => a j * grid j x) atTop (𝓝 x))
    (hlim : ∀ x y, 0 < x → 0 < y →
      Tendsto (fun j => f j (grid j x) (grid j y)) atTop (𝓝 (A x y)))
    (hl : ∀ j x y, s j * (a j * y) * (a j * x) ≤ f j x y)
    (hlx : ∀ j x x' y, x ≤ x' → f j x' y * x ≤ f j x y * x')
    (hly : ∀ j x y y', y ≤ y' → f j x y' * y ≤ f j x y * y') :
    SlopeBounds A σ := by
  have hmono {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') :
      ∀ᶠ j in atTop, grid j x ≤ grid j x' := by
    rcases hxx.eq_or_lt with h | h
    · subst x'
      exact Eventually.of_forall fun _ => le_rfl
    filter_upwards [(hgrid x hx).eventually_lt (hgrid x' (hx.trans h)) h] with j hj
    have h' : (grid j x : ℝ) < grid j x' := (mul_lt_mul_iff_right₀ (ha j)).mp hj
    exact_mod_cast h'.le
  refine ⟨fun x y hx hy => ?_, fun x x' y hx hxx hy => ?_, fun x y y' hx hy hyy => ?_⟩
  · exact le_of_tendsto_of_tendsto ((hs.mul (hgrid y hy)).mul (hgrid x hx))
      (hlim x y hx hy) (Eventually.of_forall fun j => hl j _ _)
  · apply le_of_tendsto_of_tendsto
      ((hlim x' y (hx.trans_le hxx) hy).mul (hgrid x hx))
      ((hlim x y hx hy).mul (hgrid x' (hx.trans_le hxx)))
    filter_upwards [hmono hx hxx] with j hj
    have h := mul_le_mul_of_nonneg_left (hlx j _ _ (grid j y) hj) (ha j).le
    linarith only [h]
  · apply le_of_tendsto_of_tendsto
      ((hlim x y' hx (hy.trans_le hyy)).mul (hgrid y hy))
      ((hlim x y hx hy).mul (hgrid y' (hy.trans_le hyy)))
    filter_upwards [hmono hy hyy] with j hj
    have h := mul_le_mul_of_nonneg_left (hly j (grid j x) _ _ hj) (ha j).le
    linarith only [h]

/-- The continuum coefficient exists jointly and is obtained by the long-time
limit first as well. The variables are physical offsets from the reference. -/
def Rate (A : ℝ → ℝ → ℝ) (τ : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => A p.1 p.2 / (p.1 * p.2)) atTop (𝓝 τ) ∧
  ∃ V : ℝ → ℝ, (∀ x, 0 < x → Tendsto (fun y => A x y / y) atTop (𝓝 (V x))) ∧
    Tendsto (fun x => V x / x) atTop (𝓝 τ)

private theorem ratio_limit {A : ℝ → ℝ → ℝ} {σ : ℝ} (h : SlopeBounds A σ) :
    ∃ τ, σ ≤ τ ∧ Rate A τ := by
  let g : ℝ × ℝ → ℝ := fun p =>
    A (max 1 p.1) (max 1 p.2) / (max 1 p.1 * max 1 p.2)
  have hp (x : ℝ) : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg : Antitone g := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨hx,hy⟩
    change x ≤ x' at hx
    change y ≤ y' at hy
    have h1 := h.2.1 _ _ _ (hp x) (max_le_max (le_refl (1 : ℝ)) hx) (hp y')
    have h2 := h.2.2 _ _ _ (hp x) (hp y) (max_le_max (le_refl (1 : ℝ)) hy)
    apply le_trans (b := A (max 1 x) (max 1 y') / (max 1 x * max 1 y'))
    · apply (div_le_div_iff₀ (mul_pos (hp x') (hp y')) (mul_pos (hp x) (hp y'))).mpr
      linarith only [mul_le_mul_of_nonneg_right h1 (hp y').le]
    · apply (div_le_div_iff₀ (mul_pos (hp x) (hp y')) (mul_pos (hp x) (hp y))).mpr
      linarith only [mul_le_mul_of_nonneg_right h2 (hp x).le]
  have hl (p : ℝ × ℝ) : σ ≤ g p := by
    apply (le_div_iff₀ (mul_pos (hp p.1) (hp p.2))).mpr
    linarith only [h.1 _ _ (hp p.1) (hp p.2)]
  have hb : BddBelow (Set.range g) := ⟨σ, Set.forall_mem_range.mpr hl⟩
  have ht := tendsto_atTop_ciInf hg hb
  have hr (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
      g (x,y) = A x y / (x*y) := by simp [g, max_eq_right hx, max_eq_right hy]
  refine ⟨⨅ p, g p, le_ciInf hl, ht.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop ((1,1) : ℝ × ℝ)] with p hpi
    exact hr _ _ hpi.1 hpi.2
  let v : ℝ → ℝ := fun x => ⨅ y : ℝ, A x (max 1 y) / max 1 y
  have hv (x : ℝ) (hx : 0 < x) :
      Tendsto (fun y => A x y / y) atTop (𝓝 (v x)) := by
    let f : ℝ → ℝ := fun y => A x (max 1 y) / max 1 y
    have hfa : Antitone f := by
      intro y y' hy
      exact (div_le_div_iff₀ (hp y') (hp y)).mpr
        (h.2.2 _ _ _ hx (hp y) (max_le_max (le_refl (1 : ℝ)) hy))
    have hfb : BddBelow (Set.range f) := by
      refine ⟨σ * x, Set.forall_mem_range.mpr fun y => (le_div_iff₀ (hp y)).mpr ?_⟩
      linarith only [h.1 _ _ hx (hp y)]
    apply (tendsto_atTop_ciInf hfa hfb).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    simp [f, max_eq_right hy]
  refine ⟨v, hv, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.comp tendsto_atTop_diagonal)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := zero_lt_one.trans_le hx
    apply ge_of_tendsto ((hv x hx').div_const x)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    rw [div_div, mul_comm y x, ← hr x y hx hy]
    exact ciInf_le hb _
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := zero_lt_one.trans_le hx
    apply le_of_tendsto ((hv x hx').div_const x)
    filter_upwards [eventually_ge_atTop x] with y hy
    rw [div_div, mul_comm y x, ← hr x y hx (hx.trans hy)]
    exact hg (show (x,x) ≤ (x,y) from ⟨le_rfl, hy⟩)

/-- Removing a constant and a linear correction does not change the
area coefficient. The long-time energy is shifted by a constant. -/
theorem rate_affine {A : ℝ → ℝ → ℝ} {τ c u w : ℝ}
    (h : Rate (fun x y => A x y - c + (u*x+w*y)) τ) : Rate A τ := by
  obtain ⟨hj,V,hv,ht⟩ := h
  have h1 : Tendsto (fun p : ℝ × ℝ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have h2 : Tendsto (fun p : ℝ × ℝ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have h3 : Tendsto (fun p : ℝ × ℝ => c / p.1 / p.2) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop h1).div_atTop h2
  have hu : Tendsto (fun p : ℝ × ℝ => u / p.2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  have hw : Tendsto (fun p : ℝ × ℝ => w / p.1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  refine ⟨?_, fun x => V x - w, fun x hx => ?_, ?_⟩
  · have hk := (((hj.add h3).sub hu).sub hw)
    rw [add_zero, sub_zero, sub_zero] at hk
    apply hk.congr'
    filter_upwards [eventually_ge_atTop ((1,1) : ℝ × ℝ)] with p hp
    have hx : 0 < p.1 := zero_lt_one.trans_le hp.1
    have hy : 0 < p.2 := zero_lt_one.trans_le hp.2
    field_simp
    ring
  · have hb : Tendsto (fun y : ℝ => (c - u*x) / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hk := ((hv x hx).add hb).sub_const w
    rw [add_zero] at hk
    apply hk.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp
    ring
  · have hw' : Tendsto (fun x : ℝ => w / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hk := ht.sub hw'
    rw [sub_zero] at hk
    exact hk.congr fun x => (sub_div (V x) w x).symm

/-- Subtract arbitrary per-link contributions and a constant, such as
the four right-angle counterterms. -/
def renormalized {N : ℕ} [NeZero N] (P : ProbabilityMeasure (InfiniteGaugeConfig N))
    (μ ν : Fin 4) (d e c : ℝ) (x y : ℕ) : ℝ :=
  cost P μ ν x y - d*x - e*y - c

/-- For every rank and every sequence of actual even periodic limits at
positive (possibly varying) coupling, physical tension lower bounds survive
the continuum-first limit if two anchored energies stay bounded below.

The offsets x and y are physical lengths beyond the reference rectangle.
The lattice hypotheses are imposed before the large-rectangle limit.
The same sampling grid can be used on both axes without any divisibility
among successive meshes. -/
theorem wilson_renormalized_rate
    {N : ℕ} [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)} {β a d e c s : ℕ → ℝ}
    {p q : ℕ → ℕ} {grid : ℕ → ℝ → ℕ} {A : ℝ → ℝ → ℝ} {σ M : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j)
    (hgrid : ∀ x, 0 < x → Tendsto (fun j => a j * grid j x) atTop (𝓝 x))
    (hl : ∀ j, s j * a j ^ 2 ≤ stringTension (P j) μ ν)
    (hs : Tendsto s atTop (𝓝 σ))
    (hd : ∀ j, d j - M*a j ≤ staticPotential (P j) μ ν (q j))
    (he : ∀ j, e j - M*a j ≤ staticPotential (P j) ν μ (p j))
    (hbase : Tendsto (fun j => renormalized (P j) μ ν (d j) (e j) (c j) (p j) (q j))
        atTop (𝓝 (A 0 0)))
    (hlm : ∀ x y, 0 < x → 0 < y → Tendsto (fun j =>
      renormalized (P j) μ ν (d j) (e j) (c j) (p j + grid j x) (q j + grid j y))
      atTop (𝓝 (A x y))) :
    (∀ x y, 0 < x → 0 < y → σ * y * x ≤ A x y - A 0 0 + (M*x+M*y)) ∧
    ∃ τ, σ ≤ τ ∧ Rate A τ := by
  let f (j : ℕ) := anchored (P j) μ ν (p j) (q j) (d j - M*a j) (e j - M*a j)
  let F (x y : ℝ) := A x y - A 0 0 + (M*x+M*y)
  have hm (j x y : ℕ) : stringTension (P j) μ ν * y * x ≤ f j x y :=
    anchored_lower (hP j) (hβ j) hμν (hd j) (he j) x y
  have hb : SlopeBounds F σ := by
    refine scaled_bounds (f := f) ha hs hgrid (fun x y hx hy => ?_)
      (fun j x y => ?_) (fun j x x' y hxx => ?_) (fun j x y y' hyy => ?_)
    · have hk := ((hlm x y hx hy).sub hbase).add
        (((hgrid x hx).const_mul M).add ((hgrid y hy).const_mul M))
      apply hk.congr
      intro j
      simp only [renormalized, f, anchored, Nat.cast_add]
      ring
    · apply le_trans _ (hm j x y)
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hl j) (Nat.cast_nonneg y : (0 : ℝ) ≤ y))
        (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
      linarith only [h]
    · have h0 : 0 ≤ f j 0 y := by simpa using hm j 0 y
      exact quotient_cross (f := fun n => f j n y) h0
        (anchored_concave (hP j) (hβ j) hμν _ _ _ _ y) hxx
    · have h0 : 0 ≤ f j x 0 := by simpa using hm j x 0
      apply quotient_cross (f := f j x) h0 _ hyy
      intro n
      simp only [f, anchored_swap (P := P j) (μ := μ) (ν := ν)]
      exact anchored_concave (hP j) (hβ j) hμν.symm _ _ _ _ x n
  obtain ⟨τ,hτσ,hτ⟩ := ratio_limit hb
  exact ⟨hb.1, τ, hτσ, rate_affine (c := A 0 0) (u := M) (w := M) hτ⟩

/-- Floor sampling requires no commensurability of physical lengths. -/
theorem mesh_limit {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun j => a j * (⌊x / a j⌋₊ : ℝ)) atTop (𝓝 x) := by
  have h : Tendsto (fun j => x - a j) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun j => ?_) (fun j => ?_)
  · have hlt := (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one (x / a j))
    linarith
  · rw [mul_comm]
    exact (le_div_iff₀ (ha j)).mp (Nat.floor_le (div_pos hx (ha j)).le)

/-- Full physical coordinates with an arbitrary reference side length. -/
def PhysicalRate (A : ℝ → ℝ → ℝ) (r τ : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => A p.1 p.2 / (p.1 * p.2)) atTop (𝓝 τ) ∧
  ∃ V : ℝ → ℝ, (∀ x, r < x → Tendsto (fun y => A x y / y) atTop (𝓝 (V x))) ∧
    Tendsto (fun x => V x / x) atTop (𝓝 τ)

private theorem shift_one (r : ℝ) :
    Tendsto (fun t : ℝ => (t-r)/t) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => r / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [sub_div, div_self ht.ne']

private theorem shift_rate {r τ : ℝ} {A : ℝ → ℝ → ℝ}
    (h : Rate (fun x y => A (r+x) (r+y)) τ) : PhysicalRate A r τ := by
  obtain ⟨hj,V,hv,ht⟩ := h
  have hs : Tendsto (fun t : ℝ => t-r) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-r) tendsto_id
  have aux {f : ℝ → ℝ} {b : ℝ}
      (hf : Tendsto (fun t : ℝ => f (r+t) / t) atTop (𝓝 b)) :
      Tendsto (fun t : ℝ => f t / t) atTop (𝓝 b) := by
    have h' := (hf.comp hs).mul (shift_one r)
    rw [mul_one] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop r] with t ht'
    simp only [Function.comp_apply]
    rw [show r+(t-r) = t by ring, ← mul_div_assoc, div_mul_cancel₀ _ (sub_pos.mpr ht').ne']
  refine ⟨?_, fun x => V (x-r), fun x hx => ?_, ?_⟩
  · have h1 : Tendsto (fun p : ℝ × ℝ => p.1) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have h2 : Tendsto (fun p : ℝ × ℝ => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have hp : Tendsto (fun p : ℝ × ℝ => (p.1-r,p.2-r)) atTop atTop := by
      apply tendsto_atTop.2
      intro q
      filter_upwards [eventually_ge_atTop (q.1+r,q.2+r)] with p hq
      exact ⟨le_sub_iff_add_le.mpr hq.1, le_sub_iff_add_le.mpr hq.2⟩
    have hk := ((hj.comp hp).mul ((shift_one r).comp h1)).mul ((shift_one r).comp h2)
    rw [mul_one, mul_one] at hk
    apply hk.congr'
    filter_upwards [eventually_ge_atTop (r+1,r+1)] with p hpr
    have hx : 0 < p.1-r := sub_pos.mpr ((lt_add_one r).trans_le hpr.1)
    have hy : 0 < p.2-r := sub_pos.mpr ((lt_add_one r).trans_le hpr.2)
    simp only [Function.comp_apply]
    rw [show r+(p.1-r) = p.1 by ring, show r+(p.2-r) = p.2 by ring]
    rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, div_mul_cancel₀ _ (mul_pos hx hy).ne']
  · apply aux
    simpa only [show r+(x-r) = x by ring] using hv (x-r) (sub_pos.mpr hx)
  · apply aux (f := fun x => V (x-r))
    simpa using ht

/-- A physical continuum limit of the renormalized log of the actual loop.
The index is the cutoff. Both side lengths may be rounded arbitrarily. -/
def PhysicalLimit {N : ℕ} [NeZero N] (P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N))
    (μ ν : Fin 4) (a d e c : ℕ → ℝ) (r : ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, r ≤ x → r ≤ y → ∀ l t : ℕ → ℕ,
    Tendsto (fun j => a j * l j) atTop (𝓝 x) →
    Tendsto (fun j => a j * t j) atTop (𝓝 y) →
    Tendsto (fun j => renormalized (P j) μ ν (d j) (e j) (c j) (l j) (t j))
      atTop (𝓝 (A x y))

/-- Existence and a limsup comparison. The second conclusion says exactly
that every number strictly above the continuum rate eventually bounds
all rescaled lattice rates from above. No convergence or positive lower
bound of the latter is required as a hypothesis. -/
theorem physical_rate_dominates_lattice
    {N : ℕ} [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)} {β a d e c : ℕ → ℝ}
    {p q : ℕ → ℕ} {A : ℝ → ℝ → ℝ} {r M : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : Tendsto (fun j => a j * p j) atTop (𝓝 r))
    (hq : Tendsto (fun j => a j * q j) atTop (𝓝 r))
    (hd : ∀ j, d j - M*a j ≤ staticPotential (P j) μ ν (q j))
    (he : ∀ j, e j - M*a j ≤ staticPotential (P j) ν μ (p j))
    (hA : PhysicalLimit P μ ν a d e c r A) :
    ∃ τ, 0 ≤ τ ∧ PhysicalRate A r τ ∧
    ∀ b : ℝ, τ < b → ∀ᶠ j in atTop, stringTension (P j) μ ν / a j ^ 2 < b := by
  let grid (j : ℕ) (x : ℝ) := ⌊x / a j⌋₊
  let F (x y : ℝ) := A (r+x) (r+y)
  have hg (x : ℝ) (hx : 0 < x) : Tendsto (fun j => a j * grid j x) atTop (𝓝 x) :=
    mesh_limit ha hz x hx
  have h0 : Tendsto (fun j => renormalized (P j) μ ν (d j) (e j) (c j) (p j) (q j))
        atTop (𝓝 (F 0 0)) := by
    simpa [F] using hA r r le_rfl le_rfl p q hp hq
  have hlm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Tendsto (fun j =>
        renormalized (P j) μ ν (d j) (e j) (c j) (p j + grid j x) (q j + grid j y))
        atTop (𝓝 (F x y)) := by
    apply hA _ _ (le_add_of_nonneg_right hx.le) (le_add_of_nonneg_right hy.le)
    · simpa only [Nat.cast_add, mul_add] using hp.add (hg x hx)
    · simpa only [Nat.cast_add, mul_add] using hq.add (hg y hy)
  have hl (j : ℕ) : (0 : ℝ) * a j ^ 2 ≤ stringTension (P j) μ ν := by
    rw [zero_mul]
    exact (stringTension_mem_Icc (hP j) (hβ j) hμν).1
  obtain ⟨_,τ,hτ,hF⟩ := wilson_renormalized_rate (s := fun _ => 0) (A := F)
    hμν hP hβ ha hg hl tendsto_const_nhds hd he h0 hlm
  refine ⟨τ,hτ,shift_rate hF,fun b hb => ?_⟩
  let B (x : ℝ) := F x x - F 0 0 + (M*x+M*x)
  have hlim : Tendsto (fun x => B x / (x*x)) atTop (𝓝 τ) := by
    have hm : Tendsto (fun x : ℝ => M / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hc : Tendsto (fun x : ℝ => F 0 0 / (x*x)) atTop (𝓝 0) := by
      simp only [← div_div]
      exact (tendsto_const_nhds.div_atTop tendsto_id).div_atTop tendsto_id
    have hh := ((hF.1.comp tendsto_atTop_diagonal).sub hc).add (hm.add hm)
    rw [sub_zero, zero_add, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [B, Function.comp_apply]
    field_simp
  obtain ⟨x,hx,hxb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually_lt tendsto_const_nhds hb)).exists
  have hb' := (div_lt_iff₀ (mul_pos hx hx)).mp hxb
  have hbnd := (hlm x x hx hx).sub h0
  have hM := (hg x hx).const_mul M
  have hlt := (hbnd.add (hM.add hM)).eventually_lt
    (((hg x hx).mul (hg x hx)).const_mul b) hb'
  filter_upwards [hlt] with j hj
  let n := grid j x
  have hu := anchored_lower (hP j) (hβ j) hμν (hd j) (he j) n n
  have hlt' : stringTension (P j) μ ν * n * n < b * (a j * n * (a j * n)) := by
    apply lt_of_le_of_lt hu
    simp only [renormalized, Nat.cast_add] at hj
    unfold anchored n
    linarith only [hj]
  apply (div_lt_iff₀ (pow_pos (ha j) 2)).mpr
  by_contra! hge
  have hh := mul_le_mul_of_nonneg_right hge (sq_nonneg (n : ℝ))
  linarith only [hh, hlt']

section Electric

open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

/-- The same growing even boxes must be used for the sector test and for
the state whose contractible rectangles enter the limit. -/
def AlongBoxes (β : ℝ) (P : ProbabilityMeasure (InfiniteGaugeConfig 2))
    (L : ℕ → Fin 4 → ℕ) [∀ n i, NeZero (L n i)] : Prop :=
  (∀ n i, Even (L n i)) ∧ (∀ i, Tendsto (fun n => L n i) atTop atTop) ∧
    Tendsto (fun n => wilsonPeriodicProbMeasure 2 (L n) β) atTop (𝓝 P)

variable {P : ProbabilityMeasure (InfiniteGaugeConfig 2)}
    {d : Fin 4} {β : ℝ} {L : ℕ → Fin 4 → ℕ} [hpos : ∀ n i, NeZero (L n i)]

theorem AlongBoxes.state (h : AlongBoxes β P L) : IsEvenPeriodicLimit 2 β P :=
  ⟨L,hpos,h⟩

theorem AlongBoxes.loop (h : AlongBoxes β P L) (d : Fin 4) (a b : ℕ) :
    Tendsto (fun n => rectangleMean β (periodicLiftSite (L n) 0) d 0 a b)
      atTop (𝓝 (wilsonLoopMean P 0 d 0 a b)) := by
  have hc : Continuous fun ω : InfiniteGaugeConfig 2 =>
      (rectangleHolonomyZ4 ω 0 d 0 a b).1.trace.re / (2 : ℝ) :=
    (Complex.continuous_re.comp
      (continuous_trace_rectangleHolonomyZ4 0 d 0 a b)).div_const 2
  unfold wilsonLoopMean
  rw [Nat.cast_ofNat]
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.2.2)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)).congr fun n => ?_
  refine (integral_wilsonPeriodicProbMeasure β hc).trans ?_
  simp only [rectangleMean, SU2WilsonBessel.halfTrace, rectangleHolonomyZ4_periodicLiftConfig]

private theorem power_flux {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)]
    (hd : d ≠ 0) (he : ∀ i, Even (Q i)) (hβ : 0 ≤ β) (z : Site4D Q)
    (a b : ℕ) (ha : 2*a ≤ Q d) (hb : 2*b ≤ Q 0) :
    |rectangleMean β z d 0 a b| ^ (Q d * Q 0) ≤
      (4 : ℝ)^(a * Q 0) * (4 * electricFlux (L := Q) β d 0)^(a*b) := by
  obtain ⟨i, hi⟩ := he d
  obtain ⟨j, hj⟩ := he 0
  rw [← two_mul] at hi hj
  have h := wilsonRectangle_electricFlux hd hi hj hβ z a b (by omega) (by omega)
  rw [← hi, ← hj] at h
  exact h

/-- Strict positivity here follows from the fixed plaquette, not from a
prior nondegeneracy assumption on the twisted partition function. -/
theorem AlongBoxes.electric_pos (h : AlongBoxes β P L) (hβ : 0 < β) (hd : d ≠ 0) :
    ∀ᶠ n in atTop, 0 < electricFlux (L := L n) β d 0 := by
  have h1 := (h.loop d 1 1).eventually_const_lt (wilsonLoopMean_pos h.state hβ 0 hd 1 1)
  filter_upwards [h1,(h.2.1 d).eventually_ge_atTop 2,
    (h.2.1 0).eventually_ge_atTop 2] with n hn hl hr
  have hf := power_flux hd (h.1 n) hβ.le (periodicLiftSite (L n) 0) 1 1 hl hr
  simp only [one_mul, pow_one, abs_of_pos hn] at hf
  have ht := (pow_pos hn (L n d * L n 0)).trans_le hf
  have hp : 0 < (4 : ℝ)^(L n 0) := by positivity
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ht hp.le) (by norm_num)

/-- Scalar part of the rectangle comparison. If the electric sector were
smaller than exp(-s m n), a fixed positive rectangle would have to lie on
the indicated side of the logarithmic inequality. -/
private theorem flux_cost {m n i j : ℕ} {w f s : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hf : 0 < f) (hs : f ≤ Real.exp (-(s * (m*n))))
    (h : |w|^(m*n) ≤ (4:ℝ)^(i*n)*(4*f)^(i*j)) :
    (m : ℝ) * (Real.log w + s * (i*j)) ≤ Real.log 4 * (i + i*j) := by
  rw [abs_of_pos hw] at h
  have h4 : 0 < (4:ℝ) := by norm_num
  have hx := Real.log_le_log (pow_pos hw (m*n)) h
  rw [Real.log_mul (pow_pos h4 _).ne' (pow_pos (mul_pos h4 hf) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul h4.ne' hf.ne'] at hx
  push_cast at hx
  have hq := Real.log_le_log hf hs
  rw [Real.log_exp] at hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hn')
  have ht := mul_le_mul_of_nonneg_left hq
    (mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (Nat.cast_nonneg j))
  have htn := mul_le_mul_of_nonneg_left hn'
    (show 0 ≤ Real.log 4 * (i : ℝ) * j by positivity)
  linarith only [hx, ht, htn]

/-- At fixed lattice spacing the limsup of the finite-torus odd electric
cost per winding area is bounded by the infinite-state string tension.
The rectangles are fixed while the tori grow. -/
theorem AlongBoxes.flux_rate (h : AlongBoxes β P L) (hβ : 0 < β) (hd : d ≠ 0)
    {s : ℝ} (hs : stringTension P d 0 < s) :
    ∀ᶠ n in atTop, Real.exp (-(s * ((L n d : ℝ) * L n 0))) <
      electricFlux (L := L n) β d 0 := by
  have htest := (tendsto_stringTension h.state hβ hd 0).eventually_lt_const hs
  obtain ⟨⟨i,j⟩,hij,hr⟩ :=
    ((eventually_ge_atTop ((1,1) : ℕ × ℕ)).and htest).exists
  have hi : (0 : ℝ) < i := by exact_mod_cast (show 1 ≤ i from hij.1)
  have hj : (0 : ℝ) < j := by exact_mod_cast (show 1 ≤ j from hij.2)
  have hl : 0 < Real.log (wilsonLoopMean P 0 d 0 i j) + s*(i*j) := by
    have hk : -Real.log (wilsonLoopMean P 0 d 0 i j) < s * (i*j) :=
      (div_lt_iff₀ (mul_pos hi hj)).mp hr
    linarith only [hk]
  let C : ℝ := Real.log 4 * (i + i*j)
  have hz : Tendsto (fun n => C / L n d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (h.2.1 d))
  have hw := h.loop d i j
  have hp := wilsonLoopMean_pos h.state hβ 0 hd i j
  have ht := hz.eventually_lt ((hw.log hp.ne').add_const (s * (i*j))) hl
  filter_upwards [ht,hw.eventually_const_lt hp,h.electric_pos hβ hd,
    (h.2.1 d).eventually_ge_atTop (2*i), (h.2.1 0).eventually_ge_atTop (2*j)]
    with n hn hnw hnf hni hnj
  have hn' : (0 : ℝ) < L n d := by exact_mod_cast NeZero.pos (L n d)
  have hgt := (div_lt_iff₀ hn').mp hn
  rw [mul_comm] at hgt
  by_contra! hle
  exact (flux_cost (NeZero.pos (L n 0)) hnw hnf hle
    (power_flux hd (h.1 n) hβ.le (periodicLiftSite (L n) 0) i j hni hnj)).not_gt hgt

end Electric

open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

/-- The continuum coefficient dominates the two successive limsup
electric rates in physical units. The inner limit varies the tori at one
cutoff and only the outer limit varies the cutoff. -/
theorem physical_rate_dominates_electric
    {μ : Fin 4} (hμ : μ ≠ 0)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig 2)} {β a d e c : ℕ → ℝ}
    {p q : ℕ → ℕ} {A : ℝ → ℝ → ℝ} {r M : ℝ}
    {L : ℕ → ℕ → Fin 4 → ℕ} [∀ j n i, NeZero (L j n i)]
    (hL : ∀ j, AlongBoxes (β j) (P j) (L j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : Tendsto (fun j => a j * p j) atTop (𝓝 r))
    (hq : Tendsto (fun j => a j * q j) atTop (𝓝 r))
    (hd : ∀ j, d j - M*a j ≤ staticPotential (P j) μ 0 (q j))
    (he : ∀ j, e j - M*a j ≤ staticPotential (P j) 0 μ (p j))
    (hA : PhysicalLimit P μ 0 a d e c r A) :
    ∃ τ, 0 ≤ τ ∧ PhysicalRate A r τ ∧
    ∀ b : ℝ, τ < b → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      Real.exp (-(b * a j ^ 2 * ((L j n μ : ℝ) * L j n 0))) <
        electricFlux (L := L j n) (β j) μ 0 := by
  obtain ⟨τ,hτ,hR,hst⟩ := physical_rate_dominates_lattice hμ
    (fun j => (hL j).state) hβ ha hz hp hq hd he hA
  refine ⟨τ,hτ,hR,fun b hb => ?_⟩
  filter_upwards [hst b hb] with j hj
  exact (hL j).flux_rate (hβ j) hμ ((div_lt_iff₀ (pow_pos (ha j) 2)).mp hj)

/-- A two-subsequence sufficient condition for a strictly positive physical
area law. No uniform bound away from the selected pairs of subsequences
or uniform convergence over a class of rectangles occurs in this criterion. -/
theorem area_law_of_frequent_flux
    {μ : Fin 4} (hμ : μ ≠ 0)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig 2)} {β a d e c : ℕ → ℝ}
    {p q : ℕ → ℕ} {A : ℝ → ℝ → ℝ} {r M : ℝ}
    {L : ℕ → ℕ → Fin 4 → ℕ} [∀ j n i, NeZero (L j n i)]
    (hL : ∀ j, AlongBoxes (β j) (P j) (L j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : Tendsto (fun j => a j * p j) atTop (𝓝 r))
    (hq : Tendsto (fun j => a j * q j) atTop (𝓝 r))
    (hd : ∀ j, d j - M*a j ≤ staticPotential (P j) μ 0 (q j))
    (he : ∀ j, e j - M*a j ≤ staticPotential (P j) 0 μ (p j))
    (hA : PhysicalLimit P μ 0 a d e c r A)
    {s : ℝ} (hs : 0 < s)
    (hflux : ∃ᶠ j in atTop, ∃ᶠ n in atTop, electricFlux (L := L j n) (β j) μ 0 ≤
        Real.exp (-(s * a j ^ 2 * ((L j n μ : ℝ) * L j n 0)))) :
    ∃ τ, 0 < τ ∧ s ≤ τ ∧ PhysicalRate A r τ := by
  obtain ⟨τ,_,hR,hf⟩ :=
    physical_rate_dominates_electric hμ hL hβ ha hz hp hq hd he hA
  have hu : s ≤ τ := by
    by_contra! ht
    obtain ⟨j,hj,hj'⟩ := (hflux.and_eventually (hf s ht)).exists
    obtain ⟨n,hn,hn'⟩ := (hj.and_eventually hj').exists
    exact hn'.not_ge hn
  exact ⟨τ,hs.trans_le hu,hu,hR⟩

/-! ## Compactness from the cost of doubling one square -/

/-- Line counterterms are the asymptotic slopes at the reference width.
The remaining additive constant makes the reference square have cost zero.
The variables of this function are the two extra lengths. -/
def referenceCost {N : ℕ} [NeZero N] (P : ProbabilityMeasure (InfiniteGaugeConfig N))
    (μ ν : Fin 4) (p : ℕ) : ℕ → ℕ → ℝ :=
  anchored P μ ν p p (staticPotential P μ ν p) (staticPotential P ν μ p)

/-- The single number used in the compactness test. -/
def doublingCost {N : ℕ} [NeZero N] (P : ProbabilityMeasure (InfiniteGaugeConfig N))
    (μ ν : Fin 4) (p : ℕ) : ℝ := referenceCost P μ ν p p p

private theorem monotone_of_concave {u : ℕ → ℝ} (h : ∀ i, 0 ≤ u i)
    (hc : ∀ i, u i + u (i+2) ≤ 2 * u (i+1)) : Monotone u := by
  have ha : Antitone (fun j : ℕ => u (j+1) - u j) := by
    apply antitone_nat_of_succ_le
    intro j
    linarith [hc j]
  apply monotone_nat_of_le_succ
  intro j
  by_contra! hx
  have hk (k : ℕ) : u (j+k) ≤ u j + (u (j+1)-u j) * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hu : u (j+k+1) - u (j+k) ≤ u (j+1)-u j := ha (Nat.le_add_right _ _)
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith only [ih,hu]
  obtain ⟨k,hk'⟩ := exists_nat_gt (u j / (u j - u (j+1)))
  have hl := (div_lt_iff₀ (sub_pos.mpr hx)).mp hk'
  linarith only [hl,hk k,h (j+k)]

private structure Shape (f : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  first : ∀ j i, f i j + f (i+2) j ≤ 2 * f (i+1) j
  second : ∀ i j, f i j + f i (j+2) ≤ 2 * f i (j+1)

private theorem reference_shape {N : ℕ} [NeZero N] {P : ProbabilityMeasure (InfiniteGaugeConfig N)}
    {μ ν : Fin 4} {β : ℝ} (hP : IsEvenPeriodicLimit N β P)
    (hβ : 0 < β) (hμν : μ ≠ ν) (p : ℕ) : Shape (referenceCost P μ ν p) := by
  constructor
  · intro i j
    have hs := (stringTension_mem_Icc hP hβ hμν).1
    exact le_trans (by positivity) (anchored_lower hP hβ hμν
      (le_refl (staticPotential P μ ν p)) (le_refl (staticPotential P ν μ p)) i j)
  · exact anchored_concave hP hβ hμν _ _ _ _
  · intro i j
    simp only [referenceCost, anchored_swap (P := P) (μ := μ) (ν := ν)]
    exact anchored_concave hP hβ hμν.symm _ _ _ _ i j

private theorem Shape.mono {f : ℕ → ℕ → ℝ} (h : Shape f)
    {i i' k k' : ℕ} (hi : i ≤ i') (hk : k ≤ k') : f i k ≤ f i' k' :=
  (monotone_of_concave (u := fun n => f n k) (fun n => h.nonneg n k) (h.first k) hi).trans
    (monotone_of_concave (h.nonneg i') (h.second i') hk)

private theorem Shape.cross {f : ℕ → ℕ → ℝ} (h : Shape f)
    {i i' k k' : ℕ} (hi : i ≤ i') (hk : k ≤ k') :
    f i' k' * ((i : ℝ) * k) ≤ f i k * ((i' : ℝ) * k') := by
  have h1 := quotient_cross (f := fun n => f n k') (h.nonneg 0 k') (h.first k') hi
  have h2 := quotient_cross (f := f i) (h.nonneg i 0) (h.second i) hk
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg i' : (0 : ℝ) ≤ i')]

private structure Growth (f : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ i k, 0 ≤ f i k
  mono : ∀ {i i' k k'}, i ≤ i' → k ≤ k' → f i k ≤ f i' k'
  cross : ∀ {i i' k k'}, i ≤ i' → k ≤ k' →
    f i' k' * ((i : ℝ) * k) ≤ f i k * ((i' : ℝ) * k')

private theorem Shape.growth {f : ℕ → ℕ → ℝ} (h : Shape f) : Growth f :=
  ⟨h.nonneg, h.mono, h.cross⟩

private theorem Growth.control {f : ℕ → ℕ → ℝ} (h : Growth f)
    {p : ℕ} {a C : ℝ} (hp : a * p = 1) (hC : f p p ≤ C)
    (i k : ℕ) : f i k ≤ C * ((1 + a * i) * (1 + a * k)) := by
  have hh : f i k ≤ f (p+i) (p+k) := h.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have hu := h.cross (Nat.le_add_right p i) (Nat.le_add_right p k)
  have hp' := mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_right hC (by positivity))) (sq_nonneg a)
  push_cast at hp'
  apply hh.trans
  calc
    _ = (f (p+i) (p+k) * ((p : ℝ)*p)) * a^2 := by
       calc
         _ = f (p+i) (p+k) * (a * p)^2 := by rw [hp]; ring
         _ = _ := by ring
    _ ≤ _ := hp'
    _ = _ := by rw [←hp]; ring

private abbrev TestSide := {q : ℚ // 0 < q}

private def side (q : TestSide) : ℝ := q.val

private theorem side_pos (q : TestSide) : 0 < side q := Rat.cast_pos.mpr q.property

private def stepIndex (a : ℝ) (q : TestSide) : ℕ := ⌊side q / a⌋₊

private theorem side_below {x A B : ℝ} (hx : 0 < x) (hB : 0 < B) (hA : A < B * x) :
    ∃ u : TestSide, side u < x ∧ A < B * side u := by
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn
    (max_lt hx ((div_lt_iff₀ hB).mpr (by rwa [mul_comm])))
  obtain ⟨hq0,hq'⟩ := max_lt_iff.mp hq
  refine ⟨⟨q,Rat.cast_pos.mp hq0⟩,hqx,?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hB).mp hq'

private theorem select_tests {f : ℕ → ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    {p : ℕ → ℕ} {C : ℝ} (h : ∀ j, Growth (f j)) (ha : ∀ j, 0 < a j)
    (hp : ∀ j, a j * p j = 1) (hC : ∀ j, f j (p j) (p j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : TestSide × TestSide → ℝ), StrictMono φ ∧
    (∀ q, 0 ≤ g q ∧ g q ≤ C * ((1 + side q.1) * (1 + side q.2))) ∧
    ∀ q : TestSide × TestSide,
      Tendsto (fun j => f (φ j) (stepIndex (a (φ j)) q.1) (stepIndex (a (φ j)) q.2))
        atTop (𝓝 (g q)) := by
  let B (q : TestSide × TestSide) := C * ((1 + side q.1) * (1 + side q.2))
  let z (j : ℕ) (q : TestSide × TestSide) :=
    f j (stepIndex (a j) q.1) (stepIndex (a j) q.2)
  have hbound (j : ℕ) (q : TestSide) : a j * stepIndex (a j) q ≤ side q := by
    rw [mul_comm]
    exact (le_div_iff₀ (ha j)).mp (Nat.floor_le (div_pos (side_pos q) (ha j)).le)
  have hc : 0 ≤ C := ((h 0).nonneg _ _).trans (hC 0)
  have hmem (j : ℕ) : z j ∈ Set.univ.pi (fun q => Set.Icc 0 (B q)) := by
    intro q _
    have hge := (ha j).le
    refine ⟨(h j).nonneg _ _,((h j).control (hp j) (hC j) _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (add_le_add_right (hbound j q.1) _) (add_le_add_right (hbound j q.2) _)
        (by positivity) (add_nonneg zero_le_one (side_pos _).le)) hc
  have hs : IsCompact (Set.univ.pi (fun q => Set.Icc 0 (B q))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g,hg,φ,hφ,ht⟩ := hs.isSeqCompact hmem
  exact ⟨φ,g,hφ,fun q => hg q (Set.mem_univ q), tendsto_pi_nhds.mp ht⟩

private theorem smaller_mesh {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hz : Tendsto a atTop (𝓝 0)) {x : ℝ} {l : ℕ → ℕ}
    (hl : Tendsto (fun j => a j * l j) atTop (𝓝 x))
    {u : TestSide} (hu : side u < x) :
    ∀ᶠ j in atTop, stepIndex (a j) u ≤ l j := by
  filter_upwards [(mesh_limit ha hz (side u) (side_pos u)).eventually_lt hl hu] with j hj
  exact Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (ha j))

private theorem scaled_cross {f : ℕ → ℕ → ℝ} (h : Growth f) (a : ℝ)
    {i l j t : ℕ} (hi : i ≤ l) (hj : j ≤ t) :
    f l t * ((a*i)*(a*j)) ≤ f i j * ((a*l)*(a*t)) := by
  linarith only [mul_le_mul_of_nonneg_right (h.cross hi hj) (sq_nonneg a)]

private theorem extend_tests {f : ℕ → ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    {g : TestSide × TestSide → ℝ} {C : ℝ}
    (h : ∀ j, Growth (f j)) (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hC : 0 ≤ C)
    (hg : ∀ q, 0 ≤ g q ∧ g q ≤ C * ((1 + side q.1) * (1 + side q.2)))
    (ht : ∀ q : TestSide × TestSide,
      Tendsto (fun j => f j (stepIndex (a j) q.1) (stepIndex (a j) q.2))
        atTop (𝓝 (g q))) :
    ∃ A : ℝ → ℝ → ℝ, ∀ x y, 0 < x → 0 < y → ∀ l t : ℕ → ℕ,
      Tendsto (fun j => a j * l j) atTop (𝓝 x) →
      Tendsto (fun j => a j * t j) atTop (𝓝 y) →
      Tendsto (fun j => f j (l j) (t j)) atTop (𝓝 (A x y)) := by
  let values (x y : ℝ) : Set ℝ :=
    {z | ∃ u v : TestSide, side u < x ∧ side v < y ∧ g (u,v) = z}
  refine ⟨fun x y => sSup (values x y), ?_⟩
  intro x y hx hy l t hl ht'
  have hb : BddAbove (values x y) := by
    refine ⟨C * ((1+x)*(1+y)), ?_⟩
    rintro z ⟨u,v,hu,hv,rfl⟩
    apply (hg (u,v)).2.trans
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (add_le_add_right hu.le _) (add_le_add_right hv.le _)
        (add_nonneg zero_le_one (side_pos v).le) (by positivity)) hC
  have hne : (values x y).Nonempty := by
    obtain ⟨u,hu,_⟩ := side_below hx zero_lt_one (by simpa using hx : (0:ℝ)<1*x)
    obtain ⟨v,hv,_⟩ := side_below hy zero_lt_one (by simpa using hy : (0:ℝ)<1*y)
    exact ⟨_,u,v,hu,hv,rfl⟩
  let F := sSup (values x y)
  have h0 : 0 ≤ F := by
    obtain ⟨z,hz'⟩ := hne
    have hlz := le_csSup hb hz'
    obtain ⟨u,v,_,_,rfl⟩ := hz'
    exact (hg (u,v)).1.trans hlz
  apply tendsto_order.mpr
  constructor
  · intro b hlt
    obtain ⟨z,⟨u,v,hu,hv,rfl⟩,hlz⟩ := exists_lt_of_lt_csSup hne hlt
    filter_upwards [smaller_mesh ha hz hl hu,smaller_mesh ha hz ht' hv,
      (ht (u,v)).eventually_const_lt hlz] with j hju hjv hj
    exact hj.trans_le ((h j).mono hju hjv)
  · intro b hgt
    have hb0 := h0.trans_lt hgt
    have hprod : F * (x*y) < b*y*x := by
      rw [show b*y*x = b*(x*y) by ring]
      exact mul_lt_mul_of_pos_right hgt (mul_pos hx hy)
    obtain ⟨u,hu,hux⟩ := side_below hx (mul_pos hb0 hy) hprod
    rw [show b * y * side u = b * side u * y by ring] at hux
    obtain ⟨v,hv,hvy⟩ := side_below hy (mul_pos hb0 (side_pos u)) hux
    have hv' : g (u,v) ≤ F := le_csSup hb ⟨u,v,hu,hv,rfl⟩
    have hmid : g (u,v) * (x*y) < b * (side u * side v) := by
      rw [← mul_assoc b]
      exact (mul_le_mul_of_nonneg_right hv' (mul_pos hx hy).le).trans_lt hvy
    have hru := mesh_limit ha hz (side u) (side_pos u)
    have hrv := mesh_limit ha hz (side v) (side_pos v)
    have hu' := (hru.mul hrv).eventually_const_lt (mul_pos (side_pos u) (side_pos v))
    have hlt := ((ht (u,v)).mul (hl.mul ht')).eventually_lt
      ((hru.mul hrv).const_mul b) hmid
    filter_upwards [smaller_mesh ha hz hl hu, smaller_mesh ha hz ht' hv,hu',hlt]
      with j hju hjv hjpos hjlt
    apply lt_of_mul_lt_mul_right _ hjpos.le
    exact (scaled_cross (h j) (a j) hju hjv).trans_lt hjlt

/-- The subtraction has one constant and a term linear in each side.
At the reference square itself the value is exactly zero. -/
def referenceRenormalized {N : ℕ} [NeZero N] (P : ProbabilityMeasure (InfiniteGaugeConfig N))
    (μ ν : Fin 4) (p l t : ℕ) : ℝ :=
  cost P μ ν l t - cost P μ ν p p - staticPotential P μ ν p * ((l:ℝ)-p)
     - staticPotential P ν μ p * ((t:ℝ)-p)

/-- All physical rectangles with both sides strictly beyond the unit
reference length. Convergence must hold for every rounding of both sides. -/
def ReferenceLimit {N : ℕ} [NeZero N] (P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N))
    (μ ν : Fin 4) (a : ℕ → ℝ) (p : ℕ → ℕ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, 1 < x → 1 < y → ∀ l t : ℕ → ℕ,
    Tendsto (fun j => a j * l j) atTop (𝓝 x) →
    Tendsto (fun j => a j * t j) atTop (𝓝 y) →
    Tendsto (fun j => referenceRenormalized (P j) μ ν (p j) (l j) (t j))
      atTop (𝓝 (A x y))

private theorem remove_reference_length {a : ℕ → ℝ} {p l : ℕ → ℕ}
    (ha : ∀ j, 0 < a j) (hp : ∀ j, a j * p j = 1)
    {x : ℝ} (hx : 1 < x)
    (hl : Tendsto (fun j => a j * l j) atTop (𝓝 x)) :
    (∀ᶠ j in atTop, p j ≤ l j) ∧
    Tendsto (fun j => a j * ((l j - p j : ℕ):ℝ)) atTop (𝓝 (x-1)) := by
  have ht : ∀ᶠ j in atTop, p j ≤ l j := by
    filter_upwards [hl.eventually_const_lt hx] with j hj
    rw [← hp j] at hj
    exact Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (ha j))
  refine ⟨ht,(hl.sub_const 1).congr' ?_⟩
  filter_upwards [ht] with j hj
  rw [Nat.cast_sub hj, mul_sub, hp]

private theorem rate_bound_one {F : ℝ → ℝ → ℝ} {s τ : ℝ} (hb : SlopeBounds F s)
    (hr : Rate F τ) : τ ≤ F 1 1 := by
  apply le_of_tendsto hr.1
  filter_upwards [eventually_ge_atTop ((1,1) : ℝ × ℝ)] with z h
  have hx : 0 < z.1 := zero_lt_one.trans_le h.1
  have hy : 0 < z.2 := zero_lt_one.trans_le h.2
  rw [div_le_iff₀ (mul_pos hx hy)]
  have h1 := hb.2.1 1 z.1 z.2 zero_lt_one h.1 hy
  have h2 := hb.2.2 1 1 z.2 zero_lt_one zero_lt_one h.2
  linarith only [h1,mul_le_mul_of_nonneg_right h2 hx.le]

/-- One upper test on the doubled reference square yields a common
subsequence for the renormalized means of all larger rectangles.
Taking s = 0 always gives the nonnegative rate. A rescaled lower bound s
is inherited by the continuum-first coefficient. -/
theorem compactness_of_doubling
    {N : ℕ} [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)} {β a : ℕ → ℝ}
    {p : ℕ → ℕ} {s C : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1)
    (hC : ∀ j, doublingCost (P j) μ ν (p j) ≤ C)
    (hl : ∀ j, s * a j ^ 2 ≤ stringTension (P j) μ ν) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      ReferenceLimit (P ∘ φ) μ ν (a ∘ φ) (p ∘ φ) A ∧
      s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 1 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  let f (j : ℕ) := referenceCost (P j) μ ν (p j)
  have hf (j : ℕ) : Shape (f j) := reference_shape (hP j) (hβ j) hμν (p j)
  have hC' : 0 ≤ C := ((hf 0).nonneg (p 0) (p 0)).trans (hC 0)
  obtain ⟨φ,g,hφ,hg,ht⟩ := select_tests (fun j => (hf j).growth) ha hp hC
  let a' := a ∘ φ
  have ha' (j : ℕ) : 0 < a' j := ha _
  have hz' : Tendsto a' atTop (𝓝 0) := hz.comp hφ.tendsto_atTop
  have hp' (j : ℕ) : a' j * p (φ j) = 1 := hp _
  obtain ⟨F,hF⟩ := extend_tests (f := f ∘ φ) (fun j => (hf (φ j)).growth)
    ha' hz' hC' hg ht
  let grid (j : ℕ) (x : ℝ) := ⌊x/a' j⌋₊
  have hgrid (x : ℝ) (hx : 0 < x) :
      Tendsto (fun j => a' j * grid j x) atTop (𝓝 x) := mesh_limit ha' hz' x hx
  have hB : SlopeBounds F s := by
    apply scaled_bounds (f := f ∘ φ) ha' (tendsto_const_nhds (x := s)) hgrid
    · exact fun x y hx hy => hF x y hx hy _ _ (hgrid x hx) (hgrid y hy)
    · intro j x y
      have hv := anchored_lower (hP (φ j)) (hβ (φ j)) hμν
        (le_refl (staticPotential (P (φ j)) μ ν (p (φ j))))
        (le_refl (staticPotential (P (φ j)) ν μ (p (φ j)))) x y
      apply le_trans _ hv
      have hs : s * a' j ^ 2 ≤ stringTension (P (φ j)) μ ν := hl _
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg y : (0 : ℝ) ≤ y))
        (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
    · intro j x x' y hxx
      exact quotient_cross (f := fun i => f (φ j) i y) ((hf _).nonneg 0 y)
        ((hf _).first y) hxx
    · intro j x y y' hyy
      exact quotient_cross (f := f (φ j) x) ((hf _).nonneg x 0) ((hf _).second x) hyy
  obtain ⟨τ,hτ,hr⟩ := ratio_limit hB
  have h1 : Tendsto (fun j => a' j * p (φ j)) atTop (𝓝 1) := by
    simp only [hp']
    exact tendsto_const_nhds
  have htau : τ ≤ C := (rate_bound_one hB hr).trans
    (le_of_tendsto (hF 1 1 zero_lt_one zero_lt_one _ _ h1 h1)
      (Eventually.of_forall fun j => hC (φ j)))
  let A (x y : ℝ) := F (x-1) (y-1)
  refine ⟨φ,A,τ,hφ,?_,hτ,htau,?_,?_⟩
  · intro x y hx hy l t hl' ht'
    obtain ⟨hl0,hl1⟩ := remove_reference_length ha' hp' hx hl'
    obtain ⟨ht0,ht1⟩ := remove_reference_length ha' hp' hy ht'
    apply (hF (x-1) (y-1) (sub_pos.mpr hx) (sub_pos.mpr hy) _ _ hl1 ht1).congr'
    filter_upwards [hl0,ht0] with j hj hk
    simp only [Function.comp_apply, f, referenceCost, anchored, Nat.add_sub_of_le hj,
      Nat.add_sub_of_le hk, Nat.cast_sub hj, Nat.cast_sub hk, referenceRenormalized]
  · apply shift_rate
    simpa [A] using hr
  · intro x y hx hy
    rw [mul_right_comm]
    exact hB.1 _ _ (sub_pos.mpr hx) (sub_pos.mpr hy)

/-- The SU(2) version needs no hypothesized continuum family or convergence
of the static potentials. At each selected cutoff use the bound on one
doubled square and arbitrarily late successes of the electric test. -/
theorem compact_area_law_of_flux
    {μ : Fin 4} (hμ : μ ≠ 0)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig 2)} {β a : ℕ → ℝ}
    {p : ℕ → ℕ} {s C : ℝ}
    {L : ℕ → ℕ → Fin 4 → ℕ} [∀ j n i, NeZero (L j n i)]
    (hL : ∀ j, AlongBoxes (β j) (P j) (L j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hs : 0 < s)
    (hC : ∀ j, doublingCost (P j) μ 0 (p j) ≤ C)
    (hflux : ∀ j, ∃ᶠ n in atTop, electricFlux (L := L j n) (β j) μ 0 ≤
        Real.exp (-(s * a j ^ 2 * ((L j n μ : ℝ) * L j n 0)))) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      ReferenceLimit (P ∘ φ) μ 0 (a ∘ φ) (p ∘ φ) A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 1 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  have hl (j : ℕ) : s * a j ^ 2 ≤ stringTension (P j) μ 0 := by
    by_contra! ht
    obtain ⟨n,hn,hn'⟩ := ((hflux j).and_eventually ((hL j).flux_rate (hβ j) hμ ht)).exists
    exact hn'.not_ge hn
  obtain ⟨φ,A,τ,hφ,hA,hτ,hr⟩ :=
    compactness_of_doubling hμ (fun j => (hL j).state) hβ ha hz hp hC hl
  exact ⟨φ,A,τ,hφ,hA,hs.trans_le hτ,hτ,hr⟩


/-! ## A criterion using five Wilson means, all at finite side lengths -/

/-- Chord inequalities are used only on the indicated finite interval. -/
private def Chords (L : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ L →
    u i * ((k:ℝ)-j) + u k * ((j:ℝ)-i) ≤ u j * ((k:ℝ)-i)

private theorem chords_of_local {L : ℕ} {u : ℕ → ℝ}
    (h : ∀ i, i+2 ≤ L → u i + u (i+2) ≤ 2 * u (i+1)) : Chords L u := by
  let v (l : ℕ) := u (l+1) - u l
  have hv (x y : ℕ) (hxy : x ≤ y) (hy : y+1 ≤ L) : v y ≤ v x := by
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ y hxy ih =>
      apply le_trans _ (ih (by omega))
      unfold v
      linarith only [h y hy]
  intro i j k hij hjk hk
  rcases hjk.eq_or_lt with rfl | hjk
  · simp
  have hleft (l : ℕ) (hi : i ≤ l) (hl : l ≤ j) :
      ((l:ℝ)-i) * v j ≤ u l - u i := by
    induction l, hi using Nat.le_induction with
    | base => simp
    | succ l hi ih =>
      have hd : v j ≤ u (l+1) - u l := hv l j (by omega) (by omega)
      rw [Nat.cast_succ]
      linarith only [hd,ih (by omega)]
  have hright (l : ℕ) (hj : j ≤ l) (hl : l ≤ k) :
      u l - u j ≤ ((l:ℝ)-j) * v j := by
    induction l, hj using Nat.le_induction with
    | base => simp
    | succ l hj ih =>
      have hd : u (l+1) - u l ≤ v j := hv j l hj (by omega)
      rw [Nat.cast_succ]
      linarith only [hd,ih (by omega)]
  have h1 := mul_le_mul_of_nonneg_right (hleft j hij le_rfl)
    (sub_nonneg.mpr (Nat.cast_le.mpr hjk.le) : (0:ℝ) ≤ (k:ℝ)-j)
  have h2 := mul_le_mul_of_nonneg_right (hright k hjk.le le_rfl)
    (sub_nonneg.mpr (Nat.cast_le.mpr hij) : (0:ℝ) ≤ (j:ℝ)-i)
  linarith only [h1,h2]

/-- A function on a square of side L with separate chord lower bounds,
three zero corners and a nonnegative fourth corner. -/
private structure Window (L : ℕ) (f : ℕ → ℕ → ℝ) : Prop where
  first : ∀ k, k ≤ L → Chords L (fun i => f i k)
  second : ∀ i, i ≤ L → Chords L (f i)
  zero : f 0 0 = 0
  bottom : f L 0 = 0
  left : f 0 L = 0
  corner : 0 ≤ f L L

private theorem Window.swap {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f) :
    Window L (fun x y => f y x) :=
  ⟨h.second,h.first,h.zero,h.left,h.bottom,h.corner⟩

private theorem Window.base {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f)
    (hL : 0 < L) {i : ℕ} (hi : i ≤ L) : 0 ≤ f i 0 := by
  have hx := h.first 0 (Nat.zero_le _) 0 i L (Nat.zero_le _) hi le_rfl
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  simp only [h.zero,h.bottom,Nat.cast_zero,sub_zero,zero_mul,add_zero] at hx
  exact nonneg_of_mul_nonneg_left hx hL'

private theorem Window.side {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f)
    {i : ℕ} (hi : i ≤ L) : f L L * i ≤ f i L * L := by
  have hx := h.first L le_rfl 0 i L (Nat.zero_le _) hi le_rfl
  simpa [h.left] using hx

private theorem Window.left_cross {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f) (hL : 0 < L)
    {i j k : ℕ} (hi : i ≤ j) (hj : j ≤ L) (hk : k ≤ L) :
    f j k * i ≤ f i k * j := by
  have hx := h.first k hk 0 i j (Nat.zero_le _) hi hj
  simp only [Nat.cast_zero,sub_zero] at hx
  apply le_trans _ hx
  exact le_add_of_nonneg_left (mul_nonneg (h.swap.base hL hk)
    (sub_nonneg.mpr (Nat.cast_le.mpr hi)))

private theorem Window.area {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f) (hL : 0 < L)
    {i k : ℕ} (hi : i ≤ L) (hk : k ≤ L) :
    f L L * ((i:ℝ)*k) ≤ f i k * ((L:ℝ)*L) := by
  have h1 := h.side hi
  have h2 := h.swap.left_cross hL hk le_rfl hi
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

private theorem Window.nonneg {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f) (hL : 0 < L)
    {i k : ℕ} (hi : i ≤ L) (hk : k ≤ L) : 0 ≤ f i k := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  exact nonneg_of_mul_nonneg_left ((mul_nonneg h.corner (by positivity)).trans
    (h.area hL hi hk)) (mul_pos hL' hL')

private theorem Window.from_left {L : ℕ} {f : ℕ → ℕ → ℝ} (h : Window L f) (hL : 0 < L)
    {i j k : ℕ} (hi : i ≤ j) (hj : j ≤ L) (hk : k ≤ L) :
    f i k * ((L:ℝ)-j) ≤ f j k * L := by
  have hx := h.first k hk i j L hi hj le_rfl
  have hy := mul_nonneg (h.nonneg hL le_rfl hk)
    (sub_nonneg.mpr (Nat.cast_le.mpr hi) : (0:ℝ) ≤ (j:ℝ)-i)
  have hz := mul_nonneg (h.nonneg hL hj hk) (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  linarith only [hx,hy,hz]

/-- The maximum over smaller offsets permits the compactness argument
without assuming monotonicity of the finite-secant subtraction. -/
private def envelope (f : ℕ → ℕ → ℝ) (L i k : ℕ) : ℝ :=
  ((Finset.Iic (min i L)) ×ˢ (Finset.Iic (min k L))).sup'
    (Finset.nonempty_Iic.product Finset.nonempty_Iic) (fun p => f p.1 p.2)

private theorem envelope_ge {f : ℕ → ℕ → ℝ} {L i k a b : ℕ}
    (hai : a ≤ i) (hb : b ≤ k) (ha : a ≤ L) (hbl : b ≤ L) :
    f a b ≤ envelope f L i k := by
  exact Finset.le_sup' (fun p : ℕ × ℕ => f p.1 p.2)
    (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (le_min hai ha),
      Finset.mem_Iic.mpr (le_min hb hbl)⟩ : (a,b) ∈ _)

private theorem envelope_at (f : ℕ → ℕ → ℝ) (L i k : ℕ) :
    ∃ a b, a ≤ i ∧ b ≤ k ∧ a ≤ L ∧ b ≤ L ∧ envelope f L i k = f a b := by
  obtain ⟨⟨a,b⟩,h,r⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.Iic (min i L)) ×ˢ (Finset.Iic (min k L)))
    (Finset.nonempty_Iic.product Finset.nonempty_Iic) (fun p => f p.1 p.2)
  simp only [Finset.mem_product,Finset.mem_Iic,le_min_iff] at h
  exact ⟨a,b,h.1.1,h.2.1,h.1.2,h.2.2,r⟩

private theorem Window.cap_one {f : ℕ → ℕ → ℝ} {L : ℕ} (h : Window L f) (hL : 0 < L)
    {a b i j : ℕ} (ha : a ≤ L) (hb : b ≤ L) (haj : a ≤ j) (hij : i ≤ j) :
    f a b * i ≤ f (min i a) b * j := by
  rcases le_total i a with hia | hai
  · rw [min_eq_left hia]
    exact (h.left_cross hL hia ha hb).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr haj) (h.nonneg hL (hia.trans ha) hb))
  · rw [min_eq_right hai]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (h.nonneg hL ha hb)

private theorem Window.growth {f : ℕ → ℕ → ℝ} {L : ℕ} (h : Window L f) (hL : 0 < L) :
    Growth (envelope f L) := by
  constructor
  · intro i k
    exact h.zero.ge.trans (envelope_ge (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _))
  · intro i j k l h1 h2
    obtain ⟨a,b,ha,hb,haL,hbL,hv⟩ := envelope_at f L i k
    exact hv.le.trans (envelope_ge (ha.trans h1) (hb.trans h2) haL hbL)
  · intro i j k l h1 h2
    obtain ⟨a,b,ha,hb,haL,hbL,hv⟩ := envelope_at f L j l
    rw [hv]
    have hu := h.cap_one hL haL hbL ha h1
    have hw := h.swap.cap_one hL hbL ((min_le_right i a).trans haL) hb h2
    have hz : f (min i a) (min k b) ≤ envelope f L i k :=
      envelope_ge (min_le_left _ _) (min_le_left _ _)
        ((min_le_right _ _).trans haL) ((min_le_right _ _).trans hbL)
    apply le_trans _ (mul_le_mul_of_nonneg_right hz (show (0:ℝ) ≤ (j:ℝ)*l by positivity))
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

private theorem Window.comparison {f : ℕ → ℕ → ℝ} {L : ℕ} (h : Window L f) (hL : 0 < L)
    {i k : ℕ} (hi : i ≤ L) (hk : k ≤ L) :
    envelope f L i k * (((L:ℝ)-i)*((L:ℝ)-k)) ≤ f i k * ((L:ℝ)*L) := by
  obtain ⟨a,b,ha,hb,haL,hbL,hv⟩ := envelope_at f L i k
  rw [hv]
  have h1 := h.from_left hL ha hi hbL
  have h2 := h.swap.from_left hL hb hk hi
  linarith only [mul_le_mul_of_nonneg_right h1
      (sub_nonneg.mpr (Nat.cast_le.mpr hk) : (0:ℝ) ≤ (L:ℝ)-k),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

private theorem Window.test {f : ℕ → ℕ → ℝ} {L p : ℕ} (h : Window L f)
    (hL : 0 < L) (hp : 2*p ≤ L) : envelope f L p p ≤ 4 * f p p := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have h1 : (L:ℝ) ≤ 2*((L:ℝ)-p) := by
    have : 2*(p:ℝ) ≤ L := by exact_mod_cast hp
    linarith
  have h2 := mul_self_le_mul_self hL'.le h1
  have h3 := mul_le_mul_of_nonneg_left h2 ((h.growth hL).nonneg p p)
  have h4 := h.comparison hL (show p ≤ L by omega) (show p ≤ L by omega)
  apply le_of_mul_le_mul_right _ (mul_pos hL' hL')
  linarith only [h3,h4]

private theorem Window.closeness {f : ℕ → ℕ → ℝ} {L : ℕ} (h : Window L f) (hL : 0 < L)
    {i k : ℕ} (hi : i ≤ L) (hk : k ≤ L) :
    envelope f L i k * ((1 - (i:ℝ)/L)*(1 - (k:ℝ)/L)) ≤ f i k := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  rw [one_sub_div hL'.ne', one_sub_div hL'.ne', div_mul_div_comm,
    ← mul_div_assoc, div_le_iff₀ (mul_pos hL' hL')]
  exact h.comparison hL hi hk

private theorem Window.floor_area {f : ℕ → ℕ → ℝ} {L : ℕ} (h : Window L f)
    (hL : 0 < L) {a s : ℝ} (hs : s * (a*L)^2 ≤ f L L)
    {i k : ℕ} (hi : i ≤ L) (hk : k ≤ L) :
    s * (a*k) * (a*i) ≤ f i k := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  apply le_of_mul_le_mul_right _ (mul_pos hL' hL')
  apply le_trans _ (h.area hL hi hk)
  have h' := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ (i:ℝ)*k by positivity)
  linarith only [h']

private theorem window_fits {a : ℕ → ℝ} {L l : ℕ → ℕ}
    (ha : ∀ j, 0 < a j) (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    {x : ℝ} (hl : Tendsto (fun j => a j * l j) atTop (𝓝 x)) :
    (∀ᶠ j in atTop, l j ≤ L j) ∧
      Tendsto (fun j => 1 - (l j:ℝ)/L j) atTop (𝓝 1) := by
  constructor
  · filter_upwards [hl.eventually_lt_const (lt_add_one x),
      hmax.eventually_ge_atTop (x+1)] with j hj hk
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (hj.le.trans hk) (ha j))
  · have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub (hl.div_atTop hmax)
    rw [sub_zero] at hlim
    exact hlim.congr (fun j => by rw [mul_div_mul_left _ _ (ha j).ne'])

private theorem Window.limit {f : ℕ → ℕ → ℕ → ℝ} {L : ℕ → ℕ} {a : ℕ → ℝ}
    (h : ∀ j, Window (L j) (f j)) (hL : ∀ j, 0 < L j)
    (ha : ∀ j, 0 < a j) (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    {l t : ℕ → ℕ} {x y w : ℝ} (hl : Tendsto (fun j => a j * l j) atTop (𝓝 x))
    (ht : Tendsto (fun j => a j * t j) atTop (𝓝 y))
    (he : Tendsto (fun j => envelope (f j) (L j) (l j) (t j)) atTop (𝓝 w)) :
    Tendsto (fun j => f j (l j) (t j)) atTop (𝓝 w) := by
  obtain ⟨hl',hr⟩ := window_fits ha hmax hl
  obtain ⟨ht',hv⟩ := window_fits ha hmax ht
  have hu := he.mul (hr.mul hv)
  rw [one_mul,mul_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu he
  · filter_upwards [hl',ht'] with j hi hk
    exact (h j).closeness (hL j) hi hk
  · filter_upwards [hl',ht'] with j hi hk
    exact envelope_ge le_rfl le_rfl hi hk

private theorem Window.bounds {f : ℕ → ℕ → ℕ → ℝ} {L : ℕ → ℕ}
    {a' : ℕ → ℝ} {s : ℝ} {F : ℝ → ℝ → ℝ}
    (h : ∀ j, Window (L j) (f j)) (hpos : ∀ j, 0 < L j)
    (ha' : ∀ j, 0 < a' j) (hz' : Tendsto a' atTop (𝓝 0))
    (hm : Tendsto (fun j => a' j * L j) atTop atTop)
    (hlow : ∀ j, s * (a' j * L j)^2 ≤ f j (L j) (L j))
    (hlim : ∀ x y, 0 < x → 0 < y → ∀ l t : ℕ → ℕ,
      Tendsto (fun j => a' j * l j) atTop (𝓝 x) →
      Tendsto (fun j => a' j * t j) atTop (𝓝 y) →
      Tendsto (fun j => f j (l j) (t j)) atTop (𝓝 (F x y))) :
    SlopeBounds F s := by
  let grid (j : ℕ) (x : ℝ) := ⌊x/a' j⌋₊
  have hgrid (x : ℝ) (hx : 0 < x) :
      Tendsto (fun j => a' j * grid j x) atTop (𝓝 x) := mesh_limit ha' hz' x hx
  refine ⟨fun x y hx hy => ?_, ?_, ?_⟩
  · have gh := hgrid x hx
    have gk := hgrid y hy
    apply le_of_tendsto_of_tendsto ((gk.const_mul s).mul gh) (hlim x y hx hy _ _ gh gk)
    filter_upwards [(window_fits ha' hm gh).1,(window_fits ha' hm gk).1] with j hi hk
    exact (h _).floor_area (hpos _) (hlow _) hi hk
  · intro x x' y hx hxx hy
    rcases hxx.eq_or_lt with rfl | hxx
    · exact le_rfl
    have gx := hgrid x hx
    have gx' := hgrid x' (hx.trans hxx)
    have gy := hgrid y hy
    apply le_of_tendsto_of_tendsto ((hlim _ _ (hx.trans hxx) hy _ _ gx' gy).mul gx)
      ((hlim _ _ hx hy _ _ gx gy).mul gx')
    filter_upwards [gx.eventually_lt gx' hxx,(window_fits ha' hm gx').1,
      (window_fits ha' hm gy).1] with j hj hj' hk
    have hi := Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (ha' j))
    have hu := (h _).left_cross (hpos _) hi hj' hk
    linarith only [mul_le_mul_of_nonneg_left hu (ha' j).le]
  · intro x y y' hx hy hyy
    rcases hyy.eq_or_lt with rfl | hyy
    · exact le_rfl
    have gx := hgrid x hx
    have gy := hgrid y hy
    have gy' := hgrid y' (hy.trans hyy)
    apply le_of_tendsto_of_tendsto ((hlim _ _ hx (hy.trans hyy) _ _ gx gy').mul gy)
      ((hlim _ _ hx hy _ _ gx gy).mul gy')
    filter_upwards [gy.eventually_lt gy' hyy,(window_fits ha' hm gy').1,
      (window_fits ha' hm gx).1] with j hj hj' hk
    have hi := Nat.cast_le.mp (le_of_mul_le_mul_left hj.le (ha' j))
    have hu := (h _).swap.left_cross (hpos _) hi hj' hk
    linarith only [mul_le_mul_of_nonneg_left hu (ha' j).le]

private theorem Window.compact {f : ℕ → ℕ → ℕ → ℝ} {p L : ℕ → ℕ}
    {a : ℕ → ℝ} {s C : ℝ} (h : ∀ j, Window (L j) (f j))
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ f j (L j) (L j))
    (hC : ∀ j, f j (p j) (p j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (F : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      (∀ x y, 0 < x → 0 < y → ∀ l t : ℕ → ℕ,
        Tendsto (fun j => a (φ j) * l j) atTop (𝓝 x) →
        Tendsto (fun j => a (φ j) * t j) atTop (𝓝 y) →
        Tendsto (fun j => f (φ j) (l j) (t j)) atTop (𝓝 (F x y))) ∧
      s ≤ τ ∧ τ ≤ C ∧ Rate F τ ∧ SlopeBounds F s := by
  have hpos (j : ℕ) : 0 < L j := by
    have h0 : p j ≠ 0 := fun h0 => by simpa [h0] using hp j
    have := hL j
    omega
  let b (j : ℕ) := envelope (f j) (L j)
  have ho (j : ℕ) : Growth (b j) := (h j).growth (hpos j)
  have hB (j : ℕ) : b j (p j) (p j) ≤ 4*C :=
    ((h j).test (hpos j) (hL j)).trans (mul_le_mul_of_nonneg_left (hC j) (by norm_num))
  obtain ⟨φ,g,hφ,hg,ht⟩ := select_tests ho ha hp hB
  let a' := a ∘ φ
  have ha' (j : ℕ) : 0 < a' j := ha _
  have hz' : Tendsto a' atTop (𝓝 0) := hz.comp hφ.tendsto_atTop
  have hm : Tendsto (fun j => a' j * L (φ j)) atTop atTop := hmax.comp hφ.tendsto_atTop
  obtain ⟨F,hF⟩ := extend_tests (f := b ∘ φ) (fun j => ho _)
    ha' hz' (((ho 0).nonneg _ _).trans (hB 0)) hg ht
  have hlim (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (l t : ℕ → ℕ)
      (hl : Tendsto (fun j => a' j * l j) atTop (𝓝 x))
      (ht' : Tendsto (fun j => a' j * t j) atTop (𝓝 y)) :
      Tendsto (fun j => f (φ j) (l j) (t j)) atTop (𝓝 (F x y)) :=
    Window.limit (f := f ∘ φ) (L := L ∘ φ) (fun j => h (φ j)) (fun j => hpos _)
      ha' hm hl ht' (hF x y hx hy l t hl ht')
  have hs : SlopeBounds F s := Window.bounds (f := f ∘ φ) (L := L ∘ φ)
    (fun j => h _) (fun j => hpos _) ha' hz' hm (fun j => hlow _) hlim
  obtain ⟨τ,hτ,hr⟩ := ratio_limit hs
  have h1 : Tendsto (fun j => a' j * p (φ j)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (hp (φ j)).symm
  have hc := le_of_tendsto (hlim 1 1 zero_lt_one zero_lt_one _ _ h1 h1)
    (Eventually.of_forall fun j => hC (φ j))
  exact ⟨φ,F,τ,hφ,hlim,hτ,(rate_bound_one hs hr).trans hc,hr,hs⟩

/-- Finite-window separate concavity of the negative log. -/
def ConcaveTo (A : ℕ → ℕ → ℝ) (R : ℕ) : Prop :=
  (∀ y, y ≤ R → ∀ x, x+2 ≤ R → A x y + A (x+2) y ≤ 2 * A (x+1) y) ∧
  (∀ x, x ≤ R → ∀ y, y+2 ≤ R → A x y + A x (y+2) ≤ 2 * A x (y+1))

/-- Integrated Creutz difference, with extra length L beyond reference p. -/
def mixedCost (A : ℕ → ℕ → ℝ) (p L : ℕ) : ℝ :=
  A (p+L) (p+L) - A (p+L) p - A p (p+L) + A p p

/-- The second test uses one new mean at the doubled reference square. -/
def innerCost (A : ℕ → ℕ → ℝ) (p L : ℕ) : ℝ :=
  A (p+p) (p+p) - A p p - (A (p+L) p + A p (p+L) - 2*A p p) * p / L

/-- Only three values are needed to fix the two line subtractions and
the additive constant. Arguments m,n are the full lattice side lengths. -/
def secantCost (A : ℕ → ℕ → ℝ) (p L m n : ℕ) : ℝ :=
  A m n - A p p - (A (p+L) p - A p p) * ((m:ℝ)-p) / L
    - (A p (p+L) - A p p) * ((n:ℝ)-p) / L

/-- Arbitrary rounding along a prescribed subsequence of cutoffs. -/
def SecantLimit (costs : ℕ → ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (p L φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, 1 < x → 1 < y → ∀ l t : ℕ → ℕ,
    Tendsto (fun j => a (φ j) * l j) atTop (𝓝 x) →
    Tendsto (fun j => a (φ j) * t j) atTop (𝓝 y) →
    Tendsto (fun j => secantCost (costs (φ j)) (p (φ j)) (L (φ j)) (l j) (t j))
      atTop (𝓝 (A x y))

private def shiftedSecant (A : ℕ → ℕ → ℝ) (p L i k : ℕ) :=
  secantCost A p L (p+i) (p+k)

private theorem secant_outer (A : ℕ → ℕ → ℝ) (p : ℕ) {L : ℕ} (hL : 0 < L) :
    shiftedSecant A p L L L = mixedCost A p L := by
  have hne : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [shiftedSecant, secantCost, mixedCost, Nat.cast_add, add_sub_cancel_left,
    mul_div_cancel_right₀ _ hne]
  ring

private theorem secant_inner (A : ℕ → ℕ → ℝ) (p L : ℕ) :
    shiftedSecant A p L p p = innerCost A p L := by
  simp only [shiftedSecant, secantCost, innerCost, Nat.cast_add]
  ring

private theorem secant_window {A : ℕ → ℕ → ℝ} {p L : ℕ} (hc : ConcaveTo A (p+L))
    (hL : 0 < L) (h0 : 0 ≤ mixedCost A p L) : Window L (shiftedSecant A p L) := by
  have hne : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  constructor
  · intro y hy
    apply chords_of_local
    intro x hx
    simp only [shiftedSecant, secantCost, ← Nat.add_assoc p x 2, ← Nat.add_assoc p x 1]
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [hc.1 (p+y) (by omega) (p+x) (by omega)]
  · intro x hx
    apply chords_of_local
    intro y hy
    simp only [shiftedSecant, secantCost, ← Nat.add_assoc p y 2, ← Nat.add_assoc p y 1]
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [hc.2 (p+x) (by omega) (p+y) (by omega)]
  · simp [shiftedSecant, secantCost]
  · simp [shiftedSecant, secantCost, hne]
  · simp [shiftedSecant, secantCost, hne]
  · rw [secant_outer A p hL]
    exact h0

/-- The two tests involve exactly the sizes (p,p), (2p,2p), (p+L,p),
(p,p+L), (p+L,p+L). No static potential or convergence at other loop
sizes is required. This is a subsequential theorem. -/
theorem five_costs {B : ℕ → ℕ → ℕ → ℝ} {a : ℕ → ℝ} {p L : ℕ → ℕ} {s C : ℝ}
    (hc : ∀ j, ConcaveTo (B j) (p j + L j))
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hs : 0 < s)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ mixedCost (B j) (p j) (L j))
    (hC : ∀ j, innerCost (B j) (p j) (L j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      SecantLimit B a p L φ A ∧ 0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 1 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  let f (j : ℕ) := shiftedSecant (B j) (p j) (L j)
  have hpos (j : ℕ) : 0 < L j := by
    have h0 : p j ≠ 0 := fun h0 => by simpa [h0] using hp j
    have := hL j
    omega
  have hw (j : ℕ) : Window (L j) (f j) := secant_window (hc j) (hpos j)
    ((mul_nonneg hs.le (sq_nonneg _)).trans (hlow j))
  obtain ⟨φ,F,τ,hφ,hF,hτ,htc,hr,hb⟩ := Window.compact hw ha hz hp hL hmax
    (fun j => by rw [show f j (L j) (L j) = _ from secant_outer (B j) (p j) (hpos j)]
                 exact hlow j)
    (fun j => by rw [show f j (p j) (p j) = _ from secant_inner (B j) (p j) (L j)]
                 exact hC j)
  let A (x y : ℝ) := F (x-1) (y-1)
  refine ⟨φ,A,τ,hφ,?_,hs.trans_le hτ,hτ,htc,?_,?_⟩
  · intro x y hx hy l t hl ht
    have ha' (j : ℕ) : 0 < a (φ j) := ha _
    have hp' (j : ℕ) : a (φ j) * p (φ j) = 1 := hp _
    obtain ⟨hl0,hl1⟩ := remove_reference_length ha' hp' hx hl
    obtain ⟨ht0,ht1⟩ := remove_reference_length ha' hp' hy ht
    apply (hF _ _ (sub_pos.mpr hx) (sub_pos.mpr hy) _ _ hl1 ht1).congr'
    filter_upwards [hl0,ht0] with j hj hk
    simp only [f, shiftedSecant, Nat.add_sub_of_le hj, Nat.add_sub_of_le hk]
  · apply shift_rate
    simpa [A] using hr
  · intro x y hx hy
    rw [mul_right_comm]
    exact hb.1 _ _ (sub_pos.mpr hx) (sub_pos.mpr hy)

/-- Applied to the actual fundamental rectangular Wilson means in every
rank on a sequence of even periodic limit states. -/
theorem five_wilson_means {N : ℕ} [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)} {β a : ℕ → ℝ}
    {p L : ℕ → ℕ} {s C : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hs : 0 < s)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ mixedCost (cost (P j) μ ν) (p j) (L j))
    (hC : ∀ j, innerCost (cost (P j) μ ν) (p j) (L j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      SecantLimit (fun j => cost (P j) μ ν) a p L φ A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 1 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  refine five_costs (fun j => ?_) ha hz hp hL hmax hs hlow hC
  constructor
  · exact fun y _ x _ => cost_concave (hP j) (hβ j) hμν y x
  · intro x _ y _
    simp only [cost_swap (P := P j) (μ := μ) (ν := ν)]
    exact cost_concave (hP j) (hβ j) hμν.symm x y


/-! ## Completely finite-volume inputs -/

section Torus

variable {N : ℕ} {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)] {μ ν : Fin 4} {β : ℝ}

/-- The normalized fundamental mean on a single torus, based at zero. -/
def boxMean (N : ℕ) (Q : Fin 4 → ℕ) [∀ i, NeZero (Q i)]
    (β : ℝ) (μ ν : Fin 4) (m n : ℕ) : ℝ :=
  (wilsonExpectation N Q β fun U => (rectangleHolonomy U 0 μ ν m n).1.trace.re) / N

def boxCost (N : ℕ) (Q : Fin 4 → ℕ) [∀ i, NeZero (Q i)]
    (β : ℝ) (μ ν : Fin 4) (m n : ℕ) : ℝ :=
  -Real.log (boxMean N Q β μ ν m n)

theorem boxMean_swap (a b : ℕ) : boxMean N Q β μ ν a b = boxMean N Q β ν μ b a := by
  have he (U : GaugeConfig N Q) :
      rectangleHolonomy U 0 μ ν a b = (rectangleHolonomy U 0 ν μ b a)⁻¹ := by
    unfold rectangleHolonomy
    group
  simp only [boxMean,he,re_trace_sun_inv]

theorem boxMean_sq (hμν : μ ≠ ν) (hβ : 0 ≤ β) (he : Even (Q μ))
    {m : ℕ} (n : ℕ) (hm : m+3 ≤ Q μ) :
    boxMean N Q β μ ν (m+1) n ^ 2 ≤ boxMean N Q β μ ν m n * boxMean N Q β μ ν (m+2) n := by
  unfold boxMean
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (wilsonExpectation_rectangle_sq_le hβ hμν he 0 n hm)
    (sq_nonneg _)

private theorem trace_delta {t b : ℝ} (hb : 0 ≤ b) :
    t * Real.exp (-(b*t)) ≤ t := by
  rcases le_total t 0 with ht | ht
  · simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.one_le_exp
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb ht))) ht
  · exact mul_le_of_le_one_right ht (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb ht)))

/-- A plaquette is strictly positive already before the thermodynamic
limit. Removing its weight leaves a nonnegative mean. Restoring it
strictly increases the unnormalized numerator on an open set. -/
theorem boxMean_plaquette_pos [NeZero N] (hμν : μ ≠ ν) (hβ : 0 < β) (he : Even (Q μ))
    (h4 : 4 ≤ Q μ) : 0 < boxMean N Q β μ ν 1 1 := by
  let tr (U : GaugeConfig N Q) := (rectangleHolonomy U 0 μ ν 1 1).1.trace.re
  have htr : Continuous tr := by
    have hc : Continuous (fun U : GaugeConfig N Q => rectangleHolonomy U 0 μ ν 1 1) :=
      (((continuous_straightHolonomy μ 1 0).mul (continuous_straightHolonomy ν 1 _)).mul
        (continuous_straightHolonomy μ 1 _).inv).mul (continuous_straightHolonomy ν 1 0).inv
    exact Complex.continuous_re.comp (continuous_subtype_val.comp hc).matrix_trace
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  let f (U : GaugeConfig N Q) := tr U * boltzmannWeight β U
  let g (U : GaugeConfig N Q) := tr U * Real.exp (-(β/N * tr U)) * boltzmannWeight β U
  have hfc : Continuous f := htr.mul (continuous_boltzmannWeight β)
  have hgc : Continuous g := by
    have hw : Continuous (fun U : GaugeConfig N Q => boltzmannWeight β U) :=
      continuous_boltzmannWeight β
    unfold g
    fun_prop
  have ht1 : tr 1 = N := by simp [tr, rectangleHolonomy, straightHolonomy]
  have hpt (U : GaugeConfig N Q) : 0 ≤ f U - g U :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (trace_delta (div_pos hβ hn).le)
      (Real.exp_pos _).le)
  have hx : 0 < f 1 - g 1 := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
    rw [ht1]
    exact mul_lt_of_lt_one_right hn (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
      (mul_pos (div_pos hβ hn) hn)))
  have hpos : 0 < ∫ U, f U - g U ∂configHaar N Q :=
    (hfc.sub hgc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) hpt (x := 1) hx.ne'
  rw [integral_sub (hfc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hgc.integrable_of_hasCompactSupport (.of_compactSpace _))] at hpos
  have hfirst : 0 ≤ (∫ U, g U ∂configHaar N Q) / partitionFunction N Q β :=
    wilsonExpectation_plaquette_mul_exp_nonneg hβ.le hμν he h4 0
  exact div_pos (hfirst.trans_lt (div_lt_div_of_pos_right (sub_pos.mp hpos)
    (partitionFunction_pos N Q β))) hn


theorem boxMean_axis [NeZero N] (n : ℕ) : boxMean N Q β μ ν 0 n = 1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hz := (partitionFunction_pos N Q β).ne'
  have ht (U : GaugeConfig N Q) : (rectangleHolonomy U 0 μ ν 0 n).1.trace.re = N := by
    simp [rectangleHolonomy_width_zero]
  simp only [boxMean,wilsonExpectation,ht,integral_const_mul]
  change ((N:ℝ) * partitionFunction N Q β) / partitionFunction N Q β / N = 1
  rw [mul_div_cancel_right₀ _ hz,div_self hn]

private theorem propagate_boxMean [NeZero N] (hμν : μ ≠ ν) (hβ : 0 ≤ β)
    (he : Even (Q μ)) (n : ℕ) (h1 : 0 < boxMean N Q β μ ν 1 n)
    (m : ℕ) (hm : m < Q μ) : 0 < boxMean N Q β μ ν m n := by
  induction m with
  | zero => rw [boxMean_axis]; exact zero_lt_one
  | succ m ih =>
    cases m with
    | zero => exact h1
    | succ m =>
      have hx := ih (by omega)
      have hs := boxMean_sq (N := N) hμν hβ he n (m := m) (by omega)
      have hh := (pow_pos hx 2).trans_le hs
      have hv : 0 ≤ boxMean N Q β μ ν m n :=
        div_nonneg (wilsonExpectation_rectangle_nonneg hβ hμν he _ n (by omega))
          (Nat.cast_nonneg _)
      exact pos_of_mul_pos_right hh hv

/-- Strict positivity for all non-wrapping finite rectangles, all
positive couplings and all ranks, with the two indicated periods even. -/
theorem boxMean_pos [NeZero N] (hμν : μ ≠ ν) (hβ : 0 < β)
    (he : Even (Q μ)) (he' : Even (Q ν)) (h4 : 4 ≤ Q μ)
    {m n : ℕ} (hm : m < Q μ) (hn : n < Q ν) : 0 < boxMean N Q β μ ν m n := by
  apply propagate_boxMean hμν hβ.le he n _ m hm
  rw [boxMean_swap]
  apply propagate_boxMean hμν.symm hβ.le he' 1 _ n hn
  rw [boxMean_swap]
  exact boxMean_plaquette_pos hμν hβ he h4

theorem boxCost_concave (N : ℕ) [NeZero N] (hμν : μ ≠ ν) (hβ : 0 < β)
    (he : Even (Q μ)) (he' : Even (Q ν)) (h4 : 4 ≤ Q μ)
    {R : ℕ} (hm : R < Q μ) (hn : R < Q ν) :
    ConcaveTo (boxCost N Q β μ ν) R := by
  have hp {m n : ℕ} (ha : m ≤ R) (hb : n ≤ R) : 0 < boxMean N Q β μ ν m n :=
    boxMean_pos hμν hβ he he' h4 (ha.trans_lt hm) (hb.trans_lt hn)
  constructor
  · intro n hn' m hm'
    have h := Real.log_le_log (pow_pos (hp (show m+1 ≤ R by omega) hn') 2)
      (boxMean_sq hμν hβ.le he n (m := m) (by omega))
    rw [Real.log_pow, Real.log_mul (hp (show m ≤ R by omega) hn').ne' (hp hm' hn').ne'] at h
    norm_num at h
    unfold boxCost
    linarith only [h]
  · intro m hm' n hn'
    have hs := boxMean_sq (N := N) hμν.symm hβ.le he' m (m := n) (by omega)
    simp only [boxMean_swap (μ := ν) (ν := μ)] at hs
    have h := Real.log_le_log (pow_pos (hp hm' (show n+1 ≤ R by omega)) 2) hs
    rw [Real.log_pow, Real.log_mul (hp hm' (show n ≤ R by omega)).ne' (hp hm' hn').ne'] at h
    norm_num at h
    unfold boxCost
    linarith only [h]

/-- Only finite Wilson integrals occur in the two tests. This gives a
joint diagonal volume / cutoff limit. For an infinite physical box in
all four directions take all its physical side lengths to infinity. -/
theorem five_torus_means (N : ℕ) [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {Q : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (Q j i)]
    {β a : ℕ → ℝ} {p L : ℕ → ℕ} {s C : ℝ}
    (he : ∀ j, Even (Q j μ)) (he' : ∀ j, Even (Q j ν))
    (hm : ∀ j, p j + L j < Q j μ) (hn : ∀ j, p j + L j < Q j ν)
    (hβ : ∀ j, 0 < β j) (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hs : 0 < s)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ mixedCost (boxCost N (Q j) (β j) μ ν) (p j) (L j))
    (hC : ∀ j, innerCost (boxCost N (Q j) (β j) μ ν) (p j) (L j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      SecantLimit (fun j => boxCost N (Q j) (β j) μ ν) a p L φ A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 1 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  refine five_costs (fun j => ?_) ha hz hp hL hmax hs hlow hC
  have h1 : p j ≠ 0 := fun h0 => by simpa [h0] using hp j
  have h2 := hL j
  have h3 := hm j
  exact boxCost_concave N hμν (hβ j) (he j) (he' j) (by omega) (hm j) (hn j)

end Torus

section Flat

variable {N : ℕ} [NeZero N] {μ ν : Fin 4}

/-- At a freely chosen reference width p, even when its physical length
shrinks to zero, the single doubling cost gives an upper bound on every
larger rectangle in the anchored scheme. -/
theorem reference_bound {β a : ℝ} {P : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hP : IsEvenPeriodicLimit N β P) (hβ : 0 < β) (hμν : μ ≠ ν)
    (ha : 0 < a) {p l t : ℕ} (hp : 0 < p) (hl : p ≤ l) (ht : p ≤ t) :
    0 ≤ referenceRenormalized P μ ν p l t ∧
    referenceRenormalized P μ ν p l t ≤
      doublingCost P μ ν p / (a*p)^2 * (a*l) * (a*t) := by
  have he : referenceRenormalized P μ ν p l t =
      referenceCost P μ ν p (l-p) (t-p) := by
    unfold referenceRenormalized referenceCost anchored
    rw [Nat.add_sub_of_le hl, Nat.add_sub_of_le ht, Nat.cast_sub hl, Nat.cast_sub ht]
  have hs := (reference_shape hP hβ hμν p).growth
  rw [he]
  refine ⟨hs.nonneg _ _, ?_⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm : (p : ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ hp'.ne'
  have hb := hs.control hm (le_refl (doublingCost P μ ν p)) (l-p) (t-p)
  apply hb.trans
  rw [Nat.cast_sub hl, Nat.cast_sub ht]
  apply le_of_eq
  field_simp
  ring

/-- A vanishing doubling cost per physical squared reference length kills
the whole anchored cost at all fixed lengths above an upper bound for
the reference. Neither the spacing times p nor any spectrum has to
converge to a nonzero value. -/
theorem flat_reference {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    {β a : ℕ → ℝ} {p l t : ℕ → ℕ} {x y r : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (hμν : μ ≠ ν) (ha : ∀ j, 0 < a j)
    (hp : ∀ᶠ j in atTop, 0 < p j ∧ a j * p j ≤ r)
    (hD : Tendsto (fun j => doublingCost (P j) μ ν (p j) / (a j * p j)^2) atTop (𝓝 0))
    (hx : r < x) (hy : r < y)
    (hl : Tendsto (fun j => a j * l j) atTop (𝓝 x))
    (ht : Tendsto (fun j => a j * t j) atTop (𝓝 y)) :
    Tendsto (fun j => referenceRenormalized (P j) μ ν (p j) (l j) (t j))
      atTop (𝓝 0) := by
  have hb := (hD.mul hl).mul ht
  rw [zero_mul, zero_mul] at hb
  have he : ∀ᶠ j in atTop,
      0 ≤ referenceRenormalized (P j) μ ν (p j) (l j) (t j) ∧
      referenceRenormalized (P j) μ ν (p j) (l j) (t j) ≤
        doublingCost (P j) μ ν (p j) / (a j*p j)^2 * (a j*l j) * (a j*t j) := by
    filter_upwards [hp, hl.eventually_const_lt hx, ht.eventually_const_lt hy]
      with j hj hl' ht'
    exact reference_bound (hP j) (hβ j) hμν (ha j) hj.1
      (Nat.cast_le.mp (le_of_mul_le_mul_left (hj.2.trans hl'.le) (ha j)))
      (Nat.cast_le.mp (le_of_mul_le_mul_left (hj.2.trans ht'.le) (ha j)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

private theorem flat_rate {A : ℝ → ℝ → ℝ} {r u v w : ℝ}
    (h : ∀ x y, r < x → r < y → A x y = u*x + v*y + w) :
    PhysicalRate A r 0 := by
  apply shift_rate
  apply rate_affine (c := u*r + v*r + w) (u := -u) (w := -v)
  have hz (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      A (r+x) (r+y) - (u*r+v*r+w) + (-u*x + -v*y) = 0 := by
    rw [h _ _ (by linarith) (by linarith)]
    ring
  refine ⟨?_, fun _ => 0, ?_, ?_⟩
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop ((1,1) : ℝ × ℝ)] with z h1
    rw [hz _ _ (zero_lt_one.trans_le h1.1) (zero_lt_one.trans_le h1.2), zero_div]
  · intro x hx
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hz x y hx hy, zero_div]
  · simp

/-- Limits of planes evaluated on a possibly non-linear mesh are planes
when the mesh converges pointwise to physical length. -/
private theorem plane_limit {g : ℕ → ℝ → ℝ} {u v w : ℕ → ℝ}
    {r : ℝ} {A : ℝ → ℝ → ℝ}
    (hg : ∀ x, r < x → Tendsto (fun j => g j x) atTop (𝓝 x))
    (h : ∀ x y, r < x → r < y →
      Tendsto (fun j => u j * g j x + v j * g j y + w j) atTop (𝓝 (A x y))) :
    ∃ d e c : ℝ, Tendsto u atTop (𝓝 d) ∧ Tendsto v atTop (𝓝 e) ∧ Tendsto w atTop (𝓝 c) ∧
      ∀ x y, r < x → r < y → A x y = d*x + e*y + c := by
  let s := r + 1
  let t := s + 1
  have hs : r < s := by unfold s; linarith
  have ht : r < t := by unfold t; linarith
  have hd : Tendsto (fun j => g j t - g j s) atTop (𝓝 1) := by
    have hh := (hg t ht).sub (hg s hs)
    rwa [show t - s = 1 by unfold t; ring] at hh
  have h0 := hd.eventually_const_lt zero_lt_one
  have hss := h s s hs hs
  let d := A t s - A s s
  let e := A s t - A s s
  have hu : Tendsto u atTop (𝓝 d) := by
    have hh := ((h t s ht hs).sub hss).div hd one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [h0] with j hj
    rw [Pi.div_apply, div_eq_iff hj.ne']
    ring
  have hv : Tendsto v atTop (𝓝 e) := by
    have hh := ((h s t hs ht).sub hss).div hd one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [h0] with j hj
    rw [Pi.div_apply, div_eq_iff hj.ne']
    ring
  let c := A s s - (d*s + e*s)
  have hw : Tendsto w atTop (𝓝 c) := by
    apply (hss.sub ((hu.mul (hg s hs)).add (hv.mul (hg s hs)))).congr'
    filter_upwards with j
    ring
  exact ⟨d, e, c, hu, hv, hw, fun x y hx hy => tendsto_nhds_unique (h x y hx hy)
    (((hu.mul (hg x hx)).add (hv.mul (hg y hy))).add hw)⟩

/-- No finite continuum limit with affine side and corner counterterms can
carry an area rate if one sequence of reference squares has vanishing
scaled doubling cost. The reference sides may even shrink physically.
No static energy anchor or convergence of counterterms is assumed. -/
theorem flat_of_scaled_doubling {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    {β a d e c : ℕ → ℝ} {p : ℕ → ℕ} {A : ℝ → ℝ → ℝ} {r : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (hμν : μ ≠ ν) (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ j in atTop, 0 < p j ∧ a j * p j ≤ r)
    (hD : Tendsto (fun j => doublingCost (P j) μ ν (p j) / (a j * p j)^2) atTop (𝓝 0))
    (hA : PhysicalLimit P μ ν a d e c r A) :
    (∃ u v w : ℝ, ∀ x y, r < x → r < y → A x y = u*x + v*y + w) ∧
    PhysicalRate A r 0 := by
  let g (j : ℕ) (x : ℝ) := a j * (⌊x / a j⌋₊ : ℝ)
  have hr : 0 ≤ r := by
    obtain ⟨j,hj⟩ := hp.exists
    exact le_trans (mul_nonneg (ha j).le (Nat.cast_nonneg _)) hj.2
  have hg (x : ℝ) (hx : r < x) : Tendsto (fun j => g j x) atTop (𝓝 x) :=
    mesh_limit ha hz x (hr.trans_lt hx)
  let u j := (staticPotential (P j) μ ν (p j) - d j) / a j
  let v j := (staticPotential (P j) ν μ (p j) - e j) / a j
  let w j := cost (P j) μ ν (p j) (p j) -
    (staticPotential (P j) μ ν (p j) + staticPotential (P j) ν μ (p j)) * p j - c j
  have hf (x y : ℝ) (hx : r < x) (hy : r < y) :
      Tendsto (fun j => u j * g j x + v j * g j y + w j) atTop (𝓝 (A x y)) := by
    let l j := ⌊x / a j⌋₊
    let t j := ⌊y / a j⌋₊
    have h0 := flat_reference (l := l) (t := t) hP hβ hμν ha hp hD hx hy (hg x hx) (hg y hy)
    have hh := (hA x y hx.le hy.le l t (hg x hx) (hg y hy)).sub h0
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards with j
    have hne := (ha j).ne'
    unfold renormalized referenceRenormalized u v w l t g
    field_simp
    ring
  obtain ⟨U,V,W,_,_,_,h⟩ := plane_limit hg hf
  exact ⟨⟨U,V,W,h⟩, flat_rate h⟩
end Flat

/-! ## Changing the reference width and covering the positive quadrant -/

/-- Subtracting an area term preserves separate concavity. -/
private def subtractArea (A : ℕ → ℕ → ℝ) (c : ℝ) (x y : ℕ) : ℝ :=
  A x y - c*x*y

private theorem ConcaveTo.subtract {A : ℕ → ℕ → ℝ} {R : ℕ}
    (h : ConcaveTo A R) (c : ℝ) : ConcaveTo (subtractArea A c) R := by
  constructor
  · intro y hy x hx
    simp only [subtractArea, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith only [h.1 y hy x hx]
  · intro x hx y hy
    simp only [subtractArea, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith only [h.2 x hx y hy]

private theorem mixed_subtract (A : ℕ → ℕ → ℝ) (c : ℝ) (p L : ℕ) :
    mixedCost (subtractArea A c) p L = mixedCost A p L - c * (L:ℝ)^2 := by
  simp only [mixedCost, subtractArea, Nat.cast_add]
  ring

private theorem inner_subtract (A : ℕ → ℕ → ℝ) (c : ℝ) (p : ℕ) {L : ℕ} (hL : 0 < L) :
    innerCost (subtractArea A c) p L = innerCost A p L - c * (p:ℝ)^2 := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [innerCost, subtractArea, Nat.cast_add]
  field_simp
  ring

private theorem mixed_secant (A : ℕ → ℕ → ℝ) (p L q H : ℕ) :
    mixedCost (secantCost A q H) p L = mixedCost A p L := by
  simp only [mixedCost, secantCost, Nat.cast_add]
  ring

private theorem Window.bound {f : ℕ → ℕ → ℝ} {L q : ℕ} (h : Window L f)
    (hq : 0 < q) (hL : 2*q ≤ L) {i k : ℕ} (hi : i ≤ L) (hk : k ≤ L) :
    f i k ≤ 4 * f q q * (((q:ℝ)+i)/q * (((q:ℝ)+k)/q)) := by
  have hL' : 0 < L := by omega
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (envelope_ge (f := f) le_rfl le_rfl hi hk).trans
  convert (h.growth hL').control (inv_mul_cancel₀ hq'.ne') (h.test hL' hL) i k using 1
  field_simp

private theorem smaller_corner {A : ℕ → ℕ → ℝ} {p q L : ℕ}
    (hc : ConcaveTo A (p+L)) (hq : 0 < q) (hp : q ≤ p) (hL : 2*p ≤ L)
    (hzero : mixedCost A q (p-q+L) = 0) :
    mixedCost A p L ≤ 4 * ((p:ℝ)/q)^2 * innerCost A q (p-q+L) := by
  let H := p-q+L
  have he : q+H = p+L := by unfold H; omega
  have hH : 0 < H := by unfold H; omega
  have hc' : ConcaveTo A (q+H) := he.symm ▸ hc
  have hw := secant_window hc' hH hzero.ge
  have hd : p-q ≤ H := Nat.le_add_right _ _
  have h1 := hw.nonneg hH hd le_rfl
  have h2 := hw.nonneg hH le_rfl hd
  have hz := (secant_outer A q hH).trans hzero
  have hu := hw.bound hq (by unfold H; omega) hd hd
  rw [secant_inner, Nat.cast_sub hp, add_sub_cancel] at hu
  have e : q+(p-q) = p := by omega
  simp only [shiftedSecant, e, he] at h1 h2 hz hu
  rw [← mixed_secant A p L q H]
  change mixedCost (secantCost A q H) p L ≤ 4 * ((p:ℝ)/q)^2 * innerCost A q H
  unfold mixedCost
  linarith only [h1,h2,hz,hu]

/-- Transfer of a corner bound to a smaller choice of reference q.
The far corner p+L is kept fixed. No sign is assumed at q. -/
theorem change_reference {A : ℕ → ℕ → ℝ} {p q L : ℕ}
    (hc : ConcaveTo A (p+L)) (hq : 0 < q) (hp : q ≤ p) (hL : 2*p ≤ L) :
    mixedCost A p L ≤ 4 * ((p:ℝ)/q)^2 * innerCost A q (p-q+L) +
      ((L:ℝ)^2 - 4*(p:ℝ)^2) * (mixedCost A q (p-q+L) / ((p-q+L:ℕ):ℝ)^2) := by
  let H := p-q+L
  let c := mixedCost A q H / (H:ℝ)^2
  have hH : 0 < H := by unfold H; omega
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hzero : mixedCost (subtractArea A c) q H = 0 := by
    rw [mixed_subtract]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by positivity : (H:ℝ)^2 ≠ 0)).symm
  have hu := smaller_corner (hc.subtract c) hq hp hL hzero
  rw [mixed_subtract, inner_subtract A c q hH] at hu
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  change mixedCost A p L ≤ 4 * ((p:ℝ)/q)^2 * innerCost A q H +
      ((L:ℝ)^2 - 4*(p:ℝ)^2) * c
  rw [← sub_le_iff_le_add]
  calc
    _ = mixedCost A p L - c * (L:ℝ)^2 + 4*(p:ℝ)^2*c := by ring
    _ ≤ 4 * ((p:ℝ)/q)^2 * (innerCost A q H - c*(q:ℝ)^2) + 4*(p:ℝ)^2*c :=
      add_le_add_left hu _
    _ = _ := by field_simp; ring

private structure ScaleData (B : ℕ → ℕ → ℕ → ℝ) (a : ℕ → ℝ) (p L : ℕ → ℕ)
    (s C : ℝ) : Prop where
  concave : ∀ j, ConcaveTo (B j) (p j + L j)
  pos : ∀ j, 0 < a j
  zero : Tendsto a atTop (𝓝 0)
  ref : ∀ j, a j * p j = 1
  large : ∀ j, 2 * p j ≤ L j
  far : Tendsto (fun j => a j * L j) atTop atTop
  spos : 0 < s
  Cpos : 0 ≤ C
  lower : ∀ j, s * (a j * L j)^2 ≤ mixedCost (B j) (p j) (L j)
  upper : ∀ j q, 0 < q → q ≤ p j → innerCost (B j) q (p j-q+L j) ≤ C

section Scale

variable {B : ℕ → ℕ → ℕ → ℝ} {a : ℕ → ℝ} {p L : ℕ → ℕ} {s C : ℝ}

private theorem ScaleData.length (h : ScaleData B a p L s C) (j : ℕ) : 0 < L j := by
  have h0 : p j ≠ 0 := fun h0 => by simpa [h0] using h.ref j
  have := h.large j
  omega

private theorem ScaleData.reference (h : ScaleData B a p L s C)
    {q : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (hle : ∀ j, q j ≤ p j)
    (hq : Tendsto (fun j => a j * q j) atTop (𝓝 d)) :
    ∀ᶠ j in atTop, 0 < q j ∧ q j ≤ p j ∧ (p j:ℝ)/q j ≤ 2/d ∧
      0 ≤ mixedCost (B j) (q j) (p j-q j+L j) := by
  have hdiv := (tendsto_const_nhds (x := (1:ℝ))).div hq hd.ne'
  have hdiv' : (1:ℝ)/d < 2/d := div_lt_div_of_pos_right (by norm_num) hd
  have hmul : Tendsto (fun j => s * (a j * L j)^2) atTop atTop := by
    simp only [pow_two]
    exact Tendsto.const_mul_atTop h.spos (h.far.atTop_mul_atTop₀ h.far)
  filter_upwards [hq.eventually_const_lt hd,
    hdiv.eventually_lt_const hdiv', hmul.eventually_gt_atTop (4 * (2/d)^2 * C)]
    with j hq0 hq2 hq3
  have ha := h.pos j
  have hp := h.ref j
  have hqj : 0 < q j := by
    by_contra! hx
    simp [Nat.eq_zero_of_le_zero hx] at hq0
  have hqp := hle j
  have hratio : (p j:ℝ)/q j ≤ 2/d := by
    change (1:ℝ)/(a j*q j) < 2/d at hq2
    rw [← hp, mul_div_mul_left _ _ ha.ne'] at hq2
    exact hq2.le
  refine ⟨hqj,hqp,hratio,?_⟩
  by_contra! hneg
  have hL : 2*(p j:ℝ) ≤ L j := by exact_mod_cast h.large j
  have hcoe : 0 ≤ (L j:ℝ)^2 - 4*(p j:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hL 2]
  have hk := mul_nonpos_of_nonneg_of_nonpos hcoe
    (div_nonpos_of_nonpos_of_nonneg hneg.le (by positivity : 0 ≤ ((p j-q j+L j:ℕ):ℝ)^2))
  have hu := change_reference (h.concave j) hqj hqp (h.large j)
  have ht := mul_le_mul_of_nonneg_left (h.upper j _ hqj hqp)
    (by positivity : (0:ℝ) ≤ 4*((p j:ℝ)/q j)^2)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio 2) h.Cpos
  linarith only [hu,ht,hv,hk,hq3,h.lower j]

private theorem zero_window (L : ℕ) : Window L (fun _ _ => 0) := by
  constructor
  · intro k hk i j l hi hj hl
    simp
  · intro i hi k j l hk hj hl
    simp
  all_goals simp

private theorem ScaleData.makeWindow (h : ScaleData B a p L s C)
    {q : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (hle : ∀ j, q j ≤ p j)
    (hq : Tendsto (fun j => a j * q j) atTop (𝓝 d)) :
    ∃ f : ℕ → ℕ → ℕ → ℝ,
      (∀ j, Window (p j-q j+L j) (f j)) ∧
      (∀ j, f j (p j) (p j) ≤ 4*C*(1+2/d)^2) ∧
      ∀ᶠ j in atTop, f j = shiftedSecant (B j) (q j) (p j-q j+L j) := by
  classical
  let H j := p j-q j+L j
  let P j := 0 < q j ∧ q j ≤ p j ∧ (p j:ℝ)/q j ≤ 2/d ∧
    0 ≤ mixedCost (B j) (q j) (H j)
  let f j := if P j then shiftedSecant (B j) (q j) (H j) else fun _ _ => 0
  have hw (j : ℕ) : Window (H j) (f j) := by
    have hpos := h.length j
    by_cases hj : P j
    · simp only [f, ite_eq_left hj]
      have he : q j + H j = p j + L j := by unfold H; have := hj.2.1; omega
      exact secant_window (he.symm ▸ h.concave j) (by unfold H; omega) hj.2.2.2
    · simp only [f, ite_eq_right hj]
      exact zero_window _
  refine ⟨f,hw,?_,?_⟩
  · intro j
    have hC := h.Cpos
    by_cases hj : P j
    · have hL := h.large j
      have hqp := hj.2.1
      have hp : p j ≤ H j := by unfold H; omega
      have hqj := hj.1
      have hqpos : (q j:ℝ) ≠ 0 := by exact_mod_cast hqj.ne'
      have h1 : f j (q j) (q j) ≤ C := by
        simp only [f, ite_eq_left hj, secant_inner]
        exact h.upper j _ hqj hqp
      have h2 : ((q j:ℝ)+p j)/q j ≤ 1+2/d := by
        rw [add_div, div_self hqpos]
        exact add_le_add_right hj.2.2.1 _
      apply ((hw j).bound hqj (by unfold H; omega) hp hp).trans
      rw [← pow_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)
    · simp only [f, ite_eq_right hj]
      positivity
  · filter_upwards [h.reference hd hle hq] with j hj
    exact ite_eq_left (show P j from hj)

/-- Countably many reference lengths can be used on the same
subsequence. The common observation grid is set by p, which need not
be the reference of any of the windows. -/
private theorem simultaneous_window {f : ℕ → ℕ → ℕ → ℕ → ℝ}
    {H : ℕ → ℕ → ℕ} {D : ℕ → ℝ}
    (hw : ∀ m j, Window (H m j) (f m j)) (ha : ∀ j, 0 < a j)
    (hz : Tendsto a atTop (𝓝 0)) (hp : ∀ j, a j * p j = 1)
    (hL : ∀ m j, 2*p j ≤ H m j)
    (hmax : ∀ m, Tendsto (fun j => a j * H m j) atTop atTop)
    (hd : ∀ m j, f m j (p j) (p j) ≤ D m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∃ F : ℝ → ℝ → ℝ,
      ∀ x y, 0 < x → 0 < y → ∀ l t : ℕ → ℕ,
      Tendsto (fun j => a (φ j) * l j) atTop (𝓝 x) →
      Tendsto (fun j => a (φ j) * t j) atTop (𝓝 y) →
      Tendsto (fun j => f m (φ j) (l j) (t j)) atTop (𝓝 (F x y)) := by
  have hpos (m j : ℕ) : 0 < H m j := by
    have h0 : p j ≠ 0 := fun h0 => by simpa [h0] using hp j
    have := hL m j
    omega
  let b m j := envelope (f m j) (H m j)
  have hg (m j : ℕ) : Growth (b m j) := (hw m j).growth (hpos m j)
  have hu (m j : ℕ) : b m j (p j) (p j) ≤ 4*D m :=
    ((hw m j).test (hpos m j) (hL m j)).trans
      (mul_le_mul_of_nonneg_left (hd m j) (by norm_num))
  have hdp (m : ℕ) : 0 ≤ 4 * D m := ((hg m 0).nonneg _ _).trans (hu m 0)
  let V (r : ℕ × TestSide × TestSide) := 4 * D r.1 *
    ((1 + side r.2.1) * (1 + side r.2.2))
  let z (j : ℕ) (r : ℕ × TestSide × TestSide) :=
    b r.1 j (stepIndex (a j) r.2.1) (stepIndex (a j) r.2.2)
  have hbound (j : ℕ) (q : TestSide) : a j * stepIndex (a j) q ≤ side q := by
    rw [mul_comm]
    exact (le_div_iff₀ (ha j)).mp (Nat.floor_le (div_pos (side_pos q) (ha j)).le)
  have hmem (j : ℕ) : z j ∈ Set.univ.pi (fun r => Set.Icc 0 (V r)) := by
    intro r _
    have hge := (ha j).le
    refine ⟨(hg _ _).nonneg _ _,((hg r.1 j).control (hp j) (hu r.1 j) _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (add_le_add_right (hbound j r.2.1) _) (add_le_add_right (hbound j r.2.2) _)
        (by positivity) (add_nonneg zero_le_one (side_pos _).le)) (hdp r.1)
  have hs : IsCompact (Set.univ.pi (fun r => Set.Icc 0 (V r))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g,hg',φ,hφ,ht⟩ := hs.isSeqCompact hmem
  refine ⟨φ,hφ,?_⟩
  intro m
  have ha' (j : ℕ) : 0 < (a ∘ φ) j := ha _
  have hz' : Tendsto (a ∘ φ) atTop (𝓝 0) := hz.comp hφ.tendsto_atTop
  have hm := (hmax m).comp hφ.tendsto_atTop
  obtain ⟨F,hF⟩ := extend_tests (f := b m ∘ φ) (g := fun q => g (m,q))
    (fun j => hg m _) ha' hz' (hdp m) (fun q => hg' (m,q) (Set.mem_univ _))
    (fun q => tendsto_pi_nhds.mp ht (m,q))
  refine ⟨F,?_⟩
  intro x y hx hy l t hl ht'
  exact Window.limit (f := f m ∘ φ) (L := H m ∘ φ)
    (fun j => hw m _) (fun j => hpos m _) ha' hm hl ht' (hF x y hx hy l t hl ht')

/-- Convergence under any physical rounding beyond a threshold d.
All variables here are full lengths, including the reference. -/
def Beyond (B : ℕ → ℕ → ℕ → ℝ) (a : ℕ → ℝ) (p L : ℕ → ℕ)
    (d : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, d < x → d < y → ∀ l t : ℕ → ℕ,
    Tendsto (fun j => a j * l j) atTop (𝓝 x) →
    Tendsto (fun j => a j * t j) atTop (𝓝 y) →
    Tendsto (fun j => secantCost (B j) (p j) (L j) (l j) (t j))
      atTop (𝓝 (F x y))

private theorem limit_offset {q l : ℕ → ℕ} {d x : ℝ}
    (ha : ∀ j, 0 < a j) (hq : Tendsto (fun j => a j * q j) atTop (𝓝 d))
    (hx : d < x) (hl : Tendsto (fun j => a j * l j) atTop (𝓝 x)) :
    (∀ᶠ j in atTop, q j ≤ l j) ∧
    Tendsto (fun j => a j * ((l j-q j:ℕ):ℝ)) atTop (𝓝 (x-d)) := by
  have h0 := (hq.eventually_lt hl hx).mono
    (fun j h => Nat.cast_le.mp (le_of_mul_le_mul_left h.le (ha j)))
  refine ⟨h0,(hl.sub hq).congr' ?_⟩
  filter_upwards [h0] with j hj
  rw [Nat.cast_sub hj, mul_sub]

private theorem beyond_of_window {f : ℕ → ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ} {d : ℝ}
    (ha : ∀ j, 0 < a j) (hq : Tendsto (fun j => a j * p j) atTop (𝓝 d))
    (he : ∀ᶠ j in atTop, f j = shiftedSecant (B j) (p j) (L j))
    (hF : ∀ x y, 0 < x → 0 < y → ∀ l t : ℕ → ℕ,
      Tendsto (fun j => a j * l j) atTop (𝓝 x) →
      Tendsto (fun j => a j * t j) atTop (𝓝 y) →
      Tendsto (fun j => f j (l j) (t j)) atTop (𝓝 (F x y))) :
    Beyond B a p L d (fun x y => F (x-d) (y-d)) := by
  intro x y hx hy l t hl ht
  obtain ⟨hl0,hl1⟩ := limit_offset ha hq hx hl
  obtain ⟨ht0,ht1⟩ := limit_offset ha hq hy ht
  apply (hF _ _ (sub_pos.mpr hx) (sub_pos.mpr hy) _ _ hl1 ht1).congr'
  filter_upwards [hl0,ht0,he] with j hj hk hu
  simp only [hu, shiftedSecant, Nat.add_sub_of_le hj, Nat.add_sub_of_le hk]

private def scale (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

private theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

private theorem scale_le (m : ℕ) : scale m ≤ 1 := by
  unfold scale
  rw [div_le_iff₀ (by positivity)]
  simp

private theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem ScaleData.gather (h : ScaleData B a p L s C) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → ℝ → ℝ → ℝ),
      StrictMono φ ∧
      Beyond (B ∘ φ) (a ∘ φ) (p ∘ φ) (L ∘ φ) 1 (fun x y => F 0 (x-1) (y-1)) ∧
      SlopeBounds (F 0) s ∧ F 0 1 1 ≤ C ∧
      ∀ m, SlopeBounds (F m) 0 ∧ ∃ q H : ℕ → ℕ,
        Beyond (B ∘ φ) (a ∘ φ) q H (scale m)
          (fun x y => F m (x-scale m) (y-scale m)) := by
  let q (m j : ℕ) := ⌊scale m / a j⌋₊
  let H (m j : ℕ) := p j - q m j + L j
  have hq (m : ℕ) : Tendsto (fun j => a j * q m j) atTop (𝓝 (scale m)) :=
    mesh_limit h.pos h.zero _ (scale_pos m)
  have hle (m j : ℕ) : q m j ≤ p j := by
    have ht : a j * q m j ≤ scale m := by
      rw [mul_comm]
      exact (le_div_iff₀ (h.pos j)).mp (Nat.floor_le (div_pos (scale_pos m) (h.pos j)).le)
    exact Nat.cast_le.mp (le_of_mul_le_mul_left ((ht.trans (scale_le m)).trans
      (h.ref j).ge) (h.pos j))
  have hq0 (j : ℕ) : q 0 j = p j := by
    have hh : (1 : ℝ)/a j = p j := by
      rw [div_eq_iff (h.pos j).ne', mul_comm]
      exact (h.ref j).symm
    simp [q,scale,hh]
  choose f hw hu he using fun m : ℕ => h.makeWindow (scale_pos m) (hle m) (hq m)
  have hlen (m j : ℕ) : 2*p j ≤ H m j :=
    (h.large j).trans (Nat.le_add_left _ _)
  have hpos (m j : ℕ) : 0 < H m j :=
    (h.length j).trans_le (Nat.le_add_left _ _)
  have hmax (m : ℕ) : Tendsto (fun j => a j * H m j) atTop atTop :=
    tendsto_atTop_mono (fun j => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_add_left _ _)) (h.pos j).le) h.far
  obtain ⟨φ,hφ,hF⟩ := simultaneous_window (H := H) hw h.pos h.zero h.ref hlen hmax hu
  choose F ht using hF
  have ha' (j : ℕ) : 0 < (a ∘ φ) j := h.pos _
  have hz' : Tendsto (a ∘ φ) atTop (𝓝 0) := h.zero.comp hφ.tendsto_atTop
  have h0 : ∀ᶠ j in atTop, (f 0 ∘ φ) j =
      shiftedSecant ((B ∘ φ) j) ((p ∘ φ) j) ((L ∘ φ) j) := by
    filter_upwards [hφ.tendsto_atTop.eventually (he 0)] with j hj
    simpa only [Function.comp_apply,hq0,Nat.sub_self,zero_add] using hj
  have h1 : Tendsto (fun j => (a ∘ φ) j * (p ∘ φ) j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (h.ref (φ j)).symm
  have hsec := beyond_of_window (B := B ∘ φ) (L := L ∘ φ) (p := p ∘ φ)
    (f := f 0 ∘ φ) ha' h1 h0 (ht 0)
  refine ⟨φ,F,hφ,hsec,?_,?_,?_⟩
  · have hw' (j : ℕ) : Window ((L ∘ φ) j)
        (shiftedSecant ((B ∘ φ) j) ((p ∘ φ) j) ((L ∘ φ) j)) :=
      secant_window (h.concave _) (h.length _)
        ((mul_nonneg h.spos.le (sq_nonneg _)).trans (h.lower _))
    apply Window.bounds hw' (fun _ => h.length _) ha' hz' (h.far.comp hφ.tendsto_atTop)
    · intro j
      simp only [Function.comp_apply]
      rw [secant_outer _ _ (h.length (φ j))]
      exact h.lower _
    · intro x y hx hy l t hl ht'
      apply (ht 0 x y hx hy l t hl ht').congr'
      filter_upwards [h0] with j hj
      rw [← hj]
      rfl
  · apply le_of_tendsto (ht 0 1 1 zero_lt_one zero_lt_one (p ∘ φ) (p ∘ φ) h1 h1)
    filter_upwards [h0] with j hj
    change (f 0 ∘ φ) j ((p ∘ φ) j) ((p ∘ φ) j) ≤ C
    rw [hj, secant_inner]
    have hne : p (φ j) ≠ 0 := fun h0 => by simpa [h0] using h.ref (φ j)
    simpa only [Function.comp_apply,Nat.sub_self,zero_add] using
      h.upper (φ j) (p (φ j)) (Nat.pos_of_ne_zero hne) le_rfl
  · intro m
    refine ⟨?_,q m ∘ φ,H m ∘ φ,?_⟩
    · apply Window.bounds (f := f m ∘ φ) (L := H m ∘ φ) (fun j => hw m _)
        (fun j => hpos m _) ha' hz' ((hmax m).comp hφ.tendsto_atTop) _ (ht m)
      intro j
      rw [zero_mul]
      exact (hw m (φ j)).corner
    · apply beyond_of_window (f := f m ∘ φ) ha' ((hq m).comp hφ.tendsto_atTop) _ (ht m)
      exact hφ.tendsto_atTop.eventually (he m)

private theorem two_planes (B : ℕ → ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (p L q H : ℕ → ℕ) (ha : ∀ j, 0 < a j) :
    ∃ u v w : ℕ → ℝ, ∀ j i k,
      secantCost (B j) (p j) (L j) i k - secantCost (B j) (q j) (H j) i k =
      u j * (a j*i) + v j * (a j*k) + w j := by
  let first (j x t : ℕ) := (B j (x+t) x - B j x x)/t
  let second (j x t : ℕ) := (B j x (x+t) - B j x x)/t
  let corner (j x t : ℕ) := (first j x t + second j x t)*x - B j x x
  refine ⟨fun j => (first j (q j) (H j) - first j (p j) (L j))/a j,
    fun j => (second j (q j) (H j) - second j (p j) (L j))/a j,
    fun j => corner j (p j) (L j) - corner j (q j) (H j), ?_⟩
  intro j i k
  have hc (x y : ℝ) : x/a j * (a j*y) = x*y := by
    rw [← mul_assoc, div_mul_cancel₀ _ (ha j).ne']
  rw [hc,hc]
  simp only [corner, first, second, secantCost]
  ring

private theorem Beyond.extend {F G : ℝ → ℝ → ℝ} {q H : ℕ → ℕ} {d : ℝ}
    (hF : Beyond B a p L 1 F) (hG : Beyond B a q H d G)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0)) (hd : d ≤ 1) :
    ∃ u v w : ℝ, Beyond B a p L d (fun x y => G x y + (u*x + v*y + w)) := by
  let grid j (x : ℝ) := ⌊x/a j⌋₊
  let g j (x : ℝ) := a j * grid j x
  have hg (x : ℝ) (hx : 1 < x) : Tendsto (fun j => g j x) atTop (𝓝 x) :=
    mesh_limit ha hz x (zero_lt_one.trans hx)
  obtain ⟨u,v,w,he⟩ := two_planes B a p L q H ha
  have hlim (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
      Tendsto (fun j => u j * g j x + v j * g j y + w j) atTop (𝓝 (F x y - G x y)) := by
    have ht := (hF x y hx hy _ _ (hg x hx) (hg y hy)).sub
      (hG x y (hd.trans_lt hx) (hd.trans_lt hy) _ _ (hg x hx) (hg y hy))
    exact ht.congr fun j => he j _ _
  obtain ⟨U,V,W,hu,hv,hw,_⟩ :=
    plane_limit (A := fun x y => F x y - G x y) (u := u) (v := v) (w := w) hg hlim
  refine ⟨U,V,W,?_⟩
  intro x y hx hy l t hl ht
  apply ((hG x y hx hy l t hl ht).add (((hu.mul hl).add (hv.mul ht)).add hw)).congr'
  filter_upwards with j
  rw [← he j (l j) (t j)]
  ring

private theorem Beyond.agree {F G : ℝ → ℝ → ℝ} {d r : ℝ}
    (hF : Beyond B a p L d F) (hG : Beyond B a p L r G)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hdx : d < x) (hdy : d < y) (hrx : r < x) (hry : r < y) :
    F x y = G x y :=
  tendsto_nhds_unique (hF x y hdx hdy _ _ (mesh_limit ha hz x hx) (mesh_limit ha hz y hy))
    (hG x y hrx hry _ _ (mesh_limit ha hz x hx) (mesh_limit ha hz y hy))

private theorem SlopeBounds.swap {F : ℝ → ℝ → ℝ} (h : SlopeBounds F s) :
    SlopeBounds (fun x y => F y x) s := by
  refine ⟨?_, fun x x' y hx hxx hy => h.2.2 y x x' hy hx hxx,
    fun x y y' hx hy hyy => h.2.1 y y' x hy hyy hx⟩
  intro x y hx hy
  rw [mul_right_comm]
  exact h.1 y x hy hx

private theorem SlopeBounds.both {F : ℝ → ℝ → ℝ} {τ : ℝ}
    (h : SlopeBounds F s) (hr : Rate F τ) : Rate (fun x y => F y x) τ := by
  obtain ⟨τ',_,ht⟩ := ratio_limit h.swap
  have h1 := hr.1.comp tendsto_atTop_diagonal
  have h2 := ht.1.comp tendsto_atTop_diagonal
  have he : τ = τ' := tendsto_nhds_unique h1 h2
  exact he.symm ▸ ht

private theorem fill_rate {A F : ℝ → ℝ → ℝ} {τ : ℝ}
    (ht : Rate F τ)
    (he : ∀ x y, 1 < x → 1 < y → A x y = F (x-1) (y-1))
    (hm : ∀ m, ∃ (G : ℝ → ℝ → ℝ) (u v w : ℝ), SlopeBounds G 0 ∧
      ∀ x y, scale m < x → scale m < y →
      A x y = G (x-scale m) (y-scale m) + (u*x + v*y + w)) :
    PhysicalRate A 0 τ := by
  have hr : PhysicalRate (fun x y => F (x-1) (y-1)) 1 τ := by
    apply shift_rate
    simpa using ht
  obtain ⟨hj,V,hv,hτ⟩ := hr
  have hfixed (x : ℝ) : ∃ z, 0 < x →
      Tendsto (fun y => A x y / y) atTop (𝓝 z) := by
    by_cases hx : 0 < x
    · obtain ⟨m,hxm⟩ := (scale_zero.eventually_lt_const hx).exists
      obtain ⟨G,u,v,w,hG,hA⟩ := hm m
      obtain ⟨t,_,hgr⟩ := ratio_limit hG
      have hgr' : PhysicalRate (fun x y => G (x-scale m) (y-scale m)) (scale m) t := by
        apply shift_rate
        simpa using hgr
      obtain ⟨_,U,hu,_⟩ := hgr'
      refine ⟨U x + v,fun _ => ?_⟩
      have hz : Tendsto (fun y => (u*x+w)/y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hb := ((hu x hxm).add hz).add_const v
      rw [add_zero] at hb
      apply hb.congr'
      filter_upwards [eventually_gt_atTop (scale m)] with y hy
      have hne := (lt_trans (scale_pos m) hy).ne'
      rw [hA x y hxm hy]
      field_simp
      ring
    · exact ⟨0,fun h => (hx h).elim⟩
  choose U hu using hfixed
  refine ⟨hj.congr' ?_,U,hu,hτ.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop ((2,2) : ℝ × ℝ)] with z hz
    rw [he z.1 z.2 (lt_of_lt_of_le (by norm_num) hz.1) (lt_of_lt_of_le (by norm_num) hz.2)]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hh : Tendsto (fun y => A x y / y) atTop (𝓝 (V x)) := by
      apply (hv x hx).congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      rw [he x y hx hy]
    rw [tendsto_nhds_unique hh (hu x (zero_lt_one.trans hx))]

/-- At each cutoff use the same far side p+L. A single mixed lower
bound there, and upper tests up to p, give convergence at every positive
physical size in one fixed affine scheme. Both iterated coefficients
and the joint one agree. -/
theorem all_sizes_of_inner
    (hc : ∀ j, ConcaveTo (B j) (p j + L j))
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hs : 0 < s) (hC : 0 ≤ C)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ mixedCost (B j) (p j) (L j))
    (hup : ∀ j q, 0 < q → q ≤ p j → innerCost (B j) q (p j-q+L j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      Beyond (B ∘ φ) (a ∘ φ) (p ∘ φ) (L ∘ φ) 0 A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 0 τ ∧ PhysicalRate (fun x y => A y x) 0 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  have h : ScaleData B a p L s C := ⟨hc,ha,hz,hp,hL,hmax,hs,hC,hlow,hup⟩
  obtain ⟨φ,F,hφ,hsec,hb,h1,hg⟩ := h.gather
  have ha' (j : ℕ) : 0 < (a ∘ φ) j := ha _
  have hz' : Tendsto (a ∘ φ) atTop (𝓝 0) := hz.comp hφ.tendsto_atTop
  have hsmall (m : ℕ) : ∃ u v w : ℝ,
      Beyond (B ∘ φ) (a ∘ φ) (p ∘ φ) (L ∘ φ) (scale m)
        (fun x y => F m (x-scale m) (y-scale m) + (u*x + v*y + w)) := by
    obtain ⟨q,H,hq⟩ := (hg m).2
    exact hsec.extend hq ha' hz' (scale_le m)
  choose u v w hu using hsmall
  have hchoice (x y : ℝ) : ∃ m, 0 < x → 0 < y → scale m < x ∧ scale m < y := by
    by_cases hx : 0 < x
    · by_cases hy : 0 < y
      · obtain ⟨m,hm⟩ := (scale_zero.eventually_lt_const (lt_min hx hy)).exists
        exact ⟨m,fun _ _ => lt_min_iff.mp hm⟩
      · exact ⟨0,fun _ h => (hy h).elim⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose m hm using hchoice
  let J (k : ℕ) (x y : ℝ) := F k (x-scale k) (y-scale k) + (u k*x + v k*y + w k)
  let A (x y : ℝ) := J (m x y) x y
  have hA : Beyond (B ∘ φ) (a ∘ φ) (p ∘ φ) (L ∘ φ) 0 A := by
    intro x y hx hy
    exact hu _ x y (hm x y hx hy).1 (hm x y hx hy).2
  have he (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
      A x y = F 0 (x-1) (y-1) :=
    hA.agree hsec ha' hz' (zero_lt_one.trans hx) (zero_lt_one.trans hy)
      (zero_lt_one.trans hx) (zero_lt_one.trans hy) hx hy
  have he' (k : ℕ) (x y : ℝ) (hx : scale k < x) (hy : scale k < y) :
      A x y = J k x y :=
    hA.agree (hu k) ha' hz' ((scale_pos k).trans hx) ((scale_pos k).trans hy)
      ((scale_pos k).trans hx) ((scale_pos k).trans hy) hx hy
  obtain ⟨τ,hτ,hr⟩ := ratio_limit hb
  refine ⟨φ,A,τ,hφ,hA,hs.trans_le hτ,hτ,(rate_bound_one hb hr).trans h1,
    fill_rate hr he ?_,fill_rate (hb.both hr) (fun x y hx hy => he y x hy hx) ?_,?_⟩
  · exact fun k => ⟨F k,u k,v k,w k,(hg k).1,he' k⟩
  · intro k
    refine ⟨fun x y => F k y x,v k,u k,w k,(hg k).1.swap,?_⟩
    intro x y hx hy
    rw [he' k y x hy hx]
    unfold J
    ring
  · intro x y hx hy
    rw [he x y hx hy, mul_right_comm]
    exact hb.1 _ _ (sub_pos.mpr hx) (sub_pos.mpr hy)

end Scale

/-- The upper tests through the reference and a single outer lower test
give the full positive quadrant for the fundamental Wilson loop in even
periodic limit states. -/
theorem all_sizes_wilson {N : ℕ} [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {P : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)} {β a : ℕ → ℝ}
    {p L : ℕ → ℕ} {s C : ℝ}
    (hP : ∀ j, IsEvenPeriodicLimit N (β j) (P j)) (hβ : ∀ j, 0 < β j)
    (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hs : 0 < s) (hC : 0 ≤ C)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ mixedCost (cost (P j) μ ν) (p j) (L j))
    (hup : ∀ j q, 0 < q → q ≤ p j →
      innerCost (cost (P j) μ ν) q (p j-q+L j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      Beyond (fun j => cost (P (φ j)) μ ν) (a ∘ φ) (p ∘ φ) (L ∘ φ) 0 A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 0 τ ∧ PhysicalRate (fun x y => A y x) 0 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  refine all_sizes_of_inner (B := fun j => cost (P j) μ ν) (fun j => ?_)
    ha hz hp hL hmax hs hC hlow hup
  constructor
  · exact fun y _ x _ => cost_concave (hP j) (hβ j) hμν y x
  · intro x _ y _
    simp only [cost_swap (P := P j) (μ := μ) (ν := ν)]
    exact cost_concave (hP j) (hβ j) hμν.symm x y

/-- The same theorem with only finite Wilson integrals. All thresholds
are tested within the two in-plane periods, with no wrapping. -/
theorem all_sizes_torus (N : ℕ) [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {Q : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (Q j i)]
    {β a : ℕ → ℝ} {p L : ℕ → ℕ} {s C : ℝ}
    (he : ∀ j, Even (Q j μ)) (he' : ∀ j, Even (Q j ν))
    (hm : ∀ j, p j + L j < Q j μ) (hn : ∀ j, p j + L j < Q j ν)
    (hβ : ∀ j, 0 < β j) (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1) (hL : ∀ j, 2 * p j ≤ L j)
    (hmax : Tendsto (fun j => a j * L j) atTop atTop)
    (hs : 0 < s) (hC : 0 ≤ C)
    (hlow : ∀ j, s * (a j * L j)^2 ≤ mixedCost (boxCost N (Q j) (β j) μ ν) (p j) (L j))
    (hup : ∀ j q, 0 < q → q ≤ p j →
      innerCost (boxCost N (Q j) (β j) μ ν) q (p j-q+L j) ≤ C) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      Beyond (fun j => boxCost N (Q (φ j)) (β (φ j)) μ ν) (a ∘ φ) (p ∘ φ) (L ∘ φ) 0 A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 0 τ ∧ PhysicalRate (fun x y => A y x) 0 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  refine all_sizes_of_inner (B := fun j => boxCost N (Q j) (β j) μ ν) (fun j => ?_)
    ha hz hp hL hmax hs hC hlow hup
  have h1 : p j ≠ 0 := fun h0 => by simpa [h0] using hp j
  have h2 := hL j
  have h3 := hm j
  exact boxCost_concave N hμν (hβ j) (he j) (he' j) (by omega) (hm j) (hn j)

/-! ## Selecting a scale by the first failed inner test -/

open Classical in
/-- Prefix widths with a uniform inner-cost bound and room for the doubled square. -/
def accepted (A : ℕ → ℕ → ℝ) (R : ℕ) (C : ℝ) : Finset ℕ :=
  (Finset.range (R+1)).filter (fun p => 3*p ≤ R ∧
    ∀ q : ℕ, 0 < q → q ≤ p → innerCost A q (R-q) ≤ C)

theorem accepted_nonempty (A : ℕ → ℕ → ℝ) (R : ℕ) (C : ℝ) :
    (accepted A R C).Nonempty := by
  refine ⟨0,?_⟩
  simp only [accepted, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega,by omega,fun q h h' => by omega⟩

/-- Largest p with 3p ≤ R before any strictly excessive inner cost.
The choice zero is allowed when even the first test fails. -/
def selectedWidth (A : ℕ → ℕ → ℝ) (R : ℕ) (C : ℝ) : ℕ :=
  (accepted A R C).max' (accepted_nonempty A R C)

theorem selectedWidth_spec (A : ℕ → ℕ → ℝ) (R : ℕ) (C : ℝ) (k : ℕ) :
    k ≤ selectedWidth A R C ↔ 3*k ≤ R ∧
      ∀ q : ℕ, 0 < q → q ≤ k → innerCost A q (R-q) ≤ C := by
  have hm : selectedWidth A R C ∈ accepted A R C := Finset.max'_mem _ _
  simp only [accepted, Finset.mem_filter, Finset.mem_range] at hm
  constructor
  · intro hk
    exact ⟨by omega, fun q h h' => hm.2.2 q h (h'.trans hk)⟩
  · intro hk
    apply Finset.le_max'
    simp only [accepted, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega,hk⟩

/-- A threshold chosen from finite Wilson data automatically enforces
the upper hypotheses. The one remaining cost inequality is at the far
corner. The lattice scale and the physical outer side must both grow. -/
theorem selected_torus (N : ℕ) [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {Q : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (Q j i)]
    {β a : ℕ → ℝ} {p R : ℕ → ℕ} {s C : ℝ}
    (he : ∀ j, Even (Q j μ)) (he' : ∀ j, Even (Q j ν))
    (hm : ∀ j, R j < Q j μ) (hn : ∀ j, R j < Q j ν)
    (hβ : ∀ j, 0 < β j) (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
    (hp : ∀ j, a j * p j = 1)
    (hsel : ∀ j, p j = selectedWidth (boxCost N (Q j) (β j) μ ν) (R j) C)
    (hmax : Tendsto (fun j => a j * ((R j-p j:ℕ):ℝ)) atTop atTop)
    (hs : 0 < s) (hC : 0 ≤ C)
    (hlow : ∀ j, s * (a j * ((R j-p j:ℕ):ℝ))^2 ≤
      mixedCost (boxCost N (Q j) (β j) μ ν) (p j) (R j-p j)) :
    ∃ (φ : ℕ → ℕ) (A : ℝ → ℝ → ℝ) (τ : ℝ), StrictMono φ ∧
      Beyond (fun j => boxCost N (Q (φ j)) (β (φ j)) μ ν) (a ∘ φ) (p ∘ φ)
        (fun j => R (φ j)-p (φ j)) 0 A ∧
      0 < τ ∧ s ≤ τ ∧ τ ≤ C ∧ PhysicalRate A 0 τ ∧ PhysicalRate (fun x y => A y x) 0 τ ∧
      ∀ x y, 1 < x → 1 < y → s * (x-1) * (y-1) ≤ A x y := by
  have hh (j : ℕ) := (selectedWidth_spec _ _ _ _).mp (hsel j).le
  refine all_sizes_torus N hμν (L := fun j => R j-p j) he he' ?_ ?_
    hβ ha hz hp ?_ hmax hs hC hlow ?_
  · intro j
    have := (hh j).1
    have := hm j
    omega
  · intro j
    have := (hh j).1
    have := hn j
    omega
  · intro j
    have := (hh j).1
    omega
  · intro j q hq hqp
    have h := (hh j).1
    rw [show p j-q+(R j-p j) = R j-q by omega]
    exact (hh j).2 q hq hqp

/-! ## A quantitative lower bound on the number of links per unit -/

private theorem cost_from_unit {A : ℕ → ℕ → ℝ} {R : ℕ}
    (hc : ConcaveTo A R) (h0 : ∀ n, A 0 n = 0) (h1 : ∀ n, A n 0 = 0)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmR : m ≤ R) (hnR : n ≤ R) :
    A m n ≤ A 1 1 * m * n := by
  have h := chords_of_local (hc.1 n hnR) 0 1 m (by omega) hm hmR
  have h' := chords_of_local (hc.2 1 (by omega)) 0 1 n (by omega) hn hnR
  simp only [h0,h1,Nat.cast_zero,Nat.cast_one,sub_zero,zero_mul,zero_add,mul_one] at h h'
  linarith only [h,mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

private theorem initial_test {A : ℕ → ℕ → ℝ} {R q : ℕ}
    (hc : ConcaveTo A R) (h0 : ∀ n, A 0 n = 0) (h1 : ∀ n, A n 0 = 0)
    (hp : ∀ m n, m ≤ R → n ≤ R → 0 ≤ A m n)
    (hq : 0 < q) (hR : 3*q ≤ R) :
    innerCost A q (R-q) ≤ 4 * (q:ℝ)^2 * A 1 1 := by
  have ht := cost_from_unit hc h0 h1 (by omega : 0 < q+q) (by omega : 0 < q+q)
    (by omega) (by omega)
  have hr : 2*(q:ℝ) ≤ ((R-q:ℕ):ℝ) := by exact_mod_cast (by omega : 2*q ≤ R-q)
  have hl : 0 < ((R-q:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < R-q)
  have hu : -(A q q) ≤ (A R q + A q R - 2*A q q)*q/((R-q:ℕ):ℝ) := by
    rw [le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hr (hp q q (by omega) (by omega)),
      mul_nonneg (hp R q le_rfl (by omega)) (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      mul_nonneg (hp q R (by omega) le_rfl) (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  unfold innerCost
  rw [Nat.add_sub_of_le (by omega : q ≤ R)]
  push_cast at ht
  linarith only [ht,hu]

private theorem log_cost_bound {u x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) (hu : 1-x ≤ u) :
    -Real.log u ≤ 2*x := by
  have hpos : 0 < u := by linarith
  rw [← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans
  rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
  linarith only [mul_nonneg (sub_nonneg.mpr hx) hx0,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*x+1 by positivity)]

section Width

variable {N : ℕ} [NeZero N] {Q : Fin 4 → ℕ} [∀ i, NeZero (Q i)]
  {β : ℝ} {μ ν : Fin 4}

theorem boxMean_le_one (m n : ℕ) : boxMean N Q β μ ν m n ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  let tr (U : GaugeConfig N Q) := (rectangleHolonomy U 0 μ ν m n).1.trace.re
  have htr : Continuous tr := by
    have hc : Continuous (fun U : GaugeConfig N Q => rectangleHolonomy U 0 μ ν m n) :=
      (((continuous_straightHolonomy μ m 0).mul (continuous_straightHolonomy ν n _)).mul
        (continuous_straightHolonomy μ m _).inv).mul (continuous_straightHolonomy ν n 0).inv
    exact Complex.continuous_re.comp (continuous_subtype_val.comp hc).matrix_trace
  have hw : Continuous (boltzmannWeight (N := N) (L := Q) β) := continuous_boltzmannWeight β
  rw [boxMean, div_le_iff₀ hn, one_mul, wilsonExpectation,
    div_le_iff₀ (partitionFunction_pos N Q β), partitionFunction, ← integral_const_mul]
  apply integral_mono
    ((htr.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro U
  exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (abs_re_trace_le_dim_of_mem_unitaryGroup
    (Matrix.specialUnitaryGroup_le_unitaryGroup (rectangleHolonomy U 0 μ ν m n).2)))
    (Real.exp_pos _).le

/-- Explicit inclusion of all sufficiently short widths, using only a
one-plaquette lower bound (proved separately by the Gaussian kernel). -/
theorem selectedWidth_lower (hμν : μ ≠ ν) (hβ : 0 < β)
    (he : Even (Q μ)) (he' : Even (Q ν)) (h4 : 4 ≤ Q μ)
    {R k : ℕ} {C : ℝ} (hm : R < Q μ) (hn : R < Q ν)
    (hweak : 2*(N:ℝ)^2 ≤ β) (hfloor : 1 - (N:ℝ)^2 / β ≤ boxMean N Q β μ ν 1 1)
    (hk : 3*k ≤ R) (hs : 8*(k:ℝ)^2*N^2 ≤ C*β) :
    k ≤ selectedWidth (boxCost N Q β μ ν) R C := by
  refine (selectedWidth_spec _ _ _ _).mpr ⟨hk,?_⟩
  intro q hq hqk
  have hl : boxCost N Q β μ ν 1 1 ≤ 2*((N:ℝ)^2/β) :=
    log_cost_bound (by positivity) ((div_le_iff₀ hβ).mpr (by linarith)) hfloor
  have hh : ∀ m n, m ≤ R → n ≤ R → 0 ≤ boxCost N Q β μ ν m n := by
    intro m n hm' hn'
    exact neg_nonneg.mpr (Real.log_nonpos
      (boxMean_pos hμν hβ he he' h4 (hm'.trans_lt hm) (hn'.trans_lt hn)).le
      (boxMean_le_one _ _))
  refine (initial_test (boxCost_concave N hμν hβ he he' h4 hm hn)
    (by intro n; rw [boxCost, boxMean_axis, Real.log_one, neg_zero])
    (by intro n; rw [boxCost, boxMean_swap, boxMean_axis, Real.log_one, neg_zero])
    hh hq (by omega)).trans ?_
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*(q:ℝ)^2)).trans
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hβ]
  calc
    _ = 8*(q:ℝ)^2*N^2 := by ring
    _ ≤ 8*(k:ℝ)^2*N^2 := by gcongr
    _ ≤ _ := hs

end Width

theorem selectedWidth_tendsto (N : ℕ) [NeZero N] {μ ν : Fin 4} (hμν : μ ≠ ν)
    {Q : ℕ → Fin 4 → ℕ} [∀ j i, NeZero (Q j i)]
    {β : ℕ → ℝ} {R : ℕ → ℕ} {C : ℝ}
    (he : ∀ j, Even (Q j μ)) (he' : ∀ j, Even (Q j ν))
    (hm : ∀ j, R j < Q j μ) (hn : ∀ j, R j < Q j ν)
    (hβ : Tendsto β atTop atTop) (hR : Tendsto R atTop atTop) (hC : 0 < C)
    (hfloor : ∀ j, 4 ≤ Q j μ → 0 < β j →
      1 - (N:ℝ)^2 / β j ≤ boxMean N (Q j) (β j) μ ν 1 1) :
    Tendsto (fun j => selectedWidth (boxCost N (Q j) (β j) μ ν) (R j) C) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hβ.eventually_gt_atTop 0, hβ.eventually_ge_atTop (2*(N:ℝ)^2),
    hβ.eventually_ge_atTop (8*(k:ℝ)^2*N^2/C), hR.eventually_ge_atTop (3*k),
    hR.eventually_ge_atTop 4] with j hb hw hs hk h4
  have h4' : 4 ≤ Q j μ := h4.trans (hm j).le
  exact selectedWidth_lower hμν hb (he j) (he' j) h4' (hm j) (hn j) hw
    (hfloor j h4' hb) hk (by rw [mul_comm C]; exact (div_le_iff₀ hC).mp hs)
end WilsonScreening
