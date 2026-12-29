module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StringTension
public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.ElectricRectangles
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

private theorem Shape.control {f : ℕ → ℕ → ℝ} (h : Shape f)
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
    {p : ℕ → ℕ} {C : ℝ} (h : ∀ j, Shape (f j)) (ha : ∀ j, 0 < a j)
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

private theorem scaled_cross {f : ℕ → ℕ → ℝ} (h : Shape f) (a : ℝ)
    {i l j t : ℕ} (hi : i ≤ l) (hj : j ≤ t) :
    f l t * ((a*i)*(a*j)) ≤ f i j * ((a*l)*(a*t)) := by
  linarith only [mul_le_mul_of_nonneg_right (h.cross hi hj) (sq_nonneg a)]

private theorem extend_tests {f : ℕ → ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    {g : TestSide × TestSide → ℝ} {C : ℝ}
    (h : ∀ j, Shape (f j)) (ha : ∀ j, 0 < a j) (hz : Tendsto a atTop (𝓝 0))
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
  obtain ⟨φ,g,hφ,hg,ht⟩ := select_tests hf ha hp hC
  let a' := a ∘ φ
  have ha' (j : ℕ) : 0 < a' j := ha _
  have hz' : Tendsto a' atTop (𝓝 0) := hz.comp hφ.tendsto_atTop
  have hp' (j : ℕ) : a' j * p (φ j) = 1 := hp _
  obtain ⟨F,hF⟩ := extend_tests (f := f ∘ φ) (fun j => hf (φ j))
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

end WilsonScreening
