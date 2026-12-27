module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Four-dimensional lattice integrals for the magnetic rectangle response

Use the heat integral of four independent copies of the one-coordinate
symbol 2 - 2 cos p. The two integration identities operate on convergent
moments. No separate logarithmically divergent integrals are introduced.

The inputs `neutral` and `charged` are explicit lists of heat moments.
Their derivation from the lattice Hessian is external. The interval
bounds from those lists use integer identities, integration by parts,
and an axis recurrence with an explicit remainder.
-/

@[expose] public section
noncomputable section
namespace RectangleResponse
open MeasureTheory Real Set Filter Topology

def w (p : ℝ) := 2-2*cos p
def integrand (a : ℕ) (t p : ℝ) := w p ^ a * exp (-(t*w p))
def heat (a : ℕ) (t : ℝ) := (∫ p in (0:ℝ)..π, integrand a t p) / π

theorem w_nonneg (p : ℝ) : 0 ≤ w p := by unfold w; linarith [cos_le_one p]
theorem weight (a : ℕ) (t p : ℝ) : 0 ≤ integrand a t p :=
  mul_nonneg (pow_nonneg (w_nonneg _) _) (exp_pos _).le

@[fun_prop] theorem w_cont : Continuous w := by unfold w; fun_prop
@[fun_prop] theorem i_cont (a : ℕ) (t : ℝ) : Continuous (integrand a t) := by
  unfold integrand
  fun_prop

theorem heat_nonneg (a : ℕ) (t : ℝ) : 0 ≤ heat a t :=
  div_nonneg (intervalIntegral.integral_nonneg pi_pos.le (fun p _ => weight a t p)) pi_pos.le

theorem heat_deriv (a : ℕ) (t : ℝ) : HasDerivAt (heat a) (-heat (a+1) t) t := by
  let D := fun x p => -integrand (a+1) x p
  let s := Ioi (t-1)
  have h : HasDerivAt (fun x => ∫ p in (0:ℝ)..π, integrand a x p)
      (∫ p in (0:ℝ)..π, D t p) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := integrand a) (F' := D) (bound := integrand (a+1) (t-1))
      (show s ∈ 𝓝 t from Ioi_mem_nhds (by linarith))
      (Eventually.of_forall fun x => (i_cont a x).aestronglyMeasurable)
      ((i_cont a t).intervalIntegrable _ _)
      (by exact (i_cont _ _).neg.aestronglyMeasurable) ?_
      ((i_cont _ _).intervalIntegrable _ _) ?_).2
    · filter_upwards with p
      intro _ x hx
      dsimp [D]
      rw [abs_neg, abs_of_nonneg (weight _ _ _)]
      unfold integrand
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (w_nonneg _) _)
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (le_of_lt hx) (w_nonneg p)))
    · filter_upwards with p
      intro _ x _
      have h := (((hasDerivAt_id' x).mul_const (w p)).neg.exp).const_mul (w p ^ a)
      convert! h using 1
      simp only [D, integrand, Pi.neg_apply]
      rw [pow_succ]
      ring
  dsimp [D] at h
  rw [intervalIntegral.integral_neg] at h
  unfold heat
  simpa only [neg_div] using! h.div_const π

@[fun_prop] theorem heat_cont (a : ℕ) : Continuous (heat a) :=
  continuous_iff_continuousAt.mpr (fun t => (heat_deriv a t).continuousAt)

theorem angular (a : ℕ) (t : ℝ) :
    (2*a+1)*heat a t - ((a:ℝ)+1)/2*heat (a+1) t =
      2*t*heat (a+1) t - t/2*heat (a+2) t := by
  let g := fun x => sin x * integrand a t x
  let k := fun x => ((2*a+1)*integrand a t x - ((a:ℝ)+1)/2*integrand (a+1) t x) -
      (2*t*integrand (a+1) t x - t/2*integrand (a+2) t x)
  have hd (x : ℝ) : HasDerivAt g (k x) x := by
    have hw : HasDerivAt w (2*sin x) x := by
      convert! (hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_cos x).const_mul 2) using 1
      ring
    have hy := (hasDerivAt_sin x).mul ((hw.pow a).mul ((hw.const_mul t).neg.exp))
    convert! hy using 1
    have he : sin x ^ 2 = w x - w x ^ 2/4 := by
      unfold w
      nlinarith [sin_sq_add_cos_sq x]
    have hc : cos x = 1-w x/2 := by unfold w; ring
    simp only [k, integrand, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]
    rw [hc]
    cases a with
    | zero =>
      norm_num
      linear_combination 2*t * exp (-(t*w x)) * he
    | succ a =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      linear_combination -2*((a+1:ℝ) - t*w x)*w x^a*exp (-(t*w x))*he
  have hh : (∫ x in (0:ℝ)..π, k x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous k by dsimp [k]; fun_prop).intervalIntegrable _ _)]
    simp [g]
  dsimp [k] at hh
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_sub] at hh
  · simp only [intervalIntegral.integral_const_mul] at hh
    unfold heat
    field_simp
    linarith
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

@[simp] theorem heat_init : heat 0 0 = 1 := by
  simp [heat, integrand, pi_ne_zero]

/-- A heat bound from the single angular integration by parts. -/
theorem heat_decay (t : ℝ) (ht : 0 ≤ t) : (1+4*t)*(heat 0 t)^2 ≤ 1 := by
  let f := fun s => (1+4*s)*(heat 0 s)^2
  let f' := fun s => 4*(heat 0 s)^2-(1+4*s)*2*(heat 0 s)*(heat 1 s)
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    convert! (((hasDerivAt_id' x).const_mul 4).const_add 1).mul ((heat_deriv 0 x).pow 2) using 1
    simp [f']
    ring
  have hm : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici _)
      (by dsimp [f]; fun_prop) (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    have hpos : 0 ≤ x := interior_subset hx
    have h1 := angular 0 x
    norm_num at h1
    have h2 : heat 0 x - (1/2+2*x)*heat 1 x ≤ 0 := by
      nlinarith only [h1, mul_nonneg hpos (heat_nonneg 2 x)]
    dsimp [f']
    linarith only [mul_nonpos_of_nonneg_of_nonpos (heat_nonneg 0 x) h2]
  simpa [f] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

def K (a : ℕ) : ℝ := a.factorial * 2^a
theorem K_pos (a : ℕ) : 0 < K a := by unfold K; positivity

theorem heat_upper (a : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t^a * heat a t ≤ K a * heat 0 (t/2) := by
  unfold heat
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro p _
  let y := (t/2)*w p
  have hy : 0 ≤ y := mul_nonneg (by positivity) (w_nonneg p)
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < a.factorial)).mp
    (Real.pow_div_factorial_le_exp y hy a)
  calc
    _ = (y^a * 2^a) * exp (-(t*w p)) := by
      rw [← mul_pow]
      have e : y*2=t*w p := by dsimp [y]; ring
      rw [e, mul_pow]
      unfold integrand
      ring
    _ ≤ (exp y * a.factorial * 2^a) * exp (-(t*w p)) := by gcongr
    _ = _ := by
      rw [mul_assoc (exp y), mul_comm (exp y), mul_assoc, ← exp_add,
        show y + -(t*w p) = -(t/2*w p) by dsimp [y]; ring]
      simp only [K, integrand, pow_zero, one_mul]

def quad (a b c d : ℕ) (t : ℝ) := heat a t * heat b t * heat c t * heat d t

theorem q_nonneg (a b c d : ℕ) (t : ℝ) : 0 ≤ quad a b c d t :=
  mul_nonneg (mul_nonneg (mul_nonneg (heat_nonneg _ _) (heat_nonneg _ _))
    (heat_nonneg _ _)) (heat_nonneg _ _)

@[fun_prop] theorem q_cont (a b c d : ℕ) : Continuous (quad a b c d) := by
  unfold quad
  fun_prop

theorem quad_upper (a b c d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t^(a+b+c+d+2) * quad a b c d t ≤ K a * K b * K c * K d := by
  have hy : t * (heat 0 (t/2))^2 ≤ 1 := by
    nlinarith only [heat_decay (t/2) (by positivity), sq_nonneg (heat 0 (t/2)),
      mul_nonneg ht (sq_nonneg (heat 0 (t/2)))]
  have he (n : ℕ) := mul_nonneg (pow_nonneg ht n) (heat_nonneg n t)
  have hp (n : ℕ) := mul_nonneg (K_pos n).le (heat_nonneg 0 (t/2))
  calc
    _ = t^2 * (t^a * heat a t * (t^b * heat b t) * (t^c * heat c t) *
        (t^d * heat d t)) := by simp only [quad, pow_add]; ring
    _ ≤ t^2 * (K a * heat 0 (t/2) * (K b * heat 0 (t/2)) *
        (K c * heat 0 (t/2)) * (K d * heat 0 (t/2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul (mul_le_mul (heat_upper _ _ ht) (heat_upper _ _ ht)
          (he _) (hp _)) (heat_upper _ _ ht) (he _) (mul_nonneg (hp _) (hp _)))
        (heat_upper _ _ ht) (he _) (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)))
        (sq_nonneg _)
    _ = (K a * K b * K c * K d) * (t * (heat 0 (t/2))^2)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (mul_nonneg (K_pos _).le (K_pos _).le) (K_pos _).le) (K_pos _).le)
      (pow_le_one₀ (by positivity) hy)

def g (k a b c d : ℕ) (t : ℝ) := t^k * quad a b c d t
def cap (a b c d : ℕ) := K a * K b * K c * K d
def raw (k a b c d : ℕ) := ∫ t in Ioi (0:ℝ), g k a b c d t

def M : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, a,b,c,d => quad a b c d 0
  | k+1, a,b,c,d => raw k a b c d / (k.factorial : ℝ)

@[fun_prop] theorem g_cont (k a b c d : ℕ) : Continuous (g k a b c d) := by
  unfold g
  fun_prop

theorem g_le {k a b c d : ℕ} (t : ℝ) (ht : 1 ≤ t) (hk : k ≤ a+b+c+d+2) :
    g k a b c d t ≤ cap a b c d :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hk) (q_nonneg _ _ _ _ _)).trans
    (quad_upper _ _ _ _ _ (by linarith))

theorem g_int (k a b c d : ℕ) (hk : k ≤ a+b+c+d) :
    IntegrableOn (g k a b c d) (Ioi (0:ℝ)) := by
  have hu : Ioi (0:ℝ) ⊆ Icc (0:ℝ) 1 ∪ Ioi 1 := by
    intro x hx
    simp only [mem_union,mem_Icc,mem_Ioi] at *
    rcases le_or_gt x 1 with h|h
    · exact Or.inl ⟨hx.le,h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (integrableOn_union.mpr ⟨(g_cont _ _ _ _ _).integrableOn_Icc,?_⟩) hu
  have hc := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul (cap a b c d)
  refine hc.mono' (g_cont _ _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h := mem_Ioi.mp hx
  have hpos : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g k a b c d x from
    mul_nonneg (by positivity) (q_nonneg _ _ _ _ _)), Real.rpow_neg hpos.le, Real.rpow_two,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  convert g_le (k := k+2) (a := a) (b := b) (c := c) (d := d) x h.le (by omega) using 1
  unfold g
  rw [pow_add]
  ring

theorem g_vanish (k a b c d : ℕ) (hk : k ≤ a+b+c+d+1) :
    Tendsto (g k a b c d) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := cap a b c d)).div_atTop tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg (by positivity) (q_nonneg _ _ _ _ _)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [le_div_iff₀ (by exact (show (0:ℝ) < 1 by norm_num).trans_le hx)]
    convert g_le (k := k+1) (a := a) (b := b) (c := c) (d := d) x hx (by omega) using 1
    unfold g
    rw [pow_succ, id_eq]
    ring

def raised (k a b c d : ℕ) (t : ℝ) :=
  g k (a+1) b c d t + g k a (b+1) c d t + g k a b (c+1) d t + g k a b c (d+1) t

theorem raised_int (k a b c d : ℕ) (hk : k ≤ a+b+c+d+1) :
    IntegrableOn (raised k a b c d) (Ioi (0:ℝ)) := by
  unfold raised
  exact (((g_int _ _ _ _ _ (by omega)).add (g_int _ _ _ _ _ (by omega))).add
    (g_int _ _ _ _ _ (by omega))).add (g_int _ _ _ _ _ (by omega))

theorem raised_eval (k a b c d : ℕ) (hk : k ≤ a+b+c+d+1) :
    (∫ t in Ioi (0:ℝ), raised k a b c d t) =
    raw k (a+1) b c d + raw k a (b+1) c d + raw k a b (c+1) d + raw k a b c (d+1) := by
  unfold raised raw
  have h1 := g_int k (a+1) b c d (by omega)
  have h2 := g_int k a (b+1) c d (by omega)
  have h3 := g_int k a b (c+1) d (by omega)
  have h4 := g_int k a b c (d+1) (by omega)
  erw [← integral_add h1 h2, ← integral_add (h1.add h2) h3,
    ← integral_add ((h1.add h2).add h3) h4]
  rfl

theorem quad_deriv (a b c d : ℕ) (t : ℝ) :
    HasDerivAt (quad a b c d) (-(raised 0 a b c d t)) t := by
  convert! (((heat_deriv a t).mul (heat_deriv b t)).mul (heat_deriv c t)).mul
    (heat_deriv d t) using 1
  simp only [Pi.mul_apply, raised, g, quad, pow_zero]
  ring

/-- Multiplication by the sum of the four symbols lowers the
denominator degree. The k=0 case retains the endpoint contribution. -/
theorem shift (k a b c d : ℕ) (hk : k ≤ a+b+c+d+1) :
    M k a b c d = M (k+1) (a+1) b c d + M (k+1) a (b+1) c d +
      M (k+1) a b (c+1) d + M (k+1) a b c (d+1) := by
  have hh := raised_int k a b c d hk
  have he := raised_eval k a b c d hk
  have ht := g_vanish k a b c d hk
  cases k with
  | zero =>
    have hd (t : ℝ) : HasDerivAt (g 0 a b c d) (-raised 0 a b c d t) t := by
      unfold g
      simpa only [pow_zero, one_mul] using! quad_deriv a b c d t
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hh.neg ht
    rw [integral_neg, he] at hi
    simp [M]
    simp only [g,pow_zero,one_mul] at hi
    linarith
  | succ k =>
    have hd (t : ℝ) : HasDerivAt (g (k+1) a b c d)
        (((k+1:ℕ):ℝ)*g k a b c d t - raised (k+1) a b c d t) t := by
      convert! ((hasDerivAt_id' t).pow (k+1)).mul (quad_deriv a b c d t) using 1
      simp only [g, raised, Pi.pow_apply, Nat.add_sub_cancel, pow_zero]
      ring
    have h1 := (g_int k a b c d (by omega)).const_mul ((k+1:ℕ):ℝ)
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) (h1.sub hh) ht
    rw [integral_sub h1 hh, integral_const_mul, he, show g (k+1) a b c d 0 = 0 by simp [g]] at hi
    simp only [M, Nat.factorial_succ, Nat.cast_mul]
    unfold raw at *
    field_simp
    linarith

theorem ibp (k a b c d : ℕ) (hk : k ≤ a+b+c+d) :
    (2*(a:ℝ)+1)*M (k+1) a b c d - ((a:ℝ)+1)/2*M (k+1) (a+1) b c d =
      2*((k:ℝ)+1)*M (k+2) (a+1) b c d - ((k:ℝ)+1)/2*M (k+2) (a+2) b c d := by
  have h (t : ℝ) :
      (2*(a:ℝ)+1)*g k a b c d t - ((a:ℝ)+1)/2*g k (a+1) b c d t =
      2*g (k+1) (a+1) b c d t - 1/2*g (k+1) (a+2) b c d t := by
    simp only [g, quad, pow_succ]
    linear_combination t^k * heat b t * heat c t * heat d t * angular a t
  have h1 := (g_int k a b c d hk).const_mul (2*(a:ℝ)+1)
  have h2 := (g_int k (a+1) b c d (by omega)).const_mul (((a:ℝ)+1)/2)
  have h3 := (g_int (k+1) (a+1) b c d (by omega)).const_mul (2:ℝ)
  have h4 := (g_int (k+1) (a+2) b c d (by omega)).const_mul ((1:ℝ)/2)
  have H := congrArg (fun u : ℝ → ℝ => ∫ t in Ioi (0:ℝ), u t) (funext h)
  erw [integral_sub h1 h2, integral_sub h3 h4] at H
  simp only [integral_const_mul] at H
  simp only [M, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  unfold raw
  field_simp
  linarith

theorem swap12 (k a b c d : ℕ) : M k a b c d = M k b a c d := by
  cases k <;> simp only [M, raw, g, quad, mul_comm (heat a _) (heat b _)]
theorem swap23 (k a b c d : ℕ) : M k a b c d = M k a c b d := by
  cases k <;> simp only [M, raw, g, quad, mul_right_comm _ (heat b _) (heat c _)]
theorem swap34 (k a b c d : ℕ) : M k a b c d = M k a b d c := by
  cases k <;> simp only [M, raw, g, quad, mul_right_comm _ (heat c _) (heat d _)]

theorem heat_zero_succ (a : ℕ) :
    heat (a+1) 0 = (2*(2*(a:ℝ)+1)*heat a 0)/((a:ℝ)+1) := by
  rw [eq_div_iff (by positivity)]
  have h := angular a 0
  linarith

set_option maxHeartbeats 4000000

private theorem e0 :
    M 1 0 0 0 0
    - 1/2 * M 1 1 0 0 0
    - 2 * M 2 1 0 0 0
    + 1/2 * M 2 2 0 0 0 = 0 := by
  have h := ibp 0 0 0 0 0 (by decide)
  norm_num at h
  linarith only [h]

private theorem e1 :
    M 1 1 0 0 0
    - 1/2 * M 1 1 1 0 0
    - 2 * M 2 1 1 0 0
    + 1/2 * M 2 2 1 0 0 = 0 := by
  have h := ibp 0 0 1 0 0 (by decide)
  simp only [swap12 1 0 1 0 0] at h
  norm_num at h
  linarith only [h]

private theorem e2 :
    M 1 1 1 0 0
    - 1/2 * M 1 1 1 1 0
    - 2 * M 2 1 1 1 0
    + 1/2 * M 2 2 1 1 0 = 0 := by
  have h := ibp 0 0 1 1 0 (by decide)
  simp only [swap12 1 0 1 1 0,
    swap23 1 1 0 1 0] at h
  norm_num at h
  linarith only [h]

private theorem e3 :
    3 * M 1 1 0 0 0
    - M 1 2 0 0 0
    - 2 * M 2 2 0 0 0
    + 1/2 * M 2 3 0 0 0 = 0 := by
  have h := ibp 0 1 0 0 0 (by decide)
  norm_num at h
  linarith only [h]

private theorem e4 :
    M 2 1 0 0 0
    - 1/2 * M 2 1 1 0 0
    - 4 * M 3 1 1 0 0
    + M 3 2 1 0 0 = 0 := by
  have h := ibp 1 0 1 0 0 (by decide)
  simp only [swap12 2 0 1 0 0] at h
  norm_num at h
  linarith only [h]

private theorem e5 :
    M 2 1 1 0 0
    - 1/2 * M 2 1 1 1 0
    - 4 * M 3 1 1 1 0
    + M 3 2 1 1 0 = 0 := by
  have h := ibp 1 0 1 1 0 (by decide)
  simp only [swap12 2 0 1 1 0,
    swap23 2 1 0 1 0] at h
  norm_num at h
  linarith only [h]

private theorem e6 :
    M 2 1 1 1 0
    - 1/2 * M 2 1 1 1 1
    - 4 * M 3 1 1 1 1
    + M 3 2 1 1 1 = 0 := by
  have h := ibp 1 0 1 1 1 (by decide)
  simp only [swap12 2 0 1 1 1,
    swap23 2 1 0 1 1,
    swap34 2 1 1 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e7 :
    M 2 2 0 0 0
    - 1/2 * M 2 2 1 0 0
    - 4 * M 3 2 1 0 0
    + M 3 2 2 0 0 = 0 := by
  have h := ibp 1 0 2 0 0 (by decide)
  simp only [swap12 2 0 2 0 0,
    swap12 2 1 2 0 0,
    swap12 3 1 2 0 0] at h
  norm_num at h
  linarith only [h]

private theorem e8 :
    3 * M 2 1 0 0 0
    - M 2 2 0 0 0
    - 4 * M 3 2 0 0 0
    + M 3 3 0 0 0 = 0 := by
  have h := ibp 1 1 0 0 0 (by decide)
  norm_num at h
  linarith only [h]

private theorem e9 :
    5 * M 2 2 0 0 0
    - 3/2 * M 2 3 0 0 0
    - 4 * M 3 3 0 0 0
    + M 3 4 0 0 0 = 0 := by
  have h := ibp 1 2 0 0 0 (by decide)
  norm_num at h
  linarith only [h]

private theorem e10 :
    M 3 1 1 0 0
    - 1/2 * M 3 1 1 1 0
    - 6 * M 4 1 1 1 0
    + 3/2 * M 4 2 1 1 0 = 0 := by
  have h := ibp 2 0 1 1 0 (by decide)
  simp only [swap12 3 0 1 1 0,
    swap23 3 1 0 1 0] at h
  norm_num at h
  linarith only [h]

private theorem e11 :
    M 3 1 1 1 0
    - 1/2 * M 3 1 1 1 1
    - 6 * M 4 1 1 1 1
    + 3/2 * M 4 2 1 1 1 = 0 := by
  have h := ibp 2 0 1 1 1 (by decide)
  simp only [swap12 3 0 1 1 1,
    swap23 3 1 0 1 1,
    swap34 3 1 1 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e12 :
    M 3 2 0 0 0
    - 1/2 * M 3 2 1 0 0
    - 6 * M 4 2 1 0 0
    + 3/2 * M 4 2 2 0 0 = 0 := by
  have h := ibp 2 0 2 0 0 (by decide)
  simp only [swap12 3 0 2 0 0,
    swap12 3 1 2 0 0,
    swap12 4 1 2 0 0] at h
  norm_num at h
  linarith only [h]

private theorem e13 :
    M 3 2 1 0 0
    - 1/2 * M 3 2 1 1 0
    - 6 * M 4 2 1 1 0
    + 3/2 * M 4 2 2 1 0 = 0 := by
  have h := ibp 2 0 2 1 0 (by decide)
  simp only [swap12 3 0 2 1 0,
    swap23 3 2 0 1 0,
    swap12 3 1 2 1 0,
    swap12 4 1 2 1 0] at h
  norm_num at h
  linarith only [h]

private theorem e14 :
    M 3 3 0 0 0
    - 1/2 * M 3 3 1 0 0
    - 6 * M 4 3 1 0 0
    + 3/2 * M 4 3 2 0 0 = 0 := by
  have h := ibp 2 0 3 0 0 (by decide)
  simp only [swap12 3 0 3 0 0,
    swap12 3 1 3 0 0,
    swap12 4 1 3 0 0,
    swap12 4 2 3 0 0] at h
  norm_num at h
  linarith only [h]

private theorem e15 :
    5 * M 3 2 0 0 0
    - 3/2 * M 3 3 0 0 0
    - 6 * M 4 3 0 0 0
    + 3/2 * M 4 4 0 0 0 = 0 := by
  have h := ibp 2 2 0 0 0 (by decide)
  norm_num at h
  linarith only [h]

private theorem e16 :
    7 * M 3 3 0 0 0
    - 2 * M 3 4 0 0 0
    - 6 * M 4 4 0 0 0
    + 3/2 * M 4 5 0 0 0 = 0 := by
  have h := ibp 2 3 0 0 0 (by decide)
  norm_num at h
  linarith only [h]

private theorem e17 :
    1
    - 4 * M 1 1 0 0 0 = 0 := by
  have h := shift 0 0 0 0 0 (by decide)
  simp only [swap12 1 0 1 0 0,
    swap23 1 0 0 1 0,
    swap34 1 0 0 0 1] at h
  norm_num [show M 0 0 0 0 0 = 1 by norm_num [M, quad, heat_zero_succ]] at h
  linarith only [h]

private theorem e18 :
    2
    - 3 * M 1 1 1 0 0
    - M 1 2 0 0 0 = 0 := by
  have h := shift 0 1 0 0 0 (by decide)
  simp only [swap23 1 1 0 1 0,
    swap34 1 1 0 0 1] at h
  norm_num [show M 0 1 0 0 0 = 2 by norm_num [M, quad, heat_zero_succ]] at h
  linarith only [h]

private theorem e19 :
    M 1 0 0 0 0
    - 4 * M 2 1 0 0 0 = 0 := by
  have h := shift 1 0 0 0 0 (by decide)
  simp only [swap12 2 0 1 0 0,
    swap23 2 0 0 1 0,
    swap34 2 0 0 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e20 :
    M 1 1 0 0 0
    - 3 * M 2 1 1 0 0
    - M 2 2 0 0 0 = 0 := by
  have h := shift 1 1 0 0 0 (by decide)
  simp only [swap23 2 1 0 1 0,
    swap34 2 1 0 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e21 :
    M 1 1 1 0 0
    - 2 * M 2 1 1 1 0
    - 2 * M 2 2 1 0 0 = 0 := by
  have h := shift 1 1 1 0 0 (by decide)
  simp only [swap12 2 1 2 0 0,
    swap34 2 1 1 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e22 :
    M 1 1 1 1 0
    - M 2 1 1 1 1
    - 3 * M 2 2 1 1 0 = 0 := by
  have h := shift 1 1 1 1 0 (by decide)
  simp only [swap12 2 1 2 1 0,
    swap23 2 1 1 2 0] at h
  norm_num at h
  linarith only [h]

private theorem e23 :
    M 2 1 0 0 0
    - 3 * M 3 1 1 0 0
    - M 3 2 0 0 0 = 0 := by
  have h := shift 2 1 0 0 0 (by decide)
  simp only [swap23 3 1 0 1 0,
    swap34 3 1 0 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e24 :
    M 2 1 1 0 0
    - 2 * M 3 1 1 1 0
    - 2 * M 3 2 1 0 0 = 0 := by
  have h := shift 2 1 1 0 0 (by decide)
  simp only [swap12 3 1 2 0 0,
    swap34 3 1 1 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e25 :
    M 2 1 1 1 0
    - M 3 1 1 1 1
    - 3 * M 3 2 1 1 0 = 0 := by
  have h := shift 2 1 1 1 0 (by decide)
  simp only [swap12 3 1 2 1 0,
    swap23 3 1 1 2 0] at h
  norm_num at h
  linarith only [h]

private theorem e26 :
    M 2 1 1 1 1
    - 4 * M 3 2 1 1 1 = 0 := by
  have h := shift 2 1 1 1 1 (by decide)
  simp only [swap12 3 1 2 1 1,
    swap23 3 1 1 2 1,
    swap34 3 1 1 1 2] at h
  norm_num at h
  linarith only [h]

private theorem e27 :
    M 3 1 1 0 0
    - 2 * M 4 1 1 1 0
    - 2 * M 4 2 1 0 0 = 0 := by
  have h := shift 3 1 1 0 0 (by decide)
  simp only [swap12 4 1 2 0 0,
    swap34 4 1 1 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e28 :
    M 3 2 0 0 0
    - 3 * M 4 2 1 0 0
    - M 4 3 0 0 0 = 0 := by
  have h := shift 3 2 0 0 0 (by decide)
  simp only [swap23 4 2 0 1 0,
    swap34 4 2 0 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e29 :
    M 3 3 0 0 0
    - 3 * M 4 3 1 0 0
    - M 4 4 0 0 0 = 0 := by
  have h := shift 3 3 0 0 0 (by decide)
  simp only [swap23 4 3 0 1 0,
    swap34 4 3 0 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e30 :
    M 3 3 1 0 0
    - 2 * M 4 3 1 1 0
    - M 4 3 2 0 0
    - M 4 4 1 0 0 = 0 := by
  have h := shift 3 3 1 0 0 (by decide)
  simp only [swap34 4 3 1 0 1] at h
  norm_num at h
  linarith only [h]

private theorem e31 :
    M 3 4 0 0 0
    - 3 * M 4 4 1 0 0
    - M 4 5 0 0 0 = 0 := by
  have h := shift 3 4 0 0 0 (by decide)
  simp only [swap23 4 4 0 1 0,
    swap34 4 4 0 0 1] at h
  norm_num at h
  linarith only [h]

/-- Neutral insertion in the moment basis, with unit color multiplicity. -/
def neutral : ℝ :=
    - 24 * M 1 1 0 0 0
    + 4 * M 1 1 1 0 0
    + 4 * M 1 2 0 0 0
    - 2 * M 2 1 1 1 0
    - 5 * M 2 2 1 0 0
    - M 2 3 0 0 0

theorem neutral_reduction : neutral =
    - 6 * M 1 1 1 0 0 := by
  unfold neutral
  linear_combination
    - 6 * e1
    - 2 * e3
    + 4 * e17
    - 2 * e18
    + 4 * e20
    + e21

/-- Charged insertion in the moment basis, with unit color multiplicity. -/
def charged : ℝ :=
    - 20 * M 1 0 0 0 0
    - 8 * M 1 1 0 0 0
    + M 1 1 1 0 0
    + 4 * M 1 2 0 0 0
    + 80 * M 2 1 0 0 0
    - 12 * M 2 1 1 0 0
    - 2 * M 2 1 1 1 0
    - 4 * M 2 2 0 0 0
    - M 2 2 1 0 0
    - 5 * M 2 3 0 0 0
    - 48 * M 3 1 1 0 0
    - 24 * M 3 1 1 1 0
    + 2 * M 3 1 1 1 1
    - 48 * M 3 2 0 0 0
    - 12 * M 3 2 1 0 0
    + 10 * M 3 2 1 1 0
    + 4 * M 3 2 2 0 0
    - 12 * M 3 3 0 0 0
    + 6 * M 3 3 1 0 0
    + 2 * M 3 4 0 0 0
    - 96 * M 4 1 1 1 0
    + 16 * M 4 1 1 1 1
    - 240 * M 4 2 1 0 0
    + 136 * M 4 2 1 1 0
    - 4 * M 4 2 1 1 1
    + 52 * M 4 2 2 0 0
    - 20 * M 4 2 2 1 0
    - 48 * M 4 3 0 0 0
    + 72 * M 4 3 1 0 0
    - 8 * M 4 3 1 1 0
    - 10 * M 4 3 2 0 0
    + 12 * M 4 4 0 0 0
    - 6 * M 4 4 1 0 0

theorem charged_reduction : charged =
    19/6
    - 188/9 * M 1 0 0 0 0
    - 95/12 * M 1 1 1 0 0
    + 11/12 * M 1 1 1 1 0 := by
  unfold charged
  linear_combination
    92/9 * e0
    - 56/3 * e1
    + 11/4 * e2
    - 10/3 * e3
    - 56 * e4
    + 70/3 * e5
    - 11/6 * e6
    + 4 * e7
    + 112/9 * e8
    + 20/9 * e9
    + 112/3 * e10
    - 8/3 * e11
    + 104/3 * e12
    - 40/3 * e13
    - 4 * e14
    - 8/9 * e15
    + 4/9 * e16
    - 11/6 * e17
    - 2/3 * e18
    - 28/3 * e19
    + 166/9 * e20
    - 31/6 * e21
    + 11/24 * e22
    + 736/9 * e23
    - 136/3 * e24
    + 20/3 * e25
    - 11/24 * e26
    - 64 * e27
    + 160/3 * e28
    - 16 * e29
    + 4 * e30
    + 2/3 * e31

/-- Heat kernel at integer displacement n in one dimension. -/
def qfun (n : ℕ) (t p : ℝ) := cos (n*p) * integrand 0 t p
def Q (n : ℕ) (t : ℝ) := (∫ p in (0:ℝ)..π, qfun n t p) / π

@[fun_prop] theorem qfun_cont (n : ℕ) (t : ℝ) : Continuous (qfun n t) := by
  unfold qfun
  fun_prop

@[simp] theorem Q_zero (t : ℝ) : Q 0 t = heat 0 t := by simp [Q, qfun, heat]

theorem Q_one (t : ℝ) : Q 1 t = heat 0 t - heat 1 t/2 := by
  have h (x : ℝ) : qfun 1 t x = integrand 0 t x - integrand 1 t x / 2 := by
    simp only [qfun, integrand, w, pow_zero, pow_one, Nat.cast_one, one_mul]
    ring
  unfold Q heat
  simp_rw [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_div]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem Q_bound (n : ℕ) (t : ℝ) : |Q n t| ≤ heat 0 t := by
  rw [Q, heat, abs_div, abs_of_pos pi_pos]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rw [← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm pi_pos.le)
  refine intervalIntegral.integral_mono_on pi_pos.le
    ((qfun_cont _ _).norm.intervalIntegrable _ _) ((i_cont _ _).intervalIntegrable _ _) ?_
  intro x _
  rw [Real.norm_eq_abs, qfun, abs_mul, abs_of_nonneg (weight _ _ _)]
  exact mul_le_of_le_one_left (weight _ _ _) (abs_cos_le_one _)

private theorem fourier_id (n : ℕ) (x : ℝ) :
    cos ((n:ℝ)*x)+cos ((n+2:ℕ)*x) = 2*cos x * cos ((n+1:ℕ)*x) ∧
    cos ((n:ℝ)*x)-cos ((n+2:ℕ)*x) = 2*sin x * sin ((n+1:ℕ)*x) := by
  have h : (n:ℝ)*x = ((n+1:ℕ):ℝ)*x-x := by push_cast; ring
  have j : ((n+2:ℕ):ℝ)*x = ((n+1:ℕ):ℝ)*x+x := by push_cast; ring
  rw [h, j, cos_add, cos_sub]
  constructor <;> ring

theorem qfun_deriv (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => qfun k s x) (-(w x * qfun k t x)) t := by
  have h := (((hasDerivAt_id' t).mul_const (w x)).neg.exp).const_mul (cos (k*x))
  simp only [qfun, integrand, pow_zero, one_mul]
  convert! h using 1
  simp only [Pi.neg_apply]
  ring

theorem Q_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (Q k)
      (-(∫ p in (0:ℝ)..π, w p * qfun k t p) / π) t := by
  let D := fun s p => -(w p*qfun k s p)
  let s := Ioi (t-1)
  have h : HasDerivAt (fun x => ∫ p in (0:ℝ)..π, qfun k x p)
      (∫ p in (0:ℝ)..π, D t p) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := qfun k) (F' := D) (bound := integrand 1 (t-1))
      (show s ∈ 𝓝 t from Ioi_mem_nhds (by linarith))
      (Eventually.of_forall fun x => (qfun_cont k x).aestronglyMeasurable)
      ((qfun_cont k t).intervalIntegrable _ _)
      (by exact (show Continuous (D t) by dsimp [D]; fun_prop).aestronglyMeasurable) ?_
      ((i_cont _ _).intervalIntegrable _ _) ?_).2
    · filter_upwards with p
      intro _ x hx
      simp only [D,Real.norm_eq_abs, abs_neg, abs_mul, qfun, abs_of_nonneg (w_nonneg p),
        integrand, pow_one, pow_zero, one_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (w_nonneg p)
      apply (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)).trans
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (le_of_lt hx) (w_nonneg p)))
    · exact Eventually.of_forall (fun p _ x _ => qfun_deriv k x p)
  dsimp [D] at h
  rw [intervalIntegral.integral_neg] at h
  exact h.div_const π

@[fun_prop] theorem Q_cont (n : ℕ) : Continuous (Q n) :=
  continuous_iff_continuousAt.mpr (fun x => (Q_deriv n x).continuousAt)

theorem Q_deriv_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (Q (n+1)) (Q n t - 2*Q (n+1) t + Q (n+2) t) t := by
  have e (p : ℝ) : w p * qfun (n+1) t p =
      2*qfun (n+1) t p - qfun n t p - qfun (n+2) t p := by
    unfold qfun w
    linear_combination integrand 0 t p * (fourier_id n p).1
  convert! Q_deriv (n+1) t using 1
  unfold Q
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem Q_deriv_zero (t : ℝ) : HasDerivAt (Q 0) (2*(Q 1 t-Q 0 t)) t := by
  rw [show Q 0 = heat 0 from funext Q_zero,Q_one]
  convert! heat_deriv 0 t using 1
  ring

theorem osc_id (n : ℕ) (t : ℝ) :
    ((n:ℝ)+1)*Q (n+1) t = (∫ p in (0:ℝ)..π,
      sin (((n:ℝ)+1)*p) * (2*t*sin p * integrand 0 t p)) / π := by
  let b := (n:ℝ)+1
  have hd (x : ℝ) : HasDerivAt (fun p => sin (b*p) * integrand 0 t p)
      (b*qfun (n+1) t x - sin (b*x)*(2*t*sin x*integrand 0 t x)) x := by
    have hw : HasDerivAt w (2*sin x) x := by
      convert! (hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_cos x).const_mul 2) using 1
      ring
    simp only [qfun,integrand,pow_zero,one_mul,Nat.cast_add,Nat.cast_one]
    convert! (((hasDerivAt_id' x).const_mul b).sin.mul ((hw.const_mul t).neg.exp)) using 1
    dsimp [b,Pi.neg_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := π)
    (fun x _ => hd x) ((show Continuous (fun x => b*qfun (n+1) t x -
      sin (b*x)*(2*t*sin x*integrand 0 t x)) by fun_prop).intervalIntegrable _ _)
  have hs : sin (b*π)=0 := by
    rw [show b = ((n+1:ℕ):ℝ) by simp [b]]
    exact sin_nat_mul_pi _
  rw [hs, zero_mul, mul_zero, sin_zero, zero_mul, sub_zero, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul] at he
  · unfold Q
    rw [← mul_div_assoc]
    exact congrArg (fun v : ℝ => v/π) (sub_eq_zero.mp he)
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem Q_step (n : ℕ) (t : ℝ) :
    ((n:ℝ)+1)*Q (n+1) t = t * (Q n t - Q (n+2) t) := by
  have e (p : ℝ) : sin (((n:ℝ)+1)*p) * (2*t*sin p * integrand 0 t p) =
      t * (qfun n t p - qfun (n+2) t p) := by
    have h := (fourier_id n p).2
    push_cast at h
    simp only [qfun,Nat.cast_add,Nat.cast_ofNat]
    linear_combination -(t * integrand 0 t p) * h
  rw [osc_id]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · unfold Q
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

@[simp] theorem Q_origin (n : ℕ) : Q (n+1) 0 = 0 := by
  have h := Q_step n 0
  rw [zero_mul, mul_eq_zero] at h
  exact h.resolve_left (by positivity)

theorem Q_est (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |((n:ℝ)+1)*Q (n+1) t| ≤ 1 / π := by
  rw [osc_id, abs_div, abs_of_pos pi_pos]
  let D := fun p => 2*t*sin p*integrand 0 t p
  have hc : Continuous D := by dsimp [D]; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun p => -integrand 0 t p) (D x) x := by
    have hw : HasDerivAt w (2*sin x) x := by
      convert! (hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_cos x).const_mul 2) using 1
      ring
    simp only [D,integrand,pow_zero,one_mul]
    convert! (hw.const_mul t).neg.exp.neg using 1
    simp only [Pi.neg_apply]
    ring
  have hi : (∫ p in (0:ℝ)..π, D p) ≤ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
    have hz : integrand 0 t 0 = 1 := by simp [integrand,w]
    rw [hz]
    linarith [weight 0 t π]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rw [← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm pi_pos.le)
  refine le_trans (intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _) ?_) hi
  intro p hp
  have hp' : 0 ≤ D p := mul_nonneg (mul_nonneg (by positivity)
    (sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2)) (weight _ _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp']
  exact mul_le_of_le_one_left hp' (abs_sin_le_one _)

def Aprod (n a b c : ℕ) (t : ℝ) := Q n t * Q a t * Q b t * Q c t
def W (n a b c : ℕ) := ∫ t in Ioi (0:ℝ), Aprod n a b c t

@[fun_prop] theorem A_cont (n a b c : ℕ) : Continuous (Aprod n a b c) := by
  unfold Aprod
  fun_prop

theorem A_bound (n a b c : ℕ) (t : ℝ) : |Aprod n a b c t| ≤ g 0 0 0 0 0 t := by
  have h := heat_nonneg 0 t
  simp only [Aprod,abs_mul,g,pow_zero,one_mul,quad]
  exact mul_le_mul (mul_le_mul (mul_le_mul (Q_bound n t) (Q_bound a t)
    (abs_nonneg _) h) (Q_bound b t) (abs_nonneg _) (mul_nonneg h h)) (Q_bound c t)
    (abs_nonneg _) (mul_nonneg (mul_nonneg h h) h)

theorem A_int (n a b c : ℕ) : IntegrableOn (Aprod n a b c) (Ioi (0:ℝ)) :=
  (g_int 0 0 0 0 0 (by decide)).mono' (A_cont _ _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [norm_eq_abs]; exact A_bound _ _ _ _ _)

theorem A_zero (n a b c : ℕ) : Tendsto (Aprod n a b c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun x => abs_nonneg _) (A_bound n a b c)
    (g_vanish 0 0 0 0 0 (by decide))

def shell (t : ℝ) := 1 / (√(1+4*t))^3

theorem shell_integral : IntegrableOn shell (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), shell t) = 1/2 := by
  let F := fun t : ℝ => (-1/2) / √(1+4*t)
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt F (shell x) x := by
    intro x hx
    have hx' := mem_Ici.mp hx
    have h := ((hasDerivAt_id' x).const_mul 4).const_add 1
    have m : 0 < 1+4*x := by positivity
    have e : 0 < √(1+4*x) := by positivity
    convert! (hasDerivAt_const x (-1/2:ℝ)).div (h.sqrt m.ne') e.ne' using 1
    unfold shell
    field_simp
    ring
  have hp : ∀ x ∈ Ioi (0:ℝ), 0 ≤ shell x := by intro x _; unfold shell; positivity
  have hl : Tendsto F atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (-1/2:ℝ))).div_atTop (tendsto_sqrt_atTop.comp ?_)
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    change x ≤ 1+4*x
    linarith
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
    norm_num [F]⟩

theorem shell_major (t : ℝ) (ht : 0 ≤ t) : (heat 0 t)^3 ≤ shell t := by
  have h : heat 0 t * √(1+4*t) ≤ 1 := by
    have e : (heat 0 t * √(1+4*t))^2 ≤ 1 := by
      rw [mul_pow, sq_sqrt (by positivity),mul_comm]
      exact heat_decay _ ht
    nlinarith
  rw [shell,le_div_iff₀ (by positivity),← mul_pow]
  exact pow_le_one₀ (mul_nonneg (heat_nonneg _ _) (sqrt_nonneg _)) h

theorem W_bound (n a b c : ℕ) : |W (n+1) a b c| ≤ 1/(6*((n:ℝ)+1)) := by
  let k := (n:ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hl : (∫ t in Ioi (0:ℝ), (1/(3*k)) * shell t) = 1/(6*k) := by
    rw [integral_const_mul, shell_integral.2]
    ring
  rw [W, ← hl, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  refine integral_mono_ae (A_int _ _ _ _).norm (shell_integral.1.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := (mem_Ioi.mp ht).le
  have h : |Q (n+1) t| ≤ 1/(3*k) := by
    rw [← div_div, le_div_iff₀ hk, mul_comm, ← abs_of_pos hk,
      ← abs_mul]
    exact (Q_est n t ht').trans (one_div_le_one_div_of_le (by norm_num) pi_gt_three.le)
  have z := heat_nonneg 0 t
  simp only [norm_eq_abs,Aprod,abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_major t ht') (by positivity))
  rw [pow_succ, pow_two, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (mul_le_mul h (Q_bound a t) (abs_nonneg _)
    (by positivity)) (Q_bound b t) (abs_nonneg _) (by positivity)) (Q_bound c t)
      (abs_nonneg _) (by positivity)

/-- Axis recurrence. The terms from differentiating three binary
coordinates are reduced to the same displacement difference. -/
theorem exchange (n : ℕ) (t : ℝ) :
    ((n:ℝ)+1) * Q (n+1) t * (Q 0 t - Q 2 t) =
    Q 1 t * (Q n t - Q (n+2) t) := by
  have h := Q_step 0 t
  norm_num only [Nat.cast_zero,zero_add,one_mul] at h
  rw [Q_step n, h]
  ring

def rel (k j u v x y z : ℝ) :=
  (k+j)*u + (k-j)*v + 2*k*j*x + 2*k*(3-j)*y - 8*k*z

private theorem rec_core (n a b c d e f i l m : ℕ) (j : ℝ)
    (h : ∀ t : ℝ, HasDerivAt (fun s => ((n:ℝ)+1) * Aprod (n+1) a b c s)
      (rel ((n:ℝ)+1) j (Aprod (n+2) a b c t) (Aprod n a b c t)
        (Aprod (n+1) d e f t) (Aprod (n+1) i l m t) (Aprod (n+1) a b c t)) t) :
    rel ((n:ℝ)+1) j (W (n+2) a b c) (W n a b c) (W (n+1) d e f)
      (W (n+1) i l m) (W (n+1) a b c) = 0 := by
  let k := (n:ℝ)+1
  have t1 := (A_int (n+2) a b c).const_mul (k+j)
  have t2 := (A_int n a b c).const_mul (k-j)
  have t3 := (A_int (n+1) d e f).const_mul (2*k*j)
  have t4 := (A_int (n+1) i l m).const_mul (2*k*(3-j))
  have t5 := (A_int (n+1) a b c).const_mul (8*k)
  have hl : Tendsto (fun s => k * Aprod (n+1) a b c s) atTop (𝓝 0) := by
    simpa only [mul_zero] using (A_zero (n+1) a b c).const_mul k
  have hg := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun t _ => h t)
    ((((t1.add t2).add t3).add t4).sub t5) hl
  unfold rel at hg
  erw [integral_sub (((t1.add t2).add t3).add t4) t5,
    integral_add ((t1.add t2).add t3) t4,
    integral_add (t1.add t2) t3,integral_add t1 t2] at hg
  simp only [integral_const_mul, Aprod, Q_origin, zero_mul,mul_zero,sub_zero] at hg
  exact hg

theorem rec0 (n : ℕ) :
    rel ((n:ℝ)+1) 0 (W (n+2) 0 0 0) (W n 0 0 0) (W (n+1) 0 0 0)
      (W (n+1) 1 0 0) (W (n+1) 0 0 0) = 0 := by
  apply rec_core
  intro t
  unfold Aprod rel
  convert! ((((Q_deriv_succ n t).mul (Q_deriv_zero t)).mul (Q_deriv_zero t)).mul (Q_deriv_zero t)).const_mul ((n:ℝ)+1) using 1
  simp only [Pi.mul_apply]
  ring

theorem rec1 (n : ℕ) :
    rel ((n:ℝ)+1) 1 (W (n+2) 1 0 0) (W n 1 0 0) (W (n+1) 0 0 0)
      (W (n+1) 1 1 0) (W (n+1) 1 0 0) = 0 := by
  apply rec_core
  intro t
  unfold Aprod rel
  convert! ((((Q_deriv_succ n t).mul (Q_deriv_succ 0 t)).mul (Q_deriv_zero t)).mul (Q_deriv_zero t)).const_mul ((n:ℝ)+1) using 1
  simp only [Pi.mul_apply, Nat.zero_add]
  linear_combination 1 * Q 0 t ^ 2 * exchange n t

theorem rec2 (n : ℕ) :
    rel ((n:ℝ)+1) 2 (W (n+2) 1 1 0) (W n 1 1 0) (W (n+1) 1 0 0)
      (W (n+1) 1 1 1) (W (n+1) 1 1 0) = 0 := by
  apply rec_core
  intro t
  unfold Aprod rel
  convert! ((((Q_deriv_succ n t).mul (Q_deriv_succ 0 t)).mul (Q_deriv_succ 0 t)).mul (Q_deriv_zero t)).const_mul ((n:ℝ)+1) using 1
  simp only [Pi.mul_apply, Nat.zero_add]
  linear_combination 2 * Q 1 t ^ 1 * Q 0 t ^ 1 * exchange n t

theorem rec3 (n : ℕ) :
    rel ((n:ℝ)+1) 3 (W (n+2) 1 1 1) (W n 1 1 1) (W (n+1) 1 1 0)
      (W (n+1) 1 1 1) (W (n+1) 1 1 1) = 0 := by
  apply rec_core
  intro t
  unfold Aprod rel
  convert! ((((Q_deriv_succ n t).mul (Q_deriv_succ 0 t)).mul (Q_deriv_succ 0 t)).mul (Q_deriv_succ 0 t)).const_mul ((n:ℝ)+1) using 1
  simp only [Pi.mul_apply, Nat.zero_add]
  linear_combination 3 * Q 1 t ^ 2 * exchange n t

/-- The missing flux identity at the origin. The primitive vanishes at
both endpoints, removing the slowly varying mode of the recurrence. -/
theorem axis_flux :
    W 0 0 0 0 - 6*W 1 1 0 0 - 8*W 1 1 1 0 - 3*W 1 1 1 1 = 0 := by
  let F := fun t => t * (Q 0 t + Q 1 t)^4
  let D := fun t => Aprod 0 0 0 0 t - 6*Aprod 1 1 0 0 t -
    8*Aprod 1 1 1 0 t - 3*Aprod 1 1 1 1 t
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    convert! (hasDerivAt_id' t).mul (((Q_deriv_zero t).add (Q_deriv_succ 0 t)).pow 4) using 1
    simp only [D,Aprod,Pi.add_apply,Pi.pow_apply,Nat.zero_add]
    have h := Q_step 0 t
    norm_num at h
    simp only [Q_zero]
    linear_combination -4 * (heat 0 t + Q 1 t)^3 * h
  have hl : Tendsto F atTop (𝓝 0) := by
    have hg := (g_vanish 1 0 0 0 0 (by decide)).const_mul 16
    rw [mul_zero] at hg
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_ge_atTop 0] with x hx
      dsimp [F]
      positivity
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have hm : |Q 0 x + Q 1 x| ≤ 2 * heat 0 x := by
        rw [two_mul]
        exact (abs_add_le _ _).trans (add_le_add (Q_bound _ x) (Q_bound _ x))
      have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm 4) hx
      rw [Even.pow_abs (by decide : Even 4)] at hu
      dsimp [F,g,quad]
      convert hu using 1
      ring
  have t1 := A_int 0 0 0 0
  have t2 := (A_int 1 1 0 0).const_mul 6
  have t3 := (A_int 1 1 1 0).const_mul 8
  have t4 := (A_int 1 1 1 1).const_mul 3
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun t _ => hd t) (((t1.sub t2).sub t3).sub t4) hl
  dsimp [D] at hi
  erw [integral_sub ((t1.sub t2).sub t3) t4,integral_sub (t1.sub t2) t3,
    integral_sub t1 t2] at hi
  simp only [integral_const_mul,F,zero_mul,sub_zero] at hi
  exact hi

theorem axis_sym (a b c : ℕ) : W 0 a b c = W a b c 0 := by
  have h : Aprod 0 a b c = Aprod a b c 0 := by
    funext t
    unfold Aprod
    ring
  rw [W,h,W]

theorem axis_z : W 0 0 0 0 = M 1 0 0 0 0 := by
  simp [W,Aprod,M,raw,g,quad]

theorem axis_one : W 1 0 0 0 = W 0 0 0 0 - 1/8 := by
  have h := shift 0 0 0 0 0 (by decide)
  rw [swap34 1 0 0 0 1, swap23 1 0 0 1 0,swap12 1 0 1 0 0] at h
  have H : M 1 1 0 0 0 = 1/4 := by
    simp only [M, quad, heat_init] at h ⊢
    linarith
  have hu : g 0 1 0 0 0 = fun t => 2*Aprod 0 0 0 0 t - 2*Aprod 1 0 0 0 t := by
    funext t
    simp only [g,quad,Aprod,Q_zero,Q_one]
    ring
  simp only [M, Nat.factorial_zero, Nat.cast_one, div_one,raw,hu] at H
  erw [integral_sub ((A_int 0 0 0 0).const_mul 2) ((A_int 1 0 0 0).const_mul 2)] at H
  simp only [integral_const_mul] at H
  unfold W
  linarith only [H]

theorem axis_two : M 1 1 1 0 0 = 4*W 0 0 0 0 - 8*W 1 0 0 0 + 4*W 1 1 0 0 := by
  have h : g 0 1 1 0 0 = fun t =>
      4*Aprod 0 0 0 0 t - 8*Aprod 1 0 0 0 t + 4*Aprod 1 1 0 0 t := by
    funext t
    simp only [g,quad,Aprod,Q_zero,Q_one]
    ring
  have t1 := (A_int 0 0 0 0).const_mul 4
  have t2 := (A_int 1 0 0 0).const_mul 8
  have t3 := (A_int 1 1 0 0).const_mul 4
  simp only [M, Nat.factorial_zero,Nat.cast_one,div_one,raw,h,W]
  erw [integral_add (t1.sub t2) t3,integral_sub t1 t2]
  simp only [integral_const_mul]

theorem axis_three : M 1 1 1 1 0 =
    8*W 0 0 0 0 - 24*W 1 0 0 0 + 24*W 1 1 0 0 - 8*W 1 1 1 0 := by
  have h : g 0 1 1 1 0 = fun t =>
      8*Aprod 0 0 0 0 t - 24*Aprod 1 0 0 0 t +
      24*Aprod 1 1 0 0 t - 8*Aprod 1 1 1 0 t := by
    funext t
    simp only [g,quad,Aprod,Q_zero,Q_one]
    ring
  have t1 := (A_int 0 0 0 0).const_mul 8
  have t2 := (A_int 1 0 0 0).const_mul 24
  have t3 := (A_int 1 1 0 0).const_mul 24
  have t4 := (A_int 1 1 1 0).const_mul 8
  simp only [M, Nat.factorial_zero,Nat.cast_one,div_one,raw,h,W]
  erw [integral_sub ((t1.sub t2).add t3) t4,integral_add (t1.sub t2) t3,integral_sub t1 t2]
  simp only [integral_const_mul]

private theorem rr0 (n : ℕ) :
    ((n:ℝ)+1+0)*W (n+2) 0 0 0 + ((n:ℝ)+1-0)*W n 0 0 0 +
      2*((n:ℝ)+1)*0*W (n+1) 0 0 0 + 2*((n:ℝ)+1)*(3-0)*W (n+1) 1 0 0 -
      8*((n:ℝ)+1)*W (n+1) 0 0 0 = 0 := rec0 n

private theorem rr1 (n : ℕ) :
    ((n:ℝ)+1+1)*W (n+2) 1 0 0 + ((n:ℝ)+1-1)*W n 1 0 0 +
      2*((n:ℝ)+1)*1*W (n+1) 0 0 0 + 2*((n:ℝ)+1)*(3-1)*W (n+1) 1 1 0 -
      8*((n:ℝ)+1)*W (n+1) 1 0 0 = 0 := rec1 n

private theorem rr2 (n : ℕ) :
    ((n:ℝ)+1+2)*W (n+2) 1 1 0 + ((n:ℝ)+1-2)*W n 1 1 0 +
      2*((n:ℝ)+1)*2*W (n+1) 1 0 0 + 2*((n:ℝ)+1)*(3-2)*W (n+1) 1 1 1 -
      8*((n:ℝ)+1)*W (n+1) 1 1 0 = 0 := rec2 n

private theorem rr3 (n : ℕ) :
    ((n:ℝ)+1+3)*W (n+2) 1 1 1 + ((n:ℝ)+1-3)*W n 1 1 1 +
      2*((n:ℝ)+1)*3*W (n+1) 1 1 0 + 2*((n:ℝ)+1)*(3-3)*W (n+1) 1 1 1 -
      8*((n:ℝ)+1)*W (n+1) 1 1 1 = 0 := rec3 n

-- neutral bounds -2.5867515540022774 -2.586751496637628
private theorem neutral_finite : neutral =
    -39441956847742732820203135176958620994008/15247678975607909814319206993975366174467
    + 31252612596303528838098711679101432/76238394878039549071596034969876830872335 * W 12 0 0 0
    + 77910830042382547129748312298241776/76238394878039549071596034969876830872335 * W 12 1 0 0
    + 48278554059288133757723260120654104/76238394878039549071596034969876830872335 * W 12 1 1 0 := by
  linear_combination
    neutral_reduction
    + 315535654781941862561625081415668967952064/15247678975607909814319206993975366174467 * axis_one
    - 6 * axis_two
    + 9840124793623388107848142756124832/76238394878039549071596034969876830872335 * axis_flux
    + 5644815345869604288883341262220820981384/15247678975607909814319206993975366174467 * axis_sym 1 1 0
    + 13337600982712279963665454489915388929224/76238394878039549071596034969876830872335 * axis_sym 1 1 1
    - 252043213003364658533567540046841857300552/76238394878039549071596034969876830872335 * rr0 0
    + 49779372647589490153776901073536027598892/76238394878039549071596034969876830872335 * rr1 0
    + 5644815345869604288883341262220820981384/15247678975607909814319206993975366174467 * rr2 0
    + 6668800491356139981832727244957694464612/76238394878039549071596034969876830872335 * rr3 0
    - 3413976908590720594760985104606387149044/15247678975607909814319206993975366174467 * rr0 1
    - 779877803868121575921172450432070862672/15247678975607909814319206993975366174467 * rr1 1
    + 1144415907706805734839271445503169685036/15247678975607909814319206993975366174467 * rr2 1
    + 3097720007472542164007271118118385722448/76238394878039549071596034969876830872335 * rr3 1
    - 1825794535510185842962606437675899123176/76238394878039549071596034969876830872335 * rr0 2
    - 1443495698728850044579674862690641335172/76238394878039549071596034969876830872335 * rr1 2
    + 903514493554751522651241306803465919624/76238394878039549071596034969876830872335 * rr2 2
    + 2639086670747837014793163226531886714293/228715184634118647214788104909630492617005 * rr3 2
    - 13399020710054658105455977394919203352/4012547098844186793241896577361938466965 * rr0 3
    - 307867331648083509860863250523245307456/76238394878039549071596034969876830872335 * rr1 3
    + 141729025718550146520740723158082053281/76238394878039549071596034969876830872335 * rr2 3
    + 40601273458295232480300476168473916872/15247678975607909814319206993975366174467 * rr3 3
    - 41256466399601304068501787779443161768/76238394878039549071596034969876830872335 * rr0 4
    - 58870696383787596368212611106860155472/76238394878039549071596034969876830872335 * rr1 4
    + 23826948864585111848417158398783667176/76238394878039549071596034969876830872335 * rr2 4
    + 42099103041580997547911974313698422343/76238394878039549071596034969876830872335 * rr3 4
    - 7204353030337030507215186349210910208/76238394878039549071596034969876830872335 * rr0 5
    - 10867236482949884067495545250111634416/76238394878039549071596034969876830872335 * rr1 5
    + 4286159175106398934783747432276201626/76238394878039549071596034969876830872335 * rr2 5
    + 4930012395411129324358144532702626288/45743036926823729442957620981926098523401 * rr3 5
    - 1302825094681762170553351837652609736/76238394878039549071596034969876830872335 * rr0 6
    - 1985713998214888867595622527872265112/76238394878039549071596034969876830872335 * rr1 6
    + 791986043828164817820836399658731304/76238394878039549071596034969876830872335 * rr2 6
    + 1543564299741394586987699729827076196/76238394878039549071596034969876830872335 * rr3 6
    - 48302278628701359033946735576724310/15247678975607909814319206993975366174467 * rr0 7
    - 73893821998262624246533909117150656/15247678975607909814319206993975366174467 * rr1 7
    + 27741213813478465296363368345518764/15247678975607909814319206993975366174467 * rr2 7
    + 56064409630273982257892291382185376/15247678975607909814319206993975366174467 * rr3 7
    - 47271970950121084140753310179050952/76238394878039549071596034969876830872335 * rr0 8
    - 75794799124144637174599136422407108/76238394878039549071596034969876830872335 * rr1 8
    + 16695319187984238857146542951005352/76238394878039549071596034969876830872335 * rr2 8
    + 9522365973181707631315549212901908/15247678975607909814319206993975366174467 * rr3 8
    - 2143687580521204552671689084387364/15247678975607909814319206993975366174467 * rr0 9
    - 4007746810610885349637971304643856/15247678975607909814319206993975366174467 * rr1 9
    - 3427969178614023659155837635051516/76238394878039549071596034969876830872335 * rr2 9
    + 6284782185232774808697702500913552/76238394878039549071596034969876830872335 * rr3 9
    - 2841146599663957167099882879918312/76238394878039549071596034969876830872335 * rr0 10
    - 6492569170198545594145692691520148/76238394878039549071596034969876830872335 * rr1 10
    - 3713734927637548750594096932358008/76238394878039549071596034969876830872335 * rr2 10

theorem neutral_interval :
    -2586752/1000000 < neutral ∧
    neutral < -2586751/1000000 := by
  rw [neutral_finite]
  have h0 := abs_le.mp (W_bound 11 0 0 0)
  have h1 := abs_le.mp (W_bound 11 1 0 0)
  have h2 := abs_le.mp (W_bound 11 1 1 0)
  norm_num at h0 h1 h2
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

-- rectangle bounds -8.1510393833357 -8.151039233690645
private theorem rectangle_finite : 2 * charged + neutral =
    -3977101782200637575826050901338553057936165/487925727219453114058214623807211717582944
    - 582141818645028538823537855939990405/548916443121884753315491451783113182280812 * W 12 0 0 0
    - 162384405208726079133503080026428435/60990715902431639257276827975901464697868 * W 12 1 0 0
    - 76127771800095426561954119238505180/45743036926823729442957620981926098523401 * W 12 1 1 0 := by
  linear_combination
    2 * charged_reduction
    + neutral_reduction
    + 376/9 * axis_z
    + 21201894163771521894584230556352681807884431/182972147707294917771830483927704394093604 * axis_one
    - 131/6 * axis_two
    + 11/6 * axis_three
    + 79626757715901282069540685938972026689201/30495357951215819628638413987950732348934 * axis_flux
    + 11268633265626254307341625852415343151224/137229110780471188328872862945778295570203 * axis_sym 1 1 0
    - 2043352529783057488033946199747987552167129/1097832886243769506630982903566226364561624 * axis_sym 1 1 1
    - 648036527076245828494173493021959695556365/548916443121884753315491451783113182280812 * rr0 0
    + 1939809135417301953974065236472752345377555/731888590829179671087321935710817576374416 * rr1 0
    + 11268633265626254307341625852415343151224/137229110780471188328872862945778295570203 * rr2 0
    - 2043352529783057488033946199747987552167129/2195665772487539013261965807132452729123248 * rr3 0
    + 50786980418245047780744463434541957044445/2195665772487539013261965807132452729123248 * rr0 1
    + 17096750595230899691147003128891314837835/45743036926823729442957620981926098523401 * rr1 1
    + 75499874302349948376800049520922085402265/2195665772487539013261965807132452729123248 * rr2 1
    - 30747697741886055307142908597297897918201/137229110780471188328872862945778295570203 * rr3 1
    + 3393380019793648271343910730371601279785/182972147707294917771830483927704394093604 * rr0 2
    + 139003442597889539286586513385067777720245/2195665772487539013261965807132452729123248 * rr1 2
    + 344333122562256552962000037859274858965/137229110780471188328872862945778295570203 * rr2 2
    - 1223236642846918974780263256957219951876961/26347989269850468159143589685589432749478976 * rr3 2
    + 274334403136469545171304494523227553735/57780678223356289822683310714011913924296 * rr0 3
    + 521308977977209045652216289250213050575/45743036926823729442957620981926098523401 * rr1 3
    - 5923850099578572876870917461420401187997/8782663089950156053047863228529810916492992 * rr2 3
    - 3285574351488359012240971627516409459747/365944295414589835543660967855408788187208 * rr3 3
    + 562315297906367781473721198739262392435/548916443121884753315491451783113182280812 * rr0 4
    + 379567594151854235139836199761546053081/182972147707294917771830483927704394093604 * rr1 4
    - 30278320469193840974021368082025817489/91486073853647458885915241963852197046802 * rr2 4
    - 1636500858477399379198464240377741768211/975851454438906228116429247614423435165888 * rr3 4
    + 9456621840461687336724877289464820320/45743036926823729442957620981926098523401 * rr0 5
    + 11483468207802143892425498044866329565/30495357951215819628638413987950732348934 * rr1 5
    - 45212619459932575412138271327092577369/487925727219453114058214623807211717582944 * rr2 5
    - 4685549971871166157351492913475383408/15247678975607909814319206993975366174467 * rr3 5
    + 22144079669832845403002249620613908015/548916443121884753315491451783113182280812 * rr0 6
    + 24997769682934077466796116871041888825/365944295414589835543660967855408788187208 * rr1 6
    - 969624889261876215780825528934538645/45743036926823729442957620981926098523401 * rr2 6
    - 13556236170665349494047112207763864177/243962863609726557029107311903605858791472 * rr3 6
    + 34238525655782227521216359621032120475/4391331544975078026523931614264905458246496 * rr0 7
    + 579027093361943789780047109173595050/45743036926823729442957620981926098523401 * rr1 7
    - 3003635333320747714101137433389097565/731888590829179671087321935710817576374416 * rr2 7
    - 902352840719366567229124845040672325/91486073853647458885915241963852197046802 * rr3 7
    + 858493959103854967882898295847706455/548916443121884753315491451783113182280812 * rr0 8
    + 1895944261961413493441986344660658535/731888590829179671087321935710817576374416 * rr1 8
    - 7634101916357551135220532653545155/15247678975607909814319206993975366174467 * rr2 8
    - 1209900665870539029046725915613790675/731888590829179671087321935710817576374416 * rr3 8
    + 791116745286499201954200810833541625/2195665772487539013261965807132452729123248 * rr0 9
    + 31307281063126086622143307075422850/45743036926823729442957620981926098523401 * rr1 9
    + 91692454584250277787613064824988645/731888590829179671087321935710817576374416 * rr2 9
    - 9910124139657392806881601320988840/45743036926823729442957620981926098523401 * rr3 9
    + 52921983513184412620321623267271855/548916443121884753315491451783113182280812 * rr0 10
    + 162384405208726079133503080026428435/731888590829179671087321935710817576374416 * rr1 10
    + 5855982446161186658611855326038860/45743036926823729442957620981926098523401 * rr2 10

/-- The color trace with two charged modes and one neutral mode. -/
theorem rectangle_interval :
    -8151040/1000000 < 2 * charged + neutral ∧
    2 * charged + neutral < -8151039/1000000 := by
  rw [rectangle_finite]
  have h0 := abs_le.mp (W_bound 11 0 0 0)
  have h1 := abs_le.mp (W_bound 11 1 0 0)
  have h2 := abs_le.mp (W_bound 11 1 1 0)
  norm_num at h0 h1 h2
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

end RectangleResponse
end
