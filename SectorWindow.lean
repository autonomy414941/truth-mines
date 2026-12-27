module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A single three-trace ratio along a path suffices

The two center sectors have nonnegative transfer weights. Scale each
weight by Z(1) / Z(2). Its first, second and third power sums will be
denoted by s, t, r. The two-sector sums satisfy s₊+s₋ = t₊+t₋ = p and
r₊+r₋ = p Z(1) Z(3) / Z(2)².

Only the normalized first moments in the two sectors need to be continuous.
The families of power sums can be supplied independently at every point.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace SectorWindow
open Set

def Moments (s t r : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ HasSum w s ∧
    HasSum (fun i => w i ^ 2) t ∧ HasSum (fun i => w i ^ 3) r

def loss (x : ℝ) := x * (1-x)^2

theorem loss_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ loss x :=
  mul_nonneg hx (sq_nonneg _)

theorem loss_sum {w : ℕ → ℝ} {s t r : ℝ}
    (hs : HasSum w s) (ht : HasSum (fun i => w i ^ 2) t)
    (hr : HasSum (fun i => w i ^ 3) r) :
    HasSum (fun i => loss (w i)) (s-2*t+r) := by
  have he : (fun i => loss (w i)) =
      (w - fun i => 2*w i^2) + (fun i => w i^3) := by
    funext i
    simp only [loss,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  exact (hs.sub (ht.mul_left 2)).add hr

theorem loss_sum_nonneg {s t r : ℝ} (hm : Moments s t r) : 0 ≤ s-2*t+r := by
  obtain ⟨w,h,hs,ht,hr⟩ := hm
  exact HasSum.nonneg (fun i => loss_nonneg (h i)) (loss_sum hs ht hr)

private theorem one_le_sum {w : ℕ → ℝ} {s : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : HasSum w s) (i : ℕ) : w i ≤ s := by
  refine hasSum_le (fun j => ?_) (hasSum_ite_eq i (w i)) hs
  by_cases h : j = i
  · simp [h]
  · simp [h,hw j]

private theorem off_le_tail {w : ℕ → ℝ} {s : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : HasSum w s) (i j : ℕ) (hj : j ≠ i) : w j ≤ s - w i := by
  refine hasSum_le (fun k => ?_) (hasSum_ite_eq j (w j)) (hs.sub (hasSum_ite_eq i (w i)))
  by_cases hk : k = i
  · simp [hk,Ne.symm hj]
  by_cases hk' : k = j
  · simp [hk',hj]
  · simp [hk',hk,hw k]

private theorem tail {w : ℕ → ℝ} {s e : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : HasSum w s) (he : HasSum (fun i => loss (w i)) e)
    (i : ℕ) {δ : ℝ} (hδ : s-w i ≤ δ) (hd : δ ≤ 1) :
    (1-δ)^2 * (s-w i) ≤ e := by
  refine hasSum_le (fun j => ?_) ((hs.sub (hasSum_ite_eq i (w i))).mul_left _) he
  by_cases h : j = i
  · simpa only [h,Pi.sub_apply,ite_true,sub_self,mul_zero] using loss_nonneg (hw i)
  simp only [h, ↓reduceIte,sub_zero,loss]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  exact pow_le_pow_left₀ (by linarith) (by linarith [off_le_tail hw hs i j h]) _

theorem sector {s t r : ℝ} (hm : Moments s t r) (hlo : 9/10 ≤ s) (hhi : s ≤ 11/10)
    (he : s-2*t+r ≤ 88/100000) :
    9/10 < s ∧ s < 11/10 ∧ s^2 ≤ 501/500*t := by
  obtain ⟨w,h,hs,ht,hr⟩ := hm
  have hd := loss_sum hs ht hr
  obtain ⟨i,hi⟩ : ∃ i, 24/25 < w i := by
    by_contra! hf
    have h' : (1/25)^2 * s ≤ s-2*t+r := by
      refine hasSum_le (fun i => ?_) (hs.mul_left _) hd
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (show 1/25 ≤ 1-w i by linarith [hf i]) _) (h i)
    linarith
  have hu : w i < 26/25 := by
    by_contra! hh
    have hu := one_le_sum (fun j => loss_nonneg (h j)) hd i
    have h₁ := mul_le_mul hh
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/25)
        (show 1/25 ≤ w i-1 by linarith) 2) (by positivity) (h i)
    rw [← neg_sq (w i-1),neg_sub] at h₁
    unfold loss at hu
    linarith
  have hf := tail h hs hd i (show s-w i ≤ 14/100 by linarith) (by norm_num)
  have hf' := tail h hs hd i (show s-w i ≤ 2/1000 by linarith) (by norm_num)
  have ht' := one_le_sum (fun j => sq_nonneg (w j)) ht i
  refine ⟨by linarith [one_le_sum h hs i],by linarith,?_⟩
  have ha := pow_le_pow_left₀ (show 0 ≤ s by linarith)
    (show s ≤ (100099/100000) * w i by linarith) 2
  nlinarith [sq_nonneg (w i)]

def deviation (s u : ℝ) := max |s-1| |u-1|

/-- At the boundary of the moment window the hypotheses are inconsistent. -/
theorem inward {s t r u v z : ℝ} (hs : Moments s t r) (hu : Moments u v z)
    (hn : s+u = t+v) (hk : r+z ≤ 2501/2500*(s+u))
    (h : deviation s u ≤ 1/10) :
    deviation s u < 1/10 ∧ s^2 ≤ 501/500*t ∧ u^2 ≤ 501/500*v := by
  rw [deviation,max_le_iff,abs_le,abs_le] at h
  have h₁ := loss_sum_nonneg hs
  have h₂ := loss_sum_nonneg hu
  obtain ⟨ha,hb,hc⟩ := sector hs (by linarith) (by linarith) (by linarith)
  obtain ⟨hd,he,hf⟩ := sector hu (by linarith) (by linarith) (by linarith)
  refine ⟨?_,hc,hf⟩
  rw [deviation,max_lt_iff,abs_lt,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- A bound on Z(n) Z(3n) / Z(2n)² on a connected path and a single anchor
in the window imply the projected inequalities at the other end. -/
theorem along {a b : ℝ} (hab : a ≤ b) (s t r u v z : ℝ → ℝ)
    (hs : ∀ x ∈ Icc a b, Moments (s x) (t x) (r x))
    (hu : ∀ x ∈ Icc a b, Moments (u x) (v x) (z x))
    (hn : ∀ x ∈ Icc a b, s x + u x = t x + v x)
    (hk : ∀ x ∈ Icc a b, r x + z x ≤ 2501/2500 * (s x + u x))
    (hc : ContinuousOn s (Icc a b)) (hd : ContinuousOn u (Icc a b))
    (hb : deviation (s b) (u b) ≤ 1/10) :
    (s a)^2 ≤ 501/500*t a ∧ (u a)^2 ≤ 501/500*v a := by
  let d (x) := deviation (s x) (u x)
  have he : ContinuousOn d (Icc a b) :=
    ((hc.sub continuousOn_const).abs).sup ((hd.sub continuousOn_const).abs)
  have h (x : ℝ) (hx : x ∈ Icc a b) := inward (hs x hx) (hu x hx) (hn x hx) (hk x hx)
  suffices d a ≤ 1/10 from (h a (left_mem_Icc.mpr hab) this).2
  by_contra! h₁
  obtain ⟨x,hx,h₀⟩ := intermediate_value_Icc' hab he (show 1/10 ∈ Icc (d b) (d a)
    from ⟨hb,h₁.le⟩)
  exact (h x hx h₀.le).1.ne h₀

theorem scaled {Z₁ Z₂ Z₃ X₁ X₂ Y₁ Y₂ X₃ Y₃ : ℝ} (h₁ : Z₁ = X₁+Y₁)
    (h₂ : Z₂ = X₂+Y₂) (h₃ : Z₃ = X₃+Y₃) (hp : 0 < Z₁) (hq : 0 < Z₂)
    (h : Z₁*Z₃ ≤ 2501/2500 * Z₂^2) :
    let c := Z₁/Z₂
    c*X₁+c*Y₁ = c^2*X₂+c^2*Y₂ ∧
    c^3*X₃+c^3*Y₃ ≤ 2501/2500 * (c*X₁+c*Y₁) := by
  dsimp
  rw [← mul_add,← mul_add,← mul_add,← h₁,← h₂,← h₃]
  constructor
  · field_simp
  · have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ Z₁^2 by positivity)
    field_simp
    nlinarith

theorem rescale {x y c : ℝ} (hc : 0 < c)
    (h : (c*x)^2 ≤ 501/500*(c^2*y)) : x^2 ≤ 501/500*y := by
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  nlinarith

theorem Moments.scale {s t r c : ℝ} (hm : Moments s t r) (hc : 0 ≤ c) :
    Moments (c*s) (c^2*t) (c^3*r) := by
  obtain ⟨w,h,hs,ht,hr⟩ := hm
  refine ⟨fun i => c*w i,fun i => mul_nonneg hc (h i),hs.mul_left c,?_,?_⟩
  · simp only [mul_pow]
    exact ht.mul_left _
  · simp only [mul_pow]
    exact hr.mul_left _

/-- Direct version in sector trace coordinates. No observable on a
blocked space is required. End point b is the solvable end of the path. -/
theorem projection {a b : ℝ} (hab : a ≤ b) (S T R U V W : ℝ → ℝ)
    (hs : ∀ x ∈ Icc a b, Moments (S x) (T x) (R x))
    (hu : ∀ x ∈ Icc a b, Moments (U x) (V x) (W x))
    (hp : ∀ x ∈ Icc a b, 0 < S x + U x)
    (hq : ∀ x ∈ Icc a b, 0 < T x + V x)
    (he : ∀ x ∈ Icc a b, (S x+U x)*(R x+W x) ≤ 2501/2500*(T x+V x)^2)
    (hc : ContinuousOn S (Icc a b)) (hd : ContinuousOn U (Icc a b))
    (hc₂ : ContinuousOn (fun x => T x + V x) (Icc a b))
    (hb : let c := (S b + U b)/(T b + V b)
          deviation (c*S b) (c*U b) ≤ 1/10) :
    S a ^ 2 ≤ 501/500*T a ∧ U a ^ 2 ≤ 501/500*V a := by
  let c x := (S x + U x)/(T x + V x)
  have cc : ContinuousOn c (Icc a b) :=
    (hc.add hd).div hc₂ (fun x hx => (hq x hx).ne')
  have cp (x) (hx : x ∈ Icc a b) : 0 < c x := div_pos (hp x hx) (hq x hx)
  have hn (x) (hx : x ∈ Icc a b) := scaled (X₁ := S x) (Y₁ := U x)
    (X₂ := T x) (Y₂ := V x) (X₃ := R x) (Y₃ := W x)
    rfl rfl rfl (hp x hx) (hq x hx) (he x hx)
  have h := along hab (fun x => c x*S x) (fun x => c x^2*T x) (fun x => c x^3*R x)
    (fun x => c x*U x) (fun x => c x^2*V x) (fun x => c x^3*W x)
    (fun x hx => (hs x hx).scale (cp x hx).le)
    (fun x hx => (hu x hx).scale (cp x hx).le)
    (fun x hx => (hn x hx).1) (fun x hx => (hn x hx).2) (cc.mul hc) (cc.mul hd) hb
  have h₀ := cp a (left_mem_Icc.mpr hab)
  exact ⟨rescale h₀ h.1,rescale h₀ h.2⟩

end SectorWindow

