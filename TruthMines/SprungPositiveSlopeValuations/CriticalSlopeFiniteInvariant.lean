module

public import TruthMines.SprungPositiveSlopeValuations.UniformPositiveSlopeValuations
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Tower-Independent Critical-Slope Finite Invariant and Deterministic Asymptotic Valuations

Resolves the full positive-slope critical-tie matrix-valuation locus (`v = p^{-k} / 2` and
`v₂ = 2 v (1 + p⁻¹ - p⁻²) = p^{-k} (1 + p⁻¹ - p⁻²)` in Lemma 8.15)—including as a strict sub-regime
the narrower positive-slope sporadic exclusion of Definition 8.3 (which, in Sprung's level index
`n_S` for roots of order `p^{n_S}`—corresponding to `n_S = n + 1` in our `0`-based wild level `n`
for roots of order `p^{n+1}`—additionally imposes
`n_S ≢ k (mod 2)` with `μ^♯ - μ^♭ > v - 2 v / (p³ + p²)` or `μ^♯ - μ^♭ = v - 2 v / (p³ + p²) ∧ λ^♯ > λ^♭`,
or `n_S ≡ k (mod 2)` with `μ^♯ - μ^♭ < 2 v / (p³ + p²) - v` or `μ^♯ - μ^♭ = 2 v / (p³ + p²) - v ∧ λ^♯ ≤ λ^♭`,
so that e.g. equal `μ^♯ = μ^♭` lies outside Definition 8.3's positive-slope sporadic exclusion even
when both matrix equations hold; Definition 8.3 also has a separate `v = 0` clause outside `v > 0`)—in
[F. Sprung, *Algebra & Number Theory* **11**(4), 885–928 (2017), Section 8](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=37)
(`0 sorry`):

1. **`TruncatedValuation` & `FrobeniusStep`**: Establishes truncated `p`-adic valuation loss
   invariance under `p²`-power Frobenius congruences on cyclotomic towers (`frob_phi`, `preserve`,
   `invariant`).
2. **`CriticalDichotomy` & `FiniteInvariant`**: Defines the explicit tower-independent finite-loss
   invariant `offset D k` (`ell D k` on the critical slope `2 v_p(a) = p^{-k}`, tracking the
   truncated valuation loss beyond Sprung's second-step quantity `v₂`, and
   `2 v_p(a) - p / ((p + 1) p^k) > 0` on non-critical slopes `2 v_p(a) > p^{-k}`), proves the
   all-layer continuant valuation rule (`all_slopes`), equivalence `offset D k = 0 ↔` infinite
   even-offset critical ties (`finite_test`), and strict independence of `offset D k` across
   compatible primitive-root towers (`tower_independence`).
3. **`ClosedFormAsymptoticValuation`**: Combines `FiniteInvariant`, `UniformWeights.close_tower`,
   `ContinuantSlope.tie_identity`, and `leading_of_isCompact_coeffs` into the single deterministic
   asymptotic valuation theorem `closedForm_valuation_of_isCompact_coeffs`, outputting
   `v (P a e z n f g) = closedFormPairVal p a k ℓ f g i j n` in terms of `k`, `ℓ = offset D k`,
   and the attained leading indices `(i, j)` for all `n ≥ N₀` and all primitive `p^{n+1}`-th roots
   `z` with zero unresolved disjunctions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open SprungStepValuation UniformWeights
open scoped Classical
namespace TruncatedValuation
variable {p n j : ℕ} [Fact p.Prime] {a b x y z t u w : ℂ_[p]} {l k r : ℝ}

def High (l : ℝ) (x : ℂ_[p]) := x ≠ 0 → l ≤ v x

lemma top (l : ℝ) : High l (0 : ℂ_[p]) := fun h => (h rfl).elim

lemma High.mono (h : High l x) (hr : r ≤ l) : High r x :=
  fun hx => hr.trans (h hx)

lemma High.of_norm (h : High l x) (he : ‖y‖ ≤ ‖x‖) : High l y := by
  intro hy
  have hx := norm_pos_iff.mp ((norm_pos_iff.mpr hy).trans_le he)
  exact (h hx).trans (le_of_not_gt (fun hh => he.not_gt ((vlt hy hx).mp hh)))

lemma High.add (hx : High l x) (hy : High l y) : High l (x+y) := by
  have ht := norm_add_le_max x y
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact hy.of_norm (ht.trans (max_le h le_rfl))
  exact hx.of_norm (ht.trans (max_le le_rfl h))

lemma High.sub (hx : High l x) (hy : High l y) : High l (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (hy.of_norm (norm_neg y).le)

lemma High.mul (hx : High l x) (hy : High k y) : High (l+k) (x*y) := by
  intro h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  rw [vmul h1 h2]
  exact add_le_add (hx h1) (hy h2)

lemma High.div (hx : High l x) (hy : y ≠ 0) : High (l-v y) (x/y) := by
  intro h
  have hn : x ≠ 0 := fun he => h (by rw [he,zero_div])
  rw [vdiv hn hy]
  linarith [hx hn]

lemma High.pow (hx : High l x) {m : ℕ} (hm : m ≠ 0) : High (m*l) (x^m) := by
  intro h
  have hn : x ≠ 0 := fun he => h (by rw [he,zero_pow hm])
  rw [vpow]
  exact mul_le_mul_of_nonneg_left (hx hn) (by positivity)

lemma integral : High 0 x ↔ ‖x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    exact iff_of_true (top _) zero_le_one
  rw [show High 0 x ↔ 0 ≤ v x from ⟨fun h => h hx,fun h _ => h⟩,← not_lt,
    ← vone p,vlt hx one_ne_zero,norm_one,not_lt]

lemma High.unit_mul (hx : High l x) (hy : High 0 y) : High l (x*y) := by
  simpa using hx.mul hy

lemma High.pow_unit (hx : High 0 x) (m : ℕ) : High 0 (x^m) := by
  rw [integral,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (integral.mp hx)

lemma lower_bound (hx : High l x) (hy : y ≠ 0) (h : v y < l) :
    x - y ≠ 0 ∧ v (x-y) = v y := by
  by_cases hm : x = 0
  · rw [hm,zero_sub,neg_ne_zero,vneg]
    exact ⟨hy,rfl⟩
  exact lower hm hy (lt_of_lt_of_le h (hx hm))

def loss (l : ℝ) (x : ℂ_[p]) := if x = 0 then 0 else max (l-v x) 0

lemma loss_zero : loss l x = 0 ↔ High l x := by
  by_cases hx : x = 0
  · rw [hx]; exact iff_of_true (by simp [loss]) (top _)
  rw [loss,ite_eq_right hx,show High l x ↔ l ≤ v x from ⟨fun h => h hx,fun h _ => h⟩]
  exact ⟨fun h => sub_nonpos.mp ((le_max_left _ _).trans h.le),fun h => max_eq_right (sub_nonpos.mpr h)⟩

lemma loss_nonneg (l : ℝ) (x : ℂ_[p]) : 0 ≤ loss l x := by
  unfold loss
  split
  · exact le_rfl
  exact le_max_right _ _

lemma congruent (h : High l (x-y)) : loss l x = loss l y := by
  by_cases hy : High l y
  · rw [loss_zero.mpr hy,loss_zero]
    simpa using h.add hy
  unfold High at hy
  push Not at hy
  obtain ⟨hn,ht⟩ := hy
  have hv := lower_bound h (neg_ne_zero.mpr hn) (by rw [vneg]; exact ht)
  rw [sub_neg_eq_add,sub_add_cancel,vneg] at hv
  rw [loss,loss,ite_eq_right hn,ite_eq_right hv.1,hv.2]

lemma loss_div (hy : y ≠ 0) : loss (l-v y) (x/y) = loss l x := by
  by_cases hx : x = 0
  · simp [loss,hx]
  rw [loss,loss,ite_eq_right hx,ite_eq_right (div_ne_zero hx hy),vdiv hx hy,sub_sub_sub_cancel_right]


lemma prime_add (hx : High 0 x) (hy : High 0 y) : High 1 ((x+y)^p-(x^p+y^p)) := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) x y,add_sub_cancel_left]
  apply High.unit_mul (by intro _; rw [vv])
  apply Finset.sum_induction _ (High (p := p) 0)
  · exact fun x y h k => h.add k
  · exact top _
  intro i _
  exact ((hx.pow_unit _).unit_mul (hy.pow_unit _)).unit_mul
    (integral.mpr (norm_natCast_le_one _ _))

lemma prime_sub (hx : High 0 x) (hy : High 0 y) : High 1 ((x-y)^p-(x^p-y^p)) := by
  have h := prime_add (hx.sub hy) hy
  rw [sub_add_cancel] at h
  rw [show (x-y)^p-(x^p-y^p) = 0 - (x^p - ((x-y)^p+y^p)) by ring]
  exact (top _).sub h

lemma squared (p : ℕ) [Fact p.Prime] : (p^2 : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

lemma power_near (hx : High 0 x) (hy : High 0 y) (h : High 1 (x-y)) (n : ℕ) :
    High 1 (x^n-y^n) := by
  induction n with
  | zero => simpa using (top (p := p) 1)
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = (x^n-y^n)*x+(x-y)*y^n by ring]
    exact (ih.unit_mul hx).add (h.unit_mul (hy.pow_unit _))

lemma square_sub (hx : High 0 x) (hy : High 0 y) :
    High 1 ((x-y)^(p^2)-(x^(p^2)-y^(p^2))) := by
  rw [sq,pow_mul,pow_mul,pow_mul]
  have h := power_near ((hx.sub hy).pow_unit _) ((hx.pow_unit _).sub (hy.pow_unit _))
    (prime_sub hx hy) p
  have h' := prime_sub (hx.pow_unit p) (hy.pow_unit p)
  simpa using h.add h'

lemma square_add (hx : High 0 x) (hy : High 0 y) :
    High 1 ((x+y)^(p^2)-(x^(p^2)+y^(p^2))) := by
  rw [sq,pow_mul,pow_mul,pow_mul]
  have h := power_near ((hx.add hy).pow_unit _) ((hx.pow_unit _).add (hy.pow_unit _))
    (prime_add hx hy) p
  have h' := prime_add (hx.pow_unit p) (hy.pow_unit p)
  simpa using h.add h'

lemma square_sum (hx : High 0 x) (m : ℕ) :
    High 1 ((∑ i ∈ Finset.range m, x^i)^(p^2) - ∑ i ∈ Finset.range m, (x^(p^2))^i) := by
  have hi (m : ℕ) : High 0 (∑ i ∈ Finset.range m, x^i) :=
    Finset.sum_induction _ (High 0) (fun x y h k => h.add k) (top _) (fun i _ => hx.pow_unit _)
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_pow (squared p),sub_zero]
    exact top _
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← pow_mul x _ m,mul_comm _ m,pow_mul]
    have h := square_add (hi m) (hx.pow_unit m)
    convert h.add ih using 1
    ring

end TruncatedValuation

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open SprungStepValuation UniformWeights TruncatedValuation
namespace FrobeniusStep
variable {p n j : ℕ} [Fact p.Prime] {a e r r' x y z t u u' : ℂ_[p]}

def L (p j : ℕ) := depth p j / ((p:ℝ)+1)

lemma q_pos (p : ℕ) [Fact p.Prime] : 0 < (p:ℝ)^2 := by
  have := ppos p
  positivity

lemma q_ge (p : ℕ) [Fact p.Prime] : 2 ≤ (p:ℝ)^2 := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  nlinarith

lemma pos (p j : ℕ) [Fact p.Prime] : 0 < L p j :=
  div_pos (depth_pos _ _) (by positivity)

lemma q_depth (p j : ℕ) [Fact p.Prime] : (p:ℝ)^2 * depth p (j+2) = depth p j := by
  rw [sq,mul_assoc,depth_step p (j+1),depth_step p j]

lemma qL (p j : ℕ) [Fact p.Prime] : (p:ℝ)^2 * L p (j+2) = L p j := by
  rw [L,← mul_div_assoc,q_depth,L]

lemma split_L (p j : ℕ) [Fact p.Prime] : L p j - L p (j+2) = defect p j := by
  rw [L,L,← sub_div,← q_depth p j,defect,← depth_step p (j+1)]
  field_simp
  ring

lemma de2 (p j : ℕ) [Fact p.Prime] : L p j ≤ defect p j + defect p j := by
  have h := mul_le_mul_of_nonneg_right (q_ge p) (pos p (j+2)).le
  rw [qL] at h
  linarith [split_L p j]

lemma qp (p j : ℕ) [Fact p.Prime] : L p j ≤ (p:ℝ)^2 * defect p j :=
  (de2 p j).trans (by
    rw [← two_mul]; exact mul_le_mul_of_nonneg_right (q_ge p) (small_defect p j).1.le)

lemma available (p j : ℕ) [Fact p.Prime] : L p j ≤ 1 - depth p (j+2) := by
  have h : depth p j ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (ppos p).le) |>.trans (by norm_num)
  have ht : (p:ℝ)+1 ≥ 2 := by linarith [ppos p]
  have h1 : 2 * L p j ≤ depth p j := by
    apply le_trans (mul_le_mul_of_nonneg_right ht (pos p j).le)
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : (p:ℝ)+1 ≠ 0))
  have h2 := mul_le_mul_of_nonneg_right (q_ge p) (depth_pos p (j+2)).le
  rw [q_depth] at h2
  linarith

lemma tend_L (p : ℕ) [Fact p.Prime] : Tendsto (L p) atTop (nhds 0) := by
  unfold L
  simpa using (tends p).div_const ((p:ℝ)+1)

def U (D : Factors p) (j : ℕ) := D.b (j+1) / D.b (j+2)

lemma un (D : Factors p) (j : ℕ) : U D j ≠ 0 :=
  div_ne_zero (D.bn _ (by omega)) (D.bn _ (by omega))

lemma uv (D : Factors p) (j : ℕ) : v (U D j) = defect p j := by
  rw [U,vdiv (D.bn _ (by omega)) (D.bn _ (by omega)),D.bd _ (by omega),D.bd _ (by omega),defect]

def Compatible (D : Factors p) := ∀ j : ℕ, High (L p j) ((U D (j+2))^(p^2)-U D j)


lemma frob_phi (Z : Tower p) (n : ℕ) :
    High 1 ((phi p (Z.root (n+2)))^(p^2) - phi p (Z.root n)) := by
  have hi := integral.mpr (root_norm (Z.prim (n+2))).le
  have ht := square_sum hi p
  have he : Z.root (n+2)^(p^2) = Z.root n := by
    rw [sq,pow_mul,Z.compatible (n+1),Z.compatible n]
  rw [he] at ht
  exact ht

lemma cyclotomic (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1) :
    Compatible (factors Z ha hs he) := by
  let D := factors Z ha hs he
  have hne : e ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
  have hu (m : ℕ) : U D m = phi p (Z.root (m+1)) / phi p (Z.root (m+2)) :=
    mul_div_mul_left _ _ hne
  intro j
  let x := phi p (Z.root (j+1))
  let y := phi p (Z.root (j+2))
  let X := phi p (Z.root (j+3))^(p^2)
  let Y := phi p (Z.root (j+4))^(p^2)
  have hy : y ≠ 0 := (val_phi (Z.prim (j+2))).1
  have hY : Y ≠ 0 := pow_ne_zero _ (val_phi (Z.prim (j+4))).1
  have hval : v Y = depth p (j+2) := by
    dsimp only [Y]
    rw [vpow,(val_phi (Z.prim (j+4))).2,Nat.cast_pow]
    exact q_depth p (j+2)
  have hu' : High 0 (x/y) := by
    rw [show x/y = U D j from (hu j).symm]
    intro _
    rw [uv]
    exact (small_defect p j).1.le
  have h1 : High 1 (X-x) := frob_phi Z (j+1)
  have h2 : High 1 (Y-y) := frob_phi Z (j+2)
  have ht := (h1.sub (h2.unit_mul hu')).div hY
  rw [hval,show (X-x-(Y-y)*(x/y))/Y = X/Y-x/y by field_simp; ring] at ht
  change High _ ((U D (j+2))^(p^2)-U D j)
  rw [hu,hu,div_pow]
  exact ht.mono (available p j)

def measure (r u : ℂ_[p]) := (1-r)^(p^2)-u^(p^2)/r
def ell (D : Factors p) (j : ℕ) :=
  loss ((p:ℝ)^2 * L p j) (measure (D.R j) (U D j)) / (p:ℝ)^2

lemma ell_nonneg (D : Factors p) (j : ℕ) : 0 ≤ ell D j :=
  div_nonneg (loss_nonneg _ _) (q_pos _).le

lemma frob_first (hr : High (defect p j) (r'-t)) (ht : v t = 0) :
    High (L p j) ((1-r')^(p^2)-(1-t^(p^2))) := by
  have hl := (available p j).trans (sub_le_self _ (depth_pos p _).le)
  have hu : High 0 t := fun _ => ht.ge
  have he := (hr.mono (small_defect p j).1.le).add hu
  rw [sub_add_cancel] at he
  have h1 := (square_sub (integral.mpr (norm_one (α := ℂ_[p])).le) he).mono hl
  rw [one_pow] at h1
  have h2 := (square_sub he hu).mono hl
  have h3 := hr.pow (squared p)
  rw [Nat.cast_pow] at h3
  have h4 := h3.mono (qp p j)
  convert h1.add (h2.sub h4) using 1
  ring

lemma frob_second (hr : High (defect p j) (r'-t)) (hr' : r' ≠ 0) (hrv : v r' = 0)
    (ht : t ≠ 0) (htv : v t = 0) (hu : v u = defect p j)
    (hc : High (L p j) (u'^(p^2)-u)) :
    High (L p j) (u'^(p^2)/r'-u/t) := by
  have hd : High (defect p j) (u/t) := fun hn => by
    have hz : u ≠ 0 := fun h => hn (by rw [h,zero_div])
    rw [vdiv hz ht,hu,htv,sub_zero]
  have hs := (hc.sub ((hr.mul hd).mono (de2 p j))).div hr'
  rw [hrv,sub_zero,show (u'^(p^2)-u-(r'-t)*(u/t))/r' = u'^(p^2)/r'-u/t by
    field_simp
    ring] at hs
  exact hs


lemma preserve (hr : r ≠ 0) (hrv : v r = 0) (hu : u ≠ 0) (huv : v u = defect p j)
    (hy : 1-r ≠ 0) (hyv : v (1-r) = defect p j) (hr' : r' ≠ 0) (hrv' : v r' = 0)
    (hstep : High (defect p j) (r'-u/(1-r)))
    (hc : High (L p j) (u'^(p^2)-u)) :
    loss ((p:ℝ)^2 * L p (j+2)) (measure r' u') =
      loss ((p:ℝ)^2 * L p j) (measure r u) := by
  have ht := div_ne_zero hu hy
  have htv : v (u/(1-r)) = 0 := by rw [vdiv hu hy,huv,hyv,sub_self]
  have h := (frob_first hstep htv).sub (frob_second hstep hr' hrv' ht htv huv hc)
  have hi : (1-r')^(p^2)-(1-(u/(1-r))^(p^2))-(u'^(p^2)/r'-u/(u/(1-r))) =
      measure r' u' - measure r u / ((1-r)^(p^2)/r) := by
    rw [measure,measure,div_pow]
    field_simp
    ring
  rw [hi] at h
  have hb := div_ne_zero (pow_ne_zero (p^2) hy) hr
  have hh : (p:ℝ)^2*L p j - v ((1-r)^(p^2)/r) = L p j := by
    rw [vdiv (pow_ne_zero _ hy) hr,vpow,Nat.cast_pow,hrv,sub_zero,hyv,
      ← mul_sub,show L p j - defect p j = L p (j+2) by linarith [split_L p j],qL]
  have hz := loss_div (l := (p:ℝ)^2 * L p j) (x := measure r u) hb
  rw [hh] at hz
  rw [qL,congruent h,hz]

lemma backstep (D : Factors p) (hj : 1 ≤ j) (hg : D.Good j) (hg' : D.Good (j+1))
    (hn : 1-D.R j ≠ 0) :
    D.R (j+2) - U D j/(1-D.R j) = D.a^2 / D.b (j+2) - U D j := by
  have h1 := D.bn (j+1) (by omega)
  have h2 := D.bn (j+2) (by omega)
  have ha := D.an
  have hr := D.r_nz hj hg
  have hd := D.nonzero_difference hj hg hg'
  rw [D.r_step (show 1 ≤ j+1 by omega) hg',D.r_step hj hg,U]
  field_simp
  ring

lemma invariant (D : Factors p) (hc : Compatible D) (hj : 1 ≤ j) (hb : 0 ≤ D.B j)
    (hg : D.Good j) (hw : D.w j = 0)
    (hy : 1-D.R j ≠ 0) (hyv : v (1-D.R j) = defect p j)
    (hg' : D.Good (j+1)) (hg'' : D.Good (j+2)) (hw' : D.w (j+2) = 0) :
    ell D (j+2) = ell D j := by
  have hv : High (defect p j) (D.R (j+2)-U D j/(1-D.R j)) := by
    rw [backstep D hj hg hg' hy]
    apply High.sub
    · intro _
      rw [vdiv (pow_ne_zero _ D.an) (D.bn _ (by omega)),vpow,Nat.cast_ofNat,
        D.bd _ (by omega),defect]
      unfold B at hb
      linarith [depth_lt p (Nat.lt_succ_self j)]
    · intro _
      exact (uv D j).ge
  unfold ell
  rw [preserve (D.r_nz hj hg) hw (un D j) (uv D j) hy hyv
     (D.r_nz (by omega) hg'') hw' hv (hc j)]

end FrobeniusStep

open Filter RootValues Continuants Continuants.Factors ContinuantSlope SprungStepValuation
open TruncatedValuation FrobeniusStep
namespace CriticalDichotomy
variable {p n j k : ℕ} [Fact p.Prime] {D : Factors p} {a e : ℂ_[p]} {l : ℝ}

lemma value_ratio (hj : 1 ≤ j) (hg : D.Good j) (hw : D.w j = 0) :
    (U D j)^(p^2)/D.R j ≠ 0 ∧
    v ((U D j)^(p^2)/D.R j) = (p:ℝ)^2 * defect p j := by
  have hn := D.r_nz hj hg
  have h := pow_ne_zero (p^2) (un D j)
  unfold w at hw
  exact ⟨div_ne_zero h hn,by rw [vdiv h hn,vpow,Nat.cast_pow,uv,hw,sub_zero]⟩

lemma eval_ell {x : ℝ} (h : x ≤ defect p j) (hn : measure (D.R j) (U D j) ≠ 0)
    (he : v (measure (D.R j) (U D j)) = (p:ℝ)^2*x) : ell D j = L p j - x := by
  have hl := split_L p j
  have hx : 0 < L p j - x := by linarith [pos p (j+2)]
  rw [ell,loss,ite_eq_right hn,he,← mul_sub,max_eq_left (mul_pos (q_pos p) hx).le,
    mul_div_cancel_left₀ _ (q_pos p).ne']

lemma shallow (hj : 1 ≤ j) (hg : D.Good j) (hw : D.w j = 0)
    (hy : 1-D.R j ≠ 0) (hv : v (1-D.R j) < defect p j) :
    ell D j = L p j - v (1-D.R j) ∧ L p (j+2) < ell D j := by
  obtain ⟨hn,hv'⟩ := value_ratio hj hg hw
  have hY := pow_ne_zero (p^2) hy
  obtain ⟨hd,he⟩ := left hY hn (by
    rw [hv',vpow,Nat.cast_pow]
    exact mul_lt_mul_of_pos_left hv (q_pos p))
  rw [vpow,Nat.cast_pow] at he
  have hh := eval_ell (D := D) hv.le hd he
  exact ⟨hh,by linarith [split_L p j]⟩

lemma deep (hj : 1 ≤ j) (hg : D.Good j) (hw : D.w j = 0)
    (hy : 1-D.R j ≠ 0 → defect p j < v (1-D.R j)) : ell D j = L p (j+2) := by
  obtain ⟨hn,hv⟩ := value_ratio hj hg hw
  have he : ∃ l : ℝ, defect p j < l ∧ High l (1-D.R j) := by
    by_cases hy' : 1-D.R j = 0
    · rw [hy']
      exact ⟨_,lt_add_one _,TruncatedValuation.top _⟩
    exact ⟨_,hy hy',fun _ => le_rfl⟩
  obtain ⟨l,hl,h⟩ := he
  obtain ⟨hd,he⟩ := lower_bound (h.pow (squared p)) hn (by
    rw [hv,Nat.cast_pow]
    exact mul_lt_mul_of_pos_left hl (q_pos p))
  rw [eval_ell (D := D) (le_refl (defect p j)) hd (he.trans hv)]
  linarith [split_L p j]

lemma tied (hj : 1 ≤ j) (hg : D.Good j) (hw : D.w j = 0)
    (hv : v (1-D.R j) = defect p j) : ell D j ≤ L p (j+2) := by
  have h1 : High ((p:ℝ)^2 * defect p j) ((1-D.R j)^(p^2)) := fun _ => by
    rw [vpow,Nat.cast_pow,hv]
  have h2 : High ((p:ℝ)^2 * defect p j) ((U D j)^(p^2)/D.R j) :=
    fun _ => (value_ratio hj hg hw).2.ge
  rw [ell,div_le_iff₀ (q_pos p),loss]
  split
  · exact (mul_pos (pos p _) (q_pos p)).le
  rename_i h
  apply max_le _ (mul_pos (pos p _) (q_pos p)).le
  have he := (h1.sub h2) h
  unfold FrobeniusStep.measure
  rw [← split_L p j] at he
  linarith


lemma after_pos (hj : 1 ≤ j) (hg : D.Good j) (hw : 0 < D.w j) :
    D.Good (j+1) ∧ v (D.c (j+1)) = v (D.c (j-1)) + depth p j ∧
      D.w (j+1) = D.B (j+1) - D.w j := by
  obtain ⟨hn,he⟩ := D.next_pos hj hg hw
  refine ⟨hn,?_,he⟩
  rw [D.w_formula (by omega) hn,D.w_formula hj hg,Nat.succ_sub_one,B] at he
  linarith

lemma unit_step (hj : 1 ≤ j) (hb : 0 ≤ D.B j) (hg : D.Good j) (hw : D.w j = 0)
    (hy : 1-D.R j ≠ 0) :
    D.Good (j+1) ∧ D.Good (j+2) ∧ 0 ≤ v (1-D.R j) ∧
    v (D.c (j+1)) = v (D.c j) + v D.a + v (1-D.R j) ∧
    v (D.c (j+2)) = v (D.c j) + depth p (j+1) ∧
    D.w (j+2) = defect p j - v (1-D.R j) := by
  have hn : D.R j-1 ≠ 0 := by rw [← neg_sub,neg_ne_zero]; exact hy
  have he : v (D.R j-1) = v (1-D.R j) := by rw [← neg_sub,vneg]
  have ht := unit_bound (D.r_nz hj hg) hn hw
  obtain ⟨hn',h⟩ := D.good_next hj hg hn
  rw [he,hw,sub_zero] at h
  rw [he] at ht
  have hp : 0 < D.w (j+1) := by linarith [D.increasing j]
  obtain ⟨hg',hv',hw'⟩ := after_pos (by omega) hn' hp
  refine ⟨hn',hg',ht,?_,hv',?_⟩
  · rw [D.w_formula (by omega) hn',Nat.succ_sub_one,B] at h
    linarith
  · rw [hw',h,B,B,defect]
    ring

lemma unit_zero (hj : 1 ≤ j) (hg : D.Good j) (hy : 1-D.R j = 0) :
    D.c (j+1) = 0 ∧ D.c (j+2) ≠ 0 ∧
    v (D.c (j+2)) = v (D.c j) + depth p (j+1) := by
  have h0 : D.c (j+1) = 0 := by
    rw [D.rec_step hj]
    have hh := sub_eq_zero.mp hy
    rw [R,eq_div_iff (mul_ne_zero (D.bn _ hj) hg.2),one_mul] at hh
    exact sub_eq_zero.mpr hh.symm
  refine ⟨h0,D.adjacent _ h0,?_⟩
  rw [D.rec_step (show 1 ≤ j+1 by omega),h0,mul_zero,zero_sub,vneg,Nat.succ_sub_one,
    vmul (D.bn _ (by omega)) hg.1,D.bd _ (by omega),add_comm]

lemma stable_growth (hj : 1 ≤ j) (h : D.Stable j) :
    D.Stable (j+2) ∧ D.w (j+2) = D.w j + defect p j ∧
    v (D.c (j+1)) = v (D.c j) + v D.a - D.w j ∧
    v (D.c (j+2)) = v (D.c j) + depth p (j+1) := by
  obtain ⟨h1,e1⟩ := D.stable_next hj h
  obtain ⟨h2,hv2,e2⟩ := after_pos (by omega) h1.1 h1.2.1
  refine ⟨(D.stable_next (by omega) h1).1,?_,?_,hv2⟩
  · rw [e2,e1,B,B,defect]
    ring
  rw [D.w_formula (by omega) h1.1,B,Nat.succ_sub_one] at e1
  linarith

lemma reset_growth (hs : D.Stable (j+1)) (hw : D.w (j+1) = D.B (j+1)) :
    D.Stable (j+2) ∧ D.w (j+2) = defect p j ∧
    v (D.c (j+1)) = v (D.c j) + v D.a ∧
    v (D.c (j+2)) = v (D.c j) + depth p (j+1) := by
  obtain ⟨h,e⟩ := D.stable_next (by omega) hs
  refine ⟨h,?_,?_,(after_pos (by omega) hs.1 hs.2.1).2.1⟩
  · rw [e,hw,B,B,defect]
    ring
  rw [D.w_formula (by omega) hs.1,B,Nat.succ_sub_one] at hw
  linarith


inductive Phase (D : Factors p) (l : ℝ) (j : ℕ) : Prop
  | hit (hg : D.Good j) (hw : D.w j = 0) (he : l = ell D j)
  | settled (hs : D.Stable j) (hw : D.w j = l - L p j)
  | reset (hs : D.Stable (j+1)) (hw : D.w (j+1) = D.B (j+1)) (he : l = L p j)

def Updated (D : Factors p) (j : ℕ) (x : ℝ) :=
  D.c (j+1) ≠ 0 ∧ v (D.c (j+1)) = v (D.c j) + v D.a + x

def Exceptional (D : Factors p) (j : ℕ) :=
  D.Good j ∧ D.w j = 0 ∧ ((1-D.R j = 0 ∧ D.c (j+1) = 0) ∨
    (1-D.R j ≠ 0 ∧ defect p j ≤ v (1-D.R j) ∧ Updated D j (v (1-D.R j))))

def AdjacentRule (D : Factors p) (l : ℝ) (j : ℕ) :=
  (l < L p (j+2) → Updated D j (defect p j)) ∧
  (L p (j+2) < l → Updated D j (L p j - l)) ∧
  (l = L p (j+2) → Exceptional D j)

lemma strictly (h : L p (j+2) < l) (h' : Updated D j (L p j - l)) :
    AdjacentRule D l j :=
  ⟨fun hh => (h.not_gt hh).elim,fun _ => h',fun he => (h.ne he.symm).elim⟩

lemma boundary (h : l = L p (j+2)) (h' : Exceptional D j) :
    AdjacentRule D l j :=
  ⟨fun hh => (hh.ne h).elim,fun hh => (hh.ne h.symm).elim,fun _ => h'⟩

lemma hit_step (hc : Compatible D) (hj : 1 ≤ j) (hb : 0 ≤ D.B j)
    (hg : D.Good j) (hw : D.w j = 0) :
    Phase D (ell D j) (j+2) ∧
    v (D.c (j+2)) = v (D.c j) + depth p (j+1) ∧ AdjacentRule D (ell D j) j := by
  by_cases hy : 1-D.R j = 0
  · obtain ⟨hz,_,hv⟩ := unit_zero hj hg hy
    have he := deep hj hg hw (fun h => (h hy).elim)
    have hr := D.restart (j+1) hz (by
      linarith [D.increasing j,D.increasing (j+1),D.increasing (j+2)])
    have hwe : D.w (j+1+2) = D.B (j+1+2) := by
      rw [D.w_formula (by omega) hr.1,show D.c (j+1+2) = D.a*D.c (j+1+1) by
        rw [c,hz,mul_zero,sub_zero],vmul D.an (show D.c (j+1+1) ≠ 0 from hr.1.2),B,
        show j+1+2-1 = j+1+1 by omega]
      ring
    exact ⟨.reset hr hwe he,hv,boundary he ⟨hg,hw,Or.inl ⟨hy,hz⟩⟩⟩
  obtain ⟨h1,h2,hv,hv1,hv2,hw'⟩ := unit_step hj hb hg hw hy
  rcases lt_trichotomy (v (1-D.R j)) (defect p j) with h|h|h
  · obtain ⟨he,hh⟩ := shallow hj hg hw hy h
    have hs : D.Stable (j+2) := by
      refine ⟨h2,by linarith,?_⟩
      rw [hw',defect,B]
      unfold B at hb
      linarith [depth_lt p (Nat.lt_succ_self j)]
    exact ⟨.settled hs (by linarith [split_L p j]),hv2,strictly hh ⟨h1.1,by linarith⟩⟩
  · have hn : D.w (j+2) = 0 := by rw [hw',h,sub_self]
    have he := invariant D hc hj hb hg hw hy h h1 h2 hn
    have hh := tied hj hg hw h
    exact ⟨.hit h2 hn he.symm,hv2,⟨fun _ => ⟨h1.1,by linarith⟩,
      fun ha => (hh.not_gt ha).elim,
      fun _ => ⟨hg,hw,Or.inr ⟨hy,h.ge,h1.1,hv1⟩⟩⟩⟩
  · have he := deep hj hg hw (fun _ => h)
    obtain ⟨h3,hw3⟩ := D.next_neg (by omega) h2 (by linarith)
    have hs : D.Stable (j+3) := ⟨h3, by
      linarith [D.increasing j,D.increasing (j+1),D.increasing (j+2)],hw3.le⟩
    exact ⟨.reset hs hw3 he,hv2,boundary he ⟨hg,hw,Or.inr ⟨hy,h.le,h1.1,hv1⟩⟩⟩

lemma Phase.go (hc : Compatible D) (hj : 1 ≤ j) (hb : 0 ≤ D.B j) (h : Phase D l j) :
    Phase D l (j+2) ∧ v (D.c (j+2)) = v (D.c j) + depth p (j+1) ∧ AdjacentRule D l j := by
  have hn : L p (j+2) < L p j := by linarith [split_L p j,(small_defect p j).1]
  cases h with
  | hit hg hw he => rw [he]; exact hit_step hc hj hb hg hw
  | settled hs hw =>
    obtain ⟨hs',hw',hv,hv'⟩ := stable_growth hj hs
    have ht := (D.stable_next hj hs).1.1.1
    exact ⟨.settled hs' (by linarith [split_L p j]),hv',
      strictly (by linarith [hs.2.1]) ⟨ht,by linarith⟩⟩
  | reset hs hw he =>
    obtain ⟨hs',hw',hv,hv'⟩ := reset_growth hs hw
    exact ⟨.settled hs' (by linarith [split_L p j]),hv',
      strictly (by linarith) ⟨hs.1.1,by linarith⟩⟩


lemma Phase.nonzero (h : Phase D l j) : D.c j ≠ 0 := by
  cases h with
  | hit hg _ _ => exact hg.1
  | settled hs _ => exact hs.1.1
  | reset hs _ _ => exact hs.1.2

def Tie (D : Factors p) (j : ℕ) :=
  D.Good j ∧ D.w j = 0 ∧ 1-D.R j ≠ 0 ∧ v (1-D.R j) = defect p j

lemma Phase.repeats (hj : 1 ≤ j) (h : Phase D 0 j) : Tie D j := by
  cases h with
  | settled hs hw => linarith [pos p j,hs.2.1]
  | reset _ _ he => linarith [pos p j]
  | hit hg hw he =>
    have hy : 1-D.R j ≠ 0 := by
      intro hy
      have hh := deep hj hg hw (fun hn => (hn hy).elim)
      linarith [pos p (j+2)]
    refine ⟨hg,hw,hy,?_⟩
    rcases lt_trichotomy (v (1-D.R j)) (defect p j) with ht|ht|ht
    · linarith [(shallow hj hg hw hy ht).2,pos p (j+2)]
    · exact ht
    · linarith [deep hj hg hw (fun _ => ht),pos p (j+2)]

lemma Phase.breaks (hj : 1 ≤ j) (h : Phase D l j) (hl : L p (j+2) < l) :
    ¬ Tie D j := by
  intro ht
  cases h with
  | hit hg hw he => linarith [tied hj hg hw ht.2.2.2]
  | settled hs _ => linarith [hs.2.1,ht.2.1]
  | reset hs hw _ =>
    have hy := ht.2.2
    have hr : D.R j-1 ≠ 0 := by rw [← neg_sub,neg_ne_zero]; exact hy.1
    have hv : v (D.R j-1) = defect p j := by rw [← neg_sub,vneg]; exact hy.2
    have he := (D.good_next hj ht.1 hr).2
    linarith [ht.2.1,(small_defect p j).1]

end CriticalDichotomy

open Filter RootValues Continuants Continuants.Factors ContinuantSlope SprungStepValuation
open TruncatedValuation FrobeniusStep CriticalDichotomy
namespace FiniteInvariant
variable {p n j k m : ℕ} [Fact p.Prime] {D : Factors p} {a e : ℂ_[p]} {l : ℝ}

def First (D : Factors p) (k : ℕ) :=
  1 ≤ k ∧ 0 ≤ D.B k ∧ ∀ i : ℕ, 1 ≤ i → i < k → D.B i < 0

lemma exists_first (D : Factors p) : ∃ k, First D k := by
  have h : ∃ i : ℕ, 1 ≤ i ∧ 0 ≤ D.B i := by
    obtain ⟨i,hi,ht⟩ := ((eventually_ge_atTop 1).and D.threshold).exists
    exact ⟨i,hi,ht.le⟩
  classical
  obtain ⟨hi,hb⟩ := Nat.find_spec h
  exact ⟨_,hi,hb,fun i hi' him => lt_of_not_ge fun hb' => Nat.find_min h him ⟨hi',hb'⟩⟩

lemma before (hk : 1 ≤ k) (hi : ∀ i : ℕ, 1 ≤ i → i < k → D.B i < 0) :
    D.Good k ∧ D.w k = D.B k ∧ v (D.c k) = k*v D.a := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hg : D.Good 1 := ⟨D.an,one_ne_zero⟩
    refine ⟨hg,?_,?_⟩
    · rw [D.w_formula le_rfl hg,B]
      change v D.a+v D.a-(depth p 1+v (1 : ℂ_[p])) = _
      rw [vone]
      ring
    · change v D.a = _
      simp
  | succ k hk ih =>
    obtain ⟨hg,hw,hv⟩ := ih (fun i h h' => hi i h (by omega))
    obtain ⟨hg',he⟩ := D.next_neg hk hg (hw.trans_lt (hi k hk (by omega)))
    refine ⟨hg',he,?_⟩
    rw [D.w_formula (by omega) hg',Nat.succ_sub_one,B] at he
    rw [Nat.cast_add,Nat.cast_one]
    linarith

lemma onwards (hk : First D k) (hj : k ≤ j) : 0 ≤ D.B j := by
  induction j, hj using Nat.le_induction with
  | base => exact hk.2.1
  | succ j _ ih => exact ih.trans (D.increasing j).le

def offset (D : Factors p) (k : ℕ) :=
  if D.B k = 0 then ell D k else D.B k + L p k

lemma offset_nonneg (hk : First D k) : 0 ≤ offset D k := by
  unfold offset
  split
  · exact ell_nonneg _ _
  · exact add_nonneg hk.2.1 (pos p _).le

lemma initial (hk : First D k) : Phase D (offset D k) k ∧ v (D.c k) = k*v D.a := by
  obtain ⟨hg,hw,hv⟩ := before hk.1 hk.2.2
  refine ⟨?_,hv⟩
  unfold offset
  split
  next he => exact .hit hg (hw.trans he) rfl
  next he =>
    exact .settled ⟨hg,hw.symm ▸ lt_of_le_of_ne hk.2.1 (Ne.symm he),hw.le⟩
      (by rw [add_sub_cancel_right,hw])

def mainValue (D : Factors p) (k j : ℕ) :=
  k*v D.a + (p:ℝ) / ((p:ℝ)^2-1) * (depth p k - depth p j)

lemma update_value (D : Factors p) (k j : ℕ) :
    mainValue D k j + depth p (j+1) = mainValue D k (j+2) := by
  have hp : 0 < (p:ℝ)^2-1 := by linarith [q_ge p]
  rw [mainValue,mainValue,← q_depth p j,← depth_step p (j+1)]
  field_simp
  ring

lemma iterate (hc : Compatible D) (hk : First D k) (m : ℕ) :
    Phase D (offset D k) (k+2*m) ∧ v (D.c (k+2*m)) = mainValue D k (k+2*m) := by
  induction m with
  | zero => simpa [mainValue] using initial hk
  | succ m ih =>
    obtain ⟨h,hv,_⟩ := ih.1.go hc (by have := hk.1; omega) (onwards hk (by omega))
    rw [show k+2*(m+1)=k+2*m+2 by omega]
    exact ⟨h,by rw [hv,ih.2,update_value]⟩


def Growth (D : Factors p) (k : ℕ) :=
  ∀ m : ℕ, let h := k+2*m
  D.c h ≠ 0 ∧ v (D.c h) = mainValue D k h ∧ AdjacentRule D (offset D k) h

theorem formula (hc : Compatible D) (hk : First D k) : Growth D k := by
  intro m
  obtain ⟨h,hv⟩ := iterate hc hk m
  exact ⟨h.nonzero,hv,(h.go hc (by have := hk.1; omega) (onwards hk (by omega))).2.2⟩

lemma below (p k : ℕ) [Fact p.Prime] (hl : 0 < l) :
    ∀ᶠ m : ℕ in atTop, L p (k+2*m) < l := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tend_L p).eventually (gt_mem_nhds hl))
  filter_upwards [eventually_ge_atTop N] with m hm
  exact hN (k+2*m) (by omega)

lemma repeat_forever (hc : Compatible D) (hk : First D k) (he : offset D k = 0) (m : ℕ) :
    Tie D (k+2*m) := by
  have h := (iterate hc hk m).1
  rw [he] at h
  exact h.repeats (by have := hk.1; omega)

lemma end_ties (hc : Compatible D) (hk : First D k) (hl : 0 < offset D k) :
    ∀ᶠ m : ℕ in atTop, ¬ Tie D (k+2*m) := by
  filter_upwards [below p k hl] with m hm
  have h := (iterate hc hk m).1
  apply h.breaks (by have := hk.1; omega)
  linarith [split_L p (k+2*m),(small_defect p (k+2*m)).1]

theorem finite_test (hc : Compatible D) (hk : First D k) :
    (offset D k = 0 ↔ ∀ m : ℕ, Tie D (k+2*m)) ∧
    (offset D k = 0 ↔ ∃ᶠ m : ℕ in atTop, Tie D (k+2*m)) := by
  constructor
  · refine ⟨repeat_forever hc hk,?_⟩
    intro h
    by_contra he
    obtain ⟨m,hm⟩ := (end_ties hc hk (lt_of_le_of_ne (offset_nonneg hk) (Ne.symm he))).exists
    exact hm (h m)
  constructor
  · exact fun he => (Eventually.of_forall (repeat_forever hc hk he)).frequently
  intro h
  by_contra he
  exact h (end_ties hc hk (lt_of_le_of_ne (offset_nonneg hk) (Ne.symm he)))

theorem all_slopes (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1) :
    let D := factors Z ha hs he
    ∃ k, First D k ∧ Growth D k ∧
      (offset D k = 0 ↔ ∀ m : ℕ, Tie D (k+2*m)) ∧
      (offset D k = 0 ↔ ∃ᶠ m : ℕ in atTop, Tie D (k+2*m)) := by
  let D := factors Z ha hs he
  obtain ⟨k,hk⟩ := exists_first D
  have hc := cyclotomic Z ha hs he
  exact ⟨k,hk,formula hc hk,finite_test hc hk⟩


lemma value_on_towers (Z W : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1) :
    ∀ᶠ n in atTop, v ((factors Z ha hs he).c n) = v ((factors W ha hs he).c n) := by
  filter_upwards [UniformWeights.close_tower Z ha hs he,eventually_ge_atTop 1] with n hn hi
  have h := (((hn.2 (W.root n) (W.prim n)).1).abs (small (W.prim n)) hn.1.1).2.2
  rw [UniformWeights.top,(column W ha hs he hi).1] at h
  exact h.symm

lemma faster {D' : Factors p} (ha : v D.a = v D'.a) (hc : Compatible D) (hc' : Compatible D')
    (hk : First D k) (hk' : First D' k) (h : offset D' k < offset D k) :
    ∀ᶠ m : ℕ in atTop, v (D.c (k+2*m+1)) < v (D'.c (k+2*m+1)) := by
  have hv (m : ℕ) : v (D.c (k+2*m)) = v (D'.c (k+2*m)) := by
    rw [(iterate hc hk m).2,(iterate hc' hk' m).2,mainValue,mainValue,ha]
  have h1 := below p k ((offset_nonneg hk').trans_lt h)
  have h2 : ∀ᶠ m : ℕ in atTop, Updated D (k+2*m) (L p (k+2*m)-offset D k) := by
    filter_upwards [h1] with m hm
    exact (formula hc hk m).2.2.2.1 (by
      linarith [split_L p (k+2*m),(small_defect p (k+2*m)).1])
  rcases (offset_nonneg hk').eq_or_lt with he|he
  · filter_upwards [h1,h2] with m hm hu
    have hy := ((formula hc' hk' m).2.2.1 (by rw [← he]; exact pos _ _)).2
    rw [hu.2,hy,hv,ha]
    linarith [(small_defect p (k+2*m)).1]
  filter_upwards [h2,below p k he] with m hu hm
  have h3 : L p (k+2*m+2) < offset D' k := by
    linarith [split_L p (k+2*m),(small_defect p (k+2*m)).1]
  rw [hu.2,((formula hc' hk' m).2.2.2.1 h3).2,hv,ha]
  linarith

theorem tower_independence (Z W : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1)
    (hk : First (factors Z ha hs he) k) :
    offset (factors Z ha hs he) k = offset (factors W ha hs he) k := by
  have hz := cyclotomic Z ha hs he
  have hw := cyclotomic W ha hs he
  have hk' : First (factors W ha hs he) k := hk
  have hv := value_on_towers Z W ha hs he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  rcases lt_trichotomy (offset (factors Z ha hs he) k) (offset (factors W ha hs he) k) with h|h|h
  · obtain ⟨m,hm,h'⟩ := ((eventually_ge_atTop N).and (faster (D' := factors Z ha hs he) (D := factors W ha hs he) rfl hw hz hk' hk h)).exists
    exact (h'.ne (hN (k+2*m+1) (by omega)).symm).elim
  · exact h
  obtain ⟨m,hm,h'⟩ := ((eventually_ge_atTop N).and (faster (D' := factors W ha hs he) (D := factors Z ha hs he) rfl hz hw hk hk' h)).exists
  exact (h'.ne (hN (k+2*m+1) (by omega))).elim

end FiniteInvariant

namespace ClosedFormAsymptoticValuation

open Filter Topology IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open TailEstimate SprungStepValuation UniformWeights UniformValuation
open TruncatedValuation FrobeniusStep CriticalDichotomy FiniteInvariant

/-- Purely arithmetic characterization of the unique critical slope threshold `k ≥ 1`:
`p⁻ᵏ ≤ 2 · va` while `2 · va < p⁻ʳ` for all `1 ≤ r < k`. -/
def IsCriticalThreshold (p : ℕ) (va : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ 1 / (p : ℝ) ^ k ≤ 2 * va ∧ ∀ r : ℕ, 1 ≤ r → r < k → 2 * va < 1 / (p : ℝ) ^ r

lemma first_iff_isCriticalThreshold {p : ℕ} [Fact p.Prime] {D : Factors p} {k : ℕ} :
    First D k ↔ IsCriticalThreshold p (v D.a) k := by
  unfold First IsCriticalThreshold B depth
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, fun r hr1 hrk ↦ by linarith [h3 r hr1 hrk]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, fun r hr1 hrk ↦ by linarith [h3 r hr1 hrk]⟩⟩

/-- Closed-form valuation of even-offset continuants `c_{k + 2m}` (`n ≡ k mod 2`). -/
def evenContinuantVal (p : ℕ) (va : ℝ) (k n : ℕ) : ℝ :=
  (k : ℝ) * va + (p : ℝ) / ((p : ℝ) ^ 2 - 1) * (1 / (p : ℝ) ^ k - 1 / (p : ℝ) ^ n)

/-- Closed-form asymptotic continuant valuation `v_p(c_n)` across both parities of `n - k`
in terms of the critical threshold `k` and the tower-independent invariant `ℓ = offset D k`. -/
def continuantVal (p : ℕ) (va : ℝ) (k : ℕ) (ℓ : ℝ) (n : ℕ) : ℝ :=
  if (n - k) % 2 = 0 then
    evenContinuantVal p va k n
  else
    evenContinuantVal p va k (n - 1) + va +
      if ℓ = 0 then
        1 / (p : ℝ) ^ n - 1 / (p : ℝ) ^ (n + 1)
      else
        1 / (((p : ℝ) + 1) * (p : ℝ) ^ (n - 1)) - ℓ

/-- Closed-form sharp-branch leading valuation at level `n + 1`. -/
def sharpBranchVal (p : ℕ) (va : ℝ) (k : ℕ) (ℓ : ℝ) (muSharp : ℝ) (i n : ℕ) : ℝ :=
  muSharp + (i : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ n) + continuantVal p va k ℓ n

/-- Closed-form flat-branch leading valuation at level `n + 1`. -/
def flatBranchVal (p : ℕ) (va : ℝ) (k : ℕ) (ℓ : ℝ) (muFlat : ℝ) (j n : ℕ) : ℝ :=
  muFlat + (j : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n +
    continuantVal p va k ℓ (n - 1)

/-- Single deterministic closed-form asymptotic valuation of `P a e z n f g` for all `n ≥ N₀`
and all primitive `p^{n+1}`-th roots of unity `z`, resolving the tie vs. non-tie shift via
`i = j ∧ ℓ = 0 ∧ (n - k) % 2 = 0 ∧ ‖a * g i - f i‖ < ‖f i‖`. -/
def closedFormPairVal (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (k : ℕ) (ℓ : ℝ)
    (f g : ℕ → ℂ_[p]) (i j n : ℕ) : ℝ :=
  if f = 0 then
    flatBranchVal p (v a) k ℓ (v (g j)) j n
  else if g = 0 then
    sharpBranchVal p (v a) k ℓ (v (f i)) i n
  else
    min (sharpBranchVal p (v a) k ℓ (v (f i)) i n)
        (flatBranchVal p (v a) k ℓ (v (g j)) j n) +
      if i = j ∧ ℓ = 0 ∧ (n - k) % 2 = 0 ∧ ‖a * g i - f i‖ < ‖f i‖ then
        1 / (p : ℝ) ^ (n + 1) - 1 / (p : ℝ) ^ (n + 2)
      else
        0

lemma offset_eq_of_strict {p : ℕ} [Fact p.Prime] {D : Factors p} {k : ℕ}
    (hstrict : 1 / (p : ℝ) ^ k < 2 * v D.a) :
    offset D k = 2 * v D.a - 1 / (p : ℝ) ^ k + 1 / (((p : ℝ) + 1) * (p : ℝ) ^ k) := by
  have hB : D.B k ≠ 0 := by
    unfold B depth
    linarith
  rw [offset, ite_eq_right hB]
  unfold B L depth
  rw [div_div, mul_comm ((p : ℝ) ^ k) ((p : ℝ) + 1)]

lemma offset_le_B_add_L {p : ℕ} [Fact p.Prime] {D : Factors p} {k : ℕ} (hk : First D k) :
    offset D k ≤ D.B k + L p k := by
  unfold offset
  split
  next he =>
    rw [he, zero_add]
    obtain ⟨hg, hw, _⟩ := before hk.1 hk.2.2
    have hw0 : D.w k = 0 := hw.trans he
    have hL2_le : L p (k + 2) ≤ L p k := by
      linarith [split_L p k, (small_defect p k).1]
    by_cases hy : 1 - D.R k = 0
    · rw [deep hk.1 hg hw0 (fun h ↦ (h hy).elim)]
      exact hL2_le
    · rcases lt_trichotomy (v (1 - D.R k)) (defect p k) with hlt | heq | hgt
      · have hsh := (shallow hk.1 hg hw0 hy hlt).1
        have hnn := (unit_step hk.1 hk.2.1 hg hw0 hy).2.2.1
        linarith
      · exact (tied hk.1 hg hw0 heq).trans hL2_le
      · rw [deep hk.1 hg hw0 (fun _ ↦ hgt)]
        exact hL2_le
  next _ => exact le_rfl

lemma eventually_continuantVal_and_tie {p : ℕ} [Fact p.Prime] {D : Factors p} {k : ℕ}
    (hc : Compatible D) (hk : First D k) (hgrow : Growth D k) :
    ∀ᶠ n in atTop,
      k + 1 ≤ n ∧
      D.c n ≠ 0 ∧
      v (D.c n) = continuantVal p (v D.a) k (offset D k) n ∧
      (Tie D n ↔ (offset D k = 0 ∧ (n - k) % 2 = 0)) := by
  have hmain_eq : ∀ r : ℕ, mainValue D k r = evenContinuantVal p (v D.a) k r := by
    intro r; rfl
  have hL_eq : ∀ r : ℕ, L p r = 1 / (((p : ℝ) + 1) * (p : ℝ) ^ r) := by
    intro r
    unfold L depth
    rw [div_div, mul_comm ((p : ℝ) ^ r) ((p : ℝ) + 1)]
  rcases (offset_nonneg hk).eq_or_lt with hℓ0 | hℓ_pos
  · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    let m : ℕ := (n - k) / 2
    rcases Nat.mod_two_eq_zero_or_one (n - k) with hpar | hpar
    · have hnk : n = k + 2 * m := by omega
      obtain ⟨hcnz, hcv, _⟩ := hgrow m
      have htie : Tie D (k + 2 * m) := repeat_forever hc hk hℓ0.symm m
      refine ⟨hn, hnk ▸ hcnz, ?_, ?_⟩
      · rw [continuantVal, ite_eq_left hpar, ← hmain_eq, hnk, hcv]
      · exact ⟨fun _ ↦ ⟨hℓ0.symm, hpar⟩, fun _ ↦ hnk ▸ htie⟩
    · have hnk : n = k + 2 * m + 1 := by omega
      have hn1 : n - 1 = k + 2 * m := by omega
      obtain ⟨hcm_nz, hcm_v, hadj⟩ := hgrow m
      have hupd : Updated D (k + 2 * m) (defect p (k + 2 * m)) :=
        hadj.1 (by rw [← hℓ0]; exact pos p _)
      have hdef_eq : defect p (k + 2 * m) = 1 / (p : ℝ) ^ n - 1 / (p : ℝ) ^ (n + 1) := by
        unfold defect depth
        rw [show k + 2 * m + 1 = n by omega, show k + 2 * m + 2 = n + 1 by omega]
      have hnot_tie : ¬ Tie D (k + 2 * m + 1) := by
        intro ht_odd
        have hgood_odd : D.Good (k + 2 * m + 1) := ⟨hupd.1, hcm_nz⟩
        have hw_odd := D.w_formula (by omega) hgood_odd
        rw [Nat.add_sub_cancel, ht_odd.2.1, hupd.2] at hw_odd
        have hBk : 0 ≤ D.B (k + 2 * m + 1) := onwards hk (by omega)
        unfold B at hBk
        linarith [(small_defect p (k + 2 * m)).1]
      refine ⟨hn, hnk ▸ hupd.1, ?_, ?_⟩
      · rw [continuantVal, ite_eq_right (by omega : (n - k) % 2 ≠ 0), ite_eq_left hℓ0.symm,
          hn1, ← hmain_eq, ← hcm_v, ← hdef_eq, hnk, hupd.2]
      · rw [hnk]
        exact ⟨fun ht ↦ (hnot_tie ht).elim, fun ⟨_, hp0⟩ ↦ by omega⟩
  · obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tend_L p).eventually (gt_mem_nhds hℓ_pos))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (end_ties hc hk hℓ_pos)
    filter_upwards [eventually_ge_atTop (max (k + 1) (max M₁ (k + 2 * M₂)))] with n hn
    have hnk1 : k + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_max2 : max M₁ (k + 2 * M₂) ≤ n := le_trans (le_max_right _ _) hn
    have hnM1 : M₁ ≤ n := le_trans (le_max_left _ _) hn_max2
    have hnM2 : k + 2 * M₂ ≤ n := le_trans (le_max_right _ _) hn_max2
    let m : ℕ := (n - k) / 2
    rcases Nat.mod_two_eq_zero_or_one (n - k) with hpar | hpar
    · have hnk : n = k + 2 * m := by omega
      have hmM2 : M₂ ≤ m := by omega
      obtain ⟨hcnz, hcv, _⟩ := hgrow m
      refine ⟨hnk1, hnk ▸ hcnz, ?_, ?_⟩
      · rw [continuantVal, ite_eq_left hpar, ← hmain_eq, hnk, hcv]
      · rw [hnk]
        exact ⟨fun ht ↦ (hM₂ m hmM2 ht).elim, fun ⟨h0, _⟩ ↦ (hℓ_pos.ne' h0).elim⟩
    · have hnk : n = k + 2 * m + 1 := by omega
      have hn1 : n - 1 = k + 2 * m := by omega
      obtain ⟨hcm_nz, hcm_v, hadj⟩ := hgrow m
      have hL_lt : L p (k + 2 * m + 2) < offset D k :=
        hM₁ (k + 2 * m + 2) (by omega)
      have hupd : Updated D (k + 2 * m) (L p (k + 2 * m) - offset D k) :=
        hadj.2.1 hL_lt
      have hnot_tie : ¬ Tie D (k + 2 * m + 1) := by
        intro ht_odd
        have hgood_odd : D.Good (k + 2 * m + 1) := ⟨hupd.1, hcm_nz⟩
        have hw_odd := D.w_formula (by omega) hgood_odd
        rw [Nat.add_sub_cancel, ht_odd.2.1, hupd.2] at hw_odd
        have hoff_le := offset_le_B_add_L hk
        unfold B at hoff_le
        have hdiff_L : depth p (k + 2 * m + 1) - L p (k + 2 * m) = L p (k + 2 * m + 1) := by
          unfold L
          rw [← depth_step p (k + 2 * m)]
          have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith [ppos p]
          have hp0 : (p : ℝ) ≠ 0 := by linarith [ppos p]
          field_simp [hp1, hp0]
          ring
        have hLk_diff : depth p k - L p k = (p : ℝ) * L p k := by
          unfold L
          have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith [ppos p]
          field_simp [hp1]
          ring
        have hL_mono : L p (k + 2 * m + 1) < L p k := by
          unfold L
          exact div_lt_div_of_pos_right (depth_lt p (by omega)) (by linarith [ppos p])
        have hpL_gt : L p k < (p : ℝ) * L p k := by
          have hLk_pos : 0 < L p k := pos p k
          nlinarith [ppos p]
        linarith
      refine ⟨hnk1, hnk ▸ hupd.1, ?_, ?_⟩
      · rw [continuantVal, ite_eq_right (by omega : (n - k) % 2 ≠ 0), ite_eq_right hℓ_pos.ne',
          hn1, ← hmain_eq, ← hcm_v, ← hL_eq, hnk, hupd.2]
      · rw [hnk]
        exact ⟨fun ht ↦ (hnot_tie ht).elim, fun ⟨h0, _⟩ ↦ (hℓ_pos.ne' h0).elim⟩

/-- **Single Closed-Form Asymptotic Positive-Slope Valuation Theorem for Compact-Coefficient Pairs**:
for any `a, e ∈ ℂ_[p]` (`a ≠ 0`, `0 < v a`, `‖e‖ = 1`) and any compact-coefficient pair `(f, g) ≠ (0, 0)`,
combines `leading_of_isCompact_coeffs`, `FiniteInvariant.all_slopes`, `FiniteInvariant.tower_independence`,
`UniformWeights.close_tower`, and `ContinuantSlope.tie_identity` into a single deterministic
closed-form asymptotic valuation formula `v (P a e z n f g) = closedFormPairVal p a k ℓ f g i j n`
across all `n ≥ N₀` and all primitive `p^{n+1}`-th roots of unity `z`, without sporadic exclusions
or unresolved disjunctions. -/
theorem closedForm_valuation_of_isCompact_coeffs {p : ℕ} [Fact p.Prime] {a e : ℂ_[p]}
    (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1)
    {K : Set ℂ_[p]} (hK : IsCompact K) {f g : ℕ → ℂ_[p]}
    (hfK : ∀ m, f m ∈ K) (hgK : ∀ m, g m ∈ K) (hne : f ≠ 0 ∨ g ≠ 0) :
    ∃ (k i j N₀ : ℕ) (ℓ : ℝ),
      IsCriticalThreshold p (v a) k ∧
      0 ≤ ℓ ∧
      (1 / (p : ℝ) ^ k < 2 * v a →
        ℓ = 2 * v a - 1 / (p : ℝ) ^ k + 1 / (((p : ℝ) + 1) * (p : ℝ) ^ k)) ∧
      (∀ Z : Tower p,
        let D := factors Z ha hs he
        First D k ∧ offset D k = ℓ ∧ (ℓ = 0 ↔ ∀ m : ℕ, Tie D (k + 2 * m))) ∧
      (f = 0 ∨ Leading f i) ∧
      (g = 0 ∨ Leading g j) ∧
      ∀ n ≥ N₀, ∀ z : ℂ_[p], IsPrimitiveRoot z (p ^ (n + 1)) →
        P a e z n f g ≠ 0 ∧
        v (P a e z n f g) = closedFormPairVal p a k ℓ f g i j n := by
  obtain ⟨Z₀⟩ := towers p
  let D := factors Z₀ ha hs he
  obtain ⟨k, hk, hgrow, htie_iff, _⟩ := all_slopes Z₀ ha hs he
  let ℓ : ℝ := offset D k
  obtain ⟨i, hfi⟩ := zero_or_leading_of_isCompact_coeffs hK hfK
  obtain ⟨j, hgj⟩ := zero_or_leading_of_isCompact_coeffs hK hgK
  have hc₀ : Compatible D := cyclotomic Z₀ ha hs he
  have hev_c := eventually_continuantVal_and_tie hc₀ hk hgrow
  have hev_c_prev : ∀ᶠ n in atTop,
      D.c (n - 1) ≠ 0 ∧ v (D.c (n - 1)) = continuantVal p (v D.a) k ℓ (n - 1) := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_c
    filter_upwards [eventually_ge_atTop (M₀ + 1)] with n hn
    have hprev := hM₀ (n - 1) (by omega)
    exact ⟨hprev.2.1, hprev.2.2.1⟩
  have htick_eq : ∀ (x : ℕ) (n : ℕ),
      (x : ℝ) * tick p n = (x : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ n) := by
    intro x n
    unfold tick depth
    rw [div_div, mul_comm ((p : ℝ) ^ n) ((p : ℝ) - 1), mul_one_div]
  have hev_Q : ∀ᶠ n in atTop, ∀ z : ℂ_[p], IsPrimitiveRoot z (p ^ (n + 1)) →
      v (Q D n z f g i j) = closedFormPairVal p a k ℓ f g i j n := by
    rcases hfi with rfl | hfi'
    · have hgj' : Leading g j := hgj.resolve_left (hne.resolve_left (not_not.mpr rfl))
      filter_upwards [hev_c, hev_c_prev] with n hn_c hn_prev z hz
      have hn1 : 1 ≤ n := by have := hk.1; omega
      have ht := nontrivial hz
      have hv_z : v (z - 1) = tick p n := val_root hz
      have hterm0 : term z (0 : ℕ → ℂ_[p]) i = 0 := by simp [term]
      have hbc := mul_ne_zero (D.bn n hn1) hn_prev.1
      have hgz := mul_ne_zero hgj'.nz (pow_ne_zero j ht)
      rw [closedFormPairVal, ite_eq_left rfl]
      unfold Q sharp flat
      rw [hterm0, zero_mul, zero_sub, vneg]
      unfold term
      rw [vmul hgz hbc,
        vmul hgj'.nz (pow_ne_zero j ht), vpow, hv_z, htick_eq,
        vmul (D.bn n hn1) hn_prev.1, D.bd n hn1, hn_prev.2]
      unfold flatBranchVal depth
      change _ = _ + continuantVal p (v D.a) k ℓ (n - 1)
      ring
    · rcases hgj with rfl | hgj'
      · filter_upwards [hev_c] with n hn_c z hz
        have ht := nontrivial hz
        have hv_z : v (z - 1) = tick p n := val_root hz
        have hterm0 : term z (0 : ℕ → ℂ_[p]) j = 0 := by simp [term]
        have hfz := mul_ne_zero hfi'.nz (pow_ne_zero i ht)
        rw [closedFormPairVal, ite_eq_right (show f ≠ 0 from fun h0 ↦ hfi'.nz (by simp [h0])),
          ite_eq_left rfl]
        unfold Q sharp flat
        rw [hterm0, zero_mul, sub_zero]
        unfold term
        rw [vmul hfz hn_c.2.1,
          vmul hfi'.nz (pow_ne_zero i ht), vpow, hv_z, htick_eq, hn_c.2.2.1]
        rfl
      · have hf_ne : f ≠ 0 := fun h0 ↦ hfi'.nz (by simp [h0])
        have hg_ne : g ≠ 0 := fun h0 ↦ hgj'.nz (by simp [h0])
        let u_rat : ℂ_[p] := a * g i / f i
        have hev_u : ∀ᶠ n in atTop, u_rat - 1 ≠ 0 → ‖u_rat - 1‖ < 1 →
            defect p n < v (u_rat - 1) := by
          by_cases hu1 : u_rat - 1 = 0
          · exact Eventually.of_forall fun _ hne _ ↦ (hne hu1).elim
          · by_cases hlt1 : ‖u_rat - 1‖ < 1
            · have hv_pos : 0 < v (u_rat - 1) := by
                have h1 := (vlt one_ne_zero hu1).mpr (by simpa using hlt1)
                rwa [vone p] at h1
              filter_upwards [(tends_defect p).eventually (gt_mem_nhds hv_pos)] with n hn _ _
              exact hn
            · exact Eventually.of_forall fun _ _ hlt ↦ (hlt1 hlt).elim
        filter_upwards [hev_c, hev_c_prev, tie D (v (D.a * g j / f i)) j i, hev_u]
          with n hn_c hn_prev htie_n hu_n z hz
        have hn1 : 1 ≤ n := by have := hk.1; omega
        have hd_good : D.Good n := ⟨hn_c.2.1, hn_prev.1⟩
        have hsharp_eq : v (f i) + (i : ℝ) * tick p n + v (D.c n) =
            sharpBranchVal p (v a) k ℓ (v (f i)) i n := by
          rw [htick_eq, hn_c.2.2.1]
          rfl
        have hflat_eq : v (g j) + (j : ℝ) * tick p n + v (D.b n * D.c (n - 1)) =
            flatBranchVal p (v a) k ℓ (v (g j)) j n := by
          rw [htick_eq, vmul (D.bn n hn1) hn_prev.1, D.bd n hn1, hn_prev.2]
          unfold flatBranchVal depth
          change _ = _ + continuantVal p (v D.a) k ℓ (n - 1)
          ring
        rw [closedFormPairVal, ite_eq_right hf_ne, ite_eq_right hg_ne]
        by_cases hw_eq : D.w n = test p (v (D.a * g j / f i)) j i n
        · obtain ⟨hji, hM0, hw0, hR1_ne, hvR1⟩ := htie_n.2 hw_eq
          have hij : i = j := hji.symm
          subst hij
          have h1R_ne : 1 - D.R n ≠ 0 := by
            rw [← neg_sub]; exact neg_ne_zero.mpr hR1_ne
          have hv1R : v (1 - D.R n) = defect p n := by
            rw [← neg_sub, vneg]; exact hvR1
          have hTie_n : Tie D n := ⟨hd_good, hw0, h1R_ne, hv1R⟩
          obtain ⟨hℓ_zero, hpar_zero⟩ := hn_c.2.2.2.mp hTie_n
          have ht := nontrivial hz
          have hv_z : v (z - 1) = tick p n := val_root hz
          have hbc := mul_ne_zero (D.bn n hn1) hn_prev.1
          have h1z := mul_ne_zero hfi'.nz (pow_ne_zero i ht)
          have hW_ne : f i * (z - 1) ^ i * (D.b n * D.c (n - 1)) / D.a ≠ 0 :=
            div_ne_zero (mul_ne_zero h1z hbc) D.an
          obtain ⟨he1, he2⟩ := tie_identity D hn1 hd_good hfi'.nz (z - 1) i (g i)
          have hvW : v (f i * (z - 1) ^ i * (D.b n * D.c (n - 1)) / D.a) =
              sharpBranchVal p (v a) k ℓ (v (f i)) i n := by
            have hsh_val : v (sharp D n (f i * (z - 1) ^ i)) =
                sharpBranchVal p (v a) k ℓ (v (f i)) i n := by
              unfold sharp
              rw [vmul h1z hn_c.2.1, vmul hfi'.nz (pow_ne_zero i ht), vpow, hv_z, hsharp_eq]
            rw [he1, vmul hW_ne (D.r_nz hn1 hd_good)] at hsh_val
            unfold Factors.w at hw0
            linarith
          have hmin_eq : min (sharpBranchVal p (v a) k ℓ (v (f i)) i n)
              (flatBranchVal p (v a) k ℓ (v (g i)) i n) =
              sharpBranchVal p (v a) k ℓ (v (f i)) i n := by
            apply min_eq_left
            rw [← hsharp_eq, ← hflat_eq]
            have hw_f := D.w_formula hn1 hd_good
            rw [vmul (D.bn n hn1) hn_prev.1, D.bd n hn1]
            rw [vdiv (mul_ne_zero D.an hgj'.nz) hfi'.nz, vmul D.an hgj'.nz] at hM0
            linarith
          have hQ_eq : Q D n z f g i i =
              (f i * (z - 1) ^ i * (D.b n * D.c (n - 1)) / D.a) * (D.R n - u_rat) := by
            have hDa : D.a = a := rfl
            simpa [Q, term, u_rat, hDa] using he2
          have hu_iff : ‖a * g i - f i‖ < ‖f i‖ ↔ ‖u_rat - 1‖ < 1 := by
            have hsub : u_rat - 1 = (a * g i - f i) / f i := by
              dsimp [u_rat]; field_simp [hfi'.nz]
            rw [hsub, norm_div, div_lt_one (norm_pos_iff.mpr hfi'.nz)]
          rw [hQ_eq, hmin_eq]
          by_cases hcong : ‖a * g i - f i‖ < ‖f i‖
          · rw [ite_eq_left ⟨rfl, hℓ_zero, hpar_zero, hcong⟩]
            have hlt1 : ‖u_rat - 1‖ < 1 := hu_iff.mp hcong
            by_cases hu1 : u_rat - 1 = 0
            · have hu_eq1 : u_rat = 1 := sub_eq_zero.mp hu1
              rw [hu_eq1, vmul hW_ne hR1_ne, hvW, hvR1]
              rfl
            · have hdef_lt : defect p n < v (u_rat - 1) := hu_n hu1 hlt1
              have hsplit : D.R n - u_rat = (D.R n - 1) - (u_rat - 1) := by ring
              obtain ⟨hdiff_ne, hv_diff⟩ := left hR1_ne hu1 (hvR1.trans_lt hdef_lt)
              rw [hsplit, vmul hW_ne hdiff_ne, hvW, hv_diff, hvR1]
              rfl
          · rw [ite_eq_right (fun h ↦ hcong h.2.2.2), add_zero]
            have hnot_lt1 : ¬ ‖u_rat - 1‖ < 1 := fun h ↦ hcong (hu_iff.mpr h)
            have hu1_ne : u_rat - 1 ≠ 0 := fun h0 ↦ hnot_lt1 (by rw [h0, norm_zero]; exact zero_lt_one)
            have hu_nz : u_rat ≠ 0 := div_ne_zero (mul_ne_zero ha hgj'.nz) hfi'.nz
            have hvu0 : v u_rat = 0 := hM0
            have hv_ge0 : 0 ≤ v (u_rat - 1) := unit_bound hu_nz hu1_ne hvu0
            have hv_le0 : v (u_rat - 1) ≤ 0 := by
              by_contra! hpos
              have hlt1 : ‖u_rat - 1‖ < 1 := by
                have h1 := (vlt one_ne_zero hu1_ne).mp (by rwa [vone p])
                simpa using h1
              exact hnot_lt1 hlt1
            have hvu1_0 : v (u_rat - 1) = 0 := le_antisymm hv_le0 hv_ge0
            have hsplit : D.R n - u_rat = (D.R n - 1) - (u_rat - 1) := by ring
            obtain ⟨hdiff_ne, hv_diff⟩ := lower hR1_ne hu1_ne
              (by rw [hvu1_0, hvR1]; exact (small_defect p n).1)
            rw [hsplit, vmul hW_ne hdiff_ne, hvW, hv_diff, hvu1_0, add_zero]
        · have hnot_cond : ¬ (i = j ∧ ℓ = 0 ∧ (n - k) % 2 = 0 ∧ ‖a * g i - f i‖ < ‖f i‖) := by
            rintro ⟨rfl, hℓ0, hpar0, hcong⟩
            apply hw_eq
            have hTie_n : Tie D n := (hn_c.2.2.2).mpr ⟨hℓ0, hpar0⟩
            have hdom : ‖a * g i‖ = ‖f i‖ := by
              have hd := dominant (x := a * g i - f i) (y := f i) hcong
              rw [show (a * g i - f i) + f i = a * g i by ring] at hd
              exact hd
            have hM0 : v (D.a * g i / f i) = 0 := by
              change v (a * g i / f i) = 0
              rw [vdiv (mul_ne_zero ha hgj'.nz) hfi'.nz, v, hdom, ← v, sub_self]
            rw [hTie_n.2.1, test, hM0]
            simp
          rw [ite_eq_right hnot_cond, add_zero,
            unequal hn1 hd_good hw_eq hfi'.nz hgj'.nz hz, hsharp_eq, hflat_eq]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((UniformValuation.all Z₀ ha hs he hfi hgj hne).and hev_Q)
  refine ⟨k, i, j, N₀, ℓ, first_iff_isCriticalThreshold.mp hk, offset_nonneg hk,
    fun hstr ↦ offset_eq_of_strict hstr,
    fun Z ↦ ?_, hfi, hgj, fun n hn z hz ↦ ?_⟩
  · have hkZ : First (factors Z ha hs he) k := hk
    have hoffZ : offset (factors Z ha hs he) k = ℓ :=
      tower_independence Z Z₀ ha hs he hkZ
    have hcZ : Compatible (factors Z ha hs he) := cyclotomic Z ha hs he
    exact ⟨hkZ, hoffZ, hoffZ ▸ (finite_test hcZ hkZ).1⟩
  · obtain ⟨hPall, hQval⟩ := hN₀ n hn
    obtain ⟨hPnz, hPQ⟩ := hPall z hz
    exact ⟨hPnz, hPQ.trans (hQval z hz)⟩

end ClosedFormAsymptoticValuation

end TruthMines.SprungPositiveSlopeValuations
end
