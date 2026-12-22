module

public import TruthMines.SprungPositiveSlopeValuations.RootValuesAndContinuants
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tower-Comparison Perturbation Bounds and Ultrametric Compactness Attainment

Establishes primitive-root tower perturbation bounds (`UniformWeights.close_tower`), leading-term
reduction `v (P a e z n f g) = v (Q D n z f g i j)` (`UniformValuation.all`), and ultrametric
compactness attainment of first maximal-norm coefficients (`leading_of_isCompact_coeffs`) for
Sprung's uncompleted weight-two cyclotomic step product across all finite positive slopes
`0 < v a < ∞` (`0 sorry`), supplying the perturbation and compactness inputs for the closed-form
asymptotic valuation theorem in `CriticalSlopeFiniteInvariant.lean` (cf.
[F. Sprung, *Algebra & Number Theory* **11**(4), 885–928 (2017), Section 8](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=37)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open Filter IsUltrametricDist RootValues Continuants ContinuantSlope
namespace TailEstimate
variable {p n i j k : ℕ} [Fact p.Prime] {z : ℂ_[p]} {f : ℕ → ℂ_[p]}

structure Leading (f : ℕ → ℂ_[p]) (k : ℕ) : Prop where
  nz : f k ≠ 0
  max : ∀ i, ‖f i‖ ≤ ‖f k‖
  first : ∀ i < k, ‖f i‖ < ‖f k‖

def term (z : ℂ_[p]) (f : ℕ → ℂ_[p]) (k : ℕ) := f k * (z-1)^k
def value (z : ℂ_[p]) (f : ℕ → ℂ_[p]) := ∑' k, term z f k

lemma Leading.converges (h : Leading f k) (hz : ‖z-1‖ < 1) :
    HasSum (term z f) (value z f) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg (z-1)) hz).mul_left ‖f k‖)
  intro n
  rw [term,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (h.max n) (by positivity)

lemma earlier (h : Leading f k) (hi : i < k) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ_[p], IsPrimitiveRoot z (p^(n+1)) →
      ‖term z f i‖ ≤ ‖term z f k‖ * ‖z-1‖ := by
  by_cases he : f i = 0
  · refine Eventually.of_forall (fun n z hz => ?_)
    rw [term,he,zero_mul,norm_zero]
    positivity
  have ht := (vlt h.nz he).mpr (h.first i hi)
  have h0 : Tendsto (tick p) atTop (nhds 0) := by
    unfold tick
    simpa using (tends p).div_const ((p:ℝ)-1)
  have hd (x : ℝ) (j : ℕ) :
      Tendsto (fun n => x + j * tick p n) atTop (nhds x) := by
    simpa using (h0.const_mul (j:ℝ)).const_add x
  obtain ⟨t,ht1,ht2⟩ := exists_between ht
  filter_upwards [(hd (v (f k)) (k+1)).eventually (gt_mem_nhds ht1),
    (hd (v (f i)) i).eventually (lt_mem_nhds ht2)] with n hn hn'
  intro z hz
  have h1 := nontrivial hz
  have h2 : v (f k) + (↑(k+1 : ℕ) : ℝ) * tick p n < v (f i) + i * tick p n := lt_trans hn hn'
  rw [← norm_mul,term,term,mul_assoc,← pow_succ]
  apply le_of_lt
  rw [← vlt (mul_ne_zero h.nz (pow_ne_zero _ h1)) (mul_ne_zero he (pow_ne_zero _ h1)),
    vmul h.nz (pow_ne_zero _ h1),vmul he (pow_ne_zero _ h1),vpow,vpow,val_root hz]
  exact h2

lemma later (h : Leading f k) (hi : k < i) (hz : IsPrimitiveRoot z (p^(n+1))) :
    ‖term z f i‖ ≤ ‖term z f k‖ * ‖z-1‖ := by
  rw [term,term,norm_mul,norm_mul,norm_pow,norm_pow,mul_assoc,← pow_succ]
  exact mul_le_mul (h.max _) (pow_le_pow_of_le_one (norm_nonneg _) (small hz).le hi)
    (by positivity) (norm_nonneg _)

theorem tail (h : Leading f k) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ_[p], IsPrimitiveRoot z (p^(n+1)) →
      ‖value z f - term z f k‖ ≤ ‖term z f k‖ * ‖z-1‖ := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range k, ∀ z : ℂ_[p],
      IsPrimitiveRoot z (p^(n+1)) → ‖term z f i‖ ≤ ‖term z f k‖ * ‖z-1‖ :=
    (Finset.range k).eventually_all.mpr fun i hi => earlier h (Finset.mem_range.mp hi)
  filter_upwards [hh] with n hn
  intro z hz
  have ht := h.converges (small hz)
  apply le_of_tendsto (((show Tendsto (fun S : Finset ℕ => ∑ i ∈ S, term z f i) atTop
    (nhds (value z f)) from ht).sub_const (term z f k)).norm)
  filter_upwards [eventually_ge_atTop ({k} : Finset ℕ)] with S hS
  have hm : k ∈ S := hS (Finset.mem_singleton_self _)
  rw [← Finset.sum_erase_add S _ hm, add_sub_cancel_right]
  apply Finset.sum_induction (term z f) (fun x => ‖x‖ ≤ ‖term z f k‖ * ‖z-1‖)
  · exact fun x y hx hy => (norm_add_le_max _ _).trans (max_le hx hy)
  · rw [norm_zero]
    positivity
  intro i hi
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hi'|hi'
  · exact hn i (Finset.mem_range.mpr hi') z hz
  · exact later h hi' hz

lemma perturb {X Y X' Y' T : ℂ_[p]} (h : Exact p n X Y) (ht : T ≠ 0) (hv : v T = tick p n)
    (hx : ‖X'-X‖ ≤ ‖X‖*‖T‖) (hy : ‖Y'-Y‖ ≤ ‖Y‖*‖T‖) :
    X'-Y' ≠ 0 ∧ v (X'-Y') = v (X-Y) := by
  have hc := h.cost
  rw [← hv] at hc
  have hn := h.2.2.1
  have hX : ‖X'-X‖ < ‖X-Y‖ := by
    apply hx.trans_lt
    rw [← norm_mul,← vlt hn (mul_ne_zero h.1 ht),vmul h.1 ht]
    exact hc.trans_le (by gcongr; exact min_le_left _ _)
  have hY : ‖Y'-Y‖ < ‖X-Y‖ := by
    apply hy.trans_lt
    rw [← norm_mul,← vlt hn (mul_ne_zero h.2.1 ht),vmul h.2.1 ht]
    exact hc.trans_le (by gcongr; exact min_le_right _ _)
  have hd : ‖(X'-X) + -(Y'-Y)‖ < ‖X-Y‖ := by
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_neg]
    exact max_lt hX hY
  have he : ‖X'-Y'‖ = ‖X-Y‖ := by
    rw [show X'-Y' = (X'-X) + -(Y'-Y) + (X-Y) by ring,dominant hd]
  exact ⟨norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hn),by rw [v,he,v]⟩

variable {g : ℕ → ℂ_[p]}

lemma multiply_tail {S X Y : ℂ_[p]} (h : ‖X-Y‖ ≤ ‖Y‖ * ‖z-1‖) :
    ‖X*S-Y*S‖ ≤ ‖Y*S‖ * ‖z-1‖ := by
  rw [← sub_mul,norm_mul,norm_mul,mul_right_comm ‖Y‖]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma isolated {C : ℂ_[p]} (hC : C ≠ 0) (h : Leading f i)
    (hz : IsPrimitiveRoot z (p^(n+1))) (ht : ‖value z f - term z f i‖ ≤ ‖term z f i‖ * ‖z-1‖) :
    value z f*C ≠ 0 ∧ term z f i*C ≠ 0 ∧ v (value z f*C) = v (term z f i*C) := by
  have hn := mul_ne_zero (mul_ne_zero h.nz (pow_ne_zero i (nontrivial hz))) hC
  have hd : ‖value z f*C-term z f i*C‖ < ‖term z f i*C‖ :=
    (multiply_tail ht).trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) (small hz))
  have he : ‖value z f*C‖ = ‖term z f i*C‖ := by simpa using dominant hd
  exact ⟨norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hn),hn,by rw [v,he,v]⟩

end TailEstimate

open Filter RootValues Continuants ContinuantSlope TailEstimate
namespace SprungStepValuation
variable {p n i j : ℕ} [Fact p.Prime] {a e z : ℂ_[p]} {f g : ℕ → ℂ_[p]}

structure Tower (p : ℕ) [Fact p.Prime] where
  root : ℕ → ℂ_[p]
  prim : ∀ n, IsPrimitiveRoot (root n) (p^(n+1))
  compatible : ∀ n, root (n+1)^p = root n

lemma up {x : ℂ_[p]} (hx : x^p = z) (hz : IsPrimitiveRoot z (p^(n+1))) :
    IsPrimitiveRoot x (p^(n+1+1)) := by
  have hp := Fact.out (p := p.Prime)
  have he : x^(p^(n+1+1)) = 1 := by
    rw [pow_succ' p (n+1),pow_mul,hx,hz.pow_eq_one]
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one he)
  by_cases h' : k = n+1+1
  · rw [h,h']
  have ht : x^(p^(n+1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
    rw [h]
    exact pow_dvd_pow _ (by omega))
  rw [pow_succ' p n,pow_mul,hx] at ht
  exact (hz.pow_ne_one_of_pos_of_lt (pow_ne_zero n hp.ne_zero)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)) ht).elim

lemma towers (p : ℕ) [Fact p.Prime] : Nonempty (Tower p) := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  choose u hu using fun x : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  let r (n : ℕ) := Nat.rec (motive := fun _ => ℂ_[p]) z (fun _ x => u x) n
  have hc (n : ℕ) : r (n+1)^p = r n := hu _
  refine ⟨r,?_,hc⟩
  intro n
  induction n with
  | zero => rw [zero_add,pow_one]; exact hz
  | succ n ih => exact up (hc n) ih

def factors (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1) : Factors p where
  a := a
  b j := e * phi p (Z.root j)
  an := ha
  pos := hs
  bn j hj := by
    cases j with
    | zero => omega
    | succ j =>
      exact mul_ne_zero (norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)) (val_phi (Z.prim (j+1))).1
  bd j hj := by
    cases j with
    | zero => omega
    | succ j =>
      have ht := val_phi (Z.prim (j+1))
      have hn : e ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
      have hv : v e = 0 := by rw [v,he,Real.log_one,zero_div]
      rw [vmul hn ht.1,ht.2,hv,zero_add]

def step (a e z : ℂ_[p]) : Matrix (Fin 2) (Fin 2) ℂ_[p] :=
  !![a,1; -(e * phi p z),0]

def product (a e : ℂ_[p]) : ℕ → ℂ_[p] → Matrix (Fin 2) (Fin 2) ℂ_[p]
  | 0, _ => 1
  | n+1, z => step a e z * product a e n (z^p)

lemma column (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1)
    (hn : 1 ≤ n) :
    let D := factors Z ha hs he
    let P := product a e n (Z.root n)
    P 0 0 = D.c n ∧ P 1 0 = -(D.b n * D.c (n-1)) := by
  let D := factors Z ha hs he
  induction n, hn using Nat.le_induction with
  | base =>
    simp [product,step,factors,Factors.c]
  | succ n hn ih =>
    dsimp only
    rw [product,Z.compatible,Matrix.mul_apply,Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      ih.1,ih.2,D.rec_step hn]
    simp [step,sub_eq_add_neg,factors,D]

end SprungStepValuation

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open TailEstimate SprungStepValuation
namespace UniformWeights
variable {p n i j : ℕ} [Fact p.Prime] {a e z x y t : ℂ_[p]}

lemma same (hx : IsPrimitiveRoot x (p^(n+1))) (hy : IsPrimitiveRoot y (p^(n+1))) :
    ‖x-1‖ = ‖y-1‖ :=
  le_antisymm (primitive_bound hy hx) (primitive_bound hx hy)

lemma root_norm (hx : IsPrimitiveRoot x (p^(n+1))) : ‖x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one
    (pow_ne_zero (n+1) (Fact.out : p.Prime).ne_zero)).mp
  rw [← norm_pow,hx.pow_eq_one,norm_one,one_pow]

lemma geo (hx : ‖x‖ = 1) (u : ℕ) :
    ‖(∑ k ∈ Finset.range u, (x^p)^k) - ∑ k ∈ Finset.range u, x^k‖ ≤ ‖x-1‖ := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_induction _ (fun z : ℂ_[p] => ‖z‖ ≤ ‖x-1‖)
  · exact fun a b ha hb => (norm_add_le_max _ _).trans (max_le ha hb)
  · rw [norm_zero]
    exact norm_nonneg _
  intro k _
  rw [← pow_mul,show x^(p*k)-x^k = (x^(p*k)-1) + -(x^k-1) by ring]
  apply (norm_add_le_max _ _).trans
  rw [norm_neg]
  exact max_le (at_power hx _) (at_power hx _)

lemma phi_error (hx : IsPrimitiveRoot x (p^(n+1))) (hy : IsPrimitiveRoot y (p^(n+1))) :
    ‖phi p y - phi p x‖ ≤ ‖phi p x‖ * ‖x-1‖ := by
  obtain ⟨u,_,rfl⟩ := hx.eq_pow_of_pow_eq_one hy.pow_eq_one
  let S (w : ℂ_[p]) := ∑ k ∈ Finset.range u, w^k
  have hS (w : ℂ_[p]) : S w * (w-1) = w^u-1 := geom_sum_mul _ _
  have hu : ‖S x‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (nontrivial hx))
    rw [← norm_mul,hS,one_mul,same hy hx]
  have ht : phi p (x^u) * S x = phi p x * S (x^p) := by
    apply mul_right_cancel₀ (nontrivial hx)
    rw [mul_assoc,hS,phi,geom_sum_mul, mul_right_comm,phi,geom_sum_mul,mul_comm _ (S _),
      hS,← pow_mul,← pow_mul,mul_comm u]
  rw [← mul_one ‖phi p (x^u) - phi p x‖,← hu,← norm_mul,sub_mul,ht,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (geo (root_norm hx) u) (norm_nonneg _)


variable {b b' X Y : ℂ_[p]}

lemma nearness (hx : IsPrimitiveRoot x (p^(n+1+1))) (hy : IsPrimitiveRoot y (p^(n+1+1)))
    (he : ‖e‖ = 1) :
    ‖e*phi p y - e*phi p x‖ ≤ ‖e*phi p x‖ * ‖x-1‖ ∧ ‖e*phi p y‖ = ‖e*phi p x‖ ∧
    ‖e*phi p x‖ ≤ 1 ∧ ‖x^p-1‖ = ‖e*phi p x‖ * ‖x-1‖ := by
  rw [← mul_sub,norm_mul,norm_mul,norm_mul,he,one_mul,one_mul,one_mul]
  have hv := val_phi hx
  have hh := (vlt (x := (1 : ℂ_[p])) one_ne_zero hv.1).mp (by
    rw [vone,hv.2]; exact depth_pos p _)
  rw [norm_one] at hh
  have hd := (phi_error hx hy).trans_lt
    (mul_lt_of_lt_one_right (norm_pos_iff.mpr hv.1) (small hx))
  exact ⟨phi_error hx hy,by simpa using dominant hd,hh.le,
    by rw [← norm_mul,phi,geom_sum_mul]⟩

def wt (a x y : ℂ_[p]) := max ‖x‖ (‖a‖*‖y‖)

lemma scale (ha : ‖a‖ ≤ 1) : ‖a‖ * wt a x y ≤ wt a y x := by
  rw [wt,wt,mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact max_le (le_max_right _ _) (le_trans
    ((mul_le_of_le_one_left (by positivity) ha).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
    (le_max_left _ _))

lemma undo : wt a y x ≤ wt a (a*x+y) x := by
  have ht := norm_add_le_max (a*x+y) (-(a*x))
  rw [add_right_comm,add_neg_cancel,zero_add,norm_neg,norm_mul] at ht
  exact max_le ht (le_max_right _ _)

lemma transport (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖b‖ * wt a y x ≤ wt a (a*x+y) (-(b*x)) ∧
    ‖b‖ * wt a x y ≤ wt a (-(b*x)) (a*x+y) := by
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left undo (norm_nonneg b))
    rw [wt,wt,mul_max_of_nonneg _ _ (norm_nonneg _),norm_neg,norm_mul,mul_left_comm ‖b‖ ‖a‖]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hb) le_rfl
  have ht : wt a x y ≤ wt a x (a*x+y) := by
    refine max_le (le_max_left _ _) ?_
    exact (mul_le_mul_of_nonneg_left
      ((le_max_left ‖y‖ (‖a‖*‖x‖)).trans undo) (norm_nonneg a)).trans (scale ha)
  apply le_trans (mul_le_mul_of_nonneg_left ht (norm_nonneg b))
  rw [wt,wt,mul_max_of_nonneg _ _ (norm_nonneg _),norm_neg,norm_mul]
  exact max_le_max le_rfl (mul_le_of_le_one_left (by positivity) hb)


lemma bound_step {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (he : ‖b'‖ = ‖b‖) (hd : ‖b'-b‖ ≤ ‖b‖*r)
    (hx : ‖X-x‖ ≤ ‖b‖*r * wt a x y)
    (hy : ‖Y-y‖ ≤ ‖b‖*r * wt a y x) :
    ‖(a*X+Y)-(a*x+y)‖ ≤ r * wt a (a*x+y) (-(b*x)) ∧
    ‖-(b'*X) - -(b*x)‖ ≤ r * wt a (-(b*x)) (a*x+y) := by
  obtain ⟨ht,hu⟩ := transport (x := x) (y := y) ha hb
  constructor
  · rw [show a*X+Y-(a*x+y) = a*(X-x)+(Y-y) by ring]
    apply (norm_add_le_max _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hr)
    rw [← mul_assoc,mul_comm r,norm_mul]
    apply max_le _ hy
    apply le_trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scale ha) (by positivity)
  rw [show -(b'*X) - -(b*x) = -(b'*(X-x)+(b'-b)*x) by ring,norm_neg]
  apply (norm_add_le_max _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hr)
  rw [← mul_assoc,mul_comm r,norm_mul,norm_mul,he]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hx)
    (mul_le_mul hd (le_max_left _ _) (norm_nonneg _) (by positivity))

def top (a e x : ℂ_[p]) (n : ℕ) := product a e n x 0 0
def bot (a e x : ℂ_[p]) (n : ℕ) := product a e n x 1 0

lemma first_column (a e x : ℂ_[p]) (n : ℕ) :
    top a e x (n+1) = a * top a e (x^p) n + bot a e (x^p) n ∧
    bot a e x (n+1) = -((e * phi p x) * top a e (x^p) n) := by
  simp [top,bot,product,step,Matrix.mul_apply,Fin.sum_univ_two]

theorem comparison (ha : ‖a‖ ≤ 1) (he : ‖e‖ = 1)
    (hx : IsPrimitiveRoot x (p^(n+1))) (hy : IsPrimitiveRoot y (p^(n+1))) :
    ‖top a e y n - top a e x n‖ ≤ ‖x-1‖ * wt a (top a e x n) (bot a e x n) ∧
    ‖bot a e y n - bot a e x n‖ ≤ ‖x-1‖ * wt a (bot a e x n) (top a e x n) := by
  induction n generalizing x y with
  | zero =>
    simp only [top,bot,product,sub_self,norm_zero,wt]
    constructor <;> positivity
  | succ n ih =>
    have hx' : IsPrimitiveRoot (x^p) (p^(n+1)) := hx.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' _ _)
    have hy' : IsPrimitiveRoot (y^p) (p^(n+1)) := hy.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' _ _)
    have ht := ih hx' hy'
    obtain ⟨hd,he',hb,hr⟩ := nearness hx hy he
    rw [hr] at ht
    rw [(first_column a e x n).1,(first_column a e x n).2,
      (first_column a e y n).1,(first_column a e y n).2]
    exact bound_step (norm_nonneg _) ha hb he' hd ht.1 ht.2


lemma enclosed (D : Factors p) :
    ∀ᶠ n in atTop, D.Good n ∧ 0 ≤ D.w n ∧ D.w n ≤ 2*v D.a := by
  by_cases hu : D.Unstable
  · filter_upwards [eventually_ge_atTop 1,D.threshold] with n hn hb
    obtain ⟨hg,h⟩ := D.alternate hu hn hb
    refine ⟨hg,D.unst_nonneg hu hn hb,?_⟩
    rcases h with h|h
    · rw [h,B]
      exact sub_le_self _ (depth_pos p _).le
    rw [h.1]
    exact (mul_pos (by norm_num) D.pos).le
  unfold Unstable at hu
  push Not at hu
  obtain ⟨j,hj,h⟩ := hu
  obtain ⟨_,hh⟩ := D.stable_tail hj h
  filter_upwards [eventually_ge_atTop j] with n hn
  obtain ⟨hg,h0,h1⟩ := (hh n hn).1
  exact ⟨hg,h0.le,h1.trans (sub_le_self _ (depth_pos p _).le)⟩

lemma separated (D : Factors p) (hn : 1 ≤ n) (hg : D.Good n)
    (hw : 0 ≤ D.w n) (hw' : D.w n ≤ 2*v D.a) :
    let x := D.c n
    let y := -(D.b n * D.c (n-1))
    wt D.a x y = ‖x‖ ∧ wt D.a y x = ‖y‖ := by
  dsimp only [wt]
  have hb := mul_ne_zero (D.bn n hn) hg.2
  rw [norm_neg,← norm_mul,← norm_mul]
  rw [w,R,vdiv (mul_ne_zero D.an hg.1) hb,vmul D.an hg.1] at hw hw'
  constructor <;> apply max_eq_left
  · rw [← not_lt,← vlt (mul_ne_zero D.an hb) hg.1,vmul D.an hb]
    linarith
  · rw [← not_lt,← vlt (mul_ne_zero D.an hg.1) hb,vmul D.an hg.1]
    linarith

def Close (t x X : ℂ_[p]) := ‖X-x‖ ≤ ‖x‖ * ‖t‖

lemma Close.abs (ht : ‖t‖ < 1) (h : Close t x X) (hx : x ≠ 0) :
    X ≠ 0 ∧ ‖X‖ = ‖x‖ ∧ v X = v x := by
  have he : ‖X‖ = ‖x‖ := by
    simpa using dominant (lt_of_le_of_lt h (mul_lt_of_lt_one_right (norm_pos_iff.mpr hx) ht))
  exact ⟨norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hx),he,by rw [v,he,v]⟩

theorem close_tower (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1) :
    let D := factors Z ha hs he
    ∀ᶠ n in atTop, D.Good n ∧ ∀ z : ℂ_[p], IsPrimitiveRoot z (p^(n+1)) →
      Close (z-1) (D.c n) (top a e z n) ∧
      Close (z-1) (D.b n * D.c (n-1)) (-bot a e z n) := by
  let D := factors Z ha hs he
  have hlt := (vlt (x := (1 : ℂ_[p])) one_ne_zero ha).mp (by rw [vone]; exact hs)
  rw [norm_one] at hlt
  filter_upwards [enclosed D,eventually_ge_atTop 1] with n h hn
  obtain ⟨hg,hw,hw'⟩ := h
  refine ⟨hg,?_⟩
  intro z hz
  obtain ⟨h₀,h₁⟩ := column Z ha hs he hn
  change top a e (Z.root n) n = D.c n at h₀
  change bot a e (Z.root n) n = -(D.b n * D.c (n-1)) at h₁
  obtain ⟨ht,hu⟩ := separated D hn hg hw hw'
  have hh := comparison hlt.le he (Z.prim n) hz
  change (wt a _ _) = _ at ht hu
  rw [h₀,h₁,ht,hu,same (Z.prim n) hz,norm_neg] at hh
  unfold Close
  rw [mul_comm _ ‖z-1‖,mul_comm _ ‖z-1‖,← norm_neg (-bot _ _ _ _ - _),neg_sub,sub_neg_eq_add,
    add_comm]
  simpa [sub_neg_eq_add] using hh

end UniformWeights

open Filter IsUltrametricDist RootValues Continuants Continuants.Factors ContinuantSlope
open TailEstimate SprungStepValuation UniformWeights
namespace UniformValuation
variable {p n i j : ℕ} [Fact p.Prime] {a e z x y t X Y : ℂ_[p]} {f g : ℕ → ℂ_[p]}

lemma scaled (h : Close t x X) (s : ℂ_[p]) : Close t (s*x) (s*X) := by
  unfold Close
  rw [← mul_sub,norm_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma transfer (h : Exact p n x y) (ht : t ≠ 0) (hv : v t = tick p n) (hs : ‖t‖ < 1)
    (hx : Close t x X) (hy : Close t y Y) :
    Exact p n X Y ∧ v (X-Y) = v (x-y) := by
  obtain ⟨hn,he⟩ := perturb h ht hv hx hy
  obtain ⟨h1,_,he1⟩ := hx.abs hs h.1
  obtain ⟨h2,_,he2⟩ := hy.abs hs h.2.1
  exact ⟨⟨h1,h2,hn,by rw [he,he1,he2]; exact h.2.2.2⟩,he⟩

def P (a e z : ℂ_[p]) (n : ℕ) (f g : ℕ → ℂ_[p]) :=
  value z f * top a e z n + value z g * bot a e z n

def Q (D : Factors p) (n : ℕ) (z : ℂ_[p]) (f g : ℕ → ℂ_[p]) (i j : ℕ) :=
  sharp D n (term z f i) - flat D n (term z g j)

lemma two (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1)
    (hf : Leading f i) (hg : Leading g j) :
    let D := factors Z ha hs he
    ∀ᶠ n in atTop, ∀ z : ℂ_[p], IsPrimitiveRoot z (p^(n+1)) →
      P a e z n f g ≠ 0 ∧ v (P a e z n f g) = v (Q D n z f g i j) := by
  let D := factors Z ha hs he
  filter_upwards [close_tower Z ha hs he,monomial D hf.nz hg.nz i j,tail hf,tail hg]
    with n hc hm hf' hg'
  intro z hz
  have ht := nontrivial hz
  have hv := val_root hz
  obtain ⟨hx,hy⟩ := hc.2 z hz
  obtain ⟨h,heq⟩ := transfer (hm.2 (z-1) ht hv) ht hv (small hz)
    (scaled hx (term z f i)) (scaled hy (term z g j))
  obtain ⟨h0,he'⟩ := perturb h ht hv (multiply_tail (hf' z hz)) (multiply_tail (hg' z hz))
  simp only [Exact,mul_neg,sub_neg_eq_add,neg_ne_zero,vneg] at h h0 he' heq
  exact ⟨h0,he'.trans heq⟩


lemma all (Z : Tower p) (ha : a ≠ 0) (hs : 0 < v a) (he : ‖e‖ = 1)
    (hf : f = 0 ∨ Leading f i) (hg : g = 0 ∨ Leading g j) (hne : f ≠ 0 ∨ g ≠ 0) :
    let D := factors Z ha hs he
    ∀ᶠ n in atTop, ∀ z : ℂ_[p], IsPrimitiveRoot z (p^(n+1)) →
      P a e z n f g ≠ 0 ∧ v (P a e z n f g) = v (Q D n z f g i j) := by
  let D := factors Z ha hs he
  have ht0 (z : ℂ_[p]) (i : ℕ) : term z 0 i = 0 := by simp [term]
  have hv0 (z : ℂ_[p]) : value z 0 = 0 := by simp [value,ht0]
  rcases hf with h|h
  · subst f
    have hg' := hg.resolve_left (hne.resolve_left (not_not.mpr rfl))
    filter_upwards [close_tower Z ha hs he,tail hg',eventually_ge_atTop 1] with n hn ht hi
    intro z hz
    have hbc := mul_ne_zero (D.bn _ hi) hn.1.2
    have hc := (hn.2 z hz).2
    have h0 := (hc.abs (small hz) hbc).1
    have hr := isolated (neg_ne_zero.mp h0) hg' hz (ht z hz)
    have hd := ((scaled hc (term z g j)).abs (small hz)
      (mul_ne_zero (mul_ne_zero hg'.nz (pow_ne_zero _ (nontrivial hz))) hbc)).2.2
    rw [mul_neg,vneg] at hd
    constructor
    · simpa [P,hv0] using hr.1
    · simpa [P,Q,ht0,hv0,sharp,flat,vneg] using hr.2.2.trans hd
  rcases hg with e'|e'
  · subst g
    filter_upwards [close_tower Z ha hs he,tail h] with n hn ht
    intro z hz
    have hc := (hn.2 z hz).1
    have hr := isolated (hc.abs (small hz) hn.1.1).1 h hz (ht z hz)
    have hd := ((scaled hc (term z f i)).abs (small hz)
      (mul_ne_zero (mul_ne_zero h.nz (pow_ne_zero _ (nontrivial hz))) hn.1.1)).2.2
    constructor
    · simpa [P,hv0] using hr.1
    · simpa [P,Q,ht0,hv0,sharp,flat] using hr.2.2.trans hd
  exact two Z ha hs he h e'

lemma unequal {D : Factors p} (hn : 1 ≤ n) (hd : D.Good n)
    (hu : D.w n ≠ test p (v (D.a*g j/f i)) j i n)
    (hf : f i ≠ 0) (hg : g j ≠ 0) (hz : IsPrimitiveRoot z (p^(n+1))) :
    v (Q D n z f g i j) =
      min (v (f i) + i * tick p n + v (D.c n))
        (v (g j) + j * tick p n + v (D.b n * D.c (n-1))) := by
  have ht := nontrivial hz
  have hv : v (z-1) = tick p n := val_root hz
  have hbc := mul_ne_zero (D.bn n hn) hd.2
  have h1 := mul_ne_zero hf (pow_ne_zero i ht)
  have h2 := mul_ne_zero hg (pow_ne_zero j ht)
  have h3 := mul_ne_zero h1 hd.1
  have h4 := mul_ne_zero h2 hbc
  have hA : v (f i*(z-1)^i*D.c n) = v (f i) + i * tick p n + v (D.c n) := by
    rw [vmul h1 hd.1,vmul hf (pow_ne_zero _ ht),vpow,hv]
  have hB : v (g j*(z-1)^j*(D.b n*D.c (n-1))) = v (g j) + j * tick p n +
      v (D.b n * D.c (n-1)) := by
    rw [vmul h2 hbc,vmul hg (pow_ne_zero _ ht),vpow,hv]
  unfold Q sharp flat term
  rw [← hA,← hB]
  rw [test,w,R,vdiv (mul_ne_zero D.an hd.1) hbc,vmul D.an hd.1,
    vdiv (mul_ne_zero D.an hg) hf,vmul D.an hg] at hu
  have hne : v (f i*(z-1)^i*D.c n) ≠ v (g j*(z-1)^j*(D.b n*D.c (n-1))) := by
    intro h
    exact hu (by linarith)
  rcases lt_or_gt_of_ne hne with h|h
  · rw [(left h3 h4 h).2,min_eq_left h.le]
  · rw [(lower h3 h4 h).2,min_eq_right h.le]

end UniformValuation

section CompactCoefficients

open Filter Topology IsUltrametricDist RootValues TailEstimate SprungStepValuation UniformValuation

/-- **Ultrametric Compactness First-Maximum Coefficient Attainment**:
in `ℂ_[p]`, every nonzero coefficient sequence `f : ℕ → ℂ_[p]` taking values in a compact set
`K ⊆ ℂ_[p]` attains its positive norm supremum at a unique first index `k` (`Leading f k`),
without assuming discrete valuation or period rationality. -/
theorem leading_of_isCompact_coeffs {p : ℕ} [Fact p.Prime] {K : Set ℂ_[p]} (hK : IsCompact K)
    {f : ℕ → ℂ_[p]} (hfK : ∀ i, f i ∈ K) (hne : f ≠ 0) :
    ∃ k : ℕ, Leading f k := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, f i₀ ≠ 0 := Function.ne_iff.mp hne
  let S : Set ℝ := Set.range fun i : ℕ ↦ ‖f i‖
  have hS_ne : S.Nonempty := ⟨‖f i₀‖, i₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine (hK.image continuous_norm).bddAbove.mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, hfK i, rfl⟩
  let M : ℝ := sSup S
  have hM_ge : ∀ i : ℕ, ‖f i‖ ≤ M := fun i ↦ le_csSup hS_bdd ⟨i, rfl⟩
  have hM_pos : 0 < M := (norm_pos_iff.mpr hi₀).trans_le (hM_ge i₀)
  have hex_seq : ∀ r : ℕ, ∃ idx : ℕ, M - M / ((r : ℝ) + 2) < ‖f idx‖ := by
    intro r
    have hlt : M - M / ((r : ℝ) + 2) < M :=
      sub_lt_self M (div_pos hM_pos (by positivity))
    obtain ⟨y, ⟨idx, rfl⟩, hy⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    exact ⟨idx, hy⟩
  choose idx hidx using hex_seq
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq fun r ↦ hfK (idx r)
  have hnorm_tend : Tendsto (fun n ↦ ‖f (idx (φ n))‖) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hidx (φ n)).le) (fun n ↦ hM_ge (idx (φ n)))
    have hdiv : Tendsto (fun n : ℕ ↦ M / (((φ n : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  have hx_norm : ‖x‖ = M := tendsto_nhds_unique (hφ_tend.norm) hnorm_tend
  have hev : ∀ᶠ n in atTop, ‖f (idx (φ n)) - x‖ < M := by
    simpa [dist_eq_norm] using hφ_tend.eventually (Metric.ball_mem_nhds x hM_pos)
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hex_att : ∃ m : ℕ, ‖f m‖ = M := by
    refine ⟨idx (φ n₀), ?_⟩
    have hdom : ‖(f (idx (φ n₀)) - x) + x‖ = ‖x‖ :=
      dominant (hn₀.trans_eq hx_norm.symm)
    rw [sub_add_cancel, hx_norm] at hdom
    exact hdom
  let k : ℕ := Nat.find hex_att
  have hk_eq : ‖f k‖ = M := Nat.find_spec hex_att
  refine ⟨k, ?_, fun i ↦ (hM_ge i).trans_eq hk_eq.symm, fun i hik ↦ ?_⟩
  · exact norm_ne_zero_iff.mp (hk_eq.symm ▸ hM_pos.ne')
  · exact lt_of_le_of_ne ((hM_ge i).trans_eq hk_eq.symm)
      (fun heq ↦ Nat.find_min hex_att hik (heq.trans hk_eq))

/-- Disjunction `f = 0 ∨ ∃ k, Leading f k` for any sequence in a compact subset of `ℂ_[p]`. -/
theorem zero_or_leading_of_isCompact_coeffs {p : ℕ} [Fact p.Prime] {K : Set ℂ_[p]}
    (hK : IsCompact K) {f : ℕ → ℂ_[p]} (hfK : ∀ i, f i ∈ K) :
    ∃ k : ℕ, f = 0 ∨ Leading f k := by
  by_cases hf : f = 0
  · exact ⟨0, Or.inl hf⟩
  · obtain ⟨k, hk⟩ := leading_of_isCompact_coeffs hK hfK hf
    exact ⟨k, Or.inr hk⟩

end CompactCoefficients

end TruthMines.SprungPositiveSlopeValuations
end
