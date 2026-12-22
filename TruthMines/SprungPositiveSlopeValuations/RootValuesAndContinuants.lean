module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Cyclotomic Root Valuations and Positive-Slope Continuant Dichotomy

Formalizes normalized `p`-adic valuations `v : ℂ_[p] → ℝ` (`v p = 1`), primitive `p`-power
cyclotomic root and `Φ_p` valuations, and the uncompleted weight-two continuant recursion
`c₀ = 1, c₁ = a, c_{j+1} = a c_j - b_j c_{j-1}` governing the step matrices of
[F. Sprung, *Algebra & Number Theory* **11**(4), 885–928 (2017), Definition 8.1, Proposition 8.12 & Lemmas 8.13–8.16](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=37)
across all finite positive slopes `0 < v a < ∞`, including the critical-tie matrix-valuation locus
`v = p⁻ᵏ / 2`, `v₂ = p⁻ᵏ (1 + p⁻¹ - p⁻²)` of Lemma 8.15 (`0 sorry`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open IsUltrametricDist
namespace RootValues
variable {m n p j : ℕ} [Fact p.Prime] {z x y : ℂ_[p]}

lemma ppos (p : ℕ) [Fact p.Prime] : (1:ℝ) < p :=
  by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma pnorm (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one

lemma pabs (p : ℕ) [Fact p.Prime] : 0 < ‖(p : ℂ_[p])‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def v (x : ℂ_[p]) : ℝ := Real.log ‖x‖ / Real.log ‖(p : ℂ_[p])‖

lemma vv (p : ℕ) [Fact p.Prime] : v (p : ℂ_[p]) = 1 :=
  div_self (Real.log_neg (pabs p) (pnorm p)).ne

lemma vmul (hx : x ≠ 0) (hy : y ≠ 0) : v (x*y) = v x + v y := by
  rw [v,v,v,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),add_div]

lemma vpow (x : ℂ_[p]) (m : ℕ) : v (x^m) = m * v x := by
  rw [v,v,norm_pow,Real.log_pow,mul_div_assoc]

lemma vlt (hx : x ≠ 0) (hy : y ≠ 0) : v x < v y ↔ ‖y‖ < ‖x‖ := by
  rw [v,v,← neg_lt_neg_iff,← div_neg,← div_neg,
    div_lt_div_iff_of_pos_right (neg_pos.mpr (Real.log_neg (pabs p) (pnorm p)))]
  exact Real.log_lt_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)

lemma dominant (h : ‖x‖ < ‖y‖) : ‖x+y‖ = ‖y‖ := by
  have ht := norm_add_le_max (-x) (x+y)
  rw [neg_add_cancel_left,norm_neg] at ht
  exact le_antisymm ((norm_add_le_max _ _).trans (max_le h.le le_rfl))
    ((le_max_iff.mp ht).resolve_left h.not_ge)

lemma lower (hx : x ≠ 0) (hy : y ≠ 0) (h : v y < v x) :
    x-y ≠ 0 ∧ v (x-y) = v y := by
  have h0 := (vlt hy hx).mp h
  have ht : ‖x-y‖ = ‖y‖ := by
    rw [sub_eq_add_neg,dominant (by rwa [norm_neg]),norm_neg]
  exact ⟨norm_ne_zero_iff.mp (ht.symm ▸ norm_ne_zero_iff.mpr hy), by rw [v,ht,v]⟩

lemma at_power (hz : ‖z‖ = 1) (m : ℕ) : ‖z^m - 1‖ ≤ ‖z-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',show z*z^m - 1 = z*(z^m-1)+(z-1) by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul,hz,one_mul]
    exact max_le ih le_rfl

lemma primitive_bound [NeZero m] (hz : IsPrimitiveRoot z m) (hx : IsPrimitiveRoot x m) :
    ‖x-1‖ ≤ ‖z-1‖ := by
  have hnorm : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne m)).mp
    rw [← norm_pow,hz.pow_eq_one,norm_one,one_pow]
  obtain ⟨k,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx.pow_eq_one
  exact at_power hnorm _

lemma radius (hz : IsPrimitiveRoot z (p^(n+1))) :
    ‖z-1‖^(p^n * (p-1)) = ‖(p : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have ht := Polynomial.eval_one_cyclotomic_prime_pow (R := ℂ_[p]) (p := p) n
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hz,Polynomial.eval_prod] at ht
  rw [← ht,norm_prod]
  have he : (primitiveRoots (p^(n+1)) ℂ_[p]).card = p^n * (p-1) :=
    hz.card_primitiveRoots.trans (Nat.totient_prime_pow hp (Nat.succ_pos _))
  rw [← he,← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro u hu
  have hu' := (mem_primitiveRoots (pow_pos hp.pos (n+1))).mp hu
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_sub_rev 1 u]
  exact le_antisymm (primitive_bound hu' hz) (primitive_bound hz hu')

lemma nontrivial (hz : IsPrimitiveRoot z (p^(n+1))) : z-1 ≠ 0 :=
  sub_ne_zero.mpr (hz.ne_one (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero _)))

def depth (p n : ℕ) : ℝ := 1 / (p:ℝ)^n

lemma depth_pos (p n : ℕ) [Fact p.Prime] : 0 < depth p n := by
  have hp := (Fact.out : p.Prime).pos
  unfold depth
  positivity

lemma depth_step (p n : ℕ) [Fact p.Prime] :
    (p : ℝ) * depth p (n+1) = depth p n := by
  have hp := (Fact.out : p.Prime).pos
  rw [depth,depth,pow_succ]
  field_simp

lemma depth_lt (p : ℕ) [Fact p.Prime] {n m : ℕ} (h : n < m) :
    depth p m < depth p n := by
  have hp := (Fact.out : p.Prime).pos
  apply one_div_lt_one_div_of_lt (by positivity)
  exact pow_lt_pow_right₀ (ppos p) h

lemma val_root (hz : IsPrimitiveRoot z (p^(n+1))) :
    v (z-1) = depth p n / ((p:ℝ)-1) := by
  have ht : v ((z-1)^(p^n * (p-1))) = 1 := by
    rw [v,norm_pow,radius hz]
    exact vv p
  rw [vpow,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Fact.out : p.Prime).one_le,
    Nat.cast_one] at ht
  have hp := ppos p
  have hp' : 0 < (p:ℝ) := by linarith
  rw [depth,eq_div_iff (by linarith : (p:ℝ)-1 ≠ 0),eq_div_iff (by positivity : (p:ℝ)^n ≠ 0)]
  exact (by ring : v (z-1) * ((p:ℝ)-1) * (p:ℝ)^n = (p:ℝ)^n * ((p:ℝ)-1) * v (z-1)).trans ht

lemma indivisible (p : ℕ) [Fact p.Prime] (x y : ℕ) :
    (((x:ℝ)-y)*((p:ℝ)+1)+((p:ℝ)-1)) ≠ 0 := by
  have hp := ppos p
  rcases le_or_gt y x with h|h
  · have he : (y:ℝ) ≤ x := by exact_mod_cast h
    have ht := mul_nonneg (sub_nonneg.mpr he) (by positivity : 0 ≤ (p:ℝ)+1)
    linarith
  · have he : (x:ℝ)+1 ≤ y := by exact_mod_cast h
    have ht := mul_nonneg (sub_nonneg.mpr he) (by positivity : 0 ≤ (p:ℝ)+1)
    linarith


lemma small (hz : IsPrimitiveRoot z (p^(n+1))) : ‖z-1‖ < 1 := by
  by_contra! hn
  have ht := one_le_pow₀ hn (n := p^n * (p-1))
  rw [radius hz] at ht
  exact (pnorm p).not_ge ht

def phi (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) := ∑ i ∈ Finset.range p, z^i

lemma val_phi (hz : IsPrimitiveRoot z (p^((m+1)+1))) :
    phi p z ≠ 0 ∧ v (phi p z) = depth p (m+1) := by
  have hz1 : IsPrimitiveRoot (z^p) (p^(m+1)) :=
    hz.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' _ _)
  have h : z^p-1 = (z-1)*phi p z := by
    rw [phi,mul_comm,geom_sum_mul]
  have hn := right_ne_zero_of_mul (h ▸ nontrivial hz1)
  refine ⟨hn,?_⟩
  have ht := congrArg v h
  rw [vmul (nontrivial hz) hn,val_root hz1,val_root hz] at ht
  have hp := ppos p
  rw [← depth_step p m] at ht
  field_simp at ht
  exact (mul_left_cancel₀ (show (p:ℝ)-1 ≠ 0 by linarith)) (by linarith only [ht])

end RootValues

open Filter IsUltrametricDist
open RootValues
namespace Continuants
variable {p i j n m : ℕ} [Fact p.Prime] {x y : ℂ_[p]}

lemma vdiv (hx : x ≠ 0) (hy : y ≠ 0) : v (x/y) = v x - v y := by
  rw [v,v,v,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),sub_div]

lemma vneg (x : ℂ_[p]) : v (-x) = v x := by rw [v,norm_neg,v]

lemma vone (p : ℕ) [Fact p.Prime] : v (1 : ℂ_[p]) = 0 := by simp [v]

lemma left (hx : x ≠ 0) (hy : y ≠ 0) (h : v x < v y) :
    x-y ≠ 0 ∧ v (x-y) = v x := by
  obtain ⟨hn,he⟩ := lower hy hx h
  rw [← neg_sub y x,neg_ne_zero,vneg]
  exact ⟨hn,he⟩

lemma tends (p : ℕ) [Fact p.Prime] : Tendsto (depth p) atTop (nhds 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (ppos p)).const_div_atTop 1

structure Factors (p : ℕ) [Fact p.Prime] where
  a : ℂ_[p]
  b : ℕ → ℂ_[p]
  an : a ≠ 0
  pos : 0 < v a
  bn : ∀ j, 1 ≤ j → b j ≠ 0
  bd : ∀ j, 1 ≤ j → v (b j) = depth p j

namespace Factors
variable (D : Factors p)

def c : ℕ → ℂ_[p]
  | 0 => 1
  | 1 => D.a
  | j+2 => D.a * c (j+1) - D.b (j+1) * c j

lemma rec_step (hj : 1 ≤ j) : D.c (j+1) = D.a * D.c j - D.b j * D.c (j-1) := by
  cases j with
  | zero => omega
  | succ k => rfl

def R (j : ℕ) := D.a * D.c j / (D.b j * D.c (j-1))
def w (j : ℕ) := v (D.R j)
def B (j : ℕ) := 2 * v D.a - depth p j
def Good (j : ℕ) : Prop := D.c j ≠ 0 ∧ D.c (j-1) ≠ 0
def Stable (j : ℕ) : Prop := D.Good j ∧ 0 < D.w j ∧ D.w j ≤ D.B j

lemma increasing (j : ℕ) : D.B j < D.B (j+1) :=
  sub_lt_sub_left (depth_lt p (Nat.lt_succ_self j)) _

lemma threshold : ∀ᶠ j in atTop, 0 < D.B j := by
  filter_upwards [(tends p).eventually (gt_mem_nhds (show (0:ℝ) < 2*v D.a by
    have := D.pos; positivity))] with j hj
  exact sub_pos.mpr hj

lemma adjacent (j : ℕ) (h : D.c j = 0) : D.c (j+1) ≠ 0 := by
  induction j with
  | zero => exact D.an
  | succ j ih =>
    have hn : D.c j ≠ 0 := fun he => ih he h
    rw [D.rec_step (by omega),h,mul_zero,zero_sub,Nat.succ_sub_one]
    exact neg_ne_zero.mpr (mul_ne_zero (D.bn _ (by omega)) hn)

lemma r_nz (hj : 1 ≤ j) (h : D.Good j) : D.R j ≠ 0 :=
  div_ne_zero (mul_ne_zero D.an h.1) (mul_ne_zero (D.bn _ hj) h.2)

lemma w_formula (hj : 1 ≤ j) (h : D.Good j) :
    D.w j = v D.a + v (D.c j) - (depth p j + v (D.c (j-1))) := by
  rw [w,R,vdiv (mul_ne_zero D.an h.1) (mul_ne_zero (D.bn _ hj) h.2),
    vmul D.an h.1,vmul (D.bn _ hj) h.2,D.bd _ hj]

lemma restart (j : ℕ) (h : D.c j = 0) (hp : 0 < D.B (j+2)) :
    D.Stable (j+2) := by
  have hh := D.adjacent j h
  have ht : D.c (j+2) = D.a * D.c (j+1) := by
    rw [c,h,mul_zero,sub_zero]
  have hg : D.Good (j+2) := ⟨ht.symm ▸ mul_ne_zero D.an hh,hh⟩
  have he : D.w (j+2) = D.B (j+2) := by
    rw [D.w_formula (by omega) hg,ht,vmul D.an hh,B,show j+2-1 = j+1 by omega]
    ring
  exact ⟨hg,he.symm ▸ hp,he.le⟩

lemma r_step (hj : 1 ≤ j) (h : D.Good j) :
    D.R (j+1) = D.a^2 / D.b (j+1) * ((D.R j - 1) / D.R j) := by
  have ha := D.an
  have hb := D.bn _ hj
  have hb' := D.bn (j+1) (by omega)
  have hc := h.1
  have hc' := h.2
  rw [R,R,D.rec_step hj,Nat.succ_sub_one]
  field_simp



lemma good_next (hj : 1 ≤ j) (h : D.Good j) (hr : D.R j - 1 ≠ 0) :
    D.Good (j+1) ∧ D.w (j+1) = D.B (j+1) + v (D.R j-1) - D.w j := by
  have hR := D.r_nz hj h
  have hb := D.bn (j+1) (by omega)
  have h₁ := div_ne_zero (pow_ne_zero 2 D.an) hb
  have h₂ := div_ne_zero hr hR
  have hn : D.R (j+1) ≠ 0 := by rw [r_step _ hj h]; exact mul_ne_zero h₁ h₂
  refine ⟨⟨?_,h.1⟩,?_⟩
  · intro hz
    apply hn
    rw [R,hz,mul_zero,zero_div]
  · rw [w,D.r_step hj h,vmul h₁ h₂,vdiv (pow_ne_zero _ D.an) hb,
      vpow,D.bd (j+1) (by omega),vdiv hr hR,B,w]
    norm_num
    ring

lemma next_pos (hj : 1 ≤ j) (h : D.Good j) (hw : 0 < D.w j) :
    D.Good (j+1) ∧ D.w (j+1) = D.B (j+1) - D.w j := by
  obtain ⟨hr,hh⟩ := lower (D.r_nz hj h) one_ne_zero (by rw [vone]; exact hw)
  simpa only [hh, vone, add_zero] using D.good_next hj h hr

lemma next_neg (hj : 1 ≤ j) (h : D.Good j) (hw : D.w j < 0) :
    D.Good (j+1) ∧ D.w (j+1) = D.B (j+1) := by
  obtain ⟨hr,hh⟩ := left (D.r_nz hj h) one_ne_zero (by rw [vone]; exact hw)
  simpa only [hh, w,add_sub_cancel_right] using D.good_next hj h hr

lemma stable_next (hj : 1 ≤ j) (hs : D.Stable j) :
    D.Stable (j+1) ∧ D.w (j+1) = D.B (j+1) - D.w j := by
  obtain ⟨h,hp,ht⟩ := hs
  obtain ⟨hn,he⟩ := D.next_pos hj h hp
  have hi := D.increasing j
  exact ⟨⟨hn, by linarith, by linarith⟩,he⟩

def regular (p : ℕ) (s L : ℝ) (j : ℕ) :=
  s + L * (-1:ℝ)^j - depth p j / ((p:ℝ)+1)

lemma regular_step (L : ℝ) (j : ℕ) :
    D.B (j+1) - regular p (v D.a) L j = regular p (v D.a) L (j+1) := by
  rw [regular,regular,B,← depth_step p j,pow_succ]
  field_simp
  ring

lemma stable_tail (hj : 1 ≤ j) (hs : D.Stable j) :
    ∃ L : ℝ, ∀ n ≥ j, D.Stable n ∧ D.w n = regular p (v D.a) L n := by
  let L := (D.w j - v D.a + depth p j / ((p:ℝ)+1)) / (-1:ℝ)^j
  refine ⟨L,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨hs,?_⟩
    rw [regular, show L * (-1:ℝ)^j = _ from div_mul_cancel₀ _
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
    ring
  | succ n h ih =>
    obtain ⟨hs',he⟩ := D.stable_next (le_trans hj h) ih.1
    exact ⟨hs',by rw [he,ih.2,D.regular_step]⟩

lemma nonzero_difference (hj : 1 ≤ j) (h : D.Good j) (h' : D.Good (j+1)) :
    D.R j - 1 ≠ 0 := by
  intro hr
  apply D.r_nz (show 1 ≤ j+1 by omega) h'
  rw [D.r_step hj h,hr,zero_div,mul_zero]

lemma unit_bound (hx : x ≠ 0) (hy : x - 1 ≠ 0) (hu : v x = 0) : 0 ≤ v (x-1) := by
  have hn : ‖x‖ ≤ 1 := by
    rw [← norm_one (α := ℂ_[p]),← not_lt,← vlt hx one_ne_zero,vone,hu]
    exact lt_irrefl _
  have ht : ‖x-1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le hn (by simp))
  rw [← not_lt, ← vone p, vlt hy one_ne_zero, norm_one]
  exact ht.not_gt

def Unstable := ∀ i, 1 ≤ i → ¬D.Stable i

lemma unst_good (hu : D.Unstable) (hj : 1 ≤ j) (hb : 0 < D.B j) : D.Good j := by
  constructor
  · intro hz
    exact hu (j+2) (by omega) (D.restart j hz ((hb.trans (D.increasing j)).trans (D.increasing _)))
  intro hz
  have he : j-1+2 = j+1 := by omega
  apply hu (j-1+2) (by omega)
  apply D.restart _ hz
  rw [he]
  exact hb.trans (D.increasing _)

lemma unst_nonneg (hu : D.Unstable) (hj : 1 ≤ j) (hb : 0 < D.B j) : 0 ≤ D.w j := by
  by_contra! hw
  obtain ⟨hn,he⟩ := D.next_neg hj (D.unst_good hu hj hb) hw
  apply hu (j+1) (by omega)
  exact ⟨hn,by rw [he]; exact hb.trans (D.increasing _),he.le⟩

lemma unst_pos (hu : D.Unstable) (hj : 1 ≤ j) (hb : 0 < D.B j) (hw : 0 < D.w j) :
    D.w j = D.B (j+1) := by
  obtain ⟨hn,he⟩ := D.next_pos hj (D.unst_good hu hj hb) hw
  have hm := D.unst_nonneg hu (show 1 ≤ j+1 by omega) (hb.trans (D.increasing j))
  by_contra hne
  exact hu (j+1) (by omega) ⟨hn,by rcases lt_or_gt_of_ne hne with h|h <;> linarith,by linarith⟩

def defect (p j : ℕ) := depth p (j+1) - depth p (j+2)

def Alternative (j : ℕ) := D.Good j ∧
  (D.w j = D.B (j+1) ∨ (D.w j = 0 ∧ D.R j - 1 ≠ 0 ∧ v (D.R j - 1) = defect p j))

lemma alternate (hu : D.Unstable) (hj : 1 ≤ j) (hb : 0 < D.B j) : D.Alternative j := by
  have hg := D.unst_good hu hj hb
  refine ⟨hg,?_⟩
  rcases (D.unst_nonneg hu hj hb).eq_or_lt with he|he
  · have he' := he.symm
    have hj' := (show 1 ≤ j+1 by omega)
    have hb' := hb.trans (D.increasing j)
    have hr := D.nonzero_difference hj hg (D.unst_good hu hj' hb')
    refine Or.inr ⟨he',hr,?_⟩
    have hnn := unit_bound (D.r_nz hj hg) hr he'
    have hstep := (D.good_next hj hg hr).2
    have hp := D.unst_pos hu hj' hb' (by linarith)
    unfold defect
    unfold B at hstep hp
    linarith
  exact Or.inl (D.unst_pos hu hj hb he)

theorem dichotomy :
    (∃ L, ∀ᶠ j in atTop, D.Good j ∧ D.w j = regular p (v D.a) L j) ∨
    (∀ᶠ j in atTop, D.Alternative j) := by
  by_cases h : D.Unstable
  · right
    filter_upwards [eventually_ge_atTop 1,D.threshold] with j hj hb
    exact D.alternate h hj hb
  unfold Unstable at h
  push Not at h
  obtain ⟨j,hj,hs⟩ := h
  obtain ⟨L,hL⟩ := D.stable_tail hj hs
  refine Or.inl ⟨L,?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  exact ⟨(hL n hn).1.1,(hL n hn).2⟩

end Factors

end Continuants

open Filter IsUltrametricDist
open RootValues Continuants Continuants.Factors
namespace ContinuantSlope
variable {p n i j : ℕ} [Fact p.Prime] {x y : ℂ_[p]}

def tick (p h : ℕ) := depth p h / ((p:ℝ) - 1)

lemma tick_pos (p n : ℕ) [Fact p.Prime] : 0 < tick p n :=
  div_pos (depth_pos p n) (sub_pos.mpr (ppos p))

lemma small_defect (p n : ℕ) [Fact p.Prime] :
    0 < defect p n ∧ defect p n < tick p n := by
  have hp := ppos p
  have hx := depth_pos p (n+2)
  have ht : 0 < (p:ℝ) := by linarith
  rw [defect,tick]
  refine ⟨sub_pos.mpr (depth_lt p (by omega)),?_⟩
  rw [lt_div_iff₀ (by linarith),← depth_step p n,← depth_step p (n+1)]
  nlinarith only [mul_pos (show (0:ℝ) < 2*p-1 by linarith) hx]

lemma tends_defect (p : ℕ) [Fact p.Prime] : Tendsto (defect p) atTop (nhds 0) := by
  have he : Tendsto (tick p) atTop (nhds 0) := by
    unfold tick
    simpa using (tends p).div_const ((p:ℝ)-1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · exact fun j => (small_defect p j).1.le
  exact fun j => (small_defect p j).2.le

lemma affine (p : ℕ) [Fact p.Prime] (a b : ℝ) {c d : ℝ} (h : c ≠ d) :
    ∀ᶠ n in atTop, a+c*depth p n ≠ b+d*depth p n := by
  by_cases he : ∃ n, a+c*depth p n = b+d*depth p n
  · obtain ⟨n,hn⟩ := he
    filter_upwards [eventually_gt_atTop n] with m hm
    intro he'
    have hv : (c-d)*(depth p m-depth p n) = 0 := by linarith
    exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr (depth_lt p hm).ne) hv
  push Not at he
  exact Eventually.of_forall he

def test (p : ℕ) (M : ℝ) (x y n : ℕ) := M + ((x:ℝ)-y)*tick p n

lemma regular_ne (p : ℕ) [Fact p.Prime] (M s L : ℝ) (x y : ℕ) :
    ∀ᶠ n in atTop, regular p s L n ≠ test p M x y n := by
  have hp := ppos p
  have hn : -1 / ((p:ℝ)+1) ≠ ((x:ℝ)-y) / ((p:ℝ)-1) := by
    intro he
    apply RootValues.indivisible p x y
    field_simp at he
    linarith
  filter_upwards [affine p (s+L*1) M hn,affine p (s+L*(-1)) M hn] with n h g
  have he : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  unfold regular test tick
  rcases sq_eq_one_iff.mp he with he'|he'
  · rw [he']; convert h using 2 <;> ring
  · rw [he']; convert g using 2 <;> ring

lemma B_ne (D : Factors p) (M : ℝ) (x y : ℕ) :
    ∀ᶠ n in atTop, D.B (n+1) ≠ test p M x y n := by
  have hp := ppos p
  have ht : 0 < (p:ℝ) := by linarith
  have hn : -1 / (p:ℝ) ≠ ((x:ℝ)-y) / ((p:ℝ)-1) := by
    intro he
    field_simp at he
    rcases le_or_gt y x with h|h
    · have h' : (y:ℝ) ≤ x := by exact_mod_cast h
      nlinarith
    · have h' : (x:ℝ)+1 ≤ y := by exact_mod_cast h
      nlinarith
  filter_upwards [affine p (2*v D.a) M hn] with n he
  rw [test,tick]
  rw [← depth_step p n] at he ⊢
  unfold B
  convert he using 2
  · field_simp
    ring
  · ring

lemma tie (D : Factors p) (M : ℝ) (x y : ℕ) :
    ∀ᶠ n in atTop, D.Good n ∧ (D.w n = test p M x y n →
       x = y ∧ M = 0 ∧ D.w n = 0 ∧ D.R n - 1 ≠ 0 ∧ v (D.R n-1) = defect p n) := by
  rcases D.dichotomy with ⟨L,h⟩|h
  · filter_upwards [h,regular_ne p M (v D.a) L x y] with n hn hne
    exact ⟨hn.1,fun he => (hne (hn.2.symm.trans he)).elim⟩
  have hzero : ∀ᶠ n in atTop, test p M x y n = 0 → x = y ∧ M = 0 := by
    by_cases he : x = y
    · subst y
      exact Eventually.of_forall fun n hn => ⟨rfl,by simpa [test] using hn⟩
    have ht : (x:ℝ) ≠ y := by exact_mod_cast he
    have hgap : ((x:ℝ)-y)/((p:ℝ)-1) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr (ppos p).ne')
    filter_upwards [affine p M 0 hgap] with n hn
    intro h0
    apply False.elim
    apply hn
    rw [zero_mul,add_zero,← h0,test,tick]
    ring
  filter_upwards [h,B_ne D M x y,hzero] with n hn hne hz
  refine ⟨hn.1,?_⟩
  intro he
  obtain ⟨hw,hr,hv⟩ := hn.2.resolve_left (fun hh => hne (hh.symm.trans he))
  have ht := hz (he.symm.trans hw)
  exact ⟨ht.1,ht.2,hw,hr,hv⟩

lemma compare_constant (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (hnx : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ_[p], z-1 ≠ 0 → v (z-1) = defect p n →
      v x = 0 → z-x ≠ 0 ∧ (v (z-x) = 0 ∨ v (z-x) = defect p n) := by
  by_cases hx : x-1 = 0
  · rw [sub_eq_zero.mp hx]
    exact Eventually.of_forall fun n z hn he _ => ⟨hn,Or.inr he⟩
  have h : ∀ᶠ n in atTop, v (x-1) ≤ 0 ∨ defect p n < v (x-1) := by
    by_cases hp : 0 < v (x-1)
    · filter_upwards [(tends_defect p).eventually (gt_mem_nhds hp)] with n hn
      exact Or.inr hn
    exact Eventually.of_forall fun _ => Or.inl (le_of_not_gt hp)
  filter_upwards [h] with n hn
  intro z hz he h0
  rw [show z-x = (z-1) - (x-1) by ring]
  rcases hn with ht|ht
  · have hv := unit_bound hnx hx h0
    obtain ⟨h1,h2⟩ := lower hz hx ((ht.trans_lt (small_defect p n).1).trans_eq he.symm)
    exact ⟨h1,Or.inl (h2.trans (le_antisymm ht hv))⟩
  · obtain ⟨h1,h2⟩ := left hz hx (he.trans_lt ht)
    exact ⟨h1,Or.inr (h2.trans he)⟩

def Exact (p n : ℕ) [Fact p.Prime] (X Y : ℂ_[p]) :=
  X ≠ 0 ∧ Y ≠ 0 ∧ X-Y ≠ 0 ∧
  (v (X-Y) = min (v X) (v Y) ∨ v (X-Y) = min (v X) (v Y) + defect p n)

lemma Exact.cost {X Y : ℂ_[p]} (h : Exact p n X Y) :
    v (X-Y) < min (v X) (v Y) + tick p n := by
  rcases h.2.2.2 with h'|h'
  · rw [h']
    exact lt_add_of_pos_right _ (tick_pos p n)
  rw [h']
  exact add_lt_add_right (small_defect p n).2 _

lemma Exact.of_tie {X Y : ℂ_[p]} (hx : X ≠ 0) (hy : Y ≠ 0)
    (he : v X = v Y → X-Y ≠ 0 ∧ (v (X-Y) = v X ∨ v (X-Y) = v X + defect p n)) :
    Exact p n X Y := by
  refine ⟨hx,hy,?_⟩
  rcases lt_trichotomy (v X) (v Y) with h|h|h
  · obtain ⟨hn,hv⟩ := left hx hy h
    exact ⟨hn,Or.inl (hv.trans (min_eq_left h.le).symm)⟩
  · rw [min_eq_left h.le]
    exact he h
  obtain ⟨hn,hv⟩ := lower hx hy h
  exact ⟨hn,Or.inl (hv.trans (min_eq_right h.le).symm)⟩

def sharp (D : Factors p) (n : ℕ) (X : ℂ_[p]) := X * D.c n
def flat (D : Factors p) (n : ℕ) (X : ℂ_[p]) := X * (D.b n * D.c (n-1))

lemma tie_identity (D : Factors p) (hn : 1 ≤ n) (h : D.Good n)
    (hx : x ≠ 0) (T : ℂ_[p]) (i : ℕ) (y : ℂ_[p]) :
    let W := x*T^i * (D.b n * D.c (n-1))/D.a
    sharp D n (x*T^i) = W * D.R n ∧
    sharp D n (x*T^i) - flat D n (y*T^i) = W * (D.R n - D.a*y/x) := by
  have hb := D.bn n hn
  have hc := h.2
  have ha := D.an
  simp only [sharp,flat,R]
  constructor <;> field_simp

theorem monomial (D : Factors p) (hx : x ≠ 0) (hy : y ≠ 0) (i j : ℕ) :
    ∀ᶠ n in atTop, D.Good n ∧ ∀ T : ℂ_[p], T ≠ 0 → v T = tick p n →
      Exact p n (sharp D n (x*T^i)) (flat D n (y*T^j)) := by
  have hq := div_ne_zero (mul_ne_zero D.an hy) hx
  filter_upwards [eventually_ge_atTop 1, tie D (v (D.a*y/x)) j i,
    compare_constant p _ hq] with n hn h hcmp
  have hg := h.1
  refine ⟨hg,?_⟩
  intro T ht hv
  have hbc := mul_ne_zero (D.bn n hn) hg.2
  have h1 := mul_ne_zero hx (pow_ne_zero i ht)
  have h2 := mul_ne_zero hy (pow_ne_zero j ht)
  apply Exact.of_tie (mul_ne_zero h1 hg.1) (mul_ne_zero h2 hbc)
  intro he
  have hw : D.w n = test p (v (D.a*y/x)) j i n := by
    rw [test,w,R,vdiv (mul_ne_zero D.an hg.1) hbc,vmul D.an hg.1,
      vdiv (mul_ne_zero D.an hy) hx,vmul D.an hy]
    rw [vmul h1 hg.1,vmul h2 hbc,vmul hx (pow_ne_zero _ ht),
      vmul hy (pow_ne_zero _ ht),vpow,vpow,hv] at he
    linarith
  obtain ⟨rfl,hv',hw',hr,hd⟩ := h.2 hw
  obtain ⟨he1,he2⟩ := tie_identity D hn hg hx T j y
  obtain ⟨hr',hc⟩ := hcmp (D.R n) hr hd hv'
  have hW := div_ne_zero (mul_ne_zero h1 hbc) D.an
  unfold sharp at he1 he2
  unfold flat at he2
  rw [he2]
  refine ⟨mul_ne_zero hW hr',?_⟩
  rw [he1,vmul hW hr',vmul hW (D.r_nz hn hg)]
  unfold w at hw'
  rcases hc with hc|hc
  · exact Or.inl (by rw [hc,hw'])
  exact Or.inr (by rw [hc,hw',add_zero])

end ContinuantSlope

end TruthMines.SprungPositiveSlopeValuations
end
