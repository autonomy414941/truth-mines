module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TruthMines.SprungChromaticConjectures.CuspFormNonvanishing
public import TruthMines.SprungChromaticConjectures.SprungLogarithmAndInterpolation

/-!
# Period-Free Signed Interpolation on Mathlib `CuspForm (Gamma0 N) 2` and Two-Way (`↔`)
  Rigid-Analytic `Log_{α,β}` Equivalence

Formalizes the period-free and interpolant-free signed `p`-adic `L`-pair construction directly on
Mathlib's weight-2 cusp form space `CuspForm (Gamma0 N) 2` (`0 sorry`), together with the two-way
(`↔`) primitive-root evaluation equivalence with Sprung's rigid-analytic `sprungLogMatrix`:

1. **`HeckeTrace`**: Hecke `T_p` fiber summation on `ZMod (p^{n+1})`, distribution relation on
   character-weighted cusp-form modular symbols (`signed_trace`), and conversion to integral
   reciprocal queues (`to_queue`).
2. **`SymbolPeriods`**: Holomorphic primitive `F(z) = ∑ (a_j / j) q^j` on `ℍ`, `Γ₀(N)` cocycle
   additivity (`period_mul`), and finite `ℤ`-span of all cyclotomic levels via finite generation
   of `Γ₀(N)` (`finite_span`).
3. **`BoundedKernel` & `PeriodLift`**: Linear root division over the valuation subring `O p` of
   `ℂ_[p]`, uniqueness of bounded interpolants (`Data.unique`), and period-free lifting across a
   `ℤ`-basis of the `Γ₀(N)` period module (`PeriodLift.actual`).
4. **`CuspSigned`**: Existence and uniqueness among **all** uniformly bounded pairs in
   `ℂ_[p]⟦X⟧²`, simultaneous nonvanishing at nonzero trace `A ≠ 0`, and `ℂ_[p]`-linear
   independence (`signed_with_cubic`).
5. **`rigid_sprungLogMatrix_bounded_interpolation_iff` & `exists_complex_to_padicComplex_ringHom`**:
   Two-way (`↔`) primitive-root evaluation equivalence between `CuspSigned.Interpolation` and
   Sprung's rigid-analytic `Log_{α,β}(1 + X)` matrix for integer traces `A ∈ p ℤ`, plus
   `Nonempty (ℂ →+* ℂ_[p])`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

open Finset ZMod SplitSymbol FrickeInterpolation FrickeForms
namespace HeckeTrace
variable {p n N c g : ℕ} [Fact p.Prime] {a : ℕ → ℂ} {C κ : ℝ} {w e : ℂ}

def down (p n : ℕ) : ZMod (p^(n+1)) →+* ZMod (p^n) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _

def up (x : ZMod (p^n)) (y : ZMod p) : ZMod (p^(n+1)) :=
  ↑(x.val + p^n*y.val)

lemma up_val (x : ZMod (p^n)) (y : ZMod p) :
    (up x y).val = x.val + p^n*y.val := by
  apply ZMod.val_natCast_of_lt
  rw [pow_succ]
  calc
    _ < p^n + p^n*y.val := Nat.add_lt_add_right x.val_lt _
    _ = p^n * (y.val+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ y.val_lt

lemma down_val (x : ZMod (p^(n+1))) : down p n x = (x.val : ZMod (p^n)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

lemma down_up (x : ZMod (p^n)) (y : ZMod p) : down p n (up x y) = x := by
  rw [down_val, up_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

lemma up_right (x : ZMod (p^n)) : Function.Injective (up x) := by
  intro y z h
  have hv := congrArg ZMod.val h
  rw [up_val, up_val, Nat.add_left_cancel_iff] at hv
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) hv)

lemma splitDigits (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (fun z : ZMod (p^n) × ZMod p => up z.1 z.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, pow_succ]⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ (h : up x y = up x' y')
  have hd := congrArg (down p n) h
  rw [down_up, down_up] at hd
  subst x'
  rw [up_right x h]

lemma overPoint (x : ZMod (p^n)) (f : ZMod p → ZMod (p^(n+1)))
    (hf : Function.Injective f) (hd : ∀ i, down p n (f i) = x) :
    ∃ σ : Equiv.Perm (ZMod p), ∀ i, f i = up x (σ i) := by
  have hex (i : ZMod p) : ∃ y, f i = up x y := by
    obtain ⟨⟨x',y⟩, (he : up x' y = f i)⟩ := (splitDigits p n).2 (f i)
    have hc := congrArg (down p n) he
    rw [down_up, hd] at hc
    exact ⟨y, by rw [← hc, he]⟩
  choose g hg using hex
  have hin : Function.Injective g := by
    intro i j e
    exact hf (by rw [hg i, hg j, e])
  exact ⟨Equiv.ofBijective g hin.bijective_of_finite, hg⟩

lemma spread (x : ZMod (p^n)) (f : ZMod p → ZMod (p^(n+1)))
    (hf : Function.Injective f) (hd : ∀ i, down p n (f i) = x)
    {R : Type*} [AddCommMonoid R] (F : ZMod (p^(n+1)) → R) :
    ∑ i, F (f i) = ∑ i, F (up x i) := by
  obtain ⟨σ,hσ⟩ := overPoint x f hf hd
  exact Fintype.sum_equiv σ _ _ (fun i => congrArg F (hσ i))

lemma char_scale {m l d : ℕ} [NeZero m] [NeZero l] [NeZero d] (hd : d = m*l)
    (x : ZMod d) :
    stdAddChar x ^ l =
      stdAddChar (ZMod.castHom (show m ∣ d by rw [hd]; exact dvd_mul_right m l) (ZMod m) x) := by
  subst d
  have hp : (l : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne l
  obtain ⟨k,rfl⟩ : ∃ k : ℤ, (k : ZMod (m*l)) = x :=
    ⟨↑x.val, by simp⟩
  rw [map_intCast (ZMod.castHom (dvd_mul_right m l) (ZMod m)), ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp

lemma char_down (x : ZMod (p^(n+1))) :
    stdAddChar x ^ p = stdAddChar (down p n x) :=
  char_scale (pow_succ p n) x

lemma char_up (x : ZMod (p^n)) (y : ZMod p) :
    stdAddChar (up x y) =
      stdAddChar (↑x.val : ZMod (p^(n+1))) * stdAddChar y := by
  have hv := char_scale (m := p) (l := p^n)
    (show p^(n+1) = p * p^n by rw [pow_succ']) (↑y.val : ZMod (p^(n+1)))
  rw [map_natCast (ZMod.castHom _ (ZMod p)), ZMod.natCast_zmod_val, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] at hv
  rw [up, Nat.cast_add, Nat.cast_mul, AddChar.map_add_eq_mul, hv]

lemma fail_out (x : ZMod (p^n)) {k : ℕ} (hk : ¬ p ∣ k) :
    ∑ y : ZMod p, stdAddChar (up x y)^k = 0 := by
  have h : ∑ y : ZMod p, stdAddChar y^k = 0 := by
    simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, char_sum,
      ZMod.natCast_eq_zero_iff, ite_eq_right hk]
  simp only [char_up, mul_pow, ← Finset.mul_sum, h, mul_zero]

def pad (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => a n

def amp (a : ℕ → ℂ) {m : ℕ} [NeZero m] (κ : ℝ) (u : ZMod m) (k : ℕ) :=
  pad a k * ((middle κ m : ℂ)*stdAddChar u)^k

def piece (a : ℕ → ℂ) {m : ℕ} [NeZero m] (κ : ℝ) (u : ZMod m) :=
  expansion a (middle κ m) u

lemma amp_sum (ha : Coeff a C) (hk : 0 < κ) {m : ℕ} [NeZero m] (u : ZMod m) :
    HasSum (amp a κ u) (piece a κ u) := by
  have hm := NeZero.pos m
  have hh := summable_terms ha (show 0 < κ/m by positivity) u
  have h : HasSum (fun n => amp a κ u (n+1)) (piece a κ u) := by
    apply hh.hasSum.congr_fun
    intro n
    rw [amp, pad, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ← mul_assoc]
    rfl
  rw [hasSum_nat_add_iff] at h
  simpa [amp, pad] using h

lemma rad_step (p n : ℕ) [Fact p.Prime] (κ : ℝ) :
    middle κ (p^(n+1)) ^ p = middle κ (p^n) := by
  have hp := (Fact.out : p.Prime).pos
  rw [middle, middle, ← Real.exp_nat_mul]
  congr 1
  rw [pow_succ, Nat.cast_mul]
  field_simp

def phase (κ : ℝ) (x : ZMod (p^n)) := (middle κ (p^n) : ℂ) * stdAddChar x

lemma phase_step (x : ZMod (p^(n+1))) (κ : ℝ) :
    phase κ x ^ p = phase κ (down p n x) := by
  rw [phase, phase, mul_pow, ← Complex.ofReal_pow, rad_step, char_down]

omit [Fact p.Prime] in
lemma thin {f : ℕ → ℂ} {z : ℂ} (hp : 0 < p)
    (h : ∀ k, ¬ p ∣ k → f k = 0) :
    HasSum f z ↔ HasSum (fun n => f (p*n)) z := by
  have hin : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ hn => Nat.eq_of_mul_eq_mul_left hp hn
  exact (hin.hasSum_iff fun k hk => h k (fun ⟨l,hl⟩ => hk ⟨l,hl.symm⟩)).symm

lemma orbit_sum (ha : Coeff a C) (hk : 0 < κ) (x : ZMod (p^n)) :
    HasSum (fun j => (p : ℂ) * pad a (p*j) * phase κ x ^ j)
      (∑ y : ZMod p, piece a κ (up x y)) := by
  let f (j : ℕ) := ∑ y : ZMod p, amp a κ (up x y) j
  have hs : HasSum f (∑ y : ZMod p, piece a κ (up x y)) :=
    hasSum_sum (fun i _ => amp_sum ha hk (up x i))
  have hf (j : ℕ) (hj : ¬ p ∣ j) : f j = 0 := by
    simp only [f, amp, mul_pow, ← Finset.mul_sum, fail_out x hj, mul_zero]
  apply ((thin (Fact.out : p.Prime).pos hf).mp hs).congr_fun
  intro j
  change _ = ∑ y : ZMod p, pad a (p*j) * phase κ (up x y)^(p*j)
  simp only [pow_mul, phase_step, down_up, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_assoc]

def Hecke (p : ℕ) (A : ℤ) (a : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, (p : ℂ) * pad a (p*k) =
    (A : ℂ) * pad a k - if p ∣ k then pad a (k/p) else 0

variable {A : ℤ}

lemma down_sum (ha : Coeff a C) (hk : 0 < κ) (x : ZMod (p^(n+1))) :
    HasSum (fun j => (if p ∣ j then pad a (j/p) else 0) * phase κ x ^ j)
      (piece a κ (down p n x)) := by
  have hp := (Fact.out : p.Prime).pos
  rw [thin hp (fun j hj => by simp [hj])]
  apply (amp_sum ha hk (down p n x)).congr_fun
  intro j
  rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left j hp, pow_mul, phase_step]
  rfl

lemma distribution (ha : Coeff a C) (hk : 0 < κ) (hh : Hecke p A a)
    (x : ZMod (p^(n+1))) : ∑ y : ZMod p, piece a κ (up x y) =
      (A : ℂ) * piece a κ x - piece a κ (down p n x) := by
  apply (orbit_sum ha hk x).unique
  apply (((amp_sum ha hk x).mul_left (A : ℂ)).sub (down_sum ha hk x)).congr_fun
  intro j
  rw [hh j, sub_mul, mul_assoc]
  rfl

lemma up_unit {x : ZMod (p^(n+1))} (hx : IsUnit x) (i : ZMod p) :
    IsUnit (up x i) := by
  have hx' := hx
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (Nat.succ_pos _)] at hx'
  rw [up, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
  rw [show p^(n+1)*i.val = p*(p^n*i.val) by rw [pow_succ', mul_assoc],
    Nat.coprime_add_mul_left_left]
  exact hx'

def inversePoint (N : ℕ) (x : ZMod (p^n)) := fricke N (p^n) * x⁻¹

lemma corrected {x : ZMod (p^n)} (hx : IsUnit x) (hN : ¬ p ∣ N) :
    (-(N : ZMod (p^n))) * x * inversePoint N x = 1 := by
  unfold inversePoint fricke
  rw [mul_mul_mul_comm, ZMod.mul_inv_of_unit _ (fr_unit hN _), ZMod.mul_inv_of_unit _ hx,
    one_mul]

lemma inverse_down {x : ZMod (p^(n+1))} (hx : IsUnit x) (hN : ¬ p ∣ N) :
    down p n (inversePoint N x) = inversePoint N (down p n x) := by
  apply ((fr_unit hN n).mul (hx.map (down p n))).mul_left_cancel
  rw [corrected (hx.map (down p n)) hN]
  have h := congrArg (down p n) (corrected hx hN)
  rwa [map_mul, map_mul, map_neg, map_natCast, map_one] at h

lemma inverse_inj {x y : ZMod (p^n)} (hx : IsUnit x) (hy : IsUnit y) (hN : ¬ p ∣ N)
    (h : inversePoint N x = inversePoint N y) : x = y := by
  have h' := corrected hx hN
  rw [h, mul_assoc] at h'
  apply (fr_unit hN n).mul_left_cancel
  apply ((norm_inv (fr_unit hN n)).mul (norm_inv hy)).mul_right_cancel
  change _ * inversePoint N y = _ * inversePoint N y
  rw [corrected hy hN, mul_assoc]
  exact h'

lemma raw_trace (ha : Coeff a C) (hk : 0 < κ) (hh : Hecke p A a)
    (hN : ¬ p ∣ N) (x : ZMod (p^(n+1))) (hx : IsUnit x) :
    ∑ y : ZMod p, raw a κ w (fricke N _) (up x y) =
      (A : ℂ) * raw a κ w (fricke N _) x - raw a κ w (fricke N _) (down p n x) := by
  let f := fun i => inversePoint N (up x i)
  have hf : Function.Injective f := by
    intro i j he
    exact up_right x (inverse_inj (up_unit hx i) (up_unit hx j) hN he)
  have hl (i : ZMod p) : down p (n+1) (f i) = inversePoint N x := by
    unfold f
    rw [inverse_down (up_unit hx i) hN, down_up]
  change ∑ y : ZMod p, (piece a κ (up x y)+w*piece a κ (f y)) =
    (A : ℂ) * (piece a κ x + w*piece a κ (inversePoint N x)) -
      (piece a κ (down p n x) + w*piece a κ (inversePoint N (down p n x)))
  rw [sum_add_distrib, ← Finset.mul_sum, spread (inversePoint N x) f hf hl (piece a κ),
    distribution ha hk hh, distribution ha hk hh, inverse_down hx hN]
  ring

lemma chart_down (H : Chart p c g) (x : ZMod (p^(n+1))) :
    down p (c+n) (coord g c x) = coord g c (down p n x) := by
  rw [down_val x]
  exact H.lower (Nat.le_succ n) x

theorem signed_trace (ha : Coeff a C) (hk : 0 < κ) (hh : Hecke p A a)
    (hN : ¬ p ∣ N) (H : Chart p c g) (x : ZMod (p^(n+1))) :
    ∑ y : ZMod p, baseValues a κ w e N g c (up x y) =
      (A : ℂ) * baseValues a κ w e N g c x - baseValues a κ w e N g c (down p n x) := by
  let f := fun i => coord g c (up x i)
  have hf : Function.Injective f := (H.inj _).comp (up_right x)
  have hd (i : ZMod p) : down p (c+(n+1)) (f i) = coord g c x := by
    unfold f
    rw [chart_down H, down_up]
  have hf' : Function.Injective (fun i => -f i) := neg_injective.comp hf
  have hd' (i : ZMod p) : down p (c+(n+1)) (-f i) = -coord g c x := by rw [map_neg,hd]
  let F (k : ℕ) (y : ZMod (p^k)) := raw a κ w (fricke N _) y
  change ∑ i : ZMod p, (F _ (f i) + e * F _ (-f i)) =
    (A : ℂ) * (F _ (coord g c x) + e * F _ (-coord g c x)) -
      (F _ (coord g c (down p n x)) + e * F _ (-coord g c (down p n x)))
  erw [sum_add_distrib, ← Finset.mul_sum, spread _ _ hf hd (F _), spread _ _ hf' hd' (F _)]
  unfold F
  erw [raw_trace ha hk hh hN _ (H.unit x), raw_trace ha hk hh hN _ (H.unit x).neg,
    map_neg, chart_down H]
  ring!

open SignedReciprocity PowerSeries
open scoped PowerSeries.WithPiTopology
variable {R : Type*} [CommRing R]

def groupElement (b : ZMod (p^n) → R) : R⟦X⟧ :=
  ∑ x, PowerSeries.C (b x) * (1+X) ^ x.val

lemma expand (b : ZMod (p^(n+1)) → R) :
    groupElement b =
      ∑ x : ZMod (p^n), ∑ y : ZMod p, PowerSeries.C (b (up x y)) *
        (1+X)^(x.val+p^n*y.val) := by
  unfold groupElement
  rw [← Fintype.sum_bijective _ (splitDigits p n) (fun z => PowerSeries.C (b (up z.1 z.2)) *
      (1+X)^(z.1.val+p^n*z.2.val)) _ (fun z => by rw [up_val])]
  rw [Fintype.sum_prod_type]

lemma project (b : ZMod (p^(n+1)) → R) :
    omega p n ∣ groupElement b - groupElement (fun x : ZMod (p^n) => ∑ y, b (up x y)) := by
  rw [expand b]
  simp only [groupElement, map_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro x _
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun y _ => ?_
  rw [pow_add, pow_mul, ← mul_assoc, ← mul_sub_one]
  apply dvd_mul_of_dvd_right
  rw [omega]
  exact sub_one_dvd_pow_sub_one _ _

lemma zsum {S : Type*} [AddCommMonoid S] (f : ℕ → S) :
    ∑ i : ZMod p, f i.val = ∑ i ∈ range p, f i := by
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
  intro k hk
  exact ⟨↑k,mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hk)⟩

lemma transfer (b : ZMod (p^n) → R) :
    groupElement (fun x : ZMod (p^(n+1)) => b (down p n x)) =
      geom p (p^n) * groupElement b := by
  rw [expand]
  unfold groupElement
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [down_up, pow_add, ← mul_assoc]
  rw [← Finset.mul_sum, geom, zsum (fun i => (1+X : R⟦X⟧)^(p^n*i))]
  ring

def Distribution (p : ℕ) [Fact p.Prime] (t : R) (b : ∀ n : ℕ, ZMod (p^n) → R) :=
  ∀ n (x : ZMod (p^(n+1))), ∑ y, b (n+2) (up x y) =
      t * b (n+1) x - b n (down p n x)

theorem to_queue {t : R} {b : ∀ n : ℕ, ZMod (p^n) → R} (h : Distribution p t b) :
    Queue p t (fun n => groupElement (b n)) := by
  intro n
  have hh := project (b (n+2))
  have h1 : groupElement (fun x : ZMod (p^(n+1)) => ∑ y, b (n+2) (up x y)) =
      PowerSeries.C t * groupElement (b (n+1)) - geom p (p^n)*groupElement (b n) := by
    rw [← transfer]
    simp only [groupElement, h n, map_sub, map_mul, sub_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, mul_assoc]
  rwa [h1] at hh

variable {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]}
  {b : ∀ n : ℕ, ZMod (p^n) → ℤ_[p]}

lemma include_inj (p : ℕ) [Fact p.Prime] : Function.Injective (includeZ p) := by
  intro x y h
  exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)

end HeckeTrace

open Finset ZMod SplitSymbol FrickeInterpolation FrickeForms HeckeTrace
open Real UpperHalfPlane CongruenceSubgroup
open scoped UpperHalfPlane MatrixGroups
namespace SymbolPeriods
variable {p n N c g m : ℕ} [NeZero N] {a : ℕ → ℂ} {C κ : ℝ} {w e : ℂ}

def tau : ℂ := 2 * π * Complex.I
def q (z : ℂ) := Function.Periodic.qParam 1 z
def piece (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := a n * q z^(n+1)
def higher (a : ℕ → ℂ) (n : ℕ) (z : ℂ) := tau * ((n : ℂ)+1) * piece a n z
def primitive (a : ℕ → ℂ) (z : ℂ) := ∑' n, piece a n z

lemma piece_deriv (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (piece a n) (higher a n z) z := by
  have hd : HasDerivAt q (q z * tau) z := by
    unfold q Function.Periodic.qParam
    simp only [Complex.ofReal_one, div_one]
    simpa only [tau, mul_one] using
      (((hasDerivAt_id' z).const_mul tau).cexp)
  convert (hd.pow (n+1)).const_mul (a n) using 1
  · rfl
  simp [higher,piece,pow_succ]
  ring

lemma piece_sum (ha : Coeff a C) (z : ℍ) : Summable fun n => piece a n z := by
  have ht := Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  apply Summable.of_norm_bounded (g := fun n => C*‖q z‖^n)
    ((summable_geometric_of_lt_one (norm_nonneg _) ht).mul_left C)
  intro n
  rw [piece,norm_mul,norm_pow]
  exact mul_le_mul (ha.low n)
    (pow_le_pow_of_le_one (norm_nonneg _) ht.le (Nat.le_succ n)) (by positivity) ha.pos.le

lemma majorant (ha : Coeff a C) (z : ℍ) :
    HasDerivAt (primitive a) (∑' n, higher a n z) (z : ℂ) := by
  let r := Real.exp (-2*π*(z.im/2))
  let S : Set ℂ := {u | z.im / 2 < u.im}
  have hr : 0 < r := Real.exp_pos _
  have hz : 0 < z.im := z.im_pos
  have ht : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by have := pi_pos; nlinarith) (by positivity)
  have hs : Summable (fun n : ℕ => ‖tau‖*C * ((↑(n+1 : ℕ) : ℝ) * r^(n+1))) := by
    have hm := summable_pow_mul_geometric_of_norm_lt_one 1 ht
    simp only [pow_one] at hm
    exact ((summable_nat_add_iff 1).2 hm).mul_left _
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ S := convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear _
  have he : (z : ℂ) ∈ S := by change z.im / 2 < z.im; linarith
  apply hasDerivAt_tsum_of_isPreconnected (g := piece a) (g' := higher a) hs hS
    hc.isPreconnected (fun n u _ => piece_deriv _ _ _) _ he (piece_sum ha z) he
  intro n u hu
  change z.im/2 < u.im at hu
  have h1 : ‖q u‖ ≤ r := by
    rw [q, Function.Periodic.norm_qParam, div_one, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hu.le (by have := pi_pos; nlinarith)
  have h2 : ‖(n : ℂ)+1‖ = (↑(n+1 : ℕ) : ℝ) := by
    simpa using Complex.norm_natCast (n+1)
  simp only [higher, piece, norm_mul, norm_pow, h2]
  rw [mul_mul_mul_comm ‖tau‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha.low n) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 _) (by positivity))
    (by positivity) (mul_nonneg (norm_nonneg _) ha.pos.le)

lemma primitive_deriv (f : S2 N) (ha : Coeff (coeffs f) C) (z : ℍ) :
    HasDerivAt (primitive (coeffs f)) (tau * f z) (z : ℂ) := by
  have h : HasSum (fun n => higher (coeffs f) n z) (tau * f z) := by
    apply ((fourier f z).mul_left tau).congr_fun
    intro n
    simp only [higher,piece,q,mul_assoc]
  rw [← h.tsum_eq]
  exact majorant ha z

def origin : ℍ := ⟨Complex.I, by simp⟩

lemma constant (F : ℂ → ℂ) (hd : ∀ z : ℍ, HasDerivAt F 0 (z : ℂ))
    (z : ℍ) : F z = F origin := by
  have hc : Convex ℝ upperHalfPlaneSet := convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0
  exact isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun x hx => (hd ⟨x,hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd ⟨x,hx⟩).deriv) z.im_pos origin.im_pos

lemma fricke_const {f : S2 N} (hf : Fricke f w) (ha : Coeff (coeffs f) C) (z : ℍ) :
    primitive (coeffs f) (W N z) + w * primitive (coeffs f) z =
    primitive (coeffs f) (W N origin) + w * primitive (coeffs f) origin := by
  let g (x : ℂ) := -1 / ((N : ℂ)*x)
  apply constant (fun x => primitive (coeffs f) (g x) + w * primitive (coeffs f) x) _ z
  intro u
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h0 := u.ne_zero
  have hg : HasDerivAt g (1 / ((N : ℂ)*(u : ℂ)^2)) (u : ℂ) := by
    have h := (hasDerivAt_const (u : ℂ) (-1 : ℂ)).div
      ((hasDerivAt_id' (u : ℂ)).const_mul (N : ℂ)) (mul_ne_zero hn h0)
    convert h using 1
    simp only [zero_mul, neg_mul, one_mul, mul_one, zero_sub, neg_neg]
    field_simp
  have h1 : HasDerivAt (primitive (coeffs f)) (tau * f (W N u)) (g u) :=
    primitive_deriv f ha (W N u)
  have hd := (h1.comp _ hg).add ((primitive_deriv f ha u).const_mul w)
  rw [hf u] at hd
  convert hd using 1
  · rfl
  field_simp
  ring

def period (f : S2 N) (γ : Gamma0 N) :=
  primitive (coeffs f) (γ.val • origin : ℍ) - primitive (coeffs f) origin

lemma constant_period (f : S2 N) (ha : Coeff (coeffs f) C) (γ : Gamma0 N) (z : ℍ) :
    primitive (coeffs f) (γ.val • z : ℍ) - primitive (coeffs f) z = period f γ := by
  let M : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ.val
  let g (x : ℂ) := ((M • ofComplex x : ℍ) : ℂ)
  have hg (u : ℍ) : g u = (γ.val • u : ℍ) := by
    unfold g
    rw [ofComplex_apply]
    rfl
  have hdet : M.val.det = 1 := congrArg Units.val (Matrix.SpecialLinearGroup.det_mapGL γ.val)
  have hd (u : ℍ) : HasDerivAt (fun x => primitive (coeffs f) (g x) -
      primitive (coeffs f) x) 0 (u : ℂ) := by
    have d0 : HasDerivAt g ((M.val.det : ℂ)/denom M u^2) (u : ℂ) :=
      (hasStrictDerivAt_smul (g := M) (by rw [hdet]; norm_num) u).hasDerivAt
    have d1 : HasDerivAt (primitive (coeffs f)) (tau * f (γ.val • u)) (g u) := by
      rw [hg]
      exact primitive_deriv _ ha _
    have d2 := (d1.comp _ d0).sub (primitive_deriv f ha u)
    have h := SlashInvariantForm.slash_action_eqn_SL'' f γ.property u
    have he : f (γ.val • u) = denom M u ^ 2 * f u := by
      rw [h]
      exact congrArg (fun t : ℂ => t * f u) (zpow_ofNat (denom M u) 2)
    rw [hdet, Complex.ofReal_one, he] at d2
    have hu := denom_ne_zero M u
    convert d2 using 1
    · rfl
    field_simp
    ring
  simpa only [hg, period] using constant _ hd z

lemma period_mul (f : S2 N) (ha : Coeff (coeffs f) C) (γ δ : Gamma0 N) :
    period f (γ * δ) = period f γ + period f δ := by
  rw [← constant_period f ha γ (δ.val • origin)]
  unfold period
  rw [Subgroup.coe_mul, mul_smul]
  ring

lemma finite_generators (N : ℕ) [NeZero N] :
    ∃ S : Set (Gamma0 N), Subgroup.closure S = ⊤ ∧ S.Finite := by
  let _ : Group.FG SL(2,ℤ) := Group.fg_iff.mpr
    ⟨_, SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton _).insert _⟩
  exact Group.fg_iff.mp (inferInstance : Group.FG (Gamma0 N))

lemma period_span (f : S2 N) (ha : Coeff (coeffs f) C) (b : ℂ) :
    ∃ S : Set ℂ, S.Finite ∧ b ∈ Submodule.span ℤ S ∧
    ∀ γ : Gamma0 N, period f γ ∈ Submodule.span ℤ S := by
  obtain ⟨A,h,hA⟩ := finite_generators N
  let S := insert b (period f '' A)
  refine ⟨S,(hA.image _).insert _,Submodule.subset_span (Set.mem_insert _ _),?_⟩
  intro γ
  have hγ : γ ∈ Subgroup.closure A := h.symm ▸ Subgroup.mem_top γ
  have h1 : period f 1 = 0 := by simp [period]
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨_,hg,rfl⟩)
  | one => rw [h1]; exact Submodule.zero_mem _
  | mul g k _ _ hg hk => rw [period_mul _ ha]; exact Submodule.add_mem _ hg hk
  | inv g _ hg =>
    have ht := period_mul f ha g⁻¹ g
    rw [inv_mul_cancel,h1] at ht
    rw [eq_neg_of_add_eq_zero_left ht.symm]
    exact Submodule.neg_mem _ hg

variable [NeZero m]

lemma at_spot (a : ℕ → ℂ) (u : ZMod m) {x : ℝ} (hx : 0 < x) :
    primitive a (spot u x hx) = expansion a (Real.exp (-x)) u := by
  unfold primitive expansion
  congr 1
  funext n
  have he : ((n : ZMod m)+1)*u = (n+1 : ℕ) • u := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [piece, q, spot_q, he, AddChar.map_nsmul_eq_pow, mul_pow, mul_assoc]

def offset (f : S2 N) (w : ℂ) :=
  primitive (coeffs f) (W N origin) + w * primitive (coeffs f) origin

lemma representative {f : S2 N} (hf : Fricke f w) (ha : Coeff (coeffs f) C)
    (hN : IsUnit (-(N : ZMod m))) {u : ZMod m} (hu : IsUnit u) :
    ∃ γ : Gamma0 N, raw (coeffs f) (kappa N) w (fricke N m) u =
       period f γ + offset f w := by
  let v := fricke N m * u⁻¹
  have hv : -(N : ZMod m) * u * v = 1 := by
    unfold v fricke
    rw [mul_mul_mul_comm, ZMod.mul_inv_of_unit _ hN, ZMod.mul_inv_of_unit _ hu, one_mul]
  obtain ⟨d,hd⟩ := lift_matrix hv
  have hm := NeZero.pos m
  have hk := kappa_pos N
  let x := kappa N/m
  have hx : 0 < x := by unfold x; positivity
  let y := x
  have hy : 0 < y := hx
  let z := spot v y hy
  have hxy : (N : ℂ)*(m : ℂ)^2*x*y = (2*(π : ℂ))^2 := by
    have h0 := normalise (m := m) (N := N) hx
    rw [show (kappa N / m)^2/x = y by change x^2 / x = x; field_simp] at h0
    exact_mod_cast h0
  have hcoef : (m : ℂ)*d = 1+(N : ℂ)*u.val*v.val := by exact_mod_cast hd
  have hZ : (z : ℂ) = (v.val : ℂ)/m + Complex.I*((y : ℂ)/(2*π)) := rfl
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have ht : 2*(π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  obtain ⟨h1,h2⟩ := geometry (w := w) (r := (W N z : ℂ)) (P := f z)
    hn hm' ht hx' z.ne_zero rfl hcoef hxy hZ
  have hγ : change N m u.val v.val d hd • W N z = spot u x hx := by
    apply UpperHalfPlane.ext
    rw [frac]
    exact h1
  let γ : Gamma0 N := ⟨change N m u.val v.val d hd, change_mem hd⟩
  refine ⟨γ, ?_⟩
  rw [← constant_period f ha γ (W N z), offset, ← fricke_const hf ha z]
  change _ = primitive _ (change N m u.val v.val d hd • W N z : ℍ) - _ + _
  rw [hγ, at_spot, ← add_assoc, sub_add_cancel]
  unfold z
  rw [at_spot]
  rfl

theorem finite_span [Fact p.Prime] {f : S2 N} (hf : Fricke f w)
    (ha : Coeff (coeffs f) C) (he : Sign e) (hN : ¬ p ∣ N) (H : Chart p c g) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ n, ∀ x : ZMod (p^n),
      baseValues (coeffs f) (kappa N) w e N g c x ∈ Submodule.span ℤ S := by
  obtain ⟨S,hS,hb,hP⟩ := period_span f ha (offset f w)
  refine ⟨S,hS,?_⟩
  intro n x
  have h (u : ZMod (p^(c+n))) (hu : IsUnit u) :
      raw (coeffs f) (kappa N) w (fricke N _) u ∈ Submodule.span ℤ S := by
    obtain ⟨γ,hγ⟩ := representative hf ha (fr_unit hN _) hu
    rw [hγ]
    exact Submodule.add_mem _ (hP _) hb
  unfold baseValues values parity
  apply Submodule.add_mem _ (h _ (H.unit x))
  rcases he with rfl|rfl
  · rw [one_mul]
    exact h _ (H.unit x).neg
  rw [neg_one_mul]
  exact Submodule.neg_mem _ (h _ (H.unit x).neg)

end SymbolPeriods

open PowerSeries SignedReciprocity
open scoped PowerSeries.WithPiTopology
namespace BoundedKernel
variable {p n : ℕ} [Fact p.Prime]
abbrev O (p : ℕ) [Fact p.Prime] := (NormedField.valuation (K := ℂ_[p])).valuationSubring
def inc (p : ℕ) [Fact p.Prime] : O p →+* ℂ_[p] := (O p).subtype

lemma inc_inj (p : ℕ) [Fact p.Prime] : Function.Injective (inc p) :=
  fun _ _ h => Subtype.ext h

lemma inc_bound (b : O p) : ‖inc p b‖ ≤ 1 := b.property

def ofZ (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* O p :=
  (includeZ p).codRestrict (O p) (fun x => norm_include x)

lemma sep (p : ℕ) [Fact p.Prime] (y : O p)
    (hy : ∀ d : ℕ, (p : O p)^d ∣ y) : y = 0 := by
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  apply inc_inj p
  rw [map_zero, ← norm_le_zero_iff]
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp)
  intro d
  obtain ⟨z,hz⟩ := hy d
  rw [hz,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (inc_bound z)

def termO (z : ℂ_[p]) (f : (O p)⟦X⟧) (n : ℕ) :=
  inc p (coeff n f) * (z-1)^n

def valueO (z : ℂ_[p]) (f : (O p)⟦X⟧) := ∑' n, termO z f n

lemma summable_termO {z : ℂ_[p]} (hz : ‖z-1‖ < 1) (f : (O p)⟦X⟧) :
    Summable (fun n ↦ ‖termO z f n‖) := by
  apply Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _)
    _ (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro n
  rw [termO,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (inc_bound _)

lemma value_CO (z : ℂ_[p]) (b : O p) : valueO z (C b) = inc p b := by
  unfold valueO
  rw [tsum_eq_single 0]
  · simp [termO]
  · intro n hn
    simp [termO,coeff_C,hn]

lemma value_XO (z : ℂ_[p]) : valueO z X = z-1 := by
  unfold valueO
  rw [tsum_eq_single 1]
  · simp [termO]
  · intro n hn
    simp [termO,coeff_X,hn]

lemma value_mulO {z : ℂ_[p]} (hz : ‖z-1‖ < 1) (f g : (O p)⟦X⟧) :
    valueO z (f*g) = valueO z f * valueO z g := by
  unfold valueO
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_termO hz f) (summable_termO hz g)]
  apply tsum_congr
  intro n
  rw [termO,coeff_mul,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [map_mul,termO,termO,← Finset.mem_antidiagonal.mp hij,pow_add]
  ring

def evaluateO (z : ℂ_[p]) (hz : ‖z-1‖ < 1) : (O p)⟦X⟧ →+* ℂ_[p] where
  toFun := valueO z
  map_one' := by simpa using value_CO z 1
  map_zero' := by simpa using value_CO z 0
  map_mul' := value_mulO hz
  map_add' f g := by
    unfold valueO
    rw [← (summable_termO hz f).of_norm.tsum_add (summable_termO hz g).of_norm]
    apply tsum_congr
    intro n
    simp [termO,add_mul]

lemma eval_CO {z : ℂ_[p]} (hz : ‖z-1‖ < 1) (b : O p) :
    evaluateO z hz (C b) = inc p b := value_CO _ _

lemma eval_XO {z : ℂ_[p]} (hz : ‖z-1‖ < 1) :
    evaluateO z hz X = z-1 := value_XO _

lemma eval_xO {z : ℂ_[p]} (hz : ‖z-1‖ < 1) :
    evaluateO z hz (1+X) = z := by
  rw [map_add,map_one,eval_XO]
  ring

lemma eval_boundO {z : ℂ_[p]} (hz : ‖z-1‖ < 1) (f : (O p)⟦X⟧) :
    ‖evaluateO z hz f‖ ≤ (1 - ‖z-1‖)⁻¹ := by
  refine (norm_tsum_le_tsum_norm (summable_termO hz f)).trans ?_
  have hg := summable_geometric_of_lt_one (norm_nonneg _) hz
  rw [← tsum_geometric_of_lt_one (norm_nonneg _) hz]
  apply (summable_termO hz f).tsum_le_tsum _ hg
  intro n
  rw [termO,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (inc_bound _)

lemma eval_revO {z : ℂ_[p]} {m : ℕ} (hz : z^(p^m) = 1) (f : (O p)⟦X⟧) :
    valueO z (rev f) = valueO z⁻¹ f := by
  have hn : z ≠ 0 := fun e ↦ by
    rw [e,zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)] at hz
    exact zero_ne_one hz
  have hi : (z⁻¹)^(p^m) = 1 := by rw [inv_pow,hz,inv_one]
  have hs := root_small hz
  have ht := root_small hi
  have hx : evaluateO z hs (rev X) = z⁻¹ - 1 := by
    have he := congrArg (evaluateO z hs) (rev_x (R := O p))
    rw [map_mul,eval_xO,map_one,map_add,map_one,map_add,map_one] at he
    apply mul_left_cancel₀ hn
    rw [mul_sub,mul_inv_cancel₀ hn]
    linear_combination he
  let d (g : (O p)⟦X⟧) := evaluateO z hs (rev g) - evaluateO z⁻¹ ht g
  have step (k : ℕ) (g : (O p)⟦X⟧) : ∃ h, d g = (z⁻¹-1)^k * d h := by
    induction k generalizing g with
    | zero => exact ⟨g,by simp⟩
    | succ k ih =>
      obtain ⟨h,hh⟩ := X_dvd_iff.mpr
        (show constantCoeff (g - C (constantCoeff g)) = 0 by simp)
      have e := sub_eq_iff_eq_add.mp hh
      generalize hc : constantCoeff g = c at e
      obtain ⟨l,hl⟩ := ih h
      refine ⟨l, ?_⟩
      rw [pow_succ', mul_assoc, ← hl, e]
      simp only [d,map_add,map_mul,revC,eval_CO, hx,eval_XO]
      ring
  have hd : ‖d f‖ ≤ 0 := by
    let M := (1-‖z-1‖)⁻¹ + (1-‖z⁻¹-1‖)⁻¹
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).mul_const M
    rw [zero_mul] at hlim
    apply ge_of_tendsto' hlim
    intro i
    obtain ⟨h,he⟩ := step i f
    rw [he,norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add (eval_boundO hs _) (eval_boundO ht _))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)

lemma eval_geomO {z : ℂ_[p]} {n : ℕ} (hz : IsPrimitiveRoot z (p^(n+1))) :
    evaluateO z (root_small hz.pow_eq_one) (geom p (p^n)) = 0 := by
  have he := congrArg (evaluateO z (root_small hz.pow_eq_one))
    (omega_step (R := O p) p n)
  rw [map_mul,omega,omega,map_sub,map_sub,map_pow,map_pow,eval_xO,map_one,
    hz.pow_eq_one,sub_self] at he
  have hp := (Fact.out : p.Prime)
  have hn := hz.pow_ne_one_of_pos_of_lt (pow_ne_zero n hp.ne_zero)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n))
  exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hn)

lemma eval_integral {z : ℂ_[p]} (hz : ‖z-1‖ < 1) (f : (O p)⟦X⟧) :
    ‖evaluateO z hz f‖ ≤ 1 := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [termO,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (inc_bound _)).trans
    (pow_le_one₀ (norm_nonneg _) hz.le)

def tail (f : (O p)⟦X⟧) (n : ℕ) : (O p)⟦X⟧ :=
  PowerSeries.mk (fun j => coeff (n+j) f)

lemma tail_eq (f : (O p)⟦X⟧) (n : ℕ) :
    tail f n = C (coeff n f) + X * tail f (n+1) := by
  ext j
  cases j with
  | zero => simp [tail]
  | succ j =>
    rw [map_add, coeff_succ_X_mul,tail,tail,coeff_mk,coeff_mk]
    simp [show n + 1 + j = n + (j + 1) by omega]

lemma linear_dvd (z : O p) (hz : ‖inc p z - 1‖ < 1) (f : (O p)⟦X⟧)
    (he : evaluateO (inc p z) hz f = 0) : 1 + X - C z ∣ f := by
  let b (n : ℕ) : O p := ⟨_, eval_integral hz (tail f n)⟩
  have hb (n : ℕ) : b n = coeff n f + (z-1)*b (n+1) := by
    apply inc_inj p
    rw [map_add,map_mul,map_sub,map_one]
    change evaluateO _ hz (tail f n) = inc p _ + _ * evaluateO _ hz (tail f (n+1))
    rw [tail_eq,map_add,eval_CO,map_mul,eval_XO]
  have h0 : b 0 = 0 := by
    apply inc_inj p
    rw [map_zero]
    change evaluateO _ hz (tail f 0) = 0
    rwa [show tail f 0 = f by ext; simp [tail]]
  refine ⟨PowerSeries.mk (fun n => b (n+1)), ?_⟩
  rw [show 1 + X - C z = X - C (z-1) by rw [map_sub,map_one]; ring, sub_mul]
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_C_mul,coeff_mk]
  have h := hb n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply (X * _), map_mul, constantCoeff_X, zero_mul]
    rw [h0] at h
    linear_combination -h
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mk]
    linear_combination -h

lemma all_factors (S : Finset (O p))
    (hS : ∀ z ∈ S, ‖inc p z - 1‖ < 1) (f : (O p)⟦X⟧)
    (h : ∀ z, ∀ hz : z ∈ S, evaluateO (inc p z) (hS z hz) f = 0) :
    ∏ z ∈ S, (1 + X - C z) ∣ f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert z S hz ih =>
    have hz' := Finset.mem_insert_self z S
    obtain ⟨b,rfl⟩ := linear_dvd z (hS z hz') f (h z hz')
    rw [Finset.prod_insert hz]
    refine mul_dvd_mul_left _ (ih (fun y hy => hS y (Finset.mem_insert_of_mem hy)) b ?_)
    intro y hy
    have hn : inc p y ≠ inc p z := fun e => hz (inc_inj p e ▸ hy)
    have he := h y (Finset.mem_insert_of_mem hy)
    rw [map_mul,map_sub,eval_xO,eval_CO] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

lemma roots_product {z : O p} (hz : IsPrimitiveRoot z (p^n)) :
    omega (R := O p) p n =
      ∏ y ∈ Polynomial.nthRootsFinset (p^n) (1 : O p), (1 + X - C y) := by
  let φ := Polynomial.eval₂RingHom (C (R := O p)) (1+X)
  have hx : φ Polynomial.X = 1 + X := by simp [φ]
  have hc (w : O p) : φ (Polynomial.C w) = C w := by simp [φ]
  have h := congrArg φ (Polynomial.X_pow_sub_one_eq_prod (pow_pos (Fact.out : p.Prime).pos n) hz)
  simpa only [omega,map_sub,map_pow,map_one,map_prod,hx,hc] using h

lemma factor {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p^n))
    (f : (O p)⟦X⟧) (h : ∀ y : ℂ_[p], ∀ hy : y^(p^n) = 1,
      y ≠ 1 → evaluateO y (root_small hy) f = 0) :
    geom (p^n) 1 ∣ f := by
  have hp := (Fact.out : Nat.Prime p)
  have hpos := pow_pos hp.pos n
  have hnorm : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hpos.ne').mp
    rw [← norm_pow,hz.pow_eq_one,norm_one,one_pow]
  let u : O p := ⟨z,hnorm.le⟩
  have hu : IsPrimitiveRoot u (p^n) :=
    IsPrimitiveRoot.of_map_of_injective (f := inc p) hz (inc_inj p)
  let S := Polynomial.nthRootsFinset (p^n) (1 : O p)
  have hs (y : O p) (hy : y ∈ S) : (inc p y)^(p^n) = 1 := by
    rw [← map_pow,(Polynomial.mem_nthRootsFinset hpos 1).mp hy, map_one]
  apply geom_cancel (Nat.cast_ne_zero.mpr hp.ne_zero)
  have ht : omega p n ∣ X*f := by
    rw [roots_product hu]
    apply all_factors S (fun y hy => root_small (hs y hy))
    intro y hy
    rw [map_mul, eval_XO]
    by_cases he : inc p y = 1
    · exact mul_eq_zero_of_left (sub_eq_zero.mpr he) _
    exact mul_eq_zero_of_right _ (h _ (hs y hy) he)
  rw [omega_geom] at ht
  exact dvd_of_mul_left_dvd ht

def row (p : ℕ) [Fact p.Prime] (a : O p) (V : (O p)⟦X⟧ × (O p)⟦X⟧) (n : ℕ) :=
  -(walk p a V n).2

variable {a : O p} {V U : (O p)⟦X⟧ × (O p)⟦X⟧} {u : (O p)⟦X⟧}

lemma row_step (n : ℕ) :
    row p a V (n+2) = C a * row p a V (n+1) - geom p (p^n) * row p a V n := by
  simp only [row, walk]
  ring

lemma row_sub (n : ℕ) :
    row p a (V-U) n = row p a V n - row p a U n := by
  rw [row, walk_sub]
  simp [row]
  ring

lemma eval_top {z : ℂ_[p]} (hz : z^(p^n) = 1) :
    evaluateO z (root_small hz) (geom p (p^n)) = p := by
  rw [geom,map_sum]
  simp [map_pow, eval_xO, pow_mul, hz]

lemma propagate {z : ℂ_[p]} {m : ℕ} (hz : IsPrimitiveRoot z (p^(m+1)))
    (h : evaluateO z (root_small hz.pow_eq_one)
      (row p a V (m+1) - u * rev (row p a V (m+1))) = 0)
    {n : ℕ} (hn : m+1 ≤ n) :
    evaluateO z (root_small hz.pow_eq_one) (row p a V n - u * rev (row p a V n)) = 0 := by
  have hi := hz.inv
  let E := evaluateO z (root_small hz.pow_eq_one)
  let D := evaluateO z⁻¹ (root_small hi.pow_eq_one)
  let L (i : ℕ) := E (row p a V i) - E u * D (row p a V i)
  have hL (i : ℕ) : E (row p a V i - u * rev (row p a V i)) = L i := by
    rw [map_sub,map_mul]
    exact congrArg (fun t => E (row p a V i) - E u * t)
      (eval_revO hz.pow_eq_one (row p a V i))
  have h₁ := (hL _).symm.trans h
  have h₂ : L (m+2) = 0 := by
    apply Eq.trans _ (show inc p a * L (m+1) = 0 by rw [h₁,mul_zero])
    simp only [L,E,D,row_step,map_sub,map_mul,eval_CO,eval_geomO hz,eval_geomO hi]
    ring
  have step (i : ℕ) (hi' : m+1 ≤ i) : L (i+2) = inc p a * L (i+1) - p * L i := by
    have hpow : z^(p^i) = 1 := by
      obtain ⟨b,hb⟩ := pow_dvd_pow p hi'
      rw [hb,pow_mul,hz.pow_eq_one,one_pow]
    have hpow' : z⁻¹^(p^i) = 1 := by rw [inv_pow,hpow,inv_one]
    simp only [L,E,D,row_step,map_sub,map_mul,eval_CO,eval_top hpow,eval_top hpow']
    ring
  suffices h0 : L n = 0 ∧ L (n+1) = 0 from (hL _).trans h0.1
  induction n, hn using Nat.le_induction with
  | base => exact ⟨h₁,h₂⟩
  | succ i hi' ih => exact ⟨ih.2, by rw [step i hi',ih.1,ih.2]; ring⟩

def Reflection (p : ℕ) [Fact p.Prime] (a : O p) (u : (O p)⟦X⟧)
    (V : (O p)⟦X⟧ × (O p)⟦X⟧) : Prop :=
  ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p^(m+1)),
    evaluateO z (root_small hz.pow_eq_one) (row p a V (m+1) - u * rev (row p a V (m+1))) = 0

theorem reflect_system (h : Reflection p a u V) : System p a u V := by
  intro n
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p^n)
  suffices he : geom (p^n) 1 ∣ row p a V n - u * rev (row p a V n) by
    unfold Reciprocal
    convert dvd_neg.mpr he using 1
    rw [row,map_neg]
    ring
  apply factor hz
  intro y hy hn
  obtain ⟨m,hm,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hy)
  have hr := IsPrimitiveRoot.orderOf y
  rw [he] at hr
  cases m with
  | zero =>
    have h0 := hr.pow_eq_one
    simp only [pow_zero,pow_one] at h0
    exact (hn h0).elim
  | succ m => exact propagate hr (h m _ hr) hm

theorem homogeneous (ha : (p : O p) ∣ a)
    (h : ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p^(m+1)),
      evaluateO z (root_small hz.pow_eq_one) (row p a V (m+1)) = 0) :
    V = 0 := by
  have hR : Reflection p a 0 V := by
    intro m z hz
    rw [zero_mul, sub_zero]
    exact h m z hz
  have hS := reflect_system hR
  obtain ⟨f,g⟩ := V
  by_contra hw
  have hn : f ≠ 0 ∨ g ≠ 0 := by
    by_contra! e
    exact hw (Prod.ext e.1 e.2)
  have hp : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r,b,c,_,_,hv,hs⟩ := strip hp hS hn
  have he := (system_jet hp ha (sep p) hs hv).1
  simp at he

theorem injection (ha : (p : O p) ∣ a)
    (h : ∀ m, ∀ z : ℂ_[p], ∀ hz : IsPrimitiveRoot z (p^(m+1)),
      evaluateO z (root_small hz.pow_eq_one) (row p a V (m+1)) =
      evaluateO z (root_small hz.pow_eq_one) (row p a U (m+1))) : V = U := by
  apply sub_eq_zero.mp
  apply homogeneous ha
  intro m z hz
  rw [row_sub,map_sub,h m z hz,sub_self]

theorem nonzero (ha : (p : O p) ∣ a) (ha0 : a ≠ 0) (h : Reflection p a u V)
    (hn : ∀ j, ∃ k, row p a V (j+2*k) ≠ 0) :
    V.1 ≠ 0 ∧ V.2 ≠ 0 := by
  have hP : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨f,g⟩ := V
  have hv : f ≠ 0 ∨ g ≠ 0 := by
    obtain ⟨k,hk⟩ := hn 0
    by_contra! hz
    apply hk
    rw [hz.1,hz.2]
    have ht (i : ℕ) : walk p a (0, 0) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => simp [walk,ih]
    simp only [row,ht,Prod.snd_zero,neg_zero]
  exact both_signed hP ha ha0 (by norm_num) (sep p) (reflect_system h) hv

def mult (r : O p) (V : (O p)⟦X⟧ × (O p)⟦X⟧) := (C r * V.1, C r * V.2)

lemma row_mult (r : O p) (n : ℕ) :
    row p a (mult r V) n = C r * row p a V n := by
  suffices he : walk p a (mult r V) n = mult r (walk p a V n) by
    rw [row,he,row,mult, mul_neg]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk]
    apply Prod.ext
    · simp only [mult]
      ring
    · rfl

lemma row_add (n : ℕ) :
    row p a (V+U) n = row p a V n + row p a U n := by
  have h := row_sub (a := a) (V := V+U) (U := U) n
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

end BoundedKernel

open Finset ZMod SplitSymbol FrickeInterpolation FrickeForms HeckeTrace
open SignedReciprocity BoundedKernel PowerSeries
open scoped PowerSeries.WithPiTopology
namespace PeriodLift
variable {p n N c g : ℕ} [Fact p.Prime] {a : ℕ → ℂ} {L κ : ℝ}
  {w e : ℂ} {A : ℤ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]}

abbrev Pair (p : ℕ) [Fact p.Prime] := (O p)⟦X⟧ × (O p)⟦X⟧
abbrev Table (p : ℕ) (R : Type) := ∀ n, ZMod (p^n) → R
variable {F : Table p ℂ} {V U : Pair p}

lemma as_character (ι : ℂ →+* ℂ_[p]) {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p^n)) :
    ∃ v : ZMod (p^n), IsUnit v ∧ ι (stdAddChar v) = z := by
  have h0 := root_char (1 : ZMod (p^n)) isUnit_one
  have h := h0.map_of_injective ι.injective
  obtain ⟨i,_,hi⟩ := h.eq_pow_of_pow_eq_one hz.pow_eq_one
  have hu := (h.pow_iff_coprime (pow_pos (Fact.out : p.Prime).pos n) i).mp (hi.symm ▸ hz)
  refine ⟨i, (ZMod.isUnit_iff_coprime _ _).mpr hu, ?_⟩
  rwa [← map_pow, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one] at hi

def Data (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (d : ℂ_[p]) (A : ℤ) (V : Pair p) :=
  ∀ n, ∀ v : ZMod (p^(n+1)), IsUnit v →
    valueO (ι (stdAddChar v)) (row p (A : O p) V (n+1)) =
      d * ι (dft (F (n+1)) v)

lemma divisible (p : ℕ) [Fact p.Prime] (hA : (p : ℤ) ∣ A) :
    (p : O p) ∣ (A : O p) := by
  simpa using map_dvd (Int.castRingHom (O p)) hA

theorem Data.unique (hA : (p : ℤ) ∣ A) (hv : Data F ι d A V)
    (hu : Data F ι d A U) : V = U := by
  apply BoundedKernel.injection (divisible p hA)
  intro n z hz
  obtain ⟨v,hv',rfl⟩ := as_character ι hz
  exact (hv n v hv').trans (hu n v hv').symm

def extend (W : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) : Pair p :=
  (PowerSeries.map (ofZ p) W.1, PowerSeries.map (ofZ p) W.2)

lemma extend_eval (z : ℂ_[p]) (f : ℤ_[p]⟦X⟧) :
    valueO z (PowerSeries.map (ofZ p) f) = value z f := by
  unfold valueO value
  apply tsum_congr
  intro j
  rw [termO, coeff_map]
  rfl

lemma extend_row (W : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (n : ℕ) :
    row p (A : O p) (extend W) n =
    PowerSeries.map (ofZ p) (output p (A : ℤ_[p]) W n) := by
  suffices he : walk p (A : O p) (extend W) n = extend (walk p (A : ℤ_[p]) W n) by
    rw [row,he,output_walk,walk_neg,Prod.snd_neg,map_neg]
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk]
    apply Prod.ext
    · simp only [extend,map_sub,map_mul,map_intCast, geom,map_sum,
        map_pow,map_add,map_one,PowerSeries.map_X]
    · rfl

lemma one_coordinate {b : Table p ℤ_[p]}
    (h : Distribution p (A : ℤ_[p]) b) :
    ∃ V : Pair p, ∀ n, ∀ v : ZMod (p^(n+1)), IsUnit v →
      valueO (ι (stdAddChar v)) (row p (A : O p) V (n+1)) =
      ∑ x, includeZ p (b (n+1) x) * ι (stdAddChar (x*v)) := by
  obtain ⟨W,hW⟩ := lift_exists (to_queue h)
  refine ⟨extend (-W), ?_⟩
  intro n v hv
  have hz := (root_char v hv).map_of_injective ι.injective
  have hs := root_small hz.pow_eq_one
  rw [extend_row, extend_eval, output_walk, neg_neg]
  obtain ⟨B,hB⟩ := hW (n+1)
  have hv' := congrArg (SignedReciprocity.evaluate _ hs) hB
  rw [map_sub,map_mul,omega,map_sub,map_pow,eval_x,map_one,hz.pow_eq_one,
    sub_self,zero_mul,sub_eq_zero] at hv'
  refine hv'.trans ?_
  change SignedReciprocity.evaluate _ hs (groupElement _) = _
  rw [groupElement,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, eval_C, map_pow, eval_x, ← map_pow,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

lemma coordinates {S : Set ℂ} (hS : S.Finite) (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    (h : Distribution p (A : ℂ) F) :
    ∃ k, ∃ t : Fin k → ℂ, ∃ b : Fin k → Table p ℤ_[p],
      (∀ j, Distribution p (A : ℤ_[p]) (b j)) ∧
      (∀ n x, ι (F n x) = ∑ j, ι (t j) * includeZ p (b j n x)) := by
  let M := Submodule.span ℤ S
  let _ : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hS
  let k := Module.finrank ℤ M
  let β := Module.finBasis ℤ M
  let B (n : ℕ) (x : ZMod (p^n)) : M := ⟨F n x, hF n x⟩
  have hb (n : ℕ) (x : ZMod (p^(n+1))) :
      ∑ y, B (n+2) (up x y) = A • B (n+1) x - B n (down p n x) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sub, Submodule.coe_smul_of_tower,zsmul_eq_mul]
    exact h n x
  let b (j : Fin k) (n : ℕ) (x : ZMod (p^n)) : ℤ_[p] := (β.coord j (B n x) : ℤ)
  refine ⟨k,fun j => β j,b,?_,?_⟩
  · intro j n x
    have he := congrArg (β.coord j) (hb n x)
    rw [map_sum,map_sub,_root_.map_smul,zsmul_eq_mul] at he
    unfold b
    exact_mod_cast he
  intro n x
  have he := congrArg (fun y : M => (y : ℂ)) (β.sum_repr (B n x))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,zsmul_eq_mul] at he
  change ι (↑(B n x)) = _
  rw [← he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_intCast,mul_comm]
  unfold b
  rw [map_intCast]
  rfl

lemma rescale {I : Type} [Fintype I] (t : I → ℂ_[p]) :
    ∃ d : ℂ_[p], d ≠ 0 ∧ ∃ u : I → O p, ∀ j, inc p (u j) = d * t j := by
  by_cases h : ∀ j, t j = 0
  · exact ⟨1,one_ne_zero,fun _ => 0,fun j => by simp [h]⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖t j‖) ⟨i,mem_univ i⟩
  have hp := (norm_pos_iff.mpr hi).trans_le (hj i (mem_univ i))
  have hx (l : I) : ‖(t j)⁻¹ * t l‖ ≤ 1 := by
    rw [norm_mul,_root_.norm_inv,inv_mul_le_iff₀ hp,mul_one]
    exact hj l (mem_univ l)
  exact ⟨(t j)⁻¹,inv_ne_zero (norm_pos_iff.mp hp),fun l => ⟨_,hx l⟩,fun _ => rfl⟩

lemma row_sum {I : Type} (S : Finset I) (u : I → O p) (W : I → Pair p)
    (n : ℕ) :
    row p (A : O p) (∑ j ∈ S, mult (u j) (W j)) n =
      ∑ j ∈ S, C (u j) * row p (A : O p) (W j) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have h : row p (A : O p) (0-0) n = row p (A : O p) 0 n - row p (A : O p) 0 n := row_sub n
    simpa using h
  | @insert j S hj ih => rw [sum_insert hj, sum_insert hj, row_add,row_mult,ih]

theorem lift_table {S : Set ℂ} (hS : S.Finite) (hF : ∀ n x, F n x ∈ Submodule.span ℤ S)
    (h : Distribution p (A : ℂ) F) (ι : ℂ →+* ℂ_[p]) :
    ∃ d : ℂ_[p], d ≠ 0 ∧ ∃ V, Data F ι d A V := by
  obtain ⟨k,t,b,hb,ht⟩ := coordinates (ι := ι) hS hF h
  choose W hW using fun j => one_coordinate (ι := ι) (hb j)
  obtain ⟨d,hd,u,hu⟩ := rescale (fun j => ι (t j))
  let V := ∑ j, mult (u j) (W j)
  have hv : Data F ι d A V := by
    intro n v hv
    have hz := (root_char v hv).map_of_injective ι.injective
    have hs := root_small hz.pow_eq_one
    change evaluateO _ hs (row p (A : O p) (∑ j, mult (u j) (W j)) (n+1)) = _
    rw [row_sum, map_sum]
    have he (j : Fin k) :
        evaluateO _ hs (row p (A : O p) (W j) (n+1)) =
        ∑ x, includeZ p (b j (n+1) x) * ι (stdAddChar (x*v)) := hW j n v hv
    simp only [map_mul,eval_CO,hu,he,dft,map_sum,ht,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact ⟨d,hd,V,hv⟩

lemma closed_value {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p^(n+1))) (x y : ℂ_[p]) :
    IsClosed {u : ℤ_[p]⟦X⟧ | x = value z u * y} := by
  let s := {u : ℤ_[p]⟦X⟧ | x = value z u * y}
  rcases s.eq_empty_or_nonempty with h|⟨v,hv⟩
  · change IsClosed s
    rw [h]
    exact isClosed_empty
  change x = value z v * y at hv
  rw [hv]
  by_cases hy : y = 0
  · simp [hy]
  have he : {u : ℤ_[p]⟦X⟧ | value z v * y = value z u * y} =
      {u : ℤ_[p]⟦X⟧ | geom p (p^n) ∣ v-u} := by
    ext u
    simp only [Set.mem_ofPred_eq, mul_left_inj' hy]
    rw [← value_zero hz]
    change evaluate _ (root_small hz.pow_eq_one) v = evaluate _ (root_small hz.pow_eq_one) u ↔
      evaluate _ (root_small hz.pow_eq_one) (v-u) = 0
    rw [map_sub, sub_eq_zero]
  rw [he]
  exact (closed_dvd _).preimage (continuous_const.sub continuous_id)

def cuspTable (p : ℕ) [Fact p.Prime] (a : ℕ → ℂ) (κ : ℝ) (w e : ℂ) (N g c : ℕ) :
    Table p ℂ := fun _ x => baseValues a κ w e N g c x

def Rel (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (u : ℤ_[p]⟦X⟧) (n : ℕ) :=
  ∀ v : ZMod (p^(n+1)), IsUnit v →
    ι (dft (F (n+1)) v) = value (ι (stdAddChar v)) u * ι (dft (F (n+1)) (-v))

lemma coherent (hp : Small p c) (H : Chart p c g)
    (hN : ¬ p ∣ N) (hw : Sign w) (he : Sign e) :
    ∃ u : ℤ_[p]⟦X⟧, ∀ n, Rel (cuspTable p a κ w e N g c) ι u n := by
  let _ := series_compact (R := ℤ_[p])
  let F := cuspTable p a κ w e N g c
  let s (M : ℕ) := {u : ℤ_[p]⟦X⟧ | ∀ n ≤ M, Rel F ι u n}
  have hs (M : ℕ) : IsClosed (s M) := by
    simp only [s,Rel,Set.ofPred_forall]
    apply isClosed_iInter
    intro n
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro hv
    exact closed_value ((root_char v hv).map_of_injective ι.injective) _ _
  have hn (M : ℕ) : (s M).Nonempty := by
    obtain ⟨k,μ,hm,hf⟩ := simultaneous (a := a) (κ := κ) hp H hN hw he (M+1)
    obtain ⟨u,hu⟩ := multiplier hm ι k
    refine ⟨u, ?_⟩
    intro n h v hv
    have hz := (root_char v hv).map_of_injective ι.injective
    rw [hu _ (root_small hz.pow_eq_one)]
    unfold F cuspTable
    rw [dft_symm (hf _ (Nat.succ_le_succ h)) v, map_mul,map_mul,map_pow]
  obtain ⟨U,hU⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun _ _ h0 i hi => h0 i (Nat.le_succ_of_le hi)) hn (hs 0).isCompact hs
  exact ⟨U, fun n => (Set.mem_iInter.mp hU n) n (le_refl n)⟩

lemma Data.reflect {u : ℤ_[p]⟦X⟧} (h : Data F ι d A V) (hr : ∀ n, Rel F ι u n) :
    Reflection p (A : O p) (PowerSeries.map (ofZ p) u) V := by
  intro n z hz
  obtain ⟨v,hv,rfl⟩ := as_character ι hz
  rw [map_sub,sub_eq_zero,map_mul]
  change valueO _ _ = valueO _ _ * valueO _ _
  rw [extend_eval,eval_revO hz.pow_eq_one, ← map_inv₀, ← AddChar.map_neg_eq_inv,
    h n v hv, h n _ hv.neg, hr n v hv]
  ring

variable [NeZero N] {f : S2 N}

theorem all_pairs (hp : Small p c) (H : Chart p c g)
    (hf : Fricke f w) (ha : Coeff (coeffs f) L)
    (hw : Sign w) (he : Sign e) (hN : ¬ p ∣ N)
    (hA : (p : ℤ) ∣ A) (hA0 : A ≠ 0) (hd : d ≠ 0)
    (h : Data (cuspTable p (coeffs f) (kappa N) w e N g c) ι d A V) :
    V.1 ≠ 0 ∧ V.2 ≠ 0 := by
  have _ : CharZero (O p) :=
    ⟨fun m n hm ↦ Nat.cast_injective (R := ℂ_[p]) (by simpa using congrArg (inc p) hm)⟩
  obtain ⟨u,hu⟩ := coherent (a := coeffs f) (κ := kappa N) (ι := ι) hp H hN hw he
  have hn (j : ℕ) : ∃ k, row p (A : O p) V (j+2*k) ≠ 0 := by
    obtain ⟨K,hK⟩ := primitive_nonvanishing hp H hf ha hw he hN j
    let n := 9+j+64*K
    obtain ⟨v,hv,hf⟩ := hK K (le_refl _) n rfl
    have hx := mul_ne_zero hd ((map_ne_zero ι).mpr hf)
    refine ⟨5+32*K, ?_⟩
    rw [show j + 2*(5+32*K) = n+1 by unfold n; omega]
    intro hz
    apply hx
    have he := h n v hv
    rw [hz] at he
    have hs := root_small ((root_char v hv).map_of_injective ι.injective).pow_eq_one
    exact he.symm.trans (map_zero (evaluateO _ hs))
  exact BoundedKernel.nonzero (divisible p hA) (Int.cast_ne_zero.mpr hA0) (h.reflect hu) hn

theorem actual (hp : Small p c) (H : Chart p c g)
    (hf : Fricke f w) (ha : Coeff (coeffs f) L)
    (hw : Sign w) (he : Sign e) (hN : ¬ p ∣ N)
    (hh : Hecke p A (coeffs f)) (hA : (p : ℤ) ∣ A) (hA0 : A ≠ 0) (ι : ℂ →+* ℂ_[p]) :
    ∃ d : ℂ_[p], d ≠ 0 ∧ ∃ V : Pair p,
      Data (cuspTable p (coeffs f) (kappa N) w e N g c) ι d A V ∧
      V.1 ≠ 0 ∧ V.2 ≠ 0 := by
  obtain ⟨S,hS,hF⟩ := SymbolPeriods.finite_span hf ha he hN H
  let F := cuspTable p (coeffs f) (kappa N) w e N g c
  have ht : Distribution p (A : ℂ) F := fun _ x =>
    signed_trace ha (kappa_pos N) hh hN H x
  obtain ⟨d,hd,V,hV⟩ := lift_table hS hF ht ι
  exact ⟨d,hd,V,hV,all_pairs hp H hf ha hw he hN hA hA0 hd hV⟩

end PeriodLift

open ZMod SplitSymbol FrickeInterpolation FrickeForms HeckeTrace
open SignedReciprocity BoundedKernel PeriodLift PowerSeries
open scoped PowerSeries.WithPiTopology
namespace CuspSigned
variable {p n N c g : ℕ} [Fact p.Prime] {L : ℝ}
  {w e : ℂ} {A : ℤ} {ι : ℂ →+* ℂ_[p]} {d : ℂ_[p]}

abbrev SeriesPair (p : ℕ) [Fact p.Prime] := ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧

def Bounded (V : SeriesPair p) : Prop :=
  ∃ M : ℝ, ∀ n, ‖coeff n V.1‖ ≤ M ∧ ‖coeff n V.2‖ ≤ M

def lift (d : ℂ_[p]) (f : (O p)⟦X⟧) := C d⁻¹ * PowerSeries.map (inc p) f

def upPair (d : ℂ_[p]) (V : Pair p) := (lift d V.1,lift d V.2)

lemma bounded (d : ℂ_[p]) (V : Pair p) : Bounded (upPair d V) := by
  have h (f : (O p)⟦X⟧) (n : ℕ) : ‖coeff n (lift d f)‖ ≤ ‖d⁻¹‖ := by
    rw [lift, coeff_C_mul,coeff_map,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (inc_bound _)
  exact ⟨‖d⁻¹‖,fun n => ⟨h _ n,h _ n⟩⟩

lemma lift_ne_zero (hd : d ≠ 0) {f : (O p)⟦X⟧} (hf : f ≠ 0) :
    lift d f ≠ 0 := by
  intro h0
  apply hf
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  have hn := congrArg (coeff n) h0
  rw [lift, coeff_C_mul, coeff_map, map_zero, mul_eq_zero, or_iff_right (inv_ne_zero hd)] at hn
  exact (map_eq_zero_iff _ (inc_inj p)).mp hn

lemma normalize {V : SeriesPair p} {M : ℝ}
    (h : ∀ n, ‖coeff n V.1‖ ≤ M ∧ ‖coeff n V.2‖ ≤ M)
    (hd : d ≠ 0) (hm : ‖d‖ * M ≤ 1) : ∃ U : Pair p, V = upPair d U := by
  have h1 (f : ℂ_[p]⟦X⟧) (hf : ∀ n, ‖coeff n f‖ ≤ M) :
      ∃ g, f = lift d g := by
    have h0 (n : ℕ) : ‖d * coeff n f‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hf n) (norm_nonneg d)).trans hm
    refine ⟨PowerSeries.mk (fun n => ⟨_,h0 n⟩), ?_⟩
    apply PowerSeries.ext
    intro n
    rw [lift,coeff_C_mul,coeff_map,coeff_mk]
    exact (inv_mul_cancel_left₀ hd (coeff n f)).symm
  obtain ⟨f,hf⟩ := h1 V.1 (fun n => (h n).1)
  obtain ⟨g,hg⟩ := h1 V.2 (fun n => (h n).2)
  exact ⟨(f,g),Prod.ext hf hg⟩

lemma common_scale {V U : SeriesPair p} (hV : Bounded V) (hU : Bounded U) :
    ∃ d : ℂ_[p], d ≠ 0 ∧ ∃ V' U' : Pair p, V = upPair d V' ∧ U = upPair d U' := by
  obtain ⟨M,hM⟩ := hV
  obtain ⟨L,hL⟩ := hU
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const (max M L)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  let d : ℂ_[p] := p^n
  have hd : d ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he : ‖d‖ * max M L ≤ 1 := by rw [show d = (p : ℂ_[p])^n from rfl,norm_pow]; exact hn.le
  obtain ⟨f,hf⟩ := normalize hM hd
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans he)
  obtain ⟨g,hg⟩ := normalize hL hd
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans he)
  exact ⟨d,hd,f,g,hf,hg⟩

def product (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (w : SeriesPair p) : ℕ → SeriesPair p
  | 0 => (-w.2,w.1 - C a*w.2)
  | n+1 => (C a * (product p a w n).1 - (product p a w n).2, geom p (p^n) * (product p a w n).1)

lemma product_eq (a : ℂ_[p]) (w : SeriesPair p) (n : ℕ) :
    product p a w n = (-(walk p a w n).2,(walk p a w n).1 - C a*(walk p a w n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product, ih,walk]
    dsimp
    apply Prod.ext <;> dsimp <;> ring

lemma first (V : Pair p) (n : ℕ) :
    (product p (A : ℂ_[p]) (upPair d V) n).1 =
    lift d (row p (A : O p) V n) := by
  suffices h : walk p (A : ℂ_[p]) (upPair d V) n =
      upPair d (walk p (A : O p) V n) by
    rw [product_eq,h]
    simp only [upPair, lift,row,map_neg,mul_neg]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih,walk]
    apply Prod.ext
    · simp only [upPair,lift,map_sub,map_mul,map_intCast,geom,map_sum,
        map_pow,map_add,map_one,PowerSeries.map_X]
      ring
    · rfl

def At (z : ℂ_[p]) (f : ℂ_[p]⟦X⟧) (v : ℂ_[p]) :=
  HasSum (fun n => coeff n f * (z-1)^n) v

lemma at_lift {z : ℂ_[p]} (hz : ‖z-1‖ < 1) (f : (O p)⟦X⟧) :
    At z (lift d f) (d⁻¹ * valueO z f) := by
  apply (((summable_termO hz f).of_norm.hasSum).mul_left d⁻¹).congr_fun
  intro n
  rw [lift,coeff_C_mul,coeff_map,termO,mul_assoc]

lemma second {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p^(n+1))) (V : Pair p) :
    At z (product p (A : ℂ_[p]) (upPair d V) (n+1)).2 0 := by
  have he : geom p (p^n) * lift d (row p (A : O p) V n) =
      lift d (geom p (p^n) * row p (A : O p) V n) := by
    simp only [lift,geom,map_mul,map_sum,map_pow,map_add,map_one,PowerSeries.map_X]
    ring
  change At z (geom p (p^n) * (product p (A : ℂ_[p]) (upPair d V) n).1) 0
  rw [first,he]
  have hs := root_small hz.pow_eq_one
  have hd : valueO z (geom p (p^n) * row p (A : O p) V n) = 0 := by
    change evaluateO z hs _ = _
    rw [map_mul,eval_geomO hz,zero_mul]
  have hh := at_lift (d := d) hs (geom p (p^n) * row p (A : O p) V n)
  rw [hd,mul_zero] at hh
  exact hh

def Interpolation (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (A : ℤ) (V : SeriesPair p) : Prop :=
  Bounded V ∧ ∀ n, ∀ v : ZMod (p^(n+1)), IsUnit v →
    At (ι (stdAddChar v)) (product p (A : ℂ_[p]) V (n+1)).1 (ι (dft (F (n+1)) v)) ∧
    At (ι (stdAddChar v)) (product p (A : ℂ_[p]) V (n+1)).2 0

lemma iff_data {F : Table p ℂ} {U : Pair p} (hd : d ≠ 0) :
    Interpolation F ι A (upPair d U) ↔ Data F ι d A U := by
  constructor
  · intro h n v hv
    have hz := (root_char v hv).map_of_injective ι.injective
    have hf := (h.2 n v hv).1
    rw [first] at hf
    have ht := at_lift (d := d) (root_small hz.pow_eq_one) (row p (A : O p) U (n+1))
    rw [← HasSum.unique ht hf, mul_inv_cancel_left₀ hd]
  · intro h
    refine ⟨bounded _ _, ?_⟩
    intro n v hv
    have hz := (root_char v hv).map_of_injective ι.injective
    refine ⟨?_, second hz U⟩
    rw [first, ← inv_mul_cancel_left₀ hd (ι (dft (F (n+1)) v)), ← h n v hv]
    exact at_lift (root_small hz.pow_eq_one) _

theorem unique {F : Table p ℂ} {V U : SeriesPair p} (hA : (p : ℤ) ∣ A)
    (hV : Interpolation F ι A V) (hU : Interpolation F ι A U) : V = U := by
  obtain ⟨d,hd,V',U',rfl,rfl⟩ := common_scale hV.1 hU.1
  exact congrArg (upPair d) (Data.unique hA ((iff_data hd).mp hV) ((iff_data hd).mp hU))

variable [NeZero N] {f : S2 N}

lemma ofZ_inj (p : ℕ) [Fact p.Prime] : Function.Injective (ofZ p) := by
  intro x y h
  have h1 : inc p (ofZ p x) = inc p (ofZ p y) := congrArg (inc p) h
  exact HeckeTrace.include_inj p h1

lemma linear_ne_zero_upPair {U : Pair p} {r : ℕ} (hd : d ≠ 0)
    (hr : SignedReciprocity.Cubic.RankTwo U r) :
    ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      C c₁ * (upPair d U).1 + C c₂ * (upPair d U).2 ≠ 0 := by
  have hd_inv : d⁻¹ ≠ 0 := inv_ne_zero hd
  intro c₁ c₂ hc
  have hlin :
      C c₁ * (upPair d U).1 + C c₂ * (upPair d U).2 =
        C (c₁ * d⁻¹) * PowerSeries.map (inc p) U.1 +
          C (c₂ * d⁻¹) * PowerSeries.map (inc p) U.2 := by
    simp only [upPair, lift, ← mul_assoc, ← map_mul]
  rw [hlin]
  have hc' : c₁ * d⁻¹ ≠ 0 ∨ c₂ * d⁻¹ ≠ 0 := by
    rcases hc with h1 | h2
    · exact Or.inl (mul_ne_zero h1 hd_inv)
    · exact Or.inr (mul_ne_zero h2 hd_inv)
  exact hr.linear_ne_zero (inc p) (inc_inj p) (c₁ * d⁻¹) (c₂ * d⁻¹) hc'

/-- Internal cusp-form signed interpolation lemma establishing existence and uniqueness among all
bounded `ℂ_[p]`-series pairs, simultaneous nonvanishing, and `ℂ_[p]`-linear independence at
nonzero supersingular trace `A ≠ 0` on `CuspForm (Gamma0 N) 2`. -/
theorem signed_with_cubic (hp : Small p c) (H : Chart p c g)
    (hf : Fricke f w) (ha : Coeff (coeffs f) L)
    (hw : Sign w) (he : Sign e) (hN : ¬ p ∣ N)
    (hh : Hecke p A (coeffs f)) (hA : (p : ℤ) ∣ A) (hA_ne : A ≠ 0) (ι : ℂ →+* ℂ_[p]) :
    ∃ V : SeriesPair p,
      Interpolation (cuspTable p (coeffs f) (kappa N) w e N g c) ι A V ∧
      (∀ U, Interpolation (cuspTable p (coeffs f) (kappa N) w e N g c) ι A U → U = V) ∧
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        C c₁ * V.1 + C c₂ * V.2 ≠ 0 := by
  obtain ⟨d, hd, U, hU_data, hU1, hU2⟩ :=
    PeriodLift.actual hp H hf ha hw he hN hh hA hA_ne ι
  have hI := (iff_data hd).mpr hU_data
  refine ⟨upPair d U, hI, fun W hW ↦ unique hA hW hI,
    lift_ne_zero hd hU1, lift_ne_zero hd hU2, ?_⟩
  obtain ⟨u, hu⟩ := PeriodLift.coherent (a := coeffs f) (κ := kappa N) (ι := ι) hp H hN hw he
  have hsys : SignedReciprocity.System p (A : O p) (PowerSeries.map (ofZ p) u) U :=
    BoundedKernel.reflect_system (hU_data.reflect hu)
  have hA_Z : (p : ℤ_[p]) ∣ (A : ℤ_[p]) := by
    simpa using map_dvd (Int.castRingHom ℤ_[p]) hA
  have hell_Z : SignedReciprocity.Cubic.ell (p : ℤ_[p]) (A : ℤ_[p]) ≠ 0 :=
    SignedReciprocity.Cubic.ell_ne hA_Z
  have hdef_Z : SignedReciprocity.Cubic.defect (p : ℤ_[p]) (A : ℤ_[p]) ≠ 0 :=
    SignedReciprocity.Cubic.defect_ne hA_Z
  have hell_O : SignedReciprocity.Cubic.ell (p : O p) (A : O p) ≠ 0 := by
    have heq : SignedReciprocity.Cubic.ell (p : O p) (A : O p) =
        ofZ p (SignedReciprocity.Cubic.ell (p : ℤ_[p]) (A : ℤ_[p])) := by
      simp [SignedReciprocity.Cubic.ell]
    rw [heq]
    exact (map_ne_zero_iff (ofZ p) (ofZ_inj p)).mpr hell_Z
  have hdef_O : SignedReciprocity.Cubic.defect (p : O p) (A : O p) ≠ 0 := by
    have heq : SignedReciprocity.Cubic.defect (p : O p) (A : O p) =
        ofZ p (SignedReciprocity.Cubic.defect (p : ℤ_[p]) (A : ℤ_[p])) := by
      simp [SignedReciprocity.Cubic.defect, SignedReciprocity.Cubic.l,
        SignedReciprocity.Cubic.m, map_ofNat]
    rw [heq]
    exact (map_ne_zero_iff (ofZ p) (ofZ_inj p)).mpr hdef_Z
  have _ : CharZero (O p) :=
    ⟨fun m n h ↦ Nat.cast_injective (R := ℂ_[p]) (by simpa using congrArg (inc p) h)⟩
  obtain ⟨r, hr⟩ := SignedReciprocity.Cubic.four_general
    (PeriodLift.divisible p hA) (Int.cast_ne_zero.mpr hA_ne) (BoundedKernel.sep p)
    hell_O hdef_O hsys (Or.inl hU1)
  exact linear_ne_zero_upPair hd hr

end CuspSigned

/-! ## Rigid-Analytic `sprungLogMatrix` Two-Way Primitive-Root Evaluation Equivalence (`↔`)
    and Unconditional Existence of Field Embeddings `ℂ →+* ℂ_[p]` -/

section RigidLogBridgeAndFieldEmbedding

open PowerSeries Matrix

lemma padicComplex_norm_p (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h1 : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    simpa using PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [h1, Padic.norm_p]

lemma sprungConstMatrixInv_pow_eigenmatrix {p : ℕ} [Fact p.Prime] {a : ℤ} {α β : ℂ_[p]}
    (hsum : α + β = (a : ℂ_[p])) (hprod : α * β = (p : ℂ_[p])) (hp_ne : (p : ℂ_[p]) ≠ 0) :
    ∀ k : ℕ,
      (sprungConstMatrixInv ℂ_[p] p a) ^ k * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹] =
        !![(α⁻¹) ^ k, (β⁻¹) ^ k; -(α⁻¹) ^ (k + 1), -(β⁻¹) ^ (k + 1)] := by
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hstep : ∀ u v : ℂ_[p],
      (sprungConstMatrixInv ℂ_[p] p a) *
          !![u, v; -α⁻¹ * u, -β⁻¹ * v] =
        !![α⁻¹ * u, β⁻¹ * v; -(α⁻¹ * (α⁻¹ * u)), -(β⁻¹ * (β⁻¹ * v))] := by
    intro u v
    ext i j
    fin_cases i <;> fin_cases j
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hprod, ← hsum]; field_simp [hα_ne, hβ_ne]; ring
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hprod, ← hsum]; field_simp [hα_ne, hβ_ne]; ring
  intro k
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih]
      have h1 := hstep ((α⁻¹) ^ k) ((β⁻¹) ^ k)
      have hfmt1 :
          !![(α⁻¹) ^ k, (β⁻¹) ^ k; -(α⁻¹) ^ (k + 1), -(β⁻¹) ^ (k + 1)] =
            !![(α⁻¹) ^ k, (β⁻¹) ^ k; -α⁻¹ * (α⁻¹) ^ k, -β⁻¹ * (β⁻¹) ^ k] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
      rw [hfmt1, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']

/-- First component of a bounded pair `V : CuspSigned.SeriesPair p` as an element of
`OpenUnitDiscSeries ℂ_[p]`. -/
def boundedFirstToDisc {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) : OpenUnitDiscSeries ℂ_[p] :=
  ⟨V.1, by
    obtain ⟨M, hM⟩ := hB
    exact isOpenUnitDiscConvergent_of_norm_coeff_le ℂ_[p] (B := max M 0) fun n ↦
      (hM n).1.trans (le_max_left M 0)⟩

/-- Second component of a bounded pair `V : CuspSigned.SeriesPair p` as an element of
`OpenUnitDiscSeries ℂ_[p]`. -/
def boundedSecondToDisc {p : ℕ} [Fact p.Prime] {V : CuspSigned.SeriesPair p}
    (hB : CuspSigned.Bounded V) : OpenUnitDiscSeries ℂ_[p] :=
  ⟨V.2, by
    obtain ⟨M, hM⟩ := hB
    exact isOpenUnitDiscConvergent_of_norm_coeff_le ℂ_[p] (B := max M 0) fun n ↦
      (hM n).2.trans (le_max_left M 0)⟩

lemma row_mul_sprungHnDisc_val_eq_product {p : ℕ} [Fact p.Prime] (A : ℤ)
    {V : CuspSigned.SeriesPair p} (hB : CuspSigned.Bounded V) (m : ℕ) :
    ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDisc (K := ℂ_[p]) p A m) 0).1 =
      (CuspSigned.product p (A : ℂ_[p]) V m).1 ∧
    ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
        sprungHnDisc (K := ℂ_[p]) p A m) 1).1 =
      (CuspSigned.product p (A : ℂ_[p]) V m).2 := by
  induction m with
  | zero =>
      have hV1 : (boundedFirstToDisc hB).1 = V.1 := rfl
      have hV2 : (boundedSecondToDisc hB).1 = V.2 := rfl
      constructor
      · simp [sprungHnDisc, sprungYtilde, vecMul, dotProduct, Fin.sum_univ_two,
          CuspSigned.product, hV1, hV2]
      · simp [sprungHnDisc, sprungYtilde, vecMul, dotProduct, Fin.sum_univ_two,
          CuspSigned.product, hV1, hV2]
        ring
  | succ m ih =>
      let r : Fin 2 → OpenUnitDiscSeries ℂ_[p] :=
        ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ* sprungHnDisc (K := ℂ_[p]) p A m
      have hvec_mul :
          ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
              (sprungHnDisc (K := ℂ_[p]) p A m * sprungStepDisc (K := ℂ_[p]) p A m) =
            r ᵥ* sprungStepDisc (K := ℂ_[p]) p A m :=
        (Matrix.vecMul_vecMul _ _ _).symm
      change ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          (sprungHnDisc (K := ℂ_[p]) p A m * sprungStepDisc (K := ℂ_[p]) p A m)) 0).1 = _ ∧
        ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
          (sprungHnDisc (K := ℂ_[p]) p A m * sprungStepDisc (K := ℂ_[p]) p A m)) 1).1 = _
      rw [hvec_mul]
      have ih0 : (r 0).1 = (CuspSigned.product p (A : ℂ_[p]) V m).1 := ih.1
      have ih1 : (r 1).1 = (CuspSigned.product p (A : ℂ_[p]) V m).2 := ih.2
      constructor
      · simp [sprungStepDisc, vecMul, dotProduct, Fin.sum_univ_two, CuspSigned.product]
        rw [ih0, ih1]; ring
      · simp [sprungStepDisc, vecMul, dotProduct, Fin.sum_univ_two, CuspSigned.product,
          sprungPhiSeries, SignedReciprocity.geom]
        rw [ih0]; ring

lemma cuspSignedAt_iff_evalDiscHom {p : ℕ} [Fact p.Prime]
    (g : OpenUnitDiscSeries ℂ_[p]) {z y : ℂ_[p]} (hs : ‖z - 1‖ < 1) :
    CuspSigned.At z g.1 y ↔ evalDiscHom hs g = y := by
  have hhas : CuspSigned.At z g.1 (evalDiscHom hs g) :=
    (summable_evalDisc g hs).hasSum
  exact ⟨fun h ↦ hhas.unique h, fun h ↦ h ▸ hhas⟩

/-- **Two-Way (`↔`) Primitive-Root Evaluation Equivalence Between Period-Free `ℂ_[p]⟦X⟧²`
`CuspSigned.Interpolation` and Sprung's Rigid-Analytic `Log_{α,β}(1 + X)` Matrix**:
for any integer trace `A : ℤ` with `(p : ℤ) ∣ A`, table `F : PeriodLift.Table p ℂ`, embedding
`ι : ℂ →+* ℂ_[p]`, pair `V : CuspSigned.SeriesPair p`, and distinct Frobenius roots `α, β ∈ ℂ_[p]`
(`α + β = A`, `α * β = p`, `α ≠ β`), `CuspSigned.Interpolation F ι A V` holds if and only if there
exists `hB : CuspSigned.Bounded V` such that at every level `n + 1` and every primitive index
`v ∈ (ℤ / p^{n+1} ℤ)^×` (`z = ι(e(v / p^{n+1}))`),
`[V^♯(z - 1), V^♭(z - 1)] · Log_{α,β}(z) = [α^{-(n+1+c(p))} ι(F̂_{n+1}(v)), β^{-(n+1+c(p))} ι(F̂_{n+1}(v))]`. -/
theorem rigid_sprungLogMatrix_bounded_interpolation_iff
    {p : ℕ} [Fact p.Prime] {A : ℤ} (hA : (p : ℤ) ∣ A)
    {F : PeriodLift.Table p ℂ} {ι : ℂ →+* ℂ_[p]} {V : CuspSigned.SeriesPair p}
    {α β : ℂ_[p]} (hsum : α + β = (A : ℂ_[p])) (hprod : α * β = (p : ℂ_[p])) (hdiff : α ≠ β) :
    CuspSigned.Interpolation F ι A V ↔
      ∃ hB : CuspSigned.Bounded V,
        ∀ (n : ℕ) (v : ZMod (p ^ (n + 1))) (hv : IsUnit v),
          let hs := SignedReciprocity.root_small
            (((FrickeInterpolation.root_char v hv).map_of_injective ι.injective).pow_eq_one)
          ![evalDiscHom hs (boundedFirstToDisc hB), evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
              (sprungLogMatrix ℂ_[p] p A (Fact.out : p.Prime)
                (padicComplex_norm_p p) hA α β).map (evalDiscHom hs) =
            ![(α⁻¹) ^ (n + 1 + sprungCExp p) * ι (FrickeInterpolation.dft (F (n + 1)) v),
              (β⁻¹) ^ (n + 1 + sprungCExp p) * ι (FrickeInterpolation.dft (F (n + 1)) v)] := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hmap_const : ∀ {z : ℂ_[p]} (hs : ‖z - 1‖ < 1) (M : Matrix (Fin 2) (Fin 2) ℂ_[p]),
      (M.map (discC (K := ℂ_[p]))).map (evalDiscHom hs) = M := by
    intro z hs M; ext i j; simp
  have hlog_eval : ∀ (n : ℕ) (z : ℂ_[p]) (hz : IsPrimitiveRoot z (p ^ (n + 1))),
      let hs := SignedReciprocity.root_small hz.pow_eq_one
      (sprungLogMatrix ℂ_[p] p A hp (padicComplex_norm_p p) hA α β).map (evalDiscHom hs) =
        (sprungHnDisc (K := ℂ_[p]) p A (n + 1)).map (evalDiscHom hs) *
          !![(α⁻¹) ^ (n + 1 + sprungCExp p), (β⁻¹) ^ (n + 1 + sprungCExp p);
             -(α⁻¹) ^ (n + 1 + sprungCExp p + 1), -(β⁻¹) ^ (n + 1 + sprungCExp p + 1)] := by
    intro n z hz hs
    unfold sprungLogMatrix sprungHMatrix
    rw [matrix_map_ringHom_mul (evalDiscHom hs), matrix_map_ringHom_mul (evalDiscHom hs),
      hmap_const hs, hmap_const hs,
      evalDisc_sprungH0Matrix_of_pow_eq_one hp (padicComplex_norm_p p) hA hz.pow_eq_one hs]
    have hpow_comb :
        ((sprungHnDisc (K := ℂ_[p]) p A (n + 1)).map (evalDiscHom hs) *
            (sprungConstMatrixInv ℂ_[p] p A) ^ (n + 1)) *
          (sprungConstMatrixInv ℂ_[p] p A) ^ sprungCExp p *
          !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹] =
        (sprungHnDisc (K := ℂ_[p]) p A (n + 1)).map (evalDiscHom hs) *
          ((sprungConstMatrixInv ℂ_[p] p A) ^ (n + 1 + sprungCExp p) *
            !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]) := by
      rw [pow_add (sprungConstMatrixInv ℂ_[p] p A) (n + 1) (sprungCExp p)]
      simp only [Matrix.mul_assoc]
    rw [hpow_comb, sprungConstMatrixInv_pow_eigenmatrix hsum hprod hp_ne (n + 1 + sprungCExp p)]
  have hrow_disc_eval : ∀ (hB : CuspSigned.Bounded V) (n : ℕ) {z : ℂ_[p]} (hs : ‖z - 1‖ < 1),
      ![evalDiscHom hs (boundedFirstToDisc hB), evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
          (sprungHnDisc (K := ℂ_[p]) p A (n + 1)).map (evalDiscHom hs) =
        ![evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
            sprungHnDisc (K := ℂ_[p]) p A (n + 1)) 0),
          evalDiscHom hs ((![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
            sprungHnDisc (K := ℂ_[p]) p A (n + 1)) 1)] := by
    intro hB n z hs
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨hB, hAt⟩
    refine ⟨hB, fun n v hv ↦ ?_⟩
    have hz : IsPrimitiveRoot (ι (ZMod.stdAddChar v)) (p ^ (n + 1)) :=
      (FrickeInterpolation.root_char v hv).map_of_injective ι.injective
    let hs := SignedReciprocity.root_small hz.pow_eq_one
    dsimp only
    rw [hlog_eval n _ hz, ← Matrix.vecMul_vecMul, hrow_disc_eval hB n hs]
    let R := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
      sprungHnDisc (K := ℂ_[p]) p A (n + 1)
    obtain ⟨hr0, hr1⟩ := row_mul_sprungHnDisc_val_eq_product A hB (n + 1)
    obtain ⟨h1, h2⟩ := hAt n v hv
    rw [← hr0, cuspSignedAt_iff_evalDiscHom (R 0) hs] at h1
    rw [← hr1, cuspSignedAt_iff_evalDiscHom (R 1) hs] at h2
    change ![evalDiscHom hs (R 0), evalDiscHom hs (R 1)] ᵥ* _ = _
    rw [h1, h2]
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
  · rintro ⟨hB, hlog⟩
    refine ⟨hB, fun n v hv ↦ ?_⟩
    have hz : IsPrimitiveRoot (ι (ZMod.stdAddChar v)) (p ^ (n + 1)) :=
      (FrickeInterpolation.root_char v hv).map_of_injective ι.injective
    let hs := SignedReciprocity.root_small hz.pow_eq_one
    have heq := hlog n v hv
    dsimp only at heq
    rw [hlog_eval n _ hz, ← Matrix.vecMul_vecMul, hrow_disc_eval hB n hs] at heq
    let R := ![boundedFirstToDisc hB, boundedSecondToDisc hB] ᵥ*
      sprungHnDisc (K := ℂ_[p]) p A (n + 1)
    let k := n + 1 + sprungCExp p
    let u₁ := evalDiscHom hs (R 0)
    let u₂ := evalDiscHom hs (R 1)
    let Fz := ι (FrickeInterpolation.dft (F (n + 1)) v)
    have hc0 : u₁ * (α⁻¹) ^ k + u₂ * (-(α⁻¹) ^ (k + 1)) = (α⁻¹) ^ k * Fz := by
      simpa [u₁, u₂, Fz, R, k, vecMul, dotProduct, Fin.sum_univ_two] using congrFun heq 0
    have hc1 : u₁ * (β⁻¹) ^ k + u₂ * (-(β⁻¹) ^ (k + 1)) = (β⁻¹) ^ k * Fz := by
      simpa [u₁, u₂, Fz, R, k, vecMul, dotProduct, Fin.sum_univ_two] using congrFun heq 1
    have hαk_ne : (α⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hα_ne)
    have hβk_ne : (β⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hβ_ne)
    have heqα : u₁ - α⁻¹ * u₂ = Fz := by
      apply mul_left_cancel₀ hαk_ne
      calc (α⁻¹) ^ k * (u₁ - α⁻¹ * u₂)
          = u₁ * (α⁻¹) ^ k + u₂ * (-(α⁻¹) ^ (k + 1)) := by rw [pow_succ']; ring
        _ = (α⁻¹) ^ k * Fz := hc0
    have heqβ : u₁ - β⁻¹ * u₂ = Fz := by
      apply mul_left_cancel₀ hβk_ne
      calc (β⁻¹) ^ k * (u₁ - β⁻¹ * u₂)
          = u₁ * (β⁻¹) ^ k + u₂ * (-(β⁻¹) ^ (k + 1)) := by rw [pow_succ']; ring
        _ = (β⁻¹) ^ k * Fz := hc1
    have hdiff_inv : α⁻¹ - β⁻¹ ≠ 0 :=
      sub_ne_zero.mpr fun hinv ↦ hdiff (inv_injective hinv)
    have hu₂ : u₂ = 0 := by
      have hsub : (β⁻¹ - α⁻¹) * u₂ = 0 := by linear_combination heqα - heqβ
      have hba : β⁻¹ - α⁻¹ ≠ 0 := fun h0 ↦ hdiff_inv (by linear_combination -h0)
      exact (mul_eq_zero.mp hsub).resolve_left hba
    have hu₁ : u₁ = Fz := by rw [hu₂, mul_zero, sub_zero] at heqα; exact heqα
    obtain ⟨hr0, hr1⟩ := row_mul_sprungHnDisc_val_eq_product A hB (n + 1)
    rw [← hr0, cuspSignedAt_iff_evalDiscHom (R 0) hs,
      ← hr1, cuspSignedAt_iff_evalDiscHom (R 1) hs]
    exact ⟨hu₁, hu₂⟩

section ComplexToPadicComplexEmbedding

open Cardinal IntermediateField

private def boolBitPadicTerm (p : ℕ) [Fact p.Prime] (g : ℕ → Bool) (n : ℕ) : ℤ_[p] :=
  (if g n then (1 : ℤ_[p]) else 0) * (p : ℤ_[p]) ^ n

private lemma padicInt_norm_p_lt_one_aux (p : ℕ) [Fact p.Prime] :
    ‖(p : ℤ_[p])‖ < 1 := by
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private lemma summable_boolBitPadicTerm (p : ℕ) [Fact p.Prime] (g : ℕ → Bool) :
    Summable (boolBitPadicTerm p g) := by
  have hp_lt : ‖(p : ℤ_[p])‖ < 1 := padicInt_norm_p_lt_one_aux p
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖(p : ℤ_[p])‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hp_lt) fun n ↦ ?_
  unfold boolBitPadicTerm
  by_cases h : g n
  · simp [h]
  · simp [h]

private def boolBitPadicSeries (p : ℕ) [Fact p.Prime] (g : ℕ → Bool) : ℤ_[p] :=
  ∑' n : ℕ, boolBitPadicTerm p g n

private lemma boolBitPadicSeries_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (boolBitPadicSeries p) := by
  classical
  intro g₁ g₂ heq
  by_contra hne
  have hex : ∃ n : ℕ, g₁ n ≠ g₂ n := Function.ne_iff.mp hne
  let m : ℕ := Nat.find hex
  have hm_ne : g₁ m ≠ g₂ m := Nat.find_spec hex
  have hm_lt : ∀ k < m, g₁ k = g₂ k := fun k hk ↦ Decidable.byContradiction (Nat.find_min hex hk)
  have hsplit : ∀ g : ℕ → Bool,
      boolBitPadicSeries p g =
        (∑ k ∈ Finset.range m, boolBitPadicTerm p g k) +
          boolBitPadicTerm p g m +
          (p : ℤ_[p]) ^ (m + 1) *
            (∑' j : ℕ, boolBitPadicTerm p (fun j ↦ g (j + (m + 1))) j) := by
    intro g
    have h1 := ((summable_boolBitPadicTerm p g).sum_add_tsum_nat_add (m + 1)).symm
    change boolBitPadicSeries p g = _ at h1
    rw [h1, Finset.sum_range_succ]
    have htail_sum := summable_boolBitPadicTerm p (fun j ↦ g (j + (m + 1)))
    have htail :
        (∑' j : ℕ, boolBitPadicTerm p g (j + (m + 1))) =
          (p : ℤ_[p]) ^ (m + 1) *
            (∑' j : ℕ, boolBitPadicTerm p (fun j ↦ g (j + (m + 1))) j) := by
      rw [← htail_sum.tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      unfold boolBitPadicTerm
      rw [pow_add]
      ring
    rw [htail, add_assoc]
  have hsum_eq :
      (∑ k ∈ Finset.range m, boolBitPadicTerm p g₁ k) =
        ∑ k ∈ Finset.range m, boolBitPadicTerm p g₂ k :=
    Finset.sum_congr rfl fun k hk ↦ by
      unfold boolBitPadicTerm
      rw [hm_lt k (Finset.mem_range.mp hk)]
  let y₁ : ℤ_[p] := ∑' j : ℕ, boolBitPadicTerm p (fun j ↦ g₁ (j + (m + 1))) j
  let y₂ : ℤ_[p] := ∑' j : ℕ, boolBitPadicTerm p (fun j ↦ g₂ (j + (m + 1))) j
  let c₁ : ℤ_[p] := if g₁ m then 1 else 0
  let c₂ : ℤ_[p] := if g₂ m then 1 else 0
  have hsub0 : boolBitPadicSeries p g₁ - boolBitPadicSeries p g₂ = 0 := sub_eq_zero.mpr heq
  rw [hsplit g₁, hsplit g₂, hsum_eq] at hsub0
  have hfac :
      (p : ℤ_[p]) ^ m * ((c₁ - c₂) + (p : ℤ_[p]) * (y₁ - y₂)) = 0 := by
    have htmp : boolBitPadicTerm p g₁ m + (p : ℤ_[p]) ^ (m + 1) * y₁ -
        (boolBitPadicTerm p g₂ m + (p : ℤ_[p]) ^ (m + 1) * y₂) = 0 := by
      linear_combination hsub0
    unfold boolBitPadicTerm at htmp
    change c₁ * (p : ℤ_[p]) ^ m + (p : ℤ_[p]) ^ (m + 1) * y₁ -
        (c₂ * (p : ℤ_[p]) ^ m + (p : ℤ_[p]) ^ (m + 1) * y₂) = 0 at htmp
    calc (p : ℤ_[p]) ^ m * ((c₁ - c₂) + (p : ℤ_[p]) * (y₁ - y₂))
        = c₁ * (p : ℤ_[p]) ^ m + (p : ℤ_[p]) ^ (m + 1) * y₁ -
            (c₂ * (p : ℤ_[p]) ^ m + (p : ℤ_[p]) ^ (m + 1) * y₂) := by
            rw [pow_succ]; ring
      _ = 0 := htmp
  have hpm_ne : (p : ℤ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hunit_zero : (c₁ - c₂) + (p : ℤ_[p]) * (y₁ - y₂) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpm_ne
  have hmod : PadicInt.toZMod ((c₁ - c₂) + (p : ℤ_[p]) * (y₁ - y₂)) = 0 := by
    rw [hunit_zero, map_zero]
  rw [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero] at hmod
  have hc_ne : PadicInt.toZMod (c₁ - c₂) ≠ 0 := by
    dsimp [c₁, c₂]
    cases hg1 : g₁ m <;> cases hg2 : g₂ m
    · exact absurd (hg1.trans hg2.symm) hm_ne
    · simp
    · simp
    · exact absurd (hg1.trans hg2.symm) hm_ne
  exact hc_ne hmod

/-- **Unconditional Existence of a Field Embedding `ℂ →+* ℂ_[p]`** (`0 sorry`):
for every prime `p`, `#ℂ = 𝔠 ≤ #ℂ_[p]`, so any transcendence basis of `ℂ / ℚ` embeds into a
transcendence basis of `ℂ_[p] / ℚ` and extends by algebraic closure of `ℂ_[p]` to a field
homomorphism `ℂ →+* ℂ_[p]`. -/
theorem exists_complex_to_padicComplex_ringHom (p : ℕ) [Fact p.Prime] :
    Nonempty (ℂ →+* ℂ_[p]) := by
  have hinj : Function.Injective (fun g : ℕ → Bool ↦
      SignedReciprocity.includeZ p (boolBitPadicSeries p g)) :=
    (HeckeTrace.include_inj p).comp (boolBitPadicSeries_injective p)
  have hcard_bool : #(ℕ → Bool) = 𝔠 := by
    simp [Cardinal.two_power_aleph0]
  have hcont_le : 𝔠 ≤ #ℂ_[p] := by
    rw [← hcard_bool]
    exact Cardinal.mk_le_of_injective hinj
  have hC_card : #ℂ = 𝔠 := Cardinal.mk_complex
  have hC_uncount : ℵ₀ < #ℂ := by
    rw [hC_card]
    exact Cardinal.aleph0_lt_continuum
  have hCp_uncount : ℵ₀ < #ℂ_[p] := hC_uncount.trans_le (hC_card ▸ hcont_le)
  have hQ_le : #ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ_[p]
  have hs_card : #ℂ = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hQ_le hC_uncount
  have ht_card : #ℂ_[p] = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hQ_le hCp_uncount
  have hst : #s ≤ #t := by
    rw [← hs_card, ← ht_card, hC_card]
    exact hcont_le
  obtain ⟨e⟩ := (Cardinal.le_def s t).mp hst
  have halg : ∀ {F E D : Type} [Field F] [Field E] [Field D]
      [Algebra F E] [Algebra F D] [IsAlgClosed D] {s' : Set E} {t' : Set D}
      (_hs' : IsTranscendenceBasis F ((↑) : s' → E))
      (_ht' : IsTranscendenceBasis F ((↑) : t' → D))
      (_e' : s' ↪ t'), Nonempty (E →ₐ[F] D) := by
    intro F E D _ _ _ _ _ _ s' t' hs' ht' e'
    have hb : AlgebraicIndependent F (((↑) : t' → D) ∘ e') := ht'.1.comp e' e'.injective
    let eAdj : adjoin F (Set.range ((↑) : s' → E)) ≃ₐ[F]
        adjoin F (Set.range (((↑) : t' → D) ∘ e')) :=
      hs'.1.aevalEquivField.symm.trans hb.aevalEquivField
    have _ : Algebra.IsAlgebraic (adjoin F (Set.range ((↑) : s' → E))) E :=
      hs'.isAlgebraic_field
    obtain ⟨φ, _⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
      ((adjoin F (Set.range (((↑) : t' → D) ∘ e'))).val.comp eAdj.toAlgHom)
    exact ⟨φ⟩
  obtain ⟨φ⟩ := halg hs ht e
  exact ⟨φ.toRingHom⟩

end ComplexToPadicComplexEmbedding

end RigidLogBridgeAndFieldEmbedding

end TruthMines.SprungChromaticConjectures
end
