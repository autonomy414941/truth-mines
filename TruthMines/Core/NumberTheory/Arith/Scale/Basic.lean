-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine with Arith/Scale/Defs and adapt imports for Lean 4.35.0.
module

public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Shared.ExpScale

/-!
## Sequence fields at a given scale (P4)

Following P4 Section `sec:4`, we encode extraordinarily small values as
zeros in a new field. The field consists of sequences of controlled growth modulo
sequences smaller than every exponential in the scale, with bounds interpreted
on sets large for the ultrafilter.

**Representation convention:** we use a copy of `ℂ` also for this field. Indeed
it is algebraically closed of cardinality continuum. We use an isomorphism
identifying constant sequences of algebraic numbers with the corresponding
algebraic numbers. **Do not** identify general complex numbers with classes
of constant sequences: use the explicit map `σ.ι`.

The structure `Scale` bundles a choice of scale, ultrafilter and presentation
of the quotient as just described; `ScaleExistence` asserts availability for
every sequence and ultrafilter as in P4. The presentation is by the map
`σ.valSeq` which on moderate sequences is a surjective ring hom with exactly
the kernel in P4. Also bundled are data such as `σ.S` for the field of small
parameters, precisely specified as part of this presentation.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.Arith
open Filter

section Predicates

variable (h : ℕ → ℕ) (ultra : Ultrafilter ℕ)

/-- Representatives for the sequence quotient. -/
def ScaleModerate (z : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in ultra, ‖z n‖ ≤ (2 : ℝ) ^ (C * h n)

/-- Representatives of zero in the sequence quotient. -/
def ScaleNegligible (z : ℕ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n in ultra, ‖z n‖ < (2 : ℝ) ^ (-C * h n)

/-- The small parameters of P4 are classes admitting light representatives:
values in some fixed number field, logarithmic heights O(h), on a large set.
We use natural log in the height, giving the same O(h) as base two. -/
def ScaleLight (z : ℕ → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in ultra, z n ∈ F ∧ height (z n) ≤ C * h n

/-- Variant allowing varying number fields of bounded degree. -/
def ScaleLight' (z : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n in ultra,
    IsAlgebraic ℚ (z n) ∧ (minpoly ℚ (z n)).natDegree ≤ d ∧ height (z n) ≤ C * h n

end Predicates

/-- Scale data with a presentation of the sequence field and small parameter fields. -/
structure Scale where
  h : ℕ → ℕ
  pos : ∀ n, 0 < h n
  tends : Tendsto h atTop atTop
  ultra : Ultrafilter ℕ
  ultra_free : (ultra : Filter ℕ) ≤ atTop

  /-- Quotient map, with unspecified values on non-moderate sequences. -/
  valSeq : (ℕ → ℂ) → ℂ
  valSeq_add {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x + y) = valSeq x + valSeq y
  valSeq_mul {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x * y) = valSeq x * valSeq y
  valSeq_surj (w : ℂ) : ∃ x, ScaleModerate h ultra x ∧ valSeq x = w
  valSeq_eq_zero {x} : ScaleModerate h ultra x →
    (valSeq x = 0 ↔ ScaleNegligible h ultra x)

  /-- Embedding by constant sequences; by convention fixes the algebraic numbers. -/
  ι : ℂ →ₐ[qbar] ℂ
  valSeq_const (x : ℂ) : valSeq (fun _ ↦ x) = ι x

  /-- Involution induced by conjugation. -/
  conj : ℂ ≃+* ℂ
  conj_spec {x} : ScaleModerate h ultra x →
    conj (valSeq x) = valSeq (fun n ↦ star (x n))

  /-- Small parameters (P4 S). -/
  S : IntermediateField qbar ℂ
  S_spec (w : ℂ) :
    w ∈ S ↔ ∃ x, ScaleLight h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w

  /-- Allowing varying number fields (P4 S'). -/
  S' : IntermediateField qbar ℂ
  S'_spec (w : ℂ) :
    w ∈ S' ↔ ∃ x, ScaleLight' h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w

namespace Scale

variable (σ : Scale)

abbrev Moderate := ScaleModerate σ.h σ.ultra
abbrev Negligible := ScaleNegligible σ.h σ.ultra
abbrev Light := ScaleLight σ.h σ.ultra
abbrev Light' := ScaleLight' σ.h σ.ultra

/-- `σ.Rep x w` says `x` represents `w` in the sequence quotient. -/
def Rep (x : ℕ → ℂ) (w : ℂ) : Prop := σ.Moderate x ∧ σ.valSeq x = w

end Scale

/-- Availability of the sequence field presentation for every scale and ultrafilter. -/
def ScaleExistence : Prop :=
  ∀ (h : ℕ → ℕ), (∀ n, 0 < h n) → Tendsto h atTop atTop →
  ∀ ultra : Ultrafilter ℕ, (ultra : Filter ℕ) ≤ atTop →
    ∃ σ : Scale, σ.h = h ∧ σ.ultra = ultra

end TruthMines.Core.NumberTheory.Arith

end

/-!
# Sequence field basics

API expressing equalities among sequences in terms of growth.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory

open Real Filter Transcendence

namespace Transcendence.ExpScale

variable {ι : Type*} (s : ExpScale ι)

/-- The subring of moderate sequences. -/
def mildRing : Subalgebra qbar (ι → ℂ) where
  carrier := {x | s.Mild x}
  algebraMap_mem' a := s.mild_const (a : ℂ)
  add_mem' := Mild.add
  mul_mem' := Mild.mul

lemma mem_mildRing (x : ι → ℂ) : x ∈ s.mildRing ↔ s.Mild x := Iff.rfl

/-- Components of moderate sequences. -/
def mildSpec (i : ι) : s.mildRing →ₐ[qbar] ℂ :=
  (Pi.evalAlgHom _ _ i).comp s.mildRing.val

/-- Constant sequences. -/
def mildConst : ℂ →ₐ[qbar] s.mildRing :=
  (Pi.constAlgHom _ _ _).codRestrict _ (fun a ↦ s.mild_const a)

@[simp] lemma mildSpec_const (i : ι) (a : ℂ) : s.mildSpec i (s.mildConst a) = a := rfl


lemma mildSpec_mild (x : s.mildRing) : s.Mild (fun i ↦ s.mildSpec i x) := x.2

lemma mildSpec_ext {x y : s.mildRing} (h : ∀ i, s.mildSpec i x = s.mildSpec i y) : x = y :=
  Subtype.ext (funext h)

variable {s}

lemma mild_star {x : ι → ℂ} : s.Mild (fun i ↦ star (x i)) ↔ s.Mild x := by
  simp only [mild_iff, norm_star]

lemma tiny_star {x : ι → ℂ} : s.Tiny (fun i ↦ star (x i)) ↔ s.Tiny x := by
  simp only [tiny_iff, norm_star]

alias ⟨_, Mild.star⟩ := mild_star
alias ⟨_, Tiny.star⟩ := tiny_star

/-- Pointwise inverses map to inverses whenever both are moderate. -/
lemma mild_map_inv {x y : s.mildRing}
    (h : ∀ i, s.mildSpec i y = (s.mildSpec i x)⁻¹)
    {L : Type*} [Field L] (f : s.mildRing →+* L) :
    f y = (f x)⁻¹ := by
  have hx : x * y * x = x := s.mildSpec_ext fun i ↦ by simp [h]
  have hy : y * x * y = y := s.mildSpec_ext fun i ↦ by
    by_cases hx : s.mildSpec i x = 0 <;> simp [h, hx]
  by_cases h : f x = 0
  · simpa only [map_mul, h, mul_zero, zero_mul, inv_zero] using congrArg f hy.symm
  · exact eq_inv_of_mul_eq_one_right <| mul_right_cancel₀ h <| by
      simpa only [map_mul, one_mul] using congrArg f hx


end Transcendence.ExpScale

namespace Arith

section Given

variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop)

/-- Exponential scale with real parameter the sequence of naturals. -/
def natScale (_t : Tendsto h u atTop) : ExpScale ℕ :=
  ⟨u, _, tendsto_natCast_atTop_atTop.comp _t⟩

lemma natScale_B (n) : (natScale u t).B n = h n := rfl

lemma mild_natScale {x : ℕ → ℂ} :
    (natScale u t).Mild x ↔ ScaleModerate h u x := by
  simp only [ExpScale.mild_iff, natScale_B, ScaleModerate,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ← mul_assoc]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_, fun ⟨c, hc, h⟩ ↦ ⟨_, mul_pos h2 hc, h⟩⟩
  rintro ⟨c, hc, h⟩
  exact ⟨c / log 2, div_pos hc h2, by rw [mul_div_cancel₀ _ h2.ne']; exact h⟩

lemma tiny_natScale {x : ℕ → ℂ} :
    (natScale u t).Tiny x ↔ ScaleNegligible h u x := by
  simp only [ExpScale.tiny_iff_pos, natScale_B, ScaleNegligible,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num), ← mul_assoc, mul_neg]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨fun h c hc ↦ h _ (mul_pos h2 hc), ?_⟩
  intro h c hc
  simpa only [mul_div_cancel₀ _ h2.ne'] using! h (c / log 2) (div_pos hc h2)

end Given


namespace Scale

variable (σ : Scale)

/-- The same scale in exponential growth notation. -/
def s : ExpScale ℕ :=
  natScale σ.ultra (σ.tends.mono_left σ.ultra_free)

@[simp] lemma s_U : σ.s.U = σ.ultra := rfl

@[simp] lemma s_B (n) : σ.s.B n = σ.h n := rfl

variable {x y : ℕ → ℂ} {a b : ℂ}

lemma mild_iff : σ.s.Mild x ↔ σ.Moderate x := mild_natScale ..

lemma tiny_iff : σ.s.Tiny x ↔ σ.Negligible x := tiny_natScale ..

lemma exists_rep (a : ℂ) : ∃ x, σ.Rep x a := σ.valSeq_surj a

lemma rep_const (a : ℂ) : σ.Rep (fun _ ↦ a) (σ.ι a) :=
  ⟨σ.mild_iff.mp (σ.s.mild_const a), σ.valSeq_const a⟩

lemma ι_qbar (a : qbar) : σ.ι a = a := σ.ι.commutes a

lemma rep_qbar (a : qbar) : σ.Rep (fun _ ↦ a) a :=
  by simpa only [ι_qbar] using σ.rep_const a

lemma rep_zero : σ.Rep (fun _ ↦ 0) 0 := σ.rep_qbar 0

lemma rep_one : σ.Rep (fun _ ↦ 1) 1 := σ.rep_qbar 1

lemma moderate_const (a : ℂ) : σ.Moderate (fun _ ↦ a) := (σ.rep_const a).1

variable {σ}

lemma Moderate.mild (hx : σ.Moderate x) : σ.s.Mild x := σ.mild_iff.mpr hx

lemma Negligible.tiny (hx : σ.Negligible x) : σ.s.Tiny x := σ.tiny_iff.mpr hx

lemma Negligible.moderate (hx : σ.Negligible x) : σ.Moderate x :=
  σ.mild_iff.mp hx.tiny.mild


lemma Moderate.add (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n + y n) :=
  σ.mild_iff.mp (hx.mild.add hy.mild)

lemma Moderate.neg (hx : σ.Moderate x) :
    σ.Moderate (fun n ↦ -x n) :=
  σ.mild_iff.mp hx.mild.neg

lemma Moderate.sub (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n - y n) :=
  σ.mild_iff.mp (hx.mild.sub hy.mild)

lemma Moderate.mul (hx : σ.Moderate x) (hy : σ.Moderate y) :
    σ.Moderate (fun n ↦ x n * y n) :=
  σ.mild_iff.mp (hx.mild.mul hy.mild)

lemma Moderate.star (hx : σ.Moderate x) : σ.Moderate (fun n ↦ star (x n)) :=
  σ.mild_iff.mp hx.mild.star

lemma Moderate.congr' (hx : σ.Moderate x) (h : x =ᶠ[↑σ.ultra] y) : σ.Moderate y :=
  σ.mild_iff.mp (hx.mild.congr' h)

lemma Moderate.rep (hx : σ.Moderate x) : σ.Rep x (σ.valSeq x) := ⟨hx, rfl⟩

lemma Rep.moderate (hx : σ.Rep x a) : σ.Moderate x := hx.1

lemma Rep.mild (hx : σ.Rep x a) : σ.s.Mild x := hx.1.mild


lemma Rep.eq (hx : σ.Rep x a) (hy : σ.Rep x b) : a = b := hx.2.symm.trans hy.2

lemma Rep.add (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n + y n) (a + b) :=
  ⟨hx.1.add hy.1, (σ.valSeq_add hx.1 hy.1).trans (congrArg₂ _ hx.2 hy.2)⟩

lemma Rep.mul (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n * y n) (a * b) :=
  ⟨hx.1.mul hy.1, (σ.valSeq_mul hx.1 hy.1).trans (congrArg₂ _ hx.2 hy.2)⟩

lemma Rep.neg (hx : σ.Rep x a) :
    σ.Rep (fun n ↦ -x n) (-a) := by
  simpa only [map_neg, map_one, neg_one_mul] using (σ.rep_const (-1)).mul hx

lemma Rep.sub (hx : σ.Rep x a) (hy : σ.Rep y b) :
    σ.Rep (fun n ↦ x n - y n) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Rep.pow (hx : σ.Rep x a) (k : ℕ) :
    σ.Rep (fun n ↦ x n ^ k) (a ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using σ.rep_one
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hx

lemma Rep.star (hx : σ.Rep x a) :
    σ.Rep (fun n ↦ star (x n)) (σ.conj a) :=
  ⟨hx.1.star, (σ.conj_spec hx.1).symm.trans (congrArg _ hx.2)⟩


lemma Rep.eq_zero (hx : σ.Rep x a) : a = 0 ↔ σ.Negligible x :=
  hx.2 ▸ σ.valSeq_eq_zero hx.1

lemma Rep.eq_zero_tiny (hx : σ.Rep x a) : a = 0 ↔ σ.s.Tiny x :=
  hx.eq_zero.trans σ.tiny_iff.symm

lemma Negligible.rep (hx : σ.Negligible x) : σ.Rep x 0 :=
  ⟨hx.moderate, (σ.valSeq_eq_zero hx.moderate).mpr hx⟩

lemma Rep.eq_iff (hx : σ.Rep x a) (hy : σ.Rep y b) :
    a = b ↔ σ.Negligible (fun n ↦ x n - y n) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero

lemma Rep.eq_iff_tiny (hx : σ.Rep x a) (hy : σ.Rep y b) :
    a = b ↔ σ.s.Tiny (fun n ↦ x n - y n) :=
  sub_eq_zero.symm.trans (hx.sub hy).eq_zero_tiny

lemma Rep.eq_of_eq (hx : σ.Rep x a) (hy : σ.Rep y b)
    (h : x =ᶠ[↑σ.ultra] y) : a = b :=
  (hx.eq_iff_tiny hy).mpr (σ.s.tiny_zero.congr' (h.mono fun _ he ↦ (sub_eq_zero.mpr he).symm))

lemma Rep.congr' (hx : σ.Rep x a) (h : x =ᶠ[↑σ.ultra] y) : σ.Rep y a :=
  let hy := hx.1.congr' h
  ⟨hy, (hx.eq_of_eq hy.rep h).symm⟩

lemma Rep.congr (hx : σ.Rep x a) (h : ∀ n, x n = y n) : σ.Rep y a :=
  hx.congr' (.of_forall h)


lemma Rep.ne_zero (hx : σ.Rep x a) (ha : a ≠ 0) :
    ∀ᶠ n in σ.ultra, x n ≠ 0 :=
  σ.s.ne_zero_of_not_tiny (mt hx.eq_zero_tiny.mpr ha)

lemma Rep.ne (hx : σ.Rep x a) (hy : σ.Rep y b) (h : a ≠ b) :
    ∀ᶠ n in σ.ultra, x n ≠ y n :=
  Ultrafilter.eventually_not.mpr fun h' ↦ h (hx.eq_of_eq hy h')

variable (σ)

/-- Quotient map. -/
def residue : σ.s.mildRing →ₐ[qbar] ℂ where
  toFun x := σ.valSeq x
  map_add' x y := σ.valSeq_add (σ.mild_iff.mp x.2) (σ.mild_iff.mp y.2)
  map_mul' x y := σ.valSeq_mul (σ.mild_iff.mp x.2) (σ.mild_iff.mp y.2)
  map_zero' := σ.rep_zero.2
  map_one' := σ.rep_one.2
  commutes' a := (σ.rep_qbar a).2

lemma rep_residue (x : σ.s.mildRing) :
    σ.Rep (fun i ↦ σ.s.mildSpec i x) (σ.residue x) :=
  ⟨σ.mild_iff.mp x.2, rfl⟩

lemma residue_surjective : Function.Surjective σ.residue := by
  intro a
  obtain ⟨x, hx⟩ := σ.exists_rep a
  exact ⟨⟨x, hx.mild⟩, hx.2⟩

lemma conj_ι (a : ℂ) : σ.conj (σ.ι a) = σ.ι (star a) :=
  (σ.rep_const a).star.eq (σ.rep_const _)

lemma conj_conj (a : ℂ) : σ.conj (σ.conj a) = a := by
  obtain ⟨x, hx⟩ := σ.exists_rep a
  exact (hx.star.star.congr (fun _ ↦ star_star _)).eq hx


variable {σ}

lemma Rep.inv' (hx : σ.Rep x a) (hi : σ.Moderate (fun n ↦ (x n)⁻¹)) :
    σ.Rep (fun n ↦ (x n)⁻¹) a⁻¹ := by
  refine ⟨hi, ?_⟩
  rw [← hx.2]
  exact ExpScale.mild_map_inv (x := ⟨x, hx.mild⟩) (y := ⟨_, hi.mild⟩)
    (fun _ ↦ rfl) σ.residue.toRingHom

lemma Rep.inv (hx : σ.Rep x a) (ha : a ≠ 0) :
    σ.Rep (fun n ↦ (x n)⁻¹) a⁻¹ :=
  hx.inv' (σ.mild_iff.mp (σ.s.mild_inv (mt hx.eq_zero_tiny.mpr ha)))

lemma Rep.div (hx : σ.Rep x a) (hy : σ.Rep y b) (hb : b ≠ 0) :
    σ.Rep (fun n ↦ x n / y n) (a / b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)


variable {ι : Type*} {x : ℕ → ι → ℂ} {a : ι → ℂ} {t : Finset ι}

lemma rep_sum (h : ∀ i ∈ t, σ.Rep (fun n ↦ x n i) (a i)) :
    σ.Rep (fun n ↦ ∑ i ∈ t, x n i) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact σ.rep_zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma rep_prod (h : ∀ i ∈ t, σ.Rep (fun n ↦ x n i) (a i)) :
    σ.Rep (fun n ↦ ∏ i ∈ t, x n i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact σ.rep_one
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))


open MvPolynomial

lemma rep_eval₂ {R : Type*} [CommSemiring R] {f : ℕ → R →+* ℂ} {g : R →+* ℂ}
    (hf : ∀ r, σ.Rep (fun n ↦ f n r) (g r)) (hx : ∀ i, σ.Rep (fun n ↦ x n i) (a i))
    (p : MvPolynomial ι R) :
    σ.Rep (fun n ↦ eval₂ (f n) (x n) p) (eval₂ g a p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [eval₂_C]
    exact hf r
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul (hx i)

lemma rep_aeval (hx : ∀ i, σ.Rep (fun n ↦ x n i) (a i)) (p : MvPolynomial ι qbar) :
    σ.Rep (fun n ↦ aeval (x n) p) (aeval a p) :=
  rep_eval₂ (f := fun _ ↦ algebraMap qbar ℂ) (g := algebraMap qbar ℂ)
    σ.rep_qbar hx p

end Scale
end Arith
end TruthMines.Core.NumberTheory
