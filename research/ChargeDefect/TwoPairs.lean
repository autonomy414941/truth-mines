module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Two parallel pairs and the Weyl kernel

This file checks the row argument after commuting derivatives, including the
differentiation of a proportionality valid only on an open set.  All operations
on four-vectors below are complex bilinear.  Conjugation enters only in the
given real pair norms and the preserved real cross term.

The commutation formula and the existence of the pairs are separate questions.
-/

public section
open Filter Set
open scoped Topology ComplexConjugate

noncomputable section
namespace TruthMines.ChargeDefect

@[ext] structure Four where
  t : ℂ
  x : ℂ
  y : ℂ
  z : ℂ

/-- Electric entries of one complex two-form of a specified duality. -/
@[ext] structure Row where
  a : ℂ
  b : ℂ
  c : ℂ

def origin : Four := ⟨0, 0, 0, 0⟩

def emptyRow : Row := ⟨0, 0, 0⟩

def scale (z : ℂ) (P : Four) : Four := ⟨z*P.t, z*P.x, z*P.y, z*P.z⟩

def diff (P Q : Four) : Four := ⟨P.t-Q.t, P.x-Q.x, P.y-Q.y, P.z-Q.z⟩

def lor (P Q : Four) : ℂ := -P.t*Q.t + P.x*Q.x + P.y*Q.y + P.z*Q.z

def square (P : Four) : ℂ := lor P P

def invariant (E : Row) : ℂ := E.a^2 + E.b^2 + E.c^2

/-- Raised contraction with a self-dual or anti-self-dual form.
The two choices of j with j² = -1 interchange the dualities. -/
def contract (j : ℂ) (E : Row) (P : Four) : Four :=
  ⟨E.a*P.x + E.b*P.y + E.c*P.z,
   E.a*P.t + j*(E.b*P.z - E.c*P.y),
   E.b*P.t + j*(E.c*P.x - E.a*P.z),
   E.c*P.t + j*(E.a*P.y - E.b*P.x)⟩

def recover (j : ℂ) (P W : Four) : Row :=
  ⟨P.t*W.x + j*(P.y*W.z - P.z*W.y) - P.x*W.t,
   P.t*W.y + j*(P.z*W.x - P.x*W.z) - P.y*W.t,
   P.t*W.z + j*(P.x*W.y - P.y*W.x) - P.z*W.t⟩

theorem contract_twice {j : ℂ} (hj : j^2 = -1) (E : Row) (P : Four) :
    contract j E (contract j E P) = scale (invariant E) P := by
  ext <;> simp only [contract, scale, invariant]
  · ring
  · linear_combination
      (E.a*E.b*P.y + E.a*E.c*P.z - (E.b^2 + E.c^2)*P.x) * hj
  · linear_combination
      (E.b*E.c*P.z + E.b*E.a*P.x - (E.c^2 + E.a^2)*P.y) * hj
  · linear_combination
      (E.c*E.a*P.x + E.c*E.b*P.y - (E.a^2 + E.b^2)*P.z) * hj

theorem recover_contract {j : ℂ} (hj : j^2 = -1) (E : Row) (P : Four) :
    recover j P (contract j E P) =
      ⟨-square P * E.a, -square P * E.b, -square P * E.c⟩ := by
  ext <;> simp only [recover, contract, square, lor]
  · linear_combination
      ((P.y^2 + P.z^2)*E.a - P.x*(P.y*E.b + P.z*E.c)) * hj
  · linear_combination
      ((P.z^2 + P.x^2)*E.b - P.y*(P.z*E.c + P.x*E.a)) * hj
  · linear_combination
      ((P.x^2 + P.y^2)*E.c - P.z*(P.x*E.a + P.y*E.b)) * hj

theorem contract_injective {j : ℂ} (hj : j^2 = -1) {E : Row} (he : invariant E ≠ 0) :
    Function.Injective (contract j E) := by
  intro P Q h
  have h' := congrArg (contract j E) h
  rw [contract_twice hj, contract_twice hj] at h'
  exact Four.ext (mul_left_cancel₀ he (congrArg Four.t h'))
    (mul_left_cancel₀ he (congrArg Four.x h'))
    (mul_left_cancel₀ he (congrArg Four.y h'))
    (mul_left_cancel₀ he (congrArg Four.z h'))

theorem row_kernel_null {j : ℂ} (hj : j^2 = -1) {C : Row} {P : Four}
    (hc : C ≠ emptyRow) (hp : contract j C P = origin) :
    square P = 0 := by
  by_contra hn
  apply hc
  have h := recover_contract hj C P
  rw [hp] at h
  have h0 : recover j P origin = emptyRow := by
    ext <;> simp [recover, origin, emptyRow]
  rw [h0] at h
  have ns : -square P ≠ 0 := neg_ne_zero.mpr hn
  exact Row.ext ((mul_eq_zero.mp (congrArg Row.a h.symm)).resolve_left ns)
    ((mul_eq_zero.mp (congrArg Row.b h.symm)).resolve_left ns)
    ((mul_eq_zero.mp (congrArg Row.c h.symm)).resolve_left ns)

theorem contract_scale (j : ℂ) (E : Row) (s : ℂ) (V : Four) :
    contract j E (scale s V) = scale s (contract j E V) := by
  ext <;> simp only [contract, scale] <;> ring

theorem contract_diff (j : ℂ) (E : Row) (V W : Four) :
    contract j E (diff V W) = diff (contract j E V) (contract j E W) := by
  ext <;> simp only [contract, diff] <;> ring

theorem square_diff (S V : Four) (z w : ℂ) :
    square (diff (scale z V) (scale w S)) =
      z^2 * square V + w^2 * square S - 2*z*w*lor S V := by
  simp only [square, lor, diff, scale]
  ring

theorem two_pairs_factor {j : ℂ} (hj : j^2 = -1)
    {S V R : Four} {C : Row} {z w : ℂ} {b : ℝ}
    (hs : square S = 1 - z * conj z)
    (hv : square V = -(w * conj w))
    (hb : 2 * lor S V = (2:ℂ) * b - z * conj w - w * conj z)
    (hcs : contract j C S = scale z R)
    (hcv : contract j C V = scale w R) (hc : C ≠ emptyRow) :
    w * (w - (2:ℂ) * b * z) = 0 := by
  have h : contract j C (diff (scale z V) (scale w S)) = origin := by
    rw [contract_diff, contract_scale, contract_scale, hcv, hcs]
    ext <;> simp only [diff, scale, origin] <;> ring
  have hn := row_kernel_null hj hc h
  rw [square_diff, hs, hv] at hn
  linear_combination hn + z * w * hb


/-- The raised gradient in an arbitrary frame with timelike first member. -/
def frameGradient {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : Fin 4 → X) (f : X → ℂ) (p : X) : Four :=
  ⟨-(fderiv ℝ f p) (e 0), (fderiv ℝ f p) (e 1),
    (fderiv ℝ f p) (e 2), (fderiv ℝ f p) (e 3)⟩

theorem square_scale (c : ℂ) (S : Four) :
    square (scale c S) = c^2 * square S := by
  simp only [square, lor, scale]
  ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem not_proportional {j : ℂ} (hj : j^2 = -1) {S V : Four}
    {E : Row} {z w : X → ℂ} {p : X} {e : Fin 4 → X}
    (he : invariant E ≠ 0) (hV : V ≠ origin)
    (hz : DifferentiableAt ℝ z p)
    (hdz : frameGradient e z p = contract j E S)
    (hdw : frameGradient e w p = contract j E V)
    (hs : square S = 1 - z p * conj (z p))
    (hv : square V = -(w p * conj (w p))) (c : ℝ) :
    ¬ (w =ᶠ[𝓝 p] fun q => (c : ℂ) * z q) := by
  intro hw
  have heq : V = scale (c : ℂ) S := by
    apply contract_injective hj he
    rw [contract_scale, ← hdw, ← hdz]
    simp only [frameGradient, hw.fderiv_eq, fderiv_const_mul hz,
      smul_apply, smul_eq_mul, scale, mul_neg]
  have hw' : w p = (c : ℂ) * z p := hw.eq_of_nhds
  rw [heq, square_scale, hs, hw', map_mul, Complex.conj_ofReal] at hv
  have hc : (c : ℂ)^2 = 0 := by linear_combination hv
  have hc0 : (c : ℂ) = 0 := by simpa using hc
  apply hV
  rw [heq, hc0]
  ext <;> simp [scale, origin]

omit [NormedSpace ℝ X] in
private lemma row_near {p : X} {C : X → Row} (hc : C p ≠ emptyRow)
    (ha : ContinuousAt (fun q => (C q).a) p)
    (hb : ContinuousAt (fun q => (C q).b) p)
    (hd : ContinuousAt (fun q => (C q).c) p) :
    ∀ᶠ q in 𝓝 p, C q ≠ emptyRow := by
  by_cases h1 : (C p).a = 0
  · by_cases h2 : (C p).b = 0
    · have h3 : (C p).c ≠ 0 := fun h => hc (Row.ext h1 h2 h)
      exact (hd.eventually_ne h3).mono fun _ h hq => h (congrArg Row.c hq)
    exact (hb.eventually_ne h2).mono fun _ h hq => h (congrArg Row.b hq)
  exact (ha.eventually_ne h1).mono fun _ h hq => h (congrArg Row.a hq)

/-- Vanishing of each self-dual Weyl row once the two commuted equations,
the first derivatives of both potentials and the three pair products hold
on an open set with non-null electromagnetic field.  The right-hand side
of the commuted equation may depend on the point and on the chosen row.
For the geometric application the potentials are conjugated. The Weyl
row uses j and the Maxwell gradient uses the opposite duality k = -j. -/
theorem two_pairs_row_zero {j k : ℂ} (hj : j^2 = -1) (hk : k^2 = -1)
    {U : Set X} (ho : IsOpen U)
    {C E : X → Row} {S V R : X → Four} {z w : X → ℂ} {b : ℝ}
    {e : X → Fin 4 → X}
    (ha : ContinuousOn (fun q => (C q).a) U)
    (hb : ContinuousOn (fun q => (C q).b) U)
    (hc : ContinuousOn (fun q => (C q).c) U)
    (hz : DifferentiableOn ℝ z U) (hw : ContinuousOn w U)
    (he : ∀ p ∈ U, invariant (E p) ≠ 0)
    (hV : ∀ p ∈ U, V p ≠ origin)
    (hdz : ∀ p ∈ U, frameGradient (e p) z p = contract k (E p) (S p))
    (hdw : ∀ p ∈ U, frameGradient (e p) w p = contract k (E p) (V p))
    (hs : ∀ p ∈ U, square (S p) = 1 - z p * conj (z p))
    (hv : ∀ p ∈ U, square (V p) = -(w p * conj (w p)))
    (hb0 : ∀ p ∈ U, 2 * lor (S p) (V p) =
      (2:ℂ) * b - z p * conj (w p) - w p * conj (z p))
    (hcs : ∀ p ∈ U, contract j (C p) (S p) = scale (z p) (R p))
    (hcv : ∀ p ∈ U, contract j (C p) (V p) = scale (w p) (R p))
    {p : X} (hp : p ∈ U) : C p = emptyRow := by
  by_contra hn
  have near : ∀ᶠ q in 𝓝 p, C q ≠ emptyRow := row_near hn
    ((ha p hp).continuousAt (ho.mem_nhds hp))
    ((hb p hp).continuousAt (ho.mem_nhds hp))
    ((hc p hp).continuousAt (ho.mem_nhds hp))
  have np (q : X) (hq : q ∈ U) (c : ℝ) :=
    not_proportional hk (he q hq) (hV q hq)
      (hz.differentiableAt (ho.mem_nhds hq))
      (hdz q hq) (hdw q hq) (hs q hq) (hv q hq) c
  have factor : ∀ᶠ q in 𝓝 p, w q * (w q - (2:ℂ) * b * z q) = 0 := by
    filter_upwards [ho.eventually_mem hp, near] with q hq hC
    exact two_pairs_factor hj (hs q hq) (hv q hq) (hb0 q hq) (hcs q hq) (hcv q hq) hC
  apply np p hp 0
  filter_upwards [ho.eventually_mem hp, eventually_eventually_nhds.mpr factor] with q hq hf
  simp only [Complex.ofReal_zero, zero_mul]
  by_contra hwq
  apply np q hq (2 * b)
  have hne := ((hw q hq).continuousAt (ho.mem_nhds hq)).eventually_ne hwq
  filter_upwards [hne, hf] with y hy hprod
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hy)

end TruthMines.ChargeDefect
end
end
