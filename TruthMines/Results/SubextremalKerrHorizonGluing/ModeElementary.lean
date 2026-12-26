module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.NullConstraintSystem

/-! # Exponential, normal coordinate and restriction to the null slice -/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

variable {κ α β γ : ℝ} {m : ℤ} {r s u : Scalar} {f : Field} {a : Profile}

def exponential (a : Profile) (n : ℕ) (z : ℝ) : ℂ :=
  match n with
  | 0 => Complex.exp (a 0 z)
  | k+1 => ∑ i : Fin (k+1), (k.choose i.val : ℂ) *
      exponential a i.val z * a (k-i.val+1) z
termination_by n
decreasing_by exact i.isLt

lemma Represents.exp (hf : Represents κ 0 0 f a) :
    Represents κ 0 0 (fun x => Complex.exp (f x)) (exponential a) := by
  let g := fun x => Complex.exp (f x)
  have hs : ∀ y, band y → Smooth g y := fun y hy =>
    (hf.smooth y hy).mono fun _ hd => hd.cexp
  refine ⟨hs, ?_⟩
  intro n y hy
  have h := hf.smooth y hy
  have he : D 0 g =ᶠ[𝓝 y] g * D 0 f := by
    filter_upwards [h] with w hw
    have hd := (d_line (hw.differentiableAt (by simp)) 0).cexp
    rw [show line w 0 0 = w by simp [line]] at hd
    exact (d_line ((hw.cexp).differentiableAt (by simp)) 0).unique hd
  have he' : ∀ k, normal k (D 0 g) =ᶠ[𝓝 y] normal k (g * D 0 f) := by
    intro k
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [normal_succ, normal_succ]
      filter_upwards [ih.eventually_nhds] with z hz
      change normal k (D 0 g) =ᶠ[𝓝 z] normal k (g * D 0 f) at hz
      exact congrArg (fun A : Vec4 →L[ℝ] ℂ => A (basisVec4 0)) (hz.fderiv_eq (𝕜 := ℝ))
  change normal n g y = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h0 : f y = a 0 (y 2) := by simpa [phase] using hf.coeff 0 y hy
      simp [normal_zero, g, h0, exponential, phase]
    | succ k =>
      rw [show normal (k+1) g = normal k (D 0 g) from Function.iterate_succ_apply _ _ _,
        (he' k).self_of_nhds, (hs y hy).product_at (h.d 0), ← Fin.sum_univ_eq_sum_range,
        exponential, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      rw [ih _ i.isLt, hf.du.coeff _ _ hy,
        show (0 : ℝ) + ↑(k+1) * κ = (0 + i.val * κ) + (0 + κ + (↑(k-i.val) : ℝ) * κ) by
          rw [Nat.cast_sub hi]; push_cast; ring,
        show (0 : ℤ) = 0 + 0 from (zero_add _).symm,
        (phase_add (0 + i.val * κ) (0 + κ + (↑(k-i.val) : ℝ) * κ) 0 0 y)]
      simp only [zero_add]
      ring

lemma Represents.project (hf : Represents κ α m f a) :
    Represents κ α m (fun x => f (projH4 x)) (base (a 0)) := by
  apply Represents.independent
  · intro y hy
    have hc : Tendsto projH4 (𝓝 y) (𝓝 y) := by
      simpa only [projH4_eq_self hy.1] using ((contDiff_projH4 (r := 1)).continuous.tendsto y)
    filter_upwards [hc.eventually (hf.smooth y hy)] with w hw
    exact hw.comp w contDiff_projH4.contDiffAt
  · intro y hy
    simpa [projH4_eq_self hy.1] using hf.coeff 0 y hy
  · intro y _ t
    simp [line, projH4_eq_mkVec4, basisVec4_apply]

namespace Symbol

def project (h : Symbol κ α m r s) :
    Symbol κ α m (fun x => r (projH4 x)) (fun x => s (projH4 x)) :=
  ⟨_, Represents.project h.spec⟩

def inverse (h : Background κ α r) (hne : ∀ x, band x → r x ≠ 0) :
    Background κ (-α) (fun x => (r x)⁻¹) := by
  refine ⟨reciprocal h.val, ?_⟩
  have he : join r (fun _ => 0) = fun y => (r y : ℂ) := rfl
  have hh := Represents.inv h.spec (by rw [he]; simpa using hne)
  rw [he] at hh
  apply hh.congr
  intro y _
  exact Eventually.of_forall fun x => by simp [join, ← Complex.ofReal_inv, Complex.ext_iff]

def realExp (h : Background κ 0 r) : Background κ 0 (fun x => Real.exp (r x)) := by
  refine ⟨exponential h.val, ?_⟩
  apply (Represents.exp h.spec).congr
  intro y _
  exact Eventually.of_forall fun x => by
    change Complex.exp (join r (fun _ => 0) x) = _
    rw [show join r (fun _ => 0) x = (r x : ℂ) from rfl, ← Complex.ofReal_exp]
    rfl

def realNeg (h : Background κ α r) : Background κ α (fun x => -r x) := by
  refine ⟨-h.val, ?_⟩
  simpa using h.spec.neg

def realDiv (h : Background κ α r) (k : Background κ β u)
    (hne : ∀ x, band x → u x ≠ 0) (he : α - β = γ) :
    Background κ γ (fun x => r x / u x) := by
  refine ⟨convolution h.val (reciprocal k.val), ?_⟩
  simp_rw [div_eq_mul_inv]
  exact (h.realMul (k.inverse hne) he).spec

def normalCoord (κ : ℝ) : Background κ (-κ) (fun x => x 0) := by
  refine ⟨fun n _ => if n = 1 then 1 else 0, ?_⟩
  have he : join (fun x => x 0) (fun _ => 0) = fun x => (x 0 : ℂ) := rfl
  unfold Pair
  rw [he]
  have hs : ∀ y, Smooth (fun x => (x 0 : ℂ)) y := fun _ =>
    Eventually.of_forall fun _ => (Complex.ofRealCLM.contDiff.comp (coordCLM4 0).contDiff).contDiffAt
  refine ⟨fun y _ => hs y, ?_⟩
  intro n y hy
  rw [← (hs y).on_line]
  simp only [line, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy.1, basisVec4_apply,
    ↓reduceIte, mul_one, zero_add]
  cases n with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_succ', show deriv (fun t : ℝ => (t : ℂ)) = fun _ => 1 by
      funext t; simpa using (hasDerivAt_id t).ofReal_comp.deriv]
    cases k <;> simp [phase, iteratedDeriv_succ']

end Symbol
end TruthMines.SubextremalKerrHorizonGluing.ModeJet
