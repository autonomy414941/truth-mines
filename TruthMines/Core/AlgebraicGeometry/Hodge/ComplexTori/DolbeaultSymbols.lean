module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultDifferential
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierSynthesis
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier symbols of the native Dolbeault operator

Nonzero-frequency contraction uses a vector chosen explicitly from the
integral basis. A lower bound on the imaginary part of the symbol on this
vector gives a uniform quantitative bound on the normalized contraction.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

namespace TorusDolbeaultSymbols

open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open ContinuousAlternatingMap Fin
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Left exterior multiplication by a one-form. -/
@[expose]
public def leftWedge (ξ : E →L[ℝ] ℂ) (a : Alt k E) : Alt (k+1) E :=
  alternatizeUncurryFin (ξ.smulRight a)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The standard alternating sum for left exterior multiplication. -/
public theorem leftWedge_apply (ξ : E →L[ℝ] ℂ) (a : Alt k E) (v : Fin (k+1) → E) :
    leftWedge ξ a v = ∑ i : Fin (k+1), (-1 : ℤ)^(i : ℕ) • (ξ (v i) * a (i.removeNth v)) := by
  simp only [leftWedge, alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem leftWedge_curryLeft (ξ : E →L[ℝ] ℂ) (a : Alt (k+1) E) (z : E) :
    (leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z) = ξ z • a := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply, leftWedge_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  have hremove (i : Fin (k + 1)) :
      i.succ.removeNth (Matrix.vecCons z v) = Matrix.vecCons z (i.removeNth v) :=
    Fin.cons_comp_succ_succAbove z v i
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Fin.tail_vecCons, Fin.val_succ, Matrix.cons_val_succ, hremove, pow_succ, mul_neg,
    mul_one, neg_smul, Finset.sum_neg_distrib]
  abel

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem norm_leftWedge_le (ξ : E →L[ℝ] ℂ) (a : Alt k E) :
    ‖leftWedge ξ a‖ ≤ ((k : ℝ) + 1) * ‖ξ‖ * ‖a‖ := by
  have hn : ‖ξ.smulRight a‖ ≤ ‖ξ‖ * ‖a‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc
      ‖ξ v‖ * ‖a‖ ≤ (‖ξ‖ * ‖v‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (ξ.le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  unfold leftWedge
  exact (norm_alternatizeUncurryFin_le (ξ.smulRight a)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (by positivity))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Left exterior multiplication is bounded and complex-linear. -/
public def leftWedgeCLM (ξ : E →L[ℝ] ℂ) : Alt k E →L[ℂ] Alt (k+1) E := by
  let W : Alt k E →ₗ[ℂ] Alt (k+1) E :=
    { toFun := leftWedge ξ
      map_add' a b := by
        ext v
        simp only [leftWedge_apply, ContinuousAlternatingMap.add_apply, mul_add,
          smul_add, Finset.sum_add_distrib]
      map_smul' c a := by
        ext v
        simp only [RingHom.id_apply, leftWedge_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, zsmul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  exact W.mkContinuous (((k : ℝ)+1) * ‖ξ‖) (norm_leftWedge_le ξ)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The continuous operator acts by ordinary exterior multiplication. -/
public theorem leftWedgeCLM_apply (ξ : E →L[ℝ] ℂ) (a : Alt k E) :
    leftWedgeCLM ξ a = leftWedge ξ a := by
  unfold leftWedgeCLM
  rfl

/-- Insertion of the antiholomorphic component of a tangent vector. -/
@[expose]
public def antiInterior (z : E) (a : Alt (k+1) E) : Alt k E :=
  (1/2 : ℂ) • (a.curryLeft z + Complex.I • a.curryLeft (Complex.I • z))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem norm_curry_eval_le (z : E) (a : Alt (k+1) E) :
    ‖a.curryLeft z‖ ≤ ‖a‖ * ‖z‖ := by
  simpa only [ContinuousAlternatingMap.norm_curryLeft] using (a.curryLeft).le_opNorm z

omit [IsScalarTower ℝ ℂ E] in
theorem norm_antiInterior_le (z : E) (a : Alt (k+1) E) :
    ‖antiInterior z a‖ ≤ ‖a‖ * ‖z‖ := by
  unfold antiInterior
  rw [norm_smul, Complex.norm_div, norm_one]
  simp only [Complex.norm_ofNat]
  have hA := norm_curry_eval_le z a
  have hB := norm_curry_eval_le (Complex.I • z) a
  rw [norm_smul, Complex.norm_I, one_mul] at hB
  calc
    _ ≤ (1/2 : ℝ) * (‖a.curryLeft z‖ + ‖Complex.I • a.curryLeft (Complex.I • z)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      linarith

theorem I_smul_complex_components (c : ℂ) (z : E) :
    Complex.I • (c • z) = c.re • (Complex.I • z) - c.im • z := by
  rw [DerivativeTypes.complex_smul_components c z, smul_add,
    smul_comm Complex.I c.re z, smul_comm Complex.I c.im (Complex.I • z),
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]

public theorem conj_components (c : ℂ) : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem antiInterior_smul_arg (c : ℂ) (z : E) (a : Alt (k+1) E) :
    antiInterior (c • z) a = (starRingEnd ℂ) c • antiInterior z a := by
  ext v
  simp only [antiInterior]
  rw [I_smul_complex_components c z, DerivativeTypes.complex_smul_components c z]
  simp only [map_add, map_sub, map_smul, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    smul_eq_mul, Complex.real_smul, conj_components]
  ring_nf
  rw [Complex.I_sq]
  ring

omit [IsScalarTower ℝ ℂ E] in
public theorem antiInterior_koszul
    (ξ : E →L[ℝ] ℂ) (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z)
    (a : Alt (k+1) E) (z : E) :
    antiInterior z (leftWedge ξ a) + leftWedge ξ (antiInterior z a) = ξ z • a := by
  have hg (u : E) :
      (leftWedgeCLM ξ) (a.curryLeft u) = leftWedge ξ (a.curryLeft u) := rfl
  have hW : leftWedge ξ (antiInterior z a) =
      (1/2 : ℂ) • (leftWedge ξ (a.curryLeft z) +
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    change (leftWedgeCLM ξ) (antiInterior z a) = _
    simp only [antiInterior, map_smul, map_add, hg]
  let A := (leftWedge ξ a).curryLeft z + Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)
  let B := leftWedge ξ (a.curryLeft z) + Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))
  have hr : A + B = ξ z • a + Complex.I • (ξ (Complex.I • z) • a) := by
    calc
      _ = ((leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z)) +
          Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z) +
            leftWedge ξ (a.curryLeft (Complex.I • z))) := by
        simp only [A, B, smul_add]
        abel
      _ = _ := by rw [leftWedge_curryLeft, leftWedge_curryLeft]
  calc
    _ = (1/2 : ℂ) • A + (1/2 : ℂ) • B := by
      rw [antiInterior, hW]
    _ = (1/2 : ℂ) • (A + B) := (smul_add (1/2 : ℂ) A B).symm
    _ = ξ z • a := by
      rw [hr, hξ]
      ext u
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring

theorem phase_cancel (t : ℝ) :
    Complex.exp (t • Complex.I) * Complex.exp ((-t) • Complex.I) = 1 := by
  rw [← Complex.exp_add, ← add_smul, add_neg_cancel, zero_smul, Complex.exp_zero]

theorem phase_conj_neg (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((-t) • Complex.I)) = Complex.exp (t • Complex.I) := by
  rw [← Complex.exp_conj]
  simp [Complex.real_smul]

omit [IsScalarTower ℝ ℂ E] in
public theorem eval_curry_rotate (a : Alt (k+1) E) (s : ℂ)
    (ha : ∀ (v : Fin (k+1) → E) (t : ℝ), a (rotateSlots v t) =
      Complex.exp (t • s) * a v) (z : E) (v : Fin k → E) (t : ℝ) :
    a.curryLeft z (rotateSlots v t) =
      Complex.exp (t • s) * a.curryLeft (Complex.exp ((-t) • Complex.I) • z) v := by
  have h : rotateSlots (Matrix.vecCons (Complex.exp ((-t) • Complex.I) • z) v) t =
      Matrix.vecCons z (rotateSlots v t) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [rotateSlots, Matrix.cons_val_zero, smul_smul, phase_cancel, one_smul]
    · simp only [rotateSlots, Matrix.cons_val_succ]
  simpa only [curryLeft_apply_apply, h] using
    ha (Matrix.vecCons (Complex.exp ((-t) • Complex.I) • z) v) t

theorem antiInterior_rotationCharacter (a : Alt (k+1) E) (s : ℂ)
    (ha : ∀ (v : Fin (k+1) → E) (t : ℝ), a (rotateSlots v t) =
      Complex.exp (t • s) * a v) (z : E) (v : Fin k → E) (t : ℝ) :
    antiInterior z a (rotateSlots v t) = Complex.exp (t • (s + Complex.I)) * antiInterior z a v := by
  have h : antiInterior z a (rotateSlots v t) =
      Complex.exp (t • s) * antiInterior (Complex.exp ((-t) • Complex.I) • z) a v := by
    simp only [antiInterior, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      smul_eq_mul, eval_curry_rotate a s ha z v t, eval_curry_rotate a s ha (Complex.I • z) v t]
    rw [smul_comm (Complex.exp ((-t) • Complex.I)) Complex.I z]
    ring
  rw [h, antiInterior_smul_arg, ContinuousAlternatingMap.smul_apply, phase_conj_neg, smul_eq_mul,
    smul_add, Complex.exp_add, mul_assoc]

/-- Antiholomorphic insertion preserves holomorphic degree. -/
public theorem antiInterior_weight (a : Alt (k+1) E) (p : ℕ)
    (ha : K a = weight (k+1) p • a) (z : E) :
    K (antiInterior z a) = weight k p • antiInterior z a := by
  apply (hodgeWeight_iff_rotationCharacter (antiInterior z a) p).2
  intro v t
  have he : weight (k+1) p + Complex.I = weight k p := by
    simp only [weight, Nat.cast_add, Nat.cast_one]
    ring
  rw [← he]
  exact antiInterior_rotationCharacter a (weight (k+1) p)
    ((hodgeWeight_iff_rotationCharacter a p).1 ha) z v t

theorem nonmatching_weight_vanishes (a : Alt k E) (p : ℕ) (hp : k < p)
    (ha : K a = weight k p • a) : a = 0 := by
  let x (j : ℕ) := isolateWeight K k j a
  have hs : (∑ j ∈ Finset.range (k+1), x j) = a := (K_split a).1
  have he (j : ℕ) : K (x j) = weight k j • x j := (K_split a).2 j
  have hvan : (∑ j ∈ Finset.range (k+1), (weight k j - weight k p) • x j) = 0 := by
    calc
      _ = (∑ j ∈ Finset.range (k+1), K (x j)) -
          ∑ j ∈ Finset.range (k+1), weight k p • x j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact (sub_smul (weight k j) (weight k p) (x j)).trans
          (congrArg (fun y => y - weight k p • x j) (he j).symm)
      _ = K a - weight k p • a := by rw [← _root_.map_sum, ← Finset.smul_sum, hs]
      _ = 0 := by rw [ha, sub_self]
  have hz (i : ℕ) (hi : i ∈ Finset.range (k+1)) : x i = 0 := by
    have hz' := congrArg (fun f => isolateWeight K k i f) hvan
    rw [_root_.map_sum, _root_.map_zero, Finset.sum_eq_single i] at hz'
    · rw [_root_.map_smul,
        isolateWeight_eq_of_eigen K k i i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) (he i),
        ite_eq_left rfl] at hz'
      have hw : weight k i - weight k p ≠ 0 := by
        intro hh
        have h' : (i : ℂ) = (p : ℂ) := by
          have h1 := (sub_eq_zero.1 hh)
          simp only [weight, mul_right_inj' Complex.I_ne_zero, sub_left_inj] at h1
          linear_combination h1 / 2
        have hi' : i = p := by exact_mod_cast h'
        exact (Nat.ne_of_lt ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans_lt hp)) hi'
      exact (smul_eq_zero.1 hz').resolve_left hw
    · intro j hj hji
      rw [_root_.map_smul,
        isolateWeight_eq_of_eigen K k i j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) (he j),
        ite_eq_right hji, smul_zero]
    · exact fun hni => (hni hi).elim
  rw [← hs]
  exact Finset.sum_eq_zero hz

/-- Antiholomorphic insertion kills a purely holomorphic covector. -/
public theorem antiInterior_holomorphic_zero (a : Alt (k+1) E)
    (ha : K a = weight (k+1) (k+1) • a) (z : E) : antiInterior z a = 0 :=
  nonmatching_weight_vanishes _ (k+1) (Nat.lt_succ_self k) (antiInterior_weight a _ ha z)

end
end TorusDolbeaultSymbols

namespace TorusLefschetz

open TorusHodge TorusDolbeaultSymbols

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit alternating covector in degree zero. -/
@[expose]
public def unitCov : Alt 0 E := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)

public theorem leftWedge_unit (ξ : E →L[ℝ] ℂ) (v : Fin 1 → E) :
    leftWedge ξ unitCov v = ξ (v 0) := by
  rw [leftWedge_apply, Fin.sum_univ_one]
  simp [unitCov]

public theorem leftWedge_pair_unit (ξ η : E →L[ℝ] ℂ) (v : Fin 2 → E) :
    leftWedge ξ (leftWedge η unitCov) v = ξ (v 0) * η (v 1) - ξ (v 1) * η (v 0) := by
  rw [leftWedge_apply, Fin.sum_univ_two]
  simp only [leftWedge_unit, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul, sub_eq_add_neg]
  rfl

end
end TorusLefschetz

namespace TorusDolbeaultModes

open TruthMines.Core.AlgebraicGeometry.Hodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols DerivativeTypes
open TorusFourierSynthesis TorusFourierWeights ContinuousAlternatingMap
open scoped ContDiff

noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] {k : ℕ}
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)

/-- The antiholomorphic part of the logarithmic derivative of the character. -/
@[expose]
public def etaMode (m : ι → ℤ) : E →L[ℝ] ℂ := minusPart (modeLinear L b m)

/-- The antiholomorphic logarithmic derivative of a real-phase character. -/
@[expose] public def realEtaMode (r : ι → ℝ) : E →L[ℝ] ℂ :=
  minusPart (realModeLinear L b r)

public theorem realEtaMode_im (r : ι → ℝ) (x : E) :
    (realEtaMode L b r x).im = Real.pi * (∑ j, r j * (b.ofZLatticeBasis ℝ L).coord j x) := by
  simp only [realEtaMode, minusPart, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, Slots.J_apply, smul_eq_mul, Complex.mul_im, Complex.add_im,
    Complex.add_re, Complex.div_re, Complex.div_im, Complex.one_re, Complex.one_im,
    Complex.normSq_ofNat, Complex.I_re, Complex.I_im,realModeLinear_re,realModeLinear_im,zero_mul,one_mul,
    zero_add,add_zero,realModeReal_apply]
  norm_num [Complex.mul_re,Complex.mul_im,realModeLinear_re]
  ring

public theorem realEtaMode_I (r : ι → ℝ) (x : E) :
    realEtaMode L b r (Complex.I • x) = -Complex.I * realEtaMode L b r x := by
  rw [realEtaMode,minusPart_complex_smul,Complex.conj_I]
  rfl


public theorem realEtaMode_antilinear (r : ι → ℝ) (c : ℂ) (x : E) :
    realEtaMode L b r (c • x) = (starRingEnd ℂ) c * realEtaMode L b r x :=
  minusPart_complex_smul (realModeLinear L b r) c x

public theorem etaMode_eq_real (m : ι → ℤ) :
    etaMode L b m = realEtaMode L b (fun i => (m i : ℝ)) := by
  have he : modeLinear L b m = realModeLinear L b (fun i => (m i : ℝ)) := by
    ext x
    apply Complex.ext
    · rw [modeLinear_re, realModeLinear_re]
    · simp only [modeLinear_im, realModeLinear_im, realModeReal_apply, modeReal_apply,
        Module.Basis.equivFun_apply, Module.Basis.coord_apply]
  rw [etaMode, realEtaMode, he]

omit [FiniteDimensional ℝ E] in
public theorem smear_minusPart (l : E →L[ℝ] ℂ) (a : Alt k E) :
    minusPart (l.smulRight a) = (minusPart l).smulRight a := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [minusPart, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_add, add_smul,
    smul_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- On a pure covector the projection of the symbol is wedge by its antiholomorphic part. -/
public theorem boundedWeight_wedgeOne (p : ℕ) (hp : p ≤ k) (l : E →L[ℝ] ℂ)
    (a : Alt k E) (ha : K a = weight k p • a) :
    boundedWeight p (leftWedge l a) = leftWedge (minusPart l) a := by
  let B := l.smulRight a
  have hB (v : E) : K (B v) = weight k p • B v := by
    simp only [B, ContinuousLinearMap.smulRight_apply, map_smul, ha, smul_smul, mul_comm]
  have hpositive := alternatize_plusPart_weight B p hB
  have hnegative := alternatize_minusPart_weight B p hB
  have heq : leftWedge l a = alternatizeUncurryFin (plusPart B) +
      alternatizeUncurryFin (minusPart B) := by
    rw [← alternatizeUncurryFin_add, sum_parts]
    rfl
  rw [heq, map_add, boundedWeight_eq, boundedWeight_eq,
    isolateWeight_eq_of_eigen K (k+1) p (p+1) (Nat.succ_le_succ hp) hpositive,
    isolateWeight_eq_of_eigen K (k+1) p p (Nat.le_succ_of_le hp) hnegative]
  simp only [Nat.succ_ne_self, ite_false, ite_true, zero_add]
  unfold B leftWedge
  rw [smear_minusPart]

end
end TorusDolbeaultModes

namespace TorusModeVector

open scoped BigOperators

noncomputable section
variable {E ι : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ E]

/-- Direction associated to arbitrary real frequency coordinates in a real basis. -/
@[expose] public def realModeDirection (b : Module.Basis ι ℝ E) (r : ι → ℝ) : E :=
  ∑ j, r j • b j

@[expose] public def realSquares (r : ι → ℝ) : ℝ :=
  ∑ j, (r j)^2

def modeDirection (b : Module.Basis ι ℝ E) (m : ι → ℤ) : E :=
  realModeDirection b (fun i => (m i : ℝ))

def squares (m : ι → ℤ) : ℝ :=
  realSquares (fun i => (m i : ℝ))

@[expose] public def basisNormSum (b : Module.Basis ι ℝ E) : ℝ :=
  ∑ j, ‖b j‖

/-- Normalize a direction for contraction by an antilinear covector. -/
@[expose] public def normalizedContraction (ξ : E →L[ℝ] ℂ) (v : E) : E :=
  (starRingEnd ℂ) ((ξ v)⁻¹) • v

def contractionDirection (b : Module.Basis ι ℝ E)
    (eta : (ι → ℤ) → E →L[ℝ] ℂ) (m : ι → ℤ) : E :=
  normalizedContraction (eta m) (modeDirection b m)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem modeDirection_zero (b : Module.Basis ι ℝ E) :
    modeDirection b (0 : ι → ℤ) = 0 := by
  simp [modeDirection, realModeDirection]

omit [IsScalarTower ℝ ℂ E] in
theorem contractionDirection_zero (b : Module.Basis ι ℝ E)
    (eta : (ι → ℤ) → E →L[ℝ] ℂ) :
    contractionDirection b eta (0 : ι → ℤ) = 0 := by
  simp [contractionDirection, normalizedContraction, modeDirection_zero]

theorem abs_intCast_le_square (a : ℤ) : |(a : ℝ)| ≤ (a : ℝ)^2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hOne : 1 ≤ |(a : ℝ)| := by
    rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ ha with hn | hp
    · rw [abs_of_nonpos (hn.trans (by norm_num))]
      linarith
    · simpa only [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hp)] using hp
  calc
    |(a : ℝ)| = |(a : ℝ)| * 1 := (mul_one _).symm
    _ ≤ |(a : ℝ)| * |(a : ℝ)| := mul_le_mul_of_nonneg_left hOne (abs_nonneg _)
    _ = (a : ℝ)^2 := by rw [← pow_two, sq_abs]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem realModeDirection_coord (b : Module.Basis ι ℝ E) (r : ι → ℝ) (j : ι) :
    b.coord j (realModeDirection b r) = r j := by
  classical
  simp [realModeDirection, Module.Basis.coord_apply, Finsupp.single_apply]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem modeDirection_coord (b : Module.Basis ι ℝ E) (m : ι → ℤ) (j : ι) :
    b.coord j (modeDirection b m) = (m j : ℝ) :=
  realModeDirection_coord b _ j

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem realModeDirection_norm_le_of (b : Module.Basis ι ℝ E) (r : ι → ℝ)
    (C : ℝ) (hC : ∀ j, |r j| ≤ C) :
    ‖realModeDirection b r‖ ≤ C * basisNormSum b := by
  calc
    ‖realModeDirection b r‖ ≤ ∑ j, ‖r j • b j‖ := norm_sum_le _ _
    _ ≤ ∑ j, C * ‖b j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _)
    _ = C * basisNormSum b := by rw [basisNormSum, Finset.mul_sum]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem modeDirection_norm_le (b : Module.Basis ι ℝ E) (m : ι → ℤ) :
    ‖modeDirection b m‖ ≤ squares m * basisNormSum b :=
  realModeDirection_norm_le_of b _ _ (fun j =>
    (abs_intCast_le_square (m j)).trans
      (Finset.single_le_sum (fun i _ => sq_nonneg (m i : ℝ)) (Finset.mem_univ j)))

theorem squares_pos_of_ne_zero {m : ι → ℤ} (hm : m ≠ 0) : 0 < squares m := by
  have h : ∃ j, m j ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  obtain ⟨j,hj⟩ := h
  have hj' : (m j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hp : 0 < (m j : ℝ)^2 := sq_pos_of_ne_zero hj'
  exact hp.trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (m i : ℝ)) (Finset.mem_univ _))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem im_eta_realModeDirection (b : Module.Basis ι ℝ E) (r : ι → ℝ)
    (ξ : E →L[ℝ] ℂ)
    (hi : ∀ x, (ξ x).im = Real.pi * (∑ j, r j * b.coord j x)) :
    (ξ (realModeDirection b r)).im = Real.pi * realSquares r := by
  simp only [hi, realModeDirection_coord, realSquares, pow_two]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem im_eta_modeDirection (b : Module.Basis ι ℝ E)
    (eta : (ι → ℤ) → E →L[ℝ] ℂ)
    (hi : ∀ m x, (eta m x).im = Real.pi * (∑ j, (m j : ℝ) * b.coord j x))
    (m : ι → ℤ) :
    (eta m (modeDirection b m)).im = Real.pi * squares m :=
  im_eta_realModeDirection b _ (eta m) (hi m)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem eta_modeDirection_ne_zero (b : Module.Basis ι ℝ E)
    (eta : (ι → ℤ) → E →L[ℝ] ℂ)
    (hi : ∀ m x, (eta m x).im = Real.pi * (∑ j, (m j : ℝ) * b.coord j x))
    {m : ι → ℤ} (hm : m ≠ 0) :
    eta m (modeDirection b m) ≠ 0 := by
  intro h
  have him := im_eta_modeDirection b eta hi m
  rw [h, Complex.zero_im] at him
  exact (ne_of_gt (mul_pos Real.pi_pos (squares_pos_of_ne_zero hm))) him.symm

omit [IsScalarTower ℝ ℂ E] in
public theorem normalizedContraction_eval (ξ : E →L[ℝ] ℂ) (v : E)
    (hξ : ∀ c x, ξ (c • x) = (starRingEnd ℂ) c * ξ x) (hne : ξ v ≠ 0) :
    ξ (normalizedContraction ξ v) = 1 := by
  simp only [normalizedContraction, hξ, Complex.conj_conj]
  exact inv_mul_cancel₀ hne

omit [IsScalarTower ℝ ℂ E] in
public theorem norm_normalizedContraction_le (ξ : E →L[ℝ] ℂ) (v : E)
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hdir : ‖v‖ ≤ s*C) (hlow : Real.pi*s ≤ ‖ξ v‖) :
    ‖normalizedContraction ξ v‖ ≤ C/Real.pi := by
  have hpos : 0 < ‖ξ v‖ := (mul_pos Real.pi_pos hs).trans_le hlow
  rw [normalizedContraction, norm_smul, Complex.norm_conj, norm_inv,
    ← div_eq_inv_mul, div_le_iff₀ hpos]
  calc
    ‖v‖ ≤ s*C := hdir
    _ = C/Real.pi*(Real.pi*s) := by field_simp [Real.pi_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_nonneg hC Real.pi_pos.le)

omit [IsScalarTower ℝ ℂ E] in
theorem eta_contractionDirection_eq_one (b : Module.Basis ι ℝ E)
    (eta : (ι → ℤ) → E →L[ℝ] ℂ)
    (hi : ∀ m x, (eta m x).im = Real.pi * (∑ j, (m j : ℝ) * b.coord j x))
    (ha : ∀ m (c : ℂ) (x : E), eta m (c • x) = (starRingEnd ℂ) c * eta m x)
    {m : ι → ℤ} (hm : m ≠ 0) :
    eta m (contractionDirection b eta m) = 1 :=
  normalizedContraction_eval (eta m) (modeDirection b m) (ha m)
    (eta_modeDirection_ne_zero b eta hi hm)

omit [IsScalarTower ℝ ℂ E] in
theorem norm_contractionDirection_le (b : Module.Basis ι ℝ E)
    (eta : (ι → ℤ) → E →L[ℝ] ℂ)
    (hi : ∀ m x, (eta m x).im = Real.pi * (∑ j, (m j : ℝ) * b.coord j x))
    (m : ι → ℤ) :
    ‖contractionDirection b eta m‖ ≤ basisNormSum b / Real.pi := by
  have hB : 0 ≤ basisNormSum b := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hm : m = 0
  · rw [hm, contractionDirection_zero, norm_zero]
    exact div_nonneg hB Real.pi_pos.le
  have he' : Real.pi * squares m ≤ ‖eta m (modeDirection b m)‖ := by
    rw [← im_eta_modeDirection b eta hi m]
    exact Complex.im_le_norm _
  exact norm_normalizedContraction_le (eta m) (modeDirection b m)
    (squares_pos_of_ne_zero hm) hB (modeDirection_norm_le b m) he'

end
end TorusModeVector

namespace TorusDolbeaultModes

open TruthMines.Core.AlgebraicGeometry.Hodge TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TorusDolbeaultSymbols DerivativeTypes
open TorusFourierSynthesis TorusFourierWeights TorusModeVector
open ContinuousAlternatingMap

noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι] {k : ℕ}
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Module.Basis ι ℤ L)

theorem etaMode_antilinear (m : ι → ℤ) (c : ℂ) (x : E) :
    etaMode L b m (c • x) = (starRingEnd ℂ) c * etaMode L b m x :=
  minusPart_complex_smul (modeLinear L b m) c x

public theorem etaMode_I (m : ι → ℤ) (x : E) :
    etaMode L b m (Complex.I • x) = -Complex.I * etaMode L b m x := by
  rw [etaMode_antilinear, Complex.conj_I]

theorem etaMode_im (m : ι → ℤ) (x : E) :
    (etaMode L b m x).im = Real.pi * (∑ j, (m j : ℝ) * (b.ofZLatticeBasis ℝ L).coord j x) := by
  rw [etaMode_eq_real]
  exact realEtaMode_im L b _ x

/-- The zero-frequency character has zero Dolbeault symbol. -/
public theorem etaMode_zero : etaMode L b (0 : ι → ℤ) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [etaMode, modeLinear_zero, minusPart, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.zero_apply, smul_eq_mul, mul_zero, add_zero]

theorem norm_etaMode_le (m : ι → ℤ) : ‖etaMode L b m‖ ≤ ‖modeLinear L b m‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let T := modeLinear L b m
  have hs : ‖Complex.I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hone : ‖(1/2 : ℂ)‖ = 1 / 2 := by simp
  calc
    ‖etaMode L b m x‖ = (1/2 : ℝ) * ‖T x + Complex.I * T (Complex.I • x)‖ := by
      rw [etaMode, minusPart, _root_.smul_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply, Slots.J_apply, norm_smul, hone, smul_eq_mul]
    _ ≤ (1/2 : ℝ) * (‖T x‖ + ‖Complex.I * T (Complex.I • x)‖) :=
       mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ‖T‖ * ‖x‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h := T.le_opNorm (Complex.I • x)
      rw [hs] at h
      linarith [T.le_opNorm x]

/-- The normalized insertion vector for a nonzero frequency; zero at frequency zero. -/
public def contractionVector (m : ι → ℤ) : E :=
  contractionDirection (b.ofZLatticeBasis ℝ L) (etaMode L b) m

public theorem etaMode_contractionVector (m : ι → ℤ) (hm : m ≠ 0) :
    etaMode L b m (contractionVector L b m) = 1 :=
  eta_contractionDirection_eq_one _ _ (etaMode_im L b) (etaMode_antilinear L b) hm

theorem norm_contractionVector_le (m : ι → ℤ) :
    ‖contractionVector L b m‖ ≤ basisNormSum (b.ofZLatticeBasis ℝ L) / Real.pi :=
  norm_contractionDirection_le _ _ (etaMode_im L b) m

/-- Multiplying by the Dolbeault symbol preserves rapid decay. -/
public theorem rapidDecay_wedgeMode (a : (ι → ℤ) → Alt k E) (ha : RapidDecay a) :
    RapidDecay (fun m => leftWedge (etaMode L b m) (a m)) := by
  intro n
  obtain ⟨C, hC, h⟩ := ha (n+1)
  let r := ((k : ℝ)+1) * phaseBound L b
  have hr : 0 ≤ r := mul_nonneg (by positivity) (phaseBound_nonneg L b)
  refine ⟨r * C, mul_nonneg hr hC, fun m => ?_⟩
  have hop : ‖etaMode L b m‖ ≤ phaseBound L b * freqHeight m :=
    (norm_etaMode_le L b m).trans (modeLinear_norm_le L b m)
  calc
    _ ≤ (freqHeight m)^n * ((((k : ℝ)+1) * ‖etaMode L b m‖) * ‖a m‖) :=
      mul_le_mul_of_nonneg_left (norm_leftWedge_le _ _) (pow_nonneg (height_pos m).le _)
    _ ≤ (freqHeight m)^n * ((((k : ℝ)+1) * (phaseBound L b * freqHeight m)) * ‖a m‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hop (by positivity)) (norm_nonneg _)) (pow_nonneg (height_pos m).le _)
    _ = r * ((freqHeight m)^(n+1) * ‖a m‖) := by rw [pow_succ]; unfold r; ring
    _ ≤ r * C := mul_le_mul_of_nonneg_left (h m) hr

/-- A uniformly bounded family of antiholomorphic insertion vectors preserves
rapid decay. This includes integral and translated Fourier frequencies. -/
public theorem rapidDecay_boundedInsertion (z : (ι → ℤ) → E) (R : ℝ)
    (hR : 0 ≤ R) (hz : ∀ m, ‖z m‖ ≤ R)
    (a : (ι → ℤ) → Alt (k+1) E) (ha : RapidDecay a) :
    RapidDecay (fun m => antiInterior (z m) (a m)) := by
  intro n
  obtain ⟨C, hC, h⟩ := ha n
  refine ⟨R*C, mul_nonneg hR hC, fun m => ?_⟩
  calc
    _ ≤ (freqHeight m)^n * (‖a m‖ * ‖z m‖) :=
      mul_le_mul_of_nonneg_left (norm_antiInterior_le _ _) (pow_nonneg (height_pos m).le _)
    _ ≤ (freqHeight m)^n * (‖a m‖ * R) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hz m) (norm_nonneg _)) (pow_nonneg (height_pos m).le _)
    _ = R*((freqHeight m)^n * ‖a m‖) := by ring
    _ ≤ R*C := mul_le_mul_of_nonneg_left (h m) hR

/-- Inserting the bounded frequency-dependent integral vectors preserves rapid decay. -/
public theorem rapidDecay_contractMode (a : (ι → ℤ) → Alt (k+1) E) (ha : RapidDecay a) :
    RapidDecay (fun m => antiInterior (contractionVector L b m) (a m)) :=
  rapidDecay_boundedInsertion (contractionVector L b) _
    ((norm_nonneg _).trans (norm_contractionVector_le L b 0))
    (norm_contractionVector_le L b) a ha

/-- The Dolbeault symbol and contraction obey the Koszul identity away from zero. -/
public theorem modeKoszul (m : ι → ℤ) (a : Alt (k+1) E) :
    antiInterior (contractionVector L b m) (leftWedge (etaMode L b m) a) +
      leftWedge (etaMode L b m) (antiInterior (contractionVector L b m) a) =
        if m = 0 then 0 else a := by
  classical
  rw [antiInterior_koszul (etaMode L b m) (etaMode_I L b m)]
  by_cases hm : m = 0
  · simp only [hm, etaMode_zero, _root_.zero_apply, ite_true]
    exact _root_.zero_smul ℂ a
  · simp [hm, etaMode_contractionVector L b m hm]

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
public theorem antiInterior_leftWedge_degreeZero (ξ : E →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z) (a : Alt 0 E) (z : E) :
    antiInterior z (leftWedge ξ a) = ξ z • a := by
  have hc (u : E) : (leftWedge ξ a).curryLeft u = ξ u • a := by
    ext v
    have hv : (0 : Fin 1).removeNth (Matrix.vecCons u v) = v := by
      ext i
      exact Fin.elim0 i
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, leftWedge_apply, Fin.sum_univ_one]
    simp [hv]
  rw [antiInterior, hc, hc, hξ]
  simp only [smul_smul, ← add_smul]
  apply congrArg (fun c : ℂ => c • a)
  ring_nf
  rw [Complex.I_sq]
  ring

/-- In antiholomorphic degree zero, the generic Koszul identity has only
the wedge-then-insert term (including in total degree zero). -/
public theorem antiInterior_koszul_bottom (ξ : E →L[ℝ] ℂ)
    (hξ : ∀ z, ξ (Complex.I • z) = -Complex.I * ξ z) (z : E)
    (p : ℕ) (a : Alt p E) (ha : K a = weight p p • a) :
    antiInterior z (leftWedge ξ a) = ξ z • a := by
  cases p with
  | zero => exact antiInterior_leftWedge_degreeZero ξ hξ a z
  | succ p =>
      have he := antiInterior_koszul ξ hξ a z
      have hz : leftWedge ξ (0 : Alt p E) = 0 := by
        rw [← leftWedgeCLM_apply, _root_.map_zero]
      rw [antiInterior_holomorphic_zero a ha, hz, add_zero] at he
      exact he

/-- The Koszul identity in total degree zero. -/
public theorem modeKoszul_degreeZero (m : ι → ℤ) (a : Alt 0 E) :
    antiInterior (contractionVector L b m) (leftWedge (etaMode L b m) a) =
      if m = 0 then 0 else a := by
  classical
  rw [antiInterior_leftWedge_degreeZero (etaMode L b m) (etaMode_I L b m)]
  by_cases hm : m = 0
  · simp only [hm, etaMode_zero, _root_.zero_apply, ite_true]
    exact _root_.zero_smul ℂ a
  · simp [hm, etaMode_contractionVector L b m hm]

end
end TorusDolbeaultModes

end TruthMines.Core.AlgebraicGeometry.Hodge
