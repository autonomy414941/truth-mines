module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultDeRham
public import TruthMines.Core.Geometry.Hodge.ComplexTori.LefschetzWedge
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Holomorphic interior contraction on smooth torus forms and Dolbeault cohomology

On a complex vector space `E` and compact complex torus `ComplexTorus L = E ⧸ L`, this module
constructs the holomorphic `(1, 0)`-interior contraction `ι_z` (`holomorphicInterior`), dual to
the antiholomorphic insertion `TorusDolbeaultSymbols.antiInterior`:

1. `holomorphicInterior`: the `(1, 0)`-part `DerivativeTypes.plusPart a.curryLeft z` of covector
   insertion, complex-linear in both `z : E` and `a : Alt (k + 1) E`, bounded by `‖a‖ * ‖z‖`
   (`holomorphicInteriorCLM`), lowering Hodge weight `(p + 1, q) → (p, q)`
   (`holomorphicInterior_weight`), annihilating `(0, k + 1)`-covectors
   (`holomorphicInterior_antiholomorphic_zero`), satisfying `ι_z (ι_w a) = - ι_w (ι_z a)` and
   `ι_z (ι_z a) = 0`, and anticommuting with `(0, 1)` left exterior multiplication
   (`holomorphicInterior_leftWedge_anti`).
2. `holomorphicInteriorForm` and `TorusDolbeault.dTypeMinus_holomorphicInteriorForm`: smooth lift
   to `TorusSmoothForm L (k + 1) →ₗ[ℂ] TorusSmoothForm L k` and the basis-free `∂̄`-anticommutation
   `∂̄ (ι_z η) = (-1 : ℂ) • ι_z (∂̄ η)` on actual smooth pure `(p + 1, q)`-forms via Cartan's flat
   magic formula and Hodge-weight projection.
3. `torusDolbeaultInterior`, `torusDolbeaultAntiWedge`, and `torusDolbeaultHoloWedge`: descent to
   `TorusDolbeaultCohomology L`, together with their exterior-algebra anticommutation relations and
   the Koszul canonical anticommutation relation (`torusDolbeaultInterior_holoWedge_zero`,
   `torusDolbeaultInterior_holoWedge_succ`).

References:
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., §1.3–§1.4.
- D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, §5.2–§5.3.
- A. Căldăraru, *The Mukai pairing, II: The Hochschild–Kostant–Rosenberg isomorphism*,
  Adv. Math. 191 (2005), 34–79.
-/

namespace TruthMines.Core.Geometry.Hodge

open TorusHodge TorusHodge.Spectral TorusDolbeaultSymbols TorusLefschetzWedge
open scoped ContDiff

noncomputable section

section CovectorContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Holomorphic `(1, 0)`-interior contraction of a complex-valued real alternating covector along
a tangent vector `z : E`, defined as `DerivativeTypes.plusPart a.curryLeft z`. -/
@[expose]
public def holomorphicInterior {k : ℕ} (z : E) (a : Alt (k + 1) E) : Alt k E :=
  DerivativeTypes.plusPart a.curryLeft z

/-- Explicit `(1, 0)`-projection formula for `holomorphicInterior`. -/
public theorem holomorphicInterior_eq {k : ℕ} (z : E) (a : Alt (k + 1) E) :
    holomorphicInterior z a =
      (1 / 2 : ℂ) • (a.curryLeft z - Complex.I • a.curryLeft (Complex.I • z)) :=
  DerivativeTypes.plusPart_apply a.curryLeft z

/-- Decomposition of full real interior contraction into holomorphic `(1, 0)` and antiholomorphic
`(0, 1)` parts. -/
public theorem holomorphicInterior_add_antiInterior {k : ℕ} (z : E) (a : Alt (k + 1) E) :
    holomorphicInterior z a + antiInterior z a = a.curryLeft z := by
  ext v
  simp only [holomorphicInterior_eq, antiInterior, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring

/-- `holomorphicInterior` is complex-linear in the tangent vector `z : E`. -/
@[simp]
public theorem holomorphicInterior_smul_vec {k : ℕ} (c : ℂ) (z : E) (a : Alt (k + 1) E) :
    holomorphicInterior (c • z) a = c • holomorphicInterior z a :=
  DerivativeTypes.plusPart_complex_smul a.curryLeft c z

@[simp]
public theorem holomorphicInterior_add_vec {k : ℕ} (z₁ z₂ : E) (a : Alt (k + 1) E) :
    holomorphicInterior (z₁ + z₂) a = holomorphicInterior z₁ a + holomorphicInterior z₂ a :=
  (DerivativeTypes.plusPart a.curryLeft).map_add z₁ z₂

@[simp]
public theorem holomorphicInterior_zero_vec {k : ℕ} (a : Alt (k + 1) E) :
    holomorphicInterior (0 : E) a = 0 :=
  (DerivativeTypes.plusPart a.curryLeft).map_zero

@[simp]
public theorem holomorphicInterior_add_form {k : ℕ} (z : E) (a b : Alt (k + 1) E) :
    holomorphicInterior z (a + b) = holomorphicInterior z a + holomorphicInterior z b := by
  ext v
  simp only [holomorphicInterior_eq, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
  ring

@[simp]
public theorem holomorphicInterior_smul_form {k : ℕ} (z : E) (c : ℂ) (a : Alt (k + 1) E) :
    holomorphicInterior z (c • a) = c • holomorphicInterior z a := by
  ext v
  simp only [holomorphicInterior_eq, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    smul_eq_mul]
  ring

@[simp]
public theorem holomorphicInterior_zero_form {k : ℕ} (z : E) :
    holomorphicInterior z (0 : Alt (k + 1) E) = 0 := by
  ext v
  rw [holomorphicInterior_eq]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
  change (1 / 2 : ℂ) * (0 - Complex.I * 0) = 0
  ring

public theorem norm_holomorphicInterior_le {k : ℕ} (z : E) (a : Alt (k + 1) E) :
    ‖holomorphicInterior z a‖ ≤ ‖a‖ * ‖z‖ := by
  rw [holomorphicInterior_eq, norm_smul, Complex.norm_div, norm_one]
  simp only [Complex.norm_ofNat]
  have hA : ‖a.curryLeft z‖ ≤ ‖a‖ * ‖z‖ := by
    simpa only [ContinuousAlternatingMap.norm_curryLeft] using a.curryLeft.le_opNorm z
  have hB : ‖a.curryLeft (Complex.I • z)‖ ≤ ‖a‖ * ‖z‖ := by
    have h1 : ‖a.curryLeft (Complex.I • z)‖ ≤ ‖a‖ * ‖Complex.I • z‖ := by
      simpa only [ContinuousAlternatingMap.norm_curryLeft] using
        a.curryLeft.le_opNorm (Complex.I • z)
    rwa [norm_smul, Complex.norm_I, one_mul] at h1
  calc
    (1 / 2 : ℝ) * ‖a.curryLeft z - Complex.I • a.curryLeft (Complex.I • z)‖
      ≤ (1 / 2 : ℝ) * (‖a.curryLeft z‖ + ‖Complex.I • a.curryLeft (Complex.I • z)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ ‖a‖ * ‖z‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        linarith

/-- Holomorphic interior contraction along `z : E` as a bounded `ℂ`-linear operator. -/
public def holomorphicInteriorCLM (k : ℕ) (z : E) : Alt (k + 1) E →L[ℂ] Alt k E :=
  LinearMap.mkContinuous
    { toFun := holomorphicInterior z
      map_add' := holomorphicInterior_add_form z
      map_smul' := fun c a => by
        rw [RingHom.id_apply]
        exact holomorphicInterior_smul_form z c a }
    ‖z‖
    (fun a => by
      rw [mul_comm]
      exact norm_holomorphicInterior_le z a)

@[simp]
public theorem holomorphicInteriorCLM_apply (k : ℕ) (z : E) (a : Alt (k + 1) E) :
    holomorphicInteriorCLM k z a = holomorphicInterior z a := by
  unfold holomorphicInteriorCLM
  rfl

omit [IsScalarTower ℝ ℂ E] in
private theorem eval_curry_rotate {k : ℕ} (a : Alt (k + 1) E) (s : ℂ)
    (ha : ∀ (v : Fin (k + 1) → E) (t : ℝ),
      a (rotateSlots v t) = Complex.exp (t • s) * a v)
    (z : E) (v : Fin k → E) (t : ℝ) :
    a.curryLeft z (rotateSlots v t) =
      Complex.exp (t • s) * a.curryLeft (Complex.exp ((-t) • Complex.I) • z) v := by
  have hcancel : Complex.exp (t • Complex.I) * Complex.exp ((-t) • Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_smul, add_neg_cancel, zero_smul, Complex.exp_zero]
  have h : rotateSlots (Matrix.vecCons (Complex.exp ((-t) • Complex.I) • z) v) t =
      Matrix.vecCons z (rotateSlots v t) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [rotateSlots, Matrix.cons_val_zero, smul_smul, hcancel, one_smul]
    · simp only [rotateSlots, Matrix.cons_val_succ]
  simpa only [ContinuousAlternatingMap.curryLeft_apply_apply, h] using
    ha (Matrix.vecCons (Complex.exp ((-t) • Complex.I) • z) v) t

private theorem holomorphicInterior_rotationCharacter {k : ℕ} (a : Alt (k + 1) E) (s : ℂ)
    (ha : ∀ (v : Fin (k + 1) → E) (t : ℝ),
      a (rotateSlots v t) = Complex.exp (t • s) * a v)
    (z : E) (v : Fin k → E) (t : ℝ) :
    holomorphicInterior z a (rotateSlots v t) =
      Complex.exp (t • (s - Complex.I)) * holomorphicInterior z a v := by
  have h : holomorphicInterior z a (rotateSlots v t) =
      Complex.exp (t • s) *
        holomorphicInterior (Complex.exp ((-t) • Complex.I) • z) a v := by
    simp only [holomorphicInterior_eq, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, smul_eq_mul,
      eval_curry_rotate a s ha z v t, eval_curry_rotate a s ha (Complex.I • z) v t]
    rw [smul_comm (Complex.exp ((-t) • Complex.I)) Complex.I z]
    ring
  rw [h, holomorphicInterior_smul_vec, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add]
  have hexp : t • s + (-t) • Complex.I = t • (s - Complex.I) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  rw [hexp]

/-- Holomorphic interior contraction lowers holomorphic degree by one: `(p + 1, q) → (p, q)`. -/
public theorem holomorphicInterior_weight {k : ℕ} (a : Alt (k + 1) E) (p : ℕ)
    (ha : K a = weight (k + 1) (p + 1) • a) (z : E) :
    K (holomorphicInterior z a) = weight k p • holomorphicInterior z a := by
  apply (hodgeWeight_iff_rotationCharacter (holomorphicInterior z a) p).2
  intro v t
  have he : weight (k + 1) (p + 1) - Complex.I = weight k p := by
    simp only [weight, Nat.cast_add, Nat.cast_one]
    ring
  rw [← he]
  exact holomorphicInterior_rotationCharacter a (weight (k + 1) (p + 1))
    ((hodgeWeight_iff_rotationCharacter a (p + 1)).1 ha) z v t

/-- Holomorphic interior contraction annihilates purely antiholomorphic `(0, k + 1)`-covectors. -/
public theorem holomorphicInterior_antiholomorphic_zero {k : ℕ} (a : Alt (k + 1) E)
    (ha : K a = weight (k + 1) 0 • a) (z : E) :
    holomorphicInterior z a = 0 := by
  let conjA : Alt (k + 1) E :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin (k + 1))
      Complex.conjCLE.toContinuousLinearMap a
  have hconj_apply (w : Fin (k + 1) → E) : conjA w = (starRingEnd ℂ) (a w) := rfl
  have hconj_weight : K conjA = weight (k + 1) (k + 1) • conjA := by
    apply ContinuousAlternatingMap.ext
    intro w
    have hKa := ContinuousAlternatingMap.ext_iff.1 ha w
    have hKconj : (K conjA) w = (starRingEnd ℂ) ((K a) w) := by
      simp only [K_apply, hconj_apply, map_sum]
    rw [hKconj, hKa]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, map_mul, hconj_apply, weight,
      Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero, zero_sub, neg_mul, map_neg,
      map_add, map_one, Complex.conj_natCast, Complex.conj_I]
    ring
  have hanti : antiInterior z conjA = 0 := antiInterior_holomorphic_zero conjA hconj_weight z
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (antiInterior z conjA) v = 0 := ContinuousAlternatingMap.ext_iff.1 hanti v
  have hrel : (antiInterior z conjA) v = (starRingEnd ℂ) ((holomorphicInterior z a) v) := by
    simp only [antiInterior, holomorphicInterior_eq, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, hconj_apply, smul_eq_mul,
      map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I, neg_mul, sub_neg_eq_add]
  rw [hrel] at hv
  change (holomorphicInterior z a) v = 0
  exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective (starRingEnd ℂ))).1 hv

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem curryLeft_comm_neg {k : ℕ} (u w : E) (a : Alt (k + 2) E) :
    (a.curryLeft u).curryLeft w = - (a.curryLeft w).curryLeft u := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.neg_apply]
  let f : Fin (k + 2) → E := Matrix.vecCons w (Matrix.vecCons u v)
  have hswap : f ∘ Equiv.swap (0 : Fin (k + 2)) (1 : Fin (k + 2)) =
      Matrix.vecCons u (Matrix.vecCons w v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun m => ?_) j
      · rfl
      · have h0 : m.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have h1 : m.succ.succ ≠ (1 : Fin (k + 2)) := Fin.succ_succ_ne_one m
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, f,
          Matrix.cons_val_succ]
  have hne : (0 : Fin (k + 2)) ≠ 1 := (Fin.succ_ne_zero (0 : Fin (k + 1))).symm
  have hm := a.map_swap f hne
  rwa [hswap] at hm

/-- Holomorphic interior contractions along any two vectors anticommute. -/
public theorem holomorphicInterior_comm_neg {k : ℕ} (z w : E) (a : Alt (k + 2) E) :
    holomorphicInterior z (holomorphicInterior w a) =
      - holomorphicInterior w (holomorphicInterior z a) := by
  have h1 := curryLeft_comm_neg w z a
  have h2 := curryLeft_comm_neg w (Complex.I • z) a
  have h3 := curryLeft_comm_neg (Complex.I • w) z a
  have h4 := curryLeft_comm_neg (Complex.I • w) (Complex.I • z) a
  ext v
  have hv1 := ContinuousAlternatingMap.ext_iff.1 h1 v
  have hv2 := ContinuousAlternatingMap.ext_iff.1 h2 v
  have hv3 := ContinuousAlternatingMap.ext_iff.1 h3 v
  have hv4 := ContinuousAlternatingMap.ext_iff.1 h4 v
  simp only [ContinuousAlternatingMap.neg_apply] at hv1 hv2 hv3 hv4
  have expand (u₁ u₂ : E) :
      (holomorphicInterior u₁ (holomorphicInterior u₂ a)) v =
        (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (((a.curryLeft u₂).curryLeft u₁) v -
          Complex.I * ((a.curryLeft (Complex.I • u₂)).curryLeft u₁) v) -
        Complex.I * ((1 / 2 : ℂ) * (((a.curryLeft u₂).curryLeft (Complex.I • u₁)) v -
          Complex.I * ((a.curryLeft (Complex.I • u₂)).curryLeft (Complex.I • u₁)) v))) := by
    simp only [holomorphicInterior_eq, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul]
  rw [ContinuousAlternatingMap.neg_apply, expand z w, expand w z, hv1, hv2, hv3, hv4]
  ring

/-- Holomorphic interior contraction along the same vector squares to zero. -/
@[simp]
public theorem holomorphicInterior_self_zero {k : ℕ} (z : E) (a : Alt (k + 2) E) :
    holomorphicInterior z (holomorphicInterior z a) = 0 := by
  have h := holomorphicInterior_comm_neg z z a
  ext v
  have hv := ContinuousAlternatingMap.ext_iff.1 h v
  rw [ContinuousAlternatingMap.neg_apply] at hv
  change (holomorphicInterior z (holomorphicInterior z a)) v = 0
  linear_combination hv / 2

/-- Holomorphic `(1, 0)`-contraction anticommutes with left exterior multiplication by any
`(0, 1)`-covector `ξ` (`∀ w, ξ (I • w) = -I * ξ w`). -/
public theorem holomorphicInterior_leftWedge_anti {k : ℕ}
    (ξ : E →L[ℝ] ℂ) (hξ : ∀ w, ξ (Complex.I • w) = -Complex.I * ξ w)
    (a : Alt (k + 1) E) (z : E) :
    holomorphicInterior z (leftWedge ξ a) + leftWedge ξ (holomorphicInterior z a) = 0 := by
  have hg (u : E) : (leftWedgeCLM ξ) (a.curryLeft u) = leftWedge ξ (a.curryLeft u) :=
    leftWedgeCLM_apply ξ (a.curryLeft u)
  have hW : leftWedge ξ (holomorphicInterior z a) =
      (1 / 2 : ℂ) • (leftWedge ξ (a.curryLeft z) -
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    rw [← leftWedgeCLM_apply]
    simp only [holomorphicInterior_eq, map_smul, map_sub, hg]
  let A := (leftWedge ξ a).curryLeft z - Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)
  let B := leftWedge ξ (a.curryLeft z) - Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))
  have hr : A + B = ξ z • a - Complex.I • (ξ (Complex.I • z) • a) := by
    calc
      A + B = ((leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z)) -
          Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z) +
            leftWedge ξ (a.curryLeft (Complex.I • z))) := by
        simp only [A, B, smul_add]
        abel
      _ = ξ z • a - Complex.I • (ξ (Complex.I • z) • a) := by
        rw [leftWedge_curryLeft, leftWedge_curryLeft]
  calc
    holomorphicInterior z (leftWedge ξ a) + leftWedge ξ (holomorphicInterior z a)
      = (1 / 2 : ℂ) • A + (1 / 2 : ℂ) • B := by rw [holomorphicInterior_eq, hW]
    _ = (1 / 2 : ℂ) • (A + B) := (smul_add (1 / 2 : ℂ) A B).symm
    _ = 0 := by
      rw [hr, hξ]
      ext u
      change ((1 / 2 : ℂ) • (ξ z • a - Complex.I • ((-Complex.I * ξ z) • a))) u = 0
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
        smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring

/-- Koszul pairing identity between holomorphic `(1, 0)`-contraction and left exterior
multiplication by a `(1, 0)`-covector `ξ` (`∀ w, ξ (I • w) = I * ξ w`). -/
public theorem holomorphicInterior_leftWedge_holo {k : ℕ}
    (ξ : E →L[ℝ] ℂ) (hξ : ∀ w, ξ (Complex.I • w) = Complex.I * ξ w)
    (a : Alt (k + 1) E) (z : E) :
    holomorphicInterior z (leftWedge ξ a) + leftWedge ξ (holomorphicInterior z a) = ξ z • a := by
  have hg (u : E) : (leftWedgeCLM ξ) (a.curryLeft u) = leftWedge ξ (a.curryLeft u) :=
    leftWedgeCLM_apply ξ (a.curryLeft u)
  have hW : leftWedge ξ (holomorphicInterior z a) =
      (1 / 2 : ℂ) • (leftWedge ξ (a.curryLeft z) -
        Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))) := by
    rw [← leftWedgeCLM_apply]
    simp only [holomorphicInterior_eq, map_smul, map_sub, hg]
  let A := (leftWedge ξ a).curryLeft z - Complex.I • (leftWedge ξ a).curryLeft (Complex.I • z)
  let B := leftWedge ξ (a.curryLeft z) - Complex.I • leftWedge ξ (a.curryLeft (Complex.I • z))
  have hr : A + B = ξ z • a - Complex.I • (ξ (Complex.I • z) • a) := by
    calc
      A + B = ((leftWedge ξ a).curryLeft z + leftWedge ξ (a.curryLeft z)) -
          Complex.I • ((leftWedge ξ a).curryLeft (Complex.I • z) +
            leftWedge ξ (a.curryLeft (Complex.I • z))) := by
        simp only [A, B, smul_add]
        abel
      _ = ξ z • a - Complex.I • (ξ (Complex.I • z) • a) := by
        rw [leftWedge_curryLeft, leftWedge_curryLeft]
  calc
    holomorphicInterior z (leftWedge ξ a) + leftWedge ξ (holomorphicInterior z a)
      = (1 / 2 : ℂ) • A + (1 / 2 : ℂ) • B := by rw [holomorphicInterior_eq, hW]
    _ = (1 / 2 : ℂ) • (A + B) := (smul_add (1 / 2 : ℂ) A B).symm
    _ = ξ z • a := by
      rw [hr, hξ]
      ext u
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
        smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring

private def castAltLinear {k₁ k₂ : ℕ} (h : k₁ = k₂) : Alt k₁ E →ₗ[ℂ] Alt k₂ E := by
  subst h
  exact LinearMap.id

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem castAltLinear_apply {k₁ k₂ : ℕ} (h : k₁ = k₂) (a : Alt k₁ E) (v : Fin k₂ → E) :
    castAltLinear h a v = a (v ∘ finCongr h) := by
  cases h
  rfl

private theorem castAltLinear_weight {k₁ k₂ : ℕ} (h : k₁ = k₂) (p : ℕ) (a : Alt k₁ E)
    (ha : K a = weight k₁ p • a) :
    K (castAltLinear h a) = weight k₂ p • castAltLinear h a := by
  cases h
  exact ha

private theorem pureCovectorInterior_mem (p q : ℕ) (z : E)
    (c : torusPureCovectors (E := E) (p + 1) q) :
    holomorphicInterior z (castAltLinear (Nat.add_right_comm p 1 q) c.val) ∈
      torusPureCovectors (E := E) p q :=
  (mem_torusPureCovectors_iff p q _).2
    (holomorphicInterior_weight _ p
      (castAltLinear_weight (Nat.add_right_comm p 1 q) (p + 1) c.val
        ((mem_torusPureCovectors_iff (p + 1) q c.val).1 c.property)) z)

/-- Pure `(p + 1, q)`-covectors map to pure `(p, q)`-covectors under `holomorphicInterior z`. -/
public def pureCovectorInterior (p q : ℕ) (z : E) :
    torusPureCovectors (E := E) (p + 1) q →ₗ[ℂ] torusPureCovectors (E := E) p q where
  toFun c :=
    ⟨holomorphicInterior z (castAltLinear (Nat.add_right_comm p 1 q) c.val),
      pureCovectorInterior_mem p q z c⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change holomorphicInterior z (castAltLinear _ (c₁.val + c₂.val)) = _
    rw [map_add, holomorphicInterior_add_form]
    rfl
  map_smul' r c := by
    apply Subtype.ext
    change holomorphicInterior z (castAltLinear _ (r • c.val)) = _
    rw [map_smul, holomorphicInterior_smul_form]
    rfl

end CovectorContraction

section SmoothFormContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

private def holomorphicInteriorRaw {k : ℕ} (z : E) (a : TorusSmoothForm L (k + 1)) :
    TorusSmoothForm L k :=
  let A : Alt (k + 1) E →L[ℝ] Alt k E := (holomorphicInteriorCLM k z).restrictScalars ℝ
  TorusSmoothForm.ofPeriodic (A ∘ a.lift) (A.contDiff.comp a.lift_contDiff)
    (fun v hv x => congrArg A (a.period v hv x))

private theorem lift_holomorphicInteriorRaw {k : ℕ} (z : E) (a : TorusSmoothForm L (k + 1)) :
    (holomorphicInteriorRaw L z a).lift = fun x => holomorphicInterior z (a.lift x) := by
  unfold holomorphicInteriorRaw
  rw [TorusSmoothForm.lift_ofPeriodic]
  funext x
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    holomorphicInteriorCLM_apply]

/-- Holomorphic `(1, 0)`-interior contraction along `z : E` on genuine smooth forms
`TorusSmoothForm L (k + 1) →ₗ[ℂ] TorusSmoothForm L k`. -/
public def holomorphicInteriorForm {k : ℕ} (z : E) :
    TorusSmoothForm L (k + 1) →ₗ[ℂ] TorusSmoothForm L k where
  toFun := holomorphicInteriorRaw L z
  map_add' a b := by
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [TorusSmoothForm.lift_add, Pi.add_apply, lift_holomorphicInteriorRaw,
      lift_holomorphicInteriorRaw, lift_holomorphicInteriorRaw, TorusSmoothForm.lift_add]
    dsimp only [Pi.add_apply]
    exact holomorphicInterior_add_form z (a.lift x) (b.lift x)
  map_smul' c a := by
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [RingHom.id_apply, TorusSmoothForm.lift_smul, Pi.smul_apply,
      lift_holomorphicInteriorRaw, lift_holomorphicInteriorRaw, TorusSmoothForm.lift_smul]
    dsimp only [Pi.smul_apply]
    exact holomorphicInterior_smul_form z c (a.lift x)

@[simp]
public theorem lift_holomorphicInteriorForm {k : ℕ} (z : E) (a : TorusSmoothForm L (k + 1))
    (x : E) :
    (holomorphicInteriorForm L z a).lift x = holomorphicInterior z (a.lift x) :=
  congrFun (lift_holomorphicInteriorRaw L z a) x

@[simp]
public theorem holomorphicInteriorForm_constant {k : ℕ} (z : E) (c : Alt (k + 1) E) :
    holomorphicInteriorForm L z (TorusSmoothForm.constant L (k + 1) c) =
      TorusSmoothForm.constant L k (holomorphicInterior z c) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_holomorphicInteriorForm, TorusSmoothForm.lift_constant, TorusSmoothForm.lift_constant]

public theorem holomorphicInteriorForm_add_vec {k : ℕ} (z₁ z₂ : E)
    (a : TorusSmoothForm L (k + 1)) :
    holomorphicInteriorForm L (z₁ + z₂) a =
      holomorphicInteriorForm L z₁ a + holomorphicInteriorForm L z₂ a := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_add, Pi.add_apply, lift_holomorphicInteriorForm,
    lift_holomorphicInteriorForm, lift_holomorphicInteriorForm, holomorphicInterior_add_vec]

public theorem holomorphicInteriorForm_smul_vec {k : ℕ} (c : ℂ) (z : E)
    (a : TorusSmoothForm L (k + 1)) :
    holomorphicInteriorForm L (c • z) a = c • holomorphicInteriorForm L z a := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_smul, Pi.smul_apply, lift_holomorphicInteriorForm,
    lift_holomorphicInteriorForm, holomorphicInterior_smul_vec]

public theorem holomorphicInteriorForm_comm_neg {k : ℕ} (z w : E)
    (a : TorusSmoothForm L (k + 2)) :
    holomorphicInteriorForm L z (holomorphicInteriorForm L w a) =
      (-1 : ℂ) • holomorphicInteriorForm L w (holomorphicInteriorForm L z a) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_smul, Pi.smul_apply,
    lift_holomorphicInteriorForm, lift_holomorphicInteriorForm,
    lift_holomorphicInteriorForm, lift_holomorphicInteriorForm,
    holomorphicInterior_comm_neg z w (a.lift x)]
  ext v
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_mul, one_mul]

@[simp]
public theorem holomorphicInteriorForm_self_zero {k : ℕ} (z : E)
    (a : TorusSmoothForm L (k + 2)) :
    holomorphicInteriorForm L z (holomorphicInteriorForm L z a) = 0 := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_holomorphicInteriorForm, lift_holomorphicInteriorForm,
    TorusSmoothForm.lift_zero, Pi.zero_apply, holomorphicInterior_self_zero]

public theorem holomorphicInteriorForm_mem_pure {k p : ℕ} (z : E)
    {η : TorusSmoothForm L (k + 1)} (hη : η ∈ torusPureForms L (p + 1)) :
    holomorphicInteriorForm L z η ∈ torusPureForms L p := by
  rw [mem_torusPureForms_iff] at hη ⊢
  intro x
  rw [lift_holomorphicInteriorForm]
  exact holomorphicInterior_weight (η.lift x) p (hη x) z

public theorem holomorphicInteriorForm_zero_of_pure_zero {k : ℕ} (z : E)
    {η : TorusSmoothForm L (k + 1)} (hη : η ∈ torusPureForms L 0) :
    holomorphicInteriorForm L z η = 0 := by
  rw [mem_torusPureForms_iff] at hη
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [lift_holomorphicInteriorForm, TorusSmoothForm.lift_zero, Pi.zero_apply]
  exact holomorphicInterior_antiholomorphic_zero (η.lift x) (hη x) z

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem castForm_rfl {k : ℕ} (a : TorusSmoothForm L k) :
    TorusSmoothForm.castForm L rfl a = a := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TorusSmoothForm.lift_castForm_apply]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem castForm_castForm {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃)
    (a : TorusSmoothForm L k₁) :
    TorusSmoothForm.castForm L h₂ (TorusSmoothForm.castForm L h₁ a) =
      TorusSmoothForm.castForm L (h₁.trans h₂) a := by
  cases h₁
  cases h₂
  simp only [castForm_rfl]

private theorem castForm_holomorphicInteriorForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (z : E)
    (a : TorusSmoothForm L (k₁ + 1)) :
    TorusSmoothForm.castForm L h (holomorphicInteriorForm L z a) =
      holomorphicInteriorForm L z (TorusSmoothForm.castForm L (congrArg (· + 1) h) a) := by
  cases h
  simp only [castForm_rfl]

section CartanAndDolbeault

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private def curryLeftEvalLM {k : ℕ} (u : E) : Alt (k + 1) E →ₗ[ℝ] Alt k E where
  toFun a := a.curryLeft u
  map_add' a b := by
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  map_smul' r a := by
    ext v
    simp only [RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private def curryLeftEvalCLM {k : ℕ} (u : E) : Alt (k + 1) E →L[ℝ] Alt k E :=
  (curryLeftEvalLM u).mkContinuous ‖u‖ (fun a => by
    change ‖a.curryLeft u‖ ≤ ‖u‖ * ‖a‖
    rw [mul_comm]
    simpa only [ContinuousAlternatingMap.norm_curryLeft] using a.curryLeft.le_opNorm u)

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Flat Cartan magic formula on `E` along a constant tangent vector `u : E`:
`d (ι_u f) + ι_u (d f) = ∂_u f`. -/
private theorem extDeriv_curryLeft_add {k : ℕ} (f : E → Alt (k + 1) E)
    (hf : Differentiable ℝ f) (u x : E) :
    extDeriv (fun y => (f y).curryLeft u) x + (extDeriv f x).curryLeft u =
      fderiv ℝ f x u := by
  classical
  let b := Module.finBasis ℝ E
  let C₀ := curryLeftEvalCLM (k := k) u
  let C₁ := curryLeftEvalCLM (k := k + 1) u
  have hfun : (⇑C₀ ∘ f) = fun y => (f y).curryLeft u := rfl
  have hd : HasFDerivAt (fun y => (f y).curryLeft u) (C₀.comp (fderiv ℝ f x)) x := by
    rw [← hfun]
    exact C₀.hasFDerivAt.comp x (hf x).hasFDerivAt
  rw [extDeriv_in_real_basis b, extDeriv_in_real_basis b, hd.fderiv]
  have hsum_curry :
      (∑ i, leftWedge (coordinate b i) (fderiv ℝ f x (b i))).curryLeft u =
        ∑ i, (leftWedge (coordinate b i) (fderiv ℝ f x (b i))).curryLeft u := by
    change C₁ (∑ i, leftWedge (coordinate b i) (fderiv ℝ f x (b i))) =
      ∑ i, C₁ (leftWedge (coordinate b i) (fderiv ℝ f x (b i)))
    exact map_sum C₁ _ _
  rw [hsum_curry, ← Finset.sum_add_distrib]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      leftWedge (coordinate b i) ((C₀.comp (fderiv ℝ f x)) (b i)) +
        (leftWedge (coordinate b i) (fderiv ℝ f x (b i))).curryLeft u =
      (coordinate b i u) • fderiv ℝ f x (b i) :=
    (add_comm _ _).trans (leftWedge_curryLeft (coordinate b i) (fderiv ℝ f x (b i)) u)
  simp_rw [hterm]
  have hexp := ContinuousLinearMap.ext_iff.1 (mat_expansion b (fderiv ℝ f x)) u
  simpa only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply] using hexp.symm

/-- Holomorphic flat Cartan formula on `E`:
`d (ι^{1,0}_z f) + ι^{1,0}_z (d f) = ∂^{1,0}_z f = plusPart (fderiv ℝ f x) z`. -/
public theorem extDeriv_holomorphicInterior_add {k : ℕ} (f : E → Alt (k + 1) E)
    (hf : Differentiable ℝ f) (z x : E) :
    extDeriv (fun y => holomorphicInterior z (f y)) x +
      holomorphicInterior z (extDeriv f x) =
      DerivativeTypes.plusPart (fderiv ℝ f x) z := by
  let g₁ : E → Alt k E := fun y => (f y).curryLeft z
  let g₂ : E → Alt k E := fun y => (f y).curryLeft (Complex.I • z)
  have hg₁ : HasFDerivAt g₁ (fderiv ℝ g₁ x) x :=
    (((curryLeftEvalCLM z).hasFDerivAt.comp x (hf x).hasFDerivAt).differentiableAt).hasFDerivAt
  have hg₂ : HasFDerivAt g₂ (fderiv ℝ g₂ x) x :=
    (((curryLeftEvalCLM (Complex.I • z)).hasFDerivAt.comp x
      (hf x).hasFDerivAt).differentiableAt).hasFDerivAt
  have hfun : (fun y => holomorphicInterior z (f y)) =
      fun y => (1 / 2 : ℂ) • (g₁ y - Complex.I • g₂ y) := by
    funext y
    exact holomorphicInterior_eq z (f y)
  have hd_all : fderiv ℝ (fun y => (1 / 2 : ℂ) • (g₁ y - Complex.I • g₂ y)) x =
      (1 / 2 : ℂ) • (fderiv ℝ g₁ x - Complex.I • fderiv ℝ g₂ x) :=
    ((hg₁.sub (hg₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).fderiv
  have hext : extDeriv (fun y => holomorphicInterior z (f y)) x =
      (1 / 2 : ℂ) • (extDeriv g₁ x - Complex.I • extDeriv g₂ x) := by
    rw [hfun]
    ext v
    change ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun y => (1 / 2 : ℂ) • (g₁ y - Complex.I • g₂ y)) x) v =
      (1 / 2 : ℂ) * (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ g₁ x) v -
        Complex.I * ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ g₂ x) v)
    rw [hd_all]
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      smul_eq_mul, zsmul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hext, holomorphicInterior_eq z (extDeriv f x), DerivativeTypes.plusPart_apply]
  have hc₁ := extDeriv_curryLeft_add f hf z x
  have hc₂ := extDeriv_curryLeft_add f hf (Complex.I • z) x
  calc
    (1 / 2 : ℂ) • (extDeriv g₁ x - Complex.I • extDeriv g₂ x) +
        (1 / 2 : ℂ) • ((extDeriv f x).curryLeft z -
          Complex.I • (extDeriv f x).curryLeft (Complex.I • z))
      = (1 / 2 : ℂ) • ((extDeriv g₁ x + (extDeriv f x).curryLeft z) -
          Complex.I • (extDeriv g₂ x + (extDeriv f x).curryLeft (Complex.I • z))) := by
        ext v
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.sub_apply, smul_eq_mul]
        ring
    _ = (1 / 2 : ℂ) • (fderiv ℝ f x z - Complex.I • fderiv ℝ f x (Complex.I • z)) := by
        rw [hc₁, hc₂]

/-- **Basis-free `∂̄`-anticommutation of holomorphic interior contraction** on actual smooth pure
`(p + 1, q)`-forms on `ComplexTorus L`:
`∂̄ (ι_z η) = (-1 : ℂ) • ι_z (∂̄ η)`. -/
public theorem TorusDolbeault.dTypeMinus_holomorphicInteriorForm {k p : ℕ} (hp : p ≤ k) (z : E)
    (η : TorusSmoothForm L (k + 1)) (hη : η ∈ torusPureForms L (p + 1)) :
    TorusDolbeault.dTypeMinus p (holomorphicInteriorForm L z η) =
      (-1 : ℂ) • holomorphicInteriorForm L z (TorusDolbeault.dTypeMinus (p + 1) η) := by
  have hη_wt : ∀ y, K (η.lift y) = weight (k + 1) (p + 1) • η.lift y :=
    (mem_torusPureForms_iff L (p + 1) η).1 hη
  have hsplit : TorusSmoothForm.exteriorD L (k + 1) η =
      TorusDolbeault.dTypeMinus (p + 1) η + TorusDolbeault.dTypePlus (p + 1) η :=
    TorusDolbeault.exteriorD_split (p + 1) (Nat.succ_le_succ hp) ⟨η, hη⟩
  apply TorusSmoothForm.ext_of_lift
  funext x
  have hcartan := extDeriv_holomorphicInterior_add η.lift
    (η.lift_contDiff.differentiable (by simp)) z x
  have hlift_int : (holomorphicInteriorForm L z η).lift =
      fun y => holomorphicInterior z (η.lift y) :=
    funext (lift_holomorphicInteriorForm L z η)
  have hd_lift : (TorusSmoothForm.exteriorD L (k + 1) η).lift x =
      (TorusDolbeault.dTypeMinus (p + 1) η).lift x +
        (TorusDolbeault.dTypePlus (p + 1) η).lift x := by
    have h := congrFun (congrArg TorusSmoothForm.lift hsplit) x
    simpa only [TorusSmoothForm.lift_add, Pi.add_apply] using h
  have hext_eq : extDeriv η.lift x =
      (TorusDolbeault.dTypeMinus (p + 1) η).lift x +
        (TorusDolbeault.dTypePlus (p + 1) η).lift x := by
    simpa only [TorusSmoothForm.lift_exteriorD] using hd_lift
  rw [TorusDolbeault.dTypeMinus_eq_projection, TorusDolbeault.lift_formWeightPart,
    Function.comp_apply, TorusSmoothForm.lift_exteriorD, hlift_int]
  have hcartan_sub :
      extDeriv (fun y => holomorphicInterior z (η.lift y)) x =
        DerivativeTypes.plusPart (fderiv ℝ η.lift x) z -
          holomorphicInterior z ((TorusDolbeault.dTypeMinus (p + 1) η).lift x) -
          holomorphicInterior z ((TorusDolbeault.dTypePlus (p + 1) η).lift x) := by
    rw [hext_eq, holomorphicInterior_add_form] at hcartan
    rw [← hcartan]
    abel
  rw [hcartan_sub, map_sub, map_sub]
  have h_lie_wt : K (DerivativeTypes.plusPart (fderiv ℝ η.lift x) z) =
      weight (k + 1) (p + 1) • DerivativeTypes.plusPart (fderiv ℝ η.lift x) z := by
    have hf_wt (v : E) : K (fderiv ℝ η.lift x v) = weight (k + 1) (p + 1) • fderiv ℝ η.lift x v := by
      let A : Alt (k + 1) E →L[ℝ] Alt (k + 1) E := KCLM.restrictScalars ℝ
      let B : Alt (k + 1) E →L[ℝ] Alt (k + 1) E :=
        (weight (k + 1) (p + 1) • ContinuousLinearMap.id ℂ (Alt (k + 1) E)).restrictScalars ℝ
      have he : (A ∘ η.lift) = (B ∘ η.lift) := by
        funext y
        simpa only [Function.comp_apply, A, B, ContinuousLinearMap.coe_restrictScalars',
          KCLM_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] using hη_wt y
      have hdiff_x : DifferentiableAt ℝ η.lift x :=
        η.lift_contDiff.differentiable (by simp) x
      have hA := (A.hasFDerivAt.comp x hdiff_x.hasFDerivAt).fderiv
      have hB := (B.hasFDerivAt.comp x hdiff_x.hasFDerivAt).fderiv
      rw [he, hB] at hA
      have hv := congrArg (fun C : E →L[ℝ] Alt (k + 1) E => C v) hA.symm
      simpa only [A, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        KCLM_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] using hv
    simp only [DerivativeTypes.plusPart_apply, map_smul, map_sub, hf_wt]
    module
  have h_minus_wt :
      K (holomorphicInterior z ((TorusDolbeault.dTypeMinus (p + 1) η).lift x)) =
        weight (k + 1) p •
          holomorphicInterior z ((TorusDolbeault.dTypeMinus (p + 1) η).lift x) :=
    holomorphicInterior_weight _ p (TorusDolbeault.dTypeMinus_weight (p + 1) η x) z
  have h_plus_wt :
      K (holomorphicInterior z ((TorusDolbeault.dTypePlus (p + 1) η).lift x)) =
        weight (k + 1) (p + 1) •
          holomorphicInterior z ((TorusDolbeault.dTypePlus (p + 1) η).lift x) :=
    holomorphicInterior_weight _ (p + 1) (TorusDolbeault.dTypePlus_weight (p + 1) η x) z
  rw [boundedWeight_eq, boundedWeight_eq, boundedWeight_eq,
    isolateWeight_eq_of_eigen K (k + 1) p (p + 1) (Nat.succ_le_succ hp) h_lie_wt,
    isolateWeight_eq_of_eigen K (k + 1) p p (Nat.le_succ_of_le hp) h_minus_wt,
    isolateWeight_eq_of_eigen K (k + 1) p (p + 1) (Nat.succ_le_succ hp) h_plus_wt]
  simp only [Nat.succ_ne_self, ite_false, ite_true, zero_sub, sub_zero]
  rw [TorusSmoothForm.lift_smul, Pi.smul_apply, lift_holomorphicInteriorForm]
  ext v
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_mul, one_mul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem castForm_wedgeOneForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (l : E →L[ℝ] ℂ)
    (a : TorusSmoothForm L k₁) :
    TorusSmoothForm.castForm L (congrArg (· + 1) h) (wedgeOneForm L l a) =
      wedgeOneForm L l (TorusSmoothForm.castForm L h a) := by
  cases h
  simp only [castForm_rfl]

private theorem closedInterior_mem (p q : ℕ) (z : E)
    (a : torusDolbeaultClosed L (p + 1) q) :
    holomorphicInteriorForm L z
      (TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q) a.val) ∈
        torusDolbeaultClosed L p q := by
  obtain ⟨ha_pure, ha_dbar⟩ := (mem_torusDolbeaultClosed_iff L (p + 1) q a.val).1 a.property
  let hdeg : (p + 1) + q = (p + q) + 1 := Nat.add_right_comm p 1 q
  let a' : TorusSmoothForm L ((p + q) + 1) := TorusSmoothForm.castForm L hdeg a.val
  have ha'_pure : a' ∈ torusPureForms L (p + 1) :=
    TorusSmoothForm.castForm_mem_pure L hdeg ha_pure
  apply (mem_torusDolbeaultClosed_iff L p q _).2
  refine ⟨holomorphicInteriorForm_mem_pure L z ha'_pure, ?_⟩
  rw [TorusDolbeault.dTypeMinus_holomorphicInteriorForm L (Nat.le_add_right p q) z a' ha'_pure]
  have hd' : TorusDolbeault.dTypeMinus (p + 1) a' = 0 := by
    dsimp only [a']
    rw [TorusSmoothForm.dTypeMinus_castForm, ha_dbar, _root_.map_zero]
  rw [hd', _root_.map_zero, smul_zero]

/-- Holomorphic `(1, 0)`-contraction on `∂̄`-closed smooth `(p + 1, q)`-cycles. -/
public def torusDolbeaultClosedInterior (p q : ℕ) (z : E) :
    torusDolbeaultClosed L (p + 1) q →ₗ[ℂ] torusDolbeaultClosed L p q where
  toFun a :=
    ⟨holomorphicInteriorForm L z
        (TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q) a.val),
      closedInterior_mem L p q z a⟩
  map_add' a₁ a₂ := by
    apply Subtype.ext
    change holomorphicInteriorForm L z (TorusSmoothForm.castForm L _ (a₁.val + a₂.val)) =
      holomorphicInteriorForm L z (TorusSmoothForm.castForm L _ a₁.val) +
        holomorphicInteriorForm L z (TorusSmoothForm.castForm L _ a₂.val)
    rw [map_add, map_add]
  map_smul' c a := by
    apply Subtype.ext
    change holomorphicInteriorForm L z (TorusSmoothForm.castForm L _ (c • a.val)) =
      c • holomorphicInteriorForm L z (TorusSmoothForm.castForm L _ a.val)
    rw [map_smul, map_smul]

@[simp]
public theorem torusDolbeaultClosedInterior_val (p q : ℕ) (z : E)
    (a : torusDolbeaultClosed L (p + 1) q) :
    (torusDolbeaultClosedInterior L p q z a).val =
      holomorphicInteriorForm L z
        (TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q) a.val) := by
  rfl

private theorem torusDolbeaultClosedInterior_exact (p q : ℕ) (z : E) :
    torusDolbeaultExact L (p + 1) q ≤
      (torusDolbeaultExact L p q).comap (torusDolbeaultClosedInterior L p q z) := by
  intro a ha
  change torusDolbeaultClosedInterior L p q z a ∈ torusDolbeaultExact L p q
  cases q with
  | zero =>
    rw [torusDolbeaultExact_zero] at ha ⊢
    have ha0 : a = 0 := (Submodule.mem_bot ℂ).1 ha
    rw [ha0, _root_.map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨β, hβ⟩ := (mem_torusDolbeaultExact_succ_iff L (p + 1) q a).1 ha
    let hdeg₀ : (p + 1) + q = (p + q) + 1 := Nat.add_right_comm p 1 q
    let β' : TorusSmoothForm L ((p + q) + 1) := TorusSmoothForm.castForm L hdeg₀ β.val
    have hβ'_pure : β' ∈ torusPureForms L (p + 1) :=
      TorusSmoothForm.castForm_mem_pure L hdeg₀ β.property
    let γ : TorusSmoothForm L (p + q) := (-1 : ℂ) • holomorphicInteriorForm L z β'
    have hγ_pure : γ ∈ torusPureForms L p :=
      (torusPureForms L p).smul_mem (-1 : ℂ) (holomorphicInteriorForm_mem_pure L z hβ'_pure)
    apply (mem_torusDolbeaultExact_succ_iff L p q _).2
    refine ⟨⟨γ, hγ_pure⟩, ?_⟩
    have hsmul_dbar : TorusDolbeault.dTypeMinus p γ =
        (-1 : ℂ) • TorusDolbeault.dTypeMinus p (holomorphicInteriorForm L z β') := by
      simpa only [γ, TorusDolbeault.differentialOnForms_apply] using
        (TorusDolbeault.differentialOnForms p).map_smul (-1 : ℂ)
          (holomorphicInteriorForm L z β')
    rw [hsmul_dbar,
      TorusDolbeault.dTypeMinus_holomorphicInteriorForm L (Nat.le_add_right p q) z β' hβ'_pure,
      smul_smul]
    have h1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
    rw [h1, one_smul]
    dsimp only [β']
    rw [TorusSmoothForm.dTypeMinus_castForm, hβ]
    rfl

/-- **Holomorphic `(1, 0)`-interior contraction on smooth Dolbeault cohomology**
`H^{p + 1, q}_{\bar\partial}(E ⧸ L) →ₗ[ℂ] H^{p, q}_{\bar\partial}(E ⧸ L)`, induced directly
from actual smooth differential forms without any lattice-basis choice. -/
public def torusDolbeaultInterior (p q : ℕ) (z : E) :
    TorusDolbeaultCohomology L (p + 1) q →ₗ[ℂ] TorusDolbeaultCohomology L p q :=
  (torusDolbeaultExact L (p + 1) q).mapQ (torusDolbeaultExact L p q)
    (torusDolbeaultClosedInterior L p q z) (torusDolbeaultClosedInterior_exact L p q z)

@[simp]
public theorem torusDolbeaultInterior_mkQ (p q : ℕ) (z : E)
    (a : torusDolbeaultClosed L (p + 1) q) :
    torusDolbeaultInterior L p q z ((torusDolbeaultExact L (p + 1) q).mkQ a) =
      (torusDolbeaultExact L p q).mkQ (torusDolbeaultClosedInterior L p q z a) := by
  unfold torusDolbeaultInterior
  rfl

/-- `torusDolbeaultInterior` agrees on translation-invariant classes with `pureCovectorInterior`. -/
@[simp]
public theorem torusDolbeaultInterior_class (p q : ℕ) (z : E)
    (c : torusPureCovectors (E := E) (p + 1) q) :
    torusDolbeaultInterior L p q z (torusDolbeaultClass L (p + 1) q c) =
      torusDolbeaultClass L p q (pureCovectorInterior p q z c) := by
  rw [torusDolbeaultClass_eq_mkQ_constant L (p + 1) q c
      (constant_pureCovector_mem_dolbeaultClosed L (p + 1) q c),
    torusDolbeaultClass_eq_mkQ_constant L p q _
      (constant_pureCovector_mem_dolbeaultClosed L p q (pureCovectorInterior p q z c)),
    torusDolbeaultInterior_mkQ]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  change (holomorphicInteriorForm L z
      (TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q)
        (TorusSmoothForm.constant L ((p + 1) + q) c.val))).lift x =
    (TorusSmoothForm.constant L (p + q)
      (holomorphicInterior z (castAltLinear (Nat.add_right_comm p 1 q) c.val))).lift x
  rw [lift_holomorphicInteriorForm, TorusSmoothForm.lift_constant]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.lift_constant, castAltLinear_apply]

public theorem torusDolbeaultInterior_add_vec (p q : ℕ) (z₁ z₂ : E)
    (α : TorusDolbeaultCohomology L (p + 1) q) :
    torusDolbeaultInterior L p q (z₁ + z₂) α =
      torusDolbeaultInterior L p q z₁ α + torusDolbeaultInterior L p q z₂ α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L (p + 1) q).mkQ_surjective α
  rw [torusDolbeaultInterior_mkQ, torusDolbeaultInterior_mkQ, torusDolbeaultInterior_mkQ,
    ← LinearMap.map_add]
  congr 1
  apply Subtype.ext
  exact holomorphicInteriorForm_add_vec L z₁ z₂ _

public theorem torusDolbeaultInterior_smul_vec (p q : ℕ) (c : ℂ) (z : E)
    (α : TorusDolbeaultCohomology L (p + 1) q) :
    torusDolbeaultInterior L p q (c • z) α =
      c • torusDolbeaultInterior L p q z α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L (p + 1) q).mkQ_surjective α
  rw [torusDolbeaultInterior_mkQ, torusDolbeaultInterior_mkQ, ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  exact holomorphicInteriorForm_smul_vec L c z _

public theorem torusDolbeaultInterior_comm_neg (p q : ℕ) (z w : E)
    (α : TorusDolbeaultCohomology L (p + 2) q) :
    torusDolbeaultInterior L p q z (torusDolbeaultInterior L (p + 1) q w α) =
      - torusDolbeaultInterior L p q w (torusDolbeaultInterior L (p + 1) q z α) := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L (p + 2) q).mkQ_surjective α
  rw [torusDolbeaultInterior_mkQ, torusDolbeaultInterior_mkQ,
    torusDolbeaultInterior_mkQ, torusDolbeaultInterior_mkQ,
    ← neg_one_smul ℂ ((torusDolbeaultExact L p q).mkQ _),
    ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  let hdeg₂ : (p + 2) + q = ((p + q) + 1) + 1 := by omega
  let a₂ : TorusSmoothForm L (((p + q) + 1) + 1) := TorusSmoothForm.castForm L hdeg₂ a.val
  have hcast (u : E) :
      TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q)
        (holomorphicInteriorForm L u
          (TorusSmoothForm.castForm L (Nat.add_right_comm (p + 1) 1 q) a.val)) =
      holomorphicInteriorForm L u a₂ := by
    rw [castForm_holomorphicInteriorForm, castForm_castForm]
  change holomorphicInteriorForm L z
      (TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q)
        (holomorphicInteriorForm L w
          (TorusSmoothForm.castForm L (Nat.add_right_comm (p + 1) 1 q) a.val))) =
    (-1 : ℂ) • holomorphicInteriorForm L w
      (TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q)
        (holomorphicInteriorForm L z
          (TorusSmoothForm.castForm L (Nat.add_right_comm (p + 1) 1 q) a.val)))
  rw [hcast w, hcast z]
  exact holomorphicInteriorForm_comm_neg L z w a₂

@[simp]
public theorem torusDolbeaultInterior_self_zero (p q : ℕ) (z : E)
    (α : TorusDolbeaultCohomology L (p + 2) q) :
    torusDolbeaultInterior L p q z (torusDolbeaultInterior L (p + 1) q z α) = 0 := by
  have h := torusDolbeaultInterior_comm_neg L p q z z α
  have h2 : (2 : ℂ) •
      torusDolbeaultInterior L p q z (torusDolbeaultInterior L (p + 1) q z α) = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.1 h]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

section AntiHolomorphicOneFormWedge

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
/-- Convert an `Alt 1 E` covector to a continuous real-linear functional `E →L[ℝ] ℂ`. -/
public def oneCovectorToCLM (c : Alt 1 E) : E →L[ℝ] ℂ :=
  (LinearMap.mkContinuous
    { toFun := fun f : Alt 0 E => f (0 : Fin 0 → E)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by simpa using f.le_opNorm (0 : Fin 0 → E))).comp c.curryLeft

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
@[simp]
public theorem oneCovectorToCLM_apply (c : Alt 1 E) (w : E) :
    oneCovectorToCLM c w = c (fun _ => w) := by
  change c (Matrix.vecCons w (0 : Fin 0 → E)) = c (fun _ => w)
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

omit [FiniteDimensional ℝ E] in
public theorem oneCovectorToCLM_anti_of_pure (ξ : torusPureCovectors (E := E) 0 1) (w : E) :
    oneCovectorToCLM ξ.val (Complex.I • w) = -Complex.I * oneCovectorToCLM ξ.val w := by
  have hK := (mem_torusPureCovectors_iff 0 1 ξ.val).1 ξ.property
  have hKw := ContinuousAlternatingMap.ext_iff.1 hK (fun _ : Fin 1 => w)
  rw [K_apply, Fin.sum_univ_one, Slots.J_apply] at hKw
  have hupd : Function.update (fun _ : Fin 1 => w) 0 (Complex.I • w) =
      (fun _ : Fin 1 => Complex.I • w) := by
    funext i
    rw [Fin.eq_zero i]
    simp
  rw [hupd] at hKw
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, weight, Nat.cast_zero,
    Nat.cast_add, Nat.cast_one, mul_zero, zero_sub] at hKw
  rw [oneCovectorToCLM_apply, oneCovectorToCLM_apply, hKw]
  ring

omit [FiniteDimensional ℝ E] in
public theorem leftWedge_oneCovector_weight {k p : ℕ}
    (ξ : torusPureCovectors (E := E) 0 1) {a : Alt k E}
    (ha : K a = weight k p • a) :
    K (leftWedge (oneCovectorToCLM ξ.val) a) =
      weight (k + 1) p • leftWedge (oneCovectorToCLM ξ.val) a := by
  have hminus : DerivativeTypes.minusPart (oneCovectorToCLM ξ.val) = oneCovectorToCLM ξ.val := by
    ext w
    simp only [DerivativeTypes.minusPart, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, Slots.J_apply, oneCovectorToCLM_anti_of_pure ξ w, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hB (v : E) : K (((oneCovectorToCLM ξ.val).smulRight a) v) =
      weight k p • ((oneCovectorToCLM ξ.val).smulRight a) v := by
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, ha, smul_smul, mul_comm]
  have hsmear : DerivativeTypes.minusPart ((oneCovectorToCLM ξ.val).smulRight a) =
      (oneCovectorToCLM ξ.val).smulRight a := by
    ext w v
    have hm := ContinuousLinearMap.ext_iff.1 hminus w
    simp only [DerivativeTypes.minusPart, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, Slots.J_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      smul_eq_mul] at hm ⊢
    linear_combination hm * a v
  have hwt := DerivativeTypes.alternatize_minusPart_weight ((oneCovectorToCLM ξ.val).smulRight a) p hB
  simpa only [hsmear, leftWedge] using hwt

private theorem dTypeMinus_wedgeOneForm_anti {k p : ℕ} (hp : p ≤ k)
    (ξ : torusPureCovectors (E := E) 0 1) (η : TorusSmoothForm L k)
    (hη : η ∈ torusPureForms L p) :
    TorusDolbeault.dTypeMinus p (wedgeOneForm L (oneCovectorToCLM ξ.val) η) =
      (-1 : ℂ) • wedgeOneForm L (oneCovectorToCLM ξ.val) (TorusDolbeault.dTypeMinus p η) := by
  let l := oneCovectorToCLM ξ.val
  rw [TorusDolbeault.dTypeMinus_eq_projection, d_wedgeOneForm,
    TorusDolbeault.formWeightPart_smul,
    TorusDolbeault.exteriorD_split p hp ⟨η, hη⟩,
    map_add, TorusDolbeault.formWeightPart_add]
  have hw_m : TorusDolbeault.OnWeight p (wedgeOneForm L l (TorusDolbeault.dTypeMinus p η)) := by
    intro x
    rw [lift_wedgeOneForm]
    exact leftWedge_oneCovector_weight ξ (TorusDolbeault.dTypeMinus_weight p η x)
  have hw_p : TorusDolbeault.OnWeight (p + 1) (wedgeOneForm L l (TorusDolbeault.dTypePlus p η)) := by
    intro x
    rw [lift_wedgeOneForm]
    exact leftWedge_oneCovector_weight ξ (TorusDolbeault.dTypePlus_weight p η x)
  rw [TorusDolbeault.formWeightPart_of_weight p p (by omega) _ hw_m,
    TorusDolbeault.formWeightPart_of_weight p (p + 1) (by omega) _ hw_p]
  simp only [ite_true, Nat.succ_ne_self, ite_false, add_zero]
  rfl

private theorem closedAntiWedge_mem (p q : ℕ) (ξ : torusPureCovectors (E := E) 0 1)
    (a : torusDolbeaultClosed L p q) :
    wedgeOneForm L (oneCovectorToCLM ξ.val) a.val ∈ torusDolbeaultClosed L p (q + 1) := by
  obtain ⟨ha_pure, ha_dbar⟩ := (mem_torusDolbeaultClosed_iff L p q a.val).1 a.property
  have hpure : wedgeOneForm L (oneCovectorToCLM ξ.val) a.val ∈ torusPureForms L p := by
    rw [mem_torusPureForms_iff] at ha_pure ⊢
    intro x
    rw [lift_wedgeOneForm]
    exact leftWedge_oneCovector_weight ξ (ha_pure x)
  apply (mem_torusDolbeaultClosed_iff L p (q + 1) _).2
  refine ⟨hpure, ?_⟩
  rw [dTypeMinus_wedgeOneForm_anti L (Nat.le_add_right p q) ξ a.val ha_pure, ha_dbar,
    _root_.map_zero, smul_zero]

/-- Left exterior multiplication by a constant `(0, 1)`-form on `∂̄`-closed smooth `(p, q)`-cycles,
landing directly in bidegree `(p, q + 1)` without degree casts. -/
public def torusDolbeaultClosedAntiWedge (p q : ℕ) (ξ : torusPureCovectors (E := E) 0 1) :
    torusDolbeaultClosed L p q →ₗ[ℂ] torusDolbeaultClosed L p (q + 1) where
  toFun a := ⟨wedgeOneForm L (oneCovectorToCLM ξ.val) a.val, closedAntiWedge_mem L p q ξ a⟩
  map_add' a₁ a₂ := Subtype.ext ((wedgeOneForm L (oneCovectorToCLM ξ.val)).map_add a₁.val a₂.val)
  map_smul' c a := by
    rw [RingHom.id_apply]
    exact Subtype.ext ((wedgeOneForm L (oneCovectorToCLM ξ.val)).map_smul c a.val)

@[simp]
public theorem torusDolbeaultClosedAntiWedge_val (p q : ℕ) (ξ : torusPureCovectors (E := E) 0 1)
    (a : torusDolbeaultClosed L p q) :
    (torusDolbeaultClosedAntiWedge L p q ξ a).val =
      wedgeOneForm L (oneCovectorToCLM ξ.val) a.val := by
  rfl

private theorem torusDolbeaultClosedAntiWedge_exact (p q : ℕ)
    (ξ : torusPureCovectors (E := E) 0 1) :
    torusDolbeaultExact L p q ≤
      (torusDolbeaultExact L p (q + 1)).comap (torusDolbeaultClosedAntiWedge L p q ξ) := by
  intro a ha
  change torusDolbeaultClosedAntiWedge L p q ξ a ∈ torusDolbeaultExact L p (q + 1)
  cases q with
  | zero =>
    rw [torusDolbeaultExact_zero] at ha
    have ha0 : a = 0 := (Submodule.mem_bot ℂ).1 ha
    rw [ha0, _root_.map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨β, hβ⟩ := (mem_torusDolbeaultExact_succ_iff L p q a).1 ha
    let γ : TorusSmoothForm L (p + (q + 1)) :=
      (-1 : ℂ) • wedgeOneForm L (oneCovectorToCLM ξ.val) β.val
    have hγ_pure : γ ∈ torusPureForms L p := by
      apply (torusPureForms L p).smul_mem (-1 : ℂ)
      rw [mem_torusPureForms_iff]
      intro x
      rw [lift_wedgeOneForm]
      exact leftWedge_oneCovector_weight ξ ((mem_torusPureForms_iff L p β.val).1 β.property x)
    apply (mem_torusDolbeaultExact_succ_iff L p (q + 1) _).2
    refine ⟨⟨γ, hγ_pure⟩, ?_⟩
    have hsmul : TorusDolbeault.dTypeMinus p γ =
        (-1 : ℂ) • TorusDolbeault.dTypeMinus p (wedgeOneForm L (oneCovectorToCLM ξ.val) β.val) := by
      simpa only [γ, TorusDolbeault.differentialOnForms_apply] using
        (TorusDolbeault.differentialOnForms p).map_smul (-1 : ℂ)
          (wedgeOneForm L (oneCovectorToCLM ξ.val) β.val)
    rw [hsmul, dTypeMinus_wedgeOneForm_anti L (Nat.le_add_right p q) ξ β.val β.property,
      smul_smul]
    have h1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
    rw [h1, one_smul, hβ]
    rfl

/-- Left exterior multiplication by a constant `(0, 1)`-form on smooth Dolbeault cohomology
`H^{p, q}_{\bar\partial}(E ⧸ L) →ₗ[ℂ] H^{p, q + 1}_{\bar\partial}(E ⧸ L)`. -/
public def torusDolbeaultAntiWedge (p q : ℕ) (ξ : torusPureCovectors (E := E) 0 1) :
    TorusDolbeaultCohomology L p q →ₗ[ℂ] TorusDolbeaultCohomology L p (q + 1) :=
  (torusDolbeaultExact L p q).mapQ (torusDolbeaultExact L p (q + 1))
    (torusDolbeaultClosedAntiWedge L p q ξ) (torusDolbeaultClosedAntiWedge_exact L p q ξ)

@[simp]
public theorem torusDolbeaultAntiWedge_mkQ (p q : ℕ) (ξ : torusPureCovectors (E := E) 0 1)
    (a : torusDolbeaultClosed L p q) :
    torusDolbeaultAntiWedge L p q ξ ((torusDolbeaultExact L p q).mkQ a) =
      (torusDolbeaultExact L p (q + 1)).mkQ (torusDolbeaultClosedAntiWedge L p q ξ a) := by
  unfold torusDolbeaultAntiWedge
  rfl

public theorem torusDolbeaultAntiWedge_add_cov (p q : ℕ)
    (ξ₁ ξ₂ : torusPureCovectors (E := E) 0 1) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultAntiWedge L p q (ξ₁ + ξ₂) α =
      torusDolbeaultAntiWedge L p q ξ₁ α + torusDolbeaultAntiWedge L p q ξ₂ α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultAntiWedge_mkQ, torusDolbeaultAntiWedge_mkQ, torusDolbeaultAntiWedge_mkQ,
    ← LinearMap.map_add]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  change (wedgeOneForm L (oneCovectorToCLM (ξ₁ + ξ₂).val) a.val).lift x =
    (wedgeOneForm L (oneCovectorToCLM ξ₁.val) a.val +
      wedgeOneForm L (oneCovectorToCLM ξ₂.val) a.val).lift x
  rw [TorusSmoothForm.lift_add, Pi.add_apply, lift_wedgeOneForm, lift_wedgeOneForm,
    lift_wedgeOneForm]
  ext v
  simp only [leftWedge_apply, oneCovectorToCLM_apply, Submodule.coe_add,
    ContinuousAlternatingMap.add_apply, add_mul, zsmul_add, Finset.sum_add_distrib]

public theorem torusDolbeaultAntiWedge_smul_cov (p q : ℕ)
    (c : ℂ) (ξ : torusPureCovectors (E := E) 0 1) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultAntiWedge L p q (c • ξ) α =
      c • torusDolbeaultAntiWedge L p q ξ α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultAntiWedge_mkQ, torusDolbeaultAntiWedge_mkQ, ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  change (wedgeOneForm L (oneCovectorToCLM (c • ξ).val) a.val).lift x =
    (c • wedgeOneForm L (oneCovectorToCLM ξ.val) a.val).lift x
  rw [TorusSmoothForm.lift_smul, Pi.smul_apply, lift_wedgeOneForm, lift_wedgeOneForm]
  ext v
  simp only [leftWedge_apply, oneCovectorToCLM_apply, Submodule.coe_smul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp]
public theorem torusDolbeaultAntiWedge_self_zero (p q : ℕ)
    (ξ : torusPureCovectors (E := E) 0 1) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultAntiWedge L p (q + 1) ξ (torusDolbeaultAntiWedge L p q ξ α) = 0 := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultAntiWedge_mkQ, torusDolbeaultAntiWedge_mkQ]
  apply (Submodule.Quotient.mk_eq_zero _).2
  have hzero : torusDolbeaultClosedAntiWedge L p (q + 1) ξ
      (torusDolbeaultClosedAntiWedge L p q ξ a) = 0 := by
    apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    funext x
    change (wedgeOneForm L (oneCovectorToCLM ξ.val)
        (wedgeOneForm L (oneCovectorToCLM ξ.val) a.val)).lift x =
      (0 : TorusSmoothForm L (p + (q + 1 + 1))).lift x
    rw [TorusSmoothForm.lift_zero, Pi.zero_apply, lift_wedgeOneForm, lift_wedgeOneForm]
    ext v
    change leftWedge (oneCovectorToCLM ξ.val)
        (leftWedge (oneCovectorToCLM ξ.val) (a.val.lift x)) v = 0
    rw [leftWedge_pair_shuffle]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    simp only [zsmul_eq_mul]
    ring
  rw [hzero]
  exact Submodule.zero_mem _

/-- **Anticommutation of holomorphic `(1, 0)`-contraction and `(0, 1)`-exterior multiplication**
on smooth Dolbeault cohomology `H^{*, *}_{\bar\partial}(E ⧸ L)`. -/
public theorem torusDolbeaultInterior_antiWedge_add_eq_zero (p q : ℕ) (z : E)
    (ξ : torusPureCovectors (E := E) 0 1)
    (α : TorusDolbeaultCohomology L (p + 1) q) :
    torusDolbeaultInterior L p (q + 1) z (torusDolbeaultAntiWedge L (p + 1) q ξ α) +
      torusDolbeaultAntiWedge L p q ξ (torusDolbeaultInterior L p q z α) = 0 := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L (p + 1) q).mkQ_surjective α
  rw [torusDolbeaultAntiWedge_mkQ, torusDolbeaultInterior_mkQ,
    torusDolbeaultInterior_mkQ, torusDolbeaultAntiWedge_mkQ,
    ← LinearMap.map_add]
  apply (Submodule.Quotient.mk_eq_zero _).2
  have hzero :
      torusDolbeaultClosedInterior L p (q + 1) z (torusDolbeaultClosedAntiWedge L (p + 1) q ξ a) +
        torusDolbeaultClosedAntiWedge L p q ξ (torusDolbeaultClosedInterior L p q z a) = 0 := by
    apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    funext x
    let l := oneCovectorToCLM ξ.val
    let hdeg₀ : (p + 1) + q = (p + q) + 1 := Nat.add_right_comm p 1 q
    let a' : Alt ((p + q) + 1) E :=
      (TorusSmoothForm.castForm L hdeg₀ a.val).lift x
    change ((torusDolbeaultClosedInterior L p (q + 1) z
        (torusDolbeaultClosedAntiWedge L (p + 1) q ξ a)).val +
      (torusDolbeaultClosedAntiWedge L p q ξ
        (torusDolbeaultClosedInterior L p q z a)).val).lift x =
      (0 : TorusSmoothForm L (p + (q + 1))).lift x
    rw [TorusSmoothForm.lift_add, Pi.add_apply, TorusSmoothForm.lift_zero, Pi.zero_apply]
    have h1 :
        (torusDolbeaultClosedInterior L p (q + 1) z
          (torusDolbeaultClosedAntiWedge L (p + 1) q ξ a)).val.lift x =
        holomorphicInterior z (leftWedge l a') := by
      change (holomorphicInteriorForm L z
          (TorusSmoothForm.castForm L (congrArg (· + 1) hdeg₀)
            (wedgeOneForm L l a.val))).lift x = _
      rw [castForm_wedgeOneForm L hdeg₀, lift_holomorphicInteriorForm]
      exact congrArg (holomorphicInterior z)
        (congrFun (lift_wedgeOneForm L l (TorusSmoothForm.castForm L hdeg₀ a.val)) x)
    have h2 :
        (torusDolbeaultClosedAntiWedge L p q ξ
          (torusDolbeaultClosedInterior L p q z a)).val.lift x =
        leftWedge l (holomorphicInterior z a') := by
      change (wedgeOneForm L l
          (holomorphicInteriorForm L z (TorusSmoothForm.castForm L hdeg₀ a.val))).lift x = _
      have hl := congrFun (lift_wedgeOneForm L l
        (holomorphicInteriorForm L z (TorusSmoothForm.castForm L hdeg₀ a.val))) x
      rw [hl, lift_holomorphicInteriorForm]
    rw [h1, h2]
    exact holomorphicInterior_leftWedge_anti l (oneCovectorToCLM_anti_of_pure ξ) a' z
  rw [hzero]
  exact Submodule.zero_mem _

end AntiHolomorphicOneFormWedge

section HolomorphicOneFormWedge

omit [FiniteDimensional ℝ E] in
public theorem holomorphicInterior_leftWedge_holo_zero
    (l : E →L[ℝ] ℂ) (hl : ∀ w, l (Complex.I • w) = Complex.I * l w)
    (a : Alt 0 E) (z : E) :
    holomorphicInterior z (leftWedge l a) = l z • a := by
  have heval (u : E) (v : Fin 0 → E) : (leftWedge l a).curryLeft u v = l u * a v := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, leftWedge_apply, Fin.sum_univ_one]
    have hrem : Fin.removeNth 0 (Matrix.vecCons u v) = v := by
      funext i
      exact i.elim0
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, hrem]
  ext v
  simp only [holomorphicInterior_eq, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, heval, hl, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

omit [FiniteDimensional ℝ E] in
public theorem oneCovectorToCLM_holo_of_pure (ζ : torusPureCovectors (E := E) 1 0) (w : E) :
    oneCovectorToCLM ζ.val (Complex.I • w) = Complex.I * oneCovectorToCLM ζ.val w := by
  have hK := (mem_torusPureCovectors_iff 1 0 ζ.val).1 ζ.property
  have hKw := ContinuousAlternatingMap.ext_iff.1 hK (fun _ : Fin 1 => w)
  rw [K_apply, Fin.sum_univ_one, Slots.J_apply] at hKw
  have hupd : Function.update (fun _ : Fin 1 => w) 0 (Complex.I • w) =
      (fun _ : Fin 1 => Complex.I • w) := by
    funext i
    rw [Fin.eq_zero i]
    simp
  rw [hupd] at hKw
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, weight,
    Nat.cast_one, add_zero] at hKw
  rw [oneCovectorToCLM_apply, oneCovectorToCLM_apply, hKw]
  ring

omit [FiniteDimensional ℝ E] in
public theorem leftWedge_holoOneCovector_weight {k p : ℕ}
    (ζ : torusPureCovectors (E := E) 1 0) {a : Alt k E}
    (ha : K a = weight k p • a) :
    K (leftWedge (oneCovectorToCLM ζ.val) a) =
      weight (k + 1) (p + 1) • leftWedge (oneCovectorToCLM ζ.val) a := by
  have hplus : DerivativeTypes.plusPart (oneCovectorToCLM ζ.val) = oneCovectorToCLM ζ.val := by
    ext w
    simp only [DerivativeTypes.plusPart_apply, oneCovectorToCLM_holo_of_pure ζ w, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hB (v : E) : K (((oneCovectorToCLM ζ.val).smulRight a) v) =
      weight k p • ((oneCovectorToCLM ζ.val).smulRight a) v := by
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, ha, smul_smul, mul_comm]
  have hsmear : DerivativeTypes.plusPart ((oneCovectorToCLM ζ.val).smulRight a) =
      (oneCovectorToCLM ζ.val).smulRight a := by
    ext w v
    have hp := ContinuousLinearMap.ext_iff.1 hplus w
    simp only [DerivativeTypes.plusPart_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      smul_eq_mul] at hp ⊢
    linear_combination hp * a v
  have hwt :=
    DerivativeTypes.alternatize_plusPart_weight ((oneCovectorToCLM ζ.val).smulRight a) p hB
  simpa only [hsmear, leftWedge] using hwt

private theorem dTypeMinus_wedgeOneForm_holo {k p : ℕ} (hp : p ≤ k)
    (ζ : torusPureCovectors (E := E) 1 0) (η : TorusSmoothForm L k)
    (hη : η ∈ torusPureForms L p) :
    TorusDolbeault.dTypeMinus (p + 1) (wedgeOneForm L (oneCovectorToCLM ζ.val) η) =
      (-1 : ℂ) • wedgeOneForm L (oneCovectorToCLM ζ.val) (TorusDolbeault.dTypeMinus p η) := by
  let l := oneCovectorToCLM ζ.val
  rw [TorusDolbeault.dTypeMinus_eq_projection, d_wedgeOneForm,
    TorusDolbeault.formWeightPart_smul,
    TorusDolbeault.exteriorD_split p hp ⟨η, hη⟩,
    map_add, TorusDolbeault.formWeightPart_add]
  have hw_m :
      TorusDolbeault.OnWeight (p + 1) (wedgeOneForm L l (TorusDolbeault.dTypeMinus p η)) := by
    intro x
    rw [lift_wedgeOneForm]
    exact leftWedge_holoOneCovector_weight ζ (TorusDolbeault.dTypeMinus_weight p η x)
  have hw_p :
      TorusDolbeault.OnWeight (p + 2) (wedgeOneForm L l (TorusDolbeault.dTypePlus p η)) := by
    intro x
    rw [lift_wedgeOneForm]
    exact leftWedge_holoOneCovector_weight ζ (TorusDolbeault.dTypePlus_weight p η x)
  rw [TorusDolbeault.formWeightPart_of_weight (p + 1) (p + 1) (by omega) _ hw_m,
    TorusDolbeault.formWeightPart_of_weight (p + 1) (p + 2) (by omega) _ hw_p]
  have hne : p + 2 ≠ p + 1 := by omega
  simp only [ite_true, hne, ite_false, add_zero]
  rfl

private theorem closedHoloWedge_mem (p q : ℕ) (ζ : torusPureCovectors (E := E) 1 0)
    (a : torusDolbeaultClosed L p q) :
    TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q).symm
      (wedgeOneForm L (oneCovectorToCLM ζ.val) a.val) ∈ torusDolbeaultClosed L (p + 1) q := by
  obtain ⟨ha_pure, ha_dbar⟩ := (mem_torusDolbeaultClosed_iff L p q a.val).1 a.property
  let hdeg : (p + q) + 1 = (p + 1) + q := (Nat.add_right_comm p 1 q).symm
  have hpure : wedgeOneForm L (oneCovectorToCLM ζ.val) a.val ∈ torusPureForms L (p + 1) := by
    rw [mem_torusPureForms_iff] at ha_pure ⊢
    intro x
    rw [lift_wedgeOneForm]
    exact leftWedge_holoOneCovector_weight ζ (ha_pure x)
  apply (mem_torusDolbeaultClosed_iff L (p + 1) q _).2
  refine ⟨TorusSmoothForm.castForm_mem_pure L hdeg hpure, ?_⟩
  rw [TorusSmoothForm.dTypeMinus_castForm,
    dTypeMinus_wedgeOneForm_holo L (Nat.le_add_right p q) ζ a.val ha_pure, ha_dbar,
    _root_.map_zero, smul_zero, _root_.map_zero]

/-- Left exterior multiplication by a constant `(1, 0)`-form on `∂̄`-closed smooth `(p, q)`-cycles,
landing in bidegree `(p + 1, q)`. -/
public def torusDolbeaultClosedHoloWedge (p q : ℕ) (ζ : torusPureCovectors (E := E) 1 0) :
    torusDolbeaultClosed L p q →ₗ[ℂ] torusDolbeaultClosed L (p + 1) q where
  toFun a :=
    ⟨TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q).symm
        (wedgeOneForm L (oneCovectorToCLM ζ.val) a.val),
      closedHoloWedge_mem L p q ζ a⟩
  map_add' a₁ a₂ := by
    apply Subtype.ext
    change TorusSmoothForm.castForm L _ (wedgeOneForm L _ (a₁.val + a₂.val)) =
      TorusSmoothForm.castForm L _ (wedgeOneForm L _ a₁.val) +
        TorusSmoothForm.castForm L _ (wedgeOneForm L _ a₂.val)
    rw [map_add, map_add]
  map_smul' c a := by
    apply Subtype.ext
    change TorusSmoothForm.castForm L _ (wedgeOneForm L _ (c • a.val)) =
      c • TorusSmoothForm.castForm L _ (wedgeOneForm L _ a.val)
    rw [map_smul, map_smul]

@[simp]
public theorem torusDolbeaultClosedHoloWedge_val (p q : ℕ) (ζ : torusPureCovectors (E := E) 1 0)
    (a : torusDolbeaultClosed L p q) :
    (torusDolbeaultClosedHoloWedge L p q ζ a).val =
      TorusSmoothForm.castForm L (Nat.add_right_comm p 1 q).symm
        (wedgeOneForm L (oneCovectorToCLM ζ.val) a.val) := by
  rfl

private theorem torusDolbeaultClosedHoloWedge_exact (p q : ℕ)
    (ζ : torusPureCovectors (E := E) 1 0) :
    torusDolbeaultExact L p q ≤
      (torusDolbeaultExact L (p + 1) q).comap (torusDolbeaultClosedHoloWedge L p q ζ) := by
  intro a ha
  change torusDolbeaultClosedHoloWedge L p q ζ a ∈ torusDolbeaultExact L (p + 1) q
  cases q with
  | zero =>
    rw [torusDolbeaultExact_zero] at ha
    have ha0 : a = 0 := (Submodule.mem_bot ℂ).1 ha
    rw [ha0, _root_.map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨β, hβ⟩ := (mem_torusDolbeaultExact_succ_iff L p q a).1 ha
    let hdeg₀ : (p + q) + 1 = (p + 1) + q := (Nat.add_right_comm p 1 q).symm
    let γ : TorusSmoothForm L ((p + 1) + q) :=
      (-1 : ℂ) • TorusSmoothForm.castForm L hdeg₀
        (wedgeOneForm L (oneCovectorToCLM ζ.val) β.val)
    have hγ_pure : γ ∈ torusPureForms L (p + 1) := by
      apply (torusPureForms L (p + 1)).smul_mem (-1 : ℂ)
      apply TorusSmoothForm.castForm_mem_pure L hdeg₀
      rw [mem_torusPureForms_iff]
      intro x
      rw [lift_wedgeOneForm]
      exact leftWedge_holoOneCovector_weight ζ
        ((mem_torusPureForms_iff L p β.val).1 β.property x)
    apply (mem_torusDolbeaultExact_succ_iff L (p + 1) q _).2
    refine ⟨⟨γ, hγ_pure⟩, ?_⟩
    have hsmul : TorusDolbeault.dTypeMinus (p + 1) γ =
        (-1 : ℂ) • TorusDolbeault.dTypeMinus (p + 1)
          (TorusSmoothForm.castForm L hdeg₀
            (wedgeOneForm L (oneCovectorToCLM ζ.val) β.val)) := by
      simpa only [γ, TorusDolbeault.differentialOnForms_apply] using
        (TorusDolbeault.differentialOnForms (p + 1)).map_smul (-1 : ℂ)
          (TorusSmoothForm.castForm L hdeg₀
            (wedgeOneForm L (oneCovectorToCLM ζ.val) β.val))
    rw [hsmul, TorusSmoothForm.dTypeMinus_castForm,
      dTypeMinus_wedgeOneForm_holo L (Nat.le_add_right p q) ζ β.val β.property,
      map_smul, smul_smul]
    have h1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
    rw [h1, one_smul, hβ]
    rfl

/-- Left exterior multiplication by a constant `(1, 0)`-form on smooth Dolbeault cohomology
`H^{p, q}_{\bar\partial}(E ⧸ L) →ₗ[ℂ] H^{p + 1, q}_{\bar\partial}(E ⧸ L)`. -/
public def torusDolbeaultHoloWedge (p q : ℕ) (ζ : torusPureCovectors (E := E) 1 0) :
    TorusDolbeaultCohomology L p q →ₗ[ℂ] TorusDolbeaultCohomology L (p + 1) q :=
  (torusDolbeaultExact L p q).mapQ (torusDolbeaultExact L (p + 1) q)
    (torusDolbeaultClosedHoloWedge L p q ζ) (torusDolbeaultClosedHoloWedge_exact L p q ζ)

@[simp]
public theorem torusDolbeaultHoloWedge_mkQ (p q : ℕ) (ζ : torusPureCovectors (E := E) 1 0)
    (a : torusDolbeaultClosed L p q) :
    torusDolbeaultHoloWedge L p q ζ ((torusDolbeaultExact L p q).mkQ a) =
      (torusDolbeaultExact L (p + 1) q).mkQ (torusDolbeaultClosedHoloWedge L p q ζ a) := by
  unfold torusDolbeaultHoloWedge
  rfl

public theorem torusDolbeaultHoloWedge_add_cov (p q : ℕ)
    (ζ₁ ζ₂ : torusPureCovectors (E := E) 1 0) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultHoloWedge L p q (ζ₁ + ζ₂) α =
      torusDolbeaultHoloWedge L p q ζ₁ α + torusDolbeaultHoloWedge L p q ζ₂ α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultHoloWedge_mkQ, torusDolbeaultHoloWedge_mkQ, torusDolbeaultHoloWedge_mkQ,
    ← LinearMap.map_add]
  congr 1
  apply Subtype.ext
  change TorusSmoothForm.castForm L _ (wedgeOneForm L (oneCovectorToCLM (ζ₁ + ζ₂).val) a.val) =
    TorusSmoothForm.castForm L _ (wedgeOneForm L (oneCovectorToCLM ζ₁.val) a.val) +
      TorusSmoothForm.castForm L _ (wedgeOneForm L (oneCovectorToCLM ζ₂.val) a.val)
  rw [← map_add]
  congr 1
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_add, Pi.add_apply, lift_wedgeOneForm, lift_wedgeOneForm,
    lift_wedgeOneForm]
  ext v
  simp only [leftWedge_apply, oneCovectorToCLM_apply, Submodule.coe_add,
    ContinuousAlternatingMap.add_apply, add_mul, zsmul_add, Finset.sum_add_distrib]

public theorem torusDolbeaultHoloWedge_smul_cov (p q : ℕ)
    (c : ℂ) (ζ : torusPureCovectors (E := E) 1 0) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultHoloWedge L p q (c • ζ) α =
      c • torusDolbeaultHoloWedge L p q ζ α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultHoloWedge_mkQ, torusDolbeaultHoloWedge_mkQ, ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  change TorusSmoothForm.castForm L _ (wedgeOneForm L (oneCovectorToCLM (c • ζ).val) a.val) =
    c • TorusSmoothForm.castForm L _ (wedgeOneForm L (oneCovectorToCLM ζ.val) a.val)
  rw [← map_smul]
  congr 1
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_smul, Pi.smul_apply, lift_wedgeOneForm, lift_wedgeOneForm]
  ext v
  simp only [leftWedge_apply, oneCovectorToCLM_apply, Submodule.coe_smul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp]
public theorem torusDolbeaultHoloWedge_self_zero (p q : ℕ)
    (ζ : torusPureCovectors (E := E) 1 0) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultHoloWedge L (p + 1) q ζ (torusDolbeaultHoloWedge L p q ζ α) = 0 := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultHoloWedge_mkQ, torusDolbeaultHoloWedge_mkQ]
  apply (Submodule.Quotient.mk_eq_zero _).2
  have hzero : torusDolbeaultClosedHoloWedge L (p + 1) q ζ
      (torusDolbeaultClosedHoloWedge L p q ζ a) = 0 := by
    apply Subtype.ext
    let l := oneCovectorToCLM ζ.val
    let h₀ : (p + q) + 1 = (p + 1) + q := (Nat.add_right_comm p 1 q).symm
    let h₁ : ((p + 1) + q) + 1 = (p + 1 + 1) + q := (Nat.add_right_comm (p + 1) 1 q).symm
    change TorusSmoothForm.castForm L h₁
        (wedgeOneForm L l (TorusSmoothForm.castForm L h₀ (wedgeOneForm L l a.val))) = 0
    rw [← castForm_wedgeOneForm L h₀, castForm_castForm]
    have hw0 : wedgeOneForm L l (wedgeOneForm L l a.val) = 0 := by
      apply TorusSmoothForm.ext_of_lift
      funext x
      rw [TorusSmoothForm.lift_zero, Pi.zero_apply, lift_wedgeOneForm, lift_wedgeOneForm]
      ext v
      change leftWedge l (leftWedge l (a.val.lift x)) v = 0
      rw [leftWedge_pair_shuffle]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp only [zsmul_eq_mul]
      ring
    rw [hw0, _root_.map_zero]
  rw [hzero]
  exact Submodule.zero_mem _

public theorem torusDolbeaultHoloWedge_antiWedge_add_eq_zero (p q : ℕ)
    (ζ : torusPureCovectors (E := E) 1 0) (ξ : torusPureCovectors (E := E) 0 1)
    (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultHoloWedge L p (q + 1) ζ (torusDolbeaultAntiWedge L p q ξ α) +
      torusDolbeaultAntiWedge L (p + 1) q ξ (torusDolbeaultHoloWedge L p q ζ α) = 0 := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultAntiWedge_mkQ, torusDolbeaultHoloWedge_mkQ,
    torusDolbeaultHoloWedge_mkQ, torusDolbeaultAntiWedge_mkQ, ← LinearMap.map_add]
  apply (Submodule.Quotient.mk_eq_zero _).2
  have hzero :
      torusDolbeaultClosedHoloWedge L p (q + 1) ζ (torusDolbeaultClosedAntiWedge L p q ξ a) +
        torusDolbeaultClosedAntiWedge L (p + 1) q ξ (torusDolbeaultClosedHoloWedge L p q ζ a) =
      0 := by
    apply Subtype.ext
    let l₁ := oneCovectorToCLM ζ.val
    let l₂ := oneCovectorToCLM ξ.val
    let h₀ : (p + q) + 1 = (p + 1) + q := (Nat.add_right_comm p 1 q).symm
    let h₁ : (p + (q + 1)) + 1 = (p + 1) + (q + 1) := (Nat.add_right_comm p 1 (q + 1)).symm
    change TorusSmoothForm.castForm L h₁ (wedgeOneForm L l₁ (wedgeOneForm L l₂ a.val)) +
      wedgeOneForm L l₂ (TorusSmoothForm.castForm L h₀ (wedgeOneForm L l₁ a.val)) = 0
    have hcast :
        wedgeOneForm L l₂ (TorusSmoothForm.castForm L h₀ (wedgeOneForm L l₁ a.val)) =
          TorusSmoothForm.castForm L h₁ (wedgeOneForm L l₂ (wedgeOneForm L l₁ a.val)) :=
      (castForm_wedgeOneForm L h₀ l₂ (wedgeOneForm L l₁ a.val)).symm
    rw [hcast, ← map_add]
    have hw0 :
        wedgeOneForm L l₁ (wedgeOneForm L l₂ a.val) +
          wedgeOneForm L l₂ (wedgeOneForm L l₁ a.val) = 0 := by
      apply TorusSmoothForm.ext_of_lift
      funext x
      rw [TorusSmoothForm.lift_add, Pi.add_apply, TorusSmoothForm.lift_zero, Pi.zero_apply,
        lift_wedgeOneForm, lift_wedgeOneForm, lift_wedgeOneForm, lift_wedgeOneForm]
      ext v
      rw [ContinuousAlternatingMap.add_apply]
      change leftWedge l₁ (leftWedge l₂ (a.val.lift x)) v +
        leftWedge l₂ (leftWedge l₁ (a.val.lift x)) v = 0
      rw [leftWedge_pair_shuffle, leftWedge_pair_shuffle, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      simp only [zsmul_eq_mul]
      ring
    rw [hw0, _root_.map_zero]
  rw [hzero]
  exact Submodule.zero_mem _

/-- Koszul canonical anticommutation relation on `H^{0, q}_{\bar\partial}(E ⧸ L)`:
`ι_z (ζ ∧ α) = ζ(z) • α` (since `ι_z α = 0` in holomorphic degree `0`). -/
public theorem torusDolbeaultInterior_holoWedge_zero (q : ℕ) (z : E)
    (ζ : torusPureCovectors (E := E) 1 0) (α : TorusDolbeaultCohomology L 0 q) :
    torusDolbeaultInterior L 0 q z (torusDolbeaultHoloWedge L 0 q ζ α) =
      (oneCovectorToCLM ζ.val z) • α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L 0 q).mkQ_surjective α
  rw [torusDolbeaultHoloWedge_mkQ, torusDolbeaultInterior_mkQ, ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  let l := oneCovectorToCLM ζ.val
  change holomorphicInteriorForm L z
      (TorusSmoothForm.castForm L (Nat.add_right_comm 0 1 q)
        (TorusSmoothForm.castForm L (Nat.add_right_comm 0 1 q).symm
          (wedgeOneForm L l a.val))) =
    (l z) • a.val
  rw [castForm_castForm, castForm_rfl]
  obtain ⟨ha_pure, _⟩ := (mem_torusDolbeaultClosed_iff L 0 q a.val).1 a.property
  cases q with
  | zero =>
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [lift_holomorphicInteriorForm, TorusSmoothForm.lift_smul, Pi.smul_apply]
    have hl := congrFun (lift_wedgeOneForm L l a.val) x
    rw [hl]
    exact holomorphicInterior_leftWedge_holo_zero l (oneCovectorToCLM_holo_of_pure ζ)
      (a.val.lift x) z
  | succ q =>
    have ha0 : holomorphicInteriorForm L z a.val = 0 :=
      holomorphicInteriorForm_zero_of_pure_zero L z ha_pure
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [lift_holomorphicInteriorForm, TorusSmoothForm.lift_smul, Pi.smul_apply]
    have hl := congrFun (lift_wedgeOneForm L l a.val) x
    rw [hl]
    have hx0 : holomorphicInterior z (a.val.lift x) = 0 := by
      have h := congrFun (congrArg TorusSmoothForm.lift ha0) x
      simpa only [lift_holomorphicInteriorForm, TorusSmoothForm.lift_zero, Pi.zero_apply] using h
    have hcar := holomorphicInterior_leftWedge_holo l (oneCovectorToCLM_holo_of_pure ζ)
      (a.val.lift x) z
    have hl0 : leftWedge l (holomorphicInterior z (a.val.lift x)) = 0 := by
      rw [hx0, ← leftWedgeCLM_apply, _root_.map_zero]
    rwa [hl0, add_zero] at hcar

/-- **Koszul canonical anticommutation relation** on `H^{p + 1, q}_{\bar\partial}(E ⧸ L)`:
`ι_z (ζ ∧ α) + ζ ∧ (ι_z α) = ζ(z) • α`. -/
public theorem torusDolbeaultInterior_holoWedge_succ (p q : ℕ) (z : E)
    (ζ : torusPureCovectors (E := E) 1 0) (α : TorusDolbeaultCohomology L (p + 1) q) :
    torusDolbeaultInterior L (p + 1) q z (torusDolbeaultHoloWedge L (p + 1) q ζ α) +
      torusDolbeaultHoloWedge L p q ζ (torusDolbeaultInterior L p q z α) =
      (oneCovectorToCLM ζ.val z) • α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L (p + 1) q).mkQ_surjective α
  rw [torusDolbeaultHoloWedge_mkQ, torusDolbeaultInterior_mkQ,
    torusDolbeaultInterior_mkQ, torusDolbeaultHoloWedge_mkQ,
    ← LinearMap.map_add, ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  let l := oneCovectorToCLM ζ.val
  let hdeg : (p + 1) + q = (p + q) + 1 := Nat.add_right_comm p 1 q
  let a' : TorusSmoothForm L ((p + q) + 1) := TorusSmoothForm.castForm L hdeg a.val
  have ha_back : TorusSmoothForm.castForm L hdeg.symm a' = a.val := by
    dsimp only [a']
    rw [castForm_castForm, castForm_rfl]
  change holomorphicInteriorForm L z
      (TorusSmoothForm.castForm L (Nat.add_right_comm (p + 1) 1 q)
        (TorusSmoothForm.castForm L (Nat.add_right_comm (p + 1) 1 q).symm
          (wedgeOneForm L l a.val))) +
    TorusSmoothForm.castForm L hdeg.symm
      (wedgeOneForm L l (holomorphicInteriorForm L z a')) =
    (l z) • a.val
  rw [castForm_castForm, castForm_rfl]
  have hterm1 :
      holomorphicInteriorForm L z (wedgeOneForm L l a.val) =
        TorusSmoothForm.castForm L hdeg.symm
          (holomorphicInteriorForm L z (wedgeOneForm L l a')) := by
    conv_lhs => rw [← ha_back]
    rw [← castForm_wedgeOneForm L hdeg.symm l a',
      ← castForm_holomorphicInteriorForm L hdeg.symm z (wedgeOneForm L l a')]
  rw [hterm1, ← map_add]
  have hsum :
      holomorphicInteriorForm L z (wedgeOneForm L l a') +
        wedgeOneForm L l (holomorphicInteriorForm L z a') =
      (l z) • a' := by
    apply TorusSmoothForm.ext_of_lift
    funext x
    rw [TorusSmoothForm.lift_add, Pi.add_apply, TorusSmoothForm.lift_smul, Pi.smul_apply,
      lift_holomorphicInteriorForm]
    have hl₁ := congrFun (lift_wedgeOneForm L l a') x
    have hl₂ := congrFun (lift_wedgeOneForm L l (holomorphicInteriorForm L z a')) x
    rw [hl₁, hl₂, lift_holomorphicInteriorForm]
    exact holomorphicInterior_leftWedge_holo l (oneCovectorToCLM_holo_of_pure ζ) (a'.lift x) z
  rw [hsum, map_smul, ha_back]

end HolomorphicOneFormWedge

section OneFormWedgeBridge

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Pointwise agreement of `wedgeOneForm` with `TorusSmoothForm.wedge` by a constant 1-form. -/
public theorem wedgeOneForm_eq_castForm_wedge_constant {k : ℕ} (c : Alt 1 E)
    (a : TorusSmoothForm L k) :
    wedgeOneForm L (oneCovectorToCLM c) a =
      TorusSmoothForm.castForm L (Nat.add_comm 1 k)
        (TorusSmoothForm.wedge L (TorusSmoothForm.constant L 1 c) a) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [congrFun (lift_wedgeOneForm L (oneCovectorToCLM c) a) x]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.lift_wedge,
    TorusSmoothForm.lift_constant,
    TorusHodgeRiemann.wedgeCovector_one_eval c (a.lift x) v,
    leftWedge_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [oneCovectorToCLM_apply]
  have hrem : i.removeNth v = v ∘ i.succAbove := rfl
  rw [hrem]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **`torusDolbeaultAntiWedge` agrees with `torusDolbeaultWedge`** against the class of the
constant `(0, 1)`-form `ξ`. -/
public theorem torusDolbeaultAntiWedge_eq_wedge (p q : ℕ)
    (ξ : torusPureCovectors (E := E) 0 1) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultAntiWedge L p q ξ α =
      torusDolbeaultCastEquiv L (Nat.zero_add p) (Nat.add_comm 1 q)
        (torusDolbeaultWedge L 0 1 p q (torusDolbeaultClass L 0 1 ξ) α) := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultAntiWedge_mkQ,
    torusDolbeaultClass_eq_mkQ_constant L 0 1 ξ
      (constant_pureCovector_mem_dolbeaultClosed L 0 1 ξ),
    torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ]
  congr 1
  apply Subtype.ext
  rw [torusDolbeaultClosedAntiWedge_val, wedgeOneForm_eq_castForm_wedge_constant L ξ.val a.val]
  dsimp only
  rw [torusDolbeaultClosedWedge_val]
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [TorusSmoothForm.lift_castForm_apply]
  rfl

/-- **`torusDolbeaultHoloWedge` agrees with `torusDolbeaultWedge`** against the class of the
constant `(1, 0)`-form `ζ`. -/
public theorem torusDolbeaultHoloWedge_eq_wedge (p q : ℕ)
    (ζ : torusPureCovectors (E := E) 1 0) (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultHoloWedge L p q ζ α =
      torusDolbeaultCastEquiv L (Nat.add_comm 1 p) (Nat.zero_add q)
        (torusDolbeaultWedge L 1 0 p q (torusDolbeaultClass L 1 0 ζ) α) := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultHoloWedge_mkQ,
    torusDolbeaultClass_eq_mkQ_constant L 1 0 ζ
      (constant_pureCovector_mem_dolbeaultClosed L 1 0 ζ),
    torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ]
  congr 1
  apply Subtype.ext
  rw [torusDolbeaultClosedHoloWedge_val, wedgeOneForm_eq_castForm_wedge_constant L ζ.val a.val]
  dsimp only
  rw [torusDolbeaultClosedWedge_val]
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [TorusSmoothForm.lift_castForm_apply]
  rfl

end OneFormWedgeBridge
end CartanAndDolbeault
end SmoothFormContraction

end
end TruthMines.Core.Geometry.Hodge
