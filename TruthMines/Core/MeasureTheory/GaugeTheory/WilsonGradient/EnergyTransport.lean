module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.GlobalFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.ODE.Gronwall

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.TransportAlgebra

/-!
# Volume-independent transport of Wilson plaquette energy

The true link gradient is a sum of oriented plaquette-edge occurrences.
The Frobenius norm of each term is controlled by the corresponding
plaquette defect. A completed square at each link yields a differential
inequality quadratic in the local log-weight oscillation.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.Elementwise InnerProductSpace

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

noncomputable section

private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

private def frobeniusVector {N : ℕ} (A : Mat N) : EuclideanSpace ℂ (Fin N × Fin N) :=
  WithLp.toLp 2 (fun ij : Fin N × Fin N => A ij.1 ij.2)

private theorem frobeniusVector_add {N : ℕ} (A B : Mat N) :
    frobeniusVector (A + B) = frobeniusVector A + frobeniusVector B := rfl

private theorem frobeniusVector_smul {N : ℕ} (c : ℂ) (A : Mat N) :
    frobeniusVector (c • A) = c • frobeniusVector A := rfl


private theorem inner_frobenius {N : ℕ} (A B : Mat N) :
    inner ℂ (frobeniusVector A) (frobeniusVector B) = TruthMines.Core.hsInner A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, TruthMines.Core.hsInner_eq_sum]
  simp [frobeniusVector, mul_comm]

private theorem re_inner_frobenius {N : ℕ} (A B : Mat N) :
    (inner ℂ (frobeniusVector A) (frobeniusVector B)).re = (Aᴴ * B).trace.re :=
  congrArg Complex.re (inner_frobenius A B)

private theorem frobenius_norm_sq_eq_hsNormSq {N : ℕ} (A : Mat N) :
    ‖frobeniusVector A‖ ^ 2 = TruthMines.Core.hsNormSq A := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg Complex.re ((inner_frobenius A A).trans (TruthMines.Core.hsInner_self_eq_hsNormSq A))

private theorem frobenius_norm_sq {N : ℕ} (A : Mat N) :
    ‖frobeniusVector A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact re_inner_frobenius A A

/-- The four link occurrences of an oriented plaquette (including multiplicity on thin tori). -/
def plaquetteEdge {L : Fin 4 → ℕ} (p : Plaquette4D L) (i : Fin 4) : Link4D L :=
  ![(p.1.1, p.1.2.1), (shiftSite p.1.1 p.1.2.1, p.1.2.2),
    (shiftSite p.1.1 p.1.2.2, p.1.2.1), (p.1.1, p.1.2.2)] i

private def slotOrientation (i : Fin 4) : ℝ := ![1, 1, -1, -1] i

private def cyclicPlaquetteWord {N : ℕ} {L : Fin 4 → ℕ}
    (U : WilsonMatrixConfig N L) (p : Plaquette4D L) (i : Fin 4) : Mat N :=
  let a := U (plaquetteEdge p 0)
  let b := U (plaquetteEdge p 1)
  let c := (U (plaquetteEdge p 2))ᴴ
  let d := (U (plaquetteEdge p 3))ᴴ
  ![a*b*c*d, b*c*d*a, d*a*b*c, a*b*c*d] i

private theorem cyclicPlaquetteWord_trace {N : ℕ} {L : Fin 4 → ℕ}
    (U : WilsonMatrixConfig N L) (p : Plaquette4D L) (i : Fin 4) :
    (cyclicPlaquetteWord U p i).trace = (ambientPlaquetteWord U p).trace := by
  let a := U (plaquetteEdge p 0)
  let b := U (plaquetteEdge p 1)
  let c := (U (plaquetteEdge p 2))ᴴ
  let d := (U (plaquetteEdge p 3))ᴴ
  change (![a*b*c*d, b*c*d*a, d*a*b*c, a*b*c*d] i).trace = (a*b*c*d).trace
  fin_cases i
  · rfl
  · change (b*c*d*a).trace = (a*b*c*d).trace
    rw [Matrix.trace_mul_comm _ a]
    congr 1
    noncomm_ring
  · change (d*a*b*c).trace = (a*b*c*d).trace
    rw [Matrix.mul_assoc d a, Matrix.mul_assoc d (a*b), Matrix.trace_mul_comm d]
  · rfl

private theorem cyclicPlaquetteWord_unitary {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) (i : Fin 4) :
    cyclicPlaquetteWord (rawGaugeConfig U) p i ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  let a : SUN N := U (plaquetteEdge p 0)
  let b : SUN N := U (plaquetteEdge p 1)
  let c : SUN N := (U (plaquetteEdge p 2))⁻¹
  let d : SUN N := (U (plaquetteEdge p 3))⁻¹
  have h : cyclicPlaquetteWord (rawGaugeConfig U) p i =
      (![a*b*c*d, b*c*d*a, d*a*b*c, a*b*c*d] i : SUN N).1 := by
    fin_cases i <;> rfl
  rw [h]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp (![a*b*c*d,b*c*d*a,d*a*b*c,a*b*c*d] i : SUN N).2).1

private theorem norm_frob_unitary_sub_one_adj {N : ℕ} (Q : Mat N)
    (hQ : Q ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖frobeniusVector (Qᴴ - 1)‖ ^ 2 = 2 * ((N : ℝ) - Q.trace.re) := by
  rw [frobenius_norm_sq_eq_hsNormSq, show Qᴴ - 1 = (Q-1)ᴴ by simp,
    TruthMines.Core.hsNormSq_conjTranspose]
  exact TruthMines.Core.unitary_hsNormSq_sub_one_eq_two_mul_defect hQ

/-- Defect of the native plaquette, as a function on ambient matrix fields. -/
def plaquetteEnergy {N : ℕ} {L : Fin 4 → ℕ} (A : WilsonMatrixConfig N L) (p : Plaquette4D L) : ℝ :=
  1 - (ambientPlaquetteWord A p).trace.re / (N : ℝ)

private def plaquetteSlotForce {N : ℕ} {L : Fin 4 → ℕ}
    (A : WilsonMatrixConfig N L) (p : Plaquette4D L) (i : Fin 4) : Mat N :=
  ((slotOrientation i / (N : ℝ) : ℝ) : ℂ) • lieProjection ((cyclicPlaquetteWord A p i)ᴴ)

private theorem slotOrientation_sq (i : Fin 4) : (slotOrientation i)^2 = 1 := by
  fin_cases i <;> norm_num [slotOrientation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

private theorem frobeniusVector_sub {N : ℕ} (A B : Mat N) :
    frobeniusVector (A - B) = frobeniusVector A - frobeniusVector B := rfl

private theorem frobeniusVector_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Mat N) :
    frobeniusVector (∑ i ∈ s, A i) = ∑ i ∈ s, frobeniusVector (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [Finset.sum_insert hi, frobeniusVector_add, ih]

private theorem frobenius_projection_contracts {N : ℕ} (hN : 0 < N) (A : Mat N) :
    ‖frobeniusVector (lieProjection A)‖ ^ 2 ≤ ‖frobeniusVector A‖ ^ 2 := by
  let P := lieProjection A
  have hP : (inner ℂ (frobeniusVector A) (frobeniusVector P)).re =
      ‖frobeniusVector P‖^2 := by
    rw [re_inner_frobenius, frobenius_norm_sq]
    exact (lieProjection_realTrace_pairing A P (lieProjection_conjTranspose A)
      (lieProjection_trace hN A)).symm
  have hp' : (inner ℂ (frobeniusVector P) (frobeniusVector A)).re =
      ‖frobeniusVector P‖^2 := by
    have hc := congrArg Complex.re (inner_conj_symm (frobeniusVector P) (frobeniusVector A))
    change (star (inner ℂ (frobeniusVector A) (frobeniusVector P))).re =
      (inner ℂ (frobeniusVector P) (frobeniusVector A)).re at hc
    rw [Complex.star_def, Complex.conj_re] at hc
    exact hc.symm.trans hP
  have hE : ‖frobeniusVector (A-P)‖^2 =
      ‖frobeniusVector A‖^2 - ‖frobeniusVector P‖^2 := by
    simp only [frobeniusVector_sub]
    let x := frobeniusVector A
    let y := frobeniusVector P
    calc
      ‖x-y‖^2 = (inner ℂ (x-y) (x-y)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = _ := by
        rw [inner_sub_sub_self]
        have hn (z : EuclideanSpace ℂ (Fin N × Fin N)) : ‖z‖^2 = (inner ℂ z z).re :=
          norm_sq_eq_re_inner (𝕜 := ℂ) z
        simp only [x, y, Complex.add_re, Complex.sub_re, hP, hp', ← hn]
        ring
  linarith [sq_nonneg ‖frobeniusVector (A-P)‖]

private theorem lieProjection_sub_one {N : ℕ} (A : Mat N) :
    lieProjection (A-1) = lieProjection A := by
  simp only [lieProjection, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [show A - 1 - (Aᴴ - 1) = A - Aᴴ by abel]

private theorem norm_plaquetteSlotForce_sq_le {N : ℕ} {L : Fin 4 → ℕ}
    (hN : 0 < N) (U : GaugeConfig N L) (p : Plaquette4D L) (i : Fin 4) :
    ‖frobeniusVector (plaquetteSlotForce (rawGaugeConfig U) p i)‖^2 ≤
      (2 / (N : ℝ)) * plaquetteEnergy (rawGaugeConfig U) p := by
  let Q := cyclicPlaquetteWord (rawGaugeConfig U) p i
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hcontr := frobenius_projection_contracts hN (Qᴴ - 1)
  rw [lieProjection_sub_one, norm_frob_unitary_sub_one_adj Q (cyclicPlaquetteWord_unitary U p i),
    show Q.trace = (ambientPlaquetteWord (rawGaugeConfig U) p).trace from
      cyclicPlaquetteWord_trace _ p i] at hcontr
  rw [plaquetteSlotForce, frobeniusVector_smul, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, slotOrientation_sq]
  refine (mul_le_mul_of_nonneg_left hcontr (by positivity)).trans_eq ?_
  unfold plaquetteEnergy
  field_simp

private theorem realTrace_slotPair {N : ℕ} {L : Fin 4 → ℕ}
    (A : WilsonMatrixConfig N L) (p : Plaquette4D L) (i : Fin 4) (Z : Mat N)
    (hZ : Zᴴ = -Z ∧ Z.trace = 0) :
    (inner ℂ (frobeniusVector (plaquetteSlotForce A p i)) (frobeniusVector Z)).re =
      (slotOrientation i / (N : ℝ)) * ((cyclicPlaquetteWord A p i) * Z).trace.re := by
  rw [re_inner_frobenius]
  simp only [plaquetteSlotForce, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [lieProjection_realTrace_pairing _ _ hZ.1 hZ.2, conjTranspose_conjTranspose]

private theorem hasDerivAt_mulMat {N : ℕ} {A B : ℝ → Mat N} {t : ℝ} {A' B' : Mat N}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := by
  have h := hasDerivWithinAt_matrix_mul
     (s := univ) hA.hasDerivWithinAt hB.hasDerivWithinAt
  exact h.hasDerivAt Filter.univ_mem

private theorem hasDerivAt_adjointMat {N : ℕ} {A : ℝ → Mat N} {t : ℝ} {A' : Mat N}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s)ᴴ) A'ᴴ t := by
  exact (hasDerivWithinAt_matrix_conjTranspose (s := univ) hA.hasDerivWithinAt).hasDerivAt Filter.univ_mem

private theorem hasDerivAt_realTraceMat {N : ℕ} {A : ℝ → Mat N} {t : ℝ} {A' : Mat N}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).trace.re) A'.trace.re t := by
  have hdiag (i : Fin N) : HasDerivAt (fun s => A s i i) (A' i i) t :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hdiag i))

private theorem plaquetteEnergy_hasDerivAt {N : ℕ} {L : Fin 4 → ℕ}
    (X : ℝ → WilsonMatrixConfig N L) (t : ℝ) (Z : WilsonMatrixConfig N L)
    (h : HasDerivAt X (fun e => Z e * X t e) t)
    (hZ : ∀ e, (Z e)ᴴ = -Z e ∧ (Z e).trace = 0) (p : Plaquette4D L) :
    HasDerivAt (fun s => plaquetteEnergy (X s) p)
      (-∑ i, (inner ℂ (frobeniusVector (plaquetteSlotForce (X t) p i))
                    (frobeniusVector (Z (plaquetteEdge p i)))).re) t := by
  let a (s : ℝ) := X s (plaquetteEdge p 0)
  let b (s : ℝ) := X s (plaquetteEdge p 1)
  let c (s : ℝ) := (X s (plaquetteEdge p 2))ᴴ
  let d (s : ℝ) := (X s (plaquetteEdge p 3))ᴴ
  let z (i : Fin 4) := Z (plaquetteEdge p i)
  have ha : HasDerivAt a (z 0 * a t) t := hasDerivAt_pi.1 h _
  have hb : HasDerivAt b (z 1 * b t) t := hasDerivAt_pi.1 h _
  have hc : HasDerivAt c (-(c t * z 2)) t := by
    simpa only [c, z, conjTranspose_mul, (hZ _).1, Matrix.mul_neg] using
      hasDerivAt_adjointMat (hasDerivAt_pi.1 h (plaquetteEdge p 2))
  have hd : HasDerivAt d (-(d t * z 3)) t := by
    simpa only [d, z, conjTranspose_mul, (hZ _).1, Matrix.mul_neg] using
      hasDerivAt_adjointMat (hasDerivAt_pi.1 h (plaquetteEdge p 3))
  have hword := hasDerivAt_mulMat (hasDerivAt_mulMat (hasDerivAt_mulMat ha hb) hc) hd
  let A := a t
  let B := b t
  let C := c t
  let D := d t
  have htrace := (hasDerivAt_realTraceMat hword).div_const (N : ℝ)
  have hE := htrace.const_sub 1
  change HasDerivAt (fun s => plaquetteEnergy (X s) p) _ t at hE
  convert hE using 1
  simp only [realTrace_slotPair _ _ _ _ (hZ _), Fin.sum_univ_four, cyclicPlaquetteWord,
    slotOrientation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change -((1 / (N : ℝ)) * ((A*B*C*D)*z 0).trace.re +
      (1 / (N : ℝ)) * ((B*C*D*A)*z 1).trace.re +
      (-1 / (N : ℝ)) * ((D*A*B*C)*z 2).trace.re +
      (-1 / (N : ℝ)) * ((A*B*C*D)*z 3).trace.re) = _
  have hpoly :
      ((z 0 * A * B + A * (z 1*B))*C + A*B * -(C*z 2))*D + A*B*C * -(D*z 3)
      = z 0 * (A*B*C*D) + A * (z 1 * (B*C*D)) -
        ((A*B*C) * (z 2 * D)) - (A*B*C*D)*z 3 := by noncomm_ring
  change _ = -(_ : ℝ)
  rw [hpoly]
  have h1 : (A * (z 1 * (B*C*D))).trace = ((B*C*D*A)*z 1).trace := by
    calc
      _ = ((A * z 1) * (B*C*D)).trace := by congr 1; noncomm_ring
      _ = ((B*C*D) * (A*z 1)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; noncomm_ring
  have h2 : ((A*B*C) * (z 2 * D)).trace = ((D*A*B*C)*z 2).trace := by
    rw [show (A*B*C) * (z 2 * D) = ((A*B*C)*z 2)*D by noncomm_ring, Matrix.trace_mul_comm _ D]
    congr 1
    noncomm_ring
  simp only [Matrix.trace_add, Matrix.trace_sub, h1, h2,
    Matrix.trace_mul_comm (z 0) (A*B*C*D), Complex.add_re, Complex.sub_re]
  ring


private abbrev Slot (L : Fin 4 → ℕ) := Plaquette4D L × Fin 4

private def slotLink {L : Fin 4 → ℕ} (q : Slot L) : Link4D L := plaquetteEdge q.1 q.2

private def incidentSlots {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Finset (Slot L) := Finset.univ.filter fun q => slotLink q = e

private theorem slotLink_sum_fiberwise {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {A : Type*} [AddCommMonoid A] (f : Slot L → A) :
    (∑ e, ∑ q ∈ incidentSlots e, f q) = ∑ q, f q :=
  Finset.univ.sum_fiberwise slotLink f

private theorem shiftSite_injective_forTransport {L : Fin 4 → ℕ} (μ : Fin 4) :
    Function.Injective (fun x : Site4D L => shiftSite x μ) := by
  intro x y he
  funext ν
  have hv := congrFun he ν
  by_cases h : ν = μ
  · subst ν
    simpa [shiftSite] using hv
  · simpa [shiftSite, Function.update_of_ne h] using hv

private abbrev Orientation := {r : Fin 4 × Fin 4 // r.1 < r.2}

private theorem incidentSlots_card_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    (incidentSlots e).card ≤ 24 := by
  let code (q : Slot L) : Orientation × Fin 4 := (⟨q.1.1.2, q.1.2⟩, q.2)
  have h : (incidentSlots e).card ≤ (Finset.univ : Finset (Orientation × Fin 4)).card := by
    refine Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨⟨⟨x,a,b⟩,hab⟩,i⟩ hi ⟨⟨⟨y,c,d⟩,hcd⟩,j⟩ hj he
    have ha : a = c := congrArg (fun k : Orientation × Fin 4 => k.1.1.1) he
    have hb : b = d := congrArg (fun k : Orientation × Fin 4 => k.1.1.2) he
    have hij : i = j := congrArg Prod.snd he
    subst c; subst d; subst j
    have hE : plaquetteEdge (L := L) ⟨(x,a,b),hab⟩ i =
        plaquetteEdge (L := L) ⟨(y,a,b),hcd⟩ i := by
      exact (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
    have hxy : x = y := by
      have hsites := congrArg Prod.fst hE
      fin_cases i
      · exact hsites
      · exact shiftSite_injective_forTransport a hsites
      · exact shiftSite_injective_forTransport b hsites
      · exact hsites
    subst y
    rfl
  have hc : (Finset.univ : Finset (Orientation × Fin 4)).card = 24 := by decide
  exact h.trans_eq hc

private theorem sum_slot_force_in_Lie {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (A : WilsonMatrixConfig N L) (e : Link4D L) :
    let G := ∑ q ∈ incidentSlots e, plaquetteSlotForce A q.1 q.2
    Gᴴ = -G ∧ G.trace = 0 := by
  simp [plaquetteSlotForce, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Complex.conj_ofReal, lieProjection_conjTranspose, lieProjection_trace hN, smul_neg,
    Finset.sum_neg_distrib, Matrix.trace_sum, Matrix.trace_smul]

private theorem plaquetteSlotForce_sum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (A : WilsonMatrixConfig N L) (e : Link4D L) :
    wilsonLeftLogForce 1 A e = ∑ q ∈ incidentSlots e, plaquetteSlotForce A q.1 q.2 := by
  let G (k : Link4D L) := ∑ q ∈ incidentSlots k, plaquetteSlotForce A q.1 q.2
  let Δ (k : Link4D L) := wilsonLeftLogForce 1 A k - G k
  let Z (k : Link4D L) := if k = e then Δ e else 0
  have hz (k : Link4D L) : (Z k)ᴴ = -Z k ∧ (Z k).trace = 0 := by
    by_cases h : k = e
    · obtain ⟨h1,h2⟩ := wilsonLeftLogForce_in_LieAlgebra hN 1 A e
      obtain ⟨h3,h4⟩ := sum_slot_force_in_Lie hN A e
      simp [Z, h, Δ, h1, h2, Matrix.conjTranspose_sub, Matrix.trace_sub,
        show (G e)ᴴ = -G e from h3, show (G e).trace = 0 from h4]
      abel
    · simp [Z,h]
  let C (s : ℝ) := A + s • (fun e => Z e * A e)
  have hc₀ : C 0 = A := by simp [C]
  have hc' : HasDerivAt C (fun e => Z e * C 0 e) 0 := by
    rw [hc₀]
    apply hasDerivAt_pi.2
    intro k
    apply hasDerivAt_pi.2
    intro i
    apply hasDerivAt_pi.2
    intro j
    change HasDerivAt (fun s : ℝ => A k i j + s • (Z k * A k) i j) ((Z k * A k) i j) 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const ((Z k * A k) i j)).const_add (A k i j)
  have h₂ := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Plaquette4D L))) (fun p _ =>
    plaquetteEnergy_hasDerivAt C 0 Z hc' hz p)
  have hχ (s : ℝ) : (∑ p, plaquetteEnergy (C s) p) = ambientWilsonAction 1 (C s) := by
    simp [ambientWilsonAction, plaquetteEnergy]
  have h₃ := (contDiff_ambientWilsonAction (N := N) (L := L) 1).differentiable (by simp) A
  have hcA : HasDerivAt C (fun k => Z k * A k) 0 := by
    simpa only [hc₀] using hc'
  have hdf : HasFDerivAt (ambientWilsonAction 1) (fderiv ℝ (ambientWilsonAction 1) A) (C 0) := by
    rw [hc₀]
    exact h₃.hasFDerivAt
  -- This is now the differential of the same native action evaluated in a
  -- variation supported at e. Group the four occurrences by their link.
  have hvar : fderiv ℝ (ambientWilsonAction (N := N) (L := L) 1) A (fun e => Z e * A e) =
      -(∑ k, ((wilsonLeftLogForce 1 A k)ᴴ * Z k).trace.re) :=
    wilsonLeftLogForce_exact_firstVariation 1 A Z hz
  have hh : HasDerivAt (fun s => ambientWilsonAction 1 (C s))
      (-(∑ k, ((wilsonLeftLogForce 1 A k)ᴴ * Z k).trace.re)) 0 := by
    rw [← hvar]
    exact hdf.comp_hasDerivAt 0 hcA
  simp only [hc₀, re_inner_frobenius, Finset.sum_neg_distrib] at h₂
  have hEq : (∑ k, ((wilsonLeftLogForce 1 A k)ᴴ * Z k).trace.re) =
      ∑ p, ∑ i, ((plaquetteSlotForce A p i)ᴴ * Z (plaquetteEdge p i)).trace.re := by
    apply neg_injective
    have h₂' := h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => (hχ s).symm))
    exact hh.unique h₂'
  let f (q : Slot L) := ((plaquetteSlotForce A q.1 q.2)ᴴ * Z (plaquetteEdge q.1 q.2)).trace.re
  have hEqFib : (∑ k, ((wilsonLeftLogForce 1 A k)ᴴ * Z k).trace.re) =
      ∑ k, ∑ q ∈ incidentSlots k, f q :=
    hEq.trans ((Fintype.sum_prod_type f).symm.trans (slotLink_sum_fiberwise f).symm)
  have hLink (k : Link4D L) :
      (∑ q ∈ incidentSlots k, ((plaquetteSlotForce A q.1 q.2)ᴴ * Z (plaquetteEdge q.1 q.2)).trace.re) =
        ((G k)ᴴ * Z k).trace.re := by
    simp only [G, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun q hq => by
      rw [show plaquetteEdge q.1 q.2 = k from (Finset.mem_filter.1 hq).2]
  simp only [f, hLink] at hEqFib
  have hE : ((wilsonLeftLogForce 1 A e)ᴴ * (Δ e)).trace.re = ((G e)ᴴ * (Δ e)).trace.re := by
    classical
    simpa only [Z, apply_ite, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hEqFib
  have hzE : ((Δ e)ᴴ * Δ e).trace.re = 0 := by
    simpa [Δ, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] using
      sub_eq_zero.mpr hE
  rw [trace_gram_real_eq_hsNormSq] at hzE
  have h0 : Δ e = 0 := (TruthMines.Core.hsNormSq_eq_zero_iff _).mp hzE
  exact sub_eq_zero.mp h0


/-- Weighted energy of the native plaquettes. In the continuum scaling the
weights may be chosen as exponentials of a lattice Lipschitz distance. -/
def weightedPlaquetteEnergy {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ∑ p, w p * plaquetteEnergy (rawGaugeConfig U) p

private theorem wilsonGradientFlow_weightedEnergy_derivative_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (U : GaugeConfig N L)
    (w : Plaquette4D L → ℝ) (b : Link4D L → ℝ) (ε : ℝ)
    (hb : ∀ e, 0 < b e)
    (hw : ∀ q : Slot L, b (slotLink q) ≤ w q.1 ∧ w q.1 ≤ (1+ε) * b (slotLink q))
    (t : ℝ) :
    ∃ v : ℝ, HasDerivAt (fun s => weightedPlaquetteEnergy w (wilsonGradientFlow hN 1 U s)) v t ∧
      v ≤ ((48 / (N : ℝ)) * ε^2) * weightedPlaquetteEnergy w (wilsonGradientFlow hN 1 U t) := by
  let X s := rawGaugeConfig (wilsonGradientFlow hN 1 U s)
  let F := wilsonLeftLogForce 1 (X t)
  let g (q : Slot L) := frobeniusVector (plaquetteSlotForce (X t) q.1 q.2)
  let fp (q : Slot L) := w q.1 * (inner ℂ (g q) (frobeniusVector (F (slotLink q)))).re
  have hF : ∀ e, (F e)ᴴ = - F e ∧ (F e).trace = 0 :=
    wilsonLeftLogForce_in_LieAlgebra hN 1 (X t)
  have hD p := plaquetteEnergy_hasDerivAt X t F (wilsonGradientFlow_hasDerivAt hN 1 U t) hF p
  have hD' := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Plaquette4D L)))
    (fun p _ => (hD p).const_mul (w p))
  have hform : (∑ p, w p * (-∑ i, (inner ℂ (g (p,i))
        (frobeniusVector (F (plaquetteEdge p i)))).re)) = -(∑ q, fp q) := by
    simp only [mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum, Fintype.sum_prod_type, fp, slotLink]
  rw [hform] at hD'
  refine ⟨-(∑ q, fp q), hD', ?_⟩
  have hLocal (e : Link4D L) :
      -(∑ q ∈ incidentSlots e, fp q) ≤
          ((24 : ℝ)*ε^2/4) * ∑ q ∈ incidentSlots e, w q.1 * ‖g q‖^2 := by
    have hEq : frobeniusVector (F e) = ∑ q ∈ incidentSlots e, g q := by
      change frobeniusVector (wilsonLeftLogForce 1 (X t) e) = _
      rw [plaquetteSlotForce_sum hN, frobeniusVector_finset_sum]
    have hf : (∑ q ∈ incidentSlots e, fp q) =
        (inner ℂ (∑ q ∈ incidentSlots e, (w q.1 : ℂ) • g q)
          (frobeniusVector (F e))).re := by
      simp only [sum_inner, Complex.re_sum, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact Finset.sum_congr rfl fun q hq => by
        dsimp only [fp]
        rw [show slotLink q = e from (Finset.mem_filter.1 hq).2]
    rw [hf, hEq]
    exact local_weighted_transport_le (incidentSlots e) g (fun q => w q.1) (b e) ε 24
      (hb e) (incidentSlots_card_le e) fun q hq => by
        have h₁ : slotLink q = e := (Finset.mem_filter.1 hq).2
        simpa only [h₁] using hw q
  have hw₀ (p : Plaquette4D L) : 0 ≤ w p := (hb (slotLink (p,0))).le.trans (hw (p,0)).1
  have hBound : ∑ q, w q.1 * ‖g q‖ ^ 2 ≤
      (4 * (2 / (N : ℝ))) * weightedPlaquetteEnergy w (wilsonGradientFlow hN 1 U t) := by
    calc
      _ ≤ ∑ q : Slot L, w q.1 * ((2/(N : ℝ)) * plaquetteEnergy (X t) q.1) :=
        Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left
            (norm_plaquetteSlotForce_sq_le hN (wilsonGradientFlow hN 1 U t) q.1 q.2) (hw₀ q.1)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, weightedPlaquetteEnergy, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        dsimp [X]
        ring
  calc
    _ = ∑ e, -(∑ q ∈ incidentSlots e, fp q) := by
      simp only [Finset.sum_neg_distrib]
      rw [slotLink_sum_fiberwise]
    _ ≤ ∑ e, (24*ε^2/4) * ∑ q ∈ incidentSlots e, w q.1 * ‖g q‖^2 :=
      Finset.sum_le_sum fun e _ => hLocal e
    _ = (24*ε^2/4) * ∑ q, w q.1 * ‖g q‖^2 := by
      rw [← Finset.mul_sum, slotLink_sum_fiberwise]
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hBound (show 0 ≤ 24*ε^2/4 by positivity) using 1
      ring

/-- Volume-independent weighted transport of the actual Wilson plaquette
energy. Two plaquettes with a common link have close exponential weights.
The dependence on the local log-weight variation is quadratic at zero. -/
theorem wilsonGradientFlow_weightedPlaquetteEnergy_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (U : GaugeConfig N L)
    (ψ : Plaquette4D L → ℝ) (δ : ℝ)
    (hψ : ∀ p q i j, plaquetteEdge p i = plaquetteEdge q j → |ψ p - ψ q| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let w p := Real.exp (δ * ψ p)
    weightedPlaquetteEnergy w (wilsonGradientFlow hN 1 U t) ≤
      Real.exp (((48 / (N : ℝ)) * (Real.exp |δ| - 1)^2) * t) * weightedPlaquetteEnergy w U := by
  let w (p : Plaquette4D L) := Real.exp (δ * ψ p)
  let ε := Real.exp |δ| - 1
  have he (e : Link4D L) : ∃ b : ℝ, 0 < b ∧ ∀ q ∈ incidentSlots e,
      b ≤ w q.1 ∧ w q.1 ≤ (1+ε)*b := by
    by_cases hem : (incidentSlots e).Nonempty
    · obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image (incidentSlots e) (fun p => w p.1) hem
      refine ⟨w p.1, Real.exp_pos _, fun q hq => ⟨hpmin q hq, ?_⟩⟩
      have hLip : |ψ q.1 - ψ p.1| ≤ 1 := hψ _ _ _ _
        ((Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hp).2.symm)
      have hδ : δ * (ψ q.1 - ψ p.1) ≤ |δ| := by
        calc
          _ ≤ |δ * (ψ q.1 - ψ p.1)| := le_abs_self _
          _ = |δ| * |ψ q.1 - ψ p.1| := abs_mul _ _
          _ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left hLip (abs_nonneg _)
          _ = _ := mul_one _
      have hC : 1 + ε = Real.exp |δ| := by dsimp [ε]; ring
      rw [hC]
      calc
        _ = w p.1 * Real.exp (δ * (ψ q.1 - ψ p.1)) := by
          dsimp [w]
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ Real.exp |δ| * w p.1 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ) (Real.exp_pos _).le
    · exact ⟨1, zero_lt_one, fun q hq => (hem ⟨q,hq⟩).elim⟩
  choose b hb hbw using he
  have hbw' (q : Slot L) : b (slotLink q) ≤ w q.1 ∧ w q.1 ≤ (1+ε)*b (slotLink q) :=
    hbw (slotLink q) q (Finset.mem_filter.2 ⟨Finset.mem_univ _,rfl⟩)
  choose v hv hV using wilsonGradientFlow_weightedEnergy_derivative_le hN U w b ε hb hbw'
  let W (s : ℝ) := weightedPlaquetteEnergy w (wilsonGradientFlow hN 1 U s)
  have H := le_gronwallBound_of_liminf_deriv_right_le (f := W) (f' := v)
    (K := (48/(N : ℝ))*ε^2) (ε := 0) (δ := W 0)
    (fun s _ => (hv s).continuousAt.continuousWithinAt)
    (fun s _ a ha => (hv s).hasDerivWithinAt.liminf_right_slope_le ha)
    (le_refl _) (fun s _ => by simpa only [add_zero] using hV s)
    t (right_mem_Icc.mpr ht)
  simpa only [gronwallBound_ε0, sub_zero, mul_comm, W, wilsonGradientFlow_zero, w, ε] using H

/-- The actual Wilson plaquette energy in a finite plaquette region. -/
def plaquetteEnergyIn {N : ℕ} {L : Fin 4 → ℕ} (S : Finset (Plaquette4D L))
    (U : GaugeConfig N L) : ℝ := ∑ p ∈ S, plaquetteEnergy (rawGaugeConfig U) p

/-- Local energy transport across a buffer. A nonpositive link-Lipschitz
profile vanishes in the observed region and falls by at least `r` outside
the initial near region. The estimate separates near and far energy. -/
theorem wilsonGradientFlow_localEnergy_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (U : GaugeConfig N L)
    (S near : Finset (Plaquette4D L)) (ψ : Plaquette4D L → ℝ) (δ r : ℝ)
    (hδ : 0 ≤ δ) (hψ : ∀ p q i j, plaquetteEdge p i = plaquetteEdge q j → |ψ p - ψ q| ≤ 1)
    (h0 : ∀ p, ψ p ≤ 0) (hS : ∀ p ∈ S, ψ p = 0) (hFar : ∀ p ∉ near, ψ p ≤ -r)
    {t : ℝ} (ht : 0 ≤ t) :
    let a := (48 / (N : ℝ)) * (Real.exp δ - 1)^2 * t
    plaquetteEnergyIn S (wilsonGradientFlow hN 1 U t) ≤
      Real.exp a * plaquetteEnergyIn near U + Real.exp (a - δ*r) * plaquetteEnergyIn nearᶜ U := by
  classical
  let w (p : Plaquette4D L) := Real.exp (δ * ψ p)
  let a := (48 / (N : ℝ)) * (Real.exp δ - 1)^2 * t
  have hnn (V : GaugeConfig N L) (p : Plaquette4D L) :
      0 ≤ plaquetteEnergy (rawGaugeConfig V) p :=
    plaquetteDefect_nonneg (by omega) V p
  have hW (V : GaugeConfig N L) : plaquetteEnergyIn S V ≤ weightedPlaquetteEnergy w V := by
    calc
      _ = ∑ p ∈ S, w p * plaquetteEnergy (rawGaugeConfig V) p := by
        exact Finset.sum_congr rfl fun p hp => by simp [w, hS p hp]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => mul_nonneg (Real.exp_pos _).le (hnn V p))
  have hSplit : weightedPlaquetteEnergy w U ≤
      plaquetteEnergyIn near U + Real.exp (-δ*r) * plaquetteEnergyIn nearᶜ U := by
    unfold weightedPlaquetteEnergy plaquetteEnergyIn
    rw [← Finset.sum_add_sum_compl near (fun p => w p * plaquetteEnergy (rawGaugeConfig U) p),
      Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro p _
      have hm : w p ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hδ (h0 p))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (hnn U p)
    · apply Finset.sum_le_sum
      intro p hp
      have hm : w p ≤ Real.exp (-δ*r) := Real.exp_le_exp.mpr (by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (hFar p (Finset.mem_compl.1 hp)) hδ)
      exact mul_le_mul_of_nonneg_right hm (hnn U p)
  change _ ≤ Real.exp a * _ + Real.exp (a - δ*r) * _
  calc
    _ ≤ weightedPlaquetteEnergy w (wilsonGradientFlow hN 1 U t) := hW _
    _ ≤ Real.exp a * weightedPlaquetteEnergy w U := by
      simpa only [w, a, abs_of_nonneg hδ] using
        wilsonGradientFlow_weightedPlaquetteEnergy_le hN U ψ δ hψ ht
    _ ≤ Real.exp a * (plaquetteEnergyIn near U + Real.exp (-δ*r) * plaquetteEnergyIn nearᶜ U) :=
      mul_le_mul_of_nonneg_left hSplit (Real.exp_pos _).le
    _ = _ := by rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_mul, sub_eq_add_neg]

/-- Gaussian front bound for energy transport in the range `r ≤ 8 C t`.
For mesh `a` and lattice flow time `t = tPhysical / a^2`, the exponent depends on
physical distance squared divided by physical flow time, not lattice volume.
This is a bound on aggregate energy, not a pointwise smoothing estimate. -/
theorem wilsonGradientFlow_diffusiveEnergy_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (U : GaugeConfig N L)
    (S near : Finset (Plaquette4D L)) (ψ : Plaquette4D L → ℝ) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 < t) (hrange : r ≤ 8 * (48 / (N : ℝ)) * t)
    (hψ : ∀ p q i j, plaquetteEdge p i = plaquetteEdge q j → |ψ p - ψ q| ≤ 1)
    (h0 : ∀ p, ψ p ≤ 0) (hS : ∀ p ∈ S, ψ p = 0) (hFar : ∀ p ∉ near, ψ p ≤ -r) :
    let k := r^2 / (16 * (48 / (N : ℝ)) * t)
    plaquetteEnergyIn S (wilsonGradientFlow hN 1 U t) ≤
      Real.exp k * plaquetteEnergyIn near U + Real.exp (-k) * plaquetteEnergyIn nearᶜ U := by
  let C : ℝ := 48 / (N : ℝ)
  let δ := r / (8*C*t)
  let k := r^2 / (16*C*t)
  let a := C * (Real.exp δ - 1)^2 * t
  have hC : 0 < C := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    dsimp [C]
    positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr hrange
  have he := Real.norm_exp_sub_one_sub_id_le (show ‖δ‖ ≤ 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hδ] using hδ1)
  have hB : Real.exp δ - 1 ≤ 2*δ := by
    have hb := (le_abs_self (Real.exp δ - 1 - δ)).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hδ] using he)
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ]
  have hAk : a ≤ k := by
    calc
      _ ≤ C * (2*δ)^2 * t := by
        unfold a
        have hz : 0 ≤ Real.exp δ - 1 := sub_nonneg.mpr (Real.one_le_exp hδ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hz hB _) hC.le) ht.le
      _ = _ := by dsimp [δ, k]; field_simp; ring
  have hdr : δ*r = 2*k := by dsimp [δ, k]; field_simp; ring
  have hAf : a - δ*r ≤ -k := by linarith
  have hn (T : Finset (Plaquette4D L)) : 0 ≤ plaquetteEnergyIn T U :=
    Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg (by omega) U p
  change _ ≤ Real.exp k * _ + Real.exp (-k) * _
  have hLocal := wilsonGradientFlow_localEnergy_le hN U S near ψ δ r hδ hψ h0 hS hFar ht.le
  change _ ≤ Real.exp a * plaquetteEnergyIn near U + Real.exp (a - δ*r) * plaquetteEnergyIn nearᶜ U at hLocal
  exact hLocal.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hAk) (hn near))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hAf) (hn nearᶜ)))

end

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

end
