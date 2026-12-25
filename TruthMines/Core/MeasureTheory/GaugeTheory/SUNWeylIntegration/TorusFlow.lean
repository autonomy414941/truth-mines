module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Torus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Centered torus derivatives and regular conjugacy

The elementary angle motions are the projection of the coordinate
directions onto the zero-sum Lie algebra of the determinant-one torus.
They preserve its Haar measure. Regular diagonal elements are dense,
and the motions generate the whole diagonal torus.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix IsMulCommutative
open Matrix MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

/-- The centered a-th real angle direction. -/
def angleDirection (a i : Fin N) : ℝ :=
  (if i = a then 1 else 0) - (N : ℝ)⁻¹

theorem sum_angleDirection (hN : 0 < N) (a : Fin N) :
    ∑ i, angleDirection a i = 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [angleDirection,Finset.sum_sub_distrib, Finset.sum_ite_eq',hn]

/-- The exact one-parameter torus motion in a centered angle direction. -/
def phaseMotion (hN : 0 < N) (a : Fin N) (s : ℝ) : Torus N :=
  ofCoords (fun i => Complex.exp (((s * angleDirection a i : ℝ) : ℂ) * Complex.I))
    (fun i => Complex.norm_exp_ofReal_mul_I _) (by
      rw [← Complex.exp_sum]
      simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
        sum_angleDirection hN, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero])

@[simp] theorem coord_phaseMotion (hN : 0 < N) (a i : Fin N) (s : ℝ) :
    coord (phaseMotion hN a s) i = Complex.exp (((s * angleDirection a i : ℝ) : ℂ) * Complex.I) :=
  coord_ofCoords _ _ _ _

@[simp] theorem phaseMotion_zero (hN : 0 < N) (a : Fin N) : phaseMotion hN a 0 = 1 := by
  apply coord_injective
  funext i
  simp

theorem phaseMotion_add (hN : 0 < N) (a : Fin N) (s r : ℝ) :
    phaseMotion hN a (s+r) = phaseMotion hN a s * phaseMotion hN a r := by
  apply coord_injective
  funext i
  rw [coord_mul,coord_phaseMotion,coord_phaseMotion,coord_phaseMotion, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_phaseMotion (hN : 0 < N) (a : Fin N) : Continuous (phaseMotion hN a) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))

/-- Right translation by a centered angle motion. -/
def torusMotion (hN : 0 < N) (a : Fin N) (s : ℝ) (t : Torus N) :=
  t * phaseMotion hN a s

@[simp] theorem torusMotion_zero (hN : 0 < N) (a : Fin N) (t : Torus N) :
    torusMotion hN a 0 t = t := by simp [torusMotion]

theorem continuous_torusMotion (hN : 0 < N) (a : Fin N) :
    Continuous (fun p : ℝ × Torus N => torusMotion hN a p.1 p.2) :=
  continuous_snd.mul ((continuous_phaseMotion hN a).comp continuous_fst)

theorem hasDerivAt_coord_motion (hN : 0 < N) (a i : Fin N) (t : Torus N) (s : ℝ) :
    HasDerivAt (fun u => coord (torusMotion hN a u t) i)
      (Complex.I * (angleDirection a i : ℂ) * coord (torusMotion hN a s t) i) s := by
  have h := (((hasDerivAt_id s).mul_const (angleDirection a i)).ofReal_comp.mul_const
    Complex.I).cexp
  have hh := h.const_mul (coord t i)
  simp only [torusMotion, coord_mul, coord_phaseMotion] at *
  simpa [id_eq, one_mul, mul_assoc, mul_left_comm, mul_comm] using hh

/-- The regular part of the actual torus consists of the points with
pairwise distinct eigenvalues. -/
def regularSet (N : ℕ) : Set (Torus N) := {t | Function.Injective (coord t)}

private theorem dense_coord_ne (hN : 0 < N) {i j : Fin N} (hij : i ≠ j) :
    Dense {t : Torus N | coord t i ≠ coord t j} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨t,ht⟩ := hne
  by_contra! hbad
  have heq (z : Torus N) (hz : z ∈ U) : coord z i = coord z j := by
    by_contra hh
    have hz' : z ∈ U ∩ {t : Torus N | coord t i ≠ coord t j} := ⟨hz,hh⟩
    rw [hbad] at hz'
    exact hz'
  let F (s : ℝ) := coord (torusMotion hN i s t) i - coord (torusMotion hN i s t) j
  have hder : HasDerivAt F
      (Complex.I * (angleDirection i i : ℂ) * coord t i -
         Complex.I * (angleDirection i j : ℂ) * coord t j) 0 := by
    simpa only [F,torusMotion_zero] using
      (hasDerivAt_coord_motion hN i i t 0).fun_sub (hasDerivAt_coord_motion hN i j t 0)
  have hcont : Continuous (fun s => torusMotion hN i s t) :=
    (continuous_torusMotion hN i).comp (continuous_id.prodMk continuous_const)
  have hevent : ∀ᶠ s in nhds 0, torusMotion hN i s t ∈ U :=
    hcont.continuousAt (hU.mem_nhds (by simpa using ht))
  have hfzero : F =ᶠ[nhds 0] (fun _ => 0) := hevent.mono fun s hs =>
    sub_eq_zero.mpr (heq _ hs)
  have hzero := hder.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hfzero)
  have hd : (angleDirection i i : ℂ) - (angleDirection i j : ℂ) = 1 := by
    simp [angleDirection,hij.symm]
  rw [← heq t ht, ← mul_sub_right_distrib, ← mul_sub, hd, mul_one] at hzero
  exact (mul_ne_zero Complex.I_ne_zero (coord_ne_zero t i)) hzero

/-- The singular pair coincidences have empty interior; their finite union
can be avoided arbitrarily closely. -/
theorem dense_regularSet (hN : 0 < N) : Dense (regularSet N) := by
  let C (p : Fin N × Fin N) : Set (Torus N) :=
    if p.1 ≠ p.2 then {t | coord t p.1 ≠ coord t p.2} else Set.univ
  have hD (p) : Dense (C p) := by
    by_cases hp : p.1 ≠ p.2
    · simpa [C,hp] using dense_coord_ne hN hp
    · simp [C,not_ne_iff.mp hp]
  have hO (p) : IsOpen (C p) := by
    by_cases hp : p.1 ≠ p.2
    · rw [show C p = {t | coord t p.1 ≠ coord t p.2} by simp [C,hp]]
      exact (isClosed_eq (continuous_coord p.1) (continuous_coord p.2)).isOpen_compl
    · simp [C,not_ne_iff.mp hp]
  have hset : regularSet N = ⋂ p, C p := by
    ext t
    simp only [regularSet, Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
    constructor
    · intro h p
      by_cases hp : p.1 ≠ p.2
      · change t ∈ if p.1 ≠ p.2 then {t | coord t p.1 ≠ coord t p.2} else Set.univ
        rw [ite_eq_left hp]
        exact fun hh => hp (h hh)
      · simp [C,not_ne_iff.mp hp]
    · intro h i j heq
      by_contra hij
      exact (show coord t i ≠ coord t j by simpa [C,hij] using h (i,j)) heq
  rw [hset]
  have hFin (s : Finset (Fin N × Fin N)) :
      Dense (⋂ p ∈ s, C p) ∧ IsOpen (⋂ p ∈ s, C p) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hD a).inter_of_isOpen_left ih.1 (hO a), (hO a).inter ih.2⟩
  simpa using (hFin Finset.univ).1

private theorem coord_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Torus N) (i : Fin N) :
    coord (∏ a ∈ s, f a) i = ∏ a ∈ s, coord (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert,ha,ih]

/-- Centered phase motions generate the diagonal torus. In particular any
function invariant under every one-parameter motion is constant. -/
theorem eq_const_of_motion_invariant (hN : 0 < N) {Y : Type*} (f : Torus N → Y)
    (hf : ∀ t a s, f (torusMotion hN a s t) = f t) (t : Torus N) : f t = f 1 := by
  let i0 : Fin N := ⟨0,hN⟩
  let θ (a : Fin N) := Complex.arg (coord t a)
  let S := Finset.univ.erase i0
  let u (a : Fin N) : Torus N := phaseMotion hN a (θ a) * phaseMotion hN i0 (-θ a)
  have hu (a i : Fin N) (ha : a ≠ i0) (hi : i ≠ i0) :
      coord (u a) i = if i = a then coord t a else 1 := by
    simp only [u,coord_mul,coord_phaseMotion,← Complex.exp_add]
    by_cases hia : i = a
    · subst i
      simp only [angleDirection, ite_true, hi, ite_false]
      rw [show (((θ a * (1 - (N : ℝ)⁻¹) : ℝ) : ℂ) * Complex.I +
            ((-θ a * (0 - (N : ℝ)⁻¹) : ℝ) : ℂ) * Complex.I) =
            (θ a : ℂ) * Complex.I by push_cast; ring]
      simpa [θ,coord_norm] using Complex.norm_mul_exp_arg_mul_I (coord t a)
    · simp [angleDirection,hia,hi]
  have hother (i : Fin N) (hi : i ≠ i0) :
      coord (∏ a ∈ S, u a) i = coord t i := by
    rw [coord_finset_prod]
    rw [Finset.prod_congr rfl (fun a ha => hu a i (Finset.mem_erase.mp ha).1 hi)]
    simp [hi]
  have hlast : coord (∏ a ∈ S, u a) i0 = coord t i0 := by
    have h1 := coord_prod (∏ a ∈ S, u a)
    have h2 := coord_prod t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)] at h1 h2
    rw [show (∏ a ∈ Finset.univ.erase i0, coord (∏ a ∈ S, u a) a) =
      ∏ a ∈ Finset.univ.erase i0, coord t a from Finset.prod_congr rfl
        (fun a ha => hother a (Finset.mem_erase.mp ha).1)] at h1
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun a _ => coord_ne_zero t a)
      (h1.trans h2.symm)
  have hprod : (∏ a ∈ S, u a) = t := by
    apply coord_injective
    funext i
    by_cases h : i = i0
    · simpa [h] using hlast
    · exact hother i h
  have hstep (z : Torus N) (a : Fin N) : f (u a * z) = f z := by
    calc
      f (u a * z) = f (torusMotion hN i0 (-θ a) (torusMotion hN a (θ a) z)) := by
        congr 1
        simp [u,torusMotion,mul_assoc,mul_comm]
      _ = f (torusMotion hN a (θ a) z) := hf _ _ _
      _ = f z := hf _ _ _
  rw [← hprod]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.prod_insert ha,hstep,ih]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
