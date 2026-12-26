module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionResponse
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionSeparated

/-!
# From cut identities to both Fredholm kernels
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr
open Scalar

def inv22 := g33 * invDet
def inv33 := g22 * invDet
def twiceI := imaginary * width * half

lemma ev_inv22 (e : Data) (z : inside) :
    ev z (inv22.val e) = ((cylKerrG22_1D e.b z : ℂ))⁻¹ := by
  rw [inv22, val_mul, ← ev_g22]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, mul_comm (g33.val e), mul_assoc, mul_comm (g33.val e), detInverse, map_one]

lemma ev_inv33 (e : Data) (z : inside) :
    ev z (inv33.val e) = ((cylKerrG33_1D e.b z : ℂ))⁻¹ := by
  rw [inv33, val_mul, ← ev_g33]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, mul_comm (g22.val e), mul_assoc, detInverse, map_one]

abbrev Components := Fin 3 → Linear

def diff (F : Components) := inv22 * F yy - inv33 * F phiPhi
def off (F : Components) := twiceI * F yPhi
def sum (F : Components) := inv22 * F yy + inv33 * F phiPhi

def firstScale := -w * invH^2 * radialInv
def secondScale := -4 * firstScale^2

def pPlus (F : Components) := secondScale * (diff F + off F)
def pMinus (F : Components) := secondScale * (diff F - off F)
def qPlus (F : Components) := firstScale * (diff F - off F)
def qMinus (F : Components) := firstScale * (diff F + off F)
def qTrace (F : Components) := firstScale * sum F

/-- An identity in the latitude algebra for arbitrary input amplitudes. -/
def Same (f g : Linear) : Prop := ∀ e, f.val e = g.val e

structure SecondIdentities (F : Components) : Prop where
  plus : Same (pPlus F) positive.fourth
  minus : Same (pMinus F) negative.fourth

structure FirstIdentities (F : Components) : Prop where
  plus : Same (qPlus F) positive.shear
  minus : Same (qMinus F) negative.shear
  trace : Same (qTrace F) positive.trace
  reflected : Same positive.trace negative.trace

lemma SecondIdentities.equation {F : Components} (h : SecondIdentities F) (e : Data)
    (d : (diff F).val e = 0) (a : (F yPhi).val e = 0) :
    PairEquation e.b e.m (1-e.b^2) (e.input 0) (e.input 1) := by
  constructor
  · apply (Orientation.positive_match e).fourth
    rw [← h.plus e]
    simp [pPlus, d, off, a]
  · have h' := (Orientation.negative_match e).fourth
    rw [neg_sq] at h'
    apply h'
    rw [← h.minus e]
    simp [pMinus, d, off, a]

lemma FirstIdentities.system {F : Components} (h : FirstIdentities F) (e : Data)
    (a : ∀ i, (F i).val e = 0) :
    FirstMoment e.b e.m (e.input 0) (e.input 1) (e.input 2) := by
  have u : positive.trace.val e = 0 := by
    rw [← h.trace e]
    simp [qTrace, sum, a]
  have v : negative.trace.val e = 0 := by rw [← h.reflected e, u]
  apply And.intro
  · refine (Orientation.positive_match e).second ?_ u
    rw [← h.plus e]
    simp [qPlus, diff, off, a]
  · have q := (Orientation.negative_match e).second
    rw [neg_neg, neg_neg] at q
    refine q ?_ v
    rw [← h.minus e]
    simp [qMinus, diff, off, a]

variable (b : ℝ) (hb : |b| < 1) (k : ℤ) (f g : ModeJet.Datum)

lemma projected {F : Components} {e : Data} {z : inside} {v : Fin 3 → ℂ}
    (hv : ∀ i, ev z ((F i).val e) = v i) :
    ev z ((diff F).val e) =
      ↑(cylKerrG22_1D e.b z)⁻¹ * v 0 - ↑(cylKerrG33_1D e.b z)⁻¹ * v 2 ∧
    ev z ((F yPhi).val e) = v 1 := by
  constructor
  · rw [diff, Linear.val_sub, Linear.val_left, Linear.val_left, map_sub, map_mul, map_mul,
      ev_inv22, ev_inv33, hv, hv]
    simp [yy, phiPhi]
  · exact hv yPhi

lemma valuesP (z : inside) :
    ev z ((diff pResponse).val (inputData b hb k f g f)) =
        (ModeJet.P b hb k f g z).1 ∧
    ev z ((pResponse yPhi).val (inputData b hb k f g f)) =
        (ModeJet.P b hb k f g z).2 :=
  projected (F := pResponse) (e := inputData b hb k f g f)
    (v := fun i => (ModeJet.responseP b hb (f.p g k b) i).val 0 z)
    (fun i => valueP b hb k f g f i z)

lemma vanishes {F : Linear} {e : Data} {p : ℝ → ℂ}
    (h : ∀ z : inside, ev z (F.val e) = p z) (eq : ∀ z ∈ inside, p z = 0) : F.val e = 0 :=
  Latitude.ext fun z => (h z).trans ((eq z z.property).trans (map_zero (ev z)).symm)

theorem secondKernel (h : SecondIdentities pResponse) : ModeJet.PUnique b hb := by
  intro k f g eq
  have d := vanishes (F := diff pResponse) (e := inputData b hb k f g f)
    (p := fun z => (ModeJet.P b hb k f g z).1) (fun z => (valuesP b hb k f g z).1)
    (fun _ hz => congrArg Prod.fst (eq hz))
  have a := vanishes (F := pResponse yPhi) (e := inputData b hb k f g f)
    (p := fun z => (ModeJet.P b hb k f g z).2) (fun z => (valuesP b hb k f g z).2)
    (fun _ hz => congrArg Prod.snd (eq hz))
  exact second_moment_kernel hb k f.smooth g.smooth (h.equation _ d a)

lemma FirstIdentities.kernel {F : Components} (h : FirstIdentities F) (w : ModeJet.Datum)
    {q : ℝ → Fin 3 → ℂ}
    (hv : ∀ i (z : inside), ev z ((F i).val (inputData b hb k f g w)) = q z i)
    (eq : Set.EqOn q 0 inside) : ∀ z ∈ inside, f.q z = 0 ∧ g.q z = 0 ∧ w.q z = 0 := by
  have a := fun i => vanishes (F := F i) (e := inputData b hb k f g w)
    (p := fun z => q z i) (hv i) (fun _ hz => congrFun (eq hz) i)
  exact first_moment_kernel hb k f.smooth g.smooth w.smooth (h.system (inputData b hb k f g w) a)

theorem firstKernel (h : FirstIdentities qTotal) : ModeJet.QUnique b hb :=
  fun k f g w eq => h.kernel b hb k f g w (q := ModeJet.Q b hb k f g w)
    (valueQ b hb k f g w) eq

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
