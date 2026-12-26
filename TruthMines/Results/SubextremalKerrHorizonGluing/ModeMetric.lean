module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeElementary
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeRicci

/-! # Metric and inverse from the six independent double-null fields -/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

variable {κ α β γ : ℝ} {m : ℤ} {r s u v : Scalar}

namespace Symbol

def zero (κ α : ℝ) (m : ℤ) : Symbol κ α m (fun _ => 0) (fun _ => 0) :=
  ⟨0, Pair.zero κ α m⟩

def germ (h : Background κ α r)
    (he : ∀ y, band y → r =ᶠ[𝓝 y] u) : Background κ α u := by
  refine ⟨_, Represents.congr h.spec ?_⟩
  intro y hy
  filter_upwards [he y hy] with x hx
  simp only [join, hx]

def sq (h : Background κ α r) : Background κ (α + α) (fun x => r x ^ 2) := by
  refine ⟨convolution h.val h.val, ?_⟩
  simp_rw [pow_two]
  exact (h.realMul h rfl).spec

def cube (h : Background κ α r) : Background κ (α + α + α) (fun x => r x ^ 3) := by
  refine ⟨convolution (convolution h.val h.val) h.val, ?_⟩
  simp_rw [show ∀ x : ℝ, x ^ 3 = x ^ 2 * x from fun x => pow_succ x 2]
  exact (h.sq.realMul h rfl).spec

def scale (c : ℝ) (h : Background κ α r) : Background κ α (fun x => c * r x) :=
  (constant κ c).realMul h (zero_add _)

def times (h : Background κ 0 r) (k : Background κ 0 s) :
    Background κ 0 (fun x => r x * s x) := h.realMul k (zero_add _)

def div (h : Symbol κ α m r s) (k : Background κ β u)
    (hne : ∀ x, band x → u x ≠ 0) (he : α - β = γ) :
    Symbol κ γ m (fun x => r x / u x) (fun x => s x / u x) := by
  refine ⟨convolution h.val (reciprocal k.val), ?_⟩
  simp_rw [div_eq_mul_inv]
  exact (h.right (k.inverse hne) he).spec

def divConst (h : Symbol κ α m r s) (c : ℝ) :
    Symbol κ α m (fun x => r x / c) (fun x => s x / c) := by
  refine ⟨convolution h.val (base fun _ => ((c⁻¹:ℝ):ℂ)), ?_⟩
  simp_rw [div_eq_mul_inv]
  exact (h.right (constant κ c⁻¹) (add_zero _)).spec

def timesConst (c : ℝ) (h : Symbol κ α m r s) :
    Symbol κ α m (fun x => c * r x) (fun x => c * s x) :=
  left (constant κ c) h (zero_add _)

lemma continuous (h : Background κ α r) {y : Vec4} (hy : band y) :
    ContinuousAt r y :=
  Complex.reCLM.continuous.continuousAt.comp (Represents.smooth h.spec y hy).diff.continuousAt

end Symbol

variable {Ω b c A B C : Scalar}

structure Frame (κ : ℝ) (Ω b c A B C : Scalar) where
  lapse : Background κ (κ / 2) Ω
  shiftY : Background κ 0 b
  shiftPhi : Background κ 0 c
  yy : Background κ 0 A
  yPhi : Background κ 0 B
  phiPhi : Background κ 0 C

def four {p : Fin 4 → Sort*} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (i : Fin 4) : p i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun j => Fin.elim0 j)))) i

namespace Frame

def down (F : Frame κ Ω b c A B C) (i j : Index) :
    Background κ (wt κ i + wt κ j) (fun x => doubleNullMetric4 Ω b c A B C x i j) := by
  have d := (F.lapse.sq.scale (-2)).castRate (show κ / 2 + κ / 2 = κ by ring)
  have e := ((F.yy.times F.shiftY).realAdd (F.yPhi.times F.shiftPhi)).realNeg
  have f := ((F.yPhi.times F.shiftY).realAdd (F.phiPhi.times F.shiftPhi)).realNeg
  have g := ((F.yy.times (F.shiftY.sq.castRate (zero_add _))).realAdd
    (((F.yPhi.scale 2).times F.shiftY).times F.shiftPhi)).realAdd
    (F.phiPhi.times (F.shiftPhi.sq.castRate (zero_add _)))
  cases i using four <;> cases j using four
  · exact Symbol.zero _ _ _
  · exact d.castRate (add_zero _).symm
  · exact Symbol.zero _ _ _
  · exact Symbol.zero _ _ _
  · exact d.castRate (zero_add _).symm
  · exact g.castRate (zero_add _).symm
  · exact e.castRate (zero_add _).symm
  · exact f.castRate (zero_add _).symm
  · exact Symbol.zero _ _ _
  · exact e.castRate (zero_add _).symm
  · exact F.yy.castRate (zero_add _).symm
  · exact F.yPhi.castRate (zero_add _).symm
  · exact Symbol.zero _ _ _
  · exact f.castRate (zero_add _).symm
  · exact F.yPhi.castRate (zero_add _).symm
  · exact F.phiPhi.castRate (zero_add _).symm

def det (F : Frame κ Ω b c A B C) :
    Background κ 0 (fun x => A x * C x - B x ^ 2) :=
  (F.yy.times F.phiPhi).realSub (F.yPhi.sq.castRate (zero_add _))

def up (F : Frame κ Ω b c A B C) (hΩ : ∀ x, band x → Ω x ≠ 0)
    (hΔ : ∀ x, band x → A x * C x - B x ^ 2 ≠ 0) (i j : Index) :
    Background κ (-(wt κ i + wt κ j)) (fun x => (doubleNullMetric4 Ω b c A B C x)⁻¹ i j) := by
  have d := ((Symbol.constant κ 1).realDiv (F.lapse.sq.scale 2)
    (fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hΩ x hx)))
    (show 0 - (κ / 2 + κ / 2) = -κ by ring)).realNeg
  have e := d.realMul F.shiftY (add_zero _)
  have f := d.realMul F.shiftPhi (add_zero _)
  have p := F.phiPhi.realDiv F.det hΔ (sub_zero _)
  have q := F.yPhi.realNeg.realDiv F.det hΔ (sub_zero _)
  have t := F.yy.realDiv F.det hΔ (sub_zero _)
  refine Symbol.germ (r := fun x => doubleNullInvMat4 Ω b c A B C x i j) ?_ ?_
  · cases i using four <;> cases j using four
    · exact Symbol.zero _ _ _
    · exact d.castRate (congrArg Neg.neg (add_zero _).symm)
    · exact e.castRate (congrArg Neg.neg (add_zero _).symm)
    · exact f.castRate (congrArg Neg.neg (add_zero _).symm)
    · exact d.castRate (congrArg Neg.neg (zero_add _).symm)
    · exact Symbol.zero _ _ _
    · exact Symbol.zero _ _ _
    · exact Symbol.zero _ _ _
    · exact e.castRate (congrArg Neg.neg (zero_add _).symm)
    · exact Symbol.zero _ _ _
    · exact p.castRate (show (0 : ℝ) = -(0 + 0) by simp)
    · exact q.castRate (show (0 : ℝ) = -(0 + 0) by simp)
    · exact f.castRate (congrArg Neg.neg (zero_add _).symm)
    · exact Symbol.zero _ _ _
    · exact q.castRate (show (0 : ℝ) = -(0 + 0) by simp)
    · exact t.castRate (show (0 : ℝ) = -(0 + 0) by simp)
  · intro y hy
    filter_upwards [(F.lapse.continuous hy).eventually_ne (hΩ y hy),
      (F.det.continuous hy).eventually_ne (hΔ y hy)] with x hx hd
    rw [inv_doubleNullMetric4 hx hd]

def metric (F : Frame κ Ω b c A B C) (hΩ : ∀ x, band x → Ω x ≠ 0)
    (hΔ : ∀ x, band x → A x * C x - B x ^ 2 ≠ 0) :
    Metric κ (doubleNullMetric4 Ω b c A B C) :=
  ⟨F.down, F.up hΩ hΔ⟩

end Frame
end TruthMines.SubextremalKerrHorizonGluing.ModeJet
