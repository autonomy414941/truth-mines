module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeElementary
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeRicci
public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalCovariance

/-!
# Metric variation and transport at a fixed frequency
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet

/-! ## Metric and inverse from the six independent double-null fields -/

section ModeMetric

open Filter Set Topology
open scoped ContDiff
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

end ModeMetric

/-!
## Boost grading of the double-null data

A coefficient of u^j has rate jκ above its field's rate. The lapse has an
additional half weight. The same convention applies to every perturbation,
with the incident rate α added once.
-/

section ModeData

open TruthMines.BlackHoleUniqueness

structure Stationary (κ : ℝ) (J : DoubleNullJetData4) where
  lapse : Background κ (κ / 2) J.Ω₀
  g22 : Background κ 0 J.g22
  g23 : Background κ 0 J.g23
  g33 : Background κ 0 J.g33
  b12 : Background κ κ J.b12
  b13 : Background κ κ J.b13
  k22 : Background κ κ J.k22
  k23 : Background κ κ J.k23
  k33 : Background κ κ J.k33
  w1 : Background κ κ J.w1
  b22 : Background κ (2*κ) J.b22
  b23 : Background κ (2*κ) J.b23
  h22 : Background κ (2*κ) J.h22
  h23 : Background κ (2*κ) J.h23
  h33 : Background κ (2*κ) J.h33
  w2 : Background κ (2*κ) J.w2
  b32 : Background κ (3*κ) J.b32
  b33 : Background κ (3*κ) J.b33
  tau3 : Background κ (3*κ) J.tau3

structure Wave (κ α : ℝ) (m : ℤ) (R S : DoubleNullJetData4) where
  lapse : Symbol κ (α + κ / 2) m R.Ω₀ S.Ω₀
  g22 : Symbol κ α m R.g22 S.g22
  g23 : Symbol κ α m R.g23 S.g23
  g33 : Symbol κ α m R.g33 S.g33
  b12 : Symbol κ (α + κ) m R.b12 S.b12
  b13 : Symbol κ (α + κ) m R.b13 S.b13
  k22 : Symbol κ (α + κ) m R.k22 S.k22
  k23 : Symbol κ (α + κ) m R.k23 S.k23
  k33 : Symbol κ (α + κ) m R.k33 S.k33
  w1 : Symbol κ (α + κ) m R.w1 S.w1
  b22 : Symbol κ (α + 2*κ) m R.b22 S.b22
  b23 : Symbol κ (α + 2*κ) m R.b23 S.b23
  h22 : Symbol κ (α + 2*κ) m R.h22 S.h22
  h23 : Symbol κ (α + 2*κ) m R.h23 S.h23
  h33 : Symbol κ (α + 2*κ) m R.h33 S.h33
  w2 : Symbol κ (α + 2*κ) m R.w2 S.w2
  b32 : Symbol κ (α + 3*κ) m R.b32 S.b32
  b33 : Symbol κ (α + 3*κ) m R.b33 S.b33
  tau3 : Symbol κ (α + 3*κ) m R.tau3 S.tau3

variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}

namespace Stationary

def expFactor (G : Stationary κ J) : Background κ 0 (fun x =>
    Real.exp (x 0 * J.w1 (projH4 x) + 1/2 * (x 0)^2 * J.w2 (projH4 x))) :=
  (((Symbol.normalCoord κ).realMul G.w1.project (γ := 0) (by ring)).realAdd
    (((Symbol.normalCoord κ).sq.scale (1/2)).realMul G.w2.project (by ring))).realExp

def omega (G : Stationary κ J) : Background κ (κ / 2) (jetOmega4 J) :=
  G.lapse.project.realMul G.expFactor (add_zero _)

def beta {p q t : Scalar} (P : Background κ κ p)
    (Q : Background κ (2*κ) q) (T : Background κ (3*κ) t) :
    Background κ 0 (fun x => x 0 * p (projH4 x) + 1/2 * (x 0)^2 * q (projH4 x) +
      1/6 * (x 0)^3 * t (projH4 x)) :=
  (((Symbol.normalCoord κ).realMul P.project (γ := 0) (by ring)).realAdd
    (((Symbol.normalCoord κ).sq.scale (1/2)).realMul Q.project (by ring))).realAdd
    (((Symbol.normalCoord κ).cube.scale (1/6)).realMul T.project (by ring))

def gamma (G : Stationary κ J) {g k h : Scalar} (A : Background κ 0 g)
    (K : Background κ κ k) (H : Background κ (2*κ) h) :
    Background κ 0 (fun x => g (projH4 x) + x 0 * k (projH4 x) +
      1/2 * (x 0)^2 * h (projH4 x) + 1/12 * (x 0)^3 * J.tau3 (projH4 x) * g (projH4 x)) :=
  ((A.project.realAdd ((Symbol.normalCoord κ).realMul K.project (by ring))).realAdd
    (((Symbol.normalCoord κ).sq.scale (1/2)).realMul H.project (by ring))).realAdd
    ((((Symbol.normalCoord κ).cube.scale (1/12)).realMul G.tau3.project
      (γ := 0) (by ring)).times A.project)

def frame (G : Stationary κ J) :
    Frame κ (jetOmega4 J) (jetBeta2 J) (jetBeta3 J) (jetGamma22 J) (jetGamma23 J) (jetGamma33 J) :=
  ⟨G.omega, beta G.b12 G.b22 G.b32, beta G.b13 G.b23 G.b33,
    G.gamma G.g22 G.k22 G.h22, G.gamma G.g23 G.k23 G.h23, G.gamma G.g33 G.k33 G.h33⟩

def metric (G : Stationary κ J) (hΩ : ∀ x, band x → J.Ω₀ x ≠ 0)
    (hΔ : ∀ x, band x → J.g22 x * J.g33 x - (J.g23 x)^2 ≠ 0) :
    Metric κ (jetDoubleNullMetric4 J) :=
  G.frame.metric (fun x hx => by
    simpa [jetOmega4, hx.1, projH4_eq_self hx.1] using hΩ x hx)
    (fun x hx => by
      simpa [jetGamma22, jetGamma23, jetGamma33, hx.1, projH4_eq_self hx.1] using hΔ x hx)

def stage0 (G : Stationary κ J) : Stationary κ J.toStage0 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage1 (G : Stationary κ J) : Stationary κ J.toStage1 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage2 (G : Stationary κ J) : Stationary κ J.toStage2 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, G.k22, G.k23, G.k33, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage3 (G : Stationary κ J) : Stationary κ J.toStage3 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, G.k22, G.k23, G.k33, G.w1,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage4 (G : Stationary κ J) : Stationary κ J.toStage4 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, G.k22, G.k23, G.k33, G.w1,
    G.b22, G.b23, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

end Stationary

end ModeData

/-! ## First variation of a double-null mode -/

section ModeVariation

open TruthMines.BlackHoleUniqueness
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}

namespace Symbol

variable {r s u : Scalar}

def pre (k : Background κ 0 u) (h : Symbol κ α m r s) :
    Symbol κ α m (fun x => u x * r x) (fun x => u x * s x) :=
  left k h (zero_add _)

def post (h : Symbol κ α m r s) (k : Background κ 0 u) :
    Symbol κ α m (fun x => r x * u x) (fun x => s x * u x) :=
  h.right k (add_zero _)

end Symbol

namespace Wave

def beta {p q t p' q' t' : Scalar} (P : Symbol κ (α + κ) m p p')
    (Q : Symbol κ (α + 2*κ) m q q') (T : Symbol κ (α + 3*κ) m t t') :
    Symbol κ α m
      (fun x => x 0 * p (projH4 x) + 1/2 * (x 0)^2 * q (projH4 x) + 1/6 * (x 0)^3 * t (projH4 x))
      (fun x => x 0 * p' (projH4 x) + 1/2 * (x 0)^2 * q' (projH4 x) + 1/6 * (x 0)^3 * t' (projH4 x)) :=
  ((Symbol.left (Symbol.normalCoord κ) P.project (γ := α) (by ring)).add
    (Symbol.left ((Symbol.normalCoord κ).sq.scale (1/2)) Q.project (by ring))).add
    (Symbol.left ((Symbol.normalCoord κ).cube.scale (1/6)) T.project (by ring))

def gamma (G : Stationary κ J) (H : Wave κ α m R S)
    {g r k h r' k' h' : Scalar} (A : Background κ 0 g)
    (P : Symbol κ α m r r') (K : Symbol κ (α + κ) m k k') (L : Symbol κ (α + 2*κ) m h h') :
    Symbol κ α m
      (fun x => r (projH4 x) + x 0 * k (projH4 x) + 1/2 * (x 0)^2 * h (projH4 x) +
        1/12 * (x 0)^3 * (R.tau3 (projH4 x) * g (projH4 x) + J.tau3 (projH4 x) * r (projH4 x)))
      (fun x => r' (projH4 x) + x 0 * k' (projH4 x) + 1/2 * (x 0)^2 * h' (projH4 x) +
        1/12 * (x 0)^3 * (S.tau3 (projH4 x) * g (projH4 x) + J.tau3 (projH4 x) * r' (projH4 x))) :=
  ((P.project.add (Symbol.left (Symbol.normalCoord κ) K.project (by ring))).add
    (Symbol.left ((Symbol.normalCoord κ).sq.scale (1/2)) L.project (by ring))).add
    (Symbol.left ((Symbol.normalCoord κ).cube.scale (1/12))
      ((H.tau3.project.post A.project).add (Symbol.left G.tau3.project P.project (by ring))) (by ring))

def variation (G : Stationary κ J) (H : Wave κ α m R S) :
    Variation κ α m (linJetMetric4 J R) (linJetMetric4 J S) := by
  let F := G.frame
  let e := Symbol.normalCoord κ
  let dΩ := (H.lapse.project.post G.expFactor).add (Symbol.left F.lapse
    ((Symbol.left e H.w1.project (γ := α) (by ring)).add
      (Symbol.left (e.sq.scale (1/2)) H.w2.project (by ring))) (by ring))
  let d := Symbol.left (F.lapse.scale (-4)) dΩ (γ := α + κ) (by ring)
  let db := beta H.b12 H.b22 H.b32
  let dc := beta H.b13 H.b23 H.b33
  let A := gamma G H G.g22 H.g22 H.k22 H.h22
  let B := gamma G H G.g23 H.g23 H.k23 H.h23
  let C := gamma G H G.g33 H.g33 H.k33 H.h33
  let p := ((((A.post F.shiftY).add (Symbol.pre F.yy db)).add
    (B.post F.shiftPhi)).add (Symbol.pre F.yPhi dc)).neg
  let q := ((((B.post F.shiftY).add (Symbol.pre F.yPhi db)).add
    (C.post F.shiftPhi)).add (Symbol.pre F.phiPhi dc)).neg
  let T := (A.post (F.shiftY.sq.castRate (zero_add _))).add
    (Symbol.pre ((F.yy.scale 2).times F.shiftY) db)
  let U := (T.add (((B.timesConst 2).post F.shiftY).post F.shiftPhi)).add
    ((Symbol.pre (F.yPhi.scale 2) db).post F.shiftPhi)
  let V := (U.add (Symbol.pre ((F.yPhi.scale 2).times F.shiftY) dc)).add
    (C.post (F.shiftPhi.sq.castRate (zero_add _)))
  let W := V.add (Symbol.pre ((F.phiPhi.scale 2).times F.shiftPhi) dc)
  intro i j
  cases i using four <;> cases j using four
  · exact Symbol.zero _ _ _
  · exact d.castRate (add_zero _).symm
  · exact Symbol.zero _ _ _
  · exact Symbol.zero _ _ _
  · exact d.castRate (show α + κ = α + 0 + κ by ring)
  · exact W.castRate (show α = α + 0 + 0 by ring)
  · exact p.castRate (show α = α + 0 + 0 by ring)
  · exact q.castRate (show α = α + 0 + 0 by ring)
  · exact Symbol.zero _ _ _
  · exact p.castRate (show α = α + 0 + 0 by ring)
  · exact A.castRate (show α = α + 0 + 0 by ring)
  · exact B.castRate (show α = α + 0 + 0 by ring)
  · exact Symbol.zero _ _ _
  · exact q.castRate (show α = α + 0 + 0 by ring)
  · exact B.castRate (show α = α + 0 + 0 by ring)
  · exact C.castRate (show α = α + 0 + 0 by ring)

end Wave

end ModeVariation

/-! ## Common curvature and transport blocks for the five stages -/

open TruthMines.BlackHoleUniqueness
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4} {g : Sym2Field4}

def Metric.curvature (G : Metric κ g) (k l i j : Index) :
    Background κ (wt κ l + wt κ i + wt κ j - wt κ k) (fun x => riemann4 g x k l i j) :=
  (((G.connection k j l).realD i (by abel)).realSub
    ((G.connection k i l).realD j (by abel))).realAdd
    (Symbol.realSum fun t : Index =>
      ((G.connection k i t).realMul (G.connection t j l)
        (γ := wt κ l + wt κ i + wt κ j - wt κ k) (by abel)).realSub
        ((G.connection k j t).realMul (G.connection t i l) (by abel)))

def Metric.ricci (G : Metric κ g) (i j : Index) :
    Background κ (wt κ i + wt κ j) (fun x => ricci4 g x i j) :=
  Symbol.realSum fun k : Index =>
    (G.curvature k i k j).castRate (β := wt κ i + wt κ j) (by abel)

structure Regular (J : DoubleNullJetData4) : Prop where
  lapse : ∀ x, band x → J.Ω₀ x ≠ 0
  det : ∀ x, band x → J.g22 x * J.g33 x - J.g23 x ^ 2 ≠ 0

def Stationary.det (G : Stationary κ J) :
    Background κ 0 (fun x => J.g22 x * J.g33 x - J.g23 x ^ 2) :=
  (G.g22.times G.g33).realSub (G.g23.sq.castRate (zero_add _))

def Stationary.curv (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (i j : Index) :
    Symbol κ (α + wt κ i + wt κ j) m
      (fun x => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J R) x i j)
      (fun x => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J S) x i j) :=
  (G.metric h.lapse h.det).linRicci (Wave.variation G H) i j

def three {p : Fin 3 → Sort*} (a : p 0) (b : p 1) (c : p 2) (i : Fin 3) : p i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun j => Fin.elim0 j))) i

def Stationary.k (G : Stationary κ J) (j : Fin 3) :
    Background κ κ (fun x => ![J.k22 x, J.k23 x, J.k33 x] j) := by
  cases j using three
  · exact G.k22
  · exact G.k23
  · exact G.k33

def Stationary.h (G : Stationary κ J) (j : Fin 3) :
    Background κ (2*κ) (fun x => ![J.h22 x, J.h23 x, J.h33 x] j) := by
  cases j using three
  · exact G.h22
  · exact G.h23
  · exact G.h33

lemma wtA (κ : ℝ) (i : Fin 3) : wt κ (tanPairA i) = 0 := by fin_cases i <;> rfl
lemma wtB (κ : ℝ) (i : Fin 3) : wt κ (tanPairB i) = 0 := by fin_cases i <;> rfl

def Stationary.transport (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S)
    (i j : Fin 3) :
    Symbol κ α m
      (linStage2Mat4 J.g22 J.g23 J.g33 R.g22 R.g23 R.g33 i j)
      (linStage2Mat4 J.g22 J.g23 J.g33 S.g22 S.g23 S.g33 i j) := by
  let a := H.g22.d 1 (show α + wt κ 1 = α from add_zero _)
  let b := H.g23.d 1 (show α + wt κ 1 = α from add_zero _)
  let c := H.g33.d 1 (show α + wt κ 1 = α from add_zero _)
  let quotient {u v : Scalar} (z : Symbol κ α m u v) :=
    (z.neg.div (G.det.scale 4) (fun x hx => mul_ne_zero (by norm_num) (h.det x hx))
      (sub_zero _)).project
  cases i using three <;> cases j using three
  · exact quotient (((Symbol.pre G.g22 c).add (Symbol.pre (G.g23.scale 2) b)).sub
      (Symbol.pre (G.g33.scale 2) a))
  · exact quotient ((Symbol.pre (G.g22.scale (-4)) b).add (Symbol.pre (G.g23.scale 2) a))
  · exact quotient (Symbol.pre G.g22 a)
  · exact quotient ((Symbol.pre (G.g23.scale 2) c).sub (Symbol.pre G.g33 b))
  · exact quotient ((Symbol.pre G.g22.realNeg c).sub (Symbol.pre G.g33 a))
  · exact quotient ((Symbol.pre G.g22.realNeg b).add (Symbol.pre (G.g23.scale 2) a))
  · exact quotient (Symbol.pre G.g33 c)
  · exact quotient ((Symbol.pre (G.g23.scale 2) c).sub (Symbol.pre (G.g33.scale 4) b))
  · exact quotient (((Symbol.pre (G.g22.scale (-2)) c).add (Symbol.pre (G.g23.scale 2) b)).add
      (Symbol.pre G.g33 a))

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
