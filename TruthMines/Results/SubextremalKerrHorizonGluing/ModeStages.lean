module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeTransport

/-!
# The five transport stages on latitude profiles

The two shock moments have different incident rates. The calculus below
keeps the incident rate free, even when the divisors are specialized later.
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}

namespace Stationary

def shiftY (G : Stationary κ J) (h : Regular J)
    {p q p' q' : Scalar} (P : Symbol κ α m p p') (Q : Symbol κ α m q q') :=
  ((Symbol.pre G.g33.project P).sub (Symbol.pre G.g23.project Q)).neg.div
    G.det.project (fun x hx => by simpa only [projH4_eq_self hx.1] using h.det x hx) (sub_zero _)

def shiftPhi (G : Stationary κ J) (h : Regular J)
    {p q p' q' : Scalar} (P : Symbol κ α m p p') (Q : Symbol κ α m q q') :=
  ((Symbol.pre G.g23.project.realNeg P).add (Symbol.pre G.g22.project Q)).neg.div
    G.det.project (fun x hx => by simpa only [projH4_eq_self hx.1] using h.det x hx) (sub_zero _)

def drift (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) :=
  let d22 := (H.g22.d 1 (show α + wt κ 1 = α from add_zero _)).project
  let d23 := (H.g23.d 1 (show α + wt κ 1 = α from add_zero _)).project
  let d33 := (H.g33.d 1 (show α + wt κ 1 = α from add_zero _)).project
  let tr := ((Symbol.pre G.g33.project d22).add (Symbol.pre G.g22.project d33)).sub
    (Symbol.pre (G.g23.project.scale 2) d23)
  let l := (H.lapse.timesConst 2).div G.lapse h.lapse (γ := α) (by ring)
  (l.d 1 (show α + wt κ 1 = α from add_zero _)).project.sub
    (tr.div (G.det.project.scale 2) (fun x hx => mul_ne_zero (by norm_num)
      (by simpa only [projH4_eq_self hx.1] using h.det x hx)) (sub_zero _))

def stageOne (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (μ : ℝ) :
    Wave κ α m (genLinStage1Step μ J R) (genLinStage1Step μ J S) := by
  let g := G.stage0
  have hg : Regular J.toStage0 := ⟨h.lapse, h.det⟩
  let p2 := ((G.g22.realMul G.b12 (zero_add _)).realAdd
    (G.g23.realMul G.b13 (zero_add _))).realNeg
  let p3 := ((G.g23.realMul G.b12 (zero_add _)).realAdd
    (G.g33.realMul G.b13 (zero_add _))).realNeg
  let delta {p : Scalar} (P : Background κ κ p) (i : Index) (hi : wt κ i = 0) :=
    let ric := (g.metric hg.lapse hg.det).ricci 1 i
    let lin := g.curv hg H 1 i
    let q := (G.drift h H).right P.project rfl
    let t := Symbol.left (G.lapse.project.sq.scale 4) lin.project
      (γ := α + κ) (by rw [hi, show wt κ 1 = 0 from rfl]; ring)
    let u := (Symbol.left (G.lapse.project.scale 8) H.lapse.project
      (γ := α + κ) (by ring)).right ric.project
      (γ := α + κ) (by rw [hi, show wt κ 1 = 0 from rfl]; ring)
    ((q.sub t).sub u).divConst μ
  let q2 := ((delta p2 2 rfl).add (H.g22.project.right G.b12.project rfl)).add
    (H.g23.project.right G.b13.project rfl)
  let q3 := ((delta p3 3 rfl).add (H.g23.project.right G.b12.project rfl)).add
    (H.g33.project.right G.b13.project rfl)
  exact ⟨H.lapse, H.g22, H.g23, H.g33, G.shiftY h q2 q3, G.shiftPhi h q2 q3,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def second (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (i : Fin 3) :
    Symbol κ (α + κ) m (fun x => genLinStage2RHS J R x i) (fun x => genLinStage2RHS J S x i) := by
  let g := G.stage1
  have hg : Regular J.toStage1 := ⟨h.lapse, h.det⟩
  let ric := (g.metric hg.lapse hg.det).ricci (tanPairA i) (tanPairB i)
  let lin := g.curv hg H (tanPairA i) (tanPairB i)
  let q := Symbol.sum fun j : Fin 3 =>
    (G.transport h H i j).project.right (G.k j).project rfl
  let t := Symbol.left (G.lapse.project.sq.scale 2) lin.project
    (γ := α + κ) (by rw [wtA, wtB]; ring)
  let u := (Symbol.left (G.lapse.project.scale 4) H.lapse.project
    (γ := α + κ) (by ring)).right ric.project
    (γ := α + κ) (by rw [wtA, wtB]; ring)
  exact (q.sub t).sub u

def stageTwo (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (μ : ℝ) :
    Wave κ α m (genLinStage2Step μ J R) (genLinStage2Step μ J S) :=
  ⟨H.lapse, H.g22, H.g23, H.g33, H.b12, H.b13, (G.second h H 0).divConst μ,
    (G.second h H 1).divConst μ, (G.second h H 2).divConst μ, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stageThree (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (μ : ℝ) :
    Wave κ α m (genLinStage3Step μ J R) (genLinStage3Step μ J S) := by
  have hg : Regular J.toStage2 := ⟨h.lapse, h.det⟩
  let lin := G.stage2.curv hg H 0 1
  let t := (lin.project.timesConst (1/2)).castRate (show α + κ + 0 = α + κ from add_zero _)
  let z : Symbol κ (α + κ) m (fun x => 0 * R.Ω₀ (projH4 x)) (fun x => 0 * S.Ω₀ (projH4 x)) := by
    refine ⟨0, ?_⟩
    simp only [zero_mul]
    exact (Symbol.zero _ _ _).spec
  exact ⟨H.lapse, H.g22, H.g23, H.g33, H.b12, H.b13, H.k22, H.k23, H.k33,
    (t.sub z).divConst μ, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stageFour (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) :
    Wave κ α m (genLinStage4Step J R) (genLinStage4Step J S) := by
  have hg : Regular J.toStage3 := ⟨h.lapse, h.det⟩
  let t (i : Index) (hi : wt κ i = 0) :=
    Symbol.left (G.lapse.project.sq.scale 4) (G.stage3.curv hg H 0 i).project
      (γ := α + 2*κ) (by rw [hi, show wt κ 0 = κ from rfl]; ring)
  let q2 := ((t 2 rfl).add (H.g22.project.right G.b22.project rfl)).add
    (H.g23.project.right G.b23.project rfl)
  let q3 := ((t 3 rfl).add (H.g23.project.right G.b22.project rfl)).add
    (H.g33.project.right G.b23.project rfl)
  exact ⟨H.lapse, H.g22, H.g23, H.g33, H.b12, H.b13, H.k22, H.k23, H.k33, H.w1,
    G.shiftY h q2 q3, G.shiftPhi h q2 q3, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def fifth (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (i : Fin 3) :
    Symbol κ (α + 2*κ) m (fun x => genLinStage5SymRHS J R x i)
      (fun x => genLinStage5SymRHS J S x i) := by
  have hg : Regular J.toStage4 := ⟨h.lapse, h.det⟩
  let lin := G.stage4.curv hg H (tanPairA i) (tanPairB i)
  let q := Symbol.sum fun j : Fin 3 =>
    (G.transport h H i j).project.right (G.h j).project rfl
  let du := lin.d 0 (γ := α + κ) (by rw [wtA, wtB, show wt κ 0 = κ from rfl]; ring)
  exact q.sub (Symbol.left (G.lapse.project.sq.scale 2) du.project (by ring))

end Stationary
end TruthMines.SubextremalKerrHorizonGluing.ModeJet
