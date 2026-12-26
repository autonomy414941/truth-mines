module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeData

/-! # First variation of a double-null mode -/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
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
end TruthMines.SubextremalKerrHorizonGluing.ModeJet
