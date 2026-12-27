module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ActualTorsionEndpoints

/-!
# Exact physical shift matching across the central control interval

The integrated geometric moment of the actual stage-zero metric
is the difference of the two density-normalized shift primitives
of its classical vacuum realization.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

def torsionPair (J : DoubleNullJetData4) (z : Vec4) : Pt2 :=
  let A := opticalBase J
  (A.torsion density 2 (stage1P2 J) z,A.torsion density 3 (stage1P3 J) z)

lemma timePoint_deriv (p : Pt2) (t : ℝ) :
    HasDerivAt (fun t : ℝ=>mkVec4 0 t p.1 p.2) (basisVec4 1) t := by
  have he : (fun t : ℝ=>mkVec4 0 t p.1 p.2)=(fun t=>mkVec4 0 0 p.1 p.2+t•basisVec4 1) := by
    funext t
    ext i; fin_cases i <;> simp [basisVec4_apply]
  rw [he]
  simpa using ((hasDerivAt_id t).smul_const (basisVec4 1)).const_add (mkVec4 0 0 p.1 p.2)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n k : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

theorem central_shift_difference {a : X→ℝ} {C : Bool→Data X} {lo hi l r : ℝ} (c : Bool) (x : X)
    {J : DoubleNullJetData4}
    (hJ : Einstein ⟨c,lo,hi⟩ k J) (hk : 3≤k)
    (hbase : opticalBase J=pack.centralBase a C c x)
    (htr : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (hl : lo<l) (hr : r<hi) (hlr : l≤r)
    {p : Pt2} (hp : normSq2 p<4) :
    pack.fullMoment a C c x l r p=torsionPair J (mkVec4 0 r p.1 p.2)-torsionPair J (mkVec4 0 l p.1 p.2) := by
  let A := opticalBase J
  have hChart : (pack.centralBase a C c x).Chart (cylH4 lo hi) := hbase ▸ hJ.opticalChart hk
  have hI : uIcc l r⊆Ioo lo hi := by
    rw [uIcc_of_le hlr]
    exact fun t ht=>⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  have hz (t : ℝ) (ht : t∈uIcc l r) : mkVec4 0 t p.1 p.2∈cylH4 lo hi :=
    ⟨by simpa using hI ht,by simpa [normSq2] using hp⟩
  have hd (t : ℝ) (ht : t∈uIcc l r) :
      HasDerivAt (fun t=>A.torsion density 2 (stage1P2 J) (mkVec4 0 t p.1 p.2))
        (pack.timeForce a C c x 2 p t) t ∧
      HasDerivAt (fun t=>A.torsion density 3 (stage1P3 J) (mkVec4 0 t p.1 p.2))
        (pack.timeForce a C c x 3 p t) t := by
    let z := mkVec4 0 t p.1 p.2
    have hr' : DifferentiableAt ℝ density z := (density_time z).diff
    have hvr : pderiv4 1 density z=density z*A.tr 1 z := by
      rw [(density_time z).eq,show A.tr 1 z=1 by rw [show A=opticalBase J from rfl,hbase,htr z (hz t ht)],mul_one]
    obtain ⟨hx,hy⟩ := hJ.torsion_derivative hk (hz t ht) (by simp [z]) hr' hvr
    obtain ⟨hDx,hDy⟩ := hJ.torsion_diff hk (hz t ht) hr'
    have hX := hDx.hasFDerivAt.comp_hasDerivAt t (timePoint_deriv p t)
    have hY := hDy.hasFDerivAt.comp_hasDerivAt t (timePoint_deriv p t)
    change HasDerivAt _ (pderiv4 1 (A.torsion density 2 (stage1P2 J)) z) t at hX
    change HasDerivAt _ (pderiv4 1 (A.torsion density 3 (stage1P3 J)) z) t at hY
    rw [hx,hbase] at hX
    rw [hy,hbase] at hY
    rw [show A=pack.centralBase a C c x from hbase]
    exact ⟨hX,hY⟩
  have hInt (i : Fin 4) : IntervalIntegrable (pack.timeForce a C c x i p) volume l r :=
    ((pack.timeForce_cont c x hChart htr i hp).mono hI).intervalIntegrable
  apply Prod.ext
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>(hd t ht).1) (hInt 2)
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>(hd t ht).2) (hInt 3)

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
