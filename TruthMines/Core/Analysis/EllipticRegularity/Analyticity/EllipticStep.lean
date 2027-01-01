/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.CutoffBounds
public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.NativeSchauder
import Mathlib.Tactic.Linarith

/-! # The weighted elliptic recursion for a constant-principal system -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Function
open scoped ContDiff NNReal Laplacian Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {ρ:(EuclideanSpace ℝ (Fin d))→ℝ} {u:(EuclideanSpace ℝ (Fin d))→F} {g:(EuclideanSpace ℝ (Fin d))→(F × (EuclideanSpace ℝ (Fin d)→L[ℝ]F))} {f:(F × (EuclideanSpace ℝ (Fin d)→L[ℝ]F))→F}

namespace LocalizedJets

omit [CompleteSpace F] in
theorem weighted_laplace_eq (P:LocalizedJets ρ u g) (hpde:EqOn (Δ u) (f∘g) P.U)
    (n:ℕ) (v:Fin n→(EuclideanSpace ℝ (Fin d))) (x:(EuclideanSpace ℝ (Fin d))) :
    pw ρ (n+1) (Δ (plainJet u n v)) x=ρ x • weightedJet ρ (f∘g) n v x := by
  rw [laplace_plainJet P.smooth_u,pw_succ]
  by_cases hx:x∈P.U
  · have he : Δ u =ᶠ[𝓝 x] f∘g := by
      filter_upwards [P.open_U.mem_nhds hx] with y hy
      exact hpde hy
    unfold pw plainJet weightedJet
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  · simp [P.cutoff_zero hx]

omit [CompleteSpace F] in
theorem shiftedCutoff_eq (P:LocalizedJets ρ u g) (hρ:ContDiff ℝ ∞ ρ)
    (hpde:EqOn (Δ u) (f∘g) P.U) (n:ℕ) (v:Fin n→(EuclideanSpace ℝ (Fin d))) :
    (fun x=>pw ρ (n+1) (plainJet u n v) x-(Δ (pw ρ (n+1) (plainJet u n v))) x)=
      fun x=>ρ x • pw ρ n (plainJet u n v) x-ρ x • weightedJet ρ (f∘g) n v x-
       ∑ i:Fin d,cutoffSecondError ρ n (plainJet u n v)
         (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) x := by
  let V:=plainJet u n v
  have hV:=plainJet_smooth P.smooth_u n v
  have hh : Δ (pw ρ (n+1) V) = fun x=>pw ρ (n+1) (Δ V) x+
      ∑ i:Fin d,cutoffSecondError ρ n V (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i) x := by
    rw [laplace_along (pw_smooth hρ hV _)]
    funext x
    simp only [along2_pw_succ hρ hV,Finset.sum_add_distrib]
    congr 1
    rw [laplace_along hV]
    simp [pw,Finset.smul_sum]
  funext x
  change pw ρ (n+1) V x-(Δ (pw ρ (n+1) V)) x=_
  rw [hh]
  dsimp only [V]
  rw [P.weighted_laplace_eq hpde n v,pw_succ]
  abel

omit [CompleteSpace F] in
theorem cutoffTest_compact {v:(EuclideanSpace ℝ (Fin d))→F} (hc:HasCompactSupport ρ) (n:ℕ) :
    HasCompactSupport (pw ρ (n+1) v) := by
  apply hc.mono'
  intro x hx
  by_contra hno
  have hzero : ρ x=0 := notMem_support.mp (fun h=>hno (subset_tsupport _ h))
  exact hx (by simp [pw,hzero,zero_pow (Nat.succ_ne_zero n)])

/-- A single constant works at every differentiation order and every
cutoff test. The nonlinearity enters only through its actual weighted
nth derivative bound. The case n=0 has no negative-order term. -/
theorem exists_weighted_elliptic_step (P:LocalizedJets ρ u g)
    (hρ:ContDiff ℝ ∞ ρ) (hc:HasCompactSupport ρ)
    (hpde:EqOn (Δ u) (f∘g) P.U) :
    ∃ L>0,∀ (n:ℕ) (a:ℕ→ℝ) (b:ℝ), (∀ j,0≤a j) → 0≤b →
      (∀ j≤n,WeightedJetBound ρ g j (a j)) →
      WeightedJetBound ρ (f∘g) n b →
      WeightedJetBound ρ g (n+1) (L*((n:ℝ)+1)*(b+a n+(n:ℝ)*a (n-1))) := by
  obtain ⟨C,B⟩:=exists_cutoffBounds hρ hc
  obtain ⟨S,hS,hSchauder⟩:=compact_shifted_laplace_HBound (d:=d) (F:=F)
  let D:=6*C^2
  let K:=2*C+(d:ℝ)*D
  let L:=S*K+D+2*C
  have hC:0<C:=lt_of_lt_of_le zero_lt_one B.one_le
  have hD:0≤D:=by dsimp [D]; positivity
  have hK:0<K:=by dsimp [K]; positivity
  have hSpos:0<S:=lt_of_lt_of_le zero_lt_one hS
  have hL:0<L:=by dsimp [L]; positivity
  refine ⟨L,hL,fun n a b ha hb hj hn=>?_⟩
  let Z:=((n:ℝ)+1)*(b+a n+(n:ℝ)*a (n-1))
  have hna:0≤(n:ℝ)*a (n-1):=mul_nonneg (Nat.cast_nonneg _) (ha _)
  have hZ:0≤Z:=by dsimp [Z]; exact mul_nonneg (by positivity) (by linarith [ha n])
  have hn1:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hsmall:a n+(n:ℝ)*a (n-1)≤b+a n+(n:ℝ)*a (n-1):=by linarith
  have hbna:b+a n≤Z:=by
    calc
      _ ≤ b+a n+(n:ℝ)*a (n-1) := by linarith
      _ ≤ Z := by dsimp [Z]; exact le_mul_of_one_le_left (by linarith [ha n]) hn1
  have hFixed (v:Fin n→(EuclideanSpace ℝ (Fin d))) (hv:∀ i,‖v i‖≤1) :
      (∀ e:(EuclideanSpace ℝ (Fin d)),‖e‖≤1→HBound (pw ρ (n+1) (along e (plainJet u n v))) (L*Z)) ∧
      (∀ e d:(EuclideanSpace ℝ (Fin d)),‖e‖≤1→‖d‖≤1→HBound (pw ρ (n+1) (along d (along e (plainJet u n v)))) (L*Z)) := by
    let V:=plainJet u n v
    let w:=pw ρ (n+1) V
    have hV:=plainJet_smooth P.smooth_u n v
    have hw:ContDiff ℝ ∞ w:=pw_smooth hρ hV _
    have hWcomp:HasCompactSupport w:=cutoffTest_compact hc n
    have h₀ := B.zero.smul (P.fstBound (hj n le_rfl) v hv)
    have hF := B.zero.smul (hn v hv)
    have herrors (i:Fin d) :
        HBound (cutoffSecondError ρ n V
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i)) (D*Z) := by
      have he : ‖EuclideanSpace.basisFun (Fin d) ℝ i‖≤1 := ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i).le
      have h:=P.cutoffSecondBound B ha hj v hv _ _ he he
      apply h.mono
      dsimp [D,Z]
      calc
        _ = (6*C^2*((n:ℝ)+1))*(a n+(n:ℝ)*a (n-1)) := by ring
        _ ≤ (6*C^2*((n:ℝ)+1))*(b+a n+(n:ℝ)*a (n-1)) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := by ring
    have hsum:=HBound.sum (Finset.univ:Finset (Fin d)) (fun i _=>herrors i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hR := (h₀.sub hF).sub hsum
    rw [←P.shiftedCutoff_eq hρ hpde n v] at hR
    have hR' : HBound (fun x=>w x-(Δ w) x) (K*Z) := by
      apply hR.mono
      dsimp [K]
      calc
        _ = 2*C*(b+a n)+(d:ℝ)*D*Z := by ring
        _ ≤ 2*C*Z+(d:ℝ)*D*Z :=
          add_le_add (mul_le_mul_of_nonneg_left hbna (by positivity : 0≤2*C)) le_rfl
        _ = _ := by ring
    have hs:=hSchauder hw hWcomp hR'
    have htest1 (e:(EuclideanSpace ℝ (Fin d))) (he:‖e‖≤1) : HBound (along e w) (S*(K*Z)) := by
      have hh:= (hs 1 (by omega)).evalFixed (fun _=>e) (fun _=>he)
      have heq : along e w=fun x=>iteratedFDeriv ℝ 1 w x (fun _=>e) := by
        funext x
        simp [along,iteratedFDeriv_one_apply]
      rwa [←heq] at hh
    have htest2 (e d:(EuclideanSpace ℝ (Fin d))) (he:‖e‖≤1) (hd:‖d‖≤1) :
        HBound (along d (along e w)) (S*(K*Z)) := by
      have hh:= (hs 2 le_rfl).evalFixed
        (Fin.cons d (Fin.cons e (fun _ : Fin 0=>0)))
        (fun i=>Fin.cases (by simpa using hd)
          (fun j=>Fin.cases (by simpa using he) (fun k=>Fin.elim0 k) j) i)
      have heq : along d (along e w)=plainJet w 2 (Fin.cons d (Fin.cons e (fun _ : Fin 0=>0))) := by
        rw [←along_plainJet hw,←along_plainJet hw,plainJet_zero]
      rw [heq]
      exact hh
    constructor
    · intro e he
      have herr:=P.cutoffFirstBound B (hj n le_rfl) v hv e he
      have herr' : HBound (fun x=>((n:ℝ)+1) • (along e ρ x • pw ρ n V x)) (2*C*Z) := by
        apply herr.mono
        dsimp [Z]
        have hh:a n≤b+a n+(n:ℝ)*a (n-1):=by linarith
        calc
          _ ≤ 2*C*((n:ℝ)+1)*(b+a n+(n:ℝ)*a (n-1)) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by ring
      have hh:=(htest1 e he).sub herr'
      rw [show along e w = fun x=>pw ρ (n+1) (along e V) x+
        ((n:ℝ)+1) • (along e ρ x • pw ρ n V x) from along_pw_succ hρ hV e n] at hh
      have hh' : HBound (pw ρ (n+1) (along e V)) (S*(K*Z)+2*C*Z) := by
        convert hh using 1
        funext x
        module
      exact hh'.mono (by dsimp [L]; nlinarith [mul_nonneg hD hZ])
    · intro e d he hd
      have herr:=P.cutoffSecondBound B ha hj v hv e d he hd
      have herr' : HBound (cutoffSecondError ρ n V e d) (D*Z) := by
        apply herr.mono
        dsimp [Z,D]
        calc
          _ ≤ 6*C^2*((n:ℝ)+1)*(b+a n+(n:ℝ)*a (n-1)) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = _ := by ring
      have hh:=(htest2 e d he hd).sub herr'
      rw [show along d (along e w) = fun x=>pw ρ (n+1) (along d (along e V)) x+
        cutoffSecondError ρ n V e d x from along2_pw_succ hρ hV e d n] at hh
      have hh' : HBound (pw ρ (n+1) (along d (along e V))) (S*(K*Z)+D*Z) := by
        convert hh using 1
        funext x
        module
      exact hh'.mono (by dsimp [L]; nlinarith [mul_nonneg hC.le hZ])
  have h' : WeightedJetBound ρ g (n+1) (L*Z) := by
    apply P.reassemble (by omega) (by positivity)
    · intro v hv
      rw [←Fin.cons_self_tail v,←along_plainJet P.smooth_u]
      exact (hFixed _ (fun i=>hv _)).1 _ (hv _)
    · intro v hv
      rw [←Fin.cons_self_tail v,←along_plainJet P.smooth_u,←Fin.cons_self_tail (Fin.tail v),←along_plainJet P.smooth_u]
      exact (hFixed _ (fun i=>hv _)).2 _ _ (hv _) (hv _)
  simpa only [Z,mul_assoc] using h'

end LocalizedJets
end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
