module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralControlPack

/-!
# The five actual native moments give the prescribed localized covector

The exact source-chart moments of the two derivative-gaining primary
windows and the three annular correction windows, after subtracting
the scalar potentials, sum to the prescribed local Cartesian
covector. This uses the native compact windows and the geometric
force, not an imposed torsion endpoint.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

lemma weighted_germ {A B : Pt2→ℝ} {p : Pt2} (h : A=ᶠ[𝓝 p] B) :
    weightedX A p=weightedX B p ∧ weightedY A p=weightedY B p := by
  simp [weightedX,weightedY,pderivX,pderivY,h.fderiv_eq (𝕜:=ℝ),h.eq_of_nhds]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r n : ℕ}

namespace WindowPack

variable (pack : WindowPack X (r+1) n)

theorem local_moment_sum {a : X→ℝ} {C : Bool→Data X} {U : Set Vec4}
    (b : Bool) (x : X) (I : Fin 5→Fin n) (u : X→Disk.Pair (r+5)) (o : Fin 5→ℝ)
    (hB : (pack.centralBase a C b x).Chart U)
    (hlog : ∀ w∈U,(pack.centralBase a C b x).logD 1 w=pack.expense b x w)
    (hmeta : ∀ j,(pack.W (I j)).source=b ∧ (pack.W (I j)).pol=localPol j ∧
      (pack.W (I j)).center=o j ∧ (pack.W (I j)).f=localWave j ∧ (pack.W (I j)).g=localQuadWave j)
    (hdata : ∀ j p,normSq2 p<4→(pack.W (I j)).amplitude b x p=localA b u o j x p ∧
      (pack.W (I j)).quadrature b x p=localB b u o j x p)
    (hodd : OddInput (by omega) b (u x))
    {p : Pt2} (hp : normSq2 p<4)
    (hz : ∀ j t,t∈uIcc (-(1/4):ℝ) (1/4)→windowPoint (o j) t p∈U) :
    (∑ j : Fin 5,pack.nonGradient a C b x (I j) p)=
      (localCut p*eval (by omega) b p (u x).1,localCut p*eval (by omega) b p (u x).2) := by
  have hn := (Disk.isOpen 4).mem_nhds hp
  have hA (j : Fin 5) : (pack.W (I j)).amplitude b x=ᶠ[𝓝 p] localA b u o j x := by
    filter_upwards [hn] with q hq using (hdata j q hq).1
  have hQ (j : Fin 5) : (pack.W (I j)).quadrature b x=ᶠ[𝓝 p] localB b u o j x := by
    filter_upwards [hn] with q hq using (hdata j q hq).2
  have hB' (j : Fin 5) : (pack.centralBase a C (pack.W (I j)).source x).Chart U := by
    rw [(hmeta j).1]; exact hB
  have hlog' (j : Fin 5) : ∀ w∈U,(pack.centralBase a C (pack.W (I j)).source x).logD 1 w=
      pack.expense (pack.W (I j)).source x w := by rw [(hmeta j).1]; exact hlog
  have hz' (j : Fin 5) : ∀ t∈uIcc (-(1/4):ℝ) (1/4),windowPoint (pack.W (I j)).center t p∈U := by
    rw [(hmeta j).2.2.1]; exact hz j
  have hs (j : Fin 5) (hj : j.val<2) :
      pack.nonGradient a C b x (I j) p=
        gain Waveform.seed (o j)•((localPol j).x*weightedX (localA b u o j x) p+
          (localPol j).y*weightedY (localA b u o j x) p,
          (localPol j).y*weightedX (localA b u o j x) p-(localPol j).x*weightedY (localA b u o j x) p) := by
    have hzero : (pack.W (I j)).quadrature (pack.W (I j)).source x=ᶠ[𝓝 p] (fun _=>0) := by
      rw [(hmeta j).1]
      have hq : localB b u o j x=(fun _=>0) := by
        fin_cases j <;> simp [localB] at * <;> omega
      rw [← hq]
      exact hQ j
    have he := pack.native_single x (I j) p (hB' j) (hlog' j) (hz' j) hzero
    dsimp only at he
    rw [(hmeta j).1,(hmeta j).2.1,(hmeta j).2.2.1,(hmeta j).2.2.2.1,
      show localWave j=Waveform.seed by simp [localWave,hj]] at he
    obtain ⟨hX,hY⟩ := he
    obtain ⟨hx,hy⟩ := weighted_germ (hA j)
    unfold nonGradient momentPair dScalar
    ext <;> simp [hX,hY,hx,hy,smul_eq_mul] <;> ring
  have hq (j : Fin 5) (hj : 2≤j.val) :
      pack.nonGradient a C b x (I j) p=
        (-quadGain (o j)*localB b u o j x p)•
          (pderivX (localA b u o j x) p,pderivY (localA b u o j x) p) := by
    have hf : (pack.W (I j)).f=Waveform.loop := by rw [(hmeta j).2.2.2.1]; simp [localWave,not_lt.mpr hj]
    have hg : (pack.W (I j)).g=Waveform.loop.diff := by rw [(hmeta j).2.2.2.2]; simp [localQuadWave,not_lt.mpr hj]
    have he := pack.native_quad x (I j) p (hB' j) (hlog' j) (hz' j) hf hg
    dsimp only at he
    rw [(hmeta j).1,(hmeta j).2.2.1] at he
    obtain ⟨hX,hY⟩ := he
    have hx : pderivX ((pack.W (I j)).amplitude b x) p=pderivX (localA b u o j x) p := by
      unfold pderivX; rw [(hA j).fderiv_eq]
    have hy : pderivY ((pack.W (I j)).amplitude b x) p=pderivY (localA b u o j x) p := by
      unfold pderivY; rw [(hA j).fderiv_eq]
    unfold nonGradient momentPair dScalar
    ext <;> simp [hX,hY,hx,hy,(hQ j).eq_of_nhds,smul_eq_mul] <;> ring
  have hsum : (∑ j : Fin 5,pack.nonGradient a C b x (I j) p)=
      pack.nonGradient a C b x (I 0) p+pack.nonGradient a C b x (I 1) p+
      pack.nonGradient a C b x (I 2) p+pack.nonGradient a C b x (I 3) p+
      pack.nonGradient a C b x (I 4) p := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    abel
  rw [hsum,hs 0 (by decide),hs 1 (by decide),hq 2 (by decide),hq 3 (by decide),hq 4 (by decide)]
  have h := five_window_force (by omega : 2≤r+5) b (u x) (by omega) hodd
    (o 0) (o 1) (o 2) (o 3) (o 4) hp
  dsimp only at h
  apply Prod.ext
  · simp [localA,localB,localPol,plus,cross,smul_eq_mul]
    linarith [h.1]
  · simp [localA,localB,localPol,plus,cross,smul_eq_mul]
    linarith [h.2]

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
