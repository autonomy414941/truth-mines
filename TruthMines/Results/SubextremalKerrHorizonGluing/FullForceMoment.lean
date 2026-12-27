module

public import TruthMines.Results.SubextremalKerrHorizonGluing.GlobalMomentAssembly

/-!
# Exact full torsion forcing when the total potential is constant
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

lemma dScalar_sum {ι : Type} (S : Finset ι) (F : ι→Pt2→ℝ) (p : Pt2)
    (h : ∀ i∈S,DifferentiableAt ℝ (F i) p) :
    dScalar (fun q=>∑ i∈S,F i q) p=∑ i∈S,dScalar (F i) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dScalar]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [dScalar_add (h i (mem_insert_self _ _))
      (DifferentiableAt.fun_sum (fun j hj=>h j (mem_insert_of_mem hj)))]
    rw [ih (fun j hj=>h j (mem_insert_of_mem hj))]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

def fullMoment (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (l r : ℝ) (p : Pt2) : Pt2 :=
  (∫ t in l..r,pack.timeForce a C c x 2 p t,∫ t in l..r,pack.timeForce a C c x 3 p t)

theorem full_moment_exact {a : X→ℝ} {C : Bool→Data X} {lo hi l r : ℝ} (c : Bool) (x : X)
    (hB : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hlog : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).logD 1 z=pack.expense c x z)
    (ht : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (hl : lo<l) (hr : r<hi) (hlr : l≤r)
    (hlo : ∀ j,l≤(pack.W j).center-1/4) (hhi : ∀ j,(pack.W j).center+1/4≤r)
    {p : Pt2} (hp : normSq2 p<4) (V : Pt2) (M : ℝ)
    (hV : ∑ j : Fin n,pack.nonGradient a C c x j p=V)
    (hM : ∀ q,normSq2 q<4→pack.scalarPotential c x q=M) :
    pack.fullMoment a C c x l r p=V := by
  have hm : pack.fullMoment a C c x l r p=∑ i : Fin n,pack.momentPair a C c x i p := by
    apply Prod.ext
    · simp only [fullMoment,Prod.fst_sum,momentPair]
      exact pack.force_integral c x hB hlog ht hl hr hlr hlo hhi hp 2 (Or.inl rfl)
    · simp only [fullMoment,Prod.snd_sum,momentPair]
      exact pack.force_integral c x hB hlog ht hl hr hlr hlo hhi hp 3 (Or.inr rfl)
  have hd : dScalar (pack.scalarPotential c x) p=0 := by
    have he : pack.scalarPotential c x=ᶠ[𝓝 p] (fun _=>M) := by
      filter_upwards [(Disk.isOpen 4).mem_nhds hp] with q hq using hM q hq
    rw [dScalar_germ he]
    simp [dScalar]
  have hSum : (∑ j : Fin n,dScalar ((pack.W j).potentialAt c x) p)=0 := by
    rw [← dScalar_sum Finset.univ (fun j=>(pack.W j).potentialAt c x) p
      (fun j _=>((pack.W j).potential_C2 c x).differentiable (by norm_num) p)]
    exact hd
  simp only [nonGradient,Finset.sum_sub_distrib,hSum,sub_zero] at hV
  exact hm.trans hV

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
