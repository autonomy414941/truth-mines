module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalMomentAssembly

/-!
# Global two-chart optical and scalar-potential budget assembly

The squared partition of unity combines the true reservoir
costs and potentials. The final fourteen-window pack has the
prescribed optical budget plus one constant and a spatially
constant scalar potential.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

lemma opticalBill_even (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (x : X) (p : Pt2) :
    pack.opticalBill c x (halfTurn2 p)=pack.opticalBill c x p := by
  simp [opticalBill,SphereWindow.cost_even _ (h _)]

lemma scalarPotential_even (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (x : X) (p : Pt2) :
    pack.scalarPotential c x (halfTurn2 p)=pack.scalarPotential c x p := by
  simp [scalarPotential,SphereWindow.potential_even _ (h _)]

end WindowPack

def reserveCost (R : Bool→Fin 2→SphereWindow X s) (b c : Bool) (x : X) (p : Pt2) :=
  (R b 0).costAt c x p+(R b 1).costAt c x p

def reservePotential (R : Bool→Fin 2→SphereWindow X s) (b c : Bool) (x : X) (p : Pt2) :=
  (R b 0).potentialAt c x p+(R b 1).potentialAt c x p

theorem reserve_budget_total (R : Bool→Fin 2→SphereWindow X s)
    (hsrc : ∀ b j,(R b j).source=b) (x : X) (L M : ℝ) {C V : Bool→Data X}
    (hC : ∀ b p,normSq2 p<4→1/4<normSq2 p→C (!b) x (stereoTransition2 p)=C b x p)
    (hV : ∀ b p,normSq2 p<4→1/4<normSq2 p→V (!b) x (stereoTransition2 p)=V b x p)
    (hR : ∀ b p,normSq2 p<4 → reserveCost R b b x p=leftWeight p^2*(L+C b x p) ∧
      reservePotential R b b x p=leftWeight p^2*(M+V b x p))
    (b : Bool) {p : Pt2} (hp : normSq2 p<4) :
    reserveCost R false b x p+reserveCost R true b x p=L+C b x p ∧
      reservePotential R false b x p+reservePotential R true b x p=M+V b x p := by
  have h : reserveCost R b b x p+reserveCost R (!b) b x p=L+C b x p ∧
      reservePotential R b b x p+reservePotential R (!b) b x p=M+V b x p := by
    obtain ⟨hc,hv⟩ := hR b p hp
    by_cases hq : 1/4<normSq2 p
    · have hn : normSq2 p≠0 := by linarith
      have hq' : normSq2 (stereoTransition2 p)<4 := by
        rw [normSq2_stereoTransition2 hn,div_lt_iff₀ (by linarith : 0<normSq2 p)]
        linarith
      obtain ⟨hc',hv'⟩ := hR (!b) (stereoTransition2 p) hq'
      have hcost : reserveCost R (!b) (!b) x (stereoTransition2 p)=reserveCost R (!b) b x p := by
        simp [reserveCost,SphereWindow.cost_stereo _ b x hn]
      have hpot : reservePotential R (!b) (!b) x (stereoTransition2 p)=reservePotential R (!b) b x p := by
        simp [reservePotential,SphereWindow.potential_stereo _ b x hn]
      rw [hcost,hC b p hp hq] at hc'
      rw [hpot,hV b p hp hq] at hv'
      rw [hc,hv,hc',hv',← add_mul,← add_mul,leftWeight_partition hn,one_mul,one_mul]
      exact ⟨rfl,rfl⟩
    · have hq' : normSq2 p≤1/4 := le_of_not_gt hq
      have hweight : leftWeight p=1 := by
        unfold leftWeight
        rw [psiStereo2_eq_one_of_le (by linarith),mul_one,Real.sin_pi_div_two]
      have hquiet (j : Fin 2) : (R (!b) j).costAt b x p=0 ∧ (R (!b) j).potentialAt b x p=0 := by
        have he := (R (!b) j).budget_quiet_closed x hq'
        rw [hsrc (!b) j,Bool.not_not] at he
        exact ⟨he.1,he.2.1⟩
      rw [hc,hv,hweight]
      simp [reserveCost,reservePotential,(hquiet 0).1,(hquiet 1).1,(hquiet 0).2,(hquiet 1).2]
  cases b
  · exact h
  · simpa [add_comm] using h

theorem full_budget_split (L : Bool→Fin 5→SphereWindow X s) (R : Bool→Fin 2→SphereWindow X s)
    (hL : ∀ b j,(L b j).center=localCenter b j)
    (hR : ∀ b j,(R b j).center=reservoirCenter earlyCenter lateCenter b j)
    (b : Bool) (x : X) (p : Pt2) :
    (fullPack L R hL hR).opticalBill b x p=(localPack L hL).opticalBill b x p+
      (reserveCost R false b x p+reserveCost R true b x p) ∧
    (fullPack L R hL hR).scalarPotential b x p=(localPack L hL).scalarPotential b x p+
      (reservePotential R false b x p+reservePotential R true b x p) := by
  unfold WindowPack.opticalBill WindowPack.scalarPotential
  rw [sum_fullIndices,sum_fullIndices,sum_localIndices,sum_localIndices]
  constructor <;> simp [fullPack_primary,fullPack_reservoir,localPack,reserveCost,reservePotential,Fin.sum_univ_two]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
