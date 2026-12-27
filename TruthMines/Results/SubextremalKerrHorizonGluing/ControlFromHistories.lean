module
public import TruthMines.Results.SubextremalKerrHorizonGluing.ActualControlData

/-! The exact central control theorem applied to the two true shift histories. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def desiredTorsion (J K : X→Bool→DoubleNullJetData4) (c : Bool) (x : X) (p : Pt2) : Pt2 :=
  cutTorsion K (fun _=>14) c x p-cutTorsion J (fun _=>-1) c x p

def desiredBill (J K : X→Bool→DoubleNullJetData4) (c : Bool) (x : X) (p : Pt2) : ℝ :=
  cutLogLapse K (fun _=>14) c x p-cutLogLapse J (fun _=>-1) c x p-15/4

theorem exact_control_from_histories {J K : X→Bool→DoubleNullJetData4} {l u l' u' : ℝ} {r k : ℕ}
    (hJ : ∀ c,History (⟨c,l,u⟩:Patch) (r+1) (fun x=>J x c))
    (hK : ∀ c,History (⟨c,l',u'⟩:Patch) (r+1) (fun x=>K x c))
    (hk : 3≤k)
    (hJE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l,u⟩:Patch) k (J x c))
    (hKE : ∀ᶠ x in 𝓝 0,∀ c,Einstein (⟨c,l',u'⟩:Patch) k (K x c))
    (hJC : ∀ᶠ x in 𝓝 0,Correction.Compatible l u (J x))
    (hKC : ∀ᶠ x in 𝓝 0,Correction.Compatible l' u' (K x))
    (h₀ : (-1:ℝ)∈Ioo l u) (h₁ : (14:ℝ)∈Ioo l' u') :
    ∃ (L M : ℝ) (P : WindowPack X (r+1) 14),0<L ∧
      (∀ i,(P.W i).EvenAmplitudes) ∧
      (∀ i,-1≤(P.W i).center-1/4 ∧ (P.W i).center+1/4≤14) ∧
      (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.opticalBill b x p=L+desiredBill J K b x p ∧ P.scalarPotential b x p=M) ∧
      ∀ (C : Bool→Data X), (∀ b,CutRep b (r+1) (C b))→(∀ b,CutLower b (C b))→
        (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p≠0→C (!b) x (stereoTransition2 p)=C b x p)→
        ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.fullMoment (centerStart X) C b x (-1) 14 p=desiredTorsion J K b x p := by
  apply exact_central_control (desiredTorsion J K) (desiredBill J K)
  · intro b
    exact (cutTorsion_rep hK hk hKE contDiff_const h₁ b true).sub
      (cutTorsion_rep hJ hk hJE contDiff_const h₀ b true)
  · intro b
    exact (cutTorsion_rep hK hk hKE contDiff_const h₁ b false).sub
      (cutTorsion_rep hJ hk hJE contDiff_const h₀ b false)
  · intro b
    filter_upwards [hJE,hKE,hJC,hKC] with x h1 h2 h3 h4 p hp
    unfold desiredTorsion
    rw [cutTorsion_odd hk h1 h3 h₀ b hp,cutTorsion_odd hk h2 h4 h₁ b hp]
    simp [Prod.fst_sub,Prod.snd_sub]
    constructor <;> ring
  · filter_upwards [hJE,hKE,hJC,hKC] with x h1 h2 h3 h4 b p hp hq
    unfold desiredTorsion
    rw [cutTorsion_stereo hk h1 h3 h₀ b hq hp,cutTorsion_stereo hk h2 h4 h₁ b hq hp,covectorPull_sub]
  · intro b
    exact ((cutLogLapse_rep hK contDiff_const h₁ b).sub (cutLogLapse_rep hJ contDiff_const h₀ b)).sub (CutRep.const (15/4))
  · intro b
    filter_upwards [hJC,hKC] with x h1 h2 p hp
    unfold desiredBill
    rw [cutLogLapse_even h1 h₀ b hp,cutLogLapse_even h2 h₁ b hp]
  · filter_upwards [hJC,hKC] with x h1 h2 b p hp hq
    unfold desiredBill
    rw [←cutLogLapse_stereo h1 h₀ b hq hp,←cutLogLapse_stereo h2 h₁ b hq hp]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
