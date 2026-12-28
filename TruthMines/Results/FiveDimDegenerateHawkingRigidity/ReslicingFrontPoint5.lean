/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingNullRigging5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

structure AffineClockChart (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) where
  w : Vec4→ℝ
  w_smooth : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S)
  w_radial : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q
  w_drift : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q
  inv : ℝ×Vec4→ℝ×Vec4
  inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) inv (univ×ˢ smallerNativeShell S)
  inv_maps : MapsTo inv (univ×ˢ smallerNativeShell S) (univ×ˢ smallerNativeShell S)
  left_inv : ∀ p∈univ×ˢ smallerNativeShell S, inv (affineClockMap w Ω₁ Ω₂ p)=p
  right_inv : ∀ p∈univ×ˢ smallerNativeShell S, affineClockMap w Ω₁ Ω₂ (inv p)=p

theorem exists_affineClockChart {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) :
    Nonempty (AffineClockChart S g Ω₁ Ω₂) := by
  obtain ⟨w,hw,hr,hd⟩ := exists_native_secondPrimitive D hΩ₁ hIrr
  obtain ⟨Φ,hs,hm,hl,hr'⟩ := affineClockMap_smooth_inverse hw hr hd
  exact ⟨⟨w,hw,hr,hd,Φ,hs,hm,hl,hr'⟩⟩

namespace AffineClockChart
variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (C : AffineClockChart S g Ω₁ Ω₂)

lemma inv_section {p : ℝ×Vec4} (hp : p.2∈smallerNativeShell S) :
    (C.inv p).2=p.2 := by
  have h := congr_arg Prod.snd (C.right_inv p ⟨mem_univ _,hp⟩)
  exact h

def frontPoint (q : Vec4) : Vec5 :=
  embed4_5 (C.inv (0,q)).1 q

lemma frontPoint_smooth : ContDiffOn ℝ (⊤ : ℕ∞) C.frontPoint (smallerNativeShell S) := by
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec4 => C.inv (0,q)) (smallerNativeShell S) :=
    C.inv_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hq => ⟨mem_univ _,hq⟩)
  exact contDiff_embed4_5.comp_contDiffOn ((contDiff_fst.comp_contDiffOn hi).prodMk contDiffOn_id)

lemma frontPoint_proj (q : Vec4) : proj4 (C.frontPoint q)=q := proj4_embed4_5 _ _

lemma frontPoint_clock_zero {q : Vec4} (hq : q∈smallerNativeShell S) :
    clock5 C.w Ω₁ Ω₂ (C.frontPoint q)=0 := by
  have he := congr_arg Prod.fst (C.right_inv (0,q) ⟨mem_univ _,hq⟩)
  change affineClock C.w Ω₁ Ω₂ (C.inv (0,q)).1 (C.inv (0,q)).2=0 at he
  rw [C.inv_section hq] at he
  unfold clock5 frontPoint
  rw [proj4_embed4_5,embed4_5_zero]
  exact he

lemma frontPoint_horizon {q : Vec4} (hq : q∈S.crossSectionSet3) : C.frontPoint q∈S.horizonSet5 := by
  exact ⟨by rw [C.frontPoint_proj]; exact hq.1,
    by rw [C.frontPoint_proj]; exact hq.2⟩

lemma frontPoint_characterization {x : Vec5} (hx : x∈clockDomain5 S)
    (hclock : clock5 C.w Ω₁ Ω₂ x=0) :
    C.frontPoint (proj4 x)=x := by
  have hF : affineClockMap C.w Ω₁ Ω₂ (x 0,proj4 x)=(0,proj4 x) := Prod.ext hclock rfl
  have hx' : proj4 x∈smallerNativeShell S := hx
  have he := C.left_inv (x 0,proj4 x) ⟨mem_univ _,hx'⟩
  rw [hF] at he
  unfold frontPoint
  rw [he,embed4_5_proj4]

end AffineClockChart

def stationaryQuotient5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec4 :=
  rotT2_4 (-(x 0)*Ω₁) (-(x 0)*Ω₂) (proj4 x)

lemma stationaryQuotient5_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryQuotient5 Ω₁ Ω₂) := by
  have hθ (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => -(x 0)*a) :=
    (proj5CLM 0).contDiff.neg.mul contDiff_const
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => (-(x 0)*Ω₁,-(x 0)*Ω₂,proj4 x)) :=
    (hθ Ω₁).prodMk ((hθ Ω₂).prodMk contDiff_proj4)
  change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
    (fun x : Vec5 => (-(x 0)*Ω₁,-(x 0)*Ω₂,proj4 x)))
  exact contDiff_rotT2_4.comp hp

lemma stationaryQuotient5_invariant (Ω₁ Ω₂ s : ℝ) (x : Vec5) :
    stationaryQuotient5 Ω₁ Ω₂ (stationaryFlow5 Ω₁ Ω₂ s x)=stationaryQuotient5 Ω₁ Ω₂ x := by
  unfold stationaryQuotient5 stationaryFlow5
  rw [proj4_embed4_5,embed4_5_zero,←rotT2_4_add]
  have h1 : -(x 0+s)*Ω₁+s*Ω₁= -(x 0)*Ω₁ := by ring
  have h2 : -(x 0+s)*Ω₂+s*Ω₂= -(x 0)*Ω₂ := by ring
  rw [h1,h2]

lemma stationaryQuotient5_inverse (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    stationaryFlow5 Ω₁ Ω₂ (x 0) (embed4_5 0 (stationaryQuotient5 Ω₁ Ω₂ x))=x := by
  unfold stationaryFlow5 stationaryQuotient5
  rw [proj4_embed4_5,embed4_5_zero,zero_add,←rotT2_4_add]
  have h1 : x 0*Ω₁+-(x 0)*Ω₁=0 := by ring
  have h2 : x 0*Ω₂+-(x 0)*Ω₂=0 := by ring
  rw [h1,h2,rotT2_4_zero,embed4_5_proj4]

lemma clock5_stationary (w : Vec4→ℝ) (Ω₁ Ω₂ s : ℝ) (x : Vec5) :
    clock5 w Ω₁ Ω₂ (stationaryFlow5 Ω₁ Ω₂ s x)=clock5 w Ω₁ Ω₂ x+s := by
  unfold clock5 stationaryFlow5
  rw [proj4_embed4_5,embed4_5_zero]
  exact affineClock_equivariant w Ω₁ Ω₂ (x 0) s (proj4 x)

namespace AffineClockChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (C : AffineClockChart S g Ω₁ Ω₂)

lemma frontQuotient_injective :
    InjOn (stationaryQuotient5 Ω₁ Ω₂ ∘ C.frontPoint) S.crossSectionSet3 := by
  intro q hq p hp he
  let x := C.frontPoint q
  let y := C.frontPoint p
  change stationaryQuotient5 Ω₁ Ω₂ x=stationaryQuotient5 Ω₁ Ω₂ y at he
  have hstat : stationaryFlow5 Ω₁ Ω₂ (y 0-x 0) x=y := by
    calc
      _ = stationaryFlow5 Ω₁ Ω₂ (y 0-x 0) (stationaryFlow5 Ω₁ Ω₂ (x 0)
          (embed4_5 0 (stationaryQuotient5 Ω₁ Ω₂ x))) :=
        congr_arg _ (stationaryQuotient5_inverse Ω₁ Ω₂ x).symm
      _ = y := by
        rw [←stationaryFlow5_add,show y 0-x 0+x 0=y 0 by ring,he,stationaryQuotient5_inverse]
  have hclockx : clock5 C.w Ω₁ Ω₂ x=0 := C.frontPoint_clock_zero (section_subset_smallerNativeShell S hq)
  have hclocky : clock5 C.w Ω₁ Ω₂ y=0 := C.frontPoint_clock_zero (section_subset_smallerNativeShell S hp)
  have h := congr_arg (clock5 C.w Ω₁ Ω₂) hstat
  rw [clock5_stationary,hclockx,hclocky,zero_add] at h
  have h0 : y 0-x 0=0 := h
  rw [h0,stationaryFlow5_zero] at hstat
  simpa [x,y,C.frontPoint_proj] using congr_arg proj4 hstat

end AffineClockChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
