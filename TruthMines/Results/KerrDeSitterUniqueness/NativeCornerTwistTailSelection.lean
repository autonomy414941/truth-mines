/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTailSupremumSelection
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedRegular
import all TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowNormalization
import Mathlib.Tactic

/-! # Actual bounded corner twist and tail-supremum selection

The closed angular interval includes the regular horizon edge. Its
bound follows from the genuine physical coordinate map into the
closed axial collar, rather than postulating continuity of an
unrelated extension. Failure of uniform tail decay then selects
actual dependent spacetime/twist data, actual times and angles, from
the admissible class. No limit equation or contradiction is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual closed corner angular bound, including the horizon edge
where the open reflected estimate alone does not apply. -/
theorem logCornerB_closed_angle_bound (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 δ B t θ : ℝ}
    (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2) (hry : r0≤Real.pi/2)
    (hrδ : r0≤δ) (hB : 0≤B)
    (hb : ∀ p∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north p|≤B)
    (ht : 0≤t) (hθ : θ∈Icc 0 (Real.pi/2)) :
    |logCornerB S T left north r0 (t,θ)|≤B := by
  have hx : r0<S.μ*Real.pi := by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy : r0<Real.pi := by linarith [Real.pi_pos]
  by_cases hθ' : θ<Real.pi/2
  · exact logCornerB_reflected_bound S T left north hr hx hy hB
      (fun p hp=>hb p (relativeAxisCollar_mono' north hrδ hp)) ht
      ⟨by linarith [hθ.1,Real.pi_pos],hθ'⟩
  · have he : θ=Real.pi/2 := le_antisymm hθ.2 (not_lt.mp hθ')
    subst θ
    have hrad := logCornerRadius_pos hr (t,Real.pi/2)
    have hradle := logCornerRadius_le hr.le (z:=(t,Real.pi/2)) ht
    have hxe := (logCornerMap_horizon_edge hr hy S.μ left north ht).1
    have hmem : logCornerMap S.μ left north r0 (t,Real.pi/2)∈relativeAxisCollar north r0 := by
      constructor
      · rw [hxe]
        cases left <;> simp [logCornerSide,Real.pi_pos.le]
      · change logCornerSide north+logCornerSign north*logCornerY r0 (t,Real.pi/2)∈
          Icc (relativeAxisCollarLower north r0) (relativeAxisCollarUpper north r0)
        simp only [logCornerY,Real.sin_pi_div_two,mul_one]
        cases north <;> simp [logCornerSide,logCornerSign,
          relativeAxisCollarLower,relativeAxisCollarUpper]
        · exact ⟨by linarith,by linarith⟩
        · exact ⟨hrad.le,hradle⟩
    exact hb _ (relativeAxisCollar_mono' north hrδ hmem)

/-- A positive tail failure in the actual admissible class selects
actual spacetime and twist data, with centered square converging to
a positive supremum and the full translated angular windows bounded
above by it plus a vanishing error. The positive threshold is only
assumed in the explicit failure premise. -/
theorem nativeCorner_twist_tail_selection {Λ r0 δ B d Mmax ε : ℝ}
    (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hB : 0≤B)
    (hε : 0<ε) (left north : Bool)
    (hfail : ∀ t0:ℝ,∃ S:Space,∃ T:GlobalTwist S,∃ t≥t0,∃ θ∈Icc 0 (Real.pi/2),
      S.Λ=Λ ∧ r0≤S.μ*Real.pi/2 ∧
      (∀ north' p,p∈relativeAxisCollar north' δ→|nativeAxisNormalizedTwist S T north' p|≤B) ∧
      nativePolarNormalization S T r0 δ B d≤Mmax ∧
      ε<(logCornerB S T left north r0 (t,θ))^2) :
    ∃ L:ℝ,0<L ∧ L≤B^2 ∧
      ∃ S:ℕ→Space,∃ T:∀ n,GlobalTwist (S n),∃ t θ:ℕ→ℝ,
      (∀ n,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
        (∀ north' p,p∈relativeAxisCollar north' δ→|nativeAxisNormalizedTwist (S n) (T n) north' p|≤B) ∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax ∧
        θ n∈Icc 0 (Real.pi/2) ∧ (n:ℝ)+2≤t n) ∧
      Tendsto t atTop atTop ∧
      Tendsto (fun n=>(logCornerB (S n) (T n) left north r0 (t n,θ n))^2) atTop (𝓝 L) ∧
      (∀ n:ℕ,L-1/((n:ℝ)+1)<(logCornerB (S n) (T n) left north r0 (t n,θ n))^2) ∧
      (∀ (n:ℕ) (s:ℝ),|s|≤(n:ℝ)+2→∀ θ'∈Icc 0 (Real.pi/2),
        (logCornerB (S n) (T n) left north r0 (t n+s,θ'))^2≤L+1/((n:ℝ)+1)) := by
  let Family := {p : (Σ S:Space,GlobalTwist S) //
    p.1.Λ=Λ ∧ r0≤p.1.μ*Real.pi/2 ∧
    (∀ north' z,z∈relativeAxisCollar north' δ→|nativeAxisNormalizedTwist p.1 p.2 north' z|≤B) ∧
    nativePolarNormalization p.1 p.2 r0 δ B d≤Mmax}
  let Angle := Icc (0:ℝ) (Real.pi/2)
  let u : Family→ℝ→Angle→ℝ := fun i t θ=>
    (logCornerB i.1.1 i.1.2 left north r0 (t,θ))^2
  have hu : ∀ i t θ,0≤t→0≤u i t θ∧u i t θ≤B^2 := by
    intro i t θ ht
    have h := logCornerB_closed_angle_bound i.1.1 i.1.2 left north
      hr i.2.2.1 hry hrδ hB (i.2.2.2.1 north) ht θ.2
    refine ⟨sq_nonneg _,?_⟩
    simpa only [u,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hf : ∀ t0:ℝ,∃ i:Family,∃t≥t0,∃ θ:Angle,ε<u i t θ := by
    intro t0
    obtain ⟨S,T,t,ht,θ,hθ,hΛ,hrx,hb,hM,he⟩ := hfail t0
    exact ⟨⟨⟨S,T⟩,hΛ,hrx,hb,hM⟩,t,ht,⟨θ,hθ⟩,he⟩
  obtain ⟨L,hL,hLB,i,t,θ,ht,htime,hcenter,hlow,hwindow⟩ :=
    exists_positive_tail_supremum_sequence u hε hu hf
  refine ⟨L,hL,hLB,(fun n=>(i n).1.1),(fun n=>(i n).1.2),
    t,(fun n=>(θ n).1),?_,htime,hcenter,hlow,?_⟩
  · intro n
    exact ⟨(i n).2.1,(i n).2.2.1,(i n).2.2.2.1,(i n).2.2.2.2,(θ n).2,ht n⟩
  · intro n s hs θ' hθ'
    exact hwindow n s hs ⟨θ',hθ'⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
