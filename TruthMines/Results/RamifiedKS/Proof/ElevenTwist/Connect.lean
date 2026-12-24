module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Parameter
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.MirrorLift

/-!
# Matching in the original period coordinates

The normalizing factors are removed on the entire closed overlap.
The quotient is the square of the signed coordinate minus its value
on the old conic, with the coefficient from the lattice.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def squareMap (a : ℂ) (R D : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  (R p,(a * R p + D p)^2 - (a * R p)^2)

variable {a r : ℂ} {R D : ℂ × ℂ → ℂ} {j m : ℂ → ℂ}
  {X Y P Q : ℂ → A} {ε : ℝ}

theorem unadjusted (e : OldChart R D) (n : Normalizer a R D j m) :
    ∀ᶠ p in 𝓝 0, unadjust R m (localAxis R j p,localNormal a R D j m p) =
      squareMap a R D p := by
  have h₀ : R 0 = 0 := e.center
  have ht : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [h₀] using e.first.continuousAt.tendsto
  have hs : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [n.j₀] using n.hj.continuousAt.tendsto
  filter_upwards [ht.eventually n.right,(hs.comp ht).eventually
    (n.hm.continuousAt.eventually_ne n.unit)] with p hp hn
  change m (j (R p)) ≠ 0 at hn
  dsimp only [unadjust,localAxis,localNormal,squareMap]
  rw [hp,mul_assoc,div_mul_cancel₀ _ hn]
  congr 1
  ring

def Agrees (a r : ℂ) (R D : ℂ × ℂ → ℂ) (X Y : ℂ → A) (I : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ᶠ b in 𝓝 0, ∀ k : Band,
    let t := outerT r (X b) k
    let y := outerD b (Y b) k / t
    I ((left k).val,b) = squareMap a R D (t,y)

theorem agree (h : Charts (localAxis R j) (localNormal a R D j m) r ε X Y P Q)
    (hs : ∀ p ∈ ball (0:ℂ × ℂ) ε,
      unadjust R m (localAxis R j p,localNormal a R D j m p) = squareMap a R D p) :
    Agrees a r R D X Y (inner R m (evaluation P Q)) := by
  filter_upwards [h.seam] with b hb k
  obtain ⟨_,ht,hy,hp,hq⟩ := hb k
  dsimp only [inner,Function.comp_apply,evaluation,evaluate,extend]
  rw [clip_coe,hp,hq]
  apply hs
  rw [mem_ball_zero_iff,Prod.norm_def]
  exact max_lt ht hy

theorem sewn (ha : a ≠ 0) (e : OldChart R D) :
    ∃ j m ε, Normalizer a R D j m ∧ 0 < ε ∧
      ∀ᶠ r : ℂ in 𝓝[≠] 0, ∃ X Y P Q F,
        Charts (localAxis R j) (localNormal a R D j m) r ε X Y P Q ∧
        Agrees a r R D X Y (inner R m (evaluation P Q)) ∧
        Parameter (inner R m (evaluation P Q)) F := by
  obtain ⟨j,m,n⟩ := normalize ha e
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (unadjusted e n)
  refine ⟨j,m,ε,n,hε,?_⟩
  filter_upwards [self_mem_nhdsWithin,chart_family (normalized_transition e n) hε]
    with r hr hb
  obtain ⟨X,Y,P,Q,h⟩ := hb
  obtain ⟨F,hF⟩ := coordinate_parameter e n (evaluation_transverse hr h)
  exact ⟨X,Y,P,Q,F,h,agree h (fun _ hx => hs hx),hF⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
