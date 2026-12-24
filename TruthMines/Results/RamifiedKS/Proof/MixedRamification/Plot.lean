module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Rank

/-!
# Projective coordinates over a compact analytic parameter space

Coordinates of norm one need only be analytic after rescaling locally.
A finite cover works for all polynomial degrees at once.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n : ℕ} {I K T : Type} [Fintype I] [Fintype K]

/-- Homogeneous coordinates with a fixed choice of representatives of
sup norm one. This normalization does not impose a choice of phase. -/
structure Coordinates (I T : Type) [Fintype I] where
  val : T → I → ℂ
  unit : ∀ t, ‖val t‖ = 1

variable (P : Coordinates I T) (π : Chart n → T)

/-- Local analytic lifts of the map to projective space. -/
def Holomorphic : Prop :=
  ∀ x, ∃ r : Chart n → ℂ, r x ≠ 0 ∧
    ∀ i, AnalyticAt ℂ (fun y => r y * P.val (π y) i) x

def BoundedLift (x : Chart n) (u : Chart n → ℂ) (y : Chart n) : Prop :=
  1 ≤ ‖u y‖ ∧ ‖u y‖ ≤ 2 ∧
    ∀ i, AnalyticAt ℂ (fun z => u z * P.val (π (x+z)) i) y

variable {P π}

theorem Holomorphic.bounded (hp : Holomorphic P π) (x : Chart n) :
    ∃ u, ∀ᶠ y in 𝓝 0, BoundedLift P π x u y := by
  obtain ⟨r,hr,ha⟩ := hp x
  let c : ℂ := (3/2) / r x
  let u (z : Chart n) := c * r (x+z)
  let v (z : Chart n) := u z • P.val (π (x+z))
  have hu : ‖u 0‖ = 3/2 := by
    simp only [u, c, add_zero, div_mul_cancel₀ _ hr]
    norm_num
  have e (z : Chart n) : ‖v z‖ = ‖u z‖ := by
    unfold v
    rw [norm_smul,P.unit,mul_one]
  have he (i : I) : AnalyticAt ℂ (fun z => u z * P.val (π (x+z)) i) 0 := by
    have hf : AnalyticAt ℂ (fun z => x+z) (0 : Chart n) := analyticAt_const.add analyticAt_id
    have hg := (ha i).comp_of_eq hf (add_zero x)
    simpa only [u, Function.comp_def, mul_assoc] using
      (analyticAt_const (v := c)).fun_mul hg
  have hv : ContinuousAt v 0 := continuousAt_pi.mpr fun i => (he i).continuousAt
  have hv₀ : ‖v 0‖ ∈ Set.Ioo (1:ℝ) 2 := by rw [e,hu]; constructor <;> norm_num
  have hn := hv.norm.eventually (isOpen_Ioo.eventually_mem hv₀)
  have hm := (Filter.eventually_all).mpr fun i => (he i).eventually_analyticAt
  refine ⟨u, ?_⟩
  filter_upwards [hn,hm] with z hz h
  rw [e] at hz
  exact ⟨hz.1.le,hz.2.le,h⟩

/-- A single compact set covers all the points of the quotient. -/
def CompactParameter (π : Chart n → T) : Prop :=
  ∃ s : Set (Chart n), IsCompact s ∧ ∀ t, ∃ x ∈ s, π x = t

structure Cover (P : Coordinates I T) (Q : Coordinates K T) (π : Chart n → T) where
  centres : Finset (Chart n)
  radius : Chart n → ℝ
  pos : ∀ x, 0 < radius x
  covers : ∀ t, ∃ x ∈ centres, ∃ z ∈ ball 0 (radius x / 2), π (x+z) = t
  left : Chart n → Chart n → ℂ
  right : Chart n → Chart n → ℂ
  bounded : ∀ x z, z ∈ ball 0 (radius x) →
    BoundedLift P π x (left x) z ∧ BoundedLift Q π x (right x) z

theorem compact_cover {Q : Coordinates K T} (hp : Holomorphic P π) (hq : Holomorphic Q π)
    (hc : CompactParameter π) : Nonempty (Cover P Q π) := by
  classical
  choose u hu using hp.bounded
  choose v hv using hq.bounded
  choose r hr hd using fun x => Metric.eventually_nhds_iff.mp ((hu x).and (hv x))
  obtain ⟨s,hs,ht⟩ := hc
  obtain ⟨S,hS⟩ := hs.elim_finite_subcover (fun x => ball x (r x / 2))
    (fun _ => isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self (by
      linarith [hr x])⟩)
  refine ⟨⟨S,r,hr,?_,u,v,fun x z hz => hd x hz⟩⟩
  intro t
  obtain ⟨y,hy,rfl⟩ := ht t
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hS hy)
  obtain ⟨hi,he⟩ := Set.mem_iUnion.mp hx
  exact ⟨x,hi,y-x,by simpa [mem_ball, dist_eq_norm] using he,by rw [add_sub_cancel]⟩

end Graph

end

end TruthMines.MixedRamification
