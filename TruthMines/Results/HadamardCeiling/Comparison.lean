module

public import TruthMines.Results.HadamardCeiling.Rectangles
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
The complete-space hypothesis is needed only for metric projection.
We derive the two contraction facts used below directly from CN.
-/

open Filter Topology
variable {X : Type} [MetricSpace X] (hX : CN X)

def CN.mid (a b : X) : X := (hX a b).choose

theorem CN.bound (a b x : X) :
    dist x (hX.mid a b) ^ 2 ≤
      (dist x a ^ 2 + dist x b ^ 2) / 2 - dist a b ^ 2 / 4 :=
  (hX a b).choose_spec x

theorem CN.fst (a b : X) : dist a (hX.mid a b) ^ 2 = dist a b ^ 2 / 4 ∧
    dist b (hX.mid a b) ^ 2 = dist a b ^ 2 / 4 := by
  have h := hX.bound a b a
  have k := hX.bound a b b
  have t := dist_triangle a (hX.mid a b) b
  rw [dist_comm (hX.mid a b)] at t
  rw [dist_self] at h
  rw [dist_self, dist_comm b a] at k
  have p := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 t
  have q := sq_nonneg (dist a (hX.mid a b) - dist b (hX.mid a b))
  constructor <;> linarith

theorem CN.symm (a b : X) : hX.mid a b = hX.mid b a := by
  apply dist_eq_zero.mp
  have p := hX.bound b a (hX.mid a b)
  rw [dist_comm _ b, dist_comm _ a, dist_comm b a, (hX.fst a b).1, (hX.fst a b).2] at p
  exact le_antisymm (le_of_sq_le_sq (by linarith) le_rfl) dist_nonneg

theorem CN.idem (a : X) : hX.mid a a = a := by
  have p := (hX.fst a a).1
  rw [dist_self] at p
  exact (dist_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by linarith) le_rfl) dist_nonneg :
    dist a (hX.mid a a) = 0)).symm

theorem CN.share (a b c : X) : dist (hX.mid a b) (hX.mid a c) ≤ dist b c / 2 := by
  have p := hX.bound a c (hX.mid a b)
  rw [dist_comm _ a, dist_comm _ c, (hX.fst a b).1] at p
  have q := hX.bound a b c
  rw [dist_comm c a, dist_comm c b] at q
  exact le_of_sq_le_sq (by linarith) (by positivity)

theorem CN.contract (a b c d : X) :
    dist (hX.mid a b) (hX.mid c d) ≤ (dist a c + dist b d) / 2 := by
  refine (dist_triangle _ (hX.mid a d) _).trans ?_
  have t := hX.share d a c
  rw [hX.symm d a, hX.symm d c] at t
  linarith [hX.share a b d]

include hX in
theorem CN.quad : Quadrilateral X := by
  intro a b c d
  have p := hX.bound a c b
  have q := hX.bound a c d
  rw [dist_comm b a] at p
  rw [dist_comm d c] at q
  have t := dist_triangle b (hX.mid a c) d
  rw [dist_comm (hX.mid a c) d] at t
  have r := (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 t
  linarith [sq_nonneg (dist b (hX.mid a c) - dist d (hX.mid a c))]

variable {R : ℝ} (hR : 0 ≤ R) (o : X)

include hR in
theorem CN.inBall {a b : X} (ha : dist a o ≤ R) (hb : dist b o ≤ R) :
    dist (hX.mid a b) o ≤ R := by
  have p := hX.bound a b o
  rw [dist_comm o a, dist_comm o b, dist_comm o _] at p
  exact le_of_sq_le_sq (by linarith [(sq_le_sq₀ dist_nonneg hR).2 ha,
    (sq_le_sq₀ dist_nonneg hR).2 hb, sq_nonneg (dist a b)]) hR

include hX hR in
theorem CN.nearest [CompleteSpace X] (x : X) :
    ∃ p : X, dist p o ≤ R ∧ ∀ y : X, dist y o ≤ R → dist x p ^ 2 ≤ dist x y ^ 2 := by
  let S : Set ℝ := {v | ∃ y, dist y o ≤ R ∧ dist x y ^ 2 = v}
  have hS : S.Nonempty := ⟨_, o, by simpa, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro v ⟨y, -, rfl⟩
    exact sq_nonneg _
  have lower (y : X) (hy : dist y o ≤ R) : sInf S ≤ dist x y ^ 2 :=
    csInf_le hb ⟨y, hy, rfl⟩
  obtain ⟨d, hmono, hlim, hd⟩ := exists_seq_tendsto_sInf hS hb
  change ∀ i, ∃ y : X, dist y o ≤ R ∧ dist x y ^ 2 = d i at hd
  choose f hf he using hd
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds
      (show sInf S < sInf S + ε ^ 2 / 4 by nlinarith))).exists
    use N
    intro m hm n hn
    have h := lower _ (hX.inBall hR o (hf m) (hf n))
    have p := hX.bound (f m) (f n) x
    rw [he, he] at p
    by_contra! hj
    linarith [(sq_le_sq₀ hε.le dist_nonneg).2 hj, hmono hm, hmono hn]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p, le_of_tendsto' (hp.dist tendsto_const_nhds) hf, ?_⟩
  have hst : Tendsto d atTop (𝓝 (dist x p ^ 2)) := by
    have t := ((tendsto_const_nhds (x := x)).dist hp).pow 2
    simpa only [he] using t
  rw [tendsto_nhds_unique hst hlim]
  exact lower

include hX hR in
private theorem CN.pythagoras {x p : X} (hp : dist p o ≤ R)
    (hm : ∀ y, dist y o ≤ R → dist x p ^ 2 ≤ dist x y ^ 2) :
    ∀ y, dist y o ≤ R → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  let S : Set ℝ := {c | c ≤ 1 ∧ ∀ y, dist y o ≤ R →
                           dist x p ^ 2 + c * dist p y ^ 2 ≤ dist x y ^ 2}
  have h0 : S.Nonempty := ⟨0, by norm_num, fun y hy => by simpa using hm y hy⟩
  have hb : BddAbove S := ⟨1, fun _ h => h.1⟩
  have hstep (c : ℝ) (hc : c ∈ S) : (c+1)/2 ∈ S := by
    refine ⟨by linarith [hc.1], ?_⟩
    intro y hy
    have h := hc.2 _ (hX.inBall hR o hp hy)
    rw [(hX.fst p y).1] at h
    linarith [hX.bound p y x]
  have hsup : 1 ≤ sSup S := by
    have t : sSup S ≤ 2 * sSup S - 1 :=
      csSup_le h0 fun c hc => by linarith [le_csSup hb (hstep c hc)]
    linarith
  intro y hy
  by_cases h : dist p y = 0
  · simpa [h] using hm y hy
  have hd := sq_pos_of_ne_zero h
  have hu : sSup S ≤ (dist x y ^ 2 - dist x p ^ 2) / dist p y ^ 2 :=
    csSup_le h0 fun c hc => (le_div_iff₀ hd).2 (by linarith [hc.2 y hy])
  linarith [(le_div_iff₀ hd).1 (hsup.trans hu)]

include hX hR in
theorem CN.projection [CompleteSpace X] :
    ∃ P : X → X, (∀ x, dist (P x) o ≤ R) ∧
      (∀ x, dist x (P x) ≤ dist x o) ∧ (∀ x, dist x o ≤ R → dist x (P x) = 0) ∧
      ∀ x y, dist (P x) (P y) ≤ dist x y := by
  choose P hP hm using hX.nearest hR o
  refine ⟨P, hP, fun x => le_of_sq_le_sq (hm x o (by simpa)) dist_nonneg, ?_, ?_⟩
  · intro x hx
    refine le_antisymm (le_of_sq_le_sq ?_ le_rfl) dist_nonneg
    simpa using hm x x hx
  intro x y
  have h := hX.pythagoras hR o (hP x) (hm x) _ (hP y)
  have k := hX.pythagoras hR o (hP y) (hm y) _ (hP x)
  rw [dist_comm (P y) (P x)] at k
  have t := hX.quad x (P x) (P y) y
  rw [dist_comm (P x) y, dist_comm (P y) y, dist_comm y x] at t
  exact le_of_sq_le_sq (by linarith) dist_nonneg
end TruthMines.Results.HadamardCeiling
