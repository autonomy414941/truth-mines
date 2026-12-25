module

public import TruthMines.Results.DiffusionSingularity.Approximate
public import TruthMines.Results.DiffusionSingularity.Certificates
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Filter Topology
variable {Ω : Type}

namespace Cone
variable {P : Cone Ω} {x y : Ω → ℝ}

theorem Safe.small (hx : P.Safe x) (hy : P.Bdd y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, P.Safe (x - C t*y) := by
  obtain ⟨δ,hδ,he⟩ := hx.perturb hy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t ht ht'
  exact he t (le_of_lt ht) (le_of_lt ht')

/-- Normalize two biased opposite steps with certified polynomial weights.
The sum of their costs is bounded by six regardless of the interval for X. -/
private lemma couple {u v : Ω → ℝ} {ε c s : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (huv : u + C ε * v = C c) (hgap : P (u - C ε * v)) (hv : P.Safe v)
    (hs : -1 ≤ s) (hs' : s ≤ 1) :
    ∃ p r : Ω → ℝ, P p ∧ P r ∧ p*u - r*v = C s ∧ P (C 6 - (p*u + r*v)) := by
  obtain ⟨t,ht,ht₁,ht₂⟩ := hv.reciprocal
  have he := P.scale hε hv.pos
  have hu : P u := P.of_eq (P.add hgap he) (by ring)
  have hc' : P (C c - u) := P.of_eq he (by rw [← huv]; ring)
  have htu : P (t*u - C ε) := P.of_eq
    (P.add (P.mul ht hgap) (P.scale hε ht₁)) (by rw [c_one]; ring)
  have h₁ : P (t*v + C s) := P.of_eq (P.lower ht₁ (show -s ≤ 1 by linarith)) (by rw [c_neg]; ring)
  have h₂ : P (t*u - C (s*ε)) := P.lower htu (mul_le_of_le_one_left hε hs')
  let p := C c⁻¹ * (t*v + C s)
  let r := C c⁻¹ * (t*u - C (s*ε))
  refine ⟨p,r,P.scale (inv_pos.mpr hc).le h₁,P.scale (inv_pos.mpr hc).le h₂,?_,?_⟩
  · have hh : C c⁻¹ * C c = (1 : Ω → ℝ) := by rw [← c_mul, inv_mul_cancel₀ hc.ne', c_one]
    calc
      _ = C c⁻¹ * (u+C ε*v) * C s := by unfold p r; rw [c_mul s]; ring
      _ = _ := by rw [huv,hh,one_mul]
  · have hpos : P (C (6*c) - ((t*v+C s)*u + (t*u-C (s*ε))*v)) := by
      have ha := P.add (P.mul ht₂ hu) (P.scale (show 0 ≤ 1-s by linarith) hu)
      have hb := P.add (P.mul ht₂ hu) (P.scale (show 0 ≤ 1+s by linarith) he)
      apply P.of_ring (P.add (P.add ha hb) (P.add (P.scale (by norm_num : (0:ℝ) ≤ 5) hc') hu))
      intro i
      have heq : u i + ε * v i = c := congrFun huv i
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, c_apply]
      rw [← heq]
      ring
    apply P.of_ring (P.scale (inv_pos.mpr hc).le hpos)
    intro i
    unfold p r
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, c_apply]
    field_simp

theorem Safe.weights (hx : P.Safe x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      ∃ p r : Ω → ℝ, P p ∧ P r ∧
        p*(1-C ε*x) - r*(x-C ε) = C s ∧
        P (C 6 - (p*(1-C ε*x) + r*(x-C ε))) := by
  have h₁ : P.Safe 1 := (P.bound_self 1).safe zero_lt_one
  filter_upwards [hx.small P.bdd_one, h₁.small ((P.bdd_const 2).mul hx.bdd),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with ε hv hgap hε he
  rw [mul_one] at hv
  change 0 < ε at hε
  change ε < 1/2 at he
  intro s hs hs'
  refine couple (c := 1-ε*ε) (by nlinarith) hε.le ?_ ?_ hv hs hs'
  · ext i; simp; ring
  · exact P.of_ring (P.add hgap.pos (P.const (show 0 ≤ ε*ε by positivity))) fun i => by simp; ring

end Cone

end TruthMines.Results.DiffusionSingularity
