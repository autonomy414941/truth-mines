module

public import TruthMines.DiffusionSingularity.Selectors
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

open Filter Topology

inductive Site (ι : Type) where
  | low
  | high
  | slot : ι → Site ι
  deriving DecidableEq, Fintype

open Site
variable {ι Ω : Type} [DecidableEq ι]

def side (g : ι → Bool) (i : ι) : Site ι := if g i then high else low

def eqPoint (g : ι → Bool) (ε : ℝ) : Site ι → ℝ
  | low => 1
  | high => ε⁻¹
  | slot i => if g i then ε⁻¹ else 1

/-- Sufficient local certificates for one slot. The first alternative allows
an arbitrary signed polynomial as long as the profile has a positive margin.
The second allows the profile to approach zero. -/
def SlotTest (P : Cone Ω) (δ : ℝ) (g : Bool) (x f : Ω → ℝ) : Prop :=
  (P.Safe x ∧ P.Bdd f) ∨ (g = false ∧ P.Bound x 0 (1/2) ∧
    ∃ A B, f = A - x*B ∧ P B ∧ (∀ᶠ t : ℝ in 𝓝[>] 0, P (A-C t*B)) ∧
      P (C δ - (A+x*B)))

variable {q : Ω → ℕ} {X F : Site ι → Ω → ℝ} {g : ι → Bool} {δ : ℝ}

private theorem slot_cost (hl : X low = 1) (hh : X high = 1)
    (hd : 0 < δ) (i : ι) (h : SlotTest (certificates q X) δ (g i) (X (slot i)) (F (slot i))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Hubs X (eqPoint g t) low high t →
      WithCost q X (eqPoint g t) low high (C δ) (F (slot i) • dir (side g i) (slot i)) := by
  rcases h with ⟨hx,hf⟩|⟨hg,hx,A,B,hf,hb,hs,hc⟩
  · have hu : X (side g i) = 1 := by unfold side; split <;> assumption
    filter_upwards [Hubs.cheap (a := low) (b := high) hu hx hf δ hd] with t ht
    intro ht'
    exact ht _ ht' (by cases hg : g i <;> simp [eqPoint, side, hg])
  · filter_upwards [Hubs.selector (a := low) (b := high) hx hf hb hs hc] with t ht
    intro ht'
    simpa [side,hg] using ht _ ht' (by simp [eqPoint,hg])

variable [Fintype ι]

def highRate (g : ι → Bool) (F : Site ι → Ω → ℝ) :=
  F high + ∑ i, if g i then F (slot i) else 0

def conserved (F : Site ι → Ω → ℝ) : Prop :=
  F low + F high + ∑ i, F (slot i) = 0

private theorem recover (h : conserved F) (g : ι → Bool) :
    highRate g F • dir low high +
      ∑ i, F (slot i) • dir (Ω := Ω) (side g i) (slot i) = F := by
  ext j x
  have he : F low x + F high x + ∑ i, F (slot i) x = 0 := by
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] using
      congrFun (show F low + F high + ∑ i, F (slot i) = 0 from h) x
  have hr : highRate g F x = F high x + ∑ i, if g i then F (slot i) x else 0 := by
    simp only [highRate, Pi.add_apply, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by cases g i <;> simp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.sum_apply, hr]
  cases j with
  | low =>
    have hh : (∑ i, if g i then F (slot i) x else 0) -
        (∑ i, F (slot i) x * dir (side g i) (slot i) low x) = ∑ i, F (slot i) x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by cases hgi : g i <;> simp [dir, side, hgi]
    rw [show dir (Ω := Ω) (J := Site ι) low high low x = -1 by simp [dir]]
    linarith
  | high =>
    have hh : (∑ i, if g i then F (slot i) x else 0) +
        (∑ i, F (slot i) x * dir (side g i) (slot i) high x) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by cases hgi : g i <;> simp [dir, side, hgi]
    rw [show dir (Ω := Ω) (J := Site ι) low high high x = 1 by simp [dir]]
    linarith
  | slot j =>
    rw [show dir (J := Site ι) low high (slot j) x = 0 by simp [dir], mul_zero, zero_add,
      Finset.sum_eq_single j]
    · cases hgj : g j <;> simp [dir,side,hgj]
    · intro i _ hij
      cases hgi : g i <;> simp [dir,side,hgi,hij]
    · simp

/-- From a uniform finite polynomial certificate to homogeneous
detailed-balanced mass action at every sufficiently large order. -/
theorem synthesize (hl : X low = 1) (hh : X high = 1)
    (hd : 0 < δ) (h : conserved F)
    (hb : certificates q X (highRate g F - C (Fintype.card ι * δ)))
    (hs : ∀ i, SlotTest (certificates q X) δ (g i) (X (slot i)) (F (slot i))) :
    ∃ e : Site ι → ℝ, (∀ j, 0 < e j) ∧ Can q X e F := by
  have hf := eventually_all.mpr (fun i => slot_cost (F := F) (g := g) hl hh hd i (hs i))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t,hp,ht,he⟩ := (hpos.and (hlt.and hf)).exists
  have hub : Hubs X (eqPoint g t) low high t :=
    ⟨hl,hh,rfl,mul_inv_cancel₀ hp.ne',hp,ht⟩
  refine ⟨eqPoint g t,?_,?_⟩
  · intro j
    cases j <;> simp [eqPoint,hp]
    split <;> simp [hp]
  have hc := WithCost.sum Finset.univ (fun _ => C δ)
    (fun i => F (slot i) • dir (Ω := Ω) (side g i) (slot i)) (fun i _ => he i hub)
  have heq : (∑ _i : ι, (C δ : Ω → ℝ)) = C (Fintype.card ι * δ) := by
    ext x; simp [Finset.sum_apply]
  rw [heq] at hc
  exact (show Can q X _ _ from hc.raise hub hb).eq (recover h g)

end TruthMines.DiffusionSingularity
