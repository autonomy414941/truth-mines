module

public import TruthMines.Results.HyperDeck.Aggregate

/-!
# Polynomial degree as an invariant of the frequency induction

Each rank pays for one geometric approximation and one new position,
or a single evaluation of an admissible letter statistic. Products may
reuse the same index on arbitrarily many axes.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {n K D R r s : ℕ} {a b L δ : ℝ} {z : ℂ}
open AverageTrace
variable {ι : Type} {P Q : MarkOn ι} {ρ : (Mask → ι) → Prop}

/-- The extra requirement is needed only at apertures for which we
have a uniform approximation to every admissible geometric weight. -/
def Match (ρ : (Mask → ι) → Prop) (n K D : ℕ) (L a δ : ℝ) (r : ℕ) (P : MarkOn ι) :=
  (∀ c, State a δ r (P c)) ∧ (Guide n K L δ →
    ∃ Q, Thin ρ (D*r) Q ∧ Tracks n L r P Q)

namespace Match

lemma widen (h : Match ρ n K D L a δ r P) (ha : 0 ≤ b) (hb : b ≤ a)
    (hδ : 0 ≤ δ) (hr : r ≤ R) : Match ρ n K D L b δ R P := by
  refine ⟨fun x => (h.1 x).weaken ha hb hδ hr,fun hg => ?_⟩
  obtain ⟨Q,hQ,hp⟩ := h.2 hg
  exact ⟨Q,fun _ _ hx hu => (hQ _ _ hx hu).widen (Nat.mul_le_mul_left D hr),
    fun _ _ ht => (hp _ _ ht).raise hr⟩

lemma mul (h : Match ρ n K D L a δ r P) (h' : Match ρ n K D L a δ s Q)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Match ρ n K D L a δ (r+s) (fun u x => P u x*Q u x) := by
  refine ⟨fun x => (h.1 x).mul (h'.1 x) ha hδ,fun hg => ?_⟩
  obtain ⟨U,hu,hp⟩ := h.2 hg
  obtain ⟨V,hv,hq⟩ := h'.2 hg
  rw [Nat.mul_add]
  refine ⟨fun u x => U u x*V u x,
    fun _ _ hx ht => (hu _ _ hx ht).mul (hv _ _ hx ht),fun c x hx => ?_⟩
  rw [pow_add]
  exact (hp c x hx).mul (hq c x hx)

lemma reflect (h : Match ρ n K D L a δ r P) : Match ρ n K D L a δ r (reflected P) := by
  refine ⟨fun x => (h.1 x).conjugate,fun hg => ?_⟩
  obtain ⟨Q,hQ,hp⟩ := h.2 hg
  exact ⟨reflected Q,fun _ _ hx ht => (hQ _ _ hx ht).reflect,fun c x hx => (hp c x hx).reflect⟩

variable [Inhabited ι]

lemma history (h : Match ρ n K D L a δ r P) (hk : K+1 ≤ D)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hz : Disk a δ 1 z) (flag : Bool) :
    Match ρ n K D L a δ (r+1)
      (fun u x => (1/2)*past P z x + (if flag then 1/2 else 0)*P u x) := by
  have hc : ‖(1/2:ℂ)‖ + ‖(if flag then 1/2 else 0:ℂ)‖ ≤ 1 := by split <;> norm_num
  refine ⟨fun c => State.mix (state_past h.1 ha hδ hz)
    ((h.1 c).weaken ha le_rfl hδ (Nat.le_succ _)) hc,fun hg => ?_⟩
  obtain ⟨Q,hQ,hp⟩ := h.2 hg
  obtain ⟨g,hw⟩ := hg.weights (hz.weaken le_rfl ha hδ le_rfl)
  let W (i j : ℕ) := g (j-i)
  refine ⟨fun u x => (1/2)*aggregate W Q x + (if flag then 1/2 else 0)*Q u x,
    fun X U hx hu => ?_,fun c x hx => ?_⟩
  · rw [Nat.mul_succ]
    exact (Low.scale _ ((aggregate_low hQ (light_after hw) hu).widen (by omega))).add
      (Low.scale _ ((hQ X U hx hu).widen (by omega)))
  exact (past_near hp hw (hz.unit ha) hg.nonnegative hx).mix
    ((hp c x hx).raise (Nat.le_succ r)) hc

end Match

@[instance_reducible] def degreeMarks [Inhabited ι] (ρ : (Mask → ι) → Prop) (n : ℕ)
    (L : ℝ) (hk : K+1 ≤ D) : Marks ι where
  accept := Match ρ n K D L
  state h := h.1
  one a δ := by
    refine ⟨fun _ => .scalar norm_one.le,fun _ =>
      ⟨fun _ _ => 1,fun _ _ _ _ => Low.const _,fun _ _ _ => ?_⟩⟩
    exact Near.exact_value (by simp) _ _
  weaken h := h.widen
  mul h h' := h.mul h'
  reflect h := h.reflect
  history h := h.history hk

end

end TruthMines.Results.HyperDeck
