module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.JetEstimate

/-!
# A rank bound for holomorphic sections over a compact graph

Normalize a lift on a large ball so that the stretch of its degree d
coordinates lies between one and 2^d. On half-balls, vanishing through
order d forces the sup norm to be at most half of itself.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n d : ℕ} {ι J : Type} [Fintype ι] [Fintype J]

def jetMap (p : J → ι → Series n) (d : ℕ) :
    (ι → ℂ) →ₗ[ℂ] (J × Index n d → ℂ) where
  toFun c x := ∑ i, c i * jet (p x.1 i) d x.2
  map_add' a b := by funext x; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r a := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem kill_all (p : J → ι → Series n)
    (h : Fintype.card J * (d+1)^n < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ j, Kill (p j) d c := by
  have hn : LinearMap.ker (jetMap p d) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,index_card]
    exact h
  obtain ⟨c,hc,he⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨c,he,fun j a => congrFun (LinearMap.mem_ker.mp hc) (j,a)⟩

variable {T : Type}

/-- Chart data for an arbitrary family of sections, without requiring
the global normalized representatives to be continuous. -/
structure LocalSections (g : T → ι → ℂ) (J : Type) (n d : ℕ) where
  radius : J → ℝ
  pos : ∀ j, 0 < radius j
  base : J → Chart n → T
  covers : ∀ t, ∃ j x, x ∈ ball 0 (radius j / 2) ∧ base j x = t
  lift : J → ι → Chart n → ℂ
  analytic : ∀ j i, AnalyticOnNhd ℂ (lift j i) (ball 0 (radius j))
  stretch : ∀ j x, x ∈ ball 0 (radius j) →
    ∃ r : ℂ, 1 ≤ ‖r‖ ∧ ‖r‖ ≤ 2^d ∧ ∀ i, lift j i x = r * g (base j x) i

variable {g : T → ι → ℂ} (a : LocalSections g J n d)

omit [Fintype J] in
theorem LocalSections.stretch_sum (c : ι → ℂ) (j : J) (x : Chart n)
    (hx : x ∈ ball 0 (a.radius j)) :
    ‖∑ i, c i * g (a.base j x) i‖ ≤ ‖combine (a.lift j) c x‖ ∧
    ‖combine (a.lift j) c x‖ ≤ 2^d * ‖∑ i, c i * g (a.base j x) i‖ := by
  obtain ⟨r,hr,hp,he⟩ := a.stretch j x hx
  simp only [combine,he,mul_left_comm (c _) r,← Finset.mul_sum,norm_mul]
  exact ⟨le_mul_of_one_le_left (norm_nonneg _) hr, mul_le_mul_of_nonneg_right hp (norm_nonneg _)⟩

include a

theorem LocalSections.dependent (hb : ∀ t i, ‖g t i‖ ≤ 1)
    (h : Fintype.card J * (d+1)^n < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ t, ∑ i, c i * g t i = 0 := by
  classical
  have ha (j : J) (i : ι) : AnalyticAt ℂ (a.lift j i) 0 :=
    a.analytic j i 0 (mem_ball_self (a.pos j))
  choose p hp using ha
  obtain ⟨c,hc,hk⟩ := kill_all p h
  let f (t : T) := ‖∑ i, c i * g t i‖
  have bd : BddAbove (Set.range f) := by
    refine ⟨∑ i, ‖c i‖, ?_⟩
    rintro _ ⟨t,rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb t i)
  let M := sSup (Set.range f)
  have le (t : T) : f t ≤ M := le_csSup bd (Set.mem_range_self t)
  have bound (j : J) (x : Chart n) (hx : x ∈ ball 0 (a.radius j)) :
      ‖combine (a.lift j) c x‖ ≤ 2^d * M :=
    (a.stretch_sum c j x hx).2.trans
      (mul_le_mul_of_nonneg_left (le _) (by positivity))
  have shrunk (t : T) : f t ≤ M / 2 := by
    obtain ⟨j,x,hx,rfl⟩ := a.covers t
    have hx' := ball_subset_ball (show a.radius j/2 ≤ a.radius j by linarith [a.pos j]) hx
    apply (a.stretch_sum c j x hx').1.trans
    apply ((hk j).schwarz (hp j) (a.pos j) (fun i => (a.analytic j i).differentiableOn)
      (bound j) hx).trans
    rw [pow_succ,div_pow,one_pow]
    field_simp
    exact le_rfl
  refine ⟨c,hc, fun t => norm_le_zero_iff.mp ?_⟩
  have he : M ≤ M / 2 := csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨t⟩) (by
    rintro _ ⟨s,rfl⟩
    exact shrunk s)
  exact (le t).trans (by linarith)

end Graph

end

end TruthMines.MixedRamification
