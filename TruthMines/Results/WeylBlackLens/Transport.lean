module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear transport up to the endpoints of a compact arc
-/

public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric
open scoped NNReal

/-- Use right derivatives so that solutions can be joined without
re-establishing two-sided differentiability at each cut. -/
structure Along (A : ℝ → E →L[ℝ] E) (a b : ℝ) (u : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc a b)
  rate : ∀ t ∈ Ico a b, HasDerivWithinAt u (A t (u t)) (Ici t) t

variable {A : ℝ → E →L[ℝ] E} {a b c : ℝ} {u v : ℝ → E}

theorem Along.join (h : Along A a b u) (g : Along A b c v)
    (hab : a ≤ b) (hbc : b ≤ c) (he : v b = u b) :
    ∃ w, Along A a c w ∧ w a = u a := by
  let w (s : ℝ) := if s < b then u s else v s
  have hw₁ : EqOn w u (Icc a b) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht'
    · simpa [w] using he
    · simp [w, ht']
  have hw₂ : EqOn w v (Icc b c) := fun t ht => ite_eq_right (not_lt.mpr ht.1)
  refine ⟨w, ⟨?_, ?_⟩, hw₁ ⟨le_rfl,hab⟩⟩
  · have hw := (h.cont.congr hw₁).union_of_isClosed (g.cont.congr hw₂)
        isClosed_Icc isClosed_Icc
    refine hw.mono fun t ht => ?_
    rcases le_total t b with ht'|ht'
    · exact Or.inl ⟨ht.1,ht'⟩
    · exact Or.inr ⟨ht',ht.2⟩
  · intro t ht
    by_cases l : t < b
    · have ht' := hw₁ ⟨ht.1,l.le⟩
      rw [ht']
      refine (h.rate t ⟨ht.1,l⟩).congr_of_eventuallyEq ?_ ht'
      filter_upwards [Ico_mem_nhdsGE l] with s hs
      exact ite_eq_left hs.2
    · have ht' := hw₂ ⟨le_of_not_gt l,ht.2.le⟩
      rw [ht']
      refine (g.rate t ⟨le_of_not_gt l,ht.2⟩).congr_of_eventuallyEq ?_ ht'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right (not_lt.mpr ((le_of_not_gt l).trans hs))

variable [CompleteSpace E]

private theorem short (hab : a ≤ b) {K : ℝ} (hK : 0 ≤ K)
    (hc : ContinuousOn A (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hl : 2*K*(b-a) ≤ 1) (x : E) : ∃ u, Along A a b u ∧ u a = x := by
  let d := ‖x‖
  have hd : 0 ≤ d := norm_nonneg _
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  have hp : IsPicardLindelof (fun t y => A t y) t₀ x ⟨d,hd⟩ 0
      ⟨2*K*d,by positivity⟩ ⟨K,hK⟩ := by
    refine ⟨fun t ht => ((A t).lipschitzWith.weaken (hn t ht)).lipschitzOnWith,
      fun y _ => hc.clm_apply continuousOn_const, ?_, ?_⟩
    · intro t ht y hy
      have hy' : ‖y-x‖ ≤ d := by simpa [mem_closedBall,dist_eq_norm] using! hy
      have hh : ‖y‖ ≤ 2*d := by
        have hv := norm_add_le (y-x) x
        rw [sub_add_cancel] at hv
        dsimp [d] at *
        linarith
      exact ((A t).le_opNorm y).trans ((mul_le_mul (hn t ht) hh
        (norm_nonneg _) hK).trans (by show K * (2*d) ≤ 2*K*d; linarith))
    · change 2*K*d*max (b-a) (a-a) ≤ d - (0:ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
      nlinarith [mul_le_mul_of_nonneg_right hl hd]
  obtain ⟨u,h₀,hu⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,⟨fun t ht => (hu t ht).continuousWithinAt,fun t ht =>
    (hu t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin ?_⟩,h₀⟩
  exact mem_of_superset (Icc_mem_nhdsGE ht.2) fun s hs => ⟨ht.1.trans hs.1,hs.2⟩

theorem solve (hab : a ≤ b) (hc : ContinuousOn A (Icc a b)) (x : E) :
    ∃ u, Along A a b u ∧ u a = x := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK' := (norm_nonneg _).trans (hK a (left_mem_Icc.mpr hab))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K*(b-a))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt
    (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) hn
  let t (i : ℕ) := a + i*((b-a)/n)
  have hi : Monotone t := fun i j h => add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg (sub_nonneg.mpr hab) hn'.le)) _
  have h₀ : t 0 = a := by simp [t]
  have h₁ : t n = b := by dsimp [t]; field_simp; ring
  suffices ∀ i ≤ n, ∃ u, Along A a (t i) u ∧ u a = x by
    simpa only [h₁] using this n le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [h₀]
    exact ⟨fun _ => x,⟨continuousOn_const,by simp⟩,rfl⟩
  | succ i ih =>
    intro h
    obtain ⟨u,hu,hx⟩ := ih (Nat.le_of_succ_le h)
    have hs : Icc (t i) (t (i+1)) ⊆ Icc a b := Icc_subset_Icc
      (h₀ ▸ hi (Nat.zero_le i)) (h₁ ▸ hi h)
    have hlen : 2*K*(t (i+1)-t i) ≤ 1 := by
      have he : t (i+1)-t i = (b-a)/n := by dsimp [t]; push_cast; ring
      rw [he, ← mul_div_assoc, div_le_iff₀ hn', one_mul]
      exact hn.le
    have hstep := hi (Nat.le_succ i)
    obtain ⟨v,hv,he⟩ := short hstep hK' (hc.mono hs) (fun s h' => hK s (hs h')) hlen (u (t i))
    obtain ⟨w,hw,he'⟩ := hu.join hv (h₀ ▸ hi (Nat.zero_le i)) hstep he
    exact ⟨w,hw,he'.trans hx⟩

end Flow

/-! ## Gronwall control of residuals on the compact angular interval -/

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} {l : Filter ι} {T : ℝ}

theorem overCompact {s : Set ℝ} (hs : IsCompact s) (p : ι → ℝ → Prop)
    (h : ∀ t ∈ s, ∀ᶠ q in l ×ˢ 𝓝[s] t, p q.1 q.2) :
    ∀ᶠ i in l, ∀ t ∈ s, p i t := by
  apply hs.induction_on (p := fun u => ∀ᶠ i in l, ∀ t ∈ u, p i t)
  · simp
  · intro u v huv hv
    exact hv.mono fun _ hi t ht => hi t (huv ht)
  · intro u v hu hv
    filter_upwards [hu,hv] with i hi hj t ht
    exact ht.elim (hi t) (hj t)
  · intro t ht
    obtain ⟨a,ha,b,hb,hp⟩ := eventually_prod_iff.mp (h t ht)
    exact ⟨{t | b t},hb,ha.mono (fun _ hi _ hj => hp hi hj)⟩

theorem eval_limit {f : ι → E →L[ℝ] E} {g : ι → E} {A : E →L[ℝ] E} {x : E}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (A x)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

omit [NormedSpace ℝ E] in
/-- A joint limit on each compact arc suffices for a single bound. -/
theorem bound {A : ι → ℝ → E} {B : ℝ → E}
    (hb : ContinuousOn B (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T,
      Tendsto (fun q : ι × ℝ => A q.1 q.2) (l ×ˢ 𝓝[Icc 0 T] t) (𝓝 (B t))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖A i t‖ ≤ K := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine ⟨|C|+1,by positivity,overCompact isCompact_Icc _ ?_⟩
  intro t ht
  exact ((ha t ht).norm.eventually (gt_mem_nhds
    (((hC _ ht).trans (le_abs_self _)).trans_lt (lt_add_one _)))).mono fun _ hh => le_of_lt hh

theorem residual {u e : ι → ℝ → E} {A : ι → ℝ → E →L[ℝ] E}
    {K : ℝ} (hK : 0 < K) (hT : 0 ≤ T)
    (hc : ∀ᶠ i in l, ContinuousOn (u i) (Icc 0 T))
    (hu : ∀ᶠ i in l, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (u i) (A i t (u i t) + e i t) (Ici t) t)
    (hi : Tendsto (fun i => u i 0) l (𝓝 0))
    (hn : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖A i t‖ ≤ K)
    (he : ∀ t ∈ Icc 0 T, Tendsto (fun q : ι × ℝ => e q.1 q.2)
      (l ×ˢ 𝓝[Icc 0 T] t) (𝓝 0)) :
    Tendsto (fun i => u i T) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have small : Tendsto (fun δ => gronwallBound δ K δ (T-0)) (𝓝[>] 0) (𝓝 0) := by
    simp only [gronwallBound, hK.ne', ↓reduceIte]
    have hh : ContinuousAt (fun δ : ℝ => δ * Real.exp (K*(T-0)) +
        δ / K * (Real.exp (K*(T-0)) - 1)) 0 := by fun_prop
    simpa using hh.continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨δ, hδ,hδ'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (small.eventually (gt_mem_nhds hε))).exists
  have hs : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖e i t‖ ≤ δ := by
    refine overCompact isCompact_Icc _ fun t ht => ?_
    exact ((he t ht).norm.eventually (gt_mem_nhds (by simpa using! (show 0 < δ from hδ)))).mono
      fun _ h => le_of_lt h
  filter_upwards [hc,hu,hn,hs,hi.norm.eventually
    (gt_mem_nhds (by simpa using! (show 0 < δ from hδ)))] with i h₁ h₂ h₃ h₄ h₅
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_le_gronwallBound_of_norm_deriv_right_le h₁ h₂
    (le_of_lt h₅) ?_ T (right_mem_Icc.mpr hT)) hδ'
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le⟩
  exact (norm_add_le _ _).trans (add_le_add
    (((A i t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₃ t ht') (norm_nonneg _)))
    (h₄ t ht'))

theorem stability {u : ι → ℝ → E} {v : ℝ → E}
    {A : ι → ℝ → E →L[ℝ] E} {B : ℝ → E →L[ℝ] E}
    (hT : 0 ≤ T) (hb : ContinuousOn B (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, Tendsto (fun q : ι × ℝ => A q.1 q.2)
      (l ×ˢ 𝓝[Icc 0 T] t) (𝓝 (B t)))
    (hu : ∀ᶠ i in l, Along (A i) 0 T (u i)) (hv : Along B 0 T v)
    (hi : Tendsto (fun i => u i 0) l (𝓝 (v 0))) :
    Tendsto (fun i => u i T) l (𝓝 (v T)) := by
  obtain ⟨K,hK,hn⟩ := bound hb ha
  suffices h : Tendsto (fun i => u i T - v T) l (𝓝 0) by
    simpa using h.add_const (v T)
  refine residual (u := fun i t => u i t - v t) (e := fun i t => (A i t - B t) (v t))
    hK hT (hu.mono fun _ h => h.cont.sub hv.cont) ?_ ?_ hn ?_
  · filter_upwards [hu] with i h t ht
    have hd := (h.rate t ht).sub (hv.rate t ht)
    simp only [map_sub,sub_apply,sub_add_sub_cancel]
    exact hd
  · simpa using hi.sub_const (v 0)
  · intro t ht
    simpa using eval_limit ((ha t ht).sub ((hb t ht).tendsto.comp tendsto_snd))
      ((hv.cont t ht).tendsto.comp tendsto_snd)

end Flow

end

end TruthMines.Results.WeylBlackLens
