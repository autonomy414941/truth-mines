/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TruthMines.Core.Analysis.ODE.SmoothFlow

/-!
# Smooth autonomous flows on compact and invariant domains

Uniform local flows near a compact set and their complete extension
on an open invariant subset of a compact set. These constructions
reuse the Core smooth local flow and uniqueness APIs.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function Metric Set
open scoped ContDiff NNReal Pointwise Real Topology

namespace TruthMines.Core.Analysis.ODE

/-- Autonomous specialization of the existing uniqueness theorem for
nonautonomous integral curves on an open interval. -/
theorem ode_solution_unique_on_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω_E : Set E} (hOpen : IsOpen Ω_E) {F : E → E} (hF : ContDiffOn ℝ 1 F Ω_E)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ∀ t ∈ Ioo a b, γ₁ t ∈ Ω_E ∧ HasDerivAt γ₁ (F (γ₁ t)) t)
    (hγ₂ : ∀ t ∈ Ioo a b, γ₂ t ∈ Ω_E ∧ HasDerivAt γ₂ (F (γ₂ t)) t)
    (h0 : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  have hv : ContDiffOn ℝ 1 (fun q : ℝ × E => F q.2)
      ((Set.univ : Set ℝ) ×ˢ Ω_E) :=
    hF.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  exact eqOn_of_hasDerivAt_Ioo (isOpen_univ.prod hOpen) hv ht₀
    (fun t ht => ⟨(hγ₁ t ht).2, trivial, (hγ₁ t ht).1⟩)
    (fun t ht => ⟨(hγ₂ t ht).2, trivial, (hγ₂ t ht).1⟩) h0

/-- **Uniform `C^∞` Local ODE Flow on an Open Neighborhood of Any Compact Set `K ⊆ Ω_E`**:
Given an open set `Ω_E ⊆ E`, a compact subset `K ⊆ Ω_E`, and a `C^∞` vector field `F` on `Ω_E`,
there exist `ε > 0`, an open neighborhood `W` (`K ⊆ W ⊆ Ω_E`), and a smooth local flow
`Φ : ℝ → E → E` on `Ioo (-ε) ε ×ˢ W` satisfying `(d/dt) Φ(t, x) = F(Φ(t, x))`, `Φ(0, x) = x`,
and the autonomous local group law `Φ (t + s) x = Φ t (Φ s x)`. -/
theorem exists_contDiffOn_ode_flow_on_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω_E K : Set E} (hOpen : IsOpen Ω_E) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω_E)
    {F : E → E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω_E) :
    ∃ (ε : ℝ) (W : Set E) (Φ : ℝ → E → E),
      0 < ε ∧
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω_E ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (Ioo (-ε) ε ×ˢ W) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, Φ t x ∈ Ω_E) ∧
      (∀ x ∈ W, Φ 0 x = x) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      (∀ t s : ℝ, ∀ x ∈ W,
        s ∈ Ioo (-ε) ε → t ∈ Ioo (-ε) ε → t + s ∈ Ioo (-ε) ε → Φ s x ∈ W →
        Φ (t + s) x = Φ t (Φ s x)) := by
  classical
  have hF1 : ContDiffOn ℝ 1 F Ω_E := hF.of_le (by simp)
  by_cases hKne : K.Nonempty
  · have hpoint : ∀ x : K,
        ∃ (ε δ : ℝ) (ϕ : ℝ → E → E),
          0 < ε ∧ 0 < δ ∧ ball (x : E) δ ⊆ Ω_E ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ϕ) (Ioo (-ε) ε ×ˢ ball (x : E) δ) ∧
          (∀ t ∈ Ioo (-ε) ε, ∀ y ∈ ball (x : E) δ, ϕ t y ∈ Ω_E) ∧
          (∀ y ∈ ball (x : E) δ, ϕ 0 y = y) ∧
          (∀ t ∈ Ioo (-ε) ε, ∀ y ∈ ball (x : E) δ, HasDerivAt (fun s => ϕ s y) (F (ϕ t y)) t) :=
      fun x => by
        obtain ⟨φ, ε, δ, hε, hδ, hball, hmem, hzero, hderiv, _, _, hsmooth⟩ :=
          exists_autonomous_smooth_flow (n := (⊤ : ℕ∞)) (by simp) (by simp)
            hOpen hF (hK_sub x.2)
        exact ⟨ε, δ, φ, hε, hδ, hball, hsmooth,
          fun t ht y hy => hmem ht hy, fun y hy => hzero hy,
          fun t ht y hy => hderiv ht hy⟩
    choose ε_f δ_f ϕ_f hε_pos hδ_pos hball_sub hϕ_sm hϕ_mem hϕ_zero hϕ_ode using hpoint
    have hcover : K ⊆ ⋃ i : K, ball (i : E) (δ_f i) := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
    rcases hK_comp.elim_finite_subcover (fun i : K => ball (i : E) (δ_f i))
      (fun _ => isOpen_ball) hcover with ⟨F_idx, hF_cover⟩
    rcases hKne with ⟨x_k, hx_k⟩
    rcases mem_iUnion₂.mp (hF_cover hx_k) with ⟨i₀, hi₀_F, _⟩
    have hF_ne : F_idx.Nonempty := ⟨i₀, hi₀_F⟩
    let ε : ℝ := F_idx.inf' hF_ne ε_f
    have hε : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun i _ => hε_pos i
    have hε_le : ∀ i ∈ F_idx, ε ≤ ε_f i := fun i hi => Finset.inf'_le ε_f hi
    let W : Set E := ⋃ i ∈ F_idx, ball (i : E) (δ_f i)
    have hOpenW : IsOpen W := isOpen_biUnion fun _ _ => isOpen_ball
    have hW_sub : W ⊆ Ω_E := iUnion₂_subset fun i _ => hball_sub i
    let Φ : ℝ → E → E := fun t y =>
      if hy : ∃ i ∈ F_idx, y ∈ ball (i : E) (δ_f i) then
        ϕ_f (Classical.choose hy) t y
      else y
    -- On each member ball (i, δ_f i) (i ∈ F_idx), Φ agrees identically with ϕ_f i on Ioo (-ε) ε
    have hΦ_agrees : ∀ i ∈ F_idx, ∀ t ∈ Ioo (-ε) ε, ∀ y ∈ ball (i : E) (δ_f i),
        Φ t y = ϕ_f i t y := by
      intro i hi t ht y hy_i
      have hex : ∃ j ∈ F_idx, y ∈ ball (j : E) (δ_f j) := ⟨i, hi, hy_i⟩
      dsimp [Φ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      let j := Classical.choose hex
      rcases Classical.choose_spec hex with ⟨hj_F, hy_j⟩
      have hsub_i : Ioo (-ε) ε ⊆ Ioo (-ε_f i) (ε_f i) := fun τ hτ =>
        ⟨by linarith [hτ.1, hε_le i hi], by linarith [hτ.2, hε_le i hi]⟩
      have hsub_j : Ioo (-ε) ε ⊆ Ioo (-ε_f j) (ε_f j) := fun τ hτ =>
        ⟨by linarith [hτ.1, hε_le j hj_F], by linarith [hτ.2, hε_le j hj_F]⟩
      have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
      exact ode_solution_unique_on_Ioo hOpen hF1 h0_mem
        (fun τ hτ => ⟨hϕ_mem j τ (hsub_j hτ) y hy_j, hϕ_ode j τ (hsub_j hτ) y hy_j⟩)
        (fun τ hτ => ⟨hϕ_mem i τ (hsub_i hτ) y hy_i, hϕ_ode i τ (hsub_i hτ) y hy_i⟩)
        ((hϕ_zero j y hy_j).trans (hϕ_zero i y hy_i).symm)
        ht
    have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (Ioo (-ε) ε ×ˢ W) := by
      intro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
      rcases mem_iUnion₂.mp hy₀ with ⟨i, hi, hy₀_i⟩
      let U_i : Set (ℝ × E) := Ioo (-ε) ε ×ˢ ball (i : E) (δ_f i)
      have hOpen_Ui : IsOpen U_i := isOpen_Ioo.prod isOpen_ball
      have hp_Ui : (t₀, y₀) ∈ U_i := ⟨ht₀, hy₀_i⟩
      have hsub_Ui : U_i ⊆ Ioo (-ε_f i) (ε_f i) ×ˢ ball (i : E) (δ_f i) := fun ⟨τ, y⟩ ⟨hτ, hy⟩ =>
        ⟨⟨by linarith [hτ.1, hε_le i hi], by linarith [hτ.2, hε_le i hi]⟩, hy⟩
      have hϕi_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (ϕ_f i)) (t₀, y₀) :=
        ((hϕ_sm i).mono hsub_Ui).contDiffAt (hOpen_Ui.mem_nhds hp_Ui)
      have hev : Function.uncurry Φ =ᶠ[𝓝 (t₀, y₀)] Function.uncurry (ϕ_f i) := by
        filter_upwards [hOpen_Ui.mem_nhds hp_Ui] with ⟨τ, y⟩ ⟨hτ, hy⟩
        exact hΦ_agrees i hi τ hτ y hy
      exact (hϕi_at.congr_of_eventuallyEq hev).contDiffWithinAt
    have hΦ_mem : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, Φ t x ∈ Ω_E := by
      intro t ht x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx_i⟩
      rw [hΦ_agrees i hi t ht x hx_i]
      exact hϕ_mem i t ⟨by linarith [ht.1, hε_le i hi], by linarith [ht.2, hε_le i hi]⟩ x hx_i
    have hΦ_zero : ∀ x ∈ W, Φ 0 x = x := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx_i⟩
      rw [hΦ_agrees i hi 0 ⟨by linarith, hε⟩ x hx_i]
      exact hϕ_zero i x hx_i
    have hΦ_ode : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ W, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t := by
      intro t ht x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hx_i⟩
      have hev : (fun s => Φ s x) =ᶠ[𝓝 t] (fun s => ϕ_f i s x) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hΦ_agrees i hi s hs x hx_i
      rw [hΦ_agrees i hi t ht x hx_i]
      exact (hϕ_ode i t ⟨by linarith [ht.1, hε_le i hi], by linarith [ht.2, hε_le i hi]⟩ x hx_i)
        |>.congr_of_eventuallyEq hev
    refine ⟨ε, W, Φ, hε, hOpenW, hF_cover, hW_sub, hΦ_sm, hΦ_mem, hΦ_zero, hΦ_ode, ?_⟩
    intro t s x hx hs ht hts hΦsx
    let a : ℝ := max (-ε) (-ε - s)
    let b : ℝ := min ε (ε - s)
    have h0_ab : (0 : ℝ) ∈ Ioo a b := by
      refine ⟨max_lt (by linarith) (by linarith [hs.1]), lt_min hε (by linarith [hs.2])⟩
    have ht_ab : t ∈ Ioo a b := by
      refine ⟨max_lt ht.1 (by linarith [hts.1]), lt_min ht.2 (by linarith [hts.2])⟩
    have h_eq := ode_solution_unique_on_Ioo hOpen hF1 h0_ab
      (γ₁ := fun τ => Φ (τ + s) x) (γ₂ := fun τ => Φ τ (Φ s x))
      (fun τ hτ => by
        have hτs : τ + s ∈ Ioo (-ε) ε :=
          ⟨by linarith [(max_lt_iff.mp hτ.1).2], by linarith [(lt_min_iff.mp hτ.2).2]⟩
        refine ⟨hΦ_mem (τ + s) hτs x hx, ?_⟩
        have hc := (hΦ_ode (τ + s) hτs x hx).scomp τ ((hasDerivAt_id τ).add_const s)
        rw [one_smul] at hc
        exact hc)
      (fun τ hτ => by
        have hτ_in : τ ∈ Ioo (-ε) ε :=
          ⟨(max_lt_iff.mp hτ.1).1, (lt_min_iff.mp hτ.2).1⟩
        exact ⟨hΦ_mem τ hτ_in (Φ s x) hΦsx, hΦ_ode τ hτ_in (Φ s x) hΦsx⟩)
      (by rw [zero_add, hΦ_zero (Φ s x) hΦsx])
    exact h_eq ht_ab
  · have hK_eq : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst hK_eq
    refine ⟨1, ∅, fun _ x => x, zero_lt_one, isOpen_empty, Subset.rfl, empty_subset _,
      fun _ hp => False.elim hp.2, fun _ _ _ hx => False.elim hx,
      fun _ hx => False.elim hx, fun _ _ _ hx => False.elim hx,
      fun _ _ _ hx => False.elim hx⟩

/-- **Complete Global `C^∞` ODE Flow on an Open Invariant Set Inside a Compact Set**:
If `U_inv ⊆ K ⊆ Ω_E` (`IsOpen U_inv`, `IsCompact K`) and every local trajectory starting in `U_inv`
stays inside `U_inv` (for instance, an open spherical shell `{r₁ < ‖x‖ < r₂}` for a vector field
satisfying `⟨x, F x⟩ = 0`), then `F` generates a complete global `C^∞` flow `Φ : ℝ → E → E` on
`univ ×ˢ U_inv` satisfying `Φ(0, x) = x`, `(d/dt) Φ(t, x) = F(Φ(t, x))`, `Φ(t, x) ∈ U_inv`, and
the global group law `Φ (t + s) x = Φ t (Φ s x)` for all `t, s ∈ ℝ` and `x ∈ U_inv`. -/
theorem exists_global_contDiffOn_ode_flow_on_open_invariant {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω_E K U_inv : Set E} (hOpen : IsOpen Ω_E) (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω_E)
    (hOpen_U : IsOpen U_inv) (hU_sub_K : U_inv ⊆ K)
    {F : E → E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω_E)
    (hInv : ∀ {a b : ℝ} {γ : ℝ → E}, (0 : ℝ) ∈ Ioo a b → γ 0 ∈ U_inv →
      (∀ t ∈ Ioo a b, γ t ∈ Ω_E ∧ HasDerivAt γ (F (γ t)) t) →
      ∀ t ∈ Ioo a b, γ t ∈ U_inv) :
    ∃ Φ : ℝ → E → E,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U_inv) ∧
      (∀ t : ℝ, ∀ x ∈ U_inv, Φ t x ∈ U_inv) ∧
      (∀ x ∈ U_inv, Φ 0 x = x) ∧
      (∀ t : ℝ, ∀ x ∈ U_inv, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t) ∧
      (∀ t s : ℝ, ∀ x ∈ U_inv, Φ (t + s) x = Φ t (Φ s x)) := by
  have hF1 : ContDiffOn ℝ 1 F Ω_E := hF.of_le (by simp)
  rcases exists_contDiffOn_ode_flow_on_compact hOpen hK_comp hK_sub hF with
    ⟨ε, W, Φ_loc, hε, _, hK_W, hW_Ω, hΦloc_sm, hΦloc_mem, hΦloc_zero, hΦloc_ode, hΦloc_grp⟩
  have hU_W : U_inv ⊆ W := Subset.trans hU_sub_K hK_W
  have hΦloc_U : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U_inv, Φ_loc t x ∈ U_inv := by
    intro t ht x hx
    exact hInv ⟨by linarith, hε⟩ (by rw [hΦloc_zero x (hU_W hx)]; exact hx)
      (fun τ hτ => ⟨hΦloc_mem τ hτ x (hU_W hx), hΦloc_ode τ hτ x (hU_W hx)⟩) t ht
  let h : ℝ := ε / 2
  have hh_pos : 0 < h := half_pos hε
  -- N-step equal-subdivision iterate Ψ_iter N t x = (Φ_loc (t / N))^[N] x
  let iterStep : ℕ → ℝ → E → E := fun N δ x => Nat.iterate (Φ_loc δ) N x
  have hiter_U : ∀ (N : ℕ) {δ : ℝ}, δ ∈ Ioo (-ε) ε → ∀ x ∈ U_inv, iterStep N δ x ∈ U_inv := by
    intro N
    induction N with
    | zero => intro _ _ x hx; exact hx
    | succ N ih =>
        intro δ hδ x hx
        change iterStep N δ (Φ_loc δ x) ∈ U_inv
        exact ih hδ (Φ_loc δ x) (hΦloc_U δ hδ x hx)
  have hiter_sm : ∀ N : ℕ,
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (iterStep N)) (Ioo (-ε) ε ×ˢ U_inv) := by
    intro N
    induction N with
    | zero =>
        exact contDiff_snd.contDiffOn
    | succ N ih =>
        have hstep1 : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × E => (p.1, Φ_loc p.1 p.2)) (Ioo (-ε) ε ×ˢ U_inv) :=
          contDiff_fst.contDiffOn.prodMk (hΦloc_sm.mono (prod_mono Subset.rfl hU_W))
        exact ih.comp hstep1 fun ⟨δ, x⟩ ⟨hδ, hx⟩ => ⟨hδ, hΦloc_U δ hδ x hx⟩
  -- Commutation of Φ_loc a and Φ_loc b on U_inv for a, b ∈ Ioo (-h) h
  have hcomm : ∀ {a b : ℝ}, a ∈ Ioo (-h) h → b ∈ Ioo (-h) h → ∀ x ∈ U_inv,
      Φ_loc a (Φ_loc b x) = Φ_loc b (Φ_loc a x) := by
    intro a b ha hb x hx
    have ha_ε : a ∈ Ioo (-ε) ε := ⟨by dsimp [h] at ha; linarith [ha.1], by dsimp [h] at ha; linarith [ha.2]⟩
    have hb_ε : b ∈ Ioo (-ε) ε := ⟨by dsimp [h] at hb; linarith [hb.1], by dsimp [h] at hb; linarith [hb.2]⟩
    have hab_ε : a + b ∈ Ioo (-ε) ε :=
      ⟨by dsimp [h] at ha hb; linarith [ha.1, hb.1], by dsimp [h] at ha hb; linarith [ha.2, hb.2]⟩
    have hba_ε : b + a ∈ Ioo (-ε) ε := by rwa [add_comm]
    rw [← hΦloc_grp a b x (hU_W hx) hb_ε ha_ε hab_ε (hU_W (hΦloc_U b hb_ε x hx)),
        ← hΦloc_grp b a x (hU_W hx) ha_ε hb_ε hba_ε (hU_W (hΦloc_U a ha_ε x hx)),
        add_comm]
  have hcomm_iter : ∀ (N : ℕ) {a b : ℝ}, a ∈ Ioo (-h) h → b ∈ Ioo (-h) h → ∀ x ∈ U_inv,
      Φ_loc a (iterStep N b x) = iterStep N b (Φ_loc a x) := by
    intro N
    induction N with
    | zero => intro _ _ _ _ x _; rfl
    | succ N ih =>
        intro a b ha hb x hx
        have hb_ε : b ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at hb; linarith [hb.1], by dsimp [h] at hb; linarith [hb.2]⟩
        change Φ_loc a (iterStep N b (Φ_loc b x)) = iterStep N b (Φ_loc b (Φ_loc a x))
        rw [ih ha hb (Φ_loc b x) (hΦloc_U b hb_ε x hx), hcomm ha hb x hx]
  have hiter_add : ∀ (N : ℕ) {a b : ℝ}, a ∈ Ioo (-h) h → b ∈ Ioo (-h) h → ∀ x ∈ U_inv,
      iterStep N (a + b) x = iterStep N a (iterStep N b x) := by
    intro N
    induction N with
    | zero => intro _ _ _ _ x _; rfl
    | succ N ih =>
        intro a b ha hb x hx
        have ha_ε : a ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at ha; linarith [ha.1], by dsimp [h] at ha; linarith [ha.2]⟩
        have hb_ε : b ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at hb; linarith [hb.1], by dsimp [h] at hb; linarith [hb.2]⟩
        have hab_ε : a + b ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at ha hb; linarith [ha.1, hb.1], by dsimp [h] at ha hb; linarith [ha.2, hb.2]⟩
        change iterStep N (a + b) (Φ_loc (a + b) x) =
          iterStep N a (Φ_loc a (iterStep N b (Φ_loc b x)))
        rw [hΦloc_grp a b x (hU_W hx) hb_ε ha_ε hab_ε (hU_W (hΦloc_U b hb_ε x hx)),
            ih ha hb (Φ_loc a (Φ_loc b x)) (hΦloc_U a ha_ε _ (hΦloc_U b hb_ε x hx)),
            hcomm_iter N ha hb (Φ_loc b x) (hΦloc_U b hb_ε x hx)]
  have hiter_mul : ∀ (N : ℕ) {δ : ℝ},
      (∀ k : ℕ, k ≤ N → (k : ℝ) * δ ∈ Ioo (-ε) ε) → δ ∈ Ioo (-ε) ε →
      ∀ x ∈ U_inv, iterStep N δ x = Φ_loc ((N : ℝ) * δ) x := by
    intro N
    induction N with
    | zero =>
        intro δ _ _ x hx
        simp [iterStep, hΦloc_zero x (hU_W hx)]
    | succ N ih =>
        intro δ hk hδ x hx
        have hkN : ∀ k : ℕ, k ≤ N → (k : ℝ) * δ ∈ Ioo (-ε) ε :=
          fun k hle => hk k (Nat.le_succ_of_le hle)
        have hNδ_in : (N : ℝ) * δ ∈ Ioo (-ε) ε := hkN N le_rfl
        have hadd_eq : (N : ℝ) * δ + δ = ((N + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        have hstep_comm : iterStep N δ (Φ_loc δ x) = Φ_loc δ (iterStep N δ x) :=
          Function.iterate_succ_apply' (Φ_loc δ) N x
        change iterStep N δ (Φ_loc δ x) = Φ_loc (((N + 1 : ℕ) : ℝ) * δ) x
        rw [hstep_comm, ih hkN hδ x hx, ← hadd_eq, add_comm ((N : ℝ) * δ) δ]
        exact (hΦloc_grp δ ((N : ℝ) * δ) x (hU_W hx) hNδ_in hδ
          (by rw [add_comm, hadd_eq]; exact hk (N + 1) le_rfl)
          (hU_W (hΦloc_U ((N : ℝ) * δ) hNδ_in x hx))).symm
  -- Define Ψ_N(t, x) := iterStep N (t / N) x for N ≥ 1
  let Ψ_N : ℕ → ℝ → E → E := fun N t x => iterStep N (t / (N : ℝ)) x
  have hΨN_props : ∀ {N : ℕ} (hN : 1 ≤ N),
      let R := (N : ℝ) * h
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (Ψ_N N)) (Ioo (-R) R ×ˢ U_inv) ∧
      (∀ t ∈ Ioo (-R) R, ∀ x ∈ U_inv, Ψ_N N t x ∈ U_inv) ∧
      (∀ x ∈ U_inv, Ψ_N N 0 x = x) ∧
      (∀ t ∈ Ioo (-R) R, ∀ x ∈ U_inv, HasDerivAt (fun s => Ψ_N N s x) (F (Ψ_N N t x)) t) := by
    intro N hN R
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hdiv_in_h : ∀ {t : ℝ}, t ∈ Ioo (-R) R → t / (N : ℝ) ∈ Ioo (-h) h := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hN_pos]; dsimp [R] at ht; linarith [ht.1]
      · rw [div_lt_iff₀ hN_pos]; dsimp [R] at ht; linarith [ht.2]
    have hdiv_in_ε : ∀ {t : ℝ}, t ∈ Ioo (-R) R → t / (N : ℝ) ∈ Ioo (-ε) ε := by
      intro t ht
      have hh_in := hdiv_in_h ht
      exact ⟨by dsimp [h] at hh_in; linarith [hh_in.1], by dsimp [h] at hh_in; linarith [hh_in.2]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => (p.1 / (N : ℝ), p.2))
          (Ioo (-R) R ×ˢ U_inv) :=
        (contDiff_fst.div_const (N : ℝ)).contDiffOn.prodMk contDiff_snd.contDiffOn
      exact (hiter_sm N).comp hmap fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨hdiv_in_ε ht, hx⟩
    · intro t ht x hx
      exact hiter_U N (hdiv_in_ε ht) x hx
    · intro x hx
      dsimp [Ψ_N]
      rw [zero_div]
      clear hN hN_pos R hdiv_in_h hdiv_in_ε
      induction N with
      | zero => rfl
      | succ M ih =>
          change iterStep M 0 (Φ_loc 0 x) = x
          rw [hΦloc_zero x (hU_W hx), ih]
    · intro t₀ ht₀ x hx
      have ht₀_h : t₀ / (N : ℝ) ∈ Ioo (-h) h := hdiv_in_h ht₀
      have hev_loc : (fun s => Ψ_N N s x) =ᶠ[𝓝 t₀] (fun s => Φ_loc (s - t₀) (Ψ_N N t₀ x)) := by
        filter_upwards [Ioo_mem_nhds (a := t₀ - h) (b := t₀ + h) (by linarith) (by linarith)]
          with s hs
        let τ : ℝ := s - t₀
        have hτ_h : τ ∈ Ioo (-h) h := ⟨by dsimp [τ]; linarith [hs.1], by dsimp [τ]; linarith [hs.2]⟩
        have hτN_h : τ / (N : ℝ) ∈ Ioo (-h) h := by
          have h1le : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          refine abs_lt.mp ?_
          rw [abs_div, abs_of_pos hN_pos]
          exact lt_of_le_of_lt (div_le_self (abs_nonneg τ) h1le) (abs_lt.mpr hτ_h)
        have hsplit : s / (N : ℝ) = τ / (N : ℝ) + t₀ / (N : ℝ) := by
          dsimp [τ]; ring
        dsimp [Ψ_N]
        rw [hsplit, hiter_add N hτN_h ht₀_h x hx]
        have hk_bound : ∀ k : ℕ, k ≤ N → (k : ℝ) * (τ / (N : ℝ)) ∈ Ioo (-ε) ε := by
          intro k hkle
          have hk_leN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkle
          have habs : |(k : ℝ) * (τ / (N : ℝ))| < ε := by
            rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hN_pos]
            calc (k : ℝ) * (|τ| / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) * |τ| := by ring
              _ ≤ 1 * |τ| := mul_le_mul_of_nonneg_right
                  ((div_le_one hN_pos).mpr hk_leN) (abs_nonneg τ)
              _ = |τ| := one_mul _
              _ < h := abs_lt.mpr hτ_h
              _ < ε := half_lt_self hε
          exact abs_lt.mp habs
        have hτN_ε : τ / (N : ℝ) ∈ Ioo (-ε) ε :=
          ⟨by dsimp [h] at hτN_h; linarith [hτN_h.1], by dsimp [h] at hτN_h; linarith [hτN_h.2]⟩
        rw [hiter_mul N hk_bound hτN_ε (iterStep N (t₀ / (N : ℝ)) x)
          (hiter_U N (hdiv_in_ε ht₀) x hx)]
        have hmul_cancel : (N : ℝ) * (τ / (N : ℝ)) = s - t₀ := by
          dsimp [τ]; exact mul_div_cancel₀ _ hN_pos.ne'
        rw [hmul_cancel]
      have hd0 : HasDerivAt (fun s => Φ_loc (s - t₀) (Ψ_N N t₀ x))
          (F (Φ_loc 0 (Ψ_N N t₀ x))) t₀ := by
        have h0_ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
        have hd_loc := hΦloc_ode 0 h0_ε (Ψ_N N t₀ x)
          (hU_W (hiter_U N (hdiv_in_ε ht₀) x hx))
        let g_sh : ℝ → ℝ := fun s => s - t₀
        have hg_t0 : g_sh t₀ = 0 := sub_self t₀
        have hd_loc' : HasDerivAt (fun u => Φ_loc u (Ψ_N N t₀ x))
            (F (Φ_loc 0 (Ψ_N N t₀ x))) (g_sh t₀) := by
          rwa [hg_t0]
        have hsub_d : HasDerivAt g_sh 1 t₀ :=
          (hasDerivAt_id t₀).sub_const t₀
        have hc := hd_loc'.scomp t₀ hsub_d
        rw [one_smul] at hc
        exact hc
      rw [hΦloc_zero (Ψ_N N t₀ x) (hU_W (hiter_U N (hdiv_in_ε ht₀) x hx))] at hd0
      exact hd0.congr_of_eventuallyEq hev_loc
  -- Pairwise agreement of Ψ_N and Ψ_M on their common domain
  have hΨN_agree : ∀ {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {t : ℝ},
      t ∈ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h) →
      t ∈ Ioo (-((M : ℝ) * h)) ((M : ℝ) * h) →
      ∀ x ∈ U_inv, Ψ_N N t x = Ψ_N M t x := by
    intro N M hN hM t htN htM x hx
    let R_min : ℝ := min ((N : ℝ) * h) ((M : ℝ) * h)
    have hR_pos : 0 < R_min := lt_min
      (mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) hh_pos)
      (mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)) hh_pos)
    have h0_R : (0 : ℝ) ∈ Ioo (-R_min) R_min := ⟨by linarith, hR_pos⟩
    have ht_R : t ∈ Ioo (-R_min) R_min := by
      refine ⟨?_, lt_min htN.2 htM.2⟩
      dsimp [R_min]
      rcases min_cases ((N : ℝ) * h) ((M : ℝ) * h) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · exact htN.1
      · exact htM.1
    have hN_sub : Ioo (-R_min) R_min ⊆ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h) := fun τ hτ =>
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hM_sub : Ioo (-R_min) R_min ⊆ Ioo (-((M : ℝ) * h)) ((M : ℝ) * h) := fun τ hτ =>
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
    exact ode_solution_unique_on_Ioo hOpen hF1 h0_R
      (fun τ hτ => ⟨hW_Ω (hU_W ((hΨN_props hN).2.1 τ (hN_sub hτ) x hx)),
        (hΨN_props hN).2.2.2 τ (hN_sub hτ) x hx⟩)
      (fun τ hτ => ⟨hW_Ω (hU_W ((hΨN_props hM).2.1 τ (hM_sub hτ) x hx)),
        (hΨN_props hM).2.2.2 τ (hM_sub hτ) x hx⟩)
      (((hΨN_props hN).2.2.1 x hx).trans ((hΨN_props hM).2.2.1 x hx).symm)
      ht_R
  -- Assemble the global flow Φ(t, x) := Ψ_N (Nat.floor (|t| / h) + 2) t x
  let N_of : ℝ → ℕ := fun t => Nat.floor (|t| / h) + 2
  have hN_of_ge : ∀ t : ℝ, 1 ≤ N_of t := fun _ => by dsimp [N_of]; omega
  have ht_in_Nof : ∀ t : ℝ, t ∈ Ioo (-((N_of t : ℝ) * h)) ((N_of t : ℝ) * h) := by
    intro t
    have hlt : |t| / h < (N_of t : ℝ) := by
      dsimp [N_of]
      push_cast
      have hf := Nat.lt_floor_add_one (|t| / h)
      linarith
    have habs : |t| < (N_of t : ℝ) * h := (div_lt_iff₀ hh_pos).mp hlt
    exact abs_lt.mp habs
  let Φ : ℝ → E → E := fun t x => Ψ_N (N_of t) t x
  have hΦ_eq_ΨN : ∀ {N : ℕ} (hN : 1 ≤ N), ∀ t ∈ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h),
      ∀ x ∈ U_inv, Φ t x = Ψ_N N t x :=
    fun hN t ht x hx => hΨN_agree (hN_of_ge t) hN (ht_in_Nof t) ht x hx
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U_inv) := by
    intro ⟨t₀, x₀⟩ ⟨_, hx₀⟩
    let N := N_of t₀
    have hN : 1 ≤ N := hN_of_ge t₀
    let R := (N : ℝ) * h
    have ht₀_R : t₀ ∈ Ioo (-R) R := ht_in_Nof t₀
    have hOpen_dom : IsOpen (Ioo (-R) R ×ˢ U_inv) := isOpen_Ioo.prod hOpen_U
    have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (Ψ_N N)) (t₀, x₀) :=
      (hΨN_props hN).1.contDiffAt (hOpen_dom.mem_nhds ⟨ht₀_R, hx₀⟩)
    have hev : Function.uncurry Φ =ᶠ[𝓝 (t₀, x₀)] Function.uncurry (Ψ_N N) := by
      filter_upwards [hOpen_dom.mem_nhds ⟨ht₀_R, hx₀⟩] with ⟨τ, y⟩ ⟨hτ, hy⟩
      exact hΦ_eq_ΨN hN τ hτ y hy
    exact (hΨ_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hΦ_mem : ∀ t : ℝ, ∀ x ∈ U_inv, Φ t x ∈ U_inv :=
    fun t x hx => (hΨN_props (hN_of_ge t)).2.1 t (ht_in_Nof t) x hx
  have hΦ_zero : ∀ x ∈ U_inv, Φ 0 x = x :=
    fun x hx => (hΨN_props (hN_of_ge 0)).2.2.1 x hx
  have hΦ_ode : ∀ t : ℝ, ∀ x ∈ U_inv, HasDerivAt (fun s => Φ s x) (F (Φ t x)) t := by
    intro t x hx
    let N := N_of t
    have hN : 1 ≤ N := hN_of_ge t
    have ht_R : t ∈ Ioo (-((N : ℝ) * h)) ((N : ℝ) * h) := ht_in_Nof t
    have hev : (fun s => Φ s x) =ᶠ[𝓝 t] (fun s => Ψ_N N s x) := by
      filter_upwards [Ioo_mem_nhds ht_R.1 ht_R.2] with s hs
      exact hΦ_eq_ΨN hN s hs x hx
    rw [hΦ_eq_ΨN hN t ht_R x hx]
    exact ((hΨN_props hN).2.2.2 t ht_R x hx).congr_of_eventuallyEq hev
  refine ⟨Φ, hΦ_sm, hΦ_mem, hΦ_zero, hΦ_ode, ?_⟩
  intro t s x hx
  let R_big : ℝ := |t| + |s| + 1
  have h0_big : (0 : ℝ) ∈ Ioo (-R_big) R_big :=
    ⟨by dsimp [R_big]; linarith [abs_nonneg t, abs_nonneg s],
     by dsimp [R_big]; linarith [abs_nonneg t, abs_nonneg s]⟩
  have ht_big : t ∈ Ioo (-R_big) R_big :=
    ⟨by dsimp [R_big]; linarith [neg_abs_le t, abs_nonneg s],
     by dsimp [R_big]; linarith [le_abs_self t, abs_nonneg s]⟩
  exact ode_solution_unique_on_Ioo hOpen hF1 h0_big
    (γ₁ := fun τ => Φ (τ + s) x) (γ₂ := fun τ => Φ τ (Φ s x))
    (fun τ _ => ⟨hW_Ω (hU_W (hΦ_mem (τ + s) x hx)), by
      have hc := (hΦ_ode (τ + s) x hx).scomp τ ((hasDerivAt_id τ).add_const s)
      rw [one_smul] at hc
      exact hc⟩)
    (fun τ _ => ⟨hW_Ω (hU_W (hΦ_mem τ (Φ s x) (hΦ_mem s x hx))),
      hΦ_ode τ (Φ s x) (hΦ_mem s x hx)⟩)
    (by rw [zero_add, hΦ_zero (Φ s x) (hΦ_mem s x hx)])
    ht_big

end TruthMines.Core.Analysis.ODE
