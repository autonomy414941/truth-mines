import Mathlib.GroupTheory.Nilpotent
import TruthMines.FusionSystemDadeCancellation.Defs

/-!
# Master Alternating-Sum Cancellation Theorem for Saturated Fusion Systems

This module proves the core structural lemmas and the Master Alternating-Sum Cancellation
Theorem for arbitrary saturated fusion systems `(S, F, α)` on non-trivial finite `p`-groups `S`:

1. `fullyNormalized_extension` (AKO Prop. I.2.6(c)): derived directly from the Sylow and
   receptiveness axioms (`IsSaturated`).
2. `normalChain_extension`: induction on chain length lifting any chain isomorphism `τ' ≅_F σ`
   to an `F`-morphism `N_T(τ') →* N_T(σ)` whenever `σ` is fully `F`-normalized.
3. `normal_le_centricRadical` (AKO Prop. I.4.5(b)): every normal subgroup `Q ⊴ E` is contained
   in every `E`-centric-radical subgroup `P`.
4. `top_le_normalizer_centricRadical` and `centric_iff_normalizer_centric`: for every fully
   `F`-normalized chain `σ`, every `N_F(σ)`-centric-radical subgroup `P` contains `σ.top`,
   and for `σ.top ≤ P ≤ N_T(σ)`, `P` is `N_F(σ)`-centric iff `P` is `F`-centric.
5. `autGroup_normalizer_snoc_eq` and `autGroup_normalizer_chainIso_snoc`: under any `F`-isomorphism
   `e : τ.top ≃* P` carrying `τ` onto `σ < P`, conjugation by `e` identifies
   `Aut_{N_F(τ)}(τ.top)` with `Aut_{N_F(σ)}(P)`.
6. `master_alternating_sum_cancellation` (Theorem 1): explicit bijection `Φ : A ≃ B` proving
   `∑ σ ∈ chainReps, (-1)^|σ| • Φ_Ψ(N_F(σ), α(σ)) = Φ_Ψ(F, α)` in any abelian group `A`.
7. `centric_chains_alternating_sum` & `noncentric_bottom_alternating_sum_eq_zero` (Theorem 2).
-/

set_option autoImplicit false

namespace TruthMines.FusionSystemDadeCancellation

open scoped BigOperators

namespace FusionSystemOn

variable {S : Type*} [Group S] [Fintype S] [DecidableEq S]

/-! ## Normalizer saturation hypothesis (AKO Theorem I.5.5) -/

/-- Puig's Normalizer Saturation Theorem (Aschbacher–Kessar–Oliver, Theorem I.5.5;
Linckelmann, Theorem 8.3.1): for every fully `E`-normalized non-trivial subgroup `Q` of a
saturated fusion system `E` on a finite `p`-subgroup `T ≤ S`, the normalizer fusion system
`N_E(Q)` is saturated. -/
def NormalizerSaturation (S : Type*) [Group S] [Fintype S] (p : ℕ) : Prop :=
  ∀ {T : Subgroup S} (E : FusionSystemOn S T), IsPGroup p T → E.IsSaturated p →
    ∀ {Q : Subgroup S} (hQne : Q ≠ ⊥) (hQT : Q ≤ T),
      E.IsFullyNormalized Q → (E.normalizerSub Q hQne hQT).IsSaturated p

/-! ## Lemma 1: Extension to fully `F`-normalized subgroups and normal chains -/

/-- Conjugation by an `F`-isomorphism `e : R ≃* Q` maps `Aut_T(R)` to a subgroup of `Aut_F(Q)`. -/
private def conjAutSub {T : Subgroup S} (F : FusionSystemOn S T)
    {R Q : Subgroup S} (hR : R ≤ T) (hQ : Q ≤ T) (e : R ≃* Q) (_he : F.IsIso e) :
    Subgroup (F.AutGroup Q hQ) where
  carrier := {γ | ∃ a ∈ F.AutTGroup R hR, γ.1 = e.symm.trans (a.1.trans e)}
  one_mem' := by
    refine ⟨1, (F.AutTGroup R hR).one_mem, ?_⟩
    ext x
    simp
  mul_mem' := by
    rintro γ₁ γ₂ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    refine ⟨a₁ * a₂, (F.AutTGroup R hR).mul_mem ha₁ ha₂, ?_⟩
    ext x
    change (γ₁.1 (γ₂.1 x) : S) = _
    rw [h₁, h₂]
    simp
  inv_mem' := by
    rintro γ ⟨a, ha, h⟩
    refine ⟨a⁻¹, (F.AutTGroup R hR).inv_mem ha, ?_⟩
    ext x
    change (γ.1.symm x : S) = (e (a.1.symm (e.symm x)) : S)
    rw [h]
    simp [MulEquiv.symm_trans_apply]

/-- **AKO Proposition I.2.6(c)**: In a saturated fusion system on a finite `p`-group `T`,
if `Q` is fully `F`-normalized and `R` is `F`-conjugate to `Q`, there exists an `F`-morphism
`ψ : N_T(R) →* N_T(Q)` carrying `R` onto `Q`. -/
theorem fullyNormalized_extension {T : Subgroup S} (F : FusionSystemOn S T)
    {p : ℕ} [Fact p.Prime] (hPGrp : IsPGroup p T) (hSat : F.IsSaturated p)
    {R Q : Subgroup S} (hR : R ≤ T) (hQ : Q ≤ T)
    (hFN : F.IsFullyNormalized Q) (hConj : F.IsConjugate R Q) :
    ∃ ψ : ↥(normalizerIn T R) →* ↥(normalizerIn T Q),
      ψ ∈ F.hom (normalizerIn T R) (normalizerIn T Q) ∧
      mapSubgroup ψ R (le_normalizerIn_self hR) = Q := by
  classical
  rcases hConj with ⟨e, he⟩
  -- `Aut_T(R)` is a `p`-group (homomorphic image of `N_T(R) ≤ T`)
  have hNT_p : IsPGroup p (normalizerIn T R) :=
    hPGrp.of_injective (Subgroup.inclusion (normalizerIn_le T R)) (Subgroup.inclusion_injective _)
  have hAutR_p : IsPGroup p (F.AutTGroup R hR) := by
    have htop : IsPGroup p (⊤ : Subgroup ↥(normalizerIn T R)) := hNT_p.to_subgroup ⊤
    have hm := htop.map (F.conjToAut R hR)
    rw [AutTGroup, MonoidHom.range_eq_map]
    exact hm
  -- Transport `Aut_T(R)` via `e` into a `p`-subgroup `H ≤ Aut_F(Q)`
  let H : Subgroup (F.AutGroup Q hQ) := conjAutSub F hR hQ e he
  have hH_p : IsPGroup p H := by
    let f : F.AutTGroup R hR →* F.AutGroup Q hQ :=
      { toFun := fun a => ⟨e.symm.trans (a.1.1.trans e),
          F.comp_mem (F.iso_inv_mem e he) (F.comp_mem a.1.2 he)⟩
        map_one' := by apply Subtype.ext; ext x; simp
        map_mul' := fun a b => by apply Subtype.ext; ext x; simp }
    have hrange : f.range = H := by
      ext γ
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, a.2, rfl⟩
      · rintro ⟨a, ha, hγ⟩
        exact ⟨⟨a, ha⟩, Subtype.ext hγ.symm⟩
    rw [← hrange, MonoidHom.range_eq_map]
    exact (hAutR_p.to_subgroup ⊤).map f
  -- Use Sylow's theorem in `Aut_F(Q)` since `Aut_T(Q)` is a Sylow `p`-subgroup
  rcases hSat.fullyNormalized_automized hQ hFN with ⟨sylQ, hsylQ⟩
  rcases hH_p.exists_le_sylow with ⟨sylH, hH_le_sylH⟩
  rcases MulAction.exists_smul_eq (F.AutGroup Q hQ) sylQ sylH with ⟨γ, hγ_eq⟩
  -- Let `φ = e.trans γ.1⁻¹ : R ≃* Q` so `φ Aut_T(R) φ⁻¹ ≤ Aut_T(Q)`
  let φ : R ≃* Q := e.trans γ.1⁻¹
  have hφ_iso : F.IsIso φ := F.comp_mem he (F.iso_inv_mem γ.1 γ.2)
  have hNR_le_NPhi : normalizerIn T R ≤ F.NPhi hQ φ := by
    intro g hg
    -- `a = c_g ∈ Aut_T(R)`, so `e c_g e⁻¹ ∈ H ≤ sylH = γ • sylQ`, hence `γ⁻¹ (e c_g e⁻¹) γ ∈ Aut_T(Q)`
    let a : F.AutGroup R hR := F.conjToAut R hR ⟨g, hg⟩
    have ha_mem : a ∈ F.AutTGroup R hR := ⟨⟨g, hg⟩, rfl⟩
    let h_el : F.AutGroup Q hQ :=
      ⟨e.symm.trans (a.1.trans e), F.comp_mem (F.iso_inv_mem e he) (F.comp_mem a.2 he)⟩
    have hh_mem : h_el ∈ H := ⟨a, ha_mem, rfl⟩
    have hh_syl : h_el ∈ (sylH : Subgroup (F.AutGroup Q hQ)) := hH_le_sylH hh_mem
    have hconj_mem : γ⁻¹ * h_el * γ ∈ (sylQ : Subgroup (F.AutGroup Q hQ)) := by
      rw [← hγ_eq] at hh_syl
      rcases hh_syl with ⟨u, hu, hu_eq⟩
      have : γ⁻¹ * h_el * γ = u := by
        rw [← hu_eq]
        change γ⁻¹ * (γ * u * γ⁻¹) * γ = u
        group
      rw [this]
      exact hu
    rw [hsylQ] at hconj_mem
    rcases hconj_mem with ⟨t, ht⟩
    refine ⟨hg, t, fun y => ?_⟩
    have ht_val : (γ⁻¹ * h_el * γ).1 = (F.conjToAut Q hQ t).1 := congrArg Subtype.val ht.symm
    have hpt := congrArg (fun (f : Q ≃* Q) => (f y : S)) ht_val
    simpa [φ, h_el, a, conjToAut, conjAut, MulEquiv.symm_trans_apply] using hpt
  -- Apply receptiveness of `Q` to extend `φ` to `N_φ →* T`, then restrict to `N_T(R)`
  rcases hSat.fullyNormalized_receptive hQ hFN hR φ hφ_iso with ⟨ψ, hψ_hom, hψ_ext⟩
  have hIm : ∀ x (hx : x ∈ normalizerIn T R),
      (ψ ⟨x, hNR_le_NPhi hx⟩ : S) ∈ normalizerIn T Q := by
    intro x hx
    have hxT : (ψ ⟨x, hNR_le_NPhi hx⟩ : S) ∈ T := (ψ ⟨x, hNR_le_NPhi hx⟩).2
    refine ⟨hxT, fun y => ?_⟩
    constructor
    · intro hyQ
      have hy_pre : ∃ r : R, (φ r : S) = (ψ ⟨x, hNR_le_NPhi hx⟩ : S) * y * (ψ ⟨x, hNR_le_NPhi hx⟩ : S)⁻¹ :=
        ⟨φ.symm ⟨_, hyQ⟩, by simp⟩
      rcases hy_pre with ⟨r, hr⟩
      -- Show `y ∈ Q` by evaluating `ψ` on `x⁻¹ * r * x ∈ R`
      have hrx : x⁻¹ * r.1 * x ∈ R := by
        have h1 := (hx.2 (x⁻¹ * r.1 * x)).mp
        have h2 : x * (x⁻¹ * r.1 * x) * x⁻¹ = r.1 := by group
        rw [h2] at h1
        exact h1 r.2
      have hcalc : (ψ ⟨x⁻¹ * r.1 * x, F.le_NPhi hR hQ φ hrx⟩ : S) = y := by
        have h1 : (⟨x⁻¹ * r.1 * x, F.le_NPhi hR hQ φ hrx⟩ : F.NPhi hQ φ) =
            ⟨x, hNR_le_NPhi hx⟩⁻¹ * ⟨r.1, F.le_NPhi hR hQ φ r.2⟩ * ⟨x, hNR_le_NPhi hx⟩ := by
          ext; rfl
        rw [h1, map_mul, map_mul, map_inv]
        change (ψ ⟨x, hNR_le_NPhi hx⟩ : S)⁻¹ * (ψ ⟨r.1, F.le_NPhi hR hQ φ r.2⟩ : S) *
          (ψ ⟨x, hNR_le_NPhi hx⟩ : S) = y
        rw [hψ_ext r, hr]
        group
      rw [← hcalc, hψ_ext ⟨x⁻¹ * r.1 * x, hrx⟩]
      exact (φ ⟨x⁻¹ * r.1 * x, hrx⟩).2
    · intro hyQ
      let r : R := φ.symm ⟨y, hyQ⟩
      have hxr : x * r.1 * x⁻¹ ∈ R := (hx.2 r.1).mpr r.2
      have h1 : (⟨x * r.1 * x⁻¹, F.le_NPhi hR hQ φ hxr⟩ : F.NPhi hQ φ) =
          ⟨x, hNR_le_NPhi hx⟩ * ⟨r.1, F.le_NPhi hR hQ φ r.2⟩ * ⟨x, hNR_le_NPhi hx⟩⁻¹ := by
        ext; rfl
      have hcalc : (ψ ⟨x * r.1 * x⁻¹, F.le_NPhi hR hQ φ hxr⟩ : S) =
          (ψ ⟨x, hNR_le_NPhi hx⟩ : S) * y * (ψ ⟨x, hNR_le_NPhi hx⟩ : S)⁻¹ := by
        rw [h1, map_mul, map_mul, map_inv]
        change (ψ ⟨x, hNR_le_NPhi hx⟩ : S) * (ψ ⟨r.1, F.le_NPhi hR hQ φ r.2⟩ : S) *
          (ψ ⟨x, hNR_le_NPhi hx⟩ : S)⁻¹ = _
        rw [hψ_ext r]
        simp [r]
      rw [← hcalc, hψ_ext ⟨x * r.1 * x⁻¹, hxr⟩]
      exact (φ ⟨x * r.1 * x⁻¹, hxr⟩).2
  refine ⟨restrictHom ψ hNR_le_NPhi hIm,
    F.restrict_mem hNR_le_NPhi (normalizerIn_le T Q) hIm hψ_hom, ?_⟩
  ext y
  rw [mem_mapSubgroup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (ψ ⟨x, hNR_le_NPhi (le_normalizerIn_self hR hx)⟩ : S) ∈ Q
    rw [hψ_ext ⟨x, hx⟩]
    exact (φ ⟨x, hx⟩).2
  · intro hyQ
    let r : R := φ.symm ⟨y, hyQ⟩
    refine ⟨r.1, r.2, ?_⟩
    change (ψ ⟨r.1, hNR_le_NPhi (le_normalizerIn_self hR r.2)⟩ : S) = y
    rw [hψ_ext r]
    simp [r]

omit [Fintype S] [DecidableEq S] in
/-- Helper: `N_T(σ) = N_{N_T(Q_0)}(σ_{≥ 1})` for any chain `σ` of length `≥ 1`. -/
lemma normalizerIn_eq_tail {T : Subgroup S} (σ : NormalChain S) (hLen : 0 < σ.len) :
    σ.normalizerIn T =
      (σ.tail hLen).normalizerIn
        ((NormalChain.singleton σ.bot (σ.nontrivial_mem _ σ.bot_mem)).normalizerIn T) := by
  ext g
  simp only [NormalChain.normalizerIn, NormalChain.tail, NormalChain.singleton, NormalChain.bot,
    Subgroup.mem_mk, List.mem_singleton]
  rcases List.exists_cons_of_ne_nil σ.nonempty with ⟨a, l, hs⟩
  simp only [hs, List.head_cons, List.tail_cons, List.mem_cons]
  constructor
  · rintro ⟨hgT, hAll⟩
    exact ⟨⟨hgT, fun Q hQ => hQ ▸ hAll a (Or.inl rfl)⟩, fun Q hQ => hAll Q (Or.inr hQ)⟩
  · rintro ⟨⟨hgT, hHead⟩, hTail⟩
    refine ⟨hgT, fun Q hQ => ?_⟩
    rcases hQ with rfl | hmem
    · exact hHead Q rfl
    · exact hTail Q hmem

/-- **Normal-Chain Extension Lemma**: If `σ` is a fully `F`-normalized normal chain of length `n`
and `τ'` is `F`-isomorphic to `σ`, then there exists an `F`-morphism
`ψ : N_T(τ') →* N_T(σ)` carrying `τ'` term-by-term onto `σ`. -/
theorem normalChain_extension {p : ℕ} [Fact p.Prime] (hNormSat : NormalizerSaturation S p) :
    ∀ (n : ℕ) {T : Subgroup S} (F : FusionSystemOn S T),
      IsPGroup p T → F.IsSaturated p →
      ∀ (σ τ' : NormalChain S) (hLen : σ.len = n),
        IsFullyNormalizedChain n F σ hLen →
        ∀ (hTauTop : τ'.top ≤ T), F.ChainIso τ' σ →
        ∃ ψ : ↥(τ'.normalizerIn T) →* ↥(σ.normalizerIn T),
          ∃ hψ : ψ ∈ F.hom (τ'.normalizerIn T) (σ.normalizerIn T),
            τ'.map ψ (F.hom_inj hψ) (NormalChain.top_le_normalizerIn hTauTop) = σ := by
  classical
  intro n
  induction n with
  | zero =>
    intro T F hPGrp hSat σ τ' hLen hFN hTauTop hIso
    rcases hIso with ⟨e, he, hMap⟩
    -- Both `σ` and `τ'` have length 0, i.e., singletons `[σ.bot]` and `[τ'.bot]`
    have hSigLen1 : σ.subgroups.length = 1 := by
      have hpos : 0 < σ.subgroups.length := List.length_pos_of_ne_nil σ.nonempty
      simp only [NormalChain.len] at hLen
      omega
    have hTauLen1 : τ'.subgroups.length = 1 := by
      have hml := congrArg (fun c : NormalChain S => c.subgroups.length) hMap
      simp only [NormalChain.map, List.length_map] at hml
      omega
    have hSigTopBot : σ.top = σ.bot := by
      cases hs : σ.subgroups with
      | nil => exact absurd hs σ.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.top, NormalChain.bot, hs]
        | cons b l' => simp [hs] at hSigLen1
    have hTauTopBot : τ'.top = τ'.bot := by
      cases hs : τ'.subgroups with
      | nil => exact absurd hs τ'.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.top, NormalChain.bot, hs]
        | cons b l' => simp [hs] at hTauLen1
    have hSigTop : σ.top ≤ T := hFN.1
    have hConj : F.IsConjugate τ'.bot σ.bot := by
      rw [← hTauTopBot, ← hSigTopBot]
      exact ⟨e, he⟩
    have hNT_eq_tau : τ'.normalizerIn T = normalizerIn T τ'.bot := by
      ext g
      cases hs : τ'.subgroups with
      | nil => exact absurd hs τ'.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.normalizerIn, normalizerIn, NormalChain.bot, hs]
        | cons b l' => simp [hs] at hTauLen1
    have hNT_eq_sig : σ.normalizerIn T = normalizerIn T σ.bot := by
      ext g
      cases hs : σ.subgroups with
      | nil => exact absurd hs σ.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.normalizerIn, normalizerIn, NormalChain.bot, hs]
        | cons b l' => simp [hs] at hSigLen1
    rcases F.fullyNormalized_extension hPGrp hSat (hTauTopBot ▸ hTauTop) (hSigTopBot ▸ hSigTop)
      hFN.2 hConj with ⟨ψ0, hψ0_hom, hψ0_map⟩
    -- Cast `ψ0` along `hNT_eq_tau` and `hNT_eq_sig`
    let ψ : ↥(τ'.normalizerIn T) →* ↥(σ.normalizerIn T) :=
      restrictHom ψ0 (le_of_eq hNT_eq_tau) (fun x hx => (le_of_eq hNT_eq_sig.symm) (ψ0 ⟨x, (le_of_eq hNT_eq_tau) hx⟩).2)
    have hψ_hom : ψ ∈ F.hom (τ'.normalizerIn T) (σ.normalizerIn T) :=
      F.restrict_mem (le_of_eq hNT_eq_tau) (σ.normalizerIn_le T) _ hψ0_hom
    refine ⟨ψ, hψ_hom, ?_⟩
    apply NormalChain.ext
    cases ht : τ'.subgroups with
    | nil => exact absurd ht τ'.nonempty
    | cons a l =>
      cases l with
      | cons b l' => simp [ht] at hTauLen1
      | nil =>
        cases hs : σ.subgroups with
        | nil => exact absurd hs σ.nonempty
        | cons c m =>
          cases m with
          | cons d m' => simp [hs] at hSigLen1
          | nil =>
            simp only [NormalChain.map, ht, List.map_cons, List.map_nil, List.cons.injEq,
              and_true]
            have ha_le : a ≤ τ'.normalizerIn T := by
              have : a = τ'.top := by simp [NormalChain.top, ht]
              rw [this]
              exact NormalChain.top_le_normalizerIn hTauTop
            simp only [ha_le, ↓reduceDIte]
            have ha_bot : a = τ'.bot := by simp [NormalChain.bot, ht]
            have hc_bot : c = σ.bot := by simp [NormalChain.bot, hs]
            rw [hc_bot, ← hψ0_map]
            ext y
            simp only [mem_mapSubgroup, ψ, restrictHom]
            subst ha_bot
            rfl
  | succ n ih =>
    intro T F hPGrp hSat σ τ' hLen hFN hTauTop hIso
    rcases hFN with ⟨hSigTop, hBotFN, hTailTopNorm, hTailFN⟩
    rcases hIso with ⟨e, he, hMap⟩
    have hLenPos : 0 < σ.len := by omega
    have hTauLenPos : 0 < τ'.len := by
      have hml := congrArg (fun c : NormalChain S => c.subgroups.length) hMap
      simp only [NormalChain.map, List.length_map] at hml
      simp only [NormalChain.len] at hLen ⊢
      omega
    -- Step 1: extend `τ'.bot ≃* σ.bot` to `ψ0 : N_T(τ'.bot) →* N_T(σ.bot)`
    have hBotIso : F.IsConjugate τ'.bot σ.bot := by
      have hbot_eq : mapSubgroup e.toMonoidHom τ'.bot (τ'.le_top τ'.bot_mem) = σ.bot := by
        have hhd := congrArg (fun c : NormalChain S => c.bot) hMap
        simp only [NormalChain.bot, NormalChain.map, List.head_map] at hhd
        have hbt : τ'.subgroups.head τ'.nonempty ≤ τ'.top := τ'.le_top τ'.bot_mem
        simpa [NormalChain.bot, hbt] using hhd
      have he_bot : ∀ x (hx : x ∈ τ'.bot), (e.toMonoidHom ⟨x, τ'.le_top τ'.bot_mem hx⟩ : S) ∈ σ.bot := by
        intro x hx
        rw [← hbot_eq]
        exact mem_mapSubgroup.mpr ⟨x, hx, rfl⟩
      let eb_hom : τ'.bot →* σ.bot := restrictHom e.toMonoidHom (τ'.le_top τ'.bot_mem) he_bot
      have heb_hom : eb_hom ∈ F.hom τ'.bot σ.bot :=
        F.restrict_mem (τ'.le_top τ'.bot_mem) (le_trans (σ.le_top σ.bot_mem) hSigTop) he_bot he
      have heb_surj : Function.Surjective eb_hom := by
        rintro ⟨y, hy⟩
        rw [← hbot_eq] at hy
        rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact ⟨MulEquiv.ofBijective eb_hom ⟨F.hom_inj heb_hom, heb_surj⟩, heb_hom⟩
    rcases F.fullyNormalized_extension hPGrp hSat (le_trans (τ'.le_top τ'.bot_mem) hTauTop)
      (le_trans (σ.le_top σ.bot_mem) hSigTop) hBotFN hBotIso with ⟨ψ0, hψ0_hom, hψ0_bot⟩
    -- Set `T0 = N_T(σ.bot)` and `F0 = N_F(σ.bot)`
    let Q0 := σ.bot
    have hQ0ne : Q0 ≠ ⊥ := σ.nontrivial_mem _ σ.bot_mem
    have hQ0T : Q0 ≤ T := le_trans (σ.le_top σ.bot_mem) hSigTop
    let T0 : Subgroup S := (NormalChain.singleton Q0 hQ0ne).normalizerIn T
    have hT0_eq : T0 = normalizerIn T Q0 := by
      ext g; simp [T0, NormalChain.singleton, NormalChain.normalizerIn, normalizerIn]
    let F0 : FusionSystemOn S T0 := F.normalizerSub Q0 hQ0ne hQ0T
    have hF0_sat : F0.IsSaturated p := hNormSat F hPGrp hSat hQ0ne hQ0T hBotFN
    have hT0_p : IsPGroup p T0 :=
      hPGrp.of_injective (Subgroup.inclusion (NormalChain.normalizerIn_le T _))
        (Subgroup.inclusion_injective _)
    -- Transport `τ'.tail` via `ψ0` into `T0`
    have hTauTop_le_Nbot : τ'.top ≤ normalizerIn T τ'.bot :=
      (isNormalSub_iff_le_normalizerIn hTauTop).mp (τ'.normal_in_top _ τ'.bot_mem) |>.2
    have hTailTop_le_Nbot : (τ'.tail hTauLenPos).top ≤ normalizerIn T τ'.bot := by
      have : (τ'.tail hTauLenPos).top = τ'.top := by
        cases ht : τ'.subgroups with
        | nil => exact absurd ht τ'.nonempty
        | cons a l =>
          have hl : l ≠ [] := (τ'.tail hTauLenPos).nonempty |> fun h => by simpa [NormalChain.tail, ht] using h
          simp [NormalChain.tail, NormalChain.top, ht, List.getLast_cons hl]
      rw [this]
      exact hTauTop_le_Nbot
    let τ_tilde : NormalChain S := (τ'.tail hTauLenPos).map ψ0 (F.hom_inj hψ0_hom) hTailTop_le_Nbot
    have htop_tilde_raw : τ_tilde.top = mapSubgroup ψ0 (τ'.tail hTauLenPos).top hTailTop_le_Nbot := by
      simp only [τ_tilde, NormalChain.top, NormalChain.map, List.getLast_map]
      have hT' : (τ'.tail hTauLenPos).subgroups.getLast (τ'.tail hTauLenPos).nonempty ≤ normalizerIn T τ'.bot :=
        hTailTop_le_Nbot
      simp only [hT', ↓reduceDIte]
    have hTauTildeTop : τ_tilde.top ≤ T0 := by
      rw [hT0_eq, htop_tilde_raw]
      exact mapSubgroup_le ψ0 _ _
    -- Show `F0.ChainIso τ_tilde (σ.tail hLenPos)` via `η = e ∘ (ψ0|_{τ'.top})⁻¹`
    have hTailTop_eq_tau : (τ'.tail hTauLenPos).top = τ'.top := by
      cases ht : τ'.subgroups with
      | nil => exact absurd ht τ'.nonempty
      | cons a l =>
        have hl : l ≠ [] := (τ'.tail hTauLenPos).nonempty |> fun h => by simpa [NormalChain.tail, ht] using h
        simp [NormalChain.tail, NormalChain.top, ht, List.getLast_cons hl]
    have hTailTop_eq_sig : (σ.tail hLenPos).top = σ.top := by
      cases hs : σ.subgroups with
      | nil => exact absurd hs σ.nonempty
      | cons a l =>
        have hl : l ≠ [] := (σ.tail hLenPos).nonempty |> fun h => by simpa [NormalChain.tail, hs] using h
        simp [NormalChain.tail, NormalChain.top, hs, List.getLast_cons hl]
    -- Build `ψ0_top : τ'.top ≃* τ_tilde.top` as an `F`-isomorphism
    have hTildeTop_eq : τ_tilde.top = mapSubgroup ψ0 τ'.top hTauTop_le_Nbot := by
      rw [htop_tilde_raw]
      ext y
      simp only [mem_mapSubgroup]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hTailTop_eq_tau ▸ hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hTailTop_eq_tau.symm ▸ hx, rfl⟩
    let ψ0_top_hom : τ'.top →* τ_tilde.top :=
      restrictHom ψ0 hTauTop_le_Nbot (fun x hx => hTildeTop_eq ▸ mem_mapSubgroup.mpr ⟨x, hx, rfl⟩)
    have hψ0_top_F : ψ0_top_hom ∈ F.hom τ'.top τ_tilde.top :=
      F.restrict_mem hTauTop_le_Nbot (le_trans hTauTildeTop (NormalChain.normalizerIn_le T _)) _ hψ0_hom
    have hψ0_top_surj : Function.Surjective ψ0_top_hom := by
      rintro ⟨y, hy⟩
      rw [hTildeTop_eq] at hy
      rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    let e0 : τ'.top ≃* τ_tilde.top := MulEquiv.ofBijective ψ0_top_hom ⟨F.hom_inj hψ0_top_F, hψ0_top_surj⟩
    let eSig : σ.top ≃* (σ.tail hLenPos).top := MulEquiv.subgroupCongr hTailTop_eq_sig.symm
    let η : τ_tilde.top ≃* (σ.tail hLenPos).top := (e0.symm.trans e).trans eSig
    have hη_F : F.IsIso η := by
      have heSig_F : F.IsIso eSig := by
        have h : eSig.toMonoidHom = Subgroup.inclusion (le_of_eq hTailTop_eq_sig.symm) := by ext x; rfl
        rw [IsIso, h]
        exact F.incl_mem _ (le_trans hTailTopNorm (NormalChain.normalizerIn_le T _))
      exact F.comp_mem (F.comp_mem (F.iso_inv_mem e0 hψ0_top_F) he) heSig_F
    -- Crucially, `Q0 ≤ τ_tilde.top` and `Q0 ≤ (σ.tail).top`, and `η(Q0) = Q0`, so `η ∈ F0`!
    have hQ0_le_tilde : Q0 ≤ τ_tilde.top := by
      rw [hTildeTop_eq]
      intro y hy
      have hy' : y ∈ mapSubgroup ψ0 τ'.bot (le_normalizerIn_self (le_trans (τ'.le_top τ'.bot_mem) hTauTop)) := by
        rwa [hψ0_bot]
      rcases mem_mapSubgroup.mp hy' with ⟨x, hx, rfl⟩
      exact mem_mapSubgroup.mpr ⟨x, τ'.le_top τ'.bot_mem hx, rfl⟩
    have hQ0_le_sigtail : Q0 ≤ (σ.tail hLenPos).top := by
      rw [hTailTop_eq_sig]
      exact σ.le_top σ.bot_mem
    have hη_F0 : F0.IsIso η := by
      have hSup1 : τ_tilde.top ⊔ (NormalChain.singleton Q0 hQ0ne).top = τ_tilde.top :=
        sup_eq_left.mpr hQ0_le_tilde
      let ψ_η : ↥(τ_tilde.top ⊔ (NormalChain.singleton Q0 hQ0ne).top) →*
          ↥((σ.tail hLenPos).top ⊔ (NormalChain.singleton Q0 hQ0ne).top) :=
        restrictHom η.toMonoidHom (le_of_eq hSup1)
          (fun x hx => Subgroup.mem_sup_left (η ⟨x, hSup1 ▸ hx⟩).2)
      refine ⟨hTauTildeTop, hTailTopNorm, ψ_η,
        F.restrict_mem (le_of_eq hSup1)
          (sup_le (le_trans hTailTopNorm (NormalChain.normalizerIn_le T _)) hQ0T) _ hη_F,
        fun _ => rfl, ?_⟩
      intro K hK
      simp only [NormalChain.singleton, List.mem_singleton] at hK
      rcases hK with rfl
      have hbot_e : mapSubgroup e.toMonoidHom τ'.bot (τ'.le_top τ'.bot_mem) = Q0 := by
        have hhd := congrArg (fun c : NormalChain S => c.bot) hMap
        simp only [NormalChain.bot, NormalChain.map, List.head_map] at hhd
        have hbt : τ'.subgroups.head τ'.nonempty ≤ τ'.top := τ'.le_top τ'.bot_mem
        simpa [Q0, NormalChain.bot, hbt] using hhd
      ext y
      rw [mem_mapSubgroup]
      simp only [ψ_η, restrictHom, MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ mapSubgroup ψ0 τ'.bot (le_normalizerIn_self (le_trans (τ'.le_top τ'.bot_mem) hTauTop)) := by
          rwa [hψ0_bot]
        rcases mem_mapSubgroup.mp hx' with ⟨r, hr, hrx⟩
        have he0r : e0 ⟨r, τ'.le_top τ'.bot_mem hr⟩ = ⟨x, hQ0_le_tilde hx⟩ := by
          ext; exact hrx
        have hsym : e0.symm ⟨x, hQ0_le_tilde hx⟩ = ⟨r, τ'.le_top τ'.bot_mem hr⟩ := e0.symm_apply_eq.mpr he0r.symm
        change (eSig (e (e0.symm ⟨x, hQ0_le_tilde hx⟩)) : S) ∈ Q0
        rw [hsym]
        exact mem_of_mapSubgroup_eq hbot_e hr
      · intro hy
        have hy' : y ∈ mapSubgroup e.toMonoidHom τ'.bot (τ'.le_top τ'.bot_mem) := by
          rwa [hbot_e]
        rcases mem_mapSubgroup.mp hy' with ⟨r, hr, rfl⟩
        have hxQ0 : (ψ0 ⟨r, le_normalizerIn_self (le_trans (τ'.le_top τ'.bot_mem) hTauTop) hr⟩ : S) ∈ Q0 :=
          mem_of_mapSubgroup_eq hψ0_bot hr
        refine ⟨(ψ0 ⟨r, le_normalizerIn_self (le_trans (τ'.le_top τ'.bot_mem) hTauTop) hr⟩ : S), hxQ0, ?_⟩
        have he0r : e0 ⟨r, τ'.le_top τ'.bot_mem hr⟩ =
            ⟨(ψ0 ⟨r, le_normalizerIn_self (le_trans (τ'.le_top τ'.bot_mem) hTauTop) hr⟩ : S), hQ0_le_tilde hxQ0⟩ := rfl
        have hsym := e0.symm_apply_eq.mpr he0r.symm
        change (eSig (e (e0.symm ⟨_, hQ0_le_tilde hxQ0⟩)) : S) = (e ⟨r, τ'.le_top τ'.bot_mem hr⟩ : S)
        rw [hsym]
        rfl
    have hη_map : τ_tilde.map η.toMonoidHom (NormalChain.mulEquiv_hom_inj η) le_rfl = σ.tail hLenPos := by
      apply NormalChain.ext
      have hTailMap : (τ'.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl).subgroups.tail = (σ.tail hLenPos).subgroups :=
        congrArg (fun c : NormalChain S => c.subgroups.tail) hMap
      have hlen_eq : (τ_tilde.map η.toMonoidHom (NormalChain.mulEquiv_hom_inj η) le_rfl).subgroups.length =
          (σ.tail hLenPos).subgroups.length := by
        rw [← hTailMap, NormalChain.map_length, List.length_tail, NormalChain.map_length]
        simp [NormalChain.tail]
      apply List.ext_getElem hlen_eq
      intro i hi1 hi2
      have hi_tilde : i < τ_tilde.subgroups.length := by simpa using hi1
      have hi_tail : i < (τ'.tail hTauLenPos).subgroups.length := by
        simpa [τ_tilde] using hi_tilde
      have hi_tau : i + 1 < τ'.subgroups.length := by
        simp only [NormalChain.tail, List.length_tail] at hi_tail
        omega
      simp only [NormalChain.map_getElem]
      have htilde_i : τ_tilde.subgroups[i]'hi_tilde =
          mapSubgroup ψ0 ((τ'.tail hTauLenPos).subgroups[i]'hi_tail)
            (le_trans ((τ'.tail hTauLenPos).le_top (List.getElem_mem hi_tail)) hTailTop_le_Nbot) := by
        simp only [τ_tilde, NormalChain.map_getElem]
      have hR_eq : (τ'.tail hTauLenPos).subgroups[i]'hi_tail = τ'.subgroups[i + 1]'hi_tau := by
        simp [NormalChain.tail]
      have hsig_i : (σ.tail hLenPos).subgroups[i]'hi2 =
          mapSubgroup e.toMonoidHom (τ'.subgroups[i + 1]'hi_tau) (τ'.le_top (List.getElem_mem hi_tau)) := by
        have h1 : (σ.tail hLenPos).subgroups[i]'hi2 =
            (τ'.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl).subgroups[i + 1]'(by simpa using hi_tau) := by
          have := congrArg (fun l : List (Subgroup S) => l[i]?) hTailMap
          rw [List.getElem?_eq_getElem hi2] at this
          have htl : (τ'.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl).subgroups.tail[i]? =
              (τ'.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl).subgroups[i + 1]? := List.getElem?_tail
          rw [htl, List.getElem?_eq_getElem (by simpa using hi_tau)] at this
          exact (Option.some.inj this).symm
        rw [h1]
        simp only [NormalChain.map_getElem]
      rw [hsig_i]
      have hR_top : τ'.subgroups[i + 1]'hi_tau ≤ τ'.top := τ'.le_top (List.getElem_mem hi_tau)
      have hR_nbot : τ'.subgroups[i + 1]'hi_tau ≤ normalizerIn T τ'.bot := le_trans hR_top hTauTop_le_Nbot
      have htilde_mem : ∀ z, z ∈ τ_tilde.subgroups[i]'hi_tilde ↔
          ∃ r, ∃ _ : r ∈ τ'.subgroups[i + 1]'hi_tau, (ψ0 ⟨r, hR_nbot ‹_›⟩ : S) = z := by
        intro z
        rw [htilde_i, mem_mapSubgroup]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨r, hR_eq ▸ hr, rfl⟩
        · rintro ⟨r, hr, rfl⟩; exact ⟨r, hR_eq.symm ▸ hr, rfl⟩
      ext y
      simp only [mem_mapSubgroup]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases (htilde_mem z).mp hz with ⟨r, hr, hrz⟩
        have he0r : e0 ⟨r, hR_top hr⟩ = ⟨z, τ_tilde.le_top (List.getElem_mem hi_tilde) hz⟩ := by
          ext; exact hrz
        have hsym := e0.symm_apply_eq.mpr he0r.symm
        refine ⟨r, hr, ?_⟩
        change (e ⟨r, hR_top hr⟩ : S) = (eSig (e (e0.symm ⟨z, τ_tilde.le_top (List.getElem_mem hi_tilde) hz⟩)) : S)
        rw [hsym]
        rfl
      · rintro ⟨r, hr, rfl⟩
        have hz_mem : (ψ0 ⟨r, hR_nbot hr⟩ : S) ∈ τ_tilde.subgroups[i]'hi_tilde :=
          (htilde_mem _).mpr ⟨r, hr, rfl⟩
        refine ⟨(ψ0 ⟨r, hR_nbot hr⟩ : S), hz_mem, ?_⟩
        have he0r : e0 ⟨r, hR_top hr⟩ = ⟨(ψ0 ⟨r, hR_nbot hr⟩ : S), τ_tilde.le_top (List.getElem_mem hi_tilde) hz_mem⟩ := rfl
        have hsym := e0.symm_apply_eq.mpr he0r.symm
        change (eSig (e (e0.symm ⟨_, τ_tilde.le_top (List.getElem_mem hi_tilde) hz_mem⟩)) : S) = (e ⟨r, hR_top hr⟩ : S)
        rw [hsym]
        rfl
    -- Step 2: apply induction hypothesis to `F0`, `σ.tail`, and `τ_tilde`!
    rcases ih F0 hT0_p hF0_sat (σ.tail hLenPos) τ_tilde
      (by have := σ.tail_len hLenPos; omega) hTailFN hTauTildeTop ⟨η, hη_F0, hη_map⟩
      with ⟨ψ1, hψ1_F0, hψ1_map⟩
    -- Step 3: compose `ψ0` restricted to `N_T(τ')` with `ψ1`!
    have hNTau_le_Nbot : τ'.normalizerIn T ≤ normalizerIn T τ'.bot :=
      fun g hg => ⟨hg.1, hg.2 τ'.bot τ'.bot_mem⟩
    have hψ0_into_Ntilde : ∀ x (hx : x ∈ τ'.normalizerIn T),
        (ψ0 ⟨x, hNTau_le_Nbot hx⟩ : S) ∈ τ_tilde.normalizerIn T0 := by
      intro x hx
      refine ⟨hT0_eq.symm ▸ (ψ0 ⟨x, hNTau_le_Nbot hx⟩).2, fun R' hR' y => ?_⟩
      rcases List.mem_map.mp hR' with ⟨R, hRmem, rfl⟩
      have hR_orig : R ∈ τ'.subgroups := List.mem_of_mem_tail hRmem
      have hR_nbot : R ≤ normalizerIn T τ'.bot := le_trans (τ'.le_top hR_orig) hTauTop_le_Nbot
      simp only [hR_nbot, ↓reduceDIte]
      constructor
      · intro hy
        rcases mem_mapSubgroup.mp hy with ⟨r, hr, hreq⟩
        have hxr : x⁻¹ * r * x ∈ R := by
          have h1 := (hx.2 R hR_orig (x⁻¹ * r * x)).mp
          have h2 : x * (x⁻¹ * r * x) * x⁻¹ = r := by group
          rw [h2] at h1
          exact h1 hr
        refine mem_mapSubgroup.mpr ⟨x⁻¹ * r * x, hxr, ?_⟩
        have h1 : (⟨x⁻¹ * r * x, hR_nbot hxr⟩ : normalizerIn T τ'.bot) =
            ⟨x, hNTau_le_Nbot hx⟩⁻¹ * ⟨r, hR_nbot hr⟩ * ⟨x, hNTau_le_Nbot hx⟩ := by ext; rfl
        rw [h1, map_mul, map_mul, map_inv]
        change (ψ0 ⟨x, hNTau_le_Nbot hx⟩ : S)⁻¹ * (ψ0 ⟨r, hR_nbot hr⟩ : S) *
          (ψ0 ⟨x, hNTau_le_Nbot hx⟩ : S) = y
        rw [hreq]
        group
      · intro hy
        rcases mem_mapSubgroup.mp hy with ⟨r, hr, rfl⟩
        have hxr : x * r * x⁻¹ ∈ R := (hx.2 R hR_orig r).mpr hr
        refine mem_mapSubgroup.mpr ⟨x * r * x⁻¹, hxr, ?_⟩
        have h1 : (⟨x * r * x⁻¹, hR_nbot hxr⟩ : normalizerIn T τ'.bot) =
            ⟨x, hNTau_le_Nbot hx⟩ * ⟨r, hR_nbot hr⟩ * ⟨x, hNTau_le_Nbot hx⟩⁻¹ := by ext; rfl
        rw [h1, map_mul, map_mul, map_inv]
        rfl
    let ψ0_res : ↥(τ'.normalizerIn T) →* ↥(τ_tilde.normalizerIn T0) :=
      restrictHom ψ0 hNTau_le_Nbot hψ0_into_Ntilde
    have hψ0_res_F : ψ0_res ∈ F.hom (τ'.normalizerIn T) (τ_tilde.normalizerIn T0) :=
      F.restrict_mem hNTau_le_Nbot (le_trans (τ_tilde.normalizerIn_le T0) (NormalChain.normalizerIn_le T _)) _ hψ0_hom
    -- Extract `ψ1` as a morphism in `F` fixing `Q0`!
    rcases hψ1_F0 with ⟨_, hNsig_le, ψ1_ext, hψ1_ext_F, hψ1_ext_eq, hψ1_pres⟩
    have hψ1_F : ψ1 ∈ F.hom (τ_tilde.normalizerIn T0) ((σ.tail hLenPos).normalizerIn T0) := by
      have hIm1 : ∀ x (hx : x ∈ τ_tilde.normalizerIn T0),
          (ψ1_ext ⟨x, Subgroup.mem_sup_left hx⟩ : S) ∈ (σ.tail hLenPos).normalizerIn T0 := by
        intro x hx
        rw [hψ1_ext_eq ⟨x, hx⟩]
        exact (ψ1 ⟨x, hx⟩).2
      have hres := F.restrict_mem le_sup_left
        (le_trans hNsig_le (NormalChain.normalizerIn_le T _)) hIm1 hψ1_ext_F
      have heq : restrictHom ψ1_ext le_sup_left hIm1 = ψ1 := by
        ext x; exact hψ1_ext_eq x
      rw [← heq]
      exact hres
    have hNsig_eq : (σ.tail hLenPos).normalizerIn T0 = σ.normalizerIn T :=
      (normalizerIn_eq_tail σ hLenPos).symm
    let ψ_raw : ↥(τ'.normalizerIn T) →* ↥((σ.tail hLenPos).normalizerIn T0) := ψ1.comp ψ0_res
    let ψ : ↥(τ'.normalizerIn T) →* ↥(σ.normalizerIn T) :=
      restrictHom ψ_raw le_rfl (fun x hx => hNsig_eq ▸ (ψ_raw ⟨x, hx⟩).2)
    have hψ_F : ψ ∈ F.hom (τ'.normalizerIn T) (σ.normalizerIn T) :=
      F.restrict_mem le_rfl (σ.normalizerIn_le T) _ (F.comp_mem hψ0_res_F hψ1_F)
    refine ⟨ψ, hψ_F, ?_⟩
    -- Verify `ψ` carries `τ'` onto `σ` (head `τ'.bot ↦ Q0 = σ.bot` and tail via `hψ1_map`)
    apply NormalChain.ext
    cases ht : τ'.subgroups with
    | nil => exact absurd ht τ'.nonempty
    | cons a l =>
      cases hs : σ.subgroups with
      | nil => exact absurd hs σ.nonempty
      | cons c m =>
        simp only [NormalChain.map, ht, List.map_cons, List.cons.injEq]
        have ha_bot : a = τ'.bot := by simp [NormalChain.bot, ht]
        have hc_bot : c = Q0 := by simp [Q0, NormalChain.bot, hs]
        have ha_le : a ≤ τ'.normalizerIn T :=
          le_trans (τ'.le_top (ht ▸ List.mem_cons_self ..)) (NormalChain.top_le_normalizerIn hTauTop)
        simp only [ha_le, ↓reduceDIte]
        constructor
        · -- Head: `ψ(τ'.bot) = ψ1(ψ0(τ'.bot)) = ψ1(Q0) = Q0 = σ.bot`
          rw [hc_bot]
          have hQ0_le_Ntilde : Q0 ≤ τ_tilde.normalizerIn T0 :=
            le_trans hQ0_le_tilde (NormalChain.top_le_normalizerIn hTauTildeTop)
          have hψ1_Q0 : mapSubgroup ψ1 Q0 hQ0_le_Ntilde = Q0 := by
            have hp := hψ1_pres Q0 (by simp [NormalChain.singleton])
            ext y
            have hiff : y ∈ mapSubgroup ψ1_ext Q0 (le_trans (NormalChain.le_top _ (by simp [NormalChain.singleton])) le_sup_right) ↔ y ∈ Q0 := by
              rw [hp]
            rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, hψ1_ext_eq ⟨x, hQ0_le_Ntilde hx⟩⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, (hψ1_ext_eq ⟨x, hQ0_le_Ntilde hx⟩).symm⟩
          rw [← hψ1_Q0]
          ext y
          simp only [mem_mapSubgroup, ψ, ψ_raw, ψ0_res, restrictHom, MonoidHom.comp_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx_bot : x ∈ τ'.bot := ha_bot ▸ hx
            have hmem0 : (ψ0 ⟨x, hNTau_le_Nbot (ha_le hx)⟩ : S) ∈ Q0 :=
              mem_of_mapSubgroup_eq hψ0_bot hx_bot
            exact ⟨(ψ0 ⟨x, hNTau_le_Nbot (ha_le hx)⟩ : S), hmem0, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            have hz' : z ∈ mapSubgroup ψ0 τ'.bot (le_normalizerIn_self (le_trans (τ'.le_top τ'.bot_mem) hTauTop)) := by
              rwa [hψ0_bot]
            rcases mem_mapSubgroup.mp hz' with ⟨x, hx, rfl⟩
            exact ⟨x, ha_bot.symm ▸ hx, rfl⟩
        · -- Tail: matches `hψ1_map` via `List.ext_getElem`
          have htail_len : (List.map (fun R => if hR : R ≤ τ'.normalizerIn T then mapSubgroup ψ R hR else ⊥) l).length = m.length := by
            have h1 := congrArg (fun c : NormalChain S => c.subgroups.length) hψ1_map
            rw [NormalChain.map_length] at h1
            simp only [τ_tilde, NormalChain.map_length, NormalChain.tail, ht, hs, List.tail_cons,
              List.length_map] at h1 ⊢
            exact h1
          apply List.ext_getElem htail_len
          intro i hi1 hi2
          have hi_l : i < l.length := by simpa using hi1
          have hi_tau : i + 1 < τ'.subgroups.length := by simp [ht]; omega
          have hi_tail : i < (τ'.tail hTauLenPos).subgroups.length := by
            simp [NormalChain.tail, ht, hi_l]
          have hi_tilde : i < τ_tilde.subgroups.length := by
            simpa [τ_tilde, NormalChain.map_length] using hi_tail
          have hR_orig : l[i]'hi_l ∈ τ'.subgroups := ht ▸ List.mem_cons_of_mem _ (List.getElem_mem hi_l)
          have hR_le_N : l[i]'hi_l ≤ τ'.normalizerIn T :=
            le_trans (τ'.le_top hR_orig) (NormalChain.top_le_normalizerIn hTauTop)
          have hR_nbot : l[i]'hi_l ≤ normalizerIn T τ'.bot := le_trans (τ'.le_top hR_orig) hTauTop_le_Nbot
          have hm_i : m[i]'hi2 = mapSubgroup ψ1 (τ_tilde.subgroups[i]'hi_tilde)
              (le_trans (τ_tilde.le_top (List.getElem_mem hi_tilde)) (NormalChain.top_le_normalizerIn hTauTildeTop)) := by
            have hg := congrArg (fun c : NormalChain S => c.subgroups[i]?) hψ1_map
            rw [List.getElem?_eq_getElem (by simpa using hi_tilde)] at hg
            simp only [NormalChain.map_getElem] at hg
            have hsig_m : (σ.tail hLenPos).subgroups[i]? = some (m[i]'hi2) := by
              simp [NormalChain.tail, hs, List.getElem?_eq_getElem hi2]
            rw [hsig_m] at hg
            exact (Option.some.inj hg).symm
          have htilde_i : τ_tilde.subgroups[i]'hi_tilde = mapSubgroup ψ0 (l[i]'hi_l) hR_nbot := by
            simp only [τ_tilde, NormalChain.map_getElem]
            have heq_el : (τ'.tail hTauLenPos).subgroups[i]'hi_tail = l[i]'hi_l := by
              simp [NormalChain.tail, ht]
            simp only [heq_el]
          rw [List.getElem_map, hm_i]
          simp only [hR_le_N, ↓reduceDIte]
          ext y
          simp only [mem_mapSubgroup, ψ, ψ_raw, ψ0_res, restrictHom, MonoidHom.comp_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨(ψ0 ⟨x, hR_nbot hx⟩ : S), ?_, rfl⟩
            rw [htilde_i]
            exact mem_mapSubgroup.mpr ⟨x, hx, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            rw [htilde_i] at hz
            rcases mem_mapSubgroup.mp hz with ⟨x, hx, rfl⟩
            exact ⟨x, hx, rfl⟩

/-! ## Lemma 2: Centric-radical inclusion (`Q^σ ≤ P`) and centricity equivalence -/

omit [DecidableEq S] in
/-- **AKO Proposition I.4.5(b)**: In a fusion system `E` on a finite `p`-group `T`, every normal
subgroup `Q ⊴ E` is contained in every `E`-centric-radical subgroup `P`. -/
theorem normal_le_centricRadical {T : Subgroup S} (E : FusionSystemOn S T)
    {p : ℕ} [Fact p.Prime] (hPGrp : IsPGroup p T)
    {Q P : Subgroup S} (hQ : E.IsNormalInFusion Q) (hP : P ≤ T)
    (hCent : E.IsCentric P) (hRad : E.IsRadical p P hP) : Q ≤ P := by
  classical
  by_contra hNotLe
  have hPLt : P < P ⊔ Q := lt_of_le_of_ne le_sup_left (fun heq => hNotLe (heq ▸ le_sup_right))
  have hSupT : P ⊔ Q ≤ T := sup_le hP hQ.1
  -- In a finite `p`-group `P ⊔ Q`, `P < N_{P ⊔ Q}(P)`!
  have hSupP : IsPGroup p ↥(P ⊔ Q) :=
    hPGrp.of_injective (Subgroup.inclusion hSupT) (Subgroup.inclusion_injective _)
  let P_in : Subgroup ↥(P ⊔ Q) := P.comap (P ⊔ Q).subtype
  have hP_ne_top : P_in ≠ ⊤ := by
    intro htop
    apply hPLt.ne
    apply le_antisymm le_sup_left
    intro x hx
    have : (⟨x, hx⟩ : ↥(P ⊔ Q)) ∈ P_in := htop.symm ▸ Subgroup.mem_top _
    exact this
  have : Group.IsNilpotent ↥(P ⊔ Q) := hSupP.isNilpotent
  have hlt_norm := Group.normalizerCondition_of_isNilpotent P_in (lt_top_iff_ne_top.mpr hP_ne_top)
  let R : Subgroup S := normalizerIn (P ⊔ Q) P
  have hR_le_N : R ≤ normalizerIn T P := fun g hg => ⟨hSupT hg.1, hg.2⟩
  have hP_lt_R : P < R := by
    rcases IsConcreteLE.exists_of_lt hlt_norm with ⟨⟨x, hxSup⟩, hxNorm, hxNotP⟩
    refine lt_of_le_of_ne (le_normalizerIn_self le_sup_left) (fun hEq => hxNotP ?_)
    have hxR : x ∈ R := by
      refine ⟨hxSup, fun y => ?_⟩
      constructor
      · intro hy
        have hySup : y ∈ P ⊔ Q := by
          have : y = x⁻¹ * (x * y * x⁻¹) * x := by group
          rw [this]
          exact (P ⊔ Q).mul_mem ((P ⊔ Q).mul_mem ((P ⊔ Q).inv_mem hxSup) (Subgroup.mem_sup_left hy)) hxSup
        exact (Subgroup.mem_normalizer_iff.mp hxNorm ⟨y, hySup⟩).mpr hy
      · intro hy
        exact (Subgroup.mem_normalizer_iff.mp hxNorm ⟨y, Subgroup.mem_sup_left hy⟩).mp hy
    have hxP : x ∈ P := hEq ▸ hxR
    exact hxP
  -- Form the image `N` of `R` in `Out_E(P) = Aut_E(P) / Inn(P)`
  let qmap : R →* E.OutGroup P hP :=
    (QuotientGroup.mk' (E.InnGroup P hP)).comp
      ((E.conjToAut P hP).comp (Subgroup.inclusion hR_le_N))
  let N : Subgroup (E.OutGroup P hP) := qmap.range
  -- (1) `N` is a `p`-subgroup
  have hR_p : IsPGroup p R :=
    hPGrp.of_injective (Subgroup.inclusion (le_trans hR_le_N (normalizerIn_le T P)))
      (Subgroup.inclusion_injective _)
  have hN_p : IsPGroup p N := by
    have htop : IsPGroup p (⊤ : Subgroup ↥R) := hR_p.to_subgroup ⊤
    rw [show N = Subgroup.map qmap ⊤ from MonoidHom.range_eq_map qmap]
    exact htop.map qmap
  -- (2) `N` is normal in `Out_E(P)` because every `φ ∈ Aut_E(P)` extends to `P ⊔ Q` fixing `Q`
  have hN_norm : N.Normal := by
    constructor
    rintro n ⟨r, rfl⟩ g
    induction g using QuotientGroup.induction_on with
    | H φ =>
      rcases hQ.2 φ.2 with ⟨ψ, hψ_hom, hψ_ext, hψ_Q⟩
      -- Show `ψ(r) ∈ R = normalizerIn (P ⊔ Q) P` and `φ c_r φ⁻¹ = c_{ψ(r)}`
      have hψr_R : (ψ ⟨r.1, r.2.1⟩ : S) ∈ R := by
        refine ⟨(ψ ⟨r.1, r.2.1⟩).2, fun y => ?_⟩
        constructor
        · intro hyP
          let x : P := φ.1.symm ⟨_, hyP⟩
          have hr_inv_x : r.1⁻¹ * x.1 * r.1 ∈ P := by
            have h1 := (r.2.2 (r.1⁻¹ * x.1 * r.1)).mp
            have h2 : r.1 * (r.1⁻¹ * x.1 * r.1) * r.1⁻¹ = x.1 := by group
            rw [h2] at h1
            exact h1 x.2
          have hcalc : (ψ ⟨r.1⁻¹ * x.1 * r.1, Subgroup.mem_sup_left hr_inv_x⟩ : S) = y := by
            have h1 : (⟨r.1⁻¹ * x.1 * r.1, Subgroup.mem_sup_left hr_inv_x⟩ : ↥(P ⊔ Q)) =
                ⟨r.1, r.2.1⟩⁻¹ * ⟨x.1, Subgroup.mem_sup_left x.2⟩ * ⟨r.1, r.2.1⟩ := by ext; rfl
            have hmap := congrArg (fun u : ↥(P ⊔ Q) => (ψ u : S)) h1
            rw [map_mul, map_mul, map_inv] at hmap
            change (ψ ⟨r.1⁻¹ * x.1 * r.1, Subgroup.mem_sup_left hr_inv_x⟩ : S) =
              (ψ ⟨r.1, r.2.1⟩ : S)⁻¹ * (ψ ⟨x.1, Subgroup.mem_sup_left x.2⟩ : S) *
              (ψ ⟨r.1, r.2.1⟩ : S) at hmap
            rw [hmap, hψ_ext x]
            have hx_val : (φ.1.toMonoidHom x : S) = (ψ ⟨r.1, r.2.1⟩ : S) * y * (ψ ⟨r.1, r.2.1⟩ : S)⁻¹ := by
              simp [x]
            rw [hx_val]
            group
          rw [← hcalc, hψ_ext ⟨r.1⁻¹ * x.1 * r.1, hr_inv_x⟩]
          exact (φ.1 ⟨r.1⁻¹ * x.1 * r.1, hr_inv_x⟩).2
        · intro hyP
          let x : P := φ.1.symm ⟨y, hyP⟩
          have hrx : r.1 * x.1 * r.1⁻¹ ∈ P := (r.2.2 x.1).mpr x.2
          have h1 : (⟨r.1 * x.1 * r.1⁻¹, Subgroup.mem_sup_left hrx⟩ : ↥(P ⊔ Q)) =
              ⟨r.1, r.2.1⟩ * ⟨x.1, Subgroup.mem_sup_left x.2⟩ * ⟨r.1, r.2.1⟩⁻¹ := by ext; rfl
          have hcalc : (ψ ⟨r.1 * x.1 * r.1⁻¹, Subgroup.mem_sup_left hrx⟩ : S) =
              (ψ ⟨r.1, r.2.1⟩ : S) * y * (ψ ⟨r.1, r.2.1⟩ : S)⁻¹ := by
            have hmap := congrArg (fun u : ↥(P ⊔ Q) => (ψ u : S)) h1
            rw [map_mul, map_mul, map_inv] at hmap
            change (ψ ⟨r.1 * x.1 * r.1⁻¹, Subgroup.mem_sup_left hrx⟩ : S) =
              (ψ ⟨r.1, r.2.1⟩ : S) * (ψ ⟨x.1, Subgroup.mem_sup_left x.2⟩ : S) *
              (ψ ⟨r.1, r.2.1⟩ : S)⁻¹ at hmap
            rw [hmap, hψ_ext x]
            simp [x]
          rw [← hcalc, hψ_ext ⟨r.1 * x.1 * r.1⁻¹, hrx⟩]
          exact (φ.1 ⟨r.1 * x.1 * r.1⁻¹, hrx⟩).2
      refine ⟨⟨(ψ ⟨r.1, r.2.1⟩ : S), hψr_R⟩, ?_⟩
      change QuotientGroup.mk' (E.InnGroup P hP) (E.conjToAut P hP ⟨(ψ ⟨r.1, r.2.1⟩ : S), hR_le_N hψr_R⟩) =
        QuotientGroup.mk' (E.InnGroup P hP) φ *
        QuotientGroup.mk' (E.InnGroup P hP) (E.conjToAut P hP ⟨r.1, hR_le_N r.2⟩) *
        (QuotientGroup.mk' (E.InnGroup P hP) φ)⁻¹
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      ext y
      change (ψ ⟨r.1, r.2.1⟩ : S) * (y : S) * (ψ ⟨r.1, r.2.1⟩ : S)⁻¹ =
        (φ.1 (conjAut r.1 (hR_le_N r.2).2 (φ.1.symm y)) : S)
      let x : P := φ.1.symm y
      have hrx : r.1 * x.1 * r.1⁻¹ ∈ P := (r.2.2 x.1).mpr x.2
      have h1 : (⟨r.1 * x.1 * r.1⁻¹, Subgroup.mem_sup_left hrx⟩ : ↥(P ⊔ Q)) =
          ⟨r.1, r.2.1⟩ * ⟨x.1, Subgroup.mem_sup_left x.2⟩ * ⟨r.1, r.2.1⟩⁻¹ := by ext; rfl
      have hcalc := congrArg (fun u : ↥(P ⊔ Q) => (ψ u : S)) h1
      rw [map_mul, map_mul, map_inv] at hcalc
      change (ψ ⟨r.1 * x.1 * r.1⁻¹, Subgroup.mem_sup_left hrx⟩ : S) =
        (ψ ⟨r.1, r.2.1⟩ : S) * (ψ ⟨x.1, Subgroup.mem_sup_left x.2⟩ : S) *
        (ψ ⟨r.1, r.2.1⟩ : S)⁻¹ at hcalc
      rw [hψ_ext ⟨r.1 * x.1 * r.1⁻¹, hrx⟩, hψ_ext x] at hcalc
      have hxy : (φ.1.toMonoidHom x : S) = (y : S) := by simp [x]
      rw [hxy] at hcalc
      exact hcalc.symm
  -- (3) `N = ⊥` by radicality, contradicting `P < R` and `C_T(P) ≤ P`!
  have hN_bot : N = ⊥ := hRad N hN_norm hN_p
  rcases IsConcreteLE.exists_of_lt hP_lt_R with ⟨r, hrR, hrNotP⟩
  have hmem_bot : qmap ⟨r, hrR⟩ ∈ (⊥ : Subgroup (E.OutGroup P hP)) := hN_bot ▸ ⟨⟨r, hrR⟩, rfl⟩
  rw [Subgroup.mem_bot] at hmem_bot
  have hinn : E.conjToAut P hP ⟨r, hR_le_N hrR⟩ ∈ E.InnGroup P hP :=
    (QuotientGroup.eq_one_iff _).mp hmem_bot
  rcases hinn with ⟨g, ⟨⟨y, hyP⟩, rfl⟩, hgy⟩
  have hcent : y⁻¹ * r ∈ centralizerIn T P := by
    refine ⟨T.mul_mem (T.inv_mem (hP hyP)) (hR_le_N hrR).1, fun x hxP => ?_⟩
    have hpt := congrArg (fun (a : E.AutGroup P hP) => (a.1 ⟨x, hxP⟩ : S)) hgy
    change y * x * y⁻¹ = r * x * r⁻¹ at hpt
    calc
      y⁻¹ * r * x = y⁻¹ * (r * x * r⁻¹) * r := by group
      _ = y⁻¹ * (y * x * y⁻¹) * r := by rw [← hpt]
      _ = x * (y⁻¹ * r) := by group
  have hyr_P : y⁻¹ * r ∈ P := hCent.2 P (E.isConjugate_refl hP) hcent
  have hrP : r ∈ P := by
    have := P.mul_mem hyP hyr_P
    simpa [mul_assoc] using this
  exact hrNotP hrP

omit [Fintype S] [DecidableEq S] in
/-- `σ.top` is always a normal subgroup of `N_F(σ)`. -/
lemma top_isNormalIn_normalizerChain {T : Subgroup S} (F : FusionSystemOn S T)
    (σ : NormalChain S) (hTop : σ.top ≤ T) :
    (F.normalizerChain σ hTop).IsNormalInFusion σ.top := by
  refine ⟨NormalChain.top_le_normalizerIn hTop, ?_⟩
  rintro U V φ ⟨hU, hV, ψ, hψ, hExt, hPres⟩
  have hUSup : U ⊔ σ.top ≤ σ.normalizerIn T := sup_le hU (NormalChain.top_le_normalizerIn hTop)
  have hVSup : V ⊔ σ.top ≤ σ.normalizerIn T := sup_le hV (NormalChain.top_le_normalizerIn hTop)
  have hSupIdU : (U ⊔ σ.top) ⊔ σ.top = U ⊔ σ.top := by simp
  have hSupIdV : (V ⊔ σ.top) ⊔ σ.top = V ⊔ σ.top := by simp
  let ψ' : ↥((U ⊔ σ.top) ⊔ σ.top) →* ↥((V ⊔ σ.top) ⊔ σ.top) :=
    restrictHom ψ (le_of_eq hSupIdU) (fun x hx => Subgroup.mem_sup_left (ψ ⟨x, hSupIdU ▸ hx⟩).2)
  refine ⟨ψ, ⟨hUSup, hVSup, ψ',
    F.restrict_mem (le_of_eq hSupIdU)
      (sup_le (le_trans hVSup (σ.normalizerIn_le T)) hTop) _ hψ,
    fun u => rfl, ?_⟩, hExt, hPres σ.top σ.top_mem⟩
  intro K hK
  ext y
  have hiff : y ∈ mapSubgroup ψ K (le_trans (σ.le_top hK) le_sup_right) ↔ y ∈ K := by
    rw [hPres K hK]
  rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
  rfl

omit [DecidableEq S] in
/-- Every `N_F(σ)`-centric-radical subgroup `P` contains `σ.top`. -/
theorem top_le_normalizer_centricRadical {T : Subgroup S} (F : FusionSystemOn S T)
    {p : ℕ} [Fact p.Prime] (hPGrp : IsPGroup p T)
    (σ : NormalChain S) (hTop : σ.top ≤ T)
    {P : Subgroup S} (hP : P ≤ σ.normalizerIn T)
    (hCent : (F.normalizerChain σ hTop).IsCentric P)
    (hRad : (F.normalizerChain σ hTop).IsRadical p P hP) :
    σ.top ≤ P := by
  have hNT_p : IsPGroup p (σ.normalizerIn T) :=
    hPGrp.of_injective (Subgroup.inclusion (σ.normalizerIn_le T))
      (Subgroup.inclusion_injective _)
  exact normal_le_centricRadical (F.normalizerChain σ hTop) hNT_p
    (F.top_isNormalIn_normalizerChain σ hTop) hP hCent hRad

/-- **KLLS Proposition 4.6(1) for `σ.top ≤ P`**: For any fully `F`-normalized chain `σ` and any
`P ≤ N_T(σ)` containing `σ.top`, `P` is `N_F(σ)`-centric if and only if `P` is `F`-centric. -/
theorem centric_iff_normalizer_centric {T : Subgroup S} (F : FusionSystemOn S T)
    {p : ℕ} [Fact p.Prime] (hPGrp : IsPGroup p T) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    (σ : NormalChain S) (hTop : σ.top ≤ T)
    (hFN : IsFullyNormalizedChain σ.len F σ rfl)
    {P : Subgroup S} (hP : P ≤ σ.normalizerIn T) (hTopP : σ.top ≤ P) :
    (F.normalizerChain σ hTop).IsCentric P ↔ F.IsCentric P := by
  constructor
  · intro hCentN
    refine ⟨le_trans hP (σ.normalizerIn_le T), fun Q hConjQ => ?_⟩
    rcases hConjQ with ⟨e, he⟩
    -- Transport `σ` along `e : P ≃* Q` to a chain `τ'` with `τ'.top ≤ Q`
    let τ' : NormalChain S := σ.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) hTopP
    have htop_eq : τ'.top = mapSubgroup e.toMonoidHom σ.top hTopP := by
      simp only [τ', NormalChain.top, NormalChain.map, List.getLast_map]
      have hT' : σ.subgroups.getLast σ.nonempty ≤ P := hTopP
      simp only [hT', ↓reduceDIte]
    have hTauTop : τ'.top ≤ T := by
      have h1 : τ'.top ≤ Q := htop_eq ▸ mapSubgroup_le e.toMonoidHom σ.top hTopP
      exact le_trans h1 (F.hom_le he).2
    -- `τ'` is `F`-isomorphic to `σ` via `e.symm` restricted to `τ'.top`
    have hIsoTau : F.ChainIso τ' σ := by
      have hleQ : τ'.top ≤ Q := htop_eq ▸ mapSubgroup_le e.toMonoidHom σ.top hTopP
      have hIm : ∀ x (hx : x ∈ τ'.top), (e.symm ⟨x, hleQ hx⟩ : S) ∈ σ.top := by
        intro x hx
        rw [htop_eq] at hx
        rcases mem_mapSubgroup.mp hx with ⟨a, ha, rfl⟩
        have : e.symm (e ⟨a, hTopP ha⟩) = ⟨a, hTopP ha⟩ := e.symm_apply_apply _
        change (e.symm (e ⟨a, hTopP ha⟩) : S) ∈ σ.top
        rw [this]
        exact ha
      let f_hom : τ'.top →* σ.top := restrictHom e.symm.toMonoidHom hleQ hIm
      have hf_F : f_hom ∈ F.hom τ'.top σ.top :=
        F.restrict_mem hleQ hTop hIm (F.iso_inv_mem e he)
      have hf_surj : Function.Surjective f_hom := by
        rintro ⟨a, ha⟩
        refine ⟨⟨(e ⟨a, hTopP ha⟩ : S), htop_eq ▸ mem_mapSubgroup.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
        ext
        change (e.symm (e ⟨a, hTopP ha⟩) : S) = a
        simp
      let eTau : τ'.top ≃* σ.top := MulEquiv.ofBijective f_hom ⟨F.hom_inj hf_F, hf_surj⟩
      refine ⟨eTau, hf_F, ?_⟩
      apply NormalChain.ext
      apply List.ext_getElem (by rw [NormalChain.map_length]; exact NormalChain.map_length e.toMonoidHom σ hTopP)
      intro i hi1 hi2
      have hi_t : i < τ'.subgroups.length := by simpa using hi1
      simp only [NormalChain.map_getElem]
      have ht_i : τ'.subgroups[i]'hi_t =
          mapSubgroup e.toMonoidHom (σ.subgroups[i]'hi2) (le_trans (σ.le_top (List.getElem_mem hi2)) hTopP) := by
        simp only [τ', NormalChain.map_getElem]
      have hRP : σ.subgroups[i]'hi2 ≤ P := le_trans (σ.le_top (List.getElem_mem hi2)) hTopP
      have ht_mem : ∀ z, z ∈ τ'.subgroups[i]'hi_t ↔ ∃ x, ∃ _ : x ∈ σ.subgroups[i]'hi2, (e ⟨x, hRP ‹_›⟩ : S) = z := by
        intro z
        rw [ht_i, mem_mapSubgroup]
        rfl
      ext y
      simp only [mem_mapSubgroup]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases (ht_mem z).mp hz with ⟨x, hx, hzx⟩
        have hse : (e.symm (e ⟨x, hRP hx⟩) : S) = x := congrArg Subtype.val (e.symm_apply_apply _)
        have hze : (eTau.toMonoidHom ⟨z, τ'.le_top (List.getElem_mem hi_t) hz⟩ : S) =
            (e.symm (e ⟨x, hRP hx⟩) : S) := by
          change (e.symm ⟨z, _⟩ : S) = (e.symm (e ⟨x, hRP hx⟩) : S)
          exact congrArg (fun u : Q => (e.symm u : S)) (Subtype.ext hzx.symm)
        rw [hze, hse]
        exact hx
      · intro hy
        have hz_mem : (e ⟨y, hRP hy⟩ : S) ∈ τ'.subgroups[i]'hi_t := (ht_mem _).mpr ⟨y, hy, rfl⟩
        refine ⟨(e ⟨y, hRP hy⟩ : S), hz_mem, ?_⟩
        change (e.symm (e ⟨y, hRP hy⟩) : S) = y
        rw [MulEquiv.symm_apply_apply]
    -- By Normal-Chain Extension Lemma, `∃ ψ : N_T(τ') →* N_T(σ)` carrying `τ'` onto `σ`
    rcases normalChain_extension hNormSat σ.len F hPGrp hSat σ τ' rfl hFN hTauTop hIsoTau
      with ⟨ψ, hψ_F, hψ_map⟩
    -- Notice `Q ⊔ C_T(Q) ≤ N_T(τ')` because every element of `Q` normalizes `τ'` (since `P ≤ N_T(σ)`)
    -- and every element of `C_T(Q)` centralizes `Q ≥ τ'.top`, hence normalizes every member of `τ'`!
    have hQ_le_Ntau : Q ≤ τ'.normalizerIn T := by
      intro g hgQ
      refine ⟨(F.hom_le he).2 hgQ, fun R' hR' y => ?_⟩
      rcases List.mem_map.mp hR' with ⟨R, hRmem, rfl⟩
      have hRP : R ≤ P := le_trans (σ.le_top hRmem) hTopP
      simp only [hRP, ↓reduceDIte]
      let g0 : P := e.symm ⟨g, hgQ⟩
      have hg0_norm : g0.1 ∈ σ.normalizerIn T := hP g0.2
      constructor
      · intro hy
        rcases mem_mapSubgroup.mp hy with ⟨x, hx, hxeq⟩
        have hg_inv_x : g0.1⁻¹ * x * g0.1 ∈ R := by
          have h1 := (hg0_norm.2 R hRmem (g0.1⁻¹ * x * g0.1)).mp
          have h2 : g0.1 * (g0.1⁻¹ * x * g0.1) * g0.1⁻¹ = x := by group
          rw [h2] at h1
          exact h1 hx
        refine mem_mapSubgroup.mpr ⟨g0.1⁻¹ * x * g0.1, hg_inv_x, ?_⟩
        have h1 : (⟨g0.1⁻¹ * x * g0.1, hRP hg_inv_x⟩ : P) = g0⁻¹ * ⟨x, hRP hx⟩ * g0 := by ext; rfl
        have hmap := congrArg (fun u : P => (e u : S)) h1
        rw [map_mul, map_mul, map_inv] at hmap
        change (e.toMonoidHom ⟨g0.1⁻¹ * x * g0.1, hRP hg_inv_x⟩ : S) =
          (e g0 : S)⁻¹ * (e ⟨x, hRP hx⟩ : S) * (e g0 : S) at hmap
        rw [hmap]
        have heg0 : (e g0 : S) = g := by simp [g0]
        have hxeq' : (e ⟨x, hRP hx⟩ : S) = g * y * g⁻¹ := hxeq
        rw [heg0, hxeq']
        group
      · intro hy
        rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
        have hgx : g0.1 * x * g0.1⁻¹ ∈ R := (hg0_norm.2 R hRmem x).mpr hx
        refine mem_mapSubgroup.mpr ⟨g0.1 * x * g0.1⁻¹, hgx, ?_⟩
        have h1 : (⟨g0.1 * x * g0.1⁻¹, hRP hgx⟩ : P) = g0 * ⟨x, hRP hx⟩ * g0⁻¹ := by ext; rfl
        have hmap := congrArg (fun u : P => (e u : S)) h1
        rw [map_mul, map_mul, map_inv] at hmap
        have heg0 : (e g0 : S) = g := by simp [g0]
        change (e.toMonoidHom ⟨g0.1 * x * g0.1⁻¹, hRP hgx⟩ : S) =
          (e g0 : S) * (e.toMonoidHom ⟨x, hRP hx⟩ : S) * (e g0 : S)⁻¹ at hmap
        rw [hmap, heg0]
    have hCQ_le_Ntau : centralizerIn T Q ≤ τ'.normalizerIn T := by
      intro g hg
      refine ⟨hg.1, fun R' hR' y => ?_⟩
      have hR'_le_Q : R' ≤ Q := by
        rcases List.mem_map.mp hR' with ⟨R, hRmem, rfl⟩
        simp only [le_trans (σ.le_top hRmem) hTopP, ↓reduceDIte]
        exact mapSubgroup_le e.toMonoidHom R _
      constructor
      · intro hy
        have hc := hg.2 (g * y * g⁻¹) (hR'_le_Q hy)
        have hgy : g⁻¹ * (g * y * g⁻¹) = g⁻¹ * (g * y * g⁻¹) := rfl
        have h1 : g * (g * y * g⁻¹) = (g * y * g⁻¹) * g := hc
        have hy_eq : y = g * y * g⁻¹ := by
          calc
            y = g⁻¹ * (g * y * g⁻¹) * g := by group
            _ = g⁻¹ * ((g * y * g⁻¹) * g) := by group
            _ = g⁻¹ * (g * (g * y * g⁻¹)) := by rw [← h1]
            _ = g * y * g⁻¹ := by group
        rw [hy_eq]
        exact hy
      · intro hy
        rw [hg.2 y (hR'_le_Q hy)]
        simpa [mul_assoc] using hy
    -- Let `P' = ψ(Q) ≤ N_T(σ)`. Then `P'` is `N_F(σ)`-conjugate to `P` via `ψ|_Q ∘ e`!
    let P' : Subgroup S := mapSubgroup ψ Q hQ_le_Ntau
    have hP'_le : P' ≤ σ.normalizerIn T := mapSubgroup_le ψ Q hQ_le_Ntau
    let ψQ_hom : Q →* P' := restrictHom ψ hQ_le_Ntau (fun x hx => mem_mapSubgroup.mpr ⟨x, hx, rfl⟩)
    have hψQ_F : ψQ_hom ∈ F.hom Q P' :=
      F.restrict_mem hQ_le_Ntau (le_trans hP'_le (σ.normalizerIn_le T)) _ hψ_F
    have hψQ_surj : Function.Surjective ψQ_hom := by
      rintro ⟨y, hy⟩
      rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    let eQ : Q ≃* P' := MulEquiv.ofBijective ψQ_hom ⟨F.hom_inj hψQ_F, hψQ_surj⟩
    let ePP' : P ≃* P' := e.trans eQ
    have hTopP' : σ.top ≤ P' := by
      have htop_map : mapSubgroup ψ τ'.top (NormalChain.top_le_normalizerIn hTauTop) = σ.top := by
        have ht := congrArg (fun c : NormalChain S => c.top) hψ_map
        simp only [NormalChain.top, NormalChain.map, List.getLast_map] at ht
        have htl : τ'.subgroups.getLast τ'.nonempty ≤ τ'.normalizerIn T := NormalChain.top_le_normalizerIn hTauTop
        simpa [NormalChain.top, htl] using ht
      rw [← htop_map]
      intro y hy
      rcases mem_mapSubgroup.mp hy with ⟨x, hx, rfl⟩
      have hxQ : x ∈ Q := by
        rw [htop_eq] at hx
        exact mapSubgroup_le e.toMonoidHom σ.top hTopP hx
      exact mem_mapSubgroup.mpr ⟨x, hxQ, rfl⟩
    have hConjN : (F.normalizerChain σ hTop).IsConjugate P P' := by
      refine ⟨ePP', hP, hP'_le, ?_⟩
      have hSup1 : P ⊔ σ.top = P := sup_eq_left.mpr hTopP
      have hSup2 : P' ⊔ σ.top = P' := sup_eq_left.mpr hTopP'
      let ψ_PP' : ↥(P ⊔ σ.top) →* ↥(P' ⊔ σ.top) :=
        restrictHom ePP'.toMonoidHom (le_of_eq hSup1)
          (fun x hx => Subgroup.mem_sup_left (ePP' ⟨x, hSup1 ▸ hx⟩).2)
      refine ⟨ψ_PP', F.restrict_mem (le_of_eq hSup1)
        (sup_le (le_trans hP'_le (σ.normalizerIn_le T)) hTop) _ (F.comp_mem he hψQ_F),
        fun _ => rfl, ?_⟩
      intro K hK
      -- `ψ_PP'(K) = ψ(e(K)) = K` by `hψ_map`!
      have hK_idx := List.mem_iff_getElem.mp hK
      rcases hK_idx with ⟨i, hi, rfl⟩
      have hmap_len : (τ'.map ψ (F.hom_inj hψ_F) (NormalChain.top_le_normalizerIn hTauTop)).subgroups.length =
          σ.subgroups.length := congrArg (fun c : NormalChain S => c.subgroups.length) hψ_map
      have hi_tau : i < τ'.subgroups.length := by
        simp only [NormalChain.map, List.length_map] at hmap_len
        omega
      have hget := congrArg (fun c : NormalChain S => c.subgroups[i]?) hψ_map
      have hR_eq : (τ'.subgroups[i]'hi_tau) = mapSubgroup e.toMonoidHom (σ.subgroups[i]'hi)
          (le_trans (σ.le_top (List.getElem_mem hi)) hTopP) := by
        simp only [τ', NormalChain.map, List.getElem_map,
          le_trans (σ.le_top (List.getElem_mem hi)) hTopP, ↓reduceDIte]
      have hmem_get : (τ'.map ψ (F.hom_inj hψ_F) (NormalChain.top_le_normalizerIn hTauTop)).subgroups[i]? =
          some (mapSubgroup ψ (τ'.subgroups[i]'hi_tau)
            (le_trans (τ'.le_top (List.getElem_mem hi_tau)) (NormalChain.top_le_normalizerIn hTauTop))) := by
        simp [NormalChain.map, List.getElem?_map, List.getElem?_eq_getElem hi_tau,
          le_trans (τ'.le_top (List.getElem_mem hi_tau)) (NormalChain.top_le_normalizerIn hTauTop)]
      rw [hmem_get, List.getElem?_eq_getElem hi] at hget
      have hKe : mapSubgroup ψ (τ'.subgroups[i]'hi_tau)
          (le_trans (τ'.le_top (List.getElem_mem hi_tau)) (NormalChain.top_le_normalizerIn hTauTop)) =
          σ.subgroups[i]'hi := Option.some.inj hget
      ext y
      have hiff : y ∈ mapSubgroup ψ (τ'.subgroups[i]'hi_tau)
          (le_trans (τ'.le_top (List.getElem_mem hi_tau)) (NormalChain.top_le_normalizerIn hTauTop)) ↔
          y ∈ σ.subgroups[i]'hi := by rw [hKe]
      rw [← hiff]
      simp only [mem_mapSubgroup, ψ_PP', restrictHom, ePP', eQ, ψQ_hom]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(e ⟨x, le_trans (σ.le_top (List.getElem_mem hi)) hTopP hx⟩ : S), ?_, rfl⟩
        rw [hR_eq]
        exact mem_mapSubgroup.mpr ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rw [hR_eq] at hz
        rcases mem_mapSubgroup.mp hz with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    -- Now for any `g ∈ C_T(Q)`, `ψ(g) ∈ C_{N_T(σ)}(P') ≤ P' = ψ(Q)`, so `g ∈ Q` by injectivity of `ψ`!
    intro g hgC
    have hψg_cent : (ψ ⟨g, hCQ_le_Ntau hgC⟩ : S) ∈ centralizerIn (σ.normalizerIn T) P' := by
      refine ⟨(ψ ⟨g, hCQ_le_Ntau hgC⟩).2, fun y hyP' => ?_⟩
      rcases mem_mapSubgroup.mp hyP' with ⟨q, hq, rfl⟩
      have hcomm : (⟨g, hCQ_le_Ntau hgC⟩ : τ'.normalizerIn T) * ⟨q, hQ_le_Ntau hq⟩ =
          ⟨q, hQ_le_Ntau hq⟩ * ⟨g, hCQ_le_Ntau hgC⟩ := Subtype.ext (hgC.2 q hq)
      have hmap := congrArg (fun u : τ'.normalizerIn T => (ψ u : S)) hcomm
      rw [map_mul, map_mul] at hmap
      exact hmap
    have hψg_P' : (ψ ⟨g, hCQ_le_Ntau hgC⟩ : S) ∈ P' := hCentN.2 P' hConjN hψg_cent
    rcases mem_mapSubgroup.mp hψg_P' with ⟨q, hq, hqg⟩
    have hinj := F.hom_inj hψ_F (Subtype.ext hqg)
    have hgq : q = g := congrArg Subtype.val hinj
    rwa [← hgq]
  · -- Converse (`F.IsCentric P → (N_F(σ)).IsCentric P`): immediate since `N_F(σ) ⊆ F`!
    intro hCentF
    refine ⟨hP, fun Q hConjQ => ?_⟩
    rcases hConjQ with ⟨e, _, hQ, ψ, hψ, hExt, _⟩
    have heF : F.IsIso e := by
      have hIm : ∀ x (hx : x ∈ P), (ψ ⟨x, Subgroup.mem_sup_left hx⟩ : S) ∈ Q := by
        intro x hx; rw [hExt ⟨x, hx⟩]; exact (e ⟨x, hx⟩).2
      have hres := F.restrict_mem le_sup_left (le_trans hQ (σ.normalizerIn_le T)) hIm hψ
      have heq : restrictHom ψ le_sup_left hIm = e.toMonoidHom := by ext x; exact hExt x
      change e.toMonoidHom ∈ F.hom P Q
      rwa [← heq]
    intro g hg
    exact hCentF.2 Q ⟨e, heF⟩ ⟨σ.normalizerIn_le T hg.1, hg.2⟩

/-! ## Lemma 3: Automorphism-group identification under `σ < P` and chain isomorphisms -/

omit [Fintype S] [DecidableEq S] in
/-- For any `P ≤ N_T(σ)` with `σ.top < P`, appending `P` to `σ` does not change the
automorphism group of `P`: `Aut_{N_F(σ < P)}(P) = Aut_{N_F(σ)}(P)`. -/
theorem autGroup_normalizer_snoc_eq {T : Subgroup S} (F : FusionSystemOn S T)
    (σ : NormalChain S) (hTop : σ.top ≤ T)
    (P : Subgroup S) (hP : P ≤ σ.normalizerIn T) (hLt : σ.top < P) :
    let hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q :=
      fun Q hQ _ hg x hx => ((hP hg).2 Q hQ x).mpr hx
    let τ := σ.snoc P hLt hNorm
    let hPT : P ≤ T := le_trans hP (σ.normalizerIn_le T)
    let hTauTop : τ.top ≤ T := (σ.snoc_top P hLt hNorm).symm ▸ hPT
    let hP_tau : P ≤ τ.normalizerIn T := (σ.snoc_top P hLt hNorm) ▸ NormalChain.top_le_normalizerIn hTauTop
    ∀ γ : P ≃* P,
      γ ∈ (F.normalizerChain τ hTauTop).AutGroup P hP_tau ↔
      γ ∈ (F.normalizerChain σ hTop).AutGroup P hP := by
  intro hNorm τ hPT hTauTop hP_tau γ
  have hSupSig : P ⊔ σ.top = P := sup_eq_left.mpr hLt.le
  have hSupTau : P ⊔ τ.top = P := by rw [σ.snoc_top P hLt hNorm]; exact sup_idem P
  constructor
  · rintro ⟨_, _, ψ, hψ, hExt, hPres⟩
    let ψ_sig : ↥(P ⊔ σ.top) →* ↥(P ⊔ σ.top) :=
      restrictHom ψ (by rw [hSupSig, hSupTau])
        (fun x hx => Subgroup.mem_sup_left (by
          have h1 := hExt ⟨x, hSupSig ▸ hx⟩
          change (ψ ⟨x, _⟩ : S) ∈ P
          rw [h1]
          exact (γ ⟨x, hSupSig ▸ hx⟩).2))
    refine ⟨hP, hP, ψ_sig,
      F.restrict_mem (by rw [hSupSig, hSupTau]) (sup_le hPT hTop) _ hψ,
      fun u => hExt u, ?_⟩
    intro K hK
    have hK_tau : K ∈ τ.subgroups := List.mem_append_left [P] hK
    have hp := hPres K hK_tau
    ext y
    have hiff : y ∈ mapSubgroup ψ K (le_trans (τ.le_top hK_tau) le_sup_right) ↔ y ∈ K := by rw [hp]
    rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
    rfl
  · rintro ⟨_, _, ψ, hψ, hExt, hPres⟩
    let ψ_tau : ↥(P ⊔ τ.top) →* ↥(P ⊔ τ.top) :=
      restrictHom ψ (by rw [hSupTau, hSupSig])
        (fun x hx => Subgroup.mem_sup_left (by
          have h1 := hExt ⟨x, hSupTau ▸ hx⟩
          change (ψ ⟨x, _⟩ : S) ∈ P
          rw [h1]
          exact (γ ⟨x, hSupTau ▸ hx⟩).2))
    refine ⟨hP_tau, hP_tau, ψ_tau,
      F.restrict_mem (by rw [hSupTau, hSupSig]) (sup_le hPT hTauTop) _ hψ,
      fun u => hExt u, ?_⟩
    intro K hK
    rcases List.mem_append.mp hK with hK_sig | hK_P
    · have hp := hPres K hK_sig
      ext y
      have hiff : y ∈ mapSubgroup ψ K (le_trans (σ.le_top hK_sig) le_sup_right) ↔ y ∈ K := by rw [hp]
      rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
      rfl
    · simp only [List.mem_singleton] at hK_P
      rcases hK_P with rfl
      ext y
      simp only [mem_mapSubgroup, ψ_tau, restrictHom]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx1 := hExt ⟨x, hx⟩
        change (ψ ⟨x, _⟩ : S) ∈ K
        rw [hx1]
        exact (γ ⟨x, hx⟩).2
      · intro hy
        refine ⟨(γ.symm ⟨y, hy⟩).1, (γ.symm ⟨y, hy⟩).2, ?_⟩
        have hx1 := hExt (γ.symm ⟨y, hy⟩)
        change (ψ ⟨(γ.symm ⟨y, hy⟩).1, _⟩ : S) = y
        rw [hx1]
        simp

omit [Fintype S] [DecidableEq S] in
/-- Under any `F`-isomorphism `e : τ.top ≃* P` carrying a chain `τ` onto `σ < P`, conjugation
by `e` identifies `Aut_{N_F(τ)}(τ.top)` with `Aut_{N_F(σ)}(P)`. -/
theorem autGroup_normalizer_chainIso_snoc {T : Subgroup S} (F : FusionSystemOn S T)
    (σ τ : NormalChain S) (hSigTop : σ.top ≤ T) (hTauTop : τ.top ≤ T)
    (P : Subgroup S) (hP : P ≤ σ.normalizerIn T) (hLt : σ.top < P)
    (hNorm : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q)
    (e : τ.top ≃* P) (he : F.IsIso e)
    (hMap : τ.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl = σ.snoc P hLt hNorm) :
    ∀ γ : τ.top ≃* τ.top,
      γ ∈ (F.normalizerChain τ hTauTop).AutGroup τ.top (NormalChain.top_le_normalizerIn hTauTop) ↔
      (e.symm.trans (γ.trans e)) ∈ (F.normalizerChain σ hSigTop).AutGroup P hP := by
  intro γ
  let τ' := σ.snoc P hLt hNorm
  have hPT : P ≤ T := le_trans hP (σ.normalizerIn_le T)
  have hTau'Top : τ'.top ≤ T := (σ.snoc_top P hLt hNorm).symm ▸ hPT
  have hP_tau' : P ≤ τ'.normalizerIn T :=
    (σ.snoc_top P hLt hNorm) ▸ NormalChain.top_le_normalizerIn hTau'Top
  rw [← F.autGroup_normalizer_snoc_eq σ hSigTop P hP hLt (e.symm.trans (γ.trans e))]
  have hSup1 : τ.top ⊔ τ.top = τ.top := sup_idem _
  have hSup2 : P ⊔ τ'.top = P := by rw [σ.snoc_top P hLt hNorm]; exact sup_idem _
  have hmem_iff : ∀ K : Subgroup S, K ∈ τ'.subgroups ↔
      ∃ R, ∃ hR : R ∈ τ.subgroups, mapSubgroup e.toMonoidHom R (τ.le_top hR) = K := by
    intro K
    change K ∈ (σ.snoc P hLt hNorm).subgroups ↔ _
    rw [← hMap]
    simp only [NormalChain.map, List.mem_map]
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨R, hR, by simp [τ.le_top hR]⟩
    · rintro ⟨R, hR, rfl⟩
      exact ⟨R, hR, by simp [τ.le_top hR]⟩
  constructor
  · rintro ⟨_, _, ψ, hψ, hExt, hPres⟩
    have hγ_F : F.IsIso γ := by
      have hIm : ∀ x (hx : x ∈ τ.top), (ψ ⟨x, Subgroup.mem_sup_left hx⟩ : S) ∈ τ.top := by
        intro x hx; rw [hExt ⟨x, hx⟩]; exact (γ ⟨x, hx⟩).2
      have hres := F.restrict_mem le_sup_left hTauTop hIm hψ
      have heq : restrictHom ψ le_sup_left hIm = γ.toMonoidHom := by ext x; exact hExt x
      change γ.toMonoidHom ∈ F.hom τ.top τ.top
      rwa [← heq]
    let δ : P ≃* P := e.symm.trans (γ.trans e)
    have hδ_F : F.IsIso δ := F.comp_mem (F.iso_inv_mem e he) (F.comp_mem hγ_F he)
    let ψ_δ : ↥(P ⊔ τ'.top) →* ↥(P ⊔ τ'.top) :=
      restrictHom δ.toMonoidHom (le_of_eq hSup2) (fun x hx => Subgroup.mem_sup_left (δ ⟨x, hSup2 ▸ hx⟩).2)
    refine ⟨hP_tau', hP_tau', ψ_δ,
      F.restrict_mem (le_of_eq hSup2) (sup_le hPT hTau'Top) _ hδ_F,
      fun _ => rfl, ?_⟩
    intro K hK
    rcases (hmem_iff K).mp hK with ⟨R, hR, rfl⟩
    have hR_pres := hPres R hR
    have hγR : mapSubgroup γ.toMonoidHom R (τ.le_top hR) = R := by
      ext y
      have hiff : y ∈ mapSubgroup ψ R (le_trans (τ.le_top hR) le_sup_right) ↔ y ∈ R := by rw [hR_pres]
      rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hExt ⟨x, τ.le_top hR hx⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hExt ⟨x, τ.le_top hR hx⟩).symm⟩
    ext y
    simp only [mem_mapSubgroup, ψ_δ, restrictHom, δ]
    constructor
    · rintro ⟨z, ⟨r, hr, rfl⟩, rfl⟩
      have hsym : e.symm (e ⟨r, τ.le_top hR hr⟩) = ⟨r, τ.le_top hR hr⟩ := e.symm_apply_apply _
      have hγr : (γ ⟨r, τ.le_top hR hr⟩ : S) ∈ R := mem_of_mapSubgroup_eq hγR hr
      refine ⟨(γ ⟨r, τ.le_top hR hr⟩ : S), hγr, ?_⟩
      change (e ⟨(γ ⟨r, τ.le_top hR hr⟩ : S), τ.le_top hR hγr⟩ : S) =
        (e (γ (e.symm (e ⟨r, τ.le_top hR hr⟩))) : S)
      rw [hsym]
    · rintro ⟨r, hr, rfl⟩
      have hr' : r ∈ mapSubgroup γ.toMonoidHom R (τ.le_top hR) := hγR.symm ▸ hr
      rcases mem_mapSubgroup.mp hr' with ⟨x, hx, hxr⟩
      refine ⟨(e ⟨x, τ.le_top hR hx⟩ : S), ⟨x, hx, rfl⟩, ?_⟩
      change (e (γ (e.symm (e ⟨x, τ.le_top hR hx⟩))) : S) = (e ⟨r, τ.le_top hR hr⟩ : S)
      simp only [MulEquiv.symm_apply_apply]
      exact congrArg (fun u : τ.top => (e u : S)) (Subtype.ext hxr)
  · rintro ⟨_, _, ψ, hψ, hExt, hPres⟩
    let δ : P ≃* P := e.symm.trans (γ.trans e)
    have hδ_F : F.IsIso δ := by
      have hIm : ∀ x (hx : x ∈ P), (ψ ⟨x, Subgroup.mem_sup_left hx⟩ : S) ∈ P := by
        intro x hx; rw [hExt ⟨x, hx⟩]; exact (δ ⟨x, hx⟩).2
      have hres := F.restrict_mem le_sup_left hPT hIm hψ
      have heq : restrictHom ψ le_sup_left hIm = δ.toMonoidHom := by ext x; exact hExt x
      change δ.toMonoidHom ∈ F.hom P P
      rwa [← heq]
    have hγ_F : F.IsIso γ := by
      have hcomp := F.comp_mem he (F.comp_mem hδ_F (F.iso_inv_mem e he))
      have heq : (e.trans (δ.trans e.symm)).toMonoidHom = γ.toMonoidHom := by
        ext x; simp [δ]
      rw [IsIso, ← heq]
      exact hcomp
    let ψ_γ : ↥(τ.top ⊔ τ.top) →* ↥(τ.top ⊔ τ.top) :=
      restrictHom γ.toMonoidHom (le_of_eq hSup1) (fun x hx => Subgroup.mem_sup_left (γ ⟨x, hSup1 ▸ hx⟩).2)
    refine ⟨NormalChain.top_le_normalizerIn hTauTop, NormalChain.top_le_normalizerIn hTauTop,
      ψ_γ, F.restrict_mem (le_of_eq hSup1) (sup_le hTauTop hTauTop) _ hγ_F, fun _ => rfl, ?_⟩
    intro R hR
    have hK_mem : mapSubgroup e.toMonoidHom R (τ.le_top hR) ∈ τ'.subgroups :=
      (hmem_iff _).mpr ⟨R, hR, rfl⟩
    have hK_pres := hPres _ hK_mem
    have hδK : mapSubgroup δ.toMonoidHom (mapSubgroup e.toMonoidHom R (τ.le_top hR))
        (mapSubgroup_le e.toMonoidHom R _) = mapSubgroup e.toMonoidHom R (τ.le_top hR) := by
      ext y
      have hiff : y ∈ mapSubgroup ψ (mapSubgroup e.toMonoidHom R (τ.le_top hR))
          (le_trans (τ'.le_top hK_mem) le_sup_right) ↔ y ∈ mapSubgroup e.toMonoidHom R (τ.le_top hR) := by
        rw [hK_pres]
      rw [← hiff, mem_mapSubgroup, mem_mapSubgroup]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hExt ⟨x, mapSubgroup_le e.toMonoidHom R _ hx⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hExt ⟨x, mapSubgroup_le e.toMonoidHom R _ hx⟩).symm⟩
    ext y
    simp only [mem_mapSubgroup, ψ_γ, restrictHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : (e (γ ⟨x, τ.le_top hR hx⟩) : S) ∈ mapSubgroup e.toMonoidHom R (τ.le_top hR) := by
        have h1 : (δ ⟨(e ⟨x, τ.le_top hR hx⟩ : S), mapSubgroup_le e.toMonoidHom R _ (mem_mapSubgroup.mpr ⟨x, hx, rfl⟩)⟩ : S) ∈
            mapSubgroup e.toMonoidHom R (τ.le_top hR) :=
          mem_of_mapSubgroup_eq hδK (mem_mapSubgroup.mpr ⟨x, hx, rfl⟩)
        simpa [δ, MulEquiv.trans_apply] using h1
      rcases mem_mapSubgroup.mp hmem with ⟨r, hr, hre⟩
      have hinj := e.injective (Subtype.ext hre)
      have hreq : r = (γ ⟨x, τ.le_top hR hx⟩ : S) := congrArg Subtype.val hinj
      exact hreq ▸ hr
    · intro hy
      have hey : (e ⟨y, τ.le_top hR hy⟩ : S) ∈ mapSubgroup e.toMonoidHom R (τ.le_top hR) :=
        mem_mapSubgroup.mpr ⟨y, hy, rfl⟩
      rw [← hδK] at hey
      rcases mem_mapSubgroup.mp hey with ⟨z, hzR, hzy⟩
      rcases mem_mapSubgroup.mp hzR with ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      change (e (γ (e.symm (e ⟨x, τ.le_top hR hx⟩))) : S) = (e ⟨y, τ.le_top hR hy⟩ : S) at hzy
      simp only [MulEquiv.symm_apply_apply] at hzy
      exact congrArg Subtype.val (e.injective (Subtype.ext hzy))

/-! ## Complete sets of orbit representatives and Theorem 1 (Master Cancellation) -/

/-- A `Finset` `reps` is a complete irredundant set of `E`-conjugacy class representatives of
`E`-centric subgroups of `T`. -/
structure CentricReps {T : Subgroup S} (E : FusionSystemOn S T) where
  reps : Finset (Subgroup S)
  mem_centric : ∀ P ∈ reps, E.IsCentric P
  pairwise_not_conj : ∀ P ∈ reps, ∀ Q ∈ reps, E.IsConjugate P Q → P = Q
  complete : ∀ P : Subgroup S, E.IsCentric P → ∃ Q ∈ reps, E.IsConjugate P Q

/-- A `Finset` `reps` is a complete irredundant set of fully `F`-normalized representatives of
`F`-isomorphism classes of normal chains in `S_◁(C)` (chains of non-trivial subgroups of `T`). -/
structure ChainReps {T : Subgroup S} (F : FusionSystemOn S T) where
  reps : Finset (NormalChain S)
  mem_top_le : ∀ σ ∈ reps, σ.top ≤ T
  mem_fullyNorm : ∀ σ ∈ reps, IsFullyNormalizedChain σ.len F σ rfl
  pairwise_not_iso : ∀ σ ∈ reps, ∀ τ ∈ reps, F.ChainIso σ τ → σ = τ
  complete : ∀ σ : NormalChain S, σ.top ≤ T → ∃ τ ∈ reps, F.ChainIso σ τ

/-- The global fusion-system invariant `Φ_Ψ(E, α) := ∑_{P ∈ E^c / E} Ψ(E, P, α_P)`. -/
def globalInvariant {p : ℕ} {T : Subgroup S} {K : TwistingSystem S} {A : Type*} [AddCommGroup A]
    (Ψ : LocalInvariant p S K A) (E : FusionSystemOn S T) (α : CompatibleFamily E K)
    (cReps : CentricReps E) : A :=
  ∑ P ∈ cReps.reps.attach, Ψ.eval E P.1 (cReps.mem_centric P.1 P.2).1 (α.atSub P.1)

omit [Fintype S] [DecidableEq S] in
/-- For a singleton chain `(P)` with `P` centric, `Aut_{N_F(P)}(P) = Aut_F(P)`. -/
lemma autGroup_normalizer_singleton_eq {T : Subgroup S} (F : FusionSystemOn S T)
    (P : Subgroup S) (hPne : P ≠ ⊥) (hPT : P ≤ T) :
    let σ := NormalChain.singleton P hPne
    let hP_n : P ≤ σ.normalizerIn T := NormalChain.top_le_normalizerIn (σ := σ) hPT
    ∀ γ : P ≃* P,
      γ ∈ (F.normalizerChain σ hPT).AutGroup P hP_n ↔ γ ∈ F.AutGroup P hPT := by
  intro σ hP_n γ
  have hSup : P ⊔ σ.top = P := sup_idem P
  constructor
  · rintro ⟨_, _, ψ, hψ, hExt, _⟩
    have hIm : ∀ x (hx : x ∈ P), (ψ ⟨x, Subgroup.mem_sup_left hx⟩ : S) ∈ P := by
      intro x hx; rw [hExt ⟨x, hx⟩]; exact (γ ⟨x, hx⟩).2
    have hres := F.restrict_mem le_sup_left hPT hIm hψ
    have heq : restrictHom ψ le_sup_left hIm = γ.toMonoidHom := by ext x; exact hExt x
    change γ.toMonoidHom ∈ F.hom P P
    rwa [← heq]
  · intro hγ
    let ψ : ↥(P ⊔ σ.top) →* ↥(P ⊔ σ.top) :=
      restrictHom γ.toMonoidHom (le_of_eq hSup) (fun x hx => Subgroup.mem_sup_left (γ ⟨x, hSup ▸ hx⟩).2)
    refine ⟨hP_n, hP_n, ψ, F.restrict_mem (le_of_eq hSup) (sup_le hPT hPT) _ hγ, fun _ => rfl, ?_⟩
    intro K hK
    simp only [σ, NormalChain.singleton, List.mem_singleton] at hK
    subst hK
    ext y
    simp only [mem_mapSubgroup, ψ, restrictHom]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (γ ⟨x, hx⟩).2
    · intro hy; exact ⟨(γ.symm ⟨y, hy⟩).1, (γ.symm ⟨y, hy⟩).2, by simp⟩

omit [Fintype S] [DecidableEq S] in
/-- In a non-trivial finite `p`-group `T`, every `F`-centric subgroup is non-trivial (`P ≠ ⊥`). -/
lemma centric_ne_bot {T : Subgroup S} (F : FusionSystemOn S T)
    (hNontriv : T ≠ ⊥) {P : Subgroup S} (hCent : F.IsCentric P) : P ≠ ⊥ := by
  intro hbot
  subst hbot
  have hT_le : T ≤ centralizerIn T ⊥ := fun g hg => ⟨hg, fun x hx => by
    rw [Subgroup.mem_bot.mp hx]; simp⟩
  have hT_bot : T ≤ ⊥ := le_trans hT_le (hCent.2 ⊥ (F.isConjugate_refl bot_le))
  exact hNontriv (le_bot_iff.mp hT_bot)

omit [Fintype S] [DecidableEq S] in
/-- Every `N_F(σ)`-conjugacy class of subgroups `P` with `σ.top ≤ P` has the exact same `Ψ`-value
at `P` under any `N_F(σ)`-isomorphism, and `N_F(σ)`-centricity restricts cleanly. -/
private lemma eval_eq_of_isIso {p : ℕ} {T : Subgroup S} {K : TwistingSystem S} {A : Type*}
    [AddCommGroup A] (Ψ : LocalInvariant p S K A)
    (E : FusionSystemOn S T) (α : CompatibleFamily E K)
    {P Q : Subgroup S} (hP : P ≤ T) (hQ : Q ≤ T) (e : P ≃* Q) (he : E.IsIso e) :
    Ψ.eval E P hP (α.atSub P) = Ψ.eval E Q hQ (α.atSub Q) := by
  rw [← α.compat e he]
  apply Ψ.iso_invariant E E hP hQ (α.atSub Q) e
  intro γ
  constructor
  · intro hγ
    exact E.comp_mem (E.iso_inv_mem e he) (E.comp_mem hγ he)
  · intro hδ
    have hcomp := E.comp_mem he (E.comp_mem hδ (E.iso_inv_mem e he))
    have heq : (e.trans ((e.symm.trans (γ.trans e)).trans e.symm)).toMonoidHom = γ.toMonoidHom := by
      ext x; simp
    change γ.toMonoidHom ∈ E.hom P P
    rw [← heq]
    exact hcomp

/-- Helper: alternating sign `(-1 : ℤ) ^ (n + 1) • x + (-1 : ℤ) ^ n • x = 0`. -/
private lemma zsmul_neg_one_pow_succ_add {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    ((-1 : ℤ) ^ (n + 1)) • x + ((-1 : ℤ) ^ n) • x = 0 := by
  rw [pow_succ, mul_neg_one, neg_zsmul, neg_add_cancel]

omit [Fintype S] [DecidableEq S] in
/-- Helper: if two normal chains `c₁, c₂` map `F`-isomorphically onto the same chain `c₀`,
then `c₁` and `c₂` are `F`-isomorphic. -/
private lemma chainIso_of_map_eq {T : Subgroup S} (F : FusionSystemOn S T)
    {c₁ c₂ c₀ : NormalChain S} {P : Subgroup S}
    {e₁ : c₁.top ≃* c₀.top} {e₂ : c₂.top ≃* P} (eCong : c₀.top ≃* P)
    (he₁ : F.IsIso e₁) (he₂ : F.IsIso e₂) (heCong : F.IsIso eCong)
    (h1 : c₁.map e₁.toMonoidHom (NormalChain.mulEquiv_hom_inj e₁) le_rfl = c₀)
    (h2 : c₂.map e₂.toMonoidHom (NormalChain.mulEquiv_hom_inj e₂) le_rfl = c₀)
    (hCongVal : ∀ u : c₀.top, (eCong u : S) = (u : S)) :
    F.ChainIso c₁ c₂ := by
  let eC : c₁.top ≃* c₂.top := (e₁.trans eCong).trans e₂.symm
  have heC : F.IsIso eC := F.comp_mem (F.comp_mem he₁ heCong) (F.iso_inv_mem e₂ he₂)
  refine ⟨eC, heC, ?_⟩
  have hlen : c₁.subgroups.length = c₂.subgroups.length := by
    have hl1 := (NormalChain.map_length e₁.toMonoidHom c₁ le_rfl).symm.trans
      (congrArg (fun c : NormalChain S => c.subgroups.length) h1)
    have hl2 := (NormalChain.map_length e₂.toMonoidHom c₂ le_rfl).symm.trans
      (congrArg (fun c : NormalChain S => c.subgroups.length) h2)
    exact hl1.trans hl2.symm
  apply NormalChain.ext
  apply List.ext_getElem (by simp [NormalChain.map_length, hlen])
  intro i hi1 hi2
  have hi : i < c₁.subgroups.length := by simpa [NormalChain.map_length] using hi1
  simp only [NormalChain.map_getElem]
  have hg1 := congrArg (fun c : NormalChain S => c.subgroups[i]?) h1
  have hg2 := congrArg (fun c : NormalChain S => c.subgroups[i]?) h2
  rw [← hg2] at hg1
  rw [List.getElem?_eq_getElem (by simpa [NormalChain.map_length] using hi),
    List.getElem?_eq_getElem (by simpa [NormalChain.map_length] using hi2)] at hg1
  simp only [NormalChain.map_getElem] at hg1
  have heq_img := Option.some.inj hg1
  ext z
  simp only [mem_mapSubgroup]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hz : (e₁ ⟨u, c₁.le_top (List.getElem_mem hi) hu⟩ : S) ∈
        mapSubgroup e₂.toMonoidHom (c₂.subgroups[i]'hi2) (c₂.le_top (List.getElem_mem hi2)) := by
      rw [← heq_img]; exact mem_mapSubgroup.mpr ⟨u, hu, rfl⟩
    rcases mem_mapSubgroup.mp hz with ⟨v, hv, hve⟩
    have hsym : e₂.symm (eCong (e₁ ⟨u, c₁.le_top (List.getElem_mem hi) hu⟩)) =
        ⟨v, c₂.le_top (List.getElem_mem hi2) hv⟩ :=
      e₂.symm_apply_eq.mpr (Subtype.ext (by rw [hCongVal]; exact hve.symm))
    change (e₂.symm (eCong (e₁ ⟨u, c₁.le_top (List.getElem_mem hi) hu⟩)) : S) ∈ c₂.subgroups[i]'hi2
    rw [hsym]
    exact hv
  · intro hz
    have hw : (e₂ ⟨z, c₂.le_top (List.getElem_mem hi2) hz⟩ : S) ∈
        mapSubgroup e₁.toMonoidHom (c₁.subgroups[i]'hi) (c₁.le_top (List.getElem_mem hi)) := by
      rw [heq_img]; exact mem_mapSubgroup.mpr ⟨z, hz, rfl⟩
    rcases mem_mapSubgroup.mp hw with ⟨u, hu, hue⟩
    refine ⟨u, hu, ?_⟩
    have hsym : e₂.symm (eCong (e₁ ⟨u, c₁.le_top (List.getElem_mem hi) hu⟩)) =
        ⟨z, c₂.le_top (List.getElem_mem hi2) hz⟩ :=
      e₂.symm_apply_eq.mpr (Subtype.ext (by rw [hCongVal]; exact hue))
    change (e₂.symm (eCong (e₁ ⟨u, c₁.le_top (List.getElem_mem hi) hu⟩)) : S) = z
    rw [hsym]

set_option maxHeartbeats 1200000 in
omit [DecidableEq S] in
/-- **Theorem 1 (Master Alternating-Sum Cancellation Theorem for Saturated Fusion Systems)**:
Let `T ≤ S` be a non-trivial finite `p`-group, `F` a saturated fusion system on `T`, `α` an
`F`-compatible family, and `Ψ` any isomorphism-invariant, radical-vanishing local invariant
with values in an abelian group `A`. Then:
```
  ∑_{σ ∈ [S_◁(C)]} (-1)^|σ| • Φ_Ψ(N_F(σ), α(σ)) = Φ_Ψ(F, α).
```
More strongly, the alternating sum restricted to chains `σ` whose bottom term lies in any
`F`-isomorphism-closed subset `U` containing `F^c` already equals `Φ_Ψ(F, α)` (while the
complementary subsum over chains starting outside `U` vanishes identically). -/
theorem master_alternating_sum_cancellation_filtered
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} {A : Type*} [AddCommGroup A]
    (Ψ : LocalInvariant p S K A) (α : CompatibleFamily F K)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ)))
    (pred : Subgroup S → Prop) [DecidablePred pred]
    (hPredIso : ∀ {P Q : Subgroup S}, F.IsConjugate P Q → (pred P ↔ pred Q)) :
    ∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
      ((-1 : ℤ) ^ σ.1.len) •
        globalInvariant Ψ (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
    ∑ P ∈ cRepsF.reps.attach.filter (fun P => pred P.1),
      Ψ.eval F P.1 (cRepsF.mem_centric P.1 P.2).1 (α.atSub P.1) := by
  classical
  -- Step 1: In each `globalInvariant` for `σ`, drop all `P` not satisfying `σ.top ≤ P`
  -- (since any `P` with `¬ σ.top ≤ P` is non-radical by `top_le_normalizer_centricRadical`,
  -- hence contributes `0` by `Ψ.vanish_of_not_radical`!).
  let term : ∀ (σ : {s // s ∈ chReps.reps}) (P : {Q // Q ∈ (cRepsN σ.1 σ.2).reps}), A :=
    fun σ P =>
      ((-1 : ℤ) ^ σ.1.len) •
        Ψ.eval (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2)) P.1
          ((cRepsN σ.1 σ.2).mem_centric P.1 P.2).1 (α.atSub P.1)
  have hExpand :
      ∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ((-1 : ℤ) ^ σ.1.len) •
          globalInvariant Ψ (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
            (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
      ∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top ≤ P.1),
          term σ P := by
    apply Finset.sum_congr rfl
    intro σ _
    simp only [globalInvariant, CompatibleFamily.restrictToChain, Finset.smul_sum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro P _ hNotIn
    have hNotLe : ¬ σ.1.top ≤ P.1 := by
      intro hle
      exact hNotIn (Finset.mem_filter.mpr ⟨Finset.mem_attach _ P, hle⟩)
    have hNotRad : ¬ (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2)).IsRadical p P.1
        ((cRepsN σ.1 σ.2).mem_centric P.1 P.2).1 := by
      intro hRad
      exact hNotLe (F.top_le_normalizer_centricRadical hPGrp σ.1 (chReps.mem_top_le σ.1 σ.2)
        ((cRepsN σ.1 σ.2).mem_centric P.1 P.2).1 ((cRepsN σ.1 σ.2).mem_centric P.1 P.2) hRad)
    simp only [term]
    rw [Ψ.vanish_of_not_radical _ _ _ _ hNotRad, smul_zero]
  rw [hExpand]
  -- Step 2: Partition the sigma-sum over `(σ, P)` with `σ.top ≤ P` into three disjoint parts:
  --   Part 0: `P = σ.top ∧ σ.len = 0`  (bijects with `cRepsF` satisfying `pred`)
  --   Part B: `P = σ.top ∧ 0 < σ.len`
  --   Part A: `σ.top < P`
  have hSplit :
      ∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top ≤ P.1), term σ P =
      (∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ σ.1.len = 0), term σ P) +
      ((∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ 0 < σ.1.len), term σ P) +
       (∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top < P.1), term σ P)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have hdisj1 : Disjoint
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ σ.1.len = 0))
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ 0 < σ.1.len)) := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      omega
    have hunion1 :
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ σ.1.len = 0)) ∪
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ 0 < σ.1.len)) =
        (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1) := by
      ext P
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, heq, _⟩ | ⟨h, heq, _⟩) <;> exact ⟨h, heq⟩
      · rintro ⟨h, heq⟩
        rcases Nat.eq_zero_or_pos σ.1.len with h0 | hpos
        · exact Or.inl ⟨h, heq, h0⟩
        · exact Or.inr ⟨h, heq, hpos⟩
    have hdisj2 : Disjoint
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1))
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top < P.1)) := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      exact (Finset.mem_filter.mp h2).2.ne (Finset.mem_filter.mp h1).2
    have hunion2 :
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1)) ∪
        ((cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top < P.1)) =
        (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top ≤ P.1) := by
      ext P
      simp only [Finset.mem_union, Finset.mem_filter, le_iff_eq_or_lt]
      tauto
    rw [← add_assoc, ← Finset.sum_union hdisj1, hunion1, ← Finset.sum_union hdisj2, hunion2]
  rw [hSplit]
  -- Flatten Part 0, Part A, and Part B using shared `let` bindings so `Finset.sum_sigma` unifies immediately
  let sFilt : Finset {s // s ∈ chReps.reps} := chReps.reps.attach.filter (fun σ => pred σ.1.bot)
  let tA : (σ : {s // s ∈ chReps.reps}) → Finset {Q // Q ∈ (cRepsN σ.1 σ.2).reps} :=
    fun σ => (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top < P.1)
  let tB : (σ : {s // s ∈ chReps.reps}) → Finset {Q // Q ∈ (cRepsN σ.1 σ.2).reps} :=
    fun σ => (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ 0 < σ.1.len)
  let t0 : (σ : {s // s ∈ chReps.reps}) → Finset {Q // Q ∈ (cRepsN σ.1 σ.2).reps} :=
    fun σ => (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ σ.1.len = 0)
  let setA : Finset (Σ σ : {s // s ∈ chReps.reps}, {Q // Q ∈ (cRepsN σ.1 σ.2).reps}) :=
    sFilt.sigma tA
  let setB : Finset (Σ σ : {s // s ∈ chReps.reps}, {Q // Q ∈ (cRepsN σ.1 σ.2).reps}) :=
    sFilt.sigma tB
  let set0 : Finset (Σ σ : {s // s ∈ chReps.reps}, {Q // Q ∈ (cRepsN σ.1 σ.2).reps}) :=
    sFilt.sigma t0
  have hCancelAB :
      (∑ σ ∈ sFilt, ∑ P ∈ tB σ, term σ P) + (∑ σ ∈ sFilt, ∑ P ∈ tA σ, term σ P) = 0 := by
    have hSumB : (∑ σ ∈ sFilt, ∑ P ∈ tB σ, term σ P) = ∑ y ∈ setB, term y.1 y.2 :=
      (Finset.sum_sigma sFilt tB (fun x => term x.1 x.2)).symm
    have hSumA : (∑ σ ∈ sFilt, ∑ P ∈ tA σ, term σ P) = ∑ x ∈ setA, term x.1 x.2 :=
      (Finset.sum_sigma sFilt tA (fun x => term x.1 x.2)).symm
    rw [hSumB, hSumA]
    -- Show `∑ x ∈ setB, term x.1 x.2 = - ∑ x ∈ setA, term x.1 x.2` via `Finset.sum_bij` from `setA` to `setB`!
    suffices hNeg : ∑ x ∈ setA, (- term x.1 x.2) = ∑ y ∈ setB, term y.1 y.2 by
      rw [← hNeg, Finset.sum_neg_distrib, neg_add_cancel]
    -- Define `Φ(σ, P)` for `(σ, P) ∈ setA`:
    -- Form `σ_ext = σ.snoc P`, take its unique representative `τ ∈ chReps.reps`, and `τ.top` in `cRepsN τ`!
    have hPhi_spec : ∀ x ∈ setA,
        ∃ y ∈ setB,
          (∃ (hLt : x.1.1.top < x.2.1),
            let hP : x.2.1 ≤ x.1.1.normalizerIn T := ((cRepsN x.1.1 x.1.2).mem_centric x.2.1 x.2.2).1
            let hNorm : ∀ Q ∈ x.1.1.subgroups, ∀ g ∈ x.2.1, ∀ z ∈ Q, g * z * g⁻¹ ∈ Q :=
              fun Q hQ g hg z hz => ((hP hg).2 Q hQ z).mpr hz
            F.ChainIso y.1.1 (x.1.1.snoc x.2.1 hLt hNorm)) ∧
          - term x.1 x.2 = term y.1 y.2 := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hσ_filt, hP_filt⟩
      have hPred_σ : pred x.1.1.bot := (Finset.mem_filter.mp hσ_filt).2
      have hLt : x.1.1.top < x.2.1 := (Finset.mem_filter.mp hP_filt).2
      have hSigTop : x.1.1.top ≤ T := chReps.mem_top_le x.1.1 x.1.2
      have hP_centN := (cRepsN x.1.1 x.1.2).mem_centric x.2.1 x.2.2
      have hP_le_N : x.2.1 ≤ x.1.1.normalizerIn T := hP_centN.1
      have hP_centF : F.IsCentric x.2.1 :=
        (F.centric_iff_normalizer_centric hPGrp hSat hNormSat x.1.1 hSigTop
          (chReps.mem_fullyNorm x.1.1 x.1.2) hP_le_N hLt.le).mp hP_centN
      have hNorm : ∀ Q ∈ x.1.1.subgroups, ∀ g ∈ x.2.1, ∀ z ∈ Q, g * z * g⁻¹ ∈ Q :=
        fun Q hQ g hg z hz => ((hP_le_N hg).2 Q hQ z).mpr hz
      let extChain : NormalChain S := x.1.1.snoc x.2.1 hLt hNorm
      have hExtTop : extChain.top ≤ T := by
        rw [x.1.1.snoc_top x.2.1 hLt hNorm]
        exact le_trans hP_le_N (x.1.1.normalizerIn_le T)
      rcases chReps.complete extChain hExtTop with ⟨τ, hτ_mem, e_ext, he_ext, hMap_ext⟩
      -- Invert `e_ext : extChain.top ≃* τ.top` to get `e_ext.symm : τ.top ≃* extChain.top`
      -- and `e : τ.top ≃* x.2.1` carrying `τ` onto `extChain`
      let eCong : extChain.top ≃* x.2.1 := MulEquiv.subgroupCongr (x.1.1.snoc_top x.2.1 hLt hNorm)
      let e : τ.top ≃* x.2.1 := e_ext.symm.trans eCong
      have heCong_F : F.IsIso eCong := by
        have h1 : eCong.toMonoidHom = Subgroup.inclusion (le_of_eq (x.1.1.snoc_top x.2.1 hLt hNorm)) := by
          ext u; rfl
        rw [IsIso, h1]
        exact F.incl_mem _ (le_trans hP_le_N (x.1.1.normalizerIn_le T))
      have he_ext_inv_F : F.IsIso e_ext.symm := F.iso_inv_mem e_ext he_ext
      have he_F : F.IsIso e := F.comp_mem he_ext_inv_F heCong_F
      have hMap_inv_ext : τ.map e_ext.symm.toMonoidHom (NormalChain.mulEquiv_hom_inj e_ext.symm) le_rfl = extChain := by
        have hlen_ext : τ.subgroups.length = extChain.subgroups.length := by
          have hm := congrArg (fun c : NormalChain S => c.subgroups.length) hMap_ext
          simpa [NormalChain.map_length] using hm.symm
        apply NormalChain.ext
        apply List.ext_getElem (by simp [NormalChain.map_length, hlen_ext])
        intro i hi1 hi2
        have hi_tau : i < τ.subgroups.length := by simpa [NormalChain.map_length] using hi1
        simp only [NormalChain.map_getElem]
        have hEq_i : mapSubgroup e_ext.toMonoidHom (extChain.subgroups[i]'hi2)
            (extChain.le_top (List.getElem_mem hi2)) = τ.subgroups[i]'hi_tau := by
          have hg := congrArg (fun c : NormalChain S => c.subgroups[i]?) hMap_ext
          rw [List.getElem?_eq_getElem (by simpa [NormalChain.map_length] using hi2),
            List.getElem?_eq_getElem hi_tau] at hg
          simp only [NormalChain.map_getElem] at hg
          exact Option.some.inj hg
        have hIff_i : ∀ z, z ∈ τ.subgroups[i]'hi_tau ↔
            z ∈ mapSubgroup e_ext.toMonoidHom (extChain.subgroups[i]'hi2)
              (extChain.le_top (List.getElem_mem hi2)) := fun z => by rw [hEq_i]
        ext y
        simp only [mem_mapSubgroup]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rcases mem_mapSubgroup.mp ((hIff_i z).mp hz) with ⟨u, hu, hzu⟩
          have hsym : e_ext.symm ⟨z, τ.le_top (List.getElem_mem hi_tau) hz⟩ =
              ⟨u, extChain.le_top (List.getElem_mem hi2) hu⟩ :=
            e_ext.symm_apply_eq.mpr (Subtype.ext hzu.symm)
          change (e_ext.symm ⟨z, _⟩ : S) ∈ extChain.subgroups[i]'hi2
          rw [hsym]
          exact hu
        · intro hy
          have hz_mem : (e_ext ⟨y, extChain.le_top (List.getElem_mem hi2) hy⟩ : S) ∈ τ.subgroups[i]'hi_tau :=
            (hIff_i _).mpr (mem_mapSubgroup.mpr ⟨y, hy, rfl⟩)
          refine ⟨(e_ext ⟨y, extChain.le_top (List.getElem_mem hi2) hy⟩ : S), hz_mem, ?_⟩
          change (e_ext.symm (e_ext ⟨y, extChain.le_top (List.getElem_mem hi2) hy⟩) : S) = y
          simp
      have hMap_inv : τ.map e.toMonoidHom (NormalChain.mulEquiv_hom_inj e) le_rfl = extChain := by
        rw [← hMap_inv_ext]
        apply NormalChain.ext
        apply List.ext_getElem (by simp [NormalChain.map_length])
        intro i hi1 _
        simp only [NormalChain.map_getElem]
        ext y
        simp only [mem_mapSubgroup]
        rfl
      have hTauLen : τ.len = x.1.1.len + 1 := by
        have hml := congrArg (fun c : NormalChain S => c.len) hMap_inv
        simp only [NormalChain.map_len] at hml
        rw [hml]
        exact x.1.1.snoc_len x.2.1 hLt hNorm
      -- `τ.bot` is `F`-conjugate to `extChain.bot = x.1.1.bot`, so `pred τ.bot` holds!
      have hPred_τ : pred τ.bot := by
        have hbot_eq : mapSubgroup e.toMonoidHom τ.bot (τ.le_top τ.bot_mem) = x.1.1.bot := by
          have hhd := congrArg (fun c : NormalChain S => c.bot) hMap_inv
          simp only [NormalChain.map_bot] at hhd
          rw [hhd]
          exact x.1.1.snoc_bot x.2.1 hLt hNorm
        have he_bot : ∀ u (hu : u ∈ τ.bot), (e.toMonoidHom ⟨u, τ.le_top τ.bot_mem hu⟩ : S) ∈ x.1.1.bot := by
          intro u hu; rw [← hbot_eq]; exact mem_mapSubgroup.mpr ⟨u, hu, rfl⟩
        let eb_hom : τ.bot →* x.1.1.bot := restrictHom e.toMonoidHom (τ.le_top τ.bot_mem) he_bot
        have heb_F : eb_hom ∈ F.hom τ.bot x.1.1.bot :=
          F.restrict_mem (τ.le_top τ.bot_mem) (le_trans (x.1.1.le_top x.1.1.bot_mem) hSigTop) he_bot he_F
        have heb_surj : Function.Surjective eb_hom := by
          rintro ⟨v, hv⟩
          rw [← hbot_eq] at hv
          rcases mem_mapSubgroup.mp hv with ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, rfl⟩
        have hConjBot : F.IsConjugate τ.bot x.1.1.bot :=
          ⟨MulEquiv.ofBijective eb_hom ⟨F.hom_inj heb_F, heb_surj⟩, heb_F⟩
        exact (hPredIso hConjBot).mpr hPred_σ
      -- `τ.top` is `F`-centric (conjugate to `x.2.1`), hence `N_F(τ)`-centric!
      have hTauTop_centF : F.IsCentric τ.top := by
        refine ⟨chReps.mem_top_le τ hτ_mem, fun Q hQ => ?_⟩
        exact hP_centF.2 Q (F.isConjugate_trans ⟨e.symm, F.iso_inv_mem e he_F⟩ hQ)
      have hTauTop_centN : (F.normalizerChain τ (chReps.mem_top_le τ hτ_mem)).IsCentric τ.top :=
        (F.centric_iff_normalizer_centric hPGrp hSat hNormSat τ (chReps.mem_top_le τ hτ_mem)
          (chReps.mem_fullyNorm τ hτ_mem)
          (NormalChain.top_le_normalizerIn (chReps.mem_top_le τ hτ_mem)) le_rfl).mpr hTauTop_centF
      -- In `N_F(τ)`, `τ.top` is normal, so the ONLY subgroup `N_F(τ)`-conjugate to `τ.top` is `τ.top` itself!
      rcases (cRepsN τ hτ_mem).complete τ.top hTauTop_centN with ⟨Q_rep, hQ_mem, eQ, heQ⟩
      have hQ_eq : Q_rep = τ.top := by
        rcases heQ with ⟨_, _, ψq, _, hExtq, hPresq⟩
        have htop_pres := hPresq τ.top τ.top_mem
        rw [← htop_pres]
        ext z
        simp only [mem_mapSubgroup]
        constructor
        · intro hz
          refine ⟨(eQ.symm ⟨z, hz⟩).1, (eQ.symm ⟨z, hz⟩).2, ?_⟩
          rw [hExtq (eQ.symm ⟨z, hz⟩)]
          simp
        · rintro ⟨u, hu, rfl⟩
          rw [hExtq ⟨u, hu⟩]
          exact (eQ ⟨u, hu⟩).2
      have hTauTop_in_reps : τ.top ∈ (cRepsN τ hτ_mem).reps := hQ_eq ▸ hQ_mem
      let y : Σ σ : {s // s ∈ chReps.reps}, {Q // Q ∈ (cRepsN σ.1 σ.2).reps} :=
        ⟨⟨τ, hτ_mem⟩, ⟨τ.top, hTauTop_in_reps⟩⟩
      have hy_mem : y ∈ setB := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPred_τ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl, show 0 < τ.len by omega⟩⟩
      -- Check `- term x.1 x.2 = term y.1 y.2`!
      have hEvalEq :
          Ψ.eval (F.normalizerChain τ (chReps.mem_top_le τ hτ_mem)) τ.top
            ((cRepsN τ hτ_mem).mem_centric τ.top hTauTop_in_reps).1 (α.atSub τ.top) =
          Ψ.eval (F.normalizerChain x.1.1 hSigTop) x.2.1 hP_le_N (α.atSub x.2.1) := by
        rw [← α.compat e he_F]
        exact Ψ.iso_invariant
          (F.normalizerChain τ (chReps.mem_top_le τ hτ_mem))
          (F.normalizerChain x.1.1 hSigTop)
          ((cRepsN τ hτ_mem).mem_centric τ.top hTauTop_in_reps).1
          hP_le_N (α.atSub x.2.1) e
          (F.autGroup_normalizer_chainIso_snoc x.1.1 τ hSigTop (chReps.mem_top_le τ hτ_mem)
            x.2.1 hP_le_N hLt hNorm e he_F hMap_inv)
      have hTermEq : - term x.1 x.2 = term y.1 y.2 := by
        simp only [term, y]
        rw [hEvalEq, hTauLen, pow_succ, mul_neg_one, neg_zsmul]
      refine ⟨y, hy_mem, ⟨hLt, ⟨e_ext.symm, he_ext_inv_F, hMap_inv_ext⟩⟩, hTermEq⟩
    -- Use `Classical.choose` to extract the map `Φ : setA → setB` and prove bijectivity!
    refine Finset.sum_bij (fun x hx => (hPhi_spec x hx).choose)
      (fun x hx => (hPhi_spec x hx).choose_spec.1)
      ?_ ?_ (fun x hx => (hPhi_spec x hx).choose_spec.2.2)
    · -- Injectivity of `Φ`
      intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := (hPhi_spec x₁ hx₁).choose_spec.2.1
      have h2 := (hPhi_spec x₂ hx₂).choose_spec.2.1
      rw [hEq] at h1
      rcases h1 with ⟨hLt₁, e₁, he₁, hMap₁⟩
      rcases h2 with ⟨hLt₂, e₂, he₂, hMap₂⟩
      -- `e12 : x₁.2.1 ≃* x₂.2.1` carries `x₁.1.snoc x₁.2.1` onto `x₂.1.snoc x₂.2.1`!
      have hNorm₁ : ∀ Q ∈ x₁.1.1.subgroups, ∀ g ∈ x₁.2.1, ∀ z ∈ Q, g * z * g⁻¹ ∈ Q :=
        fun Q hQ g hg z hz => (((cRepsN x₁.1.1 x₁.1.2).mem_centric x₁.2.1 x₁.2.2).1 hg |>.2 Q hQ z).mpr hz
      have hNorm₂ : ∀ Q ∈ x₂.1.1.subgroups, ∀ g ∈ x₂.2.1, ∀ z ∈ Q, g * z * g⁻¹ ∈ Q :=
        fun Q hQ g hg z hz => (((cRepsN x₂.1.1 x₂.1.2).mem_centric x₂.2.1 x₂.2.2).1 hg |>.2 Q hQ z).mpr hz
      let eCong1 : x₁.2.1 ≃* (x₁.1.1.snoc x₁.2.1 hLt₁ hNorm₁).top :=
        MulEquiv.subgroupCongr (x₁.1.1.snoc_top x₁.2.1 hLt₁ hNorm₁).symm
      let eCong2 : (x₂.1.1.snoc x₂.2.1 hLt₂ hNorm₂).top ≃* x₂.2.1 :=
        MulEquiv.subgroupCongr (x₂.1.1.snoc_top x₂.2.1 hLt₂ hNorm₂)
      let e12 : x₁.2.1 ≃* x₂.2.1 := (eCong1.trans e₁.symm).trans (e₂.trans eCong2)
      have heCong1_F : F.IsIso eCong1 := by
        have h1 : eCong1.toMonoidHom = Subgroup.inclusion (le_of_eq (x₁.1.1.snoc_top x₁.2.1 hLt₁ hNorm₁).symm) := by
          ext u; rfl
        rw [IsIso, h1]
        have hTopLe : (x₁.1.1.snoc x₁.2.1 hLt₁ hNorm₁).top ≤ T := by
          rw [x₁.1.1.snoc_top]
          exact le_trans ((cRepsN x₁.1.1 x₁.1.2).mem_centric x₁.2.1 x₁.2.2).1 (x₁.1.1.normalizerIn_le T)
        exact F.incl_mem _ hTopLe
      have heCong2_F : F.IsIso eCong2 := by
        have h1 : eCong2.toMonoidHom = Subgroup.inclusion (le_of_eq (x₂.1.1.snoc_top x₂.2.1 hLt₂ hNorm₂)) := by
          ext u; rfl
        rw [IsIso, h1]
        exact F.incl_mem _ (le_trans ((cRepsN x₂.1.1 x₂.1.2).mem_centric x₂.2.1 x₂.2.2).1 (x₂.1.1.normalizerIn_le T))
      have he12_F : F.IsIso e12 :=
        F.comp_mem (F.comp_mem heCong1_F (F.iso_inv_mem e₁ he₁)) (F.comp_mem he₂ heCong2_F)
      have hLenEq1 : (hPhi_spec x₂ hx₂).choose.1.1.subgroups.length = x₁.1.1.subgroups.length + 1 := by
        have hm1 := (NormalChain.map_length e₁.toMonoidHom _ le_rfl).symm.trans
          (congrArg (fun c : NormalChain S => c.subgroups.length) hMap₁)
        simp only [NormalChain.snoc, List.length_append, List.length_singleton] at hm1
        exact hm1
      have hLenEq2 : (hPhi_spec x₂ hx₂).choose.1.1.subgroups.length = x₂.1.1.subgroups.length + 1 := by
        have hm2 := (NormalChain.map_length e₂.toMonoidHom _ le_rfl).symm.trans
          (congrArg (fun c : NormalChain S => c.subgroups.length) hMap₂)
        simp only [NormalChain.snoc, List.length_append, List.length_singleton] at hm2
        exact hm2
      have hSnocMap : ∀ i (hi : i < x₁.1.1.subgroups.length),
          i < x₂.1.1.subgroups.length ∧
          mapSubgroup e12.toMonoidHom (x₁.1.1.subgroups[i]'hi)
            (le_trans (x₁.1.1.le_top (List.getElem_mem hi)) hLt₁.le) =
          x₂.1.1.subgroups[i]'(by omega) := by
        intro i hi
        have hi2 : i < x₂.1.1.subgroups.length := by omega
        have hi_tau : i < (hPhi_spec x₂ hx₂).choose.1.1.subgroups.length := by omega
        refine ⟨hi2, ?_⟩
        have hg1 := congrArg (fun c : NormalChain S => c.subgroups[i]?) hMap₁
        have hg2 := congrArg (fun c : NormalChain S => c.subgroups[i]?) hMap₂
        have hLHS1 : ((hPhi_spec x₂ hx₂).choose.1.1.map e₁.toMonoidHom (NormalChain.mulEquiv_hom_inj e₁) le_rfl).subgroups[i]? =
            some (mapSubgroup e₁.toMonoidHom ((hPhi_spec x₂ hx₂).choose.1.1.subgroups[i]'hi_tau)
              ((hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau))) := by
          rw [List.getElem?_eq_getElem (by simpa [NormalChain.map_length] using hi_tau)]
          simp only [NormalChain.map_getElem]
        have hLHS2 : ((hPhi_spec x₂ hx₂).choose.1.1.map e₂.toMonoidHom (NormalChain.mulEquiv_hom_inj e₂) le_rfl).subgroups[i]? =
            some (mapSubgroup e₂.toMonoidHom ((hPhi_spec x₂ hx₂).choose.1.1.subgroups[i]'hi_tau)
              ((hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau))) := by
          rw [List.getElem?_eq_getElem (by simpa [NormalChain.map_length] using hi_tau)]
          simp only [NormalChain.map_getElem]
        have hRHS1 : (x₁.1.1.snoc x₁.2.1 hLt₁ hNorm₁).subgroups[i]? = some (x₁.1.1.subgroups[i]'hi) := by
          simp [NormalChain.snoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
        have hRHS2 : (x₂.1.1.snoc x₂.2.1 hLt₂ hNorm₂).subgroups[i]? = some (x₂.1.1.subgroups[i]'hi2) := by
          simp [NormalChain.snoc, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2]
        rw [hLHS1, hRHS1] at hg1
        rw [hLHS2, hRHS2] at hg2
        have hE1 := Option.some.inj hg1
        have hE2 := Option.some.inj hg2
        rw [← hE2]
        ext y
        simp only [mem_mapSubgroup]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hz_map : z ∈ mapSubgroup e₁.toMonoidHom ((hPhi_spec x₂ hx₂).choose.1.1.subgroups[i]'hi_tau)
              ((hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau)) := hE1.symm ▸ hz
          rcases mem_mapSubgroup.mp hz_map with ⟨u, hu, hzu⟩
          have hsym : e₁.symm (eCong1 ⟨z, le_trans (x₁.1.1.le_top (List.getElem_mem hi)) hLt₁.le hz⟩) =
              ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ :=
            e₁.symm_apply_eq.mpr (Subtype.ext hzu.symm)
          refine ⟨u, hu, ?_⟩
          change (e₂ ⟨u, _⟩ : S) = (e₂ (e₁.symm (eCong1 ⟨z, _⟩)) : S)
          rw [hsym]
        · rintro ⟨u, hu, rfl⟩
          have hz : (e₁ ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ : S) ∈ x₁.1.1.subgroups[i]'hi := by
            rw [← hE1]; exact mem_mapSubgroup.mpr ⟨u, hu, rfl⟩
          refine ⟨(e₁ ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ : S), hz, ?_⟩
          have hcong : eCong1 ⟨(e₁ ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ : S),
              le_trans (x₁.1.1.le_top (List.getElem_mem hi)) hLt₁.le hz⟩ =
              e₁ ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ :=
            Subtype.ext rfl
          have heq_in : e₁.symm (eCong1 ⟨(e₁ ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ : S),
              le_trans (x₁.1.1.le_top (List.getElem_mem hi)) hLt₁.le hz⟩) =
              ⟨u, (hPhi_spec x₂ hx₂).choose.1.1.le_top (List.getElem_mem hi_tau) hu⟩ := by
            rw [hcong, e₁.symm_apply_apply]
          exact congrArg (fun v => (e₂ v : S)) heq_in
      -- First deduce `x₁.1 = x₂.1` from `chReps.pairwise_not_iso`!
      have hLenEq : x₁.1.1.subgroups.length = x₂.1.1.subgroups.length := by omega
      have hTopMap : mapSubgroup e12.toMonoidHom x₁.1.1.top hLt₁.le = x₂.1.1.top := by
        have hpos : 0 < x₁.1.1.subgroups.length := List.length_pos_of_ne_nil x₁.1.1.nonempty
        have hidx : x₁.1.1.subgroups.length - 1 < x₁.1.1.subgroups.length := Nat.sub_lt hpos Nat.one_pos
        have h1 := (hSnocMap (x₁.1.1.subgroups.length - 1) hidx).2
        have ht1 : x₁.1.1.subgroups[x₁.1.1.subgroups.length - 1]'hidx = x₁.1.1.top :=
          (List.getLast_eq_getElem x₁.1.1.nonempty).symm
        have ht2 : x₂.1.1.subgroups[x₁.1.1.subgroups.length - 1]'(by omega) = x₂.1.1.top := by
          simp only [NormalChain.top, List.getLast_eq_getElem]
          congr 1
          omega
        rw [← ht2, ← h1]
        ext z
        simp only [mem_mapSubgroup]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, ht1.symm ▸ hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, ht1 ▸ hu, rfl⟩
      have hChainIso12 : F.ChainIso x₁.1.1 x₂.1.1 := by
        have hImTop : ∀ u (hu : u ∈ x₁.1.1.top), (e12.toMonoidHom ⟨u, hLt₁.le hu⟩ : S) ∈ x₂.1.1.top := by
          intro u hu; rw [← hTopMap]; exact mem_mapSubgroup.mpr ⟨u, hu, rfl⟩
        let eTop_hom : x₁.1.1.top →* x₂.1.1.top := restrictHom e12.toMonoidHom hLt₁.le hImTop
        have heTop_F : eTop_hom ∈ F.hom x₁.1.1.top x₂.1.1.top :=
          F.restrict_mem hLt₁.le (chReps.mem_top_le x₂.1.1 x₂.1.2) hImTop he12_F
        have heTop_surj : Function.Surjective eTop_hom := by
          rintro ⟨v, hv⟩
          rw [← hTopMap] at hv
          rcases mem_mapSubgroup.mp hv with ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, rfl⟩
        let eTop : x₁.1.1.top ≃* x₂.1.1.top :=
          MulEquiv.ofBijective eTop_hom ⟨F.hom_inj heTop_F, heTop_surj⟩
        refine ⟨eTop, heTop_F, ?_⟩
        apply NormalChain.ext
        apply List.ext_getElem (by simp [NormalChain.map_length, hLenEq])
        intro i hi1 hi2
        have hi : i < x₁.1.1.subgroups.length := by simpa [NormalChain.map_length] using hi1
        simp only [NormalChain.map_getElem]
        have hStep := (hSnocMap i hi).2
        rw [← hStep]
        ext y
        simp only [mem_mapSubgroup]
        rfl
      have hSigEq : x₁.1.1 = x₂.1.1 :=
        chReps.pairwise_not_iso x₁.1.1 x₁.1.2 x₂.1.1 x₂.1.2 hChainIso12
      -- Now `e12 : x₁.2.1 ≃* x₂.2.1` preserves every member of `x₁.1.1 = x₂.1.1`, hence lies in `N_F(x₁.1.1)`!
      cases x₁ with
      | mk σ₁ P₁ =>
        cases x₂ with
        | mk σ₂ P₂ =>
          have hσ_sub : σ₁ = σ₂ := Subtype.ext hSigEq
          subst hσ_sub
          have hConjP : (F.normalizerChain σ₁.1 (chReps.mem_top_le σ₁.1 σ₁.2)).IsConjugate P₁.1 P₂.1 := by
            have hP₁_le := ((cRepsN σ₁.1 σ₁.2).mem_centric P₁.1 P₁.2).1
            have hP₂_le := ((cRepsN σ₁.1 σ₁.2).mem_centric P₂.1 P₂.2).1
            have hSup1 : P₁.1 ⊔ σ₁.1.top = P₁.1 := sup_eq_left.mpr hLt₁.le
            have hSup2 : P₂.1 ⊔ σ₁.1.top = P₂.1 := sup_eq_left.mpr hLt₂.le
            let ψ12 : ↥(P₁.1 ⊔ σ₁.1.top) →* ↥(P₂.1 ⊔ σ₁.1.top) :=
              restrictHom e12.toMonoidHom (le_of_eq hSup1)
                (fun x hx => Subgroup.mem_sup_left (e12 ⟨x, hSup1 ▸ hx⟩).2)
            refine ⟨e12, hP₁_le, hP₂_le, ψ12,
              F.restrict_mem (le_of_eq hSup1)
                (sup_le (le_trans hP₂_le (σ₁.1.normalizerIn_le T)) (chReps.mem_top_le σ₁.1 σ₁.2)) _ he12_F,
              fun _ => rfl, ?_⟩
            intro K hK
            rcases List.mem_iff_getElem.mp hK with ⟨i, hi, rfl⟩
            have hStep : mapSubgroup e12.toMonoidHom (σ₁.1.subgroups[i]'hi)
                (le_trans (σ₁.1.le_top (List.getElem_mem hi)) hLt₁.le) = σ₁.1.subgroups[i]'hi :=
              (hSnocMap i hi).2
            ext y
            conv_rhs => rw [← hStep]
            simp only [mem_mapSubgroup]
            rfl
          have hP_eq : P₁.1 = P₂.1 :=
            (cRepsN σ₁.1 σ₁.2).pairwise_not_conj P₁.1 P₁.2 P₂.1 P₂.2 hConjP
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hP_eq))
    · -- Surjectivity of `Φ`: for any `y = (τ, τ.top) ∈ setB`, drop `τ.top` to `τ' = τ.dropLast`,
      -- transport `τ'` to its fully `F`-normalized rep `σ ∈ chReps.reps` via `normalChain_extension`!
      intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hτ_filt, hP_filt⟩
      have hPred_τ : pred y.1.1.bot := (Finset.mem_filter.mp hτ_filt).2
      rcases (Finset.mem_filter.mp hP_filt).2 with ⟨hTopEq, hLenPos⟩
      let τ : NormalChain S := y.1.1
      have hTauTop : τ.top ≤ T := chReps.mem_top_le τ y.1.2
      let τ' : NormalChain S := τ.dropLast hLenPos
      have hTau'Top_lt : τ'.top < τ.top := τ.dropLast_top_lt hLenPos
      have hTau'Top : τ'.top ≤ T := le_trans hTau'Top_lt.le hTauTop
      -- Find the unique fully `F`-normalized representative `σ ∈ chReps.reps` isomorphic to `τ'`
      rcases chReps.complete τ' hTau'Top with ⟨σ, hσ_mem, hIso_τ'σ⟩
      have hSigTop : σ.top ≤ T := chReps.mem_top_le σ hσ_mem
      -- By Normal-Chain Extension Lemma, `∃ ψ : N_T(τ') →* N_T(σ)` carrying `τ'` onto `σ`!
      rcases normalChain_extension hNormSat σ.len F hPGrp hSat σ τ' rfl
        (chReps.mem_fullyNorm σ hσ_mem) hTau'Top hIso_τ'σ with ⟨ψ, hψ_F, hψ_map⟩
      -- Crucially, `τ.top ≤ N_T(τ')` because every member of `τ'` is normal in `τ.top`!
      have hTauTop_le_N : τ.top ≤ τ'.normalizerIn T := by
        intro g hg
        refine ⟨hTauTop hg, fun Q hQ x => ?_⟩
        have hQ_orig : Q ∈ τ.subgroups := List.dropLast_subset τ.subgroups hQ
        have hN := (τ.normal_in_top Q hQ_orig).2
        constructor
        · intro h
          have hinv := hN g⁻¹ (τ.top.inv_mem hg) (g * x * g⁻¹) h
          simpa [mul_assoc] using hinv
        · intro hx
          exact hN g hg x hx
      let P0 : Subgroup S := mapSubgroup ψ τ.top hTauTop_le_N
      have hP0_le_N : P0 ≤ σ.normalizerIn T := mapSubgroup_le ψ τ.top hTauTop_le_N
      have hTop_lt_P0 : σ.top < P0 := by
        have htop_map : mapSubgroup ψ τ'.top (NormalChain.top_le_normalizerIn hTau'Top) = σ.top := by
          have ht := congrArg (fun c : NormalChain S => c.top) hψ_map
          simp only [NormalChain.map_top] at ht
          exact ht
        rw [← htop_map]
        constructor
        · intro z hz
          rcases mem_mapSubgroup.mp hz with ⟨u, hu, rfl⟩
          exact mem_mapSubgroup.mpr ⟨u, hTau'Top_lt.le hu, rfl⟩
        · intro hle
          apply hTau'Top_lt.not_ge
          intro u hu
          have hz : (ψ ⟨u, hTauTop_le_N hu⟩ : S) ∈ mapSubgroup ψ τ'.top (NormalChain.top_le_normalizerIn hTau'Top) :=
            hle (mem_mapSubgroup.mpr ⟨u, hu, rfl⟩)
          rcases mem_mapSubgroup.mp hz with ⟨v, hv, hvu⟩
          have hveq : v = u := congrArg Subtype.val (F.hom_inj hψ_F (Subtype.ext hvu))
          rwa [← hveq]
      -- `τ.top` is `F`-centric (since `y.2.1 = τ.top` is `N_F(τ)`-centric), so `P0 ≅_F τ.top` is `F`-centric,
      -- hence `N_F(σ)`-centric!
      have hTauTop_centN : (F.normalizerChain τ hTauTop).IsCentric τ.top :=
        hTopEq ▸ (cRepsN τ y.1.2).mem_centric y.2.1 y.2.2
      have hTauTop_centF : F.IsCentric τ.top :=
        (F.centric_iff_normalizer_centric hPGrp hSat hNormSat τ hTauTop
          (chReps.mem_fullyNorm τ y.1.2)
          (NormalChain.top_le_normalizerIn hTauTop) le_rfl).mp hTauTop_centN
      let ψ_top_hom : τ.top →* P0 := restrictHom ψ hTauTop_le_N (fun u hu => mem_mapSubgroup.mpr ⟨u, hu, rfl⟩)
      have hψ_top_F : ψ_top_hom ∈ F.hom τ.top P0 :=
        F.restrict_mem hTauTop_le_N (le_trans hP0_le_N (σ.normalizerIn_le T)) _ hψ_F
      have hψ_top_surj : Function.Surjective ψ_top_hom := by
        rintro ⟨v, hv⟩
        rcases mem_mapSubgroup.mp hv with ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩
      let eTauP0 : τ.top ≃* P0 := MulEquiv.ofBijective ψ_top_hom ⟨F.hom_inj hψ_top_F, hψ_top_surj⟩
      have hP0_centF : F.IsCentric P0 :=
        ⟨le_trans hP0_le_N (σ.normalizerIn_le T), fun Q hQ =>
          hTauTop_centF.2 Q (F.isConjugate_trans ⟨eTauP0, hψ_top_F⟩ hQ)⟩
      have hP0_centN : (F.normalizerChain σ hSigTop).IsCentric P0 :=
        (F.centric_iff_normalizer_centric hPGrp hSat hNormSat σ hSigTop
          (chReps.mem_fullyNorm σ hσ_mem) hP0_le_N hTop_lt_P0.le).mpr hP0_centF
      -- Replace `P0` by its unique `N_F(σ)`-conjugate representative `P ∈ (cRepsN σ hσ_mem).reps`!
      rcases (cRepsN σ hσ_mem).complete P0 hP0_centN with ⟨P, hP_mem, eP0P, heP0P⟩
      have hTop_lt_P : σ.top < P := by
        rcases heP0P with ⟨_, _, ψp, hψp, hExtp, hPresp⟩
        have htop_pres := hPresp σ.top σ.top_mem
        have hle : σ.top ≤ P := by
          rw [← htop_pres]
          intro z hz
          rcases mem_mapSubgroup.mp hz with ⟨u, hu, rfl⟩
          rw [hExtp ⟨u, hTop_lt_P0.le hu⟩]
          exact (eP0P ⟨u, hTop_lt_P0.le hu⟩).2
        refine lt_of_le_of_ne hle (fun heq => hTop_lt_P0.ne ?_)
        apply le_antisymm hTop_lt_P0.le
        intro u hu
        have hv : (eP0P ⟨u, hu⟩ : S) ∈ σ.top := heq ▸ (eP0P ⟨u, hu⟩).2
        rw [← htop_pres] at hv
        rcases mem_mapSubgroup.mp hv with ⟨w, hw, hwu⟩
        have h1 : (ψp ⟨w, Subgroup.mem_sup_left (hTop_lt_P0.le hw)⟩ : S) = (eP0P ⟨u, hu⟩ : S) := hwu
        rw [hExtp ⟨w, hTop_lt_P0.le hw⟩] at h1
        have hwu_eq : w = u := congrArg Subtype.val (eP0P.injective (Subtype.ext h1))
        rwa [← hwu_eq]
      -- Check `pred σ.bot` holds since `σ.bot ≅_F τ'.bot = τ.bot`!
      have hPred_σ : pred σ.bot := by
        have hbot_eq : mapSubgroup ψ τ'.bot (le_trans (τ'.le_top τ'.bot_mem) (NormalChain.top_le_normalizerIn hTau'Top)) = σ.bot := by
          have hhd := congrArg (fun c : NormalChain S => c.bot) hψ_map
          simp only [NormalChain.map_bot] at hhd
          exact hhd
        have htau'_bot : τ'.bot = τ.bot := by
          have hLenTau : 0 < τ.len := hLenPos
          cases ht : τ.subgroups with
          | nil => exact absurd ht τ.nonempty
          | cons a l =>
            cases l with
            | nil => simp [NormalChain.len, ht] at hLenTau
            | cons b l' => simp [τ', NormalChain.dropLast, NormalChain.bot, ht]
        have hIm_b : ∀ u (hu : u ∈ τ'.bot),
            (ψ ⟨u, le_trans (τ'.le_top τ'.bot_mem) (NormalChain.top_le_normalizerIn hTau'Top) hu⟩ : S) ∈ σ.bot := by
          intro u hu; rw [← hbot_eq]; exact mem_mapSubgroup.mpr ⟨u, hu, rfl⟩
        let eb_hom : τ'.bot →* σ.bot :=
          restrictHom ψ (le_trans (τ'.le_top τ'.bot_mem) (NormalChain.top_le_normalizerIn hTau'Top)) hIm_b
        have heb_F : eb_hom ∈ F.hom τ'.bot σ.bot :=
          F.restrict_mem _ (le_trans (σ.le_top σ.bot_mem) hSigTop) hIm_b hψ_F
        have heb_surj : Function.Surjective eb_hom := by
          rintro ⟨v, hv⟩
          rw [← hbot_eq] at hv
          rcases mem_mapSubgroup.mp hv with ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, rfl⟩
        have hConjBot : F.IsConjugate τ.bot σ.bot :=
          htau'_bot ▸ ⟨MulEquiv.ofBijective eb_hom ⟨F.hom_inj heb_F, heb_surj⟩, heb_F⟩
        exact (hPredIso hConjBot).mp hPred_τ
      let x : Σ s : {s // s ∈ chReps.reps}, {Q // Q ∈ (cRepsN s.1 s.2).reps} :=
        ⟨⟨σ, hσ_mem⟩, ⟨P, hP_mem⟩⟩
      have hx_mem : x ∈ setA :=
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPred_σ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hTop_lt_P⟩⟩
      -- Show `Φ(x) = y` because `τ` is `F`-isomorphic to `σ.snoc P` via `eTauP0.trans eP0P`!
      refine ⟨x, hx_mem, ?_⟩
      have hPhi_x := (hPhi_spec x hx_mem).choose_spec
      rcases hPhi_x.2.1 with ⟨hLt_x, e_phi, he_phi, hMap_phi⟩
      let eTauP : τ.top ≃* P := eTauP0.trans eP0P
      have heP0P_F : F.IsIso eP0P := by
        rcases heP0P with ⟨_, hP_N, ψp, hψp, hExtp, _⟩
        have hIm : ∀ u (hu : u ∈ P0), (ψp ⟨u, Subgroup.mem_sup_left hu⟩ : S) ∈ P := by
          intro u hu; rw [hExtp ⟨u, hu⟩]; exact (eP0P ⟨u, hu⟩).2
        have hres := F.restrict_mem le_sup_left (le_trans hP_N (σ.normalizerIn_le T)) hIm hψp
        have heq : restrictHom ψp le_sup_left hIm = eP0P.toMonoidHom := by ext u; exact hExtp u
        change eP0P.toMonoidHom ∈ F.hom P0 P
        rwa [← heq]
      have heTauP_F : F.IsIso eTauP := F.comp_mem hψ_top_F heP0P_F
      -- Check `τ.map eTauP = σ.snoc P`!
      have hMap_tau_snoc : τ.map eTauP.toMonoidHom (NormalChain.mulEquiv_hom_inj eTauP) le_rfl =
          σ.snoc P hLt_x (fun Q hQ g hg z hz =>
            (((cRepsN σ hσ_mem).mem_centric P hP_mem).1 hg |>.2 Q hQ z).mpr hz) := by
        rcases heP0P with ⟨_, _, ψp, _, hExtp, hPresp⟩
        apply NormalChain.ext
        have hml : τ.subgroups.length = σ.subgroups.length + 1 := by
          have h1 := congrArg (fun c : NormalChain S => c.subgroups.length) hψ_map
          rw [NormalChain.map_length] at h1
          have h2 : τ'.subgroups.length = τ.subgroups.length - 1 := by
            simp [τ', NormalChain.dropLast]
          have hpos : 0 < τ.subgroups.length := List.length_pos_of_ne_nil τ.nonempty
          omega
        apply List.ext_getElem (by simp [NormalChain.map_length, NormalChain.snoc, hml])
        intro i hi1 hi2
        have hi_tau : i < τ.subgroups.length := by simpa [NormalChain.map_length] using hi1
        simp only [NormalChain.map_getElem]
        by_cases hlast : i < σ.subgroups.length
        · -- `i < σ.subgroups.length`: `eP0P(ψ(τ[i])) = eP0P(σ[i]) = σ[i]`!
          have hi_t' : i < τ'.subgroups.length := by
            have h1 := congrArg (fun c : NormalChain S => c.subgroups.length) hψ_map
            simp only [NormalChain.map_length] at h1
            omega
          have hti_eq : τ.subgroups[i]'hi_tau = τ'.subgroups[i]'hi_t' := by
            simp [τ', NormalChain.dropLast]
          have hψ_i : mapSubgroup ψ (τ'.subgroups[i]'hi_t')
              (le_trans (τ'.le_top (List.getElem_mem hi_t')) (NormalChain.top_le_normalizerIn hTau'Top)) =
              σ.subgroups[i]'hlast := by
            have hg := congrArg (fun c : NormalChain S => c.subgroups[i]?) hψ_map
            rw [List.getElem?_eq_getElem (by simpa [NormalChain.map_length] using hi_t'),
              List.getElem?_eq_getElem hlast] at hg
            simp only [NormalChain.map_getElem] at hg
            exact Option.some.inj hg
          have hpres_i := hPresp (σ.subgroups[i]'hlast) (List.getElem_mem hlast)
          simp only [NormalChain.snoc, List.getElem_append_left hlast]
          rw [← hpres_i]
          ext z
          simp only [mem_mapSubgroup]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hu' : u ∈ τ'.subgroups[i]'hi_t' := hti_eq ▸ hu
            have hψu : (ψ ⟨u, hTauTop_le_N (τ.le_top (List.getElem_mem hi_tau) hu)⟩ : S) ∈ σ.subgroups[i]'hlast := by
              rw [← hψ_i]; exact mem_mapSubgroup.mpr ⟨u, hu', rfl⟩
            refine ⟨(ψ ⟨u, hTauTop_le_N (τ.le_top (List.getElem_mem hi_tau) hu)⟩ : S), hψu, ?_⟩
            exact hExtp ⟨(ψ ⟨u, hTauTop_le_N (τ.le_top (List.getElem_mem hi_tau) hu)⟩ : S),
              mem_mapSubgroup.mpr ⟨u, τ.le_top (List.getElem_mem hi_tau) hu, rfl⟩⟩
          · rintro ⟨w, hw, rfl⟩
            rw [← hψ_i] at hw
            rcases mem_mapSubgroup.mp hw with ⟨u, hu, rfl⟩
            refine ⟨u, hti_eq.symm ▸ hu, ?_⟩
            exact (hExtp ⟨(ψ ⟨u, hTauTop_le_N (τ.le_top (List.getElem_mem hi_tau) (hti_eq.symm ▸ hu))⟩ : S),
              mem_mapSubgroup.mpr ⟨u, τ.le_top (List.getElem_mem hi_tau) (hti_eq.symm ▸ hu), rfl⟩⟩).symm
        · -- `i = σ.subgroups.length`: top term `τ.top ↦ P`!
          have hi_eq : i = σ.subgroups.length := by omega
          have htop_i : τ.subgroups[i]'hi_tau = τ.top := by
            simp only [NormalChain.top, List.getLast_eq_getElem]
            congr 1
            omega
          have hRhs_i : (σ.snoc P hLt_x (fun Q hQ g hg z hz =>
              (((cRepsN σ hσ_mem).mem_centric P hP_mem).1 hg |>.2 Q hQ z).mpr hz)).subgroups[i]'hi2 = P := by
            subst hi_eq
            simp [NormalChain.snoc]
          rw [hRhs_i]
          ext z
          simp only [mem_mapSubgroup]
          constructor
          · rintro ⟨u, _, rfl⟩; exact (eTauP ⟨u, _⟩).2
          · intro hz
            refine ⟨(eTauP.symm ⟨z, hz⟩).1, htop_i.symm ▸ (eTauP.symm ⟨z, hz⟩).2, ?_⟩
            simp
      -- Thus `(hPhi_spec x hx_mem).choose.1.1 ≅_F τ`, so they are equal by `chReps.pairwise_not_iso`!
      have hChainIsoPhiTau : F.ChainIso (hPhi_spec x hx_mem).choose.1.1 τ := by
        have hNorm_x : ∀ Q ∈ σ.subgroups, ∀ g ∈ P, ∀ z ∈ Q, g * z * g⁻¹ ∈ Q :=
          fun Q hQ g hg z hz => (((cRepsN σ hσ_mem).mem_centric P hP_mem).1 hg |>.2 Q hQ z).mpr hz
        let eCongX : (x.1.1.snoc x.2.1 hLt_x hNorm_x).top ≃* P :=
          MulEquiv.subgroupCongr (σ.snoc_top P hLt_x hNorm_x)
        have heCongX_F : F.IsIso eCongX := by
          have h1 : eCongX.toMonoidHom = Subgroup.inclusion (le_of_eq (σ.snoc_top P hLt_x hNorm_x)) := by
            ext u; rfl
          rw [IsIso, h1]
          exact F.incl_mem _ (le_trans ((cRepsN σ hσ_mem).mem_centric P hP_mem).1 (σ.normalizerIn_le T))
        exact F.chainIso_of_map_eq eCongX he_phi heTauP_F heCongX_F hMap_phi hMap_tau_snoc (fun _ => rfl)
      have hFirstEq : (hPhi_spec x hx_mem).choose.1.1 = τ :=
        chReps.pairwise_not_iso _ (hPhi_spec x hx_mem).choose.1.2 τ y.1.2 hChainIsoPhiTau
      have hSecondEq : (hPhi_spec x hx_mem).choose.2.1 = y.2.1 := by
        have hB_mem := (Finset.mem_filter.mp (Finset.mem_sigma.mp hPhi_x.1).2).2.1
        rw [← hB_mem, hFirstEq, hTopEq]
      cases y with
      | mk y1 y2 =>
        generalize (hPhi_spec x hx_mem).choose = c at hFirstEq hSecondEq
        cases c with
        | mk c1 c2 =>
          have hc1 : c1 = y1 := Subtype.ext hFirstEq
          subst hc1
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hSecondEq))
  -- Step 4: Part 0 bijects with `cRepsF` filtered by `pred`!
  rw [show (∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ 0 < σ.1.len), term σ P) +
      (∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top < P.1), term σ P) = 0 from hCancelAB,
      add_zero]
  have hSum0 : (∑ σ ∈ sFilt, ∑ P ∈ t0 σ, term σ P) = ∑ x ∈ set0, term x.1 x.2 :=
    (Finset.sum_sigma sFilt t0 (fun x => term x.1 x.2)).symm
  rw [show (∑ σ ∈ chReps.reps.attach.filter (fun σ => pred σ.1.bot),
        ∑ P ∈ (cRepsN σ.1 σ.2).reps.attach.filter (fun P => σ.1.top = P.1 ∧ σ.1.len = 0), term σ P) =
      ∑ x ∈ set0, term x.1 x.2 from hSum0]
  -- Map `P ∈ cRepsF` (with `pred P`) to `((rep of singleton P), rep.top) ∈ set0`
  have hMap0 : ∀ P ∈ cRepsF.reps.attach.filter (fun P => pred P.1),
      ∃ x ∈ set0,
        F.IsConjugate P.1 x.1.1.top ∧
        Ψ.eval F P.1 (cRepsF.mem_centric P.1 P.2).1 (α.atSub P.1) = term x.1 x.2 := by
    intro P hP
    have hPredP : pred P.1 := (Finset.mem_filter.mp hP).2
    have hPCent : F.IsCentric P.1 := cRepsF.mem_centric P.1 P.2
    have hPne : P.1 ≠ ⊥ := F.centric_ne_bot hNontriv hPCent
    let singP : NormalChain S := NormalChain.singleton P.1 hPne
    rcases chReps.complete singP hPCent.1 with ⟨σ, hσ_mem, e, he, hMap⟩
    have hSigLen0 : σ.len = 0 := by
      have hml := congrArg (fun c : NormalChain S => c.subgroups.length) hMap
      simp only [NormalChain.map, List.length_map, singP, NormalChain.singleton, List.length_singleton] at hml
      simp [NormalChain.len, ← hml]
    have hSigTopBot : σ.top = σ.bot := by
      have hml := congrArg (fun c : NormalChain S => c.subgroups.length) hMap
      simp only [NormalChain.map, List.length_map, singP, NormalChain.singleton, List.length_singleton] at hml
      cases hs : σ.subgroups with
      | nil => exact absurd hs σ.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.top, NormalChain.bot, hs]
        | cons b l' => simp [hs] at hml
    have hSigTop : σ.top ≤ T := chReps.mem_top_le σ hσ_mem
    have hConj : F.IsConjugate P.1 σ.top := ⟨e, he⟩
    have hPred_σ : pred σ.bot := hSigTopBot ▸ (hPredIso hConj).mp hPredP
    have hSigCentF : F.IsCentric σ.top :=
      ⟨hSigTop, fun Q hQ => hPCent.2 Q (F.isConjugate_trans hConj hQ)⟩
    have hSigCentN : (F.normalizerChain σ hSigTop).IsCentric σ.top :=
      (F.centric_iff_normalizer_centric hPGrp hSat hNormSat σ hSigTop
        (chReps.mem_fullyNorm σ hσ_mem) (NormalChain.top_le_normalizerIn hSigTop) le_rfl).mpr hSigCentF
    rcases (cRepsN σ hσ_mem).complete σ.top hSigCentN with ⟨Q_rep, hQ_mem, eQ, heQ⟩
    have hQ_eq : Q_rep = σ.top := by
      rcases heQ with ⟨_, _, _, _, hExtq, hPresq⟩
      have htp := hPresq σ.top σ.top_mem
      rw [← htp]
      ext z
      simp only [mem_mapSubgroup]
      constructor
      · intro hz; refine ⟨(eQ.symm ⟨z, hz⟩).1, (eQ.symm ⟨z, hz⟩).2, ?_⟩; rw [hExtq]; simp
      · rintro ⟨u, hu, rfl⟩; rw [hExtq ⟨u, hu⟩]; exact (eQ ⟨u, hu⟩).2
    have hTopIn : σ.top ∈ (cRepsN σ hσ_mem).reps := hQ_eq ▸ hQ_mem
    let x : Σ s : {s // s ∈ chReps.reps}, {Q // Q ∈ (cRepsN s.1 s.2).reps} :=
      ⟨⟨σ, hσ_mem⟩, ⟨σ.top, hTopIn⟩⟩
    have hx_mem : x ∈ set0 :=
      Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPred_σ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl, hSigLen0⟩⟩
    -- Check `Ψ(F, P) = Ψ(N_F(σ), σ.top)` since `σ = singleton σ.top` and `P ≅_F σ.top`!
    have hSigEqSing : σ = NormalChain.singleton σ.top σ.top_ne_bot := by
      have hml := congrArg (fun c : NormalChain S => c.subgroups.length) hMap
      simp only [NormalChain.map, List.length_map, singP, NormalChain.singleton, List.length_singleton] at hml
      ext
      cases hs : σ.subgroups with
      | nil => exact absurd hs σ.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.singleton, NormalChain.top, hs]
        | cons b l' => simp [hs] at hml
    have hEvalEq :
        Ψ.eval F P.1 hPCent.1 (α.atSub P.1) =
        Ψ.eval (F.normalizerChain σ hSigTop) σ.top
          ((cRepsN σ hσ_mem).mem_centric σ.top hTopIn).1 (α.atSub σ.top) := by
      have h1 := eval_eq_of_isIso Ψ F α hPCent.1 hSigTop e he
      rw [h1]
      -- `Aut_{N_F(σ)}(σ.top) = Aut_F(σ.top)` since `σ = singleton σ.top`!
      have hAutEq : ∀ γ : σ.top ≃* σ.top,
          γ ∈ F.AutGroup σ.top hSigTop ↔
          γ ∈ (F.normalizerChain σ hSigTop).AutGroup σ.top ((cRepsN σ hσ_mem).mem_centric σ.top hTopIn).1 := by
        intro γ
        have hsing := F.autGroup_normalizer_singleton_eq σ.top σ.top_ne_bot hSigTop γ
        rw [← hsing]
        -- Transport along `hSigEqSing : σ = NormalChain.singleton σ.top σ.top_ne_bot`
        constructor
        · rintro ⟨_, _, ψ, hψ, hExt, hPres⟩
          refine ⟨NormalChain.top_le_normalizerIn hSigTop, NormalChain.top_le_normalizerIn hSigTop,
            ψ, hψ, hExt, fun K hK => ?_⟩
          exact hPres K (congrArg NormalChain.subgroups hSigEqSing ▸ hK)
        · rintro ⟨_, _, ψ, hψ, hExt, hPres⟩
          have hSingTop : (NormalChain.singleton σ.top σ.top_ne_bot).top ≤ T := hSigTop
          refine ⟨NormalChain.top_le_normalizerIn hSingTop, NormalChain.top_le_normalizerIn hSingTop,
            ψ, hψ, hExt, fun K hK => ?_⟩
          exact hPres K (congrArg NormalChain.subgroups hSigEqSing.symm ▸ hK)
      have hIso := Ψ.iso_invariant F (F.normalizerChain σ hSigTop) hSigTop
        ((cRepsN σ hσ_mem).mem_centric σ.top hTopIn).1 (α.atSub σ.top) (MulEquiv.refl σ.top)
        (fun γ => by
          have hγ : (MulEquiv.refl ↥σ.top).symm.trans (γ.trans (MulEquiv.refl ↥σ.top)) = γ := by
            ext u; rfl
          rw [hγ]
          exact hAutEq γ)
      have hcompat_id := α.compat (MulEquiv.refl σ.top) (F.id_mem hSigTop)
      rw [hcompat_id] at hIso
      exact hIso
    have hTermEq : Ψ.eval F P.1 hPCent.1 (α.atSub P.1) = term x.1 x.2 := by
      simp only [term, x, hSigLen0, pow_zero, one_zsmul]
      exact hEvalEq
    exact ⟨x, hx_mem, hConj, hTermEq⟩
  symm
  refine Finset.sum_bij (fun P hP => (hMap0 P hP).choose)
    (fun P hP => (hMap0 P hP).choose_spec.1)
    ?_ ?_ (fun P hP => (hMap0 P hP).choose_spec.2.2)
  · intro P₁ hP₁ P₂ hP₂ hEq
    have hc1 := (hMap0 P₁ hP₁).choose_spec.2.1
    have hc2 := (hMap0 P₂ hP₂).choose_spec.2.1
    rw [hEq] at hc1
    have hConj := F.isConjugate_trans hc1 (F.isConjugate_symm hc2)
    exact Subtype.ext (cRepsF.pairwise_not_conj P₁.1 P₁.2 P₂.1 P₂.2 hConj)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hσ_filt, hP_filt⟩
    have hPred_σ : pred x.1.1.bot := (Finset.mem_filter.mp hσ_filt).2
    rcases (Finset.mem_filter.mp hP_filt).2 with ⟨hTopEq, hLen0⟩
    have hSigTop : x.1.1.top ≤ T := chReps.mem_top_le x.1.1 x.1.2
    have hTopCentN : (F.normalizerChain x.1.1 hSigTop).IsCentric x.1.1.top :=
      hTopEq ▸ (cRepsN x.1.1 x.1.2).mem_centric x.2.1 x.2.2
    have hTopCentF : F.IsCentric x.1.1.top :=
      (F.centric_iff_normalizer_centric hPGrp hSat hNormSat x.1.1 hSigTop
        (chReps.mem_fullyNorm x.1.1 x.1.2) (NormalChain.top_le_normalizerIn hSigTop) le_rfl).mp hTopCentN
    rcases cRepsF.complete x.1.1.top hTopCentF with ⟨P, hP_mem, hConjP⟩
    have hSigTopBot : x.1.1.top = x.1.1.bot := by
      have hpos : 0 < x.1.1.subgroups.length := List.length_pos_of_ne_nil x.1.1.nonempty
      have hlen1 : x.1.1.subgroups.length = 1 := by simp [NormalChain.len] at hLen0; omega
      cases hs : x.1.1.subgroups with
      | nil => exact absurd hs x.1.1.nonempty
      | cons a l =>
        cases l with
        | nil => simp [NormalChain.top, NormalChain.bot, hs]
        | cons b l' => simp [hs] at hlen1
    have hPredP : pred P := (hPredIso hConjP).mp (hSigTopBot ▸ hPred_σ)
    have hP_filt_mem : ⟨P, hP_mem⟩ ∈ cRepsF.reps.attach.filter (fun Q => pred Q.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hPredP⟩
    refine ⟨⟨P, hP_mem⟩, hP_filt_mem, ?_⟩
    have hM := (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose_spec
    have hConjTops : F.IsConjugate (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1.top x.1.1.top :=
      F.isConjugate_trans (F.isConjugate_symm hM.2.1) (F.isConjugate_symm hConjP)
    -- Both chains have length 0, so conjugacy of top terms gives chain isomorphism!
    have hLenM0 : (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1.len = 0 :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hM.1).2).2.2
    have hChainIso : F.ChainIso (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1 x.1.1 := by
      rcases hConjTops with ⟨e, he⟩
      refine ⟨e, he, ?_⟩
      have hl1 : (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1.subgroups.length = 1 := by
        have hpos := List.length_pos_of_ne_nil (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1.nonempty
        simp [NormalChain.len] at hLenM0; omega
      have hl2 : x.1.1.subgroups.length = 1 := by
        have hpos := List.length_pos_of_ne_nil x.1.1.nonempty
        simp [NormalChain.len] at hLen0; omega
      apply NormalChain.ext
      apply List.ext_getElem (by simp [NormalChain.map_length, hl1, hl2])
      intro i hi1 hi2
      have hi0 : i = 0 := by omega
      subst hi0
      have hi_c : 0 < (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1.subgroups.length := by
        simpa [NormalChain.map_length] using hi1
      simp only [NormalChain.map_getElem]
      have getElem_zero_eq_top : ∀ (c : NormalChain S) (hl : c.subgroups.length = 1)
          (h0 : 0 < c.subgroups.length), c.subgroups[0]'h0 = c.top := by
        intro c hl h0
        simp only [NormalChain.top, List.getLast_eq_getElem]
        congr 1
        omega
      have ha_top := getElem_zero_eq_top _ hl1 hi_c
      have hc_top := getElem_zero_eq_top _ hl2 hi2
      ext z
      simp only [mem_mapSubgroup]
      constructor
      · rintro ⟨u, _, rfl⟩; exact hc_top.symm ▸ (e ⟨u, _⟩).2
      · intro hz
        refine ⟨(e.symm ⟨z, hc_top ▸ hz⟩).1, ha_top.symm ▸ (e.symm ⟨z, hc_top ▸ hz⟩).2, ?_⟩
        simp
    have hFirstEq : (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.1 = x.1.1 :=
      chReps.pairwise_not_iso _ (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.1.2 x.1.1 x.1.2 hChainIso
    have hSecondEq : (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose.2.1 = x.2.1 := by
      have hm_top := (Finset.mem_filter.mp (Finset.mem_sigma.mp hM.1).2).2.1
      rw [← hm_top, hFirstEq, hTopEq]
    cases x with
    | mk x1 x2 =>
      generalize (hMap0 ⟨P, hP_mem⟩ hP_filt_mem).choose = c at hFirstEq hSecondEq
      cases c with
      | mk c1 c2 =>
        have hc1 : c1 = x1 := Subtype.ext hFirstEq
        subst hc1
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hSecondEq))

omit [DecidableEq S] in
/-- **Theorem 1 (Unfiltered Master Alternating-Sum Cancellation Theorem)**:
For every saturated fusion system `F` on a non-trivial finite `p`-group `T ≤ S`, every
`F`-compatible family `α`, and every isomorphism-invariant, radical-vanishing local invariant `Ψ`:
```
  ∑_{σ ∈ [S_◁(C)]} (-1)^|σ| • Φ_Ψ(N_F(σ), α(σ)) = Φ_Ψ(F, α).
``` -/
theorem master_alternating_sum_cancellation
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} {A : Type*} [AddCommGroup A]
    (Ψ : LocalInvariant p S K A) (α : CompatibleFamily F K)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    ∑ σ ∈ chReps.reps.attach,
      ((-1 : ℤ) ^ σ.1.len) •
        globalInvariant Ψ (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
    globalInvariant Ψ F α cRepsF := by
  have h := F.master_alternating_sum_cancellation_filtered hPGrp hNontriv hSat hNormSat
    Ψ α cRepsF chReps cRepsN (fun _ => True) (fun _ => Iff.rfl)
  simpa [globalInvariant] using h

omit [DecidableEq S] in
open Classical in
/-- **Theorem 2(a) (Centric-Chain Refinement)**: The alternating sum restricted to chains
whose bottom term is `F`-centric already equals `Φ_Ψ(F, α)`. -/
theorem centric_chains_alternating_sum
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} {A : Type*} [AddCommGroup A]
    (Ψ : LocalInvariant p S K A) (α : CompatibleFamily F K)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    ∑ σ ∈ chReps.reps.attach.filter (fun σ => F.IsCentric σ.1.bot),
      ((-1 : ℤ) ^ σ.1.len) •
        globalInvariant Ψ (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
    globalInvariant Ψ F α cRepsF := by
  classical
  have hIso : ∀ {P Q : Subgroup S}, F.IsConjugate P Q → (F.IsCentric P ↔ F.IsCentric Q) := by
    intro P Q hConj
    rcases hConj with ⟨e, he⟩
    have hP : P ≤ T := (F.hom_le he).1
    have hQ : Q ≤ T := (F.hom_le he).2
    constructor
    · intro hCP
      exact ⟨hQ, fun R hQR => hCP.2 R (F.isConjugate_trans ⟨e, he⟩ hQR)⟩
    · intro hCQ
      exact ⟨hP, fun R hPR => hCQ.2 R (F.isConjugate_trans ⟨e.symm, F.iso_inv_mem e he⟩ hPR)⟩
  have h := F.master_alternating_sum_cancellation_filtered hPGrp hNontriv hSat hNormSat
    Ψ α cRepsF chReps cRepsN (fun P => F.IsCentric P) hIso
  rw [h]
  simp only [globalInvariant]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext P
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, iff_true]
  exact cRepsF.mem_centric P.1 P.2

omit [DecidableEq S] in
open Classical in
/-- **Theorem 2(b) (Vanishing of Non-Centric-Bottom Chains)**: The alternating sum over chains
whose bottom term is not `F`-centric vanishes identically. -/
theorem noncentric_bottom_alternating_sum_eq_zero
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} {A : Type*} [AddCommGroup A]
    (Ψ : LocalInvariant p S K A) (α : CompatibleFamily F K)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    ∑ σ ∈ chReps.reps.attach.filter (fun σ => ¬ F.IsCentric σ.1.bot),
      ((-1 : ℤ) ^ σ.1.len) •
        globalInvariant Ψ (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) = 0 := by
  classical
  have hIso : ∀ {P Q : Subgroup S}, F.IsConjugate P Q → (¬ F.IsCentric P ↔ ¬ F.IsCentric Q) := by
    intro P Q hConj
    rcases hConj with ⟨e, he⟩
    have hP : P ≤ T := (F.hom_le he).1
    have hQ : Q ≤ T := (F.hom_le he).2
    refine not_congr ⟨fun hCP => ⟨hQ, fun R hQR => hCP.2 R (F.isConjugate_trans ⟨e, he⟩ hQR)⟩,
      fun hCQ => ⟨hP, fun R hPR => hCQ.2 R (F.isConjugate_trans ⟨e.symm, F.iso_inv_mem e he⟩ hPR)⟩⟩
  have h := F.master_alternating_sum_cancellation_filtered hPGrp hNontriv hSat hNormSat
    Ψ α cRepsF chReps cRepsN (fun P => ¬ F.IsCentric P) hIso
  rw [h]
  apply Finset.sum_eq_zero
  intro P hP
  exact absurd (cRepsF.mem_centric P.1 P.2) (Finset.mem_filter.mp hP).2

end FusionSystemOn

end TruthMines.FusionSystemDadeCancellation
