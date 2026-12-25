module

public import TruthMines.Results.Martin.Cofinality
public import TruthMines.Results.Martin.Saturation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mass-transport finite fibers and lexicographic Borel selector

We prove that for every fixed base slice `b : X`, the `Γ`-action on `X` preserves the
uniform Haar measure `fair`. By an `ℝ≥0∞` mass-transport argument using `large_tag`,
any countable-to-one Borel map on `X` has almost surely finite `Γ`-fibers. Combined with
a Borel strict linear order on `X` and `slice_recovery`, this yields a Borel injective
selector whose image is Borel and Turing-cofinal, without invoking Lusin–Novikov.
-/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability

namespace TruthMines.Results.Martin

/-- Generator permutation on the fiber `X` at fixed base `b : X`. -/
def sliceGen (b : X) (a : Alphabet) : Equiv.Perm X :=
  Equiv.ofBijective (arrow a b) (arrow_bij a b)

/-- Action of `Γ` on `X` at fixed base `b : X`, matching `action` on `Source`. -/
def sliceAction (b : X) : Γ →* Equiv.Perm X :=
  FreeGroup.lift fun a => (sliceGen b a)⁻¹

@[simp] theorem sliceAction_of (b : X) (a : Alphabet) :
    sliceAction b (FreeGroup.of a) = (sliceGen b a)⁻¹ :=
  FreeGroup.lift_apply_of

theorem arrow_measurePreserving (a : Alphabet) (b : X) :
    MeasurePreserving (arrow a b) fair fair := by
  apply affine_law (((relabel_law (route a)).measurable).add measurable_const)
  intro d
  refine ⟨relabel (fun r => (route a r).symm) d, fun x => ?_⟩
  funext r n
  simp only [relabel, Pi.add_apply]
  have hsymm : (route a r).symm ((route a r) n) = n := (route a r).symm_apply_apply n
  rw [hsymm]
  abel

theorem sliceGen_symm_eq (b : X) (a : Alphabet) (y : X) :
    (sliceGen b a).symm y = relabel (fun r => (route a r).symm) (y + addPattern a b) := by
  apply (sliceGen b a).injective
  rw [(sliceGen b a).apply_symm_apply]
  symm
  change arrow a b (relabel (fun r => (route a r).symm) (y + addPattern a b)) = y
  funext r n
  simp only [arrow, relabel, Pi.add_apply]
  have hsymm : (route a r).symm ((route a r) n) = n := (route a r).symm_apply_apply n
  rw [hsymm, bit_cancel]

theorem sliceGen_inv_measurePreserving (b : X) (a : Alphabet) :
    MeasurePreserving ((sliceGen b a)⁻¹ : Equiv.Perm X) fair fair := by
  have heq : (((sliceGen b a)⁻¹ : Equiv.Perm X) : X → X) =
      fun y => relabel (fun r => (route a r).symm) (y + addPattern a b) := by
    funext y
    exact sliceGen_symm_eq b a y
  rw [heq]
  have hm : Measurable (fun y : X => relabel (fun r => (route a r).symm) (y + addPattern a b)) :=
    (relabel_law (fun r => (route a r).symm)).measurable.comp (measurable_id.add measurable_const)
  apply affine_law hm
  intro d
  refine ⟨relabel (route a) d, fun y => ?_⟩
  funext r n
  simp only [relabel, Pi.add_apply]
  have hsymm : (route a r) ((route a r).symm n) = n := (route a r).apply_symm_apply n
  rw [hsymm]
  abel

/-- Every element of `Γ` acts measure-preservingly on `(X, fair)` in each base slice. -/
theorem sliceAction_measurePreserving (b : X) (g : Γ) :
    MeasurePreserving (sliceAction b g) fair fair := by
  induction g using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact MeasurePreserving.id fair
  | of a =>
    rw [sliceAction_of]
    exact sliceGen_inv_measurePreserving b a
  | inv_of a _ =>
    rw [map_inv, sliceAction_of, inv_inv]
    exact arrow_measurePreserving a b
  | mul g h hg hh =>
    rw [map_mul, Equiv.Perm.coe_mul]
    exact hg.comp hh

/-- `action g` preserves the base slice `p.1` and acts by `sliceAction p.1 g` on `p.2.val`. -/
theorem action_eq_sliceAction (g : Γ) (p : Source) :
    (action g p).1 = p.1 ∧ (action g p).2.val = sliceAction p.1 g p.2.val := by
  induction g using FreeGroup.induction_on generalizing p with
  | one => simp
  | inv_of a _ =>
    rw [map_inv, action_of, inv_inv, map_inv, sliceAction_of, inv_inv]
    exact ⟨rfl, rfl⟩
  | of a =>
    rw [action_of, sliceAction_of, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
    set q := (generator a).symm p
    have hgp : generator a q = p := (generator a).apply_symm_apply p
    have hq1 : q.1 = p.1 := by simpa [generator, movePoint] using congrArg Prod.fst hgp
    have hq2 : arrow a q.1 q.2.val = p.2.val := by
      simpa [generator, movePoint] using congrArg (fun z : Source => z.2.val) hgp
    rw [hq1] at hq2
    refine ⟨hq1, ?_⟩
    apply (sliceGen p.1 a).injective
    rw [(sliceGen p.1 a).apply_symm_apply]
    exact hq2
  | mul g h ihg ihh =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    obtain ⟨h1, h2⟩ := ihh p
    obtain ⟨g1, g2⟩ := ihg (action h p)
    rw [h1] at g1 g2
    exact ⟨g1, by rw [g2, h2]⟩

/-- Mass-transport finiteness lemma: on every base slice `b`, a Borel map `H : X → X` with
countable fibers on `FreePart` has almost surely finite `Γ`-fibers. -/
theorem finite_fiber_ae (b : X) {H : X → X} (hH : Measurable H)
    (hc : ∀ y, {x ∈ FreePart | H x = y}.Countable) :
    ∀ᵐ x ∂fair, {g : Γ | H (sliceAction b g x) = H x}.Finite := by
  let E_inf : Set X := {x | ¬ {g : Γ | H (sliceAction b g x) = H x}.Finite}
  have hE_eq : E_inf = ⋂ (F : Finset Γ), ⋃ (g : Γ), ⋃ (_ : g ∉ F),
      {x | H (sliceAction b g x) = H x} := by
    ext x
    simp only [E_inf, mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hinf F
      by_contra hall
      push Not at hall
      exact hinf (F.finite_toSet.subset fun g hg => by
        by_contra hgF; exact hall g hgF hg)
    · intro hall hfin
      obtain ⟨g, hgF, hgx⟩ := hall hfin.toFinset
      exact hgF (hfin.mem_toFinset.mpr hgx)
  have hE_ms : MeasurableSet E_inf := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun F => MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ =>
      measurableSet_eq_fun (hH.comp (sliceAction_measurePreserving b g).measurable) hH
  suffices hzero : fair E_inf = 0 from ae_iff.mpr (by simpa [E_inf] using hzero)
  by_contra hne
  have hpos_real : 0 < fair.real E_inf := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    intro h0
    exact hne ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0)
  obtain ⟨n, _, A, hA_ms, hAc_le, hInj⟩ :=
    large_tag hH hc (show 0 < fair.real E_inf / 2 by positivity)
  let S : Set X := E_inf ∩ A ∩ FreePart
  have hS_ms : MeasurableSet S := (hE_ms.inter hA_ms).inter measurable_free
  have hS_pos : 0 < fair S := by
    have hfree_compl : fair.real FreePartᶜ = 0 := by
      rw [Measure.real, show FreePartᶜ = {a | a ∉ FreePart} from rfl, ae_iff.mp ae_free]; simp
    have hsub : E_inf ⊆ S ∪ Aᶜ ∪ FreePartᶜ := by
      intro x hx
      by_cases hA : x ∈ A
      · by_cases hF : x ∈ FreePart
        · exact .inl (.inl ⟨⟨hx, hA⟩, hF⟩)
        · exact .inr hF
      · exact .inl (.inr hA)
    have hle := (measureReal_mono (μ := fair) hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    have hS_real_pos : 0 < fair.real S := by linarith
    by_contra h0
    have h0' : fair S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [Measure.real, h0'] at hS_real_pos
    simp at hS_real_pos
  let I : Γ → X → ℝ≥0∞ := fun g x =>
    {z : X | z ∈ S ∧ H (sliceAction b g z) = H z}.indicator (fun _ => 1) x
  have hI_ms : ∀ g, Measurable (I g) := fun g =>
    measurable_const.indicator
      (hS_ms.inter (measurableSet_eq_fun (hH.comp (sliceAction_measurePreserving b g).measurable) hH))
  -- Lower bound: ∑' g, ∫⁻ x, I g x ∂fair = ⊤
  have hLHS : (∑' g : Γ, ∫⁻ x, I g x ∂fair) = ⊤ := by
    rw [← lintegral_tsum (fun g => (hI_ms g).aemeasurable)]
    have htop_on_S : ∀ x ∈ S, (∑' g : Γ, I g x) = ⊤ := by
      intro x hx
      by_contra hne_top
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne_top
      have hinf : {g : Γ | H (sliceAction b g x) = H x}.Infinite := hx.1.1
      obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq N
      have hle_tsum : (N : ℝ≥0∞) ≤ ∑' g : Γ, I g x := by
        calc (N : ℝ≥0∞) = ∑ _g ∈ F, (1 : ℝ≥0∞) := by simp [hF_card]
          _ = ∑ g ∈ F, I g x := by
            refine Finset.sum_congr rfl fun g hg => ?_
            have hmem : x ∈ {z : X | z ∈ S ∧ H (sliceAction b g z) = H z} := ⟨hx, hF_sub hg⟩
            simp [I, hmem]
          _ ≤ ∑' g : Γ, I g x := ENNReal.sum_le_tsum F
      exact hN.not_ge hle_tsum
    have hle : ⊤ ≤ ∫⁻ x, (∑' g : Γ, I g x) ∂fair := by
      calc (⊤ : ℝ≥0∞) = ⊤ * fair S := (ENNReal.top_mul hS_pos.ne').symm
        _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂fair := by rw [setLIntegral_const]
        _ = ∫⁻ x in S, (∑' g : Γ, I g x) ∂fair :=
          setLIntegral_congr_fun hS_ms (fun x hx => (htop_on_S x hx).symm)
        _ ≤ ∫⁻ x, (∑' g : Γ, I g x) ∂fair := setLIntegral_le_lintegral S _
    exact top_unique hle
  -- Upper bound: change variables y = sliceAction b g x, then bound fiber by Fintype.card (Block n)
  have hRHS : (∑' g : Γ, ∫⁻ x, I g x ∂fair) ≤ (Fintype.card (Block n) : ℝ≥0∞) := by
    have hch : ∀ g : Γ, (∫⁻ x, I g x ∂fair) = ∫⁻ y, I g (sliceAction b g⁻¹ y) ∂fair := fun g =>
      ((sliceAction_measurePreserving b g⁻¹).lintegral_comp (hI_ms g)).symm
    simp_rw [hch]
    rw [← lintegral_tsum (f := fun g y => I g (sliceAction b g⁻¹ y))
      (fun g => ((hI_ms g).comp (sliceAction_measurePreserving b g⁻¹).measurable).aemeasurable)]
    have hpt : ∀ y : X,
        (∑' g : Γ, I g (sliceAction b g⁻¹ y)) ≤ (Fintype.card (Block n) : ℝ≥0∞) := by
      intro y
      let Gy : Set Γ := {g : Γ | sliceAction b g⁻¹ y ∈ S ∧ H y = H (sliceAction b g⁻¹ y)}
      have hInj_Gy : Set.InjOn (fun g : Γ => trunc n (sliceAction b g⁻¹ y)) Gy := by
        intro g₁ hg₁ g₂ hg₂ htr
        set x₁ := sliceAction b g₁⁻¹ y
        set x₂ := sliceAction b g₂⁻¹ y
        have htag : tag n x₁ (H x₁) = tag n x₂ (H x₂) := by
          funext r i
          by_cases hi : i < n
          · simp only [tag, hi, ↓reduceIte]
            exact congrFun (congrFun htr r) ⟨i, hi⟩
          · simp only [tag, hi, ↓reduceIte]
            have hH12 : H x₁ = H x₂ := hg₁.2.symm.trans hg₂.2
            exact congrFun (congrFun hH12 r) (i - n)
        have hx12 : x₁ = x₂ := hInj hg₁.1.1.2 hg₂.1.1.2 htag
        have hfix_X : sliceAction b (g₂⁻¹ * g₁) x₂ = x₂ := by
          rw [map_mul, Equiv.Perm.mul_apply, ← hx12]
          have h1 : sliceAction b g₁ x₁ = y := by
            show sliceAction b g₁ (sliceAction b g₁⁻¹ y) = y
            rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          rw [h1]
          exact hx12.symm
        let p₂ : Source := (b, ⟨x₂, hg₂.1.2⟩)
        have hfix_p : action (g₂⁻¹ * g₁) p₂ = p₂ := by
          obtain ⟨h1, h2⟩ := action_eq_sliceAction (g₂⁻¹ * g₁) p₂
          exact Prod.ext h1 (Subtype.ext (h2.trans hfix_X))
        have h1 : g₂⁻¹ * g₁ = 1 := action_free (g₂⁻¹ * g₁) p₂ hfix_p
        exact (inv_mul_eq_one.mp h1).symm
      have : Finite Gy :=
        Finite.of_injective (fun g : Gy => trunc n (sliceAction b g.val⁻¹ y))
          (fun a c h => Subtype.ext (hInj_Gy a.2 c.2 h))
      have hGy_fin : Gy.Finite := Set.toFinite Gy
      have hcard : hGy_fin.toFinset.card ≤ Fintype.card (Block n) := by
        simpa [Finset.card_univ] using Finset.card_le_card_of_injOn
          (fun g : Γ => trunc n (sliceAction b g⁻¹ y))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha c hc h => hInj_Gy (hGy_fin.mem_toFinset.mp ha) (hGy_fin.mem_toFinset.mp hc) h)
      have hsupp : ∀ g : Γ, g ∉ hGy_fin.toFinset → I g (sliceAction b g⁻¹ y) = 0 := by
        intro g hg
        have hnot : sliceAction b g⁻¹ y ∉ {z : X | z ∈ S ∧ H (sliceAction b g z) = H z} := by
          intro hmem
          have hcancel : sliceAction b g (sliceAction b g⁻¹ y) = y := by
            rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
          change sliceAction b g⁻¹ y ∈ S ∧ H (sliceAction b g (sliceAction b g⁻¹ y)) =
            H (sliceAction b g⁻¹ y) at hmem
          rw [hcancel] at hmem
          exact hg (hGy_fin.mem_toFinset.mpr hmem)
        exact Set.indicator_of_notMem hnot _
      rw [tsum_eq_sum hsupp]
      calc ∑ g ∈ hGy_fin.toFinset, I g (sliceAction b g⁻¹ y)
          ≤ ∑ _g ∈ hGy_fin.toFinset, (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun g _ => ?_
            exact Set.indicator_le_self _ (fun _ => (1 : ℝ≥0∞)) _
        _ = (hGy_fin.toFinset.card : ℝ≥0∞) := by simp
        _ ≤ (Fintype.card (Block n) : ℝ≥0∞) := by exact_mod_cast hcard
    calc ∫⁻ y, (∑' g : Γ, I g (sliceAction b g⁻¹ y)) ∂fair
        ≤ ∫⁻ _y, (Fintype.card (Block n) : ℝ≥0∞) ∂fair := lintegral_mono hpt
      _ = (Fintype.card (Block n) : ℝ≥0∞) := by simp
  rw [hLHS] at hRHS
  exact (ENNReal.natCast_lt_top (Fintype.card (Block n))).not_ge hRHS

/-- Strict lexicographic linear order on `X` induced by `packCantor.symm : X ≃ₜ (ℕ → Bool)`. -/
def lexLt (x y : X) : Prop :=
  ∃ n : ℕ, (∀ i < n, packCantor.symm x i = packCantor.symm y i) ∧
    packCantor.symm x n = false ∧ packCantor.symm y n = true

theorem lexLt_irrefl (x : X) : ¬ lexLt x x := by
  rintro ⟨n, _, hf, ht⟩
  rw [hf] at ht
  exact Bool.noConfusion ht

theorem lexLt_trans {x y z : X} (h1 : lexLt x y) (h2 : lexLt y z) : lexLt x z := by
  rcases h1 with ⟨n, hn, hxf, hyt⟩
  rcases h2 with ⟨m, hm, hyf, hzt⟩
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · refine ⟨n, fun i hi => (hn i hi).trans (hm i (hi.trans hnm)), hxf, ?_⟩
    rw [← hm n hnm, hyt]
  · rw [hyt] at hyf
    exact Bool.noConfusion hyf
  · refine ⟨m, fun i hi => (hn i (hi.trans hmn)).trans (hm i hi), ?_, hzt⟩
    rw [hn m hmn, hyf]

theorem lexLt_trichotomous {x y : X} (hne : x ≠ y) : lexLt x y ∨ lexLt y x := by
  have hex : ∃ n, packCantor.symm x n ≠ packCantor.symm y n := by
    by_contra hall
    push Not at hall
    exact hne (packCantor.symm.injective (funext hall))
  set n := Nat.find hex
  have hn_ne : packCantor.symm x n ≠ packCantor.symm y n := Nat.find_spec hex
  have hmin : ∀ i < n, packCantor.symm x i = packCantor.symm y i := fun i hi =>
    not_not.mp (Nat.find_min hex hi)
  cases hx : packCantor.symm x n <;> cases hy : packCantor.symm y n
  · exact (hn_ne (hx.trans hy.symm)).elim
  · exact Or.inl ⟨n, hmin, hx, hy⟩
  · exact Or.inr ⟨n, fun i hi => (hmin i hi).symm, hy, hx⟩
  · exact (hn_ne (hx.trans hy.symm)).elim

theorem measurableSet_lexLt : MeasurableSet {p : X × X | lexLt p.1 p.2} := by
  have heq : {p : X × X | lexLt p.1 p.2} =
      ⋃ n : ℕ,
        (⋂ i : ℕ, ⋂ (_ : i < n),
          {p : X × X | packCantor.symm p.1 i = packCantor.symm p.2 i}) ∩
        {p : X × X | packCantor.symm p.1 n = false} ∩
        {p : X × X | packCantor.symm p.2 n = true} := by
    ext p
    simp [lexLt, and_assoc]
  rw [heq]
  have hm1 : ∀ k, Measurable (fun p : X × X => packCantor.symm p.1 k) := fun k =>
    (measurable_pi_apply k).comp (measurable_packCantor_symm.comp measurable_fst)
  have hm2 : ∀ k, Measurable (fun p : X × X => packCantor.symm p.2 k) := fun k =>
    (measurable_pi_apply k).comp (measurable_packCantor_symm.comp measurable_snd)
  exact MeasurableSet.iUnion fun n =>
    ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hm1 i) (hm2 i)).inter
      (measurableSet_eq_fun (hm1 n) measurable_const)).inter
      (measurableSet_eq_fun (hm2 n) measurable_const)

private theorem exists_lexLt_min (s : Finset X) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ y ∈ s, y ≠ m → lexLt m y := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs_empty : s = ∅
    · subst hs_empty
      refine ⟨a, Finset.mem_singleton_self a, fun y hy hne => ?_⟩
      exact (hne (Finset.mem_singleton.mp hy)).elim
    · obtain ⟨m, hm, hmin⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hs_empty)
      have hne : a ≠ m := fun h => ha (h ▸ hm)
      rcases lexLt_trichotomous hne with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy hya => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact (hya rfl).elim
        · by_cases hym : y = m
          · rwa [hym]
          · exact lexLt_trans ham (hmin y hys hym)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy hym => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hma
        · exact hmin y hys hym

/-- Given a Borel map `f : Source → X` whose fibers lie in single `action`-orbits and whose
values are `action`-orbit-monotone for `≤ᵀ`, there is a Borel subset `B ⊆ range f` that is
Turing-cofinal in `X` (constructed internally as the image of a Borel subset `E ⊆ Source` on
which `f` is injective). -/
theorem borel_cofinal_image_of_reduction {f : Source → X} (hf : Measurable f)
    (hsep : ∀ p q : Source, f p = f q → ∃ g : Γ, action g p = q)
    (horbit : ∀ g : Γ, ∀ p : Source, oracle (f (action g p)) ≤ᵀ oracle (f p)) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ range f ∧ ∀ b : X, ∃ y ∈ B, oracle b ≤ᵀ oracle y := by
  let S_fin : Set Source := {p | {g : Γ | f (action g p) = f p}.Finite}
  have hSfin_eq : S_fin = ⋃ (F : Finset Γ), ⋂ (g : Γ), ⋂ (_ : g ∉ F),
      {p : Source | f (action g p) ≠ f p} := by
    ext p
    simp only [S_fin, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hfin
      exact ⟨hfin.toFinset, fun g hg heq => hg (hfin.mem_toFinset.mpr heq)⟩
    · rintro ⟨F, hF⟩
      exact F.finite_toSet.subset fun g hg => by
        by_contra hgF; exact hF g hgF hg
  have hSfin_ms : MeasurableSet S_fin := by
    rw [hSfin_eq]
    exact MeasurableSet.iUnion fun F => MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (hf.comp (action_measurable g)) hf).compl
  let E : Set Source :=
    {p ∈ S_fin | ∀ g : Γ, g ≠ 1 → f (action g p) = f p → lexLt p.2.val (action g p).2.val}
  have hE_eq : E = S_fin ∩ ⋂ (g : Γ), ⋂ (_ : g ≠ 1),
      ({p : Source | f (action g p) = f p}ᶜ ∪
        {p : Source | lexLt p.2.val (action g p).2.val}) := by
    ext p
    simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨hpS, hmin⟩
      refine ⟨hpS, fun g hg => ?_⟩
      by_cases heq : f (action g p) = f p
      · exact Or.inr (hmin g hg heq)
      · exact Or.inl heq
    · rintro ⟨hpS, hall⟩
      refine ⟨hpS, fun g hg heq => ?_⟩
      rcases hall g hg with hne | hlt
      · exact (hne heq).elim
      · exact hlt
  have hE_ms : MeasurableSet E := by
    rw [hE_eq]
    refine hSfin_ms.inter (MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => ?_)
    have h1 := (measurableSet_eq_fun (hf.comp (action_measurable g)) hf).compl
    have hpair : Measurable (fun p : Source => (p.2.val, (action g p).2.val)) :=
      (measurable_snd.subtype_coe).prodMk ((measurable_snd.subtype_coe).comp (action_measurable g))
    exact h1.union (hpair measurableSet_lexLt)
  have hInj : Set.InjOn f E := by
    intro p hp q hq hpq
    obtain ⟨g, rfl⟩ := hsep p q hpq
    by_cases hg : g = 1
    · simp [hg]
    · have h1 : lexLt p.2.val (action g p).2.val := hp.2 g hg hpq.symm
      have hg_inv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
      have hact_inv : action g⁻¹ (action g p) = p := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      have h2 : lexLt (action g p).2.val p.2.val := by
        have := hq.2 g⁻¹ hg_inv (by rw [hact_inv]; exact hpq)
        rwa [hact_inv] at this
      exact (lexLt_irrefl p.2.val (lexLt_trans h1 h2)).elim
  have hB_ms : MeasurableSet (f '' E) := hE_ms.image_of_measurable_injOn hf hInj
  refine ⟨f '' E, hB_ms, image_subset_range f E, ?_⟩
  intro b
  -- Countable fibers of f globally from hsep
  have hc_f : ∀ y : X, {p : Source | f p = y}.Countable := by
    intro y
    by_cases hex : ∃ p₀ : Source, f p₀ = y
    · obtain ⟨p₀, hp₀⟩ := hex
      refine (Set.countable_range (fun g : Γ => action g p₀)).mono ?_
      intro p hp
      obtain ⟨g, hg⟩ := hsep p₀ p (hp₀.trans hp.symm)
      exact ⟨g, hg⟩
    · have hempty : {p : Source | f p = y} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hp; exact hex ⟨p, hp⟩
      rw [hempty]; exact Set.countable_empty
  -- Extend slice b of f to X for slice_recovery and finite_fiber_ae
  let G (x : FreePart) := f (b, x)
  let H := Function.extend (Subtype.val : FreePart → X) G (fun _ => 0)
  have he (x : FreePart) : H x.val = f (b, x) :=
    Subtype.val_injective.extend_apply G _ x
  have hmH : Measurable H :=
    (MeasurableEmbedding.subtype_coe measurable_free).measurable_extend
      (hf.comp measurable_prodMk_left) measurable_const
  have hcH (y : X) : {x ∈ FreePart | H x = y}.Countable := by
    apply ((hc_f y).image (fun p : Source => p.2.val)).mono
    rintro x ⟨hx, hxy⟩
    exact ⟨(b, ⟨x, hx⟩), (he ⟨x, hx⟩).symm.trans hxy, rfl⟩
  have ha (a : Alphabet) (x : X) (hx : x ∈ FreePart) :
      oracle (H (arrow a b x)) ≤ᵀ oracle (H x) := by
    have hh := generator_below horbit a (b, ⟨x, hx⟩)
    let z := movePoint a (b, ⟨x, hx⟩)
    exact (show oracle (H z.2.val) ≤ᵀ oracle (H (⟨x, hx⟩ : FreePart).val) by
      rw [he, he]; exact hh)
  have hu : ∀ᵐ x ∂fair, oracle b ≤ᵀ oracle (H x) := by
    apply slice_recovery b hmH hcH
    · intro s x hx
      have hh := ha (.inl s.val) x hx
      rw [show arrow (.inl s.val) b x = child 4096 s x by
        simp [arrow, addPattern, child]; rfl] at hh
      exact hh
    · exact fun r => ha (.inr r)
  have hfin_ae : ∀ᵐ x ∂fair, {g : Γ | H (sliceAction b g x) = H x}.Finite :=
    finite_fiber_ae b hmH hcH
  obtain ⟨x, hx_free, hbx, hfinx⟩ := (ae_free.and (hu.and hfin_ae)).exists
  let p₀ : Source := (b, ⟨x, hx_free⟩)
  have hG0_eq : {g : Γ | f (action g p₀) = f p₀} = {g : Γ | H (sliceAction b g x) = H x} := by
    ext g
    simp only [mem_ofPred_eq]
    obtain ⟨h1, h2⟩ := action_eq_sliceAction g p₀
    have hact_eq : f (action g p₀) = H (sliceAction b g x) := by
      have hp_eq : action g p₀ = (b, (action g p₀).2) := Prod.ext h1 rfl
      rw [hp_eq, ← he (action g p₀).2, h2]
    rw [hact_eq, ← he ⟨x, hx_free⟩]
  have hG0_fin : {g : Γ | f (action g p₀) = f p₀}.Finite := by rwa [hG0_eq]
  have h1_mem : (1 : Γ) ∈ hG0_fin.toFinset := by
    rw [hG0_fin.mem_toFinset]; simp
  let imgX : Finset X := hG0_fin.toFinset.image (fun g => (action g p₀).2.val)
  have himg_ne : imgX.Nonempty := ⟨(action 1 p₀).2.val, Finset.mem_image_of_mem _ h1_mem⟩
  obtain ⟨x_min, hx_min_mem, hx_min_lt⟩ := exists_lexLt_min imgX himg_ne
  obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := Finset.mem_image.mp hx_min_mem
  have hfg0 : f (action g₀ p₀) = f p₀ := hG0_fin.mem_toFinset.mp hg₀_mem
  let p_min : Source := action g₀ p₀
  have hp_min_S : p_min ∈ S_fin := by
    show {g : Γ | f (action g p_min) = f p_min}.Finite
    have hsub : {g : Γ | f (action g p_min) = f p_min} ⊆
        (fun h => h * g₀⁻¹) '' {h : Γ | f (action h p₀) = f p₀} := by
      intro g hg
      refine ⟨g * g₀, ?_, by group⟩
      simp only [mem_ofPred_eq] at hg ⊢
      have hmul : action (g * g₀) p₀ = action g p_min := by
        simp [p_min, map_mul, Equiv.Perm.mul_apply]
      rw [hmul, hg, hfg0]
    exact (hG0_fin.image _).subset hsub
  have hp_min_E : p_min ∈ E := by
    refine ⟨hp_min_S, fun g hg hfg => ?_⟩
    have hmul : action g p_min = action (g * g₀) p₀ := by
      simp [p_min, map_mul, Equiv.Perm.mul_apply]
    have hgg0_mem : g * g₀ ∈ hG0_fin.toFinset := by
      rw [hG0_fin.mem_toFinset]
      show f (action (g * g₀) p₀) = f p₀
      rw [← hmul, hfg, hfg0]
    have hy_in : (action g p_min).2.val ∈ imgX := by
      rw [hmul]
      exact Finset.mem_image_of_mem _ hgg0_mem
    have hy_ne : (action g p_min).2.val ≠ x_min := by
      intro heq
      have hfst : (action g p_min).1 = p_min.1 := (action_eq_sliceAction g p_min).1
      have hsnd : (action g p_min).2 = p_min.2 := Subtype.ext (heq.trans hg₀_eq.symm)
      exact hg (action_free g p_min (Prod.ext hfst hsnd))
    have hlt := hx_min_lt (action g p_min).2.val hy_in hy_ne
    rwa [← hg₀_eq] at hlt
  refine ⟨f p_min, ⟨p_min, hp_min_E, rfl⟩, ?_⟩
  have hfp : f p_min = H x := by
    rw [show f p_min = f p₀ from hfg0, ← he ⟨x, hx_free⟩]
  rwa [hfp]

end TruthMines.Results.Martin
