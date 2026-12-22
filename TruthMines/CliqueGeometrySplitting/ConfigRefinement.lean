module

public import TruthMines.CliqueGeometrySplitting.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Canonical 1-Dimensional Vertex Refinement and Automorphism Bounds on Edge Configurations

Isomorphism-equivariant 1-dimensional naive vertex refinement (`cfgWlColor`), stability transfer to
symmetric color-union graphs, and configuration automorphism group bounds on arbitrary-rank
edge-colored configurations `EdgeConfig V C`:

* `cfgWlColor cfg pins`: canonical stable 1-dimensional naive vertex refinement tracking out-neighbor
  color multisets across all constituent colors `e : C` (including asymmetric/oriented colors).
* `cfgWlColor_refines_wlColor_colorUnionGraph`: `cfgWlColor cfg pins` refines `wlColor` on every
  symmetric color-union graph of `cfg`, transferring geometric discrete splitting on the
  nondominant graph directly to `cfgWlColor`.
* `ConfigIso`, `cfgWlColor_iso`, `configAut_eq_refl_of_isDiscrete`, and
  `card_configAut_le_pow_of_isDiscrete`: discrete `cfgWlColor cfg pins` fixes every configuration
  automorphism fixing `pins`, bounding `Nat.card (ConfigAut cfg) ≤ |V|^|pins|`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Color-Preserving Isomorphisms of Arbitrary-Rank Configurations -/

/-- Color- and orientation-preserving isomorphism between two `C`-colored configurations
`cfg₁ : EdgeConfig V C` and `cfg₂ : EdgeConfig W C`. -/
structure ConfigIso {V W C : Type*} (cfg₁ : EdgeConfig V C) (cfg₂ : EdgeConfig W C)
    extends V ≃ W where
  map_color' : ∀ u v : V, cfg₂.color (toFun u) (toFun v) = cfg₁.color u v

namespace ConfigIso

/-- Identity configuration isomorphism. -/
def refl {V C : Type*} (cfg : EdgeConfig V C) : ConfigIso cfg cfg where
  toEquiv := Equiv.refl V
  map_color' := fun _ _ => rfl

/-- Inverse of a configuration isomorphism. -/
def symm {V W C : Type*} {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) : ConfigIso cfg₂ cfg₁ where
  toEquiv := φ.toEquiv.symm
  map_color' := fun w₁ w₂ => by
    have h := φ.map_color' (φ.toEquiv.symm w₁) (φ.toEquiv.symm w₂)
    simp at h
    exact h.symm

end ConfigIso

/-! ## Canonical Iterated 1-Dimensional Naive Refinement on `EdgeConfig V C` -/

/-- Out-neighborhood `{w : V | cfg.color u w = e}` of vertex `u` in constituent color `e`. -/
def cfgOutFinset {V C : Type*} [Fintype V] [DecidableEq C]
    (cfg : EdgeConfig V C) (e : C) (u : V) : Finset V :=
  Finset.univ.filter (fun w => cfg.color u w = e)

/-- Canonical 1-WL step signature of vertex `u` on `cfg : EdgeConfig V C`: current vertex color
`[c u]` followed by the sorted multiset of `e`-out-neighbor colors for each constituent color
`e ∈ C` in canonical order. -/
def cfgWlSig {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : List (List ℕ) :=
  [c u] :: (((Finset.univ : Finset C).sort (· ≤ ·)).map fun e =>
    (((cfgOutFinset cfg e u).val.map c).sort (· ≤ ·)))

/-- Sorted palette of all configuration 1-WL signatures occurring in `cfg` under `c`. -/
def cfgWlPalette {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) : List (List (List ℕ)) :=
  ((Finset.univ : Finset V).image (cfgWlSig cfg c)).sort (· ≤ ·)

/-- One round of canonical 1-dimensional naive vertex refinement on `cfg`. -/
def cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : ℕ :=
  (cfgWlPalette cfg c).idxOf (cfgWlSig cfg c u)

/-- `k`-round iterated configuration color refinement starting from `initColor pins`. -/
def cfgWlIterColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) (k : ℕ) : V → ℕ :=
  (cfgWlStepColor cfg)^[k] (initColor pins)

/-- Stable canonical 1-dimensional naive vertex refinement on `cfg` after individualizing `pins`
(Sun & Wilmes, *STOC 2015*, §1.3). -/
def cfgWlColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) : V → ℕ :=
  cfgWlIterColor cfg pins (Fintype.card V)

lemma cfgWlSig_mem_cfgWlPalette {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) :
    cfgWlSig cfg c u ∈ cfgWlPalette cfg c := by
  unfold cfgWlPalette
  rw [Finset.mem_sort]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ u)

lemma multiset_map_cfgOutFinset_eq_iff {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (cfg : EdgeConfig V C) (e : C) (c : V → ℕ) (u v : V) :
    (cfgOutFinset cfg e u).val.map c = (cfgOutFinset cfg e v).val.map c ↔
      ∀ col : ℕ,
        (Finset.univ.filter (fun w => cfg.color u w = e ∧ c w = col)).card =
        (Finset.univ.filter (fun w => cfg.color v w = e ∧ c w = col)).card := by
  rw [Multiset.ext]
  have hcount : ∀ (x : V) (col : ℕ),
      Multiset.count col ((cfgOutFinset cfg e x).val.map c) =
        (Finset.univ.filter (fun w => cfg.color x w = e ∧ c w = col)).card := by
    intro x col
    rw [Multiset.count_map]
    have hfs : (cfgOutFinset cfg e x).filter (fun w => col = c w) =
        Finset.univ.filter (fun w => cfg.color x w = e ∧ c w = col) := by
      ext w
      simp [cfgOutFinset, eq_comm, and_comm]
    rw [← congrArg Finset.card hfs]
    rfl
  simp [hcount]

lemma cfgWlStepColor_eq_iff {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u v : V) :
    cfgWlStepColor cfg c u = cfgWlStepColor cfg c v ↔
      c u = c v ∧
        ∀ (e : C) (col : ℕ),
          (Finset.univ.filter (fun w => cfg.color u w = e ∧ c w = col)).card =
          (Finset.univ.filter (fun w => cfg.color v w = e ∧ c w = col)).card := by
  unfold cfgWlStepColor
  rw [idxOf_eq_idxOf_of_mem (cfgWlSig_mem_cfgWlPalette cfg c u) (cfgWlSig_mem_cfgWlPalette cfg c v)]
  unfold cfgWlSig
  rw [List.cons.injEq, List.singleton_inj, List.map_inj_left]
  constructor
  · rintro ⟨hc, hmap⟩
    refine ⟨hc, fun e col => ?_⟩
    have he : e ∈ (Finset.univ : Finset C).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ e)
    have hsort := hmap e he
    have hcoe := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hsort
    have hm : (cfgOutFinset cfg e u).val.map c = (cfgOutFinset cfg e v).val.map c := by
      simpa [Multiset.coe_sort] using hcoe
    exact (multiset_map_cfgOutFinset_eq_iff cfg e c u v).1 hm col
  · rintro ⟨hc, hcnt⟩
    refine ⟨hc, fun e _ => ?_⟩
    have hm : (cfgOutFinset cfg e u).val.map c = (cfgOutFinset cfg e v).val.map c :=
      (multiset_map_cfgOutFinset_eq_iff cfg e c u v).2 (hcnt e)
    rw [hm]

lemma refines_cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) :
    Refines (cfgWlStepColor cfg c) c :=
  fun u v h => ((cfgWlStepColor_eq_iff cfg c u v).1 h).1

lemma refines_cfgWlIterColor_succ {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) (k : ℕ) :
    Refines (cfgWlIterColor cfg pins (k + 1)) (cfgWlIterColor cfg pins k) := by
  simpa [cfgWlIterColor, Function.iterate_succ_apply'] using
    refines_cfgWlStepColor cfg (cfgWlIterColor cfg pins k)

lemma refines_cfgWlIterColor_le {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) {j k : ℕ} (hjk : j ≤ k) :
    Refines (cfgWlIterColor cfg pins k) (cfgWlIterColor cfg pins j) := by
  induction k, hjk using Nat.le_induction with
  | base => exact refines_refl _
  | succ m _ ih => exact refines_trans (refines_cfgWlIterColor_succ cfg pins m) ih

/-! ### Characterization and Termination of `IsConfigStable` -/

theorem isConfigStable_iff_fiber_card {V C α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] [DecidableEq α]
    (cfg : EdgeConfig V C) (χ : V → α) :
    IsConfigStable cfg χ ↔
      ∀ u v : V, χ u = χ v → ∀ (e : C) (col : α),
        (Finset.univ.filter (fun w => cfg.color u w = e ∧ χ w = col)).card =
        (Finset.univ.filter (fun w => cfg.color v w = e ∧ χ w = col)).card := by
  constructor
  · intro hSt u v huv e col
    have h := hSt u v huv e (Finset.univ.filter (fun w => χ w = col)) (isVisible_fiber χ col)
    have hfilt : ∀ x : V,
        ((Finset.univ.filter (fun w => χ w = col)).filter (fun w => cfg.color x w = e)) =
          Finset.univ.filter (fun w => cfg.color x w = e ∧ χ w = col) := by
      intro x; ext w; simp [and_comm]
    rwa [hfilt u, hfilt v] at h
  · intro hFib u v huv e S hS
    let colors : Finset α := S.image χ
    have hpart : ∀ x : V,
        S.filter (fun w => cfg.color x w = e) =
          colors.biUnion (fun col => Finset.univ.filter (fun w => cfg.color x w = e ∧ χ w = col)) := by
      intro x
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        colors, Finset.mem_image]
      constructor
      · rintro ⟨hwS, hxw⟩
        exact ⟨χ w, ⟨w, hwS, rfl⟩, hxw, rfl⟩
      · rintro ⟨col, ⟨w₀, hw₀S, rfl⟩, hxw, hEq⟩
        exact ⟨(hS w₀ w hEq.symm).1 hw₀S, hxw⟩
    have hdisj : ∀ x : V,
        Set.PairwiseDisjoint (colors : Set α)
          (fun col => Finset.univ.filter (fun w => cfg.color x w = e ∧ χ w = col)) := by
      intro x c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 := (Finset.mem_filter.1 hw₁).2.2
      have h2 := (Finset.mem_filter.1 hw₂).2.2
      exact hne (h1.symm.trans h2)
    rw [hpart u, hpart v, Finset.card_biUnion (hdisj u), Finset.card_biUnion (hdisj v)]
    exact Finset.sum_congr rfl fun col _ => hFib u v huv e col

private def cfgNumClasses {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  ((Finset.univ : Finset V).image c).card

private lemma cfgNumClasses_le_card {V : Type*} [Fintype V] (c : V → ℕ) :
    cfgNumClasses c ≤ Fintype.card V :=
  Finset.card_image_le

private lemma cfgNumClasses_le_of_refines {V : Type*} [Fintype V] {c' c : V → ℕ}
    (h : Refines c' c) :
    cfgNumClasses c ≤ cfgNumClasses c' := by
  classical
  let f : ℕ → ℕ := fun y =>
    if hy : ∃ u : V, c' u = y then c (Classical.choose hy) else 0
  have hsub : (Finset.univ : Finset V).image c ⊆ ((Finset.univ : Finset V).image c').image f := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨u, _, rfl⟩
    refine Finset.mem_image.2 ⟨c' u, Finset.mem_image_of_mem c' (Finset.mem_univ u), ?_⟩
    have hex : ∃ v : V, c' v = c' u := ⟨u, rfl⟩
    dsimp [f]
    simp only [hex, ↓reduceDIte]
    exact h _ u (Classical.choose_spec hex)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma cfgRefines_symm_of_numClasses_eq {V : Type*} [Fintype V] {c' c : V → ℕ}
    (h : Refines c' c) (heq : cfgNumClasses c = cfgNumClasses c') :
    Refines c c' := by
  classical
  intro u v huv
  by_contra hne
  let S' := (Finset.univ : Finset V).image c'
  let S := (Finset.univ : Finset V).image c
  let f : ℕ → ℕ := fun y =>
    if hy : ∃ w : V, c' w = y then c (Classical.choose hy) else 0
  have hf_val : ∀ w : V, f (c' w) = c w := by
    intro w
    have hex : ∃ z : V, c' z = c' w := ⟨w, rfl⟩
    dsimp [f]
    simp only [hex, ↓reduceDIte]
    exact h _ w (Classical.choose_spec hex)
  have himg : S'.image f = S := by
    ext z
    simp only [S, S', Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, (hf_val w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨c' w, ⟨w, rfl⟩, hf_val w⟩
  have hcard_eq : (S'.image f).card = S'.card := by
    rw [himg]
    exact heq
  have hinj := Finset.injOn_of_card_image_eq hcard_eq
  have hu_mem : c' u ∈ S' := Finset.mem_image_of_mem c' (Finset.mem_univ u)
  have hv_mem : c' v ∈ S' := Finset.mem_image_of_mem c' (Finset.mem_univ v)
  have hfeq : f (c' u) = f (c' v) := by rw [hf_val u, hf_val v, huv]
  exact hne (hinj hu_mem hv_mem hfeq)

private lemma isConfigStable_of_refines_cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {cfg : EdgeConfig V C} {c : V → ℕ}
    (hrev : Refines c (cfgWlStepColor cfg c)) :
    IsConfigStable cfg c := by
  rw [isConfigStable_iff_fiber_card]
  intro u v huv e col
  exact ((cfgWlStepColor_eq_iff cfg c u v).1 (hrev u v huv)).2 e col

private lemma cfgWlStepColor_equiv_of_isConfigStable {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {cfg : EdgeConfig V C} {c : V → ℕ}
    (hSt : IsConfigStable cfg c) :
    Refines c (cfgWlStepColor cfg c) := by
  intro u v huv
  rw [cfgWlStepColor_eq_iff]
  refine ⟨huv, fun e col => ?_⟩
  exact (isConfigStable_iff_fiber_card cfg c).1 hSt u v huv e col

private lemma isConfigStable_of_equiv {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {cfg : EdgeConfig V C} {c c' : V → ℕ}
    (h1 : Refines c c') (h2 : Refines c' c) (hSt : IsConfigStable cfg c) :
    IsConfigStable cfg c' := by
  intro u v huv e S hS
  exact hSt u v (h2 u v huv) e S (isVisible_of_refines h1 hS)

/-- `cfgWlColor cfg pins` is always configuration-stable across all constituent colors. -/
theorem cfgWlColor_stable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) :
    IsConfigStable cfg (cfgWlColor cfg pins) := by
  by_cases hempty : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hempty
    intro u
    exact IsEmpty.elim this u
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hempty
    have hex : ∃ k < Fintype.card V,
        cfgNumClasses (cfgWlIterColor cfg pins k) =
          cfgNumClasses (cfgWlIterColor cfg pins (k + 1)) := by
      by_contra hno
      have hno' : ∀ k < Fintype.card V,
          cfgNumClasses (cfgWlIterColor cfg pins k) ≠
            cfgNumClasses (cfgWlIterColor cfg pins (k + 1)) :=
        fun k hk hEq => hno ⟨k, hk, hEq⟩
      have hgrow : ∀ k ≤ Fintype.card V,
          k + 1 ≤ cfgNumClasses (cfgWlIterColor cfg pins k) := by
        intro k hk
        induction k with
        | zero =>
          rcases Fintype.card_pos_iff.1 hpos with ⟨u₀⟩
          exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u₀)⟩
        | succ m ih =>
          have hm_lt : m < Fintype.card V := Nat.lt_of_succ_le hk
          have hm_le := cfgNumClasses_le_of_refines (refines_cfgWlIterColor_succ cfg pins m)
          have hm_strict := lt_of_le_of_ne hm_le (hno' m hm_lt)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (le_of_lt hm_lt)) hm_strict)
      have h1 := hgrow (Fintype.card V) le_rfl
      have h2 := cfgNumClasses_le_card (cfgWlIterColor cfg pins (Fintype.card V))
      omega
    rcases hex with ⟨k, hk, heq⟩
    have hrev : Refines (cfgWlIterColor cfg pins k) (cfgWlIterColor cfg pins (k + 1)) :=
      cfgRefines_symm_of_numClasses_eq (refines_cfgWlIterColor_succ cfg pins k) heq
    have hSt_k : IsConfigStable cfg (cfgWlIterColor cfg pins k) :=
      isConfigStable_of_refines_cfgWlStepColor
        (by simpa [cfgWlIterColor, Function.iterate_succ_apply'] using hrev)
    have hSt_all : ∀ m : ℕ, IsConfigStable cfg (cfgWlIterColor cfg pins (k + m)) := by
      intro m
      induction m with
      | zero => simpa using hSt_k
      | succ m ih =>
        have hstep : cfgWlIterColor cfg pins (k + (m + 1)) =
            cfgWlStepColor cfg (cfgWlIterColor cfg pins (k + m)) := by
          simp [cfgWlIterColor, ← Nat.add_assoc, Function.iterate_succ_apply']
        rw [hstep]
        exact isConfigStable_of_equiv
          (cfgWlStepColor_equiv_of_isConfigStable ih)
          (refines_cfgWlStepColor cfg _) ih
    have hk_eq : k + (Fintype.card V - k) = Fintype.card V := Nat.add_sub_of_le (le_of_lt hk)
    simpa [cfgWlColor, hk_eq] using hSt_all (Fintype.card V - k)

/-- Every individualized vertex in `pins` is a singleton in `cfgWlColor cfg pins`. -/
theorem cfgWlColor_isSingleton_of_mem {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} {p : V} (hp : p ∈ pins) :
    IsSingleton (cfgWlColor cfg pins) p :=
  isSingleton_of_refines
    (refines_cfgWlIterColor_le cfg pins (Nat.zero_le (Fintype.card V)))
    (initColor_isSingleton_of_mem hp)

/-- `cfgWlColor cfg pins` is the coarsest configuration-stable coloring in which all vertices of
`pins` are singletons. -/
theorem cfgWlColor_minimal {V C α : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) (χ' : V → α)
    (hSt : IsConfigStable cfg χ') (hPins : ∀ p ∈ pins, IsSingleton χ' p) :
    Refines χ' (cfgWlColor cfg pins) := by
  suffices h : ∀ k : ℕ, Refines χ' (cfgWlIterColor cfg pins k) from h (Fintype.card V)
  intro k
  induction k with
  | zero =>
    intro u v huv
    change initColor pins u = initColor pins v
    by_cases hu : u ∈ pins
    · have hvu : v = u := hPins u hu v huv.symm
      rw [hvu]
    · have hv : v ∉ pins := by
        intro hv_mem
        have huv_eq : u = v := hPins v hv_mem u huv
        exact hu (huv_eq ▸ hv_mem)
      rw [(initColor_eq_zero_iff pins u).2 hu, (initColor_eq_zero_iff pins v).2 hv]
  | succ m ih =>
    intro u v huv
    have hstep : ∀ x : V, cfgWlIterColor cfg pins (m + 1) x =
        cfgWlStepColor cfg (cfgWlIterColor cfg pins m) x := by
      intro x; simp [cfgWlIterColor, Function.iterate_succ_apply']
    rw [hstep u, hstep v]
    rw [cfgWlStepColor_eq_iff]
    refine ⟨ih u v huv, fun e col => ?_⟩
    have hfilt : ∀ x : V,
        Finset.univ.filter (fun w => cfg.color x w = e ∧ cfgWlIterColor cfg pins m w = col) =
          (Finset.univ.filter (fun w => cfgWlIterColor cfg pins m w = col)).filter
            (fun w => cfg.color x w = e) := by
      intro x; ext w; simp [and_comm]
    rw [hfilt u, hfilt v]
    exact hSt u v huv e _ (isVisible_of_refines ih (isVisible_fiber _ col))

/-- Appending additional individualized vertices refines `cfgWlColor`. -/
theorem cfgWlColor_append_refines {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins more : List V) :
    Refines (cfgWlColor cfg (pins ++ more)) (cfgWlColor cfg pins) :=
  cfgWlColor_minimal cfg pins (cfgWlColor cfg (pins ++ more))
    (cfgWlColor_stable cfg (pins ++ more))
    (fun _ hp => cfgWlColor_isSingleton_of_mem cfg (List.mem_append_left more hp))

/-- Bridge theorem from symmetric color-union graphs to arbitrary-rank configuration refinement:
`cfgWlColor cfg pins` always refines `wlColor (cfg.colorUnionGraph S ...) pins`. In particular,
any tuple `pins` that splits a symmetric color-union graph (such as the nondominant graph `G(𝔛)`)
also splits `cfg` under `cfgWlColor`. -/
theorem cfgWlColor_refines_wlColor_colorUnionGraph {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (S : Finset C)
    (hNoDiag : cfg.diagColor ∉ S)
    (hSymm : ∀ e ∈ S, cfg.transpose e ∈ S)
    [DecidableRel (cfg.colorUnionGraph S hNoDiag hSymm).Adj]
    (pins : List V) :
    Refines (cfgWlColor cfg pins) (wlColor (cfg.colorUnionGraph S hNoDiag hSymm) pins) := by
  exact wlColor_minimal (cfg.colorUnionGraph S hNoDiag hSymm) pins (cfgWlColor cfg pins)
    (isGraphStable_of_isConfigStable cfg S hNoDiag hSymm (cfgWlColor_stable cfg pins))
    (fun _ hp => cfgWlColor_isSingleton_of_mem cfg hp)

/-! ## Isomorphism Equivariance and Automorphism Bounds -/

lemma cfgWlStepColor_iso {V W C : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype C] [LinearOrder C]
    {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) (c₁ : V → ℕ) (c₂ : W → ℕ)
    (hc : ∀ u : V, c₂ (φ.toEquiv u) = c₁ u) :
    ∀ u : V, cfgWlStepColor cfg₂ c₂ (φ.toEquiv u) = cfgWlStepColor cfg₁ c₁ u := by
  have hsig : ∀ u : V, cfgWlSig cfg₂ c₂ (φ.toEquiv u) = cfgWlSig cfg₁ c₁ u := by
    intro u
    unfold cfgWlSig
    rw [hc u]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    congr 1
    have hbij : cfgOutFinset cfg₂ e (φ.toEquiv u) =
        (cfgOutFinset cfg₁ e u).map φ.toEquiv.toEmbedding := by
      ext w
      simp only [cfgOutFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map_equiv]
      have hcol := φ.map_color' u (φ.toEquiv.symm w)
      simp at hcol
      rw [hcol]
    rw [hbij, Finset.map_val, Multiset.map_map]
    have hcomp : (c₂ ∘ ⇑φ.toEquiv.toEmbedding) = c₁ := funext hc
    rw [hcomp]
  have hpal : cfgWlPalette cfg₂ c₂ = cfgWlPalette cfg₁ c₁ := by
    unfold cfgWlPalette
    congr 1
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨φ.toEquiv.symm w, ?_⟩
      have h := hsig (φ.toEquiv.symm w)
      simp at h
      exact h.symm
    · rintro ⟨u, rfl⟩
      exact ⟨φ.toEquiv u, hsig u⟩
  intro u
  unfold cfgWlStepColor
  rw [hpal, hsig u]

/-- Equivariance of `cfgWlColor` under color- and orientation-preserving configuration
isomorphisms. -/
theorem cfgWlColor_iso {V W C : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype C] [LinearOrder C]
    {cfg₁ : EdgeConfig V C} {cfg₂ : EdgeConfig W C}
    (φ : ConfigIso cfg₁ cfg₂) (pins : List V) (u : V) :
    cfgWlColor cfg₂ (pins.map φ.toEquiv) (φ.toEquiv u) = cfgWlColor cfg₁ pins u := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  have hiter : ∀ k : ℕ, ∀ v : V,
      cfgWlIterColor cfg₂ (pins.map φ.toEquiv) k (φ.toEquiv v) =
        cfgWlIterColor cfg₁ pins k v := by
    intro k
    induction k with
    | zero =>
      intro v
      exact initColor_iso φ.toEquiv pins v
    | succ m ih =>
      intro v
      simp only [cfgWlIterColor, Function.iterate_succ_apply']
      exact cfgWlStepColor_iso φ _ _ ih v
  unfold cfgWlColor
  rw [hcard]
  exact hiter (Fintype.card V) u

/-- Any configuration automorphism fixing every vertex of a discrete `cfgWlColor` tuple `pins` is
the identity. -/
theorem configAut_eq_refl_of_isDiscrete {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} (hDisc : IsDiscrete (cfgWlColor cfg pins))
    (σ : ConfigAut cfg) (hfix : ∀ p ∈ pins, σ.toEquiv p = p) :
    σ.toEquiv = Equiv.refl V := by
  let φ : ConfigIso cfg cfg := {
    toEquiv := σ.toEquiv
    map_color' := σ.map_color'
  }
  have hmapAux : ∀ l : List V, (∀ q ∈ l, φ.toEquiv q = q) → l.map φ.toEquiv = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : φ.toEquiv a = a := hl a (List.mem_cons.2 (Or.inl rfl))
      have ht : t.map φ.toEquiv = t := ih (fun q hq => hl q (List.mem_cons.2 (Or.inr hq)))
      simp [ha, ht]
  have hmap : pins.map φ.toEquiv = pins := hmapAux pins hfix
  ext u
  have hcol := cfgWlColor_iso φ pins u
  rw [hmap] at hcol
  exact hDisc hcol

/-- Configuration automorphism bound from a discrete `cfgWlColor` tuple `pins`:
`Nat.card (ConfigAut cfg) ≤ |V|^|pins|`. -/
theorem card_configAut_le_pow_of_isDiscrete {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) {pins : List V} (hDisc : IsDiscrete (cfgWlColor cfg pins)) :
    Nat.card (ConfigAut cfg) ≤ (Fintype.card V) ^ pins.length := by
  let evalPins : ConfigAut cfg → (Fin pins.length → V) :=
    fun σ i => σ.toEquiv (pins.get i)
  have hinj : Function.Injective evalPins := by
    intro σ₁ σ₂ hEq
    have hEqEquiv : (σ₁.toEquiv.trans σ₂.toEquiv.symm) = Equiv.refl V := by
      let τ : ConfigAut cfg := {
        toEquiv := σ₁.toEquiv.trans σ₂.toEquiv.symm
        map_color' := fun u v => by
          have h2 := σ₂.map_color' (σ₂.toEquiv.symm (σ₁.toEquiv u))
            (σ₂.toEquiv.symm (σ₁.toEquiv v))
          change cfg.color (σ₂.toEquiv (σ₂.toEquiv.symm (σ₁.toEquiv u)))
            (σ₂.toEquiv (σ₂.toEquiv.symm (σ₁.toEquiv v))) = _ at h2
          simp at h2
          have h1 : cfg.color (σ₁.toEquiv u) (σ₁.toEquiv v) = cfg.color u v := σ₁.map_color' u v
          exact h2.symm.trans h1
      }
      have hfix : ∀ p ∈ pins, τ.toEquiv p = p := by
        intro p hp
        rcases List.mem_iff_get.1 hp with ⟨i, rfl⟩
        have hi : σ₁.toEquiv (pins.get i) = σ₂.toEquiv (pins.get i) := congrFun hEq i
        change σ₂.toEquiv.symm (σ₁.toEquiv (pins.get i)) = pins.get i
        rw [hi, σ₂.toEquiv.symm_apply_apply]
      exact configAut_eq_refl_of_isDiscrete cfg hDisc τ hfix
    have hSame : σ₁.toEquiv = σ₂.toEquiv := by
      ext u
      have h := Equiv.congr_fun hEqEquiv u
      change σ₂.toEquiv.symm (σ₁.toEquiv u) = u at h
      have := congrArg σ₂.toEquiv h
      simpa using this
    cases σ₁
    cases σ₂
    congr
  have : Finite (ConfigAut cfg) :=
    Finite.of_injective (fun σ : ConfigAut cfg => σ.toEquiv) (fun a b h => by
      cases a; cases b; congr)
  calc
    Nat.card (ConfigAut cfg) ≤ Nat.card (Fin pins.length → V) :=
      Nat.card_le_card_of_injective evalPins hinj
    _ = (Fintype.card V) ^ pins.length := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]


end TruthMines.CliqueGeometrySplitting
