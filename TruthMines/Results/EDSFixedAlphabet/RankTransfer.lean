module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TruthMines.Results.EDSFixedAlphabet.MortalityTransfer

/-!
# Minimum rank from mortality without a strong-connectivity hypothesis

Instead of splitting the state graph into SCCs, take the union C of the
minimum-rank images. The quotient by the vectors supported on C detects
entry into C. The span of differences of the image indicators detects
minimum rank on C. The sum of the two representation dimensions is
at most the ambient number of states minus the minimum rank.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.RankTransfer

open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer

universe q s a
variable {Q : Type q} {S : Type s} {α : Type a} [Monoid S] [Fintype Q] [DecidableEq Q]

noncomputable section

abbrev Vector (Q : Type*) := Q →₀ ℚ

def stateAction (φ : S →* Function.End Q) (s : S) : Q → Q := fun x => φ s x

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem stateAction_one (φ : S →* Function.End Q) :
    stateAction φ 1 = id := by
  funext x
  change φ 1 x = x
  rw [map_one]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem stateAction_mul (φ : S →* Function.End Q) (s t : S) :
    stateAction φ (s*t) = stateAction φ s ∘ stateAction φ t := by
  funext x
  change φ (s*t) x = φ s (φ t x)
  rw [map_mul]
  rfl

def linearize (φ : S →* Function.End Q) : S →* Module.End ℚ (Vector Q) where
  toFun s := Finsupp.lmapDomain ℚ ℚ (stateAction φ s)
  map_one' := by
    rw [stateAction_one]
    exact Finsupp.lmapDomain_id ℚ ℚ
  map_mul' s t := by
    rw [stateAction_mul]
    exact Finsupp.lmapDomain_comp ℚ ℚ (stateAction φ t) (stateAction φ s)

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem linearize_single (φ : S →* Function.End Q) (s : S) (x : Q) :
    linearize φ s (Finsupp.single x 1) = Finsupp.single (stateAction φ s x) 1 := by
  change Finsupp.mapDomain (stateAction φ s) (Finsupp.single x 1) = _
  exact Finsupp.mapDomain_single

def fullImage (φ : S →* Function.End Q) (s : S) : Finset Q :=
  Finset.univ.image (stateAction φ s)

theorem fullImage_prod (φ : S →* Function.End Q) (s t : S) :
    fullImage φ (s*t) = (fullImage φ t).image (stateAction φ s) := by
  simp only [fullImage, stateAction_mul, Finset.image_image]

variable (φ : S →* Function.End Q) (r : ℕ)

def Core : Set Q := {q | ∃ t : S, (fullImage φ t).card = r ∧ q ∈ fullImage φ t}

theorem image_min_card (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s t : S) (ht : (fullImage φ t).card = r) :
    ((fullImage φ t).image (stateAction φ s)).card = r := by
  refine le_antisymm ((Finset.card_image_le).trans_eq ht) ?_
  rw [← fullImage_prod]
  exact lo _

theorem image_min_eq_full (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s t : S) (hs : (fullImage φ s).card = r) (ht : (fullImage φ t).card = r) :
    (fullImage φ t).image (stateAction φ s) = fullImage φ s := by
  apply Finset.eq_of_subset_of_card_le (Finset.image_subset_image (Finset.subset_univ _))
  change (fullImage φ s).card ≤ ((fullImage φ t).image (stateAction φ s)).card
  rw [hs, image_min_card φ r lo s t ht]

theorem core_closed (lo : ∀ s, r ≤ (fullImage φ s).card) (s : S)
    {x : Q} (hx : x ∈ Core φ r) : stateAction φ s x ∈ Core φ r := by
  obtain ⟨t,ht,hx⟩ := hx
  refine ⟨s*t, ?_, ?_⟩
  · rw [fullImage_prod, image_min_card φ r lo s t ht]
  · rw [fullImage_prod]
    exact Finset.mem_image_of_mem _ hx

abbrev coreSpace := Finsupp.supported ℚ ℚ (Core φ r)

theorem coreSpace_invariant (lo : ∀ s, r ≤ (fullImage φ s).card) :
    Invariant (linearize φ) (coreSpace φ r) := by
  intro s x hx
  have hmap : linearize φ s x ∈ (coreSpace φ r).map (linearize φ s) := ⟨x,hx,rfl⟩
  change _ ∈ (Finsupp.supported ℚ ℚ (Core φ r)).map
    (Finsupp.lmapDomain ℚ ℚ (stateAction φ s)) at hmap
  rw [Finsupp.lmapDomain_supported] at hmap
  have hsub : stateAction φ s '' Core φ r ⊆ Core φ r := by
    rintro _ ⟨x,hx,rfl⟩
    exact core_closed φ r lo s hx
  exact Finsupp.supported_mono hsub hmap

def indicator (X : Finset Q) : Vector Q :=
  ∑ x ∈ X, Finsupp.single x 1

omit [Fintype Q] in
@[simp] theorem indicator_apply (X : Finset Q) (x : Q) :
    indicator X x = if x ∈ X then 1 else 0 := by
  classical
  simp [indicator, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

omit [Fintype Q] in
theorem indicator_inj : Function.Injective (indicator (Q := Q)) := by
  intro X Y h
  ext x
  have hx := congrArg (fun z : Vector Q => z x) h
  simp only [indicator_apply] at hx
  by_cases hX : x ∈ X <;> by_cases hY : x ∈ Y
  · simp [hX,hY]
  · simp [hX,hY] at hx
  · simp [hX,hY] at hx
  · simp [hX,hY]

theorem linearize_indicator_min (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s t : S) (ht : (fullImage φ t).card = r) :
    linearize φ s (indicator (fullImage φ t)) = indicator (fullImage φ (s*t)) := by
  have hi : Set.InjOn (stateAction φ s) ↑(fullImage φ t) := Finset.card_image_iff.mp (by
    rw [image_min_card φ r lo s t ht, ht])
  rw [fullImage_prod]
  simp only [indicator, map_sum, linearize_single]
  exact (Finset.sum_image (f := fun x : Q => Finsupp.single x (1 : ℚ)) hi).symm

def differenceGenerators : Set (Vector Q) :=
  {z | ∃ s t : S, (fullImage φ s).card = r ∧ (fullImage φ t).card = r ∧
      z = indicator (fullImage φ s) - indicator (fullImage φ t)}

abbrev differenceSpace := Submodule.span ℚ (differenceGenerators φ r)

theorem differenceSpace_invariant (lo : ∀ s, r ≤ (fullImage φ s).card) :
    Invariant (linearize φ) (differenceSpace φ r) := by
  intro s x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a,b,ha,hb,rfl⟩ := hx
      rw [map_sub, linearize_indicator_min φ r lo s a ha, linearize_indicator_min φ r lo s b hb]
      apply Submodule.subset_span
      exact ⟨s*a,s*b,by rw [fullImage_prod, image_min_card φ r lo _ _ ha],
        by rw [fullImage_prod, image_min_card φ r lo _ _ hb],rfl⟩
  | zero => simp
  | add x y hx hy ix iy => rw [map_add]; exact Submodule.add_mem _ ix iy
  | smul c x hx ix => rw [map_smul]; exact Submodule.smul_mem _ c ix

theorem diff_le_core : differenceSpace φ r ≤ coreSpace φ r := by
  apply Submodule.span_le.mpr
  have h (s : S) (hs : (fullImage φ s).card = r) :
      indicator (fullImage φ s) ∈ coreSpace φ r := by
    apply Submodule.sum_mem
    intro q hq
    exact Finsupp.single_mem_supported (R := ℚ) (1 : ℚ) ⟨s,hs,hq⟩
  rintro _ ⟨s,t,hs,ht,rfl⟩
  exact Submodule.sub_mem _ (h s hs) (h t ht)

theorem min_le_diff_ker (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s : S) (hs : (fullImage φ s).card = r) :
    differenceSpace φ r ≤ LinearMap.ker (linearize φ s) := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,b,ha,hb,rfl⟩
  change linearize φ s (indicator (fullImage φ a) - indicator (fullImage φ b)) = 0
  rw [map_sub, linearize_indicator_min φ r lo s a ha,
    linearize_indicator_min φ r lo s b hb, fullImage_prod φ s a, fullImage_prod φ s b,
    image_min_eq_full φ r lo s a hs ha, image_min_eq_full φ r lo s b hs hb, sub_self]

theorem diff_killed_core_image (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s t : S) (ht : (fullImage φ t).card = r)
    (hk : differenceSpace φ r ≤ LinearMap.ker (linearize φ s)) :
    stateAction φ s '' Core φ r = ↑((fullImage φ t).image (stateAction φ s)) := by
  have hh (u : S) (hu : (fullImage φ u).card = r) :
      (fullImage φ u).image (stateAction φ s) = (fullImage φ t).image (stateAction φ s) := by
    have hh := hk (Submodule.subset_span (show
      indicator (fullImage φ u) - indicator (fullImage φ t) ∈ differenceGenerators φ r from
        ⟨u,t,hu,ht,rfl⟩))
    change linearize φ s (indicator (fullImage φ u) - indicator (fullImage φ t)) = 0 at hh
    rw [map_sub, linearize_indicator_min φ r lo s u hu,
      linearize_indicator_min φ r lo s t ht, fullImage_prod φ s u, fullImage_prod φ s t] at hh
    exact indicator_inj (sub_eq_zero.mp hh)
  ext x
  constructor
  · rintro ⟨q,⟨u,hu,hq⟩,rfl⟩
    change stateAction φ s q ∈ (fullImage φ t).image (stateAction φ s)
    rw [← hh u hu]
    exact Finset.mem_image_of_mem _ hq
  · intro hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨q,⟨t,ht,hq⟩,rfl⟩

theorem min_core_image (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s : S) (hs : (fullImage φ s).card = r) :
    stateAction φ s '' Core φ r = ↑(fullImage φ s) := by
  rw [diff_killed_core_image φ r lo s s hs (min_le_diff_ker φ r lo s hs),
    image_min_eq_full φ r lo s s hs hs]

theorem entry_iff (lo : ∀ s, r ≤ (fullImage φ s).card) (s : S) :
    onQuotient (linearize φ) (coreSpace φ r) (coreSpace_invariant φ r lo) s = 0 ↔
      (↑(fullImage φ s) : Set Q) ⊆ Core φ r := by
  rw [quotient_zero_iff]
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hz := h (Finsupp.single x 1)
    rw [linearize_single] at hz
    change Finsupp.single (stateAction φ s x) 1 ∈ Finsupp.supported ℚ ℚ (Core φ r) at hz
    rw [Finsupp.supported_eq_span_single, Finsupp.single_mem_span_single] at hz
    exact hz
  · intro h x
    have hz : linearize φ s x ∈ (⊤ : Submodule ℚ (Vector Q)).map (linearize φ s) :=
      ⟨x,Submodule.mem_top,rfl⟩
    change _ ∈ (⊤ : Submodule ℚ (Vector Q)).map
      (Finsupp.lmapDomain ℚ ℚ (stateAction φ s)) at hz
    rw [← Finsupp.supported_univ (M := ℚ) (R := ℚ), Finsupp.lmapDomain_supported] at hz
    apply Finsupp.supported_mono _ hz
    simpa [fullImage] using h

omit [Fintype Q] [DecidableEq Q] in
theorem finrank_indicator_supported (X : Finset Q) :
    Module.finrank ℚ (Finsupp.supported ℚ ℚ (X : Set Q)) = X.card := by
  let E := Finsupp.supportedEquivFinsupp (M := ℚ) (R := ℚ) (X : Set Q)
  rw [E.finrank_eq]
  exact Module.finrank_eq_card_finset_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ↥X))

theorem dim_budget (lo : ∀ s, r ≤ (fullImage φ s).card)
    (s : S) (hs : (fullImage φ s).card = r) :
    Module.finrank ℚ (Vector Q ⧸ coreSpace φ r) +
      Module.finrank ℚ (differenceSpace φ r) ≤ Fintype.card Q-r := by
  let U := coreSpace φ r
  let V := differenceSpace φ r
  let L := (linearize φ s).domRestrict U
  have hmap : LinearMap.range L = Finsupp.supported ℚ ℚ (fullImage φ s : Set Q) := by
    change LinearMap.range ((Finsupp.lmapDomain ℚ ℚ (stateAction φ s)).domRestrict U) = _
    have hd (F : Vector Q →ₗ[ℚ] Vector Q) : LinearMap.range (F.domRestrict U) = U.map F := by
      ext x
      constructor
      · rintro ⟨⟨y,hy⟩,rfl⟩
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy⟩,rfl⟩
    rw [hd, Finsupp.lmapDomain_supported, min_core_image φ r lo s hs]
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  have hq := U.finrank_quotient_add_finrank
  have hQ : Module.finrank ℚ (Vector Q) = Fintype.card Q := by
    exact Module.finrank_eq_card_basis (Finsupp.basisSingleOne (R := ℚ) (ι := Q))
  have hr : Module.finrank ℚ L.range = r := by
    rw [hmap, finrank_indicator_supported, hs]
  let J : V →ₗ[ℚ] L.ker := (Submodule.inclusion (diff_le_core φ r)).codRestrict L.ker (by
    intro x
    exact min_le_diff_ker φ r lo s hs x.property)
  have hJ : Function.Injective J := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : L.ker => ((z : U) : Vector Q)) h)
  have hJV : Module.finrank ℚ J.range = Module.finrank ℚ V := LinearMap.finrank_range_of_inj hJ
  have hV : Module.finrank ℚ V ≤ Module.finrank ℚ L.ker := by
    rw [← hJV]
    exact Submodule.finrank_le J.range
  have hk : r + Module.finrank ℚ L.ker = Module.finrank ℚ U := by
    rw [← hr]
    exact hdim
  have hle : Module.finrank ℚ (Vector Q ⧸ U) + Module.finrank ℚ V + r ≤ Fintype.card Q := by
    calc
      _ ≤ Module.finrank ℚ (Vector Q ⧸ U) + Module.finrank ℚ L.ker + r :=
        Nat.add_le_add_right (Nat.add_le_add_left hV _) _
      _ = Module.finrank ℚ (Vector Q ⧸ U) + Module.finrank ℚ U := by
        rw [Nat.add_assoc, Nat.add_comm (Module.finrank ℚ L.ker) r, hk]
      _ = _ := hq.trans hQ
  exact Nat.le_sub_of_add_le hle

/-- The named word for entry is followed by the named word for rank on C. -/
theorem min_rank_of_mortality [Fintype α] (letters : α → S) (C : ℕ)
    (lo : ∀ s, r ≤ (fullImage φ s).card) (w₀ : List α)
    (h₀ : (fullImage φ (wordValue letters w₀)).card = r)
    (hM : ∀ (X : Type q) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]
      (R : S →* Module.End ℚ X), R (wordValue letters w₀) = 0 →
      ∃ w : List α, R (wordValue letters w) = 0 ∧
        w.length ≤ C * budget (Fintype.card α) (Module.finrank ℚ X)) :
    ∃ w : List α, (fullImage φ (wordValue letters w)).card = r ∧
      w.length ≤ C * budget (Fintype.card α) (Fintype.card Q-r) := by
  let U := coreSpace φ r
  let V := differenceSpace φ r
  let RU := onQuotient (linearize φ) U (coreSpace_invariant φ r lo)
  let RV := onInvariant (linearize φ) V (differenceSpace_invariant φ r lo)
  have hu : RU (wordValue letters w₀) = 0 := (entry_iff φ r lo _).mpr
    (fun _ hx => ⟨_,h₀,hx⟩)
  have hv : RV (wordValue letters w₀) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact min_le_diff_ker φ r lo _ h₀ x.property
  obtain ⟨a,ha,haL⟩ := hM (Vector Q ⧸ U) RU hu
  obtain ⟨b,hb,hbL⟩ := hM V RV hv
  have henter := (entry_iff φ r lo (wordValue letters a)).mp ha
  have hkill : V ≤ LinearMap.ker (linearize φ (wordValue letters b)) := by
    intro x hx
    have h := LinearMap.congr_fun hb ⟨x,hx⟩
    exact congrArg Subtype.val h
  have hcore := diff_killed_core_image φ r lo (wordValue letters b)
    (wordValue letters w₀) h₀ hkill
  have hs : (fullImage φ (wordValue letters (a++b))) ⊆
      (fullImage φ (wordValue letters w₀)).image (stateAction φ (wordValue letters b)) := by
    rw [wordValue_append, fullImage_prod]
    intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    have hq' : stateAction φ (wordValue letters b) x ∈ stateAction φ (wordValue letters b) '' Core φ r :=
      ⟨x,henter hx,rfl⟩
    rw [hcore] at hq'
    exact hq'
  refine ⟨a++b, le_antisymm ?_ (lo _), ?_⟩
  · have hc := Finset.card_le_card hs
    rwa [image_min_card φ r lo _ _ h₀] at hc
  · rw [List.length_append]
    calc
      _ ≤ C*budget (Fintype.card α) (Module.finrank ℚ (Vector Q ⧸ U)) +
          C*budget (Fintype.card α) (Module.finrank ℚ V) := Nat.add_le_add haL hbL
      _ ≤ C*budget (Fintype.card α)
          (Module.finrank ℚ (Vector Q ⧸ U) + Module.finrank ℚ V) := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left C (budget_superadditive _ _ _)
      _ ≤ _ := Nat.mul_le_mul_left C (budget_mono _ (dim_budget φ r lo _ h₀))

end

end TruthMines.Results.EDSFixedAlphabet.RankTransfer
