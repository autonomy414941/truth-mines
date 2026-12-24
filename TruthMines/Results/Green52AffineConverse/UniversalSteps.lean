module

public import TruthMines.Results.Green52AffineConverse.Statement
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear Characterization, Product Closure, and Tag-Slice Lifting for `d`-Universal Step Sets

Establishes the linear-map characterization of `IsUniversalStepSet`, closure under finite products,
the abstract tag-slice subspace-tiling lift, and the forward inequalities `2 ≤ g(d) ≤ a(d) ≤ t(d)`.
-/

@[expose] public section

open scoped Pointwise

namespace TruthMines.Results.Green52AffineConverse

section CharTwoModule

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

lemma vec_add_self (x : V) : x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

lemma vec_sub_eq_add (x y : V) : x - y = x + y := by
  calc x - y = x - y + (y + y) := by rw [vec_add_self, add_zero]
    _ = (x - y + y) + y := (add_assoc _ _ _).symm
    _ = x + y := by rw [sub_add_cancel]

lemma vec_add_cancel_left (x y : V) : x + (x + y) = y := by
  rw [← add_assoc, vec_add_self, zero_add]

lemma vec_add_cancel_right (x y : V) : (x + y) + y = x := by
  rw [add_assoc, vec_add_self, add_zero]

end CharTwoModule

/-- Linear-map formulation of `d`-universality on any `𝔽₂`-module `V`: every `𝔽₂`-linear map
`L : V →ₗ[ZMod 2] 𝔽₂^d` has the same image on `D` as on `V`. -/
def IsUniversalOn (d : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (D : Set V) : Prop :=
  ∀ (L : V →ₗ[ZMod 2] BinaryCube d) (x : V), ∃ u ∈ D, L u = L x

lemma finrank_binaryCube (n : ℕ) : Module.finrank (ZMod 2) (BinaryCube n) = n :=
  Module.finrank_fin_fun (ZMod 2)

/-- Equivalence between affine-subspace `d`-universality on `𝔽₂^n` and linear-map `d`-universality. -/
theorem isUniversalStepSet_iff_isUniversalOn (d n : ℕ) (D : Set (BinaryCube n)) :
    IsUniversalStepSet d D ↔ IsUniversalOn d D := by
  constructor
  · intro hD L x
    let V : AffineSubspace (ZMod 2) (BinaryCube n) := AffineSubspace.mk' x (LinearMap.ker L)
    have hne : (V : Set (BinaryCube n)).Nonempty := ⟨x, AffineSubspace.self_mem_mk' x _⟩
    have hdir : V.direction = LinearMap.ker L := AffineSubspace.direction_mk' x (LinearMap.ker L)
    have hcodim : n ≤ Module.finrank (ZMod 2) V.direction + d := by
      rw [hdir]
      have hrank := LinearMap.finrank_range_add_finrank_ker L
      have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ d :=
        (Submodule.finrank_le _).trans_eq (finrank_binaryCube d)
      calc n = Module.finrank (ZMod 2) (BinaryCube n) := (finrank_binaryCube n).symm
        _ = Module.finrank (ZMod 2) (LinearMap.range L) +
              Module.finrank (ZMod 2) (LinearMap.ker L) := hrank.symm
        _ ≤ d + Module.finrank (ZMod 2) (LinearMap.ker L) := Nat.add_le_add_right hrange _
        _ = Module.finrank (ZMod 2) (LinearMap.ker L) + d := Nat.add_comm _ _
    rcases hD V hne hcodim with ⟨u, huV, huD⟩
    refine ⟨u, huD, ?_⟩
    have hker : u -ᵥ x ∈ LinearMap.ker L := by
      rw [← hdir]
      exact AffineSubspace.vsub_mem_direction huV (AffineSubspace.self_mem_mk' x _)
    rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    exact hker
  · intro hD V hne hcodim
    rcases hne with ⟨p, hp⟩
    let Q := V.direction.mkQ
    have hqdim :
        Module.finrank (ZMod 2) (BinaryCube n ⧸ V.direction) ≤
          Module.finrank (ZMod 2) (BinaryCube d) := by
      have hsum := Submodule.finrank_quotient_add_finrank V.direction
      change Module.finrank (ZMod 2) (BinaryCube n ⧸ V.direction) +
        Module.finrank (ZMod 2) V.direction =
        Module.finrank (ZMod 2) (BinaryCube n) at hsum
      rw [finrank_binaryCube] at hsum
      rw [finrank_binaryCube]
      omega
    obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp hqdim
    obtain ⟨u, huD, huL⟩ := hD (j.comp Q) p
    refine ⟨u, ?_, huD⟩
    have hQu : Q u = Q p := hj huL
    have hsub : u -ᵥ p ∈ V.direction := by
      change u - p ∈ V.direction
      rw [← Submodule.ker_mkQ V.direction, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hQu
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp u).mp hsub

lemma isUniversalOn_univ (d : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :
    IsUniversalOn d (Set.univ : Set V) :=
  fun _ x => ⟨x, trivial, rfl⟩

lemma isUniversalOn_prod {d : ℕ} {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {D₁ : Set V₁} {D₂ : Set V₂}
    (h₁ : IsUniversalOn d D₁) (h₂ : IsUniversalOn d D₂) :
    IsUniversalOn d (D₁ ×ˢ D₂) := by
  intro L x
  obtain ⟨u₁, hu₁, hL₁⟩ := h₁ (L.comp (LinearMap.inl (ZMod 2) V₁ V₂)) x.1
  obtain ⟨u₂, hu₂, hL₂⟩ := h₂ (L.comp (LinearMap.inr (ZMod 2) V₁ V₂)) x.2
  refine ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, ?_⟩
  have hdecomp : ∀ p : V₁ × V₂, p = (p.1, 0) + (0, p.2) := fun p => by ext <;> simp
  rw [hdecomp (u₁, u₂), hdecomp x, map_add, map_add]
  exact congrArg₂ (· + ·) hL₁ hL₂

lemma isUniversalOn_pi {d : ℕ} : ∀ {s : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {D : Fin s → Set W}, (∀ i, IsUniversalOn d (D i)) →
    IsUniversalOn d {w : Fin s → W | ∀ i, w i ∈ D i}
  | 0, W, _, _, D, _ => by
      intro L x
      refine ⟨0, fun i => Fin.elim0 i, ?_⟩
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
  | s + 1, W, _, _, D, hD => by
      intro L x
      have hhead := hD 0
      have htail : IsUniversalOn d {w : Fin s → W | ∀ i, w i ∈ D i.succ} :=
        isUniversalOn_pi (fun i => hD i.succ)
      let e : (W × (Fin s → W)) ≃ₗ[ZMod 2] (Fin (s + 1) → W) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, Fin.tail f)
          left_inv := fun p => by ext <;> simp
          right_inv := fun f => Fin.cons_self_tail f
          map_add' := fun p q => by
            ext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun c p => by
            ext i; refine Fin.cases ?_ ?_ i <;> simp }
      have hprod := isUniversalOn_prod hhead htail (L.comp e.toLinearMap) (e.symm x)
      rcases hprod with ⟨⟨u₀, uₜ⟩, ⟨hu₀, huₜ⟩, hLu⟩
      refine ⟨e (u₀, uₜ), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [e] using hu₀
        · intro j; simpa [e] using huₜ j
      · simpa using hLu

/-- Abstract tag-slice subspace-tiling lift: if `τ : B → T` has a `d`-universal slice-avoiding set
`U_Δ ⊆ B` for every tag difference `Δ ∈ T`, then the graph of `τ` gives a subspace-tiling additive
complement of size `|T|` whose missing sumset is `d`-universal. -/
theorem tagMap_mem_subspaceTilingSet {d N : ℕ} {B T : Type*}
    [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup T] [Module (ZMod 2) T] [Fintype T]
    (e : (B × T) ≃ₗ[ZMod 2] BinaryCube N)
    (τ : B → T)
    (hslice : ∀ Δ : T, ∃ U : Set B, IsUniversalOn d U ∧
      ∀ x y : B, τ x + τ y = Δ → x + y ∉ U) :
    Fintype.card T ∈ {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsSubspaceTilingComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ} := by
  classical
  let A₀ : Set (B × T) := {p | p.2 = τ p.1}
  let A : Set (BinaryCube N) := e '' A₀
  let embT : T ↪ BinaryCube N :=
    ⟨fun t => e (0, t), fun t₁ t₂ h => by
      have := e.injective h
      exact Prod.mk.inj this |>.2⟩
  let S : Finset (BinaryCube N) := Finset.univ.map embT
  refine ⟨N, A, S, ?_, ?_, ?_⟩
  · simp [S]
  · refine ⟨?_, ?_, ?_⟩
    · ext z
      simp only [Set.mem_univ, iff_true]
      let p := e.symm z
      refine Set.mem_add.mpr ⟨e (p.1, τ p.1), ⟨(p.1, τ p.1), rfl, rfl⟩,
        e (0, p.2 + τ p.1), ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p.2 + τ p.1, Finset.mem_univ _, rfl⟩)
      · rw [← map_add]
        have hp : (p.1, τ p.1) + (0, p.2 + τ p.1) = p := by
          ext
          · simp
          · change τ p.1 + (p.2 + τ p.1) = p.2
            rw [add_comm p.2 (τ p.1), vec_add_cancel_left]
        rw [hp, e.apply_symm_apply]
    · let Tsub : Submodule (ZMod 2) (BinaryCube N) :=
        LinearMap.range (e.toLinearMap.comp (LinearMap.inr (ZMod 2) B T))
      refine ⟨Tsub, ?_⟩
      ext z
      simp only [S, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Tsub, SetLike.mem_coe, LinearMap.mem_range, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearMap.inr_apply]
      rfl
    · rintro _ ⟨⟨b₁, t₁⟩, hb₁ : t₁ = τ b₁, rfl⟩ _ ⟨⟨b₂, t₂⟩, hb₂ : t₂ = τ b₂, rfl⟩ s₁ hs₁ s₂ hs₂ heq
      rcases Finset.mem_map.mp hs₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_map.mp hs₂ with ⟨u₂, _, rfl⟩
      change e (b₁, t₁) + e (0, u₁) = e (b₂, t₂) + e (0, u₂) at heq
      rw [← map_add, ← map_add] at heq
      have hinj := e.injective heq
      have hfst : b₁ = b₂ := by simpa using congrArg Prod.fst hinj
      subst hfst
      subst hb₁
      subst hb₂
      have hsnd : τ b₁ + u₁ = τ b₁ + u₂ := by simpa using congrArg Prod.snd hinj
      have hu : u₁ = u₂ := add_left_cancel hsnd
      subst hu
      exact ⟨rfl, rfl⟩
  · rw [isUniversalStepSet_iff_isUniversalOn]
    intro L z
    let p := e.symm z
    obtain ⟨U, hU, havoid⟩ := hslice p.2
    obtain ⟨u, huU, hLu⟩ := hU (L.comp (e.toLinearMap.comp (LinearMap.inl (ZMod 2) B T))) p.1
    refine ⟨e (u, p.2), ?_, ?_⟩
    · intro hmem
      rcases Set.mem_add.mp hmem with
        ⟨_, ⟨⟨b₁, t₁⟩, ht₁ : t₁ = τ b₁, rfl⟩, _, ⟨⟨b₂, t₂⟩, ht₂ : t₂ = τ b₂, rfl⟩, hsum⟩
      rw [← map_add] at hsum
      have hp_eq := e.injective hsum
      have hb_eq : b₁ + b₂ = u := congrArg Prod.fst hp_eq
      have ht_eq : τ b₁ + τ b₂ = p.2 := by
        simpa [ht₁, ht₂] using congrArg Prod.snd hp_eq
      exact havoid b₁ b₂ ht_eq (hb_eq ▸ huU)
    · have hz : z = e (p.1, 0) + e (0, p.2) := by
        rw [← map_add]
        have : (p.1, (0 : T)) + (0, p.2) = p := by ext <;> simp
        rw [this, e.apply_symm_apply]
      have hu_decomp : e (u, p.2) = e (u, 0) + e (0, p.2) := by
        rw [← map_add]; congr 1; ext <;> simp
      rw [hu_decomp, hz, map_add, map_add]
      exact congrArg (· + L (e (0, p.2))) hLu

/-- Nonemptiness witness for all three extremal sets: in dimension `d + 1`, `A = {0}` and
`S = 𝔽₂^{d+1}` form a subspace tiling of size `2^{d+1}` with `(A + A)ᶜ = 𝔽₂^{d+1} \ {0}`
`d`-universal. -/
lemma two_pow_succ_mem_subspaceTilingSet (d : ℕ) :
    2 ^ (d + 1) ∈ {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsSubspaceTilingComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ} := by
  classical
  let n := d + 1
  let A : Set (BinaryCube n) := {0}
  let S : Finset (BinaryCube n) := Finset.univ
  refine ⟨n, A, S, ?_, ?_, ?_⟩
  · simp [S, BinaryCube, n]
  · refine ⟨?_, ⟨⊤, by ext x; simp [S]⟩, ?_⟩
    · ext x
      simp only [Set.mem_univ, iff_true]
      exact Set.mem_add.mpr ⟨0, rfl, x, Finset.mem_univ x, zero_add x⟩
    · rintro a₁ (rfl : a₁ = 0) a₂ (rfl : a₂ = 0) s₁ _ s₂ _ h
      simpa using h
  · intro V hne hcodim
    rcases hne with ⟨p, hp⟩
    have hpos : 1 ≤ Module.finrank (ZMod 2) V.direction := by omega
    have hne_bot : V.direction ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      omega
    rcases Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hne_bot) with ⟨⟨v, hv_mem⟩, hv_ne⟩
    have hv0 : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hA2 : A + A = ({0} : Set (BinaryCube n)) := by simp [A]
    rw [hA2]
    by_cases hp0 : p = 0
    · refine ⟨v +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction hv_mem hp, ?_⟩
      simp [hp0, hv0]
    · exact ⟨p, hp, by simp [hp0]⟩

/-- Forward reduction (`g(d) ≤ a(d)`): an additive complement `A + S = 𝔽₂^n` of size `K` induces a
proper `K`-coloring of `Cay(𝔽₂^n, (A + A)ᶜ)`. -/
lemma cubelikeColorable_of_isAdditiveComplement {n K : ℕ}
    {A : Set (BinaryCube n)} {S : Finset (BinaryCube n)}
    (hcard : S.card = K) (hcomp : IsAdditiveComplement A S) :
    IsCubelikeColorable (A + A)ᶜ K := by
  classical
  let e : Fin K ≃ {s : BinaryCube n // s ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  have hex : ∀ x : BinaryCube n, ∃ i : Fin K, x + (e i).1 ∈ A := by
    intro x
    have hx : x ∈ A + (S : Set (BinaryCube n)) := by
      rw [hcomp]; trivial
    rcases Set.mem_add.mp hx with ⟨a, ha, s, hs, has⟩
    refine ⟨e.symm ⟨s, hs⟩, ?_⟩
    have hval : (e (e.symm ⟨s, hs⟩)).1 = s := by simp
    rw [hval, ← has, vec_add_cancel_right]
    exact ha
  choose c hc using hex
  refine ⟨c, ?_⟩
  intro x y hxy hceq
  apply hxy
  refine Set.mem_add.mpr ⟨x + (e (c x)).1, hc x, y + (e (c x)).1, hceq ▸ hc y, ?_⟩
  calc (x + (e (c x)).1) + (y + (e (c x)).1)
      = (x + y) + ((e (c x)).1 + (e (c x)).1) := by abel
    _ = x + y := by rw [vec_add_self, add_zero]

lemma universalTilingSet_subset_complementSet (d : ℕ) :
    {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsSubspaceTilingComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ} ⊆
    {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsAdditiveComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ} := by
  rintro K ⟨n, A, S, hK, htile, huniv⟩
  exact ⟨n, A, S, hK, htile.1, huniv⟩

lemma universalComplementSet_subset_chromaticSet (d : ℕ) :
    {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsAdditiveComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ} ⊆
    {K : ℕ | ∃ (n : ℕ) (D : Set (BinaryCube n)),
      IsUniversalStepSet d D ∧ IsCubelikeColorable D K} := by
  rintro K ⟨n, A, S, hK, hcomp, huniv⟩
  exact ⟨n, (A + A)ᶜ, huniv, cubelikeColorable_of_isAdditiveComplement hK hcomp⟩

lemma universalChromaticSet_nonempty (d : ℕ) :
    {K : ℕ | ∃ (n : ℕ) (D : Set (BinaryCube n)),
      IsUniversalStepSet d D ∧ IsCubelikeColorable D K}.Nonempty :=
  ⟨2 ^ (d + 1), universalComplementSet_subset_chromaticSet d
    (universalTilingSet_subset_complementSet d (two_pow_succ_mem_subspaceTilingSet d))⟩

lemma universalComplementSet_nonempty (d : ℕ) :
    {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsAdditiveComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ}.Nonempty :=
  ⟨2 ^ (d + 1), universalTilingSet_subset_complementSet d (two_pow_succ_mem_subspaceTilingSet d)⟩

lemma universalSubspaceTilingSet_nonempty (d : ℕ) :
    {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
      S.card = K ∧ IsSubspaceTilingComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ}.Nonempty :=
  ⟨2 ^ (d + 1), two_pow_succ_mem_subspaceTilingSet d⟩

/-- Every `d`-universal step set is nonempty, so any proper cubelike coloring uses at least `2`
colors (`2 ≤ g(d)`). -/
theorem two_le_cubelikeUniversalChromatic (d : ℕ) :
    2 ≤ cubelikeUniversalChromatic d := by
  have hmem := Nat.sInf_mem (universalChromaticSet_nonempty d)
  rcases hmem with ⟨n, D, huniv, c, hc⟩
  have htop_ne : ((⊤ : AffineSubspace (ZMod 2) (BinaryCube n)) : Set (BinaryCube n)).Nonempty :=
    ⟨0, trivial⟩
  have htop_codim :
      n ≤ Module.finrank (ZMod 2) (⊤ : AffineSubspace (ZMod 2) (BinaryCube n)).direction + d := by
    rw [AffineSubspace.direction_top, finrank_top, finrank_binaryCube]
    omega
  rcases huniv ⊤ htop_ne htop_codim with ⟨u, _, huD⟩
  have h0u : (0 : BinaryCube n) + u ∈ D := by simpa using huD
  have hne : c 0 ≠ c u := hc 0 u h0u
  have h0lt : (c 0).1 < cubelikeUniversalChromatic d := (c 0).2
  have hult : (c u).1 < cubelikeUniversalChromatic d := (c u).2
  have hval_ne : (c 0).1 ≠ (c u).1 := fun h => hne (Fin.ext h)
  omega

theorem cubelikeUniversalChromatic_le_minUniversalComplement (d : ℕ) :
    cubelikeUniversalChromatic d ≤ minUniversalComplement d :=
  Nat.sInf_le (universalComplementSet_subset_chromaticSet d
    (Nat.sInf_mem (universalComplementSet_nonempty d)))

theorem minUniversalComplement_le_minUniversalSubspaceTiling (d : ℕ) :
    minUniversalComplement d ≤ minUniversalSubspaceTiling d :=
  Nat.sInf_le (universalTilingSet_subset_complementSet d
    (Nat.sInf_mem (universalSubspaceTilingSet_nonempty d)))

end TruthMines.Results.Green52AffineConverse
