module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.ChainLimit
public import TruthMines.Core.Geometry.Lorentzian.MGHD.GluedHausdorff

/-!
# Choquet-Bruhat–Geroch Maximal Globally Hyperbolic Development Theorem

Given a smooth globally hyperbolic vacuum Einstein development `D₀` of initial
data `a : VacuumInitialData X S` (with `S` nonempty and `finrank (ℝ × X) = finrank V`),
we prove:

1. **`mghd_exists`**: Zorn's lemma applied to the direct-limit upper bound
   `chain_upper_bound` yields a maximal globally hyperbolic vacuum development
   `D_max : GHDevelopment.{0, uX, uS, 0} a V` into which `D₀` embeds via a
   Cauchy-fixing time-oriented isometry, and which is maximal against
   developments in any carrier universe `uT`.
2. **`mghd_unique`**: Given a `HarmonicVacuumWaveSystem m` and any two maximal
   globally hyperbolic vacuum developments `D₁, D₂` of 4D initial data `a`
   sharing a common globally hyperbolic subdevelopment (provided unconditionally
   by local Cauchy uniqueness in `MaximalVacuumDevelopment`), gluing along the
   maximal common subdevelopment (`exists_maximal_common_subdev`,
   `GluedSpace.t2Space_of_maximal`, `GluedSpace.glued`) yields a **unique**
   Cauchy-fixing time-oriented global isometry `ι : D₁.M → D₂.M`.
3. Unconditional 4D existence, uniqueness, combined statement
   (`choquet_bruhat_geroch_mghd`), and the universal extension property
   (`choquet_bruhat_geroch_mghd_extends`, Sbierski Theorem 2.8) are established
   in `TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment`.

References:
- Y. Choquet-Bruhat and R. Geroch, *Global aspects of the Cauchy problem in
  general relativity*, Comm. Math. Phys. 14 (1969), 329–335.
- H. Ringström, *The Cauchy Problem in General Relativity*, Ch. 16.
- J. Sbierski, *On the existence of a maximal Cauchy development for the
  Einstein equations: a dezornification*, Ann. Henri Poincaré 17 (2016), 301–329.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter
open scoped Topology Manifold ContDiff

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

universe uT uM uM₁ uM₂ uX uS uV

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
  [Nonempty S]
  {a : VacuumInitialData X S}

omit [Nonempty S] in
/-- Invert a surjective Cauchy-fixing time-oriented isometric embedding. -/
theorem IsCauchyFixingIsometry.symm
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V]
    {D₁ : GHDevelopment.{uM₁, uX, uS, uV} a V}
    {D₂ : GHDevelopment.{uM₂, uX, uS, uV} a V}
    {ι : D₁.M → D₂.M} (hι : IsCauchyFixingIsometry D₁ D₂ ι) :
    ∃ ψ : D₂.M → D₁.M,
      IsCauchyFixingIsometry D₂ D₁ ψ ∧
      (∀ x : D₁.M, ψ (ι x) = x) ∧
      (∀ y : D₂.M, ι (ψ y) = y) := by
  let e := hι.1.openEmbedding.toOpenPartialHomeomorph ι
  have he_src : e.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have he_tgt : e.target = univ := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, hι.2.range_eq]
  have he_coe : (e : D₁.M → D₂.M) = ι := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  let ψ : D₂.M → D₁.M := e.symm
  have hleft (x : D₁.M) : ψ (ι x) = x := by
    rw [← he_coe]; exact e.left_inv (he_src ▸ mem_univ x)
  have hright (y : D₂.M) : ι (ψ y) = y := by
    rw [← he_coe]; exact e.right_inv (he_tgt ▸ mem_univ y)
  have hopen_ψ : Topology.IsOpenEmbedding ψ := by
    let he : D₁.M ≃ₜ D₂.M :=
      { toFun := ι
        invFun := ψ
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hι.1.openEmbedding.continuous
        continuous_invFun := by
          rw [← continuousOn_univ, ← he_tgt]
          exact e.continuousOn_symm }
    exact he.symm.isOpenEmbedding
  let eψ := hopen_ψ.toOpenPartialHomeomorph ψ
  have heψ_src : eψ.source = univ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have heψ_tgt : eψ.target = univ := by
    have hψ_surj : Function.Surjective ψ := fun x => ⟨ι x, hleft x⟩
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, hψ_surj.range_eq]
  have heψ_coe : (eψ : D₂.M → D₁.M) = ψ := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  have hsm_ι : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ι := fun x => by
    have := hι.1.isometry.1.contMDiffAt (e.open_source.mem_nhds (he_src ▸ mem_univ x))
    rwa [he_coe] at this
  have hsm_ψ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ψ := fun y =>
    (hι.1.isometry.2.1.contMDiffAt (e.open_target.mem_nhds (he_tgt ▸ mem_univ y)))
  have hmf_inv (y : D₂.M) (u : V) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (ψ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ y u) = u := by
    have h1 := mfderiv_comp_apply y ((hsm_ι (ψ y)).mdifferentiableAt (by simp))
      ((hsm_ψ y).mdifferentiableAt (by simp)) u
    have hev : ι ∘ ψ = _root_.id := funext hright
    rw [hev, mfderiv_id] at h1
    exact h1.symm
  have hiso_ψ : D₂.metric.IsLocalIsometry D₁.metric eψ := by
    refine ⟨fun y _ => (heψ_coe ▸ hsm_ψ y).contMDiffWithinAt,
      fun x _ => ?_, fun y _ v w => ?_⟩
    · have hsym_eq : (eψ.symm : D₁.M → D₂.M) = ι := funext fun z => by
        apply hopen_ψ.injective
        rw [hleft z, show ψ (eψ.symm z) = eψ (eψ.symm z) from (congrFun heψ_coe (eψ.symm z)).symm,
          eψ.right_inv (heψ_tgt ▸ mem_univ z)]
      exact (hsym_eq ▸ hsm_ι x).contMDiffWithinAt
    · have h0 := hι.1.isometry.2.2 (ψ y) (he_src ▸ mem_univ _)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ y v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ y w)
      rw [he_coe] at h0
      have hcgG : ∀ {p q : D₂.M}, p = q → ∀ (a₁ a₂ : V), D₂.metric.form p a₁ a₂ = D₂.metric.form q a₁ a₂ := by
        rintro _ _ rfl _ _; rfl
      rw [heψ_coe, ← h0]
      exact (hcgG (hright y) _ _).trans (by rw [hmf_inv y v, hmf_inv y w])
  have hori_ψ : D₂.orient.Preserves D₁.orient eψ := fun y _ => by
    have h0 := hι.1.preserves_orient (ψ y) (he_src ▸ mem_univ _)
    have h1 := hι.1.isometry.2.2 (ψ y) (he_src ▸ mem_univ _)
      (D₁.orient.field (ψ y)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ y (D₂.orient.field y))
    rw [he_coe] at h0 h1
    rw [heψ_coe]
    have hcgG : ∀ {p q : D₂.M}, p = q → ∀ (a₁ a₂ : V), D₂.metric.form p a₁ a₂ = D₂.metric.form q a₁ a₂ := by
      rintro _ _ rfl _ _; rfl
    rw [← h1]
    refine (hcgG (hright y) _ _).trans_lt ?_
    rw [hmf_inv y (D₂.orient.field y)]
    have hneg : D₂.metric.form y (D₂.orient.field y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (ψ y) (D₁.orient.field (ψ y))) < 0 := by
      have hsub : D₂.metric.form (ι (ψ y)) (D₂.orient.field (ι (ψ y)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (ψ y) (D₁.orient.field (ψ y))) =
          D₂.metric.form y (D₂.orient.field y)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (ψ y) (D₁.orient.field (ψ y))) := by
        have hcg : ∀ {p q : D₂.M}, p = q → ∀ (u : V),
            D₂.metric.form p (D₂.orient.field p) u = D₂.metric.form q (D₂.orient.field q) u := by
          rintro _ _ rfl _; rfl
        exact hcg (hright y) _
      exact hsub ▸ h0
    exact (D₂.metric.symmetric y _ _).trans_lt hneg
  have hmark_ψ (s : S) : ψ (D₂.marking.map s) = D₁.marking.map s := by
    rw [← hι.1.fixes_marking s, hleft]
  have hnorm_ψ (s : S) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ (D₂.marking.map s) (D₂.marking.normal s) = D₁.marking.normal s := by
    have h1 := mfderiv_comp_apply (D₁.marking.map s)
      ((hsm_ψ (ι (D₁.marking.map s))).mdifferentiableAt (by simp))
      ((hsm_ι (D₁.marking.map s)).mdifferentiableAt (by simp)) (D₁.marking.normal s)
    have hev : ψ ∘ ι = _root_.id := funext hleft
    rw [hev, mfderiv_id] at h1
    have hcg : ∀ {p q : D₂.M}, p = q → ∀ (v : V),
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ p v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ψ q v := by rintro _ _ rfl _; rfl
    rw [← hι.1.fixes_normal s]
    exact (hcg (hι.1.fixes_marking s).symm _).trans h1.symm
  exact ⟨ψ, ⟨{ openEmbedding := hopen_ψ
               isometry := hiso_ψ
               preserves_orient := hori_ψ
               fixes_marking := hmark_ψ
               fixes_normal := hnorm_ψ }, fun x => ⟨ι x, hleft x⟩⟩, hleft, hright⟩

/-- **Existence of a Maximal Globally Hyperbolic Development** (Choquet-Bruhat–Geroch 1969):
every globally hyperbolic vacuum Einstein development `D₀` embeds via a Cauchy-fixing
time-oriented isometry into a maximal globally hyperbolic vacuum development `D_max`
(maximal against developments in any carrier universe `uT`). -/
theorem mghd_exists
    {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (D₀ : GHDevelopment.{uM, uX, uS, uV} a V) :
    ∃ (D_max : GHDevelopment.{0, uX, uS, uV} a V) (ι : D₀.M → D_max.M),
      IsCauchyFixingEmbedding D₀ D_max ι ∧ IsMaximalDevelopment.{uX, uS, uV, uT, 0} D_max := by
  classical
  obtain ⟨D₀s, e₀, he₀⟩ := D₀.exists_small_copy
  let : Preorder (GHDevelopment.{0, uX, uS, uV} a V) :=
    { le := devLE
      le_refl := devLE_refl
      le_trans := fun _ _ _ => devLE_trans }
  let S_up : Set (GHDevelopment.{0, uX, uS, uV} a V) := {D | devLE D₀s D}
  have hchain_ub : ∀ c ⊆ S_up, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S_up, ∀ D ∈ c, D ≤ ub := by
    intro c hc_sub hc_chain y hy
    obtain ⟨ub, hub⟩ := chain_upper_bound hdim ⟨y, hy⟩ hc_chain
    exact ⟨ub, devLE_trans (hc_sub hy) (hub y hy), hub⟩
  have hD₀s_mem : D₀s ∈ S_up := devLE_refl D₀s
  obtain ⟨D_max, hD₀s_le, hmax⟩ := zorn_le_nonempty₀ S_up hchain_ub D₀s hD₀s_mem
  have hD_le : devLE D₀s D_max := hD₀s_le
  obtain ⟨ι₀, hι₀⟩ := hD_le
  refine ⟨D_max, ι₀ ∘ e₀, he₀.1.comp hι₀, fun D' ι hι => ?_⟩
  obtain ⟨D's, e', he'⟩ := D'.exists_small_copy
  have hmax_le : devLE D_max D's := ⟨e' ∘ ι, hι.comp he'.1⟩
  have hD's_mem : D's ∈ S_up := devLE_trans hD₀s_le hmax_le
  have hback : devLE D's D_max := hmax.le_of_ge hD's_mem hmax_le
  obtain ⟨j, hj⟩ := hback
  have hsurj_comp := (IsCauchyFixingEmbedding.isMaximal_of_mutual_embeddings hdim (hι.comp he'.1) hj).2
  intro y
  obtain ⟨x, hx⟩ := hsurj_comp (e' y)
  exact ⟨x, he'.1.openEmbedding.injective hx⟩

/-- **Uniqueness of the Maximal Globally Hyperbolic Development** (Choquet-Bruhat–Geroch 1969):
any two maximal globally hyperbolic 4D vacuum Einstein developments of the same initial
data that share a common globally hyperbolic subdevelopment admit a unique Cauchy-fixing
time-oriented global isometry between them. -/
theorem mghd_unique {m : ℕ}
    (H : HarmonicVacuumWaveSystem.{0} m)
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ Vec4)
    {D₁ : GHDevelopment.{uM₁, uX, uS, 0} a Vec4}
    {D₂ : GHDevelopment.{uM₂, uX, uS, 0} a Vec4}
    (hmax₁ : IsMaximalDevelopment.{uX, uS, 0, 0, uM₁} D₁)
    (hmax₂ : IsMaximalDevelopment.{uX, uS, 0, 0, uM₂} D₂)
    (hcommon : Nonempty (CommonSubdev D₁ D₂)) :
    ∃! ι : D₁.M → D₂.M, IsCauchyFixingIsometry D₁ D₂ ι := by
  obtain ⟨D₁s, e₁, he₁⟩ := D₁.exists_small_copy
  obtain ⟨D₂s, e₂, he₂⟩ := D₂.exists_small_copy
  obtain ⟨e₁i, he₁i, he₁_l, he₁_r⟩ := he₁.symm
  obtain ⟨e₂i, he₂i, he₂_l, he₂_r⟩ := he₂.symm
  obtain ⟨C₀⟩ := hcommon
  -- Transport `C₀` to a common subdevelopment between `D₁s` and `D₂s`.
  let fe₁i := he₁i.1.openEmbedding.toOpenPartialHomeomorph e₁i
  let fe₂o := he₂.1.openEmbedding.toOpenPartialHomeomorph e₂
  have hfe₂_symm (y : D₂s.M) : fe₂o.symm y = e₂i y := by
    apply he₂.1.openEmbedding.injective
    have ht : y ∈ fe₂o.target := by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, he₂.2.range_eq]; exact mem_univ y
    rw [← congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ he₂.1.openEmbedding) _, fe₂o.right_inv ht, he₂_r y]
  have hfe₁i_symm (z : D₁.M) : fe₁i.symm z = e₁ z := by
    apply he₁i.1.openEmbedding.injective
    have ht : z ∈ fe₁i.target := by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, he₁i.2.range_eq]; exact mem_univ z
    rw [← congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ he₁i.1.openEmbedding) _, fe₁i.right_inv ht, he₁_l z]
  let map_s : OpenPartialHomeomorph D₁s.M D₂s.M := fe₁i.trans (C₀.map.trans fe₂o)
  have hmap_s_coe : (map_s : D₁s.M → D₂s.M) = e₂ ∘ C₀.map ∘ e₁i := funext fun x => by
    change fe₂o (C₀.map (fe₁i x)) = e₂ (C₀.map (e₁i x))
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  have hmap_s_src : map_s.source = e₁ '' C₀.map.source := by
    ext x; constructor
    · rintro ⟨_, h1, _⟩
      exact ⟨e₁i x, h1, he₁_r x⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_univ _, ?_, mem_univ _⟩
      change e₁i (e₁ z) ∈ C₀.map.source
      rw [he₁_l]; exact hz
  have hmap_s_tgt : map_s.target = e₂ '' C₀.map.target := by
    ext y; constructor
    · rintro ⟨⟨_, h2⟩, _⟩
      exact ⟨e₂i y, by rwa [← hfe₂_symm y], he₂_r y⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, he₂.2.range_eq]; exact mem_univ _, ?_⟩,
        by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, he₁i.2.range_eq]; exact mem_univ _⟩
      change fe₂o.symm (e₂ w) ∈ C₀.map.target
      rw [hfe₂_symm, he₂_l]; exact hw
  have hsm_e₁i (x : D₁s.M) : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ e₁i x := by
    have h := he₁i.1.isometry.1.contMDiffAt (x := x) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    rwa [show (fe₁i : D₁s.M → D₁.M) = e₁i from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _] at h
  have hsm_e₁ (z : D₁.M) : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ e₁ z := by
    have h := he₁.1.isometry.1.contMDiffAt (x := z) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    rwa [show ((he₁.1.openEmbedding.toOpenPartialHomeomorph e₁ : OpenPartialHomeomorph D₁.M D₁s.M) : D₁.M → D₁s.M) = e₁ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _] at h
  have hsm_e₂i (y : D₂s.M) : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ e₂i y := by
    have h := he₂i.1.isometry.1.contMDiffAt (x := y) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    rwa [show ((he₂i.1.openEmbedding.toOpenPartialHomeomorph e₂i : OpenPartialHomeomorph D₂s.M D₂.M) : D₂s.M → D₂.M) = e₂i from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _] at h
  have hsm_e₂ (w : D₂.M) : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ e₂ w := by
    have h := he₂.1.isometry.1.contMDiffAt (x := w) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
    rwa [show (fe₂o : D₂.M → D₂s.M) = e₂ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _] at h
  have hiso_e₁i (x : D₁s.M) (v w : Vec4) :
      D₁.metric.form (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x v)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x w) = D₁s.metric.form x v w := by
    have h := he₁i.1.isometry.2.2 x (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]) v w
    rwa [show (fe₁i : D₁s.M → D₁.M) = e₁i from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _] at h
  have hiso_e₂ (w : D₂.M) (v₁ v₂ : Vec4) :
      D₂s.metric.form (e₂ w) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ w v₁)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ w v₂) = D₂.metric.form w v₁ v₂ := by
    have h := he₂.1.isometry.2.2 w (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]) v₁ v₂
    rwa [show (fe₂o : D₂.M → D₂s.M) = e₂ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _] at h
  have hC₀_s : CommonSubdev D₁s D₂s :=
    { map := map_s
      isometry := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          have h2 := C₀.isometry.1.contMDiffAt (C₀.map.open_source.mem_nhds hx.2.1)
          have hc := (hsm_e₂ (C₀.map (e₁i x))).comp x (h2.comp x (hsm_e₁i x))
          exact (hmap_s_coe ▸ hc).contMDiffWithinAt
        · intro y hy
          have hy_tgt : e₂i y ∈ C₀.map.target := by rw [← hfe₂_symm y]; exact hy.1.2
          have h2 : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (C₀.map.symm : D₂.M → D₁.M) (e₂i y) :=
            C₀.isometry.2.1.contMDiffAt (C₀.map.open_target.mem_nhds hy_tgt)
          have hsym_coe : (map_s.symm : D₂s.M → D₁s.M) = e₁ ∘ C₀.map.symm ∘ e₂i := funext fun q => by
            change fe₁i.symm (C₀.map.symm (fe₂o.symm q)) = e₁ (C₀.map.symm (e₂i q))
            rw [hfe₁i_symm, hfe₂_symm]
          have hc := (hsm_e₁ (C₀.map.symm (e₂i y))).comp y (h2.comp y (hsm_e₂i y))
          exact (hsym_coe ▸ hc).contMDiffWithinAt
        · intro x hx v w
          have h1 := hiso_e₁i x v w
          have h2 := C₀.isometry.2.2 (e₁i x) hx.2.1
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x v) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x w)
          have h3 := hiso_e₂ (C₀.map (e₁i x))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x v))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x w))
          have hd1 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x := (hsm_e₁i x).mdifferentiableAt (by simp)
          have hd2 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C₀.map : D₁.M → D₂.M) (e₁i x) :=
            (C₀.isometry.1.contMDiffAt (C₀.map.open_source.mem_nhds hx.2.1)).mdifferentiableAt (by simp)
          have hd3 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x)) :=
            (hsm_e₂ (C₀.map (e₁i x))).mdifferentiableAt (by simp)
          rw [hmap_s_coe]
          change D₂s.metric.form (e₂ (C₀.map (e₁i x)))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (e₂ ∘ C₀.map ∘ e₁i) x v)
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (e₂ ∘ C₀.map ∘ e₁i) x w) = D₁s.metric.form x v w
          rw [mfderiv_comp_apply x hd3 (hd2.comp x hd1) v, mfderiv_comp_apply x hd3 (hd2.comp x hd1) w,
              mfderiv_comp_apply x hd2 hd1 v, mfderiv_comp_apply x hd2 hd1 w]
          exact h3.trans (h2.trans h1)
      preserves_orient := fun x hx => by
        have hd1 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x := (hsm_e₁i x).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C₀.map : D₁.M → D₂.M) (e₁i x) :=
          (C₀.isometry.1.contMDiffAt (C₀.map.open_source.mem_nhds hx.2.1)).mdifferentiableAt (by simp)
        have hd3 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x)) :=
          (hsm_e₂ (C₀.map (e₁i x))).mdifferentiableAt (by simp)
        rw [hmap_s_coe]
        change D₂s.metric.form (e₂ (C₀.map (e₁i x))) (D₂s.orient.field (e₂ (C₀.map (e₁i x))))
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (e₂ ∘ C₀.map ∘ e₁i) x (D₁s.orient.field x)) < 0
        rw [mfderiv_comp_apply x hd3 (hd2.comp x hd1), mfderiv_comp_apply x hd2 hd1]
        have htl₁ := D₁s.orient.timelike x
        have htl_mid : D₁.metric.form (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x)) < 0 :=
          (hiso_e₁i x _ _).trans_lt htl₁
        have hpair₁ : D₁.metric.form (e₁i x) (D₁.orient.field (e₁i x))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x)) < 0 :=
          he₁i.1.preserves_orient x (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
        have hmid_eq := hiso_e₂ (C₀.map (e₁i x))
          (D₂.orient.field (C₀.map (e₁i x)))
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x)))
        have hpair_C : D₂.metric.form (C₀.map (e₁i x)) (D₂.orient.field (C₀.map (e₁i x)))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))) < 0 := by
          have hfut := C₀.preserves_orient (e₁i x) hx.2.1
          have htl_C : D₂.metric.form (C₀.map (e₁i x))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (D₁.orient.field (e₁i x)))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (D₁.orient.field (e₁i x))) < 0 := by
            rw [C₀.isometry.2.2 (e₁i x) hx.2.1]; exact D₁.orient.timelike (e₁i x)
          have hp_push := C₀.isometry.2.2 (e₁i x) hx.2.1 (D₁.orient.field (e₁i x))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))
          have htl_v2 : D₂.metric.form (C₀.map (e₁i x))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x)))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))) < 0 := by
            rw [C₀.isometry.2.2 (e₁i x) hx.2.1]; exact htl_mid
          have hfc_v2 : D₂.metric.FutureCausalAt
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (D₁.orient.field (e₁i x)))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))) :=
            ⟨htl_v2.le, by rw [hp_push]; exact hpair₁.le⟩
          have hnz2 : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x)) ≠ 0 := by
            intro hz; rw [hz, map_zero] at htl_v2; exact lt_irrefl 0 htl_v2
          exact D₂.metric.pair_neg_of_future htl_C (D₂.orient.timelike _) (by rw [D₂.metric.symmetric]; exact hfut) hfc_v2 hnz2
        have htl_e2 := he₂.1.preserves_orient (C₀.map (e₁i x)) (by simp [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source])
        have htl_v3 : D₂s.metric.form (e₂ (C₀.map (e₁i x)))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x)) (D₂.orient.field (C₀.map (e₁i x))))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x)) (D₂.orient.field (C₀.map (e₁i x)))) < 0 :=
          (hiso_e₂ (C₀.map (e₁i x)) _ _).trans_lt (D₂.orient.timelike _)
        have htl_w3 : D₂s.metric.form (e₂ (C₀.map (e₁i x)))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x)))) < 0 :=
          (hiso_e₂ (C₀.map (e₁i x)) _ _).trans_lt
            ((C₀.isometry.2.2 (e₁i x) hx.2.1 _ _).trans_lt htl_mid)
        have hnz3 : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i x))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i x (D₁s.orient.field x))) ≠ 0 := by
          intro hz; rw [hz, map_zero] at htl_w3; exact lt_irrefl 0 htl_w3
        exact D₂s.metric.pair_neg_of_future htl_v3 (D₂s.orient.timelike _) (by rw [D₂s.metric.symmetric]; exact htl_e2)
          ⟨htl_w3.le, by dsimp only [Function.comp_apply]; rw [hmid_eq]; exact hpair_C.le⟩ hnz3
      marking_sub := by
        rintro _ ⟨s, rfl⟩
        rw [hmap_s_src]
        exact ⟨D₁.marking.map s, C₀.marking_sub (mem_range_self s), he₁.1.fixes_marking s⟩
      fixes_marking s := by
        change e₂ (C₀.map (e₁i (D₁s.marking.map s))) = D₂s.marking.map s
        rw [he₁i.1.fixes_marking s, C₀.fixes_marking s, he₂.1.fixes_marking s]
      fixes_normal := fun s => by
        have hd1 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₁i (D₁s.marking.map s) :=
          (hsm_e₁i (D₁s.marking.map s)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C₀.map : D₁.M → D₂.M) (e₁i (D₁s.marking.map s)) :=
          (C₀.isometry.1.contMDiffAt (C₀.map.open_source.mem_nhds (by rw [he₁i.1.fixes_marking s]; exact C₀.marking_sub (mem_range_self s)))).mdifferentiableAt (by simp)
        have hd3 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i (D₁s.marking.map s))) :=
          (hsm_e₂ (C₀.map (e₁i (D₁s.marking.map s)))).mdifferentiableAt (by simp)
        rw [hmap_s_coe]
        change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (e₂ ∘ C₀.map ∘ e₁i) (D₁s.marking.map s) (D₁s.marking.normal s) : Vec4) = D₂s.marking.normal s
        have hcomp1 := mfderiv_comp_apply (D₁s.marking.map s) hd3 (hd2.comp (D₁s.marking.map s) hd1) (D₁s.marking.normal s)
        have hcomp2 := mfderiv_comp_apply (D₁s.marking.map s) hd2 hd1 (D₁s.marking.normal s)
        rw [hcomp1, hcomp2, he₁i.1.fixes_normal s]
        dsimp only [Function.comp_apply]
        have hcg2 : ∀ {p q : D₁.M}, p = q → ∀ (v : Vec4),
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map p v = mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map q v := by
          rintro _ _ rfl _; rfl
        have hcg3 : ∀ {p q : D₂.M}, p = q → ∀ (v : Vec4),
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ p v = mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ q v := by
          rintro _ _ rfl _; rfl
        have h2 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C₀.map (e₁i (D₁s.marking.map s)) (D₁.marking.normal s) : Vec4) =
            D₂.marking.normal s := (hcg2 (he₁i.1.fixes_marking s) _).trans (C₀.fixes_normal s)
        have hpt2 : C₀.map (e₁i (D₁s.marking.map s)) = D₂.marking.map s :=
          (congrArg C₀.map (he₁i.1.fixes_marking s)).trans (C₀.fixes_marking s)
        have h3 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i (D₁s.marking.map s))) (D₂.marking.normal s) : Vec4) =
            D₂s.marking.normal s := (hcg3 hpt2 _).trans (he₂.1.fixes_normal s)
        exact (congrArg (fun u => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) e₂ (C₀.map (e₁i (D₁s.marking.map s))) u : Vec4)) h2).trans h3
      cauchy_source := by
        let fe₁ := (he₁.1.openEmbedding.toOpenPartialHomeomorph e₁).restrOpen C₀.map.source C₀.map.open_source
        have hsrc_eq : fe₁.source = C₀.map.source := inter_eq_right.2 fun _ _ => mem_univ _
        have htgt_eq : fe₁.target = map_s.source := by
          rw [hmap_s_src]; ext x; constructor
          · rintro ⟨hx, hxs⟩
            exact ⟨fe₁.symm x, hxs, by simpa [fe₁, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using fe₁.right_inv ⟨hx, hxs⟩⟩
          · rintro ⟨z, hz, rfl⟩
            exact fe₁.map_source (hsrc_eq ▸ hz)
        have hmark_img : fe₁ '' range D₁.marking.map = range D₁s.marking.map := by
          ext x; constructor
          · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, by simpa [fe₁, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using (he₁.1.fixes_marking s).symm⟩
          · rintro ⟨s, rfl⟩
            exact ⟨D₁.marking.map s, mem_range_self s, by simpa [fe₁, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using he₁.1.fixes_marking s⟩
        have hiso_fe₁ : D₁.metric.IsLocalIsometry D₁s.metric fe₁ :=
          ⟨he₁.1.isometry.1.mono fun _ h => h.1, he₁.1.isometry.2.1.mono fun _ h => h.1,
           fun x hx => he₁.1.isometry.2.2 x hx.1⟩
        have hori_fe₁ : D₁.orient.Preserves D₁s.orient fe₁ := fun x hx => he₁.1.preserves_orient x hx.1
        rw [← htgt_eq, ← hmark_img]
        exact (hsrc_eq.symm ▸ C₀.cauchy_source).image_isometry hiso_fe₁ hori_fe₁
      cauchy_target := by
        let fe₂ := (he₂.1.openEmbedding.toOpenPartialHomeomorph e₂).restrOpen C₀.map.target C₀.map.open_target
        have hsrc_eq : fe₂.source = C₀.map.target := inter_eq_right.2 fun _ _ => mem_univ _
        have htgt_eq : fe₂.target = map_s.target := by
          rw [hmap_s_tgt]; ext y; constructor
          · rintro ⟨hy, hyt⟩
            exact ⟨fe₂.symm y, hyt, by simpa [fe₂, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using fe₂.right_inv ⟨hy, hyt⟩⟩
          · rintro ⟨w, hw, rfl⟩
            exact fe₂.map_source (hsrc_eq ▸ hw)
        have hmark_img : fe₂ '' range D₂.marking.map = range D₂s.marking.map := by
          ext y; constructor
          · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, by simpa [fe₂, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using (he₂.1.fixes_marking s).symm⟩
          · rintro ⟨s, rfl⟩
            exact ⟨D₂.marking.map s, mem_range_self s, by simpa [fe₂, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] using he₂.1.fixes_marking s⟩
        have hiso_fe₂ : D₂.metric.IsLocalIsometry D₂s.metric fe₂ :=
          ⟨he₂.1.isometry.1.mono fun _ h => h.1, he₂.1.isometry.2.1.mono fun _ h => h.1,
           fun y hy => he₂.1.isometry.2.2 y hy.1⟩
        have hori_fe₂ : D₂.orient.Preserves D₂s.orient fe₂ := fun y hy => he₂.1.preserves_orient y hy.1
        rw [← htgt_eq, ← hmark_img]
        exact (hsrc_eq.symm ▸ C₀.cauchy_target).image_isometry hiso_fe₂ hori_fe₂ }
  obtain ⟨M, hM⟩ := exists_maximal_common_subdev hdim ⟨hC₀_s⟩
  have hM_max : ∀ C' : CommonSubdev D₁s D₂s,
      M.map.source ⊆ C'.map.source → (∀ p ∈ M.map.source, C'.map p = M.map p) →
        C'.map.source = M.map.source := fun C' hsub _ => Subset.antisymm (hM C').1 hsub
  have : T2Space (GluedSpace M) := GluedSpace.t2Space_of_maximal H M hM_max
  obtain ⟨ι₁, ι₂, hι₁, hι₂⟩ := (GluedSpace.glued M).property
  let G := (GluedSpace.glued M).val
  have hsurj₁ : Function.Surjective (ι₁ ∘ e₁) := hmax₁ G (ι₁ ∘ e₁) (he₁.1.comp hι₁)
  have hsurj₂ : Function.Surjective (ι₂ ∘ e₂) := hmax₂ G (ι₂ ∘ e₂) (he₂.1.comp hι₂)
  obtain ⟨ψ₂, hψ₂, hψ₂_l, _⟩ := IsCauchyFixingIsometry.symm ⟨he₂.1.comp hι₂, hsurj₂⟩
  have hiso : IsCauchyFixingIsometry D₁ D₂ (ψ₂ ∘ ι₁ ∘ e₁) := by
    refine ⟨(he₁.1.comp hι₁).comp hψ₂.1, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj₁ (ι₂ (e₂ y))
    exact ⟨x, (congrArg ψ₂ hx).trans (hψ₂_l y)⟩
  exact ⟨ψ₂ ∘ ι₁ ∘ e₁, hiso, fun ι' hι' => IsCauchyFixingEmbedding.unique hdim hι'.1 hiso.1⟩

end TruthMines.Core.Geometry.Lorentzian.MGHD
