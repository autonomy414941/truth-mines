module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import TruthMines.Results.NestedSymmetricModularCircuits.Defs
public import TruthMines.Results.NestedSymmetricModularCircuits.BinomialPeriod
public import TruthMines.Results.NestedSymmetricModularCircuits.PolynomialDegree

/-!
# Gate-Count Lower Bounds for Depth-2 Nested Block-Symmetric `MOD_m`-Circuits

Establishes gate-count (and hence total size) lower bounds `(k₁.choose (s₁ + 1))^{∏_{j=2}^h (s_j + 1)}`
for general rooted DAG `MOD_m`-circuits of depth at most `2` invariant under `TreeAut (k₁ :: ks)`
(without assuming circuit rigidity), for `boolAnd` and `boolOr`.
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

/-! ### Block 1: Factorial majorization and multiset-orbit cardinality lower bound -/

private theorem prod_factorial_le_factorial_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ≤ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hdvd : (f a).factorial * (∑ i ∈ s, f i).factorial ∣
        (f a + ∑ i ∈ s, f i).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (f a) (∑ i ∈ s, f i)
    have hle : (f a).factorial * (∑ i ∈ s, f i).factorial ≤
        (f a + ∑ i ∈ s, f i).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    exact le_trans (Nat.mul_le_mul_left _ ih) hle

private theorem prod_factorial_le_capped {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {k t : ℕ} (h2t : 2 * t ≤ k)
    (f : α → ℕ) (hsum : ∑ c : α, f c = k) (hmax : ∀ c : α, f c ≤ k - t) :
    (∏ c : α, (f c).factorial) ≤ (k - t).factorial * t.factorial := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.sub_zero, Nat.factorial_zero, mul_one]
    rw [← hsum]
    exact prod_factorial_le_factorial_sum Finset.univ f
  · have ht_pos : 1 ≤ t := by omega
    suffices haux : ∀ D : ℕ, ∀ g : α → ℕ,
        (∑ c : α, g c = k) →
        (∀ c : α, g c ≤ k - t) →
        (k - t) - Finset.univ.sup g ≤ D →
        (∏ c : α, (g c).factorial) ≤ (k - t).factorial * t.factorial from
      haux ((k - t) - Finset.univ.sup f) f hsum hmax (le_refl _)
    intro D
    induction D with
    | zero =>
      intro g hg_sum hg_max hD
      obtain ⟨c₁, hc₁_mem, hc₁_sup⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
      have hgc₁ : g c₁ = k - t := by
        have h1 := hg_max c₁
        omega
      rw [← Finset.mul_prod_erase Finset.univ _ hc₁_mem, hgc₁]
      refine Nat.mul_le_mul_left _ ?_
      have hrest_sum : ∑ c ∈ Finset.univ.erase c₁, g c = t := by
        have := Finset.add_sum_erase Finset.univ g hc₁_mem
        omega
      rw [← hrest_sum]
      exact prod_factorial_le_factorial_sum (Finset.univ.erase c₁) g
    | succ D ih =>
      intro g hg_sum hg_max hD
      obtain ⟨c₁, hc₁_mem, hc₁_sup⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
      by_cases htop : g c₁ = k - t
      · rw [← Finset.mul_prod_erase Finset.univ _ hc₁_mem, htop]
        refine Nat.mul_le_mul_left _ ?_
        have hrest_sum : ∑ c ∈ Finset.univ.erase c₁, g c = t := by
          have := Finset.add_sum_erase Finset.univ g hc₁_mem
          omega
        rw [← hrest_sum]
        exact prod_factorial_le_factorial_sum (Finset.univ.erase c₁) g
      · have hlt_top : g c₁ < k - t := lt_of_le_of_ne (hg_max c₁) htop
        have hrest_pos : 0 < ∑ c ∈ Finset.univ.erase c₁, g c := by
          have := Finset.add_sum_erase Finset.univ g hc₁_mem
          omega
        obtain ⟨c₂, hc₂_mem, hgc₂_pos⟩ :
            ∃ c₂ ∈ Finset.univ.erase c₁, 0 < g c₂ := by
          by_contra hno
          have hzero : ∑ c ∈ Finset.univ.erase c₁, g c = 0 := by
            refine Finset.sum_eq_zero fun c hc => ?_
            by_contra hne
            exact hno ⟨c, hc, Nat.pos_of_ne_zero hne⟩
          omega
        have hc₂_ne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_mem).1
        let g' : α → ℕ := fun c =>
          if c = c₁ then g c₁ + 1 else if c = c₂ then g c₂ - 1 else g c
        have hg'_sum : ∑ c : α, g' c = k := by
          rw [← Finset.add_sum_erase Finset.univ g' (Finset.mem_univ c₁)]
          rw [← Finset.add_sum_erase (Finset.univ.erase c₁) g' hc₂_mem]
          have hsame : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g' c =
              ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g c := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have hne2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
            have hne1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            simp [g', hne1, hne2]
          have horig : g c₁ + (g c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g c) = k := by
            rw [Finset.add_sum_erase (Finset.univ.erase c₁) g hc₂_mem,
              Finset.add_sum_erase Finset.univ g (Finset.mem_univ c₁), hg_sum]
          have hg'1 : g' c₁ = g c₁ + 1 := by simp [g']
          have hg'2 : g' c₂ = g c₂ - 1 := by simp [g', hc₂_ne]
          rw [hg'1, hg'2, hsame]
          omega
        have hg'_max : ∀ c : α, g' c ≤ k - t := by
          intro c
          by_cases h1 : c = c₁
          · simp [g', h1]; omega
          · by_cases h2 : c = c₂
            · subst h2; simp only [g', hc₂_ne, ↓reduceIte]; have := hg_max c; omega
            · simp [g', h1, h2, hg_max c]
        have hsup_ge : g c₁ + 1 ≤ Finset.univ.sup g' := by
          have : g' c₁ ≤ Finset.univ.sup g' := Finset.le_sup (Finset.mem_univ c₁)
          simpa [g'] using this
        have hD' : (k - t) - Finset.univ.sup g' ≤ D := by omega
        have hprod_le : (∏ c : α, (g c).factorial) ≤ ∏ c : α, (g' c).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun c => (g c).factorial) (Finset.mem_univ c₁),
            ← Finset.mul_prod_erase (Finset.univ.erase c₁) (fun c => (g c).factorial) hc₂_mem]
          rw [← Finset.mul_prod_erase Finset.univ (fun c => (g' c).factorial) (Finset.mem_univ c₁),
            ← Finset.mul_prod_erase (Finset.univ.erase c₁) (fun c => (g' c).factorial) hc₂_mem]
          have hrest_eq :
              (∏ c ∈ (Finset.univ.erase c₁).erase c₂, (g c).factorial) =
              ∏ c ∈ (Finset.univ.erase c₁).erase c₂, (g' c).factorial := by
            refine Finset.prod_congr rfl fun c hc => ?_
            have hne2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
            have hne1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            simp [g', hne1, hne2]
          rw [hrest_eq, ← mul_assoc, ← mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          have hg'1 : g' c₁ = g c₁ + 1 := by simp [g']
          have hg'2 : g' c₂ = g c₂ - 1 := by simp [g', hc₂_ne]
          rw [hg'1, hg'2]
          have hgc₂_le : g c₂ ≤ g c₁ := by
            rw [← hc₁_sup]
            exact Finset.le_sup (Finset.mem_univ c₂)
          have hfac2 : (g c₂).factorial = g c₂ * (g c₂ - 1).factorial := by
            conv_lhs => rw [← Nat.sub_add_cancel hgc₂_pos]
            rw [Nat.factorial_succ, Nat.sub_add_cancel hgc₂_pos]
          rw [hfac2, Nat.factorial_succ]
          calc
            (g c₁).factorial * (g c₂ * (g c₂ - 1).factorial) =
                g c₂ * ((g c₁).factorial * (g c₂ - 1).factorial) := by ring
            _ ≤ (g c₁ + 1) * ((g c₁).factorial * (g c₂ - 1).factorial) :=
              Nat.mul_le_mul_right _ (by omega)
            _ = (g c₁ + 1) * (g c₁).factorial * (g c₂ - 1).factorial := by ring
        exact le_trans hprod_le (ih g' hg'_sum hg'_max hD')

private def colorFreq {k m : ℕ} (w : Fin k → ZMod m) (c : ZMod m) : ℕ :=
  (Finset.univ.filter fun v : Fin k => w v = c).card

private def blockPermOrbit {k m : ℕ} (w₀ : Fin k → ZMod m) : Finset (Fin k → ZMod m) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin k) => fun v => w₀ (σ.symm v)

private theorem mem_blockPermOrbit_iff {k m : ℕ} (w₀ w : Fin k → ZMod m) :
    w ∈ blockPermOrbit w₀ ↔ ∀ c : ZMod m, colorFreq w c = colorFreq w₀ c := by
  constructor
  · intro hw c
    rw [blockPermOrbit, Finset.mem_image] at hw
    obtain ⟨σ, _, rfl⟩ := hw
    unfold colorFreq
    refine Finset.card_bij (fun v _ => σ.symm v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, hv.2⟩
    · intro v₁ _ v₂ _ h
      exact σ.symm.injective h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hu.2⟩
  · intro hfreq
    have heq_card : ∀ c : ZMod m,
        Fintype.card { v : Fin k // w₀ v = c } = Fintype.card { v : Fin k // w v = c } := by
      intro c
      simp only [colorFreq] at hfreq ⊢
      rw [Fintype.card_subtype, Fintype.card_subtype, hfreq c]
    let e (c : ZMod m) : { v : Fin k // w₀ v = c } ≃ { v : Fin k // w v = c } :=
      Fintype.equivOfCardEq (heq_card c)
    have hleft : ∀ (c c' : ZMod m) (x : { v : Fin k // w₀ v = c })
        (y : { u : Fin k // w u = c' }),
        c' = c → y.1 = (e c x).1 → ((e c').symm y).1 = x.1 := by
      rintro c _ x y rfl hy
      rw [Subtype.ext hy, Equiv.symm_apply_apply]
    have hright : ∀ (c c' : ZMod m) (y : { u : Fin k // w u = c })
        (x : { v : Fin k // w₀ v = c' }),
        c' = c → x.1 = ((e c).symm y).1 → (e c' x).1 = y.1 := by
      rintro c _ y x rfl hx
      rw [Subtype.ext hx, Equiv.apply_symm_apply]
    let σ : Equiv.Perm (Fin k) :=
      { toFun := fun v => (e (w₀ v) ⟨v, rfl⟩).1
        invFun := fun u => ((e (w u)).symm ⟨u, rfl⟩).1
        left_inv := fun v =>
          hleft (w₀ v) (w (e (w₀ v) ⟨v, rfl⟩).1) ⟨v, rfl⟩
            ⟨(e (w₀ v) ⟨v, rfl⟩).1, rfl⟩ (e (w₀ v) ⟨v, rfl⟩).2 rfl
        right_inv := fun u =>
          hright (w u) (w₀ ((e (w u)).symm ⟨u, rfl⟩).1) ⟨u, rfl⟩
            ⟨((e (w u)).symm ⟨u, rfl⟩).1, rfl⟩ ((e (w u)).symm ⟨u, rfl⟩).2 rfl }
    rw [blockPermOrbit, Finset.mem_image]
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    ext u
    exact ((e (w u)).symm ⟨u, rfl⟩).2

private theorem card_blockPermOrbit_ge_choose {k t m : ℕ} (hm : 0 < m) (h2t : 2 * t ≤ k)
    (w₀ : Fin k → ZMod m) (hmax : ∀ c : ZMod m, colorFreq w₀ c ≤ k - t) :
    k.choose t ≤ (blockPermOrbit w₀).card := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let act (σ : Equiv.Perm (Fin k)) : Fin k → ZMod m := fun v => w₀ (σ.symm v)
  let Stab : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter fun τ => act τ = w₀
  have hfiber : ∀ w ∈ blockPermOrbit w₀,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => act σ = w).card = Stab.card := by
    intro w hw
    rw [blockPermOrbit, Finset.mem_image] at hw
    obtain ⟨σ₀, _, rfl⟩ := hw
    refine Finset.card_bij (fun σ _ => σ₀⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      ext v
      have hv := congrFun hσ.2 (σ₀ v)
      simpa [act, Equiv.Perm.mul_def, Equiv.Perm.inv_def] using hv
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext v
      have hv := congrFun hτ.2 (σ₀.symm v)
      simpa [act, Equiv.Perm.mul_def] using hv
  have horb_stab : k.factorial = (blockPermOrbit w₀).card * Stab.card := by
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_perm]
    have hpart := Finset.card_eq_sum_card_image act (Finset.univ : Finset (Equiv.Perm (Fin k)))
    change (Finset.univ : Finset (Equiv.Perm (Fin k))).card =
      ∑ w ∈ blockPermOrbit w₀, (Finset.univ.filter fun σ => act σ = w).card at hpart
    rw [hpart]
    have hconst :
        (∑ w ∈ blockPermOrbit w₀, (Finset.univ.filter fun σ => act σ = w).card) =
        ∑ _w ∈ blockPermOrbit w₀, Stab.card :=
      Finset.sum_congr rfl fun w hw => hfiber w hw
    rw [hconst, Finset.sum_const, smul_eq_mul]
  -- Bound `Stab.card ≤ ∏ c : ZMod m, (colorFreq w₀ c).factorial` via injection into fiber perms
  have hstab_card : Stab.card ≤ ∏ c : ZMod m, (colorFreq w₀ c).factorial := by
    let FiberPerm := (c : ZMod m) → Equiv.Perm { v : Fin k // w₀ v = c }
    have hfp_card : Fintype.card FiberPerm = ∏ c : ZMod m, (colorFreq w₀ c).factorial := by
      dsimp [FiberPerm]
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Fintype.card_perm, Fintype.card_subtype]
      rfl
    rw [← hfp_card]
    let toFP : { τ : Equiv.Perm (Fin k) // τ ∈ Stab } → FiberPerm :=
      fun ⟨τ, hτ⟩ c =>
        have hτ_eq : ∀ v : Fin k, w₀ (τ v) = w₀ v := by
          intro v
          have := congrFun (Finset.mem_filter.mp hτ).2 (τ v)
          simpa [act] using this.symm
        have hτ_symm_eq : ∀ v : Fin k, w₀ (τ.symm v) = w₀ v := by
          intro v
          exact congrFun (Finset.mem_filter.mp hτ).2 v
        { toFun := fun ⟨v, hv⟩ => ⟨τ v, (hτ_eq v).trans hv⟩
          invFun := fun ⟨v, hv⟩ => ⟨τ.symm v, (hτ_symm_eq v).trans hv⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (τ.symm_apply_apply v)
          right_inv := fun ⟨v, _⟩ => Subtype.ext (τ.apply_symm_apply v) }
    have hinj : Function.Injective toFP := by
      rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
      apply Subtype.ext
      apply Equiv.ext
      intro v
      exact congrArg (fun g => (g (w₀ v) ⟨v, rfl⟩).1) heq
    have hle := Fintype.card_le_of_injective toFP hinj
    simpa [Fintype.card_coe] using hle
  have hsum_freq : ∑ c : ZMod m, colorFreq w₀ c = k := by
    unfold colorFreq
    have hpart := Finset.card_eq_sum_card_image w₀ (Finset.univ : Finset (Fin k))
    have hsub : (Finset.univ.image w₀) ⊆ Finset.univ := Finset.subset_univ _
    have hfull :
        ∑ c ∈ Finset.univ.image w₀, (Finset.univ.filter fun v => w₀ v = c).card =
        ∑ c : ZMod m, (Finset.univ.filter fun v => w₀ v = c).card := by
      refine Finset.sum_subset hsub fun c _ hc => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hvc
      exact hc (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hvc⟩)
    rw [← hfull, ← hpart, Finset.card_univ, Fintype.card_fin]
  have hfac_le : (∏ c : ZMod m, (colorFreq w₀ c).factorial) ≤
      (k - t).factorial * t.factorial :=
    prod_factorial_le_capped h2t (colorFreq w₀) hsum_freq hmax
  have hchoose_fac : k.choose t * (t.factorial * (k - t).factorial) = k.factorial := by
    have ht_le : t ≤ k := by omega
    have h := Nat.choose_mul_factorial_mul_factorial ht_le
    linarith
  have hpos_den : 0 < (k - t).factorial * t.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul_le :
      k.choose t * ((k - t).factorial * t.factorial) ≤
        (blockPermOrbit w₀).card * ((k - t).factorial * t.factorial) := by
    calc
      k.choose t * ((k - t).factorial * t.factorial) = k.factorial := by
        linarith [hchoose_fac]
      _ = (blockPermOrbit w₀).card * Stab.card := horb_stab
      _ ≤ (blockPermOrbit w₀).card * ((k - t).factorial * t.factorial) :=
        Nat.mul_le_mul_left _ (le_trans hstab_card hfac_le)
  exact Nat.le_of_mul_le_mul_right hmul_le hpos_den

/-! ### Block 2: Majority-color multinomial periodicity modulo `m` -/

private def initFinSet (k W : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun v : Fin k => v.val < W

private def tailFinSet (k W : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun v : Fin k => ¬ v.val < W

private theorem card_initFinSet {k W : ℕ} (hW : W ≤ k) : (initFinSet k W).card = W := by
  unfold initFinSet
  refine (Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_).trans (Finset.card_range W)
  · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
  · intro v₁ _ v₂ _ h; exact Fin.ext h
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨⟨i, lt_of_lt_of_le hi hW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

private theorem card_tailFinSet {k W : ℕ} (hW : W ≤ k) : (tailFinSet k W).card = k - W := by
  have hpart : (initFinSet k W).card + (tailFinSet k W).card = k := by
    unfold initFinSet tailFinSet
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h1 := card_initFinSet hW
  omega

private def blockOrbitCount {k m : ℕ} (w₀ : Fin k → ZMod m) (c : ZMod m) (W : ℕ) : ℕ :=
  ((blockPermOrbit w₀).filter fun w =>
    (∑ v : Fin k, w v * boolToZMod m (decide (v.val < W))) = c).card

private theorem sum_weighted_initFinSet {k m : ℕ} (w : Fin k → ZMod m) (W : ℕ) :
    (∑ v : Fin k, w v * boolToZMod m (decide (v.val < W))) =
      ∑ v ∈ initFinSet k W, w v := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin k => v.val < W)]
  have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin k => ¬ v.val < W),
      w v * boolToZMod m (decide (v.val < W)) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hnot : ¬ v.val < W := (Finset.mem_filter.mp hv).2
    simp [boolToZMod, hnot]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hlt : v.val < W := (Finset.mem_filter.mp hv).2
  simp [boolToZMod, hlt]

private theorem sum_initFinSet_by_nonmaj {k m W : ℕ} [NeZero m] (hW : W ≤ k)
    (c_maj : ZMod m) (w : Fin k → ZMod m) :
    (∑ v ∈ initFinSet k W, w v) =
      (W : ZMod m) * c_maj +
        ∑ r : { r : ZMod m // r ≠ c_maj },
          (((initFinSet k W).filter fun v => w v = r.1).card : ZMod m) * (r.1 - c_maj) := by
  have hshift :
      (∑ v ∈ initFinSet k W, w v) =
        (∑ _v ∈ initFinSet k W, c_maj) + ∑ v ∈ initFinSet k W, (w v - c_maj) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hshift, Finset.sum_const, card_initFinSet hW, nsmul_eq_mul]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := w) (t := (Finset.univ : Finset (ZMod m))) (fun _ _ => Finset.mem_univ _)]
  have hmaj_zero :
      ∑ v ∈ (initFinSet k W).filter (fun v => w v = c_maj), (w v - c_maj) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2, sub_self]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod m)) (fun r => r = c_maj)]
  have hleft :
      ∑ r ∈ (Finset.univ : Finset (ZMod m)).filter (fun r => r = c_maj),
        ∑ v ∈ (initFinSet k W).filter (fun v => w v = r), (w v - c_maj) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrc : r = c_maj := (Finset.mem_filter.mp hr).2
    subst hrc
    exact hmaj_zero
  rw [hleft, zero_add]
  have hsub_sum :
      (∑ r : { r : ZMod m // r ≠ c_maj },
        (((initFinSet k W).filter fun v => w v = r.1).card : ZMod m) * (r.1 - c_maj)) =
      ∑ r ∈ (Finset.univ : Finset (ZMod m)).filter (fun r => ¬ r = c_maj),
        (((initFinSet k W).filter fun v => w v = r).card : ZMod m) * (r - c_maj) := by
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      exact ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩
    · intro r _; rfl
  rw [hsub_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hconst :
      (∑ v ∈ (initFinSet k W).filter (fun v => w v = r), (w v - c_maj)) =
      ∑ _v ∈ (initFinSet k W).filter (fun v => w v = r), (r - c_maj) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private theorem nonmaj_fiber_count {k m W : ℕ} [NeZero m] (hW : W ≤ k)
    (w₀ : Fin k → ZMod m) (c_maj : ZMod m)
    (j : { r : ZMod m // r ≠ c_maj } → Fin (k + 1))
    (hj_le : ∀ r : { r : ZMod m // r ≠ c_maj }, (j r).val ≤ colorFreq w₀ r.1) :
    let d := k - colorFreq w₀ c_maj
    let J := ∑ r : { r : ZMod m // r ≠ c_maj }, (j r).val
    let Model := Finset.univ.filter
      (fun p : (Fin J → { r : ZMod m // r ≠ c_maj }) ×
          (Fin (d - J) → { r : ZMod m // r ≠ c_maj }) =>
        (∀ r, (Finset.univ.filter fun i => p.1 i = r).card = (j r).val) ∧
        (∀ r, (Finset.univ.filter fun i => p.2 i = r).card = colorFreq w₀ r.1 - (j r).val))
    ((blockPermOrbit w₀).filter fun w =>
      ∀ r : { r : ZMod m // r ≠ c_maj },
        ((initFinSet k W).filter fun v => w v = r.1).card = (j r).val).card =
      W.choose J * (k - W).choose (d - J) * Model.card := by
  intro d J Model
  -- Sum of non-majority frequencies equals `d`
  have hsum_all : colorFreq w₀ c_maj + ∑ r : { r : ZMod m // r ≠ c_maj }, colorFreq w₀ r.1 = k := by
    have htot : ∑ r : ZMod m, colorFreq w₀ r = k := by
      unfold colorFreq
      have hpart := Finset.card_eq_sum_card_image w₀ (Finset.univ : Finset (Fin k))
      have hfull :
          ∑ c ∈ Finset.univ.image w₀, (Finset.univ.filter fun v => w₀ v = c).card =
          ∑ c : ZMod m, (Finset.univ.filter fun v => w₀ v = c).card := by
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hvc
        exact hc (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hvc⟩)
      rw [← hfull, ← hpart, Finset.card_univ, Fintype.card_fin]
    conv_rhs => rw [← htot, ← Finset.add_sum_erase Finset.univ (colorFreq w₀) (Finset.mem_univ c_maj)]
    congr 1
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      exact ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hd_eq : ∑ r : { r : ZMod m // r ≠ c_maj }, colorFreq w₀ r.1 = d := by omega
  have hJ_le_d : J ≤ d := by
    rw [← hd_eq]
    exact Finset.sum_le_sum fun r _ => hj_le r
  let Target := (blockPermOrbit w₀).filter fun w =>
    ∀ r : { r : ZMod m // r ≠ c_maj },
      ((initFinSet k W).filter fun v => w v = r.1).card = (j r).val
  let Pairs := ((initFinSet k W).powersetCard J) ×ˢ ((tailFinSet k W).powersetCard (d - J))
  have hPairs_card : Pairs.card = W.choose J * (k - W).choose (d - J) := by
    dsimp [Pairs]
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      card_initFinSet hW, card_tailFinSet hW]
  -- Partition `Target` by `(S₁, S₀) := (initFinSet.filter (w · ≠ c_maj), tailFinSet.filter (w · ≠ c_maj))`
  let suppMap (w : Fin k → ZMod m) : Finset (Fin k) × Finset (Fin k) :=
    ((initFinSet k W).filter (fun v => w v ≠ c_maj),
      (tailFinSet k W).filter (fun v => w v ≠ c_maj))
  have hmaps_to : ∀ w ∈ Target, suppMap w ∈ Pairs := by
    intro w hw
    dsimp only [Target] at hw
    rw [Finset.mem_filter] at hw
    have hfreq := (mem_blockPermOrbit_iff w₀ w).mp hw.1
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hcard1 : ((initFinSet k W).filter (fun v => w v ≠ c_maj)).card = J := by
      have hpart1 :
          ((initFinSet k W).filter (fun v => w v ≠ c_maj)).card =
            ∑ r : { r : ZMod m // r ≠ c_maj },
              ((initFinSet k W).filter (fun v => w v = r.1)).card := by
        have hbiU :
            (initFinSet k W).filter (fun v => w v ≠ c_maj) =
              Finset.univ.biUnion (fun r : { r : ZMod m // r ≠ c_maj } =>
                (initFinSet k W).filter (fun v => w v = r.1)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hv, hne⟩ => ⟨⟨w v, hne⟩, hv, rfl⟩,
            fun ⟨⟨r, hr⟩, hv, hvr⟩ => ⟨hv, by rwa [hvr]⟩⟩
        rw [hbiU, Finset.card_biUnion]
        intro r₁ _ r₂ _ hne
        change Disjoint ((initFinSet k W).filter fun v => w v = r₁.1)
          ((initFinSet k W).filter fun v => w v = r₂.1)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have := (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
        exact hne (Subtype.ext this)
      rw [hpart1]
      exact Finset.sum_congr rfl fun r _ => hw.2 r
    have hcard0 : ((tailFinSet k W).filter (fun v => w v ≠ c_maj)).card = d - J := by
      have htot_nonmaj :
          ((initFinSet k W).filter (fun v => w v ≠ c_maj)).card +
            ((tailFinSet k W).filter (fun v => w v ≠ c_maj)).card = d := by
        have hunion :
            ((initFinSet k W).filter (fun v => w v ≠ c_maj)) ∪
              ((tailFinSet k W).filter (fun v => w v ≠ c_maj)) =
            Finset.univ.filter (fun v => w v ≠ c_maj) := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            initFinSet, tailFinSet]
          tauto
        have hdisj :
            Disjoint ((initFinSet k W).filter (fun v => w v ≠ c_maj))
              ((tailFinSet k W).filter (fun v => w v ≠ c_maj)) := by
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hcompl := Finset.card_filter_add_card_filter_not
          (fun v : Fin k => w v = c_maj) (s := Finset.univ)
        rw [Finset.card_univ, Fintype.card_fin] at hcompl
        change (Finset.univ.filter fun v : Fin k => w v = c_maj).card +
          (Finset.univ.filter fun v : Fin k => w v ≠ c_maj).card = k at hcompl
        have hfmaj : (Finset.univ.filter (fun v => w v = c_maj)).card = colorFreq w₀ c_maj :=
          hfreq c_maj
        omega
      omega
    exact ⟨⟨Finset.filter_subset _ _, hcard1⟩, ⟨Finset.filter_subset _ _, hcard0⟩⟩
  have hfiber_card : ∀ sp ∈ Pairs,
      (Target.filter fun w => suppMap w = sp).card = Model.card := by
    rintro ⟨S₁, S₀⟩ hsp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hsp
    rcases hsp with ⟨⟨hS₁_sub, hS₁_card⟩, ⟨hS₀_sub, hS₀_card⟩⟩
    have hdisj_S : Disjoint S₁ S₀ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact (Finset.mem_filter.mp (hS₀_sub hv₂)).2 (Finset.mem_filter.mp (hS₁_sub hv₁)).2
    have he₁_card : Fintype.card (Fin J) = Fintype.card { v : Fin k // v ∈ S₁ } := by
      rw [Fintype.card_fin, Fintype.card_coe, hS₁_card]
    have he₀_card : Fintype.card (Fin (d - J)) = Fintype.card { v : Fin k // v ∈ S₀ } := by
      rw [Fintype.card_fin, Fintype.card_coe, hS₀_card]
    have ⟨e₁⟩ : Nonempty (Fin J ≃ { v : Fin k // v ∈ S₁ }) := ⟨Fintype.equivOfCardEq he₁_card⟩
    have ⟨e₀⟩ : Nonempty (Fin (d - J) ≃ { v : Fin k // v ∈ S₀ }) := ⟨Fintype.equivOfCardEq he₀_card⟩
    let buildW (p : (Fin J → { r : ZMod m // r ≠ c_maj }) ×
        (Fin (d - J) → { r : ZMod m // r ≠ c_maj })) (v : Fin k) : ZMod m :=
      if hv₁ : v ∈ S₁ then (p.1 (e₁.symm ⟨v, hv₁⟩)).1
      else if hv₀ : v ∈ S₀ then (p.2 (e₀.symm ⟨v, hv₀⟩)).1
      else c_maj
    symm
    refine Finset.card_bij (fun p _ => buildW p) ?_ ?_ ?_
    · intro p hp
      dsimp only [Model] at hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨hp1, hp2⟩
      have hsupp1 : (initFinSet k W).filter (fun v => buildW p v ≠ c_maj) = S₁ := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hvW, hne⟩
          by_contra hv₁
          have hv₀ : v ∉ S₀ := fun h =>
            (Finset.mem_filter.mp (hS₀_sub h)).2 (Finset.mem_filter.mp hvW).2
          simp [buildW, hv₁, hv₀] at hne
        · intro hv₁
          refine ⟨hS₁_sub hv₁, ?_⟩
          simp only [buildW, hv₁, ↓reduceDIte]
          exact (p.1 _).2
      have hsupp0 : (tailFinSet k W).filter (fun v => buildW p v ≠ c_maj) = S₀ := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hvW, hne⟩
          by_contra hv₀
          have hv₁ : v ∉ S₁ := fun h =>
            (Finset.mem_filter.mp hvW).2 (Finset.mem_filter.mp (hS₁_sub h)).2
          simp [buildW, hv₁, hv₀] at hne
        · intro hv₀
          have hv₁ : v ∉ S₁ := Finset.disjoint_right.mp hdisj_S hv₀
          refine ⟨hS₀_sub hv₀, ?_⟩
          simp only [buildW, hv₁, hv₀, ↓reduceDIte]
          exact (p.2 _).2
      have hinit_r : ∀ r : { r : ZMod m // r ≠ c_maj },
          ((initFinSet k W).filter fun v => buildW p v = r.1).card = (j r).val := by
        intro r
        rw [← hp1 r]
        refine Finset.card_bij (fun v hv => e₁.symm ⟨v, by
          have hvW := (Finset.mem_filter.mp hv).1
          have hvr := (Finset.mem_filter.mp hv).2
          rw [← hsupp1, Finset.mem_filter]
          exact ⟨hvW, by rw [hvr]; exact r.2⟩⟩) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
          have hv₁ : v ∈ S₁ := by
            rw [← hsupp1, Finset.mem_filter]
            exact ⟨hv.1, by rw [hv.2]; exact r.2⟩
          simpa [buildW, hv₁] using hv.2
        · intro v₁ _ v₂ _ h
          have := congrArg (fun x => (e₁ x).1) h
          simpa using this
        · intro i hi
          rw [Finset.mem_filter] at hi
          let v := (e₁ i).1
          have hv₁ : v ∈ S₁ := (e₁ i).2
          refine ⟨v, ?_, by simp [v]⟩
          rw [Finset.mem_filter]
          refine ⟨hS₁_sub hv₁, ?_⟩
          simp only [v, buildW, hv₁, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          exact congrArg Subtype.val hi.2
      have htail_r : ∀ r : { r : ZMod m // r ≠ c_maj },
          ((tailFinSet k W).filter fun v => buildW p v = r.1).card =
            colorFreq w₀ r.1 - (j r).val := by
        intro r
        rw [← hp2 r]
        refine Finset.card_bij (fun v hv => e₀.symm ⟨v, by
          have hvW := (Finset.mem_filter.mp hv).1
          have hvr := (Finset.mem_filter.mp hv).2
          rw [← hsupp0, Finset.mem_filter]
          exact ⟨hvW, by rw [hvr]; exact r.2⟩⟩) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
          have hv₀ : v ∈ S₀ := by
            rw [← hsupp0, Finset.mem_filter]
            exact ⟨hv.1, by rw [hv.2]; exact r.2⟩
          have hv₁ : v ∉ S₁ := Finset.disjoint_right.mp hdisj_S hv₀
          simpa [buildW, hv₁, hv₀] using hv.2
        · intro v₁ _ v₂ _ h
          have := congrArg (fun x => (e₀ x).1) h
          simpa using this
        · intro i hi
          rw [Finset.mem_filter] at hi
          let v := (e₀ i).1
          have hv₀ : v ∈ S₀ := (e₀ i).2
          have hv₁ : v ∉ S₁ := Finset.disjoint_right.mp hdisj_S hv₀
          refine ⟨v, ?_, by simp [v]⟩
          rw [Finset.mem_filter]
          refine ⟨hS₀_sub hv₀, ?_⟩
          simp only [v, buildW, hv₁, hv₀, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          exact congrArg Subtype.val hi.2
      rw [Finset.mem_filter]
      refine ⟨?_, Prod.ext hsupp1 hsupp0⟩
      dsimp only [Target]
      rw [Finset.mem_filter]
      refine ⟨?_, hinit_r⟩
      rw [mem_blockPermOrbit_iff]
      intro c
      by_cases hc : c = c_maj
      · rw [hc]
        have htot_nonmaj :
            (Finset.univ.filter fun v : Fin k => buildW p v ≠ c_maj).card = d := by
          have hunion :
              (Finset.univ.filter fun v : Fin k => buildW p v ≠ c_maj) = S₁ ∪ S₀ := by
            ext v
            rw [← hsupp1, ← hsupp0]
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              initFinSet, tailFinSet]
            tauto
          rw [hunion, Finset.card_union_of_disjoint hdisj_S, hS₁_card, hS₀_card]
          omega
        have hcompl := Finset.card_filter_add_card_filter_not
          (fun v : Fin k => buildW p v = c_maj) (s := Finset.univ)
        rw [Finset.card_univ, Fintype.card_fin] at hcompl
        change (Finset.univ.filter fun v : Fin k => buildW p v = c_maj).card +
          (Finset.univ.filter fun v : Fin k => buildW p v ≠ c_maj).card = k at hcompl
        unfold colorFreq
        have hle_maj : (Finset.univ.filter fun v : Fin k => w₀ v = c_maj).card ≤ k :=
          le_trans (Finset.card_le_univ _) (by simp)
        change (Finset.univ.filter fun v : Fin k => buildW p v ≠ c_maj).card =
          k - (Finset.univ.filter fun v : Fin k => w₀ v = c_maj).card at htot_nonmaj
        omega
      · let r : { r : ZMod m // r ≠ c_maj } := ⟨c, hc⟩
        have hsplit :
            colorFreq (buildW p) r.1 =
              ((initFinSet k W).filter fun v => buildW p v = r.1).card +
              ((tailFinSet k W).filter fun v => buildW p v = r.1).card := by
          unfold colorFreq
          have hunion :
              (Finset.univ.filter fun v : Fin k => buildW p v = r.1) =
                ((initFinSet k W).filter fun v => buildW p v = r.1) ∪
                ((tailFinSet k W).filter fun v => buildW p v = r.1) := by
            ext v
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              initFinSet, tailFinSet]
            tauto
          have hdisj_rt :
              Disjoint ((initFinSet k W).filter fun v => buildW p v = r.1)
                ((tailFinSet k W).filter fun v => buildW p v = r.1) := by
            rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
          rw [hunion, Finset.card_union_of_disjoint hdisj_rt]
        rw [show c = r.1 from rfl, hsplit, hinit_r r, htail_r r]
        have := hj_le r
        omega
    · rintro ⟨u₁, u₀⟩ _ ⟨u₁', u₀'⟩ _ heq
      apply Prod.ext
      · ext i
        have hv₁ : (e₁ i).1 ∈ S₁ := (e₁ i).2
        have h := congrFun heq (e₁ i).1
        simpa [buildW, hv₁] using h
      · ext i
        have hv₀ : (e₀ i).1 ∈ S₀ := (e₀ i).2
        have hv₁ : (e₀ i).1 ∉ S₁ := Finset.disjoint_right.mp hdisj_S hv₀
        have h := congrFun heq (e₀ i).1
        simpa [buildW, hv₁, hv₀] using h
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw with ⟨hwT, hsupp⟩
      have hsupp1 : (initFinSet k W).filter (fun v => w v ≠ c_maj) = S₁ :=
        congrArg Prod.fst hsupp
      have hsupp0 : (tailFinSet k W).filter (fun v => w v ≠ c_maj) = S₀ :=
        congrArg Prod.snd hsupp
      dsimp only [Target] at hwT
      rw [Finset.mem_filter] at hwT
      rcases hwT with ⟨hw_orb, hw_j⟩
      have hfreq := (mem_blockPermOrbit_iff w₀ w).mp hw_orb
      let u₁ : Fin J → { r : ZMod m // r ≠ c_maj } := fun i =>
        ⟨w (e₁ i).1, by
          have hv : (e₁ i).1 ∈ (initFinSet k W).filter (fun v => w v ≠ c_maj) :=
            hsupp1.symm ▸ (e₁ i).2
          exact (Finset.mem_filter.mp hv).2⟩
      let u₀ : Fin (d - J) → { r : ZMod m // r ≠ c_maj } := fun i =>
        ⟨w (e₀ i).1, by
          have hv : (e₀ i).1 ∈ (tailFinSet k W).filter (fun v => w v ≠ c_maj) :=
            hsupp0.symm ▸ (e₀ i).2
          exact (Finset.mem_filter.mp hv).2⟩
      refine ⟨(u₁, u₀), ?_, ?_⟩
      · dsimp only [Model]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro r
          rw [← hw_j r]
          refine Finset.card_bij (fun i _ => (e₁ i).1) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨hS₁_sub (e₁ i).2, congrArg Subtype.val hi.2⟩
          · intro i₁ _ i₂ _ h
            exact e₁.injective (Subtype.ext h)
          · intro v hv
            rw [Finset.mem_filter] at hv
            have hv₁ : v ∈ S₁ := by
              rw [← hsupp1, Finset.mem_filter]
              exact ⟨hv.1, by rw [hv.2]; exact r.2⟩
            refine ⟨e₁.symm ⟨v, hv₁⟩, ?_, by simp⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
            simpa [u₁] using hv.2
        · intro r
          have htail_w : ((tailFinSet k W).filter fun v => w v = r.1).card =
              colorFreq w₀ r.1 - (j r).val := by
            have htot_r :
                ((initFinSet k W).filter fun v => w v = r.1).card +
                ((tailFinSet k W).filter fun v => w v = r.1).card = colorFreq w₀ r.1 := by
              rw [← hfreq r.1]
              unfold colorFreq
              have hunion :
                  ((initFinSet k W).filter fun v => w v = r.1) ∪
                  ((tailFinSet k W).filter fun v => w v = r.1) =
                  Finset.univ.filter fun v => w v = r.1 := by
                ext v
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  initFinSet, tailFinSet]
                tauto
              have hdisj_rt :
                  Disjoint ((initFinSet k W).filter fun v => w v = r.1)
                    ((tailFinSet k W).filter fun v => w v = r.1) := by
                rw [Finset.disjoint_left]
                intro v hv₁ hv₂
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
              rw [← Finset.card_union_of_disjoint hdisj_rt, hunion]
            rw [hw_j r] at htot_r
            omega
          rw [← htail_w]
          refine Finset.card_bij (fun i _ => (e₀ i).1) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨hS₀_sub (e₀ i).2, congrArg Subtype.val hi.2⟩
          · intro i₁ _ i₂ _ h
            exact e₀.injective (Subtype.ext h)
          · intro v hv
            rw [Finset.mem_filter] at hv
            have hv₀ : v ∈ S₀ := by
              rw [← hsupp0, Finset.mem_filter]
              exact ⟨hv.1, by rw [hv.2]; exact r.2⟩
            refine ⟨e₀.symm ⟨v, hv₀⟩, ?_, by simp⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
            simpa [u₀] using hv.2
      · ext v
        by_cases hv₁ : v ∈ S₁
        · simp [buildW, hv₁, u₁]
        · by_cases hv₀ : v ∈ S₀
          · simp [buildW, hv₁, hv₀, u₀]
          · simp only [buildW, hv₁, hv₀, ↓reduceDIte]
            by_contra hne
            by_cases hlt : v.val < W
            · have : v ∈ S₁ := by
                rw [← hsupp1, Finset.mem_filter]
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Ne.symm hne⟩
              exact hv₁ this
            · have : v ∈ S₀ := by
                rw [← hsupp0, Finset.mem_filter]
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Ne.symm hne⟩
              exact hv₀ this
  have hsum_fibers :
      Target.card = ∑ sp ∈ Pairs, (Target.filter fun w => suppMap w = sp).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hw => ⟨suppMap w, hmaps_to w hw, hw, rfl⟩,
        fun ⟨_, _, hw, _⟩ => hw⟩
    · intro sp₁ _ sp₂ _ hne
      change Disjoint (Target.filter fun w => suppMap w = sp₁)
        (Target.filter fun w => suppMap w = sp₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  rw [hsum_fibers]
  have hconst_sum :
      (∑ sp ∈ Pairs, (Target.filter fun w => suppMap w = sp).card) =
      ∑ _sp ∈ Pairs, Model.card :=
    Finset.sum_congr rfl fun sp hsp => hfiber_card sp hsp
  rw [hconst_sum, Finset.sum_const, smul_eq_mul, hPairs_card]

private theorem blockOrbitCount_period {k₁ m s₁ : ℕ}
    (hm : 2 ≤ m) (hPk : binomialModPeriod m s₁ ≤ k₁)
    (w₀ : Fin k₁ → ZMod m) (c_maj : ZMod m)
    (hd : k₁ - colorFreq w₀ c_maj ≤ s₁) (c : ZMod m) :
    (blockOrbitCount w₀ c (k₁ - binomialModPeriod m s₁) : ZMod m) =
      (blockOrbitCount w₀ c k₁ : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  set P₁ := binomialModPeriod m s₁
  let prof (W : ℕ) (w : Fin k₁ → ZMod m) (r : { r : ZMod m // r ≠ c_maj }) : Fin (k₁ + 1) :=
    ⟨((initFinSet k₁ W).filter fun v => w v = r.1).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩
  let validJ : Finset ({ r : ZMod m // r ≠ c_maj } → Fin (k₁ + 1)) :=
    Finset.univ.filter fun j => ∀ r, (j r).val ≤ colorFreq w₀ r.1
  let resCond (W : ℕ) (j : { r : ZMod m // r ≠ c_maj } → Fin (k₁ + 1)) : Prop :=
    (W : ZMod m) * c_maj +
      (∑ r : { r : ZMod m // r ≠ c_maj }, ((j r).val : ZMod m) * (r.1 - c_maj)) = c
  have hexpand : ∀ (W : ℕ) (hW : W ≤ k₁),
      blockOrbitCount w₀ c W =
        ∑ j ∈ validJ.filter (resCond W),
          ((blockPermOrbit w₀).filter fun w =>
            ∀ r : { r : ZMod m // r ≠ c_maj },
              ((initFinSet k₁ W).filter fun v => w v = r.1).card = (j r).val).card := by
    intro W hW
    unfold blockOrbitCount
    have hrew :
        (blockPermOrbit w₀).filter
            (fun w => (∑ v : Fin k₁, w v * boolToZMod m (decide (v.val < W))) = c) =
          (validJ.filter (resCond W)).biUnion
            (fun j => (blockPermOrbit w₀).filter fun w =>
              ∀ r : { r : ZMod m // r ≠ c_maj },
                ((initFinSet k₁ W).filter fun v => w v = r.1).card = (j r).val) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, validJ, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw_orb, hsum_c⟩
        have hfreq := (mem_blockPermOrbit_iff w₀ w).mp hw_orb
        refine ⟨prof W w, ⟨?_, ?_⟩, hw_orb, fun _ => rfl⟩
        · intro r
          rw [← hfreq r.1]
          exact Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_univ (initFinSet k₁ W)))
        · dsimp [resCond, prof]
          rw [← sum_initFinSet_by_nonmaj hW c_maj w, ← sum_weighted_initFinSet]
          exact hsum_c
      · rintro ⟨j, ⟨_, hres⟩, hw_orb, hw_j⟩
        refine ⟨hw_orb, ?_⟩
        rw [sum_weighted_initFinSet, sum_initFinSet_by_nonmaj hW c_maj w]
        simpa [resCond, hw_j] using hres
    rw [hrew, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    ext r
    rw [← (Finset.mem_filter.mp hw₁).2 r, (Finset.mem_filter.mp hw₂).2 r]
  have hcast_W : ((k₁ - P₁ : ℕ) : ZMod m) = (k₁ : ZMod m) := by
    have : ((k₁ - P₁ + P₁ : ℕ) : ZMod m) = (k₁ : ZMod m) := by
      rw [Nat.sub_add_cancel hPk]
    rw [Nat.cast_add, cast_binomialModPeriod, add_zero] at this
    exact this
  have hfilter_eq : validJ.filter (resCond (k₁ - P₁)) = validJ.filter (resCond k₁) := by
    ext j
    simp [resCond, hcast_W]
  rw [hexpand (k₁ - P₁) (Nat.sub_le _ _), hexpand k₁ (le_refl k₁), hfilter_eq]
  rw [Nat.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : ∀ r : { r : ZMod m // r ≠ c_maj }, (j r).val ≤ colorFreq w₀ r.1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  rw [nonmaj_fiber_count (Nat.sub_le k₁ P₁) w₀ c_maj j hj_le,
    nonmaj_fiber_count (le_refl k₁) w₀ c_maj j hj_le]
  set d := k₁ - colorFreq w₀ c_maj
  set J := ∑ r : { r : ZMod m // r ≠ c_maj }, (j r).val
  -- Show `J ≤ d` so both `J ≤ s₁` and `d - J ≤ s₁`
  have hsum_nonmaj_le : ∑ r : { r : ZMod m // r ≠ c_maj }, colorFreq w₀ r.1 ≤ d := by
    have htot : colorFreq w₀ c_maj + ∑ r : { r : ZMod m // r ≠ c_maj }, colorFreq w₀ r.1 = k₁ := by
      have hall : ∑ r : ZMod m, colorFreq w₀ r = k₁ := by
        unfold colorFreq
        have hpart := Finset.card_eq_sum_card_image w₀ (Finset.univ : Finset (Fin k₁))
        have hfull :
            ∑ c ∈ Finset.univ.image w₀, (Finset.univ.filter fun v => w₀ v = c).card =
            ∑ c : ZMod m, (Finset.univ.filter fun v => w₀ v = c).card := by
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hvc
          exact hc (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hvc⟩)
        rw [← hfull, ← hpart, Finset.card_univ, Fintype.card_fin]
      conv_rhs => rw [← hall, ← Finset.add_sum_erase Finset.univ (colorFreq w₀) (Finset.mem_univ c_maj)]
      congr 1
      refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩
      · intro r₁ _ r₂ _ h; exact Subtype.ext h
      · intro r hr; exact ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    omega
  have hJ_le_s₁ : J ≤ s₁ :=
    le_trans (le_trans (Finset.sum_le_sum fun r _ => hj_le r) hsum_nonmaj_le) hd
  have hdJ_le_s₁ : d - J ≤ s₁ := le_trans (Nat.sub_le d J) hd
  have hch1 : (((k₁ - P₁).choose J : ℕ) : ZMod m) = (k₁.choose J : ZMod m) := by
    have h := choose_add_binomialModPeriod (m := m) (s := s₁) (j := J) (by omega) hJ_le_s₁ (k₁ - P₁)
    rw [Nat.sub_add_cancel hPk] at h
    exact h.symm
  have hsub_sub : k₁ - (k₁ - P₁) = P₁ := by omega
  have hch2 : (((k₁ - (k₁ - P₁)).choose (d - J) : ℕ) : ZMod m) =
      ((k₁ - k₁).choose (d - J) : ZMod m) := by
    rw [hsub_sub, Nat.sub_self]
    have h := choose_add_binomialModPeriod (m := m) (s := s₁) (j := d - J) (by omega) hdJ_le_s₁ 0
    simpa using h
  simp only [Nat.cast_mul, hch1, hch2]

/-! ### Block 3: Depth-2 root sum decomposition and combinatorial gate lower bound -/

theorem ModCircuit.IsCircuitAut.evalGate_eq {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {C : ModCircuit α m} {π : Equiv.Perm α} {σ : Equiv.Perm C.Gate}
    (hσ : C.IsCircuitAut π σ) (g : C.Gate) (x : α → Bool) :
    C.evalGate (σ g) x = C.evalGate g (fun i => x (π i)) := by
  induction hn : C.level g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases hg : ∃ i : α, C.inputGate i = g
    · obtain ⟨i, rfl⟩ := hg
      rw [hσ.map_input i, C.evalGate_inputGate, C.evalGate_inputGate]
    · have hg_all : ∀ i : α, C.inputGate i ≠ g := fun i hi => hg ⟨i, hi⟩
      have hσg_all : ∀ i : α, C.inputGate i ≠ σ g := (hσ.not_input_iff g).mpr hg_all
      rw [C.evalGate_internal hσg_all, C.evalGate_internal hg_all, hσ.map_accept g hg_all]
      congr 1
      congr 1
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hσ.map_wire h g]
      by_cases hw : C.wire h g = 0
      · simp [hw]
      · have hw_pos : 0 < C.wire h g := Nat.pos_of_ne_zero hw
        have hlt : C.level h < n := by
          rw [← hn]; exact C.wire_lt_level h g hw_pos
        rw [ih (C.level h) hlt h rfl]

private noncomputable def rootSum {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (C : ModCircuit α m) (x : α → Bool) : ZMod m :=
  ∑ h : C.Gate, (C.wire h C.root : ZMod m) * boolToZMod m (C.evalGate h x)

private theorem root_not_input_of_computes_boolAnd {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : 2 ≤ Fintype.card α) (C : ModCircuit α m)
    (hcomp : C.Computes boolAnd) (i : α) : C.inputGate i ≠ C.root := by
  intro heq
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (lt_of_lt_of_le Nat.one_lt_two hcard) i
  let x : α → Bool := fun a => decide (a = i)
  have hev : C.eval x = true := by
    unfold ModCircuit.eval
    rw [← heq, C.evalGate_inputGate]
    simp [x]
  have hand : boolAnd x = false := by
    unfold boolAnd
    rw [decide_eq_false_iff_not]
    intro hall
    have := hall j
    simp [x, hji] at this
  have h1 := hcomp x
  rw [hev, hand] at h1
  cases h1

private theorem rootSum_weaklyRepresents_boolAnd {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : 2 ≤ Fintype.card α) (C : ModCircuit α m)
    (hcomp : C.Computes boolAnd) :
    WeaklyRepresents m (rootSum C) boolAnd := by
  have hnot_in : ∀ i : α, C.inputGate i ≠ C.root :=
    root_not_input_of_computes_boolAnd hcard C hcomp
  intro x y hxy heq
  have hx := (hcomp x).symm.trans (C.evalGate_internal hnot_in x)
  have hy := (hcomp y).symm.trans (C.evalGate_internal hnot_in y)
  change boolAnd x = decide (rootSum C x ∈ C.accept C.root) at hx
  change boolAnd y = decide (rootSum C y ∈ C.accept C.root) at hy
  rw [hx, hy, heq] at hxy
  exact hxy rfl

private theorem rootSum_isBoolInvariant {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {Γ : Subgroup (Equiv.Perm α)} (C : ModCircuit α m)
    (hsym : C.IsSymmetric Γ) :
    IsBoolInvariant Γ (rootSum C) := by
  intro π hπ x
  obtain ⟨σ, hσ⟩ := hsym π hπ
  unfold rootSum
  symm
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hw : C.wire (σ h) C.root = C.wire h C.root := by
    conv_lhs => rw [← hσ.map_root]
    exact hσ.map_wire h C.root
  rw [hw, hσ.evalGate_eq h x]

/-- Exponential gate-count lower bound for depth-2 `TreeAut (k₁ :: ks)`-symmetric `MOD_m`-circuits
computing `boolAnd` (without assuming circuit rigidity). -/
theorem depth_two_nested_symmetric_mod_lower
    {m : ℕ} (hm : 2 ≤ m)
    (k₁ s₁ : ℕ) (ks ss : List ℕ)
    (hlen : ks.length = ss.length)
    (h2s : 2 * (s₁ + 1) ≤ k₁)
    (hper₁ : binomialModPeriod m s₁ ≤ k₁)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (C : ModCircuit (TreeLeaf (k₁ :: ks)) m)
    (hdepth : C.depth ≤ 2)
    (hsym : C.IsSymmetric (TreeAut (k₁ :: ks)))
    (hcomp : C.Computes boolAnd) :
    (k₁.choose (s₁ + 1)) ^ (ss.map (· + 1)).prod ≤ C.numGates := by
  have : NeZero m := ⟨by omega⟩
  classical
  have hks_pos : 0 < ks.prod := by
    clear C hdepth hsym hcomp
    induction ks generalizing ss with
    | nil => simp
    | cons k ks ih =>
      cases ss with
      | nil => simp at hlen
      | cons s ss =>
        have hk_pos : 0 < k :=
          lt_of_lt_of_le (binomialModPeriod_pos (by omega) s) (hper (k, s) (by simp))
        simp only [List.prod_cons]
        exact Nat.mul_pos hk_pos (ih ss (Nat.succ.inj hlen) (fun p hp => hper p (by simp [hp])))
  have hcard_ge2 : 2 ≤ Fintype.card (TreeLeaf (k₁ :: ks)) := by
    rw [card_treeLeaf]
    simp only [List.prod_cons]
    have hk₁_ge2 : 2 ≤ k₁ := by omega
    nlinarith
  have hroot_not_in : ∀ i, C.inputGate i ≠ C.root :=
    root_not_input_of_computes_boolAnd hcard_ge2 C hcomp
  set P₁ := binomialModPeriod m s₁
  have hP₁_pos : 0 < P₁ := binomialModPeriod_pos (by omega) s₁
  -- Partition `C.Gate` into inputs, depth-0 internal constant gates, depth-1 internal Layer-1 gates, and depth ≥ 2 gates
  let isInternal (g : C.Gate) : Prop := ∀ i, C.inputGate i ≠ g
  let constGates : Finset C.Gate := Finset.univ.filter fun g => isInternal g ∧ C.gateDepth g = 0
  let L1 : Finset C.Gate := Finset.univ.filter fun g => isInternal g ∧ C.gateDepth g = 1
  have hconst_eval : ∀ g ∈ constGates, ∀ x,
      C.evalGate g x = decide ((0 : ZMod m) ∈ C.accept g) := by
    intro g hg x
    rcases Finset.mem_filter.mp hg with ⟨_, hg_int, hg_d0⟩
    rw [C.evalGate_internal hg_int x]
    congr 1; congr 1
    refine Finset.sum_eq_zero fun h _ => ?_
    have hw0 : C.wire h g = 0 := by
      by_contra hne
      have := C.gateDepth_add_one_le (Nat.pos_of_ne_zero hne)
      omega
    simp [hw0]
  let constOffset (g : C.Gate) : ZMod m :=
    ∑ u ∈ constGates, (C.wire u g : ZMod m) * boolToZMod m (decide ((0 : ZMod m) ∈ C.accept u))
  let effAccept (g : C.Gate) : Finset (ZMod m) :=
    Finset.univ.filter fun r => r + constOffset g ∈ C.accept g
  let effWeight (g : C.Gate) : TreeLeaf (k₁ :: ks) → ZMod m :=
    fun i => (C.wire (C.inputGate i) g : ZMod m)
  let GateType := Finset (ZMod m) × (TreeLeaf (k₁ :: ks) → ZMod m)
  let effType (g : C.Gate) : GateType := (effAccept g, effWeight g)
  have hL1_eval : ∀ g ∈ L1, ∀ x,
      C.evalGate g x =
        decide ((∑ i : TreeLeaf (k₁ :: ks), effWeight g i * boolToZMod m (x i)) ∈ effAccept g) := by
    intro g hg x
    rcases Finset.mem_filter.mp hg with ⟨_, hg_int, hg_d1⟩
    rw [C.evalGate_internal hg_int x]
    -- Split sum over `u : C.Gate` into `∃ i, C.inputGate i = u` vs `isInternal u`
    have hsum_split :
        (∑ u : C.Gate, (C.wire u g : ZMod m) * boolToZMod m (C.evalGate u x)) =
          (∑ i : TreeLeaf (k₁ :: ks), effWeight g i * boolToZMod m (x i)) + constOffset g := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : C.Gate => ∃ i, C.inputGate i = u)]
      congr 1
      · symm
        refine Finset.sum_bij (fun i _ => C.inputGate i) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
        · intro i₁ _ i₂ _ h; exact C.inputGate.injective h
        · intro u hu
          obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hu).2
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro i _
          simp [effWeight]
      · -- Among internal `u`, any `u` with `C.wire u g > 0` has `C.gateDepth u = 0`, hence `u ∈ constGates`
        have hsub_cg : constGates ⊆ Finset.univ.filter (fun u : C.Gate => ¬ ∃ i, C.inputGate i = u) := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, hu_int, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, hi⟩ => hu_int i hi⟩
        rw [← Finset.sum_subset hsub_cg]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [hconst_eval u hu x]
        · intro u hu hnot_cg
          have hu_int : isInternal u := fun i hi => (Finset.mem_filter.mp hu).2 ⟨i, hi⟩
          have hw0 : C.wire u g = 0 := by
            by_contra hne
            have hle1 := C.gateDepth_add_one_le (Nat.pos_of_ne_zero hne)
            have hd0 : C.gateDepth u = 0 := by omega
            exact hnot_cg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_int, hd0⟩)
          simp [hw0]
    have hsum_eq :
        (∑ h : C.Gate, (C.wire h g : ZMod m) * (if C.evalGate h x then (1 : ZMod m) else 0)) =
        (∑ i : TreeLeaf (k₁ :: ks), effWeight g i * boolToZMod m (x i)) + constOffset g := by
      simpa [boolToZMod] using hsum_split
    rw [hsum_eq]
    simp [effAccept]
  -- Aggregate root weights by `effType`
  let A (t : GateType) : ZMod m :=
    ∑ g ∈ L1.filter (fun g => effType g = t), (C.wire g C.root : ZMod m)
  let Active : Finset GateType := Finset.univ.filter fun t => A t ≠ 0
  have hActive_le_gates : Active.card ≤ C.numGates := by
    have hnonempty : ∀ t ∈ Active, (L1.filter fun g => effType g = t).Nonempty := by
      intro t ht
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hAt : A t ≠ 0 := (Finset.mem_filter.mp ht).2
      dsimp [A] at hAt
      rw [hemp, Finset.sum_empty] at hAt
      exact hAt rfl
    choose pickGate hpickGate using fun t : { t // t ∈ Active } => hnonempty t.1 t.2
    have hinj : Function.Injective pickGate := by
      intro t₁ t₂ heq
      have h1 : effType (pickGate t₁) = t₁.1 := (Finset.mem_filter.mp (hpickGate t₁)).2
      have h2 : effType (pickGate t₂) = t₂.1 := (Finset.mem_filter.mp (hpickGate t₂)).2
      exact Subtype.ext (h1.symm.trans ((congrArg effType heq).trans h2))
    have hcard_le := Fintype.card_le_of_injective pickGate hinj
    simpa [Fintype.card_coe, ModCircuit.numGates] using hcard_le
  -- Equivariance of `A` under `BaseAut`: `A (R, fun (u, v) => w (u, (τ u).symm v)) = A (R, w)`
  have hA_base_inv : ∀ (τ : TreeLeaf ks → Equiv.Perm (Fin k₁)) (t : GateType),
      A (t.1, fun p => t.2 (p.1, (τ p.1).symm p.2)) = A t := by
    intro τ ⟨R, w⟩
    let π := wreathPerm (1 : Equiv.Perm (TreeLeaf ks)) τ
    have hπ : π ∈ TreeAut (k₁ :: ks) := basePerm_mem_treeAut τ
    obtain ⟨σ, hσ⟩ := hsym π hπ
    have hσ_cg : ∀ u : C.Gate, u ∈ constGates ↔ σ u ∈ constGates := by
      intro u
      simp only [constGates, Finset.mem_filter, Finset.mem_univ, true_and, isInternal]
      rw [hσ.not_input_iff u, hσ.gateDepth_eq u]
    have hσ_L1 : ∀ g : C.Gate, g ∈ L1 ↔ σ g ∈ L1 := by
      intro g
      simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and, isInternal]
      rw [hσ.not_input_iff g, hσ.gateDepth_eq g]
    have hσ_offset : ∀ g : C.Gate, constOffset (σ g) = constOffset g := by
      intro g
      dsimp [constOffset]
      symm
      refine Finset.sum_bij (fun u _ => σ u) ?_ ?_ ?_ ?_
      · intro u hu; exact (hσ_cg u).mp hu
      · intro u₁ _ u₂ _ h; exact σ.injective h
      · intro u' hu'
        refine ⟨σ.symm u', ?_, σ.apply_symm_apply u'⟩
        apply (hσ_cg (σ.symm u')).mpr
        simpa using hu'
      · intro u hu
        have hu_int : ∀ i, C.inputGate i ≠ u := (Finset.mem_filter.mp hu).2.1
        rw [hσ.map_wire u g, hσ.map_accept u hu_int]
    have hσ_type : ∀ g ∈ L1,
        effType (σ g) = (effAccept g, fun p => effWeight g (p.1, (τ p.1).symm p.2)) := by
      intro g hg
      have hg_int : ∀ i, C.inputGate i ≠ g := (Finset.mem_filter.mp hg).2.1
      apply Prod.ext
      · ext r
        dsimp only [effType, effAccept]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hσ_offset g, hσ.map_accept g hg_int]
      · ext ⟨u, v⟩
        dsimp only [effType, effWeight]
        have hmap_in : C.inputGate (u, v) = σ (C.inputGate (u, (τ u).symm v)) := by
          rw [hσ.map_input]
          simp [π]
        rw [hmap_in, hσ.map_wire]
    dsimp [A]
    symm
    refine Finset.sum_bij (fun g _ => σ g) ?_ ?_ ?_ ?_
    · intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgL1, hgt⟩
      rw [Finset.mem_filter]
      refine ⟨(hσ_L1 g).mp hgL1, ?_⟩
      rw [hσ_type g hgL1]
      have h1 : effAccept g = R := congrArg Prod.fst hgt
      have h2 : effWeight g = w := congrArg Prod.snd hgt
      simp [h1, h2]
    · intro g₁ _ g₂ _ h; exact σ.injective h
    · intro g' hg'
      rcases Finset.mem_filter.mp hg' with ⟨hg'L1, hg't⟩
      have hgL1 : σ.symm g' ∈ L1 := by
        apply (hσ_L1 (σ.symm g')).mpr
        simpa using hg'L1
      refine ⟨σ.symm g', ?_, σ.apply_symm_apply g'⟩
      rw [Finset.mem_filter]
      refine ⟨hgL1, ?_⟩
      have htp := hσ_type (σ.symm g') hgL1
      rw [σ.apply_symm_apply] at htp
      rw [htp] at hg't
      have h1 : effAccept (σ.symm g') = R := congrArg Prod.fst hg't
      have h2 : (fun p : TreeLeaf ks × Fin k₁ =>
          effWeight (σ.symm g') (p.1, (τ p.1).symm p.2)) =
          (fun p => w (p.1, (τ p.1).symm p.2)) := congrArg Prod.snd hg't
      apply Prod.ext h1
      ext ⟨u, v⟩
      have := congrFun h2 (u, τ u v)
      simpa using this
    · intro g _
      conv_rhs => rw [← hσ.map_root]
      exact congrArg Nat.cast (hσ.map_wire g C.root).symm
  -- Express `rootSum C (embedPeriod k₁ P₁ z)` as `constRoot + ∑ t : GateType, A t * ...`
  let embP (z : TreeLeaf ks → Bool) : TreeLeaf (k₁ :: ks) → Bool :=
    fun p => if z p.1 then true else decide (p.2.val < k₁ - P₁)
  have hrootSum_embP : ∃ c_root0 : ZMod m, ∀ z : TreeLeaf ks → Bool,
      rootSum C (embP z) = c_root0 +
        ∑ t : GateType, A t *
          boolToZMod m (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t.1)) := by
    -- Direct input-to-root wire weight is uniform by `treeAut_transitive`
    have hex_leaf : Nonempty (TreeLeaf (k₁ :: ks)) :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_two hcard_ge2)
    let i₀ : TreeLeaf (k₁ :: ks) := Classical.arbitrary _
    let w_in0 : ℕ := C.wire (C.inputGate i₀) C.root
    have hw_in_eq : ∀ i : TreeLeaf (k₁ :: ks), C.wire (C.inputGate i) C.root = w_in0 := by
      intro i
      obtain ⟨π, hπ, hπi⟩ := treeAut_transitive (k₁ :: ks) i i₀
      obtain ⟨σ, hσ⟩ := hsym π hπ
      calc
        C.wire (C.inputGate i) C.root = C.wire (σ (C.inputGate i)) (σ C.root) :=
          (hσ.map_wire _ _).symm
        _ = C.wire (C.inputGate i₀) C.root := by
          rw [hσ.map_input i, hπi, hσ.map_root]
    let c_in : ZMod m := (w_in0 : ZMod m) * ((ks.prod * k₁ : ℕ) : ZMod m)
    let c_cg : ZMod m := constOffset C.root
    refine ⟨c_in + c_cg, fun z => ?_⟩
    unfold rootSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : C.Gate => ∃ i, C.inputGate i = h)]
    have hin_part :
        (∑ h ∈ Finset.univ.filter (fun h : C.Gate => ∃ i, C.inputGate i = h),
          (C.wire h C.root : ZMod m) * boolToZMod m (C.evalGate h (embP z))) = c_in := by
      have hbij_in :
          (∑ h ∈ Finset.univ.filter (fun h : C.Gate => ∃ i, C.inputGate i = h),
            (C.wire h C.root : ZMod m) * boolToZMod m (C.evalGate h (embP z))) =
          ∑ i : TreeLeaf (k₁ :: ks), (w_in0 : ZMod m) * boolToZMod m (embP z i) := by
        symm
        refine Finset.sum_bij (fun i _ => C.inputGate i) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
        · intro i₁ _ i₂ _ h; exact C.inputGate.injective h
        · intro h hh
          obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hh).2
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro i _
          rw [hw_in_eq i, C.evalGate_inputGate]
      rw [hbij_in, ← Finset.mul_sum]
      dsimp [c_in]
      congr 1
      -- Sum over `TreeLeaf ks × Fin k₁`
      rw [Fintype.sum_prod_type]
      have hblock_sum : ∀ u : TreeLeaf ks,
          (∑ v : Fin k₁, boolToZMod m (embP z (u, v))) = (k₁ : ZMod m) := by
        intro u
        cases hzu : z u
        · have h1 : (∑ v : Fin k₁, boolToZMod m (embP z (u, v))) =
              ((initFinSet k₁ (k₁ - P₁)).card : ZMod m) := by
            dsimp [embP]
            simp only [hzu, Bool.false_eq_true, ↓reduceIte]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin k₁ => v.val < k₁ - P₁)]
            have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin k₁ => ¬ v.val < k₁ - P₁),
                boolToZMod m (decide (v.val < k₁ - P₁)) = 0 := by
              refine Finset.sum_eq_zero fun v hv => ?_
              have hnot := (Finset.mem_filter.mp hv).2
              simp [boolToZMod, hnot]
            rw [h0, add_zero]
            have hones :
                (∑ v ∈ Finset.univ.filter (fun v : Fin k₁ => v.val < k₁ - P₁),
                  boolToZMod m (decide (v.val < k₁ - P₁))) =
                ∑ _v ∈ initFinSet k₁ (k₁ - P₁), (1 : ZMod m) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              have hlt := (Finset.mem_filter.mp hv).2
              simp [boolToZMod, hlt]
            rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1, card_initFinSet (Nat.sub_le k₁ P₁)]
          have hadd : ((k₁ - P₁ + P₁ : ℕ) : ZMod m) = (k₁ : ZMod m) := by
            rw [Nat.sub_add_cancel hper₁]
          rw [Nat.cast_add, cast_binomialModPeriod, add_zero] at hadd
          exact hadd
        · dsimp [embP]
          simp [hzu, boolToZMod]
      simp_rw [hblock_sum]
      rw [Finset.sum_const, Finset.card_univ, card_treeLeaf, nsmul_eq_mul, Nat.cast_mul]
    rw [hin_part]
    -- Split non-input gates into `constGates ∪ L1` (all other internal gates have `gateDepth ≥ 2`, hence `wire h root = 0`)
    have hint_part :
        (∑ h ∈ Finset.univ.filter (fun h : C.Gate => ¬ ∃ i, C.inputGate i = h),
          (C.wire h C.root : ZMod m) * boolToZMod m (C.evalGate h (embP z))) =
        c_cg + ∑ h ∈ L1, (C.wire h C.root : ZMod m) * boolToZMod m (C.evalGate h (embP z)) := by
      have hdisj_cL1 : Disjoint constGates L1 := by
        rw [Finset.disjoint_left]
        intro h hc hl
        have h0 := (Finset.mem_filter.mp hc).2.2
        have h1 := (Finset.mem_filter.mp hl).2.2
        omega
      have hsub_u : constGates ∪ L1 ⊆ Finset.univ.filter (fun h : C.Gate => ¬ ∃ i, C.inputGate i = h) := by
        intro h hh
        rw [Finset.mem_union] at hh
        rcases hh with hh | hh <;>
        · rcases Finset.mem_filter.mp hh with ⟨_, hint, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, hi⟩ => hint i hi⟩
      rw [← Finset.sum_subset hsub_u]
      · rw [Finset.sum_union hdisj_cL1]
        congr 1
        dsimp [c_cg, constOffset]
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [hconst_eval h hh (embP z)]
      · intro h hh hnot_u
        have hint : isInternal h := fun i hi => (Finset.mem_filter.mp hh).2 ⟨i, hi⟩
        have hw0 : C.wire h C.root = 0 := by
          by_contra hne
          have hle2 : C.gateDepth h + 1 ≤ 2 :=
            le_trans (C.gateDepth_add_one_le (Nat.pos_of_ne_zero hne)) hdepth
          have h01 : C.gateDepth h = 0 ∨ C.gateDepth h = 1 := by omega
          rcases h01 with hd0 | hd1
          · exact hnot_u (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint, hd0⟩))
          · exact hnot_u (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint, hd1⟩))
        simp [hw0]
    rw [hint_part, add_assoc]
    congr 2
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := effType) (t := (Finset.univ : Finset GateType)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rcases Finset.mem_filter.mp hh with ⟨hhL1, hht⟩
    have hht1 : effAccept h = t.1 := congrArg Prod.fst hht
    have hht2 : effWeight h = t.2 := congrArg Prod.snd hht
    rw [hL1_eval h hhL1 (embP z), hht1, hht2]
  obtain ⟨c_root0, hroot_eq⟩ := hrootSum_embP
  -- Partition `GateType` into `BaseAut`-orbits indexed by `baseSig`
  let BaseSig := Finset (ZMod m) × (TreeLeaf ks → ZMod m → Fin (k₁ + 1))
  let baseSig (t : GateType) : BaseSig :=
    (t.1, fun u c => ⟨colorFreq (fun v => t.2 (u, v)) c,
      Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩)
  have hmem_baseFiber_iff : ∀ (t₀ t : GateType),
      baseSig t = baseSig t₀ ↔
        t.1 = t₀.1 ∧ ∀ u : TreeLeaf ks, (fun v => t.2 (u, v)) ∈ blockPermOrbit (fun v => t₀.2 (u, v)) := by
    intro ⟨R₀, w₀⟩ ⟨R, w⟩
    dsimp only [baseSig]
    rw [Prod.mk.injEq]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hsig u
      rw [mem_blockPermOrbit_iff]
      intro c
      have := congrFun (congrFun hsig u) c
      exact congrArg Fin.val this
    · intro horb
      ext u c
      exact ((mem_blockPermOrbit_iff _ _).mp (horb u) c)
  have hA_eq_of_baseSig : ∀ {t₀ t : GateType}, baseSig t = baseSig t₀ → A t = A t₀ := by
    intro ⟨R₀, w₀⟩ ⟨R, w⟩ hsig
    rcases (hmem_baseFiber_iff (R₀, w₀) (R, w)).mp hsig with ⟨hR, horb⟩
    choose τ hτ using fun u => Finset.mem_image.mp (horb u)
    have hweq : w = fun p : TreeLeaf ks × Fin k₁ => w₀ (p.1, (τ p.1).symm p.2) := by
      ext ⟨u, v⟩
      exact (congrFun (hτ u).2 v).symm
    dsimp only at hR
    rw [hR, hweq]
    exact hA_base_inv τ (R₀, w₀)
  -- Define heavy blocks of a weight vector `w`
  let heavyBlocks (w : TreeLeaf (k₁ :: ks) → ZMod m) : Finset (TreeLeaf ks) :=
    Finset.univ.filter fun u => ∀ c : ZMod m, colorFreq (fun v => w (u, v)) c ≤ k₁ - (s₁ + 1)
  set M := (ss.map (· + 1)).prod
  have hM_pos : 0 < M := by
    dsimp [M]
    clear * -
    induction ss with
    | nil => decide
    | cons s ss ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (Nat.succ_pos s) ih
  -- If no `t ∈ Active` has `M ≤ (heavyBlocks t.2).card`, `rootSum C ∘ embP` has multilinear degree `≤ M - 1`
  by_cases hex_heavy : ∃ t ∈ Active, M ≤ (heavyBlocks t.2).card
  · obtain ⟨tStar, htStar_act, hM_le_heavy⟩ := hex_heavy
    have hA_ne : A tStar ≠ 0 := (Finset.mem_filter.mp htStar_act).2
    let FiberStar : Finset GateType := Finset.univ.filter fun t => baseSig t = baseSig tStar
    have hFiber_sub : FiberStar ⊆ Active := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hA_eq_of_baseSig ht.2]
      exact hA_ne
    have hFiber_card :
        FiberStar.card = ∏ u : TreeLeaf ks, (blockPermOrbit (fun v => tStar.2 (u, v))).card := by
      let Ω (u : TreeLeaf ks) := { w_u : Fin k₁ → ZMod m // w_u ∈ blockPermOrbit (fun v => tStar.2 (u, v)) }
      have hpi_card : Fintype.card ((u : TreeLeaf ks) → Ω u) =
          ∏ u : TreeLeaf ks, (blockPermOrbit (fun v => tStar.2 (u, v))).card := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun u _ => Fintype.card_coe _
      rw [← hpi_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun t ht u => ⟨fun v => t.2 (u, v),
          ((hmem_baseFiber_iff tStar t).mp (Finset.mem_filter.mp ht).2).2 u⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨R₁, w₁⟩ ht₁ ⟨R₂, w₂⟩ ht₂ heq
        have hR₁ : R₁ = tStar.1 := ((hmem_baseFiber_iff tStar (R₁, w₁)).mp (Finset.mem_filter.mp ht₁).2).1
        have hR₂ : R₂ = tStar.1 := ((hmem_baseFiber_iff tStar (R₂, w₂)).mp (Finset.mem_filter.mp ht₂).2).1
        apply Prod.ext (hR₁.trans hR₂.symm)
        ext ⟨u, v⟩
        have hu := congrArg (fun f => (f u).1) heq
        exact congrFun hu v
      · intro f _
        let t : GateType := (tStar.1, fun p => (f p.1).1 p.2)
        refine ⟨t, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hmem_baseFiber_iff tStar t).mpr ⟨rfl, fun u => (f u).2⟩⟩
        · ext u : 1
          exact Subtype.ext rfl
    have hprod_ge :
        (k₁.choose (s₁ + 1)) ^ M ≤
          ∏ u : TreeLeaf ks, (blockPermOrbit (fun v => tStar.2 (u, v))).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun u : TreeLeaf ks => ∀ c : ZMod m, colorFreq (fun v => tStar.2 (u, v)) c ≤ k₁ - (s₁ + 1))]
      have hlight_pos :
          1 ≤ ∏ u ∈ Finset.univ.filter
            (fun u : TreeLeaf ks => ¬ ∀ c : ZMod m, colorFreq (fun v => tStar.2 (u, v)) c ≤ k₁ - (s₁ + 1)),
            (blockPermOrbit (fun v => tStar.2 (u, v))).card := by
        refine Finset.prod_pos fun u _ => Finset.card_pos.mpr ?_
        exact ⟨fun v => tStar.2 (u, v), Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩
      have hheavy_ge :
          (k₁.choose (s₁ + 1)) ^ (heavyBlocks tStar.2).card ≤
            ∏ u ∈ heavyBlocks tStar.2, (blockPermOrbit (fun v => tStar.2 (u, v))).card := by
        calc
          (k₁.choose (s₁ + 1)) ^ (heavyBlocks tStar.2).card =
              ∏ _u ∈ heavyBlocks tStar.2, k₁.choose (s₁ + 1) := by simp
          _ ≤ ∏ u ∈ heavyBlocks tStar.2, (blockPermOrbit (fun v => tStar.2 (u, v))).card := by
            refine Finset.prod_le_prod fun u hu => ?_
            exact card_blockPermOrbit_ge_choose (by omega) h2s _ (Finset.mem_filter.mp hu).2
      have hbase_pos : 0 < k₁.choose (s₁ + 1) := Nat.choose_pos (by omega)
      calc
        (k₁.choose (s₁ + 1)) ^ M ≤ (k₁.choose (s₁ + 1)) ^ (heavyBlocks tStar.2).card :=
          Nat.pow_le_pow_right hbase_pos hM_le_heavy
        _ ≤ (∏ u ∈ heavyBlocks tStar.2, (blockPermOrbit (fun v => tStar.2 (u, v))).card) * 1 := by
          rw [mul_one]; exact hheavy_ge
        _ ≤ _ := Nat.mul_le_mul_left _ hlight_pos
    exact le_trans hprod_ge (by rw [← hFiber_card]; exact le_trans (Finset.card_le_card hFiber_sub) hActive_le_gates)
  · exfalso
    -- Every active `t` has `(heavyBlocks t.2).card ≤ M - 1`; prove `HasMultilinearDegreeLe m (M - 1) (rootSum C ∘ embP)`
    let g_root : (TreeLeaf ks → Bool) → ZMod m := fun z => rootSum C (embP z)
    have hg_inv : IsBoolInvariant (TreeAut ks) g_root := by
      intro ρ hρ z
      dsimp [g_root]
      have hlift : wreathPerm ρ (fun _ => (1 : Equiv.Perm (Fin k₁))) ∈ TreeAut (k₁ :: ks) :=
        liftPerm_mem_treeAut hρ
      have hcomp_eq : embP (fun u => z (ρ u)) = fun p => embP z (wreathPerm ρ (fun _ => 1) p) := by
        ext ⟨u, v⟩; rfl
      rw [hcomp_eq]
      exact rootSum_isBoolInvariant C hsym _ hlift (embP z)
    have hg_rep : WeaklyRepresents m g_root boolAnd := by
      have hrep_full := rootSum_weaklyRepresents_boolAnd hcard_ge2 C hcomp
      intro z₁ z₂ hz
      apply hrep_full
      change boolAnd (embedPeriod k₁ P₁ z₁) ≠ boolAnd (embedPeriod k₁ P₁ z₂)
      rwa [boolAnd_embedPeriod hP₁_pos hper₁, boolAnd_embedPeriod hP₁_pos hper₁]
    -- Group `∑ t : GateType, A t * ...` by `sig : BaseSig`
    have hg_deg : HasMultilinearDegreeLe m (M - 1) g_root := by
      have hgev : ∀ z : TreeLeaf ks → Bool,
          g_root z = c_root0 +
            ∑ sig : BaseSig,
              ∑ t ∈ Finset.univ.filter (fun t : GateType => baseSig t = sig),
                A t * boolToZMod m
                  (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t.1)) := by
        intro z
        dsimp [g_root]
        rw [hroot_eq z]
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := baseSig) (t := (Finset.univ : Finset BaseSig)) (fun _ _ => Finset.mem_univ _)]
      suffices hfib_deg : ∀ sig : BaseSig,
          HasMultilinearDegreeLe m (M - 1)
            (fun z : TreeLeaf ks → Bool =>
              ∑ t ∈ Finset.univ.filter (fun t : GateType => baseSig t = sig),
                A t * boolToZMod m
                  (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t.1))) by
        have hsum := hasMultilinearDegreeLe_add
          (hasMultilinearDegreeLe_const m (M - 1) c_root0)
          (hasMultilinearDegreeLe_sum Finset.univ _ fun sig _ => hfib_deg sig)
        obtain ⟨c', hc'_deg, hc'_ev⟩ := hsum
        exact ⟨c', hc'_deg, fun z => (hgev z).trans (hc'_ev z)⟩
      intro sig
      by_cases hne_act : ∃ t₀ ∈ Finset.univ.filter (fun t : GateType => baseSig t = sig), A t₀ ≠ 0
      · obtain ⟨t₀, ht₀_fib, hAt₀_ne⟩ := hne_act
        have hsig₀ : baseSig t₀ = sig := (Finset.mem_filter.mp ht₀_fib).2
        have ht₀_act : t₀ ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAt₀_ne⟩
        have hheavy_lt : (heavyBlocks t₀.2).card < M := by
          by_contra hge
          exact hex_heavy ⟨t₀, ht₀_act, le_of_not_gt hge⟩
        have hheavy_le : (heavyBlocks t₀.2).card ≤ M - 1 := by omega
        -- On `Fiber := {t | baseSig t = sig}`, `A t = A t₀`, and the sum equals
        -- `A t₀ * ∑ r ∈ t₀.1, ∑ c with ∑ u, c u = r, ∏ u, (blockOrbitCount (w₀_u) (c u) (W_u z) : ZMod m)`
        have hconv : ∀ z : TreeLeaf ks → Bool,
            (∑ t ∈ Finset.univ.filter (fun t : GateType => baseSig t = sig),
              A t * boolToZMod m
                (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t.1))) =
            A t₀ *
              ∑ c ∈ Finset.univ.filter (fun c : TreeLeaf ks → ZMod m => (∑ u, c u) ∈ t₀.1),
                ∏ u : TreeLeaf ks,
                  (blockOrbitCount (fun v => t₀.2 (u, v)) (c u)
                    (if z u then k₁ else k₁ - P₁) : ZMod m) := by
          intro z
          have hpull :
              (∑ t ∈ Finset.univ.filter (fun t : GateType => baseSig t = sig),
                A t * boolToZMod m
                  (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t.1))) =
              A t₀ *
                ∑ t ∈ Finset.univ.filter (fun t : GateType => baseSig t = baseSig t₀),
                  boolToZMod m
                    (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1)) := by
            rw [← hsig₀, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hbs : baseSig t = baseSig t₀ := (Finset.mem_filter.mp ht).2
            rw [hA_eq_of_baseSig hbs, ((hmem_baseFiber_iff t₀ t).mp hbs).1]
          rw [hpull]
          congr 1
          -- Evaluate the indicator sum as `(filtered cardinality : ZMod m)` and partition by per-block sums `c : TreeLeaf ks → ZMod m`
          let Fiber₀ := Finset.univ.filter (fun t : GateType => baseSig t = baseSig t₀)
          have hind_card :
              (∑ t ∈ Fiber₀,
                boolToZMod m
                  (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1))) =
              ((Fiber₀.filter fun t =>
                (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1).card : ZMod m) := by
            rw [← Finset.sum_filter_add_sum_filter_not Fiber₀
              (fun t => (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1)]
            have h0 : ∑ t ∈ Fiber₀.filter (fun t =>
                ¬ (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1),
                boolToZMod m (decide ((∑ i, t.2 i * boolToZMod m (embP z i)) ∈ t₀.1)) = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              have hnot := (Finset.mem_filter.mp ht).2
              rw [decide_eq_false hnot]
              rfl
            rw [h0, add_zero]
            have h1 :
                (∑ t ∈ Fiber₀.filter (fun t =>
                  (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1),
                  boolToZMod m (decide ((∑ i, t.2 i * boolToZMod m (embP z i)) ∈ t₀.1))) =
                ∑ _t ∈ Fiber₀.filter (fun t =>
                  (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1), (1 : ZMod m) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hmem := (Finset.mem_filter.mp ht).2
              rw [decide_eq_true hmem]
              rfl
            rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hind_card]
          let bSum (t : GateType) (u : TreeLeaf ks) : ZMod m :=
            ∑ v : Fin k₁, t.2 (u, v) * boolToZMod m (embP z (u, v))
          have htot_bSum : ∀ t : GateType,
              (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) =
              ∑ u : TreeLeaf ks, bSum t u := by
            intro t
            exact Fintype.sum_prod_type _
          let ValidC := Finset.univ.filter (fun c : TreeLeaf ks → ZMod m => (∑ u, c u) ∈ t₀.1)
          have hpart_c :
              (Fiber₀.filter fun t =>
                (∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t₀.1).card =
              ∑ c ∈ ValidC, (Fiber₀.filter fun t => bSum t = c).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext t
              simp only [Finset.mem_filter, Finset.mem_biUnion, ValidC, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨htF, hmem⟩
                rw [htot_bSum t] at hmem
                exact ⟨bSum t, hmem, htF, rfl⟩
              · rintro ⟨c, hc, htF, rfl⟩
                rw [htot_bSum t]
                exact ⟨htF, hc⟩
            · intro c₁ _ c₂ _ hne
              change Disjoint (Fiber₀.filter fun t => bSum t = c₁)
                (Fiber₀.filter fun t => bSum t = c₂)
              rw [Finset.disjoint_left]
              intro t ht₁ ht₂
              exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
          rw [hpart_c, Nat.cast_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Nat.cast_prod]
          congr 1
          -- Bijection from `{ t ∈ Fiber₀ | bSum t = c }` to `(u : TreeLeaf ks) → BlockMatch u`
          let Wz (u : TreeLeaf ks) : ℕ := if z u then k₁ else k₁ - P₁
          have hemb_Wz : ∀ (u : TreeLeaf ks) (v : Fin k₁),
              embP z (u, v) = decide (v.val < Wz u) := by
            intro u v
            dsimp only [embP, Wz]
            by_cases hzu : z u = true
            · simp [hzu, v.isLt]
            · simp [hzu]
          let BlockMatch (u : TreeLeaf ks) :=
            { w_u : Fin k₁ → ZMod m //
              w_u ∈ (blockPermOrbit (fun v => t₀.2 (u, v))).filter fun w' =>
                (∑ v : Fin k₁, w' v * boolToZMod m (decide (v.val < Wz u))) = c u }
          have hbm_card : Fintype.card ((u : TreeLeaf ks) → BlockMatch u) =
              ∏ u : TreeLeaf ks,
                blockOrbitCount (fun v => t₀.2 (u, v)) (c u) (Wz u) := by
            rw [Fintype.card_pi]
            refine Finset.prod_congr rfl fun u _ => ?_
            unfold blockOrbitCount
            convert Fintype.card_coe _
          rw [← hbm_card, ← Finset.card_univ]
          refine Finset.card_bij
            (fun t ht u => ⟨fun v => t.2 (u, v), by
              rcases Finset.mem_filter.mp ht with ⟨htF, hbc⟩
              have horb := ((hmem_baseFiber_iff t₀ t).mp (Finset.mem_filter.mp htF).2).2 u
              rw [Finset.mem_filter]
              refine ⟨horb, ?_⟩
              have hcu := (congrFun hbc u).symm
              rw [hcu]
              dsimp [bSum]
              refine Finset.sum_congr rfl fun v _ => by rw [hemb_Wz u v]⟩)
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ⟨R₁, w₁⟩ ht₁ ⟨R₂, w₂⟩ ht₂ heq
            have hR₁ : R₁ = t₀.1 :=
              ((hmem_baseFiber_iff t₀ (R₁, w₁)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2).1
            have hR₂ : R₂ = t₀.1 :=
              ((hmem_baseFiber_iff t₀ (R₂, w₂)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2).1
            apply Prod.ext (hR₁.trans hR₂.symm)
            ext ⟨u, v⟩
            exact congrFun (congrArg (fun f => (f u).1) heq) v
          · intro f _
            let t : GateType := (t₀.1, fun p => (f p.1).1 p.2)
            refine ⟨t, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, (hmem_baseFiber_iff t₀ t).mpr ⟨rfl, fun u =>
                  (Finset.mem_filter.mp (f u).2).1⟩⟩
              · ext u
                have hcu := (Finset.mem_filter.mp (f u).2).2
                rw [← hcu]
                dsimp [bSum, t]
                refine Finset.sum_congr rfl fun v _ => by rw [hemb_Wz u v]
            · ext u : 1
              exact Subtype.ext rfl
        suffices hrhs_deg :
            HasMultilinearDegreeLe m (M - 1)
              (fun z : TreeLeaf ks → Bool =>
                A t₀ *
                  ∑ c ∈ Finset.univ.filter (fun c : TreeLeaf ks → ZMod m => (∑ u, c u) ∈ t₀.1),
                    ∏ u : TreeLeaf ks,
                      (blockOrbitCount (fun v => t₀.2 (u, v)) (c u)
                        (if z u then k₁ else k₁ - P₁) : ZMod m)) by
          obtain ⟨c', hc'_deg, hc'_ev⟩ := hrhs_deg
          exact ⟨c', hc'_deg, fun z => (hconv z).trans (hc'_ev z)⟩
        refine hasMultilinearDegreeLe_smul (A t₀) ?_
        refine hasMultilinearDegreeLe_sum _ _ fun c _ => ?_
        have hsplit_prod :
            (fun z : TreeLeaf ks → Bool =>
              ∏ u : TreeLeaf ks,
                (blockOrbitCount (fun v => t₀.2 (u, v)) (c u)
                  (if z u then k₁ else k₁ - P₁) : ZMod m)) =
            (fun z : TreeLeaf ks → Bool =>
              (∏ u ∈ Finset.univ.filter (fun u =>
                  ¬ ∀ r : ZMod m, colorFreq (fun v => t₀.2 (u, v)) r ≤ k₁ - (s₁ + 1)),
                (blockOrbitCount (fun v => t₀.2 (u, v)) (c u) k₁ : ZMod m)) *
              ∏ u ∈ heavyBlocks t₀.2,
                (blockOrbitCount (fun v => t₀.2 (u, v)) (c u)
                  (if z u then k₁ else k₁ - P₁) : ZMod m)) := by
          ext z
          rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun u : TreeLeaf ks => ∀ r : ZMod m, colorFreq (fun v => t₀.2 (u, v)) r ≤ k₁ - (s₁ + 1))]
          congr 1
          refine Finset.prod_congr rfl fun u hu => ?_
          have hnot_all := (Finset.mem_filter.mp hu).2
          have hex_maj : ∃ c_maj : ZMod m, k₁ - colorFreq (fun v => t₀.2 (u, v)) c_maj ≤ s₁ := by
            by_contra hno
            apply hnot_all
            intro r
            by_contra hgt
            exact hno ⟨r, by omega⟩
          obtain ⟨c_maj, hmaj_le⟩ := hex_maj
          cases z u
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact blockOrbitCount_period hm hper₁ _ c_maj hmaj_le (c u)
          · simp
        rw [hsplit_prod]
        exact hasMultilinearDegreeLe_smul _
          (hasMultilinearDegreeLe_prod_coords m (heavyBlocks t₀.2) hheavy_le
            (fun u b => (blockOrbitCount (fun v => t₀.2 (u, v)) (c u)
              (if b then k₁ else k₁ - P₁) : ZMod m)))
      · -- Every `t` in this `sig` fiber has `A t = 0`, so the fiber sum is identically `0`
        have hzero_fib :
            (fun z : TreeLeaf ks → Bool =>
              ∑ t ∈ Finset.univ.filter (fun t : GateType => baseSig t = sig),
                A t * boolToZMod m
                  (decide ((∑ i : TreeLeaf (k₁ :: ks), t.2 i * boolToZMod m (embP z i)) ∈ t.1))) =
            fun _ => 0 := by
          ext z
          refine Finset.sum_eq_zero fun t ht => ?_
          have hAt0 : A t = 0 := by
            by_contra hne
            exact hne_act ⟨t, ht, hne⟩
          simp [hAt0]
        rw [hzero_fib]
        exact hasMultilinearDegreeLe_const m (M - 1) 0
    have hdeg_ge := nested_symmetric_multilinear_degree_lower hm ks ss (M - 1) g_root
      hlen hper hg_inv hg_rep hg_deg
    change M ≤ M - 1 at hdeg_ge
    omega

/-! ### Block 4: Equivariant reduction for `boolOr` -/

@[reducible] private noncomputable def negateModCircuit {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} [NeZero m] (C : ModCircuit α m) : ModCircuit α m where
  Gate := C.Gate
  inputGate := C.inputGate
  root := C.root
  wire h g :=
    if ∃ i : α, C.inputGate i = h then
      (-(C.wire h g : ZMod m)).val
    else
      C.wire h g
  accept g :=
    let inSum : ZMod m := ∑ i : α, (C.wire (C.inputGate i) g : ZMod m)
    if g = C.root then
      Finset.univ.filter fun s => s + inSum ∉ C.accept g
    else
      Finset.univ.filter fun s => s + inSum ∈ C.accept g
  input_no_in i h := by
    rw [C.input_no_in i h]
    by_cases hh : ∃ j : α, C.inputGate j = h
    · simp [hh]
    · simp [hh]
  level := C.level
  wire_lt_level h g hw := by
    apply C.wire_lt_level h g
    by_cases hh : ∃ j : α, C.inputGate j = h
    · simp only [hh, ↓reduceIte] at hw
      by_contra h0
      have hz : C.wire h g = 0 := by omega
      simp [hz] at hw
    · simpa [hh] using hw

private theorem negateModCircuit_depth_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} [NeZero m] (C : ModCircuit α m) : (negateModCircuit C).depth ≤ C.depth := by
  suffices hle : ∀ g : C.Gate, (negateModCircuit C).gateDepth g ≤ C.gateDepth g from
    hle C.root
  intro g
  induction hn : C.level g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    conv_lhs => rw [ModCircuit.gateDepth]
    apply Finset.sup_le
    rintro ⟨h, hh⟩ _
    have hw' : 0 < (negateModCircuit C).wire h g := (Finset.mem_filter.mp hh).2
    have hw : 0 < C.wire h g := by
      dsimp [negateModCircuit] at hw'
      by_cases hi : ∃ j : α, C.inputGate j = h
      · simp only [hi, ↓reduceIte] at hw'
        by_contra h0
        have hz : C.wire h g = 0 := by omega
        simp [hz] at hw'
      · simpa [hi] using hw'
    have hlt : C.level h < n := by rw [← hn]; exact C.wire_lt_level h g hw
    exact le_trans (Nat.add_le_add_right (ih (C.level h) hlt h rfl) 1) (C.gateDepth_add_one_le hw)

private theorem negateModCircuit_isSymmetric {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} [NeZero m] {Γ : Subgroup (Equiv.Perm α)} (C : ModCircuit α m) (hsym : C.IsSymmetric Γ) :
    (negateModCircuit C).IsSymmetric Γ := by
  intro π hπ
  obtain ⟨σ, hσ⟩ := hsym π hπ
  refine ⟨σ, ?_⟩
  have hin_iff : ∀ h : C.Gate, (∃ i : α, C.inputGate i = σ h) ↔ (∃ i : α, C.inputGate i = h) := by
    intro h
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨π.symm i, ?_⟩
      apply σ.injective
      rw [hσ.map_input, Equiv.apply_symm_apply, hi]
    · rintro ⟨i, rfl⟩
      exact ⟨π i, (hσ.map_input i).symm⟩
  have hinSum_eq : ∀ g : C.Gate,
      (∑ i : α, (C.wire (C.inputGate i) (σ g) : ZMod m)) =
      ∑ i : α, (C.wire (C.inputGate i) g : ZMod m) := by
    intro g
    symm
    rw [← Equiv.sum_comp π.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : C.inputGate i = σ (C.inputGate (π.symm i)) := by
      rw [hσ.map_input, Equiv.apply_symm_apply]
    rw [this, hσ.map_wire]
  refine
    { map_input := hσ.map_input
      map_root := hσ.map_root
      map_accept := fun g hg => ?_
      map_wire := fun h g => ?_ }
  · dsimp [negateModCircuit]
    have hroot_iff : (σ g = C.root) ↔ (g = C.root) := by
      constructor
      · intro h; apply σ.injective; rwa [hσ.map_root]
      · intro h; rw [h, hσ.map_root]
    rw [hinSum_eq g]
    by_cases hr : g = C.root
    · have hsr : σ g = C.root := hroot_iff.mpr hr
      rw [hσ.map_accept g hg]
      simp only [hsr, ↓reduceIte]
      simp only [hr, ↓reduceIte]
    · have hsr : σ g ≠ C.root := fun h => hr (hroot_iff.mp h)
      rw [hσ.map_accept g hg]
      simp only [hsr, hr, ↓reduceIte]
  · dsimp [negateModCircuit]
    by_cases hh : ∃ i : α, C.inputGate i = h
    · have hsh : ∃ i : α, C.inputGate i = σ h := (hin_iff h).mpr hh
      simp [hh, hsh, hσ.map_wire h g]
    · have hsh : ¬ ∃ i : α, C.inputGate i = σ h := fun h' => hh ((hin_iff h).mp h')
      simp [hh, hsh, hσ.map_wire h g]

private theorem negateModCircuit_eval {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} [NeZero m] (C : ModCircuit α m)
    (hroot_int : ∀ i : α, C.inputGate i ≠ C.root) (x : α → Bool) :
    (negateModCircuit C).eval x = !(C.eval (fun i => !(x i))) := by
  have hsum_eq : ∀ (g : C.Gate)
      (aih : ∀ h : C.Gate, (∀ i : α, C.inputGate i ≠ h) → 0 < C.wire h g →
        (negateModCircuit C).evalGate h x = C.evalGate h (fun i => !(x i))),
      (∑ h : C.Gate, ((negateModCircuit C).wire h g : ZMod m) *
        (if (negateModCircuit C).evalGate h x then (1 : ZMod m) else 0)) +
      (∑ i : α, (C.wire (C.inputGate i) g : ZMod m)) =
      ∑ h : C.Gate, (C.wire h g : ZMod m) *
        (if C.evalGate h (fun i => !(x i)) then (1 : ZMod m) else 0) := by
    intro g aih
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : C.Gate => ∃ i, C.inputGate i = h)]
    conv_rhs =>
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : C.Gate => ∃ i, C.inputGate i = h)]
    have hint_eq :
        (∑ h ∈ Finset.univ.filter (fun h : C.Gate => ¬ ∃ i, C.inputGate i = h),
          ((negateModCircuit C).wire h g : ZMod m) *
            (if (negateModCircuit C).evalGate h x then (1 : ZMod m) else 0)) =
        ∑ h ∈ Finset.univ.filter (fun h : C.Gate => ¬ ∃ i, C.inputGate i = h),
          (C.wire h g : ZMod m) *
            (if C.evalGate h (fun i => !(x i)) then (1 : ZMod m) else 0) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      have hnot := (Finset.mem_filter.mp hh).2
      have hw_eq : (negateModCircuit C).wire h g = C.wire h g := by
        dsimp [negateModCircuit]; simp [hnot]
      rw [hw_eq]
      by_cases hw0 : C.wire h g = 0
      · simp [hw0]
      · rw [aih h (fun i hi => hnot ⟨i, hi⟩) (Nat.pos_of_ne_zero hw0)]
    rw [hint_eq]
    have hin_L :
        (∑ h ∈ Finset.univ.filter (fun h : C.Gate => ∃ i, C.inputGate i = h),
          ((negateModCircuit C).wire h g : ZMod m) *
            (if (negateModCircuit C).evalGate h x then (1 : ZMod m) else 0)) =
        ∑ i : α, (-(C.wire (C.inputGate i) g : ZMod m)) * (if x i then 1 else 0) := by
      symm
      refine Finset.sum_bij (fun i _ => C.inputGate i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact C.inputGate.injective h
      · intro h hh
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hh).2
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · intro i _
        have hex : ∃ j : α, C.inputGate j = C.inputGate i := ⟨i, rfl⟩
        have hw_val : ((negateModCircuit C).wire (C.inputGate i) g : ZMod m) =
            -(C.wire (C.inputGate i) g : ZMod m) := by
          dsimp [negateModCircuit]
          simp only [hex, ↓reduceIte, ZMod.natCast_zmod_val]
        rw [hw_val]
        have hev : (negateModCircuit C).evalGate (C.inputGate i) x = x i :=
          (negateModCircuit C).evalGate_inputGate i x
        rw [hev]
    have hin_R :
        (∑ h ∈ Finset.univ.filter (fun h : C.Gate => ∃ i, C.inputGate i = h),
          (C.wire h g : ZMod m) *
            (if C.evalGate h (fun i => !(x i)) then (1 : ZMod m) else 0)) =
        ∑ i : α, (C.wire (C.inputGate i) g : ZMod m) * (if !(x i) then 1 else 0) := by
      symm
      refine Finset.sum_bij (fun i _ => C.inputGate i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact C.inputGate.injective h
      · intro h hh
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hh).2
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · intro i _
        rw [C.evalGate_inputGate]
    rw [hin_L, hin_R]
    have hcomb :
        (∑ i : α, (-(C.wire (C.inputGate i) g : ZMod m)) * (if x i then 1 else 0)) +
          (∑ i : α, (C.wire (C.inputGate i) g : ZMod m)) =
        ∑ i : α, (C.wire (C.inputGate i) g : ZMod m) * (if !(x i) then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp
    rw [← hcomb]
    ring
  have hbelow : ∀ g : C.Gate, (∀ i : α, C.inputGate i ≠ g) → C.level g < C.level C.root →
      (negateModCircuit C).evalGate g x = C.evalGate g (fun i => !(x i)) := by
    intro g
    induction hn : C.level g using Nat.strong_induction_on generalizing g with
    | _ n ih =>
      intro hg_int hlt_root
      have hg_ne_root : g ≠ C.root := fun heq => by subst heq; omega
      rw [(negateModCircuit C).evalGate_internal hg_int x, C.evalGate_internal hg_int]
      have heq_sum := hsum_eq g (fun h hh_int hw =>
        ih (C.level h) (by rw [← hn]; exact C.wire_lt_level h g hw) h rfl hh_int
          (lt_trans (C.wire_lt_level h g hw) (by rw [hn]; exact hlt_root)))
      rw [← heq_sum]
      dsimp [negateModCircuit]
      simp [hg_ne_root]
  unfold ModCircuit.eval
  change (negateModCircuit C).evalGate C.root x = !(C.evalGate C.root (fun i => !(x i)))
  rw [(negateModCircuit C).evalGate_internal hroot_int x, C.evalGate_internal hroot_int]
  have heq_root := hsum_eq C.root (fun h hh_int hw =>
    hbelow h hh_int (C.wire_lt_level h C.root hw))
  rw [← heq_root]
  dsimp [negateModCircuit]
  simp

/-- Exponential gate-count lower bound for depth-2 `TreeAut (k₁ :: ks)`-symmetric `MOD_m`-circuits
computing `boolOr` (without assuming circuit rigidity). -/
theorem depth_two_nested_symmetric_mod_or_lower
    {m : ℕ} (hm : 2 ≤ m)
    (k₁ s₁ : ℕ) (ks ss : List ℕ)
    (hlen : ks.length = ss.length)
    (h2s : 2 * (s₁ + 1) ≤ k₁)
    (hper₁ : binomialModPeriod m s₁ ≤ k₁)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (C : ModCircuit (TreeLeaf (k₁ :: ks)) m)
    (hdepth : C.depth ≤ 2)
    (hsym : C.IsSymmetric (TreeAut (k₁ :: ks)))
    (hcomp : C.Computes boolOr) :
    (k₁.choose (s₁ + 1)) ^ (ss.map (· + 1)).prod ≤ C.numGates := by
  have hks_pos : 0 < ks.prod := by
    clear C hdepth hsym hcomp
    induction ks generalizing ss with
    | nil => simp
    | cons k ks ih =>
      cases ss with
      | nil => simp at hlen
      | cons s ss =>
        have hk_pos : 0 < k :=
          lt_of_lt_of_le (binomialModPeriod_pos (by omega) s) (hper (k, s) (by simp))
        simp only [List.prod_cons]
        exact Nat.mul_pos hk_pos (ih ss (Nat.succ.inj hlen) (fun p hp => hper p (by simp [hp])))
  have hcard_ge2 : 2 ≤ Fintype.card (TreeLeaf (k₁ :: ks)) := by
    rw [card_treeLeaf]
    simp only [List.prod_cons]
    have hk₁_ge2 : 2 ≤ k₁ := by omega
    nlinarith
  have hroot_int : ∀ i, C.inputGate i ≠ C.root := by
    intro i heq
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card
      (lt_of_lt_of_le Nat.one_lt_two hcard_ge2) i
    let x : TreeLeaf (k₁ :: ks) → Bool := fun a => decide (a = j)
    have hev : C.eval x = false := by
      unfold ModCircuit.eval
      rw [← heq, C.evalGate_inputGate]
      simp [x, Ne.symm hji]
    have hor : boolOr x = true := by
      unfold boolOr
      rw [decide_eq_true_eq]
      exact ⟨j, by simp [x]⟩
    have h1 := hcomp x
    rw [hev, hor] at h1
    cases h1
  have : NeZero m := ⟨by omega⟩
  let C' := negateModCircuit C
  have hC'_depth : C'.depth ≤ 2 := le_trans (negateModCircuit_depth_le C) hdepth
  have hC'_sym : C'.IsSymmetric (TreeAut (k₁ :: ks)) := negateModCircuit_isSymmetric C hsym
  have hC'_comp : C'.Computes boolAnd := by
    intro x
    rw [negateModCircuit_eval C hroot_int x, hcomp (fun i => !(x i)),
      boolOr_comp_not, Bool.not_not]
  exact depth_two_nested_symmetric_mod_lower hm k₁ s₁ ks ss hlen h2s hper₁ hper
    C' hC'_depth hC'_sym hC'_comp


end TruthMines.Results.NestedSymmetricModularCircuits
