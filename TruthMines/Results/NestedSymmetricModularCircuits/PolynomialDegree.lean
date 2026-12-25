module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find
public import TruthMines.Results.NestedSymmetricModularCircuits.Defs
public import TruthMines.Results.NestedSymmetricModularCircuits.BinomialPeriod

/-!
# Multilinear `ZMod m`-Representation Degree Lower Bounds under Wreath-Product Symmetry

Establishes the inductive multilinear `ZMod m`-representation degree lower bound
`nested_symmetric_multilinear_degree_lower` under `TreeAut ks = Sym_{k₁} ≀ ⋯ ≀ Sym_{k_h}` and the
block-scale selector `optBlockParam`, used in `DepthTwoLower.lean` and `Main.lean`.
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

/-- `f : (α → Bool) → ZMod m` admits a multilinear representation over `ZMod m` of degree
at most `D`. -/
def HasMultilinearDegreeLe {α : Type*} [Fintype α] (m D : ℕ)
    (f : (α → Bool) → ZMod m) : Prop :=
  ∃ c : Finset α → ZMod m,
    (∀ I : Finset α, D < I.card → c I = 0) ∧
    ∀ x : α → Bool, f x = ∑ I : Finset α, c I * ∏ i ∈ I, boolToZMod m (x i)

private def evalML {α : Type*} [Fintype α] (m : ℕ) (c : Finset α → ZMod m)
    (x : α → Bool) : ZMod m :=
  ∑ I : Finset α, c I * ∏ i ∈ I, boolToZMod m (x i)

private def moebiusCoeff {α : Type*} [DecidableEq α] (m : ℕ)
    (f : (α → Bool) → ZMod m) (S : Finset α) : ZMod m :=
  ∑ J ∈ S.powerset, (-1 : ZMod m) ^ (S.card - J.card) * f (fun i => decide (i ∈ J))

private theorem prod_boolToZMod_decide_mem {α : Type*} [DecidableEq α] (m : ℕ)
    (I J : Finset α) :
    (∏ i ∈ I, boolToZMod m (decide (i ∈ J))) = if I ⊆ J then 1 else 0 := by
  by_cases hIJ : I ⊆ J
  · simp only [hIJ, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    have hiJ : i ∈ J := hIJ hi
    simp [boolToZMod, hiJ]
  · simp only [hIJ, ↓reduceIte]
    rw [Finset.not_subset] at hIJ
    obtain ⟨i₀, hi₀I, hi₀J⟩ := hIJ
    refine Finset.prod_eq_zero hi₀I ?_
    simp [boolToZMod, hi₀J]

private theorem evalML_decide_mem {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (c : Finset α → ZMod m) (J : Finset α) :
    evalML m c (fun i => decide (i ∈ J)) = ∑ I ∈ J.powerset, c I := by
  unfold evalML
  simp only [prod_boolToZMod_decide_mem, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext I
  simp [Finset.mem_powerset]

private theorem alternating_sum_powerset {α : Type*} [DecidableEq α] (m : ℕ)
    (T : Finset α) :
    ∑ K ∈ T.powerset, (-1 : ZMod m) ^ (T.card - K.card) = if T = ∅ then 1 else 0 := by
  by_cases hT : T = ∅
  · subst hT
    simp
  · simp only [hT, ↓reduceIte]
    obtain ⟨a, haT⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    rw [← Finset.sum_filter_add_sum_filter_not T.powerset (fun K => a ∈ K)]
    have hbij :
        ∑ K ∈ T.powerset.filter (fun K => a ∈ K), (-1 : ZMod m) ^ (T.card - K.card) =
          - ∑ L ∈ T.powerset.filter (fun K => a ∉ K), (-1 : ZMod m) ^ (T.card - L.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun K _ => K.erase a) ?_ ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
        exact ⟨Finset.Subset.trans (Finset.erase_subset a K) hK.1, Finset.notMem_erase a K⟩
      · intro K₁ hK₁ K₂ hK₂ heq
        rw [Finset.mem_filter] at hK₁ hK₂
        rw [← Finset.insert_erase hK₁.2, heq, Finset.insert_erase hK₂.2]
      · intro L hL
        rw [Finset.mem_filter, Finset.mem_powerset] at hL
        refine ⟨insert a L, ?_, Finset.erase_insert hL.2⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨haT, hL.1⟩, Finset.mem_insert_self a L⟩
      · intro K hK
        rw [Finset.mem_filter, Finset.mem_powerset] at hK
        have hcardK : K.card ≤ T.card := Finset.card_le_card hK.1
        have hcardpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨a, hK.2⟩
        have herase : (K.erase a).card = K.card - 1 := Finset.card_erase_of_mem hK.2
        have hsub : T.card - (K.erase a).card = (T.card - K.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
    rw [hbij, neg_add_cancel]

private theorem moebiusCoeff_evalML {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (c : Finset α → ZMod m) (S : Finset α) :
    moebiusCoeff m (evalML m c) S = c S := by
  unfold moebiusCoeff
  simp only [evalML_decide_mem, Finset.mul_sum]
  have hswap :
      ∑ J ∈ S.powerset, ∑ I ∈ J.powerset, (-1 : ZMod m) ^ (S.card - J.card) * c I =
        ∑ I ∈ S.powerset, c I *
          ∑ K ∈ (S \ I).powerset, (-1 : ZMod m) ^ ((S \ I).card - K.card) := by
    rw [Finset.sum_sigma']
    conv_rhs =>
      enter [2, I]
      rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨J, I⟩ hp
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.Subset.trans hp.2 hp.1, Finset.sdiff_subset_sdiff hp.1 (Finset.Subset.refl I)⟩
    · rintro ⟨J₁, I₁⟩ hp₁ ⟨J₂, I₂⟩ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      have hI : I₁ = I₂ := congrArg Sigma.fst heq
      subst hI
      have hdiff : J₁ \ I₁ = J₂ \ I₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hJ : J₁ = J₂ := by
        rw [← Finset.union_sdiff_of_subset hp₁.2, ← Finset.union_sdiff_of_subset hp₂.2, hdiff]
      subst hJ
      rfl
    · rintro ⟨I, K⟩ hq
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq
      have hdisj : Disjoint I K := Disjoint.mono_right hq.2 disjoint_sdiff_self_right
      refine ⟨⟨I ∪ K, I⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨Finset.union_subset hq.1 (Finset.Subset.trans hq.2 Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · simp [Finset.union_sdiff_cancel_left hdisj]
    · rintro ⟨J, I⟩ hp
      rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
      have hIS : I.card ≤ S.card := Finset.card_le_card (Finset.Subset.trans hp.2 hp.1)
      have hIJ : I.card ≤ J.card := Finset.card_le_card hp.2
      have hJS : J.card ≤ S.card := Finset.card_le_card hp.1
      have hcsS : (S \ I).card = S.card - I.card :=
        Finset.card_sdiff_of_subset (Finset.Subset.trans hp.2 hp.1)
      have hcsJ : (J \ I).card = J.card - I.card := Finset.card_sdiff_of_subset hp.2
      have hdiff : S.card - J.card = (S \ I).card - (J \ I).card := by omega
      rw [hdiff, mul_comm]
  rw [hswap]
  simp only [alternating_sum_powerset, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hsing : S.powerset.filter (fun I => S \ I = ∅) = {S} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.sdiff_eq_empty_iff_subset,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => ⟨by rw [h], by rw [h]⟩⟩
  rw [hsing, Finset.sum_singleton]

private theorem moebiusCoeff_invariant {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {Γ : Subgroup (Equiv.Perm α)} {f : (α → Bool) → ZMod m}
    (hinv : IsBoolInvariant Γ f) {π : Equiv.Perm α} (hπ : π ∈ Γ) (S : Finset α) :
    moebiusCoeff m f (S.image π) = moebiusCoeff m f S := by
  unfold moebiusCoeff
  have hcardS : (S.image π).card = S.card := Finset.card_image_of_injective S π.injective
  rw [hcardS]
  refine Finset.sum_bij (fun J' _ => J'.image π.symm) ?_ ?_ ?_ ?_
  · intro J' hJ'
    rw [Finset.mem_powerset] at hJ' ⊢
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have hjS := hJ' hj
    rw [Finset.mem_image] at hjS
    obtain ⟨k, hk, rfl⟩ := hjS
    simpa using hk
  · intro J₁ hJ₁ J₂ hJ₂ heq
    have := congrArg (fun T : Finset α => T.image π) heq
    simpa [Finset.image_image] using this
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    refine ⟨J.image π, Finset.mem_powerset.mpr (Finset.image_subset_image hJ), ?_⟩
    ext i
    simp
  · intro J' hJ'
    have hcardJ : (J'.image π.symm).card = J'.card :=
      Finset.card_image_of_injective J' π.symm.injective
    rw [hcardJ]
    congr 1
    have hπ_inv : π⁻¹ ∈ Γ := Γ.inv_mem hπ
    have heval := hinv π⁻¹ hπ_inv (fun i => decide (i ∈ J'.image π.symm))
    rw [← heval]
    congr 1
    ext i
    simp [Equiv.Perm.inv_def]

private theorem exists_invariant_multilinear_rep {α : Type*} [Fintype α] [DecidableEq α]
    {m D : ℕ} {Γ : Subgroup (Equiv.Perm α)} {f : (α → Bool) → ZMod m}
    (hdeg : HasMultilinearDegreeLe m D f) (hinv : IsBoolInvariant Γ f) :
    ∃ c : Finset α → ZMod m,
      (∀ I : Finset α, D < I.card → c I = 0) ∧
      (∀ π ∈ Γ, ∀ I : Finset α, c (I.image π) = c I) ∧
      ∀ x : α → Bool, f x = evalML m c x := by
  obtain ⟨c₀, hc₀_deg, hc₀_eval⟩ := hdeg
  have hfeq : f = evalML m c₀ := funext hc₀_eval
  refine ⟨moebiusCoeff m f, ?_, ?_, ?_⟩
  · intro I hI
    rw [hfeq, moebiusCoeff_evalML]
    exact hc₀_deg I hI
  · intro π hπ I
    exact moebiusCoeff_invariant hinv hπ I
  · intro x
    have hc : moebiusCoeff m f = c₀ := by
      ext S
      rw [hfeq, moebiusCoeff_evalML]
    rw [hc, hc₀_eval x]
    rfl

theorem hasMultilinearDegreeLe_const {α : Type*} [Fintype α] [DecidableEq α]
    (m D : ℕ) (r : ZMod m) :
    HasMultilinearDegreeLe m D (fun _ : α → Bool => r) := by
  refine ⟨fun I => if I = ∅ then r else 0, ?_, ?_⟩
  · intro I hI
    have hne : I ≠ ∅ := by
      intro h0
      rw [h0, Finset.card_empty] at hI
      omega
    simp [hne]
  · intro x
    simp [ite_mul]

theorem hasMultilinearDegreeLe_add {α : Type*} [Fintype α] {m D : ℕ}
    {f g : (α → Bool) → ZMod m}
    (hf : HasMultilinearDegreeLe m D f) (hg : HasMultilinearDegreeLe m D g) :
    HasMultilinearDegreeLe m D (fun x => f x + g x) := by
  obtain ⟨cf, hcf_deg, hcf_ev⟩ := hf
  obtain ⟨cg, hcg_deg, hcg_ev⟩ := hg
  refine ⟨fun I => cf I + cg I, ?_, ?_⟩
  · intro I hI
    dsimp only
    rw [hcf_deg I hI, hcg_deg I hI, add_zero]
  · intro x
    dsimp only
    rw [hcf_ev x, hcg_ev x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => by ring

theorem hasMultilinearDegreeLe_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    {m D : ℕ} (s : Finset ι) (f : ι → (α → Bool) → ZMod m)
    (hf : ∀ i ∈ s, HasMultilinearDegreeLe m D (f i)) :
    HasMultilinearDegreeLe m D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasMultilinearDegreeLe_const (α := α) m D 0
  | @insert a s ha ih =>
    have h1 : HasMultilinearDegreeLe m D (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : HasMultilinearDegreeLe m D (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum := hasMultilinearDegreeLe_add h1 h2
    convert hsum using 1
    ext x
    rw [Finset.sum_insert ha]

theorem hasMultilinearDegreeLe_smul {α : Type*} [Fintype α] {m D : ℕ}
    (r : ZMod m) {f : (α → Bool) → ZMod m} (hf : HasMultilinearDegreeLe m D f) :
    HasMultilinearDegreeLe m D (fun x => r * f x) := by
  obtain ⟨c, hc_deg, hc_ev⟩ := hf
  refine ⟨fun I => r * c I, ?_, ?_⟩
  · intro I hI
    dsimp only
    rw [hc_deg I hI, mul_zero]
  · intro x
    dsimp only
    rw [hc_ev x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => by ring

/-- Any product of functions on coordinates `u ∈ H` has multilinear degree at most `H.card`. -/
theorem hasMultilinearDegreeLe_prod_coords {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) {D : ℕ} (H : Finset α) (hHD : H.card ≤ D)
    (g : α → Bool → ZMod m) :
    HasMultilinearDegreeLe m D (fun z : α → Bool => ∏ u ∈ H, g u (z u)) := by
  have hlin : ∀ (u : α) (b : Bool),
      g u b = g u false + (g u true - g u false) * boolToZMod m b := by
    intro u b
    cases b <;> simp [boolToZMod]
  refine ⟨fun J =>
      if J ⊆ H then
        (∏ u ∈ H \ J, g u false) * ∏ u ∈ J, (g u true - g u false)
      else 0, ?_, ?_⟩
  · intro J hJ
    by_cases hJH : J ⊆ H
    · exfalso
      have := Finset.card_le_card hJH
      omega
    · simp [hJH]
  · intro z
    dsimp only
    have hprod :
        (∏ u ∈ H, g u (z u)) =
          ∏ u ∈ H, (g u false + (g u true - g u false) * boolToZMod m (z u)) :=
      Finset.prod_congr rfl fun u _ => hlin u (z u)
    rw [hprod, Finset.prod_add]
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    have hpow : Finset.univ.filter (fun J : Finset α => J ⊆ H) = H.powerset := by
      ext J; simp [Finset.mem_powerset]
    rw [hpow]
    refine Finset.sum_bij (fun J _ => H \ J) ?_ ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset
    · intro J₁ hJ₁ J₂ hJ₂ heq
      rw [Finset.mem_powerset] at hJ₁ hJ₂
      rw [← Finset.sdiff_sdiff_eq_self hJ₁, heq, Finset.sdiff_sdiff_eq_self hJ₂]
    · intro K hK
      rw [Finset.mem_powerset] at hK
      exact ⟨H \ K, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hK⟩
    · intro J hJ
      rw [Finset.mem_powerset] at hJ
      rw [Finset.sdiff_sdiff_eq_self hJ, Finset.prod_mul_distrib]
      ring

private theorem exists_perm_image_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm α, A.image σ = B := by
  have hcard1 : Fintype.card { x : α // x ∈ A } = Fintype.card { x : α // x ∈ B } := by
    simp [Fintype.card_coe, hcard]
  have hcard2 : Fintype.card { x : α // x ∉ A } = Fintype.card { x : α // x ∉ B } := by
    have hA := Fintype.card_subtype_compl (fun x : α => x ∈ A)
    have hB := Fintype.card_subtype_compl (fun x : α => x ∈ B)
    simp only [Fintype.card_coe] at hA hB ⊢
    change Fintype.card { x : α // ¬ x ∈ A } = Fintype.card { x : α // ¬ x ∈ B }
    omega
  let e₁ : { x : α // x ∈ A } ≃ { x : α // x ∈ B } := Fintype.equivOfCardEq hcard1
  let e₂ : { x : α // x ∉ A } ≃ { x : α // x ∉ B } := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm α :=
    { toFun := fun x => if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ A
        · have hy : (e₁ ⟨x, hx⟩).1 ∈ B := (e₁ ⟨x, hx⟩).2
          simp [hx, hy]
        · have hy : (e₂ ⟨x, hx⟩).1 ∉ B := (e₂ ⟨x, hx⟩).2
          simp [hx, hy]
      right_inv := fun y => by
        by_cases hy : y ∈ B
        · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A := (e₁.symm ⟨y, hy⟩).2
          simp [hy, hx]
        · have hx : (e₂.symm ⟨y, hy⟩).1 ∉ A := (e₂.symm ⟨y, hy⟩).2
          simp [hy, hx] }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [σ, hx]
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A := (e₁.symm ⟨y, hy⟩).2
    simp [σ, hx]

/-- Block-wise threshold embedding mapping `z : TreeLeaf ks → Bool` to `TreeLeaf (k₁ :: ks) → Bool`
by filling all `k₁` leaves of block `u` with `true` when `z u = true`, and filling the first
`k₁ - P₁` leaves with `true` (and last `P₁` leaves with `false`) when `z u = false`. -/
def embedPeriod (k₁ P₁ : ℕ) {ks : List ℕ}
    (z : TreeLeaf ks → Bool) : TreeLeaf (k₁ :: ks) → Bool
  | (u, v) => if z u then true else decide (v.val < k₁ - P₁)

/-- `embedPeriod k₁ P₁` preserves `boolAnd` whenever `0 < P₁ ≤ k₁`. -/
theorem boolAnd_embedPeriod {k₁ P₁ : ℕ} {ks : List ℕ}
    (hP_pos : 0 < P₁) (hPk : P₁ ≤ k₁) (z : TreeLeaf ks → Bool) :
    boolAnd (embedPeriod k₁ P₁ z) = boolAnd z := by
  by_cases hz : ∀ u : TreeLeaf ks, z u = true
  · have hall : ∀ p : TreeLeaf (k₁ :: ks), embedPeriod k₁ P₁ z p = true := by
      rintro ⟨u, v⟩
      simp [embedPeriod, hz u]
    simp [boolAnd, hz, hall]
  · have hex : ∃ u₀ : TreeLeaf ks, z u₀ = false := by
      by_contra hno
      apply hz
      intro u
      cases hzu : z u
      · exact absurd ⟨u, hzu⟩ hno
      · rfl
    obtain ⟨u₀, hzu₀⟩ := hex
    have hk_pos : 0 < k₁ := lt_of_lt_of_le hP_pos hPk
    let v₀ : Fin k₁ := ⟨k₁ - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    have hfalse : embedPeriod k₁ P₁ z (u₀, v₀) = false := by
      simp only [embedPeriod, hzu₀, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, v₀]
      omega
    have hnot : ¬ ∀ p : TreeLeaf (k₁ :: ks), embedPeriod k₁ P₁ z p = true := by
      intro hall
      have := hall (u₀, v₀)
      rw [hfalse] at this
      cases this
    unfold boolAnd
    rw [decide_eq_false hnot, decide_eq_false hz]

private def blockSlice {k₁ : ℕ} {ks : List ℕ}
    (I : Finset (TreeLeaf (k₁ :: ks))) (u : TreeLeaf ks) : Finset (Fin k₁) :=
  Finset.univ.filter fun v => (u, v) ∈ I

private def blockProfile {k₁ : ℕ} {ks : List ℕ}
    (I : Finset (TreeLeaf (k₁ :: ks))) (u : TreeLeaf ks) : Fin (k₁ + 1) :=
  ⟨(blockSlice I u).card, Nat.lt_succ_of_le (by
    calc
      (blockSlice I u).card ≤ (Finset.univ : Finset (Fin k₁)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = k₁ := Fintype.card_fin k₁)⟩

private def canonProfileSet {k₁ : ℕ} {ks : List ℕ}
    (d : TreeLeaf ks → Fin (k₁ + 1)) : Finset (TreeLeaf (k₁ :: ks)) :=
  Finset.univ.filter fun p => p.2.val < (d p.1).val

private theorem card_filter_fin_lt {k a : ℕ} (ha : a ≤ k) :
    (Finset.univ.filter fun v : Fin k => v.val < a).card = a := by
  have hbij :
      (Finset.univ.filter fun v : Fin k => v.val < a).card = (Finset.range a).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_range.mpr hv.2
    · intro v₁ _ v₂ _ h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨j, lt_of_lt_of_le hj ha⟩, ?_, rfl⟩
      simp [hj]
  rw [hbij, Finset.card_range]

private theorem blockProfile_canonProfileSet {k₁ : ℕ} {ks : List ℕ}
    (d : TreeLeaf ks → Fin (k₁ + 1)) :
    blockProfile (canonProfileSet d) = d := by
  ext u
  dsimp [blockProfile, blockSlice, canonProfileSet]
  have hflt :
      (Finset.univ.filter fun v : Fin k₁ =>
        (u, v) ∈ Finset.univ.filter fun p : TreeLeaf (k₁ :: ks) => p.2.val < (d p.1).val) =
      Finset.univ.filter fun v : Fin k₁ => v.val < (d u).val := by
    ext v; simp
  rw [hflt]
  exact card_filter_fin_lt (Nat.le_of_lt_succ (d u).2)

private theorem card_eq_sum_blockSlice {k₁ : ℕ} {ks : List ℕ}
    (I : Finset (TreeLeaf (k₁ :: ks))) :
    I.card = ∑ u : TreeLeaf ks, (blockSlice I u).card := by
  have hbij :
      I.card = ((Finset.univ : Finset (TreeLeaf ks)).sigma (blockSlice I)).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp [blockSlice, hp]
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      cases h
      rfl
    · rintro ⟨u, v⟩ h
      rw [Finset.mem_sigma] at h
      have hv : (u, v) ∈ I := (Finset.mem_filter.mp h.2).2
      exact ⟨(u, v), hv, rfl⟩
  rw [hbij, Finset.card_sigma]

private theorem coeff_eq_canon_of_base_invariant {k₁ m : ℕ} {ks : List ℕ}
    {c : Finset (TreeLeaf (k₁ :: ks)) → ZMod m}
    (hinv : ∀ π ∈ TreeAut (k₁ :: ks), ∀ I, c (I.image π) = c I)
    (I : Finset (TreeLeaf (k₁ :: ks))) :
    c I = c (canonProfileSet (blockProfile I)) := by
  have hcard_eq : ∀ u : TreeLeaf ks,
      (blockSlice (canonProfileSet (blockProfile I)) u).card = (blockSlice I u).card := by
    intro u
    have := congrFun (congrArg (fun f u => (f u).val) (blockProfile_canonProfileSet (blockProfile I))) u
    exact this
  choose τ hτ using fun u => exists_perm_image_eq (hcard_eq u)
  have hmem : wreathPerm (1 : Equiv.Perm (TreeLeaf ks)) τ ∈ TreeAut (k₁ :: ks) :=
    basePerm_mem_treeAut τ
  have himg : (canonProfileSet (blockProfile I)).image
      (wreathPerm (1 : Equiv.Perm (TreeLeaf ks)) τ) = I := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨⟨u', v'⟩, hp, heq⟩
      simp only [wreathPerm_apply, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hv' : v' ∈ blockSlice (canonProfileSet (blockProfile I)) u' := by
        simp [blockSlice, hp]
      have hmemI : τ u' v' ∈ blockSlice I u' := by
        rw [← hτ u']
        exact Finset.mem_image_of_mem _ hv'
      exact (Finset.mem_filter.mp hmemI).2
    · intro hp
      have hv : v ∈ blockSlice I u := by simp [blockSlice, hp]
      rw [← hτ u, Finset.mem_image] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      refine ⟨(u, v'), (Finset.mem_filter.mp hv').2, ?_⟩
      simp
  conv_lhs => rw [← himg]
  exact hinv _ hmem _

private theorem sum_powersetCard_prod_boolToZMod {k₁ m d W : ℕ} (hW : W ≤ k₁) :
    (∑ S ∈ (Finset.univ : Finset (Fin k₁)).powersetCard d,
      ∏ v ∈ S, boolToZMod m (decide (v.val < W))) =
    (W.choose d : ZMod m) := by
  let Y : Finset (Fin k₁) := Finset.univ.filter fun v : Fin k₁ => v.val < W
  have hY_card : Y.card = W := card_filter_fin_lt hW
  have hval : ∀ S : Finset (Fin k₁),
      (∏ v ∈ S, boolToZMod m (decide (v.val < W))) = if S ⊆ Y then 1 else 0 := by
    intro S
    by_cases hSY : S ⊆ Y
    · simp only [hSY, ↓reduceIte]
      refine Finset.prod_eq_one fun v hv => ?_
      have hvY : v.val < W := (Finset.mem_filter.mp (hSY hv)).2
      simp [boolToZMod, hvY]
    · simp only [hSY, ↓reduceIte]
      rw [Finset.not_subset] at hSY
      obtain ⟨v₀, hv₀S, hv₀Y⟩ := hSY
      have hnotlt : ¬ v₀.val < W := fun h => hv₀Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      refine Finset.prod_eq_zero hv₀S ?_
      simp [boolToZMod, hnotlt]
  simp only [hval]
  rw [← Finset.sum_filter]
  have hpow :
      ((Finset.univ : Finset (Fin k₁)).powersetCard d).filter (fun S => S ⊆ Y) =
        Y.powersetCard d := by
    ext S
    simp [Finset.mem_powersetCard, and_comm]
  rw [hpow, Finset.sum_const, Finset.card_powersetCard, hY_card, nsmul_eq_mul, mul_one]

private theorem sum_profile_fiber_embedPeriod {k₁ P₁ m : ℕ} {ks : List ℕ}
    (_hPk : P₁ ≤ k₁) (d : TreeLeaf ks → Fin (k₁ + 1)) (z : TreeLeaf ks → Bool) :
    (∑ I ∈ Finset.univ.filter (fun I : Finset (TreeLeaf (k₁ :: ks)) => blockProfile I = d),
      ∏ p ∈ I, boolToZMod m (embedPeriod k₁ P₁ z p)) =
    ∏ u : TreeLeaf ks, ((if z u then k₁ else k₁ - P₁).choose (d u).val : ZMod m) := by
  let β (u : TreeLeaf ks) : Type :=
    { S : Finset (Fin k₁) // S ∈ (Finset.univ : Finset (Fin k₁)).powersetCard (d u).val }
  have hbij :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (TreeLeaf (k₁ :: ks)) => blockProfile I = d),
        ∏ p ∈ I, boolToZMod m (embedPeriod k₁ P₁ z p)) =
      ∑ S : (u : TreeLeaf ks) → β u,
        ∏ u : TreeLeaf ks, ∏ v ∈ (S u).1, boolToZMod m (embedPeriod k₁ P₁ z (u, v)) := by
    refine Finset.sum_bij
      (fun I hI u => ⟨blockSlice I u, by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hd : blockProfile I = d := (Finset.mem_filter.mp hI).2
        exact congrFun (congrArg (fun f u => (f u).val) hd) u⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro I₁ _ I₂ _ heq
      ext ⟨u, v⟩
      have hu := congrArg (fun S => (S u).1) heq
      have hv := Finset.ext_iff.mp hu v
      simpa [blockSlice] using hv
    · intro S _
      let I : Finset (TreeLeaf (k₁ :: ks)) := Finset.univ.filter fun p => p.2 ∈ (S p.1).1
      have hslice : ∀ u, blockSlice I u = (S u).1 := by
        intro u; ext v; simp [blockSlice, I]
      refine ⟨I, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext u
        change (blockSlice I u).card = (d u).val
        rw [hslice u]
        exact (Finset.mem_powersetCard.mp (S u).2).2
      · ext u : 1
        exact Subtype.ext (hslice u)
    · intro I _
      have hprod_sigma :
          (∏ p ∈ I, boolToZMod m (embedPeriod k₁ P₁ z p)) =
          ∏ q ∈ (Finset.univ : Finset (TreeLeaf ks)).sigma (blockSlice I),
            boolToZMod m (embedPeriod k₁ P₁ z (q.1, q.2)) := by
        refine Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp; simp [blockSlice, hp]
        · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
        · rintro ⟨u, v⟩ h
          rw [Finset.mem_sigma] at h
          exact ⟨(u, v), (Finset.mem_filter.mp h.2).2, rfl⟩
        · rintro ⟨u, v⟩ _; rfl
      rw [hprod_sigma, Finset.prod_sigma]
  have hps :
      (∑ S : (u : TreeLeaf ks) → β u,
        ∏ u : TreeLeaf ks, ∏ v ∈ (S u).1, boolToZMod m (embedPeriod k₁ P₁ z (u, v))) =
      ∏ u : TreeLeaf ks, ∑ s : β u, ∏ v ∈ s.1, boolToZMod m (embedPeriod k₁ P₁ z (u, v)) :=
    (Fintype.prod_sum (fun u (s : β u) => ∏ v ∈ s.1, boolToZMod m (embedPeriod k₁ P₁ z (u, v)))).symm
  rw [hbij, hps]
  refine Finset.prod_congr rfl fun u _ => ?_
  have hattach :
      (∑ s : β u, ∏ v ∈ s.1, boolToZMod m (embedPeriod k₁ P₁ z (u, v))) =
      ∑ S ∈ (Finset.univ : Finset (Fin k₁)).powersetCard (d u).val,
        ∏ v ∈ S, boolToZMod m (embedPeriod k₁ P₁ z (u, v)) := by
    simpa [β] using Finset.sum_coe_sort ((Finset.univ : Finset (Fin k₁)).powersetCard (d u).val)
      (fun S => ∏ v ∈ S, boolToZMod m (embedPeriod k₁ P₁ z (u, v)))
  rw [hattach]
  cases hzu : z u
  · have hsub : k₁ - P₁ ≤ k₁ := Nat.sub_le k₁ P₁
    have h1 : (fun v : Fin k₁ => boolToZMod m (embedPeriod k₁ P₁ z (u, v))) =
        (fun v : Fin k₁ => boolToZMod m (decide (v.val < k₁ - P₁))) := by
      ext v; simp [embedPeriod, hzu]
    simp only [h1]
    exact sum_powersetCard_prod_boolToZMod hsub
  · have h1 : (fun v : Fin k₁ => boolToZMod m (embedPeriod k₁ P₁ z (u, v))) =
        (fun v : Fin k₁ => boolToZMod m (decide (v.val < k₁))) := by
      ext v; simp [embedPeriod, hzu, v.isLt]
    simp only [h1]
    exact sum_powersetCard_prod_boolToZMod (le_refl k₁)

/-- Core inductive degree lower bound for `TreeAut ks`-invariant multilinear representations
over `ZMod m` (`m ≥ 2`) weakly representing `boolAnd`. -/
theorem nested_symmetric_multilinear_degree_lower
    {m : ℕ} (hm : 2 ≤ m) :
    ∀ (ks ss : List ℕ) (D : ℕ) (f : (TreeLeaf ks → Bool) → ZMod m),
      ks.length = ss.length →
      (∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1) →
      IsBoolInvariant (TreeAut ks) f →
      WeaklyRepresents m f boolAnd →
      HasMultilinearDegreeLe m D f →
      (ss.map (· + 1)).prod ≤ D
  | [], [], D, f, _, _, _, hrep, hdeg => by
    by_contra hlt
    have hD0 : D = 0 := by
      simp at hlt
      exact hlt
    subst hD0
    obtain ⟨c, hc_deg, hc_ev⟩ := hdeg
    have hconst : ∀ x : TreeLeaf [] → Bool, f x = c ∅ := by
      intro x
      rw [hc_ev x]
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro I _ hne
        have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hc_deg I hpos, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ ∅) hnot
    have hdiff : boolAnd (fun _ : TreeLeaf [] => true) ≠ boolAnd (fun _ : TreeLeaf [] => false) := by
      decide
    have hne := hrep _ _ hdiff
    rw [hconst, hconst] at hne
    exact hne rfl
  | [], _ :: _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | k₁ :: ks, s₁ :: ss, D, f, hlen, hper, hinv, hrep, hdeg => by
    have hlen' : ks.length = ss.length := Nat.succ.inj hlen
    have hper₁ : binomialModPeriod m s₁ ≤ k₁ :=
      hper (k₁, s₁) (by simp)
    have hper' : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1 :=
      fun p hp => hper p (by simp [hp])
    set P₁ := binomialModPeriod m s₁
    have hP₁_pos : 0 < P₁ := binomialModPeriod_pos (by omega) s₁
    obtain ⟨c, hc_deg, hc_inv, hc_ev⟩ := exists_invariant_multilinear_rep hdeg hinv
    let g : (TreeLeaf ks → Bool) → ZMod m := fun z => f (embedPeriod k₁ P₁ z)
    have hg_inv : IsBoolInvariant (TreeAut ks) g := by
      intro ρ hρ z
      dsimp [g]
      have hlift : wreathPerm ρ (fun _ => (1 : Equiv.Perm (Fin k₁))) ∈ TreeAut (k₁ :: ks) :=
        liftPerm_mem_treeAut hρ
      have hcomp_eq :
          embedPeriod k₁ P₁ (fun u => z (ρ u)) =
            fun p => embedPeriod k₁ P₁ z (wreathPerm ρ (fun _ => 1) p) := by
        ext ⟨u, v⟩
        rfl
      rw [hcomp_eq]
      exact hinv _ hlift _
    have hg_rep : WeaklyRepresents m g boolAnd := by
      intro z₁ z₂ hz
      apply hrep
      rwa [boolAnd_embedPeriod hP₁_pos hper₁, boolAnd_embedPeriod hP₁_pos hper₁]
    set M := (ss.map (· + 1)).prod
    have hM_pos : 0 < M := by
      dsimp [M]
      clear * -
      induction ss with
      | nil => decide
      | cons s ss ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (Nat.succ_pos s) ih
    let heavySet (d : TreeLeaf ks → Fin (k₁ + 1)) : Finset (TreeLeaf ks) :=
      Finset.univ.filter fun u => s₁ + 1 ≤ (d u).val
    by_cases hex : ∃ d : TreeLeaf ks → Fin (k₁ + 1),
        c (canonProfileSet d) ≠ 0 ∧ M ≤ (heavySet d).card
    · obtain ⟨d, hcd_ne, hM_le⟩ := hex
      have hcard_le_D : (canonProfileSet d).card ≤ D := by
        by_contra hgt
        exact hcd_ne (hc_deg _ (lt_of_not_ge hgt))
      have hsum_card : (canonProfileSet d).card = ∑ u : TreeLeaf ks, (d u).val := by
        rw [card_eq_sum_blockSlice]
        refine Finset.sum_congr rfl fun u _ => ?_
        have := congrFun (congrArg (fun q u => (q u).val) (blockProfile_canonProfileSet d)) u
        exact this
      have hheavy_le : (s₁ + 1) * (heavySet d).card ≤ ∑ u : TreeLeaf ks, (d u).val := by
        calc
          (s₁ + 1) * (heavySet d).card = ∑ _u ∈ heavySet d, (s₁ + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ heavySet d, (d u).val := by
            refine Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
          _ ≤ ∑ u : TreeLeaf ks, (d u).val := by
            refine Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      simp only [List.map_cons, List.prod_cons]
      calc
        (s₁ + 1) * M ≤ (s₁ + 1) * (heavySet d).card := Nat.mul_le_mul_left (s₁ + 1) hM_le
        _ ≤ ∑ u : TreeLeaf ks, (d u).val := hheavy_le
        _ = (canonProfileSet d).card := hsum_card.symm
        _ ≤ D := hcard_le_D
    · push Not at hex
      have hg_deg : HasMultilinearDegreeLe m (M - 1) g := by
        have hgev : ∀ z : TreeLeaf ks → Bool,
            g z = ∑ d : TreeLeaf ks → Fin (k₁ + 1),
              c (canonProfileSet d) *
                ∏ u : TreeLeaf ks, ((if z u then k₁ else k₁ - P₁).choose (d u).val : ZMod m) := by
          intro z
          dsimp [g]
          rw [hc_ev (embedPeriod k₁ P₁ z)]
          unfold evalML
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := blockProfile)
            (t := (Finset.univ : Finset (TreeLeaf ks → Fin (k₁ + 1))))
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hconst_c :
              (∑ I ∈ Finset.univ.filter (fun I => blockProfile I = d),
                c I * ∏ p ∈ I, boolToZMod m (embedPeriod k₁ P₁ z p)) =
              c (canonProfileSet d) *
                ∑ I ∈ Finset.univ.filter (fun I => blockProfile I = d),
                  ∏ p ∈ I, boolToZMod m (embedPeriod k₁ P₁ z p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I hI => ?_
            have hd : blockProfile I = d := (Finset.mem_filter.mp hI).2
            rw [coeff_eq_canon_of_base_invariant hc_inv I, hd]
          rw [hconst_c, sum_profile_fiber_embedPeriod hper₁ d z]
        suffices hsum_deg :
            HasMultilinearDegreeLe m (M - 1)
              (fun z : TreeLeaf ks → Bool =>
                ∑ d : TreeLeaf ks → Fin (k₁ + 1),
                  c (canonProfileSet d) *
                    ∏ u : TreeLeaf ks,
                      ((if z u then k₁ else k₁ - P₁).choose (d u).val : ZMod m)) by
          obtain ⟨cg, hcg_deg, hcg_ev⟩ := hsum_deg
          exact ⟨cg, hcg_deg, fun z => (hgev z).trans (hcg_ev z)⟩
        refine hasMultilinearDegreeLe_sum Finset.univ _ fun d _ => ?_
        by_cases hcd : c (canonProfileSet d) = 0
        · simp only [hcd, zero_mul]
          exact hasMultilinearDegreeLe_const m (M - 1) 0
        · have hltM : (heavySet d).card < M := hex d hcd
          have hleM1 : (heavySet d).card ≤ M - 1 := by omega
          refine hasMultilinearDegreeLe_smul (c (canonProfileSet d)) ?_
          have hsplit :
              (fun z : TreeLeaf ks → Bool =>
                ∏ u : TreeLeaf ks, ((if z u then k₁ else k₁ - P₁).choose (d u).val : ZMod m)) =
              (fun z : TreeLeaf ks → Bool =>
                (∏ u ∈ Finset.univ.filter (fun u => ¬ (s₁ + 1 ≤ (d u).val)),
                  (k₁.choose (d u).val : ZMod m)) *
                ∏ u ∈ heavySet d,
                  ((if z u then k₁ else k₁ - P₁).choose (d u).val : ZMod m)) := by
            ext z
            rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not
              Finset.univ (fun u => s₁ + 1 ≤ (d u).val)]
            congr 1
            refine Finset.prod_congr rfl fun u hu => ?_
            have hle_s₁ : (d u).val ≤ s₁ := by
              have := (Finset.mem_filter.mp hu).2
              omega
            cases z u
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hper_eq := choose_add_binomialModPeriod (m := m) (s := s₁) (j := (d u).val)
                (by omega) hle_s₁ (k₁ - P₁)
              rw [Nat.sub_add_cancel hper₁] at hper_eq
              exact hper_eq.symm
            · simp
          rw [hsplit]
          exact hasMultilinearDegreeLe_smul _
            (hasMultilinearDegreeLe_prod_coords m (heavySet d) hleM1
              (fun u b => ((if b then k₁ else k₁ - P₁).choose (d u).val : ZMod m)))
      have hih := nested_symmetric_multilinear_degree_lower hm ks ss (M - 1) g
        hlen' hper' hg_inv hg_rep hg_deg
      change M ≤ M - 1 at hih
      omega

/-- Optimal per-block parameter `s = max { s ≤ k | m * s^r ≤ k }`. -/
def optBlockParam (m r k : ℕ) : ℕ :=
  Nat.findGreatest (fun s => m * s ^ r ≤ k) k

theorem optBlockParam_spec {m r k : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : m * 2 ^ r ≤ k) :
    2 ≤ optBlockParam m r k ∧
    m * (optBlockParam m r k) ^ r ≤ k ∧
    k < m * (optBlockParam m r k + 1) ^ r := by
  have h2_le_k : 2 ≤ k := by
    have : 2 ≤ 2 ^ r := le_self_pow₀ (by omega) (by omega)
    nlinarith
  have hspec : m * (optBlockParam m r k) ^ r ≤ k :=
    Nat.findGreatest_spec (P := fun s => m * s ^ r ≤ k) h2_le_k hk
  have hge2 : 2 ≤ optBlockParam m r k :=
    Nat.le_findGreatest h2_le_k hk
  refine ⟨hge2, hspec, ?_⟩
  have hle_k : optBlockParam m r k ≤ k := Nat.findGreatest_le k
  rcases eq_or_lt_of_le hle_k with heq | hlt
  · rw [heq]
    have hpow : k + 1 ≤ (k + 1) ^ r := le_self_pow₀ (by omega) (by omega)
    nlinarith
  · have hnot : ¬ (m * (optBlockParam m r k + 1) ^ r ≤ k) :=
      Nat.findGreatest_is_greatest (P := fun s => m * s ^ r ≤ k)
        (Nat.lt_succ_self (optBlockParam m r k)) (Nat.succ_le_of_lt hlt)
    omega


theorem boolOr_comp_not {α : Type*} [Fintype α] (x : α → Bool) :
    boolOr (fun i => !(x i)) = !(boolAnd x) := by
  by_cases hx : ∀ i : α, x i = true
  · simp [boolOr, boolAnd, hx]
  · have hex : ∃ i : α, x i = false := by
      by_contra hno
      apply hx
      intro i
      cases hxi : x i
      · exact absurd ⟨i, hxi⟩ hno
      · rfl
    simp [boolOr, boolAnd, hx, hex]

end TruthMines.Results.NestedSymmetricModularCircuits
