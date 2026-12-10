import Mathlib.Data.Fin.VecNotation
import TruthMines.ApproxUnionClosed.MeanConstrainedEntropy

/-!
# Finite Uniform-Sample Shannon Entropy and Collision-Aware Bounds for Approximate `k`-Union-Closed Families

This module connects the sharp mean-constrained `k`-variable entropy inequality of
`MeanConstrainedEntropy.lean` to finite set systems `ℱ : Finset (Finset α)`.
-/

set_option autoImplicit false

namespace TruthMines.ApproxUnionClosed

open Real Set

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private lemma card_filter_add_not {γ : Type*} (s : Finset γ) (p : γ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

/-! ### Section 1: Exact and approximate (`k`-)union-closed set systems -/

/-- Frequency `|{A ∈ ℱ | a ∈ A}| / |ℱ|` of an element `a : α` in a finite set family `ℱ`. -/
noncomputable def elemFreq {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (a : α) : ℝ :=
  ((ℱ.filter (fun A => a ∈ A)).card : ℝ) / (ℱ.card : ℝ)

/-- `k`-fold union `⋃_{i : Fin k} v i` of a tuple of finite sets. -/
def tupleUnion {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → Finset α) : Finset α :=
  Finset.univ.biUnion v

/-- A finite set family `ℱ` is union-closed if `A ∪ B ∈ ℱ` for all `A, B ∈ ℱ`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∪ B ∈ ℱ

/-- A finite set family `ℱ` is `k`-union-closed if every `k`-tuple from `ℱ` has union in `ℱ`. -/
def IsKUnionClosed {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ v ∈ Fintype.piFinset (fun _ : Fin k => ℱ), tupleUnion v ∈ ℱ

/-- Chase–Lovett `c`-approximate union-closedness: at least `c |ℱ|^2` ordered pairs `(A, B) ∈ ℱ × ℱ`
satisfy `A ∪ B ∈ ℱ`. -/
def IsApproxUnionClosed {α : Type*} [DecidableEq α] (c : ℝ) (ℱ : Finset (Finset α)) : Prop :=
  c * ((ℱ.card : ℝ) ^ 2) ≤ (((ℱ ×ˢ ℱ).filter (fun p => p.1 ∪ p.2 ∈ ℱ)).card : ℝ)

/-- Yuster `c`-approximate `k`-union-closedness: at least `c |ℱ|^k` ordered `k`-tuples in `ℱ^k`
have their union in `ℱ`. -/
def IsApproxKUnionClosed {α : Type*} [DecidableEq α] (k : ℕ) (c : ℝ) (ℱ : Finset (Finset α)) : Prop :=
  c * ((ℱ.card : ℝ) ^ k) ≤
    (((Fintype.piFinset (fun _ : Fin k => ℱ)).filter (fun v => tupleUnion v ∈ ℱ)).card : ℝ)

lemma tupleUnion_two {α : Type*} [DecidableEq α] (v : Fin 2 → Finset α) :
    tupleUnion v = v 0 ∪ v 1 := by
  ext a
  simp only [tupleUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Fin.exists_fin_two]

lemma isApproxKUnionClosed_two_iff {α : Type*} [DecidableEq α] (c : ℝ) (ℱ : Finset (Finset α)) :
    IsApproxKUnionClosed 2 c ℱ ↔ IsApproxUnionClosed c ℱ := by
  unfold IsApproxKUnionClosed IsApproxUnionClosed
  suffices hcard :
      ((Fintype.piFinset (fun _ : Fin 2 => ℱ)).filter (fun v => tupleUnion v ∈ ℱ)).card =
        ((ℱ ×ˢ ℱ).filter (fun p => p.1 ∪ p.2 ∈ ℱ)).card by
    rw [hcard]
  refine Finset.card_bij (fun (v : Fin 2 → Finset α) _ => (v 0, v 1)) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    rw [Fintype.mem_piFinset] at hv
    rw [Finset.mem_product, ← tupleUnion_two]
    exact ⟨⟨hv.1 0, hv.1 1⟩, hv.2⟩
  · intro v₁ _ v₂ _ heq
    rw [Prod.mk.injEq] at heq
    funext i
    fin_cases i
    · exact heq.1
    · exact heq.2
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    let v : Fin 2 → Finset α := ![p.1, p.2]
    refine ⟨v, ?_, by simp [v]⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [v, hp.1.1, hp.1.2]
    · rw [tupleUnion_two]; simpa [v] using hp.2

lemma IsUnionClosed.isKUnionClosed_two {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (h : IsUnionClosed ℱ) : IsKUnionClosed 2 ℱ := by
  intro v hv
  rw [Fintype.mem_piFinset] at hv
  rw [tupleUnion_two]
  exact h (v 0) (hv 0) (v 1) (hv 1)

lemma IsUnionClosed.isKUnionClosed {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (h : IsUnionClosed ℱ) {k : ℕ} (hk : 1 ≤ k) :
    IsKUnionClosed k ℱ := by
  intro v hv
  rw [Fintype.mem_piFinset] at hv
  unfold tupleUnion
  have haux : ∀ (S : Finset (Fin k)), S.Nonempty → S.biUnion v ∈ ℱ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert i S' hi ih =>
        intro _
        rw [Finset.biUnion_insert]
        rcases S'.eq_empty_or_nonempty with rfl | hne'
        · simp [hv i]
        · exact h (v i) (hv i) (S'.biUnion v) (ih hne')
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact haux Finset.univ Finset.univ_nonempty

lemma IsKUnionClosed.isApproxKUnionClosed_one {α : Type*} [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} (h : IsKUnionClosed k ℱ) :
    IsApproxKUnionClosed k 1 ℱ := by
  unfold IsApproxKUnionClosed
  rw [one_mul, Finset.filter_true_of_mem (fun v hv => h v hv), Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]

lemma IsUnionClosed.isApproxUnionClosed_one {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (h : IsUnionClosed ℱ) :
    IsApproxUnionClosed 1 ℱ :=
  (isApproxKUnionClosed_two_iff 1 ℱ).mp h.isKUnionClosed_two.isApproxKUnionClosed_one

lemma elemFreq_nonneg {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (a : α) :
    0 ≤ elemFreq ℱ a := by
  unfold elemFreq
  positivity

lemma elemFreq_le_one {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (a : α) :
    elemFreq ℱ a ≤ 1 := by
  unfold elemFreq
  by_cases h0 : ℱ.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le ℱ (fun A => a ∈ A)

/-! ### Section 2: Uniform-sample Shannon entropy `unifMapEntropy` -/

/-- Natural-logarithm Shannon entropy of `f(ω)` for `ω` drawn uniformly from `Ω`. -/
noncomputable def unifMapEntropy {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (Ω : Finset γ) (f : γ → β) : ℝ :=
  ∑ b ∈ Ω.image f,
    Real.negMulLog (((Ω.filter (fun ω => f ω = b)).card : ℝ) / (Ω.card : ℝ))

lemma unifMapEntropy_eq_sum_of_subset {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (Ω : Finset γ) (f : γ → β) {T : Finset β} (hsub : Ω.image f ⊆ T) :
    unifMapEntropy Ω f =
      ∑ b ∈ T, Real.negMulLog (((Ω.filter (fun ω => f ω = b)).card : ℝ) / (Ω.card : ℝ)) := by
  unfold unifMapEntropy
  refine Finset.sum_subset hsub ?_
  intro b _ hb_not
  have hfilt : Ω.filter (fun ω => f ω = b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ω hω heq
    exact hb_not (Finset.mem_image.mpr ⟨ω, hω, heq⟩)
  simp [hfilt]

lemma unifMapEntropy_congr {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (Ω : Finset γ) {f g : γ → β} (hfg : ∀ ω ∈ Ω, f ω = g ω) :
    unifMapEntropy Ω f = unifMapEntropy Ω g := by
  unfold unifMapEntropy
  have himg : Ω.image f = Ω.image g := Finset.image_congr hfg
  rw [himg]
  refine Finset.sum_congr rfl ?_
  intro b _
  have hfilt : Ω.filter (fun ω => f ω = b) = Ω.filter (fun ω => g ω = b) := by
    refine Finset.filter_congr ?_
    intro ω hω
    rw [hfg ω hω]
  rw [hfilt]

lemma unifMapEntropy_const {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (Ω : Finset γ) (c : β) :
    unifMapEntropy Ω (fun _ => c) = 0 := by
  unfold unifMapEntropy
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : Ω.image (fun _ => c) = {c} := Finset.image_const hne c
    rw [himg, Finset.sum_singleton, Finset.filter_true_of_mem (fun _ _ => rfl)]
    have hcard_ne : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    rw [div_self hcard_ne, Real.negMulLog_one]

lemma unifMapEntropy_id {γ : Type*} [DecidableEq γ] (Ω : Finset γ) (hne : Ω.Nonempty) :
    unifMapEntropy Ω id = Real.log (Ω.card : ℝ) := by
  unfold unifMapEntropy
  rw [Finset.image_id]
  have hpos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hne.card_pos
  have hne_c : (Ω.card : ℝ) ≠ 0 := ne_of_gt hpos
  have hterm : ∀ b ∈ Ω,
      Real.negMulLog (((Ω.filter (fun ω => id ω = b)).card : ℝ) / (Ω.card : ℝ)) =
        Real.log (Ω.card : ℝ) / (Ω.card : ℝ) := by
    intro b hb
    have hfilt : Ω.filter (fun ω => id ω = b) = {b} := by
      ext ω
      simp only [Finset.mem_filter, id_eq, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one, Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  field_simp [hne_c]

/-! ### Section 3: Collision-aware entropy upper bounds -/

lemma negMulLog_le_exp_neg_one {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [le_of_lt (Real.exp_pos (-1))]
  · have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hy : 0 < (Real.exp 1 * x)⁻¹ := inv_pos.mpr (mul_pos hexp1 hx_pos)
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_inv, Real.log_mul (ne_of_gt hexp1) (ne_of_gt hx_pos), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
    have hrhs : x * ((Real.exp 1 * x)⁻¹ - 1) = Real.exp (-1) - x := by
      rw [Real.exp_neg]
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have he_ne : Real.exp 1 ≠ 0 := ne_of_gt hexp1
      field_simp [hx_ne, he_ne]
    rw [hrhs] at hmul
    unfold Real.negMulLog
    linarith

/-- Partial entropy sum bound via Jensen on `Real.concaveOn_negMulLog`:
`∑_{b ∈ Iset} negMulLog(p b) ≤ q ln |Iset| + negMulLog q` where `q = ∑_{b ∈ Iset} p b`. -/
lemma sum_negMulLog_le_mul_log_card_add {β : Type*} [DecidableEq β]
    (Iset : Finset β) (p : β → ℝ) (hp_nn : ∀ b ∈ Iset, 0 ≤ p b) :
    let q := ∑ b ∈ Iset, p b
    ∑ b ∈ Iset, Real.negMulLog (p b) ≤ q * Real.log (Iset.card : ℝ) + Real.negMulLog q := by
  intro q
  rcases Iset.eq_empty_or_nonempty with rfl | hne
  · simp [q]
  · have hm_pos : (0 : ℝ) < (Iset.card : ℝ) := by exact_mod_cast hne.card_pos
    have hm_ne : (Iset.card : ℝ) ≠ 0 := ne_of_gt hm_pos
    let w : β → ℝ := fun _ => 1 / (Iset.card : ℝ)
    have hw0 : ∀ b ∈ Iset, 0 ≤ w b := fun _ _ => by positivity
    have hw1 : ∑ b ∈ Iset, w b = 1 := by simp [w, Finset.sum_const, hm_ne]
    have hj := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hp_nn
    simp only [w, smul_eq_mul, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hm_pos)
    have hlhs : (Iset.card : ℝ) * (1 / (Iset.card : ℝ) * ∑ b ∈ Iset, Real.negMulLog (p b)) =
        ∑ b ∈ Iset, Real.negMulLog (p b) := by
      field_simp [hm_ne]
    rw [hlhs] at hmul
    have hrhs : (Iset.card : ℝ) * Real.negMulLog (1 / (Iset.card : ℝ) * q) =
        q * Real.log (Iset.card : ℝ) + Real.negMulLog q := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [Real.negMulLog]
        rw [one_div, Real.log_mul (inv_ne_zero hm_ne) hq0, Real.log_inv]
        field_simp [hm_ne]
        ring
    linarith

/-- Exact collision-aware entropy upper bound for any `c`-approximate `k`-union-closed family `ℱ`:
`H(tupleUnion) ≤ (k - (k - 1) c) ln |ℱ| + e⁻¹` (with no `(1 - c) ln(1 / (1 - c))` divergence),
and when `c = 1`, `H(tupleUnion) ≤ ln |ℱ|`. -/
theorem unifMapEntropy_tupleUnion_le_of_approxKUnionClosed {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc1 : c ≤ 1)
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (happrox : IsApproxKUnionClosed k c ℱ) :
    let Ω := Fintype.piFinset (fun _ : Fin k => ℱ)
    unifMapEntropy Ω tupleUnion ≤
        ((k : ℝ) - ((k : ℝ) - 1) * c) * Real.log (ℱ.card : ℝ) + Real.exp (-1) ∧
      (c = 1 → unifMapEntropy Ω tupleUnion ≤ Real.log (ℱ.card : ℝ)) := by
  intro Ω
  have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
  have hF_ge1 : (1 : ℝ) ≤ (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
  have hlogF_nn : 0 ≤ Real.log (ℱ.card : ℝ) := Real.log_nonneg hF_ge1
  have hΩ_card : Ω.card = ℱ.card ^ k := by
    dsimp [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]; exact_mod_cast pow_pos hne.card_pos k
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := ne_of_gt hΩ_pos
  let Iset : Finset (Finset α) := Ω.image tupleUnion
  let p : Finset α → ℝ := fun B =>
    ((Ω.filter (fun v => tupleUnion v = B)).card : ℝ) / (Ω.card : ℝ)
  have hp_nn : ∀ B, 0 ≤ p B := fun B => by dsimp [p]; positivity
  let Iset_in : Finset (Finset α) := Iset.filter (fun B => B ∈ ℱ)
  let Iset_out : Finset (Finset α) := Iset.filter (fun B => B ∉ ℱ)
  have hsplit : unifMapEntropy Ω tupleUnion =
      (∑ B ∈ Iset_in, Real.negMulLog (p B)) + (∑ B ∈ Iset_out, Real.negMulLog (p B)) := by
    unfold unifMapEntropy
    change (∑ B ∈ Iset, Real.negMulLog (p B)) = _
    dsimp [Iset_in, Iset_out]
    exact (Finset.sum_filter_add_sum_filter_not Iset (fun B => B ∈ ℱ) (fun B => Real.negMulLog (p B))).symm
  let Ω_in := Ω.filter (fun v => tupleUnion v ∈ ℱ)
  let Ω_out := Ω.filter (fun v => tupleUnion v ∉ ℱ)
  have hsum_in_nat : ∑ B ∈ Iset_in, (Ω.filter (fun v => tupleUnion v = B)).card = Ω_in.card := by
    have hmaps : ∀ v ∈ Ω_in, tupleUnion v ∈ Iset_in := by
      intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tupleUnion hv.1, hv.2⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Ω_in Iset_in tupleUnion
    have hsame : ∀ B ∈ Iset_in,
        (Ω_in.filter (fun v => tupleUnion v = B)).card =
          (Ω.filter (fun v => tupleUnion v = B)).card := by
      intro B hB
      have hB_in : B ∈ ℱ := (Finset.mem_filter.mp hB).2
      congr 1; ext v
      simp only [Ω_in, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hB_in⟩, h.2⟩⟩
    have htot : (Ω_in.filter (fun v => tupleUnion v ∈ Iset_in)) = Ω_in :=
      Finset.filter_true_of_mem hmaps
    rw [htot] at hfib
    rw [← hfib]
    exact Finset.sum_congr rfl (fun B hB => (hsame B hB).symm)
  have hsum_out_nat : ∑ B ∈ Iset_out, (Ω.filter (fun v => tupleUnion v = B)).card = Ω_out.card := by
    have hmaps : ∀ v ∈ Ω_out, tupleUnion v ∈ Iset_out := by
      intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tupleUnion hv.1, hv.2⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Ω_out Iset_out tupleUnion
    have hsame : ∀ B ∈ Iset_out,
        (Ω_out.filter (fun v => tupleUnion v = B)).card =
          (Ω.filter (fun v => tupleUnion v = B)).card := by
      intro B hB
      have hB_out : B ∉ ℱ := (Finset.mem_filter.mp hB).2
      congr 1; ext v
      simp only [Ω_out, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hB_out⟩, h.2⟩⟩
    have htot : (Ω_out.filter (fun v => tupleUnion v ∈ Iset_out)) = Ω_out :=
      Finset.filter_true_of_mem hmaps
    rw [htot] at hfib
    rw [← hfib]
    exact Finset.sum_congr rfl (fun B hB => (hsame B hB).symm)
  let q : ℝ := (Ω_in.card : ℝ) / (Ω.card : ℝ)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hΩ_pos]
    exact_mod_cast Finset.card_filter_le Ω _
  have hc_le_q : c ≤ q := by
    dsimp [q, Ω_in]
    rw [le_div_iff₀ hΩ_pos, hΩ_card, Nat.cast_pow]
    exact happrox
  have hsum_p_in : ∑ B ∈ Iset_in, p B = q := by
    dsimp [p, q]
    rw [sum_div_eq, ← Nat.cast_sum, hsum_in_nat]
  have hcard_part : Ω_in.card + Ω_out.card = Ω.card :=
    card_filter_add_not Ω (fun v => tupleUnion v ∈ ℱ)
  have hsum_p_out : ∑ B ∈ Iset_out, p B = 1 - q := by
    dsimp [p, q]
    rw [sum_div_eq, ← Nat.cast_sum, hsum_out_nat]
    have hcast : (Ω_out.card : ℝ) = (Ω.card : ℝ) - (Ω_in.card : ℝ) := by
      have : (Ω_in.card : ℝ) + (Ω_out.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hcard_part
      linarith
    rw [hcast]
    field_simp [hΩ_ne]
  -- Bound `Iset_in` sum:
  have hin_bound : ∑ B ∈ Iset_in, Real.negMulLog (p B) ≤
      q * Real.log (ℱ.card : ℝ) + Real.negMulLog q := by
    rcases Iset_in.eq_empty_or_nonempty with hempty | hne_in
    · have hq0 : q = 0 := by rw [← hsum_p_in, hempty, Finset.sum_empty]
      simp [hempty, hq0]
    · have hj := sum_negMulLog_le_mul_log_card_add Iset_in p (fun B _ => hp_nn B)
      dsimp only at hj
      rw [hsum_p_in] at hj
      have hcard_le : Iset_in.card ≤ ℱ.card :=
        Finset.card_le_card (fun B hB => (Finset.mem_filter.mp hB).2)
      have hlog_le : Real.log (Iset_in.card : ℝ) ≤ Real.log (ℱ.card : ℝ) :=
        Real.log_le_log (by exact_mod_cast hne_in.card_pos) (by exact_mod_cast hcard_le)
      have hmul_le : q * Real.log (Iset_in.card : ℝ) ≤ q * Real.log (ℱ.card : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le hq_nn
      linarith
  -- Bound `Iset_out` sum (cancelling `negMulLog (1 - q)` identically!):
  have hout_bound : ∑ B ∈ Iset_out, Real.negMulLog (p B) ≤
      (1 - q) * (k : ℝ) * Real.log (ℱ.card : ℝ) := by
    rcases Iset_out.eq_empty_or_nonempty with hempty | hne_out
    · have h1q0 : 1 - q = 0 := by rw [← hsum_p_out, hempty, Finset.sum_empty]
      simp [hempty, h1q0]
    · have hj := sum_negMulLog_le_mul_log_card_add Iset_out p (fun B _ => hp_nn B)
      dsimp only at hj
      rw [hsum_p_out] at hj
      have hsub_img : Iset_out ⊆ Ω_out.image tupleUnion := by
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hB_img, hB_out⟩
        rcases Finset.mem_image.mp hB_img with ⟨v, hv, rfl⟩
        exact Finset.mem_image_of_mem tupleUnion (Finset.mem_filter.mpr ⟨hv, hB_out⟩)
      have hcard_le : (Iset_out.card : ℝ) ≤ (Ω_out.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      have hΩ_out_eq : (Ω_out.card : ℝ) = (1 - q) * (ℱ.card : ℝ) ^ k := by
        have hcast : (Ω_out.card : ℝ) = (Ω.card : ℝ) - (Ω_in.card : ℝ) := by
          have : (Ω_in.card : ℝ) + (Ω_out.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hcard_part
          linarith
        dsimp [q]
        have hΩ_pow : (Ω.card : ℝ) = (ℱ.card : ℝ) ^ k := by exact_mod_cast hΩ_card
        rw [hcast, ← hΩ_pow]
        field_simp [hΩ_ne]
      have h1q_pos : 0 < 1 - q := by
        have hcard_pos : (0 : ℝ) < (Iset_out.card : ℝ) := by exact_mod_cast hne_out.card_pos
        have hFk_pos : (0 : ℝ) < (ℱ.card : ℝ) ^ k := pow_pos hF_pos k
        nlinarith
      have hlog_le : Real.log (Iset_out.card : ℝ) ≤
          Real.log (1 - q) + (k : ℝ) * Real.log (ℱ.card : ℝ) := by
        have hle := Real.log_le_log (by exact_mod_cast hne_out.card_pos) (hΩ_out_eq ▸ hcard_le)
        rw [Real.log_mul (ne_of_gt h1q_pos) (ne_of_gt (pow_pos hF_pos k)), Real.log_pow] at hle
        exact hle
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt h1q_pos)
      have hnml : Real.negMulLog (1 - q) = -(1 - q) * Real.log (1 - q) := rfl
      rw [hnml] at hj
      nlinarith
  have hmain_q : unifMapEntropy Ω tupleUnion ≤
      ((k : ℝ) - ((k : ℝ) - 1) * c) * Real.log (ℱ.card : ℝ) + Real.negMulLog q := by
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hcoeff : q + (1 - q) * (k : ℝ) ≤ (k : ℝ) - ((k : ℝ) - 1) * c := by
      nlinarith
    have hmul_log : (q + (1 - q) * (k : ℝ)) * Real.log (ℱ.card : ℝ) ≤
        ((k : ℝ) - ((k : ℝ) - 1) * c) * Real.log (ℱ.card : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff hlogF_nn
    linarith [hsplit, hin_bound, hout_bound]
  refine ⟨?_, ?_⟩
  · linarith [hmain_q, negMulLog_le_exp_neg_one hq_nn]
  · intro hc_eq1
    subst hc_eq1
    have hq1 : q = 1 := le_antisymm hq_le1 hc_le_q
    rw [hq1, Real.negMulLog_one, add_zero] at hmain_q
    linarith

/-- Refined symmetric collision upper bound for `k = 2`: every union `A ∪ B ∉ ℱ` arises from at least
two ordered pairs `(A, B) ≠ (B, A)`, yielding the sharper additive constant `2 e⁻¹ - ln 2 < 0.0427`. -/
theorem unifMapEntropy_tupleUnion_two_le_refined {α : Type*} [DecidableEq α]
    {c : ℝ} {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (happrox : IsApproxUnionClosed c ℱ) :
    let Ω := Fintype.piFinset (fun _ : Fin 2 => ℱ)
    unifMapEntropy Ω tupleUnion ≤
      (2 - c) * Real.log (ℱ.card : ℝ) + (2 * Real.exp (-1) - Real.log 2) := by
  intro Ω
  have happrox2 : IsApproxKUnionClosed 2 c ℱ := (isApproxKUnionClosed_two_iff c ℱ).mpr happrox
  have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
  have hF_ge1 : (1 : ℝ) ≤ (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
  have hlogF_nn : 0 ≤ Real.log (ℱ.card : ℝ) := Real.log_nonneg hF_ge1
  have hΩ_card : Ω.card = ℱ.card ^ 2 := by
    dsimp [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]; exact_mod_cast pow_pos hne.card_pos 2
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := ne_of_gt hΩ_pos
  let Iset : Finset (Finset α) := Ω.image tupleUnion
  let p : Finset α → ℝ := fun B =>
    ((Ω.filter (fun v => tupleUnion v = B)).card : ℝ) / (Ω.card : ℝ)
  have hp_nn : ∀ B, 0 ≤ p B := fun B => by dsimp [p]; positivity
  let Iset_in : Finset (Finset α) := Iset.filter (fun B => B ∈ ℱ)
  let Iset_out : Finset (Finset α) := Iset.filter (fun B => B ∉ ℱ)
  have hsplit : unifMapEntropy Ω tupleUnion =
      (∑ B ∈ Iset_in, Real.negMulLog (p B)) + (∑ B ∈ Iset_out, Real.negMulLog (p B)) := by
    unfold unifMapEntropy
    change (∑ B ∈ Iset, Real.negMulLog (p B)) = _
    exact (Finset.sum_filter_add_sum_filter_not Iset (fun B => B ∈ ℱ) (fun B => Real.negMulLog (p B))).symm
  let Ω_in := Ω.filter (fun v => tupleUnion v ∈ ℱ)
  let Ω_out := Ω.filter (fun v => tupleUnion v ∉ ℱ)
  have hsum_in_nat : ∑ B ∈ Iset_in, (Ω.filter (fun v => tupleUnion v = B)).card = Ω_in.card := by
    have hmaps : ∀ v ∈ Ω_in, tupleUnion v ∈ Iset_in := by
      intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tupleUnion hv.1, hv.2⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Ω_in Iset_in tupleUnion
    have hsame : ∀ B ∈ Iset_in,
        (Ω_in.filter (fun v => tupleUnion v = B)).card =
          (Ω.filter (fun v => tupleUnion v = B)).card := by
      intro B hB
      have hB_in : B ∈ ℱ := (Finset.mem_filter.mp hB).2
      congr 1; ext v
      simp only [Ω_in, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hB_in⟩, h.2⟩⟩
    have htot : (Ω_in.filter (fun v => tupleUnion v ∈ Iset_in)) = Ω_in :=
      Finset.filter_true_of_mem hmaps
    rw [htot] at hfib
    rw [← hfib]
    exact Finset.sum_congr rfl (fun B hB => (hsame B hB).symm)
  have hsum_out_nat : ∑ B ∈ Iset_out, (Ω.filter (fun v => tupleUnion v = B)).card = Ω_out.card := by
    have hmaps : ∀ v ∈ Ω_out, tupleUnion v ∈ Iset_out := by
      intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tupleUnion hv.1, hv.2⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter Ω_out Iset_out tupleUnion
    have hsame : ∀ B ∈ Iset_out,
        (Ω_out.filter (fun v => tupleUnion v = B)).card =
          (Ω.filter (fun v => tupleUnion v = B)).card := by
      intro B hB
      have hB_out : B ∉ ℱ := (Finset.mem_filter.mp hB).2
      congr 1; ext v
      simp only [Ω_out, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hB_out⟩, h.2⟩⟩
    have htot : (Ω_out.filter (fun v => tupleUnion v ∈ Iset_out)) = Ω_out :=
      Finset.filter_true_of_mem hmaps
    rw [htot] at hfib
    rw [← hfib]
    exact Finset.sum_congr rfl (fun B hB => (hsame B hB).symm)
  let q : ℝ := (Ω_in.card : ℝ) / (Ω.card : ℝ)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]; rw [div_le_one hΩ_pos]; exact_mod_cast Finset.card_filter_le Ω _
  have hc_le_q : c ≤ q := by
    dsimp [q, Ω_in]
    rw [le_div_iff₀ hΩ_pos, hΩ_card, Nat.cast_pow]
    exact happrox2
  have hsum_p_in : ∑ B ∈ Iset_in, p B = q := by
    dsimp [p, q]; rw [sum_div_eq, ← Nat.cast_sum, hsum_in_nat]
  have hcard_part : Ω_in.card + Ω_out.card = Ω.card :=
    card_filter_add_not Ω (fun v => tupleUnion v ∈ ℱ)
  have hsum_p_out : ∑ B ∈ Iset_out, p B = 1 - q := by
    dsimp [p, q]
    rw [sum_div_eq, ← Nat.cast_sum, hsum_out_nat]
    have hcast : (Ω_out.card : ℝ) = (Ω.card : ℝ) - (Ω_in.card : ℝ) := by
      have : (Ω_in.card : ℝ) + (Ω_out.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hcard_part
      linarith
    rw [hcast]; field_simp [hΩ_ne]
  have hin_bound : ∑ B ∈ Iset_in, Real.negMulLog (p B) ≤
      q * Real.log (ℱ.card : ℝ) + Real.negMulLog q := by
    rcases Iset_in.eq_empty_or_nonempty with hempty | hne_in
    · have hq0 : q = 0 := by rw [← hsum_p_in, hempty, Finset.sum_empty]
      simp [hempty, hq0]
    · have hj := sum_negMulLog_le_mul_log_card_add Iset_in p (fun B _ => hp_nn B)
      dsimp only at hj
      rw [hsum_p_in] at hj
      have hcard_le : Iset_in.card ≤ ℱ.card :=
        Finset.card_le_card (fun B hB => (Finset.mem_filter.mp hB).2)
      have hlog_le : Real.log (Iset_in.card : ℝ) ≤ Real.log (ℱ.card : ℝ) :=
        Real.log_le_log (by exact_mod_cast hne_in.card_pos) (by exact_mod_cast hcard_le)
      have := mul_le_mul_of_nonneg_left hlog_le hq_nn
      linarith
  -- Every `B ∈ Iset_out` has fiber size `≥ 2` by swapping `(v 0, v 1) ↦ (v 1, v 0)`:
  have htwo_card_out : 2 * Iset_out.card ≤ Ω_out.card := by
    rw [← hsum_out_nat]
    have hfib_ge2 : ∀ B ∈ Iset_out, 2 ≤ (Ω.filter (fun v => tupleUnion v = B)).card := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hB_img, hB_out⟩
      rcases Finset.mem_image.mp hB_img with ⟨v, hv, rfl⟩
      let w : Fin 2 → Finset α := ![v 1, v 0]
      have hw_mem : w ∈ Ω := by
        rw [Fintype.mem_piFinset] at hv ⊢
        intro i; fin_cases i <;> simp [w, hv 0, hv 1]
      have hw_union : tupleUnion w = tupleUnion v := by
        rw [tupleUnion_two, tupleUnion_two]
        simpa [w] using Finset.union_comm (v 1) (v 0)
      have hne_vw : v ≠ w := by
        intro heq
        have h01 : v 0 = v 1 := by
          have := congrFun heq 0
          simpa [w] using this
        have hv0_mem : v 0 ∈ ℱ := (Fintype.mem_piFinset.mp hv) 0
        have hun : tupleUnion v = v 0 := by
          rw [tupleUnion_two, ← h01, Finset.union_idempotent]
        exact hB_out (hun ▸ hv0_mem)
      have hv_f : v ∈ Ω.filter (fun u => tupleUnion u = tupleUnion v) :=
        Finset.mem_filter.mpr ⟨hv, rfl⟩
      have hw_f : w ∈ Ω.filter (fun u => tupleUnion u = tupleUnion v) :=
        Finset.mem_filter.mpr ⟨hw_mem, hw_union⟩
      exact Finset.one_lt_card.mpr ⟨v, hv_f, w, hw_f, hne_vw⟩
    calc 2 * Iset_out.card = ∑ _B ∈ Iset_out, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ B ∈ Iset_out, (Ω.filter (fun v => tupleUnion v = B)).card :=
          Finset.sum_le_sum hfib_ge2
  have hout_bound : ∑ B ∈ Iset_out, Real.negMulLog (p B) ≤
      (1 - q) * (2 * Real.log (ℱ.card : ℝ) - Real.log 2) := by
    rcases Iset_out.eq_empty_or_nonempty with hempty | hne_out
    · have h1q0 : 1 - q = 0 := by rw [← hsum_p_out, hempty, Finset.sum_empty]
      simp [hempty, h1q0]
    · have hj := sum_negMulLog_le_mul_log_card_add Iset_out p (fun B _ => hp_nn B)
      dsimp only at hj
      rw [hsum_p_out] at hj
      have hΩ_out_eq : (Ω_out.card : ℝ) = (1 - q) * (ℱ.card : ℝ) ^ 2 := by
        have hcast : (Ω_out.card : ℝ) = (Ω.card : ℝ) - (Ω_in.card : ℝ) := by
          have : (Ω_in.card : ℝ) + (Ω_out.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hcard_part
          linarith
        dsimp [q]
        have hΩ_pow : (Ω.card : ℝ) = (ℱ.card : ℝ) ^ 2 := by exact_mod_cast hΩ_card
        rw [hcast, ← hΩ_pow]; field_simp [hΩ_ne]
      have hcard_half : (Iset_out.card : ℝ) ≤ (1 - q) * (ℱ.card : ℝ) ^ 2 / 2 := by
        have h2 : (2 : ℝ) * (Iset_out.card : ℝ) ≤ (Ω_out.card : ℝ) := by exact_mod_cast htwo_card_out
        linarith
      have h1q_pos : 0 < 1 - q := by
        have hcard_pos : (0 : ℝ) < (Iset_out.card : ℝ) := by exact_mod_cast hne_out.card_pos
        have hF2_pos : (0 : ℝ) < (ℱ.card : ℝ) ^ 2 := pow_pos hF_pos 2
        nlinarith
      have hlog_le : Real.log (Iset_out.card : ℝ) ≤
          Real.log (1 - q) + 2 * Real.log (ℱ.card : ℝ) - Real.log 2 := by
        have hle := Real.log_le_log (by exact_mod_cast hne_out.card_pos) hcard_half
        rw [Real.log_div (ne_of_gt (mul_pos h1q_pos (pow_pos hF_pos 2))) (by norm_num),
          Real.log_mul (ne_of_gt h1q_pos) (ne_of_gt (pow_pos hF_pos 2)), Real.log_pow] at hle
        push_cast at hle
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt h1q_pos)
      have hnml : Real.negMulLog (1 - q) = -(1 - q) * Real.log (1 - q) := rfl
      rw [hnml] at hj
      nlinarith
  have hrem_le : Real.negMulLog q - (1 - q) * Real.log 2 ≤ 2 * Real.exp (-1) - Real.log 2 := by
    have hid : Real.negMulLog q - (1 - q) * Real.log 2 =
        2 * Real.negMulLog (q / 2) - Real.log 2 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [Real.negMulLog]
        rw [Real.log_div hq0 (by norm_num)]
        ring
    rw [hid]
    have hq2 := negMulLog_le_exp_neg_one (show 0 ≤ q / 2 by positivity)
    linarith
  have hcoeff : (q + (1 - q) * 2) * Real.log (ℱ.card : ℝ) ≤ (2 - c) * Real.log (ℱ.card : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hlogF_nn
    linarith
  linarith [hsplit, hin_bound, hout_bound, hrem_le, hcoeff]

/-! ### Section 4: One-element reveal chain rule and Gilmer–Chase–Lovett–Yuster induction -/

private lemma negMulLog_split_binEntropy {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.negMulLog (p * r) + Real.negMulLog (p * (1 - r)) - Real.negMulLog p =
      p * binEntropy r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp
  · rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · simp
    · simp only [Real.negMulLog, binEntropy]
      rw [Real.log_mul (ne_of_gt hp) (ne_of_gt hr0'),
        Real.log_mul (ne_of_gt hp) (ne_of_gt (sub_pos.mpr hr1'))]
      ring

/-- Exact one-element reveal chain-rule identity for uniform-sample set-intersection entropy. -/
lemma unifMapEntropy_inter_insert_sub {γ α : Type*} [DecidableEq γ] [DecidableEq α]
    (Ω₀ : Finset γ) (hne : Ω₀.Nonempty) (g : γ → Finset α)
    (S' : Finset α) {e : α} (he : e ∉ S') :
    unifMapEntropy Ω₀ (fun ω => g ω ∩ insert e S') -
        unifMapEntropy Ω₀ (fun ω => g ω ∩ S') =
      ∑ P ∈ Ω₀.image (fun ω => g ω ∩ S'),
        (((Ω₀.filter (fun ω => g ω ∩ S' = P)).card : ℝ) / (Ω₀.card : ℝ)) *
          binEntropy
            (((Ω₀.filter (fun ω => g ω ∩ S' = P ∧ e ∉ g ω)).card : ℝ) /
              ((Ω₀.filter (fun ω => g ω ∩ S' = P)).card : ℝ)) := by
  let Pset : Finset (Finset α) := Ω₀.image (fun ω => g ω ∩ S')
  have hP_not_mem : ∀ P ∈ Pset, e ∉ P := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨ω, _, rfl⟩
    intro hmem
    exact he (Finset.mem_inter.mp hmem).2
  have hsplit_inter : ∀ ω, g ω ∩ insert e S' =
      if e ∈ g ω then insert e (g ω ∩ S') else g ω ∩ S' := by
    intro ω
    ext a
    by_cases heg : e ∈ g ω
    · simp only [heg, ↓reduceIte, Finset.mem_inter, Finset.mem_insert]
      by_cases ha : a = e <;> simp [ha, heg]
    · simp only [heg, ↓reduceIte, Finset.mem_inter, Finset.mem_insert]
      by_cases ha : a = e <;> simp [ha, heg]
  let T : Finset (Finset α) := Pset ∪ Pset.image (insert e)
  have hsub_T : Ω₀.image (fun ω => g ω ∩ insert e S') ⊆ T := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨ω, hω, rfl⟩
    have hP_mem : g ω ∩ S' ∈ Pset := Finset.mem_image_of_mem _ hω
    rw [hsplit_inter]
    by_cases heg : e ∈ g ω
    · simp only [heg, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem (insert e) hP_mem)
    · simp only [heg, ↓reduceIte]
      exact Finset.mem_union_left _ hP_mem
  have hdisj : Disjoint Pset (Pset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    rcases Finset.mem_image.mp hQ2 with ⟨P, _, rfl⟩
    exact hP_not_mem _ hQ1 (Finset.mem_insert_self e P)
  have hinj : Set.InjOn (insert e) (Pset : Set (Finset α)) := by
    intro P₁ hP₁ P₂ hP₂ heq
    have h1 : (insert e P₁).erase e = P₁ := Finset.erase_insert (hP_not_mem P₁ hP₁)
    have h2 : (insert e P₂).erase e = P₂ := Finset.erase_insert (hP_not_mem P₂ hP₂)
    rw [← h1, ← h2, heq]
  rw [unifMapEntropy_eq_sum_of_subset Ω₀ (fun ω => g ω ∩ insert e S') hsub_T]
  dsimp [T]
  rw [Finset.sum_union hdisj, Finset.sum_image hinj]
  unfold unifMapEntropy
  change (∑ P ∈ Pset, _) + (∑ P ∈ Pset, _) - (∑ P ∈ Pset, _) = ∑ P ∈ Pset, _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hN_pos : (0 : ℝ) < (Ω₀.card : ℝ) := by exact_mod_cast hne.card_pos
  have hN_ne : (Ω₀.card : ℝ) ≠ 0 := ne_of_gt hN_pos
  refine Finset.sum_congr rfl ?_
  intro P hP
  have heP : e ∉ P := hP_not_mem P hP
  have hfilt0 : Ω₀.filter (fun ω => g ω ∩ insert e S' = P) =
      Ω₀.filter (fun ω => g ω ∩ S' = P ∧ e ∉ g ω) := by
    ext ω
    simp only [Finset.mem_filter, hsplit_inter]
    constructor
    · rintro ⟨hω, heq⟩
      by_cases heg : e ∈ g ω
      · simp only [heg, ↓reduceIte] at heq
        exfalso; exact heP (heq ▸ Finset.mem_insert_self e _)
      · simp only [heg, ↓reduceIte] at heq
        exact ⟨hω, heq, heg⟩
    · rintro ⟨hω, heq, heg⟩
      simp only [heg, ↓reduceIte]
      exact ⟨hω, heq⟩
  have hfilt1 : Ω₀.filter (fun ω => g ω ∩ insert e S' = insert e P) =
      Ω₀.filter (fun ω => g ω ∩ S' = P ∧ e ∈ g ω) := by
    ext ω
    simp only [Finset.mem_filter, hsplit_inter]
    constructor
    · rintro ⟨hω, heq⟩
      by_cases heg : e ∈ g ω
      · simp only [heg, ↓reduceIte] at heq
        have heqP : g ω ∩ S' = P := by
          have her1 : (insert e (g ω ∩ S')).erase e = g ω ∩ S' := by
            refine Finset.erase_insert ?_
            intro hm; exact he (Finset.mem_inter.mp hm).2
          have her2 : (insert e P).erase e = P := Finset.erase_insert heP
          rw [← her1, ← her2, heq]
        exact ⟨hω, heqP, heg⟩
      · simp only [heg, ↓reduceIte] at heq
        exfalso
        have hm : e ∈ g ω ∩ S' := heq.symm ▸ Finset.mem_insert_self e P
        exact he (Finset.mem_inter.mp hm).2
    · rintro ⟨hω, heq, heg⟩
      simp only [heg, ↓reduceIte, heq]
      exact ⟨hω, trivial⟩
  rw [hfilt0, hfilt1]
  let FP := Ω₀.filter (fun ω => g ω ∩ S' = P)
  let FP0 := Ω₀.filter (fun ω => g ω ∩ S' = P ∧ e ∉ g ω)
  let FP1 := Ω₀.filter (fun ω => g ω ∩ S' = P ∧ e ∈ g ω)
  have hFP_pos_nat : 0 < FP.card := by
    rcases Finset.mem_image.mp hP with ⟨ω, hω, rfl⟩
    exact Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hω, rfl⟩⟩
  have hFP_pos : (0 : ℝ) < (FP.card : ℝ) := by exact_mod_cast hFP_pos_nat
  have hFP_ne : (FP.card : ℝ) ≠ 0 := ne_of_gt hFP_pos
  have hFP_part : FP0.card + FP1.card = FP.card := by
    have h0 : FP0 = FP.filter (fun ω => e ∉ g ω) := by
      ext ω; simp [FP0, FP, and_assoc]
    have h1 : FP1 = FP.filter (fun ω => e ∈ g ω) := by
      ext ω; simp [FP1, FP, and_assoc]
    rw [h0, h1, add_comm]
    exact card_filter_add_not FP (fun ω => e ∈ g ω)
  let pP : ℝ := (FP.card : ℝ) / (Ω₀.card : ℝ)
  let rP : ℝ := (FP0.card : ℝ) / (FP.card : ℝ)
  have hpP_pos : 0 < pP := div_pos hFP_pos hN_pos
  have hrP0 : 0 ≤ rP := by dsimp [rP]; positivity
  have hrP1 : rP ≤ 1 := by
    dsimp [rP]; rw [div_le_one hFP_pos]
    have : FP0.card ≤ FP.card := by omega
    exact_mod_cast this
  have hpr0 : (FP0.card : ℝ) / (Ω₀.card : ℝ) = pP * rP := by
    dsimp [pP, rP]; field_simp [hN_ne, hFP_ne]
  have hpr1 : (FP1.card : ℝ) / (Ω₀.card : ℝ) = pP * (1 - rP) := by
    dsimp [pP, rP]
    have h1cast : (FP1.card : ℝ) = (FP.card : ℝ) - (FP0.card : ℝ) := by
      have : (FP0.card : ℝ) + (FP1.card : ℝ) = (FP.card : ℝ) := by exact_mod_cast hFP_part
      linarith
    rw [h1cast]
    field_simp [hN_ne, hFP_ne]
  change Real.negMulLog ((FP0.card : ℝ) / (Ω₀.card : ℝ)) +
      Real.negMulLog ((FP1.card : ℝ) / (Ω₀.card : ℝ)) -
      Real.negMulLog pP = pP * binEntropy rP
  rw [hpr0, hpr1]
  exact negMulLog_split_binEntropy hpP_pos hrP0 hrP1

/-- Gilmer–Chase–Lovett–Yuster inductive entropy lower bound:
if `ℱ` is nonempty and every ground element `a ∈ ℱ.biUnion id` has `elemFreq ℱ a ≤ 1 - x₀`
for some supercritical `x₀ ∈ (0, 1)` (`1 ≤ x₀^k + x₀`), then
`entropyPowerRatio k x₀ * ln |ℱ| ≤ unifMapEntropy (ℱ^k) tupleUnion`. -/
theorem entropyPowerRatio_mul_log_le_unifMapEntropy_tupleUnion {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ k + x₀)
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    (hfreq : ∀ a ∈ ℱ.biUnion id, elemFreq ℱ a ≤ 1 - x₀) :
    let Ω := Fintype.piFinset (fun _ : Fin k => ℱ)
    entropyPowerRatio k x₀ * Real.log (ℱ.card : ℝ) ≤ unifMapEntropy Ω tupleUnion := by
  intro Ω
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hΩ_ne : Ω.Nonempty := by
    rcases hne with ⟨A₀, hA₀⟩
    exact ⟨fun _ => A₀, Fintype.mem_piFinset.mpr (fun _ => hA₀)⟩
  have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
  have hF_ne : (ℱ.card : ℝ) ≠ 0 := ne_of_gt hF_pos
  have hΩ_card : Ω.card = ℱ.card ^ k := by
    dsimp [Ω]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]; exact_mod_cast pow_pos hne.card_pos k
  have hΩ_ne' : (Ω.card : ℝ) ≠ 0 := ne_of_gt hΩ_pos
  -- Induct over subsets `S ⊆ ℱ.biUnion id`:
  let U : Finset α := ℱ.biUnion id
  suffices hind : ∀ S : Finset α, S ⊆ U →
      entropyPowerRatio k x₀ * unifMapEntropy ℱ (fun A => A ∩ S) ≤
        unifMapEntropy Ω (fun v => tupleUnion v ∩ S) by
    have hU := hind U (Finset.Subset.refl U)
    have hsingle_U : unifMapEntropy ℱ (fun A => A ∩ U) = Real.log (ℱ.card : ℝ) := by
      rw [unifMapEntropy_congr ℱ (g := id)]
      · exact unifMapEntropy_id ℱ hne
      · intro A hA
        exact Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem id hA)
    have hunion_U : unifMapEntropy Ω (fun v => tupleUnion v ∩ U) = unifMapEntropy Ω tupleUnion := by
      refine unifMapEntropy_congr Ω ?_
      intro v hv
      rw [Fintype.mem_piFinset] at hv
      refine Finset.inter_eq_left.mpr ?_
      intro a ha
      simp only [tupleUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨v i, hv i, hi⟩
    rwa [hsingle_U, hunion_U] at hU
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      have h1 : unifMapEntropy ℱ (fun A => A ∩ ∅) = 0 := by
        simpa using unifMapEntropy_const ℱ (∅ : Finset α)
      have h2 : unifMapEntropy Ω (fun v => tupleUnion v ∩ ∅) = 0 := by
        simpa using unifMapEntropy_const Ω (∅ : Finset α)
      rw [h1, h2, mul_zero]
  | @insert e S' he ih =>
      intro hsub
      have he_U : e ∈ U := hsub (Finset.mem_insert_self e S')
      have hS'_U : S' ⊆ U := fun a ha => hsub (Finset.mem_insert_of_mem ha)
      have hih := ih hS'_U
      -- Compare one-element increments at `e`:
      have hinc_F := unifMapEntropy_inter_insert_sub ℱ hne id S' he
      simp only [id_eq] at hinc_F
      have hinc_Ω := unifMapEntropy_inter_insert_sub Ω hΩ_ne tupleUnion S' he
      let Pset : Finset (Finset α) := ℱ.image (fun A => A ∩ S')
      let fibF : Finset α → Finset (Finset α) := fun P => ℱ.filter (fun A => A ∩ S' = P)
      let fibF0 : Finset α → Finset (Finset α) := fun P => ℱ.filter (fun A => A ∩ S' = P ∧ e ∉ A)
      let w : Finset α → ℝ := fun P => ((fibF P).card : ℝ) / (ℱ.card : ℝ)
      let val : Finset α → ℝ := fun P => ((fibF0 P).card : ℝ) / ((fibF P).card : ℝ)
      have hfibF_pos : ∀ P ∈ Pset, 0 < (fibF P).card := by
        intro P hP
        rcases Finset.mem_image.mp hP with ⟨A, hA, rfl⟩
        exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
      have hw_nn : ∀ P ∈ Pset, 0 ≤ w P := fun P _ => by dsimp [w]; positivity
      have hw_pos : ∀ P ∈ Pset, 0 < w P := fun P hP =>
        div_pos (by exact_mod_cast hfibF_pos P hP) hF_pos
      have hsum_fibF : ∑ P ∈ Pset, (fibF P).card = ℱ.card := by
        have hfib := Finset.sum_card_fiberwise_eq_card_filter ℱ Pset (fun A => A ∩ S')
        have htot : (ℱ.filter (fun A => A ∩ S' ∈ Pset)) = ℱ :=
          Finset.filter_true_of_mem (fun A hA => Finset.mem_image_of_mem _ hA)
        rw [htot] at hfib
        exact hfib
      have hw_sum : ∑ P ∈ Pset, w P = 1 := by
        dsimp [w]
        rw [sum_div_eq, ← Nat.cast_sum, hsum_fibF, div_self hF_ne]
      have hval_mem : ∀ P ∈ Pset, val P ∈ Icc 0 1 := by
        intro P hP
        refine ⟨by dsimp [val]; positivity, ?_⟩
        dsimp [val]
        rw [div_le_one (by exact_mod_cast hfibF_pos P hP)]
        have hle : (fibF0 P).card ≤ (fibF P).card :=
          Finset.card_le_card (fun A hA => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,
            (Finset.mem_filter.mp hA).2.1⟩)
        exact_mod_cast hle
      have hmean : x₀ ≤ ∑ P ∈ Pset, w P * val P := by
        have hterm : ∀ P ∈ Pset, w P * val P = ((fibF0 P).card : ℝ) / (ℱ.card : ℝ) := by
          intro P hP
          dsimp [w, val]
          have hneP : ((fibF P).card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hfibF_pos P hP)
          field_simp [hF_ne, hneP]
        rw [Finset.sum_congr rfl hterm, sum_div_eq, ← Nat.cast_sum]
        have hsum0 : ∑ P ∈ Pset, (fibF0 P).card = (ℱ.filter (fun A => e ∉ A)).card := by
          let ℱ0 := ℱ.filter (fun A => e ∉ A)
          have hfib := Finset.sum_card_fiberwise_eq_card_filter ℱ0 Pset (fun A => A ∩ S')
          have htot : (ℱ0.filter (fun A => A ∩ S' ∈ Pset)) = ℱ0 :=
            Finset.filter_true_of_mem (fun A hA =>
              Finset.mem_image_of_mem _ (Finset.mem_filter.mp hA).1)
          rw [htot] at hfib
          rw [← hfib]
          refine Finset.sum_congr rfl ?_
          intro P _
          congr 1; ext A
          simp only [fibF0, ℱ0, Finset.mem_filter]
          tauto
        rw [hsum0]
        have hpart : (ℱ.filter (fun A => e ∈ A)).card + (ℱ.filter (fun A => e ∉ A)).card = ℱ.card :=
          card_filter_add_not ℱ (fun A => e ∈ A)
        have hcompl : ((ℱ.filter (fun A => e ∉ A)).card : ℝ) / (ℱ.card : ℝ) = 1 - elemFreq ℱ e := by
          unfold elemFreq
          have hc : ((ℱ.filter (fun A => e ∉ A)).card : ℝ) =
              (ℱ.card : ℝ) - ((ℱ.filter (fun A => e ∈ A)).card : ℝ) := by
            have : ((ℱ.filter (fun A => e ∈ A)).card : ℝ) +
                ((ℱ.filter (fun A => e ∉ A)).card : ℝ) = (ℱ.card : ℝ) := by exact_mod_cast hpart
            linarith
          rw [hc]; field_simp [hF_ne]
        rw [hcompl]
        linarith [hfreq e he_U]
      -- Apply the Sharp Mean-Constrained Multivariate IID Entropy Bound:
      have hiid := mean_constrained_iid_entropy_bound hk hx₀0 hx₀1 hge
        Pset w val hw_nn hw_sum hval_mem hmean
      -- Relate RHS of `hiid` to `hinc_Ω` via conditioning concavity on fibers of `tupleUnion u`:
      let Uset := Fintype.piFinset (fun _ : Fin k => Pset)
      have htu_inter : ∀ v : Fin k → Finset α,
          tupleUnion v ∩ S' = tupleUnion (fun i => v i ∩ S') := by
        intro v; ext a
        simp [tupleUnion, Finset.mem_biUnion, and_comm, exists_and_left]
      have himg_eq : Ω.image (fun v => tupleUnion v ∩ S') = Uset.image tupleUnion := by
        ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩
          refine ⟨fun i => v i ∩ S', ?_, (htu_inter v).symm⟩
          rw [Fintype.mem_piFinset] at hv ⊢
          exact fun i => Finset.mem_image_of_mem _ (hv i)
        · rintro ⟨u, hu, rfl⟩
          rw [Fintype.mem_piFinset] at hu
          have hex : ∀ i : Fin k, ∃ A ∈ ℱ, A ∩ S' = u i :=
            fun i => Finset.mem_image.mp (hu i)
          choose v hv_mem hv_eq using hex
          refine ⟨v, Fintype.mem_piFinset.mpr hv_mem, ?_⟩
          rw [htu_inter]
          congr 1; funext i; exact hv_eq i
      have hcond_le :
          ∑ u ∈ Uset, (∏ i : Fin k, w (u i)) * binEntropy (∏ i : Fin k, val (u i)) ≤
            ∑ B ∈ Ω.image (fun v => tupleUnion v ∩ S'),
              (((Ω.filter (fun v => tupleUnion v ∩ S' = B)).card : ℝ) / (Ω.card : ℝ)) *
                binEntropy
                  (((Ω.filter (fun v => tupleUnion v ∩ S' = B ∧ e ∉ tupleUnion v)).card : ℝ) /
                    ((Ω.filter (fun v => tupleUnion v ∩ S' = B)).card : ℝ)) := by
        have hmaps : ∀ u ∈ Uset, tupleUnion u ∈ Ω.image (fun v => tupleUnion v ∩ S') := by
          rw [himg_eq]; exact fun u hu => Finset.mem_image_of_mem tupleUnion hu
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum ?_
        intro B hB
        let UsetB := Uset.filter (fun u => tupleUnion u = B)
        -- Product cell decomposition of `{v ∈ Ω | tupleUnion v ∩ S' = B}`:
        have hcell_card : ∀ u ∈ Uset,
            (Ω.filter (fun v => ∀ i : Fin k, v i ∩ S' = u i)).card =
              ∏ i : Fin k, (fibF (u i)).card := by
          intro u _
          have heq_set : Ω.filter (fun v => ∀ i : Fin k, v i ∩ S' = u i) =
              Fintype.piFinset (fun i : Fin k => fibF (u i)) := by
            ext v
            simp only [Ω, fibF, Finset.mem_filter, Fintype.mem_piFinset, forall_and]
          rw [heq_set, Fintype.card_piFinset]
        have hcell0_card : ∀ u ∈ Uset,
            (Ω.filter (fun v => (∀ i : Fin k, v i ∩ S' = u i) ∧ e ∉ tupleUnion v)).card =
              ∏ i : Fin k, (fibF0 (u i)).card := by
          intro u _
          have heq_set : Ω.filter (fun v => (∀ i : Fin k, v i ∩ S' = u i) ∧ e ∉ tupleUnion v) =
              Fintype.piFinset (fun i : Fin k => fibF0 (u i)) := by
            ext v
            simp only [Ω, fibF0, tupleUnion, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, forall_and]
          rw [heq_set, Fintype.card_piFinset]
        have hsum_cells :
            (Ω.filter (fun v => tupleUnion v ∩ S' = B)).card =
              ∑ u ∈ UsetB, ∏ i : Fin k, (fibF (u i)).card := by
          let ΩB := Ω.filter (fun v => tupleUnion v ∩ S' = B)
          have hfib := Finset.sum_card_fiberwise_eq_card_filter ΩB UsetB
            (fun v i => v i ∩ S')
          have htot : (ΩB.filter (fun v => (fun i => v i ∩ S') ∈ UsetB)) = ΩB := by
            refine Finset.filter_true_of_mem ?_
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvΩ, hvB⟩
            rw [Fintype.mem_piFinset] at hvΩ
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
              (fun i => Finset.mem_image_of_mem _ (hvΩ i)), ?_⟩
            rwa [← htu_inter]
          rw [htot] at hfib
          change ΩB.card = _
          rw [← hfib]
          refine Finset.sum_congr rfl ?_
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huUset, huB⟩
          rw [← hcell_card u huUset]
          congr 1; ext v
          simp only [ΩB, Finset.mem_filter, funext_iff]
          constructor
          · rintro ⟨⟨hvΩ, _⟩, hvu⟩; exact ⟨hvΩ, hvu⟩
          · rintro ⟨hvΩ, hvu⟩
            refine ⟨⟨hvΩ, ?_⟩, hvu⟩
            rw [htu_inter, ← huB]
            congr 1; funext i; exact hvu i
        have hsum_cells0 :
            (Ω.filter (fun v => tupleUnion v ∩ S' = B ∧ e ∉ tupleUnion v)).card =
              ∑ u ∈ UsetB, ∏ i : Fin k, (fibF0 (u i)).card := by
          let ΩB0 := Ω.filter (fun v => tupleUnion v ∩ S' = B ∧ e ∉ tupleUnion v)
          have hfib := Finset.sum_card_fiberwise_eq_card_filter ΩB0 UsetB
            (fun v i => v i ∩ S')
          have htot : (ΩB0.filter (fun v => (fun i => v i ∩ S') ∈ UsetB)) = ΩB0 := by
            refine Finset.filter_true_of_mem ?_
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvΩ, hvB, _⟩
            rw [Fintype.mem_piFinset] at hvΩ
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
              (fun i => Finset.mem_image_of_mem _ (hvΩ i)), ?_⟩
            rwa [← htu_inter]
          rw [htot] at hfib
          change ΩB0.card = _
          rw [← hfib]
          refine Finset.sum_congr rfl ?_
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huUset, huB⟩
          rw [← hcell0_card u huUset]
          congr 1; ext v
          simp only [ΩB0, Finset.mem_filter, funext_iff]
          constructor
          · rintro ⟨⟨hvΩ, _, hne_e⟩, hvu⟩; exact ⟨hvΩ, hvu, hne_e⟩
          · rintro ⟨hvΩ, hvu, hne_e⟩
            refine ⟨⟨hvΩ, ?_, hne_e⟩, hvu⟩
            rw [htu_inter, ← huB]
            congr 1; funext i; exact hvu i
        -- Apply Jensen concavity of `binEntropy` across `u ∈ UsetB`:
        let pB : ℝ := ((Ω.filter (fun v => tupleUnion v ∩ S' = B)).card : ℝ) / (Ω.card : ℝ)
        have hpB_pos : 0 < pB := by
          rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
          have hc_pos : 0 < (Ω.filter (fun u => tupleUnion u ∩ S' = tupleUnion v ∩ S')).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
          exact div_pos (by exact_mod_cast hc_pos) hΩ_pos
        have hpB_ne : pB ≠ 0 := ne_of_gt hpB_pos
        have hprod_w : ∀ u ∈ UsetB,
            ∏ i : Fin k, w (u i) = ((∏ i : Fin k, (fibF (u i)).card : ℕ) : ℝ) / (Ω.card : ℝ) := by
          intro u _
          dsimp [w]
          rw [Finset.prod_div_distrib, Nat.cast_prod, hΩ_card, Nat.cast_pow,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hprod_wv : ∀ u ∈ UsetB,
            (∏ i : Fin k, w (u i)) * (∏ i : Fin k, val (u i)) =
              ((∏ i : Fin k, (fibF0 (u i)).card : ℕ) : ℝ) / (Ω.card : ℝ) := by
          intro u hu
          have hu_mem : ∀ i : Fin k, u i ∈ Pset := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
          rw [← Finset.prod_mul_distrib]
          have hfac : ∀ i : Fin k, w (u i) * val (u i) =
              ((fibF0 (u i)).card : ℝ) / (ℱ.card : ℝ) := by
            intro i
            dsimp [w, val]
            have hne_i : ((fibF (u i)).card : ℝ) ≠ 0 :=
              ne_of_gt (by exact_mod_cast hfibF_pos (u i) (hu_mem i))
            field_simp [hF_ne, hne_i]
          simp_rw [hfac]
          rw [Finset.prod_div_distrib, Nat.cast_prod, hΩ_card, Nat.cast_pow,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsum_wB : ∑ u ∈ UsetB, (∏ i : Fin k, w (u i)) = pB := by
          rw [Finset.sum_congr rfl hprod_w, sum_div_eq, ← Nat.cast_sum, ← hsum_cells]
        let wt : (Fin k → Finset α) → ℝ := fun u => (∏ i : Fin k, w (u i)) / pB
        have hwt_nn : ∀ u ∈ UsetB, 0 ≤ wt u := by
          intro u hu
          have hu_mem : ∀ i : Fin k, u i ∈ Pset := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
          exact div_nonneg (Finset.prod_nonneg (fun i _ => hw_nn (u i) (hu_mem i))) (le_of_lt hpB_pos)
        have hwt_sum : ∑ u ∈ UsetB, wt u = 1 := by
          dsimp [wt]; rw [sum_div_eq, hsum_wB, div_self hpB_ne]
        have hprod_val_mem : ∀ u ∈ UsetB, (∏ i : Fin k, val (u i)) ∈ Icc 0 1 := by
          intro u hu
          have hu_mem : ∀ i : Fin k, u i ∈ Pset := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
          refine ⟨Finset.prod_nonneg (fun i _ => (hval_mem (u i) (hu_mem i)).1), ?_⟩
          have haux : ∀ T : Finset (Fin k), ∏ i ∈ T, val (u i) ≤ 1 := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | @insert m T' hm ihT =>
                rw [Finset.prod_insert hm]
                have h1 := (hval_mem (u m) (hu_mem m)).2
                have h0 := (hval_mem (u m) (hu_mem m)).1
                have hp0 : 0 ≤ ∏ i ∈ T', val (u i) :=
                  Finset.prod_nonneg (fun i _ => (hval_mem (u i) (hu_mem i)).1)
                nlinarith [mul_le_mul h1 ihT hp0 zero_le_one]
          exact haux Finset.univ
        have hjB := concaveOn_binEntropy.le_map_sum hwt_nn hwt_sum hprod_val_mem
        simp only [wt, smul_eq_mul] at hjB
        have hmul_pB := mul_le_mul_of_nonneg_left hjB (le_of_lt hpB_pos)
        have hlhs_B : pB * ∑ u ∈ UsetB, ((∏ i : Fin k, w (u i)) / pB) * binEntropy (∏ i : Fin k, val (u i)) =
            ∑ u ∈ UsetB, (∏ i : Fin k, w (u i)) * binEntropy (∏ i : Fin k, val (u i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro u _; field_simp [hpB_ne]
        have harg_B : (∑ u ∈ UsetB, ((∏ i : Fin k, w (u i)) / pB) * (∏ i : Fin k, val (u i))) =
            ((Ω.filter (fun v => tupleUnion v ∩ S' = B ∧ e ∉ tupleUnion v)).card : ℝ) /
              ((Ω.filter (fun v => tupleUnion v ∩ S' = B)).card : ℝ) := by
          have h1 : (∑ u ∈ UsetB, ((∏ i : Fin k, w (u i)) / pB) * (∏ i : Fin k, val (u i))) =
              (∑ u ∈ UsetB, (∏ i : Fin k, w (u i)) * (∏ i : Fin k, val (u i))) / pB := by
            rw [← sum_div_eq]
            refine Finset.sum_congr rfl ?_; intro u _; ring
          rw [h1, Finset.sum_congr rfl hprod_wv, sum_div_eq, ← Nat.cast_sum, ← hsum_cells0]
          dsimp [pB]
          have hcardB_ne : ((Ω.filter (fun v => tupleUnion v ∩ S' = B)).card : ℝ) ≠ 0 := by
            intro hz; apply hpB_ne; dsimp [pB]; rw [hz, zero_div]
          field_simp [hΩ_ne', hcardB_ne]
        rw [hlhs_B, harg_B] at hmul_pB
        exact hmul_pB
      -- Combine `hinc_F`, `hiid`, `hcond_le`, `hinc_Ω`, and `hih`:
      have hstep : entropyPowerRatio k x₀ *
            (unifMapEntropy ℱ (fun A => A ∩ insert e S') - unifMapEntropy ℱ (fun A => A ∩ S')) ≤
          unifMapEntropy Ω (fun v => tupleUnion v ∩ insert e S') -
            unifMapEntropy Ω (fun v => tupleUnion v ∩ S') := by
        rw [hinc_F, hinc_Ω]
        exact le_trans hiid hcond_le
      linarith

end TruthMines.ApproxUnionClosed
