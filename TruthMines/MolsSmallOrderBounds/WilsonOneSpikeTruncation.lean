import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import TruthMines.MolsSmallOrderBounds.EightHoleCertificates

/-!
# Wilson One-Spike Truncated Transversal Design and `7 ≤ maxMOLS 478`

This module proves two results unconditionally in Lean's kernel (`decide +kernel`):

1. **Self-Contained Verification of `9 ≤ maxMOLS 54`** (`oa54` of order `54` and width `11`):
   Formalizes the `12 × 11` binary-coarse ternary affine orthogonal array over `ZMod 2 × F_3^3`
   (Rosin, `arXiv:2611.16299`, Appendix Table `Order 54`) using explicit `6 × 6` left-inverse and
   dual-hyperplane witnesses over `ZMod 3`.
2. **Wilson One-Spike Truncated Transversal Design (`wilsonOneSpikeOA`) and `7 ≤ maxMOLS 478`**:
   Combines `holeGF9` (`OA(81, 9, 10)`), `oa53` (`OA(2809, 53, 9)` over `ZMod 53`), and the
   width-9 truncation of `oa54` (`OA(2916, 54, 9)`) via `478 = 53 * 9 + 1` to construct an
   `OrthogonalArray` of order `478` and width `9`, establishing the new world-record lower bound
   `7 ≤ maxMOLS 478` (improving `6` in Miller et al. 2024 and Rosin 2026).
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-! ## Section 1: Orthogonal Array Width Truncation, Zero-Row Normalization, and Wilson 1-Spike -/

/-- Restricting an `OrthogonalArray α n w'` to its first `w ≤ w'` columns. -/
def OrthogonalArray.truncateWidth {α : Type*} [Fintype α] {n w w' : ℕ}
    (hw : w ≤ w') (A : OrthogonalArray α n w') : OrthogonalArray α n w where
  entry := fun r c => A.entry r ⟨c.1, Nat.lt_of_lt_of_le c.2 hw⟩
  pair_bijective := fun i j hij =>
    A.pair_bijective ⟨i.1, Nat.lt_of_lt_of_le i.2 hw⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hw⟩
      (fun h => hij (Fin.ext (congrArg (fun z : Fin w' => z.1) h)))

/-- Relabeling each column of an `OrthogonalArray α (m + 1) w` by swapping `A.entry r₀ c` with `0`
so that the chosen base row `r₀` becomes identically `0`. -/
def OrthogonalArray.normalizeZeroRow {α : Type*} [Fintype α] {m w : ℕ}
    (A : OrthogonalArray α (m + 1) w) (r₀ : α) : OrthogonalArray α (m + 1) w where
  entry := fun r c => Equiv.swap (A.entry r₀ c) 0 (A.entry r c)
  pair_bijective := by
    intro i j hij
    let σi := Equiv.swap (A.entry r₀ i) 0
    let σj := Equiv.swap (A.entry r₀ j) 0
    exact (σi.prodCongr σj).bijective.comp (A.pair_bijective i j hij)

lemma OrthogonalArray.normalizeZeroRow_at_base {α : Type*} [Fintype α] {m w : ℕ}
    (A : OrthogonalArray α (m + 1) w) (r₀ : α) (c : Fin w) :
    (A.normalizeZeroRow r₀).entry r₀ c = 0 := by
  dsimp [OrthogonalArray.normalizeZeroRow]
  exact Equiv.swap_apply_left (A.entry r₀ c) 0

/-- Embedding `Fin (m + 1)` into `(Fin q × Fin m) ⊕ Unit` on coarse block `b : Fin q`. -/
def spikeSymbol {q m : ℕ} (b : Fin q) (z : Fin (m + 1)) : (Fin q × Fin m) ⊕ Unit :=
  Fin.cases (Sum.inr ()) (fun x : Fin m => Sum.inl (b, x)) z

lemma spikeSymbol_injective {q m : ℕ} (b : Fin q) :
    Function.Injective (spikeSymbol (m := m) b) := by
  intro z₁ z₂ hEq
  revert hEq
  refine Fin.cases ?_ ?_ z₁
  · refine Fin.cases ?_ ?_ z₂
    · intro _; rfl
    · intro x₂ h; simp [spikeSymbol] at h
  · intro x₁
    refine Fin.cases ?_ ?_ z₂
    · intro h; simp [spikeSymbol] at h
    · intro x₂ h
      simp only [spikeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      exact congrArg Fin.succ h

lemma spikeSymbol_block_eq_of_ne_zero {q m : ℕ} {b₁ b₂ : Fin q}
    {z₁ z₂ : Fin (m + 1)} (hz₁ : z₁ ≠ 0)
    (hEq : spikeSymbol b₁ z₁ = spikeSymbol b₂ z₂) : b₁ = b₂ := by
  revert hz₁ hEq
  refine Fin.cases (fun h => (h rfl).elim) ?_ z₁
  intro x₁ _
  refine Fin.cases ?_ ?_ z₂
  · intro h; simp [spikeSymbol] at h
  · intro x₂ h
    simp only [spikeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.1

/-- **Wilson One-Spike Truncated Transversal Design (`n = m * q + 1`)**:
Given a master `OrthogonalArray μ q (k + 3)`, a block array `Am : OrthogonalArray α m (k + 2)`,
and a spiked-block array `Amp1 : OrthogonalArray β (m + 1) (k + 2)` with a constant-zero row `r₀`,
selecting a single spike symbol in the `(k + 3)`-rd column of `Master` yields an `OrthogonalArray`
of order `m * q + 1` and width `k + 2`. -/
noncomputable def wilsonOneSpikeOA
    {μ α β : Type*} [Fintype μ] [DecidableEq μ] [Fintype α] [Fintype β] [DecidableEq β]
    {q m k : ℕ} (hq : 2 ≤ q)
    (Master : OrthogonalArray μ q (k + 3))
    (Am : OrthogonalArray α m (k + 2))
    (Amp1 : OrthogonalArray β (m + 1) (k + 2)) (r₀ : β)
    (hAmp1₀ : ∀ c : Fin (k + 2), Amp1.entry r₀ c = 0) :
    OrthogonalArray
      (({u : μ // Master.entry u ⟨k + 2, by omega⟩ ≠ ⟨0, by omega⟩} × α) ⊕
       ({u : μ // Master.entry u ⟨k + 2, by omega⟩ = ⟨0, by omega⟩} × {s : β // s ≠ r₀}) ⊕
       Unit)
      (m * q + 1) (k + 2) := by
  classical
  let last : Fin (k + 3) := ⟨k + 2, by omega⟩
  let spike : Fin q := ⟨0, by omega⟩
  let c₀ : Fin (k + 3) := ⟨0, by omega⟩
  have hc0_last : c₀ ≠ last := by
    intro h; have hv : 0 = k + 2 := congrArg Fin.val h; omega
  let μ_off := {u : μ // Master.entry u last ≠ spike}
  let μ_on := {u : μ // Master.entry u last = spike}
  have hcardμ : Fintype.card μ = q * q := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_of_bijective (Master.pair_bijective c₀ last hc0_last)
  have hon_bij : Function.Bijective (fun u : μ_on => Master.entry u.1 c₀) := by
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ hEq
      apply Subtype.ext
      apply (Master.pair_bijective c₀ last hc0_last).1
      exact Prod.ext hEq (u₁.2.trans u₂.2.symm)
    · intro b
      obtain ⟨u, hu⟩ := (Master.pair_bijective c₀ last hc0_last).2 (b, spike)
      exact ⟨⟨u, congrArg Prod.snd hu⟩, congrArg Prod.fst hu⟩
  have hcardOn : Fintype.card μ_on = q := by
    simpa [Fintype.card_fin] using Fintype.card_of_bijective hon_bij
  have hcardOff : Fintype.card μ_off = q * q - q := by
    have hsum : Fintype.card (μ_on ⊕ μ_off) = Fintype.card μ :=
      Fintype.card_congr (Equiv.sumCompl (fun u : μ => Master.entry u last = spike))
    rw [Fintype.card_sum, hcardOn, hcardμ] at hsum
    omega
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : 0 = 1 := congrArg Fin.val h; omega
  have hcardα : Fintype.card α = m * m := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_of_bijective (Am.pair_bijective ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
  have hcardβ : Fintype.card β = (m + 1) * (m + 1) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_of_bijective (Amp1.pair_bijective ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
  have hcardβSub : Fintype.card {s : β // s ≠ r₀} = (m + 1) * (m + 1) - 1 := by
    rw [Fintype.card_subtype_compl, hcardβ, Fintype.card_unique]
  let Sym := (Fin q × Fin m) ⊕ Unit
  have hcardSym : Fintype.card Sym = m * q + 1 := by
    dsimp [Sym]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit]
    ring
  let symEquiv : Sym ≃ Fin (m * q + 1) := Fintype.equivFinOfCardEq hcardSym
  let Row := (μ_off × α) ⊕ (μ_on × {s : β // s ≠ r₀}) ⊕ Unit
  have hcardRow : Fintype.card Row = Fintype.card (Sym × Sym) := by
    rw [Fintype.card_prod, hcardSym]
    dsimp [Row]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      hcardOff, hcardα, hcardOn, hcardβSub, Fintype.card_unit]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
    have hq_sub : (q' + 2) * (q' + 2) - (q' + 2) = (q' + 2) * (q' + 1) := by
      have : (q' + 2) * (q' + 2) = (q' + 2) * (q' + 1) + (q' + 2) := by ring
      omega
    have hm_sub : (m + 1) * (m + 1) - 1 = m * m + 2 * m := by
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega
    rw [hq_sub, hm_sub]
    ring
  let castCol (c : Fin (k + 2)) : Fin (k + 3) := ⟨c.1, by omega⟩
  have hcast_ne_last : ∀ c : Fin (k + 2), castCol c ≠ last := by
    intro c h; have hv : c.1 = k + 2 := congrArg Fin.val h; omega
  let rawEntry : Row → Fin (k + 2) → Sym
    | Sum.inl (u, r), c => Sum.inl (Master.entry u.1 (castCol c), Am.entry r c)
    | Sum.inr (Sum.inl (u, s)), c => spikeSymbol (Master.entry u.1 (castCol c)) (Amp1.entry s.1 c)
    | Sum.inr (Sum.inr ()), _ => Sum.inr ()
  refine { entry := fun x c => symEquiv (rawEntry x c), pair_bijective := ?_ }
  intro i j hij
  have hij_cast : castCol i ≠ castCol j := fun h => hij (Fin.ext (congrArg (fun z : Fin (k + 3) => z.1) h))
  let rawPair : Row → Sym × Sym := fun x => (rawEntry x i, rawEntry x j)
  have hnot_both_zero : ∀ s : {s : β // s ≠ r₀},
      ¬ (Amp1.entry s.1 i = 0 ∧ Amp1.entry s.1 j = 0) := by
    intro s ⟨hi0, hj0⟩
    apply s.2
    apply (Amp1.pair_bijective i j hij).1
    exact Prod.ext (hi0.trans (hAmp1₀ i).symm) (hj0.trans (hAmp1₀ j).symm)
  have hno_cross_off_on : ∀ (u₁ : μ_off) (r₁ : α) (u₂ : μ_on) (s₂ : {s : β // s ≠ r₀}),
      ¬ (rawEntry (Sum.inl (u₁, r₁)) i = rawEntry (Sum.inr (Sum.inl (u₂, s₂))) i ∧
         rawEntry (Sum.inl (u₁, r₁)) j = rawEntry (Sum.inr (Sum.inl (u₂, s₂))) j) := by
    intro u₁ r₁ u₂ s₂ ⟨hi, hj⟩
    dsimp [rawEntry] at hi hj
    have hbi : Master.entry u₁.1 (castCol i) = Master.entry u₂.1 (castCol i) := by
      revert hi
      refine Fin.cases ?_ ?_ (Amp1.entry s₂.1 i)
      · intro h; simp [spikeSymbol] at h
      · intro x h
        dsimp [spikeSymbol] at h
        exact congrArg Prod.fst (Sum.inl.inj h)
    have hbj : Master.entry u₁.1 (castCol j) = Master.entry u₂.1 (castCol j) := by
      revert hj
      refine Fin.cases ?_ ?_ (Amp1.entry s₂.1 j)
      · intro h; simp [spikeSymbol] at h
      · intro x h
        dsimp [spikeSymbol] at h
        exact congrArg Prod.fst (Sum.inl.inj h)
    have hu : u₁.1 = u₂.1 :=
      (Master.pair_bijective (castCol i) (castCol j) hij_cast).1 (Prod.ext hbi hbj)
    exact u₁.2 (hu ▸ u₂.2)
  have hno_cross_on_inf : ∀ (u : μ_on) (s : {s : β // s ≠ r₀}),
      ¬ (rawEntry (Sum.inr (Sum.inl (u, s))) i = Sum.inr () ∧
         rawEntry (Sum.inr (Sum.inl (u, s))) j = Sum.inr ()) := by
    intro u s ⟨hi, hj⟩
    dsimp [rawEntry] at hi hj
    have hi0 : Amp1.entry s.1 i = 0 := by
      revert hi
      refine Fin.cases (fun _ => rfl) ?_ (Amp1.entry s.1 i)
      intro x h; simp [spikeSymbol] at h
    have hj0 : Amp1.entry s.1 j = 0 := by
      revert hj
      refine Fin.cases (fun _ => rfl) ?_ (Amp1.entry s.1 j)
      intro x h; simp [spikeSymbol] at h
    exact hnot_both_zero s ⟨hi0, hj0⟩
  have hraw_inj : Function.Injective rawPair := by
    intro x₁ x₂ hEq
    have hi : rawEntry x₁ i = rawEntry x₂ i := congrArg Prod.fst hEq
    have hj : rawEntry x₁ j = rawEntry x₂ j := congrArg Prod.snd hEq
    rcases x₁ with ⟨u₁, r₁⟩ | (⟨u₁, s₁⟩ | ⟨⟨⟩⟩) <;>
      rcases x₂ with ⟨u₂, r₂⟩ | (⟨u₂, s₂⟩ | ⟨⟨⟩⟩)
    · dsimp [rawEntry] at hi hj
      have hi' := Prod.mk.inj (Sum.inl.inj hi)
      have hj' := Prod.mk.inj (Sum.inl.inj hj)
      have hu : u₁.1 = u₂.1 :=
        (Master.pair_bijective (castCol i) (castCol j) hij_cast).1 (Prod.ext hi'.1 hj'.1)
      have hr : r₁ = r₂ :=
        (Am.pair_bijective i j hij).1 (Prod.ext hi'.2 hj'.2)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext hu) hr)
    · exfalso; exact hno_cross_off_on u₁ r₁ u₂ s₂ ⟨hi, hj⟩
    · dsimp [rawEntry] at hi; nomatch hi
    · exfalso; exact hno_cross_off_on u₂ r₂ u₁ s₁ ⟨hi.symm, hj.symm⟩
    · dsimp [rawEntry] at hi hj
      have hu : u₁.1 = u₂.1 := by
        by_cases hzi : Amp1.entry s₁.1 i = 0
        · have hzj : Amp1.entry s₁.1 j ≠ 0 := fun h => hnot_both_zero s₁ ⟨hzi, h⟩
          have hbj : Master.entry u₁.1 (castCol j) = Master.entry u₂.1 (castCol j) :=
            spikeSymbol_block_eq_of_ne_zero hzj hj
          exact (Master.pair_bijective (castCol j) last (hcast_ne_last j)).1
            (Prod.ext hbj (u₁.2.trans u₂.2.symm))
        · have hbi : Master.entry u₁.1 (castCol i) = Master.entry u₂.1 (castCol i) :=
            spikeSymbol_block_eq_of_ne_zero hzi hi
          exact (Master.pair_bijective (castCol i) last (hcast_ne_last i)).1
            (Prod.ext hbi (u₁.2.trans u₂.2.symm))
      have hu' : u₁ = u₂ := Subtype.ext hu
      subst hu'
      have hsi : Amp1.entry s₁.1 i = Amp1.entry s₂.1 i :=
        spikeSymbol_injective (Master.entry u₁.1 (castCol i)) hi
      have hsj : Amp1.entry s₁.1 j = Amp1.entry s₂.1 j :=
        spikeSymbol_injective (Master.entry u₁.1 (castCol j)) hj
      have hs : s₁.1 = s₂.1 := (Amp1.pair_bijective i j hij).1 (Prod.ext hsi hsj)
      exact congrArg (fun t => Sum.inr (Sum.inl (u₁, t))) (Subtype.ext hs)
    · exfalso; exact hno_cross_on_inf u₁ s₁ ⟨hi, hj⟩
    · dsimp [rawEntry] at hi; nomatch hi
    · exfalso; exact hno_cross_on_inf u₂ s₂ ⟨hi.symm, hj.symm⟩
    · rfl
  have hraw_bij : Function.Bijective rawPair :=
    (Fintype.bijective_iff_injective_and_card rawPair).mpr ⟨hraw_inj, hcardRow⟩
  exact (symEquiv.prodCongr symEquiv).bijective.comp hraw_bij

theorem le_maxMOLS_of_wilsonOneSpike
    {μ α β : Type*} [Fintype μ] [DecidableEq μ] [Fintype α] [Fintype β] [DecidableEq β]
    {q m k : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (Master : OrthogonalArray μ q (k + 3))
    (Am : OrthogonalArray α m (k + 2))
    (Amp1 : OrthogonalArray β (m + 1) (k + 2)) (r₀ : β)
    (hAmp1₀ : ∀ c : Fin (k + 2), Amp1.entry r₀ c = 0) :
    k ≤ maxMOLS (m * q + 1) := by
  have hn2 : 2 ≤ m * q + 1 := by
    have : 1 * 2 ≤ m * q := Nat.mul_le_mul hm hq
    omega
  exact (wilsonOneSpikeOA hq Master Am Amp1 r₀ hAmp1₀).le_maxMOLS hn2

/-! ## Section 2: Prime Field `OA(2809, 53, 9)` over `ZMod 53` -/

private instance primeFact53 : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩

private def slopes53 (s : Fin 7) : ZMod 53 := (s.1 + 1 : ℕ)

private lemma slopes53_nz : ∀ s : Fin 7, slopes53 s ≠ 0 := by
  decide +kernel

private lemma slopes53_inj : Function.Injective slopes53 := by
  intro a b; revert a b; decide +kernel

noncomputable def oa53 : OrthogonalArray (ZMod 53 × ZMod 53) 53 9 :=
  fieldProjectiveOA (Equiv.refl (Fin 53)) slopes53 slopes53_nz slopes53_inj

/-! ## Section 3: Self-Contained Verification of `OA(2916, 54, 11)` and `9 ≤ maxMOLS 54` -/

abbrev Vec3F3 := ZMod 3 × ZMod 3 × ZMod 3
abbrev Vec5F3 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
abbrev Vec6F3 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
abbrev Mat3x5F3 := Vec5F3 × Vec5F3 × Vec5F3

private def dot5 (a x : Vec5F3) : ZMod 3 :=
  a.1 * x.1 + a.2.1 * x.2.1 + a.2.2.1 * x.2.2.1 + a.2.2.2.1 * x.2.2.2.1 + a.2.2.2.2 * x.2.2.2.2

private def dot6 (u y : Vec6F3) : ZMod 3 :=
  u.1 * y.1 + u.2.1 * y.2.1 + u.2.2.1 * y.2.2.1 +
    u.2.2.2.1 * y.2.2.2.1 + u.2.2.2.2.1 * y.2.2.2.2.1 + u.2.2.2.2.2 * y.2.2.2.2.2

private def applyMat3x5 (M : Mat3x5F3) (x : Vec5F3) (c : Vec3F3) : Vec3F3 :=
  (c.1 + dot5 M.1 x, c.2.1 + dot5 M.2.1 x, c.2.2 + dot5 M.2.2 x)

private def decodeVec6 (code : ℕ) : Vec6F3 :=
  (((code % 3 : ℕ) : ZMod 3),
   (((code / 3) % 3 : ℕ) : ZMod 3),
   (((code / 9) % 3 : ℕ) : ZMod 3),
   (((code / 27) % 3 : ℕ) : ZMod 3),
   (((code / 81) % 3 : ℕ) : ZMod 3),
   (((code / 243) % 3 : ℕ) : ZMod 3))

abbrev Wit6Nat := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def H54 (r : Fin 12) (c : Fin 11) : Fin 2 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 5 then
    if rr ≤ 2 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 0) else (if cc ≤ 4 then (if cc ≤ 3 then 0 else 0) else 0)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 0 else 0) else 0) else (if cc ≤ 9 then 0 else 0)))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 1 else 1) else 0) else (if cc ≤ 4 then (if cc ≤ 3 then 1 else 1) else 1)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 0 else 0) else 0) else (if cc ≤ 9 then 1 else 0)))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 1 else 1) else 0) else (if cc ≤ 4 then (if cc ≤ 3 then 0 else 0) else 1)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 0 else 1) else 1) else (if cc ≤ 9 then 0 else 1)))
    else
      if rr ≤ 4 then
        if rr ≤ 3 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 1) else (if cc ≤ 4 then (if cc ≤ 3 then 0 else 1) else 1)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 0 else 1) else 1) else (if cc ≤ 9 then 1 else 0)))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 1 else 0) else 0) else (if cc ≤ 4 then (if cc ≤ 3 then 0 else 1) else 0)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 1 else 1) else 0) else (if cc ≤ 9 then 1 else 1)))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 1 else 0) else 1) else (if cc ≤ 4 then (if cc ≤ 3 then 1 else 1) else 0)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 0 else 0) else 1) else (if cc ≤ 9 then 0 else 1)))
  else
    if rr ≤ 8 then
      if rr ≤ 7 then
        if rr ≤ 6 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 1 else 1) else 1) else (if cc ≤ 4 then (if cc ≤ 3 then 0 else 0) else 0)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 1 else 0) else 1) else (if cc ≤ 9 then 1 else 0)))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 0) else 0) else (if cc ≤ 4 then (if cc ≤ 3 then 1 else 0) else 1)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 1 else 0) else 1) else (if cc ≤ 9 then 1 else 1)))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 1) else (if cc ≤ 4 then (if cc ≤ 3 then 1 else 0) else 0)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 0 else 1) else 0) else (if cc ≤ 9 then 1 else 1)))
    else
      if rr ≤ 10 then
        if rr ≤ 9 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 1) else (if cc ≤ 4 then (if cc ≤ 3 then 0 else 1) else 1)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 1 else 0) else 0) else (if cc ≤ 9 then 0 else 1)))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 1 else 0) else 1) else (if cc ≤ 4 then (if cc ≤ 3 then 1 else 0) else 1)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 1 else 1) else 0) else (if cc ≤ 9 then 0 else 0)))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then 0 else 1) else 0) else (if cc ≤ 4 then (if cc ≤ 3 then 1 else 1) else 0)) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then 1 else 1) else 1) else (if cc ≤ 9 then 0 else 0)))

private def C54 (r : Fin 12) (c : Fin 11) : Vec3F3 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 5 then
    if rr ≤ 2 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 1, 2) else (0, 1, 2)) else (0, 1, 2)) else (if cc ≤ 4 then (if cc ≤ 3 then (0, 1, 2) else (0, 1, 2)) else (0, 1, 2))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (0, 1, 2) else (0, 1, 2)) else (0, 1, 2)) else (if cc ≤ 9 then (0, 1, 2) else (0, 1, 2))))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (1, 1, 0) else (1, 1, 0)) else (1, 0, 2)) else (if cc ≤ 4 then (if cc ≤ 3 then (1, 0, 0) else (1, 1, 1)) else (2, 2, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (2, 0, 2) else (0, 1, 0)) else (0, 0, 0)) else (if cc ≤ 9 then (0, 0, 0) else (0, 0, 0))))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (1, 1, 1) else (2, 2, 0)) else (2, 0, 2)) else (if cc ≤ 4 then (if cc ≤ 3 then (0, 1, 0) else (0, 0, 0)) else (0, 0, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (0, 0, 0) else (1, 1, 0)) else (1, 1, 0)) else (if cc ≤ 9 then (1, 0, 2) else (1, 0, 0))))
    else
      if rr ≤ 4 then
        if rr ≤ 3 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 1, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (0, 0, 0) else (1, 1, 0)) else (1, 1, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (1, 0, 2) else (1, 0, 0)) else (1, 1, 1)) else (if cc ≤ 9 then (2, 2, 0) else (2, 0, 2))))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (2, 2, 0) else (2, 0, 2)) else (0, 1, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (1, 1, 0) else (1, 1, 0)) else (1, 0, 2)) else (if cc ≤ 9 then (1, 0, 0) else (1, 1, 1))))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (1, 1, 0) else (1, 0, 2)) else (1, 0, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (1, 1, 1) else (2, 2, 0)) else (2, 0, 2))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (0, 1, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 9 then (0, 0, 0) else (1, 1, 0))))
  else
    if rr ≤ 8 then
      if rr ≤ 7 then
        if rr ≤ 6 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (1, 0, 0) else (1, 1, 1)) else (2, 2, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (2, 0, 2) else (0, 1, 0)) else (0, 0, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (0, 0, 0) else (0, 0, 0)) else (1, 1, 0)) else (if cc ≤ 9 then (1, 1, 0) else (1, 0, 2))))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (2, 0, 2) else (0, 1, 0)) else (0, 0, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (0, 0, 0) else (0, 0, 0)) else (1, 1, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (1, 1, 0) else (1, 0, 2)) else (1, 0, 0)) else (if cc ≤ 9 then (1, 1, 1) else (2, 2, 0))))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (1, 0, 2) else (1, 0, 0)) else (1, 1, 1)) else (if cc ≤ 4 then (if cc ≤ 3 then (2, 2, 0) else (2, 0, 2)) else (0, 1, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 9 then (1, 1, 0) else (1, 1, 0))))
    else
      if rr ≤ 10 then
        if rr ≤ 9 then
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (1, 1, 0)) else (1, 1, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (1, 0, 2) else (1, 0, 0)) else (1, 1, 1))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (2, 2, 0) else (2, 0, 2)) else (0, 1, 0)) else (if cc ≤ 9 then (0, 0, 0) else (0, 0, 0))))
        else
          (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 0)) else (1, 1, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (1, 1, 0) else (1, 0, 2)) else (1, 0, 0))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (1, 1, 1) else (2, 2, 0)) else (2, 0, 2)) else (if cc ≤ 9 then (0, 1, 0) else (0, 0, 0))))
      else
        (if cc ≤ 5 then (if cc ≤ 2 then (if cc ≤ 1 then (if cc ≤ 0 then (0, 0, 0) else (0, 0, 0)) else (0, 0, 0)) else (if cc ≤ 4 then (if cc ≤ 3 then (1, 1, 0) else (1, 1, 0)) else (1, 0, 2))) else (if cc ≤ 8 then (if cc ≤ 7 then (if cc ≤ 6 then (1, 0, 0) else (1, 1, 1)) else (2, 2, 0)) else (if cc ≤ 9 then (2, 0, 2) else (0, 1, 0))))

private def A54 (r : Fin 11) (c : Fin 2) : Mat3x5F3 :=
  let rr := r.1
  let cc := c.1
  if rr ≤ 5 then
    if rr ≤ 2 then
      if rr ≤ 1 then
        if rr ≤ 0 then
          (if cc ≤ 0 then ((0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)) else ((0, 1, 1, 0, 0), (0, 2, 0, 1, 0), (0, 1, 0, 0, 1)))
        else
          (if cc ≤ 0 then ((0, 2, 1, 1, 2), (1, 0, 2, 1, 1), (0, 1, 0, 2, 1)) else ((2, 0, 2, 0, 1), (2, 2, 1, 2, 2), (2, 2, 1, 1, 0)))
      else
        (if cc ≤ 0 then ((2, 0, 2, 1, 0), (2, 2, 0, 2, 1), (1, 2, 2, 0, 2)) else ((2, 2, 0, 1, 1), (2, 0, 2, 2, 0), (1, 1, 0, 0, 0)))
    else
      if rr ≤ 4 then
        if rr ≤ 3 then
          (if cc ≤ 0 then ((0, 1, 2, 0, 1), (2, 0, 1, 2, 0), (2, 2, 0, 1, 2)) else ((1, 0, 2, 1, 2), (1, 1, 1, 1, 2), (0, 1, 0, 2, 0)))
        else
          (if cc ≤ 0 then ((2, 0, 0, 0, 1), (1, 2, 0, 0, 0), (1, 1, 2, 0, 0)) else ((2, 0, 0, 1, 2), (1, 2, 0, 2, 2), (1, 1, 2, 1, 1)))
      else
        (if cc ≤ 0 then ((2, 1, 1, 2, 0), (2, 2, 1, 1, 2), (0, 2, 2, 1, 1)) else ((0, 2, 0, 2, 2), (1, 1, 2, 1, 0), (1, 0, 1, 1, 0)))
  else
    if rr ≤ 8 then
      if rr ≤ 7 then
        if rr ≤ 6 then
          (if cc ≤ 0 then ((0, 0, 1, 2, 2), (1, 0, 0, 1, 2), (2, 1, 0, 0, 1)) else ((0, 1, 0, 1, 2), (1, 2, 1, 2, 2), (2, 2, 2, 2, 1)))
        else
          (if cc ≤ 0 then ((2, 1, 2, 1, 0), (2, 2, 1, 2, 1), (1, 2, 2, 1, 2)) else ((0, 0, 0, 1, 2), (1, 0, 0, 2, 2), (2, 1, 0, 1, 1)))
      else
        (if cc ≤ 0 then ((2, 2, 0, 2, 0), (2, 2, 2, 0, 2), (0, 2, 2, 2, 0)) else ((1, 2, 2, 2, 0), (0, 2, 0, 0, 2), (2, 2, 1, 2, 0)))
    else
      if rr ≤ 9 then
        (if cc ≤ 0 then ((2, 2, 1, 0, 2), (0, 2, 2, 1, 0), (0, 0, 2, 2, 1)) else ((1, 0, 1, 2, 2), (1, 1, 2, 2, 0), (2, 1, 2, 1, 1)))
      else
        (if cc ≤ 0 then ((0, 0, 1, 0, 1), (2, 0, 0, 1, 0), (2, 2, 0, 0, 1)) else ((0, 1, 1, 1, 1), (2, 2, 0, 0, 0), (2, 0, 0, 1, 1)))

private def wit54ByIdx (k : ℕ) : Wit6Nat :=
  if k ≤ 241 then
    if k ≤ 120 then
      if k ≤ 60 then
        if k ≤ 30 then
          if k ≤ 15 then
            if k ≤ 7 then
              if k ≤ 3 then
                if k ≤ 1 then
                  if k ≤ 0 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 2 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 5 then
                  if k ≤ 4 then
                    (375, 264, 270, 3, 9, 541)
                  else
                    (65, 353, 1, 576, 9, 426)
                else
                  if k ≤ 6 then
                    (375, 501, 270, 495, 246, 76)
                  else
                    (684, 426, 204, 429, 591, 703)
            else
              if k ≤ 11 then
                if k ≤ 9 then
                  if k ≤ 8 then
                    (59, 328, 1, 3, 459, 603)
                  else
                    (713, 613, 1, 288, 9, 552)
                else
                  if k ≤ 10 then
                    (177, 603, 654, 606, 459, 562)
                  else
                    (713, 613, 468, 145, 479, 552)
              else
                if k ≤ 13 then
                  if k ≤ 12 then
                    (351, 480, 435, 3, 9, 628)
                  else
                    (468, 246, 435, 3, 9, 628)
                else
                  if k ≤ 14 then
                    (351, 609, 63, 603, 462, 418)
                  else
                    (280, 191, 137, 677, 145, 246)
          else
            if k ≤ 23 then
              if k ≤ 19 then
                if k ≤ 17 then
                  if k ≤ 16 then
                    (63, 225, 693, 3, 9, 388)
                  else
                    (75, 225, 690, 3, 9, 400)
                else
                  if k ≤ 18 then
                    (207, 126, 549, 129, 234, 406)
                  else
                    (192, 126, 546, 129, 234, 418)
              else
                if k ≤ 21 then
                  if k ≤ 20 then
                    (549, 147, 675, 3, 9, 379)
                  else
                    (723, 78, 606, 3, 9, 484)
                else
                  if k ≤ 22 then
                    (654, 147, 675, 150, 195, 268)
                  else
                    (654, 78, 606, 72, 48, 406)
            else
              if k ≤ 27 then
                if k ≤ 25 then
                  if k ≤ 24 then
                    (96, 330, 39, 3, 9, 79)
                  else
                    (542, 330, 1, 3, 378, 684)
                else
                  if k ≤ 26 then
                    (495, 651, 39, 654, 339, 400)
                  else
                    (416, 684, 397, 720, 378, 75)
              else
                if k ≤ 29 then
                  if k ≤ 28 then
                    (126, 324, 282, 3, 9, 565)
                  else
                    (126, 324, 1, 36, 9, 75)
                else
                  (450, 324, 282, 327, 657, 484)
        else
          if k ≤ 45 then
            if k ≤ 38 then
              if k ≤ 34 then
                if k ≤ 32 then
                  if k ≤ 31 then
                    (450, 324, 649, 684, 657, 723)
                  else
                    (426, 633, 210, 3, 9, 151)
                else
                  if k ≤ 33 then
                    (298, 180, 1, 360, 9, 723)
                  else
                    (603, 633, 387, 636, 438, 151)
              else
                if k ≤ 36 then
                  if k ≤ 35 then
                    (493, 543, 277, 546, 438, 90)
                  else
                    (387, 429, 501, 3, 9, 265)
                else
                  if k ≤ 37 then
                    (426, 270, 612, 3, 9, 469)
                  else
                    (237, 429, 165, 423, 588, 658)
            else
              if k ≤ 42 then
                if k ≤ 40 then
                  if k ≤ 39 then
                    (237, 270, 153, 273, 549, 658)
                  else
                    (165, 582, 45, 3, 9, 64)
                else
                  if k ≤ 41 then
                    (498, 429, 594, 3, 9, 460)
                  else
                    (515, 47, 65, 596, 73, 426)
              else
                if k ≤ 44 then
                  if k ≤ 43 then
                    (498, 429, 594, 423, 588, 67)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 53 then
              if k ≤ 49 then
                if k ≤ 47 then
                  if k ≤ 46 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 48 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 51 then
                  if k ≤ 50 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 52 then
                    (411, 267, 279, 717, 459, 541)
                  else
                    (397, 200, 10, 595, 650, 426)
            else
              if k ≤ 57 then
                if k ≤ 55 then
                  if k ≤ 54 then
                    (666, 267, 516, 480, 459, 76)
                  else
                    (666, 576, 516, 555, 561, 703)
                else
                  if k ≤ 56 then
                    (351, 331, 460, 28, 84, 603)
                  else
                    (225, 145, 10, 631, 495, 552)
              else
                if k ≤ 59 then
                  if k ≤ 58 then
                    (351, 480, 141, 681, 687, 562)
                  else
                    (371, 650, 596, 407, 236, 552)
                else
                  (321, 483, 444, 705, 267, 628)
      else
        if k ≤ 90 then
          if k ≤ 75 then
            if k ≤ 68 then
              if k ≤ 64 then
                if k ≤ 62 then
                  if k ≤ 61 then
                    (321, 249, 444, 615, 357, 628)
                  else
                    (321, 483, 444, 252, 267, 418)
                else
                  if k ≤ 63 then
                    (558, 622, 198, 424, 649, 246)
                  else
                    (612, 228, 675, 48, 153, 388)
              else
                if k ≤ 66 then
                  if k ≤ 65 then
                    (597, 228, 699, 36, 150, 400)
                  else
                    (711, 228, 675, 165, 171, 406)
                else
                  if k ≤ 67 then
                    (723, 228, 699, 180, 168, 418)
                  else
                    (30, 150, 684, 291, 483, 379)
            else
              if k ≤ 72 then
                if k ≤ 70 then
                  if k ≤ 69 then
                    (204, 72, 615, 360, 378, 484)
                  else
                    (96, 207, 627, 468, 483, 268)
                else
                  if k ≤ 71 then
                    (165, 42, 627, 399, 378, 406)
                  else
                    (273, 324, 48, 186, 573, 79)
              else
                if k ≤ 74 then
                  if k ≤ 73 then
                    (602, 324, 379, 274, 247, 684)
                  else
                    (195, 324, 369, 186, 165, 400)
                else
                  (587, 324, 694, 307, 280, 75)
          else
            if k ≤ 83 then
              if k ≤ 79 then
                if k ≤ 77 then
                  if k ≤ 76 then
                    (507, 327, 291, 228, 639, 565)
                  else
                    (307, 360, 10, 180, 639, 75)
                else
                  if k ≤ 78 then
                    (426, 651, 210, 228, 234, 484)
                  else
                    (631, 36, 334, 261, 234, 723)
              else
                if k ≤ 81 then
                  if k ≤ 80 then
                    (336, 636, 192, 576, 39, 151)
                  else
                    (693, 270, 10, 146, 614, 723)
                else
                  if k ≤ 82 then
                    (336, 450, 501, 33, 39, 151)
                  else
                    (246, 270, 706, 56, 224, 90)
            else
              if k ≤ 87 then
                if k ≤ 85 then
                  if k ≤ 84 then
                    (615, 423, 510, 696, 282, 265)
                  else
                    (708, 273, 594, 576, 402, 469)
                else
                  if k ≤ 86 then
                    (438, 582, 510, 276, 282, 658)
                  else
                    (438, 543, 594, 387, 402, 658)
              else
                if k ≤ 89 then
                  if k ≤ 88 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
        else
          if k ≤ 105 then
            if k ≤ 98 then
              if k ≤ 94 then
                if k ≤ 92 then
                  if k ≤ 91 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 93 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 96 then
                  if k ≤ 95 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 97 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 102 then
                if k ≤ 100 then
                  if k ≤ 99 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (351, 219, 657, 306, 555, 541)
                else
                  if k ≤ 101 then
                    (623, 549, 657, 306, 407, 426)
                  else
                    (351, 711, 165, 543, 318, 76)
              else
                if k ≤ 104 then
                  if k ≤ 103 then
                    (696, 402, 267, 159, 318, 703)
                  else
                    (440, 359, 301, 649, 467, 603)
                else
                  (173, 695, 505, 649, 560, 552)
          else
            if k ≤ 113 then
              if k ≤ 109 then
                if k ≤ 107 then
                  if k ≤ 106 then
                    (180, 99, 495, 330, 207, 562)
                  else
                    (173, 82, 505, 144, 190, 552)
                else
                  if k ≤ 108 then
                    (363, 126, 675, 420, 633, 628)
                  else
                    (480, 126, 549, 384, 633, 628)
              else
                if k ≤ 111 then
                  if k ≤ 110 then
                    (363, 708, 675, 48, 633, 418)
                  else
                    (46, 74, 604, 676, 387, 246)
                else
                  if k ≤ 112 then
                    (75, 168, 504, 408, 402, 388)
                  else
                    (60, 183, 489, 420, 378, 400)
            else
              if k ≤ 117 then
                if k ≤ 115 then
                  if k ≤ 114 then
                    (192, 150, 603, 291, 402, 406)
                  else
                    (204, 138, 615, 276, 378, 418)
                else
                  if k ≤ 116 then
                    (561, 324, 87, 261, 393, 379)
                  else
                    (708, 324, 183, 408, 462, 484)
              else
                if k ≤ 119 then
                  if k ≤ 118 then
                    (657, 324, 48, 381, 450, 268)
                  else
                    (657, 324, 195, 477, 450, 406)
                else
                  (99, 267, 612, 723, 57, 79)
    else
      if k ≤ 181 then
        if k ≤ 151 then
          if k ≤ 136 then
            if k ≤ 128 then
              if k ≤ 124 then
                if k ≤ 122 then
                  if k ≤ 121 then
                    (113, 598, 626, 656, 386, 684)
                  else
                    (507, 267, 291, 72, 708, 400)
                else
                  if k ≤ 123 then
                    (434, 631, 218, 722, 371, 75)
                  else
                    (111, 312, 93, 477, 543, 565)
              else
                if k ≤ 126 then
                  if k ≤ 125 then
                    (144, 270, 622, 686, 56, 75)
                  else
                    (435, 636, 93, 558, 138, 484)
                else
                  if k ≤ 127 then
                    (549, 270, 298, 686, 380, 723)
                  else
                    (411, 483, 231, 249, 156, 151)
            else
              if k ≤ 132 then
                if k ≤ 130 then
                  if k ≤ 129 then
                    (586, 335, 594, 452, 704, 723)
                  else
                    (615, 483, 531, 696, 252, 151)
                else
                  if k ≤ 131 then
                    (649, 245, 594, 548, 437, 90)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 134 then
                  if k ≤ 133 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 135 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 144 then
              if k ≤ 140 then
                if k ≤ 138 then
                  if k ≤ 137 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 139 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 142 then
                  if k ≤ 141 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 143 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 148 then
                if k ≤ 146 then
                  if k ≤ 145 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 147 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (282, 444, 483, 198, 309, 541)
              else
                if k ≤ 150 then
                  if k ≤ 149 then
                    (586, 45, 92, 658, 153, 426)
                  else
                    (282, 444, 483, 435, 309, 76)
                else
                  (207, 444, 549, 435, 309, 703)
        else
          if k ≤ 166 then
            if k ≤ 159 then
              if k ≤ 155 then
                if k ≤ 153 then
                  if k ≤ 152 then
                    (463, 33, 675, 302, 652, 603)
                  else
                    (271, 369, 306, 506, 208, 552)
                else
                  if k ≤ 154 then
                    (657, 429, 675, 420, 198, 562)
                  else
                    (657, 226, 695, 217, 208, 552)
              else
                if k ≤ 157 then
                  if k ≤ 156 then
                    (447, 276, 255, 138, 414, 628)
                  else
                    (447, 429, 372, 174, 378, 628)
                else
                  if k ≤ 158 then
                    (75, 666, 255, 657, 624, 418)
                  else
                    (632, 666, 181, 657, 378, 246)
            else
              if k ≤ 163 then
                if k ≤ 161 then
                  if k ≤ 160 then
                    (678, 324, 150, 441, 411, 388)
                  else
                    (693, 324, 138, 441, 414, 400)
                else
                  if k ≤ 162 then
                    (561, 324, 168, 342, 393, 406)
                  else
                    (549, 324, 183, 342, 396, 418)
              else
                if k ≤ 165 then
                  if k ≤ 164 then
                    (687, 585, 471, 519, 264, 379)
                  else
                    (618, 489, 402, 519, 411, 484)
                else
                  (687, 705, 471, 723, 441, 268)
          else
            if k ≤ 174 then
              if k ≤ 170 then
                if k ≤ 168 then
                  if k ≤ 167 then
                    (618, 558, 402, 549, 441, 406)
                  else
                    (51, 225, 588, 624, 726, 79)
                else
                  if k ≤ 169 then
                    (382, 270, 190, 624, 650, 684)
                  else
                    (51, 312, 180, 303, 726, 400)
              else
                if k ≤ 172 then
                  if k ≤ 171 then
                    (334, 270, 262, 288, 362, 75)
                  else
                    (294, 681, 636, 375, 480, 565)
                else
                  if k ≤ 173 then
                    (46, 227, 594, 623, 722, 75)
                  else
                    (294, 357, 231, 375, 156, 484)
            else
              if k ≤ 178 then
                if k ≤ 176 then
                  if k ≤ 175 then
                    (46, 227, 594, 218, 398, 723)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 177 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 180 then
                  if k ≤ 179 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
      else
        if k ≤ 211 then
          if k ≤ 196 then
            if k ≤ 189 then
              if k ≤ 185 then
                if k ≤ 183 then
                  if k ≤ 182 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 184 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 187 then
                  if k ≤ 186 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 188 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 193 then
                if k ≤ 191 then
                  if k ≤ 190 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 192 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 195 then
                  if k ≤ 194 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (402, 399, 675, 654, 591, 541)
          else
            if k ≤ 204 then
              if k ≤ 200 then
                if k ≤ 198 then
                  if k ≤ 197 then
                    (280, 676, 218, 99, 281, 426)
                  else
                    (402, 636, 675, 180, 591, 76)
                else
                  if k ≤ 199 then
                    (57, 636, 48, 255, 171, 703)
                  else
                    (248, 245, 355, 82, 246, 603)
              else
                if k ≤ 202 then
                  if k ≤ 201 then
                    (380, 119, 406, 316, 378, 552)
                  else
                    (447, 570, 630, 492, 120, 562)
                else
                  if k ≤ 203 then
                    (180, 119, 630, 316, 378, 552)
                  else
                    (327, 324, 669, 699, 519, 628)
            else
              if k ≤ 208 then
                if k ≤ 206 then
                  if k ≤ 205 then
                    (327, 324, 669, 546, 519, 628)
                  else
                    (198, 324, 150, 699, 180, 418)
                else
                  if k ≤ 207 then
                    (29, 324, 316, 109, 82, 246)
                  else
                    (525, 522, 309, 501, 462, 388)
              else
                if k ≤ 210 then
                  if k ≤ 209 then
                    (525, 522, 309, 504, 477, 400)
                  else
                    (525, 666, 309, 600, 264, 406)
                else
                  (525, 666, 309, 603, 252, 418)
        else
          if k ≤ 226 then
            if k ≤ 219 then
              if k ≤ 215 then
                if k ≤ 213 then
                  if k ≤ 212 then
                    (369, 375, 708, 102, 72, 379)
                  else
                    (273, 270, 561, 171, 150, 484)
                else
                  if k ≤ 214 then
                    (408, 375, 588, 36, 111, 268)
                  else
                    (261, 270, 492, 210, 111, 406)
              else
                if k ≤ 217 then
                  if k ≤ 216 then
                    (528, 525, 306, 609, 558, 79)
                  else
                    (87, 84, 594, 245, 88, 684)
                else
                  if k ≤ 218 then
                    (441, 525, 636, 279, 480, 400)
                  else
                    (441, 558, 594, 200, 487, 75)
            else
              if k ≤ 223 then
                if k ≤ 221 then
                  if k ≤ 220 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 222 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 225 then
                  if k ≤ 224 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 234 then
              if k ≤ 230 then
                if k ≤ 228 then
                  if k ≤ 227 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 229 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 232 then
                  if k ≤ 231 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 233 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 238 then
                if k ≤ 236 then
                  if k ≤ 235 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 237 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 240 then
                  if k ≤ 239 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
  else
    if k ≤ 362 then
      if k ≤ 302 then
        if k ≤ 272 then
          if k ≤ 257 then
            if k ≤ 249 then
              if k ≤ 245 then
                if k ≤ 243 then
                  if k ≤ 242 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 244 then
                    (681, 72, 294, 360, 231, 541)
                  else
                    (398, 532, 415, 632, 378, 426)
              else
                if k ≤ 247 then
                  if k ≤ 246 then
                    (207, 546, 294, 597, 723, 76)
                  else
                    (600, 153, 192, 279, 378, 703)
                else
                  if k ≤ 248 then
                    (352, 324, 601, 575, 488, 603)
                  else
                    (226, 324, 541, 182, 236, 552)
            else
              if k ≤ 253 then
                if k ≤ 251 then
                  if k ≤ 250 then
                    (33, 324, 669, 396, 84, 562)
                  else
                    (488, 324, 198, 379, 352, 552)
                else
                  if k ≤ 252 then
                    (666, 51, 450, 372, 111, 628)
                  else
                    (666, 141, 450, 462, 111, 628)
              else
                if k ≤ 255 then
                  if k ≤ 254 then
                    (276, 51, 60, 501, 711, 418)
                  else
                    (614, 433, 398, 83, 542, 246)
                else
                  if k ≤ 256 then
                    (306, 294, 690, 57, 171, 388)
                  else
                    (306, 270, 678, 69, 168, 400)
          else
            if k ≤ 265 then
              if k ≤ 261 then
                if k ≤ 259 then
                  if k ≤ 258 then
                    (450, 294, 546, 102, 153, 406)
                  else
                    (450, 270, 561, 87, 150, 418)
                else
                  if k ≤ 260 then
                    (705, 441, 699, 543, 336, 379)
                  else
                    (558, 441, 594, 717, 336, 484)
              else
                if k ≤ 263 then
                  if k ≤ 262 then
                    (528, 384, 699, 609, 336, 268)
                  else
                    (528, 480, 594, 678, 336, 406)
                else
                  if k ≤ 264 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 269 then
                if k ≤ 267 then
                  if k ≤ 266 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 268 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 271 then
                  if k ≤ 270 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
        else
          if k ≤ 287 then
            if k ≤ 280 then
              if k ≤ 276 then
                if k ≤ 274 then
                  if k ≤ 273 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 275 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 278 then
                  if k ≤ 277 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 279 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 284 then
                if k ≤ 282 then
                  if k ≤ 281 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 283 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 286 then
                  if k ≤ 285 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 295 then
              if k ≤ 291 then
                if k ≤ 289 then
                  if k ≤ 288 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 290 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 293 then
                  if k ≤ 292 then
                    (630, 324, 408, 660, 315, 541)
                  else
                    (630, 324, 550, 261, 315, 426)
                else
                  if k ≤ 294 then
                    (138, 324, 171, 660, 60, 76)
                  else
                    (483, 324, 246, 660, 714, 703)
            else
              if k ≤ 299 then
                if k ≤ 297 then
                  if k ≤ 296 then
                    (573, 170, 357, 304, 136, 603)
                  else
                    (180, 263, 693, 37, 658, 552)
                else
                  if k ≤ 298 then
                    (78, 720, 510, 372, 546, 562)
                  else
                    (523, 703, 307, 623, 272, 552)
              else
                if k ≤ 301 then
                  if k ≤ 300 then
                    (564, 387, 318, 678, 429, 628)
                  else
                    (573, 270, 318, 552, 393, 628)
                else
                  (564, 516, 690, 306, 429, 418)
      else
        if k ≤ 332 then
          if k ≤ 317 then
            if k ≤ 310 then
              if k ≤ 306 then
                if k ≤ 304 then
                  if k ≤ 303 then
                    (217, 270, 127, 306, 497, 246)
                  else
                    (669, 261, 618, 507, 417, 388)
                else
                  if k ≤ 305 then
                    (669, 258, 594, 492, 429, 400)
                  else
                    (624, 360, 618, 705, 417, 406)
              else
                if k ≤ 308 then
                  if k ≤ 307 then
                    (624, 357, 594, 717, 429, 418)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 309 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 314 then
                if k ≤ 312 then
                  if k ≤ 311 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 313 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 316 then
                  if k ≤ 315 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 325 then
              if k ≤ 321 then
                if k ≤ 319 then
                  if k ≤ 318 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 320 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 323 then
                  if k ≤ 322 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 324 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 329 then
                if k ≤ 327 then
                  if k ≤ 326 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 328 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 331 then
                  if k ≤ 330 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
        else
          if k ≤ 347 then
            if k ≤ 340 then
              if k ≤ 336 then
                if k ≤ 334 then
                  if k ≤ 333 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 335 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 338 then
                  if k ≤ 337 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 339 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (210, 12, 723, 111, 333, 541)
            else
              if k ≤ 344 then
                if k ≤ 342 then
                  if k ≤ 341 then
                    (244, 585, 28, 684, 333, 426)
                  else
                    (447, 12, 231, 603, 570, 76)
                else
                  if k ≤ 343 then
                    (447, 12, 231, 294, 186, 703)
                  else
                    (683, 462, 412, 703, 386, 603)
              else
                if k ≤ 346 then
                  if k ≤ 345 then
                    (47, 270, 352, 127, 245, 552)
                  else
                    (423, 12, 318, 384, 126, 562)
                else
                  (406, 270, 495, 127, 126, 552)
          else
            if k ≤ 355 then
              if k ≤ 351 then
                if k ≤ 349 then
                  if k ≤ 348 then
                    (150, 12, 711, 231, 396, 628)
                  else
                    (186, 12, 594, 231, 279, 628)
                else
                  if k ≤ 350 then
                    (669, 12, 111, 507, 168, 418)
                  else
                    (423, 495, 594, 335, 334, 246)
              else
                if k ≤ 353 then
                  if k ≤ 352 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 354 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 359 then
                if k ≤ 357 then
                  if k ≤ 356 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 358 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 361 then
                  if k ≤ 360 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
    else
      if k ≤ 423 then
        if k ≤ 393 then
          if k ≤ 378 then
            if k ≤ 370 then
              if k ≤ 366 then
                if k ≤ 364 then
                  if k ≤ 363 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 365 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 368 then
                  if k ≤ 367 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 369 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 374 then
                if k ≤ 372 then
                  if k ≤ 371 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 373 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 376 then
                  if k ≤ 375 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 377 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 386 then
              if k ≤ 382 then
                if k ≤ 380 then
                  if k ≤ 379 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 381 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 384 then
                  if k ≤ 383 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 385 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 390 then
                if k ≤ 388 then
                  if k ≤ 387 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (525, 123, 57, 171, 471, 541)
                else
                  if k ≤ 389 then
                    (369, 270, 361, 443, 263, 426)
                  else
                    (525, 615, 549, 408, 471, 76)
              else
                if k ≤ 392 then
                  if k ≤ 391 then
                    (525, 270, 138, 90, 546, 703)
                  else
                    (194, 112, 543, 32, 303, 603)
                else
                  (605, 397, 594, 83, 36, 552)
        else
          if k ≤ 408 then
            if k ≤ 401 then
              if k ≤ 397 then
                if k ≤ 395 then
                  if k ≤ 394 then
                    (150, 387, 336, 231, 699, 562)
                  else
                    (605, 397, 594, 693, 425, 552)
                else
                  if k ≤ 396 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 399 then
                  if k ≤ 398 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 400 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 405 then
                if k ≤ 403 then
                  if k ≤ 402 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 404 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 407 then
                  if k ≤ 406 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 416 then
              if k ≤ 412 then
                if k ≤ 410 then
                  if k ≤ 409 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 411 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 414 then
                  if k ≤ 413 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 415 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 420 then
                if k ≤ 418 then
                  if k ≤ 417 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 419 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 422 then
                  if k ≤ 421 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
      else
        if k ≤ 453 then
          if k ≤ 438 then
            if k ≤ 431 then
              if k ≤ 427 then
                if k ≤ 425 then
                  if k ≤ 424 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 426 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 429 then
                  if k ≤ 428 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 430 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 435 then
                if k ≤ 433 then
                  if k ≤ 432 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 434 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 437 then
                  if k ≤ 436 then
                    (384, 51, 447, 465, 588, 541)
                  else
                    (289, 713, 594, 101, 677, 426)
                else
                  (639, 51, 210, 720, 96, 76)
          else
            if k ≤ 446 then
              if k ≤ 442 then
                if k ≤ 440 then
                  if k ≤ 439 then
                    (639, 360, 594, 384, 507, 703)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 441 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 444 then
                  if k ≤ 443 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 445 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 450 then
                if k ≤ 448 then
                  if k ≤ 447 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 449 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 452 then
                  if k ≤ 451 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
        else
          if k ≤ 468 then
            if k ≤ 461 then
              if k ≤ 457 then
                if k ≤ 455 then
                  if k ≤ 454 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 456 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 459 then
                  if k ≤ 458 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 460 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 465 then
                if k ≤ 463 then
                  if k ≤ 462 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 464 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 467 then
                  if k ≤ 466 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)
          else
            if k ≤ 476 then
              if k ≤ 472 then
                if k ≤ 470 then
                  if k ≤ 469 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 471 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 474 then
                  if k ≤ 473 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 475 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
            else
              if k ≤ 480 then
                if k ≤ 478 then
                  if k ≤ 477 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  if k ≤ 479 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
              else
                if k ≤ 482 then
                  if k ≤ 481 then
                    (0, 0, 0, 0, 0, 0)
                  else
                    (0, 0, 0, 0, 0, 0)
                else
                  (0, 0, 0, 0, 0, 0)

private def wit54 (i j : Fin 11) (a b : Fin 2) : Wit6Nat :=
  wit54ByIdx (((i.1 * 11 + j.1) * 2 + a.1) * 2 + b.1)

private def witRow (w : Wit6Nat) (idx : ℕ) : ℕ :=
  match idx with
  | 0 => w.1
  | 1 => w.2.1
  | 2 => w.2.2.1
  | 3 => w.2.2.2.1
  | 4 => w.2.2.2.2.1
  | _ => w.2.2.2.2.2

private def stackVec3 (u v : Vec3F3) : Vec6F3 :=
  (u.1, u.2.1, u.2.2, v.1, v.2.1, v.2.2)

private def pick5 (v : Vec5F3) (k : Fin 5) : ZMod 3 :=
  if k.1 = 0 then v.1
  else if k.1 = 1 then v.2.1
  else if k.1 = 2 then v.2.2.1
  else if k.1 = 3 then v.2.2.2.1
  else v.2.2.2.2

private def colB (Mi Mj : Mat3x5F3) (k : Fin 5) : Vec6F3 :=
  (pick5 Mi.1 k, pick5 Mi.2.1 k, pick5 Mi.2.2 k, pick5 Mj.1 k, pick5 Mj.2.1 k, pick5 Mj.2.2 k)

private def checkOA54Witnesses : Bool :=
  (List.finRange 11).all fun i =>
    (List.finRange 11).all fun j =>
      if i.1 < j.1 then
        (List.finRange 2).all fun a =>
          (List.finRange 2).all fun b =>
            let Mi := A54 i a
            let Mj := A54 j b
            let w := wit54 i j a b
            let u := decodeVec6 (witRow w 5)
            let orthoOk :=
              (List.finRange 5).all fun k =>
                decide (dot6 u (colB Mi Mj k) = 0)
            let cosetOk :=
              (List.finRange 12).all fun t₁ =>
                (List.finRange 12).all fun t₂ =>
                  if t₁.1 < t₂.1 then
                    decide ((H54 t₁ i = a ∧ H54 t₁ j = b ∧ H54 t₂ i = a ∧ H54 t₂ j = b) →
                      dot6 u (stackVec3 (C54 t₁ i) (C54 t₁ j)) ≠
                        dot6 u (stackVec3 (C54 t₂ i) (C54 t₂ j)))
                  else true
            let leftInvOk :=
              (List.finRange 5).all fun r =>
                let Lr := decodeVec6 (witRow w r.1)
                (List.finRange 5).all fun k =>
                  decide (dot6 Lr (colB Mi Mj k) = if r = k then 1 else 0)
            orthoOk && cosetOk && leftInvOk
      else true

private lemma checkOA54Witnesses_ok : checkOA54Witnesses = true := by
  decide +kernel

private lemma dot6_stack_apply (u : Vec6F3) (Mi Mj : Mat3x5F3) (ci cj : Vec3F3) (x : Vec5F3) :
    dot6 u (stackVec3 (applyMat3x5 Mi x ci) (applyMat3x5 Mj x cj)) =
      dot6 u (stackVec3 ci cj) +
        dot6 u (colB Mi Mj 0) * x.1 +
        dot6 u (colB Mi Mj 1) * x.2.1 +
        dot6 u (colB Mi Mj 2) * x.2.2.1 +
        dot6 u (colB Mi Mj 3) * x.2.2.2.1 +
        dot6 u (colB Mi Mj 4) * x.2.2.2.2 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5⟩
  rcases Mi with ⟨⟨a00, a01, a02, a03, a04⟩, ⟨a10, a11, a12, a13, a14⟩, ⟨a20, a21, a22, a23, a24⟩⟩
  rcases Mj with ⟨⟨b00, b01, b02, b03, b04⟩, ⟨b10, b11, b12, b13, b14⟩, ⟨b20, b21, b22, b23, b24⟩⟩
  rcases ci with ⟨ci0, ci1, ci2⟩
  rcases cj with ⟨cj0, cj1, cj2⟩
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [dot6, stackVec3, applyMat3x5, dot5, colB, pick5, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  dsimp
  ring

/-- Full strength-two orthogonal array `OA(2916, 54, 11)` of order `54` and width `11`. -/
noncomputable def oa54 : OrthogonalArray (Fin 12 × Vec5F3) 54 11 := by
  classical
  let Sym54 := Fin 2 × Vec3F3
  have hcardSym : Fintype.card Sym54 = 54 := by
    dsimp [Sym54, Vec3F3]
    simp [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let symEquiv : Sym54 ≃ Fin 54 := Fintype.equivFinOfCardEq hcardSym
  have hcardRow : Fintype.card (Fin 12 × Vec5F3) = Fintype.card (Sym54 × Sym54) := by
    rw [Fintype.card_prod Sym54 Sym54, hcardSym]
    dsimp [Vec5F3]
    simp [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let rawEntry (tx : Fin 12 × Vec5F3) (c : Fin 11) : Sym54 :=
    let a := H54 tx.1 c
    (a, applyMat3x5 (A54 c a) tx.2 (C54 tx.1 c))
  have hbij_lt : ∀ i j : Fin 11, i.1 < j.1 →
      Function.Bijective (fun tx : Fin 12 × Vec5F3 => (rawEntry tx i, rawEntry tx j)) := by
    intro i j hij_lt
    have hchk := checkOA54Witnesses_ok
    unfold checkOA54Witnesses at hchk
    have hi_c := List.all_eq_true.mp hchk i (List.mem_finRange i)
    have hj_c := List.all_eq_true.mp hi_c j (List.mem_finRange j)
    simp only [hij_lt, ↓reduceIte] at hj_c
    have hinj : Function.Injective
        (fun tx : Fin 12 × Vec5F3 => (rawEntry tx i, rawEntry tx j)) := by
      rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hEq
      have hEi : rawEntry (t₁, x₁) i = rawEntry (t₂, x₂) i := congrArg Prod.fst hEq
      have hEj : rawEntry (t₁, x₁) j = rawEntry (t₂, x₂) j := congrArg Prod.snd hEq
      let a : Fin 2 := H54 t₁ i
      let b : Fin 2 := H54 t₁ j
      have ha₂ : H54 t₂ i = a := (congrArg Prod.fst hEi).symm
      have hb₂ : H54 t₂ j = b := (congrArg Prod.fst hEj).symm
      have ha_c := List.all_eq_true.mp hj_c a (List.mem_finRange a)
      have hb_c := List.all_eq_true.mp ha_c b (List.mem_finRange b)
      rcases Bool.and_eq_true_iff.mp hb_c with ⟨hortho_coset, hleftInv⟩
      rcases Bool.and_eq_true_iff.mp hortho_coset with ⟨hortho, hcoset⟩
      let Mi := A54 i a
      let Mj := A54 j b
      let w := wit54 i j a b
      let u := decodeVec6 (witRow w 5)
      have hfine : stackVec3 (applyMat3x5 Mi x₁ (C54 t₁ i)) (applyMat3x5 Mj x₁ (C54 t₁ j)) =
          stackVec3 (applyMat3x5 Mi x₂ (C54 t₂ i)) (applyMat3x5 Mj x₂ (C54 t₂ j)) := by
        have hfi : applyMat3x5 Mi x₁ (C54 t₁ i) = applyMat3x5 Mi x₂ (C54 t₂ i) := by
          simpa [rawEntry, a, Mi, ha₂] using congrArg Prod.snd hEi
        have hfj : applyMat3x5 Mj x₁ (C54 t₁ j) = applyMat3x5 Mj x₂ (C54 t₂ j) := by
          simpa [rawEntry, b, Mj, hb₂] using congrArg Prod.snd hEj
        rw [hfi, hfj]
      have hu_ortho : ∀ k : Fin 5, dot6 u (colB Mi Mj k) = 0 := by
        intro k
        exact of_decide_eq_true (List.all_eq_true.mp hortho k (List.mem_finRange k))
      have hdot_c : dot6 u (stackVec3 (C54 t₁ i) (C54 t₁ j)) =
          dot6 u (stackVec3 (C54 t₂ i) (C54 t₂ j)) := by
        have hdu := congrArg (dot6 u) hfine
        rw [dot6_stack_apply, dot6_stack_apply,
          hu_ortho 0, hu_ortho 1, hu_ortho 2, hu_ortho 3, hu_ortho 4] at hdu
        simpa using hdu
      have ht : t₁ = t₂ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with h12 | h21
        · have ht₁ := List.all_eq_true.mp hcoset t₁ (List.mem_finRange t₁)
          have ht₂ := List.all_eq_true.mp ht₁ t₂ (List.mem_finRange t₂)
          simp only [h12, ↓reduceIte] at ht₂
          exact (of_decide_eq_true ht₂) ⟨rfl, rfl, ha₂, hb₂⟩ hdot_c
        · have ht₂ := List.all_eq_true.mp hcoset t₂ (List.mem_finRange t₂)
          have ht₁ := List.all_eq_true.mp ht₂ t₁ (List.mem_finRange t₁)
          simp only [h21, ↓reduceIte] at ht₁
          exact (of_decide_eq_true ht₁) ⟨ha₂, hb₂, rfl, rfl⟩ hdot_c.symm
      subst ht
      have hL_row : ∀ (r k : Fin 5),
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj k) = if r = k then 1 else 0 := by
        intro r k
        have hr_c := List.all_eq_true.mp hleftInv r (List.mem_finRange r)
        exact of_decide_eq_true (List.all_eq_true.mp hr_c k (List.mem_finRange k))
      have hx_coord : ∀ r : Fin 5,
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 0) * x₁.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 1) * x₁.2.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 2) * x₁.2.2.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 3) * x₁.2.2.2.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 4) * x₁.2.2.2.2 =
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 0) * x₂.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 1) * x₂.2.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 2) * x₂.2.2.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 3) * x₂.2.2.2.1 +
          dot6 (decodeVec6 (witRow w r.1)) (colB Mi Mj 4) * x₂.2.2.2.2 := by
        intro r
        have hdL := congrArg (dot6 (decodeVec6 (witRow w r.1))) hfine
        rw [dot6_stack_apply, dot6_stack_apply] at hdL
        have hrearrange :
          ∀ a0 b1 b2 b3 b4 b5 : ZMod 3,
            a0 + b1 + b2 + b3 + b4 + b5 = a0 + (b1 + b2 + b3 + b4 + b5) := by
          intros; ring
        rw [hrearrange, hrearrange] at hdL
        exact add_left_cancel hdL
      have hx0 : x₁.1 = x₂.1 := by
        have h0 := hx_coord 0
        rw [hL_row 0 0, hL_row 0 1, hL_row 0 2, hL_row 0 3, hL_row 0 4] at h0
        simpa using h0
      have hx1 : x₁.2.1 = x₂.2.1 := by
        have h1 := hx_coord 1
        rw [hL_row 1 0, hL_row 1 1, hL_row 1 2, hL_row 1 3, hL_row 1 4] at h1
        simpa using h1
      have hx2 : x₁.2.2.1 = x₂.2.2.1 := by
        have h2 := hx_coord 2
        rw [hL_row 2 0, hL_row 2 1, hL_row 2 2, hL_row 2 3, hL_row 2 4] at h2
        simpa using h2
      have hx3 : x₁.2.2.2.1 = x₂.2.2.2.1 := by
        have h3 := hx_coord 3
        rw [hL_row 3 0, hL_row 3 1, hL_row 3 2, hL_row 3 3, hL_row 3 4] at h3
        simpa using h3
      have hx4 : x₁.2.2.2.2 = x₂.2.2.2.2 := by
        have h4 := hx_coord 4
        rw [hL_row 4 0, hL_row 4 1, hL_row 4 2, hL_row 4 3, hL_row 4 4] at h4
        simpa using h4
      have hx : x₁ = x₂ :=
        Prod.ext hx0 (Prod.ext hx1 (Prod.ext hx2 (Prod.ext hx3 hx4)))
      subst hx; rfl
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardRow⟩
  refine { entry := fun tx c => symEquiv (rawEntry tx c), pair_bijective := ?_ }
  intro i j hij
  rcases Nat.lt_or_gt_of_ne (fun hv => hij (Fin.ext hv)) with hlt | hgt
  · exact (symEquiv.prodCongr symEquiv).bijective.comp (hbij_lt i j hlt)
  · have hswap : (fun tx : Fin 12 × Vec5F3 => (rawEntry tx i, rawEntry tx j)) =
        (Equiv.prodComm Sym54 Sym54) ∘ (fun tx => (rawEntry tx j, rawEntry tx i)) := by
      funext tx; rfl
    have hbij_ji : Function.Bijective (fun tx => (rawEntry tx i, rawEntry tx j)) := by
      rw [hswap]
      exact (Equiv.prodComm Sym54 Sym54).bijective.comp (hbij_lt j i hgt)
    exact (symEquiv.prodCongr symEquiv).bijective.comp hbij_ji

/-- Self-contained proof of `9 ≤ maxMOLS 54` (Rosin 2026). -/
theorem nine_le_maxMOLS_54 : 9 ≤ maxMOLS 54 :=
  oa54.le_maxMOLS (k := 9) (by decide)

/-! ## Section 4: New World-Record Lower Bound `7 ≤ maxMOLS 478` -/

/-- Width-9 normalized orthogonal array of order `54` for the spiked block of `478 = 53 * 9 + 1`. -/
noncomputable def oa54Width9Zero : OrthogonalArray (Fin 12 × Vec5F3) 54 9 :=
  (oa54.truncateWidth (by decide : 9 ≤ 11)).normalizeZeroRow ((0 : Fin 12), (0, 0, 0, 0, 0))

/-- New world-record lower bound `7 ≤ maxMOLS 478` via Wilson's one-spike truncated transversal
design (`478 = 53 * 9 + 1`), improving `6` in both Miller–Abel–Valkov–Fraser (2024) and
Rosin (`arXiv:2611.16299`, November 2026). -/
theorem seven_le_maxMOLS_478 : 7 ≤ maxMOLS 478 :=
  le_maxMOLS_of_wilsonOneSpike (q := 9) (m := 53) (k := 7) (by decide) (by decide)
    holeGF9 oa53 oa54Width9Zero ((0 : Fin 12), (0, 0, 0, 0, 0))
    (OrthogonalArray.normalizeZeroRow_at_base
      (oa54.truncateWidth (by decide : 9 ≤ 11)) ((0 : Fin 12), (0, 0, 0, 0, 0)))

end TruthMines.MolsSmallOrderBounds
