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
      (fun h => hij (Fin.ext (congrArg Fin.val h)))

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
  refine
    { entry := fun x c => symEquiv (rawEntry x c)
       pair_bijective := ?_ }
  intro i j hij
  have hij_cast : castCol i ≠ castCol j := fun h => hij (Fin.ext (congrArg Fin.val h))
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
        simp only [spikeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq] at h
        exact h.1
    have hbj : Master.entry u₁.1 (castCol j) = Master.entry u₂.1 (castCol j) := by
      revert hj
      refine Fin.cases ?_ ?_ (Amp1.entry s₂.1 j)
      · intro h; simp [spikeSymbol] at h
      · intro x h
        simp only [spikeSymbol, Fin.cases_succ, Sum.inl.injEq, Prod.mk.injEq] at h
        exact h.1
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
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hi hj
      have hu : u₁.1 = u₂.1 :=
        (Master.pair_bijective (castCol i) (castCol j) hij_cast).1 (Prod.ext hi.1 hj.1)
      have hr : r₁ = r₂ := (Am.pair_bijective i j hij).1 (Prod.ext hi.2 hj.2)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext hu) hr)
    · exfalso; exact hno_cross_off_on u₁ r₁ u₂ s₂ ⟨hi, hj⟩
    · simp [rawEntry] at hi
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
    · simp [rawEntry] at hi
    · exfalso; exact hno_cross_on_inf u₂ s₂ ⟨hi.symm, hj.symm⟩
    · rfl
  have hraw_bij : Function.Bijective rawPair :=
    (Fintype.bijective_iff_injective_and_card rawPair).mpr ⟨hraw_inj, hcardRow⟩
  exact (symEquiv.prodCongr symEquiv).bijective.comp hraw_bij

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

private def H54Arr : Array (Array (Fin 2)) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0],
  #[1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1],
  #[0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
  #[1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1],
  #[1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1],
  #[1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0],
  #[0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1],
  #[0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1],
  #[0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1],
  #[1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  #[0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0]
]

private def C54Arr : Array (Array Vec3F3) := #[
  #[(0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)],
  #[(1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  #[(1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0)],
  #[(0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2)],
  #[(2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1)],
  #[(1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0)],
  #[(1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2)],
  #[(2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0)],
  #[(1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0)],
  #[(0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0), (0, 0, 0)],
  #[(0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0), (0, 0, 0)],
  #[(0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 1, 0), (1, 0, 2), (1, 0, 0), (1, 1, 1), (2, 2, 0), (2, 0, 2), (0, 1, 0)]
]

private def A54Arr : Array (Array Mat3x5F3) := #[
  #[((0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)), ((0, 1, 1, 0, 0), (0, 2, 0, 1, 0), (0, 1, 0, 0, 1))],
  #[((0, 2, 1, 1, 2), (1, 0, 2, 1, 1), (0, 1, 0, 2, 1)), ((2, 0, 2, 0, 1), (2, 2, 1, 2, 2), (2, 2, 1, 1, 0))],
  #[((2, 0, 2, 1, 0), (2, 2, 0, 2, 1), (1, 2, 2, 0, 2)), ((2, 2, 0, 1, 1), (2, 0, 2, 2, 0), (1, 1, 0, 0, 0))],
  #[((0, 1, 2, 0, 1), (2, 0, 1, 2, 0), (2, 2, 0, 1, 2)), ((1, 0, 2, 1, 2), (1, 1, 1, 1, 2), (0, 1, 0, 2, 0))],
  #[((2, 0, 0, 0, 1), (1, 2, 0, 0, 0), (1, 1, 2, 0, 0)), ((2, 0, 0, 1, 2), (1, 2, 0, 2, 2), (1, 1, 2, 1, 1))],
  #[((2, 1, 1, 2, 0), (2, 2, 1, 1, 2), (0, 2, 2, 1, 1)), ((0, 2, 0, 2, 2), (1, 1, 2, 1, 0), (1, 0, 1, 1, 0))],
  #[((0, 0, 1, 2, 2), (1, 0, 0, 1, 2), (2, 1, 0, 0, 1)), ((0, 1, 0, 1, 2), (1, 2, 1, 2, 2), (2, 2, 2, 2, 1))],
  #[((2, 1, 2, 1, 0), (2, 2, 1, 2, 1), (1, 2, 2, 1, 2)), ((0, 0, 0, 1, 2), (1, 0, 0, 2, 2), (2, 1, 0, 1, 1))],
  #[((2, 2, 0, 2, 0), (2, 2, 2, 0, 2), (0, 2, 2, 2, 0)), ((1, 2, 2, 2, 0), (0, 2, 0, 0, 2), (2, 2, 1, 2, 0))],
  #[((2, 2, 1, 0, 2), (0, 2, 2, 1, 0), (0, 0, 2, 2, 1)), ((1, 0, 1, 2, 2), (1, 1, 2, 2, 0), (2, 1, 2, 1, 1))],
  #[((0, 0, 1, 0, 1), (2, 0, 0, 1, 0), (2, 2, 0, 0, 1)), ((0, 1, 1, 1, 1), (2, 2, 0, 0, 0), (2, 0, 0, 1, 1))]
]

private def wit54Arr : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[375, 264, 270, 3, 9, 541], #[65, 353, 1, 576, 9, 426], #[375, 501, 270, 495, 246, 76], #[684, 426, 204, 429, 591, 703],
  #[59, 328, 1, 3, 459, 603], #[713, 613, 1, 288, 9, 552], #[177, 603, 654, 606, 459, 562], #[713, 613, 468, 145, 479, 552],
  #[351, 480, 435, 3, 9, 628], #[468, 246, 435, 3, 9, 628], #[351, 609, 63, 603, 462, 418], #[280, 191, 137, 677, 145, 246],
  #[63, 225, 693, 3, 9, 388], #[75, 225, 690, 3, 9, 400], #[207, 126, 549, 129, 234, 406], #[192, 126, 546, 129, 234, 418],
  #[549, 147, 675, 3, 9, 379], #[723, 78, 606, 3, 9, 484], #[654, 147, 675, 150, 195, 268], #[654, 78, 606, 72, 48, 406],
  #[96, 330, 39, 3, 9, 79], #[542, 330, 1, 3, 378, 684], #[495, 651, 39, 654, 339, 400], #[416, 684, 397, 720, 378, 75],
  #[126, 324, 282, 3, 9, 565], #[126, 324, 1, 36, 9, 75], #[450, 324, 282, 327, 657, 484], #[450, 324, 649, 684, 657, 723],
  #[426, 633, 210, 3, 9, 151], #[298, 180, 1, 360, 9, 723], #[603, 633, 387, 636, 438, 151], #[493, 543, 277, 546, 438, 90],
  #[387, 429, 501, 3, 9, 265], #[426, 270, 612, 3, 9, 469], #[237, 429, 165, 423, 588, 658], #[237, 270, 153, 273, 549, 658],
  #[165, 582, 45, 3, 9, 64], #[498, 429, 594, 3, 9, 460], #[515, 47, 65, 596, 73, 426], #[498, 429, 594, 423, 588, 67],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[411, 267, 279, 717, 459, 541], #[397, 200, 10, 595, 650, 426], #[666, 267, 516, 480, 459, 76], #[666, 576, 516, 555, 561, 703],
  #[351, 331, 460, 28, 84, 603], #[225, 145, 10, 631, 495, 552], #[351, 480, 141, 681, 687, 562], #[371, 650, 596, 407, 236, 552],
  #[321, 483, 444, 705, 267, 628], #[321, 249, 444, 615, 357, 628], #[321, 483, 444, 252, 267, 418], #[558, 622, 198, 424, 649, 246],
  #[612, 228, 675, 48, 153, 388], #[597, 228, 699, 36, 150, 400], #[711, 228, 675, 165, 171, 406], #[723, 228, 699, 180, 168, 418],
  #[30, 150, 684, 291, 483, 379], #[204, 72, 615, 360, 378, 484], #[96, 207, 627, 468, 483, 268], #[165, 42, 627, 399, 378, 406],
  #[273, 324, 48, 186, 573, 79], #[602, 324, 379, 274, 247, 684], #[195, 324, 369, 186, 165, 400], #[587, 324, 694, 307, 280, 75],
  #[507, 327, 291, 228, 639, 565], #[307, 360, 10, 180, 639, 75], #[426, 651, 210, 228, 234, 484], #[631, 36, 334, 261, 234, 723],
  #[336, 636, 192, 576, 39, 151], #[693, 270, 10, 146, 614, 723], #[336, 450, 501, 33, 39, 151], #[246, 270, 706, 56, 224, 90],
  #[615, 423, 510, 696, 282, 265], #[708, 273, 594, 576, 402, 469], #[438, 582, 510, 276, 282, 658], #[438, 543, 594, 387, 402, 658],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[351, 219, 657, 306, 555, 541], #[623, 549, 657, 306, 407, 426], #[351, 711, 165, 543, 318, 76], #[696, 402, 267, 159, 318, 703],
  #[440, 359, 301, 649, 467, 603], #[173, 695, 505, 649, 560, 552], #[180, 99, 495, 330, 207, 562], #[173, 82, 505, 144, 190, 552],
  #[363, 126, 675, 420, 633, 628], #[480, 126, 549, 384, 633, 628], #[363, 708, 675, 48, 633, 418], #[46, 74, 604, 676, 387, 246],
  #[75, 168, 504, 408, 402, 388], #[60, 183, 489, 420, 378, 400], #[192, 150, 603, 291, 402, 406], #[204, 138, 615, 276, 378, 418],
  #[561, 324, 87, 261, 393, 379], #[708, 324, 183, 408, 462, 484], #[657, 324, 48, 381, 450, 268], #[657, 324, 195, 477, 450, 406],
  #[99, 267, 612, 723, 57, 79], #[113, 598, 626, 656, 386, 684], #[507, 267, 291, 72, 708, 400], #[434, 631, 218, 722, 371, 75],
  #[111, 312, 93, 477, 543, 565], #[144, 270, 622, 686, 56, 75], #[435, 636, 93, 558, 138, 484], #[549, 270, 298, 686, 380, 723],
  #[411, 483, 231, 249, 156, 151], #[586, 335, 594, 452, 704, 723], #[615, 483, 531, 696, 252, 151], #[649, 245, 594, 548, 437, 90],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[282, 444, 483, 198, 309, 541], #[586, 45, 92, 658, 153, 426], #[282, 444, 483, 435, 309, 76], #[207, 444, 549, 435, 309, 703],
  #[463, 33, 675, 302, 652, 603], #[271, 369, 306, 506, 208, 552], #[657, 429, 675, 420, 198, 562], #[657, 226, 695, 217, 208, 552],
  #[447, 276, 255, 138, 414, 628], #[447, 429, 372, 174, 378, 628], #[75, 666, 255, 657, 624, 418], #[632, 666, 181, 657, 378, 246],
  #[678, 324, 150, 441, 411, 388], #[693, 324, 138, 441, 414, 400], #[561, 324, 168, 342, 393, 406], #[549, 324, 183, 342, 396, 418],
  #[687, 585, 471, 519, 264, 379], #[618, 489, 402, 519, 411, 484], #[687, 705, 471, 723, 441, 268], #[618, 558, 402, 549, 441, 406],
  #[51, 225, 588, 624, 726, 79], #[382, 270, 190, 624, 650, 684], #[51, 312, 180, 303, 726, 400], #[334, 270, 262, 288, 362, 75],
  #[294, 681, 636, 375, 480, 565], #[46, 227, 594, 623, 722, 75], #[294, 357, 231, 375, 156, 484], #[46, 227, 594, 218, 398, 723],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[402, 399, 675, 654, 591, 541], #[280, 676, 218, 99, 281, 426], #[402, 636, 675, 180, 591, 76], #[57, 636, 48, 255, 171, 703],
  #[248, 245, 355, 82, 246, 603], #[380, 119, 406, 316, 378, 552], #[447, 570, 630, 492, 120, 562], #[180, 119, 630, 316, 378, 552],
  #[327, 324, 669, 699, 519, 628], #[327, 324, 669, 546, 519, 628], #[198, 324, 150, 699, 180, 418], #[29, 324, 316, 109, 82, 246],
  #[525, 522, 309, 501, 462, 388], #[525, 522, 309, 504, 477, 400], #[525, 666, 309, 600, 264, 406], #[525, 666, 309, 603, 252, 418],
  #[369, 375, 708, 102, 72, 379], #[273, 270, 561, 171, 150, 484], #[408, 375, 588, 36, 111, 268], #[261, 270, 492, 210, 111, 406],
  #[528, 525, 306, 609, 558, 79], #[87, 84, 594, 245, 88, 684], #[441, 525, 636, 279, 480, 400], #[441, 558, 594, 200, 487, 75],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[681, 72, 294, 360, 231, 541], #[398, 532, 415, 632, 378, 426], #[207, 546, 294, 597, 723, 76], #[600, 153, 192, 279, 378, 703],
  #[352, 324, 601, 575, 488, 603], #[226, 324, 541, 182, 236, 552], #[33, 324, 669, 396, 84, 562], #[488, 324, 198, 379, 352, 552],
  #[666, 51, 450, 372, 111, 628], #[666, 141, 450, 462, 111, 628], #[276, 51, 60, 501, 711, 418], #[614, 433, 398, 83, 542, 246],
  #[306, 294, 690, 57, 171, 388], #[306, 270, 678, 69, 168, 400], #[450, 294, 546, 102, 153, 406], #[450, 270, 561, 87, 150, 418],
  #[705, 441, 699, 543, 336, 379], #[558, 441, 594, 717, 336, 484], #[528, 384, 699, 609, 336, 268], #[528, 480, 594, 678, 336, 406],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[630, 324, 408, 660, 315, 541], #[630, 324, 550, 261, 315, 426], #[138, 324, 171, 660, 60, 76], #[483, 324, 246, 660, 714, 703],
  #[573, 170, 357, 304, 136, 603], #[180, 263, 693, 37, 658, 552], #[78, 720, 510, 372, 546, 562], #[523, 703, 307, 623, 272, 552],
  #[564, 387, 318, 678, 429, 628], #[573, 270, 318, 552, 393, 628], #[564, 516, 690, 306, 429, 418], #[217, 270, 127, 306, 497, 246],
  #[669, 261, 618, 507, 417, 388], #[669, 258, 594, 492, 429, 400], #[624, 360, 618, 705, 417, 406], #[624, 357, 594, 717, 429, 418],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[210, 12, 723, 111, 333, 541], #[244, 585, 28, 684, 333, 426], #[447, 12, 231, 603, 570, 76], #[447, 12, 231, 294, 186, 703],
  #[683, 462, 412, 703, 386, 603], #[47, 270, 352, 127, 245, 552], #[423, 12, 318, 384, 126, 562], #[406, 270, 495, 127, 126, 552],
  #[150, 12, 711, 231, 396, 628], #[186, 12, 594, 231, 279, 628], #[669, 12, 111, 507, 168, 418], #[423, 495, 594, 335, 334, 246],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[525, 123, 57, 171, 471, 541], #[369, 270, 361, 443, 263, 426], #[525, 615, 549, 408, 471, 76], #[525, 270, 138, 90, 546, 703],
  #[194, 112, 543, 32, 303, 603], #[605, 397, 594, 83, 36, 552], #[150, 387, 336, 231, 699, 562], #[605, 397, 594, 693, 425, 552],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[384, 51, 447, 465, 588, 541], #[289, 713, 594, 101, 677, 426], #[639, 51, 210, 720, 96, 76], #[639, 360, 594, 384, 507, 703],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]
]

private def H54 (t : Fin 12) (c : Fin 11) : Fin 2 :=
  (H54Arr.getD t.1 #[]).getD c.1 0

private def C54 (t : Fin 12) (c : Fin 11) : Vec3F3 :=
  (C54Arr.getD t.1 #[]).getD c.1 (0, 0, 0)

private def A54 (c : Fin 11) (a : Fin 2) : Mat3x5F3 :=
  (A54Arr.getD c.1 #[]).getD a.1 ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))

private def wit54 (i j : Fin 11) (a b : Fin 2) : Array ℕ :=
  wit54Arr.getD (((i.1 * 11 + j.1) * 2 + a.1) * 2 + b.1) #[0, 0, 0, 0, 0, 0]

private def stackVec3 (u v : Vec3F3) : Vec6F3 :=
  (u.1, u.2.1, u.2.2, v.1, v.2.1, v.2.2)

private def colB (Mi Mj : Mat3x5F3) (k : Fin 5) : Vec6F3 :=
  let pick (v : Vec5F3) : ZMod 3 :=
    match k.1 with
    | 0 => v.1
    | 1 => v.2.1
    | 2 => v.2.2.1
    | 3 => v.2.2.2.1
    | _ => v.2.2.2.2
  (pick Mi.1, pick Mi.2.1, pick Mi.2.2, pick Mj.1, pick Mj.2.1, pick Mj.2.2)

private def checkOA54Witnesses : Bool :=
  (List.finRange 11).all fun i =>
    (List.finRange 11).all fun j =>
      if i.1 < j.1 then
        (List.finRange 2).all fun a =>
          (List.finRange 2).all fun b =>
            let Mi := A54 i a
            let Mj := A54 j b
            let w := wit54 i j a b
            let u := decodeVec6 (w.getD 5 0)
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
                let Lr := decodeVec6 (w.getD r.1 0)
                (List.finRange 5).all fun k =>
                  decide (dot6 Lr (colB Mi Mj k) = if r = k then 1 else 0)
            orthoOk && cosetOk && leftInvOk
      else true

private lemma checkOA54Witnesses_ok : checkOA54Witnesses = true := by
  decide +kernel

private lemma dot6_stack_apply (u : Vec6F3) (Mi Mj : Mat3x5F3) (ci cj : Vec3F3) (x : Vec5F3) :
    dot6 u (stackVec3 (applyMat3x5 Mi x ci) (applyMat3x5 Mj x cj)) =
      dot6 u (stackVec3 ci cj) +
        dot6 u (colB Mi Mj ⟨0, by omega⟩) * x.1 +
        dot6 u (colB Mi Mj ⟨1, by omega⟩) * x.2.1 +
        dot6 u (colB Mi Mj ⟨2, by omega⟩) * x.2.2.1 +
        dot6 u (colB Mi Mj ⟨3, by omega⟩) * x.2.2.2.1 +
        dot6 u (colB Mi Mj ⟨4, by omega⟩) * x.2.2.2.2 := by
  dsimp [dot6, stackVec3, applyMat3x5, dot5, colB]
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
    rw [Fintype.card_prod, hcardSym]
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
      let u := decodeVec6 (w.getD 5 0)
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
          hu_ortho ⟨0, by omega⟩, hu_ortho ⟨1, by omega⟩, hu_ortho ⟨2, by omega⟩,
          hu_ortho ⟨3, by omega⟩, hu_ortho ⟨4, by omega⟩] at hdu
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
      have hL_row : ∀ r : Fin 5,
          let Lr := decodeVec6 (w.getD r.1 0)
          ∀ k : Fin 5, dot6 Lr (colB Mi Mj k) = if r = k then 1 else 0 := by
        intro r
        have hr_c := List.all_eq_true.mp hleftInv r (List.mem_finRange r)
        intro k
        exact of_decide_eq_true (List.all_eq_true.mp hr_c k (List.mem_finRange k))
      have hx_coord : ∀ r : Fin 5,
          let Lr := decodeVec6 (w.getD r.1 0)
          dot6 Lr (colB Mi Mj ⟨0, by omega⟩) * x₁.1 +
          dot6 Lr (colB Mi Mj ⟨1, by omega⟩) * x₁.2.1 +
          dot6 Lr (colB Mi Mj ⟨2, by omega⟩) * x₁.2.2.1 +
          dot6 Lr (colB Mi Mj ⟨3, by omega⟩) * x₁.2.2.2.1 +
          dot6 Lr (colB Mi Mj ⟨4, by omega⟩) * x₁.2.2.2.2 =
          dot6 Lr (colB Mi Mj ⟨0, by omega⟩) * x₂.1 +
          dot6 Lr (colB Mi Mj ⟨1, by omega⟩) * x₂.2.1 +
          dot6 Lr (colB Mi Mj ⟨2, by omega⟩) * x₂.2.2.1 +
          dot6 Lr (colB Mi Mj ⟨3, by omega⟩) * x₂.2.2.2.1 +
          dot6 Lr (colB Mi Mj ⟨4, by omega⟩) * x₂.2.2.2.2 := by
        intro r
        let Lr := decodeVec6 (w.getD r.1 0)
        have hdL := congrArg (dot6 Lr) hfine
        rw [dot6_stack_apply, dot6_stack_apply] at hdL
        have hrearrange :
          ∀ a0 b1 b2 b3 b4 b5 : ZMod 3,
            a0 + b1 + b2 + b3 + b4 + b5 = a0 + (b1 + b2 + b3 + b4 + b5) := by
          intros; ring
        rw [hrearrange, hrearrange] at hdL
        exact add_left_cancel hdL
      have hx0 : x₁.1 = x₂.1 := by
        have h0 := hx_coord ⟨0, by omega⟩
        have hr := hL_row ⟨0, by omega⟩
        dsimp at h0 hr
        rw [hr ⟨0, by omega⟩, hr ⟨1, by omega⟩, hr ⟨2, by omega⟩,
            hr ⟨3, by omega⟩, hr ⟨4, by omega⟩] at h0
        simpa using h0
      have hx1 : x₁.2.1 = x₂.2.1 := by
        have h1 := hx_coord ⟨1, by omega⟩
        have hr := hL_row ⟨1, by omega⟩
        dsimp at h1 hr
        rw [hr ⟨0, by omega⟩, hr ⟨1, by omega⟩, hr ⟨2, by omega⟩,
            hr ⟨3, by omega⟩, hr ⟨4, by omega⟩] at h1
        simpa using h1
      have hx2 : x₁.2.2.1 = x₂.2.2.1 := by
        have h2 := hx_coord ⟨2, by omega⟩
        have hr := hL_row ⟨2, by omega⟩
        dsimp at h2 hr
        rw [hr ⟨0, by omega⟩, hr ⟨1, by omega⟩, hr ⟨2, by omega⟩,
            hr ⟨3, by omega⟩, hr ⟨4, by omega⟩] at h2
        simpa using h2
      have hx3 : x₁.2.2.2.1 = x₂.2.2.2.1 := by
        have h3 := hx_coord ⟨3, by omega⟩
        have hr := hL_row ⟨3, by omega⟩
        dsimp at h3 hr
        rw [hr ⟨0, by omega⟩, hr ⟨1, by omega⟩, hr ⟨2, by omega⟩,
            hr ⟨3, by omega⟩, hr ⟨4, by omega⟩] at h3
        simpa using h3
      have hx4 : x₁.2.2.2.2 = x₂.2.2.2.2 := by
        have h4 := hx_coord ⟨4, by omega⟩
        have hr := hL_row ⟨4, by omega⟩
        dsimp at h4 hr
        rw [hr ⟨0, by omega⟩, hr ⟨1, by omega⟩, hr ⟨2, by omega⟩,
            hr ⟨3, by omega⟩, hr ⟨4, by omega⟩] at h4
        simpa using h4
      have hx : x₁ = x₂ :=
        Prod.ext hx0 (Prod.ext hx1 (Prod.ext hx2 (Prod.ext hx3 hx4)))
      subst hx; rfl
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardRow⟩
  refine
    { entry := fun tx c => symEquiv (rawEntry tx c)
       pair_bijective := ?_ }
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
theorem seven_le_maxMOLS_478 : 7 ≤ maxMOLS 478 := by
  let OA := wilsonOneSpikeOA (q := 9) (m := 53) (k := 7) (by decide)
    holeGF9 oa53 oa54Width9Zero ((0 : Fin 12), (0, 0, 0, 0, 0))
    (OrthogonalArray.normalizeZeroRow_at_base
      (oa54.truncateWidth (by decide : 9 ≤ 11)) ((0 : Fin 12), (0, 0, 0, 0, 0)))
  exact OA.le_maxMOLS (by decide)

end TruthMines.MolsSmallOrderBounds
