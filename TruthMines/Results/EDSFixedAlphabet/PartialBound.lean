module

public import TruthMines.Results.EDSFixedAlphabet.HalfLayer
public import TruthMines.Results.EDSFixedAlphabet.Midpoint

/-!
# The fixed-alphabet mortality bound for partial injections

The only completion maps used in the proof estimate the two layer
means. The midpoint theorem supplies a word over the original alphabet.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.PartialBound

open scoped BigOperators
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.Costs
open TruthMines.Results.EDSFixedAlphabet.DirectionalBound
open TruthMines.Results.EDSFixedAlphabet.Grounding
open TruthMines.Results.EDSFixedAlphabet.HalfLayer
open TruthMines.Results.EDSFixedAlphabet.Marginals
open TruthMines.Results.EDSFixedAlphabet.Midpoint
open TruthMines.Results.EDSFixedAlphabet.PermutationBridge

variable {Q α : Type*} [Fintype Q] [Fintype α]

private theorem log_tiltCap_le [Nonempty Q] :
    Real.log (tiltCap Q) ≤ 2*((Nat.log 2 (Fintype.card Q+1)+1 : ℕ) : ℝ) := by
  let m := Fintype.card Q
  let L := Nat.log 2 (m+1)+1
  have hpNat : m+1 < 2^L := Nat.lt_pow_succ_log_self (by decide) (m+1)
  have hp : (m : ℝ)+1 ≤ (2 : ℝ)^L := by exact_mod_cast hpNat.le
  have hc : tiltCap Q ≤ ((2 : ℝ)^L)^2 := by
    unfold tiltCap
    change 1+(m : ℝ)^2 ≤ ((2 : ℝ)^L)^2
    calc
      _ ≤ ((m : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ ≤ _ := by
        rw [pow_two,pow_two]
        exact mul_le_mul hp hp (by positivity) (by positivity)
  have hC : 0 < tiltCap Q := lt_trans zero_lt_one (one_lt_tiltCap (Q := Q))
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  change Real.log (tiltCap Q) ≤ 2*(L : ℝ)
  calc
    _ ≤ Real.log (((2 : ℝ)^L)^2) := Real.log_le_log hC hc
    _ = 2*((L : ℝ)*Real.log 2) := by rw [Real.log_pow, Real.log_pow]; norm_num
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) L)]

theorem four_meanBudget_le [Nonempty Q] [Nonempty α] :
    4*meanBudget Q α ≤ ((40*budget (Fintype.card α) (Fintype.card Q) : ℕ) : ℝ) := by
  let m := Fintype.card Q
  let k := Fintype.card α
  let L := Nat.log 2 (m+1)+1
  let N := k*m*L
  let S := Real.sqrt (N : ℝ)
  let G := gapScale Q α
  have hL : 1 ≤ L := by unfold L; omega
  have hk : 1 ≤ k := Fintype.card_pos
  have hN : (N : ℝ) = (k : ℝ)*(m : ℝ)*(L : ℝ) := by simp [N]
  have hmN : m ≤ N := by
    calc
      m = 1*m := (Nat.one_mul m).symm
      _ ≤ k*m := Nat.mul_le_mul_right m hk
      _ = (k*m)*1 := (Nat.mul_one _).symm
      _ ≤ N := Nat.mul_le_mul_left _ hL
  have hs : Real.sqrt (m : ℝ) ≤ S := Real.sqrt_le_sqrt (by exact_mod_cast hmN)
  have hG : G*Real.sqrt (m : ℝ) ≤ 2*S := by
    have hlog := log_tiltCap_le (Q := Q)
    have hprod : 0 ≤ 2*Real.log (tiltCap Q)*(k : ℝ) := by
      have hh := (Real.log_pos (one_lt_tiltCap (Q := Q))).le
      positivity
    unfold G gapScale S
    change Real.sqrt (2*Real.log (tiltCap Q)*(k : ℝ))*Real.sqrt (m : ℝ) ≤ _
    rw [← Real.sqrt_mul hprod]
    calc
      _ ≤ Real.sqrt (4*(N : ℝ)) := by
        apply Real.sqrt_le_sqrt
        rw [hN]
        nlinarith [mul_le_mul_of_nonneg_right hlog
          (show 0 ≤ 2*(k : ℝ)*(m : ℝ) by positivity)]
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by positivity)]
  have hcore : 4*meanBudget Q α ≤ 40*(m : ℝ)*S := by
    unfold meanBudget
    change 4*((m : ℝ)*(2*(1+2*G)*Real.sqrt (m : ℝ))) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*(m : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hG (show 0 ≤ 16*(m : ℝ) by positivity)]
  have hS : S ≤ ((N.sqrt+1 : ℕ) : ℝ) := by
    have hNat : N ≤ (N.sqrt+1)*(N.sqrt+1) := (Nat.lt_succ_sqrt N).le
    have hReal : (N : ℝ) ≤ ((N.sqrt+1 : ℕ) : ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast hNat
    exact (Real.sqrt_le_sqrt hReal).trans_eq (Real.sqrt_sq (by positivity))
  have hB : m*(N.sqrt+1) ≤ budget k m := by
    unfold budget budgetFactor
    change m*(N.sqrt+1) ≤ m*(L+(N.sqrt+1))
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ 40*(m : ℝ)*S := hcore
    _ ≤ 40*(m : ℝ)*((N.sqrt+1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := by
      have hNat : 40*m*(N.sqrt+1) ≤ 40*budget k m := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 40 hB
      exact_mod_cast hNat

theorem exists_short_mortal [DecidableEq Q] [Nonempty Q] [Nonempty α]
    (F : α → Q → Option Q) (hF : ∀ a, IsPartialInjection (F a)) (hm : Mortal F) :
    ∃ w : List α, (∀ q : Q, runPartial F w (some q) = none) ∧
      w.length ≤ 40*budget (Fintype.card α) (Fintype.card Q) := by
  classical
  let m := Fintype.card Q
  let t := m/2
  let G := transpose F
  let D := meanBudget Q α
  have hD : 0 ≤ D := by
    unfold D meanBudget
    have hh : 0 ≤ gapScale Q α := Real.sqrt_nonneg _
    positivity
  have hgm : Mortal G := transpose_mortal F hF hm
  obtain ⟨P,hP⟩ := exists_completion F hF
  obtain ⟨P',hP'⟩ := exists_completion G (transpose_is_inj F hF)
  have hFmean := half_layer_mean F P hP hm t (by unfold t m; omega)
  have hTmean := half_layer_mean G P' hP' hgm (m-t) (by unfold t m; omega)
  have ht : t ≤ m := by unfold t; omega
  have hfc (S : Finset Q) : 0 ≤ realCost F S ∧
      ∃ w : List α, (∀ q ∈ S, runPartial F w (some q)=none) ∧
        (w.length : ℝ) ≤ realCost F S := by
    obtain ⟨w,hlen,hw⟩ := cost_attained F hm S
    refine ⟨by unfold realCost; positivity,w,hw,?_⟩
    unfold realCost
    rw [hlen]
  have htc (S : Finset Q) : 0 ≤ realCost G S ∧
      ∃ w : List α, (∀ q ∈ S, runPartial G w (some q)=none) ∧
        (w.length : ℝ) ≤ realCost G S := by
    obtain ⟨w,hlen,hw⟩ := cost_attained G hgm S
    refine ⟨by unfold realCost; positivity,w,hw,?_⟩
    unfold realCost
    rw [hlen]
  have hFA : (∑ S ∈ (Finset.univ : Finset Q).powersetCard t, realCost F S) ≤
      D*(((Finset.univ : Finset Q).powersetCard t).card : ℝ) := by
    have hpos : 0 < (((Finset.univ : Finset Q).powersetCard t).card : ℝ) := by
      exact_mod_cast (Finset.powersetCard_nonempty.mpr (by simpa [m] using ht)).card_pos
    exact (div_le_iff₀ hpos).mp hFmean
  have hTA : (∑ S ∈ (Finset.univ : Finset Q).powersetCard (m-t), realCost G S) ≤
      D*(((Finset.univ : Finset Q).powersetCard (m-t)).card : ℝ) := by
    have hpos : 0 < (((Finset.univ : Finset Q).powersetCard (m-t)).card : ℝ) := by
      exact_mod_cast (Finset.powersetCard_nonempty.mpr (by simp [m])).card_pos
    exact (div_le_iff₀ hpos).mp hTmean
  obtain ⟨w,hw,hlen⟩ := median_splice F G (transpose_iff F hF) t ht
    (realCost F) (realCost G) D D hD hD (fun S _ => hfc S) (fun S _ => htc S) hFA hTA
  refine ⟨w,hw,?_⟩
  have hlen' : (w.length : ℝ) ≤ 4*meanBudget Q α := by unfold D at hlen; linarith
  exact_mod_cast hlen'.trans (four_meanBudget_le (Q := Q) (α := α))

universe u v

/-- Full fixed-alphabet bound in the mortal partial-injection model. -/
theorem partialInjectionBoundForty :
    ∀ (Q : Type u) (α : Type v) [Fintype Q] [Fintype α]
      (F : α → Q → Option Q), (∀ a : α, IsPartialInjection (F a)) →
      (∃ w : List α, ∀ q : Q, runPartial F w (some q) = none) →
      ∃ w : List α, (∀ q : Q, runPartial F w (some q) = none) ∧
        w.length ≤ 40 * budget (Fintype.card α) (Fintype.card Q) := by
  classical
  intro Q α _ _ F hF hm
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · let _ : IsEmpty Q := hQ
    exact ⟨[],fun q => isEmptyElim q,by simp⟩
  · let _ : Nonempty Q := hQ
    rcases isEmpty_or_nonempty α with hα | hα
    · let _ : IsEmpty α := hα
      obtain ⟨w,hw⟩ := hm
      cases w with
      | nil =>
        obtain ⟨q⟩ := hQ
        have h := hw q
        change (some q : Option Q) = none at h
        cases h
      | cons a w => exact isEmptyElim a
    · let _ : Nonempty α := hα
      have hm' : Mortal F := by
        obtain ⟨w,hw⟩ := hm
        exact ⟨w,fun q _ => hw q⟩
      exact exists_short_mortal F hF hm'

/-- Existential-constant formulation of the same theorem. -/
theorem partialInjectionBound : PartialInjectionBound.{u,v} :=
  ⟨40,partialInjectionBoundForty⟩

end TruthMines.Results.EDSFixedAlphabet.PartialBound
