module

public import TruthMines.Results.HyperDeck.Statement
public import TruthMines.Results.HyperDeck.Upgrade

/-!
# Separating any two full arrays by a low degree statistic

The exponent paid for a normalized distinguishing gap is multiplied
by (log n)^132 per axis. The degree multiplies separately by at most
(log n)^4. The same approximation precision can be used at every step.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {d n R K : ℕ} {S L : ℝ}
open AverageTrace HyperTrace
variable {p : Parameter}

variable {X Y : Tensor d}

lemma distinguish (h : Horizon p n R S) (hw : Guide n K L (angular S))
    (hl : S^(132*d) ≤ L) (hx : Full n d X) (hy : Full n d Y) (hne : X ≠ Y) :
    ∃ F, Controlled n d ((K+1)*R^d) F ∧ exp (-(S^(132*d))) ≤ ‖F X-F Y‖ := by
  induction d with
  | zero =>
    change Sym at X Y
    let F (c : Sym) := if c = X then (1:ℂ) else 0
    have hu (c : Sym) : ‖F c‖ ≤ 1 := by unfold F; split <;> simp
    refine ⟨F,⟨hu,?_⟩,?_⟩
    · rintro _ ⟨c,rfl⟩
      exact Low.const _
    have ht : Y ≠ X := Ne.symm hne
    simp [F,ht]
  | succ d ih =>
    change List (Tensor d) at X Y
    change X.length = n ∧ ∀ x ∈ X, Full n d x at hx
    change Y.length = n ∧ ∀ y ∈ Y, Full n d y at hy
    obtain ⟨i,hi,hs⟩ := split_exists hx.1 hy.1 hne
    have hp : Pairing X Y n i := ⟨hx.1,hy.1,hi,hs⟩
    have hu := hi.trans_eq hx.1.symm
    have hv := hi.trans_eq hy.1.symm
    have he : X[i] ≠ Y[i] := by
      intro ht
      apply hs.2
      rw [List.take_succ_eq_append_getElem hu,List.take_succ_eq_append_getElem hv,hs.1,ht]
    obtain ⟨f,hf,hg⟩ := ih ((h.power (by omega)).trans hl) (hx.2 _ (List.getElem_mem hu))
      (hy.2 _ (List.getElem_mem hv)) he
    have hr : 1 ≤ R := (MatrixTrace.inner h).positive
    have hk : K+1 ≤ (K+1)*R^d := Nat.le_mul_of_pos_right _ (pow_pos hr d)
    rw [Nat.mul_succ 132,pow_add] at hl
    rw [pow_succ R,← mul_assoc (K+1),Nat.mul_succ 132,pow_add]
    exact upgrade h hk hw (one_le_pow₀ h.one) hl hp hf (by
      simp only [diff,readAt,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,
        Option.getD_some]
      exact hg)

lemma parameters (h : Horizon p n R (log n)) (hd : 1 ≤ d) :
    ∃ K : ℕ, Guide n K ((log n)^(132*d)) (angular (log n)) ∧
      (↑((K+1)*R^d:ℕ):ℝ) ≤ threshold n d := by
  let L := (log n)^(132*d)
  have he : 3 + log n ≤ L := by
    have hl := h.power (show 2 ≤ 132*d by omega)
    unfold L
    nlinarith [h.large]
  have hs := h.pos
  have hn : 4 ≤ (n:ℝ) := by linarith [h.self,h.large]
  have ha : angular (log n) ≤ 1/4 := by
    rw [angular,div_le_iff₀ (by positivity)]
    have hh := h.power (show 1 ≤ 4 by decide)
    linarith [h.large]
  refine ⟨⌈2*L*√(n:ℝ)⌉₊,⟨hn,he,Nat.le_ceil _,ha⟩,?_⟩
  have hr : (R:ℝ) ≤ (log n)^4 := by linarith [h.cost_rank]
  have h₁ : 1 ≤ √(n:ℝ) := by nlinarith [sqrt_nonneg (n:ℝ),sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h₂ : 1 ≤ L := one_le_pow₀ h.one
  have hc : (↑⌈2*L*√(n:ℝ)⌉₊:ℝ)+1 ≤ 4*L*√(n:ℝ) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*L*√(n:ℝ))
    linarith [one_le_mul_of_one_le_of_one_le h₂ h₁]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  refine le_trans (b := 4*L*√(n:ℝ)*((log n)^4)^d) (by gcongr) ?_
  rw [threshold,show 136*d = 132*d+4*d by omega,pow_add,pow_mul _ 4 d]
  unfold L
  exact le_of_eq (by ring)

end

end TruthMines.Results.HyperDeck
