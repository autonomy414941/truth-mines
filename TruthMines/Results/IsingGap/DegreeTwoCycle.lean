module

public import TruthMines.Results.IsingGap.DegreeTwoLinear
public import TruthMines.Results.IsingGap.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact high-temperature expansion and endpoint-response sum nonnegativity
on a cycle `Fin m` (`m ≥ 3`) with arbitrary nonnegative couplings (including
zeros, hence also covering paths) and any distinct sites `u ≠ v` with `J u v = 0`. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

section Cycle

variable {m : ℕ}

/-- Clockwise successor on `Fin m`. -/
def cnext (hm : 0 < m) (k : Fin m) : Fin m :=
  if h : k.val + 1 < m then ⟨k.val + 1, h⟩ else ⟨0, hm⟩

/-- Counter-clockwise predecessor on `Fin m`. -/
def cprev (hm : 0 < m) (k : Fin m) : Fin m :=
  if k.val = 0 then ⟨m - 1, by omega⟩ else ⟨k.val - 1, by omega⟩

theorem cprev_cnext (hm : 0 < m) (k : Fin m) : cprev hm (cnext hm k) = k := by
  ext; simp only [cprev, cnext]; split_ifs <;> simp_all; omega

theorem cnext_cprev (hm : 0 < m) (k : Fin m) : cnext hm (cprev hm k) = k := by
  ext
  by_cases hk : k.val = 0
  · simp only [cprev, hk, ↓reduceIte, cnext]
    split_ifs with h1
    · omega
    · rfl
  · simp only [cprev, hk, ↓reduceIte, cnext]; split_ifs <;> simp_all <;> omega

theorem cnext_injective (hm : 0 < m) : Function.Injective (cnext hm) :=
  Function.LeftInverse.injective (cprev_cnext hm)

theorem cnext_ne_self (hm : 3 ≤ m) (k : Fin m) : cnext (by omega) k ≠ k := by
  intro h; have := congrArg Fin.val h; simp only [cnext] at this; split_ifs at this <;> simp at this; omega

theorem cprev_ne_self (hm : 3 ≤ m) (k : Fin m) : cprev (by omega) k ≠ k := by
  intro h; have := congrArg Fin.val h; simp only [cprev] at this; split_ifs at this <;> simp at this <;> omega

theorem cnext_ne_cprev (hm : 3 ≤ m) (k : Fin m) : cnext (by omega) k ≠ cprev (by omega) k := by
  intro h; have := congrArg Fin.val h; simp only [cnext, cprev] at this; split_ifs at this <;> simp at this <;> omega

/-- A ferromagnetic bond matrix on `Fin m` (`m ≥ 3`) is a cycle model if only
adjacent vertices modulo `m` have nonzero couplings. -/
def IsCycleBonds (hm : 3 ≤ m) (J : Bonds (Fin m)) : Prop :=
  Ferromagnetic J ∧ ∀ a b : Fin m, J a b ≠ 0 → b = cnext (by omega) a ∨ a = cnext (by omega) b

/-- Clockwise distance from `a` to `b` on `Fin m`. -/
def cdist (a b : Fin m) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else b.val + m - a.val

/-- Clockwise arc of edges from `a` to `b` on `Fin m`. -/
def carc (a b : Fin m) : Finset (Fin m) :=
  univ.filter fun k => cdist a k < cdist a b

/-- Boundary of an edge set `S` on `Fin m`: vertices incident to an odd number of edges in `S`. -/
def cbd (hm : 0 < m) (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∆ S.image (cnext hm)

theorem mem_cbd (hm : 0 < m) (S : Finset (Fin m)) (i : Fin m) :
    i ∈ cbd hm S ↔ (i ∈ S ↔ cprev hm i ∉ S) := by
  simp only [cbd, mem_symmDiff, mem_image]
  have himg : (∃ a ∈ S, cnext hm a = i) ↔ cprev hm i ∈ S := by
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [cprev_cnext]
    · intro hi; exact ⟨cprev hm i, hi, cnext_cprev hm i⟩
  rw [himg]
  tauto

theorem cbd_symmDiff (hm : 0 < m) (S T : Finset (Fin m)) :
    cbd hm (S ∆ T) = cbd hm S ∆ cbd hm T := by
  ext i
  simp only [mem_cbd, mem_symmDiff]
  tauto

theorem cbd_eq_empty_iff (hm : 0 < m) (S : Finset (Fin m)) :
    cbd hm S = ∅ ↔ S = ∅ ∨ S = univ := by
  constructor
  · intro h
    have hstep (k : Fin m) : k ∈ S ↔ cnext hm k ∈ S := by
      have hi : cnext hm k ∉ cbd hm S := by rw [h]; simp
      rw [mem_cbd, cprev_cnext] at hi
      tauto
    have hall : ∀ d : ℕ, (hd : d < m) → ((⟨0, hm⟩ : Fin m) ∈ S ↔ ⟨d, hd⟩ ∈ S) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        rw [ih (by omega), hstep ⟨d, by omega⟩]
        have heq : cnext hm ⟨d, by omega⟩ = ⟨d + 1, hd⟩ := by
          ext; simp [cnext, hd]
        rw [heq]
    by_cases h0 : (⟨0, hm⟩ : Fin m) ∈ S
    · right; ext k
      simp only [mem_univ, iff_true]
      exact (hall k.val k.isLt).mp h0
    · left; ext k
      simp only [notMem_empty, iff_false]
      intro hk
      exact h0 ((hall k.val k.isLt).mpr hk)
  · rintro (rfl | rfl)
    · simp [cbd]
    · ext i; simp [mem_cbd]

theorem cdist_self (a : Fin m) : cdist a a = 0 := by
  simp only [cdist]; split_ifs <;> omega

theorem cdist_lt (a b : Fin m) : cdist a b < m := by
  simp only [cdist]; split_ifs <;> omega

theorem cdist_pos {a b : Fin m} (h : a ≠ b) : 0 < cdist a b := by
  have hval : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  simp only [cdist]; split_ifs <;> omega

theorem cdist_cprev (hm : 0 < m) (a i : Fin m) :
    cdist a (cprev hm i) = if i = a then m - 1 else cdist a i - 1 := by
  by_cases hia : i = a
  · subst hia; simp only [↓reduceIte, cdist, cprev]; split_ifs <;> simp_all <;> omega
  · have hval : i.val ≠ a.val := fun hv => hia (Fin.ext hv)
    simp only [hia, ↓reduceIte, cdist, cprev]; split_ifs <;> simp_all <;> omega

theorem cbd_carc (hm : 0 < m) {a b : Fin m} (hab : a ≠ b) :
    cbd hm (carc a b) = {a, b} := by
  have hd_pos : 0 < cdist a b := cdist_pos hab
  have hd_lt : cdist a b < m := cdist_lt a b
  ext i
  rw [mem_cbd, mem_insert, mem_singleton]
  simp only [carc, mem_filter, mem_univ, true_and, cdist_cprev]
  by_cases hia : i = a
  · subst hia
    simp only [cdist_self, ↓reduceIte, true_or, iff_true]
    constructor <;> intro _ <;> omega
  · by_cases hib : i = b
    · subst hib
      simp only [hia, ↓reduceIte, or_true, iff_true]
      constructor <;> intro h <;> omega
    · simp only [hia, hib, ↓reduceIte, or_self, iff_false]
      have hdi : 0 < cdist a i := cdist_pos (Ne.symm hia)
      have hne : cdist a i ≠ cdist a b := by
        have hv : i.val ≠ b.val := fun h => hib (Fin.ext h)
        simp only [cdist]; split_ifs <;> omega
      intro hiff
      by_cases hlt : cdist a i < cdist a b
      · exact (hiff.mp hlt) (by omega)
      · exact hlt (hiff.mpr (by omega))

theorem cdist_cnext (hm : 3 ≤ m) (u : Fin m) : cdist u (cnext (by omega) u) = 1 := by
  have hu := u.isLt
  simp only [cdist, cnext]
  split_ifs <;> simp_all <;> omega

theorem cdist_cprev_self (hm : 3 ≤ m) (u : Fin m) : cdist (cprev (by omega) u) u = 1 := by
  have hu := u.isLt
  simp only [cdist, cprev]
  split_ifs <;> simp_all <;> omega

theorem mem_carc {a b k : Fin m} : k ∈ carc a b ↔ cdist a k < cdist a b := by
  simp [carc]

theorem carc_compl {a b : Fin m} (hab : a ≠ b) :
    (carc a b)ᶜ = carc b a := by
  ext k
  have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have ha := a.isLt; have hb := b.isLt; have hk := k.isLt
  simp only [mem_compl, mem_carc, not_lt, cdist]
  split_ifs <;> omega

theorem cbd_eq_pair_iff (hm : 0 < m) {a b : Fin m} (hab : a ≠ b) (S : Finset (Fin m)) :
    cbd hm S = {a, b} ↔ S = carc a b ∨ S = carc b a := by
  have h1 : cbd hm S = {a, b} ↔ cbd hm (S ∆ carc a b) = ∅ := by
    rw [cbd_symmDiff, cbd_carc hm hab]
    exact (symmDiff_eq_bot (a := cbd hm S) (b := {a, b})).symm
  rw [h1, cbd_eq_empty_iff]
  constructor
  · rintro (h | h)
    · left; exact symmDiff_eq_bot.mp h
    · right
      rw [← carc_compl hab]
      ext k
      have hk : k ∈ S ∆ carc a b := by rw [h]; exact mem_univ k
      simp only [mem_symmDiff, mem_compl] at hk ⊢
      tauto
  · rintro (rfl | rfl)
    · left; simp
    · right
      rw [← carc_compl hab]
      ext k; simp only [mem_symmDiff, mem_compl, mem_univ, iff_true]; tauto

/-- High-temperature expansion of `pairing J (word A) 1` on a cycle model `J` on `Fin m`. -/
theorem cycle_pairing_word {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    (A : Finset (Fin m)) :
    let w : Fin m → ℝ := fun k => J k (cnext (by omega) k)
    let t : Fin m → ℝ := fun k => Real.tanh (w k)
    let C : ℝ := (2 : ℝ) ^ m * ∏ k : Fin m, Real.cosh (w k)
    pairing J (word A) 1 =
      C * ∑ S ∈ univ.filter (fun S : Finset (Fin m) => cbd (by omega) S = A), ∏ k ∈ S, t k := by
  intro w t C
  have hm0 : 0 < m := by omega
  have hJ := hcyc.1
  have hlog (x : State (Fin m)) :
      logWeight J x = ∑ k : Fin m, w k * (spin k x * spin (cnext hm0 k) x) := by
    have hfield (i : Fin m) :
        fieldAt J i x = J i (cnext hm0 i) * spin (cnext hm0 i) x +
          J i (cprev hm0 i) * spin (cprev hm0 i) x := by
      rw [fieldAt, ← sum_subset (subset_univ ({cnext hm0 i, cprev hm0 i} : Finset (Fin m)))]
      · rw [sum_pair (cnext_ne_cprev hm i)]
      · intro j _ hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        have hzero : J i j = 0 := by
          by_contra hne
          rcases hcyc.2 i j hne with rfl | h
          · exact hj.1 rfl
          · have : j = cprev hm0 i := by rw [h, cprev_cnext]
            exact hj.2 this
        simp [hzero]
    rw [logWeight]
    have hsum : (∑ i : Fin m, spin i x * fieldAt J i x) =
        (∑ i : Fin m, w i * (spin i x * spin (cnext hm0 i) x)) +
        (∑ i : Fin m, J i (cprev hm0 i) * (spin i x * spin (cprev hm0 i) x)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [hfield i]; simp only [w]; ring
    have hshift : (∑ i : Fin m, J i (cprev hm0 i) * (spin i x * spin (cprev hm0 i) x)) =
        ∑ k : Fin m, w k * (spin k x * spin (cnext hm0 k) x) := by
      let e : Fin m ≃ Fin m := Equiv.ofBijective (cprev hm0)
        ⟨Function.LeftInverse.injective (cnext_cprev hm0),
         Function.RightInverse.surjective (cprev_cnext hm0)⟩
      refine Fintype.sum_equiv e _ _ ?_
      intro i
      have he : e i = cprev hm0 i := rfl
      rw [he, show w (cprev hm0 i) = J (cprev hm0 i) i by simp only [w, cnext_cprev],
        cnext_cprev, hJ.symm i (cprev hm0 i)]
      ring
    rw [hsum, hshift]; ring
  have hgibbs (x : State (Fin m)) :
      gibbs J x = (∏ k : Fin m, Real.cosh (w k)) *
        ∑ S : Finset (Fin m), (∏ k ∈ S, t k) * word (cbd hm0 S) x := by
    rw [gibbs, hlog x, Real.exp_sum]
    have hexp (k : Fin m) :
        Real.exp (w k * (spin k x * spin (cnext hm0 k) x)) =
        Real.cosh (w k) * (1 + t k * (spin k x * spin (cnext hm0 k) x)) := by
      have habs : |spin k x * spin (cnext hm0 k) x| = 1 := by simp [abs_mul]
      rw [mul_comm, exp_spin _ _ habs, mul_comm (spin k x * _)]
    simp_rw [hexp]
    rw [prod_mul_distrib, prod_one_add, powerset_univ]
    congr 1
    apply sum_congr rfl
    intro S _
    rw [prod_mul_distrib]
    congr 1
    rw [prod_mul_distrib]
    have h1 : (∏ k ∈ S, spin k x) = word S x := rfl
    have h2 : (∏ k ∈ S, spin (cnext hm0 k) x) = word (S.image (cnext hm0)) x := by
      rw [word, prod_image (fun a _ b _ h => cnext_injective hm0 h)]
    rw [h1, h2]
    have hmul := congrFun (word_mul_word S (S.image (cnext hm0))) x
    simpa [Pi.mul_apply, cbd] using hmul
  simp only [pairing, Pi.one_apply, mul_one, hgibbs]
  have hrew :
      (∑ x : State (Fin m), (∏ k : Fin m, Real.cosh (w k)) *
          (∑ S : Finset (Fin m), (∏ k ∈ S, t k) * word (cbd hm0 S) x) * word A x) =
      (∏ k : Fin m, Real.cosh (w k)) *
        ∑ S : Finset (Fin m), (∏ k ∈ S, t k) * ∑ x : State (Fin m), word (A ∆ cbd hm0 S) x := by
    rw [mul_sum]
    trans ∑ S : Finset (Fin m), ∑ x : State (Fin m),
        (∏ k : Fin m, Real.cosh (w k)) * ((∏ k ∈ S, t k) * word (cbd hm0 S) x) * word A x
    · rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [mul_sum, sum_mul]
    · apply sum_congr rfl
      intro S _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro x _
      have hmul := congrFun (word_mul_word A (cbd hm0 S)) x
      simp only [Pi.mul_apply] at hmul
      rw [← hmul]; ring
  rw [hrew]
  have hsum_word (S : Finset (Fin m)) :
      (∑ x : State (Fin m), word (A ∆ cbd hm0 S) x) =
      if cbd hm0 S = A then (2 : ℝ) ^ m else 0 := by
    rw [sum_word]
    have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
    rw [hcard]
    have hiff : A ∆ cbd hm0 S = ∅ ↔ cbd hm0 S = A := by
      rw [show (A ∆ cbd hm0 S = ∅) ↔ (A ∆ cbd hm0 S = ⊥) from Iff.rfl, symmDiff_eq_bot, eq_comm]
    by_cases h : cbd hm0 S = A
    · simp [h]
    · simp [h, mt hiff.mp h]
  simp_rw [hsum_word]
  simp only [mul_ite, mul_zero, ← sum_filter]
  simp only [C, mul_sum]
  apply sum_congr rfl
  intro S _
  ring

/-- Edge weight on edge `(k, cnext k)` of the cycle. -/
def cweight (hm : 0 < m) (J : Bonds (Fin m)) (k : Fin m) : ℝ := J k (cnext hm k)

/-- Hyperbolic tangent of the edge weight on `(k, cnext k)`. -/
def ctanh (hm : 0 < m) (J : Bonds (Fin m)) (k : Fin m) : ℝ := Real.tanh (cweight hm J k)

/-- High-temperature prefactor `2^m ∏ cosh w_k`. -/
def cscale (hm : 0 < m) (J : Bonds (Fin m)) : ℝ :=
  (2 : ℝ) ^ m * ∏ k : Fin m, Real.cosh (cweight hm J k)

/-- Product of `tanh` edge weights over a set `S` of edges. -/
def cprod (hm : 0 < m) (J : Bonds (Fin m)) (S : Finset (Fin m)) : ℝ :=
  ∏ k ∈ S, ctanh hm J k

/-- Product of `tanh` edge weights around the entire cycle. -/
def cfull (hm : 0 < m) (J : Bonds (Fin m)) : ℝ := cprod hm J univ

/-- Product of `tanh` edge weights along the clockwise arc from `a` to `b`. -/
def carcProd (hm : 0 < m) (J : Bonds (Fin m)) (a b : Fin m) : ℝ := cprod hm J (carc a b)

theorem ctanh_nonneg {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J) (k : Fin m) :
    0 ≤ ctanh (by omega) J k :=
  tanh_nonneg (hcyc.1.nonneg k _)

theorem ctanh_lt_one (hm : 0 < m) (J : Bonds (Fin m)) (k : Fin m) :
    ctanh hm J k < 1 :=
  (abs_lt.mp (Real.abs_tanh_lt_one _)).2

theorem cscale_pos (hm : 0 < m) (J : Bonds (Fin m)) :
    0 < cscale hm J := by
  unfold cscale
  positivity

theorem cprod_nonneg {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    (S : Finset (Fin m)) : 0 ≤ cprod (by omega) J S :=
  prod_nonneg fun k _ => ctanh_nonneg hcyc k

theorem cprod_le_one {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    (S : Finset (Fin m)) : cprod (by omega) J S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [cprod]
  | insert a s ha ih =>
    unfold cprod at ih ⊢
    rw [prod_insert ha]
    have h1 := ctanh_nonneg hcyc a
    have h2 := (ctanh_lt_one (by omega) J a).le
    have h3 : 0 ≤ ∏ x ∈ s, ctanh (by omega) J x := cprod_nonneg hcyc s
    nlinarith

theorem cfull_lt_one {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J) :
    cfull (by omega) J < 1 := by
  have hm0 : 0 < m := by omega
  have h0 : (⟨0, hm0⟩ : Fin m) ∈ (univ : Finset (Fin m)) := mem_univ _
  unfold cfull cprod
  rw [← mul_prod_erase _ _ h0]
  have hlt : ctanh hm0 J ⟨0, hm0⟩ < 1 := ctanh_lt_one hm0 J _
  have hle : ∏ x ∈ univ.erase ⟨0, hm0⟩, ctanh hm0 J x ≤ 1 := cprod_le_one hcyc _
  have hnn : 0 ≤ ∏ x ∈ univ.erase ⟨0, hm0⟩, ctanh hm0 J x := cprod_nonneg hcyc _
  have hnn0 : 0 ≤ ctanh hm0 J ⟨0, hm0⟩ := ctanh_nonneg hcyc _
  nlinarith

theorem cprod_mul_compl (hm : 0 < m) (J : Bonds (Fin m)) (S : Finset (Fin m)) :
    cprod hm J S * cprod hm J Sᶜ = cfull hm J := by
  unfold cprod cfull
  rw [← prod_union disjoint_compl_right, union_compl]
  rfl

theorem carcProd_mul_symm (hm : 0 < m) (J : Bonds (Fin m)) {a b : Fin m} (hab : a ≠ b) :
    carcProd hm J a b * carcProd hm J b a = cfull hm J := by
  unfold carcProd
  rw [← carc_compl hab]
  exact cprod_mul_compl hm J (carc a b)

theorem cycle_pairing_one {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J) :
    pairing J 1 1 = cscale (by omega) J * (1 + cfull (by omega) J) := by
  have hm0 : 0 < m := by omega
  have h1 : (1 : Obs (Fin m)) = word ∅ := by ext x; simp [word]
  nth_rw 1 [h1]
  rw [cycle_pairing_word hcyc ∅]
  have hfilt : univ.filter (fun S : Finset (Fin m) => cbd hm0 S = ∅) = {∅, univ} := by
    ext S; simp [cbd_eq_empty_iff]
  have hne : (∅ : Finset (Fin m)) ≠ univ := by
    intro h; have : (⟨0, hm0⟩ : Fin m) ∈ (∅ : Finset (Fin m)) := by rw [h]; exact mem_univ _
    simp at this
  dsimp only
  rw [hfilt, sum_pair hne]
  simp [cscale, cfull, cprod, ctanh, cweight]

theorem cycle_pairing_spin {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    {a b : Fin m} (hab : a ≠ b) :
    pairing J (spin a) (spin b) = cscale (by omega) J * (carcProd (by omega) J a b + carcProd (by omega) J b a) := by
  have hm0 : 0 < m := by omega
  have hmul : pairing J (spin a) (spin b) = pairing J (word {a, b}) 1 := by
    simp only [pairing, Pi.one_apply, mul_one]
    apply sum_congr rfl
    intro x _
    have hw : word ({a, b} : Finset (Fin m)) x = spin a x * spin b x := by
      simp [word, prod_pair hab]
    rw [hw]; ring
  rw [hmul, cycle_pairing_word hcyc {a, b}]
  have hfilt : univ.filter (fun S : Finset (Fin m) => cbd hm0 S = {a, b}) = {carc a b, carc b a} := by
    ext S; simp [cbd_eq_pair_iff hm0 hab]
  have hne : carc a b ≠ carc b a := by
    intro h
    have ha1 : a ∈ carc a b := by simp [carc, cdist_self, cdist_pos hab]
    have ha2 : a ∉ carc b a := by simp [carc]
    rw [h] at ha1; exact ha2 ha1
  dsimp only
  rw [hfilt, sum_pair hne]
  rfl

theorem cycle_pairing_spin_self {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    (a : Fin m) :
    pairing J (spin a) (spin a) = cscale (by omega) J * (1 + cfull (by omega) J) := by
  have h : pairing J (spin a) (spin a) = pairing J 1 1 := by
    simp only [pairing, Pi.one_apply, mul_one]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc, spin_sq, mul_one]
  rw [h, cycle_pairing_one hcyc]

/-- Local variance coefficient `κ₀(u) = (1 - t₁²)(1 - t₂²) / (1 - t₁² t₂²)` at vertex `u`. -/
def ckappa0 (hm : 0 < m) (J : Bonds (Fin m)) (u : Fin m) : ℝ :=
  let t₁ := ctanh hm J u
  let t₂ := ctanh hm J (cprev hm u)
  (1 - t₁ ^ 2) * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)

theorem ckappa0_pos (hm : 0 < m) (J : Bonds (Fin m)) (u : Fin m) :
    0 < ckappa0 hm J u := by
  unfold ckappa0
  have h1 : |ctanh hm J u| < 1 := Real.abs_tanh_lt_one _
  have h2 : |ctanh hm J (cprev hm u)| < 1 := Real.abs_tanh_lt_one _
  have hs1 : ctanh hm J u ^ 2 < 1 := by nlinarith [abs_lt.mp h1]
  have hs2 : ctanh hm J (cprev hm u) ^ 2 < 1 := by nlinarith [abs_lt.mp h2]
  have hden : 0 < 1 - ctanh hm J u ^ 2 * ctanh hm J (cprev hm u) ^ 2 := by
    nlinarith [sq_nonneg (ctanh hm J u), sq_nonneg (ctanh hm J (cprev hm u))]
  exact div_pos (mul_pos (by linarith) (by linarith)) hden

/-- Exact high-temperature formula for `pairing J (word A) (variance J u)` whenever `u ∉ A`:
every edge set `S` with boundary `A` gets weight `+κ₀(u)` if `u ∉ S` and `-κ₀(u)` if `u ∈ S`. -/
theorem cycle_pairing_word_variance {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    {u : Fin m} {A : Finset (Fin m)} (hu : u ∉ A) :
    pairing J (word A) (variance J u) =
      cscale (by omega) J * ckappa0 (by omega) J u *
        ∑ S ∈ univ.filter (fun S : Finset (Fin m) => cbd (by omega) S = A),
          (if u ∈ S then -(1 : ℝ) else 1) * cprod (by omega) J S := by
  have hm0 : 0 < m := by omega
  have hJ := hcyc.1
  let t₁ := ctanh hm0 J u
  let t₂ := ctanh hm0 J (cprev hm0 u)
  let κ₀ := ckappa0 hm0 J u
  let α := κ₀ * (1 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
  let β := κ₀ * (2 * t₁ * t₂) / (1 - t₁ ^ 2 * t₂ ^ 2)
  have ht₁ : |t₁| < 1 := Real.abs_tanh_lt_one _
  have ht₂ : |t₂| < 1 := Real.abs_tanh_lt_one _
  have ht₁_sq : t₁ ^ 2 < 1 := by nlinarith [abs_lt.mp ht₁]
  have ht₂_sq : t₂ ^ 2 < 1 := by nlinarith [abs_lt.mp ht₂]
  have hd : 1 - t₁ ^ 2 * t₂ ^ 2 ≠ 0 := by nlinarith [sq_nonneg t₁, sq_nonneg t₂]
  have hfield (x : State (Fin m)) :
      fieldAt J u x = cweight hm0 J u * spin (cnext hm0 u) x +
        cweight hm0 J (cprev hm0 u) * spin (cprev hm0 u) x := by
    rw [fieldAt, ← sum_subset (subset_univ ({cnext hm0 u, cprev hm0 u} : Finset (Fin m)))]
    · rw [sum_pair (cnext_ne_cprev hm u)]
      simp only [cweight, cnext_cprev, hJ.symm u (cprev hm0 u)]
    · intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      have hzero : J u j = 0 := by
        by_contra hne
        rcases hcyc.2 u j hne with rfl | h
        · exact hj.1 rfl
        · have : j = cprev hm0 u := by rw [h, cprev_cnext]
          exact hj.2 this
      simp [hzero]
  have hvar (x : State (Fin m)) :
      variance J u x = α - β * word ({cnext hm0 u, cprev hm0 u} : Finset (Fin m)) x := by
    have hsp (k : Fin m) : spin k x = 1 ∨ spin k x = -1 := by unfold spin; split_ifs <;> simp
    have hsech := sech_sq_two_spins (J₁ := cweight hm0 J u) (J₂ := cweight hm0 J (cprev hm0 u))
      (hsp (cnext hm0 u)) (hsp (cprev hm0 u))
    have hw : word ({cnext hm0 u, cprev hm0 u} : Finset (Fin m)) x =
        spin (cnext hm0 u) x * spin (cprev hm0 u) x := by
      simp [word, prod_pair (cnext_ne_cprev hm u)]
    rw [hw]
    simp only [variance, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, bias, hfield x]
    rw [← sq]
    exact hsech
  let Eu : Finset (Fin m) := {u, cprev hm0 u}
  have hu_ne_prev : u ≠ cprev hm0 u := (cprev_ne_self hm u).symm
  have hcbd_Eu : cbd hm0 Eu = {cnext hm0 u, cprev hm0 u} := by
    ext i
    rw [mem_cbd, mem_insert, mem_singleton]
    simp only [Eu, mem_insert, mem_singleton]
    have hprev_eq (x : Fin m) : cprev hm0 i = x ↔ i = cnext hm0 x := by
      constructor
      · intro h; rw [← h, cnext_cprev]
      · intro h; rw [h, cprev_cnext]
    rw [hprev_eq u, hprev_eq (cprev hm0 u), cnext_cprev]
    have h1 := cnext_ne_self hm u
    have h2 := cprev_ne_self hm u
    have h3 := cnext_ne_cprev hm u
    by_cases hi1 : i = u <;> by_cases hi2 : i = cprev hm0 u <;> by_cases hi3 : i = cnext hm0 u <;>
      simp_all
  have hdecomp :
      pairing J (word A) (variance J u) =
      α * pairing J (word A) 1 - β * pairing J (word (A ∆ cbd hm0 Eu)) 1 := by
    simp only [pairing, Pi.one_apply, mul_one, hvar]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have hmul := congrFun (word_mul_word A (cbd hm0 Eu)) x
    simp only [Pi.mul_apply] at hmul
    rw [hcbd_Eu] at hmul ⊢
    rw [← hmul]; ring
  rw [hdecomp, cycle_pairing_word hcyc A, cycle_pairing_word hcyc (A ∆ cbd hm0 Eu)]
  dsimp only
  change α * (cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), cprod hm0 J S) -
      β * (cscale hm0 J * ∑ T ∈ univ.filter (fun T => cbd hm0 T = A ∆ cbd hm0 Eu), cprod hm0 J T) = _
  have hshift :
      (∑ T ∈ univ.filter (fun T => cbd hm0 T = A ∆ cbd hm0 Eu), cprod hm0 J T) =
      ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), cprod hm0 J (S ∆ Eu) := by
    refine sum_bij (fun T _ => T ∆ Eu) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      rw [cbd_symmDiff, hT, symmDiff_assoc, symmDiff_self, symmDiff_bot]
    · intro T₁ _ T₂ _ h
      have := congrArg (fun X => X ∆ Eu) h
      simpa using this
    · intro S hS
      refine ⟨S ∆ Eu, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      rw [cbd_symmDiff, hS]
    · intro T _
      simp
  rw [hshift]
  have halg_outer :
      α * (cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), cprod hm0 J S) -
      β * (cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), cprod hm0 J (S ∆ Eu)) =
      cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A),
        (α * cprod hm0 J S - β * cprod hm0 J (S ∆ Eu)) := by
    have h1 : α * (cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), cprod hm0 J S) =
        cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), (α * cprod hm0 J S) := by
      rw [← mul_sum]; ring
    have h2 : β * (cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), cprod hm0 J (S ∆ Eu)) =
        cscale hm0 J * ∑ S ∈ univ.filter (fun S => cbd hm0 S = A), (β * cprod hm0 J (S ∆ Eu)) := by
      rw [← mul_sum]; ring
    rw [h1, h2, ← mul_sub, ← sum_sub_distrib]
  rw [halg_outer, mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  simp only [mem_filter, mem_univ, true_and] at hS
  have hmem : u ∈ S ↔ cprev hm0 u ∈ S := by
    have hnot : u ∉ cbd hm0 S := by rw [hS]; exact hu
    rw [mem_cbd] at hnot
    tauto
  have hprod_Eu : cprod hm0 J Eu = t₁ * t₂ := by
    unfold cprod Eu
    rw [prod_pair hu_ne_prev]
  by_cases huS : u ∈ S
  · have hprevS : cprev hm0 u ∈ S := hmem.mp huS
    have hsub : Eu ⊆ S := by
      intro k hk; simp only [Eu, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hsdiff : S ∆ Eu = S \ Eu := symmDiff_of_ge hsub
    have hprod_S : cprod hm0 J S = t₁ * t₂ * cprod hm0 J (S \ Eu) := by
      unfold cprod
      rw [← prod_sdiff hsub, mul_comm, ← hprod_Eu]; rfl
    rw [hsdiff, hprod_S]
    simp only [huS, ↓reduceIte]
    have hid := alpha_mul_sub_beta t₁ t₂ (cprod hm0 J (S \ Eu)) hd
    dsimp only at hid
    simp only [α, β, κ₀, ckappa0] at hid ⊢
    linarith [hid]
  · have hprevS : cprev hm0 u ∉ S := fun h => huS (hmem.mpr h)
    have hdisj : Disjoint S Eu := by
      rw [disjoint_right]
      intro k hk; simp only [Eu, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hsdiff : S ∆ Eu = S ∪ Eu := by
      ext k; simp only [mem_symmDiff, mem_union]
      have hk := Finset.disjoint_left.mp hdisj
      tauto
    have hprod_sd : cprod hm0 J (S ∆ Eu) = cprod hm0 J S * (t₁ * t₂) := by
      rw [hsdiff]; unfold cprod; rw [prod_union hdisj]; exact congrArg _ hprod_Eu
    rw [hprod_sd]
    simp only [huS, ↓reduceIte]
    have hid := alpha_sub_beta_mul t₁ t₂ hd
    dsimp only at hid
    have hfactor : α * cprod hm0 J S - β * (cprod hm0 J S * (t₁ * t₂)) =
        (α - β * (t₁ * t₂)) * cprod hm0 J S := by ring
    rw [hfactor]
    simp only [α, β, κ₀, ckappa0] at hid ⊢
    rw [hid]; ring

theorem cycle_pairing_variance_one {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    (u : Fin m) :
    pairing J 1 (variance J u) =
      cscale (by omega) J * ckappa0 (by omega) J u * (1 - cfull (by omega) J) := by
  have hm0 : 0 < m := by omega
  have h1 : (1 : Obs (Fin m)) = word ∅ := by ext x; simp [word]
  rw [h1, cycle_pairing_word_variance hcyc (notMem_empty u)]
  have hfilt : univ.filter (fun S : Finset (Fin m) => cbd hm0 S = ∅) = {∅, univ} := by
    ext S; simp [cbd_eq_empty_iff]
  have hne : (∅ : Finset (Fin m)) ≠ univ := by
    intro h; have : u ∈ (∅ : Finset (Fin m)) := by rw [h]; exact mem_univ u
    simp at this
  rw [hfilt, sum_pair hne]
  simp only [notMem_empty, ↓reduceIte, mem_univ, one_mul, neg_mul, cprod, prod_empty, cfull]
  ring

/-- Arc decomposition helper: for `j` strictly inside `carc u v`, `carc u j` and `carc j v`
partition `carc u v`, and `u ∉ carc j v` while `u ∈ carc v j`. -/
theorem carc_interior_split {u v j : Fin m} (huv : u ≠ v)
    (hju : j ≠ u) (hjv : j ≠ v) (hmem : j ∈ carc u v) :
    carc u j ∪ carc j v = carc u v ∧ Disjoint (carc u j) (carc j v) ∧
    u ∉ carc j v ∧ u ∈ carc v j ∧
    carc v j = carc v u ∪ carc u j ∧ Disjoint (carc v u) (carc u j) ∧
    carc j u = carc j v ∪ carc v u ∧ Disjoint (carc j v) (carc v u) := by
  have hu := u.isLt; have hv := v.isLt; have hj := j.isLt
  have huv_v : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hju_v : j.val ≠ u.val := fun h => hju (Fin.ext h)
  have hjv_v : j.val ≠ v.val := fun h => hjv (Fin.ext h)
  simp only [mem_carc, cdist] at hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k; have hk := k.isLt
    simp only [mem_union, mem_carc, cdist]
    split_ifs at hmem ⊢ <;> omega
  · rw [disjoint_left]; intro k hk1 hk2; have hk := k.isLt
    simp only [mem_carc, cdist] at hk1 hk2
    split_ifs at hmem hk1 hk2 <;> omega
  · simp only [mem_carc, not_lt, cdist]
    split_ifs at hmem ⊢ <;> omega
  · simp only [mem_carc, cdist]
    split_ifs at hmem ⊢ <;> omega
  · ext k; have hk := k.isLt
    simp only [mem_union, mem_carc, cdist]
    split_ifs at hmem ⊢ <;> omega
  · rw [disjoint_left]; intro k hk1 hk2; have hk := k.isLt
    simp only [mem_carc, cdist] at hk1 hk2
    split_ifs at hmem hk1 hk2 <;> omega
  · ext k; have hk := k.isLt
    simp only [mem_union, mem_carc, cdist]
    split_ifs at hmem ⊢ <;> omega
  · rw [disjoint_left]; intro k hk1 hk2; have hk := k.isLt
    simp only [mem_carc, cdist] at hk1 hk2
    split_ifs at hmem hk1 hk2 <;> omega

theorem cycle_pairing_spin_variance_interior {hm : 3 ≤ m} {J : Bonds (Fin m)}
    (hcyc : IsCycleBonds hm J) {u v j : Fin m} (huv : u ≠ v)
    (hju : j ≠ u) (hjv : j ≠ v) (hmem : j ∈ carc u v) :
    pairing J (spin j) (spin v * variance J u) =
      cscale (by omega) J * ckappa0 (by omega) J u *
        (carcProd (by omega) J j v - carcProd (by omega) J v u * carcProd (by omega) J u j) := by
  have hm0 : 0 < m := by omega
  have hsplit := carc_interior_split huv hju hjv hmem
  have hmul : pairing J (spin j) (spin v * variance J u) =
      pairing J (word ({j, v} : Finset (Fin m))) (variance J u) := by
    simp only [pairing, Pi.mul_apply]
    apply sum_congr rfl
    intro x _
    have hw : word ({j, v} : Finset (Fin m)) x = spin j x * spin v x := by
      simp [word, prod_pair hjv]
    rw [hw]; ring
  have hu_not : u ∉ ({j, v} : Finset (Fin m)) := by
    simp [Ne.symm hju, huv]
  rw [hmul, cycle_pairing_word_variance hcyc hu_not]
  have hfilt : univ.filter (fun S : Finset (Fin m) => cbd hm0 S = {j, v}) = {carc j v, carc v j} := by
    ext S; simp [cbd_eq_pair_iff hm0 hjv]
  have hne : carc j v ≠ carc v j := by
    intro h
    have hj1 : j ∈ carc j v := by simp [carc, cdist_self, cdist_pos hjv]
    have hj2 : j ∉ carc v j := by simp [carc]
    rw [h] at hj1; exact hj2 hj1
  rw [hfilt, sum_pair hne]
  have hu1 : u ∉ carc j v := hsplit.2.2.1
  have hu2 : u ∈ carc v j := hsplit.2.2.2.1
  have hprod_vj : cprod hm0 J (carc v j) = carcProd hm0 J v u * carcProd hm0 J u j := by
    rw [hsplit.2.2.2.2.1]
    exact prod_union hsplit.2.2.2.2.2.1
  simp only [hu1, hu2, ↓reduceIte, one_mul, neg_mul, hprod_vj, carcProd]
  ring

theorem cycle_pairing_spin_variance_other {hm : 3 ≤ m} {J : Bonds (Fin m)}
    (hcyc : IsCycleBonds hm J) {u v j : Fin m} (huv : u ≠ v)
    (hju : j ≠ u) (hjv : j ≠ v) (hmem : j ∈ carc v u) :
    pairing J (spin j) (spin v * variance J u) =
      cscale (by omega) J * ckappa0 (by omega) J u *
        (carcProd (by omega) J v j - carcProd (by omega) J u v * carcProd (by omega) J j u) := by
  have hm0 : 0 < m := by omega
  have hsplit := carc_interior_split (Ne.symm huv) hjv hju hmem
  have hmul : pairing J (spin j) (spin v * variance J u) =
      pairing J (word ({j, v} : Finset (Fin m))) (variance J u) := by
    simp only [pairing, Pi.mul_apply]
    apply sum_congr rfl
    intro x _
    have hw : word ({j, v} : Finset (Fin m)) x = spin j x * spin v x := by
      simp [word, prod_pair hjv]
    rw [hw]; ring
  have hu_not : u ∉ ({j, v} : Finset (Fin m)) := by
    simp [Ne.symm hju, huv]
  rw [hmul, cycle_pairing_word_variance hcyc hu_not]
  have hfilt : univ.filter (fun S : Finset (Fin m) => cbd hm0 S = {j, v}) = {carc j v, carc v j} := by
    ext S; simp [cbd_eq_pair_iff hm0 hjv]
  have hne : carc j v ≠ carc v j := by
    intro h
    have hj1 : j ∈ carc j v := by simp [carc, cdist_self, cdist_pos hjv]
    have hj2 : j ∉ carc v j := by simp [carc]
    rw [h] at hj1; exact hj2 hj1
  rw [hfilt, sum_pair hne]
  -- hsplit is for (v, u, j): hsplit.2.2.2.2.1 says carc u j = carc u v ∪ carc v j;
  -- hsplit.2.2.2.2.2.2.1 says carc j v = carc j u ∪ carc u v;
  -- v ∉ carc j u, v ∈ carc u j. For u: u ∈ carc j v and u ∉ carc v j.
  have hu_in_jv : u ∈ carc j v := by
    rw [hsplit.2.2.2.2.2.2.1, mem_union]
    right; simp [carc, cdist_self, cdist_pos huv]
  have hu_not_vj : u ∉ carc v j := by
    intro h
    have hdisj := hsplit.2.1
    -- u is not in carc v u, so u ∉ carc v j ⊆ carc v u
    have hsub : carc v j ⊆ carc v u := by
      rw [← hsplit.1]; exact subset_union_left
    have := hsub h
    simp [carc] at this
  have hprod_jv : cprod hm0 J (carc j v) = carcProd hm0 J j u * carcProd hm0 J u v := by
    rw [hsplit.2.2.2.2.2.2.1]
    exact prod_union hsplit.2.2.2.2.2.2.2
  simp only [hu_in_jv, hu_not_vj, ↓reduceIte, one_mul, neg_mul, hprod_jv, carcProd]
  ring

/-- Lower bound on the self-endpoint term `pairing J (spin u) (spin v * variance J u)`
when `J u v = 0`: it is at least `-cscale * κ₀(u) * |a₁ - a₂|`. -/
theorem cycle_pairing_self_variance_ge {hm : 3 ≤ m} {J : Bonds (Fin m)}
    (hcyc : IsCycleBonds hm J) {u v : Fin m} (huv : u ≠ v) (hzero : J u v = 0) :
    -(cscale (by omega) J * ckappa0 (by omega) J u *
        |carcProd (by omega) J u v - carcProd (by omega) J v u|) ≤
      pairing J (spin u) (spin v * variance J u) := by
  have hm0 : 0 < m := by omega
  have hJ := hcyc.1
  let t₁ := ctanh hm0 J u
  let t₂ := ctanh hm0 J (cprev hm0 u)
  let a₁ := carcProd hm0 J u v
  let a₂ := carcProd hm0 J v u
  have ht₁0 : 0 ≤ t₁ := ctanh_nonneg hcyc u
  have ht₂0 : 0 ≤ t₂ := ctanh_nonneg hcyc (cprev hm0 u)
  have ht₁1 : t₁ < 1 := ctanh_lt_one hm0 J u
  have ht₂1 : t₂ < 1 := ctanh_lt_one hm0 J (cprev hm0 u)
  have ha₁0 : 0 ≤ a₁ := cprod_nonneg hcyc _
  have ha₂0 : 0 ≤ a₂ := cprod_nonneg hcyc _
  have ht₁_sq : t₁ ^ 2 < 1 := by nlinarith
  have ht₂_sq : t₂ ^ 2 < 1 := by nlinarith
  have hden : 0 < 1 - t₁ ^ 2 * t₂ ^ 2 := by nlinarith [sq_nonneg t₁, sq_nonneg t₂]
  let w₁ := t₁ * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
  let w₂ := t₂ * (1 - t₁ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
  -- Step 1: replace `spin u` by `bias J u` via conditional expectation orthogonality
  have hflip : ∀ x : State (Fin m), (spin v * variance J u) (flipAt u x) = (spin v * variance J u) x := by
    intro x
    simp only [Pi.mul_apply, variance, Pi.sub_apply, Pi.one_apply, hJ.bias_flip u x, spin_other huv]
  have horth := residual_orthogonal hJ u (spin u) (spin v * variance J u) hflip
  have hres : residual J u (spin u) = spin u - bias J u := by ext x; simp [residual_apply]
  rw [hres, pair_sub] at horth
  have hrepl : pairing J (spin u) (spin v * variance J u) =
      pairing J (bias J u) (spin v * variance J u) := by
    rw [pairing_comm, pairing_comm J (bias J u)]; linarith
  rw [hrepl]
  -- Step 2: expand `bias J u = w₁ • spin (cnext u) + w₂ • spin (cprev u)`
  have hbias : bias J u = w₁ • spin (cnext hm0 u) + w₂ • spin (cprev hm0 u) := by
    ext x
    have hfield : fieldAt J u x = cweight hm0 J u * spin (cnext hm0 u) x +
        cweight hm0 J (cprev hm0 u) * spin (cprev hm0 u) x := by
      rw [fieldAt, ← sum_subset (subset_univ ({cnext hm0 u, cprev hm0 u} : Finset (Fin m)))]
      · rw [sum_pair (cnext_ne_cprev hm u)]
        simp only [cweight, cnext_cprev, hJ.symm u (cprev hm0 u)]
      · intro j _ hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        have hz : J u j = 0 := by
          by_contra hne
          rcases hcyc.2 u j hne with rfl | h
          · exact hj.1 rfl
          · exact hj.2 (by rw [h, cprev_cnext])
        simp [hz]
    have hsp (k : Fin m) : spin k x = 1 ∨ spin k x = -1 := by unfold spin; split_ifs <;> simp
    simp only [bias, hfield, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact tanh_two_spins (hsp (cnext hm0 u)) (hsp (cprev hm0 u))
  rw [hbias, pairing_comm, pair_add, pair_scale, pair_scale,
    pairing_comm J _ (spin (cnext hm0 u)), pairing_comm J _ (spin (cprev hm0 u))]
  have hCκ : 0 < cscale hm0 J * ckappa0 hm0 J u := mul_pos (cscale_pos hm0 J) (ckappa0_pos hm0 J u)
  -- Helper: `carc u (cnext u) = {u}` and `carc (cprev u) u = {cprev u}`
  have hcarc_next : carc u (cnext hm0 u) = {u} := by
    ext k; rw [mem_carc, mem_singleton, cdist_cnext hm u]
    constructor
    · intro hlt
      have h0 : cdist u k = 0 := by omega
      by_contra hne
      have := cdist_pos (Ne.symm hne)
      omega
    · rintro rfl; rw [cdist_self]; omega
  have hcarc_prev : carc (cprev hm0 u) u = {cprev hm0 u} := by
    ext k; rw [mem_carc, mem_singleton, cdist_cprev_self hm u]
    constructor
    · intro hlt
      have h0 : cdist (cprev hm0 u) k = 0 := by omega
      by_contra hne
      have := cdist_pos (Ne.symm hne)
      omega
    · rintro rfl; rw [cdist_self]; omega
  by_cases hv1 : v = cnext hm0 u
  · -- Adjacent case 1: `v = cnext u`, so `t₁ = 0`, `w₁ = 0`, `a₁ = 0`
    have ht1_zero : t₁ = 0 := by
      simp only [t₁, ctanh, cweight, ← hv1, hzero, Real.tanh_zero]
    have hw1_zero : w₁ = 0 := by simp [w₁, ht1_zero]
    have ha1_zero : a₁ = 0 := by
      have hu_in : u ∈ carc u v := by simp [mem_carc, cdist_self, cdist_pos huv]
      unfold a₁ carcProd cprod
      rw [← mul_prod_erase _ _ hu_in]
      change t₁ * _ = 0
      rw [ht1_zero, zero_mul]
    have hne_prev : cprev hm0 u ≠ v := by rw [hv1]; exact (cnext_ne_cprev hm u).symm
    have hprev_in : cprev hm0 u ∈ carc v u := by
      rw [mem_carc, cdist_cprev hm0 v u]
      simp only [huv, ↓reduceIte]
      have := cdist_pos huv.symm
      omega
    have hterm2 := cycle_pairing_spin_variance_other hcyc huv (cprev_ne_self hm u) hne_prev hprev_in
    have hsplit := carc_interior_split (Ne.symm huv) hne_prev (cprev_ne_self hm u) hprev_in
    have ha2_eq : carcProd hm0 J v (cprev hm0 u) * t₂ = a₂ := by
      have h1 : carcProd hm0 J (cprev hm0 u) u = t₂ := by
        simp [carcProd, cprod, hcarc_prev, t₂]
      rw [← h1]
      unfold a₂ carcProd cprod
      rw [← hsplit.1, prod_union hsplit.2.1]
    rw [hw1_zero, zero_mul, zero_add, hterm2]
    change -(cscale hm0 J * ckappa0 hm0 J u * |a₁ - a₂|) ≤
      w₂ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J v (cprev hm0 u) - a₁ * _))
    rw [ha1_zero, zero_mul, sub_zero]
    have hw2_eq : w₂ = t₂ := by simp [w₂, ht1_zero]
    rw [hw2_eq]
    have hval : t₂ * (cscale hm0 J * ckappa0 hm0 J u * carcProd hm0 J v (cprev hm0 u)) =
        cscale hm0 J * ckappa0 hm0 J u * a₂ := by
      rw [← ha2_eq]; ring
    rw [hval, zero_sub, abs_neg, abs_of_nonneg ha₂0]
    linarith [mul_nonneg hCκ.le ha₂0]
  · by_cases hv2 : v = cprev hm0 u
    · -- Adjacent case 2: `v = cprev u`, so `t₂ = 0`, `w₂ = 0`, `a₂ = 0`
      have ht2_zero : t₂ = 0 := by
        simp only [t₂, ctanh, cweight, cnext_cprev]
        rw [← hv2, hJ.symm v u, hzero, Real.tanh_zero]
      have hw2_zero : w₂ = 0 := by simp [w₂, ht2_zero]
      have ha2_zero : a₂ = 0 := by
        have hp_in : cprev hm0 u ∈ carc v u := by
          rw [hv2]; simp [mem_carc, cdist_self, cdist_pos (cprev_ne_self hm u)]
        unfold a₂ carcProd cprod
        rw [← mul_prod_erase _ _ hp_in]
        change t₂ * _ = 0
        rw [ht2_zero, zero_mul]
      have hne_next : cnext hm0 u ≠ v := by rw [hv2]; exact cnext_ne_cprev hm u
      have hnext_in : cnext hm0 u ∈ carc u v := by
        rw [mem_carc, cdist_cnext hm u]
        have h1 : 0 < cdist u v := cdist_pos huv
        have hne1 : cdist u v ≠ 1 := by
          intro h
          have : v = cnext hm0 u := by
            have := cdist_cnext hm u
            have hv_lt := v.isLt; have hu_lt := u.isLt
            ext; simp only [cdist, cnext] at h ⊢; split_ifs at h ⊢ <;> simp_all <;> omega
          exact hv1 this
        omega
      have hterm1 := cycle_pairing_spin_variance_interior hcyc huv (cnext_ne_self hm u) hne_next hnext_in
      have hsplit := carc_interior_split huv (cnext_ne_self hm u) hne_next hnext_in
      have ha1_eq : t₁ * carcProd hm0 J (cnext hm0 u) v = a₁ := by
        have h1 : carcProd hm0 J u (cnext hm0 u) = t₁ := by
          simp [carcProd, cprod, hcarc_next, t₁]
        rw [← h1]
        unfold a₁ carcProd cprod
        rw [← hsplit.1, prod_union hsplit.2.1]
      rw [hw2_zero, zero_mul, add_zero, hterm1]
      change -(cscale hm0 J * ckappa0 hm0 J u * |a₁ - a₂|) ≤
        w₁ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J (cnext hm0 u) v - a₂ * _))
      rw [ha2_zero, zero_mul, sub_zero]
      have hw1_eq : w₁ = t₁ := by simp [w₁, ht2_zero]
      rw [hw1_eq]
      have hval : t₁ * (cscale hm0 J * ckappa0 hm0 J u * carcProd hm0 J (cnext hm0 u) v) =
          cscale hm0 J * ckappa0 hm0 J u * a₁ := by
        rw [← ha1_eq]; ring
      rw [sub_zero, hval, abs_of_nonneg ha₁0]
      linarith [mul_nonneg hCκ.le ha₁0]
    · -- Non-adjacent case: `cnext u ∈ int(carc u v)` and `cprev u ∈ int(carc v u)`
      have hne_next : cnext hm0 u ≠ v := Ne.symm hv1
      have hne_prev : cprev hm0 u ≠ v := Ne.symm hv2
      have hnext_in : cnext hm0 u ∈ carc u v := by
        rw [mem_carc, cdist_cnext hm u]
        have h1 : 0 < cdist u v := cdist_pos huv
        have hne1 : cdist u v ≠ 1 := by
          intro h
          have : v = cnext hm0 u := by
            have hv_lt := v.isLt; have hu_lt := u.isLt
            ext; simp only [cdist, cnext] at h ⊢; split_ifs at h ⊢ <;> simp_all <;> omega
          exact hv1 this
        omega
      have hprev_in : cprev hm0 u ∈ carc v u := by
        rw [mem_carc, cdist_cprev hm0 v u]
        simp only [huv, ↓reduceIte]
        have := cdist_pos huv.symm
        omega
      have hterm1 := cycle_pairing_spin_variance_interior hcyc huv (cnext_ne_self hm u) hne_next hnext_in
      have hterm2 := cycle_pairing_spin_variance_other hcyc huv (cprev_ne_self hm u) hne_prev hprev_in
      have hsp1 := carc_interior_split huv (cnext_ne_self hm u) hne_next hnext_in
      have hsp2 := carc_interior_split (Ne.symm huv) hne_prev (cprev_ne_self hm u) hprev_in
      have h1_eq : carcProd hm0 J u (cnext hm0 u) = t₁ := by simp [carcProd, cprod, hcarc_next, t₁]
      have h2_eq : carcProd hm0 J (cprev hm0 u) u = t₂ := by simp [carcProd, cprod, hcarc_prev, t₂]
      have ha1_eq : t₁ * carcProd hm0 J (cnext hm0 u) v = a₁ := by
        rw [← h1_eq]; unfold a₁ carcProd cprod; rw [← hsp1.1, prod_union hsp1.2.1]
      have ha2_eq : carcProd hm0 J v (cprev hm0 u) * t₂ = a₂ := by
        rw [← h2_eq]; unfold a₂ carcProd cprod; rw [← hsp2.1, prod_union hsp2.2.1]
      rw [hterm1, hterm2, h1_eq, h2_eq]
      have hcomb :
          w₁ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J (cnext hm0 u) v - a₂ * t₁)) +
          w₂ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J v (cprev hm0 u) - a₁ * t₂)) =
          cscale hm0 J * ckappa0 hm0 J u *
            (((1 - 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₁ +
             ((1 - 2 * t₁ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₂) := by
        have hlhs :
            w₁ * (carcProd hm0 J (cnext hm0 u) v - a₂ * t₁) +
            w₂ * (carcProd hm0 J v (cprev hm0 u) - a₁ * t₂) =
            ((1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * (t₁ * carcProd hm0 J (cnext hm0 u) v) +
            ((1 - t₁ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * (carcProd hm0 J v (cprev hm0 u) * t₂) -
            (t₁ ^ 2 * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₂ -
            (t₂ ^ 2 * (1 - t₁ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₁ := by
          simp only [w₁, w₂]; ring
        have hring :
            w₁ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J (cnext hm0 u) v - a₂ * t₁)) +
            w₂ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J v (cprev hm0 u) - a₁ * t₂)) =
            cscale hm0 J * ckappa0 hm0 J u *
              (w₁ * (carcProd hm0 J (cnext hm0 u) v - a₂ * t₁) +
               w₂ * (carcProd hm0 J v (cprev hm0 u) - a₁ * t₂)) := by ring
        rw [hring, hlhs, ha1_eq, ha2_eq]
        congr 1
        field_simp [hden.ne']
        ring
      change _ ≤ w₁ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J (cnext hm0 u) v - a₂ * t₁)) +
          w₂ * (cscale hm0 J * ckappa0 hm0 J u * (carcProd hm0 J v (cprev hm0 u) - a₁ * t₂))
      rw [hcomb]
      suffices halg : -|a₁ - a₂| ≤
          ((1 - 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₁ +
          ((1 - 2 * t₁ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₂ by
        have := mul_le_mul_of_nonneg_left halg hCκ.le
        linarith
      rcases le_total a₂ a₁ with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hpos : 0 ≤ 2 * (1 - t₂ ^ 2) * (a₁ - t₁ ^ 2 * a₂) := by
          have h1 : 0 ≤ 1 - t₂ ^ 2 := by linarith
          have h2 : 0 ≤ a₁ - t₁ ^ 2 * a₂ := by
            have : t₁ ^ 2 * a₂ ≤ 1 * a₂ := mul_le_mul_of_nonneg_right ht₁_sq.le ha₂0
            linarith
          exact mul_nonneg (by linarith) h2
        have hid : ((1 - 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₁ +
            ((1 - 2 * t₁ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₂ + (a₁ - a₂) =
            (2 * (1 - t₂ ^ 2) * (a₁ - t₁ ^ 2 * a₂)) / (1 - t₁ ^ 2 * t₂ ^ 2) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_add' _ _ _ hden.ne']
          congr 1; ring
        have := div_nonneg hpos hden.le
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        have hpos : 0 ≤ 2 * (1 - t₁ ^ 2) * (a₂ - t₂ ^ 2 * a₁) := by
          have h1 : 0 ≤ 1 - t₁ ^ 2 := by linarith
          have h2 : 0 ≤ a₂ - t₂ ^ 2 * a₁ := by
            have : t₂ ^ 2 * a₁ ≤ 1 * a₁ := mul_le_mul_of_nonneg_right ht₂_sq.le ha₁0
            linarith
          exact mul_nonneg (by linarith) h2
        have hid : ((1 - 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₁ +
            ((1 - 2 * t₁ ^ 2 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * a₂ + (a₂ - a₁) =
            (2 * (1 - t₁ ^ 2) * (a₂ - t₂ ^ 2 * a₁)) / (1 - t₁ ^ 2 * t₂ ^ 2) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_add' _ _ _ hden.ne']
          congr 1; ring
        have := div_nonneg hpos hden.le
        linarith

/-- On any cycle model `J` on `Fin m` (`m ≥ 3`), for any pair `u ≠ v` with `J u v = 0`
and any nonnegative linear slow mode `f = ∑ k, c k • spin k`, the sum of endpoint
responses is nonnegative: `0 ≤ response J f u v + response J f v u`. -/
theorem cycle_response_sum_nonneg {hm : 3 ≤ m} {J : Bonds (Fin m)} (hcyc : IsCycleBonds hm J)
    {u v : Fin m} (huv : u ≠ v) (hzero : J u v = 0)
    {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k) (hf : Slow J (∑ k, c k • spin k)) :
    0 ≤ response J (∑ k, c k • spin k) u v + response J (∑ k, c k • spin k) v u := by
  have hm0 : 0 < m := by omega
  let _ : Nonempty (Fin m) := ⟨u⟩
  have hJ := hcyc.1
  let f : Obs (Fin m) := ∑ k, c k • spin k
  let C := cscale hm0 J
  let P := cfull hm0 J
  let a₁ := carcProd hm0 J u v
  let a₂ := carcProd hm0 J v u
  have hP : a₁ * a₂ = P := carcProd_mul_symm hm0 J huv
  have hC : 0 < C := cscale_pos hm0 J
  have hP1 : P < 1 := cfull_lt_one hcyc
  -- Partition `univ` into `{u}`, `{v}`, `I₁ = (carc u v).erase u`, `I₂ = (carc v u).erase v`
  let I₁ : Finset (Fin m) := (carc u v).erase u
  let I₂ : Finset (Fin m) := (carc v u).erase v
  have hpart (g : Fin m → ℝ) :
      (∑ k : Fin m, g k) = g u + g v + (∑ k ∈ I₁, g k) + (∑ k ∈ I₂, g k) := by
    have hdisj_arc : Disjoint (carc u v) (carc v u) := by
      rw [← carc_compl huv]; exact disjoint_compl_right
    have hunion_arc : carc u v ∪ carc v u = univ := by
      rw [← carc_compl huv]; exact union_compl _
    rw [← hunion_arc, sum_union hdisj_arc]
    have hu_in : u ∈ carc u v := by simp [carc, cdist_self, cdist_pos huv]
    have hv_in : v ∈ carc v u := by simp [carc, cdist_self, cdist_pos huv.symm]
    rw [← add_sum_erase _ _ hu_in, ← add_sum_erase _ _ hv_in]
    ring
  let U₁ := ∑ j ∈ I₁, c j * carcProd hm0 J u j
  let V₁ := ∑ j ∈ I₁, c j * carcProd hm0 J j v
  let U₂ := ∑ j ∈ I₂, c j * carcProd hm0 J j u
  let V₂ := ∑ j ∈ I₂, c j * carcProd hm0 J v j
  have hU₁ : 0 ≤ U₁ := sum_nonneg fun j _ => mul_nonneg (hc j) (cprod_nonneg hcyc _)
  have hV₁ : 0 ≤ V₁ := sum_nonneg fun j _ => mul_nonneg (hc j) (cprod_nonneg hcyc _)
  have hU₂ : 0 ≤ U₂ := sum_nonneg fun j _ => mul_nonneg (hc j) (cprod_nonneg hcyc _)
  have hV₂ : 0 ≤ V₂ := sum_nonneg fun j _ => mul_nonneg (hc j) (cprod_nonneg hcyc _)
  -- Signals `Su`, `Sv`
  let Su := c u * (1 + P) + c v * (a₁ + a₂) + (U₁ + a₂ * V₁) + (U₂ + a₁ * V₂)
  let Sv := c v * (1 + P) + c u * (a₁ + a₂) + (V₁ + a₂ * U₁) + (V₂ + a₁ * U₂)
  have hSu : signal J f u = C * Su := by
    unfold signal f
    rw [pairing_comm, pair_linear]
    simp_rw [signal, pairing_comm J (spin u)]
    rw [hpart]
    rw [cycle_pairing_spin_self hcyc u, cycle_pairing_spin hcyc huv.symm]
    have hI₁ : (∑ j ∈ I₁, c j * pairing J (spin j) (spin u)) = C * (U₁ + a₂ * V₁) := by
      unfold U₁ V₁
      rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hju : j ≠ u := ne_of_mem_erase hj
      have hjmem : j ∈ carc u v := mem_of_mem_erase hj
      have hjv : j ≠ v := by intro h; subst h; simp [carc] at hjmem
      have hsp := carc_interior_split huv hju hjv hjmem
      rw [cycle_pairing_spin hcyc hju]
      have hju_prod : carcProd hm0 J j u = carcProd hm0 J j v * a₂ := by
        unfold carcProd cprod a₂
        rw [hsp.2.2.2.2.2.2.1, prod_union hsp.2.2.2.2.2.2.2]; rfl
      rw [hju_prod]; ring
    have hI₂ : (∑ j ∈ I₂, c j * pairing J (spin j) (spin u)) = C * (U₂ + a₁ * V₂) := by
      unfold U₂ V₂
      rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hjv : j ≠ v := ne_of_mem_erase hj
      have hjmem : j ∈ carc v u := mem_of_mem_erase hj
      have hju : j ≠ u := by intro h; subst h; simp [carc] at hjmem
      have hsp := carc_interior_split huv.symm hjv hju hjmem
      rw [cycle_pairing_spin hcyc hju]
      have huj_prod : carcProd hm0 J u j = a₁ * carcProd hm0 J v j := by
        unfold carcProd cprod a₁
        rw [hsp.2.2.2.2.1, prod_union hsp.2.2.2.2.2.1]; rfl
      rw [huj_prod]; ring
    rw [hI₁, hI₂]; simp only [Su, C, P, a₁, a₂]; ring
  have hSv : signal J f v = C * Sv := by
    unfold signal f
    rw [pairing_comm, pair_linear]
    simp_rw [signal, pairing_comm J (spin v)]
    rw [hpart]
    rw [cycle_pairing_spin_self hcyc v, cycle_pairing_spin hcyc huv]
    have hI₁ : (∑ j ∈ I₁, c j * pairing J (spin j) (spin v)) = C * (V₁ + a₂ * U₁) := by
      unfold V₁ U₁
      rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hju : j ≠ u := ne_of_mem_erase hj
      have hjmem : j ∈ carc u v := mem_of_mem_erase hj
      have hjv : j ≠ v := by intro h; subst h; simp [carc] at hjmem
      have hsp := carc_interior_split huv hju hjv hjmem
      rw [cycle_pairing_spin hcyc hjv]
      have hvj_prod : carcProd hm0 J v j = a₂ * carcProd hm0 J u j := by
        unfold carcProd cprod a₂
        rw [hsp.2.2.2.2.1, prod_union hsp.2.2.2.2.2.1]; rfl
      rw [hvj_prod]; ring
    have hI₂ : (∑ j ∈ I₂, c j * pairing J (spin j) (spin v)) = C * (V₂ + a₁ * U₂) := by
      unfold V₂ U₂
      rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hjv : j ≠ v := ne_of_mem_erase hj
      have hjmem : j ∈ carc v u := mem_of_mem_erase hj
      have hju : j ≠ u := by intro h; subst h; simp [carc] at hjmem
      have hsp := carc_interior_split huv.symm hjv hju hjmem
      rw [cycle_pairing_spin hcyc hjv]
      have hjv_prod : carcProd hm0 J j v = carcProd hm0 J j u * a₁ := by
        unfold carcProd cprod a₁
        rw [hsp.2.2.2.2.2.2.1, prod_union hsp.2.2.2.2.2.2.2]; rfl
      rw [hjv_prod]; ring
    rw [hI₁, hI₂]; simp only [Sv, C, P, a₁, a₂]; ring
  -- Lower bounds on `pairing J f (spin v * variance J u)` and `pairing J f (spin u * variance J v)`
  let Du := c v * (1 - P) + (V₁ - a₂ * U₁) + (V₂ - a₁ * U₂) - c u * |a₁ - a₂|
  let Dv := c u * (1 - P) + (U₁ - a₂ * V₁) + (U₂ - a₁ * V₂) - c v * |a₁ - a₂|
  have hDu : C * ckappa0 hm0 J u * Du ≤ pairing J f (spin v * variance J u) := by
    have hexp : pairing J f (spin v * variance J u) =
        ∑ k : Fin m, c k * pairing J (spin k) (spin v * variance J u) := by
      unfold f; rw [pairing_comm, pair_sum]
      apply sum_congr rfl; intro k _; rw [pair_scale, pairing_comm]
    rw [hexp, hpart]
    have hself := mul_le_mul_of_nonneg_left (cycle_pairing_self_variance_ge hcyc huv hzero) (hc u)
    have hvv : pairing J (spin v) (spin v * variance J u) = C * ckappa0 hm0 J u * (1 - P) := by
      have : pairing J (spin v) (spin v * variance J u) = pairing J 1 (variance J u) := by
        simp only [pairing, Pi.mul_apply, Pi.one_apply]
        apply sum_congr rfl; intro x _
        calc gibbs J x * spin v x * (spin v x * variance J u x)
            = gibbs J x * (spin v x * spin v x) * variance J u x := by ring
          _ = gibbs J x * 1 * variance J u x := by rw [spin_sq]
      rw [this, cycle_pairing_variance_one hcyc u]
    have hI₁ : (∑ j ∈ I₁, c j * pairing J (spin j) (spin v * variance J u)) =
        C * ckappa0 hm0 J u * (V₁ - a₂ * U₁) := by
      unfold V₁ U₁
      rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hju : j ≠ u := ne_of_mem_erase hj
      have hjmem : j ∈ carc u v := mem_of_mem_erase hj
      have hjv : j ≠ v := by intro h; subst h; simp [carc] at hjmem
      rw [cycle_pairing_spin_variance_interior hcyc huv hju hjv hjmem]
      ring
    have hI₂ : (∑ j ∈ I₂, c j * pairing J (spin j) (spin v * variance J u)) =
        C * ckappa0 hm0 J u * (V₂ - a₁ * U₂) := by
      unfold V₂ U₂
      rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hjv : j ≠ v := ne_of_mem_erase hj
      have hjmem : j ∈ carc v u := mem_of_mem_erase hj
      have hju : j ≠ u := by intro h; subst h; simp [carc] at hjmem
      rw [cycle_pairing_spin_variance_other hcyc huv hju hjv hjmem]
      ring
    rw [hvv, hI₁, hI₂]
    simp only [Du]
    linarith
  have hDv : C * ckappa0 hm0 J v * Dv ≤ pairing J f (spin u * variance J v) := by
    have hexp : pairing J f (spin u * variance J v) =
        ∑ k : Fin m, c k * pairing J (spin k) (spin u * variance J v) := by
      unfold f; rw [pairing_comm, pair_sum]
      apply sum_congr rfl; intro k _; rw [pair_scale, pairing_comm]
    rw [hexp, hpart]
    have hzero' : J v u = 0 := by rw [hJ.symm]; exact hzero
    have hself := mul_le_mul_of_nonneg_left (cycle_pairing_self_variance_ge hcyc huv.symm hzero') (hc v)
    have habs_sym : |carcProd hm0 J v u - carcProd hm0 J u v| = |a₁ - a₂| := abs_sub_comm a₂ a₁
    rw [habs_sym] at hself
    have huu : pairing J (spin u) (spin u * variance J v) = C * ckappa0 hm0 J v * (1 - P) := by
      have : pairing J (spin u) (spin u * variance J v) = pairing J 1 (variance J v) := by
        simp only [pairing, Pi.mul_apply, Pi.one_apply]
        apply sum_congr rfl; intro x _
        calc gibbs J x * spin u x * (spin u x * variance J v x)
            = gibbs J x * (spin u x * spin u x) * variance J v x := by ring
          _ = gibbs J x * 1 * variance J v x := by rw [spin_sq]
      rw [this, cycle_pairing_variance_one hcyc v]
    have hI₁ : (∑ j ∈ I₁, c j * pairing J (spin j) (spin u * variance J v)) =
        C * ckappa0 hm0 J v * (U₁ - a₂ * V₁) := by
      unfold U₁ V₁
      rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hju : j ≠ u := ne_of_mem_erase hj
      have hjmem : j ∈ carc u v := mem_of_mem_erase hj
      have hjv : j ≠ v := by intro h; subst h; simp [carc] at hjmem
      rw [cycle_pairing_spin_variance_other hcyc huv.symm hjv hju hjmem]
      ring
    have hI₂ : (∑ j ∈ I₂, c j * pairing J (spin j) (spin u * variance J v)) =
        C * ckappa0 hm0 J v * (U₂ - a₁ * V₂) := by
      unfold U₂ V₂
      rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hjv : j ≠ v := ne_of_mem_erase hj
      have hjmem : j ∈ carc v u := mem_of_mem_erase hj
      have hju : j ≠ u := by intro h; subst h; simp [carc] at hjmem
      rw [cycle_pairing_spin_variance_interior hcyc huv.symm hjv hju hjmem]
      ring
    rw [huu, hI₁, hI₂]
    simp only [Dv]
    linarith
  -- Step 3: connect `c u * κ₀(u) * (1 - P) = gap J * Su` and `c v * κ₀(v) * (1 - P) = gap J * Sv`
  have hsig_u : (1 - P) * (c u * ckappa0 hm0 J u) = gap J * Su := by
    have hid := hf.signal_identity hJ u
    have hdiff : diff u f = fun _ => c u := diff_linear u c
    have hlhs : pairing J 1 (variance J u * diff u f) = c u * pairing J 1 (variance J u) := by
      rw [hdiff]
      simp only [pairing, Pi.mul_apply, Pi.one_apply, mul_sum]
      apply sum_congr rfl; intro x _; ring
    rw [hlhs, cycle_pairing_variance_one hcyc u, hSu] at hid
    have : C * ((1 - P) * (c u * ckappa0 hm0 J u)) = C * (gap J * Su) := by
      linarith
    exact mul_left_cancel₀ hC.ne' this
  have hsig_v : (1 - P) * (c v * ckappa0 hm0 J v) = gap J * Sv := by
    have hid := hf.signal_identity hJ v
    have hdiff : diff v f = fun _ => c v := diff_linear v c
    have hlhs : pairing J 1 (variance J v * diff v f) = c v * pairing J 1 (variance J v) := by
      rw [hdiff]
      simp only [pairing, Pi.mul_apply, Pi.one_apply, mul_sum]
      apply sum_congr rfl; intro x _; ring
    rw [hlhs, cycle_pairing_variance_one hcyc v, hSv] at hid
    have : C * ((1 - P) * (c v * ckappa0 hm0 J v)) = C * (gap J * Sv) := by
      linarith
    exact mul_left_cancel₀ hC.ne' this
  -- Step 4: express `response J f u v` and `response J f v u` and apply `cycle_chord_quadratic_nonneg`
  have hru : response J f u v = c u * pairing J f (spin v * variance J u) := by
    unfold response
    rw [show diff u f = fun _ => c u from diff_linear u c]
    simp only [pairing, Pi.mul_apply, mul_sum]
    apply sum_congr rfl; intro x _; ring
  have hrv : response J f v u = c v * pairing J f (spin u * variance J v) := by
    unfold response
    rw [show diff v f = fun _ => c v from diff_linear v c]
    simp only [pairing, Pi.mul_apply, mul_sum]
    apply sum_congr rfl; intro x _; ring
  have hgap_nn : 0 ≤ gap J := by
    have he := hf.energy
    have hdir : 0 ≤ pairing J f (generator J f) := by
      rw [generator_pair hJ]
      exact sum_nonneg fun k _ => pairing_nonneg J _
    rw [he] at hdir
    exact nonneg_of_mul_nonneg_left hdir (pairing_pos J hf.nonzero)
  have hquad := cycle_chord_quadratic_nonneg (hc u) (hc v) hU₁ hU₂ hV₁ hV₂
    (cprod_nonneg hcyc (carc u v)) (cprod_le_one hcyc (carc u v))
    (cprod_nonneg hcyc (carc v u)) (cprod_le_one hcyc (carc v u))
  dsimp only at hquad
  have hquad' : 0 ≤ Su * Du + Sv * Dv := by
    simpa only [Su, Sv, Du, Dv, ← hP, a₁, a₂, carcProd] using hquad
  have hprod_nn : 0 ≤ (1 - P) * (response J f u v + response J f v u) := by
    have h1 := mul_le_mul_of_nonneg_left hDu (hc u)
    have h2 := mul_le_mul_of_nonneg_left hDv (hc v)
    have h3 : (1 - P) * (c u * (C * ckappa0 hm0 J u * Du) + c v * (C * ckappa0 hm0 J v * Dv)) =
        C * gap J * (Su * Du + Sv * Dv) := by
      calc (1 - P) * (c u * (C * ckappa0 hm0 J u * Du) + c v * (C * ckappa0 hm0 J v * Dv))
          = C * ((1 - P) * (c u * ckappa0 hm0 J u) * Du +
                 (1 - P) * (c v * ckappa0 hm0 J v) * Dv) := by ring
        _ = C * (gap J * Su * Du + gap J * Sv * Dv) := by rw [hsig_u, hsig_v]
        _ = C * gap J * (Su * Du + Sv * Dv) := by ring
    have h4 : 0 ≤ C * gap J * (Su * Du + Sv * Dv) :=
      mul_nonneg (mul_nonneg hC.le hgap_nn) hquad'
    rw [hru, hrv]
    have h1P : 0 ≤ 1 - P := by linarith
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h1P
    linarith [h3, h4, h5]
  exact nonneg_of_mul_nonneg_right hprod_nn (by linarith)

end Cycle

end TruthMines.Results.IsingGap
