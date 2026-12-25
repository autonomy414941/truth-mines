module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Warning's Second Theorem Over Finite Fields

This module proves Warning's sharp non-vanishing bound and Warning's Second Theorem (E. Warning,
*Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ. Hamburg **11**
(1935), 76–83) over any finite field `F` of cardinality `q`:

1. **Warning's sharp support bound** (`warning_support_card_ge`): If `P : MvPolynomial (Fin n) F`
   has `P.totalDegree ≤ D` and is not identically zero on `Fin n → F`, writing
   `D = r * (q - 1) + t` with `0 ≤ t < q - 1`, the number of points `x : Fin n → F` with
   `MvPolynomial.eval x P ≠ 0` is at least `(q - t) * q ^ (n - 1 - r)` whenever `r < n` (and at
   least `1` for all `n, D`).
2. **Warning's Second Theorem** (`warning_second_theorem`): If `f : MvPolynomial (Fin n) F` has
   `f.totalDegree ≤ d` and admits at least one zero `x₀ : Fin n → F` with
   `MvPolynomial.eval x₀ f = 0`, then
   `Fintype.card F ^ (n - d) ≤ (Finset.univ.filter (fun x => MvPolynomial.eval x f = 0)).card`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PadicQuinticArtin

open Finset MvPolynomial

/-- Warning's sharp lower bound on the non-zero locus of a degree-`≤ D` polynomial in `n`
variables over a finite field of cardinality `q`. -/
def warningSupportBound (q n D : ℕ) : ℕ :=
  if n ≤ D / (q - 1) then 1
  else (q - D % (q - 1)) * q ^ (n - 1 - D / (q - 1))

lemma one_le_warningSupportBound {q : ℕ} (hq : 2 ≤ q) (n D : ℕ) :
    1 ≤ warningSupportBound q n D := by
  unfold warningSupportBound
  split_ifs with h
  · exact le_rfl
  · have hm : 0 < q - 1 := by omega
    have hrem : D % (q - 1) < q - 1 := Nat.mod_lt D hm
    have hqt : 1 ≤ q - D % (q - 1) := by omega
    have hpow : 1 ≤ q ^ (n - 1 - D / (q - 1)) := Nat.one_le_pow _ q (by omega)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- Inductive arithmetic step in Warning's support bound when slicing off one variable of
active degree `k ≤ min D (q - 1)`. -/
lemma warningSupportBound_step {q n D k : ℕ} (hq : 2 ≤ q) (hkD : k ≤ D) (hkq : k ≤ q - 1) :
    warningSupportBound q (n + 1) D ≤ (q - k) * warningSupportBound q n (D - k) := by
  have hm : 0 < q - 1 := by omega
  set m := q - 1 with hm_def
  set r := D / m with hr_def
  set t := D % m with ht_def
  have hD_eq : m * r + t = D := Nat.div_add_mod D m
  have ht_lt : t < m := Nat.mod_lt D hm
  by_cases hnr1 : n + 1 ≤ r
  · have hL : warningSupportBound q (n + 1) D = 1 := by
      simp [warningSupportBound, ← hm_def, ← hr_def, hnr1]
    rw [hL]
    have h1 : 1 ≤ q - k := by omega
    have h2 : 1 ≤ warningSupportBound q n (D - k) := one_le_warningSupportBound hq n (D - k)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · have hr_le_n : r ≤ n := by omega
    have hL : warningSupportBound q (n + 1) D = (q - t) * q ^ (n - r) := by
      unfold warningSupportBound
      rw [← hm_def, ← hr_def, ← ht_def, ite_eq_right_iff.mpr fun h => (hnr1 h).elim]
      congr 2
    rw [hL]
    by_cases hkt : k ≤ t
    · have hDk_eq : D - k = (t - k) + r * m := by
        have : m * r = r * m := Nat.mul_comm m r
        omega
      have htk_lt : t - k < m := by omega
      have hdiv : (D - k) / m = r := by
        rw [hDk_eq, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt htk_lt, zero_add]
      have hmod : (D - k) % m = t - k := by
        rw [hDk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htk_lt]
      rcases eq_or_lt_of_le hr_le_n with rfl | hr_lt_n
      · have hR : warningSupportBound q r (D - k) = 1 := by
          simp [warningSupportBound, ← hm_def, hdiv]
        rw [hR, Nat.sub_self, pow_zero, mul_one, mul_one]
        omega
      · have hnr : ¬ n ≤ r := by omega
        have hR : warningSupportBound q n (D - k) = (q - (t - k)) * q ^ (n - 1 - r) := by
          unfold warningSupportBound
          rw [← hm_def, hdiv, hmod, ite_eq_right_iff.mpr fun h => (hnr h).elim]
        rw [hR]
        have hpow_split : q ^ (n - r) = q * q ^ (n - 1 - r) := by
          have hexp : n - r = (n - 1 - r) + 1 := by omega
          rw [hexp, pow_succ']
        rw [hpow_split, ← mul_assoc, ← mul_assoc]
        apply Nat.mul_le_mul_right
        zify [show t ≤ q by omega, show k ≤ q by omega, show t - k ≤ q by omega, hkt]
        nlinarith
    · have htk : t < k := by omega
      have hr_pos : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with hr_zero | hr_pos
        · have hmr_zero : m * r = 0 := by simp [hr_zero]
          omega
        · exact hr_pos
      set r' := r - 1
      have hr_succ : r = r' + 1 := by omega
      have hDk_eq : D - k = (m + t - k) + r' * m := by
        have : m * r = r' * m + m := by
          rw [hr_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm m r']
        omega
      have hrem_lt : m + t - k < m := by omega
      have hdiv : (D - k) / m = r' := by
        rw [hDk_eq, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hmod : (D - k) % m = m + t - k := by
        rw [hDk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hr'_lt_n : r' < n := by omega
      have hnr' : ¬ n ≤ r' := by omega
      have hR : warningSupportBound q n (D - k) = (k - t + 1) * q ^ (n - r) := by
        unfold warningSupportBound
        rw [← hm_def, hdiv, hmod, ite_eq_right_iff.mpr fun h => (hnr' h).elim]
        congr 1
        · omega
        · congr 1
          omega
      rw [hR, ← mul_assoc]
      apply Nat.mul_le_mul_right
      have hqk1 : k ≤ q - 1 := hkq
      zify [show t ≤ q by omega, show k ≤ q by omega, show t ≤ k by omega, show 1 ≤ q by omega]
        at hqk1 htk ⊢
      nlinarith

/-- Exponent reduction modulo `q - 1` preserving `0 ↦ 0` and mapping `e ≥ 1` into `{1, ..., q - 1}`. -/
def reduceExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (q - 1) + 1

lemma reduceExp_zero (q : ℕ) : reduceExp q 0 = 0 := rfl

lemma reduceExp_le (q e : ℕ) : reduceExp q e ≤ e := by
  unfold reduceExp
  split_ifs with h
  · omega
  · have : (e - 1) % (q - 1) ≤ e - 1 := Nat.mod_le _ _
    omega

lemma reduceExp_lt {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : reduceExp q e < q := by
  unfold reduceExp
  split_ifs with h
  · omega
  · have : (e - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    omega

lemma pow_reduceExp {F : Type*} [Field F] [Fintype F] (a : F) (e : ℕ) :
    a ^ reduceExp (Fintype.card F) e = a ^ e := by
  unfold reduceExp
  split_ifs with he
  · subst he; rfl
  · by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega), zero_pow he]
    · set m := Fintype.card F - 1
      have hpow1 : a ^ m = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have he_eq : e = m * ((e - 1) / m) + ((e - 1) % m + 1) := by
        have hdiv := Nat.div_add_mod (e - 1) m
        omega
      calc
        a ^ ((e - 1) % m + 1)
            = 1 ^ ((e - 1) / m) * a ^ ((e - 1) % m + 1) := by rw [one_pow, one_mul]
        _ = (a ^ m) ^ ((e - 1) / m) * a ^ ((e - 1) % m + 1) := by rw [hpow1]
        _ = a ^ (m * ((e - 1) / m) + ((e - 1) % m + 1)) := by rw [← pow_mul, ← pow_add]
        _ = a ^ e := by rw [← he_eq]

/-- Monomial-wise exponent reduction sending each variable degree below `Fintype.card F`. -/
noncomputable def reducePoly {F σ : Type*} [Field F] [Fintype F]
    (P : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ d ∈ P.support,
    monomial (d.mapRange (reduceExp (Fintype.card F)) (reduceExp_zero _)) (P.coeff d)

lemma eval_reducePoly {F σ : Type*} [Field F] [Fintype F] [Fintype σ]
    (P : MvPolynomial σ F) (x : σ → F) :
    eval x (reducePoly P) = eval x P := by
  classical
  unfold reducePoly
  rw [map_sum, eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [pow_reduceExp]

lemma totalDegree_reducePoly_le {F σ : Type*} [Field F] [Fintype F]
    (P : MvPolynomial σ F) :
    (reducePoly P).totalDegree ≤ P.totalDegree := by
  classical
  unfold reducePoly
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (Finset.le_sup hd)
  rw [Finsupp.sum]
  refine (Finset.sum_le_sum fun i _ => reduceExp_le (Fintype.card F) (d i)).trans ?_
  rw [Finsupp.sum_of_support_subset d
    (s := (d.mapRange (reduceExp (Fintype.card F)) (reduceExp_zero _)).support)]
  · intro i hi
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hi ⊢
    unfold reduceExp
    rw [ite_eq_right_iff.mpr fun h => (hi h).elim]
    omega
  · intro _ _; rfl

lemma support_reducePoly_lt_card {F σ : Type*} [Field F] [Fintype F]
    (P : MvPolynomial σ F) {m : σ →₀ ℕ} (hm : m ∈ (reducePoly P).support) (i : σ) :
    m i < Fintype.card F := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  unfold reducePoly at hm
  rcases Finset.mem_biUnion.mp (support_sum hm) with ⟨d, _, hmd⟩
  have hmeq : m = d.mapRange (reduceExp (Fintype.card F)) (reduceExp_zero _) :=
    Finset.mem_singleton.mp (support_monomial_subset hmd)
  subst hmeq
  exact reduceExp_lt hq (d i)

/-- **Warning's Sharp Support Bound**: Any polynomial `P : MvPolynomial (Fin n) F` of total degree
`≤ D` over a finite field `F` that is non-zero at at least one point of `Fin n → F` takes non-zero
values at at least `warningSupportBound (Fintype.card F) n D` points of `Fin n → F`. -/
theorem warning_support_card_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ (n D : ℕ) (P : MvPolynomial (Fin n) F),
      P.totalDegree ≤ D →
      (∃ x : Fin n → F, eval x P ≠ 0) →
      warningSupportBound (Fintype.card F) n D ≤
        (Finset.univ.filter (fun x : Fin n → F => eval x P ≠ 0)).card
  | 0, D, P, _, ⟨x₀, hx₀⟩ => by
      have h1 : warningSupportBound (Fintype.card F) 0 D = 1 := by
        simp [warningSupportBound]
      rw [h1]
      exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  | n + 1, D, P, hdeg, ⟨x₀, hx₀⟩ => by
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      let Pr := reducePoly P
      have heval_Pr : ∀ x : Fin (n + 1) → F, eval x Pr = eval x P := eval_reducePoly P
      have hfilter_eq :
          Finset.univ.filter (fun x : Fin (n + 1) → F => eval x P ≠ 0) =
            Finset.univ.filter (fun x : Fin (n + 1) → F => eval x Pr ≠ 0) := by
        ext x
        simp [heval_Pr]
      rw [hfilter_eq]
      have hPr_deg : Pr.totalDegree ≤ D := (totalDegree_reducePoly_le P).trans hdeg
      let Q : Polynomial (MvPolynomial (Fin n) F) := finSuccEquiv F n Pr
      have hQ_supp : ∀ j ∈ Q.support, j < Fintype.card F := by
        intro j hj
        rw [support_finSuccEquiv] at hj
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        exact support_reducePoly_lt_card P hm 0
      let active : Finset ℕ :=
        (Finset.range (Fintype.card F)).filter
          (fun j => ∃ s : Fin n → F, eval s (Q.coeff j) ≠ 0)
      have hactive_ne : active.Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hx₀' : eval x₀ Pr ≠ 0 := by rwa [heval_Pr]
        have hx₀_cons : x₀ = Fin.cons (x₀ 0) (Fin.tail x₀) := (Fin.cons_self_tail x₀).symm
        rw [hx₀_cons, eval_eq_eval_mv_eval'] at hx₀'
        have hmap0 : Polynomial.map (eval (Fin.tail x₀)) Q = 0 := by
          ext j
          rw [Polynomial.coeff_map, Polynomial.coeff_zero]
          by_cases hj : j < Fintype.card F
          · by_contra hne
            have hmem : j ∈ active :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ⟨Fin.tail x₀, hne⟩⟩
            rw [h_empty] at hmem
            exact Finset.notMem_empty j hmem
          · have hnot : j ∉ Q.support := fun hjs => hj (hQ_supp j hjs)
            rw [Polynomial.notMem_support_iff.mp hnot, map_zero]
        rw [hmap0, Polynomial.eval_zero] at hx₀'
        exact hx₀' rfl
      let k := active.max' hactive_ne
      have hk_mem : k ∈ active := Finset.max'_mem active hactive_ne
      have hk_lt_q : k < Fintype.card F := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_ex : ∃ s : Fin n → F, eval s (Q.coeff k) ≠ 0 := (Finset.mem_filter.mp hk_mem).2
      have hCk_ne : Q.coeff k ≠ 0 := by
        rcases hk_ex with ⟨s, hs⟩
        intro h0
        rw [h0, map_zero] at hs
        exact hs rfl
      have hCk_deg_add : (Q.coeff k).totalDegree + k ≤ D :=
        (totalDegree_coeff_finSuccEquiv_add_le Pr k hCk_ne).trans hPr_deg
      have hkD : k ≤ D := by omega
      have hCk_deg : (Q.coeff k).totalDegree ≤ D - k := by omega
      have hIH :=
        warning_support_card_ge n (D - k) (Q.coeff k) hCk_deg hk_ex
      let S_base : Finset (Fin n → F) :=
        Finset.univ.filter (fun s : Fin n → F => eval s (Q.coeff k) ≠ 0)
      have hfiber :
          ∀ s ∈ S_base,
            Fintype.card F - k ≤
              (Finset.univ.filter (fun y : F => eval (Fin.cons y s) Pr ≠ 0)).card := by
        intro s hs
        have hsk : eval s (Q.coeff k) ≠ 0 := (Finset.mem_filter.mp hs).2
        let p_s : Polynomial F := Polynomial.map (eval s) Q
        have hp_coeff_gt : ∀ j > k, p_s.coeff j = 0 := by
          intro j hjk
          rw [Polynomial.coeff_map]
          by_cases hj : j < Fintype.card F
          · by_contra hne
            have hmem : j ∈ active :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ⟨s, hne⟩⟩
            have hle : j ≤ k := Finset.le_max' active j hmem
            omega
          · have hnot : j ∉ Q.support := fun hjs => hj (hQ_supp j hjs)
            rw [Polynomial.notMem_support_iff.mp hnot, map_zero]
        have hp_deg_le : p_s.natDegree ≤ k :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_coeff_gt
        have hp_ne : p_s ≠ 0 := by
          intro h0
          have : p_s.coeff k = 0 := by simp [h0]
          rw [Polynomial.coeff_map] at this
          exact hsk this
        have hroots_le : (Finset.univ.filter (fun y : F => p_s.eval y = 0)).card ≤ k := by
          have hsub :
              Finset.univ.filter (fun y : F => p_s.eval y = 0) ⊆ p_s.roots.toFinset := by
            intro y hy
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
            exact (Finset.mem_filter.mp hy).2
          calc
            (Finset.univ.filter (fun y : F => p_s.eval y = 0)).card
                ≤ p_s.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ p_s.roots.card := Multiset.toFinset_card_le _
            _ ≤ p_s.natDegree := Polynomial.card_roots' p_s
            _ ≤ k := hp_deg_le
        have hpart :
            (Finset.univ.filter (fun y : F => eval (Fin.cons y s) Pr ≠ 0)).card +
              (Finset.univ.filter (fun y : F => p_s.eval y = 0)).card = Fintype.card F := by
          have heq :
              Finset.univ.filter (fun y : F => eval (Fin.cons y s) Pr ≠ 0) =
                Finset.univ.filter (fun y : F => ¬ p_s.eval y = 0) := by
            ext y
            simp [p_s, Q, eval_eq_eval_mv_eval']
          rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
        omega
      have hcons_inj :
          ∀ {y₁ y₂ : F} {s₁ s₂ : Fin n → F},
            (Fin.cons y₁ s₁ : Fin (n + 1) → F) = (Fin.cons y₂ s₂ : Fin (n + 1) → F) →
              y₁ = y₂ ∧ s₁ = s₂ := by
        intro y₁ y₂ s₁ s₂ h
        refine ⟨by simpa using congr_fun h 0, ?_⟩
        ext i
        simpa using congr_fun h i.succ
      have htotal :
          (Fintype.card F - k) * S_base.card ≤
            (Finset.univ.filter (fun x : Fin (n + 1) → F => eval x Pr ≠ 0)).card := by
        let fiberMap (s : Fin n → F) : F ↪ (Fin (n + 1) → F) :=
          ⟨fun y => Fin.cons y s, fun y₁ y₂ h => (hcons_inj h).1⟩
        let T := S_base.biUnion (fun s =>
          (Finset.univ.filter (fun y : F => eval (Fin.cons y s) Pr ≠ 0)).map (fiberMap s))
        have hT_sub : T ⊆ Finset.univ.filter (fun x : Fin (n + 1) → F => eval x Pr ≠ 0) := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨s, _, hxs⟩
          rcases Finset.mem_map.mp hxs with ⟨y, hy, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        have hT_card :
            T.card = ∑ s ∈ S_base,
              (Finset.univ.filter (fun y : F => eval (Fin.cons y s) Pr ≠ 0)).card := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun s _ => Finset.card_map _
          · intro s₁ _ s₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rcases Finset.mem_map.mp hx₁ with ⟨y₁, _, heq₁⟩
            rcases Finset.mem_map.mp hx₂ with ⟨y₂, _, heq₂⟩
            exact hne (hcons_inj (heq₁.trans heq₂.symm)).2
        calc
          (Fintype.card F - k) * S_base.card
              = ∑ _s ∈ S_base, (Fintype.card F - k) := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ s ∈ S_base,
                (Finset.univ.filter (fun y : F => eval (Fin.cons y s) Pr ≠ 0)).card :=
              Finset.sum_le_sum hfiber
          _ = T.card := hT_card.symm
          _ ≤ (Finset.univ.filter (fun x : Fin (n + 1) → F => eval x Pr ≠ 0)).card :=
              Finset.card_le_card hT_sub
      calc
        warningSupportBound (Fintype.card F) (n + 1) D
            ≤ (Fintype.card F - k) * warningSupportBound (Fintype.card F) n (D - k) :=
              warningSupportBound_step hq hkD (by omega)
        _ ≤ (Fintype.card F - k) * S_base.card := Nat.mul_le_mul_left _ hIH
        _ ≤ (Finset.univ.filter (fun x : Fin (n + 1) → F => eval x Pr ≠ 0)).card := htotal

/-- **Warning's Second Theorem**: If `f : MvPolynomial (Fin n) F` over a finite field `F` has
`f.totalDegree ≤ d` and admits at least one zero `x₀ : Fin n → F` with `eval x₀ f = 0`, then
`f` has at least `(Fintype.card F) ^ (n - d)` zeros in `Fin n → F`. -/
theorem warning_second_theorem {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (f : MvPolynomial (Fin n) F) (hdeg : f.totalDegree ≤ d)
    (hzero : ∃ x₀ : Fin n → F, eval x₀ f = 0) :
    Fintype.card F ^ (n - d) ≤
      (Finset.univ.filter (fun x : Fin n → F => eval x f = 0)).card := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases le_or_gt n d with hnd | hdn
  · rw [Nat.sub_eq_zero_of_le hnd, pow_zero]
    rcases hzero with ⟨x₀, hx₀⟩
    exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  · let m := Fintype.card F - 1
    have hm : 0 < m := by omega
    let P : MvPolynomial (Fin n) F := 1 - f ^ m
    have hP_deg : P.totalDegree ≤ d * m := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_one]; exact Nat.zero_le _
      · refine (totalDegree_pow f m).trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_right m hdeg
    have hP_eval : ∀ x : Fin n → F, eval x P ≠ 0 ↔ eval x f = 0 := by
      intro x
      simp only [P, map_sub, map_one, map_pow]
      by_cases hfx : eval x f = 0
      · simp [hfx, zero_pow (Nat.ne_of_gt hm)]
      · have h1 : eval x f ^ m = 1 := FiniteField.pow_card_sub_one_eq_one (eval x f) hfx
        simp [hfx, h1]
    rcases hzero with ⟨x₀, hx₀⟩
    have hP_ne : ∃ x : Fin n → F, eval x P ≠ 0 := ⟨x₀, (hP_eval x₀).mpr hx₀⟩
    have hwarn := warning_support_card_ge n (d * m) P hP_deg hP_ne
    have hfilter_eq :
        Finset.univ.filter (fun x : Fin n → F => eval x P ≠ 0) =
          Finset.univ.filter (fun x : Fin n → F => eval x f = 0) := by
      ext x
      simp [hP_eval]
    rw [hfilter_eq] at hwarn
    have hwb : warningSupportBound (Fintype.card F) n (d * m) = Fintype.card F ^ (n - d) := by
      unfold warningSupportBound
      have hdiv : (d * m) / (Fintype.card F - 1) = d := Nat.mul_div_cancel d hm
      have hmod : (d * m) % (Fintype.card F - 1) = 0 := Nat.mul_mod_left d m
      have hnd' : ¬ n ≤ d := by omega
      rw [hdiv, hmod, ite_eq_right_iff.mpr fun h => (hnd' h).elim, Nat.sub_zero]
      have hexp : n - d = (n - 1 - d) + 1 := by omega
      rw [hexp, pow_succ']
    rwa [hwb] at hwarn

end TruthMines.Results.PadicQuinticArtin
