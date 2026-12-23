module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The OSSS inequality for positively associated weights

A decision tree reads the coordinates of an unknown subset `s` of a finite set `E` one after the
other. The next coordinate depends on the values found before. Let `w` be a positive weight on the
subsets of `E` which satisfies the FKG lattice condition `w(s) w(t) ≤ w(s ∩ t) w(s ∪ t)`, and write
`⟨f⟩` for the mean of `f` with respect to `w`. If the tree `T` determines the function `h` with
values in `[0, 1]`, then every increasing function `g ≥ 0` satisfies

`|⟨h g⟩ - ⟨h⟩ ⟨g⟩| ≤ ∑ e ∈ E, ⟨e is read by T⟩ (⟨g 1_e⟩ - ⟨g⟩ ⟨1_e⟩)`

(`abs_cov_le_sum_queries`), where `1_e(s) = 1` if `e ∈ s` and `0` otherwise. For `g = h` this is the
inequality of O'Donnell, Saks, Schramm and Servedio for the variance of `g`
(`variance_le_sum_queries`), in the generality of Duminil-Copin, Raoufi and Tassion.

Proof. Run the tree on a random set `X`. Construct a second random set `Y` at the same time: when
the tree reads a coordinate, the values for `X` and `Y` are coupled monotonically, given the values
found before for `X` and for `Y`. After the last step, `Y` is completed independently of `X`. If the
two sets agree at the start, they always agree. If the first coupled step is replaced by an
independent one, the mean of `(h(X) - 1/2) g(Y)` changes by at most the conditional covariance of
`g` and `1_e`, given the history of `Y` (`abs_coupledMean_sub_le`). When all steps are independent,
the history of `Y` is independent of the tree, and by the FKG inequality the mean of the conditional
covariance is at most the covariance of `g` and `1_e` (`sum_condCov_le`). The argument is an
induction on the tree. The original proof uses independent uniform random variables instead.

References: R. O'Donnell, M. Saks, O. Schramm and R. A. Servedio, *Every decision tree has an
influential variable*, FOCS 2005, 31–39; H. Duminil-Copin, A. Raoufi and V. Tassion, *Sharp phase
transition for the random-cluster and Potts models via decision trees*, Ann. of Math. 189 (2019)
75–99, Theorem 1.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open scoped FinsetFamily

/-! ## Decision trees -/

/-- A decision tree which reads the coordinates of a subset of `ι`. At `node e T₀ T₁` it reads
whether `e` belongs to the set, and continues with `T₁` if it does and with `T₀` if not. -/
inductive DecisionTree (ι : Type*) : Type _
  | leaf : DecisionTree ι
  | node (e : ι) (T₀ T₁ : DecisionTree ι) : DecisionTree ι

variable {ι : Type*} [DecidableEq ι]

namespace DecisionTree

/-- The coordinates which the tree reads if the unknown set is `s`. -/
def queries : DecisionTree ι → Finset ι → Finset ι
  | leaf, _ => ∅
  | node e T₀ T₁, s => insert e (if e ∈ s then T₁.queries s else T₀.queries s)

/-- The tree reads only coordinates in `E` and not in `S`, and reads no coordinate twice. -/
def IsReduced (E : Finset ι) : DecisionTree ι → Finset ι → Prop
  | leaf, _ => True
  | node e T₀ T₁, S => e ∈ E ∧ e ∉ S ∧ T₀.IsReduced E (insert e S) ∧ T₁.IsReduced E (insert e S)

/-- The value `h s` is determined by the coordinates which the tree reads, among all `s ⊆ E` whose
trace on `S` is `a`. -/
def DeterminesFrom (T : DecisionTree ι) (E S a : Finset ι) (h : Finset ι → ℝ) : Prop :=
  ∀ s ⊆ E, ∀ t ⊆ E, s ∩ S = a → t ∩ S = a → (∀ e ∈ T.queries s, e ∈ s ↔ e ∈ t) → h s = h t

/-- The value `h s` is determined by the coordinates which the tree reads, for `s ⊆ E`. -/
def Determines (T : DecisionTree ι) (E : Finset ι) (h : Finset ι → ℝ) : Prop :=
  ∀ s ⊆ E, ∀ t ⊆ E, (∀ e ∈ T.queries s, e ∈ s ↔ e ∈ t) → h s = h t

theorem IsReduced.notMem_queries {E : Finset ι} {T : DecisionTree ι} {S : Finset ι}
    (hT : T.IsReduced E S) {e : ι} (he : e ∈ S) (s : Finset ι) : e ∉ T.queries s := by
  induction T generalizing S with
  | leaf => simp [queries]
  | node e' T₀ T₁ h₀ h₁ =>
    obtain ⟨-, hS, hT₀, hT₁⟩ := hT
    rw [queries, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ hS (h ▸ he), ?_⟩
    split_ifs
    exacts [h₁ hT₁ (Finset.mem_insert_of_mem he), h₀ hT₀ (Finset.mem_insert_of_mem he)]

end DecisionTree

/-! ## Weights with the FKG lattice condition -/

section Weights

variable {E S a b : Finset ι} {w w₁ w₂ : Finset ι → ℝ} {f g h : Finset ι → ℝ} {e : ι}

/-- **Holley's inequality** for an increasing function, without normalization. -/
theorem sum_mul_sum_le_of_holley_of_monotone (h₁ : ∀ s, 0 ≤ w₁ s) (h₂ : ∀ s, 0 ≤ w₂ s)
    (hw : ∀ s ⊆ E, ∀ t ⊆ E, w₁ s * w₂ t ≤ w₁ (s ∩ t) * w₂ (s ∪ t)) (hf₀ : ∀ s, 0 ≤ f s)
    (hf : Monotone f) :
    (∑ s ∈ E.powerset, w₁ s * f s) * ∑ s ∈ E.powerset, w₂ s ≤
      (∑ s ∈ E.powerset, w₁ s) * ∑ s ∈ E.powerset, w₂ s * f s := by
  have key := Finset.four_functions_theorem E (f₁ := fun s ↦ w₁ s * f s) (f₂ := w₂) (f₃ := w₁)
    (f₄ := fun s ↦ w₂ s * f s) (fun s ↦ mul_nonneg (h₁ s) (hf₀ s)) h₂ h₁
    (fun s ↦ mul_nonneg (h₂ s) (hf₀ s)) (fun s hs t ht ↦ ?_) subset_rfl subset_rfl
  · rwa [show E.powerset ⊼ E.powerset = E.powerset by simp,
      Finset.powerset_sups_powerset_self] at key
  · calc w₁ s * f s * w₂ t = w₁ s * w₂ t * f s := by ring
      _ ≤ w₁ (s ∩ t) * w₂ (s ∪ t) * f (s ∪ t) :=
          mul_le_mul (hw s hs t ht) (hf Finset.subset_union_left) (hf₀ s)
            (mul_nonneg (h₁ _) (h₂ _))
      _ = _ := by ring

/-- The mean of `f` with respect to the weight `w` on the subsets of `E`. -/
noncomputable def weightedMean (E : Finset ι) (w f : Finset ι → ℝ) : ℝ :=
  (∑ s ∈ E.powerset, w s * f s) / ∑ s ∈ E.powerset, w s

/-- The covariance of `f` and `g` with respect to the weight `w` on the subsets of `E`. -/
noncomputable def weightedCov (E : Finset ι) (w f g : Finset ι → ℝ) : ℝ :=
  weightedMean E w (fun s ↦ f s * g s) - weightedMean E w f * weightedMean E w g

/-- The indicator function of the sets which contain `e`. -/
def coordIndicator (e : ι) (s : Finset ι) : ℝ := if e ∈ s then 1 else 0

theorem coordIndicator_nonneg (e : ι) (s : Finset ι) : 0 ≤ coordIndicator e s := by
  unfold coordIndicator; split_ifs <;> norm_num

theorem monotone_coordIndicator (e : ι) : Monotone (coordIndicator e) := fun s t hst ↦ by
  by_cases hs : e ∈ s
  · simp [coordIndicator, hs, hst hs]
  · simpa [coordIndicator, hs] using coordIndicator_nonneg e t

/-- The sum of `w s * f s` over the subsets `s` of `E` whose trace on `S` is `a`. -/
private noncomputable def condSum (E : Finset ι) (w : Finset ι → ℝ) (S a : Finset ι)
    (f : Finset ι → ℝ) : ℝ := ∑ s ∈ E.powerset, if s ∩ S = a then w s * f s else 0

/-- The conditional mean of `f`, given that the trace on `S` is `a`. -/
private noncomputable def condMean (E : Finset ι) (w : Finset ι → ℝ) (S a : Finset ι)
    (f : Finset ι → ℝ) : ℝ := condSum E w S a f / condSum E w S a 1

private theorem condMean_empty (f : Finset ι → ℝ) : condMean E w ∅ ∅ f = weightedMean E w f := by
  simp [condMean, condSum, weightedMean]

private theorem condSum_congr (h : ∀ s ⊆ E, s ∩ S = a → f s = g s) :
    condSum E w S a f = condSum E w S a g :=
  Finset.sum_congr rfl fun s hs ↦ by
    split_ifs with hs'
    · rw [h s (Finset.mem_powerset.1 hs) hs']
    · rfl

private theorem condMean_congr (h : ∀ s ⊆ E, s ∩ S = a → f s = g s) :
    condMean E w S a f = condMean E w S a g := by
  rw [condMean, condMean, condSum_congr h]

private theorem condSum_add (f g : Finset ι → ℝ) :
    condSum E w S a (fun s ↦ f s + g s) = condSum E w S a f + condSum E w S a g := by
  rw [condSum, condSum, condSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring

private theorem condSum_const_mul (c : ℝ) (f : Finset ι → ℝ) :
    condSum E w S a (fun s ↦ c * f s) = c * condSum E w S a f := by
  rw [condSum, condSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring

private theorem condSum_one_pos (hw : ∀ s, 0 < w s) (haS : a ⊆ S) (haE : a ⊆ E) :
    0 < condSum E w S a 1 := by
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨a, Finset.mem_powerset.2 haE, ?_⟩
  · split_ifs
    exacts [mul_nonneg (hw s).le zero_le_one, le_rfl]
  · rw [ite_eq_left (Finset.inter_eq_left.2 haS)]
    exact mul_pos (hw a) one_pos

/-! ### Reading one more coordinate -/

private theorem inter_insert_eq_insert_iff (he : e ∉ S) (haS : a ⊆ S) (s : Finset ι) :
    s ∩ insert e S = insert e a ↔ e ∈ s ∧ s ∩ S = a := by
  have hea : e ∉ a := fun h ↦ he (haS h)
  constructor
  · intro h
    have hes : e ∈ s := (Finset.mem_inter.1 (h ▸ Finset.mem_insert_self e a)).1
    refine ⟨hes, ?_⟩
    ext x
    have hx := Finset.ext_iff.1 h x
    simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
    by_cases hxe : x = e
    · subst hxe; simp [he, hea]
    · simpa [hxe] using hx
  · rintro ⟨hes, rfl⟩
    exact Finset.inter_insert_of_mem hes

private theorem inter_insert_eq_iff (he : e ∉ S) (haS : a ⊆ S) (s : Finset ι) :
    s ∩ insert e S = a ↔ e ∉ s ∧ s ∩ S = a := by
  constructor
  · intro h
    have hes : e ∉ s := fun hes ↦ he (haS (h ▸ Finset.mem_inter.2 ⟨hes, by simp⟩))
    exact ⟨hes, by rwa [Finset.inter_insert_of_notMem hes] at h⟩
  · rintro ⟨hes, rfl⟩
    exact Finset.inter_insert_of_notMem hes

private theorem condSum_insert (he : e ∉ S) (haS : a ⊆ S) (f : Finset ι → ℝ) :
    condSum E w (insert e S) (insert e a) f = condSum E w S a fun s ↦ f s * coordIndicator e s := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [inter_insert_eq_insert_iff he haS, coordIndicator]
  by_cases h₁ : e ∈ s <;> by_cases h₂ : s ∩ S = a <;> simp [h₁, h₂]

private theorem condSum_eq_add (he : e ∉ S) (haS : a ⊆ S) (f : Finset ι → ℝ) :
    condSum E w S a f =
      condSum E w (insert e S) (insert e a) f + condSum E w (insert e S) a f := by
  rw [condSum, condSum, condSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [inter_insert_eq_insert_iff he haS, inter_insert_eq_iff he haS]
  by_cases h₁ : e ∈ s <;> by_cases h₂ : s ∩ S = a <;> simp [h₁, h₂]

/-- The conditional probability that the coordinate `e` is present. -/
private noncomputable def condProb (E : Finset ι) (w : Finset ι → ℝ) (S a : Finset ι) (e : ι) : ℝ :=
  condMean E w S a (coordIndicator e)

private theorem condSum_one_mul_condProb (hw : ∀ s, 0 < w s) (haS : a ⊆ S) (haE : a ⊆ E)
    (he : e ∉ S) :
    condSum E w S a 1 * condProb E w S a e = condSum E w (insert e S) (insert e a) 1 := by
  rw [condProb, condMean, mul_div_cancel₀ _ (condSum_one_pos hw haS haE).ne',
    condSum_insert he haS]
  simp

private theorem condSum_one_mul_one_sub_condProb (hw : ∀ s, 0 < w s) (haS : a ⊆ S) (haE : a ⊆ E)
    (he : e ∉ S) :
    condSum E w S a 1 * (1 - condProb E w S a e) = condSum E w (insert e S) a 1 := by
  rw [mul_sub, mul_one, condSum_one_mul_condProb hw haS haE he, condSum_eq_add he haS 1]
  ring

private theorem condProb_mem_Icc (hw : ∀ s, 0 < w s) (haS : a ⊆ S) (haE : a ⊆ E)
    (heE : e ∈ E) (he : e ∉ S) : condProb E w S a e ∈ Set.Icc (0 : ℝ) 1 := by
  have h := condSum_one_pos hw haS haE
  have h₁ := condSum_one_pos hw (Finset.insert_subset_insert e haS)
    (Finset.insert_subset heE haE)
  have h₂ := condSum_one_pos hw (haS.trans (Finset.subset_insert e S)) haE
  rw [← condSum_one_mul_condProb hw haS haE he] at h₁
  rw [← condSum_one_mul_one_sub_condProb hw haS haE he] at h₂
  exact ⟨(pos_of_mul_pos_right h₁ h.le).le, sub_nonneg.1 (pos_of_mul_pos_right h₂ h.le).le⟩

/-- The conditional mean before and after one more coordinate is read. -/
private theorem condMean_eq_add (hw : ∀ s, 0 < w s) (haS : a ⊆ S) (haE : a ⊆ E) (heE : e ∈ E)
    (he : e ∉ S) (f : Finset ι → ℝ) : condMean E w S a f =
      condProb E w S a e * condMean E w (insert e S) (insert e a) f +
        (1 - condProb E w S a e) * condMean E w (insert e S) a f := by
  have h := (condSum_one_pos hw haS haE).ne'
  have h₁ := (condSum_one_pos hw (Finset.insert_subset_insert e haS)
    (Finset.insert_subset heE haE)).ne'
  have h₂ := (condSum_one_pos hw (haS.trans (Finset.subset_insert e S)) haE).ne'
  refine mul_left_cancel₀ h ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, condSum_one_mul_condProb hw haS haE he,
    condSum_one_mul_one_sub_condProb hw haS haE he, condMean, condMean, condMean,
    mul_div_cancel₀ _ h, mul_div_cancel₀ _ h₁, mul_div_cancel₀ _ h₂, condSum_eq_add he haS f]

private theorem condMean_mul_coordIndicator (hw : ∀ s, 0 < w s) (haS : a ⊆ S) (haE : a ⊆ E)
    (heE : e ∈ E) (he : e ∉ S) (f : Finset ι → ℝ) :
    condMean E w S a (fun s ↦ f s * coordIndicator e s) =
      condProb E w S a e * condMean E w (insert e S) (insert e a) f := by
  have h := (condSum_one_pos hw haS haE).ne'
  have h₁ := (condSum_one_pos hw (Finset.insert_subset_insert e haS)
    (Finset.insert_subset heE haE)).ne'
  refine mul_left_cancel₀ h ?_
  rw [← mul_assoc, condSum_one_mul_condProb hw haS haE he, condMean, condMean,
    mul_div_cancel₀ _ h, mul_div_cancel₀ _ h₁, condSum_insert he haS]

/-! ### Monotonicity in the condition -/

/-- The conditional mean of an increasing function increases with the condition. -/
private theorem condMean_mono (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hab : a ⊆ b) (hbS : b ⊆ S)
    (hbE : b ⊆ E) (hf₀ : ∀ s, 0 ≤ f s) (hf : Monotone f) :
    condMean E w S a f ≤ condMean E w S b f := by
  have hsum (c : Finset ι) (f : Finset ι → ℝ) : condSum E w S c f =
      ∑ s ∈ E.powerset, (if s ∩ S = c then w s else 0) * f s :=
    Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  have key := sum_mul_sum_le_of_holley_of_monotone (E := E)
    (w₁ := fun s ↦ if s ∩ S = a then w s else 0) (w₂ := fun s ↦ if s ∩ S = b then w s else 0)
    (fun s ↦ by split_ifs; exacts [(hw s).le, le_rfl])
    (fun s ↦ by split_ifs; exacts [(hw s).le, le_rfl]) (fun s hs t ht ↦ ?_) hf₀ hf
  · rw [condMean, condMean, div_le_div_iff₀ (condSum_one_pos hw (hab.trans hbS) (hab.trans hbE))
      (condSum_one_pos hw hbS hbE)]
    simp only [hsum, Pi.one_apply, mul_one]
    linarith
  · by_cases h₁ : s ∩ S = a
    · by_cases h₂ : t ∩ S = b
      · have h₃ : s ∩ t ∩ S = a := by
          rw [Finset.inter_inter_distrib_right, h₁, h₂, Finset.inter_eq_left.2 hab]
        have h₄ : (s ∪ t) ∩ S = b := by
          rw [Finset.union_inter_distrib_right, h₁, h₂, Finset.union_eq_right.2 hab]
        simp only [h₁, h₂, h₃, h₄, ite_true]
        exact hfkg s hs t ht
      · simp only [h₂, ite_false, mul_zero]
        split_ifs <;> first | positivity | exact mul_nonneg (hw _).le (hw _).le | simp
    · simp only [h₁, ite_false, zero_mul]
      split_ifs <;> first | exact mul_nonneg (hw _).le (hw _).le | simp

/-- The sum over all conditions on the coordinates in `S`. -/
private theorem sum_condSum (S : Finset ι) (f : Finset ι → ℝ) (F : Finset ι → ℝ) :
    ∑ b ∈ (E ∩ S).powerset, condSum E w S b f * F b =
      ∑ s ∈ E.powerset, w s * (f s * F (s ∩ S)) := by
  simp only [condSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_eq_single (s ∩ S)]
  · simp [mul_assoc]
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact absurd (Finset.mem_powerset.2
      (Finset.inter_subset_inter_right (Finset.mem_powerset.1 hs))) h

/-- The mean of the conditional covariance of an increasing function and a coordinate is at most
their covariance. -/
private theorem sum_condCov_le (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hSE : S ⊆ E)
    (hg₀ : ∀ s, 0 ≤ g s) (hg : Monotone g) (e : ι) :
    ∑ b ∈ S.powerset, condSum E w S b 1 * (condMean E w S b (fun s ↦ g s * coordIndicator e s) -
        condMean E w S b g * condMean E w S b (coordIndicator e)) ≤
      (∑ s ∈ E.powerset, w s) * weightedCov E w g (coordIndicator e) := by
  have hES : E ∩ S = S := Finset.inter_eq_right.2 hSE
  have hZ : 0 < ∑ s ∈ E.powerset, w s :=
    Finset.sum_pos (fun s _ ↦ hw s) ⟨∅, Finset.empty_mem_powerset E⟩
  -- The means of the conditional means.
  have htower (f : Finset ι → ℝ) : ∑ b ∈ S.powerset, condSum E w S b 1 * condMean E w S b f =
      ∑ s ∈ E.powerset, w s * f s := by
    have h := sum_condSum (E := E) (w := w) S f fun _ ↦ 1
    simp only [hES, mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb := Finset.mem_powerset.1 hb
    rw [condMean, mul_div_cancel₀ _ (condSum_one_pos hw hb (hb.trans hSE)).ne']
  have hmean (f F : Finset ι → ℝ) : ∑ b ∈ S.powerset, condSum E w S b 1 * F b =
      ∑ s ∈ E.powerset, w s * F (s ∩ S) := by
    have h := sum_condSum (E := E) (w := w) S 1 F
    simpa only [hES, Pi.one_apply, one_mul] using h
  let u : Finset ι → ℝ := fun s ↦ condMean E w S (s ∩ S) g
  let v : Finset ι → ℝ := fun s ↦ condMean E w S (s ∩ S) (coordIndicator e)
  have hnn {f : Finset ι → ℝ} (hf : ∀ s, 0 ≤ f s) (b : Finset ι) : 0 ≤ condMean E w S b f :=
    div_nonneg (Finset.sum_nonneg fun s _ ↦ by
      split_ifs; exacts [mul_nonneg (hw s).le (hf s), le_rfl]) (Finset.sum_nonneg fun s _ ↦ by
      split_ifs; exacts [mul_nonneg (hw s).le zero_le_one, le_rfl])
  have hmono {f : Finset ι → ℝ} (hf₀ : ∀ s, 0 ≤ f s) (hf : Monotone f) :
      Monotone fun s ↦ condMean E w S (s ∩ S) f := fun s t hst ↦
    condMean_mono hw hfkg (Finset.inter_subset_inter_right hst) Finset.inter_subset_right
      (Finset.inter_subset_right.trans hSE) hf₀ hf
  -- The FKG inequality for the conditional means.
  have hv₀ : ∀ s, 0 ≤ v s := fun s ↦ hnn (coordIndicator_nonneg e) _
  have hvm : Monotone v := hmono (coordIndicator_nonneg e) (monotone_coordIndicator e)
  have key := sum_mul_sum_le_of_holley_of_monotone (E := E) (w₁ := w)
    (w₂ := fun s ↦ w s * v s) (f := u) (fun s ↦ (hw s).le)
    (fun s ↦ mul_nonneg (hw s).le (hv₀ s)) (fun s hs t ht ↦ ?_)
    (fun s ↦ hnn hg₀ _) (hmono hg₀ hg)
  · have h₁ := (hmean g fun b ↦ condMean E w S b g).symm.trans (htower g)
    have h₂ := (hmean g fun b ↦ condMean E w S b (coordIndicator e)).symm.trans
      (htower (coordIndicator e))
    have h₃ := hmean g fun b ↦ condMean E w S b g * condMean E w S b (coordIndicator e)
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [htower, h₃]
    rw [show ∑ s ∈ E.powerset, w s * u s = _ from h₁,
      show ∑ s ∈ E.powerset, w s * v s = _ from h₂] at key
    simp only [weightedCov, weightedMean, mul_sub]
    rw [mul_div_cancel₀ _ hZ.ne']
    refine sub_le_sub_left ?_ _
    have h₄ : (∑ s ∈ E.powerset, w s) * ((∑ s ∈ E.powerset, w s * g s) / (∑ s ∈ E.powerset, w s) *
        ((∑ s ∈ E.powerset, w s * coordIndicator e s) / ∑ s ∈ E.powerset, w s)) =
        (∑ s ∈ E.powerset, w s * g s) * (∑ s ∈ E.powerset, w s * coordIndicator e s) /
          ∑ s ∈ E.powerset, w s := by
      field_simp
    rw [h₄, div_le_iff₀ hZ]
    refine key.trans_eq ?_
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [u, v]; ring
  · calc w s * (w t * v t) = w s * w t * v t := by ring
      _ ≤ w (s ∩ t) * w (s ∪ t) * v (s ∪ t) :=
          mul_le_mul (hfkg s hs t ht) (hvm Finset.subset_union_right) (hv₀ t)
            (mul_nonneg (hw _).le (hw _).le)
      _ = _ := by ring

end Weights

/-! ## The coupling along a decision tree -/

section Coupling

variable {E S a b b' : Finset ι} {w : Finset ι → ℝ} {f g h : Finset ι → ℝ} {e : ι}
  {T : DecisionTree ι}

open DecisionTree

/-- The mean of `h X * g Y` for two random sets `X` and `Y`, given that their traces on `S` are `a`
and `b`. The values of `X` and `Y` at the coordinates which the tree reads for `X` are coupled
monotonically one after the other, and at the end `Y` is completed independently of `X`. The
function `h` is evaluated at the set of coordinates found in `X`. -/
private noncomputable def coupledMean (E : Finset ι) (w h g : Finset ι → ℝ) :
    DecisionTree ι → Finset ι → Finset ι → Finset ι → ℝ
  | leaf, S, a, b => h a * condMean E w S b g
  | node e T₀ T₁, S, a, b =>
    let x := condProb E w S a e
    let y := condProb E w S b e
    min x y * coupledMean E w h g T₁ (insert e S) (insert e a) (insert e b) +
      (x - min x y) * coupledMean E w h g T₁ (insert e S) (insert e a) b +
      (y - min x y) * coupledMean E w h g T₀ (insert e S) a (insert e b) +
      (1 - x - y + min x y) * coupledMean E w h g T₀ (insert e S) a b

/-- Two sets which agree at the start of the coupling agree at all times. -/
private theorem coupledMean_self (hw : ∀ s, 0 < w s) (hT : T.IsReduced E S)
    (hh : T.DeterminesFrom E S a h) (haS : a ⊆ S) (haE : a ⊆ E) :
    coupledMean E w h g T S a a = condMean E w S a fun s ↦ h s * g s := by
  induction T generalizing S a with
  | leaf =>
    rw [coupledMean, condMean, condMean, ← mul_div_assoc, ← condSum_const_mul]
    congr 1
    refine condSum_congr fun s hs hsa ↦ ?_
    rw [hh s hs a haE hsa (Finset.inter_eq_left.2 haS) (by simp [queries])]
  | node e T₀ T₁ ih₀ ih₁ =>
    obtain ⟨heE, heS, hT₀, hT₁⟩ := hT
    rw [condMean_eq_add hw haS haE heE heS, coupledMean, ← ih₁ hT₁ ?_
      (Finset.insert_subset_insert e haS) (Finset.insert_subset heE haE), ← ih₀ hT₀ ?_
      (haS.trans (Finset.subset_insert e S)) haE]
    · simp only [min_self]; ring
    · intro s hs t ht hsa hta hst
      rw [inter_insert_eq_iff heS haS] at hsa hta
      refine hh s hs t ht hsa.2 hta.2 fun e' he' ↦ ?_
      rw [queries, ite_eq_right hsa.1, Finset.mem_insert] at he'
      rcases he' with rfl | he'
      exacts [iff_of_false hsa.1 hta.1, hst e' he']
    · intro s hs t ht hsa hta hst
      rw [inter_insert_eq_insert_iff heS haS] at hsa hta
      refine hh s hs t ht hsa.2 hta.2 fun e' he' ↦ ?_
      rw [queries, ite_eq_left hsa.1, Finset.mem_insert] at he'
      rcases he' with rfl | he'
      exacts [iff_of_true hsa.1 hta.1, hst e' he']

/-- The law of the second set does not depend on the tree. -/
private theorem coupledMean_affine (hw : ∀ s, 0 < w s) (hT : T.IsReduced E S) (hbS : b ⊆ S)
    (hbE : b ⊆ E) (α β : ℝ) : coupledMean E w (fun s ↦ α + β * h s) g T S a b =
      α * condMean E w S b g + β * coupledMean E w h g T S a b := by
  induction T generalizing S a b with
  | leaf => simp only [coupledMean]; ring
  | node e T₀ T₁ ih₀ ih₁ =>
    obtain ⟨heE, heS, hT₀, hT₁⟩ := hT
    have h₁ := Finset.insert_subset_insert e hbS
    have h₂ := Finset.insert_subset heE hbE
    have h₃ := hbS.trans (Finset.subset_insert e S)
    simp only [coupledMean]
    rw [ih₁ hT₁ h₁ h₂, ih₁ hT₁ h₃ hbE, ih₀ hT₀ h₁ h₂, ih₀ hT₀ h₃ hbE,
      condMean_eq_add hw hbS hbE heE heS g]
    ring

/-- For `h ≥ 0` the coupled mean increases with the history of the second set. -/
private theorem coupledMean_mono (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hg₀ : ∀ s, 0 ≤ g s)
    (hg : Monotone g) (hh : ∀ s, 0 ≤ h s) (hT : T.IsReduced E S) (haS : a ⊆ S) (haE : a ⊆ E)
    (hbb : b ⊆ b') (hbS : b' ⊆ S) (hbE : b' ⊆ E) :
    coupledMean E w h g T S a b ≤ coupledMean E w h g T S a b' := by
  induction T generalizing S a b b' with
  | leaf => exact mul_le_mul_of_nonneg_left (condMean_mono hw hfkg hbb hbS hbE hg₀ hg) (hh a)
  | node e T₀ T₁ ih₀ ih₁ =>
    obtain ⟨heE, heS, hT₀, hT₁⟩ := hT
    have hS := Finset.subset_insert e S
    have ha₁ := Finset.insert_subset_insert e haS
    have ha₂ := Finset.insert_subset heE haE
    have hb₁ := Finset.insert_subset_insert e hbS
    have hb₂ := Finset.insert_subset heE hbE
    have hx := condProb_mem_Icc hw haS haE heE heS
    have hy := condProb_mem_Icc hw (hbb.trans hbS) (hbb.trans hbE) heE heS
    have hy' := condProb_mem_Icc hw hbS hbE heE heS
    have hyy : condProb E w S b e ≤ condProb E w S b' e :=
      condMean_mono hw hfkg hbb hbS hbE (coordIndicator_nonneg e) (monotone_coordIndicator e)
    -- The four comparisons for the remaining trees.
    have k₁ := ih₁ hT₁ ha₁ ha₂ (Finset.insert_subset_insert e hbb) hb₁ hb₂
    have k₂ := ih₁ hT₁ ha₁ ha₂ hbb (hbS.trans hS) hbE
    have k₃ := ih₀ hT₀ (haS.trans hS) haE (Finset.insert_subset_insert e hbb) hb₁ hb₂
    have k₄ := ih₀ hT₀ (haS.trans hS) haE hbb (hbS.trans hS) hbE
    have k₅ := ih₁ hT₁ ha₁ ha₂ (Finset.subset_insert e b') hb₁ hb₂
    have k₆ := ih₀ hT₀ (haS.trans hS) haE (Finset.subset_insert e b') hb₁ hb₂
    simp only [coupledMean]
    set x := condProb E w S a e
    set y := condProb E w S b e
    set y' := condProb E w S b' e
    have hm : min x y ≤ min x y' := min_le_min_left x hyy
    have hm' : y - min x y ≤ y' - min x y' := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (h.trans hyy)]; linarith
      · rw [min_eq_right h, sub_self]; exact sub_nonneg.2 (min_le_right _ _)
    have c₁ : 0 ≤ min x y := le_min hx.1 hy.1
    have c₂ : 0 ≤ x - min x y := sub_nonneg.2 (min_le_left _ _)
    have c₃ : 0 ≤ y - min x y := sub_nonneg.2 (min_le_right _ _)
    have c₄ : 0 ≤ 1 - x - y + min x y := by
      rcases le_total x y with h | h
      · rw [min_eq_left h]; linarith [hy.2]
      · rw [min_eq_right h]; linarith [hx.2]
    have d₁ := mul_le_mul_of_nonneg_left k₁ c₁
    have d₂ := mul_le_mul_of_nonneg_left k₂ c₂
    have d₃ := mul_le_mul_of_nonneg_left k₃ c₃
    have d₄ := mul_le_mul_of_nonneg_left k₄ c₄
    have d₅ := mul_le_mul_of_nonneg_right hm (sub_nonneg.2 k₅)
    have d₆ := mul_le_mul_of_nonneg_right hm' (sub_nonneg.2 k₆)
    linarith

private theorem abs_coupledMean_sub_le_half (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hg₀ : ∀ s, 0 ≤ g s)
    (hg : Monotone g) (hh : ∀ s, |h s| ≤ 1 / 2) (hT : T.IsReduced E S) (haS : a ⊆ S)
    (haE : a ⊆ E) (hbb : b ⊆ b') (hbS : b' ⊆ S) (hbE : b' ⊆ E) :
    |coupledMean E w h g T S a b' - coupledMean E w h g T S a b| ≤
      1 / 2 * (condMean E w S b' g - condMean E w S b g) := by
  have key (β : ℝ) (hβ : ∀ s, 0 ≤ 1 / 2 + β * h s) :=
    coupledMean_mono hw hfkg hg₀ hg hβ hT haS haE hbb hbS hbE
  have h₁ := key 1 fun s ↦ by linarith [(abs_le.1 (hh s)).1]
  have h₂ := key (-1) fun s ↦ by linarith [(abs_le.1 (hh s)).2]
  rw [coupledMean_affine hw hT (hbb.trans hbS) (hbb.trans hbE), coupledMean_affine hw hT hbS hbE]
    at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Replacing the first coupled step by an independent one.** -/
private theorem abs_coupledMean_sub_le {T₀ T₁ : DecisionTree ι} (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hg₀ : ∀ s, 0 ≤ g s)
    (hg : Monotone g) (hh : ∀ s, |h s| ≤ 1 / 2) (hT : (node e T₀ T₁).IsReduced E S) (haS : a ⊆ S)
    (haE : a ⊆ E) (hbS : b ⊆ S) (hbE : b ⊆ E) :
    |coupledMean E w h g (node e T₀ T₁) S a b -
        (condProb E w S a e * (condProb E w S b e *
            coupledMean E w h g T₁ (insert e S) (insert e a) (insert e b) +
          (1 - condProb E w S b e) * coupledMean E w h g T₁ (insert e S) (insert e a) b) +
        (1 - condProb E w S a e) * (condProb E w S b e *
            coupledMean E w h g T₀ (insert e S) a (insert e b) +
          (1 - condProb E w S b e) * coupledMean E w h g T₀ (insert e S) a b))| ≤
      condMean E w S b (fun s ↦ g s * coordIndicator e s) -
        condMean E w S b g * condMean E w S b (coordIndicator e) := by
  obtain ⟨heE, heS, hT₀, hT₁⟩ := hT
  have hS := Finset.subset_insert e S
  have hb₁ := Finset.insert_subset_insert e hbS
  have hb₂ := Finset.insert_subset heE hbE
  have hx := condProb_mem_Icc hw haS haE heE heS
  have hy := condProb_mem_Icc hw hbS hbE heE heS
  have k₁ := abs_coupledMean_sub_le_half hw hfkg hg₀ hg hh hT₁ (Finset.insert_subset_insert e haS)
    (Finset.insert_subset heE haE) (Finset.subset_insert e b) hb₁ hb₂
  have k₀ := abs_coupledMean_sub_le_half hw hfkg hg₀ hg hh hT₀ (haS.trans hS) haE
    (Finset.subset_insert e b) hb₁ hb₂
  rw [condMean_mul_coordIndicator hw hbS hbE heE heS, condMean_eq_add hw hbS hbE heE heS g]
  change _ ≤ _ - _ * condProb E w S b e
  simp only [coupledMean]
  set x := condProb E w S a e
  set y := condProb E w S b e
  set Δ := condMean E w (insert e S) (insert e b) g - condMean E w (insert e S) b g with hΔ
  set K₁ := coupledMean E w h g T₁ (insert e S) (insert e a) (insert e b) -
    coupledMean E w h g T₁ (insert e S) (insert e a) b with hK₁
  set K₀ := coupledMean E w h g T₀ (insert e S) a (insert e b) -
    coupledMean E w h g T₀ (insert e S) a b with hK₀
  have hΔ₀ : 0 ≤ Δ := by linarith [(abs_nonneg _).trans k₁]
  have hγ : 0 ≤ min x y - x * y ∧ min x y - x * y ≤ y * (1 - y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    · rw [min_eq_right h]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  calc _ = |(min x y - x * y) * (K₁ - K₀)| := by congr 1; rw [hK₁, hK₀]; ring
    _ = (min x y - x * y) * |K₁ - K₀| := by rw [abs_mul, abs_of_nonneg hγ.1]
    _ ≤ y * (1 - y) * Δ := by
        refine mul_le_mul hγ.2 ((abs_sub K₁ K₀).trans (by linarith)) (abs_nonneg _) ?_
        exact mul_nonneg hy.1 (sub_nonneg.2 hy.2)
    _ = _ := by rw [hΔ]; ring

/-- The probability that the tree reads `e'`, before and after the first step. -/
private theorem condMean_queries_node {T₀ T₁ : DecisionTree ι} (hw : ∀ s, 0 < w s)
    (hT : (node e T₀ T₁).IsReduced E S) (haS : a ⊆ S) (haE : a ⊆ E) (e' : ι) :
    condMean E w S a (fun s ↦ coordIndicator e' ((node e T₀ T₁).queries s)) =
      (if e' = e then 1 else 0) +
        condProb E w S a e * condMean E w (insert e S) (insert e a)
          (fun s ↦ coordIndicator e' (T₁.queries s)) +
        (1 - condProb E w S a e) * condMean E w (insert e S) a
          fun s ↦ coordIndicator e' (T₀.queries s) := by
  obtain ⟨heE, heS, hT₀, hT₁⟩ := hT
  have ha₁ := Finset.insert_subset_insert e haS
  have ha₂ := Finset.insert_subset heE haE
  have ha₃ := haS.trans (Finset.subset_insert e S)
  rw [condMean_eq_add hw haS haE heE heS]
  have hc (c : ℝ) {S a : Finset ι} (haS : a ⊆ S) (haE : a ⊆ E) :
      condMean E w S a (fun _ ↦ c) = c := by
    have h := condSum_const_mul (E := E) (w := w) (S := S) (a := a) c 1
    simp only [Pi.one_apply, mul_one] at h
    rw [condMean, h, mul_div_cancel_right₀ _ (condSum_one_pos hw haS haE).ne']
  by_cases h : e' = e
  · subst h
    have h₁ : condMean E w (insert e' S) (insert e' a)
        (fun s ↦ coordIndicator e' (T₁.queries s)) = 0 := by
      rw [← hc 0 ha₁ ha₂]
      exact condMean_congr fun s _ _ ↦ by
        simp [coordIndicator, hT₁.notMem_queries (Finset.mem_insert_self e' S)]
    have h₀ : condMean E w (insert e' S) a (fun s ↦ coordIndicator e' (T₀.queries s)) = 0 := by
      rw [← hc 0 ha₃ haE]
      exact condMean_congr fun s _ _ ↦ by
        simp [coordIndicator, hT₀.notMem_queries (Finset.mem_insert_self e' S)]
    have h₂ (s : Finset ι) : coordIndicator e' ((node e' T₀ T₁).queries s) = 1 := by
      simp [coordIndicator, queries]
    simp only [h₂, h₁, h₀, hc 1 ha₁ ha₂, hc 1 ha₃ haE]
    simp
  · rw [ite_eq_right h, zero_add]
    congr 2
    · refine condMean_congr fun s _ hs ↦ ?_
      simp [coordIndicator, queries, h, ((inter_insert_eq_insert_iff heS haS s).1 hs).1]
    · refine condMean_congr fun s _ hs ↦ ?_
      simp [coordIndicator, queries, h, ((inter_insert_eq_iff heS haS s).1 hs).1]

/-- The induction on the tree. -/
private theorem sum_abs_coupledMean_sub_le (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hg₀ : ∀ s, 0 ≤ g s)
    (hg : Monotone g) (hh : ∀ s, |h s| ≤ 1 / 2) (hT : T.IsReduced E S)
    (hTh : T.DeterminesFrom E S a h) (hSE : S ⊆ E) (haS : a ⊆ S) :
    ∑ b ∈ S.powerset, condSum E w S b 1 *
        |coupledMean E w h g T S a b - condMean E w S a h * condMean E w S b g| ≤
      ∑ e ∈ E, condMean E w S a (fun s ↦ coordIndicator e (T.queries s)) *
        ((∑ s ∈ E.powerset, w s) * weightedCov E w g (coordIndicator e)) := by
  induction T generalizing S a with
  | leaf =>
    have haE := haS.trans hSE
    have h₁ : condMean E w S a h = h a := by
      have h₂ := condSum_const_mul (E := E) (w := w) (S := S) (a := a) (h a) 1
      simp only [Pi.one_apply, mul_one] at h₂
      rw [condMean_congr (g := fun _ ↦ h a) fun s hs hsa ↦
        hTh s hs a haE hsa (Finset.inter_eq_left.2 haS) (by simp [queries]), condMean, h₂,
        mul_div_cancel_right₀ _ (condSum_one_pos hw haS haE).ne']
    have h₂ (e : ι) : condMean E w S a
        (fun s ↦ coordIndicator e ((leaf : DecisionTree ι).queries s)) = 0 := by
      simp [condMean, condSum, coordIndicator, queries]
    simp [coupledMean, h₁, h₂]
  | node e T₀ T₁ ih₀ ih₁ =>
    have hT' := hT
    obtain ⟨heE, heS, hT₀, hT₁⟩ := hT
    have haE := haS.trans hSE
    have hSE' := Finset.insert_subset heE hSE
    have hx := condProb_mem_Icc hw haS haE heE heS
    set C : ι → ℝ := fun e ↦ (∑ s ∈ E.powerset, w s) * weightedCov E w g (coordIndicator e)
    set x := condProb E w S a e
    let R₁ (b : Finset ι) : ℝ := |coupledMean E w h g T₁ (insert e S) (insert e a) b -
      condMean E w (insert e S) (insert e a) h * condMean E w (insert e S) b g|
    let R₀ (b : Finset ι) : ℝ := |coupledMean E w h g T₀ (insert e S) a b -
      condMean E w (insert e S) a h * condMean E w (insert e S) b g|
    have k₁ := ih₁ hT₁ (fun s hs t ht hsa hta hst ↦ by
      rw [inter_insert_eq_insert_iff heS haS] at hsa hta
      refine hTh s hs t ht hsa.2 hta.2 fun e' he' ↦ ?_
      rw [queries, ite_eq_left hsa.1, Finset.mem_insert] at he'
      rcases he' with rfl | he'
      exacts [iff_of_true hsa.1 hta.1, hst e' he']) hSE' (Finset.insert_subset_insert e haS)
    have k₀ := ih₀ hT₀ (fun s hs t ht hsa hta hst ↦ by
      rw [inter_insert_eq_iff heS haS] at hsa hta
      refine hTh s hs t ht hsa.2 hta.2 fun e' he' ↦ ?_
      rw [queries, ite_eq_right hsa.1, Finset.mem_insert] at he'
      rcases he' with rfl | he'
      exacts [iff_of_false hsa.1 hta.1, hst e' he']) hSE' (haS.trans (Finset.subset_insert e S))
    rw [Finset.sum_powerset_insert heS] at k₁ k₀
    -- One step, for a fixed history of the second set.
    have hstep (b : Finset ι) (hb : b ∈ S.powerset) : condSum E w S b 1 *
        |coupledMean E w h g (node e T₀ T₁) S a b - condMean E w S a h * condMean E w S b g| ≤
        condSum E w S b 1 * (condMean E w S b (fun s ↦ g s * coordIndicator e s) -
          condMean E w S b g * condMean E w S b (coordIndicator e)) +
        (x * (condSum E w (insert e S) b 1 * R₁ b +
            condSum E w (insert e S) (insert e b) 1 * R₁ (insert e b)) +
          (1 - x) * (condSum E w (insert e S) b 1 * R₀ b +
            condSum E w (insert e S) (insert e b) 1 * R₀ (insert e b))) := by
      have hbS := Finset.mem_powerset.1 hb
      have hbE := hbS.trans hSE
      have hy := condProb_mem_Icc hw hbS hbE heE heS
      have h₁ := abs_coupledMean_sub_le (h := h) hw hfkg hg₀ hg hh hT' haS haE hbS hbE
      rw [← condSum_one_mul_condProb hw hbS hbE heS, ← condSum_one_mul_one_sub_condProb hw hbS hbE
        heS]
      have hZ := (condSum_one_pos hw hbS hbE).le
      set y := condProb E w S b e
      have h₂ : |(x * (y * coupledMean E w h g T₁ (insert e S) (insert e a) (insert e b) +
          (1 - y) * coupledMean E w h g T₁ (insert e S) (insert e a) b) +
          (1 - x) * (y * coupledMean E w h g T₀ (insert e S) a (insert e b) +
          (1 - y) * coupledMean E w h g T₀ (insert e S) a b)) -
          condMean E w S a h * condMean E w S b g| ≤
          x * ((1 - y) * R₁ b + y * R₁ (insert e b)) +
            (1 - x) * ((1 - y) * R₀ b + y * R₀ (insert e b)) := by
        rw [condMean_eq_add hw haS haE heE heS h, condMean_eq_add hw hbS hbE heE heS g]
        have hx' := sub_nonneg.2 hx.2
        have hy' := sub_nonneg.2 hy.2
        have e₁ := abs_le.1 (le_refl (R₁ b))
        have e₂ := abs_le.1 (le_refl (R₁ (insert e b)))
        have e₃ := abs_le.1 (le_refl (R₀ b))
        have e₄ := abs_le.1 (le_refl (R₀ (insert e b)))
        have c₁ := mul_nonneg hx.1 hy'
        have c₂ := mul_nonneg hx.1 hy.1
        have c₃ := mul_nonneg hx' hy'
        have c₄ := mul_nonneg hx' hy.1
        refine abs_le.2 ⟨?_, ?_⟩
        · linarith [mul_le_mul_of_nonneg_left e₁.1 c₁, mul_le_mul_of_nonneg_left e₂.1 c₂,
            mul_le_mul_of_nonneg_left e₃.1 c₃, mul_le_mul_of_nonneg_left e₄.1 c₄]
        · linarith [mul_le_mul_of_nonneg_left e₁.2 c₁, mul_le_mul_of_nonneg_left e₂.2 c₂,
            mul_le_mul_of_nonneg_left e₃.2 c₃, mul_le_mul_of_nonneg_left e₄.2 c₄]
      refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) hZ).trans_eq
        ?_
      ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h₁ := sum_condCov_le hw hfkg hSE hg₀ hg e
    have h₂ : ∑ e' ∈ E, condMean E w S a
        (fun s ↦ coordIndicator e' ((node e T₀ T₁).queries s)) * C e' =
        C e + (x * ∑ e' ∈ E, condMean E w (insert e S) (insert e a)
          (fun s ↦ coordIndicator e' (T₁.queries s)) * C e' +
          (1 - x) * ∑ e' ∈ E, condMean E w (insert e S) a
            (fun s ↦ coordIndicator e' (T₀.queries s)) * C e') := by
      have : C e = ∑ e' ∈ E, (if e' = e then 1 else 0) * C e' := by simp [heE]
      rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [condMean_queries_node hw hT' haS haE e']
      ring
    rw [h₂]
    exact add_le_add h₁ (add_le_add (mul_le_mul_of_nonneg_left k₁ hx.1)
      (mul_le_mul_of_nonneg_left k₀ (sub_nonneg.2 hx.2)))

end Coupling

/-! ## The OSSS inequality -/

section Main

variable {E : Finset ι} {w g h : Finset ι → ℝ} {T : DecisionTree ι}

/-- **The OSSS inequality for two functions.** Let the weight `w` satisfy the FKG lattice condition,
let the tree `T` determine a function `h` with values in `[0, 1]`, and let `g ≥ 0` be increasing.
Then the covariance of `h` and `g` is at most the sum over the coordinates `e` of the probability
that `T` reads `e` times the covariance of `g` and the indicator function of `e`. -/
theorem abs_cov_le_sum_queries (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hT : T.IsReduced E ∅)
    (hTh : T.Determines E h) (hh : ∀ s, h s ∈ Set.Icc (0 : ℝ) 1) (hg₀ : ∀ s, 0 ≤ g s)
    (hg : Monotone g) :
    |weightedCov E w h g| ≤ ∑ e ∈ E, weightedMean E w (fun s ↦ coordIndicator e (T.queries s)) *
      weightedCov E w g (coordIndicator e) := by
  have hZ : 0 < ∑ s ∈ E.powerset, w s :=
    Finset.sum_pos (fun s _ ↦ hw s) ⟨∅, Finset.empty_mem_powerset E⟩
  -- Center `h` at `1 / 2`.
  let h' : Finset ι → ℝ := fun s ↦ h s - 1 / 2
  have hTh' : T.DeterminesFrom E ∅ ∅ h' := fun s hs t ht _ _ hst ↦ by
    simp only [h', hTh s hs t ht hst]
  have hh' (s : Finset ι) : |h' s| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [(hh s).1, show h' s = h s - 1 / 2 from rfl],
      by linarith [(hh s).2, show h' s = h s - 1 / 2 from rfl]⟩
  have key := sum_abs_coupledMean_sub_le hw hfkg hg₀ hg hh' hT hTh' (Finset.empty_subset E) subset_rfl
  have hcov : weightedMean E w (fun s ↦ h' s * g s) - weightedMean E w h' * weightedMean E w g =
      weightedCov E w h g := by
    have h₁ : ∑ s ∈ E.powerset, w s * (h' s * g s) =
        ∑ s ∈ E.powerset, w s * (h s * g s) - 1 / 2 * ∑ s ∈ E.powerset, w s * g s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [h']; ring
    have h₂ : ∑ s ∈ E.powerset, w s * h' s =
        ∑ s ∈ E.powerset, w s * h s - 1 / 2 * ∑ s ∈ E.powerset, w s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [h']; ring
    simp only [weightedCov, weightedMean, h₁, h₂]
    field_simp
    ring
  rw [Finset.powerset_empty, Finset.sum_singleton, coupledMean_self hw hT hTh' subset_rfl
    (Finset.empty_subset E)] at key
  simp only [condMean_empty] at key
  rw [hcov] at key
  have hone : condSum E w ∅ ∅ 1 = ∑ s ∈ E.powerset, w s := by simp [condSum]
  rw [hone] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hZ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- **The OSSS inequality** (O'Donnell–Saks–Schramm–Servedio for product measures;
Duminil-Copin–Raoufi–Tassion, Theorem 1.1, for monotonic measures). Let the weight `w` satisfy the
FKG lattice condition, and let the tree `T` determine an increasing function `g` with values in
`[0, 1]`. Then the variance of `g` is at most the sum over the coordinates `e` of the probability
that `T` reads `e` times the covariance of `g` and the indicator function of `e`. -/
theorem variance_le_sum_queries (hw : ∀ s, 0 < w s)
    (hfkg : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) (hT : T.IsReduced E ∅)
    (hTg : T.Determines E g) (hg₁ : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1) (hg : Monotone g) :
    weightedCov E w g g ≤ ∑ e ∈ E, weightedMean E w (fun s ↦ coordIndicator e (T.queries s)) *
      weightedCov E w g (coordIndicator e) :=
  (le_abs_self _).trans (abs_cov_le_sum_queries hw hfkg hT hTg hg₁ (fun s ↦ (hg₁ s).1) hg)

end Main

end TruthMines.Core.Probability.StatMech
