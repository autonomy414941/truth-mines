module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bidegree weights on alternating covectors

For the complex structure `J`, insertion of `J` in one slot of a real
multilinear complex-valued covector squares to minus the identity. The slot
actions commute. Their sum restricts to alternating covectors. The two
one-slot projections give the holomorphic and antiholomorphic directions;
the total weight is `I * (2*p-k)` when exactly `p` slots are holomorphic.
Polynomial projections of the total action preserve alternation.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge

noncomputable section

namespace Slots

open ContinuousMultilinearMap Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
variable {k : ℕ}

abbrev ML (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ

/-- Multiplication by the imaginary unit on the real tangent space. -/
public def J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- Evaluation of the standard complex structure on a real tangent vector. -/
@[simp] public theorem J_apply (x : E) : J E x = Complex.I • x := by
  unfold J
  rfl

theorem J_sq (x : E) : J E (J E x) = -x := by
  simp only [J_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

def slotJ (i : Fin k) : ML k E →L[ℝ] ML k E :=
  compContinuousLinearMapL (fun j : Fin k =>
    if j = i then J E else ContinuousLinearMap.id ℝ E)

theorem slotJ_apply (i : Fin k) (a : ML k E) (v : Fin k → E) :
    slotJ i a v = a (update v i (J E (v i))) := by
  change a (fun j => (if j = i then J E else ContinuousLinearMap.id ℝ E) (v j)) = _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [ite_true, update_self]
  · simp only [ite_eq_right h, ContinuousLinearMap.id_apply, update_of_ne h]

theorem slotJ_smul (i : Fin k) (c : ℂ) (a : ML k E) :
    slotJ i (c • a) = c • slotJ i a := by
  ext v
  simp only [slotJ_apply, smul_apply]

theorem slotJ_square (i : Fin k) (a : ML k E) :
    slotJ i (slotJ i a) = -a := by
  ext v
  simp only [slotJ_apply, update_self, J_sq, neg_apply]
  have hupdate : update (update v i (J E (v i))) i (-v i) = update v i (-v i) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [update_of_ne hj]
  rw [hupdate]
  have hvu : update v i (v i) = v := by
    funext r
    by_cases hr : r = i
    · subst r
      rw [update_self]
    · exact update_of_ne hr _ _
  have hm := a.map_update_smul v i (-1 : ℝ) (v i)
  have hmConv : a (update v i ((-1 : ℝ) • v i)) = (-1 : ℝ) • a v :=
    hm.trans (congrArg (fun z => (-1 : ℝ) • a z) hvu)
  simpa only [neg_one_smul] using hmConv

theorem slotJ_comm (i j : Fin k) (a : ML k E) :
    slotJ i (slotJ j a) = slotJ j (slotJ i a) := by
  by_cases h : i = j
  · subst j
    rfl
  ext v
  simp only [slotJ_apply, update_of_ne h, update_of_ne (Ne.symm h)]
  congr 1
  funext r
  by_cases hri : r = i
  · subst r
    simp [update_of_ne h]
  by_cases hrj : r = j
  · subst r
    simp [update_of_ne (Ne.symm h)]
  · simp [update_of_ne hri, update_of_ne hrj]

/-- Summing complex-structure precomposition over all slots preserves alternation,
whereas the individual slot operators need not preserve it. -/
def totalJ (a : E [⋀^Fin k]→L[ℝ] ℂ) : E [⋀^Fin k]→L[ℝ] ℂ := by
  classical
  refine { toContinuousMultilinearMap := ∑ r : Fin k, slotJ r a.toContinuousMultilinearMap
           map_eq_zero_of_eq' := ?_ }
  intro v i j hv hij
  change (∑ r : Fin k, slotJ r a.toContinuousMultilinearMap) v = 0
  simp only [sum_apply, slotJ_apply]
  let f (r : Fin k) := a (update v r (J E (v r)))
  change ∑ r, f r = 0
  have hzero (r : Fin k) (hr : r ∉ ({i, j} : Finset (Fin k))) : f r = 0 := by
    have hi : i ≠ r := by rintro rfl; exact hr (by simp)
    have hj : j ≠ r := by rintro rfl; exact hr (by simp)
    apply a.map_eq_zero_of_eq (i := i) (j := j) _ _ hij
    simpa only [update_of_ne hi, update_of_ne hj] using hv
  have hsum : ∑ r ∈ ({i, j} : Finset (Fin k)), f r = ∑ r, f r :=
    Finset.sum_subset (Finset.subset_univ _) (fun r _ hr => hzero r hr)
  rw [← hsum, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hij), Finset.sum_singleton]
  let w := update v i (J E (v i))
  have hswap : w ∘ Equiv.swap i j = update v j (J E (v j)) := by
    funext r
    by_cases hri : r = i
    · subst r
      simpa only [Function.comp_apply, Equiv.swap_apply_left, w,
        update_of_ne (Ne.symm hij), update_of_ne hij] using hv.symm
    by_cases hrj : r = j
    · subst r
      simpa only [Function.comp_apply, Equiv.swap_apply_right, w, update_self] using
        congrArg (J E) hv
    · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hri hrj,
        w, update_of_ne hri, update_of_ne hrj]
  have hcancel : f j = -f i :=
    (congrArg (fun u => a u) hswap).symm.trans (a.toAlternatingMap.map_swap w hij)
  rw [hcancel, add_neg_cancel]

end Slots

namespace Spectral

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℂ M]

/-- The total complex-structure weight of bidegree `(p,n-p)`. -/
@[expose]
public def weight (n p : ℕ) : ℂ := Complex.I * (2 * (p : ℂ) - (n : ℂ))

def partialJ (J : ι → M →ₗ[ℂ] M) (s : Finset ι) : M →ₗ[ℂ] M :=
  ∑ i ∈ s, J i

def proj (J : ι → M →ₗ[ℂ] M) (j : ι) (u : ℂ) : M →ₗ[ℂ] M :=
  (1/2 : ℂ) • (LinearMap.id + u • J j)

theorem weight_succ_pos (n p : ℕ) : weight n p + Complex.I = weight (n+1) (p+1) := by
  simp only [weight, Nat.cast_add, Nat.cast_one]
  ring

theorem weight_succ_neg (n p : ℕ) : weight n p + (-Complex.I) = weight (n+1) p := by
  simp only [weight, Nat.cast_add, Nat.cast_one]
  ring

omit [DecidableEq ι] in
theorem proj_eval (J : ι → M →ₗ[ℂ] M) (j : ι) (u : ℂ) (a : M) :
    proj J j u a = (1/2 : ℂ) • (a + u • J j a) := by
  simp [proj]

omit [DecidableEq ι] in
theorem proj_pair (J : ι → M →ₗ[ℂ] M) (j : ι) (u : ℂ) (a : M) :
    proj J j (-u) a + proj J j u a = a := by
  rw [proj_eval, proj_eval, ← smul_add]
  have h : a + (-u) • J j a + (a + u • J j a) = (2 : ℂ) • a := by
    rw [neg_smul, two_smul]
    abel
  rw [h, smul_smul]
  norm_num

omit [DecidableEq ι] in
theorem proj_eigen (J : ι → M →ₗ[ℂ] M) (j : ι) (u : ℂ) (hu : u*u = -1)
    (hJ : ∀ a, J j (J j a) = -a) (a : M) :
    J j (proj J j u a) = (-u) • proj J j u a := by
  calc
    _ = (1/2 : ℂ) • (J j a + u • (-a)) := by
      rw [proj_eval, map_smul, map_add, map_smul, hJ]
    _ = (1/2 : ℂ) • ((-u) • (a + u • J j a)) := by
      congr 1
      rw [smul_add, smul_smul, neg_mul, hu, neg_neg, one_smul, smul_neg, neg_smul]
      exact add_comm _ _
    _ = _ := by rw [proj_eval, smul_comm (1/2 : ℂ) (-u)]

omit [DecidableEq ι] in
theorem partialJ_comm (J : ι → M →ₗ[ℂ] M) (s : Finset ι) (j : ι)
    (hJ : ∀ i j a, J i (J j a) = J j (J i a)) (a : M) :
    partialJ J s (J j a) = J j (partialJ J s a) := by
  change (∑ i ∈ s, J i) (J j a) = J j ((∑ i ∈ s, J i) a)
  simp only [LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hJ i j a

omit [DecidableEq ι] in
theorem partialJ_proj (J : ι → M →ₗ[ℂ] M) (s : Finset ι) (j : ι) (u : ℂ)
    (hJ : ∀ i j a, J i (J j a) = J j (J i a)) (a : M) :
    partialJ J s (proj J j u a) = proj J j u (partialJ J s a) := by
  rw [proj_eval, proj_eval, map_smul, map_add, map_smul, partialJ_comm J s j hJ]

theorem partialJ_step_pos (J : ι → M →ₗ[ℂ] M) (s : Finset ι) (j : ι) (p : ℕ)
    (hj : j ∉ s) (hJ : ∀ a, J j (J j a) = -a)
    (hComm : ∀ i j a, J i (J j a) = J j (J i a)) {a : M}
    (ha : partialJ J s a = weight s.card p • a) :
    partialJ J (insert j s) (proj J j (-Complex.I) a) =
      weight ((insert j s).card) (p+1) • proj J j (-Complex.I) a := by
  have hi : (-Complex.I) * (-Complex.I) = -1 := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have hp := proj_eigen J j (-Complex.I) hi hJ a
  have hh (b : M) : partialJ J (insert j s) b = partialJ J s b + J j b := by
    unfold partialJ
    rw [Finset.sum_insert hj]
    simp only [LinearMap.add_apply, add_comm]
  rw [hh, partialJ_proj J s j _ hComm, ha, map_smul, hp, neg_neg, ← add_smul,
    Finset.card_insert_of_notMem hj, weight_succ_pos]

theorem partialJ_step_neg (J : ι → M →ₗ[ℂ] M) (s : Finset ι) (j : ι) (p : ℕ)
    (hj : j ∉ s) (hJ : ∀ a, J j (J j a) = -a)
    (hComm : ∀ i j a, J i (J j a) = J j (J i a)) {a : M}
    (ha : partialJ J s a = weight s.card p • a) :
    partialJ J (insert j s) (proj J j Complex.I a) =
      weight ((insert j s).card) p • proj J j Complex.I a := by
  have hp := proj_eigen J j Complex.I Complex.I_mul_I hJ a
  have hh (b : M) : partialJ J (insert j s) b = partialJ J s b + J j b := by
    unfold partialJ
    rw [Finset.sum_insert hj]
    simp only [LinearMap.add_apply, add_comm]
  rw [hh, partialJ_proj J s j _ hComm, ha, map_smul, hp, ← add_smul,
    Finset.card_insert_of_notMem hj, weight_succ_neg]

theorem partialJ_split (J : ι → M →ₗ[ℂ] M)
    (hJ : ∀ j a, J j (J j a) = -a)
    (hComm : ∀ i j a, J i (J j a) = J j (J i a))
    (s : Finset ι) (a : M) :
    ∃ l : List (ℕ × M), (l.map Prod.snd).sum = a ∧
      ∀ b ∈ l, b.1 ≤ s.card ∧ partialJ J s b.2 = weight s.card b.1 • b.2 := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨[(0, a)], by simp, ?_⟩
      intro b hb
      obtain rfl : b = (0,a) := by simpa only [List.mem_singleton] using hb
      simp [partialJ, weight]
  | insert j s hj ih =>
      obtain ⟨l, hl, hgood⟩ := ih
      let f (b : ℕ × M) :=
        [(b.1+1, proj J j (-Complex.I) b.2), (b.1, proj J j Complex.I b.2)]
      have hsum (m : List (ℕ × M)) : ((m.flatMap f).map Prod.snd).sum = (m.map Prod.snd).sum := by
        induction m with
        | nil => rfl
        | cons b m hm =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, hm, f, List.map_nil, List.sum_nil, add_zero]
            rw [proj_pair]
      refine ⟨l.flatMap f, (hsum l).trans hl, ?_⟩
      intro b hb
      obtain ⟨c, hc, hb'⟩ := List.mem_flatMap.1 hb
      have h := hgood c hc
      have hb'' : b = (c.1+1, proj J j (-Complex.I) c.2) ∨
          b = (c.1, proj J j Complex.I c.2) := by simpa [f] using hb'
      rcases hb'' with rfl | rfl
      · exact ⟨by rw [Finset.card_insert_of_notMem hj]; exact Nat.add_le_add_right h.1 1,
          partialJ_step_pos J s j c.1 hj (hJ j) hComm h.2⟩
      · exact ⟨by rw [Finset.card_insert_of_notMem hj]; exact h.1.trans (Nat.le_succ _),
          partialJ_step_neg J s j c.1 hj (hJ j) hComm h.2⟩

omit [DecidableEq ι] in
theorem weight_injective (n : ℕ) : Function.Injective (weight n) := by
  intro p q h
  unfold weight at h
  have h' := mul_left_cancel₀ Complex.I_ne_zero h
  have hd : 2 * (p : ℂ) = 2 * (q : ℂ) := sub_left_inj.1 h'
  have he : (p : ℂ) = (q : ℂ) := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hd
  exact_mod_cast he

def isolateFactor (T : M →ₗ[ℂ] M) (n p r : ℕ) : M →ₗ[ℂ] M :=
  (weight n p - weight n r)⁻¹ • (T - weight n r • LinearMap.id)

theorem isolateFactor_apply_of_eigen (T : M →ₗ[ℂ] M) (n p r t : ℕ) {a : M}
    (ha : T a = weight n t • a) :
    isolateFactor T n p r a = ((weight n p - weight n r)⁻¹ * (weight n t - weight n r)) • a := by
  simp only [isolateFactor, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, ha]
  rw [← sub_smul, smul_smul]

def isolateList (T : M →ₗ[ℂ] M) (n p : ℕ) (rs : List ℕ) : M →ₗ[ℂ] M :=
  rs.foldr (fun r S => (isolateFactor T n p r).comp S) LinearMap.id

theorem isolateList_apply_of_eigen (T : M →ₗ[ℂ] M) (n p t : ℕ) (rs : List ℕ) {a : M}
    (ha : T a = weight n t • a) :
    isolateList T n p rs a =
      (rs.map (fun r => (weight n p - weight n r)⁻¹ * (weight n t - weight n r))).prod • a := by
  induction rs with
  | nil => simp [isolateList]
  | cons r rs ih =>
      simp only [isolateList, List.foldr_cons, LinearMap.comp_apply, List.map_cons,
        List.prod_cons] at ih ⊢
      rw [ih, map_smul, isolateFactor_apply_of_eigen T n p r t ha, smul_smul, mul_comm]

/-- The polynomial projector onto a specified weight among degrees `0, …, n`. -/
public def isolateWeight (T : M →ₗ[ℂ] M) (n p : ℕ) : M →ₗ[ℂ] M :=
  isolateList T n p ((List.range (n+1)).filter (fun r => r != p))

/-- A polynomial weight projector is the identity on its own eigenspace and zero on the others. -/
public theorem isolateWeight_eq_of_eigen (T : M →ₗ[ℂ] M) (n p t : ℕ) (ht : t ≤ n) {a : M}
    (ha : T a = weight n t • a) :
    isolateWeight T n p a = if t = p then a else 0 := by
  let rs := (List.range (n+1)).filter (fun r => r != p)
  let c (r : ℕ) : ℂ := (weight n p - weight n r)⁻¹ * (weight n t - weight n r)
  change isolateList T n p rs a = _
  rw [isolateList_apply_of_eigen T n p t rs ha]
  change (rs.map c).prod • a = _
  by_cases h : t = p
  · subst t
    rw [ite_eq_left rfl]
    have hone : ∀ x ∈ rs.map c, x = 1 := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have hne : r ≠ p := by
        simpa only [rs, List.mem_filter, bne_iff_ne] using (List.mem_filter.1 hr).2
      have hn : weight n p - weight n r ≠ 0 :=
        sub_ne_zero.mpr (fun he => hne (weight_injective n he).symm)
      exact inv_mul_cancel₀ hn
    rw [List.prod_eq_one hone, one_smul]
  · rw [ite_eq_right h]
    have ht' : t ∈ rs := by
      simp [rs, List.mem_range, ht, h]
    have hm : (0 : ℂ) ∈ rs.map c :=
      List.mem_map.2 ⟨t, ht', by simp [c]⟩
    rw [List.prod_eq_zero hm, zero_smul]

theorem isolateWeight_comm {N : Type*} [AddCommGroup N] [Module ℂ N]
    (E : N →ₗ[ℂ] M) (U : N →ₗ[ℂ] N) (T : M →ₗ[ℂ] M)
    (hE : ∀ a, E (U a) = T (E a)) (n p : ℕ) (a : N) :
    E (isolateWeight U n p a) = isolateWeight T n p (E a) := by
  have hfactor (r : ℕ) (b : N) : E (isolateFactor U n p r b) = isolateFactor T n p r (E b) := by
    simp only [isolateFactor, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, hE]
  have hList (l : List ℕ) : E (isolateList U n p l a) = isolateList T n p l (E a) := by
    induction l with
    | nil => rfl
    | cons r l ih =>
        change E (isolateFactor U n p r (isolateList U n p l a)) =
          isolateFactor T n p r (isolateList T n p l (E a))
        rw [hfactor, ih]
  apply hList

theorem project_sum_of_split (T : M →ₗ[ℂ] M) (n : ℕ) {a : M} (l : List (ℕ × M))
    (ha : (l.map Prod.snd).sum = a)
    (hEigen : ∀ c ∈ l, c.1 ≤ n ∧ T c.2 = weight n c.1 • c.2) :
    (∑ p ∈ Finset.range (n+1), isolateWeight T n p a) = a := by
  have hw (c : ℕ × M) (hc : c ∈ l) :
      (∑ p ∈ Finset.range (n+1), isolateWeight T n p c.2) = c.2 := by
    have ht := hEigen c hc
    have hm : c.1 ∈ Finset.range (n+1) := Finset.mem_range.2 (Nat.lt_succ_of_le ht.1)
    rw [Finset.sum_eq_single_of_mem c.1 hm]
    · rw [isolateWeight_eq_of_eigen T n c.1 c.1 ht.1 ht.2, ite_eq_left rfl]
    · intro z hz hne
      rw [isolateWeight_eq_of_eigen T n z c.1 ht.1 ht.2, ite_eq_right (Ne.symm hne)]
  have hsum (s : List (ℕ × M)) :
      (∑ p ∈ Finset.range (n+1), isolateWeight T n p (s.map Prod.snd).sum) =
        (s.map (fun c => ∑ p ∈ Finset.range (n+1), isolateWeight T n p c.2)).sum := by
    induction s with
    | nil => simp
    | cons c s ih =>
        simp only [List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib, ih]
  rw [← ha, hsum]
  congr 1
  exact List.map_congr_left hw

theorem project_eigen_of_split (T : M →ₗ[ℂ] M) (n p : ℕ) {a : M} (l : List (ℕ × M))
    (ha : (l.map Prod.snd).sum = a)
    (hEigen : ∀ c ∈ l, c.1 ≤ n ∧ T c.2 = weight n c.1 • c.2) :
    T (isolateWeight T n p a) = weight n p • isolateWeight T n p a := by
  suffices H : ∀ (l : List (ℕ × M)),
      (∀ c ∈ l, c.1 ≤ n ∧ T c.2 = weight n c.1 • c.2) →
      T (isolateWeight T n p (l.map Prod.snd).sum) =
        weight n p • isolateWeight T n p (l.map Prod.snd).sum by
    rw [← ha]
    exact H l hEigen
  clear ha hEigen l a
  intro l h
  induction l with
  | nil => simp
  | cons c l ih =>
      have ht := h c (List.mem_cons_self ..)
      have hc : T (isolateWeight T n p c.2) = weight n p • isolateWeight T n p c.2 := by
        rw [isolateWeight_eq_of_eigen T n p c.1 ht.1 ht.2]
        by_cases he : c.1 = p
        · rw [ite_eq_left he]; simpa only [he] using ht.2
        · rw [ite_eq_right he, map_zero, smul_zero]
      have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      rw [List.map_cons, List.sum_cons, map_add, map_add, hc, hl, smul_add]

end Spectral

open Function Slots Spectral
open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}

/-- Continuous alternating complex-valued covectors on a real tangent space. -/
public abbrev Alt (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin k]→L[ℝ] ℂ

theorem totalJ_apply (a : Alt k E) (v : Fin k → E) :
    totalJ a v = ∑ i, a (update v i (J E (v i))) := by
  change (∑ i : Fin k, slotJ i a.toContinuousMultilinearMap) v = _
  simp only [_root_.sum_apply, slotJ_apply, coe_toContinuousMultilinearMap]

/-- The infinitesimal tangent complex-structure action, inserting it once in each slot. -/
public def K : Alt k E →ₗ[ℂ] Alt k E where
  toFun := totalJ
  map_add' a b := by
    ext v
    simp only [totalJ_apply, ContinuousAlternatingMap.add_apply, Finset.sum_add_distrib]
  map_smul' c a := by
    ext v
    change totalJ (c • a) v = (c • totalJ a) v
    simp only [totalJ_apply, ContinuousAlternatingMap.smul_apply, Finset.smul_sum]

/-- Evaluation of the total complex-structure action on tangent vectors. -/
public theorem K_apply (a : Alt k E) (v : Fin k → E) :
    K a v = ∑ i, a (update v i (J E (v i))) :=
  totalJ_apply a v

def toML : Alt k E →ₗ[ℂ] ML k E where
  toFun := toContinuousMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slotJL (i : Fin k) : ML k E →ₗ[ℂ] ML k E where
  toFun := slotJ i
  map_add' a b := (slotJ i).map_add a b
  map_smul' c a := slotJ_smul i c a

theorem inter (a : Alt k E) :
    toML (K a) = partialJ (slotJL (E := E) (k := k)) Finset.univ (toML a) := by
  change ∑ i : Fin k, slotJ i a.toContinuousMultilinearMap = _
  unfold partialJ
  simp only [LinearMap.sum_apply]
  rfl

/-- Alternating covectors split into the `k + 1` possible Hodge weights. -/
public theorem K_split (a : Alt k E) :
    (∑ p ∈ Finset.range (k+1), isolateWeight K k p a) = a ∧
    ∀ p, K (isolateWeight K k p a) = weight k p • isolateWeight K k p a := by
  obtain ⟨l, hl, hgood⟩ := partialJ_split (slotJL (k := k) (E := E))
    (fun i b => slotJ_square i b) (fun i j b => slotJ_comm i j b) Finset.univ (toML a)
  have hgood' : ∀ c ∈ l, c.1 ≤ k ∧
      partialJ (slotJL (E := E) (k := k)) Finset.univ c.2 = weight k c.1 • c.2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hgood
  have hinj : Function.Injective (toML (E := E) (k := k)) := by
    intro b c h
    exact ContinuousAlternatingMap.toContinuousMultilinearMap_injective h
  constructor
  · apply hinj
    simp only [_root_.map_sum, isolateWeight_comm toML K (partialJ (slotJL (E := E) (k := k)) Finset.univ) inter]
    exact project_sum_of_split (partialJ (slotJL (E := E) (k := k)) Finset.univ) k l hl hgood'
  · intro p
    apply hinj
    rw [inter, isolateWeight_comm toML K (partialJ (slotJL (E := E) (k := k)) Finset.univ) inter, map_smul,
      isolateWeight_comm toML K (partialJ (slotJL (E := E) (k := k)) Finset.univ) inter]
    exact project_eigen_of_split (partialJ (slotJL (E := E) (k := k)) Finset.univ) k p l hl hgood'

theorem K_continuous : Continuous (K (E := E) (k := k)) := by
  let f : Alt k E →ₗᵢ[ℝ] ML k E := toContinuousMultilinearMapLI
  have hh (a : Alt k E) : f (K a) = ∑ i : Fin k, slotJ i (f a) := rfl
  have hsum : Continuous (fun a : Alt k E => ∑ i : Fin k, slotJ i (f a)) :=
    continuous_finsetSum _ (fun i _ => (slotJ i).continuous.comp f.continuous)
  apply f.isometry.isEmbedding.continuous_iff.2
  change Continuous (fun a : Alt k E => f (K a))
  simp_rw [hh]
  exact hsum

/-- The total action is bounded and complex-linear. -/
public def KCLM : Alt k E →L[ℂ] Alt k E where
  toLinearMap := K
  cont := K_continuous

/-- The bounded and algebraic total actions agree. -/
@[simp]
public theorem KCLM_apply (a : Alt k E) : KCLM a = K a := by
  unfold KCLM
  rfl

end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge

open ContinuousAlternatingMap
open Spectral

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}

/-- Simultaneous rotation of the real tangent vectors by the indicated complex phase. -/
@[expose]
public def rotateSlots (v : Fin k → E) (t : ℝ) : Fin k → E :=
  fun i => Complex.exp (t • Complex.I) • v i

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem rotateSlots_zero (v : Fin k → E) : rotateSlots v 0 = v := by
  funext i
  simp [rotateSlots]

private theorem hasDerivAt_rotateSlots (v : Fin k → E) (t : ℝ) :
    HasDerivAt (rotateSlots v) (fun i => Slots.J E (rotateSlots v t i)) t := by
  apply hasDerivAt_pi.2
  intro i
  have hc : HasDerivAt (fun s : ℝ => s • Complex.I) Complex.I t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const Complex.I
  change HasDerivAt (fun s : ℝ => Complex.exp (s • Complex.I) • v i)
    (Slots.J E (Complex.exp (t • Complex.I) • v i)) t
  have he : Slots.J E (Complex.exp (t • Complex.I) • v i) =
      ((Complex.exp (t • Complex.I) * Complex.I) • v i) := by
    change Complex.I • (Complex.exp (t • Complex.I) • v i) = _
    rw [smul_smul, mul_comm]
  rw [he]
  exact hc.cexp.smul_const (v i)

private theorem hasDerivAt_rotateEvaluation (a : Alt k E) (v : Fin k → E) (t : ℝ) :
    HasDerivAt (fun s => a (rotateSlots v s)) (K a (rotateSlots v t)) t := by
  have h := (a.hasFDerivAt (rotateSlots v t)).comp_hasDerivAt t (hasDerivAt_rotateSlots v t)
  simpa only [Function.comp_def, ContinuousMultilinearMap.linearDeriv_apply, K_apply,
    coe_toContinuousMultilinearMap] using h

private theorem rotationCharacter_of_eigen (a : Alt k E) (lam : ℂ) (ha : K a = lam • a)
    (v : Fin k → E) (t : ℝ) :
    a (rotateSlots v t) = Complex.exp (t • lam) * a v := by
  let f : ℝ → ℂ := fun s => a (rotateSlots v s)
  let g : ℝ → ℂ := fun s => Complex.exp (s • -lam) * f s
  have hF (s : ℝ) : HasDerivAt f (lam * f s) s := by
    simpa only [f, ha, ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
      hasDerivAt_rotateEvaluation a v s
  have hG (s : ℝ) : HasDerivAt g 0 s := by
    have hx : HasDerivAt (fun r : ℝ => r • (-lam)) (-lam) s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const (-lam)
    convert hx.cexp.mul (hF s) using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun x => (hG x).differentiableAt) (fun x => (hG x).deriv) t 0
  have h0 : g 0 = a v := by simp [g, f, rotateSlots_zero]
  have hs : Complex.exp (t • lam) * Complex.exp (t • -lam) = 1 := by
    rw [← Complex.exp_add, ← smul_add, add_neg_cancel, smul_zero, Complex.exp_zero]
  change f t = _
  calc
    _ = Complex.exp (t • lam) * g t := by
      dsimp only [g]
      rw [← mul_assoc, hs, one_mul]
    _ = _ := by rw [hconst, h0]

private theorem eigen_iff_rotationCharacter (a : Alt k E) (lam : ℂ) :
    K a = lam • a ↔ ∀ (v : Fin k → E) (t : ℝ),
      a (rotateSlots v t) = Complex.exp (t • lam) * a v := by
  refine ⟨rotationCharacter_of_eigen a lam, fun h => ?_⟩
  ext v
  have hv : (fun t => a (rotateSlots v t)) = fun t : ℝ => Complex.exp (t • lam) * a v :=
    funext (h v)
  have ha := hasDerivAt_rotateEvaluation a v 0
  rw [hv] at ha
  have hL : HasDerivAt (fun t : ℝ => t • lam) lam 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const lam
  have hb := hL.cexp.mul_const (a v)
  simpa only [rotateSlots_zero, zero_smul, Complex.exp_zero, one_mul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] using ha.unique hb

/-- The total insertion weight is exactly the character of scalar circle rotation.
In the usual bidegree convention the character of type `(p,k-p)` is
`exp (t • (I * (2*p-k)))`: it has weight `+1` on holomorphic slots and
`-1` on antiholomorphic slots. -/
public theorem hodgeWeight_iff_rotationCharacter (a : Alt k E) (p : ℕ) :
    K a = weight k p • a ↔ ∀ (v : Fin k → E) (t : ℝ),
      a (rotateSlots v t) = Complex.exp (t • weight k p) * a v :=
  eigen_iff_rotationCharacter a (weight k p)

end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral

noncomputable section
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

private theorem isolateFactor_continuous (T : M →ₗ[ℂ] M) (hT : Continuous T) (n p r : ℕ) :
    Continuous (isolateFactor T n p r) := by
  let S : M →L[ℂ] M := ⟨T, hT⟩
  let Q := (weight n p - weight n r)⁻¹ •
    (S - weight n r • ContinuousLinearMap.id ℂ M)
  have he : (⇑(isolateFactor T n p r) : M → M) = Q := by
    funext x
    simp only [isolateFactor, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Q, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
    rfl
  rw [he]
  exact Q.continuous

private theorem isolateList_continuous (T : M →ₗ[ℂ] M) (hT : Continuous T) (n p : ℕ)
    (rs : List ℕ) : Continuous (isolateList T n p rs) := by
  induction rs with
  | nil => exact continuous_id
  | cons r rs ih =>
    change Continuous ((isolateFactor T n p r) ∘ (isolateList T n p rs))
    exact (isolateFactor_continuous T hT n p r).comp ih

private def boundedIsolateWeight (T : M →L[ℂ] M) (n p : ℕ) : M →L[ℂ] M where
  toLinearMap := isolateWeight T.toLinearMap n p
  cont := isolateList_continuous T.toLinearMap T.continuous n p _

end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge

open Spectral

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}

/-- Continuous projection onto the holomorphic-degree `p` weight. -/
public def boundedWeight (p : ℕ) : Alt k E →L[ℂ] Alt k E :=
  boundedIsolateWeight KCLM k p

/-- The continuous projection is the existing algebraic spectral projection. -/
public theorem boundedWeight_eq (p : ℕ) (a : Alt k E) :
    boundedWeight p a = isolateWeight K k p a := by
  unfold boundedWeight boundedIsolateWeight KCLM
  rfl

end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
