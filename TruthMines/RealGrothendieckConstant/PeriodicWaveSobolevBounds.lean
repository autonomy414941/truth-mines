import TruthMines.RealGrothendieckConstant.OuterSmoothedJetBounds

/-!
# Four-Stream Fubini Product Bounds and Smoothed Mixed-Energy Sobolev Assembly

Combines `PeriodicWaveMomentBounds` and `OuterSmoothedJetBounds` across four auxiliary Gaussian
streams via Fubini and `fdb4Nat_sound` to prove `norm_radialCircleDeriv_four_peng_inner_le`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-! ## Section 4: Four-Stream Fubini Product Bound, Sobolev Chain Assembly, and `fdb4Nat_sound` -/

/-- Four-coordinate tuple of `innerPeriodicWaveDeriv` degree lists, stored as first-order data
so kernel evaluation reduces without function closures. -/
abbrev QuadDegList : Type := List ℕ × List ℕ × List ℕ × List ℕ

def quadGet (q : QuadDegList) (i : Fin 4) : List ℕ :=
  match i.1 with
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

def quadSet (q : QuadDegList) (i : Fin 4) (dl : List ℕ) : QuadDegList :=
  match i.1 with
  | 0 => (dl, q.2.1, q.2.2.1, q.2.2.2)
  | 1 => (q.1, dl, q.2.2.1, q.2.2.2)
  | 2 => (q.1, q.2.1, dl, q.2.2.2)
  | _ => (q.1, q.2.1, q.2.2.1, dl)

lemma quadGet_quadSet_same (q : QuadDegList) (i : Fin 4) (dl : List ℕ) :
    quadGet (quadSet q i dl) i = dl := by
  fin_cases i <;> rfl

lemma quadGet_quadSet_ne (q : QuadDegList) {i j : Fin 4} (dl : List ℕ) (hij : j ≠ i) :
    quadGet (quadSet q i dl) j = quadGet q j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- Formal product-rule derivative of a single `degListProd` factor list. -/
def derivDegList : List ℕ → List (List ℕ)
  | [] => []
  | d :: ds => ((d + 1) :: ds) :: (derivDegList ds).map (fun r => d :: r)

private lemma list_mul_sum (c : ℝ) (L : List ℝ) :
    c * L.sum = (L.map (fun x => c * x)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

private lemma list_sum_mul (L : List ℝ) (c : ℝ) :
    L.sum * c = (L.map (fun x => x * c)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [add_mul, ih]

lemma hasDerivAt_degListProd (dl : List ℕ) (x : ℝ) :
    HasDerivAt (degListProd dl)
      (((derivDegList dl).map (fun dl' => degListProd dl' x)).sum) x := by
  induction dl with
  | nil =>
      change HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x
      exact hasDerivAt_const x (1 : ℝ)
  | cons d ds ih =>
      have hd : HasDerivAt (innerPeriodicWaveDeriv d) (innerPeriodicWaveDeriv (d + 1) x) x := by
        unfold innerPeriodicWaveDeriv
        exact hasDerivAt_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq d x
      have hfn : degListProd (d :: ds) = fun t => innerPeriodicWaveDeriv d t * degListProd ds t := by
        ext t; rfl
      rw [hfn]
      convert hd.mul ih using 1
      simp only [derivDegList, List.map_cons, List.sum_cons]
      rw [list_mul_sum]
      simp only [List.map_map]
      rfl

def degListSum : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + degListSum ds

private def checkDegListStepValid : Bool :=
  allValidDegLists.all (fun dl =>
    if degListSum dl ≤ 3 then
      degListValid (1 :: dl) &&
      (degListSum (1 :: dl) == degListSum dl + 1) &&
      (derivDegList dl).all (fun dl' =>
        degListValid dl' && (degListSum dl' == degListSum dl + 1))
    else true)

private lemma checkDegListStepValid_true : checkDegListStepValid = true := by
  decide +kernel

lemma degListStep_valid {dl : List ℕ} (hv : degListValid dl = true) (hsum : degListSum dl ≤ 3) :
    (degListValid (1 :: dl) = true ∧ degListSum (1 :: dl) = degListSum dl + 1) ∧
    ∀ dl' ∈ derivDegList dl, degListValid dl' = true ∧ degListSum dl' = degListSum dl + 1 := by
  have hall := checkDegListStepValid_true
  unfold checkDegListStepValid at hall
  rw [List.all_eq_true] at hall
  have hmem : dl ∈ allValidDegLists := List.contains_iff_mem.mp hv
  have hdl := hall dl hmem
  rw [ite_eq_left hsum] at hdl
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdl
  exact ⟨⟨hdl.1.1, hdl.1.2⟩, hdl.2⟩

/-- Evaluation of a single auxiliary-derivative monomial `(k, q)` at `ω = (w, x)`. -/
def auxSingleTermEval (r : ℝ) (p : ℕ) (t : ℕ × QuadDegList) (ω : ℝ × (Fin 4 → ℝ)) : ℝ :=
  outerSmoothedJet r p t.1 ω.1 (∑ j : Fin 4, innerPeriodicWave (ω.2 j)) *
    ∏ j : Fin 4, degListProd (quadGet t.2 j) (ω.2 j)

/-- Sum of `auxSingleTermEval` across a formal list of monomials. -/
def auxTermListEval (r : ℝ) (p : ℕ) (ts : List (ℕ × QuadDegList)) (ω : ℝ × (Fin 4 → ℝ)) : ℝ :=
  (ts.map (fun t => auxSingleTermEval r p t ω)).sum

lemma auxTermListEval_nil (r : ℝ) (p : ℕ) (ω : ℝ × (Fin 4 → ℝ)) :
    auxTermListEval r p [] ω = 0 := rfl

lemma auxTermListEval_cons (r : ℝ) (p : ℕ) (t : ℕ × QuadDegList) (ts : List (ℕ × QuadDegList))
    (ω : ℝ × (Fin 4 → ℝ)) :
    auxTermListEval r p (t :: ts) ω =
      auxSingleTermEval r p t ω + auxTermListEval r p ts ω := rfl

lemma auxTermListEval_append (r : ℝ) (p : ℕ) (ts₁ ts₂ : List (ℕ × QuadDegList))
    (ω : ℝ × (Fin 4 → ℝ)) :
    auxTermListEval r p (ts₁ ++ ts₂) ω =
      auxTermListEval r p ts₁ ω + auxTermListEval r p ts₂ ω := by
  unfold auxTermListEval
  rw [List.map_append, List.sum_append]

/-- One-step auxiliary partial differentiation of a single monomial along coordinate `i₀`. -/
def stepSingleTerm (i₀ : Fin 4) (t : ℕ × QuadDegList) : List (ℕ × QuadDegList) :=
  let dl := quadGet t.2 i₀
  (t.1 + 1, quadSet t.2 i₀ (1 :: dl)) ::
    (derivDegList dl).map (fun dl' => (t.1, quadSet t.2 i₀ dl'))

/-- One-step auxiliary partial differentiation of a list of monomials along `i₀`. -/
def stepTermList (i₀ : Fin 4) : List (ℕ × QuadDegList) → List (ℕ × QuadDegList)
  | [] => []
  | t :: ts => stepSingleTerm i₀ t ++ stepTermList i₀ ts

def initQuadTerms : List (ℕ × QuadDegList) :=
  [(0, ([], [], [], []))]

/-- Left-to-right sequential differentiation matching `HasAuxDerivChain`. -/
def auxTermsChain : ∀ {s : ℕ}, (Fin s → Fin 4) → List (ℕ × QuadDegList) → List (ℕ × QuadDegList)
  | 0, _, ts => ts
  | _ + 1, ι, ts => auxTermsChain (Fin.tail ι) (stepTermList (ι 0) ts)

def quadSum (q : QuadDegList) : ℕ :=
  degListSum q.1 + degListSum q.2.1 + degListSum q.2.2.1 + degListSum q.2.2.2

lemma quadSum_eq_finset_sum (q : QuadDegList) :
    quadSum q = ∑ j : Fin 4, degListSum (quadGet q j) := by
  rw [Fin.sum_univ_four]
  change quadSum q = degListSum q.1 + degListSum q.2.1 + degListSum q.2.2.1 + degListSum q.2.2.2
  rfl

def validQuadTerm (m : ℕ) (t : ℕ × QuadDegList) : Prop :=
  t.1 ≤ m ∧ quadSum t.2 = m ∧ ∀ j : Fin 4, degListValid (quadGet t.2 j) = true

lemma stepSingleTerm_valid {m : ℕ} (hm : m ≤ 3) {t : ℕ × QuadDegList}
    (hv : validQuadTerm m t) (i₀ : Fin 4) :
    ∀ t' ∈ stepSingleTerm i₀ t, validQuadTerm (m + 1) t' := by
  rcases hv with ⟨hk, hqsum, hval⟩
  have hdl_le : degListSum (quadGet t.2 i₀) ≤ 3 := by
    have h1 : degListSum (quadGet t.2 i₀) ≤ ∑ j : Fin 4, degListSum (quadGet t.2 j) :=
      Finset.single_le_sum (f := fun j : Fin 4 => degListSum (quadGet t.2 j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    rw [← quadSum_eq_finset_sum] at h1
    omega
  rcases degListStep_valid (hval i₀) hdl_le with ⟨⟨hv1, hs1⟩, hderiv⟩
  have hq_upd : ∀ (dl' : List ℕ), degListSum dl' = degListSum (quadGet t.2 i₀) + 1 →
      quadSum (quadSet t.2 i₀ dl') = m + 1 := by
    intro dl' hdl'
    rw [quadSum_eq_finset_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [quadGet_quadSet_same, hdl']
    have her : (∑ x ∈ Finset.univ.erase i₀, degListSum (quadGet (quadSet t.2 i₀ dl') x)) =
        ∑ x ∈ Finset.univ.erase i₀, degListSum (quadGet t.2 x) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [quadGet_quadSet_ne _ _ (Finset.ne_of_mem_erase hj)]
    rw [her]
    have horig : degListSum (quadGet t.2 i₀) +
        (∑ x ∈ Finset.univ.erase i₀, degListSum (quadGet t.2 x)) = m := by
      rw [Finset.add_sum_erase Finset.univ (fun j : Fin 4 => degListSum (quadGet t.2 j))
        (Finset.mem_univ i₀), ← quadSum_eq_finset_sum, hqsum]
    omega
  intro t' ht'
  unfold stepSingleTerm at ht'
  simp only [List.mem_cons, List.mem_map] at ht'
  rcases ht' with rfl | ⟨dl', hmem', rfl⟩
  · refine ⟨by omega, hq_upd _ hs1, fun j => ?_⟩
    by_cases hj : j = i₀
    · subst hj; rw [quadGet_quadSet_same]; exact hv1
    · rw [quadGet_quadSet_ne _ _ hj]; exact hval j
  · rcases hderiv dl' hmem' with ⟨hvd, hsd⟩
    refine ⟨by omega, hq_upd _ hsd, fun j => ?_⟩
    by_cases hj : j = i₀
    · subst hj; rw [quadGet_quadSet_same]; exact hvd
    · rw [quadGet_quadSet_ne _ _ hj]; exact hval j

lemma stepTermList_valid {m : ℕ} (hm : m ≤ 3) {ts : List (ℕ × QuadDegList)}
    (hv : ∀ t ∈ ts, validQuadTerm m t) (i₀ : Fin 4) :
    ∀ t' ∈ stepTermList i₀ ts, validQuadTerm (m + 1) t' := by
  induction ts with
  | nil => intro _ h; cases h
  | cons t ts ih =>
      intro t' ht'
      simp only [stepTermList, List.mem_append] at ht'
      rcases ht' with h1 | h2
      · exact stepSingleTerm_valid hm (hv t (List.mem_cons_self)) i₀ t' h1
      · exact ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) t' h2

lemma stepTermList_length_le {m : ℕ} (hm : m ≤ 3) {ts : List (ℕ × QuadDegList)}
    (hv : ∀ t ∈ ts, validQuadTerm m t) (i₀ : Fin 4) :
    (stepTermList i₀ ts).length ≤ 5 * ts.length := by
  have hlen_dl : ∀ dl : List ℕ, (derivDegList dl).length = dl.length := by
    intro dl; induction dl with
    | nil => rfl
    | cons d ds ih => simp [derivDegList, ih]
  have hlen_le_sum : ∀ dl : List ℕ, degListValid dl = true → dl.length ≤ degListSum dl := by
    have hchk : (allValidDegLists.all (fun dl => decide (dl.length ≤ degListSum dl))) = true := by
      decide +kernel
    rw [List.all_eq_true] at hchk
    intro dl hdl
    exact of_decide_eq_true (hchk dl (List.contains_iff_mem.mp hdl))
  induction ts with
  | nil => simp [stepTermList]
  | cons t ts ih =>
      simp only [stepTermList, List.length_append, List.length_cons]
      have ht := hv t (List.mem_cons_self)
      have h1 : (stepSingleTerm i₀ t).length ≤ 5 := by
        unfold stepSingleTerm
        simp only [List.length_cons, List.length_map, hlen_dl]
        have hl := hlen_le_sum (quadGet t.2 i₀) (ht.2.2 i₀)
        have hs : degListSum (quadGet t.2 i₀) ≤ m := by
          have := Finset.single_le_sum (f := fun j : Fin 4 => degListSum (quadGet t.2 j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          rw [← quadSum_eq_finset_sum, ht.2.1] at this
          exact this
        omega
      have h2 := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      omega

lemma hasDerivAt_auxSingleTermEval {r : ℝ} (hr1 : r < 1) (p : ℕ)
    (t : ℕ × QuadDegList) (ht : t.1 ≤ 3) (i₀ : Fin 4) (w : ℝ) (x : Fin 4 → ℝ) :
    HasDerivAt (fun u : ℝ => auxSingleTermEval r p t (w, Function.update x i₀ u))
      (auxTermListEval r p (stepSingleTerm i₀ t) (w, x)) (x i₀) := by
  let sRest : ℝ := ∑ j ∈ Finset.univ.erase i₀, innerPeriodicWave (x j)
  let pRest : ℝ := ∏ j ∈ Finset.univ.erase i₀, degListProd (quadGet t.2 j) (x j)
  have hsum_eq : ∀ u : ℝ,
      (∑ j : Fin 4, innerPeriodicWave (Function.update x i₀ u j)) =
        innerPeriodicWave u + sRest := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod_eq : ∀ u : ℝ,
      (∏ j : Fin 4, degListProd (quadGet t.2 j) (Function.update x i₀ u j)) =
        degListProd (quadGet t.2 i₀) u * pRest := by
    intro u
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfn : (fun u : ℝ => auxSingleTermEval r p t (w, Function.update x i₀ u)) =
      fun u : ℝ =>
        outerSmoothedJet r p t.1 w (innerPeriodicWave u + sRest) *
          (degListProd (quadGet t.2 i₀) u * pRest) := by
    ext u; unfold auxSingleTermEval; rw [hsum_eq, hprod_eq]
  rw [hfn]
  have hs_at : innerPeriodicWave (x i₀) + sRest = ∑ j : Fin 4, innerPeriodicWave (x j) := by
    have := hsum_eq (x i₀); rw [Function.update_eq_self] at this; exact this.symm
  have hd_inner : HasDerivAt (fun u : ℝ => innerPeriodicWave u + sRest)
      (innerPeriodicWaveDeriv 1 (x i₀)) (x i₀) := by
    unfold innerPeriodicWave innerPeriodicWaveDeriv
    simpa using (hasDerivAt_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0 (x i₀)).add_const sRest
  have hd_jet : HasDerivAt
      (fun u : ℝ => outerSmoothedJet r p t.1 w (innerPeriodicWave u + sRest))
      (outerSmoothedJet r p (t.1 + 1) w (∑ j : Fin 4, innerPeriodicWave (x j)) *
        innerPeriodicWaveDeriv 1 (x i₀)) (x i₀) := by
    have h1 := hasDerivAt_outerSmoothedJet hr1 p ht w (innerPeriodicWave (x i₀) + sRest)
    have hcomp := HasDerivAt.comp (x i₀) h1 hd_inner
    rw [hs_at] at hcomp
    exact hcomp
  have hd_prod : HasDerivAt (fun u : ℝ => degListProd (quadGet t.2 i₀) u * pRest)
      ((((derivDegList (quadGet t.2 i₀)).map (fun dl' => degListProd dl' (x i₀))).sum) * pRest)
      (x i₀) := by
    simpa using (hasDerivAt_degListProd (quadGet t.2 i₀) (x i₀)).mul_const pRest
  convert hd_jet.mul hd_prod using 1
  unfold stepSingleTerm auxTermListEval
  simp only [List.map_cons, List.sum_cons]
  have hhead : auxSingleTermEval r p (t.1 + 1, quadSet t.2 i₀ (1 :: quadGet t.2 i₀)) (w, x) =
      (outerSmoothedJet r p (t.1 + 1) w (∑ j : Fin 4, innerPeriodicWave (x j)) *
        innerPeriodicWaveDeriv 1 (x i₀)) * (degListProd (quadGet t.2 i₀) (x i₀) * pRest) := by
    unfold auxSingleTermEval
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), quadGet_quadSet_same]
    have her : (∏ j ∈ Finset.univ.erase i₀,
        degListProd (quadGet (quadSet t.2 i₀ (1 :: quadGet t.2 i₀)) j) (x j)) = pRest := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [quadGet_quadSet_ne _ _ (Finset.ne_of_mem_erase hj)]
    rw [her]; dsimp [degListProd]; ring
  have htail :
      ((List.map
          (fun dl' => auxSingleTermEval r p (t.1, quadSet t.2 i₀ dl') (w, x))
          (derivDegList (quadGet t.2 i₀))).sum) =
      outerSmoothedJet r p t.1 w (∑ j : Fin 4, innerPeriodicWave (x j)) *
        ((((derivDegList (quadGet t.2 i₀)).map (fun dl' => degListProd dl' (x i₀))).sum) * pRest) := by
    rw [list_sum_mul, list_mul_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun dl' _ => ?_
    unfold auxSingleTermEval
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), quadGet_quadSet_same]
    have her : (∏ j ∈ Finset.univ.erase i₀,
        degListProd (quadGet (quadSet t.2 i₀ dl') j) (x j)) = pRest := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [quadGet_quadSet_ne _ _ (Finset.ne_of_mem_erase hj)]
    rw [her]; dsimp [Function.comp]
  rw [List.map_map]
  change auxSingleTermEval r p (t.1 + 1, quadSet t.2 i₀ (1 :: quadGet t.2 i₀)) (w, x) +
      ((List.map (fun dl' => auxSingleTermEval r p (t.1, quadSet t.2 i₀ dl') (w, x))
        (derivDegList (quadGet t.2 i₀))).sum) = _
  rw [hhead, htail, hs_at]

lemma hasDerivAt_auxTermListEval {r : ℝ} (hr1 : r < 1) (p : ℕ)
    (ts : List (ℕ × QuadDegList)) (hts : ∀ t ∈ ts, t.1 ≤ 3)
    (i₀ : Fin 4) (w : ℝ) (x : Fin 4 → ℝ) :
    HasDerivAt (fun u : ℝ => auxTermListEval r p ts (w, Function.update x i₀ u))
      (auxTermListEval r p (stepTermList i₀ ts) (w, x)) (x i₀) := by
  induction ts with
  | nil =>
      simp only [stepTermList, auxTermListEval_nil]
      exact hasDerivAt_const (x i₀) (0 : ℝ)
  | cons t ts ih =>
      have hfn : (fun u : ℝ => auxTermListEval r p (t :: ts) (w, Function.update x i₀ u)) =
          fun u : ℝ => auxSingleTermEval r p t (w, Function.update x i₀ u) +
            auxTermListEval r p ts (w, Function.update x i₀ u) := by
        ext u; rfl
      rw [hfn, stepTermList, auxTermListEval_append]
      exact (hasDerivAt_auxSingleTermEval hr1 p t (hts t (List.mem_cons_self)) i₀ w x).add
        (ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)))

lemma measurable_auxSingleTermEval {r : ℝ} (hr1 : r < 1) (p : ℕ) (t : ℕ × QuadDegList)
    (hval : ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    Measurable (auxSingleTermEval r p t) := by
  unfold auxSingleTermEval
  have hjet : Measurable (fun ω : ℝ × (Fin 4 → ℝ) =>
      outerSmoothedJet r p t.1 ω.1 (∑ j : Fin 4, innerPeriodicWave (ω.2 j))) := by
    have hc := (continuous_outerSmoothedJet hr1 p t.1).measurable
    have harg : Measurable (fun ω : ℝ × (Fin 4 → ℝ) =>
        (ω.1, ∑ j : Fin 4, innerPeriodicWave (ω.2 j))) :=
      measurable_fst.prodMk
        (Finset.measurable_sum Finset.univ fun j _ =>
          (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd))
    exact hc.comp harg
  refine hjet.mul (Finset.measurable_prod Finset.univ fun j _ => ?_)
  exact (integral_degListProd_sq_le (hval j)).2.2.1.comp
    ((measurable_pi_apply j).comp measurable_snd)

lemma measurable_auxTermListEval {r : ℝ} (hr1 : r < 1) (p : ℕ) (ts : List (ℕ × QuadDegList))
    (hval : ∀ t ∈ ts, ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    Measurable (auxTermListEval r p ts) := by
  induction ts with
  | nil => change Measurable (fun _ => (0 : ℝ)); fun_prop
  | cons t ts ih =>
      have hfn : auxTermListEval r p (t :: ts) =
          fun ω => auxSingleTermEval r p t ω + auxTermListEval r p ts ω := by ext ω; rfl
      rw [hfn]
      exact (measurable_auxSingleTermEval hr1 p t (hval t (List.mem_cons_self))).add
        (ih (fun u hu => hval u (List.mem_cons_of_mem _ hu)))

/-- Uniform supremum bound across all valid single terms `(k ≤ 4, degListValid)` for fixed `r < 1, p`. -/
private lemma exists_uniform_singleTerm_bound {r : ℝ} (hr1 : r < 1) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℕ × QuadDegList),
      t.1 ≤ 4 → (∀ j : Fin 4, degListValid (quadGet t.2 j) = true) →
      ∀ ω, |auxSingleTermEval r p t ω| ≤ B := by
  rcases exists_bound_outerSmoothedJet hr1 p 0 with ⟨J0, hJ0, hbd0⟩
  rcases exists_bound_outerSmoothedJet hr1 p 1 with ⟨J1, hJ1, hbd1⟩
  rcases exists_bound_outerSmoothedJet hr1 p 2 with ⟨J2, hJ2, hbd2⟩
  rcases exists_bound_outerSmoothedJet hr1 p 3 with ⟨J3, hJ3, hbd3⟩
  rcases exists_bound_outerSmoothedJet hr1 p 4 with ⟨J4, hJ4, hbd4⟩
  let Jmax : ℝ := J0 + J1 + J2 + J3 + J4
  have hJ_nn : 0 ≤ Jmax := by dsimp [Jmax]; positivity
  have hJ_le : ∀ (k : ℕ), k ≤ 4 → ∀ w s, |outerSmoothedJet r p k w s| ≤ Jmax := by
    intro k hk w s
    dsimp [Jmax]
    interval_cases k
    · linarith [hbd0 w s]
    · linarith [hbd1 w s]
    · linarith [hbd2 w s]
    · linarith [hbd3 w s]
    · linarith [hbd4 w s]
  let D1 : ℝ := 1 + innerDerivBound 1 + innerDerivBound 2 + innerDerivBound 3 + innerDerivBound 4
  have hD1_ge : 1 ≤ D1 := by
    dsimp [D1]
    have h1 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 1 0)
    have h2 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 2 0)
    have h3 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 3 0)
    have h4 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 4 0)
    linarith
  have hdl_bd : ∀ (dl : List ℕ), degListValid dl = true → ∀ x, |degListProd dl x| ≤ D1 ^ 4 := by
    have hstep_d : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ x, |innerPeriodicWaveDeriv d x| ≤ D1 := by
      intro d hd1 hd4 x
      have h1 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 1 0)
      have h2 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 2 0)
      have h3 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 3 0)
      have h4 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 4 0)
      dsimp [D1]
      interval_cases d
      · linarith [abs_innerPeriodicWaveDeriv_le 1 x]
      · linarith [abs_innerPeriodicWaveDeriv_le 2 x]
      · linarith [abs_innerPeriodicWaveDeriv_le 3 x]
      · linarith [abs_innerPeriodicWaveDeriv_le 4 x]
    have hall : (allValidDegLists.all (fun dl =>
        decide (dl.length ≤ 4) && dl.all (fun d => decide (1 ≤ d ∧ d ≤ 4)))) = true := by
      decide +kernel
    rw [List.all_eq_true] at hall
    intro dl hv x
    have hprop := hall dl (List.contains_iff_mem.mp hv)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hprop
    rcases hprop with ⟨hlen, hmem⟩
    have hgen : ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d ∧ d ≤ 4) → |degListProd L x| ≤ D1 ^ L.length := by
      intro L hL
      induction L with
      | nil => simp [degListProd]
      | cons d ds ih =>
          simp only [degListProd, abs_mul, List.length_cons, pow_succ']
          rcases hL d (List.mem_cons_self) with ⟨hd1, hd4⟩
          exact mul_le_mul (hstep_d d hd1 hd4 x)
            (ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))) (abs_nonneg _) (by positivity)
    exact (hgen dl hmem).trans (pow_le_pow_right₀ hD1_ge hlen)
  refine ⟨Jmax * (D1 ^ 4) ^ 4, by positivity, fun t hk hval ω => ?_⟩
  unfold auxSingleTermEval
  rw [abs_mul]
  have habs_p : |∏ j : Fin 4, degListProd (quadGet t.2 j) (ω.2 j)| =
      ∏ j : Fin 4, |degListProd (quadGet t.2 j) (ω.2 j)| := by
    simp only [Fin.prod_univ_four, abs_mul]
  rw [habs_p]
  have hp_le : (∏ j : Fin 4, |degListProd (quadGet t.2 j) (ω.2 j)|) ≤ (D1 ^ 4) ^ 4 := by
    rw [Fin.prod_univ_four]
    have h0 := hdl_bd _ (hval 0) (ω.2 0)
    have h1 := hdl_bd _ (hval 1) (ω.2 1)
    have h2 := hdl_bd _ (hval 2) (ω.2 2)
    have h3 := hdl_bd _ (hval 3) (ω.2 3)
    have hm01 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    have hm012 := mul_le_mul hm01 h2 (abs_nonneg _) (by positivity)
    have hm0123 := mul_le_mul hm012 h3 (abs_nonneg _) (by positivity)
    have hpow4 : ∀ E : ℝ, E * E * E * E = E ^ 4 := fun E => by ring
    exact hm0123.trans (le_of_eq (hpow4 (D1 ^ 4)))
  exact mul_le_mul (hJ_le t.1 hk _ _) hp_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) hJ_nn

private lemma abs_auxTermListEval_le_of_single {r B : ℝ} (_hB : 0 ≤ B) {p : ℕ}
    (ts : List (ℕ × QuadDegList))
    (hpt : ∀ t ∈ ts, ∀ ω, |auxSingleTermEval r p t ω| ≤ B) (ω : ℝ × (Fin 4 → ℝ)) :
    |auxTermListEval r p ts ω| ≤ (ts.length : ℝ) * B := by
  induction ts with
  | nil => simp [auxTermListEval]
  | cons t ts ih =>
      simp only [auxTermListEval_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hpt t (List.mem_cons_self) ω
      have h2 := ih (fun u hu => hpt u (List.mem_cons_of_mem _ hu))
      have htri := abs_add_le (auxSingleTermEval r p t ω) (auxTermListEval r p ts ω)
      linarith

/-- Single-monomial `L²` energy integer cap (scaled by `tailScale = 2^30`). -/
def singleTermCapS (rn p : ℕ) (t : ℕ × QuadDegList) : ℕ :=
  let px := tailMulHi
    (tailMulHi (degListSqrtCapS t.2.1) (degListSqrtCapS t.2.2.1))
    (tailMulHi (degListSqrtCapS t.2.2.2.1) (degListSqrtCapS t.2.2.2.2))
  tailMulHi (outerPsiCapS rn p t.1) px

lemma integral_auxSingleTermEval_sq_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p : ℕ} {t : ℕ × QuadDegList} (hpk : p + t.1 ≤ 4)
    (hval : ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    (∫ ω, (auxSingleTermEval ((rn : ℝ) / 200) p t ω) ^ 2 ∂(multiStreamStdGaussian 4)) ≤
      ((singleTermCapS rn p t : ℝ) / (tailScale : ℝ)) ^ 2 := by
  let r : ℝ := (rn : ℝ) / 200
  have hr1 : r < 1 := by dsimp only [r]; rcases hrn with rfl | rfl <;> norm_num
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  rcases exists_uniform_singleTerm_bound hr1 p with ⟨B, hB, hbd_all⟩
  have hbd : ∀ ω, |(auxSingleTermEval r p t ω) ^ 2| ≤ B ^ 2 := fun ω => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd_all t (by omega) hval ω) 2
  have hmeas : Measurable (fun ω => (auxSingleTermEval r p t ω) ^ 2) :=
    (measurable_auxSingleTermEval hr1 p t hval).pow_const 2
  have hint : Integrable (fun ω => (auxSingleTermEval r p t ω) ^ 2) (multiStreamStdGaussian 4) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)
  unfold multiStreamStdGaussian at hint ⊢
  rw [MeasureTheory.integral_prod_symm _ hint]
  have hinner : ∀ x : Fin 4 → ℝ,
      (∫ w : ℝ, (auxSingleTermEval r p t (w, x)) ^ 2 ∂(gaussianReal 0 1)) ≤
        (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
          ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2 := by
    intro x
    have hrew : (fun w : ℝ => (auxSingleTermEval r p t (w, x)) ^ 2) =
        fun w : ℝ =>
          (outerSmoothedJet r p t.1 w (∑ j : Fin 4, innerPeriodicWave (x j))) ^ 2 *
            (∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2) := by
      ext w; unfold auxSingleTermEval; rw [mul_pow, Finset.prod_pow]
    rw [hrew, integral_mul_const, mul_comm]
    have hjet := integral_outerSmoothedJet_sq_le hrn hpk (∑ j : Fin 4, innerPeriodicWave (x j))
    dsimp only [r]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hjet (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have hint_rhs : Integrable
      (fun x : Fin 4 → ℝ =>
        (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
          ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2)
      (Measure.pi fun _ : Fin 4 => gaussianReal 0 1) := by
    have hprod_int : Integrable
        (fun x : Fin 4 → ℝ => ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2)
        (Measure.pi fun _ : Fin 4 => gaussianReal 0 1) :=
      Integrable.fintype_prod (f := fun j (u : ℝ) => (degListProd (quadGet t.2 j) u) ^ 2) fun j => by
        rcases (integral_degListProd_sq_le (hval j)).2.2 with ⟨hmj, Mj, hMj, hbdj⟩
        exact Integrable.of_bound (hmj.pow_const 2).aestronglyMeasurable (Mj ^ 2)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbdj u) 2)
    exact hprod_int.const_mul _
  have hle1 :
      (∫ x : Fin 4 → ℝ, (∫ w : ℝ, (auxSingleTermEval r p t (w, x)) ^ 2 ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin 4 => gaussianReal 0 1)) ≤
      ∫ x : Fin 4 → ℝ,
        ((((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
          ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2)
        ∂(Measure.pi fun _ : Fin 4 => gaussianReal 0 1) :=
    integral_mono hint.integral_prod_right hint_rhs hinner
  refine hle1.trans ?_
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (u : ℝ) => (degListProd (quadGet t.2 j) u) ^ 2)]
  have hj0 := (integral_degListProd_sq_le (hval 0)).1
  have hj1 := (integral_degListProd_sq_le (hval 1)).1
  have hj2 := (integral_degListProd_sq_le (hval 2)).1
  have hj3 := (integral_degListProd_sq_le (hval 3)).1
  simp only [Fin.prod_univ_four, quadGet] at hj0 hj1 hj2 hj3 ⊢
  have hp01 : ((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) *
      ((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ)) ≤
      (tailMulHi (degListSqrtCapS t.2.1) (degListSqrtCapS t.2.2.1) : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  have hp23 : ((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) *
      ((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)) ≤
      (tailMulHi (degListSqrtCapS t.2.2.2.1) (degListSqrtCapS t.2.2.2.2) : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  let px := tailMulHi
    (tailMulHi (degListSqrtCapS t.2.1) (degListSqrtCapS t.2.2.1))
    (tailMulHi (degListSqrtCapS t.2.2.2.1) (degListSqrtCapS t.2.2.2.2))
  have hpx : (((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) *
      ((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ))) *
      (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) *
        ((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ))) ≤
      (px : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) hp01 hp23
  have hprod_le :
      (∫ u : ℝ, (degListProd t.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
      (∫ u : ℝ, (degListProd t.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
      (∫ u : ℝ, (degListProd t.2.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
      (∫ u : ℝ, (degListProd t.2.2.2.2 u) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((px : ℝ) / (tailScale : ℝ)) ^ 2 := by
    have hnn : ∀ l : List ℕ, 0 ≤ ∫ u : ℝ, (degListProd l u) ^ 2 ∂(gaussianReal 0 1) :=
      fun _ => integral_nonneg fun _ => sq_nonneg _
    have h4 :
        (∫ u : ℝ, (degListProd t.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.2 u) ^ 2 ∂(gaussianReal 0 1)) ≤
        (((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)) ^ 2) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul hj0 hj1 (hnn _) (by positivity))
        hj2 (hnn _) (by positivity)) hj3 (hnn _) (by positivity)
    refine h4.trans ?_
    have halg :
        (((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)) ^ 2) =
        ((((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) *
          ((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ))) *
          (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) *
            ((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)))) ^ 2 := by ring
    rw [halg]
    exact pow_le_pow_left₀ (by positivity) hpx 2
  have hfin : ((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) * ((px : ℝ) / (tailScale : ℝ)) ≤
      (singleTermCapS rn p t : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  calc
    (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        ((∫ u : ℝ, (degListProd t.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.2 u) ^ 2 ∂(gaussianReal 0 1)))
        ≤ (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
            (((px : ℝ) / (tailScale : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) * ((px : ℝ) / (tailScale : ℝ))) ^ 2 := by
          ring
    _ ≤ ((singleTermCapS rn p t : ℝ) / (tailScale : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfin 2

lemma integral_auxTermListEval_sq_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p : ℕ} (ts : List (ℕ × QuadDegList))
    (hpk : ∀ t ∈ ts, p + t.1 ≤ 4)
    (hval : ∀ t ∈ ts, ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    (∫ ω, (auxTermListEval ((rn : ℝ) / 200) p ts ω) ^ 2 ∂(multiStreamStdGaussian 4)) ≤
      (((ts.map (singleTermCapS rn p)).sum : ℝ) / (tailScale : ℝ)) ^ 2 := by
  let r : ℝ := (rn : ℝ) / 200
  have hr1 : r < 1 := by dsimp only [r]; rcases hrn with rfl | rfl <;> norm_num
  rcases exists_uniform_singleTerm_bound hr1 p with ⟨B, hB, hbd_all⟩
  induction ts with
  | nil =>
      simp [auxTermListEval]
  | cons t ts ih =>
      have ht_mem : t ∈ t :: ts := List.mem_cons_self
      have hts_pk : ∀ u ∈ ts, p + u.1 ≤ 4 := fun u hu => hpk u (List.mem_cons_of_mem _ hu)
      have hts_val : ∀ u ∈ ts, ∀ j : Fin 4, degListValid (quadGet u.2 j) = true :=
        fun u hu => hval u (List.mem_cons_of_mem _ hu)
      let g : Fin 2 → (ℝ × (Fin 4 → ℝ)) → ℝ := ![
        auxSingleTermEval r p t,
        auxTermListEval r p ts]
      let b : Fin 2 → ℝ := ![
        (singleTermCapS rn p t : ℝ) / (tailScale : ℝ),
        ((ts.map (singleTermCapS rn p)).sum : ℝ) / (tailScale : ℝ)]
      let Mtot : ℝ := (ts.length + 1 : ℝ) * B + 1
      have hmink := integral_sum_sq_le_sq_sum_nonneg
        (μ := multiStreamStdGaussian 4) g b (M := Mtot)
        (fun i => by
          fin_cases i <;> dsimp [g]
          · exact measurable_auxSingleTermEval hr1 p t (hval t ht_mem)
          · exact measurable_auxTermListEval hr1 p ts hts_val)
        (fun i ω => by
          fin_cases i <;> dsimp [g, Mtot]
          · have h1 := hbd_all t (by have := hpk t ht_mem; omega) (hval t ht_mem) ω
            have h2 : 0 ≤ (ts.length : ℝ) * B := by positivity
            linarith
          · have h1 := abs_auxTermListEval_le_of_single hB ts
              (fun u hu => hbd_all u (by have := hts_pk u hu; omega) (hts_val u hu)) ω
            linarith)
        (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
        (fun i => by
          fin_cases i <;> dsimp [g, b]
          · exact integral_auxSingleTermEval_sq_le hrn (hpk t ht_mem) (hval t ht_mem)
          · exact ih hts_pk hts_val)
      have hfn : (fun ω => (auxTermListEval ((rn : ℝ) / 200) p (t :: ts) ω) ^ 2) =
          fun ω => (∑ i : Fin 2, g i ω) ^ 2 := by
        ext ω; simp [Fin.sum_univ_two, g, r, auxTermListEval_cons]
      have hbsum : (∑ i : Fin 2, b i) =
          (((t :: ts).map (singleTermCapS rn p)).sum : ℝ) / (tailScale : ℝ) := by
        simp [Fin.sum_univ_two, b, add_div]
      rw [hfn]; refine hmink.trans (le_of_eq ?_); rw [hbsum]

/-- First-order recursive `ℕ` accumulator over all `4^s` auxiliary tuples `ι : Fin s → Fin 4`. -/
def auxTupleCapSumS (rn p : ℕ) : ℕ → List (ℕ × QuadDegList) → ℕ
  | 0, ts =>
      let sb := (ts.map (singleTermCapS rn p)).sum
      tailMulHi sb sb
  | s + 1, ts =>
      auxTupleCapSumS rn p s (stepTermList 0 ts) +
      auxTupleCapSumS rn p s (stepTermList 1 ts) +
      auxTupleCapSumS rn p s (stepTermList 2 ts) +
      auxTupleCapSumS rn p s (stepTermList 3 ts)

lemma sum_auxTermsChain_energy_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p m s : ℕ} (hms : p + m + s ≤ 4) (ts : List (ℕ × QuadDegList))
    (hvt : ∀ t ∈ ts, validQuadTerm m t) :
    (∑ ι : Fin s → Fin 4,
      ∫ ω, (auxTermListEval ((rn : ℝ) / 200) p (auxTermsChain ι ts) ω) ^ 2
        ∂(multiStreamStdGaussian 4)) ≤
      (auxTupleCapSumS rn p s ts : ℝ) / (tailScale : ℝ) := by
  induction s generalizing m ts with
  | zero =>
      rw [Fintype.sum_subsingleton _ Fin.elim0]
      unfold auxTermsChain auxTupleCapSumS
      dsimp only []
      have hpm : p + m ≤ 4 := by omega
      have h1 := integral_auxTermListEval_sq_le hrn ts
        (fun t ht => (Nat.add_le_add_left (hvt t ht).1 p).trans hpm)
        (fun t ht => (hvt t ht).2.2)
      refine h1.trans ?_
      rw [sq]
      exact tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  | succ s ih =>
      have hsplit :
          (∑ ι : Fin (s + 1) → Fin 4,
            ∫ ω, (auxTermListEval ((rn : ℝ) / 200) p (auxTermsChain ι ts) ω) ^ 2
              ∂(multiStreamStdGaussian 4)) =
          ∑ i₀ : Fin 4, ∑ ι' : Fin s → Fin 4,
            ∫ ω, (auxTermListEval ((rn : ℝ) / 200) p
              (auxTermsChain ι' (stepTermList i₀ ts)) ω) ^ 2
              ∂(multiStreamStdGaussian 4) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Fin 4))]
        rw [Fintype.sum_prod_type]
        rfl
      rw [hsplit, Fin.sum_univ_four]
      unfold auxTupleCapSumS
      have hm3 : m ≤ 3 := by omega
      have h0 := ih (m := m + 1) (by omega) (stepTermList 0 ts) (stepTermList_valid hm3 hvt 0)
      have h1 := ih (m := m + 1) (by omega) (stepTermList 1 ts) (stepTermList_valid hm3 hvt 1)
      have h2 := ih (m := m + 1) (by omega) (stepTermList 2 ts) (stepTermList_valid hm3 hvt 2)
      have h3 := ih (m := m + 1) (by omega) (stepTermList 3 ts) (stepTermList_valid hm3 hvt 3)
      push_cast; rw [add_div, add_div, add_div]
      linarith

lemma hasPrimaryDerivChain_outerJet {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) (p : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {M : ℝ}, M₀ ≤ M →
      HasPrimaryDerivChain M p (smoothedShiftedSign doublyPeriodicShift r₀)
        (fun ω : ℝ × (Fin 4 → ℝ) =>
          (√r₀) ^ p * auxTermListEval r₀ p initQuadTerms ω) := by
  let g : ℕ → ℝ × (Fin 4 → ℝ) → ℝ := fun q ω =>
    (√r₀) ^ q * smoothedSign1DDeriv q r₀ (√r₀ * ω.1 + doublyPeriodicShift ω.2)
  have hmeas_g : ∀ q : ℕ, Measurable (g q) := fun q =>
    measurable_const.mul
      ((continuous_smoothedSign1DDeriv hr₀_lt q).measurable.comp
        ((measurable_fst.const_mul (√r₀)).add
          (measurable_doublyPeriodicShift.comp measurable_snd)))
  have hex_M : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ q ≤ n, ∀ ω, |g q ω| ≤ B := by
    intro n
    induction n with
    | zero =>
        rcases exists_bound_smoothedSign1DDeriv hr₀_lt 0 with ⟨B0, hB0, h0⟩
        refine ⟨B0, hB0, fun q hq ω => ?_⟩
        have hq0 : q = 0 := by omega
        subst hq0; dsimp [g]; rw [pow_zero, one_mul]; exact h0 _
    | succ n ih =>
        rcases ih with ⟨Bn, hBn, hbdn⟩
        rcases exists_bound_smoothedSign1DDeriv hr₀_lt (n + 1) with ⟨Bs, hBs, hbds⟩
        let B1 := Bn + (√r₀) ^ (n + 1) * Bs
        refine ⟨B1, by dsimp [B1]; positivity, fun q hq ω => ?_⟩
        by_cases hlt : q ≤ n
        · exact (hbdn q hlt ω).trans (le_add_of_nonneg_right (by positivity))
        · have hqe : q = n + 1 := by omega
          subst hqe
          dsimp [g, B1]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ (n + 1))]
          have := mul_le_mul_of_nonneg_left (hbds (√r₀ * ω.1 + doublyPeriodicShift ω.2))
            (by positivity : 0 ≤ (√r₀) ^ (n + 1))
          linarith
  rcases hex_M p with ⟨M₀, hM₀, hbd₀⟩
  refine ⟨M₀, hM₀, fun {M} hM => ?_⟩
  have hchain : ∀ (k : ℕ) (hk : k ≤ p),
      HasPrimaryDerivChain M k (g (p - k)) (g p) := by
    intro k hk
    induction k with
    | zero =>
        simp only [Nat.sub_zero]
        exact HasPrimaryDerivChain.zero (hmeas_g p)
          (fun ω => (hbd₀ p le_rfl ω).trans hM)
    | succ k ih =>
        have hsub : p - k = (p - (k + 1)) + 1 := by omega
        refine HasPrimaryDerivChain.succ
          (hmeas_g (p - (k + 1)))
          (fun ω => (hbd₀ _ (by omega) ω).trans hM)
          (hmeas_g (p - k))
          (fun ω => (hbd₀ _ (by omega) ω).trans hM)
          (fun w x => ?_)
          (ih (by omega))
        dsimp [g]
        rw [hsub]
        have hd1 := hasDerivAt_smoothedSign1DDeriv hr₀_lt (p - (k + 1))
          (√r₀ * w + doublyPeriodicShift x)
        have hd2 : HasDerivAt (fun t : ℝ => √r₀ * t + doublyPeriodicShift x) (√r₀) w := by
          simpa using ((hasDerivAt_id w).const_mul (√r₀)).add_const (doublyPeriodicShift x)
        have hcomp := (HasDerivAt.comp w hd1 hd2).const_mul ((√r₀) ^ (p - (k + 1)))
        convert hcomp using 1
        · rfl
        · rw [pow_succ]; ring
  have h0 : g (p - p) = smoothedShiftedSign doublyPeriodicShift r₀ := by
    ext ω; simp [g, smoothedShiftedSign]; rfl
  have hp_end : g p = fun ω : ℝ × (Fin 4 → ℝ) =>
      (√r₀) ^ p * auxTermListEval r₀ p initQuadTerms ω := by
    ext ω
    simp only [g, doublyPeriodicShift, initQuadTerms, auxTermListEval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, auxSingleTermEval, outerSmoothedJet,
      Fin.prod_univ_four]
    change (√r₀) ^ p * smoothedSign1DDeriv p r₀ (√r₀ * ω.1 + outerPeriodicShift (∑ i : Fin 4, innerPeriodicWave (ω.2 i))) =
      (√r₀) ^ p * (smoothedSign1DDeriv p r₀ (√r₀ * ω.1 + outerPeriodicShift (∑ i : Fin 4, innerPeriodicWave (ω.2 i))) *
        (1 * 1 * 1 * 1))
    ring
  have hres := hchain p le_rfl
  rw [h0, hp_end] at hres
  exact hres

lemma hasAuxDerivChain_outerJet {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (p : ℕ) {s : ℕ} (hs : s ≤ 4) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ {M : ℝ}, M₁ ≤ M → ∀ ι : Fin s → Fin 4,
      HasAuxDerivChain M
        (fun ω : ℝ × (Fin 4 → ℝ) => (√r₀) ^ p * auxTermListEval r₀ p initQuadTerms ω)
        ι
        (fun ω : ℝ × (Fin 4 → ℝ) =>
          (√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) := by
  rcases exists_uniform_singleTerm_bound hr₀_lt p with ⟨B, hB, hbd_single⟩
  let M₁ : ℝ := (√r₀) ^ p * (625 * B)
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  refine ⟨M₁, hM₁_nn, fun {M} hM => ?_⟩
  have hgen : ∀ (q m : ℕ) (hqm : m + q ≤ 4) (ts : List (ℕ × QuadDegList))
      (hvt : ∀ t ∈ ts, validQuadTerm m t)
      (hlen : ts.length ≤ 5 ^ m)
      (ι : Fin q → Fin 4),
      HasAuxDerivChain M
        (fun ω => (√r₀) ^ p * auxTermListEval r₀ p ts ω)
        ι
        (fun ω => (√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι ts) ω) := by
    intro q
    induction q with
    | zero =>
        intro m hqm ts hvt hlen ι
        have hι : ι = Fin.elim0 := Subsingleton.elim ι Fin.elim0
        subst hι
        unfold auxTermsChain
        refine HasAuxDerivChain.nil
          (measurable_const.mul (measurable_auxTermListEval hr₀_lt p ts (fun t ht => (hvt t ht).2.2)))
          (fun ω => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ p)]
        have h1 := abs_auxTermListEval_le_of_single hB ts
          (fun t ht => hbd_single t (by have := (hvt t ht).1; omega) (hvt t ht).2.2) ω
        have hl625 : (ts.length : ℝ) ≤ 625 := by
          have : ts.length ≤ 625 := hlen.trans (by
            have hm4 : m ≤ 4 := by omega
            interval_cases m <;> decide)
          exact Nat.cast_le.mpr this
        have h2 : (√r₀) ^ p * |auxTermListEval r₀ p ts ω| ≤ M₁ := by
          dsimp [M₁]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_right hl625 hB)
        exact h2.trans hM
    | succ q ih =>
        intro m hqm ts hvt hlen ι
        have hm3 : m ≤ 3 := by omega
        let i₀ := ι 0
        let ι' := Fin.tail ι
        let ts₁ := stepTermList i₀ ts
        have hvt₁ : ∀ t ∈ ts₁, validQuadTerm (m + 1) t := stepTermList_valid hm3 hvt i₀
        have hlen₁ : ts₁.length ≤ 5 ^ (m + 1) := by
          have hstep := stepTermList_length_le hm3 hvt i₀
          rw [pow_succ']
          exact hstep.trans (Nat.mul_le_mul_left 5 hlen)
        have hbd_ts : ∀ ω, |(√r₀) ^ p * auxTermListEval r₀ p ts ω| ≤ M := by
          intro ω
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ p)]
          have h1 := abs_auxTermListEval_le_of_single hB ts
            (fun t ht => hbd_single t (by have := (hvt t ht).1; omega) (hvt t ht).2.2) ω
          have hl625 : (ts.length : ℝ) ≤ 625 := by
            have : ts.length ≤ 625 := hlen.trans (by interval_cases m <;> decide)
            exact Nat.cast_le.mpr this
          exact ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hl625 hB))
            (by positivity)).trans hM)
        have hbd_ts₁ : ∀ ω, |(√r₀) ^ p * auxTermListEval r₀ p ts₁ ω| ≤ M := by
          intro ω
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ p)]
          have h1 := abs_auxTermListEval_le_of_single hB ts₁
            (fun t ht => hbd_single t (by have := (hvt₁ t ht).1; omega) (hvt₁ t ht).2.2) ω
          have hl625 : (ts₁.length : ℝ) ≤ 625 := by
            have : ts₁.length ≤ 625 := hlen₁.trans (by interval_cases m <;> decide)
            exact Nat.cast_le.mpr this
          exact ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hl625 hB))
            (by positivity)).trans hM)
        have hcons := HasAuxDerivChain.cons i₀ ι'
          (measurable_const.mul (measurable_auxTermListEval hr₀_lt p ts (fun t ht => (hvt t ht).2.2)))
          hbd_ts
          (measurable_const.mul (measurable_auxTermListEval hr₀_lt p ts₁ (fun t ht => (hvt₁ t ht).2.2)))
          hbd_ts₁
          (fun w x => (hasDerivAt_auxTermListEval hr₀_lt p ts
            (fun t ht => (hvt t ht).1.trans hm3) i₀ w x).const_mul ((√r₀) ^ p))
          (ih (m + 1) (by omega) ts₁ hvt₁ hlen₁ ι')
        have hι_eq : Fin.cons i₀ ι' = ι := Fin.cons_self_tail ι
        rw [hι_eq] at hcons
        exact hcons
  intro ι
  refine hgen s 0 (by omega) initQuadTerms ?_ (by simp [initQuadTerms]) ι
  intro t ht
  simp only [initQuadTerms, List.mem_singleton] at ht
  subst ht
  refine ⟨le_rfl, rfl, fun j => ?_⟩
  fin_cases j <;> decide

def mehlerPartialInnerCapS (rn p s : ℕ) : ℕ :=
  tailMulHi piDivTwoHiS (auxTupleCapSumS rn p s initQuadTerms)

theorem norm_complexMehlerPartial_doublyPeriodic_le
    {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p s : ℕ} (hps : p + s ≤ 4)
    {a b : ℂ} (ha : ‖a‖ ≤ (rn : ℝ) / 200) (hb : ‖b‖ ≤ 1) :
    ‖complexMehlerPartial doublyPeriodicShift p s a b‖ ≤
      (mehlerPartialInnerCapS rn p s : ℝ) / (tailScale : ℝ) := by
  let r₀ : ℝ := (rn : ℝ) / 200
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; rcases hrn with rfl | rfl <;> norm_num
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; rcases hrn with rfl | rfl <;> norm_num
  rcases hasPrimaryDerivChain_outerJet hr₀_pos hr₀_lt p with ⟨M₀, hM₀, hpChain⟩
  rcases hasAuxDerivChain_outerJet hr₀_pos hr₀_lt p (s := s) (by omega) with ⟨M₁, hM₁, hsChain⟩
  let M : ℝ := max M₀ M₁
  have hsob := norm_complexMehlerPartial_le_smoothedSobolev
    measurable_doublyPeriodicShift p s hr₀_pos hr₀_lt
    (hpChain (le_max_left M₀ M₁))
    (hsChain (le_max_right M₀ M₁))
    ha hb
  have hcancel :
      (π / 2) * (r₀⁻¹ ^ p) *
        (∑ ι : Fin s → Fin 4,
          ∫ ω, ((√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4)) =
      (π / 2) *
        (∑ ι : Fin s → Fin 4,
          ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4)) := by
    have hpt : ∀ ι : Fin s → Fin 4,
        (∫ ω, ((√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
          ∂(multiStreamStdGaussian 4)) =
        r₀ ^ p *
          (∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4)) := by
      intro ι
      have hrew : (fun ω => ((√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2) =
          fun ω => r₀ ^ p * (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2 := by
        ext ω
        rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt (le_of_lt hr₀_pos)]
      rw [hrew, integral_const_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    have hrinv : (r₀⁻¹ ^ p) * (r₀ ^ p) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hr₀_pos), one_pow]
    calc
      (π / 2) * (r₀⁻¹ ^ p) * (r₀ ^ p * ∑ ι : Fin s → Fin 4,
          ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4))
          = (π / 2) * ((r₀⁻¹ ^ p) * (r₀ ^ p)) * ∑ ι : Fin s → Fin 4,
              ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
                ∂(multiStreamStdGaussian 4) := by ring
      _ = (π / 2) * ∑ ι : Fin s → Fin 4,
            ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
              ∂(multiStreamStdGaussian 4) := by rw [hrinv, mul_one]
  rw [hcancel] at hsob
  refine hsob.trans ?_
  have hsum := sum_auxTermsChain_energy_le hrn (m := 0) (by omega) initQuadTerms (by
    intro t ht; simp only [initQuadTerms, List.mem_singleton] at ht; subst ht
    refine ⟨le_rfl, rfl, fun j => ?_⟩; fin_cases j <;> decide)
  have hnn_sum : 0 ≤ ∑ ι : Fin s → Fin 4,
      ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
        ∂(multiStreamStdGaussian 4) :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact tailMulHi_sound (by positivity) hnn_sum pi_div_two_le_S hsum

lemma eulerPolyDerivBound_peng_le_S :
    eulerPolyDerivBound pengPreprocessorPoly 1 ≤ (eulerA1S : ℝ) / (tailScale : ℝ) ∧
    eulerPolyDerivBound pengPreprocessorPoly 2 ≤ (eulerA2S : ℝ) / (tailScale : ℝ) ∧
    eulerPolyDerivBound pengPreprocessorPoly 3 ≤ (eulerA3S : ℝ) / (tailScale : ℝ) ∧
    eulerPolyDerivBound pengPreprocessorPoly 4 ≤ (eulerA4S : ℝ) / (tailScale : ℝ) := by
  rcases eulerPolyDerivBound_peng_le with ⟨h1, h2, h3, h4⟩
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩
  · unfold eulerA1S tailScale; norm_num
  · unfold eulerA2S tailScale; norm_num
  · unfold eulerA3S tailScale; norm_num
  · unfold eulerA4S tailScale; norm_num

lemma fdb4Nat_sound
    {m10 m01 m20 m11 m02 m30 m21 m12 m03 m40 m31 m22 m13 m04 : ℕ}
    {M : ℕ → ℕ → ℝ}
    (h10 : M 1 0 ≤ (m10 : ℝ) / (tailScale : ℝ))
    (h01 : M 0 1 ≤ (m01 : ℝ) / (tailScale : ℝ))
    (h20 : M 2 0 ≤ (m20 : ℝ) / (tailScale : ℝ))
    (h11 : M 1 1 ≤ (m11 : ℝ) / (tailScale : ℝ))
    (h02 : M 0 2 ≤ (m02 : ℝ) / (tailScale : ℝ))
    (h30 : M 3 0 ≤ (m30 : ℝ) / (tailScale : ℝ))
    (h21 : M 2 1 ≤ (m21 : ℝ) / (tailScale : ℝ))
    (h12 : M 1 2 ≤ (m12 : ℝ) / (tailScale : ℝ))
    (h03 : M 0 3 ≤ (m03 : ℝ) / (tailScale : ℝ))
    (h40 : M 4 0 ≤ (m40 : ℝ) / (tailScale : ℝ))
    (h31 : M 3 1 ≤ (m31 : ℝ) / (tailScale : ℝ))
    (h22 : M 2 2 ≤ (m22 : ℝ) / (tailScale : ℝ))
    (h13 : M 1 3 ≤ (m13 : ℝ) / (tailScale : ℝ))
    (h04 : M 0 4 ≤ (m04 : ℝ) / (tailScale : ℝ))
    (hnn : ∀ p s, 1 ≤ p + s → p + s ≤ 4 → 0 ≤ M p s) :
    mehlerFourthDerivMajorant
      (eulerPolyDerivBound pengPreprocessorPoly 1)
      (eulerPolyDerivBound pengPreprocessorPoly 2)
      (eulerPolyDerivBound pengPreprocessorPoly 3)
      (eulerPolyDerivBound pengPreprocessorPoly 4) M ≤
      (fdb4Nat m10 m01 m20 m11 m02 m30 m21 m12 m03 m40 m31 m22 m13 m04 : ℝ) /
        (tailScale : ℝ) := by
  rcases eulerPolyDerivBound_peng_le_S with ⟨ha1, ha2, ha3, ha4⟩
  have ha1_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 1
  have ha2_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 2
  have ha3_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 3
  have ha4_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 4
  let A1 := eulerPolyDerivBound pengPreprocessorPoly 1
  let A2 := eulerPolyDerivBound pengPreprocessorPoly 2
  let A3 := eulerPolyDerivBound pengPreprocessorPoly 3
  let A4 := eulerPolyDerivBound pengPreprocessorPoly 4
  let c20 := 4 * tailMulHi eulerA1S eulerA3S + 3 * tailMulHi eulerA2S eulerA2S
  let c11 := 4 * eulerA3S + 6 * eulerA2S + 4 * eulerA1S
  let a1_2 := tailMulHi eulerA1S eulerA1S
  let a1_3 := tailMulHi a1_2 eulerA1S
  let a1_4 := tailMulHi a1_2 a1_2
  let c30 := 6 * tailMulHi a1_2 eulerA2S
  let c21 := 12 * tailMulHi eulerA1S eulerA2S + 6 * a1_2
  let c12 := 6 * eulerA2S + 12 * eulerA1S
  have ha1_2 : A1 ^ 2 ≤ (a1_2 : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound ha1_nn ha1_nn ha1 ha1
  have ha1_3 : A1 ^ 3 ≤ (a1_3 : ℝ) / (tailScale : ℝ) := by
    rw [show A1 ^ 3 = A1 ^ 2 * A1 by ring]
    exact tailMulHi_sound (by positivity) ha1_nn ha1_2 ha1
  have ha1_4 : A1 ^ 4 ≤ (a1_4 : ℝ) / (tailScale : ℝ) := by
    rw [show A1 ^ 4 = A1 ^ 2 * A1 ^ 2 by ring]
    exact tailMulHi_sound (by positivity) (by positivity) ha1_2 ha1_2
  have hc20 : 4 * A1 * A3 + 3 * A2 ^ 2 ≤ (c20 : ℝ) / (tailScale : ℝ) := by
    have h1 := tailMulHi_sound ha1_nn ha3_nn ha1 ha3
    have h2 : A2 ^ 2 ≤ (tailMulHi eulerA2S eulerA2S : ℝ) / (tailScale : ℝ) := by
      rw [sq]; exact tailMulHi_sound ha2_nn ha2_nn ha2 ha2
    dsimp only [c20]; push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  have hc11 : 4 * A3 + 6 * A2 + 4 * A1 ≤ (c11 : ℝ) / (tailScale : ℝ) := by
    dsimp only [c11]; push_cast
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    linarith
  have hc30 : 6 * A1 ^ 2 * A2 ≤ (c30 : ℝ) / (tailScale : ℝ) := by
    have h1 := tailMulHi_sound (by positivity) ha2_nn ha1_2 ha2
    dsimp only [c30]; push_cast; rw [mul_div_assoc]; linarith
  have hc21 : 12 * A1 * A2 + 6 * A1 ^ 2 ≤ (c21 : ℝ) / (tailScale : ℝ) := by
    have h1 := tailMulHi_sound ha1_nn ha2_nn ha1 ha2
    dsimp only [c21]; push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
  have hc12 : 6 * A2 + 12 * A1 ≤ (c12 : ℝ) / (tailScale : ℝ) := by
    dsimp only [c12]; push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
  have t10 := tailMulHi_sound ha4_nn (hnn 1 0 (by decide) (by decide)) ha4 h10
  have t20 := tailMulHi_sound (by positivity) (hnn 2 0 (by decide) (by decide)) hc20 h20
  have t11 := tailMulHi_sound (by positivity) (hnn 1 1 (by decide) (by decide)) hc11 h11
  have t30 := tailMulHi_sound (by positivity) (hnn 3 0 (by decide) (by decide)) hc30 h30
  have t21 := tailMulHi_sound (by positivity) (hnn 2 1 (by decide) (by decide)) hc21 h21
  have t12 := tailMulHi_sound (by positivity) (hnn 1 2 (by decide) (by decide)) hc12 h12
  have t40 := tailMulHi_sound (by positivity) (hnn 4 0 (by decide) (by decide)) ha1_4 h40
  have t31 := tailMulHi_sound (by positivity) (hnn 3 1 (by decide) (by decide)) ha1_3 h31
  have t22 := tailMulHi_sound (by positivity) (hnn 2 2 (by decide) (by decide)) ha1_2 h22
  have t13 := tailMulHi_sound ha1_nn (hnn 1 3 (by decide) (by decide)) ha1 h13
  unfold mehlerFourthDerivMajorant fdb4Nat
  dsimp only []
  push_cast
  simp only [add_div, mul_div_assoc]
  linarith

private def checkInnerFdb4Caps : Bool :=
  (fdb4Nat
    (mehlerPartialInnerCapS 164 1 0) (mehlerPartialInnerCapS 164 0 1)
    (mehlerPartialInnerCapS 164 2 0) (mehlerPartialInnerCapS 164 1 1) (mehlerPartialInnerCapS 164 0 2)
    (mehlerPartialInnerCapS 164 3 0) (mehlerPartialInnerCapS 164 2 1) (mehlerPartialInnerCapS 164 1 2)
    (mehlerPartialInnerCapS 164 0 3)
    (mehlerPartialInnerCapS 164 4 0) (mehlerPartialInnerCapS 164 3 1) (mehlerPartialInnerCapS 164 2 2)
    (mehlerPartialInnerCapS 164 1 3) (mehlerPartialInnerCapS 164 0 4) ≤ innerFdb4CapS 164) &&
  (fdb4Nat
    (mehlerPartialInnerCapS 174 1 0) (mehlerPartialInnerCapS 174 0 1)
    (mehlerPartialInnerCapS 174 2 0) (mehlerPartialInnerCapS 174 1 1) (mehlerPartialInnerCapS 174 0 2)
    (mehlerPartialInnerCapS 174 3 0) (mehlerPartialInnerCapS 174 2 1) (mehlerPartialInnerCapS 174 1 2)
    (mehlerPartialInnerCapS 174 0 3)
    (mehlerPartialInnerCapS 174 4 0) (mehlerPartialInnerCapS 174 3 1) (mehlerPartialInnerCapS 174 2 2)
    (mehlerPartialInnerCapS 174 1 3) (mehlerPartialInnerCapS 174 0 4) ≤ innerFdb4CapS 174)

private lemma checkInnerFdb4Caps_true : checkInnerFdb4Caps = true := by
  decide +kernel

theorem norm_radialCircleDeriv_four_peng_inner_le
    {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (ha : ‖evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)‖ ≤ (rn : ℝ) / 200) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r θ‖ ≤
      (innerFdb4CapS rn : ℝ) / (tailScale : ℝ) := by
  let a : ℂ := evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)
  let b : ℂ := -((r : ℂ) * circleExp θ)
  have hb : ‖b‖ ≤ 1 := by
    dsimp [b]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      norm_circleExp, mul_one]
    exact le_of_lt hr1
  let M : ℕ → ℕ → ℝ := fun p s => ‖complexMehlerPartial doublyPeriodicShift p s a b‖
  have hch := norm_radialCircleDeriv_four_mehler_le
    measurable_doublyPeriodicShift
    pengPreprocessorPoly_coeff_zero
    polyL1Norm_pengPreprocessorPoly_le_one
    hr0 hr1 θ
    le_rfl le_rfl le_rfl le_rfl
    (M := M) (fun _ _ _ _ => le_rfl)
  refine hch.trans ?_
  have hmp : ∀ p s, p + s ≤ 4 → M p s ≤ (mehlerPartialInnerCapS rn p s : ℝ) / (tailScale : ℝ) :=
    fun p s hps => norm_complexMehlerPartial_doublyPeriodic_le hrn hps ha hb
  have hf := fdb4Nat_sound
    (hmp 1 0 (by decide)) (hmp 0 1 (by decide))
    (hmp 2 0 (by decide)) (hmp 1 1 (by decide)) (hmp 0 2 (by decide))
    (hmp 3 0 (by decide)) (hmp 2 1 (by decide)) (hmp 1 2 (by decide)) (hmp 0 3 (by decide))
    (hmp 4 0 (by decide)) (hmp 3 1 (by decide)) (hmp 2 2 (by decide)) (hmp 1 3 (by decide))
    (hmp 0 4 (by decide))
    (fun _ _ _ _ => norm_nonneg _)
  refine hf.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (le_of_lt tailScale_real_pos))
  have hcaps := checkInnerFdb4Caps_true
  unfold checkInnerFdb4Caps at hcaps
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcaps
  rcases hrn with rfl | rfl
  · exact hcaps.1
  · exact hcaps.2

end

end TruthMines.RealGrothendieckConstant
