module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNormalization
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepIndependenceFour
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Positivity

/-!
# Pass from an ordinary counterexample to the regular integer-weighted model

Choose a smallest feasible support of a probability distribution over the
vertices. On that induced graph every feasible distribution is positive, so
finite rational boundary steps make all row masses equal and rows distinct.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Normalization

variable {V : Type*} [Fintype V] [DecidableEq V]

def onSet (R : V → Finset V) (r : ℚ) (S : Finset V) : Prop :=
  ∃ p : V → ℚ, (∀ i, 0≤p i) ∧ (∑ i, p i)=1 ∧ (∀ i∉S, p i=0) ∧
    ∀ i∈S, r≤∑ j∈R i,p j

def restrictSet (S T : Finset V) : Finset S := Finset.univ.filter fun j : S => j.val∈T

def restrictRows (R : V → Finset V) (S : Finset V) (i : S) : Finset S := restrictSet S (R i.val)

private theorem sum_restrict (S T : Finset V) (p : V → ℚ) (outside : ∀ i∉S,p i=0) :
    (∑ i∈restrictSet S T, p i.val) = ∑ i∈T,p i := by
  classical
  calc
    _ = ∑ i : S, if i.val∈T then p i.val else 0 := by simp [restrictSet,Finset.sum_filter]
    _ = ∑ i∈S, if i∈T then p i else 0 := Finset.sum_attach S (fun i => if i∈T then p i else 0)
    _ = ∑ i : V, if i∈T then p i else 0 := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      simp [outside j hj]
    _ = _ := by rw [←Finset.sum_filter]; simp

/-- Any feasible rational system restricts to an actual nonempty induced
subsystem with positive weights, equal row sums, and pairwise distinct rows. -/
theorem smallest_regular_system (R : V → Finset V) {r : ℚ} (start : Model R r) :
    ∃ S : Finset V, S.Nonempty ∧ ∃ X : Model (restrictRows R S) r,
      (∀ i, 0<X.p i) ∧ (∀ i, (∑ j∈restrictRows R S i, X.p j)=X.value) ∧
      Function.Injective (restrictRows R S) := by
  classical
  have first : onSet R r Finset.univ := ⟨start.p,start.nonneg,start.normalized,by simp,
    fun i _ => start.threshold.trans (start.rows i)⟩
  have ex : ∃ n : ℕ, ∃ S : Finset V, onSet R r S ∧ S.card=n := ⟨_,_,first,rfl⟩
  obtain ⟨S,hS,n⟩ := Nat.find_spec ex
  have mincard {T : Finset V} (hT : onSet R r T) : S.card≤T.card :=
    n.trans_le (Nat.find_min' ex ⟨T,hT,rfl⟩)
  obtain ⟨p,nonneg,one,outside,lower⟩ := hS
  have ne : S.Nonempty := by
    by_contra! emp
    have zero : p=0 := funext (fun i => outside i (by simpa [emp]))
    simp [zero] at one
  have inst : Nonempty S := by obtain ⟨v,hv⟩ := ne; exact ⟨⟨v,hv⟩⟩
  have univ_restrict : restrictSet S Finset.univ = Finset.univ := by ext; simp [restrictSet]
  let init : Model (restrictRows R S) r := {
    p := fun i => p i.val
    value := r
    nonneg := fun i => nonneg i.val
    normalized := by simpa [univ_restrict,one] using sum_restrict S Finset.univ p outside
    threshold := le_rfl
    rows := by
      intro i
      change r ≤ ∑ j∈restrictSet S (R i.val),p j.val
      rw [sum_restrict S _ p outside]
      exact lower _ i.property }
  have interior (Y : Model (restrictRows R S) r) (a : S) : 0<Y.p a := by
    by_contra! low
    have az := le_antisymm low (Y.nonneg a)
    let Q := fun v : V => if h : v∈S then Y.p ⟨v,h⟩ else 0
    have qout (i : V) (h : i∉S) : Q i=0 := by simp [Q,h]
    have qin (i : S) : Q i.val=Y.p i := by simp [Q,i.property]
    have mass (T : Finset V) : (∑ j∈T,Q j) = ∑ i∈restrictSet S T, Y.p i := by
      rw [←sum_restrict S T Q qout]
      apply Finset.sum_congr rfl
      exact fun i _ => qin i
    have smaller : onSet R r (S.erase a.val) := by
      refine ⟨Q,?_,?_,?_,?_⟩
      · intro i
        by_cases h : i∈S
        · simpa [Q,h] using Y.nonneg ⟨i,h⟩
        · simp [Q,h]
      · rw [mass,univ_restrict]; exact Y.normalized
      · intro i hi
        by_cases ha : i=a.val
        · subst i
          exact (qin a).trans az
        · exact qout i (fun mem => hi (Finset.mem_erase.mpr ⟨ha,mem⟩))
      · intro i hi
        let j : S := ⟨i,(Finset.mem_erase.mp hi).2⟩
        rw [mass]
        exact Y.threshold.trans (Y.rows j)
    exact (not_lt_of_ge (mincard smaller)) (Finset.card_erase_lt_of_mem a.property)
  obtain ⟨X,reg,inj⟩ := Model.rational_regularization init interior
  exact ⟨S,ne,X,interior X,reg,inj⟩

private theorem nat_num_mul_den (q : ℚ) (qpos : 0<q) :
    ((q.num.toNat : ℕ) : ℚ) = (q.den : ℚ)*q := by
  have dp : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  have n : (q.num : ℚ) = (q.den : ℚ)*q := by
    simpa [mul_comm] using (div_eq_iff dp.ne').mp q.num_div_den
  have nonneg : 0≤q.num := by
    have h : (0:ℚ)≤q.num := n ▸ (mul_nonneg dp.le qpos.le)
    exact_mod_cast h
  exact (show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg nonneg).trans n

/-- Clear all denominators of a strictly positive rational distribution at
once, without changing row comparisons. -/
theorem integer_weights {I : Type*} [Fintype I] (p : I → ℚ) (pos : ∀ i, 0<p i) :
    ∃ K : ℕ, 0<K ∧ ∃ w : I → ℕ, ∀ i, ((w i : ℕ):ℚ) = (K:ℚ)*p i := by
  classical
  let K := ∏ i, (p i).den
  let co (i : I) := ∏ j∈Finset.univ.erase i, (p j).den
  let w (i : I) := (p i).num.toNat * co i
  have hK : 0<K := by
    change 0 < Finset.univ.prod (fun i => (p i).den)
    induction (Finset.univ : Finset I) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons]; exact Nat.mul_pos (p a).den_pos ih
  refine ⟨K,hK,w,?_⟩
  intro i
  have product : (p i).den * co i = K :=
    Finset.mul_prod_erase Finset.univ (fun j => (p j).den) (Finset.mem_univ i)
  change (( (p i).num.toNat*co i : ℕ) : ℚ) = (K : ℚ)*p i
  rw [←product,Nat.cast_mul,Nat.cast_mul,nat_num_mul_den _ (pos i)]
  ring

/-- A positive, equal-outgoing-weight counterexample at the sharp six-step
threshold; the rows are genuine full out-neighborhoods of the given graph. -/
def RegularWitness (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∃ (w : V → ℕ) (d : ℕ), 0<d ∧ (∀ v,0<w v) ∧ (∑ v, w v)≤6*d ∧
    (∀ i, ∑ j∈D.outNeighbors i, w j = d) ∧ Function.Injective D.outNeighbors

private theorem integer_regular [Nonempty V] {R : V → Finset V} (X : Model R (1/6))
    (pos : ∀ i,0<X.p i) (reg : ∀ i, (∑ j∈R i,X.p j)=X.value) :
    ∃ (w : V → ℕ) (d : ℕ), 0<d ∧ (∀ v,0<w v) ∧ (∑ v,w v)≤6*d ∧
      ∀ i, ∑ j∈R i,w j=d := by
  classical
  obtain ⟨K,hK,w,scale⟩ := integer_weights X.p pos
  have Kpos : (0:ℚ)<K := by exact_mod_cast hK
  have cost (T : Finset V) : ((∑ i∈T,w i : ℕ):ℚ)=(K:ℚ)*(∑ i∈T,X.p i) := by
    simp only [Nat.cast_sum,scale,Finset.mul_sum]
  let i0 : V := Classical.choice ‹Nonempty V›
  let d := ∑ j∈R i0,w j
  have eq (i : V) : ((∑ j∈R i,w j : ℕ):ℚ)=(K:ℚ)*X.value := by rw [cost,reg]
  have dq : (d:ℚ)=(K:ℚ)*X.value := eq i0
  have total : ((∑ j,w j : ℕ):ℚ)=(K:ℚ) := by simpa [X.normalized] using cost Finset.univ
  have vp : 0<X.value := lt_of_lt_of_le (by norm_num : (0:ℚ)<1/6) X.threshold
  have dp : (0:ℚ)<d := dq ▸ mul_pos Kpos vp
  refine ⟨w,d,by exact_mod_cast dp,?_,?_,?_⟩
  · intro i
    have hp : (0:ℚ)<w i := scale i ▸ mul_pos Kpos (pos i)
    exact_mod_cast hp
  · have h : (1:ℚ)≤6*X.value := by linarith [X.threshold]
    have hh := mul_le_mul_of_nonneg_left h Kpos.le
    have converted : ((∑ j,w j : ℕ):ℚ)≤6*(d:ℚ) := by rw [total,dq]; linarith
    exact_mod_cast converted
  · intro i
    exact_mod_cast (eq i).trans dq.symm

theorem alpha_four_induce {D : Digraph V} (ind : D.independenceAtMostFour) (S : Finset V) :
    (D.induce (fun v => v∈S)).independenceAtMostFour := by
  classical
  intro T indep
  have h := ind (T.image Subtype.val) (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact indep x hx y hy)
  simpa [Finset.card_image_of_injective _ Subtype.val_injective] using h

/-- The ambient adjacency decision restricted to the chosen support. -/
def inducedDecision (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) :
    DecidableRel (D.induce (fun v => v∈S)).Adj :=
  fun a b => inferInstanceAs (Decidable (D.Adj a.val b.val))

def regularInducedWitness (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) : Prop :=
  letI := inducedDecision D S
  RegularWitness (D.induce fun v => v∈S)

/-- The normalization is obtained from the original unweighted graph, with no
assumption of regularity, duplicate-free neighborhoods, a selected optimum,
or rational feasibility oracle. The witness lives on an induced subgraph and
retains both girth and the global independence bound. -/
theorem regular_induced_counterexample [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    {d : ℕ} (md : D.HasMinOutDegree d) (count : Fintype.card V ≤ 6*d)
    (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour) :
    ∃ S : Finset V, S.Nonempty ∧
      ¬ (D.induce (fun v => v∈S)).HasCycleAtMost 6 ∧
      (D.induce (fun v => v∈S)).independenceAtMostFour ∧ regularInducedWitness D S := by
  classical
  let R := D.outNeighbors
  have npos : (0:ℚ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
  let start : Model R (1/6) := {
    p := fun _ => (1:ℚ)/Fintype.card V
    value := 1/6
    nonneg := fun _ => div_nonneg (by norm_num) npos.le
    normalized := by simp [nsmul_eq_mul,npos.ne']
    threshold := le_rfl
    rows := by
      intro i
      have c : (Fintype.card V:ℚ) ≤ 6*(d:ℚ) := by exact_mod_cast count
      have h : (d:ℚ) ≤ ((R i).card:ℚ) := by exact_mod_cast md i
      have row : (1/6 : ℚ) ≤ ((R i).card:ℚ)/(Fintype.card V : ℚ) :=
        (le_div_iff₀ npos).2 (by linarith)
      simpa [nsmul_eq_mul,div_eq_mul_inv] using row }
  obtain ⟨S,hS,X,positive,equal,distinct⟩ := smallest_regular_system R start
  have inst : Nonempty S := by obtain ⟨a,ha⟩ := hS; exact ⟨⟨a,ha⟩⟩
  let G := D.induce fun a => a∈S
  letI : DecidableRel G.Adj := inducedDecision D S
  have align (i : S) : G.outNeighbors i = restrictRows R S i := by
    ext j
    change (j∈G.outNeighbors i) ↔ j∈restrictSet S (D.outNeighbors i.val)
    simp [restrictSet,G,Digraph.induce]
  obtain ⟨w,δ,dpos,wp,W,full⟩ := integer_regular X positive equal
  have result : RegularWitness G := by
    refine ⟨w,δ,dpos,wp,W,?_,?_⟩
    · intro i
      rw [align i]
      exact full i
    · intro i j he
      exact distinct ((align i).symm.trans (he.trans (align j)))
  exact ⟨S,hS,fun h => free (hasCycleAtMost_of_induce h),alpha_four_induce ind S,result⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Normalization
