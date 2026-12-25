module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Complexity.ProofComplexity.SizeWidth

/-!
# Tseitin Contradictions and Exponential DAG Resolution Lower Bounds

Formalization of the Urquhart (1987) / Ben-Sasson–Wigderson (2001) unconditional exponential
DAG-like Resolution size lower bound via Tseitin formulas on bounded-degree expander graphs:

1. **Tseitin CNF formulas (`tseitinResCNF`, `tseitinCNF`)**:
   Built directly on `CookLevin.Lit` / `CookLevin.CNF` over a finite simple graph `G : SimpleGraph (Fin n)`
   and charge function `f : Fin n → Bool`, with exact bridge `toResCNF (tseitinCNF G f) = tseitinResCNF G f`,
   width bound `cnfWidth (tseitinResCNF G f) ≤ Δ`, variable count `≤ |E(G)|`, and odd-charge
   unsatisfiability (`tseitin_unsatisfiable`).
2. **Tseitin width lower bound (`tseitin_width_lower_bound`)**:
   Ben-Sasson–Wigderson (2001, Theorem 4.4): for any connected graph `G` on `n ≥ 3` vertices with
   balanced edge expansion `e` and any odd charge `f`, `e ≤ minResWidth (tseitinResCNF G f)`.
3. **General Tseitin exponential size lower bound (`tseitin_size_lower_bound`)**:
   Combines `tseitin_width_lower_bound` with `bsw_dag_size_lower_bound_of_gap`.
4. **Pinsker bounded-degree expander existence (`exists_connected_expander`)**:
   Unconditional counting proof that for every `n ≥ 200`, there exists a connected simple graph on
   `Fin n` with max degree `≤ 22`, at most `11 * n` edges, and balanced edge expansion `≥ n / 64`.
5. **Unconditional exponential DAG Resolution lower bound (`exists_bounded_width_cnf_exp_resolution_lower_bound`)**:
   For every `n ≥ 2816`, there exists an unsatisfiable `CookLevin.CNF` formula `φ` of clause width
   `≤ 22` on at most `11 * n` variables such that `minResWidth (toResCNF φ) ≥ n / 64` and every
   DAG-like Resolution refutation `π` satisfies `(π.size : ℝ) ≥ Real.exp ((n : ℝ) / 3300000)`.
6. **Concrete small-`n` witnesses**:
   Explicit unsatisfiable Tseitin formulas on `K_3` (`Fin 3`) and `K_4` (`Fin 4`), with concrete
   Resolution refutation witnesses and explicit width lower bound `4 ≤ minResWidth` on `K_4`.

## References

- G. S. Tseitin, *On the complexity of derivation in propositional calculus*, Seminars in
  Mathematics, V. A. Steklov Mathematical Institute 8 (1970), 115–125.
- A. Urquhart, *Hard examples for resolution*, Journal of the ACM 34(1) (1987), 209–219.
- E. Ben-Sasson and A. Wigderson, *Short proofs are narrow — resolution made simple*,
  Journal of the ACM 48(2) (2001), 149–169.
- M. S. Pinsker, *On the complexity of a concentrator*, 7th International Teletraffic Congress
  (1973), 318/1–318/4.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.ProofComplexity

open TruthMines.Core.Complexity.CookLevin

/-! ### Injective edge coding into `ℕ` variables -/

/-- Canonical injective encoding of an unordered vertex pair `s(u, v) : Sym2 (Fin n)` as a
natural-number variable index for `CookLevin.Lit`. -/
def edgeCode (n : ℕ) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun u v : Fin n => min u.val v.val * n + max u.val v.val,
    fun u v => by dsimp only; rw [min_comm, max_comm]⟩ e

lemma edgeCode_mk (n : ℕ) (u v : Fin n) :
    edgeCode n s(u, v) = min u.val v.val * n + max u.val v.val := rfl

lemma edgeCode_injective (n : ℕ) : Function.Injective (edgeCode n) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [edgeCode_mk] at h
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u₁.val) u₁.isLt
      have hmax₁ : max u₁.val v₁.val < n := max_lt u₁.isLt v₁.isLt
      have hmax₂ : max u₂.val v₂.val < n := max_lt u₂.isLt v₂.isLt
      have hdiv : min u₁.val v₁.val = min u₂.val v₂.val := by
        have h1 : (min u₁.val v₁.val * n + max u₁.val v₁.val) / n = min u₁.val v₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hmax₁, Nat.add_zero]
        have h2 : (min u₂.val v₂.val * n + max u₂.val v₂.val) / n = min u₂.val v₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hmax₂, Nat.add_zero]
        rw [← h1, h, h2]
      have hmod : max u₁.val v₁.val = max u₂.val v₂.val := by
        have h1 : (min u₁.val v₁.val * n + max u₁.val v₁.val) % n = max u₁.val v₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmax₁]
        have h2 : (min u₂.val v₂.val * n + max u₂.val v₂.val) % n = max u₂.val v₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmax₂]
        rw [← h1, h, h2]
      by_cases h1 : u₁.val ≤ v₁.val <;> by_cases h2 : u₂.val ≤ v₂.val
      · have hu : u₁ = u₂ := Fin.ext (by omega)
        have hv : v₁ = v₂ := Fin.ext (by omega)
        rw [hu, hv]
      · have hu : u₁ = v₂ := Fin.ext (by omega)
        have hv : v₁ = u₂ := Fin.ext (by omega)
        rw [hu, hv, Sym2.eq_swap]
      · have hu : u₁ = v₂ := Fin.ext (by omega)
        have hv : v₁ = u₂ := Fin.ext (by omega)
        rw [hu, hv, Sym2.eq_swap]
      · have hu : u₁ = u₂ := Fin.ext (by omega)
        have hv : v₁ = v₂ := Fin.ext (by omega)
        rw [hu, hv]

/-! ### Tseitin formulas over finite simple graphs -/

/-- Clause forbidding the exact truth assignment `S` on the incident edges `E_v`. -/
def tseitinClause (n : ℕ) (E_v S : Finset (Sym2 (Fin n))) : ResClause :=
  E_v.image (fun e => ⟨edgeCode n e, !(decide (e ∈ S))⟩)

/-- All Tseitin parity clauses at vertex `v` for graph `G` and charge `f`. -/
def tseitinVertex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (v : Fin n) : ResCNF :=
  ((G.incidenceFinset v).powerset.filter (fun S => decide (Odd S.card) ≠ f v)).image
    (tseitinClause n (G.incidenceFinset v))

/-- Resolution CNF encoding of the Tseitin contradiction `T(G, f)`. -/
def tseitinResCNF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) : ResCNF :=
  Finset.univ.biUnion (tseitinVertex G f)

/-- `CookLevin.CNF` encoding of `T(G, f)` satisfying `toResCNF (tseitinCNF G f) = tseitinResCNF G f`. -/
noncomputable def tseitinCNF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) : CNF :=
  (tseitinResCNF G f).toList.map Finset.toList

lemma toResCNF_tseitinCNF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) :
    toResCNF (tseitinCNF G f) = tseitinResCNF G f := by
  ext C
  simp only [toResCNF, tseitinCNF, toResClause, List.mem_toFinset, List.mem_map,
    Finset.mem_toList]
  constructor
  · rintro ⟨c, ⟨C', hC', rfl⟩, rfl⟩
    simpa using hC'
  · intro hC
    exact ⟨C.toList, ⟨C, hC, rfl⟩, by simp⟩

/-- Parity of the number of edges incident to `v` assigned `true` by `α`. -/
def vertexParity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : ℕ → Bool) (v : Fin n) : Bool :=
  decide (Odd ((G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)).card)

lemma tseitinVertex_satisfiedBy_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (v : Fin n) (α : ℕ → Bool) :
    CNFSatisfiedBy (tseitinVertex G f v) α ↔ vertexParity G α v = f v := by
  let Sα : Finset (Sym2 (Fin n)) :=
    (G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)
  constructor
  · intro hsat
    by_contra hne
    have hSα_sub : Sα ⊆ G.incidenceFinset v := Finset.filter_subset _ _
    have hC_mem : tseitinClause n (G.incidenceFinset v) Sα ∈ tseitinVertex G f v := by
      refine Finset.mem_image.mpr ⟨Sα, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSα_sub, hne⟩
    rcases hsat _ hC_mem with ⟨l, hl, hev⟩
    rcases Finset.mem_image.mp hl with ⟨e, he, rfl⟩
    by_cases heS : e ∈ Sα
    · have hαe : α (edgeCode n e) = true := (Finset.mem_filter.mp heS).2
      simp [Lit.eval, heS, hαe] at hev
    · have hαe : α (edgeCode n e) = false := by
        cases h : α (edgeCode n e)
        · rfl
        · exfalso; exact heS (Finset.mem_filter.mpr ⟨he, h⟩)
      simp [Lit.eval, heS, hαe] at hev
  · intro hpar C hC
    rcases Finset.mem_image.mp hC with ⟨S, hS, rfl⟩
    rcases Finset.mem_filter.mp hS with ⟨hSsub, hSne⟩
    have hSsub' : S ⊆ G.incidenceFinset v := Finset.mem_powerset.mp hSsub
    have hneq : S ≠ Sα := by
      intro heq
      rw [heq] at hSne
      exact hSne hpar
    have hdiff : ∃ e ∈ G.incidenceFinset v, (e ∈ S) ≠ (e ∈ Sα) := by
      by_contra hall
      push Not at hall
      apply hneq
      ext e
      by_cases he : e ∈ G.incidenceFinset v
      · exact eq_iff_iff.mp (hall e he)
      · exact ⟨fun h => absurd (hSsub' h) he, fun h => absurd ((Finset.filter_subset _ _) h) he⟩
    rcases hdiff with ⟨e, he, hed⟩
    refine ⟨⟨edgeCode n e, !(decide (e ∈ S))⟩, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    by_cases heS : e ∈ S
    · have heSα : e ∉ Sα := fun h => hed (propext ⟨fun _ => h, fun _ => heS⟩)
      have hαe : α (edgeCode n e) = false := by
        cases h : α (edgeCode n e)
        · rfl
        · exfalso; exact heSα (Finset.mem_filter.mpr ⟨he, h⟩)
      simp [Lit.eval, heS, hαe]
    · have heSα : e ∈ Sα := by
        by_contra hnot
        exact hed (propext ⟨fun h => absurd h heS, fun h => absurd h hnot⟩)
      have hαe : α (edgeCode n e) = true := (Finset.mem_filter.mp heSα).2
      simp [Lit.eval, heS, hαe]

lemma tseitinResCNF_satisfiedBy_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (α : ℕ → Bool) :
    CNFSatisfiedBy (tseitinResCNF G f) α ↔ ∀ v : Fin n, vertexParity G α v = f v := by
  constructor
  · intro h v
    exact (tseitinVertex_satisfiedBy_iff G f v α).mp fun C hC =>
      h C (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hC⟩)
  · intro h C hC
    rcases Finset.mem_biUnion.mp hC with ⟨v, _, hCv⟩
    exact (tseitinVertex_satisfiedBy_iff G f v α).mpr (h v) C hCv

lemma tseitinResCNF_width_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) {Δ : ℕ} (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    cnfWidth (tseitinResCNF G f) ≤ Δ := by
  unfold cnfWidth
  refine Finset.sup_le fun C hC => ?_
  rcases Finset.mem_biUnion.mp hC with ⟨v, _, hCv⟩
  rcases Finset.mem_image.mp hCv with ⟨S, _, rfl⟩
  unfold clauseWidth tseitinClause
  have h1 : ((G.incidenceFinset v).image (fun e => (⟨edgeCode n e, !(decide (e ∈ S))⟩ : Lit))).card ≤
      (G.incidenceFinset v).card := Finset.card_image_le
  rw [SimpleGraph.card_incidenceFinset_eq_degree] at h1
  exact le_trans h1 (hdeg v)

lemma tseitinResCNF_vars_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) :
    cnfVars (tseitinResCNF G f) ⊆ G.edgeFinset.image (edgeCode n) := by
  intro k hk
  rcases Finset.mem_biUnion.mp hk with ⟨C, hC, hkC⟩
  rcases Finset.mem_biUnion.mp hC with ⟨v, _, hCv⟩
  rcases Finset.mem_image.mp hCv with ⟨S, _, rfl⟩
  rcases Finset.mem_image.mp hkC with ⟨l, hl, rfl⟩
  rcases Finset.mem_image.mp hl with ⟨e, he, rfl⟩
  refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
  have hemem : e ∈ G.edgeSet := (G.mem_incidenceFinset.mp he).1
  exact G.mem_edgeFinset.mpr hemem

lemma tseitinResCNF_vars_card_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) :
    (cnfVars (tseitinResCNF G f)).card ≤ G.edgeFinset.card :=
  le_trans (Finset.card_le_card (tseitinResCNF_vars_subset G f)) Finset.card_image_le

/-! ### Handshaking mod 2 and unsatisfiability -/

/-- Handshaking identity on any closed vertex subset `K` (no edge of `G` connects `K` to `Kᶜ`). -/
private lemma handshaking_closed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : ℕ → Bool) (K : Finset (Fin n))
    (hclosed : ∀ u ∈ K, ∀ v : Fin n, G.Adj u v → v ∈ K) :
    Even (∑ v ∈ K, ((G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)).card) := by
  let EK : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter (fun e => α (edgeCode n e) = true ∧ ∀ v ∈ e, v ∈ K)
  have hsum_eq :
      ∑ v ∈ K, ((G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)).card =
        ∑ e ∈ EK, (K.filter (fun v => v ∈ e)).card := by
    calc
      ∑ v ∈ K, ((G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)).card
          = ∑ v ∈ K, ∑ e ∈ EK, if v ∈ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1
              ext e
              simp only [Finset.mem_filter, SimpleGraph.mem_incidenceFinset,
                EK, SimpleGraph.mem_edgeFinset]
              constructor
              · rintro ⟨⟨heG, hve⟩, hαe⟩
                refine ⟨⟨heG, hαe, fun w hw => ?_⟩, hve⟩
                by_cases hvw : w = v
                · exact hvw ▸ hv
                · have hadj : G.Adj v w := by
                    induction e using Sym2.ind with
                    | _ a b =>
                      simp only [Sym2.mem_iff] at hve hw
                      have hab : G.Adj a b := heG
                      rcases hve with rfl | rfl <;> rcases hw with rfl | rfl
                      · exact absurd rfl hvw
                      · exact hab
                      · exact hab.symm
                      · exact absurd rfl hvw
                  exact hclosed v hv w hadj
              · rintro ⟨⟨heG, hαe, _⟩, hve⟩
                exact ⟨⟨heG, hve⟩, hαe⟩
      _ = ∑ e ∈ EK, ∑ v ∈ K, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ EK, (K.filter (fun v => v ∈ e)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum_eq]
  have hcard2 : ∀ e ∈ EK, (K.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, _, heK⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp heG
      have hne : a ≠ b := hab.ne
      have haK : a ∈ K := heK a (Sym2.mem_mk_left a b)
      have hbK : b ∈ K := heK b (Sym2.mem_mk_right a b)
      have heq : K.filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩ <;> [exact Or.inl h; exact Or.inr h]
        · rintro (rfl | rfl) <;> [exact ⟨haK, Or.inl rfl⟩; exact ⟨hbK, Or.inr rfl⟩]
      rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]
  exact ⟨EK.card, by ring⟩

private lemma parity_sum_mod_two {n : ℕ} (K : Finset (Fin n)) (g : Fin n → ℕ) :
    (∑ v ∈ K, g v) % 2 = (K.filter (fun v => Odd (g v))).card % 2 := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hodd : Odd (g a)
      · simp only [hodd, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        rcases hodd with ⟨k, hk⟩
        omega
      · simp only [hodd, ↓reduceIte]
        have hev : Even (g a) := Nat.not_odd_iff_even.mp hodd
        rcases hev with ⟨k, hk⟩
        omega

/-- Odd-charge unsatisfiability of Tseitin contradictions on any finite simple graph `G`. -/
theorem tseitin_unsatisfiable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (hodd : Odd (Finset.univ.filter (fun v : Fin n => f v = true)).card) :
    ¬ CNFSatisfiable (tseitinResCNF G f) := by
  rintro ⟨α, hα⟩
  have hpar := (tseitinResCNF_satisfiedBy_iff G f α).mp hα
  have heven := handshaking_closed G α Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have hmod := parity_sum_mod_two Finset.univ
    (fun v => ((G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)).card)
  have hfilt : Finset.univ.filter (fun v : Fin n =>
      Odd ((G.incidenceFinset v).filter (fun e => α (edgeCode n e) = true)).card) =
      Finset.univ.filter (fun v : Fin n => f v = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hv := hpar v
    unfold vertexParity at hv
    constructor
    · intro h; rw [← hv]; exact decide_eq_true h
    · intro h; rw [h] at hv; exact of_decide_eq_true hv
  rw [hfilt] at hmod
  rcases heven with ⟨m, hm⟩
  rcases hodd with ⟨k, hk⟩
  omega

/-! ### Sub-formula satisfiability and Ben-Sasson–Wigderson Tseitin width lower bound -/

private lemma exists_boundary_edge_of_walk {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} {u w : Fin n} (p : G.Walk u w) (hu : u ∈ U) (hw : w ∉ U) :
    ∃ a ∈ U, ∃ b ∉ U, G.Adj a b := by
  induction p with
  | nil => exact absurd hu hw
  | @cons a b c hadj rest ih =>
      by_cases hb : b ∈ U
      · exact ih hb hw
      · exact ⟨a, hu, b, hb, hadj⟩

/-- Flipping the assignment of a single edge `e = s(u, v)` flips `vertexParity` at `u` and `v`
and leaves every other vertex unchanged. -/
private lemma vertexParity_flip_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (α : ℕ → Bool) {u v : Fin n} (hadj : G.Adj u v) :
    let α' := Function.update α (edgeCode n s(u, v)) (!(α (edgeCode n s(u, v))))
    vertexParity G α' u = !(vertexParity G α u) ∧
    ∀ x : Fin n, x ≠ u → x ≠ v → vertexParity G α' x = vertexParity G α x := by
  intro α'
  have hinc_u : s(u, v) ∈ G.incidenceFinset u :=
    G.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left u v⟩
  constructor
  · unfold vertexParity
    let S := (G.incidenceFinset u).filter (fun e => α (edgeCode n e) = true)
    let S' := (G.incidenceFinset u).filter (fun e => α' (edgeCode n e) = true)
    change decide (Odd S'.card) = !(decide (Odd S.card))
    cases hval : α (edgeCode n s(u, v)) with
    | false =>
        have hnot : s(u, v) ∉ S := by simp [S, hval]
        have hS' : S' = insert s(u, v) S := by
          ext e
          simp only [S', S, Finset.mem_filter, Finset.mem_insert]
          by_cases he : e = s(u, v)
          · subst he; simp [α', hval, hinc_u]
          · have hne : edgeCode n e ≠ edgeCode n s(u, v) := fun h => he (edgeCode_injective n h)
            simp [α', Function.update_of_ne hne, he]
        rw [hS', Finset.card_insert_of_notMem hnot]
        by_cases hodd : Odd S.card
        · have hne : ¬ Odd (S.card + 1) := by rcases hodd with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [hodd, hne]
        · have hodd' : Odd (S.card + 1) := by
            rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
          simp [hodd, hodd']
    | true =>
        have hmem : s(u, v) ∈ S := Finset.mem_filter.mpr ⟨hinc_u, hval⟩
        have hS' : S' = S.erase s(u, v) := by
          ext e
          simp only [S', S, Finset.mem_filter, Finset.mem_erase]
          by_cases he : e = s(u, v)
          · subst he; simp [α', hval]
          · have hne : edgeCode n e ≠ edgeCode n s(u, v) := fun h => he (edgeCode_injective n h)
            simp [α', Function.update_of_ne hne, he]
        rw [hS', Finset.card_erase_of_mem hmem]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
        by_cases hodd : Odd S.card
        · have hne : ¬ Odd (S.card - 1) := by rcases hodd with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [hodd, hne]
        · have hodd' : Odd (S.card - 1) := by
            rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          simp [hodd, hodd']
  · intro x hxu hxv
    unfold vertexParity
    have hfeq : (G.incidenceFinset x).filter (fun e => α' (edgeCode n e) = true) =
        (G.incidenceFinset x).filter (fun e => α (edgeCode n e) = true) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he, hα'⟩
        refine ⟨he, ?_⟩
        have hne_e : e ≠ s(u, v) := by
          intro heq; subst heq
          have hmem : x ∈ s(u, v) := (G.mem_incidenceFinset.mp he).2
          rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction
        have hne_c : edgeCode n e ≠ edgeCode n s(u, v) := fun h => hne_e (edgeCode_injective n h)
        dsimp only [α'] at hα'
        rwa [Function.update_of_ne hne_c] at hα'
      · rintro ⟨he, hα⟩
        refine ⟨he, ?_⟩
        have hne_e : e ≠ s(u, v) := by
          intro heq; subst heq
          have hmem : x ∈ s(u, v) := (G.mem_incidenceFinset.mp he).2
          rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction
        have hne_c : edgeCode n e ≠ edgeCode n s(u, v) := fun h => hne_e (edgeCode_injective n h)
        dsimp only [α']
        rwa [Function.update_of_ne hne_c]
    rw [hfeq]

/-- Any vertex subset `U` in which every vertex can reach some vertex outside `U` is
simultaneously satisfiable for any charge function `f`. -/
theorem tseitin_sub_satisfiable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (U : Finset (Fin n))
    (hesc : ∀ u ∈ U, ∃ w ∉ U, G.Reachable u w) :
    ∃ α : ℕ → Bool, ∀ v ∈ U, vertexParity G α v = f v := by
  have hmain : ∀ (k : ℕ) (U : Finset (Fin n)), U.card ≤ k →
      (∀ u ∈ U, ∃ w ∉ U, G.Reachable u w) →
      ∃ α : ℕ → Bool, ∀ v ∈ U, vertexParity G α v = f v := by
    intro k
    induction k with
    | zero =>
        intro U hk _
        have hemp : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        exact ⟨fun _ => false, fun v hv => absurd (hemp ▸ hv) (Finset.notMem_empty v)⟩
    | succ k ih =>
        intro U hk hesc
        by_cases hemp : U = ∅
        · exact ⟨fun _ => false, fun v hv => absurd (hemp ▸ hv) (Finset.notMem_empty v)⟩
        · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨u₀, hu₀⟩
          rcases hesc u₀ hu₀ with ⟨w, hw, hreach⟩
          rcases hreach with ⟨p⟩
          rcases exists_boundary_edge_of_walk p hu₀ hw with ⟨u, huU, v, hvU, hadj⟩
          let U' := U.erase u
          have hcard' : U'.card ≤ k := by rw [Finset.card_erase_of_mem huU]; omega
          have hesc' : ∀ x ∈ U', ∃ z ∉ U', G.Reachable x z := by
            intro x hx
            rcases hesc x (Finset.mem_of_mem_erase hx) with ⟨z, hz, hr⟩
            exact ⟨z, fun h => hz (Finset.mem_of_mem_erase h), hr⟩
          rcases ih U' hcard' hesc' with ⟨α, hα⟩
          by_cases hsat : vertexParity G α u = f u
          · refine ⟨α, fun x hx => ?_⟩
            by_cases hxu : x = u
            · exact hxu ▸ hsat
            · exact hα x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
          · let α' := Function.update α (edgeCode n s(u, v)) (!(α (edgeCode n s(u, v))))
            have ⟨hflip, hother⟩ := vertexParity_flip_edge G α hadj
            refine ⟨α', fun x hx => ?_⟩
            by_cases hxu : x = u
            · subst hxu
              rw [hflip]
              cases h1 : vertexParity G α x <;> cases h2 : f x <;> simp_all
            · have hxv : x ≠ v := fun h => hvU (h ▸ hx)
              rw [hother x hxu hxv]
              exact hα x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
  exact hmain U.card U le_rfl hesc

/-- Edge boundary `∂_G(U)`: edges of `G` with one endpoint in `U` and one outside `U`. -/
def edgeBoundary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ U, ∃ v ∉ U, e = s(u, v))

lemma edgeBoundary_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    edgeBoundary G Uᶜ = edgeBoundary G U := by
  ext e
  simp only [edgeBoundary, Finset.mem_filter, Finset.mem_compl]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    have hvU : v ∈ U := by by_contra h; exact hv h
    exact ⟨he, v, hvU, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, fun h => h hu, Sym2.eq_swap⟩

/-- Sub-complexity measure for Tseitin clauses: `T(U) ⊨ C`. -/
private def TseitinEntails {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (U : Finset (Fin n)) (C : ResClause) : Prop :=
  ∀ α : ℕ → Bool, (∀ v ∈ U, vertexParity G α v = f v) → ClauseSatisfiedBy C α

/-- Minimum vertex-subset size `μ(C)` whose Tseitin equations entail `C`. -/
private noncomputable def tseitinMeasure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) (C : ResClause) : ℕ :=
  open Classical in
  if h : ∃ k : ℕ, ∃ U : Finset (Fin n), U.card = k ∧ TseitinEntails G f U C
  then Nat.find h else n

/-- Ben-Sasson–Wigderson (2001, Theorem 4.4) / Urquhart (1987) Tseitin width lower bound:
for any connected simple graph `G` on `n ≥ 3` vertices, any odd charge `f`, and any `e : ℕ`
such that every balanced vertex set `U` (`n / 3 < |U| ≤ 2 * n / 3`) has `e ≤ |∂_G(U)|`,
every Resolution refutation of `tseitinResCNF G f` has width at least `e`. -/
theorem tseitin_width_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (f : Fin n → Bool) (hodd : Odd (Finset.univ.filter (fun v : Fin n => f v = true)).card)
    {e : ℕ} (hexp : ∀ U : Finset (Fin n), n / 3 < U.card → U.card ≤ 2 * n / 3 →
      e ≤ (edgeBoundary G U).card) :
    e ≤ minResWidth (tseitinResCNF G f) := by
  classical
  have hunsat : ¬ CNFSatisfiable (tseitinResCNF G f) := tseitin_unsatisfiable G f hodd
  have hent_univ : ∀ C : ResClause, TseitinEntails G f Finset.univ C := by
    intro C α hα
    exfalso
    exact hunsat ⟨α, (tseitinResCNF_satisfiedBy_iff G f α).mpr (fun v => hα v (Finset.mem_univ v))⟩
  have hμ_spec : ∀ C : ResClause,
      ∃ U : Finset (Fin n), U.card = tseitinMeasure G f C ∧ TseitinEntails G f U C := by
    intro C
    have hex : ∃ k : ℕ, ∃ U : Finset (Fin n), U.card = k ∧ TseitinEntails G f U C :=
      ⟨n, Finset.univ, by simp, hent_univ C⟩
    unfold tseitinMeasure
    simp only [hex, ↓reduceDIte]
    exact Nat.find_spec hex
  have hμ_le : ∀ (C : ResClause) (U : Finset (Fin n)),
      TseitinEntails G f U C → tseitinMeasure G f C ≤ U.card := by
    intro C U hU
    have hex : ∃ k : ℕ, ∃ U' : Finset (Fin n), U'.card = k ∧ TseitinEntails G f U' C :=
      ⟨U.card, U, rfl, hU⟩
    unfold tseitinMeasure
    simp only [hex, ↓reduceDIte]
    exact Nat.find_min' hex ⟨U, rfl, hU⟩
  have hμ_ax : ∀ C ∈ tseitinResCNF G f, tseitinMeasure G f C ≤ 1 := by
    intro C hC
    rcases Finset.mem_biUnion.mp hC with ⟨v, _, hCv⟩
    have hent : TseitinEntails G f {v} C := by
      intro α hα
      exact (tseitinVertex_satisfiedBy_iff G f v α).mpr (hα v (Finset.mem_singleton_self v)) C hCv
    simpa using hμ_le C {v} hent
  have hμ_empty : tseitinMeasure G f ∅ = n := by
    apply le_antisymm
    · simpa using hμ_le ∅ Finset.univ (hent_univ ∅)
    · rcases hμ_spec ∅ with ⟨U, hUcard, hUent⟩
      rw [← hUcard]
      by_contra hlt
      push Not at hlt
      have hne_univ : U ≠ Finset.univ := by
        intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hlt; omega
      have hex_out : ∃ w : Fin n, w ∉ U := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_of_forall hall)
      rcases hex_out with ⟨w, hw⟩
      rcases tseitin_sub_satisfiable G f U (fun u _ => ⟨w, hw, hconn u w⟩) with ⟨α, hα⟩
      exact not_clauseSatisfiedBy_empty α (hUent α hα)
  have hμ_mono : ∀ {C₁ C₂ : ResClause}, C₁ ⊆ C₂ →
      tseitinMeasure G f C₂ ≤ tseitinMeasure G f C₁ := by
    intro C₁ C₂ hsub
    rcases hμ_spec C₁ with ⟨U, hUcard, hUent⟩
    rw [← hUcard]
    exact hμ_le C₂ U (fun α hα => clauseSatisfiedBy_mono hsub (hUent α hα))
  have hμ_subadd : ∀ {C₁ C₂ : ResClause} (v : ℕ),
      tseitinMeasure G f ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)) ≤
        tseitinMeasure G f C₁ + tseitinMeasure G f C₂ := by
    intro C₁ C₂ v
    rcases hμ_spec C₁ with ⟨U₁, hU₁card, hU₁ent⟩
    rcases hμ_spec C₂ with ⟨U₂, hU₂card, hU₂ent⟩
    have hent : TseitinEntails G f (U₁ ∪ U₂) ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)) := by
      intro α hα
      exact resolve_sound v
        (hU₁ent α fun x hx => hα x (Finset.mem_union_left _ hx))
        (hU₂ent α fun x hx => hα x (Finset.mem_union_right _ hx))
    exact le_trans (hμ_le _ (U₁ ∪ U₂) hent)
      (by rw [← hU₁card, ← hU₂card]; exact Finset.card_union_le U₁ U₂)
  -- Show every refutation π has width ≥ e.
  refine le_minResWidth hunsat fun π => ?_
  -- Find the first index in π with μ(clause i) > n / 3.
  have hex_big : ∃ m : ℕ, ∃ hm : m < π.size, n / 3 < tseitinMeasure G f (π.clause ⟨m, hm⟩) := by
    rcases π.hasEmpty with ⟨ie, hie⟩
    refine ⟨ie.val, ie.isLt, ?_⟩
    rw [Fin.eta, hie, hμ_empty]
    omega
  let m₀ := Nat.find hex_big
  rcases Nat.find_spec hex_big with ⟨hm₀, hμ_gt⟩
  have hmin : ∀ j : Fin π.size, j.val < m₀ → tseitinMeasure G f (π.clause j) ≤ n / 3 := by
    intro j hj
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex_big hj ⟨j.isLt, hgt⟩
  let C := π.clause ⟨m₀, hm₀⟩
  have hμ_gt' : n / 3 < tseitinMeasure G f C := hμ_gt
  have hμ_le_2 : tseitinMeasure G f C ≤ 2 * n / 3 := by
    rcases π.valid ⟨m₀, hm₀⟩ with hax | ⟨j, hji, hsub⟩ | ⟨j, k, hji, hki, v, _, _, hres⟩
    · have := hμ_ax C hax; omega
    · have h1 : tseitinMeasure G f C ≤ tseitinMeasure G f (π.clause j) := hμ_mono hsub
      have h2 := hmin j hji
      omega
    · have h1 : tseitinMeasure G f C ≤
          tseitinMeasure G f (π.clause j) + tseitinMeasure G f (π.clause k) := by
        dsimp only [C]; rw [hres]; exact hμ_subadd v
      have h2 := hmin j hji
      have h3 := hmin k hki
      omega
  -- Take a minimal U achieving μ(C) = |U|.
  rcases hμ_spec C with ⟨U, hUcard, hUent⟩
  -- C cannot be a tautology, since μ(C) > n / 3 ≥ 1 > 0.
  have hnot_taut : ∀ l ∈ C, negLit l ∉ C := by
    intro l hl hneg
    have hent0 : TseitinEntails G f ∅ C := by
      intro α _
      cases hval : l.eval α
      · exact ⟨negLit l, hneg, by simp [hval]⟩
      · exact ⟨l, hl, hval⟩
    have h0 := hμ_le C ∅ hent0
    simp only [Finset.card_empty] at h0
    omega
  -- Construct the unique assignment α₀ on clauseVars C falsifying C.
  let α₀ : ℕ → Bool := fun k => decide (⟨k, false⟩ ∈ C)
  have hα₀_falsifies : ∀ β : ℕ → Bool, (∀ k ∈ clauseVars C, β k = α₀ k) →
      ¬ ClauseSatisfiedBy C β := by
    intro β hβ ⟨l, hl, hev⟩
    have hkv : β l.var = α₀ l.var := hβ l.var (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
    cases l with | mk lv lp =>
    cases lp with
    | true =>
        have hnotf : (⟨lv, false⟩ : Lit) ∉ C := hnot_taut ⟨lv, true⟩ hl
        simp only [Lit.eval, ↓reduceIte] at hev
        simp only [α₀, decide_eq_false hnotf] at hkv
        rw [hkv] at hev; cases hev
    | false =>
        simp only [Lit.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hev
        simp only [α₀, decide_eq_true hl] at hkv
        rw [hkv] at hev; cases hev
  -- Let W be the edges of G whose variable appears in C, and G' = G \ W.
  let W : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter (fun ed => edgeCode n ed ∈ clauseVars C)
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ s(u, v) ∉ W
      symm := ⟨fun _ _ ⟨hadj, hnot⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun v ⟨hadj, _⟩ => G.loopless.irrefl v hadj⟩ }
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ∉ W))
  let wParity : Fin n → Bool := fun v =>
    decide (Odd ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)).card)
  let f' : Fin n → Bool := fun v => xor (f v) (wParity v)
  -- Key bridge: for β agreeing with α₀ on clauseVars C and α₁ elsewhere, vertexParity G β = f iff vertexParity G' α₁ = f'.
  have hbridge : ∀ (α₁ : ℕ → Bool) (v : Fin n),
      let β := fun k => if k ∈ clauseVars C then α₀ k else α₁ k
      vertexParity G β v = xor (vertexParity G' α₁ v) (wParity v) := by
    intro α₁ v β
    have hdisj : Disjoint
        ((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true))
        ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)) := by
      rw [Finset.disjoint_left]
      intro ed h1 h2
      have hedG' : ed ∈ G'.edgeSet := (G'.mem_incidenceFinset.mp (Finset.mem_filter.mp h1).1).1
      have hedW : ed ∈ W := (Finset.mem_filter.mp h2).2.1
      induction ed using Sym2.ind with
      | _ a b => exact hedG'.2 hedW
    have hunion :
        ((G.incidenceFinset v).filter (fun ed => β (edgeCode n ed) = true)) =
          ((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true)) ∪
          ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)) := by
      ext ed
      simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_incidenceFinset]
      induction ed using Sym2.ind with
      | _ a b =>
        change (G.Adj a b ∧ v ∈ s(a, b)) ∧ β (edgeCode n s(a, b)) = true ↔
          ((G.Adj a b ∧ s(a, b) ∉ W) ∧ v ∈ s(a, b)) ∧ α₁ (edgeCode n s(a, b)) = true ∨
          (G.Adj a b ∧ v ∈ s(a, b)) ∧ s(a, b) ∈ W ∧ α₀ (edgeCode n s(a, b)) = true
        by_cases hmem : edgeCode n s(a, b) ∈ clauseVars C
        · have hβ : β (edgeCode n s(a, b)) = α₀ (edgeCode n s(a, b)) := by simp [β, hmem]
          rw [hβ]
          constructor
          · rintro ⟨⟨hadj, hv⟩, hα₀⟩
            exact Or.inr ⟨⟨hadj, hv⟩, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hmem⟩, hα₀⟩
          · rintro (⟨⟨⟨hadj, hnotW⟩, _⟩, _⟩ | ⟨⟨hadj, hv⟩, _, hα₀⟩)
            · exact absurd (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hmem⟩) hnotW
            · exact ⟨⟨hadj, hv⟩, hα₀⟩
        · have hβ : β (edgeCode n s(a, b)) = α₁ (edgeCode n s(a, b)) := by simp [β, hmem]
          have hnotW : s(a, b) ∉ W := fun h => hmem (Finset.mem_filter.mp h).2
          rw [hβ]
          constructor
          · rintro ⟨⟨hadj, hv⟩, hα₁⟩
            exact Or.inl ⟨⟨⟨hadj, hnotW⟩, hv⟩, hα₁⟩
          · rintro (⟨⟨⟨hadj, _⟩, hv⟩, hα₁⟩ | ⟨_, hW, _⟩)
            · exact ⟨⟨hadj, hv⟩, hα₁⟩
            · exact absurd hW hnotW
    unfold vertexParity wParity
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    by_cases h1 : Odd ((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true)).card <;>
      by_cases h2 : Odd ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)).card
    · have h12 : ¬ Odd (((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true)).card +
          ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)).card) := by
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; intro ⟨c, hc⟩; omega
      simp [h1, h2, h12]
    · have h12 : Odd (((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true)).card +
          ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)).card) := by
        rcases h1 with ⟨a, ha⟩; rcases Nat.not_odd_iff_even.mp h2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
      simp [h1, h2, h12]
    · have h12 : Odd (((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true)).card +
          ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)).card) := by
        rcases Nat.not_odd_iff_even.mp h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
      simp [h1, h2, h12]
    · have h12 : ¬ Odd (((G'.incidenceFinset v).filter (fun ed => α₁ (edgeCode n ed) = true)).card +
          ((G.incidenceFinset v).filter (fun ed => ed ∈ W ∧ α₀ (edgeCode n ed) = true)).card) := by
        rcases Nat.not_odd_iff_even.mp h1 with ⟨a, ha⟩
        rcases Nat.not_odd_iff_even.mp h2 with ⟨b, hb⟩
        intro ⟨c, hc⟩; omega
      simp [h1, h2, h12]
  -- Define connected component of v in G'.
  let comp : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun w => G'.Reachable v w)
  have hcomp_closed : ∀ v : Fin n, ∀ a ∈ comp v, ∀ b : Fin n, G'.Adj a b → b ∈ comp v := by
    intro v a ha b hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩
  -- There MUST exist u₀ ∈ U with comp u₀ ⊆ U and odd f'-charge on comp u₀.
  have hex_odd_comp : ∃ u₀ ∈ U, comp u₀ ⊆ U ∧
      Odd ((comp u₀).filter (fun v => f' v = true)).card := by
    by_contra hno
    push Not at hno
    -- Remove the minimum vertex from every component K ⊆ U.
    let U' : Finset (Fin n) :=
      U.filter (fun v => ¬ (comp v ⊆ U ∧ ∀ w ∈ comp v, v ≤ w))
    have hesc : ∀ u ∈ U', ∃ w ∉ U', G'.Reachable u w := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have hnotmin : ¬ (comp u ⊆ U ∧ ∀ w ∈ comp u, u ≤ w) := (Finset.mem_filter.mp hu).2
      by_cases hsub : comp u ⊆ U
      · have hcu_ne : (comp u).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl u⟩⟩
        let w := (comp u).min' hcu_ne
        have hw_mem : w ∈ comp u := Finset.min'_mem _ hcu_ne
        have hreach : G'.Reachable u w := (Finset.mem_filter.mp hw_mem).2
        have hcomp_eq : comp w = comp u := by
          ext x
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => hreach.trans h, fun h => hreach.symm.trans h⟩
        have hw_notU' : w ∉ U' := by
          intro hw'
          apply (Finset.mem_filter.mp hw').2
          refine ⟨hcomp_eq ▸ hsub, fun x hx => ?_⟩
          rw [hcomp_eq] at hx
          exact Finset.min'_le _ x hx
        exact ⟨w, hw_notU', hreach⟩
      · rcases Finset.not_subset.mp hsub with ⟨w, hw_comp, hw_notU⟩
        exact ⟨w, fun hw' => hw_notU (Finset.mem_filter.mp hw').1,
          (Finset.mem_filter.mp hw_comp).2⟩
    rcases tseitin_sub_satisfiable G' f' U' hesc with ⟨α₁, hα₁⟩
    have hα₁_all : ∀ v ∈ U, vertexParity G' α₁ v = f' v := by
      intro v hv
      by_cases hv' : v ∈ U'
      · exact hα₁ v hv'
      · have hcond : comp v ⊆ U ∧ ∀ w ∈ comp v, v ≤ w := by
          by_contra hc; exact hv' (Finset.mem_filter.mpr ⟨hv, hc⟩)
        rcases hcond with ⟨hsub, hle⟩
        have heven_f' : Even ((comp v).filter (fun w => f' w = true)).card :=
          Nat.not_odd_iff_even.mp (hno v hv hsub)
        have heven_g := handshaking_closed G' α₁ (comp v) (hcomp_closed v)
        have hmod := parity_sum_mod_two (comp v)
          (fun w => ((G'.incidenceFinset w).filter (fun ed => α₁ (edgeCode n ed) = true)).card)
        have hv_mem : v ∈ comp v := Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl v⟩
        have hother : ∀ w ∈ (comp v).erase v, vertexParity G' α₁ w = f' w := by
          intro w hw
          have hne : w ≠ v := Finset.ne_of_mem_erase hw
          have hwc : w ∈ comp v := Finset.mem_of_mem_erase hw
          have hwU : w ∈ U := hsub hwc
          have hcomp_eq : comp w = comp v := by
            have hr : G'.Reachable v w := (Finset.mem_filter.mp hwc).2
            ext x
            simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hr.trans h, fun h => hr.symm.trans h⟩
          have hwU' : w ∈ U' := by
            refine Finset.mem_filter.mpr ⟨hwU, ?_⟩
            rintro ⟨_, hwle⟩
            have h1 : w ≤ v := hwle v (hcomp_eq ▸ hv_mem)
            have h2 : v ≤ w := hle w hwc
            exact hne (le_antisymm h1 h2)
          exact hα₁ w hwU'
        -- Compare parity of filtered sets on comp v.
        let A := (comp v).filter (fun w => vertexParity G' α₁ w = true)
        let B := (comp v).filter (fun w => f' w = true)
        have hA_even : Even A.card := by
          have hAeq : A = (comp v).filter (fun w =>
              Odd ((G'.incidenceFinset w).filter (fun ed => α₁ (edgeCode n ed) = true)).card) := by
            ext w; simp [A, vertexParity]
          rw [hAeq]
          rcases heven_g with ⟨m, hm⟩
          have : ((comp v).filter (fun w =>
              Odd ((G'.incidenceFinset w).filter (fun ed => α₁ (edgeCode n ed) = true)).card)).card % 2 = 0 := by
            omega
          exact Nat.even_iff.mpr this
        have hAe : A.erase v = B.erase v := by
          ext w
          simp only [Finset.mem_erase, A, B, Finset.mem_filter]
          constructor
          · rintro ⟨hne, hwc, hpar⟩
            exact ⟨hne, hwc, by rw [← hother w (Finset.mem_erase.mpr ⟨hne, hwc⟩)]; exact hpar⟩
          · rintro ⟨hne, hwc, hfw⟩
            exact ⟨hne, hwc, by rw [hother w (Finset.mem_erase.mpr ⟨hne, hwc⟩)]; exact hfw⟩
        by_cases h1 : vertexParity G' α₁ v = true <;> by_cases h2 : f' v = true
        · rw [h1, h2]
        · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv_mem, h1⟩
          have hvB : v ∉ B := fun h => h2 (Finset.mem_filter.mp h).2
          have hcardA : A.card = (A.erase v).card + 1 := (Finset.card_erase_add_one hvA).symm
          have hcardB : (B.erase v).card = B.card :=
            congrArg Finset.card (Finset.erase_eq_of_notMem hvB)
          rw [hAe, hcardB] at hcardA
          have hB_even : Even B.card := heven_f'
          rcases hA_even with ⟨a, ha⟩; rcases hB_even with ⟨b, hb⟩; omega
        · have hvA : v ∉ A := fun h => h1 (Finset.mem_filter.mp h).2
          have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hv_mem, h2⟩
          have hcardA : (A.erase v).card = A.card :=
            congrArg Finset.card (Finset.erase_eq_of_notMem hvA)
          have hcardB : B.card = (B.erase v).card + 1 := (Finset.card_erase_add_one hvB).symm
          rw [← hAe, hcardA] at hcardB
          have hB_even : Even B.card := heven_f'
          rcases hA_even with ⟨a, ha⟩; rcases hB_even with ⟨b, hb⟩; omega
        · have h1f := Bool.eq_false_iff.mpr h1
          have h2f := Bool.eq_false_iff.mpr h2
          rw [h1f, h2f]
    -- Now glue α₁ with α₀ on clauseVars C to get β satisfying T(U) and falsifying C.
    let β : ℕ → Bool := fun k => if k ∈ clauseVars C then α₀ k else α₁ k
    have hβU : ∀ v ∈ U, vertexParity G β v = f v := by
      intro v hv
      rw [hbridge α₁ v, hα₁_all v hv]
      simp [f']
    have hβ_sat := hUent β hβU
    exact hα₀_falsifies β (fun k hk => by simp [β, hk]) hβ_sat
  -- Extract the odd component K = comp u₀ ⊆ U, show T(K) ⊨ C, hence K = U by minimality!
  rcases hex_odd_comp with ⟨u₀, _, hKsub, hKodd⟩
  let K := comp u₀
  have hKent : TseitinEntails G f K C := by
    intro β hβK
    by_contra hnotC
    have hβ_eq : ∀ k ∈ clauseVars C, β k = α₀ k := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
      have hlF : l.eval β = false := by
        cases h : l.eval β
        · rfl
        · exfalso; exact hnotC ⟨l, hl, h⟩
      cases l with | mk lv lp =>
      cases lp with
      | true =>
          have hnotf : (⟨lv, false⟩ : Lit) ∉ C := hnot_taut ⟨lv, true⟩ hl
          simp only [Lit.eval, ↓reduceIte] at hlF
          simp [α₀, hnotf, hlF]
      | false =>
          simp only [Lit.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hlF
          simp [α₀, hl, hlF]
    have hβG' : ∀ v ∈ K, vertexParity G' β v = f' v := by
      intro v hv
      have h1 := hbridge β v
      dsimp only at h1
      have hβ_id : (fun k => if k ∈ clauseVars C then α₀ k else β k) = β := by
        funext k; by_cases hk : k ∈ clauseVars C <;> simp [hk, hβ_eq]
      rw [hβ_id, hβK v hv] at h1
      -- f v = xor (vertexParity G' β v) (wParity v) implies vertexParity G' β v = xor (f v) (wParity v)
      cases hfv : f v <;> cases hwp : wParity v <;> cases hvp : vertexParity G' β v <;>
        simp_all [f']
    have heven_g := handshaking_closed G' β K (hcomp_closed u₀)
    have hmod := parity_sum_mod_two K
      (fun v => ((G'.incidenceFinset v).filter (fun ed => β (edgeCode n ed) = true)).card)
    have hfilt : K.filter (fun v =>
        Odd ((G'.incidenceFinset v).filter (fun ed => β (edgeCode n ed) = true)).card) =
        K.filter (fun v => f' v = true) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hvK, hoddv⟩
        refine ⟨hvK, ?_⟩
        rw [← hβG' v hvK]
        exact decide_eq_true hoddv
      · rintro ⟨hvK, hfv⟩
        refine ⟨hvK, ?_⟩
        have hv := hβG' v hvK
        rw [hfv] at hv
        exact of_decide_eq_true hv
    rw [hfilt] at hmod
    have hKodd' : Odd (K.filter (fun v => f' v = true)).card := hKodd
    rcases heven_g with ⟨a, ha⟩; rcases hKodd' with ⟨b, hb⟩; omega
  have hKeq : K = U := by
    have hle := hμ_le C K hKent
    rw [← hUcard] at hle
    exact Finset.eq_of_subset_of_card_le hKsub hle
  -- Every edge in edgeBoundary G U must lie in W, since K = U is closed in G'.
  have hbd_sub : edgeBoundary G U ⊆ W := by
    intro ed hed
    rcases Finset.mem_filter.mp hed with ⟨_, u, huU, v, hvU, rfl⟩
    by_contra hnotW
    have hadj : G.Adj u v := G.mem_edgeFinset.mp (Finset.mem_filter.mp hed).1
    have hadj' : G'.Adj u v := ⟨hadj, hnotW⟩
    have huK : u ∈ K := by rwa [hKeq]
    have hvK : v ∈ K := hcomp_closed u₀ u huK v hadj'
    exact hvU (by rwa [← hKeq])
  have he_le_bd : e ≤ (edgeBoundary G U).card :=
    hexp U (by omega) (by omega)
  have hW_le_C : W.card ≤ clauseWidth C := by
    have h1 : W.card ≤ (clauseVars C).card := by
      refine Finset.card_le_card_of_injOn (edgeCode n) ?_ ?_
      · intro ed hed; exact (Finset.mem_filter.mp hed).2
      · intro a _ b _ hab; exact edgeCode_injective n hab
    exact le_trans h1 (clauseVars_card_le_width C)
  exact le_trans he_le_bd (le_trans (Finset.card_le_card hbd_sub)
    (le_trans hW_le_C (π.clause_width_le ⟨m₀, hm₀⟩)))

/-- General exponential DAG-like Resolution size lower bound for Tseitin contradictions on any
connected bounded-degree expander graph. -/
theorem tseitin_size_lower_bound {n Δ e : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    (hedge_pos : 1 ≤ G.edgeFinset.card)
    (f : Fin n → Bool) (hodd : Odd (Finset.univ.filter (fun v : Fin n => f v = true)).card)
    (hexp : ∀ U : Finset (Fin n), n / 3 < U.card → U.card ≤ 2 * n / 3 →
      e ≤ (edgeBoundary G U).card)
    (hgap : Δ + 2 ≤ e)
    (π : ResRefutation (tseitinResCNF G f)) :
    Real.exp ((((e - Δ : ℕ) : ℝ) ^ 2) / (10 * (G.edgeFinset.card : ℝ))) ≤ (π.size : ℝ) := by
  have hw_lb : e ≤ minResWidth (tseitinResCNF G f) :=
    tseitin_width_lower_bound hn G hconn f hodd hexp
  have hw_ub : cnfWidth (tseitinResCNF G f) ≤ Δ :=
    tseitinResCNF_width_le G f hdeg
  have hvars : (cnfVars (tseitinResCNF G f)).card ≤ G.edgeFinset.card :=
    tseitinResCNF_vars_card_le G f
  have hgap2 : cnfWidth (tseitinResCNF G f) + 2 ≤ minResWidth (tseitinResCNF G f) := by omega
  have hbsw := bsw_dag_size_lower_bound_of_gap hedge_pos hvars π hgap2
  refine le_trans (Real.exp_le_exp.mpr ?_) hbsw
  have hdiff : e - Δ ≤ minResWidth (tseitinResCNF G f) - cnfWidth (tseitinResCNF G f) := by omega
  have hdiffR : ((e - Δ : ℕ) : ℝ) ≤
      ((minResWidth (tseitinResCNF G f) - cnfWidth (tseitinResCNF G f) : ℕ) : ℝ) := by
    exact_mod_cast hdiff
  have hsq : ((e - Δ : ℕ) : ℝ) ^ 2 ≤
      ((minResWidth (tseitinResCNF G f) - cnfWidth (tseitinResCNF G f) : ℕ) : ℝ) ^ 2 := by
    nlinarith
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-! ### Pinsker's probabilistic existence of bounded-degree connected expanders -/

/-- Simple graph formed by the `n`-cycle together with `10` permutations on `Fin n`. -/
def permCycleGraph (n : ℕ) (πs : Fin 10 → Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val ∨
      ∃ r : Fin 10, πs r u = v ∨ πs r v = u)
  symm := ⟨fun _ _ => by
    rintro ⟨hne, h | h | ⟨r, h | h⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
    · exact ⟨hne.symm, Or.inl h⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨r, Or.inr h⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨r, Or.inl h⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPermCycleGraph (n : ℕ) (πs : Fin 10 → Equiv.Perm (Fin n)) :
    DecidableRel (permCycleGraph n πs).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val ∨
      ∃ r : Fin 10, πs r u = v ∨ πs r v = u)))

private lemma permCycleGraph_connected {n : ℕ} (hn : 2 ≤ n) (πs : Fin 10 → Equiv.Perm (Fin n)) :
    (permCycleGraph n πs).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hreach0 : ∀ (k : ℕ) (hk : k < n),
      (permCycleGraph n πs).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hadj : (permCycleGraph n πs).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
          refine ⟨(fun h => by cases h), Or.inl ?_⟩
          exact Nat.mod_eq_of_lt hk
        exact hprev.trans hadj.reachable
  exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

private lemma permCycleGraph_degree_le {n : ℕ} (hn : 2 ≤ n) (πs : Fin 10 → Equiv.Perm (Fin n))
    (v : Fin n) : (permCycleGraph n πs).degree v ≤ 22 := by
  let nextV : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prevV : Fin n := ⟨(v.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  let S : Finset (Fin n) :=
    {nextV, prevV} ∪ Finset.univ.image (fun r : Fin 10 => πs r v) ∪
      Finset.univ.image (fun r : Fin 10 => (πs r).symm v)
  have hsub : (permCycleGraph n πs).neighborFinset v ⊆ S := by
    intro w hw
    have hadj : (permCycleGraph n πs).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases hadj with ⟨_, h1 | h2 | ⟨r, h3 | h4⟩⟩
    · have hwn : w = nextV := Fin.ext h1.symm
      subst hwn
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    · have hwp : w = prevV := by
        apply Fin.ext
        dsimp only [prevV]
        have hlt := w.isLt
        by_cases hw0 : w.val + 1 = n
        · rw [hw0, Nat.mod_self] at h2
          rw [← h2]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have : v.val + n - 1 = w.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      subst hwp
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h3⟩))
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩)
      rw [← h4, Equiv.symm_apply_apply]
  have hcard : S.card ≤ 22 := by
    dsimp only [S]
    have h1 := Finset.card_union_le
      ({nextV, prevV} ∪ Finset.univ.image (fun r : Fin 10 => πs r v))
      (Finset.univ.image (fun r : Fin 10 => (πs r).symm v))
    have h2 := Finset.card_union_le ({nextV, prevV} : Finset (Fin n))
      (Finset.univ.image (fun r : Fin 10 => πs r v))
    have h3 : ({nextV, prevV} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have h4 : (Finset.univ.image (fun r : Fin 10 => πs r v)).card ≤ 10 :=
      le_trans Finset.card_image_le (by simp)
    have h5 : (Finset.univ.image (fun r : Fin 10 => (πs r).symm v)).card ≤ 10 :=
      le_trans Finset.card_image_le (by simp)
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_card hsub) hcard

private lemma permCycleGraph_edgeFinset_card_le {n : ℕ} (hn : 2 ≤ n)
    (πs : Fin 10 → Equiv.Perm (Fin n)) :
    (permCycleGraph n πs).edgeFinset.card ≤ 11 * n := by
  have hhand := (permCycleGraph n πs).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, (permCycleGraph n πs).degree v ≤ 22 * n := by
    calc
      ∑ v : Fin n, (permCycleGraph n πs).degree v
          ≤ ∑ _v : Fin n, 22 := Finset.sum_le_sum fun v _ => permCycleGraph_degree_le hn πs v
      _ = 22 * n := by simp [mul_comm]
  omega

private lemma permCycleGraph_edgeFinset_pos {n : ℕ} (hn : 2 ≤ n)
    (πs : Fin 10 → Equiv.Perm (Fin n)) :
    1 ≤ (permCycleGraph n πs).edgeFinset.card := by
  have hadj : (permCycleGraph n πs).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    refine ⟨(fun h => by cases h), Or.inl ?_⟩
    exact Nat.mod_eq_of_lt (show 0 + 1 < n by omega)
  exact Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
    (permCycleGraph n πs).mem_edgeFinset.mpr hadj⟩

private lemma permCycleGraph_boundary_ge {n : ℕ} (πs : Fin 10 → Equiv.Perm (Fin n))
    (U : Finset (Fin n)) (r : Fin 10) :
    (U.filter (fun u => πs r u ∉ U)).card ≤ (edgeBoundary (permCycleGraph n πs) U).card := by
  refine Finset.card_le_card_of_injOn (fun u => s(u, πs r u)) ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huU, hnotU⟩
    have hne : u ≠ πs r u := fun h => hnotU (h ▸ huU)
    have hadj : (permCycleGraph n πs).Adj u (πs r u) :=
      ⟨hne, Or.inr (Or.inr ⟨r, Or.inl rfl⟩)⟩
    exact Finset.mem_filter.mpr
      ⟨(permCycleGraph n πs).mem_edgeFinset.mpr hadj, u, huU, πs r u, hnotU, rfl⟩
  · intro a ha b hb hab
    have haU : a ∈ U := (Finset.mem_filter.mp ha).1
    have hbnot : πs r b ∉ U := (Finset.mem_filter.mp hb).2
    have hmem : a ∈ s(b, πs r b) := by
      dsimp only at hab
      rw [← hab]
      exact Sym2.mem_mk_left a (πs r a)
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rfl
    · exact absurd haU hbnot

/-- Elementary lower bound `2 ^ k ≤ Nat.choose n k` whenever `2 * k ≤ n`. -/
private lemma two_pow_le_choose {n k : ℕ} (hk : 2 * k ≤ n) : 2 ^ k ≤ Nat.choose n k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have hn1 : 1 ≤ n := by omega
      have hprev : 2 ^ k ≤ Nat.choose (n - 1) k := ih (by omega)
      have hid : n * Nat.choose (n - 1) k = Nat.choose n (k + 1) * (k + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 by omega)
        have hsub : n - 1 - k = n - (k + 1) := by omega
        rw [hsub] at h2
        have hnfact : n.factorial = n * (n - 1).factorial := by
          cases n with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        have hmul_eq : (n * Nat.choose (n - 1) k) * (k.factorial * (n - (k + 1)).factorial) =
            (Nat.choose n (k + 1) * (k + 1)) * (k.factorial * (n - (k + 1)).factorial) := by
          have hkfact : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
          calc
            (n * Nat.choose (n - 1) k) * (k.factorial * (n - (k + 1)).factorial)
                = n * (Nat.choose (n - 1) k * k.factorial * (n - (k + 1)).factorial) := by ring
            _ = n * (n - 1).factorial := by rw [h2]
            _ = n.factorial := hnfact.symm
            _ = Nat.choose n (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial := h1.symm
            _ = (Nat.choose n (k + 1) * (k + 1)) * (k.factorial * (n - (k + 1)).factorial) := by
                  rw [hkfact]; ring
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - (k + 1)))) hmul_eq
      have hmul : 2 ^ (k + 1) * (k + 1) ≤ Nat.choose n (k + 1) * (k + 1) := by
        rw [← hid]
        calc
          2 ^ (k + 1) * (k + 1) = (2 * (k + 1)) * 2 ^ k := by ring
          _ ≤ n * Nat.choose (n - 1) k := Nat.mul_le_mul hk hprev
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

/-- Fiber cardinality of `π ↦ U.image π` on `Equiv.Perm (Fin n)`:
every `k`-element subset `T ⊆ Fin n` has exactly `k! * (n - k)!` permutations mapping `U` onto `T`. -/
private lemma card_perm_image_eq {n : ℕ} (U T : Finset (Fin n)) (hcard : T.card = U.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => U.image π = T)).card =
      U.card.factorial * (n - U.card).factorial := by
  classical
  have hUc_card : Uᶜ.card = n - U.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hTc_card : Tᶜ.card = Uᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hcard]
  -- Pick a fixed bijection σ₀ mapping U onto T and Uᶜ onto Tᶜ.
  let eU : { x : Fin n // x ∈ U } ≃ { y : Fin n // y ∈ T } :=
    Fintype.equivOfCardEq (by simp [hcard])
  let eUc : { x : Fin n // x ∈ Uᶜ } ≃ { y : Fin n // y ∈ Tᶜ } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hTc_card.symm)
  -- Bijection between `{ π | U.image π = T }` and `Equiv.Perm {x // x ∈ U} × Equiv.Perm {x // x ∈ Uᶜ}`.
  let toPair : { π : Equiv.Perm (Fin n) // U.image π = T } →
      Equiv.Perm { x : Fin n // x ∈ U } × Equiv.Perm { x : Fin n // x ∈ Uᶜ } := fun ⟨π, hπ⟩ =>
    ( { toFun := fun x => eU.symm ⟨π x.1, hπ ▸ Finset.mem_image_of_mem π x.2⟩
        invFun := fun x => ⟨π.symm (eU x).1, by
          have hmem : (eU x).1 ∈ U.image π := hπ.symm ▸ (eU x).2
          rcases Finset.mem_image.mp hmem with ⟨u, hu, huq⟩
          have : π.symm (eU x).1 = u := by rw [← huq, Equiv.symm_apply_apply]
          exact this ▸ hu⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by
          dsimp only
          simp only [Equiv.apply_symm_apply, Subtype.coe_eta, Equiv.symm_apply_apply]) },
      { toFun := fun x => eUc.symm ⟨π x.1, by
          rw [Finset.mem_compl]
          intro hT
          rw [← hπ] at hT
          rcases Finset.mem_image.mp hT with ⟨u, hu, huq⟩
          have : u = x.1 := π.injective huq
          exact (Finset.mem_compl.mp x.2) (this ▸ hu)⟩
        invFun := fun x => ⟨π.symm (eUc x).1, by
          rw [Finset.mem_compl]
          intro hU
          have him : (eUc x).1 ∈ U.image π :=
            Finset.mem_image.mpr ⟨π.symm (eUc x).1, hU, by simp⟩
          rw [hπ] at him
          exact (Finset.mem_compl.mp (eUc x).2) him⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by
          dsimp only
          simp only [Equiv.apply_symm_apply, Subtype.coe_eta, Equiv.symm_apply_apply]) } )
  let ofPair : Equiv.Perm { x : Fin n // x ∈ U } × Equiv.Perm { x : Fin n // x ∈ Uᶜ } →
      { π : Equiv.Perm (Fin n) // U.image π = T } := fun ⟨p₁, p₂⟩ =>
    ⟨ { toFun := fun x => if hx : x ∈ U then (eU (p₁ ⟨x, hx⟩)).1
          else (eUc (p₂ ⟨x, Finset.mem_compl.mpr hx⟩)).1
        invFun := fun y => if hy : y ∈ T then (p₁.symm (eU.symm ⟨y, hy⟩)).1
          else (p₂.symm (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩)).1
        left_inv := fun x => by
          by_cases hx : x ∈ U
          · have hy : (eU (p₁ ⟨x, hx⟩)).1 ∈ T := (eU (p₁ ⟨x, hx⟩)).2
            simp [hx, hy]
          · have hy : (eUc (p₂ ⟨x, Finset.mem_compl.mpr hx⟩)).1 ∉ T :=
              Finset.mem_compl.mp (eUc (p₂ ⟨x, Finset.mem_compl.mpr hx⟩)).2
            simp [hx, hy]
        right_inv := fun y => by
          by_cases hy : y ∈ T
          · have hx : (p₁.symm (eU.symm ⟨y, hy⟩)).1 ∈ U := (p₁.symm (eU.symm ⟨y, hy⟩)).2
            simp [hy, hx]
          · have hx : (p₂.symm (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩)).1 ∉ U :=
              Finset.mem_compl.mp (p₂.symm (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩)).2
            simp [hy, hx] },
      by
        ext y
        simp only [Finset.mem_image, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [hx, ↓reduceDIte]
          exact (eU (p₁ ⟨x, hx⟩)).2
        · intro hy
          refine ⟨(p₁.symm (eU.symm ⟨y, hy⟩)).1, (p₁.symm (eU.symm ⟨y, hy⟩)).2, ?_⟩
          have hx := (p₁.symm (eU.symm ⟨y, hy⟩)).2
          simp [hx] ⟩
  have hequiv : { π : Equiv.Perm (Fin n) // U.image π = T } ≃
      Equiv.Perm { x : Fin n // x ∈ U } × Equiv.Perm { x : Fin n // x ∈ Uᶜ } :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro x
        dsimp only [toPair, ofPair, Equiv.coe_fn_mk]
        by_cases hx : x ∈ U <;> simp [hx]
      right_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext <;> (apply Equiv.ext; intro x; apply Subtype.ext)
        · dsimp only [toPair, ofPair, Equiv.coe_fn_mk]
          simp [x.2]
        · dsimp only [toPair, ofPair, Equiv.coe_fn_mk]
          have hnot : x.1 ∉ U := Finset.mem_compl.mp x.2
          simp [hnot] }
  have h1 : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => U.image π = T)).card =
      Fintype.card { π : Equiv.Perm (Fin n) // U.image π = T } := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_coe, hUc_card]

/-- Number of `k`-subsets `T ⊆ Fin n` with `(T \ U).card = j` is `C(k, j) * C(n - k, j)`. -/
private lemma card_subsets_sdiff_eq {n : ℕ} (U : Finset (Fin n)) (j : ℕ) :
    (Finset.univ.filter (fun T : Finset (Fin n) => T.card = U.card ∧ (T \ U).card = j)).card =
      Nat.choose U.card j * Nat.choose (n - U.card) j := by
  classical
  -- Map T ↦ (U \ T, T \ U), which is a bijection with (U.powersetCard j) × (Uᶜ.powersetCard j).
  let f : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun T => (U \ T, T \ U)
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun T : Finset (Fin n) => T.card = U.card ∧ (T \ U).card = j)
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    U.powersetCard j ×ˢ Uᶜ.powersetCard j
  have hbij : S.card = P.card := by
    refine Finset.card_bij (fun T _ => f T) ?_ ?_ ?_
    · intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨hTcard, hsdiff⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨?_, hsdiff⟩⟩
      · dsimp only [f]
        have h1 := Finset.card_sdiff_add_card_inter U T
        have h2 := Finset.card_sdiff_add_card_inter T U
        rw [Finset.inter_comm] at h2
        omega
      · intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro T₁ _ T₂ _ hfeq
      have h1 : U \ T₁ = U \ T₂ := congrArg Prod.fst hfeq
      have h2 : T₁ \ U = T₂ \ U := congrArg Prod.snd hfeq
      ext x
      by_cases hx : x ∈ U
      · have := Finset.ext_iff.mp h1 x
        simp only [Finset.mem_sdiff, hx, true_and] at this
        tauto
      · have := Finset.ext_iff.mp h2 x
        simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at this
        exact this
    · intro ⟨A, B⟩ hAB
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
      let T := (U \ A) ∪ B
      have hdisj : Disjoint (U \ A) B := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_compl.mp (hBsub hx2)) (Finset.mem_sdiff.mp hx1).1
      have hUT : U \ T = A := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_union]
        by_cases hxA : x ∈ A
        · have hxU : x ∈ U := hAsub hxA
          have hxB : x ∉ B := fun h => (Finset.mem_compl.mp (hBsub h)) hxU
          simp [hxA, hxU, hxB]
        · simp [hxA]; tauto
      have hTU : T \ U = B := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_union]
        by_cases hxB : x ∈ B
        · have hxU : x ∉ U := Finset.mem_compl.mp (hBsub hxB)
          simp [hxB, hxU]
        · simp [hxB]; tauto
      have hTcard : T.card = U.card := by
        dsimp only at hAcard hBcard hAsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAsub, hAcard, hBcard]
        have hle : A.card ≤ U.card := Finset.card_le_card hAsub
        omega
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTcard, hTU ▸ hBcard⟩,
        Prod.ext hUT hTU⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin]

/-- Pinsker's counting bound: for every `n ≥ 200`, there exists a connected simple graph on
`Fin n` with max degree `≤ 22`, at most `11 * n` edges, and balanced edge expansion `≥ n / 64`. -/
theorem exists_connected_expander {n : ℕ} (hn : 200 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v : Fin n, G.degree v ≤ 22) ∧
      1 ≤ G.edgeFinset.card ∧
      G.edgeFinset.card ≤ 11 * n ∧
      (∀ U : Finset (Fin n), n / 3 < U.card → U.card ≤ 2 * n / 3 →
        n / 64 ≤ (edgeBoundary G U).card) := by
  classical
  let t := n / 64
  -- A permutation π is bad for U if |(U.image π) \ U| < t.
  let BadPerm (U : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (U.filter (fun u => π u ∉ U)).card < t)
  have hBad_bound : ∀ U : Finset (Fin n), n / 3 ≤ U.card → 2 * U.card ≤ n →
      (BadPerm U).card ^ 10 * 2 ^ n < (n.factorial) ^ 10 := by
    intro U hk_lb hk_ub
    set k := U.card
    -- Exact count of BadPerm U via fibers over T = U.image π.
    have hfilt_eq : ∀ π : Equiv.Perm (Fin n),
        (U.filter (fun u => π u ∉ U)).card = (U.image π \ U).card := by
      intro π
      refine Finset.card_bij (fun u _ => π u) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huU, hnot⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem π huU, hnot⟩
      · intro a _ b _ hab; exact π.injective hab
      · intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyI, hynot⟩
        rcases Finset.mem_image.mp hyI with ⟨u, huU, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨huU, hynot⟩, rfl⟩
    let GoodT : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun T : Finset (Fin n) => T.card = k ∧ (T \ U).card < t)
    have hBad_eq : (BadPerm U).card = GoodT.card * (k.factorial * (n - k).factorial) := by
      have hmaps : ∀ π ∈ BadPerm U, U.image π ∈ GoodT := by
        intro π hπ
        have hlt : (U.image π \ U).card < t := by
          rw [← hfilt_eq π]; exact (Finset.mem_filter.mp hπ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_image_of_injective U π.injective, hlt⟩
      have hcard_sum := Finset.card_eq_sum_card_fiberwise hmaps
      rw [hcard_sum]
      have hfib : ∀ T ∈ GoodT,
          ((BadPerm U).filter (fun π : Equiv.Perm (Fin n) => U.image π = T)).card =
            k.factorial * (n - k).factorial := by
        intro T hT
        rcases (Finset.mem_filter.mp hT).2 with ⟨hTc, hTsdiff⟩
        have hfeq : (BadPerm U).filter (fun π : Equiv.Perm (Fin n) => U.image π = T) =
            Finset.univ.filter (fun π : Equiv.Perm (Fin n) => U.image π = T) := by
          ext π
          simp only [BadPerm, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩; rw [hfilt_eq π, h]; exact hTsdiff
        rw [hfeq]
        exact card_perm_image_eq U T hTc
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hGoodT_eq : GoodT.card = ∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j := by
      have hmaps : ∀ T ∈ GoodT, (T \ U).card ∈ Finset.range t := fun T hT =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hT).2.2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hfeq : GoodT.filter (fun T => (T \ U).card = j) =
          Finset.univ.filter (fun T : Finset (Fin n) => T.card = k ∧ (T \ U).card = j) := by
        ext T
        simp only [GoodT, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Finset.mem_range.mp hj⟩, h2⟩
      rw [hfeq]
      exact card_subsets_sdiff_eq U j
    -- Bound GoodT.card < 2 ^ a where a = 10 * t + n / 16 + 1 via (1 + 1/32)^n.
    let a := 10 * t + n / 16 + 1
    have hGoodT_lt : GoodT.card < 2 ^ a := by
      suffices hR : (GoodT.card : ℝ) < (2 : ℝ) ^ a by exact_mod_cast hR
      rw [hGoodT_eq]
      have hsum_le :
          ((∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j : ℕ) : ℝ) ≤
            (32 : ℝ) ^ (2 * t) * ((33 : ℝ) / 32) ^ n := by
        have hbin1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * ((1 : ℝ) / 32) ^ j =
            ((33 : ℝ) / 32) ^ k := by
          have h := add_pow ((1 : ℝ) / 32) (1 : ℝ) k
          norm_num at h
          rw [h]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hbin2 : ∑ j ∈ Finset.range (n - k + 1), (Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ j =
            ((33 : ℝ) / 32) ^ (n - k) := by
          have h := add_pow ((1 : ℝ) / 32) (1 : ℝ) (n - k)
          norm_num at h
          rw [h]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hprod :
            ∑ j ∈ Finset.range t,
              (Nat.choose k j : ℝ) * (Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ (2 * j) ≤
            ((33 : ℝ) / 32) ^ n := by
          have ht_le_k : t ≤ k + 1 := by omega
          have ht_le_nk : t ≤ n - k + 1 := by omega
          have h1 : ∑ j ∈ Finset.range t,
              ((Nat.choose k j : ℝ) * ((1 : ℝ) / 32) ^ j) *
              ((Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ j) ≤
            (∑ j ∈ Finset.range t, (Nat.choose k j : ℝ) * ((1 : ℝ) / 32) ^ j) *
            (∑ j ∈ Finset.range t, (Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ j) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_le_sum fun j hj => ?_
            exact Finset.single_le_sum
              (f := fun j₁ => ((Nat.choose k j : ℝ) * ((1 : ℝ) / 32) ^ j) *
                ((Nat.choose (n - k) j₁ : ℝ) * ((1 : ℝ) / 32) ^ j₁))
              (fun i _ => by positivity) hj
          have h2 : ∑ j ∈ Finset.range t, (Nat.choose k j : ℝ) * ((1 : ℝ) / 32) ^ j ≤
              ((33 : ℝ) / 32) ^ k := by
            rw [← hbin1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht_le_k)
              (fun _ _ _ => by positivity)
          have h3 : ∑ j ∈ Finset.range t, (Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ j ≤
              ((33 : ℝ) / 32) ^ (n - k) := by
            rw [← hbin2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht_le_nk)
              (fun _ _ _ => by positivity)
          have h4 : ((33 : ℝ) / 32) ^ k * ((33 : ℝ) / 32) ^ (n - k) = ((33 : ℝ) / 32) ^ n := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hrewrite :
              ∑ j ∈ Finset.range t,
                (Nat.choose k j : ℝ) * (Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ (2 * j) =
              ∑ j ∈ Finset.range t,
                ((Nat.choose k j : ℝ) * ((1 : ℝ) / 32) ^ j) *
                ((Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [two_mul, pow_add]; ring
          rw [hrewrite]
          exact le_trans h1 (by
            rw [← h4]
            exact mul_le_mul h2 h3
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
        have hstep :
            ((∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j : ℕ) : ℝ) *
              ((1 : ℝ) / 32) ^ (2 * t) ≤
            ∑ j ∈ Finset.range t,
              (Nat.choose k j : ℝ) * (Nat.choose (n - k) j : ℝ) * ((1 : ℝ) / 32) ^ (2 * j) := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjlt : 2 * j ≤ 2 * t := by have := Finset.mem_range.mp hj; omega
          have hpow : ((1 : ℝ) / 32) ^ (2 * t) ≤ ((1 : ℝ) / 32) ^ (2 * j) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hjlt
          exact mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hcomb := le_trans hstep hprod
        have hinv : ((1 : ℝ) / 32) ^ (2 * t) * (32 : ℝ) ^ (2 * t) = 1 := by
          rw [← mul_pow]; norm_num
        have hpos32 : (0 : ℝ) ≤ (32 : ℝ) ^ (2 * t) := by positivity
        calc
          ((∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j : ℕ) : ℝ)
              = ((∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j : ℕ) : ℝ) *
                  (((1 : ℝ) / 32) ^ (2 * t) * (32 : ℝ) ^ (2 * t)) := by rw [hinv, mul_one]
          _ = (((∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j : ℕ) : ℝ) *
                  ((1 : ℝ) / 32) ^ (2 * t)) * (32 : ℝ) ^ (2 * t) := by ring
          _ ≤ ((33 : ℝ) / 32) ^ n * (32 : ℝ) ^ (2 * t) := mul_le_mul_of_nonneg_right hcomb hpos32
          _ = (32 : ℝ) ^ (2 * t) * ((33 : ℝ) / 32) ^ n := by ring
      have h33_16 : ((33 : ℝ) / 32) ^ 16 < 2 := by norm_num
      have h33_n : ((33 : ℝ) / 32) ^ n < (2 : ℝ) ^ (n / 16 + 1) := by
        have hdiv : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
        have hmod : n % 16 < 16 := Nat.mod_lt n (by omega)
        calc
          ((33 : ℝ) / 32) ^ n
              = (((33 : ℝ) / 32) ^ 16) ^ (n / 16) * ((33 : ℝ) / 32) ^ (n % 16) := by
                  conv_lhs => rw [hdiv, pow_add, pow_mul]
          _ ≤ (2 : ℝ) ^ (n / 16) * ((33 : ℝ) / 32) ^ (n % 16) :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by positivity) (le_of_lt h33_16) _) (by positivity)
          _ < (2 : ℝ) ^ (n / 16) * ((33 : ℝ) / 32) ^ 16 := by
                  have hlt : ((33 : ℝ) / 32) ^ (n % 16) < ((33 : ℝ) / 32) ^ 16 :=
                    pow_lt_pow_right₀ (by norm_num) hmod
                  exact mul_lt_mul_of_pos_left hlt (by positivity)
          _ < (2 : ℝ) ^ (n / 16) * 2 := mul_lt_mul_of_pos_left h33_16 (by positivity)
          _ = (2 : ℝ) ^ (n / 16 + 1) := by rw [pow_succ]
      have h32_eq : (32 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (10 * t) := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul, show 5 * (2 * t) = 10 * t by ring]
      calc
        ((∑ j ∈ Finset.range t, Nat.choose k j * Nat.choose (n - k) j : ℕ) : ℝ)
            ≤ (32 : ℝ) ^ (2 * t) * ((33 : ℝ) / 32) ^ n := hsum_le
        _ < (2 : ℝ) ^ (10 * t) * (2 : ℝ) ^ (n / 16 + 1) := by
              rw [h32_eq]
              exact mul_lt_mul_of_pos_left h33_n (by positivity)
        _ = (2 : ℝ) ^ a := by dsimp only [a]; rw [← pow_add, ← add_assoc]
    -- Combine hBad_eq, C(n, k) * k! * (n - k)! = n!, and 2 ^ k ≤ C(n, k).
    have hchoose_id : Nat.choose n k * (k.factorial * (n - k).factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      linarith
    have hbad_mul : (BadPerm U).card * 2 ^ k < n.factorial * 2 ^ a := by
      calc
        (BadPerm U).card * 2 ^ k
            ≤ (BadPerm U).card * Nat.choose n k := Nat.mul_le_mul_left _ (two_pow_le_choose hk_ub)
        _ = GoodT.card * (Nat.choose n k * (k.factorial * (n - k).factorial)) := by
              rw [hBad_eq]; ring
        _ = GoodT.card * n.factorial := by rw [hchoose_id]
        _ < 2 ^ a * n.factorial := Nat.mul_lt_mul_of_pos_right hGoodT_lt (Nat.factorial_pos n)
        _ = n.factorial * 2 ^ a := by ring
    have ha_le_k : a ≤ k := by dsimp [a, t]; omega
    have hbad_shift : (BadPerm U).card * 2 ^ (k - a) < n.factorial := by
      have h1 : (BadPerm U).card * 2 ^ (k - a) * 2 ^ a < n.factorial * 2 ^ a := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ha_le_k]
        exact hbad_mul
      exact Nat.lt_of_mul_lt_mul_right h1
    have hpow10 : ((BadPerm U).card * 2 ^ (k - a)) ^ 10 < (n.factorial) ^ 10 :=
      Nat.pow_lt_pow_left hbad_shift (by decide)
    rw [mul_pow, ← pow_mul] at hpow10
    have hexp_ge : n ≤ (k - a) * 10 := by dsimp [a, t]; omega
    have h2n_le : 2 ^ n ≤ 2 ^ ((k - a) * 10) := Nat.pow_le_pow_right (by omega) hexp_ge
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h2n_le) hpow10
  -- Union bound over all balanced subsets U with n / 3 ≤ U.card and 2 * U.card ≤ n.
  let Bal : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun U : Finset (Fin n) => n / 3 ≤ U.card ∧ 2 * U.card ≤ n)
  let AllBad : Finset (Fin 10 → Equiv.Perm (Fin n)) :=
    Bal.biUnion (fun U => Finset.univ.filter (fun πs : Fin 10 → Equiv.Perm (Fin n) =>
      ∀ r : Fin 10, πs r ∈ BadPerm U))
  have hAllBad_lt : AllBad.card < (Finset.univ : Finset (Fin 10 → Equiv.Perm (Fin n))).card := by
    have hcard_univ : (Finset.univ : Finset (Fin 10 → Equiv.Perm (Fin n))).card = (n.factorial) ^ 10 := by
      simp [Fintype.card_perm]
    rw [hcard_univ]
    have h1 : AllBad.card ≤ ∑ U ∈ Bal,
        (Finset.univ.filter (fun πs : Fin 10 → Equiv.Perm (Fin n) =>
          ∀ r : Fin 10, πs r ∈ BadPerm U)).card := Finset.card_biUnion_le
    have h2 : ∀ U ∈ Bal,
        (Finset.univ.filter (fun πs : Fin 10 → Equiv.Perm (Fin n) =>
          ∀ r : Fin 10, πs r ∈ BadPerm U)).card = (BadPerm U).card ^ 10 := by
      intro U _
      have heq : Finset.univ.filter (fun πs : Fin 10 → Equiv.Perm (Fin n) =>
          ∀ r : Fin 10, πs r ∈ BadPerm U) =
          Fintype.piFinset (fun _ : Fin 10 => BadPerm U) := by
        ext πs; simp
      rw [heq, Fintype.card_piFinset]
      simp
    rw [Finset.sum_congr rfl h2] at h1
    have hBal_le : Bal.card ≤ 2 ^ n := by
      have := Finset.card_le_univ Bal
      simpa [Fintype.card_finset] using this
    by_cases hBal_empty : Bal = ∅
    · rw [hBal_empty, Finset.sum_empty] at h1
      exact lt_of_le_of_lt h1 (pow_pos (Nat.factorial_pos n) 10)
    · have hBal_pos : 0 < Bal.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBal_empty)
      have hmul_lt : (∑ U ∈ Bal, (BadPerm U).card ^ 10) * 2 ^ n < Bal.card * (n.factorial) ^ 10 := by
        rw [Finset.sum_mul]
        calc
          ∑ U ∈ Bal, (BadPerm U).card ^ 10 * 2 ^ n
              < ∑ _U ∈ Bal, (n.factorial) ^ 10 := by
                  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hBal_empty) ?_
                  intro U hU
                  rcases (Finset.mem_filter.mp hU).2 with ⟨hlb, hub⟩
                  exact hBad_bound U hlb hub
          _ = Bal.card * (n.factorial) ^ 10 := by rw [Finset.sum_const, smul_eq_mul]
      have h3 : (∑ U ∈ Bal, (BadPerm U).card ^ 10) * 2 ^ n < (n.factorial) ^ 10 * 2 ^ n :=
        lt_of_lt_of_le hmul_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hBal_le)
      exact lt_of_le_of_lt h1 (Nat.lt_of_mul_lt_mul_right h3)
  have hex_good : ∃ πs : Fin 10 → Equiv.Perm (Fin n), πs ∉ AllBad := by
    have hss : AllBad ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => by rw [h] at hAllBad_lt; exact lt_irrefl _ hAllBad_lt⟩
    rcases Finset.exists_of_ssubset hss with ⟨πs, _, hnot⟩
    exact ⟨πs, hnot⟩
  rcases hex_good with ⟨πs, hπs⟩
  refine ⟨permCycleGraph n πs, inferInstance, permCycleGraph_connected (by omega) πs,
    permCycleGraph_degree_le (by omega) πs, permCycleGraph_edgeFinset_pos (by omega) πs,
    permCycleGraph_edgeFinset_card_le (by omega) πs, ?_⟩
  intro U hlb hub
  by_cases hhalf : 2 * U.card ≤ n
  · have hUbal : U ∈ Bal := Finset.mem_filter.mpr ⟨Finset.mem_univ U, by omega, hhalf⟩
    have hnot_all : ¬ ∀ r : Fin 10, πs r ∈ BadPerm U := by
      intro hall
      exact hπs (Finset.mem_biUnion.mpr ⟨U, hUbal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩)
    push Not at hnot_all
    rcases hnot_all with ⟨r, hr⟩
    have hge : t ≤ (U.filter (fun u => πs r u ∉ U)).card := by
      by_contra hlt; push Not at hlt
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact le_trans hge (permCycleGraph_boundary_ge πs U r)
  · -- Pass to Uᶜ, which satisfies n / 3 ≤ Uᶜ.card and 2 * Uᶜ.card ≤ n.
    have hUc_card : Uᶜ.card = n - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hUc_bal : Uᶜ ∈ Bal := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hnot_all : ¬ ∀ r : Fin 10, πs r ∈ BadPerm Uᶜ := by
      intro hall
      exact hπs (Finset.mem_biUnion.mpr ⟨Uᶜ, hUc_bal, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩)
    push Not at hnot_all
    rcases hnot_all with ⟨r, hr⟩
    have hge : t ≤ (Uᶜ.filter (fun u => πs r u ∉ Uᶜ)).card := by
      by_contra hlt; push Not at hlt
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    rw [← edgeBoundary_compl]
    exact le_trans hge (permCycleGraph_boundary_ge πs Uᶜ r)

/-! ### Unconditional exponential DAG Resolution size lower bound -/

/-- Unconditional exponential DAG-like Resolution size lower bound (Ben-Sasson–Wigderson 2001 /
Urquhart 1987): for every `n ≥ 2816`, there exists an unsatisfiable `CookLevin.CNF` formula `φ`
with constant clause width `≤ 22` on at most `11 * n` variables such that:
- `minResWidth (toResCNF φ) ≥ n / 64` (linear width lower bound), and
- every DAG-like Resolution refutation `π` of `toResCNF φ` has size
  `S(π) ≥ exp(n / 3300000)`. -/
theorem exists_bounded_width_cnf_exp_resolution_lower_bound {n : ℕ} (hn : 2816 ≤ n) :
    ∃ φ : CNF,
      ¬ φ.Satisfiable ∧
      cnfWidth (toResCNF φ) ≤ 22 ∧
      (cnfVars (toResCNF φ)).card ≤ 11 * n ∧
      n / 64 ≤ minResWidth (toResCNF φ) ∧
      ∀ π : ResRefutation (toResCNF φ),
        Real.exp ((n : ℝ) / 3300000) ≤ (π.size : ℝ) := by
  classical
  rcases exists_connected_expander (show 200 ≤ n by omega) with
    ⟨G, instDec, hconn, hdeg, hedge_pos, hedge_le, hexp⟩
  let f : Fin n → Bool := fun v => decide (v.val = 0)
  have hodd : Odd (Finset.univ.filter (fun v : Fin n => f v = true)).card := by
    have hfilt : Finset.univ.filter (fun v : Fin n => f v = true) = {⟨0, by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f,
        decide_eq_true_eq]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [hfilt, Finset.card_singleton]
    exact ⟨0, rfl⟩
  let φ : CNF := tseitinCNF G f
  have hbridge : toResCNF φ = tseitinResCNF G f := toResCNF_tseitinCNF G f
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← toResCNF_satisfiable_iff, hbridge]
    exact tseitin_unsatisfiable G f hodd
  · rw [hbridge]
    exact tseitinResCNF_width_le G f hdeg
  · rw [hbridge]
    exact le_trans (tseitinResCNF_vars_card_le G f) hedge_le
  · rw [hbridge]
    exact tseitin_width_lower_bound (by omega) G hconn f hodd hexp
  · intro π
    let π' : ResRefutation (tseitinResCNF G f) := π.castCNF hbridge
    have hsz : π'.size = π.size := ResRefutation.castCNF_size hbridge π
    rw [← hsz]
    have hgap : 22 + 2 ≤ n / 64 := by omega
    have hts := tseitin_size_lower_bound (by omega) G hconn hdeg hedge_pos f hodd hexp hgap π'
    refine le_trans (Real.exp_le_exp.mpr ?_) hts
    -- Show n / 3300000 ≤ (n / 64 - 22)^2 / (10 * G.edgeFinset.card).
    have hdiff_nat : n / 128 ≤ n / 64 - 22 := by omega
    have h128_real : (n : ℝ) ≤ 128 * ((n / 128 : ℕ) : ℝ) + 128 := by
      have hq : n < 128 * (n / 128) + 128 := by omega
      have hqR : (n : ℝ) < (128 * (n / 128) + 128 : ℕ) := by exact_mod_cast hq
      push_cast at hqR; linarith
    -- For n ≥ 2816, n / 128 ≥ 22, so (n : ℝ) / 140 ≤ (n / 128 : ℕ) ≤ n / 64 - 22.
    have hdiff_real : (n : ℝ) / 140 ≤ ((n / 64 - 22 : ℕ) : ℝ) := by
      have h1 : n ≤ 140 * (n / 128) := by omega
      have h1R : (n : ℝ) ≤ 140 * ((n / 128 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2R : ((n / 128 : ℕ) : ℝ) ≤ ((n / 64 - 22 : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
      linarith
    have hedge_real : (G.edgeFinset.card : ℝ) ≤ 11 * (n : ℝ) := by exact_mod_cast hedge_le
    have hedge_posR : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge_pos
    have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((n : ℝ) / 140) ^ 2 ≤ ((n / 64 - 22 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith

/-! ### Concrete non-vacuous witnesses for small `n` -/

/-- Concrete unsatisfiable Tseitin formula on the triangle `K_3` (`Fin 3`, odd charge at vertex `0`)
with an explicit `CookLevin.CNF` unsatisfiability proof and concrete Resolution refutation witness. -/
theorem witness_tseitin_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let f : Fin 3 → Bool := fun v => decide (v.val = 0)
    let φ : CNF := tseitinCNF G f
    ¬ φ.Satisfiable ∧
    cnfWidth (toResCNF φ) ≤ 2 ∧
    Nonempty (TreeResDerivation (toResCNF φ) ∅) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let f : Fin 3 → Bool := fun v => decide (v.val = 0)
  have hodd : Odd (Finset.univ.filter (fun v : Fin 3 => f v = true)).card := by
    have : (Finset.univ.filter (fun v : Fin 3 => f v = true)).card = 1 := by decide
    rw [this]; exact ⟨0, rfl⟩
  have hunsat : ¬ CNFSatisfiable (tseitinResCNF G f) := tseitin_unsatisfiable G f hodd
  have hdeg : ∀ v : Fin 3, G.degree v ≤ 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [← toResCNF_satisfiable_iff, toResCNF_tseitinCNF]; exact hunsat
  · rw [toResCNF_tseitinCNF]; exact tseitinResCNF_width_le G f hdeg
  · rw [toResCNF_tseitinCNF]; exact resolution_complete_tree hunsat

/-- Concrete non-vacuous width-gap witness on `K_4` (`Fin 4`, odd charge at vertex `0`):
initial width is `≤ 3`, while `minResWidth ≥ 4` (strictly exceeding initial width), and a
concrete tree-like Resolution refutation exists. -/
theorem witness_tseitin_K4_width_gap :
    let G : SimpleGraph (Fin 4) := ⊤
    let f : Fin 4 → Bool := fun v => decide (v.val = 0)
    let φ : CNF := tseitinCNF G f
    ¬ φ.Satisfiable ∧
    cnfWidth (toResCNF φ) ≤ 3 ∧
    4 ≤ minResWidth (toResCNF φ) ∧
    Nonempty (TreeResDerivation (toResCNF φ) ∅) := by
  let G : SimpleGraph (Fin 4) := ⊤
  let f : Fin 4 → Bool := fun v => decide (v.val = 0)
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v => by
    by_cases h : u = v
    · exact h ▸ .refl u
    · exact SimpleGraph.Adj.reachable h
  have hodd : Odd (Finset.univ.filter (fun v : Fin 4 => f v = true)).card := by
    have : (Finset.univ.filter (fun v : Fin 4 => f v = true)).card = 1 := by decide
    rw [this]; exact ⟨0, rfl⟩
  have hdeg : ∀ v : Fin 4, G.degree v ≤ 3 := by decide
  have hexp : ∀ U : Finset (Fin 4), 4 / 3 < U.card → U.card ≤ 2 * 4 / 3 →
      4 ≤ (edgeBoundary G U).card := by decide
  have hunsat : ¬ CNFSatisfiable (tseitinResCNF G f) := tseitin_unsatisfiable G f hodd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← toResCNF_satisfiable_iff, toResCNF_tseitinCNF]; exact hunsat
  · rw [toResCNF_tseitinCNF]; exact tseitinResCNF_width_le G f hdeg
  · rw [toResCNF_tseitinCNF]; exact tseitin_width_lower_bound (by omega) G hconn f hodd hexp
  · rw [toResCNF_tseitinCNF]; exact resolution_complete_tree hunsat

end TruthMines.Core.Complexity.ProofComplexity
