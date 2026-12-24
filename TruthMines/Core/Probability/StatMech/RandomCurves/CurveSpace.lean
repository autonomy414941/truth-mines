module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UnitInterval

/-!
# The space of curves modulo reparametrization

Let `X` be a metric space. Two curves `f g : C(I, X)` have the distance

`inf {sup_t |f t - g (φ t)| : φ an increasing bijection of [0, 1]}`.

The space `CurveSpace X` is the quotient of `C(I, X)` in which curves at distance zero are
identified. This is the space of curves of Aizenman and Burchard. It is complete if `X` is complete,
and separable if `X` is separable, so it is a Polish space if `X` is one.

* `CurveSpace.mk`: the class of a curve;
* `CurveSpace.dist_mk_lt_iff`: the distance of two classes;
* `exists_orderIso_of_strictMonoOn`: an increasing bijection of `ℝ` with prescribed values at
  finitely many points.

Reference: M. Aizenman, A. Burchard, *Hölder regularity and dimension bounds for random curves*,
Duke Math. J. 99 (1999) 419–453, Section 2.a.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open unitInterval Filter Topology

/-! ## Increasing bijections -/

/-- The increasing bijection of `ℝ` which is the identity up to `p` and has the slope `c` after
`p`. -/
noncomputable def bend (p c : ℝ) (hc : 0 < c) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse (fun x ↦ if x ≤ p then x else p + c * (x - p))
    (fun x y hxy ↦ by
      simp only
      split_ifs with hx hy hy
      · exact hxy
      · have := mul_pos hc (sub_pos.2 (not_le.1 hy))
        linarith
      · linarith
      · have := mul_lt_mul_of_pos_left hxy hc
        linarith)
    (fun x ↦ if x ≤ p then x else p + c⁻¹ * (x - p)) fun x ↦ by
      by_cases hx : x ≤ p
      · simp [hx]
      · have h := mul_pos (inv_pos.2 hc) (sub_pos.2 (not_le.1 hx))
        have h' : ¬ p + c⁻¹ * (x - p) ≤ p := by linarith
        simp only [hx, h', ite_false]
        field_simp
        ring

theorem bend_of_le {p c x : ℝ} (hc : 0 < c) (hx : x ≤ p) : bend p c hc x = x :=
  ite_eq_left hx

theorem bend_of_lt {p c x : ℝ} (hc : 0 < c) (hx : p < x) : bend p c hc x = p + c * (x - p) :=
  ite_eq_right (not_le.2 hx)

/-- There is an increasing bijection of `ℝ` which maps the points of one finite increasing sequence
to those of another one. -/
theorem exists_orderIso_of_strictMonoOn {a b : ℕ → ℝ} {n : ℕ} (ha : StrictMonoOn a (Set.Iic n))
    (hb : StrictMonoOn b (Set.Iic n)) : ∃ g : ℝ ≃o ℝ, ∀ i ≤ n, g (a i) = b i := by
  induction n with
  | zero =>
    refine ⟨OrderIso.addRight (b 0 - a 0), fun i hi ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    simp
  | succ n ih =>
    have hs : Set.Iic n ⊆ Set.Iic (n + 1) := Set.Iic_subset_Iic.2 n.le_succ
    obtain ⟨g, hg⟩ := ih (ha.mono hs) (hb.mono hs)
    have h₁ : b n < g (a (n + 1)) := by
      rw [← hg n le_rfl]
      exact g.strictMono (ha (Set.mem_Iic.2 n.le_succ) (Set.mem_Iic.2 le_rfl) n.lt_succ_self)
    have h₂ : b n < b (n + 1) :=
      hb (Set.mem_Iic.2 n.le_succ) (Set.mem_Iic.2 le_rfl) n.lt_succ_self
    have hc : 0 < (b (n + 1) - b n) / (g (a (n + 1)) - b n) :=
      div_pos (sub_pos.2 h₂) (sub_pos.2 h₁)
    refine ⟨g.trans (bend (b n) _ hc), fun i hi ↦ ?_⟩
    rcases Nat.le_succ_iff.1 hi with hi | rfl
    · rw [OrderIso.trans_apply, hg i hi, bend_of_le]
      exact hb.monotoneOn (Set.mem_Iic.2 (hi.trans n.le_succ)) (Set.mem_Iic.2 n.le_succ) hi
    · have := (sub_pos.2 h₁).ne'
      rw [OrderIso.trans_apply, bend_of_lt _ h₁]
      field_simp
      ring

/-- The restriction to `[0, 1]` of an increasing bijection of `ℝ` which fixes `0` and `1`. -/
def restrictUnitInterval (g : ℝ ≃o ℝ) (h₀ : g 0 = 0) (h₁ : g 1 = 1) : I ≃o I where
  toFun x := ⟨g x, h₀ ▸ g.monotone x.2.1, h₁ ▸ g.monotone x.2.2⟩
  invFun x := ⟨g.symm x, by
    rw [← g.symm_apply_eq.2 h₀.symm]; exact g.symm.monotone x.2.1, by
    rw [← g.symm_apply_eq.2 h₁.symm]; exact g.symm.monotone x.2.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  map_rel_iff' := g.le_iff_le

/-- Two finite subsets of `[0, 1]` which contain the end points and have the same number of elements
are exchanged by an increasing bijection. -/
theorem exists_orderIso_of_card_eq {s s' : Finset I} {n : ℕ} (hs : s.card = n + 1)
    (hs' : s'.card = n + 1) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s) (h₀' : 0 ∈ s') (h₁' : 1 ∈ s') :
    ∃ φ : I ≃o I, ∀ i, φ (s.orderEmbOfFin hs i) = s'.orderEmbOfFin hs' i := by
  -- The enumerations start at `0` and end at `1`.
  have hz {s : Finset I} (hs : s.card = n + 1) (h₀ : 0 ∈ s) : s.orderEmbOfFin hs 0 = 0 := by
    obtain ⟨i, hi⟩ : (0 : I) ∈ Set.range (s.orderEmbOfFin hs) := by simpa using h₀
    exact le_antisymm (hi ▸ (s.orderEmbOfFin hs).monotone (Fin.zero_le i)) nonneg'
  have ho {s : Finset I} (hs : s.card = n + 1) (h₁ : 1 ∈ s) :
      s.orderEmbOfFin hs (Fin.last n) = 1 := by
    obtain ⟨i, hi⟩ : (1 : I) ∈ Set.range (s.orderEmbOfFin hs) := by simpa using h₁
    exact le_antisymm le_one' (hi ▸ (s.orderEmbOfFin hs).monotone (Fin.le_last i))
  let a (s : Finset I) (hs : s.card = n + 1) (i : ℕ) : ℝ :=
    if h : i < n + 1 then s.orderEmbOfFin hs ⟨i, h⟩ else 0
  have ha (s : Finset I) (hs : s.card = n + 1) : StrictMonoOn (a s hs) (Set.Iic n) := by
    intro i hi j hj hij
    simp only [a, Nat.lt_succ_of_le (Set.mem_Iic.1 hi), Nat.lt_succ_of_le (Set.mem_Iic.1 hj),
      dite_true]
    exact (s.orderEmbOfFin hs).strictMono (Fin.mk_lt_mk.2 hij)
  obtain ⟨g, hg⟩ := exists_orderIso_of_strictMonoOn (ha s hs) (ha s' hs')
  have key (i : Fin (n + 1)) : g (s.orderEmbOfFin hs i) = s'.orderEmbOfFin hs' i := by
    have := hg i (Nat.le_of_lt_succ i.2)
    simpa only [a, i.2, dite_true] using this
  refine ⟨restrictUnitInterval g ?_ ?_, fun i ↦ Subtype.ext (key i)⟩
  · simpa [hz hs h₀, hz hs' h₀'] using key 0
  · simpa [ho hs h₁, ho hs' h₁'] using key (Fin.last n)

/-! ## The space of curves -/

section

variable {X : Type*} [MetricSpace X]

/-- The curve `f` with the parameter changed by `φ`. -/
def reparam (φ : I ≃o I) (f : C(I, X)) : C(I, X) := f.comp ⟨φ, φ.continuous⟩

@[simp] theorem reparam_apply (φ : I ≃o I) (f : C(I, X)) (t : I) : reparam φ f t = f (φ t) := rfl

theorem dist_reparam_le (φ : I ≃o I) (f g : C(I, X)) :
    dist (reparam φ f) (reparam φ g) ≤ dist f g :=
  (ContinuousMap.dist_le dist_nonneg).2 fun t ↦ ContinuousMap.dist_apply_le_dist (φ t)

theorem reparam_symm_reparam (φ : I ≃o I) (f : C(I, X)) : reparam φ (reparam φ.symm f) = f :=
  ContinuousMap.ext fun t ↦ by simp

variable (X) in
/-- Parametrized curves in `X`, with the distance of curves modulo reparametrization. -/
def ParamCurve : Type _ := C(I, X)

namespace ParamCurve

/-- The distance of two curves modulo reparametrization. -/
noncomputable instance : Dist (ParamCurve X) :=
  ⟨fun f g ↦ ⨅ φ : I ≃o I, dist (α := C(I, X)) f (reparam φ g)⟩

theorem bddBelow (f g : C(I, X)) :
    BddBelow (Set.range fun φ : I ≃o I ↦ dist f (reparam φ g)) :=
  ⟨0, by rintro _ ⟨φ, rfl⟩; exact dist_nonneg⟩

theorem dist_le_reparam (f g : C(I, X)) (φ : I ≃o I) :
    dist (α := ParamCurve X) f g ≤ dist f (reparam φ g) := ciInf_le (bddBelow f g) φ

theorem dist_comm_le (f g : ParamCurve X) : dist f g ≤ dist g f :=
  le_ciInf fun φ ↦ (dist_le_reparam f g φ.symm).trans <| by
    have := dist_reparam_le φ.symm (X := X) (reparam φ f) g
    have h : reparam φ.symm (reparam φ (X := X) f) = f := reparam_symm_reparam φ.symm (X := X) f
    rw [h] at this
    exact this.trans_eq (dist_comm (α := C(I, X)) _ _)

noncomputable instance : PseudoMetricSpace (ParamCurve X) where
  dist_self f := le_antisymm ((dist_le_reparam f f (.refl I)).trans_eq (dist_self (α := C(I, X)) f))
    (Real.iInf_nonneg fun _ ↦ dist_nonneg)
  dist_comm f g := le_antisymm (dist_comm_le f g) (dist_comm_le g f)
  dist_triangle f g h := le_ciInf_add_ciInf fun φ ψ ↦
    (dist_le_reparam f h (φ.trans ψ)).trans <|
      (dist_triangle (α := C(I, X)) f (reparam φ g) _).trans
        (add_le_add le_rfl (dist_reparam_le φ (X := X) g (reparam ψ h)))

end ParamCurve

variable (X) in
/-- **The space of curves** in `X` modulo reparametrization. -/
def CurveSpace : Type _ := SeparationQuotient (ParamCurve X)

namespace CurveSpace

noncomputable instance : MetricSpace (CurveSpace X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (ParamCurve X)))

noncomputable instance : MeasurableSpace (CurveSpace X) := borel _

instance : BorelSpace (CurveSpace X) := ⟨rfl⟩

/-- The class of a curve. -/
noncomputable def mk (f : C(I, X)) : CurveSpace X := SeparationQuotient.mk (X := ParamCurve X) f

theorem surjective_mk : Function.Surjective (mk (X := X)) := fun c ↦
  Quotient.inductionOn c fun f ↦ ⟨f, rfl⟩

theorem dist_mk (f g : C(I, X)) :
    dist (mk f) (mk g) = ⨅ φ : I ≃o I, dist f (reparam φ g) := rfl

theorem dist_mk_le_reparam (f g : C(I, X)) (φ : I ≃o I) :
    dist (mk f) (mk g) ≤ dist f (reparam φ g) :=
  ciInf_le ⟨0, by rintro _ ⟨φ, rfl⟩; exact dist_nonneg⟩ φ

theorem dist_mk_le (f g : C(I, X)) : dist (mk f) (mk g) ≤ dist f g :=
  dist_mk_le_reparam f g (.refl I)

theorem dist_mk_lt_iff {f g : C(I, X)} {r : ℝ} :
    dist (mk f) (mk g) < r ↔ ∃ φ : I ≃o I, dist f (reparam φ g) < r := by
  rw [dist_mk, ciInf_lt_iff ⟨0, by rintro _ ⟨φ, rfl⟩; exact dist_nonneg⟩]

theorem mk_reparam (φ : I ≃o I) (f : C(I, X)) : mk (reparam φ f) = mk f :=
  dist_le_zero.1 ((dist_mk_le_reparam _ f φ).trans_eq (dist_self _))

theorem continuous_mk : Continuous (mk (X := X)) :=
  (LipschitzWith.of_dist_le' (K := 1) fun f g ↦ by simpa using dist_mk_le f g).continuous

instance [SecondCountableTopology X] : SecondCountableTopology (CurveSpace X) := by
  have : TopologicalSpace.SeparableSpace (CurveSpace X) :=
    surjective_mk.denseRange.separableSpace continuous_mk
  exact UniformSpace.secondCountable_of_separable _

/-- A sequence of curves whose classes are close to each other has representatives which are close
to each other. -/
private theorem exists_representatives {c : ℕ → CurveSpace X} {b : ℕ → ℝ}
    (h : ∀ n, dist (c n) (c (n + 1)) < b n) :
    ∃ f : ℕ → C(I, X), (∀ n, mk (f n) = c n) ∧ ∀ n, dist (f n) (f (n + 1)) < b n := by
  have step (n : ℕ) (f : {f : C(I, X) // mk f = c n}) :
      ∃ g : {g : C(I, X) // mk g = c (n + 1)}, dist f.1 g.1 < b n := by
    obtain ⟨g, hg⟩ := surjective_mk (c (n + 1))
    have := h n
    rw [← f.2, ← hg] at this
    obtain ⟨φ, hφ⟩ := dist_mk_lt_iff.1 this
    exact ⟨⟨reparam φ g, (mk_reparam φ g).trans hg⟩, hφ⟩
  choose next hnext using step
  obtain ⟨f₀, hf₀⟩ := surjective_mk (c 0)
  let F (n : ℕ) : {f : C(I, X) // mk f = c n} := Nat.rec ⟨f₀, hf₀⟩ (fun n f ↦ next n f) n
  exact ⟨fun n ↦ (F n).1, fun n ↦ (F n).2, fun n ↦ hnext n (F n)⟩

instance [CompleteSpace X] : CompleteSpace (CurveSpace X) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun c hc ↦ ?_
  obtain ⟨f, hf, hf'⟩ := exists_representatives fun n ↦ hc n n (n + 1) le_rfl n.le_succ
  have hC : CauchySeq f := cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ by
    simpa using (hf' n).le
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨mk g, ((continuous_mk.tendsto g).comp hg).congr hf⟩

end CurveSpace

end

end TruthMines.Core.Probability.StatMech
