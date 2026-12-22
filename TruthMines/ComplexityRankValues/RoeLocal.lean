module

public import TruthMines.ComplexityRankValues.Homotopy
public import TruthMines.ComplexityRankValues.RoeDecomposition

/-!
# Uniform Roe algebras with uniformly finite blocks

If all coordinates are bounded on the classes of `s`, then `roe s` is locally finite-dimensional:
after a discretization of the matrix coefficients there are only finitely many different blocks.
-/

@[expose] public section

namespace TruthMines.ComplexityRankValues

variable {ι : Type}

/-- The representative of the class of `x`. -/
noncomputable def base (s : Setoid (ι → ℕ)) (x : ι → ℕ) : ι → ℕ := (Quotient.mk s x).out

theorem base_rel (s : Setoid (ι → ℕ)) (x : ι → ℕ) : s (base s x) x := Quotient.mk_out (s := s) x

theorem base_eq {s : Setoid (ι → ℕ)} {x y : ι → ℕ} (h : s x y) : base s x = base s y :=
  congrArg Quotient.out (Quotient.sound (s := s) h)

/-- The position of `x` relative to the representative of its class. -/
noncomputable def lab (s : Setoid (ι → ℕ)) (N : ℕ) (x : ι → ℕ) : ι → Fin (2 * N + 1) :=
  fun i => Fin.ofNat (2 * N + 1) (x i + N - base s x i)

/-- The point with a given position. -/
def pt (N : ℕ) (b : ι → ℕ) (l : ι → Fin (2 * N + 1)) : ι → ℕ := fun i => b i + (l i : ℕ) - N

/-- `N` bounds all coordinates on the classes of `s`. -/
def Bounded (s : Setoid (ι → ℕ)) (N : ℕ) : Prop := ∀ x y, s x y → ∀ i, x i ≤ y i + N

variable {s : Setoid (ι → ℕ)} {N : ℕ}

theorem pt_lab (hN : Bounded s N) {x z : ι → ℕ} (h : s x z) : pt N (base s x) (lab s N z) = z := by
  funext i
  rw [base_eq h]
  have h1 := hN _ _ (base_rel s z) i
  have h2 := hN _ _ (s.symm (base_rel s z)) i
  change base s z i + (z i + N - base s z i) % (2 * N + 1) - N = z i
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The positions that occur in the class of `x`. -/
def positions (s : Setoid (ι → ℕ)) (N : ℕ) (x : ι → ℕ) : Set (ι → Fin (2 * N + 1)) :=
  {l | ∃ z, s x z ∧ lab s N z = l}

theorem positions_eq {x y : ι → ℕ} (h : s x y) : positions s N x = positions s N y := by
  ext l
  exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, s.trans (s.symm h) h1, h2⟩,
    fun ⟨z, h1, h2⟩ => ⟨z, s.trans h h1, h2⟩⟩

open Classical in
/-- Products are computed by finite sums over positions. -/
theorem coef_mul_eq_sum [Fintype ι] (hN : Bounded s N) {a b : Op (ι → ℕ)} (ha : a ∈ roe s)
    (x y : ι → ℕ) : coef (a * b) x y = ∑ l with l ∈ positions s N x,
      coef a x (pt N (base s x) l) * coef b (pt N (base s x) l) y := by
  have h1 : HasSum (fun z => coef a x z * coef b z y)
      (∑ z ∈ (Finset.univ.filter (· ∈ positions s N x)).image (pt N (base s x)),
        coef a x z * coef b z y) := by
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    have : ¬ s x z := fun h => hz (Finset.mem_image.2 ⟨lab s N z,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, z, h, rfl⟩, pt_lab hN h⟩)
    rw [coef_eq_zero_of_mem ha this, zero_mul]
  rw [(coef_mul a b x y).unique h1, Finset.sum_image]
  intro l hl l' hl' h
  obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.1 hl).2
  obtain ⟨z', hz', rfl⟩ := (Finset.mem_filter.1 hl').2
  have h : pt N (base s x) (lab s N z) = pt N (base s x) (lab s N z') := h
  rw [pt_lab hN hz, pt_lab hN hz'] at h
  rw [h]

/-- The coefficients depend only on the type of the block and on the positions. -/
def Inv (s : Setoid (ι → ℕ)) (N : ℕ) {Θ : Type} (κ : (ι → ℕ) → Θ) (b : Op (ι → ℕ)) : Prop :=
  ∀ x y x' y', s x y → s x' y' → κ x = κ x' → lab s N x = lab s N x' → lab s N y = lab s N y' →
    coef b x y = coef b x' y'

/-- The operators whose coefficients depend only on the type of the block and on the positions. -/
noncomputable def invAlg [Fintype ι] (hN : Bounded s N) {Θ : Type} (κ : (ι → ℕ) → Θ)
    (hκ : ∀ x y, s x y → κ x = κ y)
    (hκ' : ∀ x x', κ x = κ x' → positions s N x = positions s N x') :
    NonUnitalStarSubalgebra ℂ ↥(roe s) where
  carrier := {b | Inv s N κ (b : Op (ι → ℕ))}
  add_mem' {a b} ha hb x y x' y' h h' h1 h2 h3 := by
    change coef ((a : Op (ι → ℕ)) + (b : Op (ι → ℕ))) x y =
      coef ((a : Op (ι → ℕ)) + (b : Op (ι → ℕ))) x' y'
    rw [coef_add, coef_add, ha x y x' y' h h' h1 h2 h3, hb x y x' y' h h' h1 h2 h3]
  zero_mem' _ _ _ _ _ _ _ _ _ := rfl
  smul_mem' c a ha x y x' y' h h' h1 h2 h3 := by
    change coef (c • (a : Op (ι → ℕ))) x y = coef (c • (a : Op (ι → ℕ))) x' y'
    rw [coef_smul, coef_smul, ha x y x' y' h h' h1 h2 h3]
  star_mem' {a} ha x y x' y' h h' h1 h2 h3 := by
    change coef (star (a : Op (ι → ℕ))) x y = coef (star (a : Op (ι → ℕ))) x' y'
    rw [coef_star, coef_star, ha y x y' x' (s.symm h) (s.symm h')
      (by rw [← hκ x y h, ← hκ x' y' h', h1]) h3 h2]
  mul_mem' {a b} ha hb x y x' y' h h' h1 h2 h3 := by
    classical
    change coef ((a : Op (ι → ℕ)) * (b : Op (ι → ℕ))) x y =
      coef ((a : Op (ι → ℕ)) * (b : Op (ι → ℕ))) x' y'
    rw [coef_mul_eq_sum hN a.2, coef_mul_eq_sum hN a.2, hκ' x x' h1]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := (Finset.mem_filter.1 hl).2
    obtain ⟨z', hz', hlz'⟩ := hl'
    have hl2 : l ∈ positions s N x := by rw [hκ' x x' h1]; exact ⟨z', hz', hlz'⟩
    obtain ⟨z, hz, hlz⟩ := hl2
    have e1 : pt N (base s x) l = z := by rw [← hlz]; exact pt_lab hN hz
    have e2 : pt N (base s x') l = z' := by rw [← hlz']; exact pt_lab hN hz'
    have e3 : lab s N z = lab s N z' := by rw [hlz, hlz']
    rw [e1, e2, ha x z x' z' hz hz' h1 h2 e3,
      hb z y z' y' (s.trans (s.symm hz) h) (s.trans (s.symm hz') h')
        (by rw [← hκ x z hz, ← hκ x' z' hz', h1]) e3 h3]

theorem finiteDimensional_invAlg [Fintype ι] (hN : Bounded s N) {Θ : Type} [Finite Θ]
    (κ : (ι → ℕ) → Θ) (hκ : ∀ x y, s x y → κ x = κ y)
    (hκ' : ∀ x x', κ x = κ x' → positions s N x = positions s N x') :
    FiniteDimensional ℂ (invAlg hN κ hκ hκ') := by
  classical
  let T := Θ × (ι → Fin (2 * N + 1)) × (ι → Fin (2 * N + 1))
  -- representatives of the types of matrix entries
  let rep : T → (ι → ℕ) × (ι → ℕ) := fun t =>
    if h : ∃ p : (ι → ℕ) × (ι → ℕ), s p.1 p.2 ∧ κ p.1 = t.1 ∧ lab s N p.1 = t.2.1 ∧
      lab s N p.2 = t.2.2 then h.choose else 0
  let f : invAlg hN κ hκ hκ' →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun b t => coef ((b : ↥(roe s)) : Op (ι → ℕ)) (rep t).1 (rep t).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun a b hab =>
    Subtype.ext (Subtype.ext (op_ext fun x y => ?_))
  by_cases hxy : s x y
  · have hex : ∃ p : (ι → ℕ) × (ι → ℕ), s p.1 p.2 ∧ κ p.1 = κ x ∧ lab s N p.1 = lab s N x ∧
        lab s N p.2 = lab s N y := ⟨(x, y), hxy, rfl, rfl, rfl⟩
    have hrep : rep (κ x, lab s N x, lab s N y) = hex.choose := dite_eq_left hex
    obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
    have key : ∀ c : invAlg hN κ hκ hκ', coef ((c : ↥(roe s)) : Op (ι → ℕ)) x y =
        f c (κ x, lab s N x, lab s N y) := fun c => by
      change _ = coef ((c : ↥(roe s)) : Op (ι → ℕ)) (rep _).1 (rep _).2
      rw [hrep]
      exact c.2 _ _ _ _ hxy h1 h2.symm h3.symm h4.symm
    rw [key a, key b, hab]
  · rw [coef_eq_zero_of_mem (a : ↥(roe s)).2 hxy, coef_eq_zero_of_mem (b : ↥(roe s)).2 hxy]

/-- A discretization of a disc. -/
theorem exists_disc (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (T : Finset ℂ) (d : ℂ → T), ∀ z, ‖z‖ ≤ M → ‖z - d z‖ < η := by
  classical
  let f : C(Metric.closedBall (0 : ℂ) M, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨T, hT⟩ := exists_net f hη
  let T' : Finset ℂ := insert 0 T
  have : ∀ z : ℂ, ∃ t : T', ‖z‖ ≤ M → ‖z - t‖ < η := fun z => by
    by_cases hz : ‖z‖ ≤ M
    · obtain ⟨t, ht, h⟩ := hT ⟨z, by simpa using hz⟩
      exact ⟨⟨t, Finset.mem_insert_of_mem ht⟩, fun _ => h⟩
    · exact ⟨⟨0, Finset.mem_insert_self _ _⟩, fun h => absurd h hz⟩
  choose d hd using this
  exact ⟨T', d, hd⟩

/-- **Uniformly finite blocks give locally finite-dimensional algebras.** -/
theorem locallyFD_roe [Fintype ι] (s : Setoid (ι → ℕ)) (hs : ∀ i, Bd s i) : LocallyFD ↥(roe s) := by
  classical
  choose n hn using hs
  let N := ∑ i, n i
  have hN : Bounded s N := fun x y h i =>
    (hn i x y h).trans (Nat.add_le_add_left (Finset.single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) _)
  have hnear : ∀ x y, s x y → Near N x y := fun x y h i => ⟨hN x y h i, hN y x (s.symm h) i⟩
  intro X ε hε
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ X, ‖(a : Op (ι → ℕ))‖ ≤ M :=
    ⟨∑ a ∈ X, ‖(a : Op (ι → ℕ))‖, by positivity, fun a ha =>
      Finset.single_le_sum (f := fun a : ↥(roe s) => ‖(a : Op (ι → ℕ))‖)
        (fun _ _ => norm_nonneg _) ha⟩
  let η : ℝ := ε / (2 * (ballCard ι N + 1))
  have hη : 0 < η := by positivity
  have hηε : (ballCard ι N : ℝ) * η < ε := by
    have : (ballCard ι N + 1 : ℝ) * η = ε / 2 := by
      change (ballCard ι N + 1 : ℝ) * (ε / (2 * (ballCard ι N + 1))) = ε / 2
      field_simp
    nlinarith
  obtain ⟨T, d, hd⟩ := exists_disc M hη
  -- the type of a block
  let Θ := (X → (ι → Fin (2 * N + 1)) → (ι → Fin (2 * N + 1)) → T) × Set (ι → Fin (2 * N + 1))
  let κ : (ι → ℕ) → Θ := fun x =>
    (fun a l l' => d (coef ((a : ↥(roe s)) : Op (ι → ℕ)) (pt N (base s x) l) (pt N (base s x) l')),
      positions s N x)
  have hκ : ∀ x y, s x y → κ x = κ y := fun x y h => by
    change (_, _) = (_, _)
    rw [base_eq h, positions_eq h]
  have hκ' : ∀ x x', κ x = κ x' → positions s N x = positions s N x' := fun x x' h =>
    congrArg Prod.snd h
  refine ⟨invAlg hN κ hκ hκ', finiteDimensional_invAlg hN κ hκ hκ', fun a ha => ?_⟩
  -- the discretization of `a`
  let K : (ι → ℕ) → (ι → ℕ) → ℂ := fun x y =>
    if s x y then (d (coef (a : Op (ι → ℕ)) x y) : ℂ) else 0
  have hKs : ∀ x y, s x y → K x y = d (coef (a : Op (ι → ℕ)) x y) := fun x y h => ite_eq_left h
  have hKn : ∀ x y, ¬ s x y → K x y = 0 := fun x y h => ite_eq_right h
  have hac : ∀ x y, ‖coef (a : Op (ι → ℕ)) x y‖ ≤ M := fun x y =>
    (norm_coef_le _ _ _).trans (hM a ha)
  have hKM : ∀ x y, ‖K x y‖ ≤ M + η := fun x y => by
    by_cases h : s x y
    · rw [hKs x y h]
      have : ((d (coef (a : Op (ι → ℕ)) x y) : T) : ℂ) = coef (a : Op (ι → ℕ)) x y -
          (coef (a : Op (ι → ℕ)) x y - d (coef (a : Op (ι → ℕ)) x y)) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (hac x y) (hd _ (hac x y)).le)
    · rw [hKn x y h, norm_zero]; positivity
  obtain ⟨b, hb, -⟩ := exists_op (sparse_near N) (by positivity : 0 ≤ M + η) K hKM
    fun x y h => hKn x y fun h' => h (hnear x y h')
  have hbs : b ∈ roe s := roeAlg_le s ⟨N, fun x y h => by
    rw [hb] at h
    have hxy : s x y := by
      by_contra h'
      exact h (hKn x y h')
    exact ⟨hxy, hnear x y hxy⟩⟩
  refine ⟨⟨b, hbs⟩, ?_, ?_⟩
  · intro x y x' y' h h' h1 h2 h3
    change coef b x y = coef b x' y'
    rw [hb, hb, hKs x y h, hKs x' y' h']
    have e := congrFun (congrFun (congrFun (congrArg Prod.fst h1) ⟨a, ha⟩) (lab s N x)) (lab s N y)
    change d (coef (a : Op (ι → ℕ)) (pt N (base s x) (lab s N x)) (pt N (base s x) (lab s N y))) =
      d (coef (a : Op (ι → ℕ)) (pt N (base s x') (lab s N x)) (pt N (base s x') (lab s N y))) at e
    rw [pt_lab hN (s.refl x), pt_lab hN h, h2, h3, pt_lab hN (s.refl x'), pt_lab hN h'] at e
    rw [e]
  · change ‖(a : Op (ι → ℕ)) - b‖ < ε
    refine (norm_le_of_sparse (sparse_near N) hη.le (fun x y => ?_) fun x y h => ?_).trans_lt hηε
    · rw [coef_sub, hb]
      by_cases h : s x y
      · rw [hKs x y h]; exact (hd _ (hac x y)).le
      · rw [hKn x y h, coef_eq_zero_of_mem a.2 h, sub_zero, norm_zero]; exact hη.le
    · have h' : ¬ s x y := fun h' => h (hnear x y h')
      rw [coef_sub, hb, hKn x y h', coef_eq_zero_of_mem a.2 h', sub_zero]

/-- The complexity rank of a block algebra is at most the number of unbounded coordinates. -/
theorem rankLE_roe_of_bounded [Fintype ι] (F : Finset ι) :
    ∀ s : Setoid (ι → ℕ), (∀ i ∉ F, Bd s i) → RankLE F.card ↥(roe s) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun s hs => locallyFD_roe s fun i => hs i (Finset.notMem_empty i)
  | insert i F hi ih =>
    intro s hs
    rw [Finset.card_insert_of_notMem hi]
    refine decomposesOver_roe s i fun t ht hti => ih t fun j hj => ?_
    by_cases hji : j = i
    · subst hji; exact hti
    · exact (hs j fun h => (Finset.mem_insert.1 h).elim hji hj).mono ht

/-- The uniform Roe algebra of `ℕ^ι` has complexity rank at most the cardinality of `ι`. -/
theorem rankLE_roe_top [Fintype ι] : RankLE (Fintype.card ι) ↥(roe (⊤ : Setoid (ι → ℕ))) :=
  rankLE_roe_of_bounded Finset.univ ⊤ fun i hi => absurd (Finset.mem_univ i) hi

end TruthMines.ComplexityRankValues
