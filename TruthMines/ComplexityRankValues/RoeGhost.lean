module

public import TruthMines.ComplexityRankValues.BoxIdeal
public import TruthMines.ComplexityRankValues.Switch

/-!
# The uniform Roe algebra of `ℕ^ι` does not have the vanishing property for `ι`

For every coordinate `i` there is a switch in the uniform Roe algebra of `ℕ^ι`: the idempotent
projects onto the points with `x i` even, and the two involutions are the permutations
`2n ↔ 2n + 1` and `2n + 1 ↔ 2n + 2` of the coordinate `i`. Their product moves the even numbers to
the positive even numbers. The iterated commutator with a loop of scalars gives a function on the
cube whose corner is the loop `1 + (exp (2πis) - 1) e₀`, where `e₀` is the projection onto the
origin.
-/

@[expose] public section

open Topology unitInterval

namespace TruthMines.ComplexityRankValues

variable {Γ ι : Type}

/-! ### Permutation operators -/

theorem exists_perm {r : Γ → Γ} (hr : ∀ x, r (r x) = x) :
    ∃ w : Op Γ, ∀ y, w (bas y) = bas (r y) := by
  classical
  obtain ⟨w, hw, -⟩ := exists_op (N := 1) (R := fun x y => x = r y)
    ⟨fun x => ⟨{r x}, by simp, fun y h => by simp [h, hr]⟩,
      fun y => ⟨{r y}, by simp, fun x h => by simp [h]⟩⟩ zero_le_one
    (fun x y => if x = r y then (1 : ℂ) else 0) (fun x y => by split_ifs <;> simp)
    fun x y h => ite_eq_right h
  refine ⟨w, fun y => ?_⟩
  ext x
  change coef w x y = _
  rw [hw, bas_apply]
  by_cases h : x = r y <;> simp [h]

open Classical in
/-- The operator that permutes the basis by the involution `r`. -/
noncomputable def permOp (r : Γ → Γ) : Op Γ :=
  if h : ∀ x, r (r x) = x then (exists_perm h).choose else 0

theorem permOp_bas {r : Γ → Γ} (hr : ∀ x, r (r x) = x) (y : Γ) : permOp r (bas y) = bas (r y) := by
  rw [permOp, dite_eq_left hr]
  exact (exists_perm hr).choose_spec y

theorem permOp_mul_self {r : Γ → Γ} (hr : ∀ x, r (r x) = x) : permOp r * permOp r = 1 :=
  op_ext_bas fun y => by rw [mul_apply_eq_comp, permOp_bas hr, permOp_bas hr, hr]; rfl

theorem permOp_comm {r r' : Γ → Γ} (hr : ∀ x, r (r x) = x) (hr' : ∀ x, r' (r' x) = x)
    (h : ∀ x, r (r' x) = r' (r x)) : permOp r * permOp r' = permOp r' * permOp r :=
  op_ext_bas fun y => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_bas hr, permOp_bas hr', permOp_bas hr,
      permOp_bas hr', h]

theorem permOp_proj {r : Γ → Γ} (hr : ∀ x, r (r x) = x) {S : Set Γ} (h : ∀ x, r x ∈ S ↔ x ∈ S) :
    permOp r * proj S = proj S * permOp r := by
  classical
  refine op_ext_bas fun y => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_bas hr, proj_bas, proj_bas]
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy, ite_eq_left ((h y).2 hy), permOp_bas hr]
  · rw [ite_eq_right hy, ite_eq_right fun h' => hy ((h y).1 h'), map_zero]

theorem permOp_mem {r : (ι → ℕ) → (ι → ℕ)} (hr : ∀ x, r (r x) = x) (hn : ∀ x, Near 1 (r x) x) :
    permOp r ∈ roe (⊤ : Setoid (ι → ℕ)) := by
  classical
  refine roeAlg_le _ ⟨1, fun x y h => ⟨trivial, ?_⟩⟩
  rw [coef, permOp_bas hr, bas_apply] at h
  have hxy : x = r y := by
    by_contra h'
    exact h (by simp [h'])
  rw [hxy]
  exact hn y

/-! ### Involutions of a coordinate -/

/-- `2n ↔ 2n + 1`. -/
def swapEven (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

/-- `2n + 1 ↔ 2n + 2`, and `0` is fixed. -/
def swapOdd (n : ℕ) : ℕ := if n = 0 then 0 else if n % 2 = 1 then n + 1 else n - 1

theorem swapEven_swapEven (n : ℕ) : swapEven (swapEven n) = n := by
  unfold swapEven; split_ifs <;> omega

theorem swapOdd_swapOdd (n : ℕ) : swapOdd (swapOdd n) = n := by
  unfold swapOdd; split_ifs <;> omega

theorem swapEven_near (n : ℕ) : swapEven n ≤ n + 1 ∧ n ≤ swapEven n + 1 := by
  unfold swapEven; split_ifs <;> omega

theorem swapOdd_near (n : ℕ) : swapOdd n ≤ n + 1 ∧ n ≤ swapOdd n + 1 := by
  unfold swapOdd; split_ifs <;> omega

theorem swap_even {n : ℕ} (h : n % 2 = 0) :
    swapOdd (swapEven n) % 2 = 0 ∧ swapOdd (swapEven n) ≠ 0 := by
  unfold swapOdd swapEven; split_ifs <;> omega

theorem swap_odd {n : ℕ} (h : n % 2 ≠ 0) (h' : swapOdd (swapEven n) % 2 = 0) :
    swapOdd (swapEven n) = 0 := by
  revert h'
  unfold swapOdd swapEven; split_ifs <;> omega

open Classical in
/-- Apply `r` to the coordinate `i`. -/
noncomputable def act (i : ι) (r : ℕ → ℕ) (x : ι → ℕ) : ι → ℕ := Function.update x i (r (x i))

theorem act_self (i : ι) (r : ℕ → ℕ) (x : ι → ℕ) : act i r x i = r (x i) :=
  Function.update_self ..

theorem act_ne {i j : ι} (h : j ≠ i) (r : ℕ → ℕ) (x : ι → ℕ) : act i r x j = x j :=
  Function.update_of_ne h ..

theorem act_act {i : ι} {r : ℕ → ℕ} (hr : ∀ n, r (r n) = n) (x : ι → ℕ) :
    act i r (act i r x) = x := by
  funext j
  by_cases h : j = i
  · subst h; rw [act_self, act_self, hr]
  · rw [act_ne h, act_ne h]

theorem act_comm {i j : ι} (h : i ≠ j) (r r' : ℕ → ℕ) (x : ι → ℕ) :
    act i r (act j r' x) = act j r' (act i r x) := by
  funext k
  by_cases h1 : k = i
  · subst h1; rw [act_self, act_ne h, act_ne h, act_self]
  · rw [act_ne h1]
    by_cases h2 : k = j
    · subst h2; rw [act_self, act_self, act_ne h1]
    · rw [act_ne h2, act_ne h2, act_ne h1]

theorem act_near {i : ι} {r : ℕ → ℕ} (hr : ∀ n, r n ≤ n + 1 ∧ n ≤ r n + 1) (x : ι → ℕ) :
    Near 1 (act i r x) x := fun j => by
  by_cases h : j = i
  · subst h; rw [act_self]; exact hr _
  · rw [act_ne h]; omega

/-- The points with `x i ∈ M`. -/
def cyl (i : ι) (M : Set ℕ) : Set (ι → ℕ) := {x | x i ∈ M}

/-! ### The switches -/

/-- The uniform Roe algebra of `ℕ^ι`. -/
noncomputable abbrev RoeN (ι : Type) := ↥(roe (⊤ : Setoid (ι → ℕ)))

/-- The projection onto `cyl i M` in the Roe algebra. -/
noncomputable def cylP (i : ι) (M : Set ℕ) : RoeN ι := ⟨proj (cyl i M), roeAlg_le _ (proj_mem _ _)⟩

/-- An involution of a coordinate that moves points by at most `1`. -/
structure Invol (r : ℕ → ℕ) : Prop where
  invol : ∀ n, r (r n) = n
  near : ∀ n, r n ≤ n + 1 ∧ n ≤ r n + 1

theorem invol_swapEven : Invol swapEven := ⟨swapEven_swapEven, swapEven_near⟩

theorem invol_swapOdd : Invol swapOdd := ⟨swapOdd_swapOdd, swapOdd_near⟩

/-- The permutation operator of an involution of the coordinate `i` in the Roe algebra. -/
noncomputable def actW (i : ι) {r : ℕ → ℕ} (hr : Invol r) : RoeN ι :=
  ⟨permOp (act i r), permOp_mem (act_act hr.invol) (act_near hr.near)⟩

theorem cylP_mul (i : ι) (M M' : Set ℕ) : cylP i M * cylP i M' = cylP i (M ∩ M') :=
  Subtype.ext (proj_mul _ _)

theorem cylP_comm (i j : ι) (M M' : Set ℕ) : Commute (cylP i M) (cylP j M') :=
  Subtype.ext (by
    change proj _ * proj _ = proj _ * proj _
    rw [proj_mul, proj_mul, Set.inter_comm])

theorem actW_mul_self (i : ι) {r : ℕ → ℕ} (hr : Invol r) : actW i hr * actW i hr = 1 :=
  Subtype.ext (permOp_mul_self (act_act hr.invol))

theorem actW_comm {i j : ι} (h : i ≠ j) {r r' : ℕ → ℕ} (hr : Invol r) (hr' : Invol r') :
    Commute (actW i hr) (actW j hr') :=
  Subtype.ext (permOp_comm (act_act hr.invol) (act_act hr'.invol) (act_comm h r r'))

theorem actW_cylP {i j : ι} (h : i ≠ j) {r : ℕ → ℕ} (hr : Invol r) (M : Set ℕ) :
    Commute (actW i hr) (cylP j M) :=
  Subtype.ext (permOp_proj (act_act hr.invol) fun x => by
    change act i r x j ∈ M ↔ x j ∈ M
    rw [act_ne h.symm])

section Half

variable {A : Type*} [CStarAlgebra A]

/-- The idempotent `(1 - w) / 2` of an involution `w`. -/
noncomputable def half (w : A) : A := (1 / 2 : ℂ) • (1 - w)

theorem half_mul {w : A} (hw : w * w = 1) : half w * half w = half w := by
  have h : (1 - w) * (1 - w) = (2 : ℂ) • (1 - w) := by
    have : (1 - w) * (1 - w) = 1 - w - w + w * w := by noncomm_ring
    rw [this, hw]; module
  rw [half, smul_mul_smul_comm, h, smul_smul]
  norm_num

theorem twist_half (w : A) : twist (half w) (-1) = w := by
  rw [twist, half, smul_smul]
  norm_num

theorem Commute.half_right {x w : A} (h : Commute x w) : Commute x (half w) :=
  ((Commute.one_right x).sub_right h).smul_right _

theorem Commute.half_left {x w : A} (h : Commute w x) : Commute (half w) x :=
  (Commute.half_right h.symm).symm

end Half

/-- The even numbers. -/
def evens : Set ℕ := {n | n % 2 = 0}

/-- The switch of the coordinate `i`. -/
noncomputable def sw (i : ι) : Switch (RoeN ι) where
  p := cylP i evens
  q₁ := half (actW i invol_swapOdd)
  q₂ := half (actW i invol_swapEven)
  e := cylP i {0}
  pp := by rw [cylP_mul, Set.inter_self]
  qq₁ := half_mul (actW_mul_self i _)
  qq₂ := half_mul (actW_mul_self i _)
  pe := by
    rw [cylP_mul, Set.inter_eq_right.2]
    rintro _ rfl; rfl
  ep := by
    rw [cylP_mul, Set.inter_eq_left.2]
    rintro _ rfl; rfl
  shift := by
    classical
    rw [twist_half, twist_half]
    refine Subtype.ext (op_ext_bas fun y => ?_)
    change permOp (act i swapOdd) (permOp (act i swapEven) (proj (cyl i evens) (bas y))) =
      proj (cyl i evens) (permOp (act i swapOdd) (permOp (act i swapEven) (bas y))) -
        proj (cyl i {0}) (permOp (act i swapOdd) (permOp (act i swapEven) (bas y)))
    rw [permOp_bas (act_act swapEven_swapEven), permOp_bas (act_act swapOdd_swapOdd), proj_bas,
      proj_bas, proj_bas]
    have hz : act i swapOdd (act i swapEven y) i = swapOdd (swapEven (y i)) := by
      rw [act_self, act_self]
    have m1 : act i swapOdd (act i swapEven y) ∈ cyl i evens ↔ swapOdd (swapEven (y i)) % 2 = 0 := by
      rw [← hz]; rfl
    have m2 : act i swapOdd (act i swapEven y) ∈ cyl i {0} ↔ swapOdd (swapEven (y i)) = 0 := by
      rw [← hz]; rfl
    by_cases hy : y i % 2 = 0
    · obtain ⟨h1, h2⟩ := swap_even hy
      rw [ite_eq_left (show y ∈ cyl i evens from hy), ite_eq_left (m1.2 h1),
        ite_eq_right fun h => h2 (m2.1 h), sub_zero, permOp_bas (act_act swapEven_swapEven),
        permOp_bas (act_act swapOdd_swapOdd)]
    · rw [ite_eq_right (show ¬ y ∈ cyl i evens from hy), map_zero, map_zero]
      by_cases h1 : swapOdd (swapEven (y i)) % 2 = 0
      · rw [ite_eq_left (m1.2 h1), ite_eq_left (m2.2 (swap_odd hy h1)), sub_self]
      · have h2 : swapOdd (swapEven (y i)) ≠ 0 := fun h => h1 (by rw [h])
        rw [ite_eq_right fun h => h1 (m1.1 h), ite_eq_right fun h => h2 (m2.1 h), sub_zero]

theorem disjointed_sw : Disjointed (sw (ι := ι)) := by
  intro i j hij
  have hji := hij.symm
  exact ⟨⟨cylP_comm _ _ _ _, (actW_cylP hij _ _).symm.half_right, (actW_cylP hij _ _).symm.half_right,
      cylP_comm _ _ _ _⟩,
    ⟨(actW_cylP hji _ _).half_left, (actW_comm hji _ _).half_left.half_right,
      (actW_comm hji _ _).half_left.half_right, (actW_cylP hji _ _).half_left⟩,
    ⟨(actW_cylP hji _ _).half_left, (actW_comm hji _ _).half_left.half_right,
      (actW_comm hji _ _).half_left.half_right, (actW_cylP hji _ _).half_left⟩,
    ⟨cylP_comm _ _ _ _, (actW_cylP hij _ _).symm.half_right, (actW_cylP hij _ _).symm.half_right,
      cylP_comm _ _ _ _⟩⟩

theorem sw_e_mem (i : ι) : (sw i).e ∈ faceIdeal i := by
  refine mem_faceIdeal.2 fun ε hε => ⟨0, proj (cyl i {0}), ?_⟩
  have h : cyl i {0} ⊆ strip i 0 := fun x hx => (show x i = 0 from hx).le
  obtain ⟨h1, h2⟩ := proj_mul_of_subset h
  refine ⟨h1, h2, ?_⟩
  change ‖proj (cyl i {0}) - proj (cyl i {0})‖ < ε
  rw [sub_self, norm_zero]; exact hε

theorem prod_e_bas (l : List ι) (y : ι → ℕ) [Decidable (∀ i ∈ l, y i = 0)] :
    (((l.map fun i => (sw i).e).prod : RoeN ι) : Op (ι → ℕ)) (bas y) =
      if ∀ i ∈ l, y i = 0 then bas y else 0 := by
  classical
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    change proj (cyl i {0}) ((((l.map fun i => (sw i).e).prod : RoeN ι) : Op (ι → ℕ)) (bas y)) = _
    rw [ih]
    by_cases h1 : ∀ j ∈ l, y j = 0
    · rw [ite_eq_left h1, proj_bas]
      by_cases h2 : y i = 0
      · rw [ite_eq_left (show y ∈ cyl i {0} from h2), ite_eq_left]
        exact fun j hj => (List.mem_cons.1 hj).elim (fun h => h ▸ h2) (h1 j)
      · rw [ite_eq_right (show ¬ y ∈ cyl i {0} from h2),
          ite_eq_right fun h => h2 (h i List.mem_cons_self)]
    · rw [ite_eq_right h1, map_zero,
        ite_eq_right fun h => h1 fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-! ### The function on the cube -/

/-- `exp (i π a t)`. -/
noncomputable def phase (a : ℝ) (t : I) : ℂ := Complex.exp ((a * Real.pi * (t : ℝ) : ℝ) * Complex.I)

theorem phase_mul (a : ℝ) (t : I) : phase a t * phase (-a) t = 1 := by
  rw [phase, phase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have : a * Real.pi * (t : ℝ) + -a * Real.pi * (t : ℝ) = 0 := by ring
  rw [this]; simp

theorem phase_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]

theorem phase_one_one : phase 1 1 = -1 := by simp [phase, Complex.exp_pi_mul_I]

theorem phase_two_one : phase 2 1 = 1 := by
  rw [phase, Set.Icc.coe_one, mul_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem continuous_phase (a : ℝ) : Continuous (phase a) := by unfold phase; fun_prop

theorem commute_scalar {A : Type*} [CStarAlgebra A] (c : ℂ) (x : A) : Commute x (c • (1 : A)) :=
  (Commute.one_right x).smul_right c

/-- **The uniform Roe algebra of `ℕ^ι` does not have the vanishing property for `ι`.** -/
theorem not_ghost_roe [Finite ι] : ¬ Ghost ι (RoeN ι) := by
  classical
  have := Fintype.ofFinite ι
  intro H
  let l : List ι := Finset.univ.toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  let y : I → RoeN ι := fun s => phase 2 s • 1
  let y' : I → RoeN ι := fun s => phase (-2) s • 1
  have hy : ∀ s x, Commute x (y s) := fun s x => commute_scalar _ x
  have hy' : ∀ s x, Commute x (y' s) := fun s x => commute_scalar _ x
  have hyy : ∀ s, y s * y' s = 1 := fun s => by
    change (phase 2 s • (1 : RoeN ι)) * (phase (-2) s • 1) = 1
    rw [smul_mul_smul_comm, phase_mul, mul_one, one_smul]
  have hyy' : ∀ s, y' s * y s = 1 := fun s => by rw [(hy s (y' s)).eq, hyy]
  let c : (ι → I) → ι → ℂ := fun t i => phase 1 (t i)
  let c' : (ι → I) → ι → ℂ := fun t i => phase (-1) (t i)
  have hc : ∀ t i, c t i * c' t i = 1 := fun t i => phase_mul 1 (t i)
  let Z : (ι → I) → I → RoeN ι × RoeN ι := fun t s => iter sw (c t) (c' t) (y s) (y' s) l
  let z : C((ι → I) × (I × Unit), RoeN ι) := ⟨fun p => (Z p.1 p.2.1).1, by
    have h1 : Continuous fun p : (ι → I) × (I × Unit) => c p.1 :=
      continuous_pi fun i => (continuous_phase 1).comp (by fun_prop)
    have h2 : Continuous fun p : (ι → I) × (I × Unit) => c' p.1 :=
      continuous_pi fun i => (continuous_phase (-1)).comp (by fun_prop)
    have h3 : Continuous fun p : (ι → I) × (I × Unit) => y p.2.1 :=
      ((continuous_phase 2).comp (by fun_prop)).smul continuous_const
    have h4 : Continuous fun p : (ι → I) × (I × Unit) => y' p.2.1 :=
      ((continuous_phase (-2)).comp (by fun_prop)).smul continuous_const
    exact (continuous_iter h1 h2 h3 h4 l).fst⟩
  have hz : ∀ t s u, z (t, (s, u)) = (Z t s).1 := fun _ _ _ => rfl
  have hloop : ∀ s : I, s = 0 ∨ s = 1 → phase 2 s = 1 ∧ phase (-2) s = 1 := by
    rintro s (rfl | rfl)
    · exact ⟨phase_zero _, phase_zero _⟩
    · have := phase_mul 2 1
      rw [phase_two_one, one_mul] at this
      exact ⟨phase_two_one, this⟩
  let L : I × Unit → NonUnitalStarSubalgebra ℂ (RoeN ι) := loopField fun _ => ⊤
  have hL : IsField L := IsField.loop ⟨fun _ => isCIdeal_top, fun _ => .of_forall fun _ => le_rfl⟩
  have hzs : IsUnitSection (cubeField faceIdeal L) z := by
    refine ⟨fun ⟨t, s, u⟩ => ?_, fun ⟨t, s, u⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := iter_mul (c := c t) (c' := c' t) disjointed_sw (hy s) (hy' s) (hc t)
        (hyy s) (hyy' s) hl
      exact ⟨⟨_, _, h1, h2⟩, rfl⟩
    · refine mem_cubeField.2 ⟨mem_loopField.2 ⟨trivial, fun hs => ?_⟩, fun i hi => ?_, fun ⟨i, hi⟩ => ?_⟩
      · have h1 : y s = 1 := by
          change phase 2 s • (1 : RoeN ι) = 1
          rw [(hloop s hs).1, one_smul]
        have h2 : y' s = 1 := by
          change phase (-2) s • (1 : RoeN ι) = 1
          rw [(hloop s hs).2, one_smul]
        have h3 : Z t s = (1, 1) := by
          change iter sw (c t) (c' t) (y s) (y' s) l = _
          rw [h1, h2, iter_triv (hc t)]
        rw [hz, h3, sub_self]
      · have h1 : c t i = -1 := by
          change phase 1 (t i) = -1
          rw [show t i = 1 from hi, phase_one_one]
        exact (iter_mem disjointed_sw (hy s) (hy' s) (hc t) (hyy s) (hyy' s) hl
          (isCIdeal_faceIdeal i) (hmem i) h1 (sw_e_mem i)).1
      · have h1 : c t i = 1 := by
          change phase 1 (t i) = 1
          rw [show t i = 0 from hi, phase_zero]
        have h3 : Z t s = (1, 1) := iter_face disjointed_sw (hy s) (hy' s) (hc t) (hyy s) (hyy' s) hl
          (hmem i) h1
        rw [hz, h3, sub_self]
  obtain ⟨W, hW, hW0, hW1⟩ := H (I × Unit) L faceIdeal hL isCIdeal_faceIdeal z hzs
  have hWm : ∀ t s, W (t, (s, ())) - 1 ∈ L (s, ()) ∧ ∀ i, W (t, (s, ())) - 1 ∈ faceIdeal i :=
    fun t s => by
      obtain ⟨h1, h2⟩ := NonUnitalStarAlgebra.mem_inf.1 (hW.mem (t, (s, ())))
      exact ⟨h1, mem_iInf'.1 h2⟩
  have hWb : ∀ t s, s = 0 ∨ s = 1 → (W (t, (s, ())) : Op (ι → ℕ)) = 1 := fun t s hs =>
    congrArg Subtype.val (sub_eq_zero.1 ((mem_loopField.1 (hWm t s).1).2 hs))
  refine false_of_null_loop (g := fun s x => if x = 0 then phase 2 s else 1)
    ⟨fun p => (W (p.1, (p.2, ())) : Op (ι → ℕ)), by fun_prop⟩
    (fun p => (hW.unit _).map (roe (⊤ : Setoid (ι → ℕ))).subtype)
    (fun s => congrArg Subtype.val (hW0 (s, ()))) (fun t => hWb t 0 (.inl rfl))
    (fun t => hWb t 1 (.inr rfl)) (fun p i => (hWm p.1 p.2).2 i) (fun s x w => ?_) (fun s => ?_)
    fun s x hx => ite_eq_right hx
  · -- the corner
    have h1 : W (1, (s, ())) = 1 + (l.map fun i => (sw i).e).prod * (y s - 1) := by
      rw [hW1, corner_apply, hz]
      exact iter_corner disjointed_sw (hy s) (hy' s) (hc _) (hyy s) (hyy' s) hl
        fun i => phase_one_one
    have h2 : (W (1, (s, ())) : Op (ι → ℕ)) (bas w) =
        (if w = 0 then phase 2 s else 1) • bas w := by
      have h3 : (l.map fun i => (sw i).e).prod * (y s - 1) =
          (phase 2 s - 1) • (l.map fun i => (sw i).e).prod := by
        change _ * (phase 2 s • (1 : RoeN ι) - 1) = _
        rw [mul_sub, mul_smul_comm, mul_one, sub_smul, one_smul]
      rw [h1, h3]
      change bas w + (phase 2 s - 1) •
        (((l.map fun i => (sw i).e).prod : RoeN ι) : Op (ι → ℕ)) (bas w) = _
      rw [prod_e_bas]
      by_cases hw : w = 0
      · rw [ite_eq_left fun i _ => congrFun hw i, ite_eq_left hw]; module
      · rw [ite_eq_right fun h => hw (funext fun i => h i (hmem i)), ite_eq_right hw, smul_zero,
          add_zero, one_smul]
    change ((W (1, (s, ())) : Op (ι → ℕ)) (bas w) : (ι → ℕ) → ℂ) x = _
    rw [h2]
    change (if w = 0 then phase 2 s else 1) * (bas w : (ι → ℕ) → ℂ) x = _
    rw [bas_apply]
    by_cases hxw : x = w
    · subst hxw; simp
    · simp [hxw]
  · change (if (0 : ι → ℕ) = 0 then phase 2 s else 1) = _
    rw [ite_eq_left rfl, phase]
    push_cast
    rfl

end TruthMines.ComplexityRankValues
