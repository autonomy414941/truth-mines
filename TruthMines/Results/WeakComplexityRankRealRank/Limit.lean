module

public import TruthMines.Results.WeakComplexityRankRealRank.Statement
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# The algebra of eventually coherent sequences

A `Tower` consists of C⋆-algebras `A n ⊆ B n`, connecting homomorphisms `φ n : B n → B (n + 1)`
mapping `A n` to `A (n + 1)`, and homomorphisms `ev n` from `B n` to finite-dimensional C⋆-algebras
`E n`. Its limit is the closure in the bounded product of the `E n` of the sequences that
eventually have the form `ev n (G n)` with `G (n + 1) = φ n (G n)`. It is an extension of the
inductive limit of the `A n`, modulo the elements killed by the `ev n`, by the `c₀`-sum of the
`E n`.

If the images of finitely many elements of each `A n` can be decomposed at some later stage, then
the limit has weak complexity rank at most one.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace TruthMines.Results.WeakComplexityRankRealRank

/-- A sequence of C⋆-algebras with connecting maps and finite-dimensional representations. -/
structure Tower where
  /-- The ambient algebras. -/
  B : ℕ → Type
  /-- The finite-dimensional targets. -/
  E : ℕ → Type
  [algB : ∀ n, CStarAlgebra (B n)]
  [algE : ∀ n, CStarAlgebra (E n)]
  [ntE : ∀ n, Nontrivial (E n)]
  [fdE : ∀ n, FiniteDimensional ℂ (E n)]
  /-- The algebras of the sequence. -/
  A : ∀ n, StarSubalgebra ℂ (B n)
  /-- The connecting maps. -/
  φ : ∀ n, B n →⋆ₐ[ℂ] B (n + 1)
  φ_mem : ∀ n b, b ∈ A n → φ n b ∈ A (n + 1)
  /-- The finite-dimensional representations. -/
  ev : ∀ n, B n →⋆ₐ[ℂ] E n

namespace Tower

attribute [instance] algB algE ntE fdE

variable (T : Tower)

/-- The bounded product of the finite-dimensional algebras. -/
abbrev Prod : Type := lp T.E ∞

instance : CStarAlgebra T.Prod where

variable {T}

/-- A sequence that from the index `N` on lies in the algebras `A n` and is compatible with the
connecting maps. -/
def Coherent (N : ℕ) (G : ∀ m, T.B m) : Prop :=
  ∀ m, N ≤ m → G m ∈ T.A m ∧ G (m + 1) = T.φ m (G m)

namespace Coherent

variable {N : ℕ} {G G' : ∀ m, T.B m}

theorem mono {N' : ℕ} (hG : Coherent N G) (h : N ≤ N') : Coherent N' G := fun m hm =>
  hG m (h.trans hm)

theorem add (hG : Coherent N G) (hG' : Coherent N G') : Coherent N (G + G') := fun m hm =>
  ⟨add_mem (hG m hm).1 (hG' m hm).1, by simp [(hG m hm).2, (hG' m hm).2]⟩

theorem sub (hG : Coherent N G) (hG' : Coherent N G') : Coherent N (G - G') := fun m hm =>
  ⟨sub_mem (hG m hm).1 (hG' m hm).1, by simp [(hG m hm).2, (hG' m hm).2]⟩

theorem mul (hG : Coherent N G) (hG' : Coherent N G') : Coherent N (G * G') := fun m hm =>
  ⟨mul_mem (hG m hm).1 (hG' m hm).1, by simp [(hG m hm).2, (hG' m hm).2]⟩

theorem star (hG : Coherent N G) : Coherent N (star G) := fun m hm =>
  ⟨star_mem (hG m hm).1, by simp [(hG m hm).2, map_star]⟩

theorem smul (c : ℂ) (hG : Coherent N G) : Coherent N (c • G) := fun m hm =>
  ⟨(T.A m).smul_mem (hG m hm).1 c, by simp [(hG m hm).2]⟩

theorem one : Coherent N (1 : ∀ m, T.B m) := fun m _ => ⟨one_mem _, by simp⟩

theorem norm_le (hG : Coherent N G) {m : ℕ} (hm : N ≤ m) : ‖G m‖ ≤ ‖G N‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [(hG m hm).2]
    exact (NonUnitalStarAlgHom.norm_apply_le (T.φ m) _).trans ih

end Coherent

theorem mul_app (x y : T.Prod) (m : ℕ) : (x * y) m = x m * y m := rfl

theorem sub_app (x y : T.Prod) (m : ℕ) : (x - y) m = x m - y m := rfl

theorem star_app (x : T.Prod) (m : ℕ) : (star x) m = star (x m) := rfl

theorem one_app (m : ℕ) : (1 : T.Prod) m = 1 := rfl

/-- The norm of a sequence with a coherent tail. -/
theorem norm_le_of_coherent {N : ℕ} {G : ∀ m, T.B m} (hG : Coherent N G) {z : T.Prod} {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : ∀ m < N, ‖z m‖ ≤ δ) (hz' : ∀ m, N ≤ m → z m = T.ev m (G m))
    (hGN : ‖G N‖ ≤ δ) : ‖z‖ ≤ δ := by
  refine lp.norm_le_of_forall_le hδ fun m => ?_
  rcases lt_or_ge m N with h | h
  · exact hz m h
  · rw [hz' m h]
    exact ((NonUnitalStarAlgHom.norm_apply_le (T.ev m) _).trans (hG.norm_le h)).trans hGN

/-- Every element of `A N` starts a coherent sequence, and the first terms can be prescribed. -/
theorem exists_lift (N : ℕ) {y : T.B N} (hy : y ∈ T.A N) (f : ∀ m, T.E m) :
    ∃ (x : T.Prod) (G : ∀ m, T.B m), Coherent N G ∧ G N = y ∧ (∀ m < N, x m = f m) ∧
      ∀ m, N ≤ m → x m = T.ev m (G m) := by
  let G : ∀ m, T.B m := fun m =>
    if h : N ≤ m then Nat.leRecOn h (fun {k} b => T.φ k b) y else 0
  have hN : G N = y := by
    simp only [G, le_refl, dite_true]
    exact Nat.leRecOn_self y
  have hsucc : ∀ m, N ≤ m → G (m + 1) = T.φ m (G m) := fun m hm => by
    simp only [G, hm, hm.trans m.le_succ, dite_true]
    exact Nat.leRecOn_succ hm y
  have hG : Coherent N G := fun m hm => by
    refine ⟨?_, hsucc m hm⟩
    induction m, hm using Nat.le_induction with
    | base => rwa [hN]
    | succ m hm ih => rw [hsucc m hm]; exact T.φ_mem m _ ih
  let x : ∀ m, T.E m := fun m => if N ≤ m then T.ev m (G m) else f m
  have hx : Memℓp x ∞ := by
    refine memℓp_infty ⟨‖y‖ + ∑ i ∈ Finset.range N, ‖f i‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    have h0 : 0 ≤ ∑ i ∈ Finset.range N, ‖f i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases h : N ≤ m
    · simp only [x, h, ite_true]
      have := (NonUnitalStarAlgHom.norm_apply_le (T.ev m) (G m)).trans (hG.norm_le h)
      rw [hN] at this
      linarith
    · simp only [x, h, ite_false]
      have := Finset.single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (not_le.1 h))
      linarith [norm_nonneg y]
  refine ⟨⟨x, hx⟩, G, hG, hN, fun m hm => ?_, fun m hm => ?_⟩
  · change (if N ≤ m then _ else _) = _
    rw [ite_eq_right (not_le.2 hm)]
  · change (if N ≤ m then _ else _) = _
    rw [ite_eq_left hm]

/-- The sequences with a coherent tail that lies in `C` at the stage `N`. -/
def tailAlgebra (N : ℕ) (C : StarSubalgebra ℂ (T.B N)) : StarSubalgebra ℂ T.Prod where
  carrier := {x | ∃ G, Coherent N G ∧ G N ∈ C ∧ ∀ m, N ≤ m → x m = T.ev m (G m)}
  mul_mem' := by
    rintro x y ⟨G, hG, hC, hx⟩ ⟨G', hG', hC', hy⟩
    refine ⟨G * G', hG.mul hG', mul_mem hC hC', fun m hm => ?_⟩
    rw [lp.infty_coeFn_mul, Pi.mul_apply, hx m hm, hy m hm, Pi.mul_apply, map_mul]
  add_mem' := by
    rintro x y ⟨G, hG, hC, hx⟩ ⟨G', hG', hC', hy⟩
    refine ⟨G + G', hG.add hG', add_mem hC hC', fun m hm => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, hx m hm, hy m hm, Pi.add_apply, map_add]
  algebraMap_mem' c := by
    refine ⟨c • 1, Coherent.one.smul c, C.smul_mem (one_mem C) c, fun m _ => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, lp.infty_coeFn_one]
    simp
  star_mem' := by
    rintro x ⟨G, hG, hC, hx⟩
    refine ⟨star G, hG.star, star_mem hC, fun m hm => ?_⟩
    rw [lp.coeFn_star, Pi.star_apply, hx m hm, Pi.star_apply, map_star]

variable (T)

/-- The sequences with a coherent tail. -/
def eventual : StarSubalgebra ℂ T.Prod where
  carrier := {x | ∃ N G, Coherent N G ∧ ∀ m, N ≤ m → x m = T.ev m (G m)}
  mul_mem' := by
    rintro x y ⟨N, G, hG, hx⟩ ⟨N', G', hG', hy⟩
    refine ⟨max N N', G * G', (hG.mono (le_max_left _ _)).mul (hG'.mono (le_max_right _ _)),
      fun m hm => ?_⟩
    rw [lp.infty_coeFn_mul, Pi.mul_apply, hx m ((le_max_left _ _).trans hm),
      hy m ((le_max_right _ _).trans hm), Pi.mul_apply, map_mul]
  add_mem' := by
    rintro x y ⟨N, G, hG, hx⟩ ⟨N', G', hG', hy⟩
    refine ⟨max N N', G + G', (hG.mono (le_max_left _ _)).add (hG'.mono (le_max_right _ _)),
      fun m hm => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, hx m ((le_max_left _ _).trans hm),
      hy m ((le_max_right _ _).trans hm), Pi.add_apply, map_add]
  algebraMap_mem' c := by
    refine ⟨0, c • 1, Coherent.one.smul c, fun m _ => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, lp.infty_coeFn_one]
    simp
  star_mem' := by
    rintro x ⟨N, G, hG, hx⟩
    refine ⟨N, star G, hG.star, fun m hm => ?_⟩
    rw [lp.coeFn_star, Pi.star_apply, hx m hm, Pi.star_apply, map_star]

/-- The limit algebra. -/
def limit : StarSubalgebra ℂ T.Prod := T.eventual.topologicalClosure

instance : IsClosed (T.limit : Set T.Prod) :=
  StarSubalgebra.isClosed_topologicalClosure _

instance : CStarAlgebra T.limit := StarSubalgebra.cstarAlgebra T.limit

variable {T}

theorem tailAlgebra_le (N : ℕ) (C : StarSubalgebra ℂ (T.B N)) : tailAlgebra N C ≤ T.limit := by
  rintro x ⟨G, hG, -, hx⟩
  exact StarSubalgebra.le_topologicalClosure _ ⟨N, G, hG, hx⟩

theorem exists_eventual_near (x : T.limit) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : T.Prod) (N : ℕ) (G : ∀ m, T.B m), Coherent N G ∧ (∀ m, N ≤ m → y m = T.ev m (G m)) ∧
      ‖(x : T.Prod) - y‖ < ε := by
  have hx : (x : T.Prod) ∈ closure (T.eventual : Set T.Prod) := x.2
  obtain ⟨y, ⟨N, G, hG, hy⟩, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨y, N, G, hG, hy, by rwa [← dist_eq_norm]⟩

/-- A tail algebra is finite-dimensional if `ev N` is injective on its algebra at stage `N`. -/
theorem finiteDimensional_tail {N : ℕ} {C : StarSubalgebra ℂ (T.B N)}
    (hC : ∀ c ∈ C, T.ev N c = 0 → c = 0) :
    FiniteDimensional ℂ ((tailAlgebra N C).comap T.limit.subtype) := by
  let L : (tailAlgebra N C).comap T.limit.subtype →ₗ[ℂ] ∀ m : Fin (N + 1), T.E m :=
    { toFun := fun x m => ((x : T.limit) : T.Prod) m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective L ((injective_iff_map_eq_zero L).2 ?_)
  rintro ⟨x, G, hG, hGC, hx⟩ h0
  have h1 : ∀ m : Fin (N + 1), (x : T.Prod) m = 0 := fun m => congrFun h0 m
  have h2 : G N = 0 := hC _ hGC (by
    rw [← hx N le_rfl]
    exact h1 ⟨N, N.lt_succ_self⟩)
  refine Subtype.ext (Subtype.ext (norm_le_zero_iff.1 ?_))
  refine norm_le_of_coherent hG le_rfl (fun m hm => ?_) hx (by rw [h2, norm_zero])
  exact (norm_eq_zero.2 (h1 ⟨m, hm.trans N.lt_succ_self⟩)).le

variable (T)

/-- Finitely many coherent sequences can be decomposed at some later stage. -/
def Decomposable : Prop :=
  ∀ (N₀ : ℕ) (ι : Type) [Finite ι] (G : ι → ∀ m, T.B m), (∀ i, Coherent N₀ (G i)) →
    ∀ ε : ℝ, 0 < ε → ∃ N, N₀ ≤ N ∧ ∃ k ∈ T.A N, ‖k‖ ≤ 1 ∧ ∃ C D : StarSubalgebra ℂ (T.B N),
      C ≤ T.A N ∧ D ≤ T.A N ∧ (∀ c ∈ C, T.ev N c = 0 → c = 0) ∧ (∀ d ∈ D, T.ev N d = 0 → d = 0) ∧
        ∀ i, star k * k * G i N = G i N * (star k * k) ∧
          (∃ c ∈ C, ‖star k * k * G i N - c‖ ≤ ε) ∧ ∃ d ∈ D, ‖(1 - star k * k) * G i N - d‖ ≤ ε

variable {T}

theorem weakComplexityRankLEOne (hT : T.Decomposable) : WeakComplexityRankLEOne T.limit := by
  intro X ε hε
  choose y n G hG hy hxy using fun x : X => exists_eventual_near (x : T.limit) (ε := ε / 4)
    (by positivity)
  obtain ⟨N₀, hN₀⟩ := (Set.finite_range n).bddAbove
  have hn : ∀ x, n x ≤ N₀ := fun x => hN₀ ⟨x, rfl⟩
  obtain ⟨N, hN, k, hkA, hk1, C, D, hCA, hDA, hCi, hDi, hdec⟩ :=
    hT N₀ X G (fun x => (hG x).mono (hn x)) (ε / 4) (by positivity)
  obtain ⟨κ, Gk, hGk, hGkN, hκ0, hκ⟩ := exists_lift N hkA 0
  have hκmem : κ ∈ T.limit :=
    StarSubalgebra.le_topologicalClosure _ ⟨N, Gk, hGk, hκ⟩
  let κ' : T.limit := ⟨κ, hκmem⟩
  have hκ1 : ‖κ‖ ≤ 1 := norm_le_of_coherent hGk zero_le_one (fun m hm => by simp [hκ0 m hm]) hκ
    (by rwa [hGkN])
  have hh1 : ‖star κ' * κ'‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) hκ1).trans hκ1
  obtain ⟨h, hh⟩ : ∃ h : T.Prod, h = star κ * κ := ⟨_, rfl⟩
  have hhn : ‖h‖ ≤ 1 := by rw [hh]; exact hh1
  have hhm : ∀ m, N ≤ m → h m = T.ev m ((star Gk * Gk) m) := fun m hm => by
    rw [hh, mul_app, star_app, hκ m hm, Pi.mul_apply, Pi.star_apply, map_mul, map_star]
  have hh0 : ∀ m < N, h m = 0 := fun m hm => by
    rw [hh, mul_app, hκ0 m hm, Pi.zero_apply, mul_zero]
  have hGh : Coherent N (star Gk * Gk) := hGk.star.mul hGk
  have hGhN : (star Gk * Gk) N = star k * k := by rw [Pi.mul_apply, Pi.star_apply, hGkN]
  refine ⟨(tailAlgebra N C).comap T.limit.subtype, (tailAlgebra N D).comap T.limit.subtype,
    star κ' * κ', finiteDimensional_tail hCi, finiteDimensional_tail hDi, ⟨κ', rfl⟩, hh1, ?_⟩
  intro x hx
  set x' : X := ⟨x, hx⟩
  have hGx : Coherent N (G x') := (hG x').mono ((hn x').trans hN)
  have hyx : ∀ m, N ≤ m → y x' m = T.ev m (G x' m) := fun m hm =>
    hy x' m (((hn x').trans hN).trans hm)
  have hxy' : ‖(x : T.Prod) - y x'‖ < ε / 4 := hxy x'
  obtain ⟨hcomm, ⟨c, hcC, hc⟩, d, hdD, hd⟩ := hdec x'
  refine ⟨?_, ?_, ?_⟩
  · have e1 : h * y x' = y x' * h := by
      rw [← sub_eq_zero]
      refine norm_le_zero_iff.1 (norm_le_of_coherent ((hGh.mul hGx).sub (hGx.mul hGh)) le_rfl
        (fun m hm => ?_) (fun m hm => ?_) ?_)
      · rw [sub_app, mul_app, mul_app, hh0 m hm, zero_mul, mul_zero, sub_zero, norm_zero]
      · rw [sub_app, mul_app, mul_app, hhm m hm, hyx m hm, ← map_mul, ← map_mul, ← map_sub]
        rfl
      · rw [Pi.sub_apply, Pi.mul_apply (star Gk * Gk), Pi.mul_apply (G x'), hGhN, hcomm, sub_self,
          norm_zero]
    have e2 : h * (x : T.Prod) - x * h = h * (x - y x') - (x - y x') * h := by
      rw [mul_sub, sub_mul, e1]; abel
    change ‖star κ * κ * (x : T.Prod) - x * (star κ * κ)‖ < ε
    rw [← hh, e2]
    have b1 : ‖h * (x - y x')‖ ≤ ‖(x : T.Prod) - y x'‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhn)
    have b2 : ‖(x - y x') * h‖ ≤ ‖(x : T.Prod) - y x'‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hhn)
    have := norm_sub_le (h * (x - y x')) ((x - y x') * h)
    linarith
  · obtain ⟨z, Gz, hGz, hGzN, hz0, hz⟩ := exists_lift N (hCA hcC) 0
    have hzt : z ∈ tailAlgebra N C := ⟨Gz, hGz, by rwa [hGzN], hz⟩
    refine ⟨⟨z, tailAlgebra_le N C hzt⟩, hzt, ?_⟩
    change ‖star κ * κ * (x : T.Prod) - z‖ < ε
    rw [← hh]
    have e1 : ‖h * y x' - z‖ ≤ ε / 4 := by
      refine norm_le_of_coherent ((hGh.mul hGx).sub hGz) (by positivity) (fun m hm => ?_)
        (fun m hm => ?_) ?_
      · rw [sub_app, mul_app, hh0 m hm, hz0 m hm, zero_mul, Pi.zero_apply, sub_zero, norm_zero]
        positivity
      · rw [sub_app, mul_app, hhm m hm, hyx m hm, hz m hm, ← map_mul, ← map_sub]
        rfl
      · rwa [Pi.sub_apply, Pi.mul_apply (star Gk * Gk), hGhN, hGzN]
    have e2 : h * (x : T.Prod) - z = h * (x - y x') + (h * y x' - z) := by
      rw [mul_sub]; abel
    rw [e2]
    have b1 : ‖h * (x - y x')‖ ≤ ‖(x : T.Prod) - y x'‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhn)
    have := norm_add_le (h * (x - y x')) (h * y x' - z)
    linarith
  · obtain ⟨z, Gz, hGz, hGzN, hz0, hz⟩ := exists_lift N (hDA hdD) (y x')
    have hzt : z ∈ tailAlgebra N D := ⟨Gz, hGz, by rwa [hGzN], hz⟩
    refine ⟨⟨z, tailAlgebra_le N D hzt⟩, hzt, ?_⟩
    change ‖(1 - star κ * κ) * (x : T.Prod) - z‖ < ε
    rw [← hh]
    have e1 : ‖(1 - h) * y x' - z‖ ≤ ε / 4 := by
      refine norm_le_of_coherent (((Coherent.one.sub hGh).mul hGx).sub hGz) (by positivity)
        (fun m hm => ?_) (fun m hm => ?_) ?_
      · rw [sub_app, mul_app, sub_app, one_app, hh0 m hm, hz0 m hm, sub_zero, one_mul, sub_self,
          norm_zero]
        positivity
      · rw [sub_app, mul_app, sub_app, one_app, hhm m hm, hyx m hm, hz m hm, ← map_one (T.ev m),
          ← map_sub, ← map_mul, ← map_sub]
        rfl
      · rwa [Pi.sub_apply, Pi.mul_apply (1 - star Gk * Gk), Pi.sub_apply 1, hGhN, hGzN,
          Pi.one_apply]
    have e2 : (1 - h) * (x : T.Prod) - z =
        (x - y x') - h * (x - y x') + ((1 - h) * y x' - z) := by
      simp only [sub_mul, mul_sub, one_mul]; abel
    rw [e2]
    have b1 : ‖h * (x - y x')‖ ≤ ‖(x : T.Prod) - y x'‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhn)
    have := norm_add_le ((x : T.Prod) - y x' - h * (x - y x')) ((1 - h) * y x' - z)
    have := norm_sub_le ((x : T.Prod) - y x') (h * (x - y x'))
    linarith

/-- The limit is separable if the ambient algebras are. -/
theorem separableSpace_limit [∀ n, SecondCountableTopology (T.B n)] :
    TopologicalSpace.SeparableSpace T.limit := by
  suffices h : TopologicalSpace.IsSeparable (T.eventual : Set T.Prod) from
    TopologicalSpace.IsSeparable.separableSpace h.closure
  choose Λ Γ hΓ hΓN hΛ hΛ' using
    fun (N : ℕ) (p : (∀ m : Fin N, T.E m) × T.A N) =>
      exists_lift N p.2.2 fun m => if h : m < N then p.1 ⟨m, h⟩ else 0
  have hdist : ∀ N p q, dist (Λ N p) (Λ N q) ≤ dist p q := fun N p q => by
    rw [dist_eq_norm]
    refine norm_le_of_coherent ((hΓ N p).sub (hΓ N q)) dist_nonneg (fun m hm => ?_)
      (fun m hm => ?_) ?_
    · rw [lp.coeFn_sub, Pi.sub_apply, hΛ N p m hm, hΛ N q m hm]
      simp only [hm, dite_true]
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist p.1 q.1 ⟨m, hm⟩).trans (le_max_left _ _)
    · rw [lp.coeFn_sub, Pi.sub_apply, hΛ' N p m hm, hΛ' N q m hm, Pi.sub_apply, map_sub]
    · rw [Pi.sub_apply, hΓN, hΓN, ← dist_eq_norm]
      exact le_max_right _ _
  have hcont : ∀ N, Continuous (Λ N) := fun N =>
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using hdist N)).continuous
  have hfd : ∀ m, SecondCountableTopology (T.E m) := fun m =>
    haveI := FiniteDimensional.proper ℂ (T.E m)
    inferInstance
  refine (TopologicalSpace.IsSeparable.iUnion fun N =>
    TopologicalSpace.isSeparable_range (hcont N)).mono ?_
  rintro x ⟨N, G, hG, hx⟩
  refine Set.mem_iUnion.2 ⟨N, ⟨(fun m => x m, ⟨G N, (hG N le_rfl).1⟩), ?_⟩⟩
  rw [← sub_eq_zero]
  refine norm_le_zero_iff.1 (norm_le_of_coherent
    ((hΓ N (fun m => x m, ⟨G N, (hG N le_rfl).1⟩)).sub hG) le_rfl (fun m hm => ?_)
    (fun m hm => ?_) ?_)
  · rw [lp.coeFn_sub, Pi.sub_apply, hΛ N _ m hm]
    simp [hm]
  · rw [lp.coeFn_sub, Pi.sub_apply, hΛ' N _ m hm, hx m hm, Pi.sub_apply, map_sub]
  · rw [Pi.sub_apply, hΓN, sub_self, norm_zero]

end Tower

end TruthMines.Results.WeakComplexityRankRealRank
