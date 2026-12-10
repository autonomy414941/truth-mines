import TruthMines.OpenlyDisjointCycles.Scaling
import TruthMines.OpenlyDisjointCycles.Witness10
import TruthMines.OpenlyDisjointCycles.Witness27

/-!
# Upper bounds for Seymour's problem on openly disjoint cycles

Seymour asked in 2005 whether every `r`-regular digraph has `r` cycles through some vertex that
pairwise share only that vertex. `seymourNumber r` is the number `c_r`: the least `t` such that
some finite nonempty `r`-regular digraph has at most `t` such cycles through each of its vertices.

* `exists_isRegular_cycleBound`: for every `r` there is a finite nonempty `r`-regular digraph with
  at most `8 ⌈r / 10⌉` openly disjoint cycles through each vertex. Hence `seymourNumber_le`:
  `c_r ≤ 8 ⌈r / 10⌉`, and in particular `seymourNumber_ten_le`: `c_10 ≤ 8`.
* `exists_isRegular_cycleBound'`, `seymourNumber_le'`: the same with `21 ⌈r / 27⌉`.
* `five_mul_seymourNumber_le`, `nine_mul_seymourNumber_le`: `c_r ≤ (4 r + 36) / 5` and
  `c_r ≤ (7 r + 182) / 9`, so `c_r / r` is at most `7 / 9 + 182 / (9 r)`.
* `seymourNumber_pos`: `c_r ≥ 1` for `r ≥ 1`, because a nonempty finite digraph in which every
  vertex has an in-neighbour contains a cycle (`Digraph.exists_cycleThrough`). The vertex set must
  be nonempty here: on the empty vertex set every condition holds for every `r` and `t`.

The proofs start from two explicit digraphs, `good_ten_eight` (`10`-regular, `88` vertices,
a separator of at most `8` vertices at every vertex) and `good_twentyseven_twentyone`
(`27`-regular, `240` vertices, separators of at most `21` vertices). The kernel checks them from
the certificates in `Witness10.lean` and `Witness27.lean`. `Good.mul` (blow-up) and `Good.mono`
(deletion of perfect matchings) carry them to every degree.

The two digraphs are the members `D(1, 4)` and `D(3, 12)` of the capped family `D(b, l)` in
`experiments/openly-disjoint-cycles/README.md` (whose paper asymptotic bound is `3 - √5`).
`UncappedTwoSidedDigraph.lean` and `QuarticAsymptoticBound.lean` symbolically formalize the
strictly stronger uncapped transitive-chain family `D*(b, l)` (`2 b r = l(l + 1)`) for all
admissible `(b, l)`, breaking the `3 - √5` barrier down to the sharp quartic constant
`C* ≈ 0.7618195944 < 38091 / 50000 < 3 - √5`.
-/

namespace TruthMines.OpenlyDisjointCycles

/-- Some finite nonempty `r`-regular digraph has a separator of size at most `t` at every
vertex. -/
def Good (r t : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
    D.IsRegular r ∧ ∀ v, D.HasSeparator v t

/-- A valid certificate with at least one vertex gives such a digraph. -/
theorem Certificate.good (c : Certificate) (h : c.Valid) (hn : 0 < c.n) : Good c.r c.t :=
  ⟨Fin c.n, inferInstance, ⟨⟨0, hn⟩⟩, c.toDigraph h, c.toDigraph_isRegular h,
    c.toDigraph_hasSeparator h⟩

/-- The digraph with one vertex and no arc. -/
theorem Good.zero : Good 0 0 := by
  have hcard : ∀ s : Set Unit, (∀ w, w ∉ s) → s.ncard = 0 := fun s hs => by
    rw [Set.eq_empty_of_forall_notMem hs, Set.ncard_empty]
  refine ⟨Unit, inferInstance, ⟨()⟩, ⟨fun _ _ => False, fun _ h => h⟩, fun v => ?_, fun v => ?_⟩
  · exact ⟨hcard _ fun w hw => hw, hcard _ fun u hu => hu⟩
  · exact ⟨{v}, ∅, rfl, fun w _ x hwx => hwx.elim, fun u huv => huv.elim, Nat.zero_le _⟩

/-- Blow-up: the degree and the size of the separators are multiplied by `m`. -/
theorem Good.mul {r t : ℕ} (h : Good r t) {m : ℕ} (hm : 0 < m) : Good (r * m) (t * m) := by
  obtain ⟨V, _, ⟨v⟩, D, hreg, hsep⟩ := h
  exact ⟨V × Fin m, inferInstance, ⟨(v, ⟨0, hm⟩)⟩, D.blowUp m, hreg.blowUp m,
    fun x => (hsep x.1).blowUp m x.2⟩

/-- Monotonicity: a smaller degree is reached by deleting perfect matchings. -/
theorem Good.mono {R r t : ℕ} (h : Good R t) (hr : r ≤ R) : Good r t := by
  obtain ⟨V, _, hV, D, hreg, hsep⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨D', hsub, hreg'⟩ := Digraph.IsRegular.exists_sub_add d hreg
  exact ⟨V, inferInstance, hV, D', hreg', fun v => (hsep v).of_sub hsub⟩

/-- A digraph with separators of size at most `t` has at most `t` openly disjoint cycles through
each vertex. -/
theorem Good.exists_cycleBound {r t : ℕ} (h : Good r t) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
      D.IsRegular r ∧ D.CycleBound t := by
  obtain ⟨V, hV, hne, D, hreg, hsep⟩ := h
  exact ⟨V, hV, hne, D, hreg, Digraph.cycleBound_of_hasSeparator hsep⟩

/-- `(r + r₀ - 1) / r₀` is `⌈r / r₀⌉`, and `r ≤ r₀ ⌈r / r₀⌉`. -/
theorem le_mul_ceil {r₀ : ℕ} (hr₀ : 0 < r₀) (r : ℕ) : r ≤ r₀ * ((r + r₀ - 1) / r₀) := by
  have h1 := Nat.div_add_mod (r + r₀ - 1) r₀
  have h2 := Nat.mod_lt (r + r₀ - 1) hr₀
  generalize r₀ * ((r + r₀ - 1) / r₀) = P at h1 ⊢
  generalize (r + r₀ - 1) % r₀ = M at h1 h2
  omega

/-- Scaling and monotonicity together: one digraph of degree `r₀` with separators of size at
most `t₀` gives, for every `r`, a digraph of degree `r` with separators of size at most
`t₀ ⌈r / r₀⌉`. For `r = 0` this is the digraph with one vertex. -/
theorem Good.mul_ceil {r₀ t₀ : ℕ} (h : Good r₀ t₀) (hr₀ : 0 < r₀) (r : ℕ) :
    Good r (t₀ * ((r + r₀ - 1) / r₀)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : (0 + r₀ - 1) / r₀ = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0, Nat.mul_zero]
    exact Good.zero
  · have hm : 0 < (r + r₀ - 1) / r₀ := Nat.div_pos (by omega) hr₀
    exact (h.mul hm).mono (le_mul_ceil hr₀ r)

/-- The number `c_r` of Seymour's problem: the least `t` such that some finite nonempty
`r`-regular digraph has at most `t` openly disjoint cycles through each vertex. -/
noncomputable def seymourNumber (r : ℕ) : ℕ :=
  sInf {t | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
    D.IsRegular r ∧ D.CycleBound t}

theorem Good.seymourNumber_le {r t : ℕ} (h : Good r t) : seymourNumber r ≤ t :=
  Nat.sInf_le h.exists_cycleBound

/-- The digraph `D(1, 4)`: `10`-regular on `88` vertices, separators of size at most `8`. -/
theorem good_ten_eight : Good 10 8 := witness10.good witness10_valid (by decide)

/-- The digraph `D(3, 12)`: `27`-regular on `240` vertices, separators of size at most `21`. -/
theorem good_twentyseven_twentyone : Good 27 21 :=
  witness27.good witness27_valid (by decide)

/-- For every `r` there is a finite nonempty `r`-regular digraph with at most `8 ⌈r / 10⌉` openly
disjoint cycles through each vertex. -/
theorem exists_isRegular_cycleBound (r : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
      D.IsRegular r ∧ D.CycleBound (8 * ((r + 9) / 10)) :=
  (good_ten_eight.mul_ceil (by omega) r).exists_cycleBound

/-- For every `r` there is a finite nonempty `r`-regular digraph with at most `21 ⌈r / 27⌉`
openly disjoint cycles through each vertex. -/
theorem exists_isRegular_cycleBound' (r : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
      D.IsRegular r ∧ D.CycleBound (21 * ((r + 26) / 27)) :=
  (good_twentyseven_twentyone.mul_ceil (by omega) r).exists_cycleBound

/-- `c_10 ≤ 8`. -/
theorem seymourNumber_ten_le : seymourNumber 10 ≤ 8 := good_ten_eight.seymourNumber_le

/-- `c_27 ≤ 21`. -/
theorem seymourNumber_twentyseven_le : seymourNumber 27 ≤ 21 :=
  good_twentyseven_twentyone.seymourNumber_le

/-- `c_r ≤ 8 ⌈r / 10⌉` for every `r`. -/
theorem seymourNumber_le (r : ℕ) : seymourNumber r ≤ 8 * ((r + 9) / 10) :=
  Nat.sInf_le (exists_isRegular_cycleBound r)

/-- `c_r ≤ 21 ⌈r / 27⌉` for every `r`. -/
theorem seymourNumber_le' (r : ℕ) : seymourNumber r ≤ 21 * ((r + 26) / 27) :=
  Nat.sInf_le (exists_isRegular_cycleBound' r)

/-- `c_r ≤ (4 r + 36) / 5`: the ratio `c_r / r` is at most `4 / 5 + 36 / (5 r)`. -/
theorem five_mul_seymourNumber_le (r : ℕ) : 5 * seymourNumber r ≤ 4 * r + 36 := by
  have h := seymourNumber_le r
  omega

/-- `c_r ≤ (7 r + 182) / 9`: the ratio `c_r / r` is at most `7 / 9 + 182 / (9 r)`. -/
theorem nine_mul_seymourNumber_le (r : ℕ) : 9 * seymourNumber r ≤ 7 * r + 182 := by
  have h := seymourNumber_le' r
  omega

namespace Digraph

variable {V : Type*}

/-- `D.IsWalk u l` says that `u → l₁ → ⋯ → lₖ` is a walk of `D`, where `l = [l₁, …, lₖ]`. -/
def IsWalk (D : Digraph V) : V → List V → Prop
  | _, [] => True
  | u, w :: l => D.Adj u w ∧ D.IsWalk w l

/-- On a walk `x → l₁ → ⋯ → lₖ` without repeated vertices, the part from `x` to a later vertex
`y` is a walk that closes at `y` and avoids `y`. -/
theorem exists_closes_of_mem {D : Digraph V} (l : List V) :
    ∀ x, D.IsWalk x l → (x :: l).Nodup → ∀ y ∈ l,
      ∃ l₁, D.Closes y x l₁ ∧ l₁.Nodup ∧ y ∉ l₁ ∧ ∀ z ∈ l₁, z ∈ l := by
  induction l with
  | nil => intro x _ _ y hy; simp at hy
  | cons w l ih =>
    intro x hwalk hnd y hy
    obtain ⟨hxw, hrest⟩ := hwalk
    have hnd' : (w :: l).Nodup := (List.nodup_cons.mp hnd).2
    have hwl : w ∉ l := (List.nodup_cons.mp hnd').1
    rcases List.mem_cons.mp hy with hyw | hyl
    · exact ⟨[], hyw ▸ hxw, List.nodup_nil, List.not_mem_nil,
        fun z hz => absurd hz List.not_mem_nil⟩
    · obtain ⟨l₁, hcl, hnd₁, hy₁, hsub⟩ := ih w hrest hnd' y hyl
      have hyw : y ≠ w := fun e => hwl (e ▸ hyl)
      refine ⟨w :: l₁, ⟨hxw, hcl⟩, List.nodup_cons.mpr ⟨fun hmem => hwl (hsub w hmem), hnd₁⟩,
        fun hmem => ?_, fun z hz => ?_⟩
      · rcases List.mem_cons.mp hmem with e | e
        · exact hyw e
        · exact hy₁ e
      · rcases List.mem_cons.mp hz with e | e
        · exact List.mem_cons.mpr (Or.inl e)
        · exact List.mem_cons.mpr (Or.inr (hsub z e))

/-- A nonempty finite digraph in which every vertex has an in-neighbour contains a cycle. -/
theorem exists_cycleThrough [Fintype V] [Nonempty V] (D : Digraph V)
    (h : ∀ v, ∃ u, D.Adj u v) : ∃ v, Nonempty (D.CycleThrough v) := by
  by_contra hno
  have key : ∀ n : ℕ, ∃ x l, l.length = n ∧ (x :: l).Nodup ∧ D.IsWalk x l := by
    intro n
    induction n with
    | zero => exact ⟨Classical.arbitrary V, [], rfl, List.nodup_singleton _, trivial⟩
    | succ n ih =>
      obtain ⟨x, l, hlen, hnd, hwalk⟩ := ih
      obtain ⟨y, hyx⟩ := h x
      have hne : y ≠ x := fun e => D.loopless x (e ▸ hyx)
      by_cases hy : y ∈ x :: l
      · exfalso
        have hyl : y ∈ l := by
          rcases List.mem_cons.mp hy with e | e
          · exact absurd e hne
          · exact e
        obtain ⟨l₁, hcl, hnd₁, hy₁, hsub⟩ := exists_closes_of_mem l x hwalk hnd y hyl
        have hx₁ : x ∉ l₁ := fun hmem => (List.nodup_cons.mp hnd).1 (hsub x hmem)
        refine hno ⟨y, ⟨⟨x :: l₁, List.nodup_cons.mpr ⟨hx₁, hnd₁⟩, fun hmem => ?_, ⟨hyx, hcl⟩⟩⟩⟩
        rcases List.mem_cons.mp hmem with e | e
        · exact hne e
        · exact hy₁ e
      · exact ⟨y, x :: l, by rw [List.length_cons, hlen], List.nodup_cons.mpr ⟨hy, hnd⟩,
          ⟨hyx, hwalk⟩⟩
  obtain ⟨x, l, hlen, hnd, -⟩ := key (Fintype.card V)
  have hle := hnd.length_le_card
  rw [List.length_cons, hlen] at hle
  omega

/-- A nonempty finite `r`-regular digraph with `r ≥ 1` has a cycle, so `CycleBound D 0` fails. -/
theorem IsRegular.not_cycleBound_zero [Fintype V] [Nonempty V] {D : Digraph V} {r : ℕ}
    (h : D.IsRegular r) (hr : 0 < r) : ¬D.CycleBound 0 := by
  intro hb
  have hin : ∀ v, ∃ u, D.Adj u v := fun v => by
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (s := {u | D.Adj u v}) (by rw [(h v).2]; omega)
    exact ⟨u, hu⟩
  obtain ⟨v, ⟨c⟩⟩ := D.exists_cycleThrough hin
  have := hb v [c] (List.pairwise_singleton _ c)
  simp at this

end Digraph

/-- `c_r ≥ 1` for every `r ≥ 1`. -/
theorem seymourNumber_pos {r : ℕ} (hr : 0 < r) : 0 < seymourNumber r := by
  obtain ⟨V, _, _, D, hreg, hb⟩ : ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
      D.IsRegular r ∧ D.CycleBound (seymourNumber r) :=
    Nat.sInf_mem (s := {t | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
      D.IsRegular r ∧ D.CycleBound t}) ⟨_, exists_isRegular_cycleBound r⟩
  by_contra h0
  have h0' : seymourNumber r = 0 := by omega
  rw [h0'] at hb
  exact hreg.not_cycleBound_zero hr hb

end TruthMines.OpenlyDisjointCycles
