module

public import TruthMines.Results.ShannonCapacityComputability.StronglyConnectedReversible
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Symmetric-Group Coordinate-Interleaving Configurations and Polynomial Congestion Bound

Given any finite vertex type `V`, any block length `m ≥ 1`, any nonempty subset
`S ⊆ V^m` (`Finset (Fin m → V)`), and any repetition count `r ≥ 1` (`N = m * r`), this module
constructs the layered continuation configuration space across all `(m * r)! / r!` coordinate
interleavings of `S^r ⊆ V^{m * r}` and proves the closed-form natural-number multiplicity
inequality eliminating exponential state-merging congestion on arbitrary (non-vertex-transitive)
graphs.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph Classical TruthMines.Core.Combinatorics

noncomputable section

/-- An active block at remaining horizon `d`: each of the `m` coordinates is either an already
observed symbol `Sum.inl v` (`v : V`) or an unrevealed future time-slot `Sum.inr t` (`t : Fin d`). -/
abbrev Blk (V : Type*) (m d : ℕ) : Type _ :=
  Fin m → V ⊕ Fin d

/-- Underlying partial assignment `Fin m → Option V` of a block, erasing future slot indices. -/
def projPartial {V : Type*} {m d : ℕ} (b : Blk V m d) : Fin m → Option V :=
  fun i =>
    match b i with
    | Sum.inl v => some v
    | Sum.inr _ => none

/-- Number of unrevealed (`none`) coordinates of a partial assignment `γ : Fin m → Option V`. -/
def remArity {V : Type*} {m : ℕ} (γ : Fin m → Option V) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (γ i).isNone).card

/-- Number of future (`Sum.inr`) coordinates of a block `b : Blk V m d`. -/
def blockArity {V : Type*} {m d : ℕ} (b : Blk V m d) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (b i).isRight).card

theorem blockArity_eq_remArity {V : Type*} {m d : ℕ} (b : Blk V m d) :
    blockArity b = remArity (projPartial b) := by
  unfold blockArity remArity projPartial
  congr 1
  ext i
  cases h : b i <;> simp [h]

theorem remArity_le {V : Type*} {m : ℕ} (γ : Fin m → Option V) :
    remArity γ ≤ m := by
  unfold remArity
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => (γ i).isNone)

/-- A partial assignment `γ : Fin m → Option V` is valid for `S` if it has at least one unrevealed
coordinate (`none`) and agrees with at least one codeword `s ∈ S` on all revealed coordinates. -/
def IsValidPartial {V : Type*} {m : ℕ} (S : Finset (Fin m → V))
    (γ : Fin m → Option V) : Prop :=
  (∃ i : Fin m, γ i = none) ∧
    ∃ s ∈ S, ∀ (i : Fin m) (v : V), γ i = some v → s i = v

/-- Finite set `P` of all valid proper partial assignments of `S`. -/
def validPartials {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) : Finset (Fin m → Option V) :=
  Finset.univ.filter (IsValidPartial S)

theorem mem_validPartials_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {S : Finset (Fin m → V)} {γ : Fin m → Option V} :
    γ ∈ validPartials S ↔ IsValidPartial S γ := by
  simp [validPartials]

/-- The completely unrevealed partial assignment `fun _ => none`. -/
def emptyPartial (V : Type*) (m : ℕ) : Fin m → Option V :=
  fun _ => none

theorem emptyPartial_mem_validPartials {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 0 < m) {S : Finset (Fin m → V)} (hS : S.Nonempty) :
    emptyPartial V m ∈ validPartials S := by
  rw [mem_validPartials_iff]
  rcases hS with ⟨s, hs⟩
  exact ⟨⟨⟨0, hm⟩, rfl⟩, s, hs, fun _ _ h => nomatch h⟩

/-- A block `b : Blk V m d` is consistent with `S` if its revealed symbols match some `s ∈ S`. -/
def BlockConsistent {V : Type*} {m d : ℕ} (S : Finset (Fin m → V)) (b : Blk V m d) : Prop :=
  ∃ s ∈ S, ∀ (i : Fin m) (v : V), b i = Sum.inl v → s i = v

/-- A block `b : Blk V m d` is active if at least one coordinate is an unrevealed future slot. -/
def HasFutureSlot {V : Type*} {m d : ℕ} (b : Blk V m d) : Prop :=
  ∃ (i : Fin m) (t : Fin d), b i = Sum.inr t

/-- Well-formedness predicate for a continuation configuration `cfg : Finset (Blk V m d)` at
remaining horizon `d`: every block is consistent with `S` and active, and the future slots of blocks
in `cfg` partition `Fin d` bijectively. -/
structure IsConfig {V : Type*} {m : ℕ} (S : Finset (Fin m → V)) (d : ℕ)
    (cfg : Finset (Blk V m d)) : Prop where
  consistent : ∀ b ∈ cfg, BlockConsistent S b
  active : ∀ b ∈ cfg, HasFutureSlot b
  slot_inj : ∀ b₁ ∈ cfg, ∀ b₂ ∈ cfg, ∀ (i₁ i₂ : Fin m) (t : Fin d),
    b₁ i₁ = Sum.inr t → b₂ i₂ = Sum.inr t → b₁ = b₂ ∧ i₁ = i₂
  slot_surj : ∀ t : Fin d, ∃ b ∈ cfg, ∃ i : Fin m, b i = Sum.inr t

/-- Finite set of all well-formed continuation configurations at remaining horizon `d`. -/
def configFinset {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (d : ℕ) : Finset (Finset (Blk V m d)) :=
  Finset.univ.filter (IsConfig S d)

theorem mem_configFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {S : Finset (Fin m → V)} {d : ℕ} {cfg : Finset (Blk V m d)} :
    cfg ∈ configFinset S d ↔ IsConfig S d cfg := by
  simp [configFinset]

theorem empty_isConfig_zero {V : Type*} {m : ℕ} (S : Finset (Fin m → V)) :
    IsConfig S 0 (∅ : Finset (Blk V m 0)) :=
  { consistent := fun _ hb => nomatch hb
    active := fun _ hb => nomatch hb
    slot_inj := fun _ hb => nomatch hb
    slot_surj := fun t => Fin.elim0 t }

theorem config_zero_eq_empty {V : Type*} {m : ℕ} {S : Finset (Fin m → V)}
    {cfg : Finset (Blk V m 0)} (hcfg : IsConfig S 0 cfg) :
    cfg = ∅ := by
  ext b
  simp only [Finset.notMem_empty, iff_false]
  intro hb
  rcases hcfg.active b hb with ⟨_, t, _⟩
  exact Fin.elim0 t

theorem projPartial_mem_validPartials {V : Type*} [Fintype V] [DecidableEq V] {m d : ℕ}
    {S : Finset (Fin m → V)} {cfg : Finset (Blk V m d)} (hcfg : IsConfig S d cfg)
    {b : Blk V m d} (hb : b ∈ cfg) :
    projPartial b ∈ validPartials S := by
  rw [mem_validPartials_iff]
  refine ⟨?_, ?_⟩
  · rcases hcfg.active b hb with ⟨i, t, hi⟩
    exact ⟨i, by simp [projPartial, hi]⟩
  · rcases hcfg.consistent b hb with ⟨s, hs, hmatch⟩
    refine ⟨s, hs, fun i v hγ => hmatch i v ?_⟩
    cases hbi : b i with
    | inl v' =>
        simp [projPartial, hbi] at hγ
        subst hγ
        rfl
    | inr t =>
        simp [projPartial, hbi] at hγ

/-- Multiplicity of partial-assignment type `γ` among active blocks in `cfg`. -/
def countOf {V : Type*} [DecidableEq V] {m d : ℕ}
    (cfg : Finset (Blk V m d)) (γ : Fin m → Option V) : ℕ :=
  (cfg.filter fun b => projPartial b = γ).card

private def extractSlot {V : Type*} {d : ℕ} : ∀ z : V ⊕ Fin d, z.isRight = true → Fin d
  | Sum.inr t, _ => t
  | Sum.inl _, h => nomatch h

private theorem eq_inr_extractSlot {V : Type*} {d : ℕ} {z : V ⊕ Fin d} (hz : z.isRight = true) :
    z = Sum.inr (extractSlot z hz) := by
  cases z with
  | inl _ => nomatch hz
  | inr _ => rfl

/-- The future time-slots across all blocks in `cfg` sum to `d`. -/
theorem sum_blockArity_eq_d {V : Type*} [Fintype V] [DecidableEq V] {m d : ℕ}
    {S : Finset (Fin m → V)} {cfg : Finset (Blk V m d)} (hcfg : IsConfig S d cfg) :
    (∑ b ∈ cfg, blockArity b) = d := by
  let pairs : Finset (Blk V m d × Fin m) :=
    (cfg ×ˢ (Finset.univ : Finset (Fin m))).filter fun p => (p.1 p.2).isRight
  have hcard_pairs : pairs.card = ∑ b ∈ cfg, blockArity b := by
    dsimp only [pairs]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.card_filter]
    rfl
  rw [← hcard_pairs]
  have hbij : pairs.card = (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij
      (fun p hp => extractSlot (p.1 p.2) (Finset.mem_filter.mp hp).2)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun t _ => ?_)
    · rcases Finset.mem_filter.mp hp₁ with ⟨hm₁, hr₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hm₂, hr₂⟩
      have hb₁ : p₁.1 ∈ cfg := (Finset.mem_product.mp hm₁).1
      have hb₂ : p₂.1 ∈ cfg := (Finset.mem_product.mp hm₂).1
      let t := extractSlot (p₁.1 p₁.2) hr₁
      have h₁ : p₁.1 p₁.2 = Sum.inr t := eq_inr_extractSlot hr₁
      have h₂ : p₂.1 p₂.2 = Sum.inr t := by
        dsimp only [t]
        rw [heq]
        exact eq_inr_extractSlot hr₂
      rcases hcfg.slot_inj p₁.1 hb₁ p₂.1 hb₂ p₁.2 p₂.2 t h₁ h₂ with ⟨hEqB, hEqI⟩
      exact Prod.ext hEqB hEqI
    · rcases hcfg.slot_surj t with ⟨b, hb, i, hbi⟩
      have hmem_p : (b, i) ∈ pairs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_univ i⟩, ?_⟩
        dsimp only; rw [hbi]; rfl
      refine ⟨(b, i), hmem_p, ?_⟩
      generalize (Finset.mem_filter.mp hmem_p).2 = hr
      revert hr
      dsimp only
      rw [hbi]
      intro _; rfl
  simpa using hbij

theorem sum_remArity_mul_countOf_eq_d {V : Type*} [Fintype V] [DecidableEq V] {m d : ℕ}
    {S : Finset (Fin m → V)} {cfg : Finset (Blk V m d)} (hcfg : IsConfig S d cfg) :
    (∑ γ ∈ validPartials S, remArity γ * countOf cfg γ) = d := by
  refine Eq.trans ?_ (sum_blockArity_eq_d hcfg)
  have hmaps : ∀ b ∈ cfg, projPartial b ∈ validPartials S :=
    fun b hb => projPartial_mem_validPartials hcfg hb
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hconst : ∀ b ∈ cfg.filter (fun b => projPartial b = γ), blockArity b = remArity γ := by
    intro b hb
    rw [blockArity_eq_remArity, (Finset.mem_filter.mp hb).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-! ## Section 2: Single-symbol configuration step and slot shift inversions -/

/-- Advance one time step on symbol `x : V`: slot `0` evaluates to `Sum.inl x`, and slot `t.succ`
shifts down to `Sum.inr t`. -/
def advanceVal {V : Type*} {d : ℕ} (x : V) : V ⊕ Fin (d + 1) → V ⊕ Fin d
  | Sum.inl v => Sum.inl v
  | Sum.inr t => Fin.cases (Sum.inl x) Sum.inr t

/-- Shift future slots up by `+1`, leaving revealed symbols unchanged. -/
def unshiftVal {V : Type*} {d : ℕ} : V ⊕ Fin d → V ⊕ Fin (d + 1)
  | Sum.inl v => Sum.inl v
  | Sum.inr t => Sum.inr t.succ

@[simp]
theorem advanceVal_inl {V : Type*} {d : ℕ} (x v : V) :
    advanceVal (d := d) x (Sum.inl v) = Sum.inl v := rfl

@[simp]
theorem advanceVal_inr_zero {V : Type*} {d : ℕ} (x : V) :
    advanceVal (d := d) x (Sum.inr 0) = Sum.inl x := by
  simp [advanceVal]

@[simp]
theorem advanceVal_inr_succ {V : Type*} {d : ℕ} (x : V) (t : Fin d) :
    advanceVal (d := d) x (Sum.inr t.succ) = Sum.inr t := by
  simp [advanceVal]

@[simp]
theorem advanceVal_unshiftVal {V : Type*} {d : ℕ} (x : V) (z : V ⊕ Fin d) :
    advanceVal x (unshiftVal z) = z := by
  cases z <;> simp [unshiftVal]

theorem unshiftVal_injective {V : Type*} {d : ℕ} :
    Function.Injective (unshiftVal (V := V) (d := d)) := by
  intro z₁ z₂ h
  cases z₁ <;> cases z₂ <;> simp [unshiftVal] at h
  · subst h; rfl
  · subst h; rfl

theorem unshiftVal_ne_inr_zero {V : Type*} {d : ℕ} (z : V ⊕ Fin d) :
    unshiftVal z ≠ Sum.inr 0 := by
  cases z <;> simp [unshiftVal]

theorem unshiftVal_advanceVal_of_ne {V : Type*} {d : ℕ} (x : V)
    {w : V ⊕ Fin (d + 1)} (hw : w ≠ Sum.inr 0) :
    unshiftVal (advanceVal x w) = w := by
  cases w with
  | inl v => rfl
  | inr t =>
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · exact False.elim (hw rfl)
      · simp [unshiftVal]

/-- Advance a block by one symbol `x : V` at time-slot `0`. -/
def advanceBlk {V : Type*} {m d : ℕ} (x : V) (b : Blk V m (d + 1)) : Blk V m d :=
  fun i => advanceVal x (b i)

/-- Shift a block's future time-slots up by `+1`. -/
def unshiftBlk {V : Type*} {m d : ℕ} (b : Blk V m d) : Blk V m (d + 1) :=
  fun i => unshiftVal (b i)

@[simp]
theorem advanceBlk_unshiftBlk {V : Type*} {m d : ℕ} (x : V) (b : Blk V m d) :
    advanceBlk x (unshiftBlk b) = b := by
  ext i; exact advanceVal_unshiftVal x (b i)

theorem unshiftBlk_injective {V : Type*} {m d : ℕ} :
    Function.Injective (unshiftBlk (V := V) (m := m) (d := d)) := by
  intro b₁ b₂ h
  ext i
  exact unshiftVal_injective (congrFun h i)

@[simp]
theorem projPartial_unshiftBlk {V : Type*} {m d : ℕ} (b : Blk V m d) :
    projPartial (unshiftBlk b) = projPartial b := by
  funext i
  cases h : b i <;> simp [projPartial, unshiftBlk, unshiftVal, h]

theorem unshiftBlk_advanceBlk_of_forall_ne {V : Type*} {m d : ℕ} (x : V)
    {b : Blk V m (d + 1)} (hb : ∀ i : Fin m, b i ≠ Sum.inr 0) :
    unshiftBlk (advanceBlk x b) = b := by
  ext i; exact unshiftVal_advanceVal_of_ne x (hb i)

theorem unshiftBlk_not_inr_zero {V : Type*} {m d : ℕ} (b : Blk V m d) (i : Fin m) :
    unshiftBlk b i ≠ Sum.inr 0 :=
  unshiftVal_ne_inr_zero (b i)

/-- Transition of a continuation configuration `cfg : Finset (Blk V m (d + 1))` upon reading symbol
`x : V` at time-slot `0`: succeeds iff every block remains consistent with `S`, in which case
completed blocks (with no remaining future slots) are dropped. -/
def stepConfig {V : Type*} [DecidableEq V] {m d : ℕ}
    (S : Finset (Fin m → V)) (x : V) (cfg : Finset (Blk V m (d + 1))) :
    Option (Finset (Blk V m d)) :=
  if ∀ b ∈ cfg, BlockConsistent S (advanceBlk x b) then
    some ((cfg.image (advanceBlk x)).filter HasFutureSlot)
  else
    none

theorem stepConfig_isConfig {V : Type*} [DecidableEq V] {m d : ℕ}
    {S : Finset (Fin m → V)} {x : V} {cfg : Finset (Blk V m (d + 1))}
    (hcfg : IsConfig S (d + 1) cfg) {cfg' : Finset (Blk V m d)}
    (hstep : stepConfig S x cfg = some cfg') :
    IsConfig S d cfg' := by
  unfold stepConfig at hstep
  split_ifs at hstep with hcons
  have hEq : (cfg.image (advanceBlk x)).filter HasFutureSlot = cfg' :=
    Option.some.inj hstep
  subst hEq
  refine
    { consistent := ?_
      active := fun _ hb => (Finset.mem_filter.mp hb).2
      slot_inj := ?_
      slot_surj := ?_ }
  · intro b' hb'
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb').1 with ⟨b, hb, rfl⟩
    exact hcons b hb
  · intro b₁' hb₁' b₂' hb₂' i₁ i₂ t h₁ h₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb₁').1 with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb₂').1 with ⟨b₂, hb₂, rfl⟩
    have h₁' : b₁ i₁ = Sum.inr t.succ := by
      cases hb1 : b₁ i₁ with
      | inl v => simp [advanceBlk, hb1] at h₁
      | inr s =>
          rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
          · simp [advanceBlk, hb1] at h₁
          · simp [advanceBlk, hb1] at h₁
            subst h₁; rfl
    have h₂' : b₂ i₂ = Sum.inr t.succ := by
      cases hb2 : b₂ i₂ with
      | inl v => simp [advanceBlk, hb2] at h₂
      | inr s =>
          rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
          · simp [advanceBlk, hb2] at h₂
          · simp [advanceBlk, hb2] at h₂
            subst h₂; rfl
    rcases hcfg.slot_inj b₁ hb₁ b₂ hb₂ i₁ i₂ t.succ h₁' h₂' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro t
    rcases hcfg.slot_surj t.succ with ⟨b, hb, i, hbi⟩
    have hbi' : advanceBlk x b i = Sum.inr t := by simp [advanceBlk, hbi]
    refine ⟨advanceBlk x b, ?_, i, hbi'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb, ⟨i, t, hbi'⟩⟩

/-! ## Section 3: Closed-form natural-number multiplicity and congestion bound -/

/-- Closed-form natural-number copy multiplicity assigned to configuration `cfg` at remaining
horizon `d ≤ N`:
`μ_d(cfg) = ((N + mK)! / (d + mK)!) * ∏_{γ ∈ P} (countOf cfg γ)!`. -/
def configMult {V : Type*} [DecidableEq V] {m d : ℕ}
    (N mK : ℕ) (P : Finset (Fin m → Option V)) (cfg : Finset (Blk V m d)) : ℕ :=
  (Nat.factorial (N + mK) / Nat.factorial (d + mK)) *
    ∏ γ ∈ P, Nat.factorial (countOf cfg γ)

theorem configMult_pos {V : Type*} [DecidableEq V] {m d : ℕ}
    {N mK : ℕ} (hd : d ≤ N) (P : Finset (Fin m → Option V))
    (cfg : Finset (Blk V m d)) :
    0 < configMult N mK P cfg := by
  unfold configMult
  apply Nat.mul_pos
  · exact Nat.div_pos (Nat.factorial_le (Nat.add_le_add_right hd mK)) (Nat.factorial_pos _)
  · exact Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem countOf_image_unshiftBlk {V : Type*} [DecidableEq V] {m d : ℕ}
    (T : Finset (Blk V m d)) (γ : Fin m → Option V) :
    countOf (T.image unshiftBlk) γ = countOf T γ := by
  unfold countOf
  have hEq : (T.image unshiftBlk).filter (fun b => projPartial b = γ) =
      (T.filter (fun b => projPartial b = γ)).image unshiftBlk := by
    ext b'
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hγ⟩
      exact ⟨b, ⟨hb, by simpa using hγ⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hγ⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, by simpa using hγ⟩
  rw [hEq, Finset.card_image_of_injective _ unshiftBlk_injective]

theorem countOf_insert_of_notMem {V : Type*} [DecidableEq V] {m d : ℕ}
    {b₀ : Blk V m d} {T : Finset (Blk V m d)} (hb₀ : b₀ ∉ T) (γ : Fin m → Option V) :
    countOf (insert b₀ T) γ = countOf T γ + if projPartial b₀ = γ then 1 else 0 := by
  unfold countOf
  rw [Finset.filter_insert]
  split_ifs with hγ
  · rw [Finset.card_insert_of_notMem (fun h => hb₀ (Finset.mem_filter.mp h).1)]
  · simp

theorem countOf_erase_of_mem {V : Type*} [DecidableEq V] {m d : ℕ}
    {b₀' : Blk V m d} {cfg' : Finset (Blk V m d)} (hb₀' : b₀' ∈ cfg') (γ : Fin m → Option V) :
    countOf (cfg'.erase b₀') γ = countOf cfg' γ - if projPartial b₀' = γ then 1 else 0 := by
  unfold countOf
  rw [Finset.filter_erase]
  split_ifs with hγ
  · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb₀', hγ⟩)
  · have hnot : b₀' ∉ cfg'.filter (fun b => projPartial b = γ) :=
      fun h => hγ (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hnot, Nat.sub_zero]

/-- Reconstruct a parent configuration `cfg` from `cfg'`, the unique slot-`0` block `b₀` of `cfg`,
and `b₀' = advanceBlk x b₀`. -/
private theorem parent_config_decomp {V : Type*} [DecidableEq V] {m d : ℕ}
    {S : Finset (Fin m → V)} {x : V}
    {cfg : Finset (Blk V m (d + 1))} (hcfg : IsConfig S (d + 1) cfg)
    {cfg' : Finset (Blk V m d)} (hstep : stepConfig S x cfg = some cfg')
    {b₀ : Blk V m (d + 1)} (hb₀ : b₀ ∈ cfg) {i₀ : Fin m} (hi₀ : b₀ i₀ = Sum.inr 0) :
    b₀ = Function.update (unshiftBlk (advanceBlk x b₀)) i₀ (Sum.inr 0) ∧
      b₀ ∉ (if HasFutureSlot (advanceBlk x b₀) then
              (cfg'.erase (advanceBlk x b₀)).image unshiftBlk
            else
              cfg'.image unshiftBlk) ∧
      cfg = insert b₀
        (if HasFutureSlot (advanceBlk x b₀) then
          (cfg'.erase (advanceBlk x b₀)).image unshiftBlk
        else
          cfg'.image unshiftBlk) := by
  have hb₀_other : ∀ j : Fin m, j ≠ i₀ → b₀ j ≠ Sum.inr 0 := by
    intro j hj h0
    exact hj (hcfg.slot_inj b₀ hb₀ b₀ hb₀ j i₀ 0 h0 hi₀).2
  have hb_other : ∀ b ∈ cfg.erase b₀, ∀ j : Fin m, b j ≠ Sum.inr 0 := by
    intro b hb j h0
    rcases Finset.mem_erase.mp hb with ⟨hne, hb_mem⟩
    exact hne (hcfg.slot_inj b hb_mem b₀ hb₀ j i₀ 0 h0 hi₀).1
  have hb₀_rec : b₀ = Function.update (unshiftBlk (advanceBlk x b₀)) i₀ (Sum.inr 0) := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [hi₀]
    · rw [Function.update_of_ne hj]
      exact (unshiftVal_advanceVal_of_ne x (hb₀_other j hj)).symm
  have hcfg'_eq : ((cfg.image (advanceBlk x)).filter HasFutureSlot) = cfg' := by
    unfold stepConfig at hstep
    split_ifs at hstep with hcons
    exact Option.some.inj hstep
  have herase_active : ∀ b ∈ cfg.erase b₀, HasFutureSlot (advanceBlk x b) := by
    intro b hb
    rcases hcfg.active b (Finset.mem_of_mem_erase hb) with ⟨j, t, hjt⟩
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · exact False.elim (hb_other b hb j hjt)
    · exact ⟨j, t', by simp [advanceBlk, hjt]⟩
  have hdisj_b₀' : advanceBlk x b₀ ∉ (cfg.erase b₀).image (advanceBlk x) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨b, hb, heq⟩
    have hact : HasFutureSlot (advanceBlk x b) := herase_active b hb
    rcases hact with ⟨j, t', hjt'⟩
    have hjt_b : b j = Sum.inr t'.succ := by
      have h1 := unshiftVal_advanceVal_of_ne x (hb_other b hb j)
      change unshiftVal (advanceBlk x b j) = b j at h1
      rw [hjt'] at h1
      exact h1.symm
    have hjt_b₀' : advanceBlk x b₀ j = Sum.inr t' := by rw [← heq]; exact hjt'
    have hj_ne_i₀ : j ≠ i₀ := by
      intro hji
      subst hji
      simp [advanceBlk, hi₀] at hjt_b₀'
    have hjt_b₀ : b₀ j = Sum.inr t'.succ := by
      have h1 := unshiftVal_advanceVal_of_ne x (hb₀_other j hj_ne_i₀)
      change unshiftVal (advanceBlk x b₀ j) = b₀ j at h1
      rw [hjt_b₀'] at h1
      exact h1.symm
    have hEqB := (hcfg.slot_inj b (Finset.mem_of_mem_erase hb) b₀ hb₀ j j t'.succ hjt_b hjt_b₀).1
    exact (Finset.mem_erase.mp hb).1 hEqB
  have hrest_eq : (if HasFutureSlot (advanceBlk x b₀) then
      cfg'.erase (advanceBlk x b₀) else cfg') = (cfg.erase b₀).image (advanceBlk x) := by
    have hcfg_ins : cfg.image (advanceBlk x) =
        insert (advanceBlk x b₀) ((cfg.erase b₀).image (advanceBlk x)) := by
      conv_lhs => rw [← Finset.insert_erase hb₀]
      exact Finset.image_insert _ _ _
    rw [← hcfg'_eq, hcfg_ins, Finset.filter_insert]
    have hfilt : ((cfg.erase b₀).image (advanceBlk x)).filter HasFutureSlot =
        (cfg.erase b₀).image (advanceBlk x) := by
      rw [Finset.filter_eq_self]
      intro b' hb'
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      exact herase_active b hb
    rw [hfilt]
    split_ifs with hact₀
    · exact Finset.erase_insert hdisj_b₀'
    · rfl
  have himg_eq : (if HasFutureSlot (advanceBlk x b₀) then
      (cfg'.erase (advanceBlk x b₀)).image unshiftBlk
    else
      cfg'.image unshiftBlk) = cfg.erase b₀ := by
    have h1 : (if HasFutureSlot (advanceBlk x b₀) then
        (cfg'.erase (advanceBlk x b₀)).image unshiftBlk
      else
        cfg'.image unshiftBlk) =
      (if HasFutureSlot (advanceBlk x b₀) then
        cfg'.erase (advanceBlk x b₀) else cfg').image unshiftBlk := by
      split_ifs <;> rfl
    rw [h1, hrest_eq, Finset.image_image]
    ext b
    simp only [Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨b₁, hb₁, rfl⟩
      rwa [unshiftBlk_advanceBlk_of_forall_ne x (hb_other b₁ hb₁)]
    · intro hb
      exact ⟨b, hb, unshiftBlk_advanceBlk_of_forall_ne x (hb_other b hb)⟩
  refine ⟨hb₀_rec, ?_, ?_⟩
  · rw [himg_eq]; exact Finset.notMem_erase b₀ cfg
  · rw [himg_eq, Finset.insert_erase hb₀]

/-- **Core Closed-Form Congestion Inequality**:
For every remaining horizon `d < N`, every input symbol `x : V`, and every valid target
configuration `cfg'` at horizon `d`, the total multiplicity of all parent configurations `cfg` at
horizon `d + 1` transitioning on `x` to `cfg'` is at most `configMult N (m * K) P cfg'`. -/
theorem sum_configMult_preimages_le {V : Type*} [Fintype V] [DecidableEq V] {m d N : ℕ}
    (S : Finset (Fin m → V)) (hd : d < N) (x : V)
    {cfg' : Finset (Blk V m d)} (hcfg' : IsConfig S d cfg') :
    let P := validPartials S
    let K := P.card
    (∑ cfg ∈ (configFinset S (d + 1)).filter (fun cfg => stepConfig S x cfg = some cfg'),
      configMult N (m * K) P cfg) ≤
      configMult N (m * K) P cfg' := by
  intro P K
  let Pre := (configFinset S (d + 1)).filter (fun cfg => stepConfig S x cfg = some cfg')
  by_cases hm : 0 < m
  · let IdxSet : Finset ((Fin m → Option V) × Fin m) :=
      (P ×ˢ (Finset.univ : Finset (Fin m))).filter fun p => p.1 p.2 = none
    let chooseB₀ : ∀ cfg ∈ Pre, Blk V m (d + 1) := fun cfg hmem =>
      Classical.choose (((mem_configFinset_iff.mp (Finset.mem_filter.mp hmem).1).slot_surj) 0)
    let hb₀_mem : ∀ (cfg) (hmem : cfg ∈ Pre), chooseB₀ cfg hmem ∈ cfg := fun cfg hmem =>
      (Classical.choose_spec
        (((mem_configFinset_iff.mp (Finset.mem_filter.mp hmem).1).slot_surj) 0)).1
    let chooseI₀ : ∀ cfg ∈ Pre, Fin m := fun cfg hmem =>
      Classical.choose
        (Classical.choose_spec
          (((mem_configFinset_iff.mp (Finset.mem_filter.mp hmem).1).slot_surj) 0)).2
    let hi₀_eq : ∀ (cfg) (hmem : cfg ∈ Pre), chooseB₀ cfg hmem (chooseI₀ cfg hmem) = Sum.inr 0 :=
      fun cfg hmem =>
        Classical.choose_spec
          (Classical.choose_spec
            (((mem_configFinset_iff.mp (Finset.mem_filter.mp hmem).1).slot_surj) 0)).2
    let idxOf : Finset (Blk V m (d + 1)) → (Fin m → Option V) × Fin m := fun cfg =>
      if hmem : cfg ∈ Pre then
        (projPartial (chooseB₀ cfg hmem), chooseI₀ cfg hmem)
      else
        (emptyPartial V m, ⟨0, hm⟩)
    have hmaps : ∀ cfg ∈ Pre, idxOf cfg ∈ IdxSet := by
      intro cfg hmem
      have hcfg : IsConfig S (d + 1) cfg :=
        mem_configFinset_iff.mp (Finset.mem_filter.mp hmem).1
      have hγ : projPartial (chooseB₀ cfg hmem) ∈ P :=
        projPartial_mem_validPartials hcfg (hb₀_mem cfg hmem)
      have hnone : projPartial (chooseB₀ cfg hmem) (chooseI₀ cfg hmem) = none := by
        simp [projPartial, hi₀_eq cfg hmem]
      simp only [idxOf, dite_eq_left hmem, IdxSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true]
      exact ⟨hγ, hnone⟩
    let Q_fact : ℕ := Nat.factorial (N + m * K) / Nat.factorial (d + 1 + m * K)
    let prodFact : ℕ := ∏ β ∈ P, Nat.factorial (countOf cfg' β)
    have hfiber_le : ∀ p ∈ IdxSet,
        (∑ cfg ∈ Pre.filter (fun cfg => idxOf cfg = p),
          configMult N (m * K) P cfg) ≤
        Q_fact * ((countOf cfg' p.1 + 1) * prodFact) := by
      rintro ⟨γ₀, i₀⟩ hp
      have hγ₀_mem : γ₀ ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hi₀_none : γ₀ i₀ = none := (Finset.mem_filter.mp hp).2
      let Fib := Pre.filter (fun cfg => idxOf cfg = (γ₀, i₀))
      by_cases hFib : Fib.Nonempty
      · by_cases hrem : ∃ j : Fin m, j ≠ i₀ ∧ γ₀ j = none
        · -- Case 2: active successor block `b₀' = advanceBlk x b₀ ∈ cfg'` of type `γ'`
          let γ' : Fin m → Option V := Function.update γ₀ i₀ (some x)
          have hγ_ne : γ' ≠ γ₀ := by
            intro heq
            have h1 := congrFun heq i₀
            simp [γ', hi₀_none] at h1
          have hact_of_fib : ∀ (cfg) (hf : cfg ∈ Fib),
              let hpre := (Finset.mem_filter.mp hf).1
              HasFutureSlot (advanceBlk x (chooseB₀ cfg hpre)) ∧
                advanceBlk x (chooseB₀ cfg hpre) ∈ cfg'.filter (fun b' => projPartial b' = γ') := by
            intro cfg hf
            have hpre := (Finset.mem_filter.mp hf).1
            have hidx : idxOf cfg = (γ₀, i₀) := (Finset.mem_filter.mp hf).2
            simp only [idxOf, dite_eq_left hpre, Prod.mk.injEq] at hidx
            rcases hidx with ⟨hγ_eq, hi_eq⟩
            have hcfg : IsConfig S (d + 1) cfg :=
              mem_configFinset_iff.mp (Finset.mem_filter.mp hpre).1
            have hstep : stepConfig S x cfg = some cfg' := (Finset.mem_filter.mp hpre).2
            let b₀ := chooseB₀ cfg hpre
            have hb₀ : b₀ ∈ cfg := hb₀_mem cfg hpre
            have hi₀_b : b₀ i₀ = Sum.inr 0 := by rw [← hi_eq]; exact hi₀_eq cfg hpre
            rcases hrem with ⟨j, hj_ne, hj_none⟩
            have hbj_none : projPartial b₀ j = none := by rw [hγ_eq]; exact hj_none
            have hact : HasFutureSlot (advanceBlk x b₀) := by
              cases hbj : b₀ j with
              | inl v => simp [projPartial, hbj] at hbj_none
              | inr t =>
                  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
                  · exfalso
                    exact hj_ne (hcfg.slot_inj b₀ hb₀ b₀ hb₀ j i₀ 0 hbj hi₀_b).2
                  · exact ⟨j, t', by simp [advanceBlk, hbj]⟩
            have hb₀'_mem : advanceBlk x b₀ ∈ cfg' := by
              unfold stepConfig at hstep
              split_ifs at hstep with hcons
              rw [← Option.some.inj hstep]
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb₀, hact⟩
            have hproj_b₀' : projPartial (advanceBlk x b₀) = γ' := by
              funext k
              by_cases hk : k = i₀
              · subst hk
                simp [γ', projPartial, advanceBlk, hi₀_b]
              · dsimp only [γ']
                rw [Function.update_of_ne hk, ← hγ_eq]
                change projPartial (advanceBlk x b₀) k = projPartial b₀ k
                cases hbk : b₀ k with
                | inl v => simp [projPartial, advanceBlk, hbk]
                | inr t =>
                    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
                    · exfalso
                      exact hk (hcfg.slot_inj b₀ hb₀ b₀ hb₀ k i₀ 0 hbk hi₀_b).2
                    · simp [projPartial, advanceBlk, hbk]
            exact ⟨hact, Finset.mem_filter.mpr ⟨hb₀'_mem, hproj_b₀'⟩⟩
          rcases hFib with ⟨cfg₀, hcfg₀_fib⟩
          have hγ'_mem_P : γ' ∈ P := by
            have hb₀'_f := (hact_of_fib cfg₀ hcfg₀_fib).2
            rcases Finset.mem_filter.mp hb₀'_f with ⟨hb₀'_in, hproj'⟩
            rw [← hproj']
            exact projPartial_mem_validPartials hcfg' hb₀'_in
          have hcard_fib : Fib.card ≤ countOf cfg' γ' := by
            unfold countOf
            refine Finset.card_le_card_of_injOn
              (fun cfg =>
                if hpre : cfg ∈ Pre then advanceBlk x (chooseB₀ cfg hpre)
                else fun _ => Sum.inl x)
              (fun cfg hf => by
                have hpre := (Finset.mem_filter.mp hf).1
                simpa [dite_eq_left hpre] using (hact_of_fib cfg hf).2)
              (fun cfg₁ hf₁ cfg₂ hf₂ heq => ?_)
            have hpre₁ := (Finset.mem_filter.mp hf₁).1
            have hpre₂ := (Finset.mem_filter.mp hf₂).1
            simp only [dite_eq_left hpre₁, dite_eq_left hpre₂] at heq
            have hidx₁ : idxOf cfg₁ = (γ₀, i₀) := (Finset.mem_filter.mp hf₁).2
            have hidx₂ : idxOf cfg₂ = (γ₀, i₀) := (Finset.mem_filter.mp hf₂).2
            simp only [idxOf, dite_eq_left hpre₁, Prod.mk.injEq] at hidx₁
            simp only [idxOf, dite_eq_left hpre₂, Prod.mk.injEq] at hidx₂
            have hcfg₁ := mem_configFinset_iff.mp (Finset.mem_filter.mp hpre₁).1
            have hcfg₂ := mem_configFinset_iff.mp (Finset.mem_filter.mp hpre₂).1
            have hstep₁ := (Finset.mem_filter.mp hpre₁).2
            have hstep₂ := (Finset.mem_filter.mp hpre₂).2
            have hi₁ : chooseB₀ cfg₁ hpre₁ i₀ = Sum.inr 0 := by
              rw [← hidx₁.2]; exact hi₀_eq cfg₁ hpre₁
            have hi₂ : chooseB₀ cfg₂ hpre₂ i₀ = Sum.inr 0 := by
              rw [← hidx₂.2]; exact hi₀_eq cfg₂ hpre₂
            rcases parent_config_decomp hcfg₁ hstep₁ (hb₀_mem cfg₁ hpre₁) hi₁ with
              ⟨hrec₁, _, hdec₁⟩
            rcases parent_config_decomp hcfg₂ hstep₂ (hb₀_mem cfg₂ hpre₂) hi₂ with
              ⟨hrec₂, _, hdec₂⟩
            have hb_eq : chooseB₀ cfg₁ hpre₁ = chooseB₀ cfg₂ hpre₂ := by
              rw [hrec₁, hrec₂, heq]
            rw [hdec₁, hdec₂, hb_eq]
          have hpos_c' : 1 ≤ countOf cfg' γ' := by
            have h1 : 1 ≤ Fib.card := Finset.card_pos.mpr ⟨cfg₀, hcfg₀_fib⟩
            exact le_trans h1 hcard_fib
          have hprod_eq : ∀ cfg ∈ Fib,
              countOf cfg' γ' * (∏ β ∈ P, Nat.factorial (countOf cfg β)) =
                (countOf cfg' γ₀ + 1) * prodFact := by
            intro cfg hf
            have hpre := (Finset.mem_filter.mp hf).1
            have hidx : idxOf cfg = (γ₀, i₀) := (Finset.mem_filter.mp hf).2
            simp only [idxOf, dite_eq_left hpre, Prod.mk.injEq] at hidx
            have hcfg := mem_configFinset_iff.mp (Finset.mem_filter.mp hpre).1
            have hstep := (Finset.mem_filter.mp hpre).2
            let b₀ := chooseB₀ cfg hpre
            have hi₀_b : b₀ i₀ = Sum.inr 0 := by rw [← hidx.2]; exact hi₀_eq cfg hpre
            rcases parent_config_decomp hcfg hstep (hb₀_mem cfg hpre) hi₀_b with
              ⟨_, hnotMem, hdec⟩
            rcases hact_of_fib cfg hf with ⟨hact₀, hb₀'_filt⟩
            rcases Finset.mem_filter.mp hb₀'_filt with ⟨hb₀'_in, hproj_b₀'⟩
            simp only [ite_eq_left hact₀] at hnotMem hdec
            have hcnt : ∀ β : Fin m → Option V,
                countOf cfg β =
                  (countOf cfg' β - if γ' = β then 1 else 0) +
                    if γ₀ = β then 1 else 0 := by
              intro β
              rw [hdec, countOf_insert_of_notMem hnotMem, countOf_image_unshiftBlk,
                countOf_erase_of_mem hb₀'_in, hidx.1, hproj_b₀']
            have hP_γ₀ : γ₀ ∈ P.erase γ' :=
              Finset.mem_erase.mpr ⟨hγ_ne.symm, hγ₀_mem⟩
            have hrest_prod :
                (∏ β ∈ (P.erase γ').erase γ₀, Nat.factorial (countOf cfg β)) =
                  ∏ β ∈ (P.erase γ').erase γ₀, Nat.factorial (countOf cfg' β) := by
              refine Finset.prod_congr rfl fun β hβ => ?_
              have hne₀ : γ₀ ≠ β := (Finset.mem_erase.mp hβ).1.symm
              have hne' : γ' ≠ β := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hβ)).1.symm
              rw [hcnt β, ite_eq_right hne', ite_eq_right hne₀, Nat.sub_zero, add_zero]
            have hcnt_γ' : countOf cfg γ' = countOf cfg' γ' - 1 := by
              rw [hcnt γ', ite_eq_left rfl, ite_eq_right hγ_ne.symm, add_zero]
            have hcnt_γ₀ : countOf cfg γ₀ = countOf cfg' γ₀ + 1 := by
              rw [hcnt γ₀, ite_eq_right hγ_ne, ite_eq_left rfl, Nat.sub_zero]
            calc
              countOf cfg' γ' * (∏ β ∈ P, Nat.factorial (countOf cfg β))
                  = countOf cfg' γ' *
                      (Nat.factorial (countOf cfg γ') *
                        (Nat.factorial (countOf cfg γ₀) *
                          ∏ β ∈ (P.erase γ').erase γ₀, Nat.factorial (countOf cfg β))) := by
                      rw [← Finset.mul_prod_erase P _ hγ'_mem_P,
                        ← Finset.mul_prod_erase (P.erase γ') _ hP_γ₀]
              _ = (countOf cfg' γ' * Nat.factorial (countOf cfg' γ' - 1)) *
                    ((countOf cfg' γ₀ + 1) * Nat.factorial (countOf cfg' γ₀) *
                      ∏ β ∈ (P.erase γ').erase γ₀, Nat.factorial (countOf cfg' β)) := by
                      rw [hcnt_γ', hcnt_γ₀, hrest_prod, Nat.factorial_succ]
                      ring
              _ = Nat.factorial (countOf cfg' γ') *
                    ((countOf cfg' γ₀ + 1) *
                      (Nat.factorial (countOf cfg' γ₀) *
                        ∏ β ∈ (P.erase γ').erase γ₀, Nat.factorial (countOf cfg' β))) := by
                      rw [Nat.mul_factorial_pred (Nat.ne_of_gt hpos_c')]
                      ring
              _ = (countOf cfg' γ₀ + 1) * prodFact := by
                      dsimp only [prodFact]
                      rw [← Finset.mul_prod_erase P _ hγ'_mem_P,
                        ← Finset.mul_prod_erase (P.erase γ') _ hP_γ₀]
                      ring
          -- All elements of `Fib` share the exact same `configMult`, so sum = `Fib.card * val`
          have hsum_le :
              (∑ cfg ∈ Fib, (∏ β ∈ P, Nat.factorial (countOf cfg β))) ≤
                (countOf cfg' γ₀ + 1) * prodFact := by
            have hmul :
                countOf cfg' γ' * (∑ cfg ∈ Fib, (∏ β ∈ P, Nat.factorial (countOf cfg β))) ≤
                  countOf cfg' γ' * ((countOf cfg' γ₀ + 1) * prodFact) := by
              rw [Finset.mul_sum]
              calc
                (∑ cfg ∈ Fib, countOf cfg' γ' * (∏ β ∈ P, Nat.factorial (countOf cfg β)))
                    = ∑ _cfg ∈ Fib, (countOf cfg' γ₀ + 1) * prodFact :=
                      Finset.sum_congr rfl fun cfg hf => hprod_eq cfg hf
                _ = Fib.card * ((countOf cfg' γ₀ + 1) * prodFact) := by
                      rw [Finset.sum_const, smul_eq_mul]
                _ ≤ countOf cfg' γ' * ((countOf cfg' γ₀ + 1) * prodFact) :=
                      Nat.mul_le_mul_right _ hcard_fib
            exact Nat.le_of_mul_le_mul_left hmul hpos_c'
          calc
            (∑ cfg ∈ Fib, configMult N (m * K) P cfg)
                = Q_fact * ∑ cfg ∈ Fib, (∏ β ∈ P, Nat.factorial (countOf cfg β)) := by
                  dsimp only [configMult, Q_fact]
                  rw [Finset.mul_sum]
            _ ≤ Q_fact * ((countOf cfg' γ₀ + 1) * prodFact) :=
                  Nat.mul_le_mul_left Q_fact hsum_le
        · -- Case 1: `∀ j ≠ i₀, γ₀ j ≠ none` (`b₀'` finishes and disappears; `Fib.card ≤ 1`)
          push Not at hrem
          have hno_act : ∀ (cfg) (hf : cfg ∈ Fib),
              ¬ HasFutureSlot (advanceBlk x (chooseB₀ cfg (Finset.mem_filter.mp hf).1)) := by
            have hno_pre : ∀ (cfg) (hpre : cfg ∈ Pre), idxOf cfg = (γ₀, i₀) →
                ¬ HasFutureSlot (advanceBlk x (chooseB₀ cfg hpre)) := by
              intro cfg hpre hidx
              simp only [idxOf, dite_eq_left hpre, Prod.mk.injEq] at hidx
              have hi₀_b : chooseB₀ cfg hpre i₀ = Sum.inr 0 := by
                rw [← hidx.2]; exact hi₀_eq cfg hpre
              rintro ⟨j, t', hjt'⟩
              change advanceVal x (chooseB₀ cfg hpre j) = Sum.inr t' at hjt'
              by_cases hj : j = i₀
              · subst hj; rw [hi₀_b] at hjt'; simp at hjt'
              · have hγj : projPartial (chooseB₀ cfg hpre) j ≠ none := by
                  rw [hidx.1]; exact hrem j hj
                cases hbj : chooseB₀ cfg hpre j with
                | inl v => rw [hbj] at hjt'; simp at hjt'
                | inr t => exact hγj (by simp [projPartial, hbj])
            exact fun cfg hf => hno_pre cfg (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
          have hfib_sub : ∀ cfg₁ ∈ Fib, ∀ cfg₂ ∈ Fib, cfg₁ = cfg₂ := by
            intro cfg₁ hf₁ cfg₂ hf₂
            have hpre₁ := (Finset.mem_filter.mp hf₁).1
            have hpre₂ := (Finset.mem_filter.mp hf₂).1
            have hidx₁ : idxOf cfg₁ = (γ₀, i₀) := (Finset.mem_filter.mp hf₁).2
            have hidx₂ : idxOf cfg₂ = (γ₀, i₀) := (Finset.mem_filter.mp hf₂).2
            simp only [idxOf, dite_eq_left hpre₁, Prod.mk.injEq] at hidx₁
            simp only [idxOf, dite_eq_left hpre₂, Prod.mk.injEq] at hidx₂
            have hcfg₁ := mem_configFinset_iff.mp (Finset.mem_filter.mp hpre₁).1
            have hcfg₂ := mem_configFinset_iff.mp (Finset.mem_filter.mp hpre₂).1
            have hstep₁ := (Finset.mem_filter.mp hpre₁).2
            have hstep₂ := (Finset.mem_filter.mp hpre₂).2
            have hi₁ : chooseB₀ cfg₁ hpre₁ i₀ = Sum.inr 0 := by
              rw [← hidx₁.2]; exact hi₀_eq cfg₁ hpre₁
            have hi₂ : chooseB₀ cfg₂ hpre₂ i₀ = Sum.inr 0 := by
              rw [← hidx₂.2]; exact hi₀_eq cfg₂ hpre₂
            rcases parent_config_decomp hcfg₁ hstep₁ (hb₀_mem cfg₁ hpre₁) hi₁ with
              ⟨_, _, hdec₁⟩
            rcases parent_config_decomp hcfg₂ hstep₂ (hb₀_mem cfg₂ hpre₂) hi₂ with
              ⟨_, _, hdec₂⟩
            have hb_eq : chooseB₀ cfg₁ hpre₁ = chooseB₀ cfg₂ hpre₂ := by
              ext j
              by_cases hj : j = i₀
              · subst hj; rw [hi₁, hi₂]
              · have h₁_proj : projPartial (chooseB₀ cfg₁ hpre₁) j = γ₀ j :=
                  congrFun hidx₁.1 j
                have h₂_proj : projPartial (chooseB₀ cfg₂ hpre₂) j = γ₀ j :=
                  congrFun hidx₂.1 j
                have hne_none : γ₀ j ≠ none := hrem j hj
                cases h1 : chooseB₀ cfg₁ hpre₁ j with
                | inr _ => simp [projPartial, h1] at h₁_proj; exact False.elim (hne_none h₁_proj.symm)
                | inl v₁ =>
                    cases h2 : chooseB₀ cfg₂ hpre₂ j with
                    | inr _ => simp [projPartial, h2] at h₂_proj; exact False.elim (hne_none h₂_proj.symm)
                    | inl v₂ =>
                        simp [projPartial, h1] at h₁_proj
                        simp [projPartial, h2] at h₂_proj
                        have hv : v₁ = v₂ := Option.some.inj (h₁_proj.trans h₂_proj.symm)
                        subst hv; rfl
            rw [hdec₁, hdec₂, ite_eq_right (hno_act cfg₁ hf₁), ite_eq_right (hno_act cfg₂ hf₂), hb_eq]
          rcases hFib with ⟨cfg₀, hcfg₀⟩
          have hFib_eq : Fib = {cfg₀} := by
            ext c
            simp only [Finset.mem_singleton]
            exact ⟨fun hc => hfib_sub c hc cfg₀ hcfg₀, fun h => h ▸ hcfg₀⟩
          change (∑ cfg ∈ Fib, configMult N (m * K) P cfg) ≤
            Q_fact * ((countOf cfg' γ₀ + 1) * prodFact)
          rw [hFib_eq, Finset.sum_singleton]
          have hpre := (Finset.mem_filter.mp hcfg₀).1
          have hidx : idxOf cfg₀ = (γ₀, i₀) := (Finset.mem_filter.mp hcfg₀).2
          simp only [idxOf, dite_eq_left hpre, Prod.mk.injEq] at hidx
          have hcfg := mem_configFinset_iff.mp (Finset.mem_filter.mp hpre).1
          have hstep := (Finset.mem_filter.mp hpre).2
          have hi₀_b : chooseB₀ cfg₀ hpre i₀ = Sum.inr 0 := by
            rw [← hidx.2]; exact hi₀_eq cfg₀ hpre
          rcases parent_config_decomp hcfg hstep (hb₀_mem cfg₀ hpre) hi₀_b with
            ⟨_, hnotMem, hdec⟩
          simp only [ite_eq_right (hno_act cfg₀ hcfg₀)] at hnotMem hdec
          have hcnt : ∀ β : Fin m → Option V,
              countOf cfg₀ β = countOf cfg' β + if γ₀ = β then 1 else 0 := by
            intro β
            rw [hdec, countOf_insert_of_notMem hnotMem, countOf_image_unshiftBlk, hidx.1]
          have hprod_eq :
              (∏ β ∈ P, Nat.factorial (countOf cfg₀ β)) = (countOf cfg' γ₀ + 1) * prodFact := by
            dsimp only [prodFact]
            rw [← Finset.mul_prod_erase P _ hγ₀_mem, ← Finset.mul_prod_erase P _ hγ₀_mem]
            have h1 : countOf cfg₀ γ₀ = countOf cfg' γ₀ + 1 := by simp [hcnt γ₀]
            have h2 : (∏ β ∈ P.erase γ₀, Nat.factorial (countOf cfg₀ β)) =
                ∏ β ∈ P.erase γ₀, Nat.factorial (countOf cfg' β) := by
              refine Finset.prod_congr rfl fun β hβ => ?_
              have hne : γ₀ ≠ β := (Finset.mem_erase.mp hβ).1.symm
              rw [hcnt β, ite_eq_right hne, add_zero]
            rw [h1, h2, Nat.factorial_succ]
            ring
          dsimp only [configMult, Q_fact]
          rw [hprod_eq]
      · have hFib_empty : Fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFib
        change (∑ cfg ∈ Fib, configMult N (m * K) P cfg) ≤
          Q_fact * ((countOf cfg' γ₀ + 1) * prodFact)
        rw [hFib_empty, Finset.sum_empty]
        exact Nat.zero_le _
    -- Sum over all `(γ₀, i₀) ∈ IdxSet`
    have hsum_idx :
        (∑ p ∈ IdxSet, (countOf cfg' p.1 + 1)) ≤ d + 1 + m * K := by
      have hidx_sum :
          (∑ p ∈ IdxSet, (countOf cfg' p.1 + 1)) =
            ∑ γ ∈ P, remArity γ * (countOf cfg' γ + 1) := by
        dsimp only [IdxSet]
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun γ _ => ?_
        dsimp only
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        unfold remArity
        congr 1
        ext i
        cases γ i <;> simp
      have hsplit :
          (∑ γ ∈ P, remArity γ * (countOf cfg' γ + 1)) =
            (∑ γ ∈ P, remArity γ * countOf cfg' γ) + ∑ γ ∈ P, remArity γ := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      have har_le : (∑ γ ∈ P, remArity γ) ≤ m * K := by
        calc
          (∑ γ ∈ P, remArity γ) ≤ ∑ _γ ∈ P, m :=
            Finset.sum_le_sum fun γ _ => remArity_le γ
          _ = K * m := by dsimp [K]; rw [Finset.sum_const, smul_eq_mul]
          _ = m * K := mul_comm K m
      rw [hidx_sum, hsplit, sum_remArity_mul_countOf_eq_d hcfg']
      omega
    have hQ_mul : Q_fact * (d + 1 + m * K) =
        Nat.factorial (N + m * K) / Nat.factorial (d + m * K) := by
      dsimp only [Q_fact]
      have hle_N : d + 1 + m * K ≤ N + m * K := by omega
      have hdvd : Nat.factorial (d + 1 + m * K) ∣ Nat.factorial (N + m * K) :=
        Nat.factorial_dvd_factorial hle_N
      have hfac : Nat.factorial (d + 1 + m * K) =
          (d + 1 + m * K) * Nat.factorial (d + m * K) := by
        have h1 : d + 1 + m * K = (d + m * K) + 1 := by omega
        rw [h1, Nat.factorial_succ]
      apply (Nat.eq_div_of_mul_eq_right (Nat.factorial_ne_zero _) ?_)
      calc
        Nat.factorial (d + m * K) *
            (Nat.factorial (N + m * K) / Nat.factorial (d + 1 + m * K) * (d + 1 + m * K))
            = (Nat.factorial (N + m * K) / Nat.factorial (d + 1 + m * K)) *
                ((d + 1 + m * K) * Nat.factorial (d + m * K)) := by ring
        _ = (Nat.factorial (N + m * K) / Nat.factorial (d + 1 + m * K)) *
              Nat.factorial (d + 1 + m * K) := by rw [← hfac]
        _ = Nat.factorial (N + m * K) := Nat.div_mul_cancel hdvd
    calc
      (∑ cfg ∈ Pre, configMult N (m * K) P cfg)
          = ∑ p ∈ IdxSet, ∑ cfg ∈ Pre.filter (fun cfg => idxOf cfg = p),
              configMult N (m * K) P cfg := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      _ ≤ ∑ p ∈ IdxSet, Q_fact * ((countOf cfg' p.1 + 1) * prodFact) :=
            Finset.sum_le_sum fun p hp => hfiber_le p hp
      _ = Q_fact * (∑ p ∈ IdxSet, (countOf cfg' p.1 + 1)) * prodFact := by
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Q_fact * (d + 1 + m * K) * prodFact :=
            Nat.mul_le_mul_right prodFact (Nat.mul_le_mul_left Q_fact hsum_idx)
      _ = configMult N (m * K) P cfg' := by
            rw [hQ_mul]
            rfl
  · -- Degenerate case `m = 0`: `Pre = ∅` since `slot_surj 0` produces `i : Fin 0`
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have hPre_empty : Pre = ∅ := by
      ext cfg
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hcfg := mem_configFinset_iff.mp (Finset.mem_filter.mp hmem).1
      rcases hcfg.slot_surj 0 with ⟨_, _, i, _⟩
      exact Fin.elim0 (h0 ▸ i)
    change (∑ cfg ∈ Pre, configMult N (m * K) P cfg) ≤ configMult N (m * K) P cfg'
    rw [hPre_empty, Finset.sum_empty]
    exact Nat.zero_le _

/-! ## Section 4: Initial coordinate-interleaving schedules and full-horizon execution -/

/-- Initial configurations at horizon `N = m * r`: well-formed configurations in which all `m`
coordinates of every block are unrevealed future time-slots (`Sum.inr t`), representing the
`(m * r)! / r!` coordinate schedules of `S^r ⊆ V^{m * r}`. -/
def initConfigFinset {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) (r : ℕ) : Finset (Finset (Blk V m (m * r))) :=
  (configFinset S (m * r)).filter fun cfg =>
    ∀ b ∈ cfg, ∀ i : Fin m, (b i).isRight = true

theorem isConfig_of_mem_initConfigFinset {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ}
    {S : Finset (Fin m → V)} {cfg₀ : Finset (Blk V m (m * r))}
    (hcfg₀ : cfg₀ ∈ initConfigFinset S r) :
    IsConfig S (m * r) cfg₀ :=
  mem_configFinset_iff.mp (Finset.mem_filter.mp hcfg₀).1

theorem projPartial_eq_emptyPartial_of_mem_initConfigFinset
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} {S : Finset (Fin m → V)}
    {cfg₀ : Finset (Blk V m (m * r))} (hcfg₀ : cfg₀ ∈ initConfigFinset S r)
    {b : Blk V m (m * r)} (hb : b ∈ cfg₀) :
    projPartial b = emptyPartial V m := by
  funext i
  have hi := (Finset.mem_filter.mp hcfg₀).2 b hb i
  unfold projPartial emptyPartial
  rw [eq_inr_extractSlot hi]

theorem blockArity_eq_m_of_mem_initConfigFinset
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} {S : Finset (Fin m → V)}
    {cfg₀ : Finset (Blk V m (m * r))} (hcfg₀ : cfg₀ ∈ initConfigFinset S r)
    {b : Blk V m (m * r)} (hb : b ∈ cfg₀) :
    blockArity b = m := by
  unfold blockArity
  have hEq : (Finset.univ.filter fun i : Fin m => (b i).isRight) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => (Finset.mem_filter.mp hcfg₀).2 b hb i
  simp [hEq]

theorem card_eq_r_of_mem_initConfigFinset
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 0 < m) {S : Finset (Fin m → V)}
    {cfg₀ : Finset (Blk V m (m * r))} (hcfg₀ : cfg₀ ∈ initConfigFinset S r) :
    cfg₀.card = r := by
  have hsum := sum_blockArity_eq_d (isConfig_of_mem_initConfigFinset hcfg₀)
  have hconst : ∀ b ∈ cfg₀, blockArity b = m :=
    fun b hb => blockArity_eq_m_of_mem_initConfigFinset hcfg₀ hb
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact Nat.eq_of_mul_eq_mul_left hm hsum

theorem factorial_r_le_configMult_of_mem_initConfigFinset
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : S.Nonempty) (mK : ℕ)
    {cfg₀ : Finset (Blk V m (m * r))} (hcfg₀ : cfg₀ ∈ initConfigFinset S r) :
    Nat.factorial r ≤ configMult (m * r) mK (validPartials S) cfg₀ := by
  unfold configMult
  rw [Nat.div_self (Nat.factorial_pos (m * r + mK)), one_mul]
  have hcount : countOf cfg₀ (emptyPartial V m) = r := by
    unfold countOf
    have hfilt : cfg₀.filter (fun b => projPartial b = emptyPartial V m) = cfg₀ :=
      Finset.filter_true_of_mem fun b hb =>
        projPartial_eq_emptyPartial_of_mem_initConfigFinset hcfg₀ hb
    rw [hfilt, card_eq_r_of_mem_initConfigFinset hm hcfg₀]
  have hmem := emptyPartial_mem_validPartials hm hS
  calc
    Nat.factorial r = Nat.factorial (countOf cfg₀ (emptyPartial V m)) := by rw [hcount]
    _ ≤ ∏ γ ∈ validPartials S, Nat.factorial (countOf cfg₀ γ) := by
        rw [← Finset.mul_prod_erase (validPartials S)
          (fun γ => Nat.factorial (countOf cfg₀ γ)) hmem]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ => Nat.factorial_pos _)

/-- The `j`-th all-future block induced by a coordinate permutation `σ ∈ S_{m r}`. -/
def blkOfPerm (V : Type*) {m r : ℕ} (σ : Equiv.Perm (Fin (m * r))) (j : Fin r) :
    Blk V m (m * r) :=
  fun i => Sum.inr (σ (finProdFinEquiv (i, j)))

/-- Initial configuration of `r` disjoint `m`-slot blocks induced by `σ ∈ S_{m r}`. -/
def cfgOfPerm (V : Type*) [DecidableEq V] {m r : ℕ} (σ : Equiv.Perm (Fin (m * r))) :
    Finset (Blk V m (m * r)) :=
  Finset.univ.image (blkOfPerm V σ)

theorem cfgOfPerm_mem_initConfigFinset
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : S.Nonempty) (σ : Equiv.Perm (Fin (m * r))) :
    cfgOfPerm V σ ∈ initConfigFinset S r := by
  refine Finset.mem_filter.mpr ⟨mem_configFinset_iff.mpr ?_, ?_⟩
  · rcases hS with ⟨s₀, hs₀⟩
    refine
      { consistent := ?_
        active := ?_
        slot_inj := ?_
        slot_surj := ?_ }
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      exact ⟨s₀, hs₀, fun _ _ h => nomatch h⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      exact ⟨⟨0, hm⟩, σ (finProdFinEquiv (⟨0, hm⟩, j)), rfl⟩
    · intro b₁ hb₁ b₂ hb₂ i₁ i₂ t h₁ h₂
      rcases Finset.mem_image.mp hb₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨j₂, _, rfl⟩
      have heq : finProdFinEquiv (i₁, j₁) = finProdFinEquiv (i₂, j₂) :=
        σ.injective ((Sum.inr.inj h₁).trans (Sum.inr.inj h₂).symm)
      have hp : (i₁, j₁) = (i₂, j₂) := finProdFinEquiv.injective heq
      cases hp
      exact ⟨rfl, rfl⟩
    · intro t
      let p := finProdFinEquiv.symm (σ.symm t)
      refine ⟨blkOfPerm V σ p.2, Finset.mem_image_of_mem _ (Finset.mem_univ p.2), p.1, ?_⟩
      dsimp only [blkOfPerm]
      have hp_mk : (p.1, p.2) = p := Prod.mk.eta
      rw [hp_mk]
      change Sum.inr (σ (finProdFinEquiv (finProdFinEquiv.symm (σ.symm t)))) = Sum.inr t
      rw [finProdFinEquiv.apply_symm_apply, σ.apply_symm_apply]
  · intro b hb i
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    rfl

theorem initConfigFinset_nonempty
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : S.Nonempty) :
    (initConfigFinset S r).Nonempty :=
  ⟨cfgOfPerm V (Equiv.refl (Fin (m * r))), cfgOfPerm_mem_initConfigFinset hm hS _⟩

/-- The total initial multiplicity across `initConfigFinset S r` is at least `(m * r)!`:
each of the `(m * r)!` permutations maps to `initConfigFinset S r` with fiber size at most `r!`,
and each initial configuration has multiplicity at least `r!`. -/
theorem factorial_le_sum_initConfigFinset_configMult
    {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} (hm : 0 < m)
    {S : Finset (Fin m → V)} (hS : S.Nonempty) (mK : ℕ) :
    Nat.factorial (m * r) ≤
      ∑ cfg₀ ∈ initConfigFinset S r,
        configMult (m * r) mK (validPartials S) cfg₀ := by
  let U : Finset (Equiv.Perm (Fin (m * r))) := Finset.univ
  have hU_card : U.card = Nat.factorial (m * r) := by
    dsimp only [U]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmaps : ∀ σ ∈ U, cfgOfPerm V σ ∈ initConfigFinset S r :=
    fun σ _ => cfgOfPerm_mem_initConfigFinset hm hS σ
  have hfib_le : ∀ cfg₀ ∈ initConfigFinset S r,
      (U.filter (fun σ => cfgOfPerm V σ = cfg₀)).card ≤ Nat.factorial r := by
    intro cfg₀ _
    let Fib := U.filter (fun σ => cfgOfPerm V σ = cfg₀)
    change Fib.card ≤ Nat.factorial r
    by_cases hFib : Fib.Nonempty
    · rcases hFib with ⟨σ₀, hσ₀_mem⟩
      have hσ₀ : cfgOfPerm V σ₀ = cfg₀ := (Finset.mem_filter.mp hσ₀_mem).2
      have hex : ∀ (σ : Equiv.Perm (Fin (m * r))), cfgOfPerm V σ = cfg₀ →
          ∀ j : Fin r, ∃ j' : Fin r, blkOfPerm V σ₀ j' = blkOfPerm V σ j := by
        intro σ hσ j
        have hmem : blkOfPerm V σ j ∈ cfgOfPerm V σ₀ := by
          rw [hσ₀, ← hσ]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
        exact ⟨j', hj'⟩
      let idxMap : ∀ (σ : Equiv.Perm (Fin (m * r))), cfgOfPerm V σ = cfg₀ → Fin r → Fin r :=
        fun σ hσ j => Classical.choose (hex σ hσ j)
      have hidx_spec : ∀ (σ : Equiv.Perm (Fin (m * r))) (hσ : cfgOfPerm V σ = cfg₀) (j : Fin r),
          blkOfPerm V σ₀ (idxMap σ hσ j) = blkOfPerm V σ j :=
        fun σ hσ j => Classical.choose_spec (hex σ hσ j)
      have hidx_inj : ∀ (σ : Equiv.Perm (Fin (m * r))) (hσ : cfgOfPerm V σ = cfg₀),
          Function.Injective (idxMap σ hσ) := by
        intro σ hσ j₁ j₂ hEq
        have hblk : blkOfPerm V σ j₁ = blkOfPerm V σ j₂ := by
          rw [← hidx_spec σ hσ j₁, ← hidx_spec σ hσ j₂, hEq]
        have hi₀ := congrFun hblk ⟨0, hm⟩
        dsimp only [blkOfPerm] at hi₀
        have hp := finProdFinEquiv.injective (σ.injective (Sum.inr.inj hi₀))
        exact congrArg Prod.snd hp
      let f : {σ // σ ∈ Fib} → Equiv.Perm (Fin r) := fun s =>
        Equiv.ofBijective (idxMap s.1 (Finset.mem_filter.mp s.2).2)
          (Finite.injective_iff_bijective.mp (hidx_inj s.1 (Finset.mem_filter.mp s.2).2))
      have hf_inj : Function.Injective f := by
        intro s₁ s₂ hf
        apply Subtype.ext
        ext t
        let p := finProdFinEquiv.symm t
        have ht : t = finProdFinEquiv (p.1, p.2) := by
          have hp_mk : (p.1, p.2) = p := Prod.mk.eta
          rw [hp_mk]
          exact (finProdFinEquiv.apply_symm_apply t).symm
        have hj : idxMap s₁.1 (Finset.mem_filter.mp s₁.2).2 p.2 =
            idxMap s₂.1 (Finset.mem_filter.mp s₂.2).2 p.2 :=
          congrFun (congrArg Equiv.toFun hf) p.2
        have hblk : blkOfPerm V s₁.1 p.2 p.1 = blkOfPerm V s₂.1 p.2 p.1 := by
          rw [← hidx_spec s₁.1 (Finset.mem_filter.mp s₁.2).2 p.2,
            ← hidx_spec s₂.1 (Finset.mem_filter.mp s₂.2).2 p.2, hj]
        dsimp only [blkOfPerm] at hblk
        rw [ht]
        exact congrArg Fin.val (Sum.inr.inj hblk)
      calc
        Fib.card = Fintype.card {σ // σ ∈ Fib} := (Fintype.card_coe Fib).symm
        _ ≤ Fintype.card (Equiv.Perm (Fin r)) := Fintype.card_le_of_injective f hf_inj
        _ = Nat.factorial r := by rw [Fintype.card_perm, Fintype.card_fin]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFib, Finset.card_empty]
      exact Nat.zero_le _
  calc
    Nat.factorial (m * r) = U.card := hU_card.symm
    _ = ∑ cfg₀ ∈ initConfigFinset S r,
          (U.filter (fun σ => cfgOfPerm V σ = cfg₀)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        simp
    _ ≤ ∑ cfg₀ ∈ initConfigFinset S r, Nat.factorial r :=
        Finset.sum_le_sum hfib_le
    _ ≤ ∑ cfg₀ ∈ initConfigFinset S r,
          configMult (m * r) mK (validPartials S) cfg₀ :=
        Finset.sum_le_sum fun cfg₀ hcfg₀ =>
          factorial_r_le_configMult_of_mem_initConfigFinset hm hS mK hcfg₀

/-- Evaluate a block coordinate `V ⊕ Fin d` against a remaining input word `w : Fin d → V`. -/
def evalValFull {V : Type*} {d : ℕ} (w : Fin d → V) : V ⊕ Fin d → V
  | Sum.inl v => v
  | Sum.inr t => w t

@[simp]
theorem evalValFull_advanceVal {V : Type*} {d : ℕ} (w : Fin (d + 1) → V)
    (z : V ⊕ Fin (d + 1)) :
    evalValFull (fun t : Fin d => w t.succ) (advanceVal (w 0) z) = evalValFull w z := by
  cases z with
  | inl v => rfl
  | inr t =>
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · simp [evalValFull]
      · simp [evalValFull]

/-- Run `stepConfig S` across a `d`-letter word `w : Fin d → V`, stepping from horizon `d` down to
horizon `0`. -/
def iterStepConfig {V : Type*} [DecidableEq V] {m : ℕ} (S : Finset (Fin m → V)) :
    ∀ {d : ℕ}, (Fin d → V) → Finset (Blk V m d) → Option (Finset (Blk V m 0))
  | 0, _, cfg => some cfg
  | _ + 1, w, cfg =>
      match stepConfig S (w 0) cfg with
      | none => none
      | some cfg' => iterStepConfig S (fun t => w t.succ) cfg'

/-- Exact multi-step acceptance characterization: `iterStepConfig S w cfg` reaches `some ∅` if and
only if every block in `cfg` evaluates under `w` to a codeword in `S`. -/
theorem iterStepConfig_eq_some_empty_iff {V : Type*} [DecidableEq V] {m : ℕ}
    (S : Finset (Fin m → V)) :
    ∀ {d : ℕ} (w : Fin d → V) {cfg : Finset (Blk V m d)},
      IsConfig S d cfg →
      (iterStepConfig S w cfg = some ∅ ↔
        ∀ b ∈ cfg, (fun i => evalValFull w (b i)) ∈ S)
  | 0, w, cfg, hcfg => by
      have h0 : cfg = ∅ := config_zero_eq_empty hcfg
      subst h0
      simp [iterStepConfig]
  | d + 1, w, cfg, hcfg => by
      let w' : Fin d → V := fun t => w t.succ
      constructor
      · intro hiter
        dsimp only [iterStepConfig] at hiter
        cases hstep : stepConfig S (w 0) cfg with
        | none => rw [hstep] at hiter; nomatch hiter
        | some cfg' =>
            rw [hstep] at hiter
            have hcfg' : IsConfig S d cfg' := stepConfig_isConfig hcfg hstep
            have ih := (iterStepConfig_eq_some_empty_iff S w' hcfg').mp hiter
            unfold stepConfig at hstep
            split_ifs at hstep with hcons
            have hEq : (cfg.image (advanceBlk (w 0))).filter HasFutureSlot = cfg' :=
              Option.some.inj hstep
            intro b hb
            let b' : Blk V m d := advanceBlk (w 0) b
            have heval_eq : (fun i => evalValFull w (b i)) = (fun i => evalValFull w' (b' i)) := by
              funext i
              exact (evalValFull_advanceVal w (b i)).symm
            by_cases hfut : HasFutureSlot b'
            · have hb' : b' ∈ cfg' := by
                rw [← hEq]
                exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb, hfut⟩
              rw [heval_eq]
              exact ih b' hb'
            · rcases hcons b hb with ⟨s, hs, hmatch⟩
              have hs_eq : (fun i => evalValFull w' (b' i)) = s := by
                funext i
                cases hbi' : b' i with
                | inl v =>
                    dsimp only [evalValFull]
                    exact (hmatch i v hbi').symm
                | inr t =>
                    exact False.elim (hfut ⟨i, t, hbi'⟩)
              rw [heval_eq, hs_eq]
              exact hs
      · intro hall
        have hcons : ∀ b ∈ cfg, BlockConsistent S (advanceBlk (w 0) b) := by
          intro b hb
          refine ⟨fun i => evalValFull w (b i), hall b hb, fun i v hbi' => ?_⟩
          dsimp only
          rw [← evalValFull_advanceVal w (b i)]
          change evalValFull w' (advanceBlk (w 0) b i) = v
          rw [hbi']
          rfl
        let cfg' : Finset (Blk V m d) := (cfg.image (advanceBlk (w 0))).filter HasFutureSlot
        have hstep : stepConfig S (w 0) cfg = some cfg' := by
          unfold stepConfig
          split_ifs
          rfl
        have hcfg' : IsConfig S d cfg' := stepConfig_isConfig hcfg hstep
        have hall' : ∀ b' ∈ cfg', (fun i => evalValFull w' (b' i)) ∈ S := by
          intro b' hb'
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hb').1 with ⟨b, hb, rfl⟩
          have heval_eq : (fun i => evalValFull w' (advanceBlk (w 0) b i)) =
              (fun i => evalValFull w (b i)) := by
            funext i
            exact evalValFull_advanceVal w (b i)
          rw [heval_eq]
          exact hall b hb
        dsimp only [iterStepConfig]
        rw [hstep]
        exact (iterStepConfig_eq_some_empty_iff S w' hcfg').mpr hall'

/-- Every initial configuration `cfg₀ ∈ initConfigFinset S r` accepts an independent set of
`strongPower G (m * r)` whenever `S` is an independent set of `strongPower G m`. -/
theorem isIndepSet_iterStepConfig_init {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m r : ℕ} {S : Finset (Fin m → V)}
    (hS : (strongPower G m).IsIndepSet (S : Set (Fin m → V)))
    {cfg₀ : Finset (Blk V m (m * r))} (hcfg₀ : cfg₀ ∈ initConfigFinset S r) :
    (strongPower G (m * r)).IsIndepSet
      {w : Fin (m * r) → V | iterStepConfig S w cfg₀ = some ∅} := by
  have hcfg : IsConfig S (m * r) cfg₀ := isConfig_of_mem_initConfigFinset hcfg₀
  rw [isIndepSet_iff]
  intro w₁ hw₁ w₂ hw₂ hne hadj
  have hw₁' := (iterStepConfig_eq_some_empty_iff S w₁ hcfg).mp hw₁
  have hw₂' := (iterStepConfig_eq_some_empty_iff S w₂ hcfg).mp hw₂
  have hex_t : ∃ t : Fin (m * r), w₁ t ≠ w₂ t := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex_t with ⟨t₀, ht₀⟩
  rcases hcfg.slot_surj t₀ with ⟨b, hb, i₀, hbi₀⟩
  let u₁ : Fin m → V := fun i => evalValFull w₁ (b i)
  let u₂ : Fin m → V := fun i => evalValFull w₂ (b i)
  have hu₁ : u₁ ∈ S := hw₁' b hb
  have hu₂ : u₂ ∈ S := hw₂' b hb
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    have hi₀ := congrFun heq i₀
    dsimp only [u₁, u₂] at hi₀
    rw [hbi₀] at hi₀
    exact ht₀ hi₀
  have hu_adj : (strongPower G m).Adj u₁ u₂ := by
    refine ⟨hu_ne, fun i => ?_⟩
    have hr : (b i).isRight = true := (Finset.mem_filter.mp hcfg₀).2 b hb i
    let t := extractSlot (b i) hr
    have hbi : b i = Sum.inr t := eq_inr_extractSlot hr
    dsimp only [u₁, u₂]
    rw [hbi]
    exact hadj.2 t
  exact hS hu₁ hu₂ hu_ne hu_adj

/-- Every initial configuration `cfg₀ ∈ initConfigFinset S r` accepts exactly `S.card ^ r` words of
length `m * r`. -/
theorem card_iterStepConfig_init_eq {V : Type*} [Fintype V] [DecidableEq V]
    {m r : ℕ} (hm : 0 < m) {S : Finset (Fin m → V)}
    {cfg₀ : Finset (Blk V m (m * r))} (hcfg₀ : cfg₀ ∈ initConfigFinset S r) :
    (Finset.univ.filter fun w : Fin (m * r) → V =>
      iterStepConfig S w cfg₀ = some ∅).card = S.card ^ r := by
  have hcfg : IsConfig S (m * r) cfg₀ := isConfig_of_mem_initConfigFinset hcfg₀
  let W := Finset.univ.filter fun w : Fin (m * r) → V => iterStepConfig S w cfg₀ = some ∅
  change W.card = S.card ^ r
  have hmem_W : ∀ w : Fin (m * r) → V,
      w ∈ W ↔ ∀ b ∈ cfg₀, (fun i => evalValFull w (b i)) ∈ S := by
    intro w
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and,
      iterStepConfig_eq_some_empty_iff S w hcfg]
  let Φ : {w // w ∈ W} → (cfg₀ → {s // s ∈ S}) := fun w b =>
    ⟨fun i => evalValFull w.1 (b.1 i), (hmem_W w.1).mp w.2 b.1 b.2⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ hEq
      apply Subtype.ext
      funext t
      rcases hcfg.slot_surj t with ⟨b, hb, i, hbi⟩
      have hi := congrFun (congrArg Subtype.val (congrFun hEq ⟨b, hb⟩)) i
      dsimp only [Φ] at hi
      rw [hbi] at hi
      exact hi
    · intro g
      let bOf : Fin (m * r) → Blk V m (m * r) :=
        fun t => Classical.choose (hcfg.slot_surj t)
      have hbOf_mem : ∀ t : Fin (m * r), bOf t ∈ cfg₀ :=
        fun t => (Classical.choose_spec (hcfg.slot_surj t)).1
      let iOf : Fin (m * r) → Fin m :=
        fun t => Classical.choose (Classical.choose_spec (hcfg.slot_surj t)).2
      have hiOf_spec : ∀ t : Fin (m * r), bOf t (iOf t) = Sum.inr t :=
        fun t => Classical.choose_spec (Classical.choose_spec (hcfg.slot_surj t)).2
      let w : Fin (m * r) → V := fun t => (g ⟨bOf t, hbOf_mem t⟩).1 (iOf t)
      have hw_eval : ∀ (b : cfg₀) (i : Fin m),
          evalValFull w (b.1 i) = (g b).1 i := by
        intro b i
        have hr : (b.1 i).isRight = true := (Finset.mem_filter.mp hcfg₀).2 b.1 b.2 i
        let t := extractSlot (b.1 i) hr
        have hbi : b.1 i = Sum.inr t := eq_inr_extractSlot hr
        rcases hcfg.slot_inj b.1 b.2 (bOf t) (hbOf_mem t) i (iOf t) t hbi (hiOf_spec t) with
          ⟨hEqB, hEqI⟩
        have hsub : b = ⟨bOf t, hbOf_mem t⟩ := Subtype.ext hEqB
        rw [hbi]
        dsimp only [evalValFull, w]
        rw [← hsub, ← hEqI]
      have hw_mem : w ∈ W := by
        rw [hmem_W]
        intro b hb
        have hfun : (fun i => evalValFull w (b i)) = (g ⟨b, hb⟩).1 :=
          funext (hw_eval ⟨b, hb⟩)
        rw [hfun]
        exact (g ⟨b, hb⟩).2
      refine ⟨⟨w, hw_mem⟩, ?_⟩
      funext b
      apply Subtype.ext
      exact funext (hw_eval b)
  calc
    W.card = Fintype.card {w // w ∈ W} := (Fintype.card_coe W).symm
    _ = Fintype.card (cfg₀ → {s // s ∈ S}) := Fintype.card_congr (Equiv.ofBijective Φ hΦ_bij)
    _ = (Fintype.card {s // s ∈ S}) ^ (Fintype.card cfg₀) := Fintype.card_fun
    _ = S.card ^ cfg₀.card := by rw [Fintype.card_coe, Fintype.card_coe]
    _ = S.card ^ r := by rw [card_eq_r_of_mem_initConfigFinset hm hcfg₀]

end
end TruthMines.Results.ShannonCapacityComputability
