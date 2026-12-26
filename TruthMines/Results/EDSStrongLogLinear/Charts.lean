module

public import TruthMines.Results.EDSFixedAlphabet.Main
public import TruthMines.Results.EDSStrongLogLinear.Coordinates
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max

/-! The rational difference submodule of an invariant state relation.
The strong bound counts the dimension budget using the state quotient
chain instead of computing the dimension of this submodule. -/

@[expose] public section

namespace TruthMines.Results.EDSStrongLogLinear.Differences

open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer
open TruthMines.Results.EDSFixedAlphabet.RankTransfer

variable {Q S : Type*} [Monoid S] [Fintype Q] [DecidableEq Q]

noncomputable section

def delta (x y : Q) : Vector Q := Finsupp.single x 1 - Finsupp.single y 1

def differenceSpace (E : Q → Q → Prop) : Submodule ℚ (Vector Q) :=
  Submodule.span ℚ {v | ∃ x y, E x y ∧ delta x y = v}

omit [Fintype Q] [DecidableEq Q] in
theorem delta_mem {E : Q → Q → Prop} {x y : Q} (h : E x y) :
    delta x y ∈ differenceSpace E :=
  Submodule.subset_span ⟨x,y,h,rfl⟩

omit [Fintype Q] [DecidableEq Q] in
theorem delta_ne_zero {x y : Q} (h : x ≠ y) : delta x y ≠ 0 := by
  intro h0
  have hz := congrArg (fun v : Vector Q => v x) h0
  simp [delta, h.symm] at hz

omit [Fintype Q] [DecidableEq Q] in
theorem delta_action (φ : S →* Function.End Q) (s : S) (x y : Q) :
    linearize φ s (delta x y) = delta (φ s x) (φ s y) := by
  simp [delta, stateAction]

omit [Fintype Q] [DecidableEq Q] in
theorem differenceSpace_invariant (φ : S →* Function.End Q) (E : Q → Q → Prop)
    (h : ∀ s x y, E x y → E (φ s x) (φ s y)) :
    Invariant (linearize φ) (differenceSpace E) := by
  intro s z hz
  have H : differenceSpace E ≤ (differenceSpace E).comap (linearize φ s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hxy,rfl⟩
    change linearize φ s (delta x y) ∈ differenceSpace E
    rw [delta_action]
    exact delta_mem (h s x y hxy)
  exact H hz

omit [Fintype Q] [DecidableEq Q] in
theorem differenceSpace_killed (φ : S →* Function.End Q) (E : Q → Q → Prop) (s : S)
    (h : ∀ x y, E x y → φ s x = φ s y) :
    differenceSpace E ≤ LinearMap.ker (linearize φ s) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,hxy,rfl⟩
  change delta x y ∈ LinearMap.ker (linearize φ s)
  rw [LinearMap.mem_ker, delta_action, h x y hxy]
  simp [delta]

omit [Fintype Q] [DecidableEq Q] in
theorem nontrivial_differenceSpace {E : Q → Q → Prop} {x y : Q} (hE : E x y)
    (hneq : x ≠ y) : Nontrivial (differenceSpace E) :=
  ⟨⟨⟨delta x y,delta_mem hE⟩,0,fun h => delta_ne_zero hneq (congrArg Subtype.val h)⟩⟩


end

end TruthMines.Results.EDSStrongLogLinear.Differences


namespace TruthMines.Results.EDSStrongLogLinear.Charts

open TruthMines.EDS
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer
open TruthMines.Results.EDSFixedAlphabet.RankTransfer
open TruthMines.Results.EDSStrongLogLinear.Differences
open TruthMines.Results.EDSStrongLogLinear.Coordinates

universe u v

variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {S : Type v} [Monoid S]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (E : Setoid Q)

noncomputable section

def anchor (x : Q) : Q := Quotient.out (Quotient.mk E x)

omit [Fintype Q] [DecidableEq Q] in
theorem anchor_rel (x : Q) : E.r x (anchor E x) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk E x)).symm

omit [Fintype Q] [DecidableEq Q] in
theorem anchor_eq {x y : Q} (h : E.r x y) : anchor E x = anchor E y :=
  congrArg Quotient.out (Quotient.sound h)

def pairVector {x y : Q} (h : E.r x y) : differenceSpace E.r :=
  ⟨delta x y,delta_mem h⟩

variable (π : differenceSpace E.r →ₗ[ℚ] V)

def chart (x : Q) : V := π (pairVector E (anchor_rel E x))

omit [Fintype Q] [DecidableEq Q] in
theorem chart_sub {x y : Q} (h : E.r x y) :
    chart E π x - chart E π y = π (pairVector E h) := by
  unfold chart
  rw [← map_sub]
  congr 1
  apply Subtype.ext
  change delta x (anchor E x) - delta y (anchor E y) = delta x y
  rw [anchor_eq E h]
  unfold delta
  abel

omit [Fintype Q] [DecidableEq Q] in
theorem pair_vectors_span (g : differenceSpace E.r →ₗ[ℚ] V)
    (h : ∀ x y (hxy : E.r x y), g (pairVector E hxy) = 0) : g = 0 := by
  let U : Submodule ℚ (Vector Q) := (LinearMap.ker g).map (differenceSpace E.r).subtype
  have hle : differenceSpace E.r ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hxy,rfl⟩
    exact ⟨pairVector E hxy,LinearMap.mem_ker.mpr (h x y hxy),rfl⟩
  ext z
  obtain ⟨w,hw,he⟩ := hle z.property
  have hz : w = z := Subtype.ext he
  exact hz ▸ LinearMap.mem_ker.mp hw

variable (φ : S →* Function.End Q)
variable (stable : ∀ s x y, E.r x y → E.r (φ s x) (φ s y))

abbrev differenceAction := onInvariant (linearize φ) (differenceSpace E.r)
  (differenceSpace_invariant φ E.r stable)

omit [Fintype Q] [DecidableEq Q] in
theorem action_pair (s : S) {x y : Q} (h : E.r x y) :
    differenceAction E φ stable s (pairVector E h) =
      pairVector E (stable s x y h) := by
  apply Subtype.ext
  exact delta_action φ s x y

variable {R : S →* Module.End ℚ V}

omit [Fintype Q] [DecidableEq Q] in
theorem chart_action
    (hπ : ∀ s v, π (differenceAction E φ stable s v) = R s (π v))
    (s : S) {x y : Q} (hxy : E.r x y) :
    chart E π (φ s x) - chart E π (φ s y) = R s (chart E π x - chart E π y) := by
  rw [chart_sub E π hxy,chart_sub E π (stable s x y hxy),← hπ,
    action_pair E φ stable s hxy]

def codeEq : Setoid Q := Setoid.ker (fun x => (Quotient.mk E x, chart E π x))

omit [Fintype Q] [DecidableEq Q] in
theorem codeEq_iff (x y : Q) :
    (codeEq E π).r x y ↔ E.r x y ∧ chart E π x = chart E π y := by
  constructor
  · intro h
    change (Quotient.mk E x, chart E π x) = (Quotient.mk E y, chart E π y) at h
    exact ⟨Quotient.exact (congrArg Prod.fst h),congrArg Prod.snd h⟩
  · rintro ⟨h₁,h₂⟩
    exact Prod.ext (Quotient.sound h₁) h₂

omit [Fintype Q] [DecidableEq Q] in
theorem codeEq_action
    (hπ : ∀ s v, π (differenceAction E φ stable s v) = R s (π v))
    (s : S) (x y : Q) (h : (codeEq E π).r x y) :
    (codeEq E π).r (φ s x) (φ s y) := by
  obtain ⟨hr,he⟩ := (codeEq_iff E π x y).mp h
  refine (codeEq_iff E π _ _).mpr ⟨stable s x y hr,sub_eq_zero.mp ?_⟩
  simp [chart_action E π φ stable hπ s hr,he]

variable [FiniteDimensional ℚ V] (D : IrreducibleBlockData R)

def edge (x y : Q) : Prop :=
  E.r x y ∧ ∃ i : D.I, ∀ j, j ≠ i → coord D j (chart E π x) = coord D j (chart E π y)

omit [Fintype Q] [DecidableEq Q] [FiniteDimensional ℚ V] in
theorem edge_symm {x y : Q} (h : edge E π D x y) : edge E π D y x := by
  obtain ⟨hE,i,hi⟩ := h
  exact ⟨E.symm hE,i,fun j h => (hi j h).symm⟩

def cloudEq : Setoid Q where
  r := Relation.ReflTransGen (edge E π D)
  iseqv := {
    refl := fun _ => Relation.ReflTransGen.refl
    symm := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ he ih => exact (Relation.ReflTransGen.single (edge_symm E π D he)).trans ih
    trans := fun h h' => h.trans h'
  }

omit [Fintype Q] [DecidableEq Q] [FiniteDimensional ℚ V] in
theorem cloud_finer {x y : Q} (h : (cloudEq E π D).r x y) : E.r x y := by
  change Relation.ReflTransGen (edge E π D) x y at h
  induction h with
  | refl => exact E.refl x
  | tail _ he ih => exact E.trans ih he.1

omit [Fintype Q] [DecidableEq Q] [FiniteDimensional ℚ V] in
theorem code_finer_cloud [Nontrivial V] {x y : Q} (h : (codeEq E π).r x y) :
    (cloudEq E π D).r x y := by
  obtain ⟨i⟩ := nonempty_names D
  obtain ⟨hE,hc⟩ := (codeEq_iff E π x y).1 h
  exact Relation.ReflTransGen.single ⟨hE,i,fun j _ => congrArg (coord D j) hc⟩

omit [Fintype Q] [DecidableEq Q] [FiniteDimensional ℚ V] in
theorem edge_action [Nontrivial V]
    (hπ : ∀ s v, π (differenceAction E φ stable s v) = R s (π v))
    (s : S) {x y : Q} (h : edge E π D x y) :
    edge E π D (φ s x) (φ s y) := by
  obtain ⟨hE,i,hi⟩ := h
  obtain ⟨k₀⟩ := nonempty_names D
  refine ⟨stable s x y hE,(D.step s i).getD k₀,?_⟩
  intro j hj
  apply sub_eq_zero.mp
  rw [← map_sub,chart_action E π φ stable hπ s hE,transported_coord]
  cases hb : back D s j with
  | none => rfl
  | some k =>
    have hk : k ≠ i := by
      intro hki
      have hd : D.step s i = some j := (back_some D s i j).1 (hb.trans (congrArg some hki))
      exact hj (by simp [hd])
    change R s (coord D k (chart E π x - chart E π y)) = 0
    rw [map_sub,hi k hk,sub_self,map_zero]

omit [Fintype Q] [DecidableEq Q] [FiniteDimensional ℚ V] in
theorem cloud_action [Nontrivial V]
    (hπ : ∀ s v, π (differenceAction E φ stable s v) = R s (π v))
    (s : S) {x y : Q} (h : (cloudEq E π D).r x y) :
    (cloudEq E π D).r (φ s x) (φ s y) := by
  change Relation.ReflTransGen (edge E π D) x y at h
  change Relation.ReflTransGen (edge E π D) (φ s x) (φ s y)
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact ih.tail (edge_action E π φ stable D hπ s he)

omit [DecidableEq Q] [FiniteDimensional ℚ V] in
theorem nontrivial_cloud_edge [Nontrivial V]
    (hπ : ∀ s v, π (differenceAction E φ stable s v) = R s (π v))
    (honto : Function.Surjective π) :
    ∃ x y, (cloudEq E π D).r x y ∧ ¬(codeEq E π).r x y := by
  classical
  obtain ⟨i⟩ := nonempty_names D
  obtain ⟨s,hs,hi⟩ := D.one_image i
  let T := (R s).comp π
  have hn : T ≠ 0 := by
    intro hT
    apply hs
    ext v
    obtain ⟨w,rfl⟩ := honto v
    exact congrArg (fun f : differenceSpace E.r →ₗ[ℚ] V => f w) hT
  have hp : ∃ (x y : Q) (hxy : E.r x y), T (pairVector E hxy) ≠ 0 := by
    by_contra! h
    exact hn (pair_vectors_span E T h)
  obtain ⟨x,y,hxy,h⟩ := hp
  have hsub : (chart E π (φ s x) - chart E π (φ s y)) = T (pairVector E hxy) := by
    rw [chart_action E π φ stable hπ s hxy,chart_sub E π hxy]
    rfl
  refine ⟨φ s x,φ s y,Relation.ReflTransGen.single ⟨stable s x y hxy,i,?_⟩,?_⟩
  · intro j hj
    apply sub_eq_zero.mp
    rw [← map_sub,hsub]
    simpa [Ne.symm hj] using coord_of_mem D i j (T (pairVector E hxy)) (hi ⟨_,rfl⟩)
  · intro hcode
    have he := (codeEq_iff E π _ _).1 hcode
    exact h (hsub.symm.trans (sub_eq_zero.mpr he.2))


end

end TruthMines.Results.EDSStrongLogLinear.Charts

namespace TruthMines.Results.EDSStrongLogLinear.SimpleHead

open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
  [FiniteDimensional K V] [Nontrivial V]

theorem exists_maximal_invariant (R : S →* Module.End K V) :
    ∃ P : Submodule K V, Invariant R P ∧ P ≠ ⊤ ∧
      ∀ U : Submodule K V, Invariant R U → U ≠ ⊤ →
        Module.finrank K U ≤ Module.finrank K P := by
  classical
  let dims := (Finset.range (Module.finrank K V+1)).filter
    (fun d => ∃ P : Submodule K V, Invariant R P ∧ P ≠ ⊤ ∧ Module.finrank K P=d)
  have hne : dims.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨by simp,⟨⊥,?_,bot_ne_top,by simp⟩⟩⟩
    intro s x hx
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  let d := dims.max' hne
  obtain ⟨P,hP,hPt,hPd⟩ := (Finset.mem_filter.mp (Finset.max'_mem dims hne)).2
  refine ⟨P,hP,hPt,?_⟩
  intro U hU hUt
  rw [hPd]
  apply Finset.le_max'
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le U)), ⟨U,hU,hUt,rfl⟩⟩

theorem exists_simple_head (R : S →* Module.End K V) :
    ∃ (P : Submodule K V) (hP : Invariant R P),
      Nontrivial (V ⧸ P) ∧ Irreducible (onQuotient R P hP) := by
  obtain ⟨P,hP,hPt,hmax⟩ := exists_maximal_invariant R
  refine ⟨P,hP,Submodule.Quotient.nontrivial_iff.mpr hPt,?_⟩
  intro T hT
  by_cases ht : T = ⊤
  · exact Or.inr ht
  let U := T.comap P.mkQ
  have hUi : Invariant R U := by
    intro s x hx
    exact hT s (P.mkQ x) hx
  have hUt : U ≠ ⊤ := by
    intro hu
    apply ht
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    exact (show x ∈ U by rw [hu]; exact Submodule.mem_top)
  have hPU : P ≤ U := by
    intro x hx
    have hk : x ∈ P.mkQ.ker := by rwa [Submodule.ker_mkQ]
    change P.mkQ x ∈ T
    rw [LinearMap.mem_ker.mp hk]
    exact T.zero_mem
  have hue : P = U := Submodule.eq_of_le_of_finrank_le hPU (hmax U hUi hUt)
  left
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := P.mkQ_surjective y
  have hx : x ∈ U := hy
  have hp : x ∈ P := hue.symm ▸ hx
  have hk : x ∈ P.mkQ.ker := by simpa only [Submodule.ker_mkQ] using hp
  simpa using (LinearMap.mem_ker.mp hk)


end TruthMines.Results.EDSStrongLogLinear.SimpleHead
