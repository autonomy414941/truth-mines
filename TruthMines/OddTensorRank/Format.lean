module

public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Rank

/-!
# Ordinary tensor rank in coordinates

Each site has its own finite alphabet. For a Kronecker power, the vector on
site `i` is indexed by words in its alphabet `A i`. The rank and asymptotic
rank below use just sums and products over the given field. We identify this
notion with rank by restriction from diagonal tensors.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank

variable {K S : Type} [Field K] [Fintype S] {A : S → Type}

/-- An expression for the `n`th Kronecker power as a sum of `r` simple tensors. -/
def Decomposes (T : (∀ i, A i) → K) (n r : ℕ) : Prop :=
  ∃ v : Fin r → ∀ i, (Fin n → A i) → K,
    ∀ x : Fin n → ∀ i, A i,
      ∏ j, T (x j) = ∑ l, ∏ i, v l i (fun j => x j i)

/-- Ordinary tensor rank of a Kronecker power, over the original field. -/
def powerRank (T : (∀ i, A i) → K) (n : ℕ) : ℕ :=
  sInf {r | Decomposes T n r}

/-- The infimum of normalized ranks over all positive powers. -/
def asymptoticRank (T : (∀ i, A i) → K) : ℝ :=
  ⨅ n : ℕ+, (powerRank T n : ℝ) ^ (1 / (n : ℝ))

variable [∀ i, Fintype (A i)]

/-- Ordinary array as a based tensor. -/
abbrev array (T : (∀ i, A i) → K) : Raw K S :=
  .of (Layout.pi fun i => Layout.atom i (A i)) T

theorem coord_at (T : (∀ i, A i) → K) (n : ℕ) (i : S)
    (u : (Fin n → ∀ i, A i) → K) :
    ((array T).lay.pow n).At i u ↔ ∃ v : (Fin n → A i) → K,
      ∀ x, u x = v (fun j => x j i) := by
  let c (x : Fin n → ∀ i, A i) := fun j => x j i
  constructor
  · intro h
    have hu : Function.FactorsThrough u c := by
      intro x y he
      apply h x y
      intro j k e
      change i = k at e
      subst k
      exact congrFun he j
    obtain ⟨v,hv⟩ := (Function.factorsThrough_iff u).mp hu
    exact ⟨v,fun x => congrFun hv x⟩
  · rintro ⟨v,hv⟩ x y h
    rw [hv,hv]
    exact congrArg v (funext fun j => h j i rfl)

theorem decomposes_iff [Nonempty S] (T : (∀ i, A i) → K) (n r : ℕ) :
    Decomposes T n r ↔ tensorRank ((array T).obj ^ n) ≤ r := by
  rw [← Raw.power_obj]
  let L := (array T).lay.pow n
  change _ ↔ tensorRank (Raw.of L (tpow T n)).obj ≤ r
  rw [(RankBounds.of_prerequisites K S).decomp]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun l x => ∏ i, v l i (fun j => x j i), funext fun x => ?_, fun l => ?_⟩
    · rw [Finset.sum_apply]
      exact hv x
    · exact Layout.pure_prod (T := fun (i : S) (x : Fin n → ∀ i, A i) => v l i (fun j => x j i))
        fun i _ => ((coord_at T n i _).mpr ⟨_, fun x => rfl⟩).pure
  · rintro ⟨a,ha,h⟩
    choose f hf he using fun l => (h l).factor_all
    choose v hv using fun l i => (coord_at T n i _).mp (hf l i)
    refine ⟨v, fun x => ?_⟩
    change tpow T n x = _
    rw [ha, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ =>
      (he l x).trans (Finset.prod_congr rfl fun i _ => hv l i x)

theorem powerRank_eq [Nonempty S] (T : (∀ i, A i) → K) (n : ℕ) :
    powerRank T n = tensorRank ((array T).obj ^ n) := by
  simp only [powerRank, decomposes_iff]
  exact csInf_Ici

theorem powerRank_le_iff [Nonempty S] (T : (∀ i, A i) → K) (n r : ℕ) :
    powerRank T n ≤ r ↔ Decomposes T n r := by
  rw [decomposes_iff, powerRank_eq]

end TruthMines.OddTensorRank
