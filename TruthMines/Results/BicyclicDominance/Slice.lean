module

public import TruthMines.Results.BicyclicDominance.Amplify
public import TruthMines.Results.BicyclicCoinvariants.Columns

/-!
# Reading block rows on the finite cyclic modules
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {m a b n : ℕ}

open Matrix

def takeRow (i : Fin m) : Vectors p (m*s) →+ Vectors p s where
  toFun f k := f (finProdFinEquiv (i,k))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem read_raw {Z : Mat p s} {i j : Fin m} {D : Grid p s m}
    (h : ∀ t, D i t = if j=t then Z else 0) (v : Vectors p (m*s)) :
    takeRow i (flat D *ᵥ v) = Z *ᵥ takeRow j v := by
  funext k
  change ∑ t, flat D (finProdFinEquiv (i,k)) t * v t = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [flat_entry, h]
  rw [sum_eq_single j]
  · simp only [↓reduceIte]
    rfl
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

private theorem read_repeat (Z : Mat p s) (i : Fin m) (v : Vectors p (m*s)) :
    takeRow i (repeatMat m Z *ᵥ v) = Z *ᵥ takeRow i v :=
  read_raw (D := scalar (Fin m) Z) (by intro t; rw [scalar_apply, diagonal_apply]) v

theorem read_relations (i : Fin m) :
    shortRelations p (m*s) b n ≤ (shortRelations p s b n).comap (takeRow i) := by
  have ha (Z : Mat p s) :
      imageOf (repeatMat m Z) ≤ (imageOf Z).comap (takeRow i) := by
    intro v hv
    obtain ⟨w, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_, (read_repeat Z i w).symm⟩
  have h₁ := ha (omegaAt b (Y p s))
  have h₂ := ha ((p : Mat p s)^n)
  rw [omegaAt, map_sub, map_pow, map_add, map_one, repeat_Y] at h₁
  rw [map_pow, map_natCast] at h₂
  exact sup_le (h₁.trans (AddSubgroup.comap_mono le_sup_left))
    (h₂.trans (AddSubgroup.comap_mono le_sup_right))

def shortProj (i : Fin m) : Short p (m*s) b n →+ Short p s b n :=
  QuotientAddGroup.map _ _ _ (read_relations i)

private theorem short_actions {Z : Mat p s} {i j : Fin m} {D : Grid p s m}
    (h : ∀ t, D i t = if j=t then Z else 0) (v : Short p (m*s) b n) :
    shortProj i (act b n (flat D) v) = act b n Z (shortProj j v) := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (shortRelations p (m*s) b n) v
  exact congrArg (QuotientAddGroup.mk' (shortRelations p s b n)) (read_raw h w)

private theorem short_card : Nat.card (Short p s b n) = p^(s*p^b*n) := by
  have h : imageOf (0 : Mat p s) = ⊥ := by
    ext v
    simp [BicyclicCoinvariants.mem_image, eq_comm]
  have he := size_zero_right (regular_at (p := p) (s := s) b) n
  rw [sizeAt, h, sup_bot_eq] at he
  exact he

/-- Read one component of the replicated column space. -/
def proj (i : Fin m) : Columns p (m*s) a b n →+ Columns p s a b n where
  toFun f g := shortProj i (f g)
  map_zero' := funext (fun _ ↦ map_zero _)
  map_add' _ _ := funext (fun _ ↦ map_add _ _ _)

theorem proj_bijective :
    Function.Bijective (fun f : Columns p (m*s) a b n ↦
      fun i : Fin m ↦ proj (s := s) i f) := by
  rw [Nat.bijective_iff_surjective_and_card]
  constructor
  · intro y
    choose v hv using fun (i : Fin m) (g : ZMod (p^a)) ↦
      QuotientAddGroup.mk'_surjective (shortRelations p s b n) (y i g)
    let z (g : ZMod (p^a)) (t : Fin (m*s)) :=
      v (finProdFinEquiv.symm t).1 g (finProdFinEquiv.symm t).2
    refine ⟨fun g ↦ QuotientAddGroup.mk' _ (z g), ?_⟩
    funext i g
    have e : takeRow (s := s) i (z g) = v i g := by
      funext l
      change z g (finProdFinEquiv (i,l)) = _
      unfold z
      rw [Equiv.symm_apply_apply]
    exact (congrArg (QuotientAddGroup.mk' (shortRelations p s b n)) e).trans (hv i g)
  · unfold Columns
    simp only [Nat.card_fun, Nat.card_fin, short_card, ← pow_mul]
    congr 1
    ac_rfl

theorem proj_repeat (Z : Mat p s) (i : Fin m) (f : Columns p (m*s) a b n) :
    proj i (blocks a b n (repeatMat m Z) f) = blocks a b n Z (proj i f) := by
  funext g
  exact short_actions (D := scalar (Fin m) Z) (Z := Z) (i := i) (j := i)
    (by intro t; rw [scalar_apply, diagonal_apply]) (f g)

theorem proj_shift {D : Grid p s (m+1)} (hd : Shift D)
    (i : Fin m) (f : Columns p ((m+1)*s) a b n) :
    proj i.castSucc (blocks a b n (flat D) f) = proj i.succ f := by
  funext g
  have he := short_actions (D := D) (i := i.castSucc) (j := i.succ) (Z := 1)
    (by intro t; rw [hd i, Matrix.one_apply]) (f g)
  rw [map_one] at he
  exact he

end TruthMines.Results.BicyclicDominance
