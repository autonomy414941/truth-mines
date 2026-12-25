module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-! Delete a row from the palette, retaining compatibility across an edge. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.CycleBlowup


def Agree (m : ℕ) (f g : ℕ → ℕ) :=
  ∀ i j, i < m → j < m → f i = g j → i = j

def Avoid (m : ℕ) (f : ℕ → ℕ) (t : ℕ) := ∀ i, i < m → t ≠ f i

def dropOne (n a t : ℕ) := if t = n then a else t

def shrink : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, _, t => t
  | m+1, n, f, t =>
    let p := dropOne (n+m) (f m)
    shrink m n (p ∘ f) (p t)

variable {m n : ℕ} {a b t u : ℕ} {f g : ℕ → ℕ}

private theorem bound (ha : a < n+1) (ht : t < n+1) (h : t ≠ a) :
    dropOne n a t < n := by unfold dropOne; split <;> omega

private theorem back (h : t ≠ b) (h' : u ≠ a)
    (e : dropOne n a t = dropOne n b u) : t = u := by
  unfold dropOne at e
  split at e <;> split at e <;> omega

private theorem step {z : ℕ} (h : Agree (m+1) f g) :
    Agree m (dropOne z (f m) ∘ f) (dropOne z (g m) ∘ g) := by
  intro i j hi hj e
  apply h i j (by omega) (by omega)
  apply back _ _ e
  · intro eq
    exact hi.ne (h i m (by omega) (by omega) eq)
  · intro eq
    exact hj.ne' (h m j (by omega) (by omega) eq.symm)

private theorem av {z : ℕ} (h : Avoid (m+1) g t) (h' : Agree (m+1) f g) :
    Avoid m (dropOne z (g m) ∘ g) (dropOne z (f m) t) := by
  intro i hi e
  apply h i (by omega)
  exact back (h m (by omega)) (fun he => hi.ne' (h' m i (by omega) (by omega) he.symm)) e

theorem shrink_lt (hf : ∀ i, i < m → f i < n+m) (ha : Agree m f f)
    (ht : t < n+m) (h : Avoid m f t) : shrink m n f t < n := by
  induction m generalizing f t with
  | zero => exact ht
  | succ m ih =>
    rw [shrink]
    refine ih ?_ (step ha) (bound (hf m (by omega)) ht (h m (by omega))) (av h ha)
    intro i hi
    apply bound (hf m (by omega)) (hf i (by omega))
    exact fun e => hi.ne (ha i m (by omega) (by omega) e)

theorem shrink_back (h : Agree m f g) (ha : Avoid m g t) (hb : Avoid m f u)
    (e : shrink m n f t = shrink m n g u) : t = u := by
  induction m generalizing f g t u with
  | zero => exact e
  | succ m ih =>
    rw [shrink, shrink] at e
    have hg : Agree (m+1) g f := fun i j hi hj he => (h j i hj hi he.symm).symm
    exact back (ha m (by omega)) (hb m (by omega)) (ih (step h) (av ha h) (av hb hg) e)

end TruthMines.Results.CycleBlowup
