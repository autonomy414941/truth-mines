import TruthMines.ParityPolicy.Window

/-!
Input and evaluation. Store a sum of local truth tables on linear images
of the original input. The table sizes stay fixed on affine restrictions.
All scalar and matrix probes admit evaluation by a walk on these tables.
-/

open Matrix Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

/-- There are J tables, each with a bit for every address in Bits τ. -/
abbrev State (J τ R : Type) := J × Bits τ → R

structure Tables (ι J τ : Type) where
  loc : J → (Bits ι →ₗ[Bit] Bits τ)
  data : State J τ Bit

variable {ι J τ R : Type}

namespace Tables

variable (T : Tables ι J τ)

def restrict (P : Bits ι →ₗ[Bit] Bits ι) (a : Bits ι) : Tables ι J τ where
  loc j := (T.loc j).comp P
  data p := T.data (p.1, p.2 + T.loc p.1 a)

variable [Fintype J] [CommRing R]

def read (g : State J τ R) (x : Bits ι) : R := ∑ j, g (j, T.loc j x)

def value := T.read T.data

theorem restrict_value (P : Bits ι →ₗ[Bit] Bits ι) (a : Bits ι) :
    (T.restrict P a).value = fun x => T.value (P x + a) := by
  funext x
  simp [value,read,restrict,map_add]

def out : State J τ R →ₗ[R] R where
  toFun g := ∑ j, g (j,0)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype J] in
def step (u : ι → R) (g : State J τ R) : State J τ R :=
  fun p => ∑ i, u i * (g (p.1,p.2 + T.loc p.1 (Pi.single i 1)) + g p)

omit [Fintype J] in
def walk : List (ι → R) → State J τ R → State J τ R
  | [], g => g
  | u::l, g => T.step u (walk l g)

theorem read_step (u : ι → R) (g : State J τ R) :
    T.read (T.step u g) = deriv u (T.read g) := by
  funext x
  simp only [read,step,deriv,map_add,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem read_walk (l : List (ι → R)) (g : State J τ R) :
    T.read (T.walk l g) = applyList l (T.read g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [walk,read_step,ih,applyList]

theorem eval_walk (l : List (ι → R)) (g : State J τ R) :
    out (T.walk l g) = applyList l (T.read g) 0 := by
  rw [← read_walk]
  simp [read,out]

def evaluate (l : Word ι) : Poly := out (T.walk l (C ∘ T.data))

theorem evaluate_eq (l : Word ι) :
    T.evaluate l = applyList l (C ∘ T.value) 0 := by
  rw [evaluate,eval_walk]
  have h : T.read (C ∘ T.data : State J τ Poly) = C ∘ T.value := by
    funext x
    simp [value,read,map_sum]
  rw [h]

theorem evaluate_matrix (l : Word ι) (i j : ι) :
    T.evaluate (Pi.single i 1 :: Pi.single j 1 :: l) = matrix T.value l i j := by
  rw [evaluate_eq]
  simp only [matrix,gram,of_apply,applyList,deriv_list]

omit [Fintype J] in
def transition (u : Vec ι) : State J τ Bit →ₗ[Bit] State J τ Bit where
  toFun g := T.step (residue ι u) g
  map_add' g h := by
    funext p
    simp only [step,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_add_add_comm,mul_add]
  map_smul' c g := by
    funext p
    simp only [step,Pi.smul_apply,smul_eq_mul,← mul_add,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm]

omit [Fintype J] in
def direction (g : State J τ Bit) : Vec ι →ₗ[Bit] State J τ Bit where
  toFun u := T.step (residue ι u) g
  map_add' u v := by
    funext p
    simp [step, add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    funext p
    simp [step,Finset.mul_sum,mul_assoc]

omit [Fintype J] in
def state (l : Word ι) : State J τ Bit := T.walk (l.map (residue ι)) T.data

theorem state_read (l : Word ι) : out (T.state l) = applyList (l.map (residue ι)) T.value 0 :=
  T.eval_walk _ _

theorem state_active (l : Word ι) (h : out (T.state l) ≠ 0) : active T.value l := by
  intro he
  apply h
  rw [state_read]
  have hc := congrArg constantCoeff he
  rw [apply_map,map_zero] at hc
  have heq : constantCoeff ∘ (C ∘ T.value) = T.value := by
    funext x
    simp
  rw [heq] at hc
  exact hc

end Tables

end

end TruthMines.ParityPolicy
