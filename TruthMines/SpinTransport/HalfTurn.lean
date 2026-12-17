import TruthMines.SpinTransport.LightCone

/-!
# Half turns of a portion of the chain

The product of Pauli matrices on any set of sites is a self-adjoint
involution. Conjugation rotates those sites by π. Taking the entire chain
gives an exact symmetry of the evolution. Taking an initial segment
implements the same symmetry on its interior up to the light-cone error.
-/

open Matrix Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace TruthMines.SpinTransport

variable {n c i : ℕ} {a b : Axis}

def mask (n : ℕ) (a : Axis) (f : ℕ → Bool) : Chain n :=
  word n fun i => if f i then pauli a else 1

def front (n : ℕ) (a : Axis) (c : ℕ) := mask n a (fun i => decide (i < c))
def back (n : ℕ) (a : Axis) (c : ℕ) := mask n a (fun i => decide (c ≤ i))
def full (n : ℕ) (a : Axis) := mask n a (fun _ => true)

theorem mask_adj (n : ℕ) (a : Axis) (f : ℕ → Bool) : (mask n a f)ᴴ = mask n a f := by
  rw [mask, word_adj]
  congr 1
  funext k
  split <;> simp [pauli_adj]

theorem mask_sq (n : ℕ) (a : Axis) (f : ℕ → Bool) : mask n a f * mask n a f = 1 := by
  rw [mask, word_mul, ← word_one n]
  congr 1
  funext k
  split <;> simp [pauli_sq]

theorem mask_comm (n : ℕ) (a b : Axis) {f : ℕ → Bool} (hi : f i = false) :
    spin n b i * mask n a f = mask n a f * spin n b i := by
  rw [spin, mask, word_mul, word_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [letter, hk, hi]

private lemma cover (n : ℕ) (a : Axis) (c : ℕ) : front n a c * back n a c = full n a := by
  rw [front, back, full, mask, mask, mask, word_mul]
  congr 1
  funext k
  by_cases h : k < c <;> simp [h, show c ≤ k ↔ ¬k < c by omega]

/-- Rotate just the sites in the mask. -/
def flipSites (a : Axis) (f : ℕ → Bool) (A : Chain n) := mask n a f * A * mask n a f

abbrev flipPrefix (a : Axis) (c : ℕ) (A : Chain n) :=
  flipSites a (fun i => decide (i < c)) A

variable (a : Axis) (f : ℕ → Bool)

theorem flip_mul (A B : Chain n) :
    flipSites a f (A * B) = flipSites a f A * flipSites a f B := by
  unfold flipSites
  symm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mask n a f) (mask n a f),
    mask_sq, mul_one]
  simp only [Matrix.mul_assoc]

theorem flip_sub (A B : Chain n) :
    flipSites a f (A - B) = flipSites a f A - flipSites a f B := by
  simp [flipSites, mul_sub, sub_mul]

theorem flip_sum {α : Type*} (s : Finset α) (g : α → Chain n) :
    flipSites a f (∑ i ∈ s, g i) = ∑ i ∈ s, flipSites a f (g i) := by
  simp only [flipSites, mul_sum, sum_mul]

theorem flip_pair (A B : Chain n) : pair (flipSites a f A) B = pair A (flipSites a f B) := by
  rw [flipSites, flipSites, pair_right, pair_left, mask_adj, Matrix.mul_assoc]

theorem flip_twice (A : Chain n) : flipSites a f (flipSites a f A) = A := by
  rw [flipSites, flipSites, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mask_sq, one_mul,
    Matrix.mul_assoc, mask_sq, mul_one]

theorem flip_size (A : Chain n) : size (flipSites a f A) = size A := by
  rw [size, flip_pair, flip_twice, size]

theorem flip_adj (A : Chain n) : (flipSites a f A)ᴴ = flipSites a f Aᴴ := by
  rw [flipSites, flipSites, conjTranspose_mul, conjTranspose_mul, mask_adj, Matrix.mul_assoc]

private lemma full_spin (b : Axis) (hi : i < n) :
    flipSites a (fun _ => true) (spin n b i) = if b = a then spin n b i else -spin n b i := by
  let f' (j : ℕ) := decide (j ≠ i)
  have he : full n a = spin n a i * mask n a f' := by
    rw [full, spin, mask, mask, word_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [f', h, letter]
  have hc : spin n b i * mask n a f' = mask n a f' * spin n b i :=
    mask_comm _ _ _ (by simp [f'])
  have ht : full n a * spin n b i =
      (if b = a then spin n b i else -spin n b i) * full n a := by
    rw [he, Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases h : b = a
    · simp [h]
    rw [ite_eq_right h, neg_mul]
    rcases (show b = a.succ ∨ a = b.succ by cases a <;> cases b <;> first | decide | contradiction) with h' | h'
    · subst b
      rw [spin_cycle a hi, spin_reverse a hi, neg_neg]
    · subst a
      rw [spin_cycle b hi, spin_reverse b hi]
  change full n a * _ * full n a = _
  rw [ht, Matrix.mul_assoc, show full n a * full n a = 1 from mask_sq .., mul_one]

private lemma full_generator (n : ℕ) : flipSites a (fun _ => true) (generator n) = generator n := by
  rw [generator, flip_sum]
  refine sum_congr rfl fun i h => ?_
  have hi := mem_range.mp h
  have he (b : Axis) :
      flipSites a (fun _ => true) (spin n b i * spin n b (i+1)) = spin n b i * spin n b (i+1) := by
    rw [flip_mul, full_spin a b (by omega), full_spin a b (by omega)]
    split <;> simp
  unfold bond
  have hs (A : Chain n) (z : ℂ) : flipSites a (fun _ => true) (z • A) = z • flipSites a (fun _ => true) A := by
    simp [flipSites]
  have ha (A B : Chain n) : flipSites a (fun _ => true) (A+B) = flipSites a (fun _ => true) A + flipSites a (fun _ => true) B := by
    simp [flipSites, mul_add, add_mul]
  rw [hs, ha, ha, he, he, he]

private lemma full_flow (t : ℝ) (A : Chain n) :
    flipSites a (fun _ => true) (flow (generator n) t A) = flow (generator n) t (flipSites a (fun _ => true) A) := by
  have hc : Commute (full n a) (generator n) := by
    change full n a * generator n = generator n * full n a
    have hh := full_generator a n
    change full n a * _ * full n a = _ at hh
    have h := congrArg (· * full n a) hh
    simpa only [Matrix.mul_assoc, show full n a * full n a = 1 from mask_sq .., mul_one] using h
  have he : Commute (full n a) (t • generator n) := hc.smul_right t
  have hu : flow (generator n) t (full n a) = full n a := by
    rw [flow, ← he.exp_right.eq, Matrix.mul_assoc, exp_cancel, mul_one]
  change full n a * _ * full n a = flow _ _ (full n a * A * full n a)
  rw [flow_mul, flow_mul, hu]

theorem flip_error (A : Chain n) :
    size (flipSites a f A - A) = size (bracket (mask n a f) A) := by
  have he : flipSites a f A - A = mask n a f * bracket (mask n a f) A := by
    rw [flipSites, bracket, mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mask_sq, one_mul]
  rw [he, size_unit_left (by rw [mask_adj, mask_sq])]

private lemma back_error (A : Chain n) (c : ℕ) :
    size (flipPrefix a c A - flipSites a (fun _ => true) A) = size (bracket (back n a c) A) := by
  have he : back n a c * front n a c = full n a := by
    have hp := congrArg Matrix.conjTranspose (cover n a c)
    rwa [conjTranspose_mul, show (front n a c)ᴴ = front n a c from mask_adj ..,
      show (back n a c)ᴴ = back n a c from mask_adj ..,
      show (full n a)ᴴ = full n a from mask_adj ..] at hp
  have ht : flipSites a (fun _ => true) A = flipPrefix a c (flipSites a (fun i => decide (c ≤ i)) A) := by
    change full n a * A * full n a = front n a c * (back n a c * A * back n a c) * front n a c
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cover, Matrix.mul_assoc _ (back n a c), he]
  rw [ht, ← flip_sub, flip_size, ← size_neg, neg_sub, flip_error]
  rfl

theorem flip_odd {b : Axis} (hab : b ≠ a) (hi : i < n) (c : ℕ) (t : ℝ) :
    size (flipPrefix a c (flow (generator n) t (spin n b i)) - -flow (generator n) t (spin n b i)) =
    size (bracket (back n a c) (flow (generator n) t (spin n b i))) := by
  have he := back_error a (flow (generator n) t (spin n b i)) c
  rw [full_flow, full_spin a b hi, ite_eq_right hab, flow, flow, mul_neg, neg_mul] at he
  exact he

theorem flip_current (c : ℕ) (hi : i+1 < n) (t : ℝ) :
    size (flipPrefix a c (flow (generator n) t (current n a i)) - flow (generator n) t (current n a i)) =
    size (bracket (back n a c) (flow (generator n) t (current n a i))) := by
  have he := back_error a (flow (generator n) t (current n a i)) c
  have hs : a.succ ≠ a := by cases a <;> decide
  have hp : a.pred ≠ a := by cases a <;> decide
  rw [full_flow, current, flip_sub, flip_mul, flip_mul, full_spin a _ hi,
    full_spin a _ hi, full_spin a _ (by omega : i < n), full_spin a _ (by omega : i < n),
    ite_eq_right hs, ite_eq_right hp, ite_eq_right hp, ite_eq_right hs, neg_mul_neg, neg_mul_neg] at he
  exact he

end TruthMines.SpinTransport
