module

public import TruthMines.AreaLawLocalDimension.FlatEntropy
public import TruthMines.AreaLawLocalDimension.Kernel
public import TruthMines.AreaLawLocalDimension.Sites

/-!
# The entropy of the ground state at the middle cut

The mismatch is the difference of a matrix computed on the left half and a matrix computed on the
right half, and where it vanishes the cubic phase is a sum of two phases of the same kind.  Every
value of either matrix occurs equally often, so the Schmidt spectrum is flat on `q ^ (n ^ 2)`
values.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TruthMines.AreaLawLocalDimension

open Core.InformationTheory.Quantum
open Core.OperatorTheory.ManyBody.LiebRobinson

/-- The entanglement entropy of a unit vector between the sites in `X` and the other sites. -/
noncomputable def entanglementEntropy {m : ℕ} {d : Fin m → ℕ} (X : Finset (Fin m))
    {Ω : SpinWord d → ℂ} (h : ∑ x, ‖Ω x‖ ^ 2 = 1) : ℝ :=
  (DensityMatrix.pureVec (ψ := fun p => Ω ((splitSpinSites d X).symm p))
    ((Equiv.sum_comp (splitSpinSites d X).symm fun x => ‖Ω x‖ ^ 2).trans h)).marginalLeft
    |>.vonNeumannEntropy

/-- The first `k` sites of a chain. -/
def firstSites (m k : ℕ) : Finset (Fin m) := Finset.univ.filter fun t => t.val < k

theorem mem_firstSites {m k : ℕ} {t : Fin m} : t ∈ firstSites m k ↔ t.val < k := by
  simp [firstSites]

section Extend

variable {ι : Type*} {d : ι → ℕ} {C : Type*} (e : C ≃ SpinWord d) (p : ι → Prop) [DecidablePred p]
  (c₀ : C)

/-- The configuration with prescribed values at the sites of `p` and reference values elsewhere. -/
def extend (u : (i : {i // p i}) → Fin (d i.1)) : C :=
  e.symm fun i => if h : p i then u ⟨i, h⟩ else e c₀ i

theorem extend_of {i : ι} (h : p i) (u : (i : {i // p i}) → Fin (d i.1)) :
    e (extend e p c₀ u) i = u ⟨i, h⟩ := by
  rw [extend, Equiv.apply_symm_apply, dite_eq_left h]

theorem extend_of_not {i : ι} (h : ¬ p i) (u : (i : {i // p i}) → Fin (d i.1)) :
    e (extend e p c₀ u) i = e c₀ i := by
  rw [extend, Equiv.apply_symm_apply, dite_eq_right h]

theorem card_extend_fiber [Fintype ((i : {i // p i}) → Fin (d i.1))] {G : Type*} [AddCommGroup G] [DecidableEq G] (F : C → G)
    (S : G → C → C) (hF : ∀ k c, F (S k c) = F c + k) (hS : ∀ k c, S (-k) (S k c) = c)
    (hloc : ∀ k c i, ¬ p i → e (S k c) i = e c i) (k : G) :
    (Finset.univ.filter fun u => F (extend e p c₀ u) = k).card =
      (Finset.univ.filter fun u => F (extend e p c₀ u) = 0).card := by
  have hext : ∀ k u, extend e p c₀ (fun i => e (S k (extend e p c₀ u)) i.1) =
      S k (extend e p c₀ u) := by
    intro k u
    apply e.injective
    funext i
    by_cases h : p i
    · rw [extend_of e p c₀ h]
    · rw [extend_of_not e p c₀ h, hloc _ _ _ h, extend_of_not e p c₀ h]
  refine card_fiber_eq (fun u => F (extend e p c₀ u)) (fun k u i => e (S k (extend e p c₀ u)) i.1)
    (fun k u => ?_) (fun k u => ?_) k
  · simp only [hext, hF]
  · funext i
    simp only [hext, hS]
    exact extend_of e p c₀ i.2 u

end Extend

namespace Arr

variable {q n : ℕ}

/-- The part of the mismatch computed on the left half. -/
def leftPart (r : Arr q n) : Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of fun a b => r.I a b - ∑ t : Fin (2 * n), if t.val < n then r.U a t * r.Y t b else 0

/-- The part of the mismatch computed on the right half. -/
def rightPart (r : Arr q n) : Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of fun a b => r.J a b + ∑ t : Fin (2 * n), if t.val < n then 0 else r.U a t * r.Y t b

/-- The part of the phase computed on the left half. -/
def leftPhase (r : Arr q n) : ZMod q := ∑ a, ∑ b, ∑ t : Fin (2 * n), if t.val < n then
  r.V a t * r.Y t b * (r.I a b - psum (fun x => r.U a x * r.Y x b) t) else 0

/-- The part of the phase computed on the right half. -/
def rightPhase (r : Arr q n) : ZMod q := ∑ a, ∑ b, ∑ t : Fin (2 * n), if t.val < n then 0 else
  r.V a t * r.Y t b * (r.J a b + ∑ x, if x ≤ t then 0 else r.U a x * r.Y x b)

theorem defect_eq (r : Arr q n) : r.defect = r.leftPart - r.rightPart := by
  ext a b
  have h : ∑ t, r.U a t * r.Y t b = (∑ t : Fin (2 * n), if t.val < n then r.U a t * r.Y t b else 0) +
      ∑ t : Fin (2 * n), if t.val < n then 0 else r.U a t * r.Y t b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [defect, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, leftPart,
    rightPart, Matrix.of_apply, Matrix.of_apply, h]
  ring

theorem gauge_eq {r : Arr q n} (h : r.defect = 0) : r.gauge = r.leftPhase + r.rightPhase := by
  simp only [gauge, leftPhase, rightPhase, cub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun t _ => ?_
  have h1 : r.I a b = r.J a b + ∑ x, r.U a x * r.Y x b := by
    have := congrFun (congrFun h a) b
    rw [defect, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      sub_sub, sub_eq_zero] at this
    exact this
  have h2 : ∑ x, r.U a x * r.Y x b = psum (fun x => r.U a x * r.Y x b) t +
      ∑ x, if x ≤ t then 0 else r.U a x * r.Y x b := by
    rw [psum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  split_ifs with ht
  · rw [add_zero]
  · rw [zero_add, h1, h2]
    ring

theorem left_congr {r r' : Arr q n} (h : ∀ t : Fin (2 * n), t.val < n → siteData t r = siteData t r') :
    r.leftPart = r'.leftPart ∧ r.leftPhase = r'.leftPhase := by
  have h' := fun t ht => siteData_eq_iff.mp (h t ht)
  have hI : ∀ a b, r.I a b = r'.I a b := fun a b => (h' (lft a) a.2).2.2.2.1 a rfl b
  constructor
  · ext a b
    simp only [leftPart, Matrix.of_apply, hI]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [(h' t ht).1, (h' t ht).2.2.1]
    · rfl
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · have hp : psum (fun x => r.U a x * r.Y x b) t = psum (fun x => r'.U a x * r'.Y x b) t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · have hx' : x.val < n := lt_of_le_of_lt hx ht
          exact congrArg₂ (· * ·) ((h' x hx').1 a) ((h' x hx').2.2.1 b)
        · rfl
      rw [(h' t ht).2.1, (h' t ht).2.2.1, hI, hp]
    · rfl

theorem right_congr {r r' : Arr q n}
    (h : ∀ t : Fin (2 * n), ¬ t.val < n → siteData t r = siteData t r') :
    r.rightPart = r'.rightPart ∧ r.rightPhase = r'.rightPhase := by
  have h' := fun t ht => siteData_eq_iff.mp (h t ht)
  have hJ : ∀ a b, r.J a b = r'.J a b := fun a b =>
    (h' (rgt b) (by simp [rgt])).2.2.2.2 b rfl a
  constructor
  · ext a b
    simp only [rightPart, Matrix.of_apply, hJ]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · rw [(h' t ht).1, (h' t ht).2.2.1]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · have hp : (∑ x, if x ≤ t then 0 else r.U a x * r.Y x b) =
          ∑ x, if x ≤ t then 0 else r'.U a x * r'.Y x b := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rfl
        · have hx' : ¬ x.val < n := fun h1 => hx (by rw [Fin.le_def]; omega)
          rw [(h' x hx').1, (h' x hx').2.2.1]
      rw [(h' t ht).2.1, (h' t ht).2.2.1, hJ, hp]

end Arr

variable {q n : ℕ}

/-- Translate the left terminal. -/
def shiftI (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) : Conf q n :=
  ⟨⟨c.1.U, c.1.V, c.1.Y, c.1.I + K, c.1.J⟩, c.2.U, c.2.V, c.2.Y⟩

/-- Translate the right terminal. -/
def shiftJ (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) : Conf q n :=
  ⟨⟨c.1.U, c.1.V, c.1.Y, c.1.I, c.1.J + K⟩, c.2.U, c.2.V, c.2.Y⟩

theorem shiftI_neg (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    shiftI (-K) (shiftI K c) = c :=
  Subtype.ext (Arr.ext rfl rfl rfl (add_neg_cancel_right _ _) rfl)

theorem shiftJ_neg (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    shiftJ (-K) (shiftJ K c) = c :=
  Subtype.ext (Arr.ext rfl rfl rfl rfl (add_neg_cancel_right _ _))

theorem leftPart_shiftI (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    (shiftI K c).1.leftPart = c.1.leftPart + K := by
  ext a b
  simp only [shiftI, Arr.leftPart, Matrix.of_apply, Matrix.add_apply]
  ring

theorem rightPart_shiftJ (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    (shiftJ K c).1.rightPart = c.1.rightPart + K := by
  ext a b
  simp only [shiftJ, Arr.rightPart, Matrix.of_apply, Matrix.add_apply]
  ring

variable [NeZero q]

theorem word_shiftI (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) (t : Fin (2 * n))
    (ht : ¬ t.val < n) : word (shiftI K c) t = word c t :=
  word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun a ha => absurd (ha ▸ a.2 : t.val < n) ht, fun _ _ _ => rfl⟩)

theorem word_shiftJ (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) (t : Fin (2 * n))
    (ht : t.val < n) : word (shiftJ K c) t = word c t :=
  word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun b hb => absurd ht (by rw [hb]; simp [rgt])⟩)

/-- **Entropy at the middle cut.**  Every normalized multiple of the ground vector has
entanglement entropy `n ^ 2 log q` between the two halves of the chain. -/
theorem entropy_ground {Ω : SpinWord (dims q n) → ℂ} (hΩ : ∑ x, ‖Ω x‖ ^ 2 = 1) {z : ℂ}
    (h : ∀ x, Ω x = z * ground phase (word.symm x)) :
    entanglementEntropy (firstSites (2 * n) n) hΩ = (n : ℝ) ^ 2 * Real.log q := by
  classical
  set X := firstSites (2 * n) n with hX
  have hmem : ∀ {t : Fin (2 * n)}, t ∈ X ↔ t.val < n := fun {t} => mem_firstSites
  let c₀ : Conf q n := ⟨⟨0, 0, 0, 0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  let cl : WordOn (dims q n) X → Conf q n := extend word (fun i => i ∈ X) c₀
  let cr : WordOff (dims q n) X → Conf q n := extend word (fun i => i ∉ X) c₀
  have hchar : ∀ x : ZMod q, ‖ZMod.stdAddChar x‖ = 1 := fun x => AddChar.norm_apply _ x
  have key := entropy_flat (K := Matrix (Fin n) (Fin n) (ZMod q))
    ((Equiv.sum_comp (splitSpinSites (dims q n) X).symm fun x => ‖Ω x‖ ^ 2).trans hΩ)
    (fun u => (cl u).1.leftPart) (fun v => (cr v).1.rightPart)
    (fun u => ZMod.stdAddChar (-(cl u).1.leftPhase))
    (fun v => ZMod.stdAddChar (-(cr v).1.rightPhase)) z (fun _ => hchar _) (fun _ => hchar _)
    (fun u v => ?_) _ _
    (card_extend_fiber word (fun i => i ∈ X) c₀ (fun c => c.1.leftPart) shiftI leftPart_shiftI
      shiftI_neg fun K c i hi => word_shiftI K c i fun h' => hi (hmem.mpr h'))
    (card_extend_fiber word (fun i => i ∉ X) c₀ (fun c => c.1.rightPart) shiftJ rightPart_shiftJ
      shiftJ_neg fun K c i hi => word_shiftJ K c i (hmem.mp (not_not.mp hi)))
  · rw [entanglementEntropy, key]
    have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod q)) = q ^ (n ^ 2) := by
      rw [← Fintype.card_congr (Matrix.of : (Fin n → Fin n → ZMod q) ≃ _), Fintype.card_fun,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, sq]
    rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  · set c := word.symm ((splitSpinSites (dims q n) X).symm (u, v)) with hc
    have hl : ∀ t : Fin (2 * n), t.val < n → siteData t c.1 = siteData t (cl u).1 := by
      intro t ht
      refine word_eq_iff.mp ?_
      rw [hc, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (extend_of word (fun i => i ∈ X) c₀ (hmem.mpr ht) u).symm
      exact congrFun (congrArg Prod.fst ((splitSpinSites (dims q n) X).apply_symm_apply (u, v)))
        ⟨t, hmem.mpr ht⟩
    have hr : ∀ t : Fin (2 * n), ¬ t.val < n → siteData t c.1 = siteData t (cr v).1 := by
      intro t ht
      have ht' : t ∉ X := fun h' => ht (hmem.mp h')
      refine word_eq_iff.mp ?_
      rw [hc, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (extend_of word (fun i => i ∉ X) c₀ ht' v).symm
      exact congrFun (congrArg Prod.snd ((splitSpinSites (dims q n) X).apply_symm_apply (u, v)))
        ⟨t, ht'⟩
    have h1 := Arr.left_congr hl
    have h2 := Arr.right_congr hr
    rw [h, ← hc, ground_apply, ← h1.1, ← h2.1, ← h1.2, ← h2.2]
    have h3 : c.1.defect = 0 ↔ c.1.leftPart = c.1.rightPart := by rw [Arr.defect_eq, sub_eq_zero]
    by_cases hE : c.1.defect = 0
    · rw [ite_eq_left hE, ite_eq_left (h3.mp hE), phase, Arr.gauge_eq hE, neg_add,
        AddChar.map_add_eq_mul, mul_assoc]
    · rw [ite_eq_right hE, ite_eq_right fun h' => hE (h3.mpr h'), mul_zero]

end TruthMines.AreaLawLocalDimension
