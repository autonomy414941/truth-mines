module

public import TruthMines.Results.SubWeyl.Window
public import TruthMines.Results.SubWeyl.Statement.Exponents

/-!
# Exponent pairs

The frequency exponent is positive in every application, but the volume
can exceed the frequency after a difference. This is built into the
quantifiers, even for the dual step.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

namespace Pair

def root : Pair := ⟨1/2,1/2⟩

structure Good (w : Pair) : Prop where
  k₀ : 0 ≤ w.k
  k₁ : w.k ≤ 1/2
  l₀ : 1/2 ≤ w.l
  l₁ : w.l ≤ 1

def cost (w : Pair) (m t : ℝ) := w.k*t + (w.l-w.k)*m

theorem good_easy : easy.Good := by constructor <;> norm_num [easy]

theorem Good.dual {w : Pair} (h : w.Good) : w.B.Good := by
  obtain ⟨_,_,_,_⟩ := h
  constructor <;> simp only [B] <;> linarith

theorem Good.diff {w : Pair} (h : w.Good) : w.A.Good := by
  obtain ⟨hk,_,_,_⟩ := h
  have hp : 0 < 2*(1+w.k) := by positivity
  constructor <;> simp only [A] <;> apply_rules [div_nonneg, div_le_iff₀ hp |>.mpr,
    le_div_iff₀ hp |>.mpr] <;> linarith

theorem dual_cost (w : Pair) (m t : ℝ) :
    w.B.cost m t = m-t/2+w.cost (t-m) t := by unfold cost B; ring

/-- Exponent of the total frequency loss forced by the shift box. -/
def drop (w : Pair) (m t : ℝ) := w.cost m t / (1+w.k)

theorem diff_cost (w : Pair) (m t : ℝ) (h : w.Good) :
    w.A.cost m t = (m+w.drop m t)/2 := by
  have hk := h.k₀
  simp only [A, cost, drop]
  field_simp
  ring

theorem diff_large {w : Pair} (h : w.Good) {m t : ℝ} (hm : (1+w.l)*m ≥ t) :
    t/2 ≤ w.A.cost m t := by
  have hk := h.k₀
  have he : t-m ≤ w.drop m t := by
    rw [drop,cost,le_div_iff₀ (by positivity)]
    linarith
  rw [diff_cost _ _ _ h]
  linarith

theorem drop_pos {w : Pair} (h : w.Good) {m t : ℝ} (hm : 0 < m) (ht : m < t) :
    0 < w.drop m t := by
  have hk := h.k₀
  unfold drop cost
  exact div_pos (by nlinarith [h.l₀, mul_nonneg hk (sub_nonneg.mpr ht.le)]) (by positivity)

theorem drop_child {w : Pair} (h : w.Good) {m t u : ℝ} (hu : u ≤ t-w.drop m t) :
    w.cost m u ≤ w.drop m t := by
  have hk := h.k₀
  have he : w.drop m t * (1+w.k) = w.cost m t :=
    div_mul_cancel₀ _ (by positivity)
  unfold cost at he ⊢
  nlinarith [mul_le_mul_of_nonneg_left hu hk]

end Pair

/-- Local conditions concern a single real variable only. -/
abbrev Test := ℝ → Window → Prop

def Mild (L : Scale) (U : Test) := ∀ ⦃u f⦄, U u f → Tame L f

def Difference (L : Scale) (U V : Test) :=
  ∀ ⦃u f⦄, U u f → 0 ≤ u → ∀ (h : ℕ → ℝ) (s : ℝ),
    L.Size (fun i => |h i|) (-s) → 0 ≤ s → (0 < u → 0 < s) →
      V (max 0 (u-s)) (delta f h)

def Estimate (L : Scale) (A : Angle) (U : Test) (w : Pair) :=
  ∀ ⦃u v f g B m⦄, U u f → U v g → 0 ≤ u → 0 ≤ v → 0 < u+v →
    L.Size (volume B) m → 0 ≤ m →
      L.Upper (fun n => ‖total A B f g n‖) (w.cost m (u+v))

theorem easy_estimate {L : Scale} {A : Angle} {U : Test} (h : Mild L U) :
    Estimate L A U Pair.easy := by
  intro u v f g B m hf hg _ _ _ hb hm
  simpa only [Pair.cost,Pair.easy, zero_mul,sub_zero,one_mul,zero_add,max_eq_left hm] using
    trivial_bound A hb (h hf) (h hg)

end TruthMines.Results.SubWeyl
