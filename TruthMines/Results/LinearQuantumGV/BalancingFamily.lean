module
public import TruthMines.Results.LinearQuantumGV.BalancingModel

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset Matrix

def HasCommonSupport {n : ℕ} (x y : Word n) : Prop := ∃ i, x i=1 ∧ y i=1

theorem commonSupport_of_balance {n : ℕ} (hn : 0<n) (x y : Word n)
    (hx : StrictBalanced x) (hy : StrictBalanced y)
    (hxy : x=y ∨ StrictBalanced (x+y)) : HasCommonSupport x y := by
  classical
  by_contra! h
  have hadd : hammingNorm (x+y)=hammingNorm x+hammingNorm y := by
    simp only [hammingNorm_sum_indicator,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases bit_cases (x i) with hx0|hx1 <;> rcases bit_cases (y i) with hy0|hy1
    · simp [Pi.add_apply,hx0,hy0]
    · simp [Pi.add_apply,hx0,hy1]
    · simp [Pi.add_apply,hx1,hy0]
    · exact (h ⟨i,hx1,hy1⟩).elim
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rcases hxy with he|hb
  · subst y
    have h0 : x=0 := by
      funext i
      rcases bit_cases (x i) with h0|h1
      · exact h0
      · exact (h ⟨i,h1,h1⟩).elim
    exact StrictBalanced.ne_zero hn hx h0
  · have hh : (hammingNorm (x+y):ℝ)=(hammingNorm x:ℝ)+hammingNorm y := by exact_mod_cast hadd
    linarith [hx.1,hy.1,hb.2]

theorem BalancingModel.pair_failure {k l : ℕ} (A : BalancingModel k l)
    (x y : Word (k+l)) (hx : x≠0) (hy : y≠0) :
    fraction (fun p : A.Seed => ¬HasCommonSupport ((A.circuit p).eval x) ((A.circuit p).eval y)) ≤
      12*(1/2:ℝ)^((k:ℝ)/120) := by
  classical
  let T : Finset (Word (k+l)) := {x,y,x+y}
  let Bad (z : Word (k+l)) (p : A.Seed) : Prop := z≠0 ∧ ¬StrictBalanced (A.firstHalf p z)
  have hcard : T.card≤3 := by
    dsimp [T]
    exact (Finset.card_insert_le _ _).trans (by
      have h := Finset.card_insert_le y ({x+y}:Finset (Word (k+l)))
      simp at h; omega)
  have he (p : A.Seed) (hp : ¬HasCommonSupport ((A.circuit p).eval x) ((A.circuit p).eval y)) :
      ∃ z∈T,Bad z p := by
    by_contra! hh
    have hx' : StrictBalanced (A.firstHalf p x) := by
      by_contra hn
      exact hh x (by simp [T]) ⟨hx,hn⟩
    have hy' : StrictBalanced (A.firstHalf p y) := by
      by_contra hn
      exact hh y (by simp [T]) ⟨hy,hn⟩
    have hxy : A.firstHalf p x=A.firstHalf p y ∨
        StrictBalanced (A.firstHalf p x+A.firstHalf p y) := by
      by_cases h : x=y
      · exact Or.inl (congrArg (A.firstHalf p) h)
      · have hn : x+y≠0 := by
          intro he
          apply h
          have he' := congrArg (fun t => t+y) he
          simpa [word_add_add_cancel] using he'
        have hb : StrictBalanced (A.firstHalf p (x+y)) := by
          by_contra hh'
          exact hh (x+y) (by simp [T]) ⟨hn,hh'⟩
        right
        have hAdd : A.firstHalf p (x+y)=A.firstHalf p x+A.firstHalf p y := by
          funext i
          simp [BalancingModel.firstHalf,WireCircuit.eval_add,Function.comp_def,Pi.add_apply]
        rw [← hAdd]
        exact hb
    let hk := A.hk
    obtain ⟨i,hi,hj⟩ := commonSupport_of_balance (by omega : 0<k) _ _ hx' hy' hxy
    exact hp ⟨leftCol k l i,hi,hj⟩
  have hb (z : Word (k+l)) : fraction (Bad z)≤4*(1/2:ℝ)^((k:ℝ)/120) := by
    by_cases hz : z=0
    · exact (fraction_false (fun p : A.Seed=>fun h => h.1 hz)).trans_le (by positivity)
    · exact (fraction_mono (fun p : A.Seed => fun h : Bad z p=>h.2)).trans
        (A.firstHalf_failure z hz)
  calc
    _ ≤ fraction (fun p : A.Seed => ∃ z∈T,Bad z p) := fraction_mono he
    _ ≤ ∑ z∈T,fraction (Bad z) := fraction_union_le _ _
    _ ≤ ∑ _z∈T,4*(1/2:ℝ)^((k:ℝ)/120) := Finset.sum_le_sum fun z _ => hb z
    _ = (T.card:ℝ)*(4*(1/2:ℝ)^((k:ℝ)/120)) := by simp
    _ ≤ _ := by
      have hc : (T.card:ℝ)≤3 := by exact_mod_cast hcard
      nlinarith [show 0≤(1/2:ℝ)^((k:ℝ)/120) by positivity]

theorem pair_failure_rate (k : ℕ) (hk : 2000≤k) :
    12*(1/2:ℝ)^((k:ℝ)/120)≤(1/2:ℝ)^((k:ℝ)/240) := by
  have hk' : (2000:ℝ)≤k := by exact_mod_cast hk
  have hr : (1/2:ℝ)^((k:ℝ)/240)≤1/16 := by
    calc
      _ ≤ (1/2:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = _ := by norm_num
  rw [show (k:ℝ)/120=(k:ℝ)/240+(k:ℝ)/240 by ring,Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
  nlinarith [show 0≤(1/2:ℝ)^((k:ℝ)/240) by positivity]

def familyCount : ℕ := 2048

theorem BalancingModel.family_exists {k l : ℕ} (A : BalancingModel k l) :
    ∃ p : Fin familyCount→A.Seed,
      ∀ x y : Word (k+l), x≠0 → y≠0 →
        ∃ r : Fin familyCount,HasCommonSupport ((A.circuit (p r)).eval x) ((A.circuit (p r)).eval y) := by
  classical
  let Ω := Fin familyCount→A.Seed
  let Bad (x y : Word (k+l)) (p : Ω) : Prop :=
    x≠0 ∧ y≠0 ∧ ∀ r : Fin familyCount,
      ¬HasCommonSupport ((A.circuit (p r)).eval x) ((A.circuit (p r)).eval y)
  have hb (x y : Word (k+l)) :
      fraction (Bad x y)≤((1/2:ℝ)^((k:ℝ)/240))^familyCount := by
    by_cases hx : x=0
    · rw [fraction_false (fun p : Ω => fun h : Bad x y p=>h.1 hx)]; positivity
    by_cases hy : y=0
    · rw [fraction_false (fun p : Ω => fun h : Bad x y p=>h.2.1 hy)]; positivity
    have h : ∀ p : Ω, Bad x y p ↔ ∀ r : Fin familyCount,
        ¬HasCommonSupport ((A.circuit (p r)).eval x) ((A.circuit (p r)).eval y) := by
      intro p; simp [Bad,hx,hy]
    rw [fraction_congr h,fraction_pi_event (J:=Fin familyCount)
      (fun p : A.Seed => ¬HasCommonSupport ((A.circuit p).eval x) ((A.circuit p).eval y)),
      Fintype.card_fin]
    exact pow_le_pow_left₀ (fraction_nonneg _) ((A.pair_failure x y hx hy).trans
      (pair_failure_rate k A.hk)) _
  let E (p : Ω) := ∃ xy : Word (k+l)×Word (k+l),Bad xy.1 xy.2 p
  have hE : fraction E<1 := by
    calc
      _ ≤ ∑ xy : Word (k+l)×Word (k+l), fraction (Bad xy.1 xy.2) := by
        have he : ∀ p : Ω, E p ↔ ∃ xy∈(univ : Finset (Word (k+l)×Word (k+l))),Bad xy.1 xy.2 p := by
          intro p; simp [E]
        rw [fraction_congr he]
        exact fraction_union_le _ _
      _ ≤ ∑ _xy : Word (k+l)×Word (k+l), ((1/2:ℝ)^((k:ℝ)/240))^familyCount :=
        Finset.sum_le_sum (fun xy _ => hb xy.1 xy.2)
      _ = (2:ℝ)^(2*(k+l))*((1/2:ℝ)^((k:ℝ)/240))^familyCount := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
          Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
          two_mul,pow_add]
      _ < 1 := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast]
        nth_rw 1 [show (2:ℝ)=(1/2:ℝ)⁻¹ by norm_num]
        rw [Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num),
          ← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num : 0<(1/2:ℝ))]
        apply Real.rpow_lt_one (by norm_num) (by norm_num)
        have hk' : (2000:ℝ)≤k := by exact_mod_cast A.hk
        have hkl' : (l:ℝ)≤k+1 := by exact_mod_cast A.hlk
        unfold familyCount
        push_cast
        linarith
  obtain ⟨p,hp⟩ := fraction_exists_of_lt_one hE
  refine ⟨p,?_⟩
  intro x y hx hy
  by_contra! h
  exact hp ⟨(x,y),hx,hy,h⟩

structure BalancingFamily (n : ℕ) where
  circuits : Fin familyCount→WireCircuit (Fin n)
  common_support : ∀ x y : Word n, x≠0 → y≠0 →
    ∃ r : Fin familyCount,HasCommonSupport ((circuits r).eval x) ((circuits r).eval y)
  size_bound : ∀ r,(circuits r).size≤balancingGateConstant*n
  depth_bound : ∀ r,(circuits r).depth≤2*balancingDepthConstant*(Nat.log 2 n+1)

theorem balancingFamily_exists (n : ℕ) (hn : 4000≤n) : Nonempty (BalancingFamily n) := by
  let k := n/2
  let l := n-k
  have hk : 2000≤k := by dsimp [k]; omega
  have hkl : k≤l := by dsimp [k,l]; omega
  have hlk : l≤k+1 := by dsimp [k,l]; omega
  have h : k+l=n := by dsimp [k,l]; omega
  suffices Nonempty (BalancingFamily (k+l)) from h ▸ this
  let A := BalancingModel.make k l hk hkl hlk
  obtain ⟨p,hp⟩ := A.family_exists
  exact ⟨⟨fun r=>A.circuit (p r),hp,fun r=>A.circuit_size _,fun r=>A.circuit_depth _⟩⟩

end TruthMines.Results.LinearQuantumGV
