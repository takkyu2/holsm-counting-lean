module

public import Holsm.Orbit
public import Holsm.Lattice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Phase in units of one complete turn. -/
def turn (u : ℝ) := Complex.exp (((2*Real.pi*u:ℝ):ℂ)*Complex.I)

lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_add (u v : ℝ) : turn (u+v) = turn u*turn v := by
  simp only [turn,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma turn_neg (u : ℝ) : turn (-u) = conj (turn u) := by
  simp only [turn,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,neg_mul]

lemma turn_nat (u : ℝ) (m : ℕ) : turn (m*u) = (turn u)^m := by
  rw [turn,turn,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma turn_eq {u v : ℝ} : turn u = turn v ↔ ∃ n : ℤ, u = v + n := by
  rw [turn,turn,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  have hp : ((2*Real.pi:ℝ):ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  rw [← Complex.ofReal_inj]
  push_cast
  constructor
  · intro hh
    apply mul_right_cancel₀ hp
    push_cast
    linear_combination hh
  · intro hh
    rw [hh]
    ring

lemma turn_fract (x : ℝ) : turn (Int.fract x) = turn x :=
  turn_eq.mpr ⟨-⌊x⌋,by rw [← Int.self_sub_floor,Int.cast_neg,sub_eq_add_neg]⟩

lemma turn_unique {u v : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (he : turn u = turn v) : u = v := by
  obtain ⟨n,hn⟩ := turn_eq.mp he
  have hn' : (-1:ℝ) < n ∧ (n:ℝ) < 1 := by
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have hi : (-1:ℤ) < n ∧ n < 1 := by exact_mod_cast hn'
  have : n = 0 := by omega
  simpa [this] using hn

variable {G : Type} [AddCommGroup G] [Fintype G]

structure TurnLift (p : AddChar G ℂ) (f : G → ℝ) : Prop where
  unit : ∀ x, f x ∈ Ico (0:ℝ) 1
  value : ∀ x, p x = turn (f x)

variable {p : AddChar G ℂ} {f : G → ℝ}

omit [Fintype G] in
lemma TurnLift.wrap (h : TurnLift p f) (i j : G) :
    f (i+j) = f i + f j ∨ f (i+j) = f i + f j - 1 := by
  have ht : turn (f (i+j)) = turn (f i + f j) := by
    rw [turn_add,← h.value,← h.value,← h.value,p.map_add_eq_mul]
  obtain ⟨n,hn⟩ := turn_eq.mp ht
  have hn' : (-2:ℝ) < n ∧ (n:ℝ) < 1 := by
    obtain ⟨a,b⟩ := h.unit i
    obtain ⟨c,d⟩ := h.unit j
    obtain ⟨e,g⟩ := h.unit (i+j)
    constructor <;> linarith
  have hi : (-2:ℤ) < n ∧ n < 1 := by exact_mod_cast hn'
  rcases (show n = 0 ∨ n = -1 by omega) with h0|h0
  · left; simpa [h0] using hn
  · right; simpa [h0,sub_eq_add_neg] using hn

lemma TurnLift.quantum (h : TurnLift p f) {z : G} (hz : 0 < f z) :
    1 ≤ (Fintype.card G : ℝ)*f z := by
  have hh : turn ((Fintype.card G : ℝ)*f z) = turn 0 := by
    rw [turn_nat,← h.value,← p.map_nsmul_eq_pow,card_nsmul_eq_zero,p.map_zero_eq_one,
      turn_zero]
  obtain ⟨n,hn⟩ := turn_eq.mp hh
  rw [zero_add] at hn
  have hc : 0 < (Fintype.card G:ℝ) := vol_pos _
  have hp : (0:ℝ) < n := hn ▸ mul_pos hc hz
  have hi : 0 < n := by exact_mod_cast hp
  rw [hn]
  exact_mod_cast (show 1 ≤ n by omega)

lemma TurnLift.word (h : TurnLift p f) {z : G} (hz : f z ∈ Ioc (0:ℝ) (1/32)) (i : G) :
    ∃ w : List G, w.sum = i ∧ w.length ≤ Fintype.card G ∧ ∀ j ∈ w, f j ≤ 1/32 := by
  let m := ⌊f i/f z⌋₊
  have hp := hz.1
  have hi := h.unit i
  have hm : m < Fintype.card G :=
    (Nat.floor_lt (div_nonneg hi.1 hp.le)).mpr ((div_lt_iff₀ hp).mpr
      (hi.2.trans_le (h.quantum hp)))
  have hl : (m:ℝ)*f z ≤ f i := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hi.1 hp.le))
  have hu : f i < ((m:ℝ)+1)*f z := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  let y := i-m • z
  have h1 : f y = f i - m*f z := by
    apply turn_unique (h.unit y)
    · exact ⟨sub_nonneg.mpr hl,by linarith [hz.2]⟩
    rw [← h.value,sub_eq_add_neg,turn_add,turn_neg,turn_nat,← h.value,← h.value,
      ← p.map_nsmul_eq_pow,← p.map_neg_eq_conj,← p.map_add_eq_mul]
    simp only [y,sub_eq_add_neg]
  refine ⟨y :: List.replicate m z,by simp [y],by simpa using hm,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · linarith [hz.2]
  rw [(List.mem_replicate.mp hj).2]
  exact hz.2

end Holsm
