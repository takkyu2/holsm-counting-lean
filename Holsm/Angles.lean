module

public import Holsm.Fraction

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {J K L R : ℝ} {p : AddChar G ℂ} {x : Plane} {f : G → ℝ}

lemma turn_phase (t : ℝ) : turn (t/(2*Real.pi)) = phase t 1 := by
  rw [turn,phase,mul_div_cancel₀ _ (by positivity),mul_one]

omit [Fintype G] in
lemma matchesAt.turnLift (hp : matchesAt d p x) :
    ∃ f : G → ℝ, TurnLift p f := by
  refine ⟨fun i => Int.fract (pairing x (d i)/(2*Real.pi)),
    fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,fun i => ?_⟩
  rw [turn_fract,turn_phase,hp]

lemma scalar_turn {a r : ℝ} (hu : |a| ≤ r) :
    |a/(2*Real.pi)| ≤ r := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hu

lemma TurnLift.small (h : TurnLift p f) (hg : Grid d J) (hp : matchesAt d p x)
    (hs : ‖x‖ ≤ 1/32) (hx : x ≠ 0) : ∃ z, f z ∈ Ioc (0:ℝ) (1/32) := by
  obtain ⟨i,hi,hb⟩ : ∃ i, pairing x (d i) ≠ 0 ∧ |pairing x (d i)| ≤ 1/32 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hs
    by_cases h₁ : x.1 = 0
    · obtain ⟨i,hi⟩ := hg.north
      have h₂ : x.2 ≠ 0 := fun hh => hx (Prod.ext h₁ hh)
      exact ⟨i,by simpa [hi,pairing] using h₂,by simpa [hi,pairing] using hs.2⟩
    · obtain ⟨i,hi⟩ := hg.east
      exact ⟨i,by simpa [hi,pairing,axis] using h₁,by simpa [hi,pairing,axis] using hs.1⟩
  let a := pairing x (d i)/(2*Real.pi)
  have ha : |a| ∈ Ioc (0:ℝ) (1/32) :=
    ⟨abs_pos.mpr (div_ne_zero hi (by positivity)),scalar_turn hb⟩
  have hv : turn (f i) = turn a := by rw [← h.value,turn_phase,hp]
  obtain ⟨z,hz⟩ : ∃ z, turn (f z) = turn |a| := by
    rcases le_total 0 a with hl|hl
    · exact ⟨i,by rw [abs_of_nonneg hl,hv]⟩
    · exact ⟨-i,by rw [abs_of_nonpos hl,turn_neg,← hv,← h.value,← h.value,
                        p.map_neg_eq_conj]⟩
  have he := turn_unique (h.unit z) (show |a| ∈ Ico (0:ℝ) 1 from
    ⟨ha.1.le,ha.2.trans_lt (by norm_num)⟩) hz
  exact ⟨z,he.symm ▸ ha⟩

lemma TurnLift.words (h : TurnLift p f) (hg : Grid d J) (hp : matchesAt d p x)
    (hs : ‖x‖ ≤ 1/32) (i : G) :
    ∃ w : List G, w.sum = i ∧ w.length ≤ Fintype.card G ∧ ∀ j ∈ w, f j ≤ 1/32 := by
  by_cases he : x = 0
  · have hz : f i = 0 := by
      apply turn_unique (h.unit _) (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,one_pos⟩)
      rw [← h.value,hp,turn_zero,he]; simp [pairing,phase]
    exact ⟨[i],by simp,show 1 ≤ Fintype.card G from Fintype.card_pos,by simp [hz]⟩
  obtain ⟨z,hz⟩ := h.small hg hp hs he
  exact h.word hz i

lemma turn_near {u v a : ℝ} (hL : 0 < L) (ha : L*|a| ≤ K)
    (he : turn u = turn (a+v)) : Near L K (L*u) (L*v) := by
  obtain ⟨n,hn⟩ := turn_eq.mp he
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self a) hL.le
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs a) hL.le
  have h3 := congrArg (L*·) hn
  rcases lt_trichotomy n 0 with h|h|h
  · have hi : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact Or.inr (Or.inl (by linarith [mul_le_mul_of_nonneg_left hi hL.le]))
  · left
    rw [abs_le]
    rw [h,Int.cast_zero] at h3
    constructor <;> linarith
  · have hi : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact Or.inr (Or.inr (by linarith [mul_le_mul_of_nonneg_left hi hL.le]))

omit [Fintype G] in
lemma TurnLift.near (h : TurnLift p f) (hp : matchesAt d p x)
    (hL : 0 < L) (hs : L*‖x‖ ≤ R) {i j : G} (hd : sep d i j ≤ J) :
    Near L (2*R*J) (L*f i) (L*f j) := by
  have hr := (mul_nonneg hL.le (norm_nonneg x)).trans hs
  apply turn_near (a:=pairing x (d (i-j))/(2*Real.pi)) hL
  · refine (mul_le_mul_of_nonneg_left (scalar_turn (pair_le ..)) hL.le).trans ?_
    have he := mul_le_mul hs hd (sep_nn ..) hr
    unfold sep at he
    linarith
  rw [turn_add,← h.value,← h.value,turn_phase,← hp,← p.map_add_eq_mul,sub_add_cancel]

end Holsm
