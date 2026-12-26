module

public import Holsm.QuadLaw

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

open Classical in
def mark (s : Source) (J : ℝ) (i : s.G) : ℝ := if i ∈ s.edge J then 1 else 0

lemma mark_nonneg (s : Source) (J : ℝ) (i : s.G) : 0 ≤ mark s J i := by
  unfold mark; split <;> norm_num

lemma mark_sum (s : Source) (J : ℝ) :
    ∑ i, mark s J i = ((s.edge J).card:ℝ) := by
  classical
  simp [mark]

omit [Fintype ι] in
lemma dipole_small (hg : Grid s.d J) (ha : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) :
    size s J (dipole s.d ρ v) (magnitude J) := by
  refine (dipole_size hg ha hv).mono ?_
  unfold magnitude slopeCost
  linarith [hg.jpos,sq_nonneg J]

omit [Fintype ι] in
lemma quadratic.compare (hg : Grid s.d J) (ha : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ)
    (hδ : δ ≤ t^2) (i j : s.G)
    {F : Coeff s.G ι → Op s.E} (h : quadratic F) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ a, size s J a (magnitude J) → ‖F a‖ ≤ D)
    (h₄ : F 0 = 0)
    (he : i ∉ s.edge J → j ∉ s.edge J → ∀ a, F (a + fringe s J ι) = F a) :
    ‖F (exactShift s J ρ (t • v) p) - (t:ℂ)^2 • F (dipole s.d ρ v)‖ ≤
      4*D*(t^3 + mark s J i + mark s J j) := by
  obtain ⟨z,hz,hc⟩ := expansion hg ha hv ht ht' hp hδ
  let d := dipole s.d ρ v
  let u := fringe s J ι
  let b := (t:ℂ) • z + d
  have hd : size s J d (4*J) := dipole_size hg ha hv
  have hj := hg.jpos
  have h₀ := ht.1
  have hb : size s J b (slopeCost J + 4*J) := by
    apply size.add _ hd
    intro i k hi a
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hc _ _ hi _)
  have hx : 4*J+1 ≤ slopeCost J := by unfold slopeCost; linarith [sq_nonneg J]
  have hf' (c : Coeff s.G ι) {L : ℝ} (hs : size s J c L) (hl : L ≤ 2*slopeCost J) :
      ‖F c‖ ≤ D := hf _ (hs.mono hl)
  have hu : size s J u 1 := size.fringe_bound s J ι
  have h₁ : ‖F b - F d‖ ≤ t*(4*D) :=
    (h.remainder ht (hf' _ hc (by linarith)) (hf' _ hd (by linarith))
      (hf' _ (hc.add hd) (by linarith))).2
  have h₂ : ‖F ((t:ℂ) • b + u) - (t:ℂ)^2 • F b‖ ≤ 4*D*(mark s J i + mark s J j) := by
    have hh := (h.remainder ht (hf' _ hb (by linarith)) (hf' _ hu (by linarith))
      (hf' _ (hb.add hu) (by linarith))).1
    by_cases hi : i ∈ s.edge J
    · rw [show mark s J i = 1 by simp [mark,hi]]
      exact hh.trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (mark_nonneg ..)))
    by_cases hj : j ∈ s.edge J
    · simpa [mark,hi,hj] using hh
    have h₃ : F ((t:ℂ) • b + u) = (t:ℂ)^2 • F b := by
      rw [he hi hj]
      have hh' := h b 0 t
      simpa [h₄] using hh'
    rw [h₃,sub_self,norm_zero]
    simp [mark,hi,hj]
  rw [exactShift,hz]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((t:ℂ)^2 • F b) _).trans
    ((add_le_add h₂ ?_).trans_eq (show 4*D*(mark s J i+mark s J j)+t^2*(t*(4*D)) =
      4*D*(t^3+mark s J i+mark s J j) by ring))
  rw [← smul_sub,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h₀.le]
  exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)

end Ward

end Holsm
