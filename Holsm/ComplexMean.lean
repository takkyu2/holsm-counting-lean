module

public import Holsm.Value
public import Holsm.MeanFamilies

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {A : G → Op E} {x : E} {D δ : ℝ} {F : ℝ → ℝ}
  {f : ℝ → ℂ} {r T C : ℝ}

lemma mean_signed_complex (h : IsSelfAdjoint H) (hr : 0 < r) (hy' : ∀ i, ‖star (A i) x‖ ≤ D)
    (hy : ∀ i, ‖A i x‖ ≤ D)
    (hu : ∀ i, ‖discrepancy h (fun z => (F z:ℂ)) r (A i) x‖ ≤ δ)
    (hv : ∀ i, ‖discrepancy h (fun z => (F (-z):ℂ)) r (star (A i)) x‖ ≤ δ)
    (hd : 0 ≤ D) (he : 0 ≤ δ) :
    ∑ p : AddChar G ℂ, |energy (signed h F r (four p A)) x - sample h F r (four p A) x| ≤
      vol G*(2*r*D*δ) := by
  let Z (A : G → Op E) (f : ℝ → ℝ) (p : AddChar G ℂ) :=
    ‖four p A x‖ * ‖discrepancy h (fun z => (f z:ℂ)) r (four p A) x‖
  have hh (A : G → Op E) (f : ℝ → ℝ) (p : AddChar G ℂ) :
      |(⟪four p A x,mult h (fun z => (f z:ℂ)) r (four p A) x⟫_ℂ).re -
        spect h (four p A x) (fun z => f (z/r))| ≤ Z A f p := by
    have hl := diag_energy h (fun t => (f (t/r):ℂ)) (four p A x)
    simp only [Complex.ofReal_re,energy] at hl
    rw [← hl]; exact inner_diff ..
  let L (z : ℝ) := F (-z)
  have he' (p : AddChar G ℂ) :
      |energy (signed h F r (four p A)) x - sample h F r (four p A) x| ≤
      r * (Z A F p + Z (fun i => star (A i)) L (-p)) := by
    rw [signed_element,sample,four_star]
    rw [← mul_sub,abs_mul,abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (hh A F p) (hh (fun i => star (A i)) L (-p)))
  have ht : ∑ p, Z (fun i => star (A i)) L (-p) ≤ vol G*(D*δ) :=
    (Equiv.sum_comp (Equiv.neg _) (Z (fun i => star (A i)) L)).le.trans (disc_cross h hy' hv hd he)
  have ht' : ∑ p, Z A F p ≤ vol G*(D*δ) := disc_cross h hy hu hd he
  refine (Finset.sum_le_sum (fun p _ => he' p)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add ht' ht) hr.le).trans_eq (by ring)

lemma short_discrepancy {J : ℝ} {Y : Op E} (hf : timeBound f T C 0) (h : PositiveH H)
    (hx : ‖x‖ ≤ 1) (ha : ‖Y‖ ≤ J) (hr : 0 < r) (_ht : 0 ≤ T) :
    ‖discrepancy h.1 f r Y x‖ ≤
      C*(J*Real.sqrt (2*(T/r)*energy H x)) := by
  have hj := (norm_nonneg _).trans ha
  have he := h.2 x
  have hu (t : ℝ) :
      ‖discrepancy h.1 (fun z => phase z t) r Y x‖ ≤ J*‖rot H (-(t/r)) x - x‖ := by
    rw [disc_osc,uiso (rot_mem h.1.star_eq _)]
    exact (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  refine (disc_time (M:=J*Real.sqrt (2*(T/r)*energy H x)) (N:=J*2) hf h.1 Y r x (by positivity) (by positivity) ?_ ?_).trans_eq
    (by rw [zero_mul,add_zero])
  · intro t hh
    refine (hu t).trans (mul_le_mul_of_nonneg_left ?_ hj)
    apply Real.le_sqrt_of_sq_le
    refine (phase_energy h x _).trans ?_
    rw [abs_neg,abs_div,abs_of_pos hr]
    gcongr
  · intro t
    refine (hu t).trans (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) hj)
    rw [uiso (rot_mem h.1.star_eq _)]
    linarith

lemma timeBound.reverse (h : timeBound f T C 0) : timeBound (fun z => f (-z)) T C 0 := by
  intro V _ _ _ ι _ z v M N hm hn hM hN
  rw [zero_mul,add_zero]
  apply h.localOnly (fun i => -z i) v hm
  intro t ht
  simpa only [phase,neg_mul,mul_neg] using hM (-t) (by simpa using ht)

def readingError (J T C r e : ℝ) :=
  2*r*J^2*(C*(J^2*Real.sqrt (2*(T/r)*e)))

lemma reading_error {s : Source} {J : ℝ} {A : s.G → Op s.E}
    (h : PositiveH s.K) (hx₀ : ‖s.Ω‖ = 1) (hn : ∀ i, ‖A i‖ ≤ J^2) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) :
    ∑ p : AddChar s.G ℂ, |energy (signed h.1 F r (four p A)) s.Ω -
      sample h.1 F r (four p A) s.Ω| ≤ vol s.G*(readingError J T C r (energy s.K s.Ω)) := by
  have hy (i) : ‖star (A i)‖ ≤ J^2 := (norm_star _).le.trans (hn i)
  have hh (X : Op s.E) (hx : ‖X‖ ≤ J^2) : ‖X s.Ω‖ ≤ J^2 :=
    (X.le_opNorm _).trans (by rw [hx₀,mul_one]; exact hx)
  exact mean_signed_complex h.1 hr (fun i => hh _ (hy i)) (fun i => hh _ (hn i))
    (fun i => short_discrepancy hf h hx₀.le (hn i) hr ht.le)
    (fun i => short_discrepancy hf.reverse h hx₀.le (hy i) hr ht.le)
    (sq_nonneg _) (by positivity)

lemma LocalDynamics.sum_error {s : Source} {J : ℝ} {A : s.G → Op s.E}
    (m : LocalDynamics s J A) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) :
    ∑ p : AddChar s.G ℂ, |energy (signed m.pos.1 F r (four p A)) s.Ω -
      sample m.pos.1 F r (four p A) s.Ω| ≤ vol s.G*(readingError J T C r (energy s.K s.Ω)) := by
  exact reading_error m.pos m.unit m.norm ht hc hr hf

end Holsm
