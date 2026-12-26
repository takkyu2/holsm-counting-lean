module

public import Holsm.Peierls
public import Holsm.Thermodynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {a b : Box} {J K e f C T : ℝ}

lemma Box.Physical.zero_index (p : a.Physical J) : ∃ i, ev p.pos.1 i = 0 := by
  obtain ⟨x,hx,h⟩ := p.bottom
  by_contra! hn
  have hz : x = 0 := by
    apply basis_ext p.pos.1
    intro i
    rw [inner_zero_right]
    exact level_orth p.pos.1 (apply_basis p.pos.1 i) (by simpa using h : a.H x = ((0:ℝ):ℂ) • x) (hn i)
  simp [hz] at hx

lemma Box.Physical.thermal_one (p : a.Physical J) (T : ℝ) : 1 ≤ thermal p.pos.1 T := by
  obtain ⟨i,hi⟩ := p.zero_index
  have hh := Finset.single_le_sum (f:=fun j => Real.exp (-ev p.pos.1 j/T))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  simpa [hi,thermal] using hh

namespace Cover

variable (d : Cover a b e f C)

def error := C^2 * (d.n * side a.G + side a.G*side b.G)

lemma wall (hc : 0 < C) : ‖∑ i, d.bonds i‖ ≤ d.error := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ C (fun i _ => d.bound i)).trans ?_)
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  unfold error
  linarith only [mul_le_mul_of_nonneg_right d.boundary hc.le]

lemma expense (p : a.Physical J) (hc : 0 < C) {x : b.E} (hx : ‖x‖ = 1)
    {u : Fin d.n → Idx a.E}
    (he : ∀ i, d.lift i a.H x = (ev p.pos.1 (u i):ℂ) • x) :
    energy b.H x + f ≤ (∑ k, ev p.pos.1 (u k)) + (d.n*e+d.error) := by
  let Y := ∑ i, d.lift i a.H
  have hY : energy Y x = ∑ k, ev p.pos.1 (u k) := by
    have hh : Y x = ((∑ k, ev p.pos.1 (u k):ℝ):ℂ) • x := by
      simp only [Y,sum_apply,he,Complex.ofReal_sum,Finset.sum_smul]
    rw [eig_energy hh,hx,one_pow,mul_one]
  have hid (y : ℝ) : energy ((y:ℂ) • (1:Op b.E)) x = y := by
    rw [eig_energy (e:=y) (x:=x) (H:=(y:ℂ) • (1:Op b.E)) rfl,hx,one_pow,mul_one]
  have hadd (M N : Op b.E) : energy (M+N) x = energy M x + energy N x := by
    simp [energy]
  have hh := congrArg (fun Z => energy Z x) d.cut
  change energy (_ + _) x = energy (Y + _ + _) x at hh
  rw [hadd,hadd,hadd,hid,hid,hY] at hh
  linarith only [hh,(le_abs_self _).trans (energy_abs (d.wall hc) hx)]

lemma log_bound (p : a.Physical J) (q : b.Physical K) (hc : 0 < C) (ht : 0 ≤ T) :
    d.n * logTrace p.pos.1 e T ≤ logTrace q.pos.1 f T + d.error := by
  obtain ⟨y,hy,_⟩ := q.bottom
  obtain ⟨x,hx,h⟩ := d.disjoint.eigen p.pos.1 hy
  have hh (u) := d.expense p hc (hx.norm_eq_one u) (h u)
  rcases ht.eq_or_lt with hT|hT
  · obtain ⟨i,hi⟩ := p.zero_index
    have hz := hh (fun _ => i)
    simp only [hi,Finset.sum_const_zero] at hz
    rw [← hT,logTrace,logTrace]
    linarith [q.pos.2 (x (fun _ => i))]
  have ht' := weighted_peierls q.pos.1 hx hT f (d.n*e+d.error) hh
  rw [product_sum, Fintype.card_fin] at ht'
  have ha := p.thermal_pos T
  have hl := Real.log_le_log (by positivity) ht'
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_pow,Real.log_exp] at hl
  have hm := mul_le_mul_of_nonneg_left hl ht
  rw [mul_add,mul_div_cancel₀ _ hT.ne'] at hm
  unfold logTrace
  linarith only [hm]

end Cover

end Holsm
