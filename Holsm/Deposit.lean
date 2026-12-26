module

public import Holsm.Concentrate

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Box

variable {b : Box} {s : Source} {N : BulkNet} {J T C ε r α c r₀ : ℝ}
variable {φ : Op b.E →⋆ₐ[ℂ] Op s.E} {f : b.G → s.G} {x : s.G} {z : b.G}
variable {A : ℝ}

def depositCost (J T C B M : ℝ) := wallError J T C B*J + 8*B*M*J^2

lemma Seam.deposit (a : b.Seam s J φ) (p : b.Physical J) {J' : ℝ} (v : Realized s J')
    (hs : s.K s.Ω = 0) (u : Stop J)
    (hg : Chart b.d s.d f (b.radius J))
    (he : ∀ j ∈ patch b.d 0 (2*b.radius J), φ (b.n j) = s.n (x+f j))
    (hz : z ∈ b.centers J)
    (ht : 0 < T) (hc : 0 < C) (hj : timeBound jet T C 0) (w : Band ε)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hA : 0 < A) (hd : jetReach J T * J ≤ A) (hL : A ≤ side b.G*r^4) :
    ‖packetOp v.pos.1 s.d s.n r α w (x+f z) s.Ω‖^2 ≤
      2*‖φ (modes p r α w z * u.op p.pos.1 (side b.G)) s.Ω‖^2 +
        2*(depositCost J T C w.C u.C*r/A)^2 := by
  let B := φ (modes p r α w z)
  let Y := packetOp v.pos.1 s.d s.n r α w (x+f z)
  let P := φ (u.op p.pos.1 (side b.G))
  have hp := p.jpos
  have hl := side_pos b.G
  have h₁ := reach_large hp hr (hd.trans hL) hl
  obtain ⟨h₂,h₃⟩ := reach_error hp hl hr hA hL
  have hw := w.fast.1
  have hu := u.pos
  have hh : ‖Y s.Ω-B s.Ω‖ ≤ wallError J T C w.C * (J*r/A) := by
    rw [norm_sub_rev,← sub_apply]
    refine ((B-Y).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) v.unit.le).trans ?_)
    exact (a.power_diff p v hg he hz ht hc hj w hr ha h₁).trans (mul_le_mul_of_nonneg_left h₂
      (wallError_pos hp ht hc hw).le)
  have hh' : ‖B s.Ω-B (P s.Ω)‖ ≤ 4*w.C*(2*u.C*J^2*(r/A)) := by
    rw [← map_sub]
    have hm : ‖s.Ω-P s.Ω‖ ≤ 2*u.C*J^2*(r/A) := by
      refine (a.close p v hs u).trans ?_
      simpa only [← mul_div_assoc,mul_one] using
        mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*u.C*J^2 by positivity)
    exact (B.le_opNorm _).trans (mul_le_mul ((phi_norm φ _).trans (p.bound r α w z)) hm
      (norm_nonneg _) (by positivity))
  rw [map_mul,eval_mul]
  apply control_square
  exact (norm_sub_le_norm_sub_add_norm_sub _ (B s.Ω) _).trans
    ((add_le_add hh hh').trans_eq (by unfold depositCost; ring))

def threshold (J T C B M c : ℝ) :=
  1 + jetReach J T * J + 4*(depositCost J T C B M)^2*J^3/c

lemma threshold_spec (hj : 0 < J) (ht : 0 < T) (hc : 0 < c) (B M : ℝ) :
    1 ≤ threshold J T C B M c ∧ jetReach J T * J ≤ threshold J T C B M c ∧
    4*(depositCost J T C B M)^2*J^3 ≤ c*threshold J T C B M c := by
  have hh := mul_pos (zero_lt_one.trans_le (reach_one hj ht)) hj
  have hu : 0 ≤ 4*(depositCost J T C B M)^2*J^3/c := by positivity
  unfold threshold
  refine ⟨by linarith,by linarith,?_⟩
  rw [← div_le_iff₀' hc]
  linarith

lemma deposit_sum {D : ℝ} (hj : 0 < J) (hc : 0 < c) (hr : r ∈ Ioc (0:ℝ) 1)
    (h1 : 1 ≤ A) (hD : 4*D^2*J^3 ≤ c*A)
    {G : Type} [Fintype G] (S : Finset G) (U Y : G → ℝ) (hy : ∀ i, 0 ≤ Y i)
    (hl : vol G/J^3 * (c*r) ≤ ∑ z ∈ S, U z)
    (hs : ∀ z ∈ S, U z ≤ 2*Y z + 2*(D*r/A)^2) :
    c/(4*J^3)*vol G*r ≤ ∑ z, Y z := by
  have hA := zero_lt_one.trans_le h1
  have hp := hr.1
  have he := hl.trans ((Finset.sum_le_sum hs).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun i _ _ => add_nonneg (mul_nonneg zero_le_two (hy i))
      (by positivity))))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at he
  have hh : 2*(D*r/A)^2 ≤ c/(2*J^3)*r := by
    have he' := hD.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by decide : 2 ≠ 0)) hc.le)
    have hm := (mul_le_of_le_one_right (show 0 ≤ 4*D^2*J^3 by positivity) hr.2).trans he'
    field_simp
    nlinarith
  have hv : 0 ≤ vol G := by unfold vol; positivity
  change _ ≤ _ + vol G * _ at he
  linear_combination (he + vol G * hh)/2

theorem deposit (p : b.Physical J) (a : b.Fits N J) (hb : N.Bottom)
    (u : Stop J) (ht : 0 < T) (hC : 0 < C) (hj : timeBound jet T C 0)
    (w : Band ε) (h : N.Bright w α c r₀) (hc : 0 < c)
    (hr : r ∈ Ioc (0:ℝ) r₀) (hs : r₀ ≤ 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hL : threshold J T C w.C u.C c ≤ side b.G*r^4) :
    ∃ (i : ℕ) (φ : Op b.E →⋆ₐ[ℂ] Op (N.src i).E),
      c/(4*J^3)*vol b.G*r ≤
      weight (fun z => φ (modes p r α w z * u.op p.pos.1 (side b.G))) (N.omega i) := by
  have hrr : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.trans hs⟩
  obtain ⟨h1,h2,h3⟩ := threshold_spec (C:=C) p.jpos ht hc w.C u.C
  have h4 := reach_large p.jpos hrr (h2.trans hL) (side_pos _)
  obtain ⟨i,f,x,φ,hφ,hf,he,hl⟩ := locate p a w h hc hr hs (reach_width p.jpos ht hrr h4).1
  refine ⟨i,φ,deposit_sum p.jpos hc hrr h1 h3 (b.centers J)
    (fun z => N.power r α w i (x+f z)) _ (fun _ => sq_nonneg _) hl ?_⟩
  exact fun z hz => hφ.deposit p (N.valid i) (hb i) u hf he hz ht hC hj w hrr ha
    (zero_lt_one.trans_le h1) h2 hL

end Box

end Holsm
