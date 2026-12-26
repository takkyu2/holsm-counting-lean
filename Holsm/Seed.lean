module

public import Holsm.Deposit
public import Holsm.Sector
public import Holsm.Packing

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {H A Q P : Op E} {K W Z : Op F} {φ : Op E →⋆ₐ[ℂ] Op F} {v : E} {x : F}
variable {ι : Type} [Fintype ι]

def sumSquare (A : ι → Op E) : Op E := ∑ i, star (A i) * A i

lemma sumSquare_form (A : ι → Op E) (v : E) : energy (sumSquare A) v = weight A v := by
  simp only [energy,sumSquare,sum_apply,inner_sum,Complex.re_sum,weight]
  exact Finset.sum_congr rfl fun i _ => square_form (A i) v

lemma sumSquare_self (A : ι → Op E) : IsSelfAdjoint (sumSquare A) := by
  change star _ = _
  simp only [sumSquare,star_sum,star_mul,star_star]

lemma sumSquare_comm {A : ι → Op E} (hq : IsSelfAdjoint Q) (ha : ∀ i, Commute Q (A i)) :
    Commute Q (sumSquare A) := by
  apply Commute.sum_right
  intro i _
  have he := (ha i).star_star
  rw [hq.star_eq] at he
  exact he.mul_right (ha i)

lemma seed_extract {A : ι → Op E} (φ : Op E →⋆ₐ[ℂ] Op F) (hq : IsSelfAdjoint Q)
    (hi : rot Q (2*Real.pi) = 1) (ha : ∀ i, Commute Q (A i))
    (hc : Commute Q P) (hp : ‖P‖ ≤ 1) (hx : ‖x‖ = 1)
    {S : ℝ} (hs : 0 < S) (he : S ≤ weight (fun i => φ (A i*P)) x) :
    ∃ (N : ℤ) (v : E), P v ≠ 0 ∧ P v ∈ sector Q N ∧ S*‖P v‖^2 ≤ weight A (P v) := by
  let B := fun i => A i * P
  let Y := sumSquare B
  have hy : IsSelfAdjoint Y := sumSquare_self B
  have hh : Commute Q Y := sumSquare_comm hq fun i => (ha i).mul_right hc
  have hz : S ≤ energy (φ Y) x := by
    have he' : φ Y = sumSquare (fun i => φ (A i * P)) := by
      simp only [Y,B,sumSquare,map_sum,map_mul,map_star]
    rwa [he',sumSquare_form]
  obtain ⟨j,hj⟩ := lifted_large φ hy hx hz
  obtain ⟨N,y,hne,hN,hy'⟩ := common_charge hq hi hh
    ((basisH hy).orthonormal.ne_zero j) (apply_basis hy j)
  have hb : S * ‖y‖^2 ≤ weight A (P y) := by
    refine (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans_eq ?_
    rw [← eig_energy hy',show Y = sumSquare B from rfl,sumSquare_form]
    rfl
  refine ⟨N,y,?_,sector_map hc hN,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (act_contract hp y) 2) hs.le).trans hb⟩
  intro ho
  have hpos := mul_pos hs (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
  simpa [ho,weight] using hpos.trans_le hb

namespace Box

variable {b : Box} {s : Source} {N : BulkNet} {J T C ε r α c r₀ : ℝ}
variable {φ : Op b.E →⋆ₐ[ℂ] Op s.E} {f : b.G → s.G} {x : s.G} {z : b.G}

theorem seed (p : b.Physical J) (a : b.Fits N J) (hb : N.Bottom)
    (u : Stop J) (ht : 0 < T) (hC : 0 < C) (hj : timeBound jet T C 0)
    (w : Band ε) (h : N.Bright w α c r₀) (hc : 0 < c)
    (hr : r ∈ Ioc (0:ℝ) r₀) (hs : r₀ ≤ 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hL : threshold J T C w.C u.C c ≤ side b.G*r^4) :
    ∃ (q : ℤ) (v : b.E), v ≠ 0 ∧ v ∈ band b.H (sector b.Q q) 0 (4*J*side b.G) ∧
      c/(4*J^3)*vol b.G*r*‖v‖^2 ≤ weight (modes p r α w) v := by
  obtain ⟨i,φ,hφ⟩ := deposit p a hb u ht hC hj w h hc hr hs ha hL
  have hh := p.jpos
  have hv := vol_pos b.G
  have hp := hr.1
  have hm : Commute b.Q (u.op p.pos.1 (side b.G)) := diag_commute p.pos.1 p.micro.total_comm _
  obtain ⟨q,v,hne,hq,he⟩ := seed_extract φ (Q:=b.Q) p.micro.total_star p.micro.total_integral
    (p.preserve r α w) hm (u.norm _ _) (N.valid i).unit (by positivity) hφ
  exact ⟨q,_,hne,⟨u.range p.pos (side_pos _) v,hq⟩,he⟩

end Box

end Holsm
