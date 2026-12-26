module

public import Holsm.StateResults
public import Holsm.OneMomentum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open Module

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {ω : Invariant σ}

namespace Torus
variable (X : Torus A)

lemma self : IsSelfAdjoint X.K := by
  change star _ = _
  simp only [K,star_sub,X.herm.star_eq,star_smul,Complex.star_def,Complex.conj_ofReal,star_one]

lemma preserves (q : ℤ) (e f : ℝ) (z : X.p.G) (x : Spins σ X.p.G)
    (h : x ∈ band X.K (sector X.Q q) e f) : U σ z x ∈ band X.K (sector X.Q q) e f := by
  refine ⟨?_,sector_map (X.Q_shift z) h.2⟩
  have ht : Commute (U σ z) X.K :=
    (X.H_shift z).symm.sub_right ((Commute.one_right _).smul_right _)
  have hc : Commute (U σ z) (proj X.self (Icc e f)) := diag_commute X.self ht _
  change U σ z x ∈ levels X.K (Icc e f)
  rw [← proj_fixed X.self,← eval_mul,← hc.eq,eval_mul,(proj_fixed X.self).mpr h.1]

lemma splitting (q : ℤ) (e f : ℝ) {B : ℝ} (hB : 0 < B) (h : B ≤ Real.log (X.count q e f)) :
    ∃ k, Real.exp (B - Real.log (vol X.p.G)) ≤ X.joint q k e f := by
  have hp : 0 < X.count q e f := by
    apply lt_of_le_of_ne (Nat.cast_nonneg _)
    intro he
    rw [count,← he,Real.log_zero] at h
    exact (not_lt.mpr h) hB
  exact one_momentum_exp (rep σ X.p.G) (X.preserves q e f) ((Real.le_log_iff_exp_le hp).mp h)

end Torus

variable {D : ℝ}

/-- Joint single-charge and single-momentum lower bound: the same charge works for the trace and for one
momentum. The exponential inequality also asserts nonemptiness. -/
theorem state_window [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ a c B r₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < r₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ r ∈ Ioc (0:ℝ) r₀, B ≤ side X.p.G*r^4 →
        ∃ (q : ℤ) (k : AddChar X.p.G ℂ),
          c*vol X.p.G*r^3 ≤ Real.log (X.count q (a*r^4*vol X.p.G) (r^4*vol X.p.G)) ∧
          Real.exp (c*vol X.p.G*r^3 - Real.log (vol X.p.G)) ≤
            X.joint q k (a*r^4*vol X.p.G) (r^4*vol X.p.G) := by
  obtain ⟨a,c,B,u₀,ha,hc,hB,hu,hx⟩ := state_count h hb hd
  refine ⟨a,c,B,u₀^((1:ℝ)/4),ha,hc,hB,by positivity,?_⟩
  intro X hn r hr hl
  have hp := hr.1
  have ht : r^4 ≤ u₀ := (pow_le_pow_left₀ hp.le hr.2 4).trans_eq (fourth_root hu).1
  obtain ⟨q,hq⟩ := hx X hn (r^4) ⟨by positivity,ht⟩ hl
  have he : (r^4)^((3:ℝ)/4) = r^3 := by
    rw [← Real.rpow_natCast_mul hp.le]
    norm_num
  rw [he] at hq
  have hv := vol_pos X.p.G
  obtain ⟨k,hk⟩ := X.splitting q _ _ (by positivity) hq
  exact ⟨q,k,hq,hk⟩

end Spin

end Holsm
